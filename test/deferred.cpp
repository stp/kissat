// Public API regressions. These checks also run with NDEBUG.
extern "C" {
#include "kissat.h"
}
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Row = std::vector<int>;

static void check (bool ok, const char *why) {
  if (ok)
    return;
  std::fprintf (stderr, "deferred: %s\n", why);
  std::exit (1);
}

struct Rule {
  int trigger, implied;
  Row reason;
};

struct Trial {
  kissat *s = kissat_init ();
  Row trail, requests;
  std::vector<size_t> frames;
  std::vector<Rule> rules = {{1, 2, {-1, 2}}};
  size_t cursor = 0;
  bool contradict = false;

  bool has (int lit) const {
    return std::find (trail.begin (), trail.end (), lit) != trail.end ();
  }

  static Trial &get (void *p) { return *static_cast<Trial *> (p); }

  static void push (void *p, const int *x, size_t n) {
    auto &t = get (p);
    for (size_t i = 0; i < n; ++i) {
      for (const auto &r : t.rules)
        if (r.implied == x[i] && t.has (r.trigger))
          check (!kissat_is_decision (t.s, x[i]), "implication is a decision");
      t.trail.push_back (x[i]);
    }
  }

  static void level (void *p) {
    auto &t = get (p);
    t.frames.push_back (t.trail.size ());
  }

  static void pop (void *p, size_t at) {
    auto &t = get (p);
    check (at < t.frames.size (), "backtrack beyond notified levels");
    t.trail.resize (t.frames[at]);
    t.frames.resize (at);
  }

  static int imply (void *p) {
    auto &t = get (p);
    for (const auto &r : t.rules)
      if (t.has (r.trigger) && !t.has (r.implied) &&
          (t.contradict || !t.has (-r.implied)))
        return r.implied;
    return 0;
  }

  static int reason (void *p, int lit) {
    auto &t = get (p);
    if (!t.cursor)
      t.requests.push_back (lit);
    check (t.requests.back () == lit, "interleaved reason streams");
    for (const auto &r : t.rules)
      if (r.implied == lit) {
        if (t.cursor < r.reason.size ())
          return r.reason[t.cursor++];
        t.cursor = 0;
        return 0;
      }
    check (false, "reason requested for unknown literal");
    return 0;
  }

  void connect (int n, bool defer) {
    kissat_external_propagator cb{};
    cb.state = this;
    cb.notify_assignment = push;
    cb.notify_new_decision_level = level;
    cb.notify_backtrack = pop;
    cb.check_found_model = [] (void *, const int *, size_t) { return 1; };
    cb.has_external_clause = [] (void *, int *) { return 0; };
    cb.add_external_clause_lit = [] (void *) { return 0; };
    cb.propagate = imply;
    cb.add_reason_clause_lit = reason;
    kissat_connect_external_propagator (s, &cb);
    if (defer)
      kissat_set_deferred_reasons (s, 1);
    for (int i = 1; i <= n; ++i)
      kissat_add_observed_var (s, i);
  }

  explicit Trial (int n = 2, bool defer = true) {
    kissat_set_option (s, "quiet", 1);
    kissat_set_option (s, "incremental", 1);
    kissat_set_option (s, "incrementalreuse", 2);
    kissat_set_option (s, "preprocess", 0);
    kissat_set_option (s, "warmup", 0);
    connect (n, defer);
  }

  ~Trial () { kissat_release (s); }

  kissat_deferred_statistics stats () const {
    kissat_deferred_statistics d;
    kissat_get_deferred_statistics (s, &d);
    check (d.enqueued == d.materialized + d.discarded + d.pending,
           "lost deferred assignment");
    return d;
  }

  int solve (const Row &assumptions) {
    for (int lit : assumptions)
      kissat_assume (s, lit);
    return kissat_solve (s);
  }
};

static void lifetime () {
  for (int op = 0; op != 5; ++op) {
    Trial t;
    check (t.solve ({1}) == 10 && kissat_value (t.s, 2) == 2, "model");
    kissat_set_deferred_reasons (t.s, 1);
    check (t.solve ({1}) == 10 && t.requests.empty (), "retained model");
    check (t.stats ().pending == 1, "premature materialization");
    switch (op) {
    case 0: kissat_remove_observed_var (t.s, 1); break;
    case 1: kissat_reset_observed_vars (t.s); break;
    case 2: kissat_disconnect_external_propagator (t.s); break;
    case 3: kissat_add_observed_var (t.s, 3); break;
    case 4: kissat_set_deferred_reasons (t.s, 0); break;
    }
    const auto d = t.stats ();
    check (d.discarded == 1 && !d.pending && t.frames.empty (),
           "callback lifetime");
    if (op == 2)
      t.connect (2, false);
    if (op == 2 || op == 4) {
      check (t.solve ({1}) == 10 && t.requests == Row{2}, "eager again");
      check (t.stats ().enqueued == 1, "cumulative statistics");
    }
  }
}

static void immediate () {
  {
    Trial t (2, false);
    check (t.solve ({1}) == 10 && t.requests == Row{2}, "default mode");
    check (!t.stats ().enqueued, "deferred by default");
  }
  {
    Trial t;
    kissat_add (t.s, 1);
    kissat_add (t.s, 0);
    check (t.solve ({}) == 10 && t.requests == Row{2}, "root implication");
    check (!t.stats ().enqueued, "root deferred");
  }
  {
    Trial t;
    t.contradict = true;
    check (t.solve ({-2, 1}) == 20 && t.requests == Row{2}, "conflict");
    check (!t.stats ().enqueued && kissat_failed (t.s, -2) &&
               kissat_failed (t.s, 1),
           "contradictory implication");
  }
}

static void explain () {
  for (const Row &clause : {Row{2}, Row{-1, 2, -1, 2}}) {
    Trial t;
    t.rules[0].reason = clause;
    check (t.solve ({1, -2}) == 20 && t.requests == Row{2}, "failed");
    check (kissat_failed (t.s, 1) && kissat_failed (t.s, -2), "core");
    const auto d = t.stats ();
    check (d.materialized == 1 && d.weakened == (clause.size () == 1),
           "weakening");
  }
  {
    Trial t (5);
    // The branch 1 -> 5 is irrelevant to the failed assumption.
    t.rules = {{1, 5, {-1, 5}}, {1, -2, {-2, -1}}, {-2, 3, {2, 3}},
               {3, -4, {-3, -4, -1}}};
    check (t.solve ({1, 4}) == 20, "failed at end of chain");
    check (t.requests == Row{-4, 3, -2}, "wrong explanation cone");
    check (kissat_failed (t.s, 1) && kissat_failed (t.s, 4), "chain core");
    kissat_reset_observed_vars (t.s);
    const auto d = t.stats ();
    check (d.enqueued == 4 && d.discarded == 1 && d.materialized == 3 &&
               d.closures == 1 && d.visited >= 3 && !d.invalid,
           "chain statistics");
  }
}

static void invalid () {
  // Missing implication, wrong sign, true premise, unknown variable,
  // invalid external literal and a premise assigned after the implication.
  for (const Row &bad : {Row{}, Row{-1}, Row{-2, 2}, Row{2, 1}, Row{2, 9},
                         Row{2, INT_MIN}, Row{2, -3}}) {
    Trial t (3);
    t.rules = {{1, 2, bad}, {2, 3, {-2, 3}}};
    check (t.solve ({1, -3}) == 0, "accepted malformed delayed reason");
    check (t.stats ().invalid == 1 && t.solve ({}) == 0, "poison lost");
  }
}

int main () {
  static_assert (KISSAT_HAS_DEFERRED_REASONS, "requires deferred reasons");
  lifetime ();
  immediate ();
  explain ();
  invalid ();
  std::puts ("Checked deferred explanations, lifetime and bad callbacks");
}
