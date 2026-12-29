// Compare every partial assignment on six variables with a complete
// truth table. Exercise the same external theory in both modes.
#include "theory.h"

namespace {
using Row = std::vector<int>;
using Rows = std::vector<Row>;

// Bit j is set if total assignment j satisfies the condition.
uint64_t literal(int x) {
  uint64_t bits = 0;
  for (int j = 0; j < 64; ++j)
    if (bool(j & (1 << (std::abs(x) - 1))) == (x > 0))
      bits |= uint64_t(1) << j;
  return bits;
}

uint64_t disjunction(const Row &clause) {
  uint64_t bits = 0;
  for (int x : clause)
    bits |= literal(x);
  return bits;
}
} // namespace

int main() {
  unsigned solves = 0, sat = 0;
  unsigned long long enqueued = 0, discarded = 0, explained = 0;
  for (unsigned round = 0; round < 8; ++round) {
    std::mt19937 source(8187 + round);
    Row order{1, 2, 3, 4, 5, 6};
    auto draw = [&]() {
      std::shuffle(order.begin(), order.end(), source);
      Row row(order.begin(), order.begin() + 2 + source() % 3);
      for (int &x : row)
        if (source() % 2)
          x = -x;
      return row;
    };
    Rows base, hidden;
    for (unsigned i = 0; i != 5 + round; ++i)
      base.push_back(draw());
    for (unsigned i = 0; i != 7 + round; ++i)
      hidden.push_back(draw());
    const Row extra = draw();
    for (int reuse = 0; reuse <= 2; ++reuse)
      for (bool defer : {false, true}) {
        std::mt19937 random(500 + round);
        Theory t;
        t.solver = kissat_init();
        t.round = round;
        t.random = &random;
        t.observed.assign(7, true);
        t.observed[0] = false;
        t.value.assign(7, 0);
        t.clauses = hidden;
        t.handed.assign(hidden.size(), false);
        if (defer)
          t.saved.resize(7);
        auto *s = t.solver;
        kissat_set_option(s, "quiet", 1);
        kissat_set_option(s, "incremental", 1);
        kissat_set_option(s, "incrementalreuse", reuse);
        kissat_set_option(s, "chrono", round % 2);
        kissat_set_option(s, "stable", round % 3);
        uint64_t models = ~uint64_t(0);
        for (const Row &c : base) {
          models &= disjunction(c);
          add(s, c);
        }
        for (const Row &c : hidden)
          models &= disjunction(c);
        auto cb = t.callbacks();
        kissat_connect_external_propagator(s, &cb);
        kissat_set_deferred_reasons(s, defer);
        for (int v : order)
          kissat_add_observed_var(s, v);
        // All 3^6 assignments before and after a permanent insertion.
        for (int step = 0; step < 2 * 729; ++step) {
          if (step == 729) {
            add(s, extra);
            models &= disjunction(extra);
          }
          Row assumptions;
          uint64_t allowed = models;
          int code = step % 729;
          for (int v : order) {
            int trit = code % 3;
            code /= 3;
            if (!trit)
              continue;
            const int lit = trit == 1 ? v : -v;
            assumptions.push_back(lit);
            allowed &= literal(lit);
            kissat_assume(s, lit);
          }
          const int result = kissat_solve(s);
          ++solves;
          if (result != (allowed ? 10 : 20))
            fail(round, "wrong decision for partial assignment");
          if (allowed) {
            ++sat;
            if (!satisfies(s, base) || !satisfies(s, hidden))
              fail(round, "unsatisfied clause");
            for (int v : order) {
              const int val = kissat_value(s, v);
              if ((val != v && val != -v) || !(allowed &= literal(val)))
                fail(round, "returned model not among truth-table models");
            }
          } else {
            uint64_t core = models;
            for (int lit : assumptions)
              if (kissat_failed(s, lit))
                core &= literal(lit);
            if (core)
              fail(round, "satisfiable failed-assumption core");
          }
        }
        kissat_disconnect_external_propagator(s);
        kissat_deferred_statistics d;
        kissat_get_deferred_statistics(s, &d);
        if (d.pending || d.invalid || (!defer && d.enqueued) ||
            d.enqueued != d.materialized + d.discarded)
          fail(round, "unbalanced deferred explanations");
        enqueued += d.enqueued;
        explained += d.materialized;
        discarded += d.discarded;
        kissat_release(s);
      }
  }
  std::printf("%u solves: sat %u unsat %u, deferred %llu materialized %llu "
              "discarded %llu\n",
              solves, sat, solves - sat, enqueued, explained, discarded);
  return sat && sat < solves && explained && discarded ? 0 : 1;
}
