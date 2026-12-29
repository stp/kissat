// Incremental clause insertion on a trail whose levels are out of order.
extern "C" {
#include "kissat.h"
}
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Row = std::vector<int>;
using Problem = std::vector<Row>;

static void check (bool ok, const char *why) {
  if (ok)
    return;
  std::fprintf (stderr, "retained trail: %s\n", why);
  std::exit (1);
}

static bool possible (const Problem &cnf, const Row &assumptions) {
  for (int m = 0; m < 16; ++m) {
    auto has = [m] (int lit) {
      return bool (m & (1 << (std::abs (lit) - 1))) == (lit > 0);
    };
    if (!std::all_of (assumptions.begin (), assumptions.end (), has))
      continue;
    if (std::all_of (cnf.begin (), cnf.end (), [&] (const Row &c) {
          return std::any_of (c.begin (), c.end (), has);
        }))
      return true;
  }
  return false;
}

static void solve (kissat *s, const Problem &cnf, const Row &assumptions) {
  for (int v : assumptions)
    kissat_assume (s, v);
  int result = kissat_solve (s);
  check (result == (possible (cnf, assumptions) ? 10 : 20),
         "answer differs from exhaustive enumeration");
  if (result == 10) {
    auto has = [s] (int lit) { return kissat_value (s, lit) == lit; };
    for (int v : assumptions)
      check (has (v), "model violates an assumption");
    for (const auto &row : cnf)
      check (std::any_of (row.begin (), row.end (), has),
             "model violates a permanent clause");
  } else {
    Row core;
    for (int v : assumptions)
      if (kissat_failed (s, v))
        core.push_back (v);
    check (!possible (cnf, core), "failed assumptions admit a model");
  }
}

int main () {
  unsigned calls = 0;
  for (int pattern = 0; pattern < 16; ++pattern) {
    auto v = [pattern] (int i) {
      return (pattern & (1 << (i - 1))) ? -i : i;
    };
    int a = v (1), b = v (2), c = v (3), d = v (4);
    Row row = {b, c, d};
    std::sort (row.begin (), row.end ());
    do {
      kissat *s = kissat_init ();
      kissat_set_option (s, "quiet", 1);
      kissat_set_option (s, "incremental", 1);
      kissat_set_option (s, "incrementalreuse", 2);
      kissat_set_option (s, "preprocess", 0);
      kissat_set_option (s, "warmup", 0);
      kissat_set_option (s, "factor", 0);

      // On the retained trail [-a@1, -b@2, c@3], adding (-d or a)
      // appends -d@1. For (c or b or d), d is the last falsified
      // literal, but b determines the level at which c is implied.
      solve (s, {}, {-a, -b, c});
      Problem cnf = {{-d, a}, row};
      for (const auto &clause : cnf) {
        for (int lit : clause)
          kissat_add (s, lit);
        kissat_add (s, 0);
      }
      solve (s, cnf, {-a, b, -c});
      for (int mask = 0; mask < 81; ++mask) {
        Row assumptions;
        int code = mask;
        for (int j = 1; j <= 4; ++j, code /= 3)
          if (code % 3)
            assumptions.push_back ((code % 3 == 1) ? j : -j);
        solve (s, cnf, assumptions);
      }
      calls += 83;
      kissat_release (s);
    } while (std::next_permutation (row.begin (), row.end ()));
  }
  std::printf ("Checked %u incremental solves\n", calls);
}
