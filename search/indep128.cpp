// Exhaustive decision of "C(a,b,k) has a solution" (Barat et al., arXiv:2603.23913, cuboid
// conjecture): a solution is an independent set S of (ab+bc+ca)/3 cubes reachable from the full
// cuboid by dismantling (remove a cube with exactly 3 present face-neighbours). Dismantling reversed
// is build-up (add a cube with exactly 3 present neighbours). By the paper's Theorem t:notcontain
// (which it says generalises to cuboids), no two distinct maximal positions M1 strictly inside M2
// are both reachable by build-up from S; the full cuboid is maximal, so S is a solution iff the
// greedy build-up from S (add any legal cube until none is left) ends at the full cuboid.
// So: enumerate every independent set of the right size, layer by layer along the k axis
// (each a x b layer an independent subset, no vertical adjacency), and run the greedy build-up.
// No visited set is needed (the memory wall of exact.cpp). Cubes are bits of a 64-bit mask (abk <= 64).
// indep128: same with 128-bit masks (abk <= 128).
// usage: indep128 a b k [shard nshards]       prints every solution found, and the count of independent sets tried
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 M;
static inline int pc(M x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }
static inline int ctz(M x) { u64 lo = (u64)x; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((u64)(x >> 64)); }
static int A, B, K, N, target; static long shard = 0, nsh = 1, prefixCount = 0; static M nb[128]; static long tried = 0, sols = 0;
static vector<u64> layerStates;   // independent subsets of one a x b layer (bits 0..ab-1)
static auto t0 = chrono::steady_clock::now(); static double lastRep = 0;
static int idx(int x, int y, int z) { return (z * A + x) * B + y; }
static bool greedy(M S) {
  M full = (N == 128) ? ~(M)0 : (((M)1 << N) - 1), P = S;
  bool moved = true;
  while (moved) { moved = false;
    M abs_ = full & ~P;
    while (abs_) { int v = ctz(abs_); abs_ &= abs_ - 1;
      if (pc(nb[v] & P) == 3) { P |= (M)1 << v; moved = true; } } }
  return P == full;
}
static void rec(int z, M S, u64 prevLayer, int cnt) {
  int L = A * B;
  int remLayers = K - z;
  if (z == K) { if (cnt == target) { tried++; if (greedy(S)) { sols++; printf("SOLUTION %d x %d x %d:", A, B, K);
          for (int v = 0; v < N; v++) if ((S >> v) & 1) printf(" %d", v); printf("\n"); fflush(stdout); } }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (el - lastRep > 30) { lastRep = el; fprintf(stderr, "[%.0fs] %ld independent sets of size %d tried, %ld solutions\n", el, tried, target, sols); }
    return; }
  // bound: at most ceil(L/2) per layer (bipartite grid), need target - cnt more
  int maxPer = (L + 1) / 2;
  if (cnt + remLayers * maxPer < target) return;
  if (z == 2 && (prefixCount++ % nsh) != shard) return;   // shard on the first two layers
  for (u64 st : layerStates) {
    if (st & prevLayer) continue;           // vertical adjacency
    int c = __builtin_popcountll(st); if (cnt + c > target) continue;
    rec(z + 1, S | ((M)st << (z * L)), st, cnt + c);
  }
}
int main(int argc, char **argv) {
  A = atoi(argv[1]); B = atoi(argv[2]); K = atoi(argv[3]); N = A * B * K;
  if (argc > 5) { shard = atol(argv[4]); nsh = atol(argv[5]); }
  if (N > 128) { fprintf(stderr, "abk <= 128\n"); return 2; }
  int s = A * B + B * K + K * A; if (s % 3) { fprintf(stderr, "(ab+bk+ka) not divisible by 3: no independent solution\n"); return 0; }
  target = s / 3;
  for (int z = 0; z < K; z++) for (int x = 0; x < A; x++) for (int y = 0; y < B; y++) {
    M m = 0; int v = idx(x, y, z);
    if (x > 0) m |= (M)1 << idx(x - 1, y, z); if (x + 1 < A) m |= (M)1 << idx(x + 1, y, z);
    if (y > 0) m |= (M)1 << idx(x, y - 1, z); if (y + 1 < B) m |= (M)1 << idx(x, y + 1, z);
    if (z > 0) m |= (M)1 << idx(x, y, z - 1); if (z + 1 < K) m |= (M)1 << idx(x, y, z + 1);
    nb[v] = m; }
  int L = A * B;
  for (u64 st = 0; st < (1ULL << L); st++) { bool ok = true;
    for (int v = 0; v < L && ok; v++) if (st >> v & 1) if (nb[v] & (M)st) ok = false;
    if (ok) layerStates.push_back(st); }
  rec(0, 0, 0, 0);
  printf("C(%d,%d,%d) shard %ld/%ld: target %d, %ld independent sets of that size, %ld solutions (%.1f s)\n", A, B, K, shard, nsh, target, tried, sols,
         chrono::duration<double>(chrono::steady_clock::now() - t0).count());
}
