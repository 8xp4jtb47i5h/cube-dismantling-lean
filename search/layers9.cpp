// Decide, for ALL k at once, whether the cuboid C(a,b,k) has a solution (Barat et al.,
// arXiv:2603.23913), by a finite automaton over the a x b layers.
//
// Reformulation (proved in the README of this search): a set S is reachable by dismantling iff
// S is independent and the edges of G[R], R = complement of S, admit an acyclic orientation
// (u -> v: u removed before v) in which every v in R has exactly 3 - |N(v) cap S| out-neighbours.
// (=>: orient by removal time; at v's removal its present neighbours are N(v) cap S and its later
// neighbours. <=: remove R in a linear extension.) The extremal size (ab+bk+ka)/3 then holds
// automatically: every edge is destroyed exactly once, at the earlier removal of its endpoints.
//
// State after layer z: S-pattern of layer z, for each removed cell of layer z its count so far of
// S-neighbours plus out-neighbours (in layers z-1 and z), and the reachability relation among the
// removed cells of layer z through the processed part (directed paths). A transition picks the
// S-pattern of layer z+1 (independent, disjoint from layer z's) and orientations of the new in-layer
// and vertical edges among removed cells, rejects cycles, and requires every cell of layer z to
// reach exactly 3. Accept after layer k-1 if every removed cell of the last layer has exactly 3.
// The sequence of reachable state sets is eventually periodic; once a set repeats, the answer is
// known for every k.
//
// usage: layers a b [kmax] [k_witness]      (a*b <= 8)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 KT;
struct KH { size_t operator()(const KT &k) const { u64 a = (u64)k, b = (u64)(k >> 64); return a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL + (a << 6) + (a >> 2)); } };
static int A, B, L; static vector<int> inl;      // in-layer neighbour masks
static vector<pair<int,int>> ledges;             // in-layer edges
struct St { int S; int cnt[9]; int reach[9]; };
static KT key(const St &s) {
  KT k = s.S; for (int i = 0; i < L; i++) k = k * 4 + s.cnt[i];
  for (int i = 0; i < L; i++) k = k * (KT)(1u << L) + s.reach[i]; return k;   // L + 2L + L*L <= 108 bits for L <= 9
}
static vector<int> indep;
// transitive closure on nodes 0..m-1 with adjacency bitmasks (m <= 16); returns false on a cycle
static bool closure(vector<int> &adj, int m) {
  for (int k = 0; k < m; k++) for (int i = 0; i < m; i++) if (adj[i] >> k & 1) adj[i] |= adj[k];
  for (int i = 0; i < m; i++) if (adj[i] >> i & 1) return false;
  return true;
}
int main(int argc, char **argv) {
  A = atoi(argv[1]); B = atoi(argv[2]); int kmax = argc > 3 ? atoi(argv[3]) : 200; L = A * B;
  if (L > 9) { fprintf(stderr, "a*b <= 9\n"); return 2; }
  inl.assign(L, 0);
  for (int x = 0; x < A; x++) for (int y = 0; y < B; y++) { int v = x * B + y;
    if (x + 1 < A) { int u = (x + 1) * B + y; inl[v] |= 1 << u; inl[u] |= 1 << v; ledges.push_back({v, u}); }
    if (y + 1 < B) { int u = x * B + y + 1; inl[v] |= 1 << u; inl[u] |= 1 << v; ledges.push_back({v, u}); } }
  for (int s = 0; s < (1 << L); s++) { bool ok = true; for (int v = 0; v < L; v++) if ((s >> v & 1) && (inl[v] & s)) ok = false; if (ok) indep.push_back(s); }
  int E = ledges.size();
  // layer 0
  unordered_map<KT, St, KH> cur;
  for (int S : indep) {
    int Rm = ((1 << L) - 1) & ~S;
    vector<int> le; for (int e = 0; e < E; e++) if ((Rm >> ledges[e].first & 1) && (Rm >> ledges[e].second & 1)) le.push_back(e);
    for (int o = 0; o < (1 << le.size()); o++) {
      St st{}; st.S = S; vector<int> adj(L, 0); bool ok = true;
      for (int v = 0; v < L; v++) st.cnt[v] = (Rm >> v & 1) ? __builtin_popcount(inl[v] & S) : 0;
      for (size_t t = 0; t < le.size(); t++) { auto [u, v] = ledges[le[t]]; if (o >> t & 1) swap(u, v); adj[u] |= 1 << v; st.cnt[u]++; }
      for (int v = 0; v < L; v++) if (st.cnt[v] > 3) ok = false;
      if (!ok || !closure(adj, L)) continue;
      for (int v = 0; v < L; v++) st.reach[v] = adj[v];
      cur[key(st)] = st;
    }
  }
  vector<unordered_map<KT, KT, KH>> parent(1);
  int wantK = argc > 4 ? atoi(argv[4]) : 0;
  bool pump = argc > 5 && string(argv[5]) == "pump";
  unordered_map<KT, St, KH> allSt; unordered_map<KT, vector<KT>, KH> succ, succF; unordered_set<KT, KH> initSet;
  if (pump) for (auto &p : cur) { initSet.insert(p.first); allSt[p.first] = p.second; }
  map<vector<KT>, int> seen;
  vector<int> accepted;
  for (int k = 1; k <= kmax; k++) {
    // cur = states after k layers; accept?
    bool acc = false;
    for (auto &[kk, st] : cur) { bool ok = true; int Rm = ((1 << L) - 1) & ~st.S;
      for (int v = 0; v < L; v++) if ((Rm >> v & 1) && st.cnt[v] != 3) ok = false;
      if (ok) { acc = true; break; } }
    accepted.push_back(acc);
    if (wantK && k == wantK) {
      KT fin = 0; bool got = false;
      for (auto &[kk, st] : cur) { bool ok = true; int Rm = ((1 << L) - 1) & ~st.S;
        for (int v = 0; v < L; v++) if ((Rm >> v & 1) && st.cnt[v] != 3) ok = false; if (ok) { fin = kk; got = true; break; } }
      if (!got) { printf("no solution at k=%d\n", k); return 0; }
      vector<KT> path{fin}; for (int j = k - 1; j >= 1; j--) path.push_back(parent[j][path.back()]);
      reverse(path.begin(), path.end());
      printf("witness path for k=%d (S-pattern per layer, cells x*b+y):\n", k);
      for (int j = 0; j < k; j++) { int S = (int)(path[j] >> (2 * L + L * L)); printf(" layer %d: S=", j); for (int v = 0; v < L; v++) if (S >> v & 1) printf("%d", v); printf("\n"); }
      for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (path[i] == path[j]) printf(" repeated state: layers %d and %d (block length %d)\n", i, j, j - i);
      return 0;
    }
    vector<KT> ks; ks.reserve(cur.size()); for (auto &p : cur) ks.push_back(p.first); sort(ks.begin(), ks.end());
    auto it = seen.find(ks);
    if (pump && it != seen.end()) {
      // graph complete enough: all states reachable within k layers and their successors are recorded
      for (auto &v : succ) { sort(v.second.begin(), v.second.end()); v.second.erase(unique(v.second.begin(), v.second.end()), v.second.end()); }
      auto isAcc = [&](const St &st) { int Rm = ((1 << L) - 1) & ~st.S; for (int v = 0; v < L; v++) if ((Rm >> v & 1) && st.cnt[v] != 3) return false; return true; };
      // co-reachable to an accepting state
      unordered_map<KT, vector<KT>, KH> pred; for (auto &[a, vs] : succ) for (KT b : vs) pred[b].push_back(a);
      unordered_set<KT, KH> co; vector<KT> q; for (auto &[kk2, st2] : allSt) if (isAcc(st2)) { co.insert(kk2); q.push_back(kk2); }
      for (size_t h = 0; h < q.size(); h++) for (KT a : pred[q[h]]) if (co.insert(a).second) q.push_back(a);
      // forward-reachable from initial states
      unordered_map<KT, int, KH> dist; q.clear(); for (KT a : initSet) { dist[a] = 1; q.push_back(a); }
      for (size_t h = 0; h < q.size(); h++) for (KT b : succ[q[h]]) if (!dist.count(b)) { dist[b] = dist[q[h]] + 1; q.push_back(b); }
      int foundF = 0;
      for (int len : {3, 6, 12}) for (auto &[sg, d] : dist) { if (foundF) break;
        // cycle: first step forward, then len-1 arbitrary steps back to sg
        unordered_set<KT, KH> fr; for (KT b : succF[sg]) fr.insert(b);
        for (int t = 1; t < len; t++) { unordered_set<KT, KH> nf; for (KT a : fr) for (KT b : succ[a]) nf.insert(b); fr.swap(nf); }
        if (!fr.count(sg)) continue;
        bool exitF = false; for (KT b : succF[sg]) if (co.count(b)) exitF = true;
        bool accHere = false; { const St &st = allSt[sg]; int Rm = ((1 << L) - 1) & ~st.S; accHere = true; for (int v = 0; v < L; v++) if ((Rm >> v & 1) && st.cnt[v] != 3) accHere = false; }
        if (exitF || accHere) { printf("FORWARD-BOUNDARY pumpable cycle of length %d at a state first reached after %d layers (exit %s)\n", len, d, exitF ? "forward" : "accept here"); foundF = 1; }
      }
      if (!foundF) printf("no forward-boundary pumpable cycle of length 3, 6 or 12\n");
      int found = 0;
      for (int len : {3, 6}) for (auto &[sg, d] : dist) { if (!co.count(sg)) continue;
        // states reachable from sg in exactly len steps
        unordered_set<KT, KH> fr{sg};
        for (int t = 0; t < len; t++) { unordered_set<KT, KH> nf; for (KT a : fr) for (KT b : succ[a]) nf.insert(b); fr.swap(nf); }
        if (fr.count(sg)) { printf("pumpable cycle of length %d at a state first reached after %d layers\n", len, d); if (++found >= 3) goto done; } }
      done:
      if (!found) printf("no pumpable cycle of length 3 or 6 found\n");
      return 0;
    }
    if (it != seen.end() && !wantK) {
      int i = it->second, per = k - i;
      printf("C(%d,%d,k): state sets repeat: layer count %d equals %d (period %d, %zu states)\n", A, B, k, i, per, cur.size());
      printf("solutions exist for k in:");
      for (int j = 1; j <= k; j++) if (accepted[j - 1]) printf(" %d", j);
      printf("  and for every k >= %d with k ≡ some accepted j (mod %d), j in [%d,%d)\n", i, per, i, k);
      vector<int> resid; for (int j = i; j < k; j++) if (accepted[j - 1]) resid.push_back(j);
      if (resid.empty()) printf("=> for k >= %d NO solution exists; complete answer: k in {", i);
      else printf("=> eventually periodic; accepted residues from %d: ", i);
      bool f = true; for (int j = 1; j < (resid.empty() ? i : k); j++) if (accepted[j - 1]) { printf(f ? "%d" : ", %d", j); f = false; }
      printf(resid.empty() ? "}\n" : "\n");
      return 0;
    }
    seen[ks] = k;
    fprintf(stderr, "k=%d: %zu states, solution %s\n", k, cur.size(), acc ? "YES" : "no");
    if (argc > 5 && string(argv[5]) == "patterns") { set<int> ps; for (auto &p : cur) ps.insert(p.second.S);
      printf("after %d layers: %zu prefix states; last-layer S-patterns:", k, cur.size()); for (int S : ps) { printf(" {"); for (int v = 0; v < L; v++) if (S >> v & 1) printf("%d", v); printf("}"); } printf("\n"); }
    // transition to layer k (0-based index k)
    unordered_map<KT, St, KH> nxt; parent.emplace_back();
    for (auto &[kk, st] : cur) {
      int Rz = ((1 << L) - 1) & ~st.S;
      for (int S2 : indep) {
        if (S2 & st.S) continue;   // vertical independence
        int R2 = ((1 << L) - 1) & ~S2;
        vector<int> le; for (int e = 0; e < E; e++) if ((R2 >> ledges[e].first & 1) && (R2 >> ledges[e].second & 1)) le.push_back(e);
        int vert = Rz & R2;          // vertical edges among removed cells
        vector<int> vc; for (int c = 0; c < L; c++) if (vert >> c & 1) vc.push_back(c);
        // vertical orientation is forced: layer-z cell c must end at exactly 3
        int vforce = 0; bool vok = true;
        for (int c : vc) { int base = st.cnt[c] + ((S2 >> c) & 1); if (base == 2) vforce |= 1 << c; else if (base != 3) vok = false; }
        for (int c = 0; c < L; c++) if ((Rz >> c & 1) && !(vert >> c & 1)) { if (st.cnt[c] + ((S2 >> c) & 1) != 3) vok = false; }
        if (!vok) continue;
        int nb = le.size();
        for (int o = 0; o < (1 << nb); o++) {
          // nodes 0..L-1: layer z, L..2L-1: layer z+1
          vector<int> adj(2 * L, 0); int cz[9], c2[9]; bool ok = true;
          for (int v = 0; v < L; v++) { adj[v] = st.reach[v]; cz[v] = st.cnt[v]; }
          for (int v = 0; v < L; v++) c2[v] = (R2 >> v & 1) ? __builtin_popcount(inl[v] & S2) + (st.S >> v & 1) : 0;
          for (int v = 0; v < L; v++) if ((Rz >> v & 1) && (S2 >> v & 1)) cz[v]++;      // S-neighbour above
          for (size_t t = 0; t < le.size(); t++) { auto [u, v] = ledges[le[t]]; if (o >> t & 1) swap(u, v); adj[L + u] |= 1 << (L + v); c2[u]++; }
          for (size_t t = 0; t < vc.size(); t++) { int c = vc[t];
            if (vforce >> c & 1) { adj[c] |= 1 << (L + c); cz[c]++; } else { adj[L + c] |= 1 << c; c2[c]++; } }
          for (int v = 0; v < L; v++) { if ((Rz >> v & 1) && cz[v] != 3) ok = false; if (c2[v] > 3) ok = false; }
          if (!ok) continue;
          if (!closure(adj, 2 * L)) continue;
          St ns{}; ns.S = S2;
          for (int v = 0; v < L; v++) { ns.cnt[v] = c2[v]; ns.reach[v] = (R2 >> v & 1) ? ((adj[L + v] >> L) & ((1 << L) - 1)) & R2 : 0; }
          if (nxt.emplace(key(ns), ns).second) parent.back()[key(ns)] = kk;
          if (pump) { succ[kk].push_back(key(ns)); allSt[key(ns)] = ns; if (vforce == vert) succF[kk].push_back(key(ns)); }
        }
      }
    }
    cur.swap(nxt);
    if (cur.empty()) { printf("C(%d,%d,k): no states after %d layers: no solution for any k > %d\n", A, B, k, k); break; }
  }
  printf("solutions for k <= %d:", kmax); for (int j = 1; j <= (int)accepted.size(); j++) if (accepted[j - 1]) printf(" %d", j); printf("\n");
}
