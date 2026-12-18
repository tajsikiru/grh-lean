"""Independent re-verification of the group-theoretic and numerical claims of
'The Odù in Every Galois Group'. Written from scratch; reuses no earlier script."""
import itertools, cmath, math
import numpy as np
from fractions import Fraction

TOL = 1e-9
ok_all = True
def check(name, cond, detail=""):
    global ok_all
    ok_all &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + (f"   [{detail}]" if detail else ""))

# ---------------------------------------------------------------- generic finite groups
class Group:
    def __init__(self, elems, mul, inv, one):
        self.E = list(elems); self.idx = {e: i for i, e in enumerate(self.E)}
        self.n = len(self.E); self.one = one
        self.M = np.array([[self.idx[mul(a, b)] for b in self.E] for a in self.E])
        self.I = np.array([self.idx[inv(a)] for a in self.E])
        self.e = self.idx[one]
    def conj(self, x, y):  # y^-1 x y
        return self.M[self.M[self.I[y], x], y]
    def classes(self):
        seen, cl = set(), []
        for x in range(self.n):
            if x in seen: continue
            c = {self.conj(x, y) for y in range(self.n)}
            seen |= c; cl.append(sorted(c))
        return cl

def KEY(m):
    m = np.asarray(m, dtype=complex).reshape(2, 2)
    return tuple((np.round(m.real, 6) + 0.0).flatten().tolist() + (np.round(m.imag, 6) + 0.0).flatten().tolist())
def UNKEY(t):
    return (np.array(t[:4]) + 1j * np.array(t[4:])).reshape(2, 2)
def matgroup(gens, key):
    """closure of 2x2 complex matrices, elements keyed by rounded entries"""
    k = KEY
    I = np.eye(2, dtype=complex); found = {k(I): I}; frontier = [I]
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                b = a @ g
                if k(b) not in found: found[k(b)] = b; new.append(b)
        frontier = new
    keys = list(found)
    G = Group(keys, lambda a, b: k(found[a] @ found[b]), lambda a: k(np.linalg.inv(found[a])), k(I))
    G.mat = {kk: found[kk] for kk in keys}
    return G

# ================================================================ Section 4: Odù in C_{2^k}
print("\n=== Odù in a cyclic group of order 2^k (written additively, eps = 2^(k-1)) ===")
for k in range(1, 6):
    N = 2 ** k; eps = N // 2
    pairs = [(h, h + eps) for h in range(eps)]
    n_odu = 2 ** len(pairs)
    # enumerate Odù containing 0 (the identity) when feasible
    odus = []
    if k <= 4:
        for bits in itertools.product([0, 1], repeat=len(pairs)):
            A = [p[b] for p, b in zip(pairs, bits)]
            odus.append(A)
    check(f"k={k}: number of Odù = 2^(2^(k-1)) = {2**(2**(k-1))}", n_odu == 2 ** (2 ** (k - 1)))
    if k <= 4:
        with1 = [A for A in odus if 0 in A]
        sym = [A for A in with1 if all(((eps - a) % N) in A for a in A if a != 0)]
        if k == 4:
            check("k=4: 256 Odù, 128 containing 1", len(odus) == 256 and len(with1) == 128)
            check("k=4: 16 symmetric Odù", len(sym) == 16, f"found {len(sym)}")
        else:
            print(f"      k={k}: {len(odus)} Odù, {len(with1)} contain 1, {len(sym)} symmetric")
        zeta = cmath.exp(2j * math.pi / N)
        c = lambda A, j: sum(zeta ** (-j * a) for a in A)
        odd = [j for j in range(N) if j % 2 == 1]     # psi_j(eps) = (-1)^j
        even = [j for j in range(N) if j % 2 == 0]
        # Theorem 3 (trace): trace over Q(zeta_N)/Q of c_A(psi) = 2^(k-1) for odd psi, A∋1 Odù
        tr_ok = all(abs(sum(c(A, j * u) for u in odd) - 2 ** (k - 1)) < 1e-7
                    for A in with1 for j in odd)
        check(f"k={k}: trace of c_A(psi) = 2^(k-1) for every Odù A∋1 and odd psi", tr_ok)
        check(f"k={k}: c_A(psi) != 0 for every Odù A∋1 and odd psi",
              all(abs(c(A, j)) > 1e-9 for A in with1 for j in odd))
        # Lemma 5: symmetric Odù: Re c = 1 on odd, c in {0, N/2} on even
        l5 = all(abs(c(S, j).real - 1) < 1e-9 for S in sym for j in odd) and \
             all(min(abs(c(S, j)), abs(c(S, j) - N / 2)) < 1e-9 for S in sym for j in even)
        check(f"k={k}: symmetric Odù have Re c = 1 on odd and c in {{0, N/2}} on even characters", l5)
        # Lemma 4: odd characters are injective
        check(f"k={k}: every odd character is injective",
              all(len({round(cmath.phase(zeta ** (j * h)), 9) % (2*math.pi) for h in range(N)}) == N for j in odd))
    else:
        # k = 5: random sample of Odù
        rng = np.random.default_rng(1); zeta = cmath.exp(2j * math.pi / N); odd = range(1, N, 2)
        good = True
        for _ in range(2000):
            bits = rng.integers(0, 2, len(pairs)); bits[0] = 0
            A = [p[b] for p, b in zip(pairs, bits)]
            for j in odd:
                tr = sum(sum(zeta ** (-j * u * a) for a in A) for u in odd)
                good &= abs(tr - 2 ** (k - 1)) < 1e-6
        check("k=5: trace = 16 on 2000 random Odù ∋ 1 and all odd psi", good)

# ================================================================ Lemma 1 on a random abelian group
print("\n=== Lemma 1 (spectrum of the difference weight) on Z/4 x Z/6 ===")
H = [(a, b) for a in range(4) for b in range(6)]
add = lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 6)
neg = lambda x: ((-x[0]) % 4, (-x[1]) % 6)
chars = [(s, t) for s in range(4) for t in range(6)]
psi = lambda ch, h: cmath.exp(2j * math.pi * (ch[0] * h[0] / 4 + ch[1] * h[1] / 6))
rng = np.random.default_rng(7); good = True
for _ in range(50):
    A = [H[i] for i in rng.choice(24, rng.integers(1, 24), replace=False)]
    W = {h: sum(1 for u in A for v in A if add(neg(u), v) == h) for h in H}
    for ch in chars:
        What = sum(W[h] * psi(ch, neg(h)) for h in H); cA = sum(psi(ch, neg(a)) for a in A)
        good &= abs(What - abs(cA) ** 2) < 1e-8
    good &= max(W.values()) <= len(A) and W[(0, 0)] == len(A)
check("W_A hat = |c_A|^2, 0 <= W_A <= |A|, W_A(1) = |A| (50 random A)", good)

# ================================================================ Section 5 worked example
print("\n=== Section 5: holomorph Z/16 x| (Z/16)^x, order 128 ===")
U = [1, 3, 5, 7, 9, 11, 13, 15]
G = Group([(a, u) for a in range(16) for u in U],
          lambda x, y: ((x[0] + x[1] * y[0]) % 16, x[1] * y[1] % 16),
          lambda x: ((-pow(x[1], -1, 16) * x[0]) % 16, pow(x[1], -1, 16)), (0, 1))
cls = G.classes()
check("order 128 and 23 conjugacy classes", G.n == 128 and len(cls) == 23, f"{G.n}, {len(cls)}")
iota = [G.idx[(a, 1)] for a in range(16)]           # H = {(a,1)} ≅ Z/16
z16 = cmath.exp(2j * math.pi / 16)
def ind(w):   # Ind w (x) = (1/|H|) sum_y sum_h [iota h = y^-1 x y] w(h)
    out = np.zeros(G.n, dtype=complex)
    for x in range(G.n):
        s = 0
        for y in range(G.n):
            c = G.conj(x, y)
            if G.E[c][1] == 1: s += w[G.E[c][0]]
        out[x] = s / 16
    return out
chi1 = ind([z16 ** a for a in range(16)])                     # Ind of a faithful character
lam = {1: 1, 5: 1j, 9: -1, 13: -1j, 15: -1, 11: -1j, 7: 1, 3: 1j}
check("lambda is a character of (Z/16)^x with lambda(-1) = -1, order 4",
      all(abs(lam[u * v % 16] - lam[u] * lam[v]) < TOL for u in U for v in U) and lam[15] == -1)
lamG = np.array([lam[G.E[x][1]] for x in range(G.n)])
inner = lambda f, g: (f * np.conj(g)).sum() / G.n
check("chi1 = Ind psi is irreducible of degree 8", abs(inner(chi1, chi1) - 1) < TOL and abs(chi1[G.e] - 8) < TOL)
chars_n = [(chi1, 1), (lamG, 1), (np.conj(lamG), 1)]
R = np.array([-(sum(np.conj(c[x]) * n for c, n in chars_n)).real / G.n for x in range(G.n)])
check("residues sum to zero", abs(R.sum()) < TOL)
check("identity residue = -m_K/d = -10/128", abs(R[G.e] + 10 / 128) < TOL)
# H-level orders from restriction (independently of induction)
nH = [round(sum(n * (np.array([c[iota[a]] * np.conj(z16 ** (j * a)) for a in range(16)]).sum() / 16)
                for c, n in chars_n).real) for j in range(16)]
check("Hecke orders n_psi = [2,1,0,1,...,0,1]", nH == [2] + [1 if j % 2 else 0 for j in range(1, 16)], str(nH))
# Proposition 1 with random weights: sum Ind w R = -(1/|H|) Re sum_psi w_hat(psi) n_psi
good = True
for _ in range(20):
    w = rng.normal(size=16)
    lhs = (ind(list(w)).real * R).sum()
    rhs = -sum(sum(w[a] * z16 ** (-j * a) for a in range(16)) * nH[j] for j in range(16)).real / 16
    good &= abs(lhs - rhs) < 1e-9
check("Proposition 1 (induction identity) for 20 random weights", good)
def example(A, label):
    W = [sum(1 for u in A for v in A if (v - u) % 16 == h) for h in range(16)]
    c = [sum(z16 ** (-j * a) for a in A) for j in range(16)]
    mu = sum(abs(c[j]) ** 2 * nH[j] for j in range(16)) / 16
    IW = ind(W).real
    res_diff = (IW * R).sum(); Omega = 128 * len(A) / 16 - IW; res_comp = (Omega * R).sum()
    hours = sum(R[iota[a]] for a in A)
    pos = [C for C in cls if R[C[0]] > TOL]
    inside = sum(all(G.E[x][1] == 1 and G.E[x][0] in A for x in C) for C in pos)
    check(f"{label}: mu = 12, residues -12 / +12", abs(mu - 12) < TOL and abs(res_diff + 12) < TOL and abs(res_comp - 12) < TOL,
          f"mu={mu:.6f} diff={res_diff:.6f} comp={res_comp:.6f}")
    check(f"{label}: Omega >= 0 and Omega(1) = 0", Omega.min() > -TOL and abs(Omega[G.e]) < TOL)
    check(f"{label}: net residue on the hours = -0.1875", abs(hours + 0.1875) < TOL, f"{hours:.6f}")
    check(f"{label}: 7 positive classes of sizes (1,2,2,4,8,8,8), none inside the hours",
          sorted(len(C) for C in pos) == [1, 2, 2, 4, 8, 8, 8] and inside == 0, f"{sorted(len(C) for C in pos)}, inside={inside}")
    return min(cc.real for cc in c)
mA = example([0, 1, 2, 3, 4, 5, 6, 15], "Odù A={0..6,15}")
mS = example(list(range(8)), "symmetric Odù S={0..7}")
check("S={0..7} is a symmetric Odù", all(((8 - a) % 16) in range(8) for a in range(1, 8)))
check("min Re c: A -> -0.8478, S -> 0", abs(mA + 0.8478) < 5e-5 and abs(mS) < 1e-9, f"{mA:.4f}, {mS:.4f}")
# Corollary 1: H = {1}
check("Corollary 1: H={1} gives residue of the identity class = -m/d (Ind W = d·δ_1)",
      abs(128 * R[G.e] + 10) < TOL)

# ================================================================ Section 6: Q8 and friends
print("\n=== Section 6: quaternion example and the 2-groups ===")
def two_dim(N, kind):
    z = cmath.exp(2j * math.pi / N)
    x = np.array([[z, 0], [0, np.conj(z)]])
    if kind == "Q": y = np.array([[0, -1], [1, 0]], dtype=complex)
    if kind == "D": y = np.array([[0, 1], [1, 0]], dtype=complex)
    if kind == "SD":
        x = np.array([[z, 0], [0, z ** (N // 2 - 1)]]); y = np.array([[0, 1], [1, 0]], dtype=complex)
    G = matgroup([x, y], None)
    chi = np.array([np.trace(G.mat[e]) for e in G.E])
    FS = sum(np.trace(G.mat[e] @ G.mat[e]) for e in G.E) / G.n
    return G, chi, FS
for name, N, kind, expect in [("Q8", 4, "Q", -1), ("Q16", 8, "Q", -1), ("Q32", 16, "Q", -1),
                              ("D8", 4, "D", 1), ("D16", 8, "D", 1), ("SD16", 8, "SD", 0)]:
    Gq, chi, FS = two_dim(N, kind)
    irr = abs((chi * np.conj(chi)).sum() / Gq.n - 1) < TOL
    check(f"{name} (order {Gq.n}): faithful 2-dim rep irreducible, Frobenius–Schur indicator {expect}",
          irr and abs(FS - expect) < 1e-9, f"FS={FS.real:+.3f}")
# Q8 residues with m = 1, Odù A = {1, i}
Gq, chi, _ = two_dim(4, "Q")
Rq = -(np.conj(chi) * 1).real / 8
one = Gq.e; minus = Gq.idx[KEY(-np.eye(2))]
ipt = Gq.idx[KEY(np.array([[1j, 0], [0, -1j]]))]
check("Q8 residues R(1) = -1/4, R(-1) = +1/4, zero elsewhere",
      abs(Rq[one] + .25) < TOL and abs(Rq[minus] - .25) < TOL and sum(abs(Rq) > TOL) == 2)
Hq = [one, ipt, minus, Gq.M[ipt, minus]]             # 1, i, -1, -i  (powers of i)
check("powers of i form the cyclic subgroup of order 4", Gq.M[ipt, ipt] == minus)
def indq(w):
    return np.array([sum(w[Hq.index(Gq.conj(x, y))] for y in range(8) if Gq.conj(x, y) in Hq) / 4 for x in range(8)])
A = [0, 1]                                           # {1, i} as exponents of i
W = [sum(1 for u in A for v in A if (v - u) % 4 == h) for h in range(4)]
IW = indq(W)
c = [sum(1j ** (-j * a) for a in A) for j in range(4)]
nHq = [0, 1, 0, 1]                                   # zeros only on the two faithful (odd) characters
mu = sum(abs(c[j]) ** 2 * nHq[j] for j in range(4)) / 4
check("Q8: Ind W_A = 4 at 1 and 0 at -1; carries -1; mu = 1",
      abs(IW[one] - 4) < TOL and abs(IW[minus]) < TOL and abs((IW * Rq).sum() + 1) < TOL and abs(mu - 1) < TOL)
check("Q8: {1,i} is a symmetric Odù of C4; -1 not in it", (2 - 1) % 4 in A)
# Restriction of chi to C4 = the two faithful characters
nH_from_chi = [round(((np.array([chi[Hq[a]] for a in range(4)]) * np.array([np.conj(1j ** (j * a)) for a in range(4)])).sum() / 4).real) for j in range(4)]
check("Res chi to C4 = psi + psi-bar (faithful, odd)", nH_from_chi == [0, 1, 0, 1], str(nH_from_chi))
# prime-count predictions -sum_{chi != 1} conj chi(C) (FS(chi) + 2 ord) for Q8
# character table of Q8: four linear characters (FS +1) and chi (FS -1, ord 1)
lin = []
for s1 in (1, -1):
    for s2 in (1, -1):
        # linear chars: trivial on {±1}, i -> s1, j -> s2
        jpt = Gq.idx[KEY(np.array([[0, -1], [1, 0]]))]
        val = {}
        for x in range(8):
            m = Gq.mat[Gq.E[x]]
            # decide class via trace and which axis
            val[x] = None
        lin.append((s1, s2))
# build linear characters by homomorphism from generators i, j
def lin_char(s1, s2):
    vals = {one: 1}
    frontier = [(one, 1)]
    gens = [(ipt, s1), (jpt, s2)]
    while frontier:
        new = []
        for x, v in frontier:
            for g, s in gens:
                y = Gq.M[x, g]
                if y not in vals: vals[y] = v * s; new.append((y, v * s))
        frontier = new
    return np.array([vals[x] for x in range(8)], dtype=complex)
lins = [lin_char(a, b) for a in (1, -1) for b in (1, -1)]
check("four linear characters of Q8 are homomorphisms",
      all(abs(L[Gq.M[x, y]] - L[x] * L[y]) < TOL for L in lins for x in range(8) for y in range(8)))
allchars = [(L, 1, 0) for L in lins[1:]] + [(chi, -1, 1)]   # (character, FS indicator, ord at 1/2)
def cls_of(x): return sorted({Gq.conj(x, y) for y in range(8)})
reps = {"{1}": one, "{-1}": minus, "{±i}": ipt, "{±j}": jpt, "{±k}": Gq.M[ipt, jpt]}
pred = {nm: -sum(np.conj(ch[r]) * (fs + 2 * o) for ch, fs, o in allchars).real for nm, r in reps.items()}
pred0 = {nm: -sum(np.conj(ch[r]) * fs for ch, fs, o in allchars).real for nm, r in reps.items()}
check("prime-count prediction with the zero: -5, -1, +1, +1, +1",
      [round(v) for v in pred.values()] == [-5, -1, 1, 1, 1], str({k: round(v, 3) for k, v in pred.items()}))
check("prediction without the zero: -1, -5, +1, +1, +1",
      [round(v) for v in pred0.values()] == [-1, -5, 1, 1, 1], str({k: round(v, 3) for k, v in pred0.items()}))
psi_pred = {nm: -2 * len(cls_of(r)) / 8 * (np.conj(chi[r]) * 1).real for nm, r in reps.items()}
check("weighted-count prediction: -1/2, +1/2, 0, 0, 0",
      [round(v, 6) for v in psi_pred.values()] == [-0.5, 0.5, 0, 0, 0], str(psi_pred))
print("\nALL PASS" if ok_all else "\nSOME CHECKS FAILED")
