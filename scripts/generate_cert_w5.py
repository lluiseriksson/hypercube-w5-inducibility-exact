import itertools, json, math, time
from fractions import Fraction
import numpy as np
import cvxpy as cp

t0 = time.time()
src = open("/srv/work/pc-main/c34-w4-w5-inducibility/solve_w5_exact_k38_true.py").read()
ns = {}
exec(src.split("rng = np.random.default_rng(42)")[0], ns)
N = ns["N"]; orbits = ns["orbits"]; orb_of_mask = ns["orb_of_mask"]
c_W5 = ns["c_W5"]; blocks_q4 = ns["blocks_q4"]; q3_subs = ns["q3_subs"]; W5_orb = ns["W5_orb"]
act_list = [int(x) for x in ns["act_list"]]; non_active = [int(x) for x in ns["non_active"]]
active_q3_reps = [int(x) for x in ns["active_q3_reps"]]
Z_34 = ns["Z_34"]; stab_perms = ns["stab_perms"]
M1 = ns["M1"]; F4_orbs = ns["F4_orbs"]; T_ri = ns["T_ri"]; T_i1 = ns["T_i1"]; T_i2 = ns["T_i2"]
P2b = ns["P2b"]; c2b_list = ns["c2b_list"]; case1_list = ns["case1_list"]; exact_nullspace = ns["exact_nullspace"]
q2_types = ns["q2_types"]; B2 = ns["B2"]; B3 = ns["B3"]

sol = np.load("/srv/work/pc-main/c34-w4-w5-inducibility/w5_margin_sol.npz")
tight_idx = [int(x) for x in sol["tight_idx"]]
tight_set = set(tight_idx)

def rref_float(A, tol=1e-3):
    M = A.astype(np.float64).copy()
    m, n = M.shape; r = 0
    for c in range(n):
        if r >= m: break
        piv = r + int(np.argmax(np.abs(M[r:, c])))
        if abs(M[piv, c]) < tol: continue
        M[[r, piv]] = M[[piv, r]]; M[r] /= M[r, c]
        for i in range(m):
            if i != r: M[i] -= M[i, c] * M[r]
        r += 1
    return M[:r]

def exact_reduce_basis(Z_old, Y, tol_eig=2e-5, max_den=24):
    ev, vecs = np.linalg.eigh(Y)
    z_idx = [i for i, e in enumerate(ev) if e < tol_eig]
    if not z_idx: return Z_old
    R = rref_float(vecs[:, z_idx].T, tol=1e-3)
    rat_rows = [[Fraction(0) if abs(x) < 1e-3 else Fraction(float(x)).limit_denominator(max_den) for x in row] for row in R]
    W_orth = exact_nullspace(rat_rows, Z_old.shape[1])
    Z_new = np.empty((Z_old.shape[0], W_orth.shape[1]), dtype=object)
    for i in range(Z_old.shape[0]):
        for j in range(W_orth.shape[1]):
            Z_new[i, j] = sum(int(Z_old[i, k]) * int(W_orth[k, j]) for k in range(Z_old.shape[1]))
    for j in range(Z_new.shape[1]):
        g = 0
        for i in range(Z_new.shape[0]): g = math.gcd(g, abs(int(Z_new[i, j])))
        if g > 1:
            for i in range(Z_new.shape[0]): Z_new[i, j] = int(Z_new[i, j]) // g
    return Z_new

Z4_blocks = []
for (bn, M, Z_old) in blocks_q4:
    if Z_old.shape[1] == 0: continue
    Z_new = exact_reduce_basis(Z_old, sol[f"Y4_{bn}"])
    if Z_new.shape[1] == 0: continue
    Zf = Z_new.astype(np.float64)
    Q_orth, R_qr = np.linalg.qr(Zf)
    Mp = np.einsum("ai,nab,bj->nij", Q_orth, M, Q_orth)
    Z4_blocks.append((bn, Mp, Z_new, Q_orth, R_qr))

Z34_blocks = []
for r, rep in enumerate(active_q3_reps):
    Z_old = Z_34[r]
    if Z_old.shape[1] == 0:
        Z34_blocks.append((rep, Z_old, np.zeros((Z_old.shape[0], 0)), np.zeros((0, 0))))
        continue
    Z_new = exact_reduce_basis(Z_old, sol[f"Y34_{rep}"])
    if Z_new.shape[1] == 0:
        Z34_blocks.append((rep, Z_new, np.zeros((Z_old.shape[0], 0)), np.zeros((0, 0))))
        continue
    Zf = Z_new.astype(np.float64)
    Q_orth, R_qr = np.linalg.qr(Zf)
    Z34_blocks.append((rep, Z_new, Q_orth, R_qr))

def sym_Q(Ql):
    return [sum(Q[np.ix_(p, p)] for p in stab_perms[ri]) / len(stab_perms[ri]) for ri, Q in enumerate(Ql)]
def eval_c1(f4v, Qs_s):
    sc = f4v[F4_orbs].mean(axis=1)
    for qi in range(40):
        ri = T_ri[qi]; m = ri >= 0
        if not np.any(m): continue
        idx = np.where(m)[0]; r_v = ri[idx]; a_v = T_i1[qi, idx]; b_v = T_i2[qi, idx]
        for r in range(len(active_q3_reps)):
            mr = r_v == r
            if np.any(mr): sc[idx[mr]] += (1.0 / 40.0) * Qs_s[r][a_v[mr], b_v[mr]]
    return sc
def build_sel(idxs):
    k = len(idxs)
    P_s = np.zeros((k, N))
    for r_i, si in enumerate(idxs):
        for oi in F4_orbs[si]: P_s[r_i, oi] += 0.1
    Bs_s = [np.zeros((k, Q.shape[1], Q.shape[1])) for _, _, Q, _ in Z34_blocks]
    for r_i, si in enumerate(idxs):
        for qi in range(40):
            r = int(T_ri[qi, si])
            if r >= 0 and Z34_blocks[r][2].shape[1] > 0:
                a, b = int(T_i1[qi, si]), int(T_i2[qi, si])
                perms = stab_perms[r]; w = 1.0 / (80.0 * len(perms))
                Q = Z34_blocks[r][2]
                for p in perms:
                    pa, pb = p[a], p[b]
                    Bs_s[r][r_i] += w * (np.outer(Q[pa], Q[pb]) + np.outer(Q[pb], Q[pa]))
    return P_s, Bs_s

P_eq_all, Bs_eq_all = build_sel(tight_idx)
def sym_vec(M3):
    k, d, _ = M3.shape; iu = np.triu_indices(d)
    W = np.where(iu[0] == iu[1], 1.0, 2.0)
    return M3[:, iu[0], iu[1]] * W[None, :]
cols_eq = [sym_vec(np.tensordot(P_eq_all, Mp, axes=([1],[0]))) for _, Mp, _, _, _ in Z4_blocks]
cols_eq += [sym_vec(B) for B in Bs_eq_all if B.shape[1] > 0]
A_eq_f = np.hstack(cols_eq)
indep_rows = []; basis_u = []
for i in range(A_eq_f.shape[0]):
    v = A_eq_f[i].copy()
    for u in basis_u: v -= np.dot(v, u) * u
    nrm = np.linalg.norm(v)
    if nrm > 1e-8: basis_u.append(v / nrm); indep_rows.append(i)
indep_tight_idx = [tight_idx[i] for i in indep_rows]
P_eq, Bs_eq = build_sel(indep_tight_idx)

d0 = np.load("/srv/work/pc-main/c34-w4-w5-inducibility/w5_true_proj_k38_sol.npz")
sel_other = set(int(i) for i in np.argsort(-d0["all_sc"])[:2600] if int(i) not in tight_set)

for it in range(1, 6):
    idxs_o = sorted(sel_other)
    P_o, Bs_o = build_sel(idxs_o)
    t_var = cp.Variable()
    Ys4 = [cp.Variable((Mp.shape[1], Mp.shape[1]), PSD=True) for _, Mp, _, _, _ in Z4_blocks]
    f4_e = c_W5 + sum(Mp.reshape(N, -1) @ cp.vec(Y, order="C") for (_, Mp, _, _, _), Y in zip(Z4_blocks, Ys4))
    Ys34 = [cp.Variable((Q.shape[1], Q.shape[1]), PSD=True) if Q.shape[1] > 0 else None for _, _, Q, _ in Z34_blocks]
    sos_eq = sum(B.reshape(len(indep_tight_idx), -1) @ cp.vec(Y, order="C") for B, Y in zip(Bs_eq, Ys34) if Y is not None)
    sos_o = sum(B.reshape(len(idxs_o), -1) @ cp.vec(Y, order="C") for B, Y in zip(Bs_o, Ys34) if Y is not None)
    max_A = cp.Variable(); max_nonA = cp.Variable()
    cons = [
        P_eq @ f4_e + sos_eq == 1.0 / 3.0,
        P_o @ f4_e + sos_o <= 1.0 / 3.0 - t_var,
        f4_e[act_list] <= max_A, f4_e[non_active] <= max_nonA,
        0.1 * max_A + 0.9 * max_nonA <= 1.0 / 3.0 - t_var,
        max_nonA <= 1.0 / 3.0 - t_var,
        P2b @ f4_e <= 1.0 / 3.0 - t_var,
        t_var <= 0.002,
    ]
    tr_sum = 0
    for Y in Ys4:
        cons.append(Y - 0.1 * t_var * np.eye(Y.shape[0]) >> 0); tr_sum = tr_sum + cp.trace(Y)
    for Y in Ys34:
        if Y is not None:
            cons.append(Y - 0.1 * t_var * np.eye(Y.shape[0]) >> 0); tr_sum = tr_sum + cp.trace(Y)
    prob = cp.Problem(cp.Maximize(t_var - 1e-5 * tr_sum), cons)
    prob.solve(solver=cp.CLARABEL)
    f4_v = f4_e.value
    Q34_list = [Z34_blocks[r][2] @ Ys34[r].value @ Z34_blocks[r][2].T if Ys34[r] is not None else np.zeros((Z34_blocks[r][2].shape[0], Z34_blocks[r][2].shape[0])) for r in range(len(active_q3_reps))]
    all_sc = eval_c1(f4_v, sym_Q(Q34_list))
    mask_other = np.ones(M1, dtype=bool); mask_other[tight_idx] = False
    max_other = float(all_sc[mask_other].max())
    print(f"[SDP] it={it} status={prob.status} t={t_var.value:.5f} slack={1/3-max_other:+.6f} [{time.time()-t0:.1f}s]", flush=True)
    if max_other <= 1/3 - 0.5 * t_var.value: break
    bad = np.where(mask_other)[0]; bad = bad[np.argsort(-all_sc[bad])[:400]]
    for idx in bad:
        if all_sc[idx] <= 1/3 - 0.8 * t_var.value: break
        sel_other.add(int(idx))

# Transform Y_qr -> Y_int in exact integer Z_new coordinates!
Y4_f = {}
for i, (bn, _, Z_new, Q_orth, R_qr) in enumerate(Z4_blocks):
    Rinv = np.linalg.inv(R_qr)
    Yi = Rinv @ Ys4[i].value @ Rinv.T
    Y4_f[bn] = 0.5 * (Yi + Yi.T)
Y34_f = {}
for r, (rep, Z_new, Q_orth, R_qr) in enumerate(Z34_blocks):
    if Ys34[r] is None: continue
    Rinv = np.linalg.inv(R_qr)
    Yi = Rinv @ Ys34[r].value @ Rinv.T
    Y34_f[rep] = 0.5 * (Yi + Yi.T)

min_eig_int = min(
    min(float(np.linalg.eigvalsh(Y).min()) for Y in Y4_f.values()),
    min(float(np.linalg.eigvalsh(Y).min()) for Y in Y34_f.values()),
)
print(f"Min eigenvalue in EXACT INTEGER Z_new coordinates: {min_eig_int:.6e}", flush=True)

# === NOW BUILD EXACT INTEGER / RATIONAL SYSTEM FOR ALL 27 INDEPENDENT EQUALITIES ===
# Exact integer incidences for Q4 blocks (denominator 384 for ALL Q4 blocks!)
# (0,2): weight 4 per ordered (f1,f2) out of 384 (since 4/384 = 1/96)
# (1,2): weight 1 per ordered (f1,f2) out of 384
# (2,3): weight 1 per ordered (f1,f2) out of 384
# c_W5[oi]: count out of 8 -> 48 * cnt / 384!
c_W5_cnt = [sum(1 for sub in q3_subs if sum(((m >> v) & 1) << i for i, v in enumerate(sub)) in W5_orb) for m in orbits]
pairs_02 = [(0,1,2,3), (0,2,1,3), (0,3,1,2)]
M4_exact = {}  # bn -> dict[oi -> dict[(a,b) -> int weight over 384]]
for t in (0, 1):
    d_b = [{} for _ in range(N)]
    for oi, m in enumerate(orbits):
        for v in range(16):
            if ((m >> v) & 1) != t: continue
            for a, b, c, d in pairs_02:
                f1 = (((m >> (v ^ (1<<a))) & 1) + ((m >> (v ^ (1<<b))) & 1)) + 3 * ((m >> (v ^ (1<<a) ^ (1<<b))) & 1)
                f2 = (((m >> (v ^ (1<<c))) & 1) + ((m >> (v ^ (1<<d))) & 1)) + 3 * ((m >> (v ^ (1<<c) ^ (1<<d))) & 1)
                d_b[oi][(f1, f2)] = d_b[oi].get((f1, f2), 0) + 4
                d_b[oi][(f2, f1)] = d_b[oi].get((f2, f1), 0) + 4
    M4_exact[f"02_{t}"] = d_b
for et in (0, 1, 2):
    d_b = [{} for _ in range(N)]
    for oi, m in enumerate(orbits):
        for v in range(16):
            c0 = (m >> v) & 1
            for d0 in range(4):
                u = v ^ (1 << d0); c1 = (m >> u) & 1
                if c0 == 1 and c1 == 0: continue
                if c0 + c1 != et: continue
                rem = [x for x in range(4) if x != d0]
                for i in range(3):
                    for j in range(i + 1, 3):
                        da, db = rem[i], rem[j]
                        f1 = ((m >> (v ^ (1<<da))) & 1) | (((m >> (u ^ (1<<da))) & 1) << 1)
                        f2 = ((m >> (v ^ (1<<db))) & 1) | (((m >> (u ^ (1<<db))) & 1) << 1)
                        d_b[oi][(f1, f2)] = d_b[oi].get((f1, f2), 0) + 1
                        d_b[oi][(f2, f1)] = d_b[oi].get((f2, f1), 0) + 1
    M4_exact[f"12_{et}"] = d_b
for sig in q2_types:
    d_b = [{} for _ in range(N)]
    for oi, m in enumerate(orbits):
        for r0 in range(4):
            for r1 in range(4):
                if r1 == r0: continue
                rem = [x for x in range(4) if x not in (r0, r1)]
                e0, e1 = rem[0], rem[1]
                for v in range(16):
                    vs = [v, v ^ (1<<r0), v ^ (1<<r1), v ^ (1<<r0) ^ (1<<r1)]
                    s = sum(((m >> x) & 1) << i for i, x in enumerate(vs))
                    if s != sig: continue
                    f1 = sum(((m >> (x ^ (1<<e0))) & 1) << i for i, x in enumerate(vs))
                    f2 = sum(((m >> (x ^ (1<<e1))) & 1) << i for i, x in enumerate(vs))
                    d_b[oi][(f1, f2)] = d_b[oi].get((f1, f2), 0) + 1
                    d_b[oi][(f2, f1)] = d_b[oi].get((f2, f1), 0) + 1
    M4_exact[f"23_{sig}"] = d_b

# Common exact denominator for F_5(H) (before Y denominators):
# F_5(H) = (1/10) sum_{f in 10} (48*c_W5_cnt[f] + sum Q4)/384 + (1/40) sum_{q in 40} (1/|Stab(r)|) sum_{p in Stab} Q34[p[a], p[b]]
# Note: |Stab(r)| divides 48 for EVERY Q_3 rep r!
# So 40 * 48 = 1920, and 10 * 384 = 3840 = 2 * 1920!
# Thus D_base = 3840 is an EXACT INTEGER COMMON DENOMINATOR for EVERY term of F_5(H)!!
# Specifically:
#   3840 * F_5(H) = sum_{f in 10} (48 * c_W5_cnt[f] + sum_b <M4_exact[b][f], Z_b Y_b Z_b^T>)
#                 + sum_{q in 40} (96 / |Stab(r)|) * sum_{p in Stab(r)} (Z_r Y_r Z_r^T)[p[a], p[b]]
# And exact target 3840 * (1/3) = 1280 EXACTLY!!
# Build exact INTEGER matrix A_int (27 x n_vars) and b_int (27,) such that:
#   A_int @ y = b_int   <==>   3840 * F_5(H_i) == 1280  for all 27 independent tight masks!
var_specs = []  # list of (kind, key, d, iu0, iu1, offset)
off = 0
for bn, _, Z_new, _, _ in Z4_blocks:
    d = Z_new.shape[1]; iu = np.triu_indices(d)
    var_specs.append(("Q4", bn, d, iu[0], iu[1], off, Z_new))
    off += len(iu[0])
for r, (rep, Z_new, _, _) in enumerate(Z34_blocks):
    d = Z_new.shape[1]
    if d == 0: continue
    iu = np.triu_indices(d)
    var_specs.append(("34", (r, rep), d, iu[0], iu[1], off, Z_new))
    off += len(iu[0])
n_vars = off
m_eq = len(indep_tight_idx)
print(f"Building EXACT INTEGER {m_eq} x {n_vars} linear system (target 3840/3 = 1280)...", flush=True)

# Precompute Z_new^T M4_exact[bn][oi] Z_new as exact int arrays for each oi appearing in indep_tight_idx
tight_orbs_used = sorted({int(oi) for si in indep_tight_idx for oi in F4_orbs[si]})
A_int = [[0] * n_vars for _ in range(m_eq)]
b_int = [0] * m_eq
for row_i, si in enumerate(indep_tight_idx):
    b_int[row_i] = 1280 - sum(48 * c_W5_cnt[int(oi)] for oi in F4_orbs[si])

for kind, key, d, u0, u1, base_off, Z_new in var_specs:
    Z_int = [[int(Z_new[i, j]) for j in range(d)] for i in range(Z_new.shape[0])]
    if kind == "Q4":
        Me = M4_exact[key]
        # Compute Z^T M[oi] Z for needed oi
        ZMZ = {}
        for oi in tight_orbs_used:
            mat = [[0] * d for _ in range(d)]
            for (f1, f2), w in Me[oi].items():
                z1 = Z_int[f1]; z2 = Z_int[f2]
                for i in range(d):
                    if z1[i] == 0: continue
                    wz1 = w * z1[i]
                    for j in range(d):
                        if z2[j] != 0: mat[i][j] += wz1 * z2[j]
            ZMZ[oi] = mat
        for row_i, si in enumerate(indep_tight_idx):
            for oi in F4_orbs[si]:
                mat = ZMZ[int(oi)]
                for k_v in range(len(u0)):
                    i, j = int(u0[k_v]), int(u1[k_v])
                    A_int[row_i][base_off + k_v] += mat[i][j] if i == j else (mat[i][j] + mat[j][i])
    else:
        r, rep = key
        perms = stab_perms[r]
        assert 96 % len(perms) == 0
        mult = 96 // len(perms)
        for row_i, si in enumerate(indep_tight_idx):
            for qi in range(40):
                if int(T_ri[qi, si]) != r: continue
                a, b = int(T_i1[qi, si]), int(T_i2[qi, si])
                for p in perms:
                    z1 = Z_int[p[a]]; z2 = Z_int[p[b]]
                    for k_v in range(len(u0)):
                        i, j = int(u0[k_v]), int(u1[k_v])
                        if i == j:
                            A_int[row_i][base_off + k_v] += mult * z1[i] * z2[i]
                        else:
                            A_int[row_i][base_off + k_v] += mult * (z1[i] * z2[j] + z1[j] * z2[i])

# Pack float solution y_float
y_float = np.zeros(n_vars)
for kind, key, d, u0, u1, base_off, _ in var_specs:
    Y = Y4_f[key] if kind == "Q4" else Y34_f[key[1]]
    for k_v in range(len(u0)):
        y_float[base_off + k_v] = Y[int(u0[k_v]), int(u1[k_v])]

A_np = np.array(A_int, dtype=np.float64)
b_np = np.array(b_int, dtype=np.float64)
print(f"Float residual ||A_int @ y_float - b_int||_inf = {np.max(np.abs(A_np @ y_float - b_np)):.3e}", flush=True)

# Pick 27 well-conditioned pivot columns via column-pivoted QR on A_np!
from scipy.linalg import qr as scipy_qr
_, _, piv_cols = scipy_qr(A_np, pivoting=True)
B_cols = [int(c) for c in piv_cols[:m_eq]]
AB_np = A_np[:, B_cols]
print(f"Condition number of 27x27 pivot submatrix A_B: {np.linalg.cond(AB_np):.3e}", flush=True)

# Exact rational inversion of 27x27 integer matrix A_B using Fraction Gauss-Jordan!
def invert_exact(M_int):
    n = len(M_int)
    aug = [[Fraction(M_int[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if aug[i][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = Fraction(1) / aug[c][c]
        aug[c] = [x * inv for x in aug[c]]
        for i in range(n):
            if i != c and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [aug[i][j] - f * aug[c][j] for j in range(2 * n)]
    return [row[n:] for row in aug]

AB_int = [[A_int[i][c] for c in B_cols] for i in range(m_eq)]
t_inv = time.time()
AB_inv = invert_exact(AB_int)
lcm_inv = 1
for row in AB_inv:
    for x in row: lcm_inv = math.lcm(lcm_inv, x.denominator)
print(f"EXACT 27x27 rational inverse computed in {time.time()-t_inv:.2f}s! det/lcm_den digits = {len(str(lcm_inv))}", flush=True)

# Round y_float to Fraction(round(S * x), S) and solve EXACT rational correction on B_cols!
for S_round in [100000, 1000000, 10000000]:
    y_rat = [Fraction(int(round(S_round * x)), S_round) for x in y_float]
    # Exact residual r = b_int - A_int @ y_rat
    res = [Fraction(b_int[i]) - sum(A_int[i][j] * y_rat[j] for j in range(n_vars) if A_int[i][j] != 0) for i in range(m_eq)]
    dy_B = [sum(AB_inv[i][k] * res[k] for k in range(m_eq)) for i in range(m_eq)]
    max_dy = max(abs(float(x)) for x in dy_B)
    for k, col in enumerate(B_cols):
        y_rat[col] += dy_B[k]
    # Check exact LDL^T positivity of EVERY block!!
    def check_exact_ldlt(Y_q):
        d = len(Y_q)
        L = [[Fraction(0)] * d for _ in range(d)]
        D = [Fraction(0)] * d
        for j in range(d):
            s = Y_q[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
            if s <= 0: return False, float(s), None, None
            D[j] = s; L[j][j] = Fraction(1)
            for i in range(j + 1, d):
                L[i][j] = (Y_q[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
        return True, min(float(x) for x in D), L, D

    all_pd = True
    min_piv = 1e9
    Y4_rat = {}; Y34_rat = {}
    for kind, key, d, u0, u1, base_off, _ in var_specs:
        Yq = [[Fraction(0)] * d for _ in range(d)]
        for k_v in range(len(u0)):
            i, j = int(u0[k_v]), int(u1[k_v])
            Yq[i][j] = y_rat[base_off + k_v]; Yq[j][i] = y_rat[base_off + k_v]
        ok, mp, _, _ = check_exact_ldlt(Yq)
        if not ok: all_pd = False; min_piv = min(min_piv, mp); break
        min_piv = min(min_piv, mp)
        if kind == "Q4": Y4_rat[key] = Yq
        else: Y34_rat[key[1]] = Yq
    print(f"S_round={S_round}: max|dy_B|={max_dy:.3e}, ALL_EXACT_LDLT_PD={all_pd}, min_exact_pivot={min_piv:+.3e}", flush=True)
    if all_pd:
        # NOW DO COMPLETE ZERO-FLOAT EXACT VERIFICATION OVER ALL 402 Q4, 2570 C2b, AND ALL 119,552 CASE-1 MASKS!!
        # Common integer denominator D_Y across y_rat? Check!
        D_Y = 1
        for x in y_rat: D_Y = math.lcm(D_Y, x.denominator)
        print(f"  Common exact integer denominator D_Y = {D_Y} ({len(str(D_Y))} digits)!", flush=True)
        # Convert EVERY Q4 and Q34 matrix to EXACT INTEGERS scaled by D_Y (so total denom = 3840 * D_Y, target = 1280 * D_Y)!!
        Q4_int = {}
        for bn, _, Z_new, _, _ in Z4_blocks:
            d = Z_new.shape[1]; m_f = Z_new.shape[0]
            Yi = [[int(Y4_rat[bn][i][j] * D_Y) for j in range(d)] for i in range(d)]
            Zi = [[int(Z_new[i, j]) for j in range(d)] for i in range(m_f)]
            # Q = Z @ Yi @ Z^T
            ZY = [[sum(Zi[a][k] * Yi[k][j] for k in range(d)) for j in range(d)] for a in range(m_f)]
            Q4_int[bn] = [[sum(ZY[a][k] * Zi[b][k] for k in range(d)) for b in range(m_f)] for a in range(m_f)]
        # Compute exact integer f4_384[oi] = 384 * D_Y * f4(oi)
        f4_384 = [48 * D_Y * c_W5_cnt[oi] for oi in range(N)]
        for bn, Qm in Q4_int.items():
            Me = M4_exact[bn]
            for oi in range(N):
                acc = 0
                for (a, b), w in Me[oi].items(): acc += w * Qm[a][b]
                f4_384[oi] += acc
        target = 1280 * D_Y
        # Check Case 2a!
        max_A_int = max(f4_384[oi] for oi in act_list)
        max_nonA_int = max(f4_384[oi] for oi in non_active)
        c2a_1 = 10 * max_nonA_int
        c2a_2 = max_A_int + 9 * max_nonA_int
        c2a_max_int = max(c2a_1, c2a_2)
        print(f"  EXACT Case 2a: {c2a_max_int} <= {target} ? {c2a_max_int <= target} (strict slack = {(target - c2a_max_int)/(3840*D_Y):+.6e})", flush=True)
        # Check Case 2b!
        c2b_max_int = max(sum(f4_384[oi] for oi in prof) for prof in c2b_list)
        print(f"  EXACT Case 2b: {c2b_max_int} <= {target} ? {c2b_max_int <= target} (strict slack = {(target - c2b_max_int)/(3840*D_Y):+.6e})", flush=True)
        # Precompute exact integer symmetrized Q34_sym[r] scaled by (96 // |Stab|) * D_Y so contribution is JUST sum over qi!
        Q34_sym_int = []
        for r, (rep, Z_new, _, _) in enumerate(Z34_blocks):
            m_f = Z_new.shape[0]; d = Z_new.shape[1]
            if d == 0:
                Q34_sym_int.append([[0] * m_f for _ in range(m_f)])
                continue
            Yi = [[int(Y34_rat[rep][i][j] * D_Y) for j in range(d)] for i in range(d)]
            Zi = [[int(Z_new[i, j]) for j in range(d)] for i in range(m_f)]
            ZY = [[sum(Zi[a][k] * Yi[k][j] for k in range(d)) for j in range(d)] for a in range(m_f)]
            Qraw = [[sum(ZY[a][k] * Zi[b][k] for k in range(d)) for b in range(m_f)] for a in range(m_f)]
            perms = stab_perms[r]; mult = 96 // len(perms)
            Qsym = [[0] * m_f for _ in range(m_f)]
            for a in range(m_f):
                for b in range(m_f):
                    Qsym[a][b] = mult * sum(Qraw[p[a]][p[b]] for p in perms)
            Q34_sym_int.append(Qsym)
        # EXHAUSTIVE EXACT INTEGER CHECK OVER ALL 119,552 CASE-1 MASKS!!
        t_chk = time.time()
        max_c1 = -10**100
        n_eq = 0; n_gt = 0; max_non_tight = -10**100
        for si in range(M1):
            val = sum(f4_384[int(oi)] for oi in F4_orbs[si])
            for qi in range(40):
                r = int(T_ri[qi, si])
                if r >= 0:
                    val += Q34_sym_int[r][int(T_i1[qi, si])][int(T_i2[qi, si])]
            if val > max_c1: max_c1 = val
            if val == target: n_eq += 1
            elif val > target: n_gt += 1
            else:
                if val > max_non_tight: max_non_tight = val
        print(f"  EXACT Case 1 ({M1:,} masks in {time.time()-t_chk:.1f}s):", flush=True)
        print(f"    n_gt (> 1/3)  = {n_gt}", flush=True)
        print(f"    n_eq (== 1/3) = {n_eq} (expect 265!)", flush=True)
        print(f"    max_c1 == target ? {max_c1 == target}", flush=True)
        print(f"    strict slack on ALL {M1 - n_eq:,} non-tight masks = {(target - max_non_tight)/(3840*D_Y):+.6e}", flush=True)
        if n_gt == 0 and c2a_max_int <= target and c2b_max_int <= target:
            print("\n=====================================================================", flush=True)
            print("  EXACT ZERO-GAP RATIONAL PROOF OF lambda(W_5) = 1/3 CERTIFIED!!", flush=True)
            print("  0 VIOLATIONS ACROSS ALL 2^32 COLORINGS OF Q_5 (ZERO FLOATS!!)", flush=True)
            print("=====================================================================", flush=True)
            cert = {
                "problem": "lambda(W_5) = 1/3 (exact zero-gap Q_5 flag-algebra proof)",
                "W5_mask_Q3": 7,
                "active_Q4_orbits": act_list,
                "D_base": 3840,
                "D_Y": str(D_Y),
                "S_round": S_round,
                "Z4": {bn: [[int(x) for x in row] for row in Z_new] for bn, _, Z_new, _, _ in Z4_blocks},
                "Y4_scaled_int": {bn: [[str(int(Y4_rat[bn][i][j] * D_Y)) for j in range(len(Y4_rat[bn]))] for i in range(len(Y4_rat[bn]))] for bn in Y4_rat},
                "Z34": {str(rep): [[int(x) for x in row] for row in Z_new] for rep, Z_new, _, _ in Z34_blocks if Z_new.shape[1] > 0},
                "Y34_scaled_int": {str(rep): [[str(int(Y34_rat[rep][i][j] * D_Y)) for j in range(len(Y34_rat[rep]))] for i in range(len(Y34_rat[rep]))] for rep in Y34_rat},
                "exact_stats": {
                    "n_tight_eq_one_third": n_eq,
                    "n_case1_total": M1,
                    "n_case2b_total": len(c2b_list),
                    "n_gt_one_third": n_gt,
                    "min_non_tight_slack_approx": float((target - max_non_tight) / (3840 * D_Y)),
                    "c2a_slack_approx": float((target - c2a_max_int) / (3840 * D_Y)),
                    "c2b_slack_approx": float((target - c2b_max_int) / (3840 * D_Y)),
                },
            }
            with open("/srv/work/pc-main/c34-w4-w5-inducibility/cert_w5_exact_one_third.json", "w") as f:
                json.dump(cert, f)
            print("Saved cert_w5_exact_one_third.json!", flush=True)
            break
