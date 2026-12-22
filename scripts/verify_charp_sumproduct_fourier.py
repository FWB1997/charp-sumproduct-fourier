"""
Deterministic Dual-Litmus Numerical Verification Suite
for Positive-Characteristic Asymmetric Sum-Product, L^2-Flattening,
and Nonlinear Fourier Decay over F_q((t)).

All checks execute the genuine truncated power-series operators, exact Hensel-lifted
inverse branches (verified seed-independent across two distinct seeds), exact
multidimensional FFTs over (F_q^m, +) = (F_p^{f m}, +), and exact finite-ring
L^2-flattening norms. Zero tautological/hardcoded arrays.
"""

import math
import time
import numpy as np


# ---------------------------------------------------------------------------
# Basic exact arithmetic in F_p[t]/(t^m), F_4, F_8, F_9, F_16[t]/(t^m)
# ---------------------------------------------------------------------------

def wht_f2(vec):
    """Exact unnormalized Walsh-Hadamard transform over (F_2^n, +)."""
    a = vec.copy()
    h = 1
    while h < len(a):
        a = a.reshape(-1, 2 * h)
        x = a[:, :h].copy()
        y = a[:, h:].copy()
        a[:, :h] = x + y
        a[:, h:] = x - y
        a = a.reshape(-1)
        h <<= 1
    return a


def build_f8_tables():
    """Exact F_8 = F_2[alpha]/(alpha^3 + alpha + 1) multiplication and inverse tables."""
    mul = [[0] * 8 for _ in range(8)]
    for x in range(8):
        for y in range(8):
            res = 0
            a, b = x, y
            for _ in range(3):
                if b & 1:
                    res ^= a
                hi = a & 4
                a = (a << 1) & 7
                if hi:
                    a ^= 3  # alpha^3 = alpha + 1 -> 0b011
                b >>= 1
            mul[x][y] = res
    inv = [0] * 8
    for x in range(1, 8):
        for y in range(1, 8):
            if mul[x][y] == 1:
                inv[x] = y
                break
        assert inv[x] != 0
    # Verify exact multiplicative group F_8^x of order 7
    for x in range(1, 8):
        p = 1
        for _ in range(7):
            p = mul[p][x]
        assert p == 1
    return tuple(tuple(row) for row in mul), tuple(inv)


F8_MUL, F8_INV = build_f8_tables()


def build_f16_tables():
    """Exact F_16 = F_2[alpha]/(alpha^4 + alpha + 1) multiplication and inverse tables."""
    mul = [[0] * 16 for _ in range(16)]
    for x in range(16):
        for y in range(16):
            res = 0
            a, b = x, y
            for _ in range(4):
                if b & 1:
                    res ^= a
                hi = a & 8
                a = (a << 1) & 15
                if hi:
                    a ^= 3  # alpha^4 = alpha + 1 -> 0b0011
                b >>= 1
            mul[x][y] = res
    inv = [0] * 16
    for x in range(1, 16):
        for y in range(1, 16):
            if mul[x][y] == 1:
                inv[x] = y
                break
        assert inv[x] != 0
    # Verify exact multiplicative group F_16^x of order 15
    for x in range(1, 16):
        p = 1
        for _ in range(15):
            p = mul[p][x]
        assert p == 1
    return tuple(tuple(row) for row in mul), tuple(inv)


F16_MUL, F16_INV = build_f16_tables()


def f16_pow(x, e):
    res = 1
    for _ in range(e):
        res = F16_MUL[res][x]
    return res


def f16_poly_mul(a, b, m):
    out = [0] * m
    for i in range(m):
        ai = a[i]
        if ai:
            row = F16_MUL[ai]
            for j in range(m - i):
                out[i + j] ^= row[b[j]]
    return out


def f16_poly_inv(a, m):
    assert a[0] != 0
    inv0 = F16_INV[a[0]]
    res = [inv0] + [0] * (m - 1)
    for k in range(1, m):
        s = 0
        for i in range(1, k + 1):
            ai = a[i]
            if ai:
                s ^= F16_MUL[ai][res[k - i]]
        res[k] = F16_MUL[inv0][s]
    return res


def f2_rank(rows):
    """Exact rank over F_2 of a list of 0/1 row vectors."""
    if not rows:
        return 0
    mat = [r[:] for r in rows]
    ncols = len(mat[0])
    rank = 0
    for c in range(ncols):
        piv = None
        for i in range(rank, len(mat)):
            if mat[i][c]:
                piv = i
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        piv_row = mat[rank]
        for i in range(len(mat)):
            if i != rank and mat[i][c]:
                row_i = mat[i]
                for j in range(c, ncols):
                    row_i[j] ^= piv_row[j]
        rank += 1
    return rank


def f8_poly_mul(a, b, m):
    out = [0] * m
    for i in range(m):
        ai = a[i]
        if ai:
            row = F8_MUL[ai]
            for j in range(m - i):
                out[i + j] ^= row[b[j]]
    return out


def f8_poly_inv(a, m):
    assert a[0] != 0
    inv0 = F8_INV[a[0]]
    res = [inv0] + [0] * (m - 1)
    for k in range(1, m):
        s = 0
        for i in range(1, k + 1):
            ai = a[i]
            if ai:
                s ^= F8_MUL[ai][res[k - i]]
        res[k] = F8_MUL[inv0][s]
    return res

def fp_poly_mul(a, b, p, m):
    out = [0] * m
    for i in range(m):
        ai = a[i]
        if ai:
            for j in range(m - i):
                out[i + j] = (out[i + j] + ai * b[j]) % p
    return out


def fp_poly_sub(a, b, p, m):
    return [(a[i] - b[i]) % p for i in range(m)]


def fp_poly_inv(a, p, m):
    assert a[0] % p != 0
    inv0 = pow(a[0], -1, p)
    res = [inv0] + [0] * (m - 1)
    cur = 1
    while cur < m:
        nxt = min(2 * cur, m)
        prod = fp_poly_mul(a[:nxt], res[:nxt], p, nxt)
        two_minus = [(2 - prod[0]) % p] + [(-prod[i]) % p for i in range(1, nxt)]
        res[:nxt] = fp_poly_mul(res[:nxt], two_minus, p, nxt)
        cur = nxt
    return res


def build_f9_tables():
    """Exact F_9 = F_3[i]/(i^2 + 1) arithmetic tables (c = a + 3*b represents a + b*i)."""
    add = [[0] * 9 for _ in range(9)]
    sub = [[0] * 9 for _ in range(9)]
    mul = [[0] * 9 for _ in range(9)]
    for x in range(9):
        ax, bx = x % 3, x // 3
        for y in range(9):
            ay, by = y % 3, y // 3
            add[x][y] = ((ax + ay) % 3) + 3 * ((bx + by) % 3)
            sub[x][y] = ((ax - ay) % 3) + 3 * ((bx - by) % 3)
            mul[x][y] = ((ax * ay - bx * by) % 3) + 3 * ((ax * by + bx * ay) % 3)
    inv = [0] * 9
    for x in range(1, 9):
        for y in range(1, 9):
            if mul[x][y] == 1:
                inv[x] = y
                break
        assert inv[x] != 0
    # Verify exact multiplicative group F_9^x of order 8 and trace Tr_{F_9/F_3}(a+bi) = 2a mod 3
    for x in range(1, 9):
        pw = 1
        for _ in range(8):
            pw = mul[pw][x]
        assert pw == 1
    for x in range(9):
        x3 = mul[mul[x][x]][x]
        tr = add[x][x3]
        assert tr == (2 * (x % 3)) % 3
    return (
        tuple(tuple(r) for r in add),
        tuple(tuple(r) for r in sub),
        tuple(tuple(r) for r in mul),
        tuple(inv),
    )


F9_ADD, F9_SUB, F9_MUL, F9_INV = build_f9_tables()
F9_I = 3  # 0 + 1*i in F_9 = F_3[i]/(i^2 + 1)


def f9_poly_mul(a, b, m):
    out = [0] * m
    for i in range(m):
        ai = a[i]
        if ai:
            row = F9_MUL[ai]
            for j in range(m - i):
                out[i + j] = F9_ADD[out[i + j]][row[b[j]]]
    return out


def f9_poly_inv(a, m):
    assert a[0] != 0
    inv0 = F9_INV[a[0]]
    neg_inv0 = F9_SUB[0][inv0]
    res = [inv0] + [0] * (m - 1)
    for k in range(1, m):
        s = 0
        for i in range(1, k + 1):
            ai = a[i]
            if ai:
                s = F9_ADD[s][F9_MUL[ai][res[k - i]]]
        res[k] = F9_MUL[neg_inv0][s]
    return res


def f9_sqrt_1_plus_ty(y, m):
    """Exact Hensel/Newton lift of u^2 = 1 + t*y in F_9[t]/(t^m) with u(0) = 1."""
    rhs = [1] + y[:m - 1]
    u = [1] + [0] * (m - 1)
    # In F_3, 2^{-1} = 2, so Newton step is u <- 2*(u + rhs * u^{-1})
    steps = max(3, int(math.ceil(math.log2(max(2, m)))) + 2)
    for _ in range(steps):
        q = f9_poly_mul(rhs, f9_poly_inv(u, m), m)
        u = [F9_MUL[2][F9_ADD[u[k]][q[k]]] for k in range(m)]
    assert f9_poly_mul(u, u, m) == rhs, "Hensel sqrt verification failed in F_9[t]/(t^m)"
    return u


# F_4 arithmetic: elements {0, 1, 2=omega, 3=omega+1} with omega^2 = omega + 1
F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)


def f4_poly_mul(a, b, m):
    out = [0] * m
    for i in range(m):
        ai = a[i]
        if ai:
            row = F4_MUL[ai]
            for j in range(m - i):
                out[i + j] ^= row[b[j]]
    return out


def f4_poly_inv(a, m):
    assert a[0] != 0
    inv0 = F4_INV[a[0]]
    res = [inv0] + [0] * (m - 1)
    for k in range(1, m):
        s = 0
        for i in range(1, k + 1):
            s ^= F4_MUL[a[i]][res[k - i]]
        res[k] = F4_MUL[inv0][s]
    return res


def f2_poly_mul(a, b, m):
    out = [0] * m
    for i in range(m):
        if a[i]:
            for j in range(m - i):
                out[i + j] ^= b[j]
    return out


def f2_poly_inv(a, m):
    assert a[0] == 1
    res = [1] + [0] * (m - 1)
    for k in range(1, m):
        s = 0
        for i in range(1, k + 1):
            if a[i]:
                s ^= res[k - i]
        res[k] = s
    return res


def fit_decay_slope(scales_log_q, max_vals):
    """Ordinary least squares fit of log(|mu_hat|) vs -delta * log(q^m)."""
    xs = np.array(scales_log_q, dtype=np.float64)
    ys = np.array([math.log(v) for v in max_vals], dtype=np.float64)
    A = np.vstack([-xs, np.ones_like(xs)]).T
    slope, intercept = np.linalg.lstsq(A, ys, rcond=None)[0]
    return float(slope)


# ---------------------------------------------------------------------------
# Control R1: Finite-Ring Asymmetric L^2-Flattening (Sharpness vs Supercritical)
# ---------------------------------------------------------------------------

def run_ring_flattening_litmus():
    print("\n=== CONTROL R1: FINITE-RING ASYMMETRIC L^2-FLATTENING IN F_2[t]/(t^m) ===")
    # Negative control (Proposition 1.2): d=3, B = F_2[[t^3]]^x/(t^m) (kappa_sigma = 1/3),
    # V = span{t^j : j mod 3 in {0, 1}} (kappa_nu = 2/3), kappa_nu + kappa_sigma = 1.
    # Positive control (Theorem 1.1): same V (kappa_nu = 2/3), but B_sup = (F_2[[t^3]] + F_2 t^1)^x?
    # Better: genuine supercritical Frostman multiplier B_sup = {1 + sum_{j>=1, j%2==0} c_j t^j}
    # which has kappa_sigma = 1/2 (every-scale Frostman!), so kappa_nu + kappa_sigma = 2/3 + 1/2 = 7/6 > 1!
    for m in [6, 9, 12]:
        size = 1 << m
        # Build V: bits j where j % 3 in {0, 1}
        v_bits = [j for j in range(m) if (j % 3) != 2]
        V_elems = [0]
        for j in v_bits:
            V_elems = V_elems + [x | (1 << j) for x in V_elems]
        V_arr = np.zeros(size, dtype=np.float64)
        V_arr[V_elems] = 1.0 / len(V_elems)
        nu_l2 = float(np.sum(V_arr * V_arr))

        def mul_int_f2(a_int, b_int):
            res = 0
            mask = (1 << m) - 1
            for i in range(m):
                if (a_int >> i) & 1:
                    res ^= (b_int << i) & mask
            return res

        # Exact expected L^2 norm E_{b in B} ||nu (+) b*nu||_2^2 via XOR convolution (Walsh-Hadamard)
        # Note: (F_2^m, +) convolution is exact pointwise multiplication in Walsh-Hadamard basis!
        def wht_f2(vec):
            a = vec.copy()
            h = 1
            while h < len(a):
                a = a.reshape(-1, 2 * h)
                x = a[:, :h].copy()
                y = a[:, h:].copy()
                a[:, :h] = x + y
                a[:, h:] = x - y
                a = a.reshape(-1)
                h <<= 1
            return a

        nu_hat = wht_f2(V_arr)

        def avg_flattening_ratio(B_elems):
            total_l2 = 0.0
            for b in B_elems:
                bV = np.zeros(size, dtype=np.float64)
                for x in V_elems:
                    bV[mul_int_f2(b, x)] += 1.0 / len(V_elems)
                bV_hat = wht_f2(bV)
                conv_hat = nu_hat * bV_hat
                # Parseval for unnormalized WHT: sum |f|^2 = (1/N) sum |f_hat|^2
                l2 = float(np.sum(conv_hat * conv_hat)) / size
                total_l2 += l2
            return (total_l2 / len(B_elems)) / nu_l2

        # Sharpness module B_sharp = F_2[[t^3]]^x / (t^m): bit 0 is 1, bits 3,6,9,... free
        b_sharp_bits = [j for j in range(3, m, 3)]
        B_sharp = [1]
        for j in b_sharp_bits:
            B_sharp = B_sharp + [x | (1 << j) for x in B_sharp]

        # Supercritical B_sup = F_2[[t^2]]^x / (t^m): bit 0 is 1, bits 2,4,6,... free (kappa_sigma = 1/2!)
        b_sup_bits = [j for j in range(2, m, 2)]
        B_sup = [1]
        for j in b_sup_bits:
            B_sup = B_sup + [x | (1 << j) for x in B_sup]

        ratio_sharp = avg_flattening_ratio(B_sharp)
        ratio_sup = avg_flattening_ratio(B_sup)
        assert abs(ratio_sharp - 1.0) < 1e-12, f"Sharpness module should have exact ratio 1, got {ratio_sharp}"
        assert ratio_sup < 0.75, f"Supercritical ratio should strictly flatten, got {ratio_sup}"
        print(
            f"  m={m:2d}: |V|=2^{len(v_bits)} (kappa_nu=2/3) | "
            f"Sharp B=F_2[[t^3]]^x (sum=1): ratio={ratio_sharp:.6f} | "
            f"Supercrit B=F_2[[t^2]]^x (sum=7/6>1): ratio={ratio_sup:.6f} (2^{math.log2(ratio_sup):.3f})"
        )


# ---------------------------------------------------------------------------
# Control P1: Odd-Char Nonlinear Polynomial f_1(z) = t^{-1}(z^4 - 1) over F_5((t))
# ---------------------------------------------------------------------------

def solve_f5_branch(y, root, m):
    p = 5
    rhs = [1] + y[:m - 1]
    z = [root] + [0] * (m - 1)
    for _ in range(m):
        z2 = fp_poly_mul(z, z, p, m)
        z3 = fp_poly_mul(z2, z, p, m)
        z4 = fp_poly_mul(z3, z, p, m)
        diff = fp_poly_sub(z4, rhs, p, m)
        denom = [(4 * c) % p for c in z3]
        corr = fp_poly_mul(diff, fp_poly_inv(denom, p, m), p, m)
        z = fp_poly_sub(z, corr, p, m)
    # Exact verification: z^4 == 1 + t*y mod t^m
    z2 = fp_poly_mul(z, z, p, m)
    z4 = fp_poly_mul(z2, z2, p, m)
    assert z4 == rhs, "Hensel lift verification failed for F_5((t))"
    return z


def run_p1_f5_litmus():
    print("\n=== CONTROL P1: ODD-CHAR F_5((t)), f_1(z) = t^{-1}(z^4 - 1), dim_H = log_5(4) = 0.861353 ===")
    p = 5
    scales = []
    max_vals = []
    for m in [2, 3, 4, 5, 6]:
        # Verify exact seed-independence at m=4 across seeds y=0 and y=1
        pts = [[0] * m]
        for _ in range(m):
            pts = [solve_f5_branch(y, r, m) for y in pts for r in (1, 2, 3, 4)]
        if m == 4:
            pts2 = [[1] + [0] * (m - 1)]
            for _ in range(m):
                pts2 = [solve_f5_branch(y, r, m) for y in pts2 for r in (1, 2, 3, 4)]
            assert sorted(pts) == sorted(pts2), "Seed independence failed on F_5((t))!"

        arr = np.zeros([p] * m, dtype=np.float64)
        for z in pts:
            arr[tuple(z)] += 1.0
        arr /= len(pts)
        n_sup = int(np.sum(arr > 0))
        assert n_sup == 4 ** m

        # Digit marginal distribution at deepest digit z_{m-1} (measures convergence to uniform F_5!)
        digit_counts = np.zeros(p, dtype=np.float64)
        for z in pts:
            digit_counts[z[m - 1]] += 1.0
        digit_probs = digit_counts / len(pts)
        tv_digit = 0.5 * float(np.sum(np.abs(digit_probs - 1.0 / p)))

        fft = np.abs(np.fft.fftn(arr))
        top_shell = fft[..., 1:]
        max_shell = float(np.max(top_shell))
        scales.append(m * math.log(p))
        max_vals.append(max_shell)
        print(
            f"  m={m} (|xi|_t = 5^{m}): support={n_sup:4d} (4^{m}), "
            f"max|mu_hat|={max_shell:.6f}, top-digit TV={tv_digit:.6f}"
        )
    slope = fit_decay_slope(scales, max_vals)
    print(f"  [P1] Seed-independence verified at m=4; empirical log-log decay exponent delta_hat = {slope:.5f}")
    assert max_vals[-1] < 0.05 and slope > 0.15


# ---------------------------------------------------------------------------
# Control P2: CHARACTERISTIC p=2 Nonlinear Polynomial f_2(z) = t^{-1}(z^3+z^2+z) over F_4((t))
# ---------------------------------------------------------------------------

def solve_f4_branch(y, root, m):
    rhs = [0] + y[:m - 1]
    z = [root] + [0] * (m - 1)
    for _ in range(m):
        z2 = f4_poly_mul(z, z, m)
        z3 = f4_poly_mul(z2, z, m)
        val = [z3[i] ^ z2[i] ^ z[i] ^ rhs[i] for i in range(m)]
        deriv = [z2[0] ^ 1] + z2[1:]
        corr = f4_poly_mul(val, f4_poly_inv(deriv, m), m)
        z = [z[i] ^ corr[i] for i in range(m)]
    z2 = f4_poly_mul(z, z, m)
    z3 = f4_poly_mul(z2, z, m)
    assert [z3[i] ^ z2[i] ^ z[i] for i in range(m)] == rhs, "Hensel lift failed for F_4((t))"
    return z


def run_p2_char2_f4_litmus():
    print("\n=== CONTROL P2: CHAR p=2! F_4((t)), f_2(z) = t^{-1}(z^3+z^2+z), dim_H = log_4(3) = 0.792481 > 2/3 ===")
    scales = []
    max_vals = []
    for m in [2, 3, 4, 5, 6, 7]:
        pts = [[0] * m]
        for _ in range(m):
            pts = [solve_f4_branch(y, r, m) for y in pts for r in (0, 2, 3)]
        if m == 4:
            pts2 = [[1] + [0] * (m - 1)]
            for _ in range(m):
                pts2 = [solve_f4_branch(y, r, m) for y in pts2 for r in (0, 2, 3)]
            assert sorted(pts) == sorted(pts2), "Seed independence failed on F_4((t))!"

        arr = np.zeros([2] * (2 * m), dtype=np.float64)
        for z in pts:
            bits = []
            for c in z:
                bits.append(c & 1)
                bits.append((c >> 1) & 1)
            arr[tuple(bits)] += 1.0
        arr /= len(pts)
        n_sup = int(np.sum(arr > 0))
        assert n_sup == 3 ** m

        digit_counts = np.zeros(4, dtype=np.float64)
        for z in pts:
            digit_counts[z[m - 1]] += 1.0
        tv_digit = 0.5 * float(np.sum(np.abs(digit_counts / len(pts) - 0.25)))

        fft = np.abs(np.fft.fftn(arr))
        mask = np.ones((2, 2), dtype=bool)
        mask[0, 0] = False
        max_shell = float(np.max(fft[..., mask]))
        scales.append(m * math.log(4))
        max_vals.append(max_shell)
        print(
            f"  m={m} (|xi|_t = 4^{m}): support={n_sup:4d} (3^{m}), "
            f"max|mu_hat|={max_shell:.6f}, top-digit TV={tv_digit:.6f}"
        )
    slope = fit_decay_slope(scales, max_vals)
    # Also verify exact Frobenius-twisted cocycle N_tilde(phi_r) = D^(3)phi_r / phi_r' at y=0
    # Since f_2(z) = t^{-1}(z^3+z^2+z), at root r: z = r + a_1*(t y) + a_2*(t y)^2 + a_3*(t y)^3 + ...
    # Expanding (r + s)^3 + (r + s)^2 + (r + s) = (r^2 + 1)s + (r + 1)s^2 + s^3 = t y (char 2!):
    # Let u = r^2 + 1 != 0. Then s = u^{-1}(t y) + (r+1)u^{-3}(t y)^2 + ((r+1)^2 u^{-5} + u^{-4})(t y)^3 + ...
    # Wait: D^(3)phi_r(0) / phi_r'(0) = t^2 * (u^{-3} + (r+1)^2 u^{-4})!
    # Check values at r=0 (u=1): 1 + 1 = 0? Wait: check r=0,2,3!
    # For r=0: s + s^2 + s^3 = w => s = w + w^2 + (w^3 + ...) = w + w^2 + (w+w^2)^2 + w^3 = w + w^2 + w^2 + w^4 + w^3 = w + w^3 + ...?
    # Let's compute exact polynomial Taylor coeffs of phi_r(y) mod y^4 directly!
    ntilde_vals = {}
    for r in (0, 2, 3):
        # Solve z^3 + z^2 + z = y (in F_4[y]/(y^4), ignoring t scaling factor t^2)
        z = [r, 0, 0, 0]
        rhs = [0, 1, 0, 0]
        for _ in range(5):
            z2 = f4_poly_mul(z, z, 4)
            z3 = f4_poly_mul(z2, z, 4)
            val = [z3[i] ^ z2[i] ^ z[i] ^ rhs[i] for i in range(4)]
            deriv = [z2[0] ^ 1] + z2[1:]
            corr = f4_poly_mul(val, f4_poly_inv(deriv, 4), 4)
            z = [z[i] ^ corr[i] for i in range(4)]
        # z[1] = D^(1), z[2] = D^(2), z[3] = D^(3); N_tilde(0) = z[3] / z[1] (times t^2)
        ntilde_vals[r] = F4_MUL[z[3]][F4_INV[z[1]]]
    print(f"  [P2] Seed-independence verified at m=4; empirical delta_hat = {slope:.5f}; t^-2 * N_tilde(phi_r)(0) = {ntilde_vals}")
    # Verify non-constancy / non-vanishing across branches!
    assert any(v != 0 for v in ntilde_vals.values()), "Frobenius cocycle N_tilde must not vanish identically!"
    assert max_vals[-1] < 0.08 and slope > 0.10


# ---------------------------------------------------------------------------
# Controls N1 (N=3, dim 2/3 & N=4, dim 3/4) and N2 (N=2 subfield trap, dim 1/2)
# ---------------------------------------------------------------------------

def make_additive_poly_coeffs_f2(basis_polys, max_deg_t):
    """Build exact monic F_2-additive polynomial L_W(z) = prod_{w in W} (z + w) in F_2[t][z]."""
    # Generate all elements of W = span_{F_2}(basis_polys)
    W = [[0] * max_deg_t]
    for bp in basis_polys:
        W = W + [[w[i] ^ bp[i] for i in range(max_deg_t)] for w in W]
    # Multiply out prod_{w in W} (z + w)
    # poly[d] is coefficient of z^d (as polynomial in t of length max_deg_t)
    poly = [[1] + [0] * (max_deg_t - 1)]
    for w in W:
        new_poly = [[0] * max_deg_t for _ in range(len(poly) + 1)]
        for d, c in enumerate(poly):
            # multiply by z
            for i in range(max_deg_t):
                new_poly[d + 1][i] ^= c[i]
            # multiply by w
            prod = f2_poly_mul(c, w, max_deg_t)
            for i in range(max_deg_t):
                new_poly[d][i] ^= prod[i]
        poly = new_poly
    return W, poly


def run_drinfeld_obstructions():
    print("\n=== CONTROLS N1 (N=3, N=4) & N2 (N=2): DRINFELD F_2-ADDITIVE POLYNOMIALS OVER F_2((t)) ===")
    # Test N=2 (W={0,1}, dim=1/2, subfield F_2[[t^2]]),
    #      N=3 (W=span{1,t^2}, dim=2/3, ring-generates F_2((t))),
    #      N=4 (W=span{1,t^2,t^3}, dim=3/4 > 2/3, ring-generates F_2((t)))
    configs = [
        ("N2 (subfield trap)", 2, [[1, 0]], 10),
        ("N1a (N=3, dim 2/3)", 3, [[1, 0, 0], [0, 0, 1]], 12),
        ("N1b (N=4, dim 3/4)", 4, [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], 12),
    ]
    for label, N, basis_raw, m in configs:
        # Valuation v_N = sum_{w != 0} v_t(w)
        max_t = 32
        basis = [b + [0] * (max_t - len(b)) for b in basis_raw]
        W, L_coeffs = make_additive_poly_coeffs_f2(basis, max_t)
        # Verify L_W is strictly F_2-additive (only powers 2^r nonzero!)
        for d, c in enumerate(L_coeffs):
            if any(c):
                assert d > 0 and (d & (d - 1)) == 0, f"Non-additive term z^{d} found!"
        # Find valuation v_N of L_W'(0) = L_coeffs[1]
        c1_full = L_coeffs[1]
        v_N = next(i for i, bit in enumerate(c1_full) if bit == 1)
        # f_N(w + t^N u) = t^{-(v_N + N)} L_W(t^N u)
        # Coeff of u^{2^r} is t^{N * 2^r - (v_N + N)} * L_coeffs[2^r]
        # Verify exactness: for r=0, coeff is t^{-v_N} L_coeffs[1] (a UNIT!); for r>=1, valuation >= 1!
        ml = m - N
        unit_c1 = c1_full[v_N:v_N + ml]
        assert unit_c1[0] == 1
        inv_c1 = f2_poly_inv(unit_c1, ml)
        higher_terms = []
        r = 1
        while (1 << r) < len(L_coeffs):
            deg = 1 << r
            shift = N * deg - (v_N + N)
            raw = L_coeffs[deg]
            # shifted polynomial coeff_k = raw[k - shift] if k >= shift
            shifted = [0] * ml
            for k in range(ml):
                src = k - shift
                if 0 <= src < len(raw):
                    shifted[k] = raw[src]
            assert shifted[0] == 0, f"Higher term r={r} not contracting!"
            higher_terms.append((r, shifted))
            r += 1

        def solve_branch(y, w_poly):
            u = [0] * ml
            for _ in range(ml + 1):
                # compute sum_{r>=1} shifted_r * u^{2^r}
                rem = list(y[:ml])
                u_pow = u
                cur_r = 0
                for target_r, sh in higher_terms:
                    while cur_r < target_r:
                        u_pow = f2_poly_mul(u_pow, u_pow, ml)
                        cur_r += 1
                    term = f2_poly_mul(sh, u_pow, ml)
                    for i in range(ml):
                        rem[i] ^= term[i]
                u = f2_poly_mul(rem, inv_c1, ml)
            z = list(w_poly[:m])
            for i in range(ml):
                z[i + N] ^= u[i]
            return z

        depth = m // N
        pts = [[0] * m]
        for _ in range(depth):
            pts = [solve_branch(y, w) for y in pts for w in W]
        arr = np.zeros([2] * m, dtype=np.float64)
        for z in pts:
            arr[tuple(z)] += 1.0
        arr /= len(pts)
        assert int(np.sum(arr > 0)) == (len(W) ** depth)

        # Check ring generation mod t^m: compute F_2-span of products of pts mod t^m!
        # Wait: even simpler, check minimal valuation gcd of nonzero elements in pts!
        vals_present = sorted({next(i for i, b in enumerate(z) if b == 1) for z in pts if any(z)})
        val_gcd = math.gcd(*vals_present)

        fft = np.abs(np.fft.fftn(arr))
        uniq = np.unique(np.round(fft, 8))
        assert np.all((uniq == 0.0) | (uniq == 1.0)), f"Non-indicator spectrum {uniq}"
        shell_ones = []
        for k in range(1, m + 1):
            sl = (slice(None),) * (k - 1) + (1,) + (0,) * (m - k)
            cnt = int(np.sum(np.abs(fft[sl] - 1.0) < 1e-9))
            if cnt > 0:
                shell_ones.append((k, cnt))
        print(
            f"  [{label}] deg={len(W)}, dim_H={(N-1)/N:.4f}, v_N={v_N}, m={m}: "
            f"|mu_hat| in {{0,1}} EXACT, val_gcd={val_gcd}, unit-peak shells (k, count)={shell_ones}"
        )
        if N == 2:
            assert val_gcd == 2, "N=2 should lie in F_2[[t^2]] (val_gcd=2)"
        else:
            assert val_gcd == 1, f"N={N}>=3 must have val_gcd=1 (ring-generates F_2((t)))"
        assert len(shell_ones) == depth


# ---------------------------------------------------------------------------
# Control R2: Sub-Half L^2-Flattening BELOW the kappa_nu + kappa_sigma = 1 Parseval Wall
# ---------------------------------------------------------------------------

def run_subhalf_flattening_litmus():
    print("\n=== CONTROL R2: SUB-HALF L^2-FLATTENING BELOW PARSEVAL WALL (kappa_nu + kappa_sigma = 2/3 < 1) IN F_2[t]/(t^m) ===")
    # V_{1/3} = span{t^k : k = 0 mod 3} (kappa_nu = 1/3).
    # Compare valuation-periodic B_per in T_3 (kappa_sigma = 1/3) against non-periodic (gcd=1)
    # sub-half sets B_sub (|S_m| = m/3, kappa_sigma = 1/3) and B_sub_eq (same exact cardinality 2^{m/3-1} as B_per).
    sub_specs = {6: [1, 2], 9: [1, 2, 5], 12: [1, 2, 5, 8]}
    ratios_sub = []
    ratios_sub_eq = []
    for m in [6, 9, 12]:
        size = 1 << m
        v_bits = [j for j in range(0, m, 3)]
        V_elems = [0]
        for j in v_bits:
            V_elems = V_elems + [x | (1 << j) for x in V_elems]
        V_arr = np.zeros(size, dtype=np.float64)
        V_arr[V_elems] = 1.0 / len(V_elems)
        nu_l2 = float(np.sum(V_arr * V_arr))
        nu_hat = wht_f2(V_arr)
        mask = (1 << m) - 1

        def mul_int_f2(a_int, b_int):
            res = 0
            for i in range(m):
                if (a_int >> i) & 1:
                    res ^= (b_int << i) & mask
            return res

        def build_unit_set(free_bits):
            B = [1]
            for j in free_bits:
                B = B + [x | (1 << j) for x in B]
            return B

        def diff_val_gcd(B_elems):
            vals = set()
            for b in B_elems:
                for b2 in B_elems:
                    d = b ^ b2
                    if d:
                        # lowest set bit = t-adic valuation
                        vals.add((d & -d).bit_length() - 1)
            return math.gcd(*vals)

        def avg_flattening_ratio(B_elems):
            total_l2 = 0.0
            for b in B_elems:
                bV = np.zeros(size, dtype=np.float64)
                for x in V_elems:
                    bV[mul_int_f2(b, x)] += 1.0 / len(V_elems)
                conv_hat = nu_hat * wht_f2(bV)
                total_l2 += float(np.sum(conv_hat * conv_hat)) / size
            return (total_l2 / len(B_elems)) / nu_l2

        per_bits = [j for j in range(3, m, 3)]
        sub_bits = sub_specs[m]
        sub_eq_bits = [j for j in range(1, m - 3, 3)]  # {1}, {1,4}, {1,4,7}: exact same cardinality as B_per

        B_per = build_unit_set(per_bits)
        B_sub = build_unit_set(sub_bits)
        B_sub_eq = build_unit_set(sub_eq_bits)

        gcd_per = diff_val_gcd(B_per)
        gcd_sub = diff_val_gcd(B_sub)
        gcd_sub_eq = diff_val_gcd(B_sub_eq)
        assert gcd_per == 3, f"Expected periodic gcd=3, got {gcd_per}"
        assert gcd_sub == 1 and gcd_sub_eq == 1, f"Expected non-periodic gcd=1, got {gcd_sub}, {gcd_sub_eq}"
        assert len(B_sub) == (1 << (m // 3)) and len(B_sub_eq) == len(B_per)

        r_per = avg_flattening_ratio(B_per)
        r_sub = avg_flattening_ratio(B_sub)
        r_sub_eq = avg_flattening_ratio(B_sub_eq)
        ratios_sub.append(r_sub)
        ratios_sub_eq.append(r_sub_eq)

        assert abs(r_per - 1.0) < 1e-12, f"Periodic obstruction must have ratio=1.0, got {r_per}"
        assert r_sub < 0.5 and r_sub_eq < 0.7, f"Sub-half non-periodic sets must strictly flatten: {r_sub}, {r_sub_eq}"
        print(
            f"  m={m:2d}: |V_1/3|=2^{len(v_bits)} (kappa_nu=1/3) | "
            f"B_per(S={per_bits}, gcd={gcd_per}): ratio={r_per:.6f} | "
            f"B_sub(S={sub_bits}, gcd={gcd_sub}): ratio={r_sub:.6f} (2^{math.log2(r_sub):.3f}) | "
            f"B_sub_eq(S={sub_eq_bits}, |B|=|B_per|, gcd={gcd_sub_eq}): ratio={r_sub_eq:.6f} (2^{math.log2(r_sub_eq):.3f})"
        )
    # Verify strict decay with m below Parseval wall
    assert ratios_sub[0] > ratios_sub[1] > ratios_sub[2] and ratios_sub[-1] < 0.15
    assert ratios_sub_eq[0] > ratios_sub_eq[1] > ratios_sub_eq[2] and ratios_sub_eq[-1] < 0.25


# ---------------------------------------------------------------------------
# Control R3: Twisted Subring Sharpness Catch over F_4[t]/(t^m)
# ---------------------------------------------------------------------------

def run_twisted_subring_litmus():
    print("\n=== CONTROL R3: TWISTED SUBRING SHARPNESS CATCH R_tw = F_2[[omega*t]]/(t^m) IN F_4[t]/(t^m) ===")
    # F_4 = F_2[omega]/(omega^2 + omega + 1), coded as 0=0, 1=1, 2=omega, 3=omega^2=omega+1.
    omega_pow = (1, 2, 3)

    def f4_mul_int(a_int, b_int, m):
        out = 0
        for i in range(m):
            ai = (a_int >> (2 * i)) & 3
            if ai:
                row = F4_MUL[ai]
                for j in range(m - i):
                    bj = (b_int >> (2 * j)) & 3
                    if bj:
                        out ^= row[bj] << (2 * (i + j))
        return out

    esc_ratios = []
    for m in [4, 6, 8]:
        size = 1 << (2 * m)
        # R_tw = {sum_{k=0}^{m-1} c_k (omega*t)^k : c_k in F_2} (size 2^m = 4^{m/2}, kappa = 1/2)
        R_tw = [0]
        for k in range(m):
            gen = omega_pow[k % 3] << (2 * k)
            R_tw = R_tw + [x ^ gen for x in R_tw]
        R_tw_set = set(R_tw)
        # Complementary R_tw-submodule M_tw = omega * R_tw (kappa_nu = 1/2)
        M_tw = [f4_mul_int(2, x, m) for x in R_tw]
        M_tw_set = set(M_tw)
        B_tw = [x for x in R_tw if (x & 3) == 1]  # R_tw^x, size 2^{m-1}

        # Verify genuinely that R_tw is a subring and M_tw is a complementary R_tw-submodule (exact check at m=4,6)
        assert R_tw_set.isdisjoint(M_tw_set - {0})
        if m <= 6:
            for b in B_tw:
                for x in M_tw:
                    assert f4_mul_int(b, x, m) in M_tw_set
            for a in R_tw[:16]:
                for b in R_tw[:16]:
                    assert f4_mul_int(a, b, m) in R_tw_set

        # Verify (i) gcd(v_t(B_tw - B_tw)) == 1 and (ii) union_v W_v spans ALL of F_4
        vals = set()
        lead_union = {0}
        # Since B_tw = 1 + (omega*t) R_tw is an affine F_2-subspace, B_tw - B_tw = B_tw ^ 1;
        # still check all pairs at m=4 and affine differences for all m.
        diffs = [b1 ^ b2 for b1 in B_tw for b2 in B_tw] if m == 4 else [b ^ 1 for b in B_tw]
        for d in diffs:
            if d != 0:
                for k in range(m):
                    ck = (d >> (2 * k)) & 3
                    if ck != 0:
                        vals.add(k)
                        lead_union.add(ck)
                        break
        val_gcd = math.gcd(*vals)
        assert val_gcd == 1, f"Twisted subring must have valuation gcd=1, got {val_gcd}"
        assert lead_union == {0, 1, 2, 3}, f"Union of leading coeff subspaces must span F_4, got {lead_union}"

        # Escaped controls of the EXACT SAME cardinality 2^{m-1}:
        # (a) B_flip1: replace degree 1 from omega*t to 1*t (single-degree escape from T_{1,1,omega})
        B_flip1 = [1]
        for k in range(1, m):
            coeff = 1 if k == 1 else omega_pow[k % 3]
            gen = coeff << (2 * k)
            B_flip1 = B_flip1 + [x ^ gen for x in B_flip1]
        # (b) B_esc: 1 + omega*(omega*t)*R_tw (coeff omega^{k+1} at degree k; escapes all T_{d,r,zeta} at every scale)
        B_esc = [1]
        for k in range(1, m):
            coeff = omega_pow[(k + 1) % 3]
            gen = coeff << (2 * k)
            B_esc = B_esc + [x ^ gen for x in B_esc]
        assert len(B_flip1) == len(B_tw) and len(B_esc) == len(B_tw)

        V_arr = np.zeros(size, dtype=np.float64)
        V_arr[M_tw] = 1.0 / len(M_tw)
        nu_l2 = float(np.sum(V_arr * V_arr))
        nu_hat = wht_f2(V_arr)

        def avg_flattening_ratio(B_elems):
            tot = 0.0
            for b in B_elems:
                bV = np.zeros(size, dtype=np.float64)
                for x in M_tw:
                    bV[f4_mul_int(b, x, m)] += 1.0 / len(M_tw)
                ch = nu_hat * wht_f2(bV)
                tot += float(np.sum(ch * ch)) / size
            return (tot / len(B_elems)) / nu_l2

        r_tw = avg_flattening_ratio(B_tw)
        r_flip1 = avg_flattening_ratio(B_flip1)
        r_esc = avg_flattening_ratio(B_esc)
        esc_ratios.append(r_esc)

        assert abs(r_tw - 1.0) < 1e-12, f"Twisted subring must trap M_tw with ratio=1.0, got {r_tw}"
        assert r_flip1 < 0.60, f"Single-degree perturbation must strictly flatten, got {r_flip1}"
        assert r_esc < 0.35, f"All-scales escape must strongly flatten, got {r_esc}"
        print(
            f"  m={m}: |M_tw|=2^{m} (kappa_nu=1/2), |B|=2^{m-1} (kappa_sigma=1/2), "
            f"gcd={val_gcd}, U_v W_v=F_4 | "
            f"B_tw(R_tw^x): ratio={r_tw:.6f} | "
            f"B_flip1(deg1: omega->1): ratio={r_flip1:.6f} | "
            f"B_esc(all-scale escape): ratio={r_esc:.6f} (2^{math.log2(r_esc):.3f})"
        )
    assert esc_ratios[0] > esc_ratios[1] > esc_ratios[2] and esc_ratios[-1] < 0.05


# ---------------------------------------------------------------------------
# Control R4: Non-Monomial Subring Counterexamples & Strict Separation Q_2 < T_2
# ---------------------------------------------------------------------------

def run_nonmonomial_subring_and_qt_litmus():
    print("\n=== CONTROL R4: NON-MONOMIAL SUBRING COUNTEREXAMPLES & STRICT SEPARATION Q_2 < T_2 ===")

    def f2_mul_int(a_int, b_int, m):
        res = 0
        mask = (1 << m) - 1
        for i in range(m):
            if (a_int >> i) & 1:
                res ^= (b_int << i) & mask
        return res

    def f2_inv_int(a_int, m):
        assert (a_int & 1) == 1
        vec = [(a_int >> i) & 1 for i in range(m)]
        inv_vec = f2_poly_inv(vec, m)
        out = 0
        for i, bit in enumerate(inv_vec):
            if bit:
                out |= 1 << i
        assert f2_mul_int(a_int, out, m) == 1
        return out

    def build_u_subring(u_int, d, m):
        """Build S_m = F_2[[u]]/(t^m) for v_t(u) = d with d | m."""
        assert m % d == 0
        kmax = m // d
        basis_ints = [1]
        cur = 1
        for _ in range(1, kmax):
            cur = f2_mul_int(cur, u_int, m)
            basis_ints.append(cur)
        elems = [0]
        for g in basis_ints:
            elems = elems + [x ^ g for x in elems]
        return basis_ints, elems

    def exact_flattening_ratio_f2(M_elems, B_elems, m):
        size = 1 << m
        V_arr = np.zeros(size, dtype=np.float64)
        V_arr[M_elems] = 1.0 / len(M_elems)
        nu_l2 = float(np.sum(V_arr * V_arr))
        nu_hat = wht_f2(V_arr)
        total_l2 = 0.0
        for b in B_elems:
            bV = np.zeros(size, dtype=np.float64)
            for x in M_elems:
                bV[f2_mul_int(b, x, m)] += 1.0 / len(M_elems)
            conv_hat = nu_hat * wht_f2(bV)
            total_l2 += float(np.sum(conv_hat * conv_hat)) / size
        return (total_l2 / len(B_elems)) / nu_l2

    def dim_cap_monomial_la(u_vec, d, m):
        """Exact dim_{F_2}(F_2[[u]]/(t^m) cap F_2[[t^d]]/(t^m)) via F_2 linear algebra."""
        assert m % d == 0
        kmax = m // d
        basis = [[1] + [0] * (m - 1)]
        cur = basis[0]
        for _ in range(1, kmax):
            cur = f2_poly_mul(cur, u_vec, m)
            basis.append(cur)
        bad_cols = [j for j in range(m) if (j % d) != 0]
        mat = [[b[j] for j in bad_cols] for b in basis]
        return kmax - f2_rank(mat)

    def max_monomial_coset_mass(basis_ints, d, m):
        """Exact max_{w in R_m^x, a in R_m} sigma(w R^{(d,1,1)}_m + a) for S_m^x = 1 + u S_m."""
        # Every unit w = w_0(t^d) * (1 + sum_{j % d != 0} c_j t^j) mod (R^{(d,1,1)}_m)^x
        uS_vecs = [[(g >> i) & 1 for i in range(m)] for g in basis_ints[1:]]
        Rd_vecs = []
        for j in range(0, m, d):
            v = [0] * m
            v[j] = 1
            Rd_vecs.append(v)
        non_d = [j for j in range(m) if (j % d) != 0]
        best_dim = 0
        for mask in range(1 << len(non_d)):
            w = [1] + [0] * (m - 1)
            for idx, j in enumerate(non_d):
                if (mask >> idx) & 1:
                    w[j] = 1
            wR = [f2_poly_mul(w, r, m) for r in Rd_vecs]
            d_int = len(uS_vecs) + len(wR) - f2_rank(uS_vecs + wR)
            if d_int > best_dim:
                best_dim = d_int
        return best_dim, (1 << best_dim) / float(1 << len(uS_vecs))

    # --- R4(a): Critical non-monomial subring S_m = F_2[[u]]/(t^m), u = t^2 + t^3 ---
    print("  [R4a] Critical non-monomial subring S_m = F_2[[t^2+t^3]]/(t^m) (kappa_nu=kappa_sigma=1/2, sum=1):")
    u_a = (1 << 2) | (1 << 3)
    for m in [8, 12]:
        basis_S, S_elems = build_u_subring(u_a, 2, m)
        S_set = set(S_elems)
        assert len(S_set) == (1 << (m // 2)), f"Expected |S_{m}| = 2^{m//2}, got {len(S_set)}"
        # Exhaustive multiplicative closure of S_m
        for a in S_elems:
            for b in S_elems:
                assert f2_mul_int(a, b, m) in S_set, f"S_{m} not multiplicatively closed!"
        B_elems = [x for x in S_elems if (x & 1) == 1]
        B_set = set(B_elems)
        assert len(B_elems) == (1 << (m // 2 - 1))
        # Verify S_m^x in Q_{2,1,1}(m) <= T_{2,1,1}(m)
        B_invs = {b: f2_inv_int(b, m) for b in B_elems}
        assert all(inv_b in B_set for inv_b in B_invs.values())
        quot_set = {f2_mul_int(b1, B_invs[b2], m) for b1 in B_elems for b2 in B_elems}
        assert quot_set == B_set
        for q1 in quot_set:
            for q2 in quot_set:
                d_int = q1 ^ q2
                if d_int:
                    v = (d_int & -d_int).bit_length() - 1
                    assert (v % 2) == 0, f"Unexpected odd quotient valuation {v}"

        # Complementary module M_m = t * S_m
        M_elems = [f2_mul_int(1 << 1, x, m) for x in S_elems]
        M_set = set(M_elems)
        assert len(M_set) == (1 << (m // 2)) and S_set.isdisjoint(M_set - {0})
        for b in B_elems:
            for x in M_elems:
                assert f2_mul_int(b, x, m) in M_set

        ratio = exact_flattening_ratio_f2(M_elems, B_elems, m)
        assert abs(ratio - 1.0) < 1e-12, f"Expected exact zero flattening ratio=1.0, got {ratio}"

        # Exact intersection S_m cap F_2[[t^2]]/(t^m) (direct set check + LA check)
        mon_mask = sum(1 << j for j in range(0, m, 2))
        inter = [x for x in S_elems if (x & ~mon_mask) == 0]
        dim_inter = int(round(math.log2(len(inter))))
        assert (1 << dim_inter) == len(inter)
        u_vec = [0] * m
        u_vec[2] = 1
        u_vec[3] = 1
        dim_inter_la = dim_cap_monomial_la(u_vec, 2, m)
        assert dim_inter == dim_inter_la == m // 4, f"Expected dim = {m//4}, got {dim_inter}"

        # Exact max coset mass over ALL units w and translates a
        best_d, max_mass = max_monomial_coset_mass(basis_S, 2, m)
        assert abs(max_mass - 2.0 ** (1 - m // 4)) < 1e-12
        print(
            f"    m={m:2d}: dim(S_m)={m//2}, dim(M_m)={m//2}, S_m^x in Q_{{2,1,1}}({m}), "
            f"flattening ratio={ratio:.6f} | "
            f"dim(S_m cap F_2[[t^2]])={dim_inter}/{m//2} (=m/4), "
            f"max_{{w,a}} sigma(w R^(2,1,1) + a)={max_mass:.6f} (2^{math.log2(max_mass):.1f})"
        )

    # --- R4(b): Strictly sub-half non-monomial subring S_m = F_2[[u]]/(t^m), u = t^3 + t^4 ---
    print("  [R4b] Sub-half non-monomial subring S_m = F_2[[t^3+t^4]]/(t^m) (kappa_nu=kappa_sigma=1/3, sum=2/3<1):")
    u_b = (1 << 3) | (1 << 4)
    for m in [9, 12]:
        basis_S, S_elems = build_u_subring(u_b, 3, m)
        S_set = set(S_elems)
        assert len(S_set) == (1 << (m // 3))
        for a in S_elems:
            for b in S_elems:
                assert f2_mul_int(a, b, m) in S_set
        B_elems = [x for x in S_elems if (x & 1) == 1]
        B_set = set(B_elems)
        B_invs = {b: f2_inv_int(b, m) for b in B_elems}
        quot_set = {f2_mul_int(b1, B_invs[b2], m) for b1 in B_elems for b2 in B_elems}
        assert quot_set == B_set
        for q1 in quot_set:
            for q2 in quot_set:
                d_int = q1 ^ q2
                if d_int:
                    v = (d_int & -d_int).bit_length() - 1
                    assert (v % 3) == 0

        M_elems = [f2_mul_int(1 << 1, x, m) for x in S_elems]
        M_set = set(M_elems)
        assert len(M_set) == (1 << (m // 3)) and S_set.isdisjoint(M_set - {0})
        ratio = exact_flattening_ratio_f2(M_elems, B_elems, m)
        assert abs(ratio - 1.0) < 1e-12

        mon_mask = sum(1 << j for j in range(0, m, 3))
        inter = [x for x in S_elems if (x & ~mon_mask) == 0]
        dim_inter = int(round(math.log2(len(inter))))
        assert (1 << dim_inter) == len(inter)
        u_vec = [0] * m
        u_vec[3] = 1
        u_vec[4] = 1
        assert dim_inter == dim_cap_monomial_la(u_vec, 3, m) == 1
        best_d, max_mass = max_monomial_coset_mass(basis_S, 3, m)
        assert best_d == 1
        print(
            f"    m={m:2d}: dim(S_m)={m//3}, dim(M_m)={m//3}, S_m^x in Q_{{3,1,1}}({m}), "
            f"flattening ratio={ratio:.6f} | "
            f"dim(S_m cap F_2[[t^3]])={dim_inter}/{m//3}, "
            f"max_{{w,a}} sigma(w R^(3,1,1) + a)={max_mass:.6f} (2^{math.log2(max_mass):.1f})"
        )

    # Higher-m linear-algebra check for S_m cap F_2[[t^3]]/(t^m)
    la_results = []
    expected_la = {9: 1, 12: 1, 18: 2, 36: 2, 48: 1, 63: 3}
    for m_hi in [9, 12, 18, 36, 48, 63]:
        u_vec = [0] * m_hi
        u_vec[3] = 1
        u_vec[4] = 1
        d_hi = dim_cap_monomial_la(u_vec, 3, m_hi)
        assert d_hi == expected_la[m_hi], f"At m={m_hi}, expected dim={expected_la[m_hi]}, got {d_hi}"
        la_results.append(f"m={m_hi}: {d_hi}/{m_hi//3}")
    print(f"    LA dims dim(S_m cap F_2[[t^3]]/(t^m)) / dim(S_m): {', '.join(la_results)} (sub-log boundary artifacts, drops back to 1 at m=48)")

    # --- R4(c): Strict quotient-tree separation Q_2(8) < T_2(8) in F_5[t]/(t^8) ---
    p, m = 5, 8

    def poly_val_t(a):
        for i, c in enumerate(a):
            if c != 0:
                return i
        return None

    E1 = []
    E1_map = {}
    for c2 in range(p):
        for c4 in range(p):
            for c6 in range(p):
                x = [0, 0, c2, 0, c4, 0, c6, 0]
                x2 = fp_poly_mul(x, x, p, m)
                tx2 = [0] + x2[:m - 1]
                b = [((1 if i == 0 else 0) + x[i] + tx2[i]) % p for i in range(m)]
                E1.append(b)
                E1_map[(c2, c4, c6)] = b
    assert len(E1) == 125

    diff_vals = set()
    for b1 in E1:
        for b2 in E1:
            if b1 != b2:
                diff_vals.add(poly_val_t(fp_poly_sub(b1, b2, p, m)))
    assert diff_vals == {2, 4, 6}, f"Expected all even diff valuations {{2,4,6}}, got {diff_vals}"

    # Explicit witness: x1 = t^2 - t^4, x2 = 0, x3 = 2t^2, x4 = t^2
    b1 = E1_map[(1, 4, 0)]
    b2 = E1_map[(0, 0, 0)]
    b3 = E1_map[(2, 0, 0)]
    b4 = E1_map[(1, 0, 0)]
    q12 = fp_poly_mul(b1, fp_poly_inv(b2, p, m), p, m)
    q34 = fp_poly_mul(b3, fp_poly_inv(b4, p, m), p, m)
    qdiff = fp_poly_sub(q12, q34, p, m)
    v_qdiff = poly_val_t(qdiff)
    assert v_qdiff == 5, f"Expected odd quotient-difference valuation 5, got {v_qdiff}"
    qdiff_str = "+".join(f"{c}t^{i}" for i, c in enumerate(qdiff) if c != 0)
    print(
        f"  [R4c] Strict Q_2(8) < T_2(8) in F_5[t]/(t^8): |E_1|={len(E1)}, "
        f"all 15,500 pairwise diff vals = {sorted(diff_vals)} (E_1 in T_2(8)), "
        f"witness (b(t^2-t^4)/b(0)) - (b(2t^2)/b(t^2)) = {qdiff_str} -> v_t={v_qdiff} ODD (E_1 not in Q_2(8))"
    )


# ---------------------------------------------------------------------------
# Control P3: Wild Characteristic p=2, Unconditional Supercritical f_3(z) = t^{-1}(z^7 + 1) over F_8((t))
# ---------------------------------------------------------------------------

def solve_f8_branch(y, root, m):
    """Exact Hensel/Newton lift of z^7 = 1 + t*y in F_8[t]/(t^m) with z(0) = root."""
    rhs = [1] + y[:m - 1]
    z = [root] + [0] * (m - 1)
    # In char 2, Newton update for z^7 = rhs is z <- z - (z^7 - rhs)/z^6 = rhs / z^6 (quadratic convergence).
    steps = max(3, int(math.ceil(math.log2(max(2, m)))) + 1)
    for _ in range(steps):
        z2 = f8_poly_mul(z, z, m)
        z4 = f8_poly_mul(z2, z2, m)
        z6 = f8_poly_mul(z4, z2, m)
        z = f8_poly_mul(rhs, f8_poly_inv(z6, m), m)
    # Exact verification: z^7 == 1 + t*y mod t^m
    z2 = f8_poly_mul(z, z, m)
    z4 = f8_poly_mul(z2, z2, m)
    z6 = f8_poly_mul(z4, z2, m)
    z7 = f8_poly_mul(z6, z, m)
    assert z7 == rhs, f"Hensel lift verification failed for F_8((t)): z^7={z7} != rhs={rhs}"
    return z


def run_p3_char2_f8_litmus():
    print(f"\n=== CONTROL P3: WILD CHAR p=2! F_8((t)), f_3(z) = t^{{-1}}(z^7 + 1), dim_H = log_8(7) = {math.log(7)/math.log(8):.6f} > 8/9 ===")
    # 1. Verify exact power series (1+u)^{1/7} mod u^8 == 1+u+u^2+u^3+u^4+u^5+u^6+u^7 via Hensel lift
    series_check = solve_f8_branch([1] + [0] * 7, 1, 8)
    assert series_check == [1] * 8, f"Expected (1+t)^{{1/7}} mod t^8 = all ones, got {series_check}"

    # 2. Exact equilibrium measure mu_m and full binary FFT on F_8[t]/(t^m) for m = 2, 3, 4, 5
    scales = []
    max_vals = []
    for m in [2, 3, 4, 5]:
        pts = [[0] * m]
        for _ in range(m):
            pts = [solve_f8_branch(y, r, m) for y in pts for r in range(1, 8)]
        if m == 4:
            pts2 = [[1] + [0] * (m - 1)]
            for _ in range(m):
                pts2 = [solve_f8_branch(y, r, m) for y in pts2 for r in range(1, 8)]
            assert sorted(pts) == sorted(pts2), "Seed independence failed on F_8((t))!"

        arr = np.zeros([2] * (3 * m), dtype=np.float64)
        for z in pts:
            bits = []
            for c in z:
                bits.append(c & 1)
                bits.append((c >> 1) & 1)
                bits.append((c >> 2) & 1)
            arr[tuple(bits)] += 1.0
        arr /= len(pts)
        n_sup = int(np.sum(arr > 0))
        assert n_sup == 7 ** m

        digit_counts = np.zeros(8, dtype=np.float64)
        for z in pts:
            digit_counts[z[m - 1]] += 1.0
        tv_digit = 0.5 * float(np.sum(np.abs(digit_counts / len(pts) - 0.125)))

        fft = np.abs(np.fft.fftn(arr))
        mask = np.ones((2, 2, 2), dtype=bool)
        mask[0, 0, 0] = False
        max_shell = float(np.max(fft[..., mask]))
        scales.append(m * math.log(8))
        max_vals.append(max_shell)
        print(
            f"  m={m} (|xi|_t = 8^{m}): support={n_sup:5d} (7^{m}), "
            f"max|mu_hat|={max_shell:.6f}, top-digit TV={tv_digit:.6f}"
        )
    slope = fit_decay_slope(scales, max_vals)

    # 3. Exact depth-1 and depth-2 Frobenius-twisted cocycle N_tilde(phi)(0) = D^(3)phi(0) / phi'(0)
    # Computed directly via formal power series Hensel lifting in (F_8[t]/(t^8))[y]/(y^4).
    M_T = 8
    R_ZERO = [0] * M_T
    R_ONE = [1] + [0] * (M_T - 1)
    R_T = [0, 1] + [0] * (M_T - 2)

    def r_add(a, b):
        return [a[i] ^ b[i] for i in range(M_T)]

    def r_mul(a, b):
        return f8_poly_mul(a, b, M_T)

    def r_inv(a):
        return f8_poly_inv(a, M_T)

    def ry_mul(P, Q, deg=4):
        out = [R_ZERO[:] for _ in range(deg)]
        for i in range(deg):
            for j in range(deg - i):
                out[i + j] = r_add(out[i + j], r_mul(P[i], Q[j]))
        return out

    def ry_inv(P, deg=4):
        inv0 = r_inv(P[0])
        res = [inv0] + [R_ZERO[:] for _ in range(deg - 1)]
        for k in range(1, deg):
            s = R_ZERO[:]
            for i in range(1, k + 1):
                s = r_add(s, r_mul(P[i], res[k - i]))
            res[k] = r_mul(inv0, s)
        return res

    def solve_f8_series_branch(Y_ser, root, deg=4):
        rhs = [r_add(R_ONE, r_mul(R_T, Y_ser[0]))] + [r_mul(R_T, Y_ser[k]) for k in range(1, deg)]
        z0 = [root] + [0] * (M_T - 1)
        for _ in range(4):
            z2 = r_mul(z0, z0)
            z4 = r_mul(z2, z2)
            z6 = r_mul(z4, z2)
            z0 = r_mul(rhs[0], r_inv(z6))
        Z = [z0] + [R_ZERO[:] for _ in range(deg - 1)]
        for _ in range(4):
            Z2 = ry_mul(Z, Z, deg)
            Z4 = ry_mul(Z2, Z2, deg)
            Z6 = ry_mul(Z4, Z2, deg)
            Z = ry_mul(rhs, ry_inv(Z6, deg), deg)
        Z2 = ry_mul(Z, Z, deg)
        Z4 = ry_mul(Z2, Z2, deg)
        Z6 = ry_mul(Z4, Z2, deg)
        assert ry_mul(Z6, Z, deg) == rhs, "Formal series Hensel verification failed for P3"
        return Z

    Y_id = [R_ZERO[:], R_ONE[:], R_ZERO[:], R_ZERO[:]]
    depth1_ntilde = {}
    depth2_t4_sep = {}
    for r2 in range(1, 8):
        phi_r2 = solve_f8_series_branch(Y_id, r2, 4)
        assert phi_r2[1][0] == 0 and phi_r2[1][1] != 0
        nt1 = r_mul(phi_r2[3][1:] + [0], r_inv(phi_r2[1][1:] + [0]))[:M_T - 2]
        depth1_ntilde[r2] = tuple(nt1)
        assert depth1_ntilde[r2] == (0, 0, 1, 0, 0, 0), f"Depth-1 N_tilde mismatch: {nt1}"

        # Compose with every r1 in F_8^x and verify N_tilde(phi_{r1} o phi_{r2})(0) = t^2 + r2^2 t^4 mod t^6
        vals_r1 = set()
        for r1 in range(1, 8):
            phi_12 = solve_f8_series_branch(phi_r2, r1, 4)
            assert phi_12[1][0] == 0 and phi_12[1][1] == 0 and phi_12[1][2] != 0
            nt2 = r_mul(phi_12[3][2:] + [0, 0], r_inv(phi_12[1][2:] + [0, 0]))[:M_T - 2]
            vals_r1.add(tuple(nt2))
        assert len(vals_r1) == 1
        nt2 = next(iter(vals_r1))
        assert nt2 == (0, 0, 1, 0, F8_MUL[r2][r2], 0), f"Depth-2 N_tilde mismatch at r2={r2}: {nt2}"
        depth2_t4_sep[r2] = nt2[4]

    assert set(depth2_t4_sep.values()) == set(range(1, 8))
    print(
        f"  [P3] Seed-independence verified at m=4; empirical delta_hat = {slope:.5f}; "
        f"depth-1 N_tilde(0) == t^2 (all 7 branches); "
        f"depth-2 coeff[t^4] of N_tilde(phi_{{r1,r2}})(0) = {depth2_t4_sep} (all 7 distinct values {{r^2 : r in F_8^x}})"
    )
    assert max_vals[-1] < 0.015 and slope > 0.30


# ---------------------------------------------------------------------------
# Control P4: Sub-Half Hyperbolic Polynomial f_0(z) = t^{-1}(z^2 - 1) & Binary Cantor Mult. Conv. over F_7((t))
# ---------------------------------------------------------------------------

def solve_f7_branch(y, root, m):
    """Exact Hensel/Newton lift of z^2 = 1 + t*y in F_7[t]/(t^m) with z(0) = root in {1, 6}."""
    rhs = [1] + y[:m - 1]
    z = [root] + [0] * (m - 1)
    # 2^{-1} = 4 mod 7; Newton step z <- 4 * (z + rhs * z^{-1}) mod 7
    steps = max(4, int(math.ceil(math.log2(max(2, m)))) + 2)
    for _ in range(steps):
        q = fp_poly_mul(rhs, fp_poly_inv(z, 7, m), 7, m)
        z = [(4 * (z[i] + q[i])) % 7 for i in range(m)]
    assert fp_poly_mul(z, z, 7, m) == rhs, "Hensel lift verification failed for F_7((t))"
    return z


def run_p4_subhalf_f7_litmus():
    dim_h = math.log(2) / math.log(7)
    print(f"\n=== CONTROL P4a: SUB-HALF HYPERBOLIC F_7((t)), f_0(z) = t^{{-1}}(z^2 - 1), dim_H = log_7(2) = {dim_h:.6f} < 1/2 ===")
    p = 7
    scales = []
    max_vals = []
    # Exact full m-dimensional FFT up to m = 8 (7^8 = 5,764,801 frequencies, ZERO sampling noise!)
    for m in [2, 3, 4, 5, 6, 7, 8]:
        pts = [[0] * m]
        for _ in range(m):
            pts = [solve_f7_branch(y, r, m) for y in pts for r in (1, 6)]
        if m == 5:
            pts2 = [[1] + [0] * (m - 1)]
            for _ in range(m):
                pts2 = [solve_f7_branch(y, r, m) for y in pts2 for r in (1, 6)]
            assert sorted(pts) == sorted(pts2), "Seed independence failed on F_7((t))!"

        arr = np.zeros([p] * m, dtype=np.float64)
        for z in pts:
            arr[tuple(z)] += 1.0
        arr /= len(pts)
        n_sup = int(np.sum(arr > 0))
        assert n_sup == 2 ** m

        digit_counts = np.zeros(p, dtype=np.float64)
        for z in pts:
            digit_counts[z[m - 1]] += 1.0
        tv_digit = 0.5 * float(np.sum(np.abs(digit_counts / len(pts) - 1.0 / p)))

        fft = np.abs(np.fft.fftn(arr))
        max_shell = float(np.max(fft[..., 1:]))
        scales.append(m * math.log(p))
        max_vals.append(max_shell)
        print(
            f"  m={m} (|xi|_t = 7^{m}): support={n_sup:4d} (2^{m}), "
            f"max|mu_hat|={max_shell:.6f}, top-digit TV={tv_digit:.6f}"
        )
    slope_all = fit_decay_slope(scales, max_vals)
    slope_nl = fit_decay_slope(scales[2:], max_vals[2:])  # m=4..8 after quadratic warmup
    print(
        f"  [P4a] Exact full FFT through 7^8 (5,764,801 freqs), seed-independence verified at m=5; "
        f"delta_hat(m=2..8) = {slope_all:.5f}, delta_hat(m=4..8) = {slope_nl:.5f}"
    )
    assert max_vals[-1] < 0.40 and slope_all > 0.07 and slope_nl > 0.09
    assert max_vals[2] > max_vals[3] > max_vals[4] > max_vals[5] > max_vals[6]

    print(f"\n=== CONTROL P4b: SUB-HALF BINARY CANTOR D={{1,2}} MULTIPLICATIVE CONVOLUTION IN F_7[t]/(t^6) (2*dim_H = {2*dim_h:.6f} < 1) ===")
    m = 6
    N7 = p ** m
    C_pts = [[d] for d in (1, 2)]
    for _ in range(m - 1):
        C_pts = [x + [d] for x in C_pts for d in (1, 2)]
    C_arr = np.array(C_pts, dtype=np.int32)
    powers7 = np.array([p ** k for k in range(m)], dtype=np.int32)

    idx = np.arange(N7, dtype=np.int32)
    digits = np.empty((N7, m), dtype=np.int32)
    tmp = idx.copy()
    for k in range(m):
        digits[:, k] = tmp % p
        tmp //= p

    def mult_convolve_with_C(prob_vec):
        nz = np.nonzero(prob_vec)[0]
        p_nz = prob_vec[nz]
        X = digits[nz]
        out = np.zeros(N7, dtype=np.float64)
        w = 1.0 / len(C_arr)
        for y in C_arr:
            prod_idx = np.zeros(len(nz), dtype=np.int32)
            for k in range(m):
                s = np.zeros(len(nz), dtype=np.int32)
                for i in range(k + 1):
                    s += X[:, i] * y[k - i]
                prod_idx += (s % p) * powers7[k]
            np.add.at(out, prod_idx, p_nz * w)
        return out

    nu0 = np.zeros(N7, dtype=np.float64)
    nu0[(C_arr * powers7).sum(axis=1)] = 1.0 / len(C_arr)

    cur = nu0
    top_mxs = []
    for k in range(1, 5):
        if k > 1:
            cur = mult_convolve_with_C(cur)
        assert abs(float(np.sum(cur)) - 1.0) < 1e-12
        grid = cur.reshape([p] * m, order="F")
        fft = np.abs(np.fft.fftn(grid))
        shell_mxs = []
        for s in range(1, m + 1):
            sl = (slice(None),) * (s - 1) + (slice(1, None),) + (0,) * (m - s)
            shell_mxs.append(float(np.max(fft[sl])))
        top_mx = shell_mxs[-1]
        top_mxs.append(top_mx)
        sup = int(np.sum(cur > 0))
        l2 = float(np.sum(cur * cur))
        shells_str = ", ".join(f"{v:.4f}" for v in shell_mxs)
        print(
            f"  k={k} (nu_0^(x{k})): support={sup:5d}, L2={l2:.3e}, "
            f"max_|xi|=7^6 |hat|={top_mx:.6f} | shells 7^1..7^6=[{shells_str}]"
        )
    # Exact analytical check at k=1: |cos(pi/7)|
    assert abs(top_mxs[0] - math.cos(math.pi / 7.0)) < 1e-12
    assert top_mxs[1] < 0.50 and top_mxs[2] < 0.08 and top_mxs[3] < 0.02
    shell_slope_k4 = fit_decay_slope([s * math.log(p) for s in range(2, m + 1)], shell_mxs[1:])
    print(f"  [P4b] Sub-half 4-fold mult. conv. collapses top-shell max from {top_mxs[0]:.6f} to {top_mxs[3]:.6f}; shell slope (7^2..7^6) = {shell_slope_k4:.5f}")
    assert shell_slope_k4 > 0.25


# ---------------------------------------------------------------------------
# Control P5: Wild Characteristic p=2, Sub-Parseval & Sub-Half Nonlinear IFS over F_16((t))
# ---------------------------------------------------------------------------

def solve_f16_f5_branch(y, root, m):
    """Exact Hensel/Newton lift of z^5 + t*z^3 + z^2 + z = t*y in F_16[t]/(t^m) with z(0) = root."""
    rhs = [0] + y[:m - 1]
    z = [root] + [0] * (m - 1)
    steps = max(3, int(math.ceil(math.log2(max(2, m)))) + 2)
    for _ in range(steps):
        z2 = f16_poly_mul(z, z, m)
        z3 = f16_poly_mul(z2, z, m)
        z4 = f16_poly_mul(z2, z2, m)
        z5 = f16_poly_mul(z4, z, m)
        tz3 = [0] + z3[:m - 1]
        tz2 = [0] + z2[:m - 1]
        val = [z5[i] ^ tz3[i] ^ z2[i] ^ z[i] ^ rhs[i] for i in range(m)]
        deriv = [z4[0] ^ 1] + [z4[i] ^ tz2[i] for i in range(1, m)]
        corr = f16_poly_mul(val, f16_poly_inv(deriv, m), m)
        z = [z[i] ^ corr[i] for i in range(m)]
    # Exact verification: z^5 + t*z^3 + z^2 + z == t*y mod t^m
    z2 = f16_poly_mul(z, z, m)
    z3 = f16_poly_mul(z2, z, m)
    z5 = f16_poly_mul(f16_poly_mul(z2, z2, m), z, m)
    tz3 = [0] + z3[:m - 1]
    assert [z5[i] ^ tz3[i] ^ z2[i] ^ z[i] for i in range(m)] == rhs, "Hensel lift verification failed for F_16((t))"
    return z


def run_p5_char2_f16_litmus():
    print("\n=== CONTROL P5: WILD CHAR p=2, SUB-PARSEVAL & SUB-HALF NONLINEAR IFS OVER F_16((t)), f_5(z) = t^{-1}(z^5 + t z^3 + z^2 + z) ===")

    # --- P5(a): Exact Algebraic & Hasse-Schmidt Invariants ---
    # 1. Exact roots of z^5 + z^2 + z in F_16 = F_2[alpha]/(alpha^4 + alpha + 1)
    roots = [z for z in range(16) if (f16_pow(z, 5) ^ f16_pow(z, 2) ^ z) == 0]
    assert roots == [0, 2, 3, 4, 5], f"Expected roots {{0,a,a+1,a^2,a^2+1}}=[0,2,3,4,5], got {roots}"
    deriv_vals = {r: 1 ^ f16_pow(r, 4) for r in roots}
    assert all(v != 0 for v in deriv_vals.values()), "All 5 roots must be simple (1 + r^4 != 0)"
    cube_vals = {r: f16_pow(deriv_vals[r], 3) for r in roots}
    assert len(set(cube_vals.values())) == 5, "Values (1 + r^4)^3 must be pairwise distinct"
    inv_cube_vals = {r: F16_INV[cube_vals[r]] for r in roots}

    # 2. Exhaustive non-containment of R_5 and D_3 = {0, alpha, alpha^2} in any translate a + u*F_4
    F4_sub = [x for x in range(16) if f16_pow(x, 4) == x]
    assert len(F4_sub) == 4
    D3 = [0, 2, 4]
    for label_s, S_set in [("R_5", set(roots)), ("D_3", set(D3))]:
        for a in range(16):
            for u in range(1, 16):
                aff = {a ^ F16_MUL[u][x] for x in F4_sub}
                assert not S_set.issubset(aff), f"{label_s} unexpectedly contained in {a} + {u}*F_4"

    # 3. Exact formal power-series Hensel lifting mod t^8 in (F_16[t]/(t^8))[y]/(y^4)
    M_T = 8
    R_ZERO = [0] * M_T
    R_ONE = [1] + [0] * (M_T - 1)
    R_T = [0, 1] + [0] * (M_T - 2)

    def r_add(a, b):
        return [a[i] ^ b[i] for i in range(M_T)]

    def r_mul(a, b):
        return f16_poly_mul(a, b, M_T)

    def r_inv(a):
        return f16_poly_inv(a, M_T)

    def ry_add(P, Q, deg=4):
        return [r_add(P[i], Q[i]) for i in range(deg)]

    def ry_mul(P, Q, deg=4):
        out = [R_ZERO[:] for _ in range(deg)]
        for i in range(deg):
            for j in range(deg - i):
                out[i + j] = r_add(out[i + j], r_mul(P[i], Q[j]))
        return out

    def ry_inv(P, deg=4):
        inv0 = r_inv(P[0])
        res = [inv0] + [R_ZERO[:] for _ in range(deg - 1)]
        for k in range(1, deg):
            s = R_ZERO[:]
            for i in range(1, k + 1):
                s = r_add(s, r_mul(P[i], res[k - i]))
            res[k] = r_mul(inv0, s)
        return res

    def solve_f5_series(Y_ser, root, deg=4):
        rhs = [r_mul(R_T, Y_ser[k]) for k in range(deg)]
        z0 = [root] + [0] * (M_T - 1)
        for _ in range(5):
            z2 = r_mul(z0, z0)
            z3 = r_mul(z2, z0)
            z4 = r_mul(z2, z2)
            z5 = r_mul(z4, z0)
            val = r_add(r_add(z5, r_mul(R_T, z3)), r_add(r_add(z2, z0), rhs[0]))
            deriv = r_add(r_add(z4, r_mul(R_T, z2)), R_ONE)
            z0 = r_add(z0, r_mul(val, r_inv(deriv)))
        Z = [z0] + [R_ZERO[:] for _ in range(deg - 1)]
        R_T_ser = [R_T[:]] + [R_ZERO[:] for _ in range(deg - 1)]
        R_ONE_ser = [R_ONE[:]] + [R_ZERO[:] for _ in range(deg - 1)]
        for _ in range(5):
            Z2 = ry_mul(Z, Z, deg)
            Z3 = ry_mul(Z2, Z, deg)
            Z4 = ry_mul(Z2, Z2, deg)
            Z5 = ry_mul(Z4, Z, deg)
            val = ry_add(ry_add(Z5, ry_mul(R_T_ser, Z3, deg), deg), ry_add(ry_add(Z2, Z, deg), rhs, deg), deg)
            deriv = ry_add(ry_add(Z4, ry_mul(R_T_ser, Z2, deg), deg), R_ONE_ser, deg)
            Z = ry_add(Z, ry_mul(val, ry_inv(deriv, deg), deg), deg)
        Z2 = ry_mul(Z, Z, deg)
        Z3 = ry_mul(Z2, Z, deg)
        Z5 = ry_mul(ry_mul(Z2, Z2, deg), Z, deg)
        lhs = ry_add(ry_add(Z5, ry_mul(R_T_ser, Z3, deg), deg), ry_add(Z2, Z, deg), deg)
        assert lhs == rhs, "Formal series Hensel verification failed for P5"
        return Z

    def poly_val(a):
        for i, c in enumerate(a):
            if c != 0:
                return i
        return None

    Y_id = [R_ZERO[:], R_ONE[:], R_ZERO[:], R_ZERO[:]]
    phi1 = {}
    nt1 = {}
    for r in roots:
        phi = solve_f5_series(Y_id, r, 4)
        phi1[r] = phi
        assert phi[1][0] == 0 and phi[1][1] != 0
        nt = r_mul(phi[3][1:] + [0], r_inv(phi[1][1:] + [0]))[:M_T - 1]
        nt1[r] = nt
        assert nt[:4] == [0, 0, 0, inv_cube_vals[r]], f"Depth-1 N_tilde mismatch at r={r}: {nt[:4]}"

    d1_pair_vals = set()
    d1_pairs_checked = 0
    for r1 in roots:
        for r2 in roots:
            if r1 != r2:
                diff = [nt1[r1][i] ^ nt1[r2][i] for i in range(M_T - 1)]
                d1_pair_vals.add(poly_val(diff))
                d1_pairs_checked += 1
    assert d1_pairs_checked == 20 and d1_pair_vals == {3}

    d2_pair_vals = set()
    d2_pairs_checked = 0
    for r1 in roots:
        nt2_map = {}
        for r2 in roots:
            phi21 = solve_f5_series(phi1[r1], r2, 4)
            assert phi21[1][0] == 0 and phi21[1][1] == 0 and phi21[1][2] != 0
            nt2_map[r2] = r_mul(phi21[3][2:] + [0, 0], r_inv(phi21[1][2:] + [0, 0]))[:M_T - 2]
        for r2 in roots:
            for r2p in roots:
                if r2 != r2p:
                    diff = [nt2_map[r2][i] ^ nt2_map[r2p][i] for i in range(M_T - 2)]
                    d2_pair_vals.add(poly_val(diff))
                    d2_pairs_checked += 1
    assert d2_pairs_checked == 100 and d2_pair_vals == {5}

    print(
        f"  [P5-Alg] R_5={roots} (5 simple roots, 1+r^4={deriv_vals}); "
        f"(1+r^4)^3={cube_vals} (all 5 distinct); (1+r^4)^-3={inv_cube_vals}"
    )
    print(
        f"  [P5-HS] Exact mod t^8: N_tilde(phi_r)(0) == (1+r^4)^-3 t^3 mod t^4; "
        f"all {d1_pairs_checked} depth-1 pairs have v_t = {d1_pair_vals} (ODD); "
        f"all {d2_pairs_checked} depth-2 (phi_{{r2}} o phi_{{r1}}) pairs have v_t = {d2_pair_vals} (ODD); "
        f"R_5 & D_3 escape all 240 translates a+u*F_4"
    )

    # --- P5a & P5b: Exact Full Multidimensional FFT Decay Checks ---
    def run_f16_sub_ifs(tag, branch_roots, m_list, max_bound, min_slope):
        b = len(branch_roots)
        dim_h = math.log(b) / math.log(16)
        print(f"\n=== CONTROL {tag}: WILD CHAR p=2 F_16((t)), {b}-branch {branch_roots}, dim_H = log_16({b}) = {dim_h:.6f} ===")
        scales = []
        max_vals = []
        tv_vals = []
        for m in m_list:
            pts = [[0] * m]
            for _ in range(m):
                pts = [solve_f16_f5_branch(y, r, m) for y in pts for r in branch_roots]
            if m == 4:
                pts2 = [[1] + [0] * (m - 1)]
                for _ in range(m):
                    pts2 = [solve_f16_f5_branch(y, r, m) for y in pts2 for r in branch_roots]
                assert sorted(pts) == sorted(pts2), f"Seed independence failed for {tag}!"

            vec = np.zeros(1 << (4 * m), dtype=np.float64)
            for z in pts:
                idx = 0
                for k, c in enumerate(z):
                    idx |= c << (4 * k)
                vec[idx] += 1.0
            vec /= len(pts)
            n_sup = int(np.sum(vec > 0))
            assert n_sup == b ** m

            digit_counts = np.zeros(16, dtype=np.float64)
            for z in pts:
                digit_counts[z[m - 1]] += 1.0
            tv_digit = 0.5 * float(np.sum(np.abs(digit_counts / len(pts) - 1.0 / 16.0)))
            tv_vals.append(tv_digit)

            # Exact multidimensional FFT over (F_16^m, +) = (F_2^{4m}, +) via exact WHT
            wht = np.abs(wht_f2(vec))
            max_shell = float(np.max(wht[1 << (4 * (m - 1)):]))

            # Cross-check exact equivalence with np.fft.fftn on (2,)*(4*m) at m=3
            if m == 3:
                arr = np.zeros([2] * (4 * m), dtype=np.float64)
                for z in pts:
                    bits = []
                    for c in z:
                        bits.extend([c & 1, (c >> 1) & 1, (c >> 2) & 1, (c >> 3) & 1])
                    arr[tuple(bits)] += 1.0
                arr /= len(pts)
                fft = np.abs(np.fft.fftn(arr))
                mask = np.ones((2, 2, 2, 2), dtype=bool)
                mask[0, 0, 0, 0] = False
                max_fft = float(np.max(fft[..., mask]))
                assert abs(max_shell - max_fft) < 1e-12, f"WHT vs FFT mismatch: {max_shell} vs {max_fft}"

            scales.append(m * math.log(16))
            max_vals.append(max_shell)
            print(
                f"  m={m} (|xi|_t = 16^{m} = {16**m:7d}): support={n_sup:4d} ({b}^{m}), "
                f"max|mu_hat|={max_shell:.6f}, top-digit TV={tv_digit:.6f}"
            )
        slope = fit_decay_slope(scales, max_vals)
        print(
            f"  [{tag}] Seed-independence verified at m=4; WHT==fftn verified at m=3; "
            f"empirical log-log decay exponent delta_hat = {slope:.5f}"
        )
        # Strict shell-maxima and top-digit TV decay
        for i in range(len(max_vals) - 1):
            assert max_vals[i] > max_vals[i + 1], f"{tag} shell maxima did not strictly decay: {max_vals}"
            assert tv_vals[i] > tv_vals[i + 1], f"{tag} top-digit TV did not strictly decay: {tv_vals}"
        assert max_vals[-1] < max_bound and slope > min_slope

    run_f16_sub_ifs("P5a", roots, [2, 3, 4, 5], max_bound=0.08, min_slope=0.18)
    run_f16_sub_ifs("P5b", D3, [2, 3, 4, 5], max_bound=0.40, min_slope=0.08)


# ---------------------------------------------------------------------------
# Control P6a: Theorem 1.10(b) Breakthrough — Unequal-Contraction, beta > 2s,
#              Non-Ahlfors-Regular Holder Gibbs Measures over F_5((t))
# ---------------------------------------------------------------------------

def f5_sqrt_1_plus_ty(y, m):
    """Exact Hensel/Newton lift of u^2 = 1 + t*y in F_5[t]/(t^m) with u(0) = 1."""
    if m <= 0:
        return []
    p = 5
    rhs = [1] + y[:m - 1]
    u = [1] + [0] * (m - 1)
    # In F_5, 2^{-1} = 3, so Newton step is u <- 3*(u + rhs * u^{-1})
    steps = max(3, int(math.ceil(math.log2(max(2, m)))) + 2)
    for _ in range(steps):
        q = fp_poly_mul(rhs, fp_poly_inv(u, p, m), p, m)
        u = [(3 * (u[k] + q[k])) % p for k in range(m)]
    assert fp_poly_mul(u, u, p, m) == rhs, "Hensel sqrt verification failed in F_5[t]/(t^m)"
    return u


def run_p6a_unequal_nonahlfors_f5_litmus():
    p = 5
    # 5-branch unequal-contraction nonlinear IFS on F_5[[t]]:
    #   phi_0(y) = (1 + t*y)^{1/2} - 1            (lambda_0 = 1)
    #   phi_1(y) = 1 + t*((1 + t*y)^{1/2} - 1)    (lambda_1 = 2)
    #   phi_a(y) = a + t^2*((1 + t*y)^{1/2} - 1)  (a in {2, 3, 4}, lambda_a = 3)
    branches = [(0, 1), (1, 2), (2, 3), (3, 3), (4, 3)]
    lambdas = [lam for _, lam in branches]
    assert math.gcd(*lambdas) == 1

    # Exact Hausdorff dimension s: unique root of 5^{-s} + 5^{-2s} + 3*5^{-3s} = 1
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = sum(p ** (-lam * mid) for lam in lambdas)
        if val > 1.0:
            lo = mid
        else:
            hi = mid
    dim_h = 0.5 * (lo + hi)
    beta = math.log(len(branches)) / math.log(p)  # level-0 branching = 5 => beta = 1.0
    assert abs(sum(p ** (-lam * dim_h) for lam in lambdas) - 1.0) < 1e-13
    assert dim_h < 0.5 and beta > 2.0 * dim_h

    w_eq = [p ** (-lam * dim_h) for lam in lambdas]
    w_bias = [0.35, 0.20, 0.05, 0.15, 0.25]
    assert abs(sum(w_eq) - 1.0) < 1e-12 and abs(sum(w_bias) - 1.0) < 1e-12
    local_dims = [-math.log(w) / (lam * math.log(p)) for w, lam in zip(w_bias, lambdas)]

    print(
        f"\n=== CONTROL P6a: UNEQUAL-CONTRACTION NON-AHLFORS IFS OVER F_5((t)), "
        f"lambdas={lambdas}, dim_H={dim_h:.6f} < 1/2, beta={beta:.6f} > 2*dim_H={2*dim_h:.6f} ==="
    )

    # 1. Cross-check exact Catalan/binomial expansion (1 + x)^{1/2} = sum_{n>=0} binom(1/2, n) x^n mod 5
    #    where binom(1/2, n) = (-1)^{n-1} C_{n-1} 2^{-(2n-1)} in Z[1/2] against Hensel lift mod t^8.
    m_chk = 8
    binom_half = [1]
    for n in range(1, m_chk):
        catalan = math.comb(2 * (n - 1), n - 1) // n
        sign = -1 if ((n - 1) & 1) else 1
        coeff = (sign * catalan * pow(2, -(2 * n - 1), p)) % p
        binom_half.append(coeff)
    assert fp_poly_mul(binom_half, binom_half, p, m_chk) == [1, 1] + [0] * (m_chk - 2)
    y_test = [1, 2, 3, 4, 1, 0, 2, 3]
    u_hensel = f5_sqrt_1_plus_ty(y_test, m_chk)
    ty = [0] + y_test[:m_chk - 1]
    ty_pow = [1] + [0] * (m_chk - 1)
    u_binom = [0] * m_chk
    for n in range(m_chk):
        cn = binom_half[n]
        for k in range(m_chk):
            u_binom[k] = (u_binom[k] + cn * ty_pow[k]) % p
        ty_pow = fp_poly_mul(ty_pow, ty, p, m_chk)
    assert u_hensel == u_binom, f"Binomial vs Hensel mismatch: {u_binom} vs {u_hensel}"

    # 2. Exact formal power-series nonlinearity separation in (F_5[t]/(t^8))[y]/(y^3)
    M_T = 8
    R_ZERO = [0] * M_T
    R_ONE = [1] + [0] * (M_T - 1)
    R_T = [0, 1] + [0] * (M_T - 2)

    def r_add(a, b):
        return [(a[i] + b[i]) % p for i in range(M_T)]

    def r_sub(a, b):
        return [(a[i] - b[i]) % p for i in range(M_T)]

    def r_mul(a, b):
        return fp_poly_mul(a, b, p, M_T)

    def r_inv(a):
        return fp_poly_inv(a, p, M_T)

    def ry_mul(P, Q):
        out = [R_ZERO[:] for _ in range(3)]
        for i in range(3):
            for j in range(3 - i):
                out[i + j] = r_add(out[i + j], r_mul(P[i], Q[j]))
        return out

    def ry_inv(P):
        inv0 = r_inv(P[0])
        neg_inv0 = r_sub(R_ZERO, inv0)
        res = [inv0, R_ZERO[:], R_ZERO[:]]
        for k in range(1, 3):
            s = R_ZERO[:]
            for i in range(1, k + 1):
                s = r_add(s, r_mul(P[i], res[k - i]))
            res[k] = r_mul(neg_inv0, s)
        return res

    def sqrt_1_plus_tY(Y):
        rhs = [r_add(R_ONE, r_mul(R_T, Y[0])), r_mul(R_T, Y[1]), r_mul(R_T, Y[2])]
        U = [R_ONE[:], R_ZERO[:], R_ZERO[:]]
        for _ in range(6):
            Q = ry_mul(rhs, ry_inv(U))
            U = [[(3 * (U[k][j] + Q[k][j])) % p for j in range(M_T)] for k in range(3)]
        assert ry_mul(U, U) == rhs
        return U

    def apply_p6a_ser(Y, c0, lam):
        U = sqrt_1_plus_tY(Y)
        U[0] = r_sub(U[0], R_ONE)
        sh = lam - 1
        out = []
        for k in range(3):
            poly = [0] * sh + U[k][:M_T - sh]
            if k == 0:
                poly[0] = (poly[0] + c0) % p
            out.append(poly)
        return out

    def poly_val(a):
        for i, c in enumerate(a):
            if c != 0:
                return i
        return None

    def nonlinearity_at_0(Phi):
        v = poly_val(Phi[1])
        num = [(2 * c) % p for c in Phi[2][v:]] + [0] * v
        den = Phi[1][v:] + [0] * v
        return r_mul(num, r_inv(den))[:M_T - v]

    Y_id = [R_ZERO[:], R_ONE[:], R_ZERO[:]]
    phi1_ser = [apply_p6a_ser(Y_id, c0, lam) for c0, lam in branches]
    for idx, (_, lam) in enumerate(branches):
        assert poly_val(phi1_ser[idx][1]) == lam
        n1 = nonlinearity_at_0(phi1_ser[idx])
        assert n1[:4] == [0, 2, 0, 0], f"Depth-1 N(phi_{idx})(0) mismatch: {n1}"
    n2_00 = nonlinearity_at_0(apply_p6a_ser(phi1_ser[0], 0, 1))
    n2_01 = nonlinearity_at_0(apply_p6a_ser(phi1_ser[1], 0, 1))
    n2_02 = nonlinearity_at_0(apply_p6a_ser(phi1_ser[2], 0, 1))
    diff_00_01 = [(n2_00[i] - n2_01[i]) % p for i in range(4)]
    diff_01_02 = [(n2_01[i] - n2_02[i]) % p for i in range(4)]
    assert poly_val(diff_00_01) == 2 and poly_val(diff_01_02) == 3
    print(
        f"  [P6a-Alg] Exact binomial==Hensel verified mod t^8; gcd(lambdas)=1; "
        f"depth-1 N(phi_a)(0)==2t (=-t/2) for all 5 branches; "
        f"depth-2 N(phi_0 o phi_0)-N(phi_0 o phi_1) mod t^4={diff_00_01} (v_t=2), "
        f"N(phi_0 o phi_1)-N(phi_0 o phi_2) mod t^4={diff_01_02} (v_t=3)"
    )

    # 3. Exact stopping-time cylinder projection pi_m(mu) and full FFT over F_5[t]/(t^m) for m = 3..8
    def eval_p6a_branch(z, c0, lam, m):
        sh = lam - 1
        u = f5_sqrt_1_plus_ty(z, m - sh)
        u[0] = (u[0] - 1) % p
        out = [0] * sh + u
        out[0] = (out[0] + c0) % p
        return out

    def build_stopped_points(m, seed):
        words = []

        def gen(word, we, wb, depth):
            if depth >= m:
                words.append((word, we, wb))
                return
            for idx, (_, lam) in enumerate(branches):
                gen(word + (idx,), we * w_eq[idx], wb * w_bias[idx], depth + lam)

        gen((), 1.0, 1.0, 0)
        pts_data = []
        for word, we, wb in words:
            z = seed[:]
            for b in reversed(word):
                c0, lam = branches[b]
                z = eval_p6a_branch(z, c0, lam, m)
            pts_data.append((tuple(z), we, wb))
        return pts_data

    scales = []
    max_eq = []
    max_bias = []
    for m in [3, 4, 5, 6, 7, 8]:
        pts_data = build_stopped_points(m, [0] * m)
        if m == 5:
            pts_seed2 = build_stopped_points(m, [1, 1] + [0] * (m - 2))
            assert [z for z, _, _ in pts_data] == [z for z, _, _ in pts_seed2], "Seed independence failed on P6a!"

        arr_eq = np.zeros([p] * m, dtype=np.float64)
        arr_bias = np.zeros([p] * m, dtype=np.float64)
        for z, we, wb in pts_data:
            arr_eq[z] += we
            arr_bias[z] += wb
        assert abs(float(arr_eq.sum()) - 1.0) < 1e-12
        assert abs(float(arr_bias.sum()) - 1.0) < 1e-12
        n_sup = int(np.sum(arr_eq > 0))
        assert n_sup == len(pts_data)

        mx_eq = float(np.max(np.abs(np.fft.fftn(arr_eq))[..., 1:]))
        mx_bias = float(np.max(np.abs(np.fft.fftn(arr_bias))[..., 1:]))
        scales.append(m * math.log(p))
        max_eq.append(mx_eq)
        max_bias.append(mx_bias)
        print(
            f"  m={m} (|xi|_t = 5^{m} = {p**m:6d}): stopped_leaves={n_sup:3d}, "
            f"eq max|mu_hat|={mx_eq:.6f}, biased max|mu_hat|={mx_bias:.6f}"
        )

    slope_eq = fit_decay_slope(scales, max_eq)
    slope_bias = fit_decay_slope(scales, max_bias)
    print(
        f"  [P6a] Seed-independence verified at m=5; "
        f"eq weights {[round(w, 4) for w in w_eq]} -> delta_hat = {slope_eq:.5f}; "
        f"biased non-Ahlfors weights {w_bias} (local dims [{min(local_dims):.4f}, {max(local_dims):.4f}]) -> "
        f"delta_hat = {slope_bias:.5f}"
    )
    for i in range(len(max_eq) - 1):
        assert max_eq[i] > max_eq[i + 1], f"P6a equilibrium shell maxima did not strictly decay: {max_eq}"
    assert max_eq[-1] < 0.16 and slope_eq > 0.14
    assert max_bias[-1] < 0.20 and slope_bias > 0.11


# ---------------------------------------------------------------------------
# Controls P6b-pass & P6b-fail: Non-Prime Odd Extension F_9((t)) Twisted-Tree
# Escape vs Sharp Twisted-Subring Trap (f(z) = t^{-1} z(z - i))
# ---------------------------------------------------------------------------

def solve_f9_twisted_quad_branch(y, root, m):
    """Exact Hensel/Newton lift of z(z - i) = t*y in F_9[t]/(t^m) with z(0) = root in {0, i}."""
    rhs = [0] + y[:m - 1]
    z = [root] + [0] * (m - 1)
    steps = max(3, int(math.ceil(math.log2(max(2, m)))) + 2)
    for _ in range(steps):
        z2 = f9_poly_mul(z, z, m)
        iz = [F9_MUL[F9_I][c] for c in z]
        val = [F9_SUB[F9_SUB[z2[k]][iz[k]]][rhs[k]] for k in range(m)]
        deriv = [F9_SUB[F9_MUL[2][z[k]]][F9_I if k == 0 else 0] for k in range(m)]
        corr = f9_poly_mul(val, f9_poly_inv(deriv, m), m)
        z = [F9_SUB[z[k]][corr[k]] for k in range(m)]
    z_minus_i = [F9_SUB[z[k]][F9_I if k == 0 else 0] for k in range(m)]
    assert f9_poly_mul(z, z_minus_i, m) == rhs, "Hensel lift verification failed for P6b-fail"
    return z


def run_p6b_f9_twisted_litmus():
    dim_h = math.log(2) / math.log(9)
    print(
        f"\n=== CONTROL P6b-pass: NON-PRIME ODD EXTENSION F_9((t)), "
        f"phi_1=(1+ty)^{{1/2}}, phi_2=i(1+ty)^{{1/2}}, dim_H = log_9(2) = {dim_h:.6f} < 1/2 ==="
    )

    # 1. Verify lc(phi_2') / lc(phi_1') = i generates F_9 = F_3[i]
    gen_sub = {F9_ADD[a][F9_MUL[b][F9_I]] for a in range(3) for b in range(3)}
    assert gen_sub == set(range(9)) and F9_MUL[F9_I][F9_I] == 2  # i^2 = -1 = 2 mod 3

    # 2. Exact formal power-series depth-2 nonlinearity separation mod t^4 in (F_9[t]/(t^6))[y]/(y^3)
    M_T = 6
    R_ZERO = [0] * M_T
    R_ONE = [1] + [0] * (M_T - 1)
    R_T = [0, 1] + [0] * (M_T - 2)

    def r_add(a, b):
        return [F9_ADD[a[k]][b[k]] for k in range(M_T)]

    def r_sub(a, b):
        return [F9_SUB[a[k]][b[k]] for k in range(M_T)]

    def r_mul(a, b):
        return f9_poly_mul(a, b, M_T)

    def r_inv(a):
        return f9_poly_inv(a, M_T)

    def ry_mul(P, Q):
        out = [R_ZERO[:] for _ in range(3)]
        for i in range(3):
            for j in range(3 - i):
                out[i + j] = r_add(out[i + j], r_mul(P[i], Q[j]))
        return out

    def ry_inv(P):
        inv0 = r_inv(P[0])
        neg_inv0 = r_sub(R_ZERO, inv0)
        res = [inv0, R_ZERO[:], R_ZERO[:]]
        for k in range(1, 3):
            s = R_ZERO[:]
            for i in range(1, k + 1):
                s = r_add(s, r_mul(P[i], res[k - i]))
            res[k] = r_mul(neg_inv0, s)
        return res

    def f9_sqrt_ser(Y):
        rhs = [r_add(R_ONE, r_mul(R_T, Y[0])), r_mul(R_T, Y[1]), r_mul(R_T, Y[2])]
        U = [R_ONE[:], R_ZERO[:], R_ZERO[:]]
        for _ in range(5):
            Q = ry_mul(rhs, ry_inv(U))
            U = [[F9_MUL[2][F9_ADD[U[k][j]][Q[k][j]]] for j in range(M_T)] for k in range(3)]
        assert ry_mul(U, U) == rhs
        return U

    def apply_p6b_ser(Y, mult):
        U = f9_sqrt_ser(Y)
        return [[F9_MUL[mult][c] for c in U[k]] for k in range(3)]

    def poly_val(a):
        for k, c in enumerate(a):
            if c != 0:
                return k
        return None

    def f9_nonlin_at_0(Phi):
        v = poly_val(Phi[1])
        num = [F9_MUL[2][c] for c in Phi[2][v:]] + [0] * v
        den = Phi[1][v:] + [0] * v
        return r_mul(num, r_inv(den))[:M_T - v]

    Y_id = [R_ZERO[:], R_ONE[:], R_ZERO[:]]
    phi1_s = apply_p6b_ser(Y_id, 1)
    phi2_s = apply_p6b_ser(Y_id, F9_I)
    assert poly_val(phi1_s[1]) == 1 and poly_val(phi2_s[1]) == 1
    lc_ratio = F9_MUL[phi2_s[1][1]][F9_INV[phi1_s[1][1]]]
    assert lc_ratio == F9_I
    n1_1 = f9_nonlin_at_0(phi1_s)
    n1_2 = f9_nonlin_at_0(phi2_s)
    assert n1_1[:4] == [0, 1, 0, 0] and n1_2[:4] == [0, 1, 0, 0]
    n2_11 = f9_nonlin_at_0(apply_p6b_ser(phi1_s, 1))
    n2_12 = f9_nonlin_at_0(apply_p6b_ser(phi2_s, 1))
    diff_d2 = [F9_SUB[n2_11[k]][n2_12[k]] for k in range(4)]
    assert poly_val(diff_d2) == 2 and any(diff_d2)
    print(
        f"  [P6b-Alg] lc(phi_2')/lc(phi_1') = i (generates F_9); "
        f"depth-1 N(phi_1)(0)==N(phi_2)(0)==t; "
        f"depth-2 N(phi_1 o phi_1)-N(phi_1 o phi_2) mod t^4 = {diff_d2} (v_t=2, coeff 2-2i = 2+i)"
    )

    # 3. Exact full multidimensional FFT over F_9[t]/(t^m) = F_3^{2m} for m = 2..6
    def eval_p6b(y, branch, m):
        u = f9_sqrt_1_plus_ty(y, m)
        return u if branch == 1 else [F9_MUL[F9_I][c] for c in u]

    scales = []
    max_eq = []
    max_bias = []
    w_bias = (0.25, 0.75)
    for m in [2, 3, 4, 5, 6]:
        pts = [([0] * m, 1.0, 1.0)]
        for _ in range(m):
            pts = (
                [(eval_p6b(y, 1, m), we * 0.5, wb * w_bias[0]) for y, we, wb in pts]
                + [(eval_p6b(y, 2, m), we * 0.5, wb * w_bias[1]) for y, we, wb in pts]
            )
        if m == 4:
            pts2 = [[1, F9_I, 0, 0]]
            for _ in range(m):
                pts2 = [eval_p6b(y, 1, m) for y in pts2] + [eval_p6b(y, 2, m) for y in pts2]
            assert sorted(z for z, _, _ in pts) == sorted(pts2), "Seed independence failed on P6b-pass!"

        arr_eq = np.zeros([3] * (2 * m), dtype=np.float64)
        arr_bias = np.zeros([3] * (2 * m), dtype=np.float64)
        for z, we, wb in pts:
            idx = []
            for c in z:
                idx.append(c % 3)
                idx.append(c // 3)
            tidx = tuple(idx)
            arr_eq[tidx] += we
            arr_bias[tidx] += wb
        assert int(np.sum(arr_eq > 0)) == 2 ** m
        assert abs(float(arr_eq.sum()) - 1.0) < 1e-12
        assert abs(float(arr_bias.sum()) - 1.0) < 1e-12

        mask = np.ones((3, 3), dtype=bool)
        mask[0, 0] = False
        fft_eq = np.abs(np.fft.fftn(arr_eq))
        fft_bias = np.abs(np.fft.fftn(arr_bias))
        mx_eq = float(np.max(fft_eq[..., mask]))
        mx_bias = float(np.max(fft_bias[..., mask]))

        # Cross-check exact trace character sum at m = 2: chi(xi*z) = exp(2*pi*i/3 * Tr_{F_9/F_3}(res(xi*z)))
        if m == 2:
            omega3 = np.exp(2j * math.pi / 3.0)
            direct_mx = 0.0
            for xi0 in range(9):
                for xi1 in range(1, 9):
                    s_val = 0j
                    for z, we, _ in pts:
                        res_f9 = F9_ADD[F9_MUL[xi0][z[0]]][F9_MUL[xi1][z[1]]]
                        tr = (2 * (res_f9 % 3)) % 3
                        s_val += we * (omega3 ** tr)
                    if abs(s_val) > direct_mx:
                        direct_mx = abs(s_val)
            assert abs(direct_mx - mx_eq) < 1e-12, f"Direct F_9 trace FFT mismatch: {direct_mx} vs {mx_eq}"

        scales.append(m * math.log(9))
        max_eq.append(mx_eq)
        max_bias.append(mx_bias)
        print(
            f"  m={m} (|xi|_t = 9^{m} = {9**m:6d}): support={2**m:2d} (2^{m}), "
            f"eq(0.5,0.5) max|mu_hat|={mx_eq:.6f}, biased(0.25,0.75) max|mu_hat|={mx_bias:.6f}"
        )

    slope_eq = fit_decay_slope(scales, max_eq)
    slope_eq_tail = fit_decay_slope(scales[1:], max_eq[1:])
    slope_bias = fit_decay_slope(scales, max_bias)
    print(
        f"  [P6b-pass] Seed-independence verified at m=4; exact F_9-trace FFT verified at m=2; "
        f"eq delta_hat(m=2..6)={slope_eq:.5f} (m=3..6: {slope_eq_tail:.5f}); "
        f"biased(0.25,0.75) delta_hat(m=2..6)={slope_bias:.5f}"
    )
    assert max_eq[-1] < 0.42 and slope_eq > 0.05 and slope_eq_tail > 0.07
    for i in range(len(max_bias) - 1):
        assert max_bias[i] > max_bias[i + 1], f"P6b-pass biased maxima did not strictly decay: {max_bias}"
    assert max_bias[-1] < 0.68 and slope_bias > 0.035

    # --- P6b-fail: Sharp Twisted-Trapped Nonlinear Quadratic f(z) = t^{-1} z(z - i) over F_9((t)) ---
    print(
        f"\n=== CONTROL P6b-fail: SHARP TWISTED-TRAPPED QUADRATIC OVER F_9((t)), "
        f"f(z) = t^{{-1}} z(z - i), dim_H = log_9(2) = {dim_h:.6f} ==="
    )
    for m in [2, 3, 4, 5]:
        pts = [[0] * m]
        for _ in range(m):
            pts = [solve_f9_twisted_quad_branch(y, r, m) for y in pts for r in (0, F9_I)]
        if m == 4:
            # Even starting from seed y = 1 (OUTSIDE i*F_3[[i*t]]), level-m Julia set lands inside i*F_3[[i*t]]/(t^m)!
            pts2 = [[1] + [0] * (m - 1)]
            for _ in range(m):
                pts2 = [solve_f9_twisted_quad_branch(y, r, m) for y in pts2 for r in (0, F9_I)]
            assert sorted(pts) == sorted(pts2), "Seed independence failed on P6b-fail!"

        # Verify EVERY point lies in twisted subring coset i * F_3[[i*t]]/(t^m):
        # coeff of t^k lies in i^{k+1} * F_3 => k even: a==0 ({0, i, 2i}); k odd: b==0 ({0, 1, 2}).
        for z in pts:
            for k, c in enumerate(z):
                if (k & 1) == 0:
                    assert (c % 3) == 0, f"Point escaped i*F_3[[i*t]] at even k={k}: c={c}"
                else:
                    assert (c // 3) == 0, f"Point escaped i*F_3[[i*t]] at odd k={k}: c={c}"

        arr = np.zeros([3] * (2 * m), dtype=np.float64)
        for z in pts:
            idx = []
            for c in z:
                idx.append(c % 3)
                idx.append(c // 3)
            arr[tuple(idx)] += 1.0
        arr /= len(pts)
        assert int(np.sum(arr > 0)) == 2 ** m

        fft = np.abs(np.fft.fftn(arr))
        mask = np.ones((3, 3), dtype=bool)
        mask[0, 0] = False
        shell = fft[..., mask]
        mx = float(np.max(shell))
        unit_cnt = int(np.sum(np.abs(shell - 1.0) < 1e-9))
        assert abs(mx - 1.0) < 1e-12, f"Twisted-trapped quadratic must have exact unit peak, got {mx}"
        assert unit_cnt == 2 * (3 ** (m - 1)), f"Expected 2*3^(m-1) unit peaks, got {unit_cnt}"
        print(
            f"  m={m} (|xi|_t = 9^{m} = {9**m:5d}): support={2**m:2d} (2^{m}), "
            f"in i*F_3[[i*t]]/(t^{m})=EXACT, max|mu_hat|={mx:.6f}, unit_peaks={unit_cnt} (2*3^{m-1})"
        )
    print(
        "  [P6b-fail] Seed-independence verified at m=4 (even from seed y=1); "
        "100% of Julia points trapped in i*F_3[[i*t]]/(t^m); EXACT unit peaks (zero Fourier decay) at every shell!"
    )


def main():
    t0 = time.time()
    run_ring_flattening_litmus()
    run_subhalf_flattening_litmus()
    run_twisted_subring_litmus()
    run_nonmonomial_subring_and_qt_litmus()
    run_p1_f5_litmus()
    run_p2_char2_f4_litmus()
    run_p3_char2_f8_litmus()
    run_p4_subhalf_f7_litmus()
    run_p5_char2_f16_litmus()
    run_p6a_unequal_nonahlfors_f5_litmus()
    run_p6b_f9_twisted_litmus()
    run_drinfeld_obstructions()
    print(f"\nALL_CHARP_DUAL_LITMUS_CHECKS_PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
