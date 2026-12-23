#!/usr/bin/env python3
"""
Verification suite for:
  "Breaking the 3/8-Barrier for Central Non-Vanishing of Dirichlet L-Functions
   Modulo Every Admissible Conductor"

Verifies:
  1. Exact rational Gram matrices and Schur complements (SymPy) for Theorems 1.1--1.4
     and the universal linear-weight residual identity.
  2. Variational ceiling (Remark 1.6) via both 80-node Gauss-Legendre and 48-node FEM.
  3. Exhaustive vertex verification of all exponent inequalities for Cases I--IV and Theorem 1.3,
     plus 50,000-trial adversarial verification of the 4-case powerful-part partition lemma.
  4. Direct numerical verification of the short-column (V < p) Schatten S^4 refinement
     on actual p^2 Kloosterman matrices (p = 67, 101, 151).
  5. Exact brute-force composite-modulus verification of primitive twisted orthogonality
     (both parities j = 0, 1 for q = 105, 121, 243, 360, 420) and primorial Euler cancellation.
"""

import cmath
import itertools
import math
import random
import numpy as np
import sympy as sp


def exact_three_piece_gram(t_long, t_short, t3, alpha=sp.Integer(0)):
    """
    Exact SymPy Gram matrix G and first-moment vector b for the decoupled
    upper-band three-piece mollifier with:
      P_long(x)  = (1 - alpha) * x + alpha * x^2   (length q^{t_long})
      P_short(x) = x                                (length q^{t_short})
      Q(x)       = x                                (linear smoothing on s <= q^{t3}/l)
      f(u)       = (u - t_short) * (t3 - u)         (primes l = q^u in (q^{t_short}, q^{t3}])
    """
    u, u1, u2 = sp.symbols("u u1 u2", positive=True)
    t1 = sp.sympify(t_long)
    t2 = sp.sympify(t_short)
    t3 = sp.sympify(t3)
    a = sp.sympify(alpha)

    G11 = 1 + (1 + a**2 / 3) / t1
    G22 = 1 + 1 / t2
    G12 = sp.Integer(1)

    f = (u - t2) * (t3 - u)
    b3 = sp.simplify(sp.integrate(f, (u, t2, t3)))
    G23 = sp.simplify(2 * b3)

    G13_u = 1 + (1 - u) * ((1 + a) / t1 - a * (t3 - u) / t1**2)
    G13 = sp.simplify(sp.integrate(f * G13_u, (u, t2, t3)))

    G33_diag = sp.simplify(sp.integrate(u * f**2 * (1 + 1 / (t3 - u)), (u, t2, t3)))
    f1 = (u1 - t2) * (t3 - u1)
    f2 = (u2 - t2) * (t3 - u2)
    G33_off = sp.simplify(
        2
        * sp.integrate(
            sp.integrate(f1 * f2 * (1 + (1 - u1 - u2) / (t3 - u1)), (u2, u1, t3)),
            (u1, t2, t3),
        )
    )
    G33 = sp.simplify(G33_diag + G33_off)

    G = sp.Matrix([[G11, G12, G13], [G12, G22, G23], [G13, G23, G33]])
    b = sp.Matrix([sp.Integer(1), sp.Integer(1), b3])

    G12_mat = sp.Matrix([[G11, G12], [G12, G22]])
    b12 = sp.Matrix([sp.Integer(1), sp.Integer(1)])
    g12_3 = sp.Matrix([G13, G23])

    k_base = sp.simplify((b12.T * G12_mat.inv() * b12)[0, 0])
    r3 = sp.simplify(b3 - (b12.T * G12_mat.inv() * g12_3)[0, 0])
    S3 = sp.simplify(G33 - (g12_3.T * G12_mat.inv() * g12_3)[0, 0])
    kappa = sp.simplify((b.T * G.inv() * b)[0, 0])
    assert sp.simplify(kappa - (k_base + r3**2 / S3)) == 0
    if not (t1.free_symbols or t2.free_symbols or t3.free_symbols or a.free_symbols):
        assert S3 > 0 and r3 > 0
    c_opt = sp.simplify(G.inv() * b)
    return {
        "G": G,
        "b": b,
        "b3": b3,
        "G13": G13,
        "G23": G23,
        "G33": G33,
        "k_base": k_base,
        "r3": r3,
        "S3": S3,
        "kappa": kappa,
        "gain": sp.simplify(kappa - (t1 + t2) / (1 + t1 + t2)),
        "c_opt": c_opt,
    }


def variational_gl(t1, t2, t3, n_basis_p=6, n_basis_f=8, n_gl=80):
    gl_x, gl_w = np.polynomial.legendre.leggauss(n_gl)
    uu = 0.5 * (t3 - t2) * gl_x + 0.5 * (t3 + t2)
    wu = 0.5 * (t3 - t2) * gl_w

    N = n_basis_p + 1 + n_basis_f
    G = np.zeros((N, N))
    b = np.zeros(N)

    for i in range(n_basis_p):
        b[i] = 1.0
        for j in range(n_basis_p):
            G[i, j] = 1.0 + (i + 1) * (j + 1) / (t1 * (i + j + 1))

    ip2 = n_basis_p
    b[ip2] = 1.0
    G[ip2, ip2] = 1.0 + 1.0 / t2
    for i in range(n_basis_p):
        G[i, ip2] = G[ip2, i] = 1.0

    F = np.array([(t3 - uu) * ((uu - t2) / (t3 - t2)) ** m for m in range(n_basis_f)])
    for m in range(n_basis_f):
        im = ip2 + 1 + m
        b[im] = np.sum(wu * F[m])
        G[ip2, im] = G[im, ip2] = 2.0 * b[im]
        for i in range(n_basis_p):
            g13_u = 1.0 + (1.0 - uu) * (1.0 - (1.0 - (t3 - uu) / t1) ** (i + 1)) / (t3 - uu)
            G[i, im] = G[im, i] = np.sum(wu * F[m] * g13_u)

    U1, U2 = np.meshgrid(uu, uu, indexing="ij")
    W1, W2 = np.meshgrid(wu, wu, indexing="ij")
    kern = 1.0 + (1.0 - U1 - U2) / (t3 - np.minimum(U1, U2))
    for m in range(n_basis_f):
        for n in range(m, n_basis_f):
            im, in_ = ip2 + 1 + m, ip2 + 1 + n
            diag = np.sum(wu * uu * F[m] * F[n] * (1.0 + 1.0 / (t3 - uu)))
            off = np.sum(W1 * W2 * F[m][:, None] * F[n][None, :] * kern)
            G[im, in_] = G[in_, im] = diag + off

    c = np.linalg.solve(G, b)
    return float(b @ c)


def variational_fem(t1, t2, t3, n_p=48, n_f=48):
    """Piecewise-linear FEM on [0, 1] for P_long (with P(0)=0) and [t2, t3] for f (with f(t3)=0)."""
    hp = 1.0 / n_p
    xp = np.linspace(0.0, 1.0, n_p + 1)
    # Basis for P_long: hat functions centered at xp[1..n_p] (n_p basis functions, P(0)=0)
    # P(1) = c_{n_p-1}
    hf = (t3 - t2) / n_f
    uf = np.linspace(t2, t3, n_f + 1)
    # Basis for f: hat functions centered at uf[0..n_f-1] (n_f basis functions, f(t3)=0)

    # Quadrature per element (4-point GL on each subinterval)
    gx, gw = np.polynomial.legendre.leggauss(4)
    gx01 = 0.5 * (gx + 1.0)
    gw01 = 0.5 * gw

    N = n_p + 1 + n_f
    G = np.zeros((N, N))
    b = np.zeros(N)

    # P_long block: P_i(1) = 1 if i == n_p - 1 else 0
    b[n_p - 1] = 1.0
    G[n_p - 1, n_p - 1] += 1.0
    for k in range(n_p):
        # Interval [xp[k], xp[k+1]]: slope of hat k is -1/hp (if k>=1), slope of hat k+1 is +1/hp
        if k == 0:
            G[0, 0] += (1.0 / t1) * (1.0 / hp)
        else:
            G[k - 1, k - 1] += (1.0 / t1) * (1.0 / hp)
            G[k, k] += (1.0 / t1) * (1.0 / hp)
            G[k - 1, k] -= (1.0 / t1) * (1.0 / hp)
            G[k, k - 1] -= (1.0 / t1) * (1.0 / hp)

    # M2 channel (index ip2 = n_p)
    ip2 = n_p
    b[ip2] = 1.0
    G[ip2, ip2] = 1.0 + 1.0 / t2
    G[n_p - 1, ip2] = G[ip2, n_p - 1] = 1.0

    # Precompute quadrature points on [t2, t3]
    u_pts = []
    w_pts = []
    for k in range(n_f):
        u_pts.append(uf[k] + hf * gx01)
        w_pts.append(hf * gw01)
    u_pts = np.concatenate(u_pts)
    w_pts = np.concatenate(w_pts)

    # Evaluate hat basis functions for f at u_pts
    F = np.zeros((n_f, len(u_pts)))
    for m in range(n_f):
        u0 = uf[m]
        if m > 0:
            mask = (u_pts >= uf[m - 1]) & (u_pts <= u0)
            F[m, mask] = (u_pts[mask] - uf[m - 1]) / hf
        mask = (u_pts >= u0) & (u_pts <= uf[m + 1])
        F[m, mask] = (uf[m + 1] - u_pts[mask]) / hf

    # For P_i(x) (hat centered at xp[i+1], i=0..n_p-1), we need:
    # (1/(t1*(t3-u))) int_0^{t3-u} P_i'((t1-t)/t1) dt = (P_i(1) - P_i(1 - (t3-u)/t1)) / (t3 - u)
    def eval_hat_P(i, x_arr):
        c_pt = xp[i + 1]
        res = np.zeros_like(x_arr)
        m1 = (x_arr >= xp[i]) & (x_arr <= c_pt)
        res[m1] = (x_arr[m1] - xp[i]) / hp
        if i + 2 <= n_p:
            m2 = (x_arr > c_pt) & (x_arr <= xp[i + 2])
            res[m2] = (xp[i + 2] - x_arr[m2]) / hp
        return res

    x_eval = 1.0 - (t3 - u_pts) / t1
    for m in range(n_f):
        im = ip2 + 1 + m
        b[im] = np.sum(w_pts * F[m])
        G[ip2, im] = G[im, ip2] = 2.0 * b[im]
        for i in range(n_p):
            p1_val = 1.0 if i == n_p - 1 else 0.0
            p_at = eval_hat_P(i, x_eval)
            g13_u = p1_val + (1.0 - u_pts) * (p1_val - p_at) / (t3 - u_pts)
            G[i, im] = G[im, i] = np.sum(w_pts * F[m] * g13_u)

    # G33 block
    U1, U2 = np.meshgrid(u_pts, u_pts, indexing="ij")
    W1, W2 = np.meshgrid(w_pts, w_pts, indexing="ij")
    kern = 1.0 + (1.0 - U1 - U2) / (t3 - np.minimum(U1, U2))
    diag_wt = w_pts * u_pts * (1.0 + 1.0 / (t3 - u_pts))
    WF = F * w_pts[None, :]
    G33_diag = (F * diag_wt[None, :]) @ F.T
    G33_off = WF @ kern @ WF.T
    G[ip2 + 1 :, ip2 + 1 :] = G33_diag + G33_off

    c = np.linalg.solve(G, b)
    return float(b @ c)


def factorize(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def phi_star(q):
    res = 1
    for p, e in factorize(q).items():
        res *= (p - 2) if e == 1 else (p ** (e - 2)) * (p - 1) ** 2
    return res


def check_4case_lemma_on_logs(prime_logs, delta):
    """
    Given a list of (log_q(p), multiplicity >= 2) for all prime powers p^nu || P(q),
    verify that at least one of Cases I--IV holds:
      Case I  : sum nu_i x_i <= 3/5 - 4*delta
      Case II : exists subset-sum (divisor of P(q)) in [1/5 + delta, 2/5 - delta]
      Case III: exists x_i > 2/5 - delta
      Case IV : exists x_i in (1/5 - 2*delta, 1/5 + delta)
    """
    total = sum(nu * x for x, nu in prime_logs)
    if total <= 0.6 - 4.0 * delta + 1e-12:
        return "I"
    if any(x > 0.4 - delta - 1e-12 for x, _ in prime_logs):
        return "III"
    # Check subset sums for Case II (up to 0.4 - delta)
    lo, hi = 0.2 + delta, 0.4 - delta
    sums = [0.0]
    for x, nu in prime_logs:
        new_sums = list(sums)
        for s in sums:
            cur = s
            for _ in range(nu):
                cur += x
                if cur > hi + 1e-12:
                    break
                if lo - 1e-12 <= cur <= hi + 1e-12:
                    return "II"
                new_sums.append(cur)
        # deduplicate rounded to avoid explosion on many tiny primes
        if len(new_sums) > 2000:
            new_sums = sorted(set(round(v, 7) for v in new_sums))
        sums = new_sums
    if any(0.2 - 2.0 * delta - 1e-12 < x < 0.2 + delta + 1e-12 for x, _ in prime_logs):
        return "IV"
    return "FAIL"


def main():
    print("=" * 78)
    print("PAPER 4 VERIFICATION SUITE: GENERAL-MODULI NON-VANISHING BEYOND 3/8, 5/13, 2/5")
    print("=" * 78)

    # --------------------------------------------------------------------------
    # 1. Exact SymPy Gram Matrices and Schur Complements (Theorems 1.1--1.4)
    # --------------------------------------------------------------------------
    print("\n[1] EXACT RATIONAL GRAM MATRICES & SCHUR COMPLEMENTS (SYMPY)")

    # Theorem 1.1(i): All admissible q, linear P_long, delta = 1/200, t3 = 17/50
    res_11_i = exact_three_piece_gram(sp.Rational(1, 2), sp.Rational(1, 10), sp.Rational(17, 50), sp.Integer(0))
    assert res_11_i["b3"] == sp.Rational(36, 15625)
    assert res_11_i["G13"] == sp.Rational(2304, 390625)
    assert res_11_i["G23"] == sp.Rational(72, 15625)
    assert res_11_i["G33"] == sp.Rational(121878, 1220703125)
    assert res_11_i["kappa"] == sp.Rational(743199, 1980064)
    assert res_11_i["gain"] == sp.Rational(675, 1980064)
    k_c1_200 = (sp.Rational(3, 5) + sp.Rational(1, 200)) / (sp.Rational(8, 5) + sp.Rational(1, 200))
    k_c2_200 = (sp.Rational(3, 5) + sp.Rational(1, 400)) / (sp.Rational(8, 5) + sp.Rational(1, 400))
    assert k_c1_200 == sp.Rational(121, 321) and k_c2_200 == sp.Rational(241, 641)
    assert k_c1_200 > k_c2_200 > res_11_i["kappa"] > sp.Rational(3, 8)
    print(f"  Thm 1.1(i)  [delta=1/200, t3=17/50, linear]:  {res_11_i['kappa']} = 3/8 + {res_11_i['gain']} = {float(res_11_i['kappa']):.10f}")
    print(f"              Case I = {k_c1_200} ({float(k_c1_200):.7f}) > Case II = {k_c2_200} ({float(k_c2_200):.7f}) > Cases III/IV")

    # Theorem 1.1(ii): All admissible q, quadratic P_long (alpha=-1/32), delta = 1/400, t3 = 69/200
    res_11_ii = exact_three_piece_gram(
        sp.Rational(1, 2), sp.Rational(1, 10), sp.Rational(69, 200), sp.Rational(-1, 32)
    )
    assert res_11_ii["kappa"] == sp.Rational(1187024556659167399, 3161865267962841389)
    k_c1_400 = (sp.Rational(3, 5) + sp.Rational(1, 400)) / (sp.Rational(8, 5) + sp.Rational(1, 400))
    k_c2_400 = (sp.Rational(3, 5) + sp.Rational(1, 800)) / (sp.Rational(8, 5) + sp.Rational(1, 800))
    assert k_c1_400 == sp.Rational(241, 641) and k_c2_400 == sp.Rational(481, 1281)
    assert k_c1_400 > k_c2_400 > res_11_ii["kappa"] > sp.Rational(3, 8)
    print(f"  Thm 1.1(ii) [delta=1/400, t3=69/200, quad]:   {res_11_ii['kappa']} = {float(res_11_ii['kappa']):.10f} (gain +{float(res_11_ii['gain']):.6e})")
    print(f"              Case I = {k_c1_400} ({float(k_c1_400):.7f}) > Case II = {k_c2_400} ({float(k_c2_400):.7f}) > Cases III/IV")

    # Theorem 1.2: Squarefree and density-1 moduli (P(q) <= q^{1/2})
    res_12_lin = exact_three_piece_gram(sp.Rational(3, 8), sp.Rational(1, 4), sp.Rational(3, 8), sp.Integer(0))
    # Exact optimal quadratic P1 via 4-channel Gram matrix (x, x^2, M2, psi_up) — matches Paper 3!
    a_sym = sp.Symbol("a_sym")
    res_12_sym = exact_three_piece_gram(sp.Rational(3, 8), sp.Rational(1, 4), sp.Rational(3, 8), a_sym)
    dk = sp.simplify(sp.diff(res_12_sym["kappa"], a_sym))
    sols = sp.solve(sp.Eq(sp.numer(dk), 0), a_sym)
    a_opt_12 = [s for s in sols if s.is_rational and abs(float(s)) < 1][0]
    res_12_ii = exact_three_piece_gram(sp.Rational(3, 8), sp.Rational(1, 4), sp.Rational(3, 8), a_opt_12)
    assert res_12_lin["kappa"] == sp.Rational(82915, 215567)
    assert res_12_ii["kappa"] == sp.Rational(2393605, 6223013)
    assert res_12_ii["gain"] == sp.Rational(1800, 80899169)
    print(f"  Thm 1.2(i)  [P(q)<=q^(1/2), linear]:          {res_12_lin['kappa']} = 5/13 + {res_12_lin['gain']} = {float(res_12_lin['kappa']):.10f}")
    print(f"  Thm 1.2(ii) [P(q)<=q^(1/2), quad a={a_opt_12}]: {res_12_ii['kappa']} = 5/13 + {res_12_ii['gain']} = {float(res_12_ii['kappa']):.10f}")

    # Theorem 1.3: Divisor s | P(q) near q^{1/3} (incl. q = r p^2 with p^{4-eta} <= r <= p^{4+eta})
    res_13_i = exact_three_piece_gram(sp.Rational(1, 2), sp.Rational(1, 6), sp.Rational(1, 4), sp.Integer(0))
    res_13_ii = exact_three_piece_gram(sp.Rational(1, 2), sp.Rational(1, 6), sp.Rational(1, 4), sp.Rational(-1, 400))
    assert res_13_i["kappa"] == sp.Rational(123935, 309833)
    assert res_13_i["gain"] == sp.Rational(9, 1549165)
    assert res_13_ii["kappa"] == sp.Rational(495767755631, 1239400949417)
    assert res_13_ii["gain"] == sp.Rational(36879321, 6197004747085)
    print(f"  Thm 1.3(i)  [s ~ q^(1/3), linear]:            {res_13_i['kappa']} = 2/5 + {res_13_i['gain']} = {float(res_13_i['kappa']):.10f}")
    print(f"  Thm 1.3(ii) [s ~ q^(1/3), quad a=-1/400]:     {res_13_ii['kappa']} = 2/5 + {res_13_ii['gain']} = {float(res_13_ii['kappa']):.10f}")

    # Universal Schur residual identity & Theorem 1.4 (hybrid q = r p^2, r <= p^a, 0 <= a < 1)
    t1_s, t2_s, t3_s, u_s = sp.symbols("t1 t2 t3 u", positive=True)
    f_gen = (u_s - t2_s) * (t3_s - u_s)
    b3_gen = sp.integrate(f_gen, (u_s, t2_s, t3_s))
    G13_gen = sp.integrate(f_gen * (1 + (1 - u_s) / t1_s), (u_s, t2_s, t3_s))
    G23_gen = 2 * b3_gen
    r3_gen = sp.simplify(b3_gen - (t1_s * G13_gen + t2_s * G23_gen) / (1 + t1_s + t2_s))
    r3_expected = sp.simplify(sp.integrate(f_gen * (u_s - t2_s), (u_s, t2_s, t3_s)) / (1 + t1_s + t2_s))
    assert sp.simplify(r3_gen - r3_expected) == 0
    assert sp.simplify(r3_expected - (t3_s - t2_s) ** 4 / (12 * (1 + t1_s + t2_s))) == 0
    print(f"  Universal Schur residual verified:            r3 = (t3 - t2)^4 / (12*(1 + t1 + t2))")

    # Concrete Theorem 1.4 hybrid example at a = 1/2 (base (2a+5)/(6a+13) = 6/16 = 3/8)
    a_h = sp.Rational(1, 2)
    t1_h = sp.Rational(1, 2) - sp.Rational(1, 4) / (2 + a_h)  # 2/5
    t2_h = sp.Rational(1, 2) / (2 + a_h)  # 1/5
    res_14_half = exact_three_piece_gram(t1_h, t2_h, t1_h, sp.Integer(0))
    print(f"  Thm 1.4 [hybrid a=1/2, (2/5,1/5,2/5), lin]:   {res_14_half['kappa']} = 3/8 + {res_14_half['gain']} = {float(res_14_half['kappa']):.10f}")

    # --------------------------------------------------------------------------
    # 2. Variational Ceiling (Remark 1.6: 80-node GL vs 48-node FEM)
    # --------------------------------------------------------------------------
    print("\n[2] VARIATIONAL CEILING (80-NODE GAUSS-LEGENDRE vs 48-NODE FEM)")
    for label, (t1, t2, t3), base in [
        ("Thm 1.1 (t3=17/50)", (0.5, 0.1, 0.34), 0.375),
        ("Thm 1.1 (t3=69/200)", (0.5, 0.1, 0.345), 0.375),
        ("Thm 1.1 limit (t3=7/20)", (0.5, 0.1, 0.35), 0.375),
        ("Thm 1.3 (t3=1/4)", (0.5, 1.0 / 6.0, 0.25), 0.4),
    ]:
        k_gl = variational_gl(t1, t2, t3)
        k_fem = variational_fem(t1, t2, t3)
        assert abs(k_gl - k_fem) < 2e-6, f"GL vs FEM mismatch: {k_gl} vs {k_fem}"
        print(f"  {label:24s}: GL={k_gl:.10f}, FEM={k_fem:.10f} (diff={abs(k_gl-k_fem):.2e}, gain=+{k_gl-base:.6e})")

    # --------------------------------------------------------------------------
    # 3. Exhaustive Exponent Verification & 50,000-Trial 4-Case Lemma Test
    # --------------------------------------------------------------------------
    print("\n[3] EXPONENT SLACKS (CASES I--IV & THM 1.3) + 50,000-TRIAL 4-CASE LEMMA AUDIT")
    for label, delta, t3 in [("Thm 1.1(i) ", 1.0 / 200.0, 17.0 / 50.0), ("Thm 1.1(ii)", 1.0 / 400.0, 69.0 / 200.0)]:
        t1_short, t2_long = 0.1, 0.5
        z3 = t3 + t1_short
        # Case III: a in [2/5 - delta, 1/2], 2a <= t <= 1, 0 <= b <= 1 - t, lam in [1/10, t3]
        worst_c3 = -1e9
        for a_v in np.linspace(0.4 - delta, 0.5, 25):
            for lam_v in [t1_short, 0.5 * (t1_short + t3), t3]:
                for t_v, b_v in [(1.0, 0.0), (2 * a_v, 0.0), (2 * a_v, 1.0 - 2 * a_v)]:
                    u_over_q = b_v + z3 + lam_v - 1.0
                    v_over_p = z3 - lam_v - a_v
                    h1 = max(0.0, b_v + z3 + lam_v + a_v - 1.0)
                    pref = 1.5 * t_v - a_v - 1.5 - 0.5 * b_v
                    v_exp = z3 - lam_v
                    e1 = pref + (v_exp + 2 * a_v + h1) / 4.0
                    e2 = pref + (v_exp + 2 * a_v + 2 * h1) / 4.0
                    e3 = pref + (v_exp + 2.5 * a_v + 1.5 * h1) / 4.0
                    worst_c3 = max(worst_c3, u_over_q, v_over_p, e1, e2, e3)
        # Case IV: w in [1/5 - 2*delta, 1/5 + delta], lam in [1/10, t3]
        worst_c4 = -1e9
        for w_v in np.linspace(0.2 - 2 * delta, 0.2 + delta, 25):
            for lam_v in [t1_short, 0.5 * (t1_short + t3), t3]:
                e1 = 0.5 * (lam_v + w_v + z3 - 1.0)
                e2 = 0.25 * w_v + z3 - 0.75
                e3 = -0.5 * lam_v - 0.25 * w_v + 0.5 * z3 - 0.25
                c2 = 0.5 * (z3 + lam_v) - 0.5
                c3 = 0.5 * (z3 - lam_v) - 0.5
                c4 = z3 - 1.0
                worst_c4 = max(worst_c4, e1, e2, e3, c2, c3, c4)
        # Bui off-diagonal & Large-ratio errors
        bui_err = 0.5 * (t2_long + t3 - 1.0)
        lr_err = max(-0.5 * t1_short, 1.5 * t3 - 1.0)
        assert worst_c3 < -1e-4 and worst_c4 < -1e-4 and bui_err < -0.05 and lr_err < -0.04
        print(f"  {label}: worst_C3={worst_c3:+.5f}, worst_C4={worst_c4:+.5f}, Bui_off={bui_err:+.5f}, LargeRatio={lr_err:+.5f} [ALL < 0]")

    # Theorem 1.3 (w = 1/3, t_short = 1/6, t_long = 1/2, t3 = 1/4 - eps)
    # Check at exact limit w = 1/3, t3 = 1/4 - 0.001:
    w13, t3_13, ts_13 = 1.0 / 3.0, 0.25 - 0.001, 1.0 / 6.0
    z3_13 = t3_13 + ts_13
    worst_13 = max(
        0.5 * (t3_13 + w13 + z3_13 - 1.0),
        0.25 * w13 + z3_13 - 0.75,
        -0.5 * ts_13 - 0.25 * w13 + 0.5 * z3_13 - 0.25,
        0.5 * (0.5 + t3_13 - 1.0),
    )
    assert worst_13 < -0.0005
    print(f"  Thm 1.3 (t3=1/4-0.001): worst_exp={worst_13:+.5f} [ALL < 0]")

    # 50,000-trial adversarial test of the 4-case lemma
    rng = random.Random(20261222)
    counts = {"I": 0, "II": 0, "III": 0, "IV": 0}
    delta_test = 1.0 / 400.0
    for trial in range(50000):
        mode = trial % 5
        if mode == 0:
            # Random 1..6 prime powers summing <= 1
            k = rng.randint(1, 6)
            nus = [rng.randint(2, 5) for _ in range(k)]
            raw = [rng.random() for _ in range(k)]
            s = sum(n * r for n, r in zip(nus, raw))
            scale = rng.uniform(0.0, 1.0) / s
            pls = [(r * scale, n) for r, n in zip(raw, nus)]
        elif mode == 1:
            # Adversarial near p^5
            x = rng.uniform(0.18, 0.22)
            pls = [(x, 5)] if 5 * x <= 1.0 else [(x, 4)]
        elif mode == 2:
            # Adversarial near p^2 * small
            x = rng.uniform(0.38, 0.50)
            rem = 1.0 - 2 * x
            pls = [(x, 2)] + ([(rem / 2, 2)] if rem > 0.01 else [])
        elif mode == 3:
            # Adversarial near p1^2 p2^2 with p1 ~ 0.199, p2 ~ 0.199
            x1 = rng.uniform(0.19, 0.205)
            x2 = rng.uniform(0.19, 0.205)
            pls = [(x1, 2), (x2, 2)]
        else:
            # Many tiny prime squares
            k = rng.randint(5, 25)
            x = rng.uniform(0.01, 0.04)
            k = min(k, int(1.0 / (2 * x)))
            pls = [(x, 2)] * k
        c = check_4case_lemma_on_logs(pls, delta_test)
        assert c != "FAIL", f"4-case lemma failed on {pls}"
        counts[c] += 1
    print(f"  50,000-trial 4-case audit PASSED (0 failures): {counts}")

    # --------------------------------------------------------------------------
    # 4. Short-Column (V < p) Schatten S^4 Check on Real p^2 Kloosterman Matrices
    # --------------------------------------------------------------------------
    print("\n[4] SHORT-COLUMN (V < p) SCHATTEN S^4 CHECK ON ACTUAL p^2 KLOOSTERMAN MATRICES")
    for p in [67, 101, 151]:
        p2 = p * p
        kl = np.zeros(p2, dtype=np.complex128)
        for x in range(1, p2):
            if x % p != 0:
                kl[(x * x) % p2] += cmath.exp(2j * math.pi * (2 * x) / p2)
        for H1, V in [(2, p // 3), (4, p // 2), (6, int(p**0.7))]:
            U = min(p * H1, p2 // 4)
            u_vals = [u for u in range(1, U + 1) if u % p != 0]
            v_inv = [pow(v, -1, p2) for v in range(1, V + 1) if v % p != 0]
            M = np.empty((len(u_vals), len(v_inv)), dtype=np.complex128)
            for i, u in enumerate(u_vals):
                for j, vi in enumerate(v_inv):
                    M[i, j] = kl[(u * vi) % p2]
            G = M.conj().T @ M
            s4_4 = float(np.real(np.trace(G @ G)))
            op_norm = float(np.sqrt(np.max(np.real(np.linalg.eigvalsh(G)))))
            our_rhs = V * (p**2 * H1 + p**2 * H1**2 + (p**2.5) * (H1**1.5))
            ratio = s4_4 / our_rhs
            assert ratio < 0.30, f"Unexpectedly large ratio {ratio}"
            print(f"  p={p:3d}, H1={H1}, V={V:2d}: ||M||_S4^4 / our_RHS = {ratio:.4f}, ||M|| / our_RHS^(1/4) = {op_norm / (our_rhs**0.25):.3f}")

    # --------------------------------------------------------------------------
    # 5. Composite-Modulus Primitive Orthogonality (j=0,1) & Primorial Euler Check
    # --------------------------------------------------------------------------
    print("\n[5] COMPOSITE-MODULUS PRIMITIVE ORTHOGONALITY (j=0,1) & PRIMORIAL EULER CHECK")
    for q_test, l_test in [(105, 11), (121, 7), (243, 7), (360, 11), (420, 11)]:
        fac = factorize(q_test)
        pp_list = [(p, e, p**e) for p, e in fac.items()]
        local_chars = []
        for p, e, pe in pp_list:
            if p == 2:
                if e == 2:
                    local_chars.append([{1: 1.0 + 0j, 3: -1.0 + 0j}])
                else:
                    ord5 = 2 ** (e - 2)
                    chars = []
                    for sgn in [0, 1]:
                        for a in range(1, ord5, 2):
                            ch = {}
                            val5 = 1
                            for k in range(ord5):
                                ph = cmath.exp(2j * math.pi * a * k / ord5)
                                ch[val5 % pe] = ph
                                ch[(-val5) % pe] = ((-1) ** sgn) * ph
                                val5 = (val5 * 5) % pe
                            chars.append(ch)
                    local_chars.append(chars)
            else:
                order = (p ** (e - 1)) * (p - 1)
                pf_ord = list(factorize(order).keys())
                g = 2
                while not (math.gcd(g, p) == 1 and all(pow(g, order // r, pe) != 1 for r in pf_ord)):
                    g += 1
                chars = []
                for a in range(1, order):
                    if e >= 2 and a % p == 0:
                        continue
                    ch = {}
                    cur = 1
                    for k in range(order):
                        ch[cur] = cmath.exp(2j * math.pi * a * k / order)
                        cur = (cur * g) % pe
                    chars.append(ch)
                local_chars.append(chars)
        all_chars = list(itertools.product(*local_chars))
        assert len(all_chars) == phi_star(q_test)
        sf_primes = [p for p, e in fac.items() if e == 1]
        for j in [0, 1]:
            brute = 0j
            for combo in all_chars:
                cm1 = 1.0 + 0j
                for (_, _, pe), ch in zip(pp_list, combo):
                    cm1 *= ch[(-1) % pe]
                if round(cm1.real) != ((-1) ** j):
                    continue
                tau = 0j
                for a in range(1, q_test):
                    if math.gcd(a, q_test) != 1:
                        continue
                    val = 1.0 + 0j
                    for (_, _, pe), ch in zip(pp_list, combo):
                        val *= ch[a % pe]
                    tau += val * cmath.exp(2j * math.pi * a / q_test)
                cl = 1.0 + 0j
                for (_, _, pe), ch in zip(pp_list, combo):
                    cl *= ch[l_test % pe]
                brute += tau * cl.conjugate()
            form = 0j
            for r in range(len(sf_primes) + 1):
                for sub in itertools.combinations(sf_primes, r):
                    q1 = 1
                    for p in sub:
                        q1 *= p
                    q2 = q_test // q1
                    phi_q2 = 1
                    for p, e in factorize(q2).items():
                        phi_q2 *= (p ** (e - 1)) * (p - 1)
                    q1_bar = pow(q1, -1, q2) if q2 > 1 else 0
                    ph = cmath.exp(2j * math.pi * (l_test * q1_bar % q2) / q2) if q2 > 1 else 1.0 + 0j
                    form += 0.5 * phi_q2 * (ph + ((-1) ** j) * ph.conjugate())
            err = abs(brute - form)
            assert err < 1e-9
        print(f"  q={q_test:3d} (fac={fac}), l={l_test}: Lemma 4.1 exact match for j=0 and j=1 (err < 1e-9)")

    # Primorial Euler cancellation check
    for q_e, primes_e in [
        (30030, [2, 3, 5, 7, 11, 13]),
        (223092870, [2, 3, 5, 7, 11, 13, 17, 19, 23]),
        (11**5, [11]),
        (509**2, [509]),
    ]:
        def Hq(w, u, v):
            val = 1.0
            for p in primes_e:
                val *= (1 - p ** (-1 - u - w)) * (1 - p ** (-1 - v - w)) / (
                    (1 - p ** (-1 - 2 * w)) * (1 - p ** (-1 - u - v))
                )
            return val

        eps = 1e-6
        h0 = Hq(0, 0, 0)
        dw = (Hq(eps, 0, 0) - Hq(-eps, 0, 0)) / (2 * eps)
        du = (Hq(0, eps, 0) - Hq(0, -eps, 0)) / (2 * eps)
        dv = (Hq(0, 0, eps) - Hq(0, 0, -eps)) / (2 * eps)
        d2 = (Hq(0, eps, eps) - Hq(0, eps, -eps) - Hq(0, -eps, eps) + Hq(0, -eps, -eps)) / (4 * eps * eps)
        assert abs(h0 - 1.0) < 1e-12 and max(abs(dw), abs(du), abs(dv)) < 1e-8
        print(f"  Primorial/power q={q_e:9d}: H_q(0)=1, |grad|<1e-8, d2_uv={d2:.4f}, d2_uv/(log q)^2={d2/math.log(q_e)**2:.5f}")

    print("\nALL VERIFICATIONS PASSED")


if __name__ == "__main__":
    main()
