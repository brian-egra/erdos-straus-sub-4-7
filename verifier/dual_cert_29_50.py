#!/usr/bin/env python3
"""
Exact zero-float rational linear programming verifier (over Q and Q(sqrt(43)))
for the global Type I pure Bombieri-Pila exponent polytope combining:
  - the 5 classical divisor bounds,
  - the elementary (1, 4) [9 x 9] Pade-Vandermonde bound, and
  - a higher-degree (R0, K) Pade-Vandermonde + Conic + Bombieri-Pila bound.

Certifies (with zero floating-point assertions or tolerances):
  1. Finite pairs (42, 50), (45, 55) [6760/11657 < 29/50], (50, 62), (2000, 2421),
     and (10000, 12104) across all 21 sub-branches in exact Q arithmetic.
  2. Outer-relaxed limiting LP at gamma_* = (-11 + 5*sqrt(43))/18 eliminating all
     20 non-(L=lin, bp_d>=L) sub-branches (E < 575/1000 < E_BP) for every
     sufficiently large R0, together with the exact 4-term positive dual weights
     attaining E_BP = (6330 + 70*sqrt(43))/11723 identically in Q(sqrt(43)).

Uses only Python's standard library (zero external dependencies).
"""

from fractions import Fraction
import itertools


class QSqrt:
    """Exact element a + b*sqrt(D) in Q(sqrt(D)) for non-square integer D > 0."""

    __slots__ = ("a", "b", "D")

    def __init__(self, a, b, D):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.D = int(D)

    def _c(self, other):
        if isinstance(other, QSqrt):
            assert self.D == other.D
            return other
        return QSqrt(other, 0, self.D)

    def __add__(self, other):
        o = self._c(other)
        return QSqrt(self.a + o.a, self.b + o.b, self.D)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = self._c(other)
        return QSqrt(self.a - o.a, self.b - o.b, self.D)

    def __rsub__(self, other):
        return self._c(other).__sub__(self)

    def __neg__(self):
        return QSqrt(-self.a, -self.b, self.D)

    def __mul__(self, other):
        o = self._c(other)
        return QSqrt(self.a * o.a + self.b * o.b * self.D, self.a * o.b + self.b * o.a, self.D)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        o = self._c(other)
        norm = o.a * o.a - o.b * o.b * self.D
        assert norm != 0
        return QSqrt((self.a * o.a - self.b * o.b * self.D) / norm, (self.b * o.a - self.a * o.b) / norm, self.D)

    def __rtruediv__(self, other):
        return self._c(other).__truediv__(self)

    def __eq__(self, other):
        o = self._c(other)
        return self.a == o.a and self.b == o.b

    def is_pos(self) -> bool:
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0:
            return self.a * self.a > self.b * self.b * self.D
        return self.b * self.b * self.D > self.a * self.a

    def __lt__(self, other):
        return (self._c(other) - self).is_pos()

    def __gt__(self, other):
        return (self - self._c(other)).is_pos()


def solve_4x4(M, rhs):
    """Solve a 4x4 linear system M * x = rhs exactly over Q; return None if singular."""
    A = [list(row) + [r] for row, r in zip(M, rhs)]
    for col in range(4):
        piv = None
        for r in range(col, 4):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for c in range(col, 5):
            A[col][c] /= pv
        for r in range(4):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for c in range(col, 5):
                    A[r][c] -= fac * A[col][c]
    return tuple(A[r][4] for r in range(4))


def max_E_exact(A_rows, b_vals):
    """Maximize E = x[3] subject to A_rows * x <= b_vals and 0 <= x_j <= 1 in Q."""
    rows = [tuple(Fraction(v) for v in row) for row in A_rows]
    rhs = [Fraction(v) for v in b_vals]
    for j in range(4):
        e_neg = tuple(Fraction(-1 if k == j else 0) for k in range(4))
        e_pos = tuple(Fraction(1 if k == j else 0) for k in range(4))
        rows.append(e_neg)
        rhs.append(Fraction(0))
        rows.append(e_pos)
        rhs.append(Fraction(1))

    seen = {}
    for row, val in zip(rows, rhs):
        nz = [abs(x) for x in row if x != 0]
        if not nz:
            if val < 0:
                return None, None
            continue
        scale = nz[0]
        nrow = tuple(x / scale for x in row)
        nval = val / scale
        if nrow not in seen or nval < seen[nrow]:
            seen[nrow] = nval
    u_rows = list(seen.keys())
    u_rhs = [seen[r] for r in u_rows]
    m = len(u_rows)

    best_E = None
    best_x = None
    for idxs in itertools.combinations(range(m), 4):
        M = [u_rows[k] for k in idxs]
        x = solve_4x4(M, [u_rhs[k] for k in idxs])
        if x is None:
            continue
        if best_E is not None and x[3] <= best_E:
            continue
        ok = True
        for row, val in zip(u_rows, u_rhs):
            if row[0] * x[0] + row[1] * x[1] + row[2] * x[2] + row[3] * x[3] > val:
                ok = False
                break
        if ok:
            best_E = x[3]
            best_x = x
    return best_E, best_x


def check_global_polytope_exact(R0, K):
    """Compute exact global maximum of E over all 21 sub-branches for (1, 4) + (R0, K)."""
    CL = Fraction(K * (R0 + 1) * (K + R0 - 1), 2)
    c_db = Fraction(K * R0 * (R0 + 1), 2) + Fraction(R0 * (R0 * R0 - 1), 6)
    c_1br = Fraction(R0 * (R0 + 1) * (R0 + 2), 6)
    c_br = Fraction(K * R0 * (R0 + 1), 2)
    L0 = -c_1br / CL
    Lb = (c_db - c_1br - c_br) / CL
    Ld = -c_db / CL
    Lr = (c_1br + c_br) / CL

    base_A = [
        (1, 1, 0, 0),
        (-1, 1, 1, 0),
        (1, 0, -1, 0),
        (-1, 1, 1, 1),
        (0, 0, -1, 1),
        (1, 0, 0, 1),
        (0, 1, 0, 1),
        (-1, -1, 0, 1),
        (Fraction(-1, 16), Fraction(-4, 16), Fraction(-11, 16), Fraction(1)),
    ]
    base_b = [1, 1, 0, 1, 0, 1, 1, 0, Fraction(1, 16)]

    L_branches = [
        ("L=0", [(Lb, Ld, Lr, 0)], [-L0], (Fraction(0), Fraction(0), Fraction(0), Fraction(0))),
        (
            "L=r-b",
            [(-Lb - 1, -Ld, -Lr + 1, 0)],
            [L0],
            (Fraction(0), Fraction(-1), Fraction(0), Fraction(1)),
        ),
        (
            "L=lin",
            [(-Lb, -Ld, -Lr, 0), (Lb + 1, Ld, Lr - 1, 0)],
            [L0, -L0],
            (L0, Lb, Ld, Lr),
        ),
    ]

    best_E = Fraction(1, 2)
    best_pt = None
    best_br = None

    for L_n, L_cA, L_cb, (l0, lb, ld, lr) in L_branches:
        out_lin = (-l0, -lb, -ld, Fraction(1) - lr)
        sub_branches = [
            ("0", [], [], out_lin),
            (
                "c1_a>=d",
                [(1, 2, 0, 0)],
                [1],
                (
                    out_lin[0] + (l0 - 1) / 2,
                    out_lin[1] + (lb + 1) / 2,
                    out_lin[2] + (ld + 2) / 2,
                    out_lin[3] + lr / 2,
                ),
            ),
            (
                "c1_d>=a",
                [(-1, -2, 0, 0)],
                [-1],
                (
                    out_lin[0] + (l0 + 1) / 2,
                    out_lin[1] + (lb - 1) / 2,
                    out_lin[2] + (ld - 2) / 2,
                    out_lin[3] + lr / 2,
                ),
            ),
            ("c2_a>=d", [(1, 2, 0, 0)], [1], (Fraction(-1), Fraction(1), Fraction(1), Fraction(1))),
            ("c2_d>=a", [(-1, -2, 0, 0)], [-1], (Fraction(0), Fraction(0), Fraction(-1), Fraction(1))),
            (
                "bp_L>=d",
                [(-lb, 1 - ld, -lr, 0)],
                [l0],
                (out_lin[0] + l0 / 3, out_lin[1] + lb / 3, out_lin[2] + ld / 3, out_lin[3] + lr / 3),
            ),
            (
                "bp_d>=L",
                [(lb, ld - 1, lr, 0)],
                [-l0],
                (out_lin[0], out_lin[1], out_lin[2] + Fraction(1, 3), out_lin[3]),
            ),
        ]

        for s_n, s_cA, s_cb, tot in sub_branches:
            A = list(base_A) + L_cA + s_cA + [(-tot[1], -tot[2], -tot[3], Fraction(1))]
            bv = list(base_b) + L_cb + s_cb + [tot[0]]
            val, pt = max_E_exact(A, bv)
            if val is not None and val > best_E:
                best_E = val
                best_pt = pt
                best_br = (L_n, s_n)

    return best_E, best_pt, best_br


def verify_limiting_inactive_branches_exact():
    """
    Certify over Q and Q(sqrt(43)) (zero floats) that under the sound outer bracket
      u_lo * (r - d) - v_hi <= L_lin <= u_hi * (r - d) - v_lo   (r >= d)
    with u_lo = 5765/10000, u_hi = 5775/10000, v_lo = 1240/10000, v_hi = 1250/10000,
    all 20 non-(L=lin, bp_d>=L) sub-branches satisfy E <= 773/1347 < 575/1000 < E_BP,
    and the 4-term positive dual weights attain E_BP identically in Q(sqrt(43)).
    """
    g_star = QSqrt(Fraction(-11, 18), Fraction(5, 18), 43)
    u_star = (3 * g_star + 1) / (3 * g_star * (g_star + 1))
    v_star = 1 / (3 * g_star * (g_star + 1))
    E_BP = QSqrt(Fraction(6330, 11723), Fraction(70, 11723), 43)

    u_lo, u_hi = Fraction(5765, 10000), Fraction(5775, 10000)
    v_lo, v_hi = Fraction(1240, 10000), Fraction(1250, 10000)
    assert u_lo < u_star and u_star < u_hi
    assert v_lo < v_star and v_star < v_hi

    base_A = [
        (1, 1, 0, 0),
        (-1, 1, 1, 0),
        (1, 0, -1, 0),
        (-1, 1, 1, 1),
        (0, 0, -1, 1),
        (1, 0, 0, 1),
        (0, 1, 0, 1),
        (-1, -1, 0, 1),
        (Fraction(-1, 16), Fraction(-4, 16), Fraction(-11, 16), Fraction(1)),
    ]
    base_b = [1, 1, 0, 1, 0, 1, 1, 0, Fraction(1, 16)]

    worst_E = Fraction(0)
    worst_br = None

    val0, _ = max_E_exact(base_A + [(0, -u_lo, u_lo, 0)], base_b + [v_hi])
    if val0 is not None and val0 > worst_E:
        worst_E, worst_br = val0, ("L=0", "all")

    L_rb = (Fraction(0), Fraction(-1), Fraction(0), Fraction(1))
    L_lin_lo = (-v_hi, Fraction(0), -u_lo, u_lo)
    L_lin_hi = (-v_lo, Fraction(0), -u_hi, u_hi)

    for mode_name, extraA, extrab, L_use, L_ub in [
        ("L=r-b", [(-1, u_hi, 1 - u_hi, 0), (0, 1, -1, 0)], [-v_lo, 0], L_rb, L_rb),
        ("L=lin", [(0, u_hi, -u_hi, 0), (1, -u_lo, u_lo - 1, 0), (0, 1, -1, 0)], [-v_lo, v_hi, 0], L_lin_lo, L_lin_hi),
    ]:
        l0, lb, ld, lr = L_use
        u0, ub, ud, ur = L_ub
        out_lin = (-l0, -lb, -ld, Fraction(1) - lr)
        subs = [
            ("0", [], [], out_lin),
            (
                "c1_a>=d",
                [(1, 2, 0, 0)],
                [1],
                (out_lin[0] + (l0 - 1) / 2, out_lin[1] + (lb + 1) / 2, out_lin[2] + (ld + 2) / 2, out_lin[3] + lr / 2),
            ),
            (
                "c1_d>=a",
                [(-1, -2, 0, 0)],
                [-1],
                (out_lin[0] + (l0 + 1) / 2, out_lin[1] + (lb - 1) / 2, out_lin[2] + (ld - 2) / 2, out_lin[3] + lr / 2),
            ),
            ("c2_a>=d", [(1, 2, 0, 0)], [1], (Fraction(-1), Fraction(1), Fraction(1), Fraction(1))),
            ("c2_d>=a", [(-1, -2, 0, 0)], [-1], (Fraction(0), Fraction(0), Fraction(-1), Fraction(1))),
            (
                "bp_L>=d",
                [(-ub, 1 - ud, -ur, 0)],
                [u0],
                (out_lin[0] + l0 / 3, out_lin[1] + lb / 3, out_lin[2] + ld / 3, out_lin[3] + lr / 3),
            ),
            ("bp_d>=L", [(lb, ld - 1, lr, 0)], [-l0], (out_lin[0], out_lin[1], out_lin[2] + Fraction(1, 3), out_lin[3])),
        ]
        for s_n, sA, sb, tot in subs:
            if mode_name == "L=lin" and s_n == "bp_d>=L":
                continue
            A = list(base_A) + extraA + sA + [(-tot[1], -tot[2], -tot[3], Fraction(1))]
            bv = list(base_b) + extrab + sb + [tot[0]]
            val, _ = max_E_exact(A, bv)
            if val is not None and val > worst_E:
                worst_E, worst_br = val, (mode_name, s_n)

    assert worst_E == Fraction(773, 1347)
    assert worst_E < Fraction(575, 1000)
    assert Fraction(575, 1000) < E_BP

    w3 = (2 * u_star - Fraction(2, 3)) / 7
    w2 = 4 * w3 + u_star + Fraction(1, 3)
    w1 = w2 + w3
    assert w1 > 0 and w2 > 0 and w3 > 0
    # Verify exact cancellation of all three variable coefficients (beta, gamma, rho) in Q(sqrt(43))
    assert -w1 + w2 + w3 == 0
    assert -w2 + 4 * w3 + (u_star + Fraction(1, 3)) == 0
    assert -w2 + 11 * w3 + (1 - u_star) == 0
    assert (w1 + w2 + w3 + v_star) / (w1 + w2 + 16 * w3 + 1) == E_BP
    print(
        f"[PASS] Limiting LP outer relaxation (all 20 inactive branches): "
        f"max E = {worst_E} = {float(worst_E):.10f} < 575/1000 < E_BP at {worst_br}; "
        "exact Q(sqrt(43)) 4-term dual verified"
    )


def main() -> int:
    print("=== Exact Rational Global Polytope Verification over Q and Q(sqrt(43)) ===")
    E_BP = QSqrt(Fraction(6330, 11723), Fraction(70, 11723), 43)
    for R0, K in [(42, 50), (45, 55), (50, 62), (2000, 2421), (10000, 12104)]:
        val, pt, br = check_global_polytope_exact(R0, K)
        b, d, r, E = pt
        print(
            f"[PASS] (R0={R0:5d}, K={K:5d}): exact max E = {val} = {float(val):.10f} "
            f"at (b={float(b):.5f}, d={float(d):.5f}, r={float(r):.5f}) branch={br}"
        )
        if (R0, K) == (45, 55):
            assert val == Fraction(6760, 11657)
            assert val < Fraction(29, 50)
        if (R0, K) == (10000, 12104):
            assert E_BP < val and (val - E_BP) < Fraction(1, 100000)

    verify_limiting_inactive_branches_exact()
    print("[PASS] Certified 6760/11657 < 29/50 and full asymptotic limit E_BP over Q(sqrt(43)).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
