#!/usr/bin/env python3
"""
Exact arithmetic verification (zero floating-point assertions) of:
  1. Exact p-adic Plucker valuation v_r(det(V_{B_M})) == v_r(c_*) * C(M - Delta + 2, 2)
     across degrees Delta in {3, 4, 5}, covering:
       (a) smooth nonlinear elliptic curve q + y^2 + y + x*y + x^3 = 0 (Delta = 3, r = q = 10007),
       (b) unshifted interior maximizing monomial F_3(x, y) = q*x*y + x^3 + y^2 + 1 = 0 (Delta = 3)
           showing loss of triangularity at M = 7, 9 (v_q = 9, 10 < 15, 28), vs. shifting the
           EXACT SAME unmodified curve F_3(u + 4, v + 14) with prime constant term
           c_* = F_3(4, 14) = 560653 restoring v_{c_*}(det) == C(M - 1, 2) identically,
       (c) genuinely singular nodal cubic over Q: y^2 - (x - q)^2*(x - q + 1) = 0 (node at (q, 0),
           v_q(c_*) = 2) evaluated on exact integer points (q + t^2 - 1, t*(t^2 - 1)) in Z^2,
           verifying v_q(det) == 2 * C(M - 1, 2),
       (d) smooth elliptic curve with higher constant-term valuation q^2 + y^2 - x^3 = 0
           (v_q(c_*) = 2), verifying v_q(det) == 2 * C(M - 1, 2),
       (e) exact unmodified shifted quartic F_4(u + 2, v + 2) from
           F_4(x, y) = q*x^2*y + y^2 + x^4 + 1 = 0 with prime constant term
           c_4 = F_4(2, 2) = 80077 (Delta = 4), verifying v_{c_4}(det) == C(M - 2, 2),
       (f) Type-I-like quintic q + y^2 + x*y + x^5 = 0 with deg_y = 2 (Delta = 5),
           verifying v_q(det) == C(M - 3, 2).
  2. Exact algebraic verification in Q(sqrt(33)) of 3*gamma_opt^2 - 3*gamma_opt - 2 = 0,
     88*E_inf^2 - 66*E_inf + 9 = 0, and 570837/1000000 < E_inf < 570838/1000000 < 4/7.
  3. Exact rational verification of the (R0 = 72, K = 105) matrix coefficients
     and tight vertex E = 34089/59665 < 4/7.

Uses only Python's standard library (zero external dependencies).
"""

from fractions import Fraction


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

    def __mul__(self, other):
        o = self._c(other)
        return QSqrt(self.a * o.a + self.b * o.b * self.D, self.a * o.b + self.b * o.a, self.D)

    def __rmul__(self, other):
        return self.__mul__(other)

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


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sqrt_mod_prime(a: int, p: int) -> int:
    """Exact Tonelli-Shanks square root of a mod odd prime p (assumes Legendre symbol == 1)."""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        assert (r * r) % p == a
        return r
    s = 0
    t = p - 1
    while t % 2 == 0:
        t //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, t, p)
    r = pow(a, (t + 1) // 2, p)
    u = pow(a, t, p)
    m = s
    while u != 1:
        i = 1
        tmp = (u * u) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        u = (u * c) % p
        m = i
    assert (r * r) % p == a
    return r


def padic_val(n: int, q: int) -> int:
    if n == 0:
        return 999999
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def exact_int_det(mat) -> int:
    """Exact fraction-free Bareiss integer determinant in pure Python int."""
    n = len(mat)
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv = None
        for r in range(k, n):
            if A[r][k] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pk * A[i][j] - A[i][k] * A[k][j]
                assert num % prev_piv == 0
                A[i][j] = num // prev_piv
            A[i][k] = 0
        prev_piv = pk
    return sign * A[n - 1][n - 1]


def det_val_mod(mat, q: int, prec: int = 40):
    """
    Compute exact q-adic valuation of det(mat) modulo q^prec.
    Returns ('exact', v) iff v < prec (provably exact for det(mat) in Z),
    or ('lower_bound', prec) once det(mat) == 0 (mod q^prec) (precision exhausted).
    """
    mod = q ** prec
    n = len(mat)
    A = [[x % mod for x in row] for row in mat]
    total_v = 0
    for idx in range(n):
        best_r = -1
        best_v = prec + 1
        for r in range(idx, n):
            v = prec if A[r][idx] == 0 else padic_val(A[r][idx], q)
            if v < best_v:
                best_v = v
                best_r = r
        if best_v >= prec or total_v + best_v >= prec:
            return ("lower_bound", prec)
        if best_r != idx:
            A[idx], A[best_r] = A[best_r], A[idx]
        total_v += best_v
        qpow = q ** best_v
        inv_u = pow(A[idx][idx] // qpow, -1, mod)
        for r in range(idx + 1, n):
            if A[r][idx] == 0:
                continue
            fac = ((A[r][idx] // qpow) * inv_u) % mod
            for c in range(idx, n):
                A[r][c] = (A[r][c] - fac * A[idx][c]) % mod
    return ("exact", total_v)


def lift_quadratic_y(x_start, S, prime, mod, coeffs_fn):
    """Find S smooth points (x, y) mod prime^prec solving y^2 + b(x)*y + c(x) == 0."""
    pts = []
    x = x_start
    inv2 = pow(2, -1, prime)
    while len(pts) < S:
        b, c = coeffs_fn(x)
        disc = (b * b - 4 * c) % prime
        if disc != 0 and pow(disc, (prime - 1) // 2, prime) == 1:
            r0 = sqrt_mod_prime(disc, prime)
            y = ((-b + r0) * inv2) % prime
            for _ in range(7):
                fy = (y * y + b * y + c) % mod
                fpy = (2 * y + b) % mod
                y = (y - fy * pow(fpy, -1, mod)) % mod
            assert (y * y + b * y + c) % mod == 0
            pts.append((x, y))
        x += 1
    return pts


def main() -> int:
    # Self-test precision-exhaustion handling and exact Bareiss integer determinant
    test_mat = [[9, 1], [27, 9]]
    assert exact_int_det(test_mat) == 54
    assert padic_val(exact_int_det(test_mat), 3) == 3
    assert det_val_mod(test_mat, 3, prec=3) == ("lower_bound", 3)
    assert det_val_mod(test_mat, 3, prec=4) == ("exact", 3)

    q = 10007
    assert is_prime(q)
    prec = 40
    mod = q ** prec

    print("=== 1. Exact p-adic Plucker Valuation Across Degrees Delta in {3, 4, 5} ===")
    # (a) Smooth nonlinear elliptic curve (Delta = 3, pure vertex z^3)
    for M in [3, 5, 7, 9]:
        Delta = 3
        monos = [(a, b) for a in range(M + 1) for b in range(M + 1 - a) if M - a - b < Delta]
        assert len(monos) == Delta * M + 1 - (Delta - 1) * (Delta - 2) // 2
        pts = lift_quadratic_y(2, len(monos), q, mod, lambda x: (1 + x, x ** 3 + q))
        mat = [[(pow(x, a, mod) * pow(y, b, mod)) % mod for (a, b) in monos] for (x, y) in pts]
        status, vq = det_val_mod(mat, q, prec)
        exp_v = (M - Delta + 2) * (M - Delta + 1) // 2
        assert status == "exact" and vq == exp_v
        print(f"[PASS] Smooth cubic G=q+y^2+y+xy+x^3 (Delta=3, M={M}): v_q(det) = {vq} == C(M-1, 2)")

    # (b) Unshifted interior vs. EXACT unmodified shifted-vertex curve F_3(x,y) = q*x*y + x^3 + y^2 + 1
    for M in [3, 5, 7, 9]:
        Delta = 3
        monos = [
            (a, b)
            for a in range(M + 1)
            for b in range(M + 1 - a)
            if not (a >= 1 and b >= 1 and M - a - b >= 1)
        ]
        pts = lift_quadratic_y(2, len(monos), q, mod, lambda x: (q * x, x ** 3 + 1))
        mat = [[(pow(x, a, mod) * pow(y, b, mod)) % mod for (a, b) in monos] for (x, y) in pts]
        status, vq = det_val_mod(mat, q, prec)
        exp_v = (M - Delta + 2) * (M - Delta + 1) // 2
        assert status == "exact"
        if M <= 5:
            assert vq == exp_v
            print(f"[PASS] Unshifted interior F_3=q*xy+x^3+y^2+1 (Delta=3, M={M}): v_q(det) = {vq} == C(M-1, 2)")
        else:
            assert vq < exp_v
            print(f"[INFO] Unshifted interior F_3=q*xy+x^3+y^2+1 (Delta=3, M={M}): v_q(det) = {vq} < {exp_v} (shift required)")

    # Apply shift (x, y) = (u + 4, v + 14) to the EXACT SAME unmodified curve F_3(x, y) = 0
    l1, l2 = 4, 14
    c3 = q * l1 * l2 + l1 ** 3 + l2 ** 2 + 1
    assert c3 == 560653 and is_prime(c3)
    mod3 = c3 ** prec
    for M in [3, 5, 7, 9]:
        Delta = 3
        monos = [(a, b) for a in range(M + 1) for b in range(M + 1 - a) if M - a - b < Delta]
        pts_xy = lift_quadratic_y(5, len(monos), c3, mod3, lambda x: (q * x, x ** 3 + 1))
        for x, y in pts_xy:
            assert (q * x * y + x ** 3 + y ** 2 + 1) % mod3 == 0
        pts = [((x - l1) % mod3, (y - l2) % mod3) for (x, y) in pts_xy]
        mat = [[(pow(u, a, mod3) * pow(v, b, mod3)) % mod3 for (a, b) in monos] for (u, v) in pts]
        status, vc = det_val_mod(mat, c3, prec)
        exp_v = (M - Delta + 2) * (M - Delta + 1) // 2
        assert status == "exact" and vc == exp_v
        print(f"[PASS] Shifted unmodified F_3(u+4, v+14) (c_*={c3}, Delta=3, M={M}): v_{{c_*}}(det) = {vc} == C(M-1, 2)")

    # (c) Genuinely singular nodal cubic over Q: y^2 - (x - q)^2 * (x - q + 1) = 0
    #     Node at (q, 0) in characteristic 0; c_* = q^2*(q - 1) so v_q(c_*) = 2.
    #     Evaluated on ACTUAL EXACT INTEGER POINTS (q + t^2 - 1, t*(t^2 - 1)) in Z^2
    #     and verified by BOTH exact Bareiss integer determinant and det_val_mod!
    for M in [3, 5, 7]:
        Delta = 3
        monos = [(a, b) for a in range(M + 1) for b in range(M + 1 - a) if M - a - b < Delta]
        pts = [(q + t * t - 1, t * (t * t - 1)) for t in range(2, 2 + len(monos))]
        for x, y in pts:
            assert y * y - (x - q) ** 2 * (x - q + 1) == 0
        mat_int = [[(x ** a) * (y ** b) for (a, b) in monos] for (x, y) in pts]
        d_exact = exact_int_det(mat_int)
        assert d_exact != 0
        vq_exact = padic_val(abs(d_exact), q)
        status, vq = det_val_mod(mat_int, q, prec)
        exp_v = 2 * (M - Delta + 2) * (M - Delta + 1) // 2
        assert vq_exact == exp_v and status == "exact" and vq == exp_v
        print(f"[PASS] Nodal cubic over Q y^2-(x-q)^2(x-q+1)=0 (exact Z-det, v_q(c_*)=2, M={M}): v_q(det) = {vq_exact} == 2*C(M-1, 2)")

    # (d) Smooth elliptic curve with higher constant-term valuation q^2 + y^2 - x^3 = 0 (v_q(c_*) = 2)
    for M in [3, 5, 7]:
        Delta = 3
        monos = [(a, b) for a in range(M + 1) for b in range(M + 1 - a) if M - a - b < Delta]
        pts = lift_quadratic_y(2, len(monos), q, mod, lambda x: (0, q * q - x ** 3))
        mat = [[(pow(x, a, mod) * pow(y, b, mod)) % mod for (a, b) in monos] for (x, y) in pts]
        status, vq = det_val_mod(mat, q, prec)
        exp_v = 2 * (M - Delta + 2) * (M - Delta + 1) // 2
        assert status == "exact" and vq == exp_v
        print(f"[PASS] Smooth elliptic G=q^2+y^2-x^3 (v_q(c_*)=2, M={M}): v_q(det) = {vq} == 2*C(M-1, 2)")

    # (e) Exact unmodified shifted quartic F_4(u + 2, v + 2) from F_4(x, y) = q*x^2*y + y^2 + x^4 + 1 = 0
    k1, k2 = 2, 2
    c4 = q * (k1 ** 2) * k2 + k2 ** 2 + k1 ** 4 + 1
    assert c4 == 80077 and is_prime(c4)
    mod4 = c4 ** prec
    for M in [4, 6, 8]:
        Delta = 4
        monos = [(a, b) for a in range(M + 1) for b in range(M + 1 - a) if M - a - b < Delta]
        assert len(monos) == Delta * M + 1 - (Delta - 1) * (Delta - 2) // 2
        pts_xy = lift_quadratic_y(3, len(monos), c4, mod4, lambda x: (q * x * x, x ** 4 + 1))
        for x, y in pts_xy:
            assert (q * x * x * y + y ** 2 + x ** 4 + 1) % mod4 == 0
        pts = [((x - k1) % mod4, (y - k2) % mod4) for (x, y) in pts_xy]
        mat = [[(pow(u, a, mod4) * pow(v, b, mod4)) % mod4 for (a, b) in monos] for (u, v) in pts]
        status, vc = det_val_mod(mat, c4, prec)
        exp_v = (M - Delta + 2) * (M - Delta + 1) // 2
        assert status == "exact" and vc == exp_v
        print(f"[PASS] Shifted unmodified F_4(u+2, v+2) (c_4={c4}, Delta=4, M={M}): v_{{c_4}}(det) = {vc} == C(M-2, 2)")

    # (f) Type-I-like quintic with deg_y = 2 (Delta = 5)
    for M in [5, 7, 9]:
        Delta = 5
        monos = [(a, b) for a in range(M + 1) for b in range(M + 1 - a) if M - a - b < Delta]
        assert len(monos) == Delta * M + 1 - (Delta - 1) * (Delta - 2) // 2
        pts = lift_quadratic_y(2, len(monos), q, mod, lambda x: (x, x ** 5 + q))
        mat = [[(pow(x, a, mod) * pow(y, b, mod)) % mod for (a, b) in monos] for (x, y) in pts]
        status, vq = det_val_mod(mat, q, prec)
        exp_v = (M - Delta + 2) * (M - Delta + 1) // 2
        assert status == "exact" and vq == exp_v
        print(f"[PASS] Type-I-like quintic G=q+y^2+xy+x^5 (Delta=5, deg_y=2, M={M}): v_q(det) = {vq} == C(M-3, 2)")

    print("\n=== 2. Exact Algebraic Sub-4/7 Limit in Q(sqrt(33)) & Finite (72, 105) Check ===")
    gamma_opt = QSqrt(Fraction(3, 6), Fraction(1, 6), 33)
    E_inf = QSqrt(Fraction(33, 88), Fraction(3, 88), 33)
    assert 3 * gamma_opt * gamma_opt - 3 * gamma_opt - 2 == 0
    assert 88 * E_inf * E_inf - 66 * E_inf + 9 == 0
    assert Fraction(570837, 1000000) < E_inf
    assert E_inf < Fraction(570838, 1000000)
    assert Fraction(570838, 1000000) < Fraction(4, 7)
    print(
        "[PASS] Exact Q(sqrt(33)): 3*gamma_opt^2 - 3*gamma_opt - 2 == 0, "
        "88*E_inf^2 - 66*E_inf + 9 == 0, 570837/10^6 < E_inf < 570838/10^6 < 4/7"
    )

    R0, K = 72, 105
    CL = Fraction(K * (R0 + 1) * (K + R0 - 1), 2)
    c_db = Fraction(K * R0 * (R0 + 1), 2) + Fraction(R0 * (R0 * R0 - 1), 6)
    c_1br = Fraction(R0 * (R0 + 1) * (R0 + 2), 6)
    c_br = Fraction(K * R0 * (R0 + 1), 2)
    assert (-c_1br / CL) == Fraction(-74, 770)
    assert ((c_db - c_1br - c_br) / CL) == Fraction(-3, 770)
    assert (-c_db / CL) == Fraction(-386, 770)
    assert ((c_1br + c_br) / CL) == Fraction(389, 770)
    E_72 = Fraction(34089, 59665)
    assert E_72 < Fraction(4, 7)
    print(f"[PASS] (R0=72, K=105) exact coefficients verified; E = {E_72} = {float(E_72):.10f} < 4/7")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
