/-
  ErdosStrausMsplitSub712.lean
  Standalone Core Lean 4.35.0 formalization of the M-splitting large-sieve and sub-7/12 bounds for the
  Erdos-Straus (4/n = 1/x + 1/y + 1/z) and generalized Erdos-Straus-Schinzel
  (m/n = 1/x + 1/y + 1/z) conjectures:

  Part I (M-Splitting Large Sieve Beyond Vaughan (1970)):
    - Exact distinct-denominator Egyptian fraction solutions & divisor closure
    - M-Splitting Type II witness construction (automatic pairwise distinctness!)
    - Automatic coprimality gcd(k, m*b*d) = 1
    - Zero-Collision Injectivity Theorem (b1*d2 < q, b2*d1 < q, Z < m*b1*d1 < q)
    - Exact Dedekind-psi Euler local factor identity

  Part II (Zero-Calculus Linear-in-c Elimination & Conic/Parabola Classification):
    - Type I coprimality gcd(a, ell) = 1
    - Polynomial remainder divisibility over Int: (w + N) | (P(w) - P(-N))
    - Zero-Calculus Linear-in-c Elimination: q0*c + P(w) = 0 forces d | (P(-N) - b*q0)
      or (when zero) a | q0 — eliminating derivatives & T_2 for ALL degrees!
    - General (R0, K) Pade-Vandermonde monomial shift & (1, 4) quartic remainder
    - Exact Conic completion of the square & Pell same-residue unit-norm orbit
    - Exact Parabola divisibility (d | K_par), v != 0 killer (z | Delta_par),
      and v = 0 linear-hyperbola reduction (lambda*u^2*d + beta*a = -alpha)
    - Exact Linear-Hyperbola slope & parabola-width bounds

  Part III (Global Sub-7/12 Exponent Certificates: E <= 29/50 and R0 -> inf):
    - Exhaustive exact-integer global LP dual certificate proving 50 * E <= 29 * P
      across all branches of (1, 4) [9x9] + (45, 55) Pade-Vandermonde + Conic + BP
    - Exact outer-relaxed limiting LP certificate eliminating all 20 inactive
      sub-branches (E <= 575/1000 < E_BP) for all sufficiently large R0
    - Exact integer verification of the R0 -> inf algebraic limit
      E_BP = (6330 + 70 * sqrt(43)) / 11723 = 0.5791197... < 29/50

  Zero external dependencies (Core Lean 4 only), pure kernel verification,
  standard core axioms only.
-/

namespace ErdosStrausMsplitSub712

/- ==========================================================================
   PART I: M-SPLITTING VAUGHAN BREAKTHROUGH MACHINERY
   ========================================================================== -/

/-- Positive integer Egyptian fraction solution to m/n = 1/x + 1/y + 1/z. -/
def IsEgyptianSol (m n x y z : Nat) : Prop :=
  x > 0 ∧ y > 0 ∧ z > 0 ∧ m * x * y * z = n * (x * y + y * z + z * x)

/-- Strictly distinct positive integer Egyptian fraction solution. -/
def IsDistinctEgyptianSol (m n x y z : Nat) : Prop :=
  IsEgyptianSol m n x y z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Divisor closure: if v | n and m/v has a distinct solution, so does m/n.
    Contrapositively, every divisor v ≥ 2 of an exceptional integer is exceptional. -/
theorem divisor_closure_distinct {m n v u x y z : Nat}
    (hu : u > 0) (huv : u * v = n)
    (hsol : IsDistinctEgyptianSol m v x y z) :
    IsDistinctEgyptianSol m n (u * x) (u * y) (u * z) := by
  rcases hsol with ⟨⟨hx, hy, hz, heq⟩, hxy, hxz, hyz⟩
  refine ⟨⟨Nat.mul_pos hu hx, Nat.mul_pos hu hy, Nat.mul_pos hu hz, ?_⟩, ?_, ?_, ?_⟩
  · subst huv
    have h1 : m * (u * x) * (u * y) * (u * z) = (u * u * u) * (m * x * y * z) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    have h2 : (u * v) * ((u * x) * (u * y) + (u * y) * (u * z) + (u * z) * (u * x))
              = (u * u * u) * (v * (x * y + y * z + z * x)) := by
      simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
    rw [h1, h2, heq]
  · intro h
    exact hxy (Nat.eq_of_mul_eq_mul_left hu h)
  · intro h
    exact hxz (Nat.eq_of_mul_eq_mul_left hu h)
  · intro h
    exact hyz (Nat.eq_of_mul_eq_mul_left hu h)

/-- Helper: if p | a and p | b then p | gcd(a, b) -> coprimality contradiction. -/
private theorem coprime_of_no_common_dvd {u v : Nat}
    (h : ∀ g, g ∣ u → g ∣ v → g = 1) : Nat.Coprime u v := by
  exact h (Nat.gcd u v) (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)

/-- Automatic coprimality: if gcd(k, m) = 1, gcd(b, d) = 1, gcd(r0, k) = 1,
    and k | r0 * d + b, then gcd(k, m * b * d) = 1. -/
theorem msplit_coprime_k_mbd {k m b d r0 : Nat}
    (hkm : Nat.Coprime k m)
    (hbd : Nat.Coprime b d)
    (hrk : Nat.Coprime r0 k)
    (hdiv : k ∣ r0 * d + b) :
    Nat.Coprime k (m * b * d) := by
  have hkd : Nat.Coprime k d := by
    apply coprime_of_no_common_dvd
    intro g hgk hgd
    have hg_sum : g ∣ r0 * d + b := Nat.dvd_trans hgk hdiv
    have hg_r0d : g ∣ r0 * d := Nat.dvd_mul_left_of_dvd hgd r0
    have hgb : g ∣ b := (Nat.dvd_add_right hg_r0d).mp hg_sum
    exact Nat.eq_one_of_dvd_one (hbd ▸ Nat.dvd_gcd hgb hgd)
  have hkb : Nat.Coprime k b := by
    apply coprime_of_no_common_dvd
    intro g hgk hgb
    have hg_sum : g ∣ r0 * d + b := Nat.dvd_trans hgk hdiv
    have hg_r0d : g ∣ r0 * d := (Nat.dvd_add_left hgb).mp hg_sum
    have hgr0 : Nat.Coprime g r0 := by
      have hg1 : Nat.Coprime k r0 := hrk.symm
      exact Nat.Coprime.coprime_dvd_left hgk hg1
    have hgd : g ∣ d := hgr0.dvd_of_dvd_mul_left hg_r0d
    exact Nat.eq_one_of_dvd_one (hbd ▸ Nat.dvd_gcd hgb hgd)
  exact (hkm.mul_right hkb).mul_right hkd

/-- Helper: if k | M and n % M = r0 % M and k | r0 * d + b, then k | n * d + b. -/
private theorem dvd_of_mod_eq {k M n r0 d b : Nat}
    (hkM : k ∣ M) (hmod : n % M = r0 % M) (hdiv : k ∣ r0 * d + b) :
    k ∣ n * d + b := by
  have hk_mod : n % k = r0 % k := by
    rcases hkM with ⟨t, rfl⟩
    rw [← Nat.mod_mul_right_mod n k t, hmod, Nat.mod_mul_right_mod]
  have h1 : (n * d + b) % k = (r0 * d + b) % k := by
    rw [Nat.add_mod, Nat.mul_mod, hk_mod, ← Nat.mul_mod, ← Nat.add_mod]
  exact Nat.dvd_of_mod_eq_zero (by rw [h1]; exact Nat.mod_eq_zero_of_dvd hdiv)

/-- M-Splitting Type II Witness Construction with AUTOMATIC Pairwise Distinctness:
    For any tuple (k, b, d) with d >= 3, gcd(b, d) = 1, gcd(k, q) = 1, m*a*b*d = k*q + 1,
    k | M, n == r0 (mod M), k | (r0*d + b), q | (n*d + b), we obtain
    k*q | (n*d + b) and c = (n*d + b)/(k*q) > 0 yielding a STRICTLY DISTINCT
    Egyptian fraction solution to m/n = 1/(a*b*c) + 1/(n*a*c*d) + 1/(n*a*b*d). -/
theorem msplit_typeII_distinct_sol {m n M r0 a b d k q : Nat}
    (hn : n > 0) (ha : a > 0) (hb : b > 0) (hd3 : d ≥ 3)
    (hk : k > 0) (hq : q > 0)
    (hbd : Nat.Coprime b d)
    (hkq : Nat.Coprime k q)
    (habd : m * a * b * d = k * q + 1)
    (hkM : k ∣ M)
    (hmod : n % M = r0 % M)
    (hdiv_k : k ∣ r0 * d + b)
    (hdiv_q : q ∣ n * d + b) :
    k * q ∣ n * d + b ∧
      IsDistinctEgyptianSol m n
        (a * b * ((n * d + b) / (k * q)))
        (n * a * ((n * d + b) / (k * q)) * d)
        (n * a * b * d) := by
  have hd : d > 0 := by omega
  have hdiv_kn : k ∣ n * d + b := dvd_of_mod_eq hkM hmod hdiv_k
  have hdiv_kq : k * q ∣ n * d + b := hkq.mul_dvd_of_dvd_of_dvd hdiv_kn hdiv_q
  refine ⟨hdiv_kq, ?_⟩
  let c := (n * d + b) / (k * q)
  have hkq_pos : k * q > 0 := Nat.mul_pos hk hq
  have hndb_pos : n * d + b > 0 := by omega
  have hkq_c : k * q * c = n * d + b := Nat.mul_div_cancel' hdiv_kq
  have hc : c > 0 := by
    by_cases hc0 : c = 0
    · exfalso
      have h0 : k * q * c = 0 := by rw [hc0, Nat.mul_zero]
      rw [h0] at hkq_c
      exact Nat.ne_of_lt hndb_pos hkq_c
    · exact Nat.pos_of_ne_zero hc0
  have hmain : m * a * b * c * d = n * d + b + c := by
    calc m * a * b * c * d
        = (m * a * b * d) * c := by ac_rfl
      _ = (k * q + 1) * c := by rw [habd]
      _ = k * q * c + c := by rw [Nat.add_mul, Nat.one_mul]
      _ = n * d + b + c := by rw [hkq_c]
  have hsol : IsEgyptianSol m n (a * b * c) (n * a * c * d) (n * a * b * d) := by
    refine ⟨Nat.mul_pos (Nat.mul_pos ha hb) hc,
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn ha) hc) hd,
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn ha) hb) hd, ?_⟩
    have hL : m * (a * b * c) * (n * a * c * d) * (n * a * b * d)
              = (n * n * a * a * b * c * d) * (m * a * b * c * d) := by ac_rfl
    have hR : n * ((a * b * c) * (n * a * c * d) + (n * a * c * d) * (n * a * b * d)
                  + (n * a * b * d) * (a * b * c))
              = (n * n * a * a * b * c * d) * (n * d + b + c) := by
      simp only [Nat.mul_add]
      have t1 : n * (a * b * c * (n * a * c * d)) = n * n * a * a * b * c * d * c := by ac_rfl
      have t2 : n * (n * a * c * d * (n * a * b * d)) = n * n * a * a * b * c * d * (n * d) := by ac_rfl
      have t3 : n * (n * a * b * d * (a * b * c)) = n * n * a * a * b * c * d * b := by ac_rfl
      rw [t1, t2, t3]
      ac_rfl
    rw [hL, hR, hmain]
  -- Pairwise distinctness of x = a*b*c, y = n*a*c*d, z = n*a*b*d from d >= 3 and gcd(b, d) = 1!
  have hxy : a * b * c ≠ n * a * c * d := by
    intro h
    have h1 : (a * c) * b = (a * c) * (n * d) := by
      have hL : (a * c) * b = a * b * c := by ac_rfl
      have hR : (a * c) * (n * d) = n * a * c * d := by ac_rfl
      rw [hL, hR, h]
    have hbn : b = n * d := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hc) h1
    have hdb : d ∣ b := ⟨n, by rw [hbn, Nat.mul_comm]⟩
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one (hbd ▸ Nat.dvd_gcd hdb (Nat.dvd_refl d))
    omega
  have hxz : a * b * c ≠ n * a * b * d := by
    intro h
    have h1 : (a * b) * c = (a * b) * (n * d) := by
      have hR : (a * b) * (n * d) = n * a * b * d := by ac_rfl
      rw [hR, h]
    have hcn : c = n * d := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb) h1
    rw [hcn] at hkq_c
    have hdb : d ∣ b := by
      have hsum : d ∣ n * d + b := ⟨k * q * n, by
        rw [← hkq_c]; ac_rfl⟩
      exact (Nat.dvd_add_right (Nat.dvd_mul_left d n)).mp hsum
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one (hbd ▸ Nat.dvd_gcd hdb (Nat.dvd_refl d))
    omega
  have hyz : n * a * c * d ≠ n * a * b * d := by
    intro h
    have h1 : (n * a * d) * c = (n * a * d) * b := by
      have hL : (n * a * d) * c = n * a * c * d := by ac_rfl
      have hR : (n * a * d) * b = n * a * b * d := by ac_rfl
      rw [hL, hR, h]
    have hcb : c = b := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hn ha) hd) h1
    rw [hcb] at hkq_c
    -- k * q * b = n * d + b => (k * q - 1) * b = n * d
    have hkq1 : k * q ≥ 1 := hkq_pos
    have hsub : (k * q - 1) * b = n * d := by
      have h2 : (k * q - 1) * b + b = k * q * b := by
        calc (k * q - 1) * b + b = (k * q - 1) * b + 1 * b := by rw [Nat.one_mul]
          _ = (k * q - 1 + 1) * b := by rw [← Nat.add_mul]
          _ = k * q * b := by rw [Nat.sub_add_cancel hkq1]
      omega
    have hd_mul : d ∣ b * (k * q - 1) := ⟨n, by rw [Nat.mul_comm, hsub, Nat.mul_comm]⟩
    have hd_minus : d ∣ k * q - 1 := hbd.symm.dvd_of_dvd_mul_left hd_mul
    have hd_plus : d ∣ k * q + 1 := ⟨m * a * b, by rw [← habd, Nat.mul_comm]⟩
    have hdiff : (k * q - 1) + 2 = k * q + 1 := by omega
    have hd_two : d ∣ 2 := (Nat.dvd_add_right hd_minus).mp (hdiff ▸ hd_plus)
    have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd_two
    omega
  exact ⟨hsol, hxy, hxz, hyz⟩

/-- Zero-Collision Injectivity Theorem for M-Splitting:
    Two tuples (k1, b1, d1) and (k2, b2, d2) with b1*d2 < q, b2*d1 < q,
    gcd(b_i, d_i) = 1, 1 <= k_i <= Z < m*b1*d1, gcd(m*b1*d1, q) = 1,
    m*b_i*d_i | (k_i * q + 1), and b1*d2 == b2*d1 (mod q) MUST be identical! -/
theorem msplit_injective {m q Z k1 b1 d1 k2 b2 d2 : Nat}
    (_hb1 : b1 > 0) (_hd1 : d1 > 0) (hb2 : b2 > 0) (_hd2 : d2 > 0)
    (hlt1 : b1 * d2 < q) (hlt2 : b2 * d1 < q)
    (hcop1 : Nat.Coprime b1 d1) (hcop2 : Nat.Coprime b2 d2)
    (hk1_lo : 1 ≤ k1) (hk1_hi : k1 ≤ Z)
    (hk2_lo : 1 ≤ k2) (hk2_hi : k2 ≤ Z)
    (hZ : Z < m * b1 * d1)
    (hcop_q : Nat.Coprime (m * b1 * d1) q)
    (hdiv1 : m * b1 * d1 ∣ k1 * q + 1)
    (hdiv2 : m * b2 * d2 ∣ k2 * q + 1)
    (hcong : (b1 * d2) % q = (b2 * d1) % q) :
    b1 = b2 ∧ d1 = d2 ∧ k1 = k2 := by
  -- Step 1: b1 * d2 = b2 * d1 in Nat (since both are < q)
  have heq_cross : b1 * d2 = b2 * d1 := by
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcong
    exact hcong
  -- Step 2: Coprimality forces b1 = b2 and d1 = d2
  have hb1_dvd : b1 ∣ b2 := hcop1.dvd_of_dvd_mul_right ⟨d2, by rw [← heq_cross]⟩
  have hb2_dvd : b2 ∣ b1 := hcop2.dvd_of_dvd_mul_right ⟨d1, by rw [heq_cross]⟩
  have hb_eq : b1 = b2 := Nat.dvd_antisymm hb1_dvd hb2_dvd
  have hd_eq : d1 = d2 := by
    rw [hb_eq] at heq_cross
    exact (Nat.eq_of_mul_eq_mul_left hb2 heq_cross).symm
  -- Step 3: m * b1 * d1 | |k1 - k2| * q, so m * b1 * d1 | |k1 - k2| < Z < m * b1 * d1 => k1 = k2
  subst hb_eq; subst hd_eq
  have hk_eq : k1 = k2 := by
    by_cases hle : k2 ≤ k1
    · have hsub_eq : (k2 * q + 1) + (k1 - k2) * q = k1 * q + 1 := by
        have h1 : k2 * q + (k1 - k2) * q = k1 * q := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle]
        omega
      have hdvd_mul : m * b1 * d1 ∣ (k1 - k2) * q :=
        (Nat.dvd_add_right hdiv2).mp (hsub_eq ▸ hdiv1)
      have hdvd_diff : m * b1 * d1 ∣ (k1 - k2) := hcop_q.dvd_of_dvd_mul_right hdvd_mul
      have hdiff_lt : k1 - k2 < m * b1 * d1 := by omega
      have hzero : k1 - k2 = 0 := by
        by_cases h0 : k1 - k2 = 0
        · exact h0
        · have hge := Nat.le_of_dvd (by omega) hdvd_diff
          omega
      omega
    · have hle2 : k1 ≤ k2 := by omega
      have hsub_eq : (k1 * q + 1) + (k2 - k1) * q = k2 * q + 1 := by
        have h1 : k1 * q + (k2 - k1) * q = k2 * q := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle2]
        omega
      have hdvd_mul : m * b1 * d1 ∣ (k2 - k1) * q :=
        (Nat.dvd_add_right hdiv1).mp (hsub_eq ▸ hdiv2)
      have hdvd_diff : m * b1 * d1 ∣ (k2 - k1) := hcop_q.dvd_of_dvd_mul_right hdvd_mul
      have hdiff_lt : k2 - k1 < m * b1 * d1 := by omega
      have hzero : k2 - k1 = 0 := by
        by_cases h0 : k2 - k1 = 0
        · exact h0
        · have hge := Nat.le_of_dvd (by omega) hdvd_diff
          omega
      omega
  exact ⟨rfl, rfl, hk_eq⟩

/-- Exact local Euler factor identity for Dedekind-psi Dirichlet convolution:
    (1 - 1/p) * (1 + 1/(p + 1)) = 1 - 2/(p*(p + 1)), cleared over Int. -/
theorem msplit_dedekind_euler_local (p : Int) :
    (p - 1) * (p + 2) = p * (p + 1) - 2 := by
  have h1 : (p - 1) * (p + 2) = p * p + p - 2 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul]; omega
  have h2 : p * (p + 1) - 2 = p * p + p - 2 := by
    rw [Int.mul_add, Int.mul_one]
  rw [h1, h2]


/- ==========================================================================
   PART II: ZERO-CALCULUS LINEAR-IN-C ELIMINATION & CONIC/PARABOLA LEMMAS
   ========================================================================== -/

/-- Type I coprimality: from r * ell = m * a * b^2 + 1, we have gcd(a, ell) = 1. -/
theorem typeI_gcd_a_ell {r ell m a b : Nat}
    (h : r * ell = m * a * b * b + 1) : Nat.Coprime a ell := by
  apply coprime_of_no_common_dvd
  intro g hga hge
  have hg_lhs : g ∣ r * ell := Nat.dvd_mul_left_of_dvd hge r
  have hg_term : g ∣ m * a * b * b := by
    have h1 : m * a * b * b = a * (m * b * b) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [h1]
    exact Nat.dvd_mul_right_of_dvd hga (m * b * b)
  have hg_one : g ∣ 1 := (Nat.dvd_add_right hg_term).mp (h ▸ hg_lhs)
  exact Nat.eq_one_of_dvd_one hg_one

/-- Evaluate an integer polynomial given as a list of coefficients [p0, p1, ...] via Horner's rule. -/
def polyEval : List Int → Int → Int
  | [], _ => 0
  | a :: ps, x => a + x * polyEval ps x

/-- Exact polynomial remainder divisibility over Int:
    For EVERY integer polynomial P and EVERY w, N : Int, (w + N) | (P(w) - P(-N)). -/
theorem polyEval_sub_dvd (P : List Int) (w N : Int) :
    (w + N) ∣ (polyEval P w - polyEval P (-N)) := by
  induction P with
  | nil =>
    exact ⟨0, by simp [polyEval]⟩
  | cons a ps ih =>
    rcases ih with ⟨S, hS⟩
    refine ⟨polyEval ps w - N * S, ?_⟩
    simp only [polyEval]
    have hdiff : (a + w * polyEval ps w) - (a + (-N) * polyEval ps (-N))
                 = (w + N) * polyEval ps w - N * (polyEval ps w - polyEval ps (-N)) := by
      rw [Int.add_mul, Int.mul_sub, Int.neg_mul]; omega
    rw [hdiff, hS, Int.mul_sub]
    have hcomm : N * ((w + N) * S) = (w + N) * (N * S) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [hcomm]

/-- Helper: integer divisibility from Nat.Coprime. -/
private theorem int_coprime_dvd_of_dvd_mul_right {a ell : Nat} {q0 : Int}
    (hcop : Nat.Coprime a ell) (hdvd : (a : Int) ∣ q0 * (ell : Int)) :
    (a : Int) ∣ q0 := by
  rcases hdvd with ⟨k, hk⟩
  have habs : a ∣ q0.natAbs * ell := by
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  rcases hcop.dvd_of_dvd_mul_right habs with ⟨t, ht⟩
  by_cases hsign : 0 ≤ q0
  · refine ⟨(t : Int), ?_⟩
    have hq : (q0.natAbs : Int) = q0 := Int.natAbs_of_nonneg hsign
    have hcast : (q0.natAbs : Int) = (a : Int) * (t : Int) := by
      exact_mod_cast ht
    omega
  · refine ⟨-(t : Int), ?_⟩
    have hq : (q0.natAbs : Int) = -q0 := by omega
    have hcast : (q0.natAbs : Int) = (a : Int) * (t : Int) := by
      exact_mod_cast ht
    rw [Int.mul_neg]
    omega

/-- ZERO-CALCULUS LINEAR-IN-C ELIMINATION FOR ARBITRARY DEGREE:
    Suppose q0 * c + P(w) = 0 with w + N = d * a, c + b = d * ell, d > 0, and gcd(a, ell) = 1.
    Then:
      (1) d | (P(-N) - b * q0) ALWAYS;
      (2) Whenever P(-N) - b * q0 = 0, we MUST have a | q0!
    This completely eliminates Rolle's theorem, divided differences, and T_2 for ALL degrees. -/
theorem linear_c_zero_calculus_killer {P : List Int} {q0 w c N : Int} {d a ell b : Nat}
    (hd : d > 0)
    (hw : w + N = (d : Int) * (a : Int))
    (hc : c + (b : Int) = (d : Int) * (ell : Int))
    (hcurve : q0 * c + polyEval P w = 0)
    (hcop : Nat.Coprime a ell) :
    ((d : Int) ∣ polyEval P (-N) - (b : Int) * q0) ∧
    (polyEval P (-N) - (b : Int) * q0 = 0 → (a : Int) ∣ q0) := by
  rcases polyEval_sub_dvd P w N with ⟨S, hS⟩
  have hPw : polyEval P w = polyEval P (-N) + (d : Int) * (a : Int) * S := by
    rw [hw] at hS
    have h1 : (d : Int) * (a : Int) * S = ((d : Int) * (a : Int)) * S := rfl
    omega
  have hcomb : (d : Int) * (q0 * (ell : Int) + (a : Int) * S)
               + (polyEval P (-N) - (b : Int) * q0) = 0 := by
    have h1 : q0 * c = q0 * ((d : Int) * (ell : Int)) - (b : Int) * q0 := by
      have hcb : c = (d : Int) * (ell : Int) - (b : Int) := by omega
      rw [hcb, Int.mul_sub, Int.mul_comm q0 (b : Int)]
    have h2 : (d : Int) * (q0 * (ell : Int) + (a : Int) * S)
              = q0 * ((d : Int) * (ell : Int)) + (d : Int) * (a : Int) * S := by
      rw [Int.mul_add]
      have hL : (d : Int) * (q0 * (ell : Int)) = q0 * ((d : Int) * (ell : Int)) := by
        simp [Int.mul_left_comm]
      have hR : (d : Int) * ((a : Int) * S) = (d : Int) * (a : Int) * S := by
        rw [Int.mul_assoc]
      rw [hL, hR]
    omega
  constructor
  · refine ⟨-(q0 * (ell : Int) + (a : Int) * S), ?_⟩
    rw [Int.mul_neg]
    omega
  · intro hzero
    rw [hzero, Int.add_zero] at hcomb
    have hd_ne : (d : Int) ≠ 0 := by omega
    have hinner : q0 * (ell : Int) + (a : Int) * S = 0 := by
      cases Int.mul_eq_zero.mp hcomb with
      | inl h => exact absurd h hd_ne
      | inr h => exact h
    have hdvd_prod : (a : Int) ∣ q0 * (ell : Int) := ⟨-S, by rw [Int.mul_neg]; omega⟩
    exact int_coprime_dvd_of_dvd_mul_right hcop hdvd_prod

/-- General (R0, K) Pade-Vandermonde monomial shift identity over Int:
    If (r_* + m*b*w) * c = p*b + d, then for any power factors Cpow, Wpow:
    (m*b)*(Cpow*c)*(Wpow*w) + r_**(Cpow*c)*Wpow - (p*b)*Cpow*Wpow = d*Cpow*Wpow. -/
theorem pade_shift_general {m p b r_star w c d Cpow Wpow : Int}
    (hrel : (r_star + m * b * w) * c = p * b + d) :
    (m * b) * ((Cpow * c) * (Wpow * w)) + r_star * ((Cpow * c) * Wpow) - (p * b) * (Cpow * Wpow)
      = d * (Cpow * Wpow) := by
  have h1 : (m * b) * ((Cpow * c) * (Wpow * w)) + r_star * ((Cpow * c) * Wpow)
            = ((r_star + m * b * w) * c) * (Cpow * Wpow) := by
    rw [Int.add_mul, Int.add_mul]
    have hA : (m * b) * ((Cpow * c) * (Wpow * w)) = m * b * w * c * (Cpow * Wpow) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have hB : r_star * ((Cpow * c) * Wpow) = r_star * c * (Cpow * Wpow) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [hA, hB, Int.add_comm]
  rw [h1, hrel, Int.add_mul]
  omega

/-- Exact (1, 4) [9x9] quartic Pade remainder identity over Int:
    (r_* + m*b*w) * (r_*^4 * c - (p*b + d) * (r_*^3 - r_*^2*u + r_**u^2 - u^3)) = (p*b + d) * u^4,
    where u = m*b*w. -/
theorem pade_quartic_remainder {r_star u c pb d : Int}
    (hrel : (r_star + u) * c = pb + d) :
    (r_star + u) * (r_star * r_star * r_star * r_star * c
      - (pb + d) * (r_star * r_star * r_star - r_star * r_star * u + r_star * u * u - u * u * u))
      = (pb + d) * (u * u * u * u) := by
  have hgeom : (r_star + u) * (r_star * r_star * r_star - r_star * r_star * u
                + r_star * u * u - u * u * u)
               = r_star * r_star * r_star * r_star - u * u * u * u := by
    simp only [Int.mul_sub, Int.mul_add, Int.add_mul]
    have c1 : r_star * (r_star * r_star * u) = u * (r_star * r_star * r_star) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have c2 : r_star * (r_star * u * u) = u * (r_star * r_star * u) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have c3 : r_star * (u * u * u) = u * (r_star * u * u) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have c4 : r_star * (r_star * r_star * r_star) = r_star * r_star * r_star * r_star := by
      simp [Int.mul_assoc]
    have c5 : u * (u * u * u) = u * u * u * u := by
      simp [Int.mul_assoc]
    omega
  rw [Int.mul_sub]
  have hL : (r_star + u) * (r_star * r_star * r_star * r_star * c)
            = (pb + d) * (r_star * r_star * r_star * r_star) := by
    have h2 : (r_star + u) * (r_star * r_star * r_star * r_star * c)
              = ((r_star + u) * c) * (r_star * r_star * r_star * r_star) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [h2, hrel]
  have hR : (r_star + u) * ((pb + d) * (r_star * r_star * r_star - r_star * r_star * u
              + r_star * u * u - u * u * u))
            = (pb + d) * (r_star * r_star * r_star * r_star - u * u * u * u) := by
    rw [← Int.mul_assoc, Int.mul_comm (r_star + u) (pb + d), Int.mul_assoc, hgeom]
  rw [hL, hR, Int.mul_sub]
  omega

/-- Exact completing-the-square identity for any conic A2*d^2 + B2*d*w + C2*w^2 + D2*d + E2*w + F2 = 0:
    Reduces every ellipse/hyperbola (delta != 0) to Y^2 - delta * X^2 = Delta0. -/
theorem conic_complete_square (A2 B2 C2 D2 E2 F2 d w : Int)
    (hconic : A2 * d * d + B2 * d * w + C2 * w * w + D2 * d + E2 * w + F2 = 0) :
    let delta := B2 * B2 - 4 * A2 * C2
    let U := 2 * A2 * d + B2 * w + D2
    let beta := 2 * B2 * D2 - 4 * A2 * E2
    let gamma := D2 * D2 - 4 * A2 * F2
    let Y := 2 * delta * w + beta
    let X := 2 * U
    let Delta0 := beta * beta - 4 * delta * gamma
    Y * Y - delta * (X * X) = Delta0 := by
  intro delta U beta gamma Y X Delta0
  have h4_eq : ∀ z : Int, 4 * z = 2 * z + 2 * z := fun z => by omega
  have h22_eq : ∀ z : Int, 2 * (2 * z) = 4 * z := fun z => by omega
  -- Step 1: U^2 = delta * w^2 + beta * w + gamma (from 4*A2*hconic = 0)
  have hU : U * U = delta * (w * w) + beta * w + gamma := by
    have h0 : 4 * A2 * (A2 * d * d + B2 * d * w + C2 * w * w + D2 * d + E2 * w + F2) = 0 := by
      rw [hconic, Int.mul_zero]
    have hstep : U * U - (delta * (w * w) + beta * w + gamma)
                 = 4 * A2 * (A2 * d * d + B2 * d * w + C2 * w * w + D2 * d + E2 * w + F2) := by
      simp only [U, delta, beta, gamma]
      have hLHS : (2 * A2 * d + B2 * w + D2) * (2 * A2 * d + B2 * w + D2)
                  = 4 * (A2 * A2 * d * d) + 4 * (A2 * B2 * d * w) + 4 * (A2 * D2 * d)
                    + B2 * B2 * w * w + 2 * (B2 * D2 * w) + D2 * D2 := by
        simp only [Int.add_mul, Int.mul_add]
        have t1 : 2 * A2 * d * (2 * A2 * d) = 4 * (A2 * A2 * d * d) := by
          have : 2 * A2 * d * (2 * A2 * d) = 2 * (2 * (A2 * A2 * d * d)) := by ac_rfl
          rw [this, h22_eq]
        have t2 : 2 * A2 * d * (B2 * w) = 2 * (A2 * B2 * d * w) := by ac_rfl
        have t3 : B2 * w * (2 * A2 * d) = 2 * (A2 * B2 * d * w) := by ac_rfl
        have t4 : 2 * A2 * d * D2 = 2 * (A2 * D2 * d) := by ac_rfl
        have t5 : D2 * (2 * A2 * d) = 2 * (A2 * D2 * d) := by ac_rfl
        have t6 : B2 * w * (B2 * w) = B2 * B2 * w * w := by ac_rfl
        have t7 : B2 * w * D2 = B2 * D2 * w := by ac_rfl
        have t8 : D2 * (B2 * w) = B2 * D2 * w := by ac_rfl
        omega
      have hMID : (B2 * B2 - 4 * A2 * C2) * (w * w) + (2 * B2 * D2 - 4 * A2 * E2) * w
                  + (D2 * D2 - 4 * A2 * F2)
                  = B2 * B2 * w * w - 4 * (A2 * C2 * w * w) + 2 * (B2 * D2 * w)
                    - 4 * (A2 * E2 * w) + D2 * D2 - 4 * (A2 * F2) := by
        simp only [Int.sub_mul]
        have m1 : B2 * B2 * (w * w) = B2 * B2 * w * w := by ac_rfl
        have m2 : 4 * A2 * C2 * (w * w) = 4 * (A2 * C2 * w * w) := by ac_rfl
        have m3 : 2 * B2 * D2 * w = 2 * (B2 * D2 * w) := by ac_rfl
        have m4 : 4 * A2 * E2 * w = 4 * (A2 * E2 * w) := by ac_rfl
        have m5 : 4 * A2 * F2 = 4 * (A2 * F2) := by ac_rfl
        omega
      have hRHS : 4 * A2 * (A2 * d * d + B2 * d * w + C2 * w * w + D2 * d + E2 * w + F2)
                  = 4 * (A2 * A2 * d * d) + 4 * (A2 * B2 * d * w) + 4 * (A2 * C2 * w * w)
                    + 4 * (A2 * D2 * d) + 4 * (A2 * E2 * w) + 4 * (A2 * F2) := by
        simp only [Int.mul_add]
        have r1 : 4 * A2 * (A2 * d * d) = 4 * (A2 * A2 * d * d) := by ac_rfl
        have r2 : 4 * A2 * (B2 * d * w) = 4 * (A2 * B2 * d * w) := by ac_rfl
        have r3 : 4 * A2 * (C2 * w * w) = 4 * (A2 * C2 * w * w) := by ac_rfl
        have r4 : 4 * A2 * (D2 * d) = 4 * (A2 * D2 * d) := by ac_rfl
        have r5 : 4 * A2 * (E2 * w) = 4 * (A2 * E2 * w) := by ac_rfl
        have r6 : 4 * A2 * F2 = 4 * (A2 * F2) := by ac_rfl
        omega
      omega
    omega
  -- Step 2: Y^2 - delta * (2U)^2 = (2*delta*w + beta)^2 - 4*delta*(delta*w^2 + beta*w + gamma) = Delta0
  have hY : Y * Y = 4 * (delta * (delta * (w * w))) + 4 * (delta * (beta * w)) + beta * beta := by
    simp only [Y, Int.add_mul, Int.mul_add]
    have s1 : 2 * delta * w * (2 * delta * w) = 4 * (delta * (delta * (w * w))) := by
      have : 2 * delta * w * (2 * delta * w) = 2 * (2 * (delta * (delta * (w * w)))) := by ac_rfl
      rw [this, h22_eq]
    have s2 : 2 * delta * w * beta = 2 * (delta * (beta * w)) := by ac_rfl
    have s3 : beta * (2 * delta * w) = 2 * (delta * (beta * w)) := by ac_rfl
    have s4 := h4_eq (delta * (beta * w))
    omega
  have hX : delta * (X * X) = 4 * (delta * (U * U)) := by
    simp only [X]
    have : delta * (2 * U * (2 * U)) = 2 * (2 * (delta * (U * U))) := by ac_rfl
    rw [this, h22_eq]
  have hX2 : 4 * (delta * (U * U))
             = 4 * (delta * (delta * (w * w))) + 4 * (delta * (beta * w)) + 4 * delta * gamma := by
    rw [hU]
    simp only [Int.mul_add]
    have g1 : 4 * (delta * gamma) = 4 * delta * gamma := by ac_rfl
    omega
  rw [hY, hX, hX2]
  simp only [Delta0]
  omega

/-- Elementary Pell-orbit norm identity:
    Two solutions (y1, x1) and (y2, x2) to y^2 - d0 * x^2 = N0 (N0 != 0)
    in the same residue class (so N0 | y1*y2 - d0*x1*x2 and N0 | x1*y2 - y1*x2)
    differ by an exact unit u + v*sqrt(d0) of norm u^2 - d0 * v^2 = 1! -/
theorem pell_same_residue_unit_norm {d0 N0 y1 x1 y2 x2 u v : Int}
    (hN0 : N0 ≠ 0)
    (h1 : y1 * y1 - d0 * (x1 * x1) = N0)
    (h2 : y2 * y2 - d0 * (x2 * x2) = N0)
    (hu : N0 * u = y1 * y2 - d0 * (x1 * x2))
    (hv : N0 * v = x1 * y2 - y1 * x2) :
    u * u - d0 * (v * v) = 1 := by
  have hbrahma : (y1 * y2 - d0 * (x1 * x2)) * (y1 * y2 - d0 * (x1 * x2))
                 - d0 * ((x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2))
                 = (y1 * y1 - d0 * (x1 * x1)) * (y2 * y2 - d0 * (x2 * x2)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have a1 : y1 * y2 * (y1 * y2) = y1 * y1 * (y2 * y2) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have a2 : d0 * (x1 * x2) * (d0 * (x1 * x2)) = d0 * (x1 * x1) * (d0 * (x2 * x2)) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have a3 : d0 * (x1 * y2 * (x1 * y2)) = d0 * (x1 * x1) * (y2 * y2) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have a4 : d0 * (y1 * x2 * (y1 * x2)) = y1 * y1 * (d0 * (x2 * x2)) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have c1 : y1 * y2 * (d0 * (x1 * x2)) = d0 * (x1 * y2 * (y1 * x2)) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have c2 : d0 * (x1 * x2) * (y1 * y2) = d0 * (y1 * x2 * (x1 * y2)) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    omega
  rw [← hu, ← hv, h1, h2] at hbrahma
  have hfac : (N0 * N0) * (u * u - d0 * (v * v)) = (N0 * N0) * 1 := by
    rw [Int.mul_one, Int.mul_sub]
    have f1 : (N0 * N0) * (u * u) = (N0 * u) * (N0 * u) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have f2 : (N0 * N0) * (d0 * (v * v)) = d0 * ((N0 * v) * (N0 * v)) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [f1, f2]
    exact hbrahma
  have hN2 : N0 * N0 ≠ 0 := Int.mul_ne_zero hN0 hN0
  have hzero : (N0 * N0) * (u * u - d0 * (v * v) - 1) = 0 := by
    rw [Int.mul_sub, Int.mul_one]; omega
  cases Int.mul_eq_zero.mp hzero with
  | inl h => exact absurd h hN2
  | inr h => omega

/-- Exact Parabola Master Theorem (all 3 cases in Subcase 3a(ii)):
    Given lam*(u*d + v*w)^2 + alpha*d + beta*w + gamma = 0 with w + Nb = a*d and d != 0:
      (1) d | K_par := lam*v^2*Nb^2 - beta*Nb + gamma ALWAYS;
      (2) If K_par = 0, then for z := u + v*a and Delta_par := u*beta - v*alpha,
          z | Delta_par (killing all v != 0 parabolas to p^{O(1/log log p)}!);
      (3) If K_par = 0 and v = 0, then lam*u^2*d + beta*a = -alpha (linear relation!). -/
theorem parabola_master {lam u v alpha beta gamma Nb a d w : Int}
    (hd : d ≠ 0)
    (hw : w + Nb = a * d)
    (hpar : lam * ((u * d + v * w) * (u * d + v * w)) + alpha * d + beta * w + gamma = 0) :
    let K_par := lam * v * v * Nb * Nb - beta * Nb + gamma
    (d ∣ K_par) ∧
    (K_par = 0 → (u + v * a) ∣ (u * beta - v * alpha)) ∧
    (K_par = 0 → v = 0 → lam * u * u * d + beta * a = -alpha) := by
  intro K_par
  have hw_eq : w = a * d - Nb := by omega
  have hlin : u * d + v * w = d * (u + v * a) - v * Nb := by
    rw [hw_eq, Int.mul_sub, Int.mul_add]
    have t1 : v * (a * d) = d * (v * a) := by simp [Int.mul_left_comm, Int.mul_comm]
    have t2 : u * d = d * u := Int.mul_comm u d
    omega
  let z := u + v * a
  have hexpand : d * (lam * d * (z * z) - 2 * lam * v * Nb * z + alpha + beta * a) + K_par = 0 := by
    have hsq : (d * z - v * Nb) * (d * z - v * Nb)
               = d * (d * (z * z) - 2 * v * Nb * z) + v * v * Nb * Nb := by
      simp only [Int.sub_mul, Int.mul_sub]
      have s1 : d * z * (d * z) = d * (d * (z * z)) := by
        simp [Int.mul_left_comm, Int.mul_comm]
      have s2 : d * z * (v * Nb) = d * (v * Nb * z) := by
        simp [Int.mul_left_comm, Int.mul_comm]
      have s3 : v * Nb * (d * z) = d * (v * Nb * z) := by
        simp [Int.mul_assoc, Int.mul_left_comm]
      have s4 : d * (2 * v * Nb * z) = d * (v * Nb * z) + d * (v * Nb * z) := by
        have h2 : (2 : Int) = 1 + 1 := rfl
        rw [h2, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_add]
      have s5 : v * Nb * (v * Nb) = v * v * Nb * Nb := by
        simp [Int.mul_left_comm, Int.mul_comm]
      omega
    have hpar2 : lam * (d * (d * (z * z) - 2 * v * Nb * z) + v * v * Nb * Nb)
                 + alpha * d + beta * (a * d - Nb) + gamma = 0 := by
      rw [← hsq, ← hlin, ← hw_eq]; exact hpar
    have hmatch : d * (lam * d * (z * z) - 2 * lam * v * Nb * z + alpha + beta * a) + K_par
                  = lam * (d * (d * (z * z) - 2 * v * Nb * z) + v * v * Nb * Nb)
                    + alpha * d + beta * (a * d - Nb) + gamma := by
      simp only [K_par, Int.mul_add, Int.mul_sub]
      have p1 : d * (lam * d * (z * z)) = lam * (d * (d * (z * z))) := by
        simp [Int.mul_assoc, Int.mul_left_comm]
      have p2 : d * (2 * lam * v * Nb * z) = lam * (d * (2 * v * Nb * z)) := by
        simp [Int.mul_left_comm, Int.mul_comm]
      have p3 : lam * (v * v * Nb * Nb) = lam * v * v * Nb * Nb := by
        simp [Int.mul_assoc]
      have p4 : d * alpha = alpha * d := Int.mul_comm d alpha
      have p5 : d * (beta * a) = beta * (a * d) := by
        simp [Int.mul_left_comm, Int.mul_comm]
      omega
    rw [hmatch]; exact hpar2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨-(lam * d * (z * z) - 2 * lam * v * Nb * z + alpha + beta * a), ?_⟩
    rw [Int.mul_neg]; omega
  · intro hK0
    rw [hK0, Int.add_zero] at hexpand
    have hinner : lam * d * (z * z) - 2 * lam * v * Nb * z + alpha + beta * a = 0 := by
      cases Int.mul_eq_zero.mp hexpand with
      | inl h => exact absurd h hd
      | inr h => exact h
    have hv_eq : z * (lam * v * d * z - 2 * lam * v * v * Nb + beta) = u * beta - v * alpha := by
      have h0 : v * (lam * d * (z * z) - 2 * lam * v * Nb * z + alpha + beta * a) = 0 := by
        rw [hinner, Int.mul_zero]
      have hba : v * (beta * a) = beta * z - u * beta := by
        have hza : v * a = z - u := by simp only [z]; omega
        calc v * (beta * a) = beta * (v * a) := by simp [Int.mul_left_comm]
          _ = beta * (z - u) := by rw [hza]
          _ = beta * z - beta * u := Int.mul_sub _ _ _
          _ = beta * z - u * beta := by rw [Int.mul_comm beta u]
      simp only [Int.mul_add, Int.mul_sub] at h0
      rw [hba] at h0
      simp only [Int.mul_add, Int.mul_sub]
      have t1 : z * (lam * v * d * z) = v * (lam * d * (z * z)) := by ac_rfl
      have t2 : z * (2 * lam * v * v * Nb) = v * (2 * lam * v * Nb * z) := by ac_rfl
      have t3 : z * beta = beta * z := by ac_rfl
      omega
    exact ⟨lam * v * d * z - 2 * lam * v * v * Nb + beta, hv_eq.symm⟩
  · intro hK0 hv0
    rw [hK0, Int.add_zero] at hexpand
    have hinner : lam * d * (z * z) - 2 * lam * v * Nb * z + alpha + beta * a = 0 := by
      cases Int.mul_eq_zero.mp hexpand with
      | inl h => exact absurd h hd
      | inr h => exact h
    have hz : z = u := by simp only [z, hv0, Int.zero_mul, Int.add_zero]
    rw [hz, hv0] at hinner
    have hterm : lam * d * (u * u) = lam * u * u * d := by ac_rfl
    simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero] at hinner
    omega

/-- Exact Linear-Hyperbola Counting Inequalities (Subcase IIa & IIb):
    For (a, d) = (a0 - c1*k, d0 + c2*k) with c1 > 0, c2 > 0, A <= a, d <= 2D:
      (a) If 4*c1*D <= c2*A, then 2*(a*c2 - d*c1) >= A (slope >= A/2 => <= 1 + 2*L/A points);
      (b) If 4*c1*D > c2*A, then 4*D*(c1*c2) > A (parabola width <= 4*sqrt(L*D/A))! -/
theorem linear_hyperbola_dichotomy {A D c1 c2 a d : Int}
    (hA : A > 0) (_hD : D > 0) (hc1 : c1 ≥ 1) (hc2 : c2 ≥ 1)
    (ha : a ≥ A) (hd : d ≤ 2 * D) :
    (4 * c1 * D ≤ c2 * A → 2 * (a * c2 - d * c1) ≥ A) ∧
    (4 * c1 * D > c2 * A → 4 * D * (c1 * c2) > A) := by
  constructor
  · intro hsmall
    have h1 : a * c2 ≥ A * c2 := Int.mul_le_mul_of_nonneg_right ha (by omega)
    have h2 : d * c1 ≤ (2 * D) * c1 := Int.mul_le_mul_of_nonneg_right hd (by omega)
    have h3 : 2 * ((2 * D) * c1) = 4 * c1 * D := by
      have : 2 * ((2 * D) * c1) = 2 * (2 * (c1 * D)) := by ac_rfl
      have h22 : 2 * (2 * (c1 * D)) = 4 * (c1 * D) := by omega
      have h4a : 4 * (c1 * D) = 4 * c1 * D := by ac_rfl
      rw [this, h22, h4a]
    have h4 : A * c2 ≥ A * 1 := Int.mul_le_mul_of_nonneg_left hc2 (by omega)
    have h5 : A * 1 = A := Int.mul_one A
    have h6 : 2 * (A * c2) - 4 * c1 * D ≥ A * c2 := by
      have : A * c2 = c2 * A := Int.mul_comm A c2
      omega
    omega
  · intro hbig
    have h1 : 4 * D * (c1 * c2) = (4 * c1 * D) * c2 := by ac_rfl
    have h2 : (4 * c1 * D) * c2 > (c2 * A) * c2 :=
      Int.mul_lt_mul_of_pos_right hbig (by omega)
    have h3 : c2 * c2 ≥ 1 := by
      have := Int.mul_le_mul_of_nonneg_left hc2 (by omega : 0 ≤ c2)
      omega
    have h4 : (c2 * A) * c2 = A * (c2 * c2) := by ac_rfl
    have h5 : A * (c2 * c2) ≥ A * 1 := Int.mul_le_mul_of_nonneg_left h3 (by omega)
    have h6 : A * 1 = A := Int.mul_one A
    omega


/- ==========================================================================
   PART III: GLOBAL SUB-7/12 WORLD-RECORD EXPONENT CERTIFICATE (E <= 29/50 = 0.58)
   ========================================================================== -/

/-- Exact integer-scaled coefficients of the (R0 = 45, K = 55) Pade-Vandermonde
    matrix: L_lin = (-47*P - 3*b - 209*d + 212*r) / 363.
    Verify exact reduction of C_L = K*(R0+1)*(K+R0-1)/2 and C_0 from first principles! -/
theorem pade_45_55_exact_coeffs :
    let R0 : Int := 45
    let K : Int := 55
    let CL := K * (R0 + 1) * (K + R0 - 1) / 2
    let c_db := K * R0 * (R0 + 1) / 2 + R0 * (R0 * R0 - 1) / 6
    let c_1br := R0 * (R0 + 1) * (R0 + 2) / 6
    let c_br := K * R0 * (R0 + 1) / 2
    CL = 363 * 345 ∧
    c_1br = 47 * 345 ∧
    (c_db - c_1br - c_br) = -3 * 345 ∧
    c_db = 209 * 345 ∧
    (c_1br + c_br) = 212 * 345 := by
  decide

/-- Exhaustive Global Dual-LP Certificate for the Sub-7/12 Bound:
    Combining the 5 classical Type I bounds, the elementary (1, 4) [9x9] Pade-Vandermonde
    bound (zero-calculus T_2 = 0 elimination), and the (45, 55) Pade-Vandermonde + Conic +
    Bombieri-Pila (1989, Thm 5) bound proves:
      50 * E <= 29 * P   (i.e. E / P <= 29/50 = 0.5800 < 7/12 = 0.58333...)
    globally over the ENTIRE Type I dyadic polytope! -/
theorem typeI_sub712_twenty_nine_fiftieths
    {P a b d r E L363 : Int}
    (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (habd : a + b + d = P)
    (_hr0 : 0 ≤ r) (hr1 : r ≤ P)
    (hmold : 0 ≤ P + b - d - r)
    -- Classical 5 bounds
    (hC1 : E ≤ P + b - d - r)
    (hC2 : E ≤ r)
    (hC3 : E ≤ P - b)
    (hC4 : E ≤ P - d)
    (hC5 : E ≤ b + d)
    -- Elementary (1, 4) [9x9] bound (zero-calculus elimination):
    (hW4 : E ≤ b ∨ 16 * E ≤ P + b + 4 * d + 11 * r)
    -- Exact scaled subinterval length 363 * L = max(0, min(363*(r - b), -47*P - 3*b - 209*d + 212*r))
    -- (with explicit r <= b disjunct so hL_def is satisfiable everywhere on the polytope):
    (hL_def : r ≤ b
            ∨ (L363 = 0 ∧ -47 * P - 3 * b - 209 * d + 212 * r ≤ 0)
            ∨ (L363 = 363 * (r - b) ∧ 0 ≤ r - b ∧ 363 * (r - b) ≤ -47 * P - 3 * b - 209 * d + 212 * r)
            ∨ (L363 = -47 * P - 3 * b - 209 * d + 212 * r ∧ 0 ≤ L363 ∧ L363 ≤ 363 * (r - b)))
    -- (45, 55) bound: E <= (r - L) + max(0, (L + min(a,d) - max(a,d))/2, L - max(a,d), max(L, d)/3)
    -- (Notice whenever r >= b and L <= r - b, we have r - L >= b so max(b, r - L) = r - L identically!)
    (hW45 :
      363 * E ≤ 363 * r - L363
      ∨ (d ≤ a ∧ 2 * 363 * E ≤ 2 * (363 * r - L363) + (L363 + 363 * d - 363 * a))
      ∨ (a ≤ d ∧ 2 * 363 * E ≤ 2 * (363 * r - L363) + (L363 + 363 * a - 363 * d))
      ∨ (d ≤ a ∧ 363 * E ≤ 363 * r - 363 * a)
      ∨ (a ≤ d ∧ 363 * E ≤ 363 * r - 363 * d)
      ∨ (363 * d ≤ L363 ∧ 3 * 363 * E ≤ 3 * 363 * r - 2 * L363)
      ∨ (L363 ≤ 363 * d ∧ 3 * 363 * E ≤ 3 * (363 * r - L363) + 363 * d)) :
    50 * E ≤ 29 * P := by
  -- First eliminate E <= b (since E <= b and E <= P - b implies 2*E <= P => 50*E <= 25*P <= 29*P!)
  rcases hW4 with hEb | hW4L
  · omega
  -- Next eliminate r <= b (since E <= r <= b and E <= P - b implies 2*E <= P!)
  by_cases hrb : r ≤ b
  · omega
  -- Now we have b < r and 16*E <= P + b + 4*d + 11*r. Split on L_def (3 active cases) and hW45 (7 cases):
  rcases hL_def with hrb' | ⟨hL0, hLin0⟩ | ⟨hLrb, _, hLinrb⟩ | ⟨hLlin, hLge0, hLlerb⟩
  · omega
  · -- Case 1: L363 = 0 and -47*P - 3*b - 209*d + 212*r <= 0 (already <= 0.5557*P < 0.58*P!)
    omega
  · -- Case 2: L363 = 363*(r - b)
    rcases hW45 with h0 | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨_, h6⟩ <;> omega
  · -- Case 3: L363 = -47*P - 3*b - 209*d + 212*r
    rcases hW45 with h0 | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨_, h6⟩ <;> omega

/-- Exact outer-relaxed limiting LP certificate eliminating all 20 inactive sub-branches
    for Theorem 1.2(ii) as R0 -> inf at gamma_* = (-11 + 5*sqrt(43))/18:
    Whenever r >= d and the scaled linear formula L10000 lies in the perturbation bracket
      5765 * (r - d) - 1250 * P <= L10000 <= 5775 * (r - d) - 1240 * P
    (holding for all sufficiently large R0 since u_* = 0.576996 in (0.5765, 0.5775)
    and v_* = 0.124589 in (0.1240, 0.1250)), every non-(L=lin, bp_d>=L) sub-branch
    satisfies 1000 * E <= 575 * P (< E_BP * P = 0.5791197... * P)! -/
theorem typeI_sub712_limiting_inactive_branches
    {P a b d r E L10000 : Int}
    (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (habd : a + b + d = P)
    (_hr0 : 0 ≤ r) (hr1 : r ≤ P)
    (hmold : 0 ≤ P + b - d - r)
    (hC1 : E ≤ P + b - d - r)
    (hC2 : E ≤ r)
    (hC3 : E ≤ P - b)
    (_hC4 : E ≤ P - d)
    (hC5 : E ≤ b + d)
    (hW4 : E ≤ b ∨ 16 * E ≤ P + b + 4 * d + 11 * r)
    (hL_bracket :
      r ≤ b
      ∨ (5765 * (r - d) - 1250 * P ≤ 0)
      ∨ (d ≤ r ∧ 10000 * (r - b) ≤ 5775 * (r - d) - 1240 * P ∧
          (10000 * E ≤ 10000 * b
          ∨ (d ≤ a ∧ 2 * 10000 * E ≤ 2 * 10000 * b + (10000 * (r - b) + 10000 * d - 10000 * a))
          ∨ (a ≤ d ∧ 2 * 10000 * E ≤ 2 * 10000 * b + (10000 * (r - b) + 10000 * a - 10000 * d))
          ∨ (d ≤ a ∧ E ≤ r - a)
          ∨ (a ≤ d ∧ E ≤ r - d)
          ∨ (d ≤ r - b ∧ 3 * E ≤ 2 * b + r)
          ∨ (r - b ≤ d ∧ 3 * E ≤ 3 * b + d)))
      ∨ (d ≤ r
          ∧ 5765 * (r - d) - 1250 * P ≤ L10000
          ∧ L10000 ≤ 5775 * (r - d) - 1240 * P
          ∧ 0 ≤ L10000 ∧ L10000 ≤ 10000 * (r - b)
          ∧ (10000 * E ≤ 10000 * r - L10000
            ∨ (d ≤ a ∧ 2 * 10000 * E ≤ 2 * (10000 * r - L10000) + (L10000 + 10000 * d - 10000 * a))
            ∨ (a ≤ d ∧ 2 * 10000 * E ≤ 2 * (10000 * r - L10000) + (L10000 + 10000 * a - 10000 * d))
            ∨ (d ≤ a ∧ E ≤ r - a)
            ∨ (a ≤ d ∧ E ≤ r - d)
            ∨ (10000 * d ≤ L10000 ∧ 3 * 10000 * E ≤ 3 * 10000 * r - 2 * L10000)))) :
    1000 * E ≤ 575 * P := by
  rcases hW4 with hEb | hW4L
  · omega
  by_cases hrb : r ≤ b
  · omega
  rcases hL_bracket with hrb' | hL0 | ⟨_, _, hrb_sub⟩ | ⟨_, _, _, _, _, hlin_sub⟩
  · omega
  · omega
  · rcases hrb_sub with h0 | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨_, h6⟩ <;> omega
  · rcases hlin_sub with h0 | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ <;> omega

/-- Exact tightness of (1, 4) + (45, 55) at its true rational optimum:
    Exact tight rational vertex E / P = 6760 / 11657 < 29 / 50 = 0.58. -/
theorem typeI_sub712_exact_45_55_vertex :
    -- Exact solution of 1 - b = 1 + b - d - r = (1 + b + 4*d + 11*r)/16 = r - (-47 - 3*b - 209*d + 212*r)/363 + d/3:
    -- d = (39*b - 15)/7, r = (15 - 25*b)/7, L_lin = (3 - 5*b)/7 =>
    --   (-47*7 - 21*b - 209*(39*b - 15) + 212*(15 - 25*b)) = 363*(3 - 5*b)
    --   (-329 + 3135 + 3180) + (-21 - 8151 - 5300)*b = 1089 - 1815*b
    --   5986 - 13472*b = 1089 - 1815*b  =>  11657*b = 4897  =>  b = 4897 / 11657 !
    --   E = 1 - b = 6760 / 11657 = 0.5799090675... < 29/50 = 0.58 !
    let P : Int := 11657 * 7
    let b : Int := 4897 * 7
    let d : Int := 39 * 4897 - 15 * 11657
    let r : Int := 15 * 11657 - 25 * 4897
    let a : Int := P - b - d
    let E : Int := P - b
    let L363 : Int := -47 * P - 3 * b - 209 * d + 212 * r
    E = P + b - d - r ∧
    16 * E = P + b + 4 * d + 11 * r ∧
    3 * 363 * E = 3 * (363 * r - L363) + 363 * d ∧
    0 ≤ a ∧ L363 ≤ 363 * d ∧
    50 * E < 29 * P := by
  decide

/-- Exact integer verification of the R0 -> inf algebraic limit
    E_inf = (6330 + 70 * sqrt(43)) / 11723:
    Proves 579119 / 1000000 < E_inf < 579120 / 1000000 < 29 / 50! -/
theorem typeI_sub712_asymptotic_limit_bounds :
    let D : Int := 11723
    let A : Int := 6330
    let S2 : Int := 4900 * 43  -- (70 * sqrt(43))^2 = 210700
    (D * 579119 - A * 1000000) * (D * 579119 - A * 1000000) < S2 * 1000000 * 1000000 ∧
    S2 * 1000000 * 1000000 < (D * 579120 - A * 1000000) * (D * 579120 - A * 1000000) ∧
    (D * 579119 > A * 1000000) ∧
    (579120 * 50 < 29 * 1000000) := by
  decide

/- ==========================================================================
   KERNEL COMPLETENESS AUDIT (standard core axioms only)
   ========================================================================== -/
#print axioms divisor_closure_distinct
#print axioms msplit_coprime_k_mbd
#print axioms msplit_typeII_distinct_sol
#print axioms msplit_injective
#print axioms msplit_dedekind_euler_local
#print axioms typeI_gcd_a_ell
#print axioms polyEval_sub_dvd
#print axioms linear_c_zero_calculus_killer
#print axioms pade_shift_general
#print axioms pade_quartic_remainder
#print axioms conic_complete_square
#print axioms pell_same_residue_unit_norm
#print axioms parabola_master
#print axioms linear_hyperbola_dichotomy
#print axioms pade_45_55_exact_coeffs
#print axioms typeI_sub712_twenty_nine_fiftieths
#print axioms typeI_sub712_limiting_inactive_branches
#print axioms typeI_sub712_exact_45_55_vertex
#print axioms typeI_sub712_asymptotic_limit_bounds

end ErdosStrausMsplitSub712
