# Sub-$4/7$ Pointwise Upper Bounds for the Erdős–Straus–Schinzel Conjecture

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026  
**MSC 2020:** Primary 11D68; Secondary 11D45, 11N36, 68V20

This repository contains the manuscript, exact integer/rational/quadratic-field Python verifiers (no floating-point constants or assertions; `float(...)` conversions appear only in printed decimal display), multithreaded C++20 benchmarks, and auxiliary standalone Lean 4 files accompanying the paper *"Sub-$4/7$ Pointwise Upper Bounds for the Erdős–Straus–Schinzel Conjecture"*.

---

## Main Results

For a fixed integer $m \ge 4$ and a prime $p$, let $f_m(p)$ count the positive integer solutions $(x, y, z)$ to the Egyptian fraction equation
$$\frac{m}{p} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}.$$

1. **Headline Result — Sub-$4/7$ Pointwise Prime Bounds (Theorem 1.1):**
   Establishing, to the best of our knowledge, the first unconditional sub-$3/5$ pointwise upper bound for the total count $f_m(p)$ at prime denominators (breaking the standing $3/5$ barrier of Elsholtz–Tao 2013 and Elsholtz–Planitzer 2020 in three stages):
   - **Zero-Calculus $7/12$ Bound (Theorem 1.1(i)):** $f_m(p) \ll_m p^{7/12 + O_m(1/\log\log p)}$ ($0.58333\ldots$), proved completely algebraically via the $(1, 3)$ [$7 \times 7$] Padé–Vandermonde reduction and an all-degree linear-in-$c$ divisibility identity.
   - **Pure Bombieri–Pila Sub-$29/50$ Bound (Theorem 1.1(ii)):** $f_m(p) \ll_{m,\varepsilon} p^{6760/11657 + \varepsilon} < p^{29/50 + \varepsilon}$ via $(1, 4) + (45, 55)$, and $f_m(p) \ll_{m,\varepsilon} p^{E_{\mathrm{BP}} + \varepsilon}$ with $E_{\mathrm{BP}} = \frac{6330 + 70\sqrt{43}}{11723} = 0.5791197\ldots$ as $R_0 \to \infty$ (with an explicit outer-bracket limiting LP certification of all 20 inactive sub-branches).
   - **Weighted-Height Plücker Sub-$4/7$ Bound (Theorem 1.1(iii)):** Combining the mandatory weighted-height lower bound $\|F_*\|_{L, D} \gg_{m,\Delta} p/B$ with a self-contained multi-prime Shifted-Vertex Plücker determinant bound for $\Delta \in \{3, 4, 5\}$ (cf. Heath-Brown / Browning–Heath-Brown 2005, Browning 2009, Walsh 2015, Castryck–Cluckers–Dittmann–Nguyen 2020 Corollary 3.1.2) and Bombieri–Pila ($\Delta \ge 6$),
     $$f_m(p) \ll_{m,\varepsilon} p^{E_\infty + \varepsilon}, \qquad E_\infty = \frac{33 + 3\sqrt{33}}{88} = 0.57083736295\ldots < \frac{4}{7} < \frac{29}{50} < \frac{7}{12} < \frac{3}{5},$$
     with the finite triple $(1, 4) + (1, 5) + (72, 105)$ already certifying $f_m(p) \ll_{m,\varepsilon} p^{34089/59665 + \varepsilon} < p^{4/7 + \varepsilon}$ (and an explicit outer-bracket limiting LP certification of all 29 inactive sub-branches as $R_0 \to \infty$).

2. **Secondary Methodological Application — Full-$\operatorname{lcm}$ $M$-Splitting (Theorem 1.2 / Section 5):**
   Partitioning rough parts across $(\mathbb{Z}/M\mathbb{Z})^\times$ for $M = \operatorname{lcm}(1, \dots, Z)$ unlocks multipliers $k \mid M$ coprime to $m$ up to the injectivity cutoff $k \le K_{\max} < m b d$ inside the Montgomery–Vaughan large sieve, improving Vaughan's 1970 single-multiplier exceptional-set baseline $N\exp(-c_m(\log N)^{2/3})$ by a factor $(\log\log N)^{1/3}$ in the exponent ($c_{\mathrm{lcm}}^{(\mathrm{full})}(4) > 0.1869$, $c_{\mathrm{lcm}}^{(\mathrm{full})}(5) > 0.1651$, and $c_{\mathrm{exact}}(4) > 0.2084$, $c_{\mathrm{exact}}(5) > 0.2015$ via the fixed-cutoff CRT lower bound of Remark 5.7), together with Gronwall's multiplier bound $\sum_{k \mid M,\,(k,m)=1} 1/\psi(k) \le \sigma(M)/M \le (e^\gamma + o(1))\log\log N$. We explicitly note that earlier 2026 preprints already claim stronger exceptional-set exponents $5/7$ and $3/4$ for positive denominators (Kandukoori–Ramesh–Kumar July 2026, Dahan `arXiv:2611.08717`, Trybushnyi `arXiv:2611.14167`), and that Trybushnyi (§§1.2, 5) also employs unit-class splitting modulo a product of small primes, divisor closure, and reciprocal-density cancellation (while Dahan also conditions on a small modulus); Theorem 1.2 constructs pairwise distinct denominators (asymptotically equivalent for fixed $m \ge 4$ and $n > 2 m^2$; cf. Bloom–Elsholtz 2022) and isolates the full-$\operatorname{lcm}$ prime-power multiplier calculation with its injectivity cutoff and explicit constants. No priority is claimed on exceptional-set bounds.

3. **Auxiliary Standalone Lean 4 Verification (Section 6.3):**
   Three zero-dependency Lean 4 files (`2,763` lines, `116` total `theorem` declarations including helpers: `73` in `ErdosStraus712.lean`, `22` in `ErdosStrausMsplitSub712.lean` with `19` headline results in Table 3, and `21` in `ErdosStrausSub47Lcm.lean` with `10` headline results in Table 3; no Mathlib, zero errors, zero warnings, zero `sorry`, zero `native_decide`, standard core axioms only; tested on Lean 4.35.0, and also verified on Lean 4.34.1 where `poly_root_weighted_height_lower_bound` uses only `[propext, Quot.sound]`) check auxiliary algebraic, combinatorial, witness, root-height, and integer LP implications:
   - Concrete $(1, 3)$ [$7 \times 7$] Padé–Vandermonde reduction (`det7_pade_reduction`), general $n \times n$ Leibniz bound (`det_leibniz_bound`), and the vanishing implication (`pade_det7_vanishes`, taking the numerical Leibniz bound as a hypothesis);
   - Constructive one-directional Type I/II solution maps (`typeI_yields_sol`, `typeII_yields_sol`), divisor identities, Mordell's mod-$840$ covering, and integer LP implications: `typeII_exponent_two_fifths` (assuming the four Type II exponent inequalities), the global finite thresholds $3/5$, $7/12$, $29/50$, and $4/7$, particular vertex arithmetic at $6760/11657$ and $34089/59665$, and the outer-bracket inactive-branch bounds $0.575$ and $0.5708$ (while the exact-rational Python verifiers supply the sharper global rational maxima $6760/11657$, $34089/59665$, $773/1347$, and $52793/92500$);
   - $M$-splitting divisor closure, coprimality, distinct Type II witnesses, zero-collision injectivity, local Euler factors, $\varphi(m k) \le \varphi(m) k$, and prime coprimality;
   - The constant-$Q$ divisibility step of linear-in-$c$ elimination (`linear_c_zero_calculus_killer`), Stage 1 shift + $(1, 4)$/$(1, 5)$ remainders, conic/Pell/parabola/linear-hyperbola identities, and the arbitrary-degree polynomial-root Cauchy weighted-height inequality ($P_0(-N_b) = 0 \implies N_b \le k \max_{j<k}|c_j| L^j$).

   **Explicit scope caveat:** Neither Theorem 1.1 nor Theorem 1.2 is proved end-to-end in Lean 4. The converse Type I/II classification, resultant case and solution counts of Theorem 2.1, derivation of dyadic bounds, general $(R_0, K)$ determinant reduction beyond $(1, 3)$, binomial shift of Lemma 4.1, Grassmann–Plücker duality and multi-prime smooth-reduction bound of Lemma 4.2, Gronwall's theorem, and all cited analytic inputs (Bombieri–Vinogradov, Montgomery–Vaughan large sieve, Mertens/Rankin estimates, Bombieri–Pila) are proved or cited in `paper/paper.tex`.

---

## Repository Structure

```text
.
├── LICENSE
├── README.md
├── paper/
│   ├── paper.tex                         # LaTeX manuscript (amsart, 11pt)
│   └── paper.pdf                         # Compiled 23-page preprint
├── lean/
│   ├── ErdosStraus712.lean               # Type I/II maps, det/Leibniz library, (1,3) 7/12 LP, Mordell 840 (1,286 lines)
│   ├── ErdosStrausMsplitSub712.lean      # M-splitting witnesses, zero-calc elim, conics, 29/50 & limiting LP (907 lines)
│   ├── ErdosStrausSub47Lcm.lean          # Root height step, 4/7 & limiting LP, sqrt(33), full-lcm Euler (570 lines)
│   └── verify_lean.sh                    # One-command standalone Lean 4 verifier
└── verifier/
    ├── verify_pade_and_dual.py           # Exact Q (R0, K) column reduction, parabola identity, 29/50 checks
    ├── dual_cert_29_50.py                # Exact Q & Q(sqrt(43)) 21-branch vertex enum & 20-branch limiting LP
    ├── verify_plucker_and_sub47.py       # Exact p-adic & Bareiss Plücker tests (Delta in {3,4,5}, nodal cubic), Q(sqrt(33))
    ├── dual_cert_4_7.py                  # Exact Q & Q(sqrt(33)) 30-branch vertex enum & 29-branch limiting LP
    ├── vaughan_msplit_bench.cpp          # Multithreaded C++20 squarefree M-splitting & r0-uniformity benchmark
    ├── vaughan_msplit_results.txt        # Verified output across 13,545 primes q in [2000, 150000]
    ├── lcm_msplit_bench.cpp              # Multithreaded C++20 full-lcm vs squarefree M-splitting benchmark
    ├── lcm_msplit_results.txt            # Verified output across 13,545 primes q in [2000, 150000]
    └── SHA256SUMS.txt                    # SHA-256 checksums of all Lean and verifier artifacts
```

---

## Reproduction Instructions

### 1. Checksums

```bash
shasum -a 256 -c verifier/SHA256SUMS.txt
```

### 2. Exact Python Verifiers (Python 3 Standard Library Only)

```bash
python3 -B verifier/verify_pade_and_dual.py
python3 -B verifier/dual_cert_29_50.py
python3 -B verifier/verify_plucker_and_sub47.py
python3 -B verifier/dual_cert_4_7.py
```

### 3. Multithreaded C++20 $M$-Splitting Benchmarks

```bash
c++ -O3 -std=c++20 -pthread verifier/vaughan_msplit_bench.cpp -o /tmp/vaughan_msplit_bench
/tmp/vaughan_msplit_bench

c++ -O3 -std=c++20 -pthread verifier/lcm_msplit_bench.cpp -o /tmp/lcm_msplit_bench
/tmp/lcm_msplit_bench
```

### 4. Auxiliary Standalone Lean 4 Proofs (Zero External Dependencies)

```bash
./lean/verify_lean.sh
```

(Set `LEAN_BIN=/path/to/lean` if `lean` is not on `PATH`.)

### 5. Build the Manuscript

```bash
cd paper
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```

---

## License

Released under the [MIT License](LICENSE).
