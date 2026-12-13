# Even-Sector Degree-4 Non-Commutative Sum-of-Squares, Tetrahedral Separation, Universal SU(2) Constant-Link Positivity, and Rank-3 Breakdown in Discrete Lattice Yang-Mills

[![CI](https://github.com/lluiseriksson/deg4-even-sos-tetrahedral-rank-dichotomy-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/deg4-even-sos-tetrahedral-rank-dichotomy-lean4/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete manuscript, AST-gated zero-float exact rational verification suite, and Lean 4.36.0 formalization for M4 Paper #7 (continuing `ARR-2026-4PWK6H0XFB9BGSPA`).

> **Scope Honesty:** All results concern discrete finite-lattice pure gauge fields on unit hypercubes `[0,1]^4` and periodic hypercubic tori `(Z/L)^D` (`L >= 7`). No claims are made regarding continuum Yang-Mills existence, scaling limits, or the continuum mass gap.

## Main Results

1. **Theorem 1: Even-Sector Degree-4 NC-SOS & Pure 4D `SU(3)` Floor (`> -10.33`):**
    - Purely even-parity blocks `P2` (14 words) and `P4` (24 words) with `P0 = 0` yield the load-bearing 28-square Turan-tight certificate `cert_B` (`alpha = 27/16`, `Sh_bar(C) <= 91/8 - (81/8)*m_C`, equivalently `sum_{Q in d[0,1]^4} (Sh(Q) - (27/16)*Sf(Q)) <= 10`, with diagnostic certificates `cert_32` and `cert_A` also archived), strictly beating Paper #6 for **every** odd rank `SU(2k+1)` (`k >= 1`).
    - Activating `P0` (13 words) yields the strictly positive-definite 51-square non-tight certificate `cert_C1` (`Sh_bar(C) <= 242/21 - (21/2)*m_C`), proving unconditionally for all pure 4D `SU(3)` fields on `(Z/L)^4` (`L >= 7`):
      $$\frac{\Delta_4(\mathcal{U})}{|\Lambda|} \ge -\frac{885{,}923{,}656}{85{,}766{,}121} \approx -10.329529 > -10.33$$
      (within `0.069` of the `U(128)` tetrahedral two-invariant rank-free barrier below, widening the pure 4D `SU(3)` separation above `-448/27` to `+537158648/85766121 > +6.263`).

2. **Theorem 2: Tetrahedral Separation on `[0,1]^4` & Two-Invariant Rank-Free `U(128)` Barrier (`-70921/6912 < -10.26`):**
   - The `Z_2`-twisted tetrahedral `SU(2)` field on `[0,1]^4` attains `(m, Sf_bar, Sh_bar) = (7/9, 4/3, 88/27)` (saturating the degree-3 parabola of Paper #6 identically), and its unitary direct sums `U^tet (+) (U^Tur)^{(+) (N-2)} in U(N)` answer Problem 3 of Paper #6 in the negative, proving `alpha_max^{U(inf)} <= alpha_max^{U(N)} <= 16/9 < 9/5` for every `N >= 2` (and witness cap `<= 310/171 < 11/6` for `SU(3)` via `U^tet (+) 1`).
   - Mixing `(U^tet)^{(+) 27} (+) (U^Tur)^{(+) 74} in U(128)` on `[0,1]^4` hits `(m = 25/48, Sh_bar = 6)` with defect `-70921/6912 ≈ -10.260561 < -10.26` (strictly sharpening the abelian `U(27)` Turan + `Z_6`-monopole witness `-201368/19683 ≈ -10.230554`), establishing a barrier for any two-invariant `(m_C, Sh_bar)` rank-free concave cell proof pipeline.

3. **Theorem 3: Universal Constant-Link `SU(2)` Identities & Self-Contained Positivity for All `D >= 3`:**
   - Singularity-free identities `Pstar = 8*(R*E + 3*det(M) - (4/D)*E^2)` and `sum Sh = 8*(D-2)*E - 8*R*E + 8*sum_{mu<nu}(r_mu + r_nu)*c_{mu,nu} + 8*det(M)` proved symbolically in Lean 4 directly from raw quaternion plaquette averages (`Quat.mPlaq`) and raw shifted staple sums (`Quat.stapleShift`) for all `D >= 3`.
   - Self-contained proof of `Delta_3 >= 0` (resolving Problem 2 of Paper #6; zeros iff pairwise commuting or an orthonormal purely imaginary Pauli frame) and `Delta_D >= 0` for every `D >= 4` (zeros iff pairwise commuting), via Schur's cubic inequality and bivariate Bernstein certificates.

4. **Theorem 4: Rank-3 Breakdown of 4D Constant-Link Positivity for All `SU(N)` (`N >= 3`):**
   - Adjoint tetrahedral involutions `U_mu = (2/3) n_mu n_mu^T - I_3 in SO(3, Q) subset SU(3)` attain `Delta_4 / |Lambda| = -54532096/14348907 ≈ -3.800436 < 0`.
   - Weyl-Heisenberg quartet `(X, Z, XZ, XZ^2) in SU(3)^4` yields a strictly non-commuting zero (`Delta_4 = 0`).
   - Weyl-Heisenberg `(X_N, X_N, Z_N, Z_N) in SU(N)^4` yields `Delta_4 / |Lambda| = -(16/27)*(1 - c)^2*(8*c + 1) < 0` (`c = cos(2*pi/N)`) for **every** `N >= 4` (`-16/27` at `N = 4`). Combined with Theorem 3(c) at `D = 4`, `SU(2)` is the unique non-abelian `SU(N)` group obeying 4D constant-link positivity.

## Verification

### Layers 1 & 2 (Zero-Float Python + Pytest)
```bash
python src/verify_zero_float.py
pytest -W error -v tests/
```

### Layer 3 (Lean 4.36.0, Zero `sorry`, Zero `native_decide`)
```bash
cd lean && ./run_lean_checks.sh
```
All 56 audited declarations in `lean/Audit.lean` depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`. See Section 6 (Table 3) of `paper/main.tex` for the complete theorem-by-theorem formalization coverage matrix and bridges (`B1`-`B7`).

### Layer 4 (Manuscript)
Compiled 29-page PDF and LaTeX source are in `paper/main.pdf` and `paper/main.tex` (0 LaTeX warnings, 0 overfull/underfull hboxes, 0 em-dashes; full `cert_B` and `cert_C1` rational certificate data in Appendix C).
