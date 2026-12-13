module
public import Envelope7.Word4Algebra
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Module 4 (Theorem 2): Non-Abelian Tetrahedral Separation on `[0,1]^4`
# and Universal `U(N)` Obstruction Barrier at `-201368 / 19683 ≈ -10.23055 < -10`

All gauge fields are constructed explicitly as unitary `N × N` matrix fields on the unit
4-hypercube `[0,1]^4` (`V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ`) and evaluated through the
EXACT `covReflection4`, `cellPlaqMean4`, `cellSfBar4`, `cellShBar4` definitions of
`Envelope7.Word4Algebra`:

1. **Theorem 2(a) (`tetField_means` & `refute_abelian_nine_fifths`):**
   The `ℤ₂`-twisted tetrahedral `SU(2)` field `U_μ(v) = (-1)^{∑_{ν < μ} v_ν} (i/√3)(v_μ · σ)`
   lies in `SU(2)` on every link and attains `m = 7/9`, `Sf_bar = 4/3`, `Sh_bar = 88/27`,
   strictly violating the abelian `U(1)` envelope at `α = 9/5` (`116/135 > 4/5`) and forcing
   `α ≤ 16/9 < 9/5` for EVERY universal `U(N)` / `SU(2)` linear envelope (and hence for EVERY
   rank-free NC-SOS certificate of ANY degree in `ℝ[ℤ₂^{*4}]`!).
2. **Theorem 2(b) (`tetSU3Field_means` & `su3_embedded_threshold`):**
   The block-diagonal embedding `tetField ⊕ 1 ∈ SU(3)` attains `m = 23/27`, `Sf_bar = 8/9`,
   `Sh_bar = 176/81`, strictly lowering the `SU(3)` slope cap below the abelian maximal-torus
   value `11/6` to `α ≤ 310/171 < 11/6`.
3. **Theorem 2(c) (`turanU1Field_means`, `z6U1Field_means`, `u5_and_u27_obstruction_barrier`):**
   Explicit `U(1)` realizations on `[0,1]^4` of the 4D Turán crystal (`m = 1/3, Sh_bar = 8`)
   and the lifted 3D → 4D `ℤ₆` monopole (`m = 3/4, Sh_bar = 7/2`), whose direct sums yield:
   - `U(5)` (`3 Turán ⊕ 2 ℤ₆`): `m = 1/2`, `Sh_bar = 31/5 > 6`;
   - `U(27)` (`15 Turán ⊕ 12 ℤ₆`): `m = 14/27`, `Sh_bar = 6`, and
     `4 * (4 * (1 - m^3) - Sh_bar) = -201368/19683 < -1023/100 < -10`!
   Thus NO universal (rank-free) `U(N)` trace inequality can push the 4D `SU(3)` floor above
   `-201368/19683 ≈ -10.23055`, placing Theorem 1(c)'s `-10.3295` within `0.099` of the
   theoretical ceiling of all rank-free NC-SOS methods!
-/

@[expose] public noncomputable section

namespace Envelope7

/-! ### Step 1: Exact Holonomy Reduction for `covReflection4` -/

section HolonomyReduction

lemma flipBit4_comm (v : V4) (i j : Fin 4) :
    flipBit4 (flipBit4 v i) j = flipBit4 (flipBit4 v j) i := by
  revert v i j; decide

/-- 4-link plaquette holonomy starting at `v ∈ V4` along directions `i, j, i, j`. -/
def plaqHol4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (v : V4) (i j : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ :=
  orientLink4 U v i *
  orientLink4 U (flipBit4 v i) j *
  orientLink4 U (flipBit4 (flipBit4 v i) j) i *
  orientLink4 U (flipBit4 v j) j

/-- 6-link skew-hexagon holonomy starting at `v ∈ V4` along directions `i, j, k, i, j, k`. -/
def hexHol4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (v : V4) (i j k : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ :=
  let v1 := flipBit4 v i
  let v2 := flipBit4 v1 j
  let v3 := flipBit4 v2 k
  let v4 := flipBit4 v3 i
  let v5 := flipBit4 v4 j
  orientLink4 U v i * orientLink4 U v1 j * orientLink4 U v2 k *
  orientLink4 U v3 i * orientLink4 U v4 j * orientLink4 U v5 k

/-- General product of a sequence of covariant reflections along directions `w : Word4`. -/
def pathHol4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    Word4 → V4 → Matrix (Fin N) (Fin N) ℂ
  | [], _ => 1
  | μ :: rest, v => orientLink4 U v μ * pathHol4 U rest (flipBit4 v μ)

def flipWord4 : Word4 → V4 → V4
  | [], v => v
  | μ :: rest, v => flipWord4 rest (flipBit4 v μ)

lemma evalWord_covReflection4_entry {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (w : Word4) (v wv : V4) (a b : Fin N) :
    evalWord (covReflection4 U) w (v, a) (wv, b) =
      if wv = flipWord4 w v then pathHol4 U w v a b else 0 := by
  induction w generalizing v a with
  | nil =>
    simp only [evalWord, flipWord4, pathHol4, Matrix.one_apply]
    by_cases h : wv = v
    · subst h; simp
    · have hne : (v, a) ≠ (wv, b) := fun hc => h (Prod.mk.inj hc).1.symm
      simp [h, hne]
  | cons μ rest ih =>
    simp only [evalWord, flipWord4, pathHol4, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (flipBit4 v μ)]
    · simp only [covReflection4, Matrix.of_apply, ite_true]
      simp_rw [ih]
      by_cases h : wv = flipWord4 rest (flipBit4 v μ)
      · simp [h]
      · simp [h]
    · intro u _ hu
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [covReflection4, hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma tr_evalWord_covReflection4_closed {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (w : Word4)
    (hclosed : ∀ v : V4, flipWord4 w v = v) :
    tr (evalWord (covReflection4 U) w) = ∑ v : V4, tr (pathHol4 U w v) := by
  unfold tr
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [evalWord_covReflection4_entry, ite_eq_left_iff.mpr (fun hn => absurd (hclosed v).symm hn)]

lemma flipWord4_pair (i j : Fin 4) (v : V4) : flipWord4 [i, j, i, j] v = v := by
  simp only [flipWord4]
  rw [flipBit4_comm (flipBit4 v i) j i, flipBit4_invol, flipBit4_invol]

lemma flipWord4_hex (i j k : Fin 4) (v : V4) : flipWord4 [i, j, k, i, j, k] v = v := by
  simp only [flipWord4]
  rw [flipBit4_comm (flipBit4 (flipBit4 v i) j) k i,
      flipBit4_comm (flipBit4 v i) j i, flipBit4_invol,
      flipBit4_comm (flipBit4 v j) k j, flipBit4_invol, flipBit4_invol]

lemma tr_covReflection4_pair {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (i j : Fin 4) :
    tr ((covReflection4 U i * covReflection4 U j) * (covReflection4 U i * covReflection4 U j)) =
      ∑ v : V4, tr (plaqHol4 U v i j) := by
  have heq : (covReflection4 U i * covReflection4 U j) * (covReflection4 U i * covReflection4 U j) =
      evalWord (covReflection4 U) [i, j, i, j] := by
    simp [evalWord, Matrix.mul_assoc]
  rw [heq, tr_evalWord_covReflection4_closed U [i, j, i, j] (flipWord4_pair i j)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : pathHol4 U [i, j, i, j] v = plaqHol4 U v i j := by
    simp only [pathHol4, plaqHol4, Matrix.mul_one, Matrix.mul_assoc]
    have hflip : flipBit4 (flipBit4 (flipBit4 v i) j) i = flipBit4 v j := by
      rw [flipBit4_comm (flipBit4 v i) j i, flipBit4_invol]
    rw [hflip]
  rw [hp]

lemma tr_covReflection4_hex {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (i j k : Fin 4) :
    tr ((covReflection4 U i * covReflection4 U j * covReflection4 U k) *
        (covReflection4 U i * covReflection4 U j * covReflection4 U k)) =
      ∑ v : V4, tr (hexHol4 U v i j k) := by
  have heq : (covReflection4 U i * covReflection4 U j * covReflection4 U k) *
        (covReflection4 U i * covReflection4 U j * covReflection4 U k) =
      evalWord (covReflection4 U) [i, j, k, i, j, k] := by
    simp [evalWord, Matrix.mul_assoc]
  rw [heq, tr_evalWord_covReflection4_closed U [i, j, k, i, j, k] (flipWord4_hex i j k)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hh : pathHol4 U [i, j, k, i, j, k] v = hexHol4 U v i j k := by
    simp only [pathHol4, hexHol4, Matrix.mul_one, Matrix.mul_assoc]
  rw [hh]

/-! ### Step 2: Block-Diagonal Direct Sum Linearity on `[0,1]^4` -/

/-- Block-diagonal direct sum of an `N₁ × N₁` and an `N₂ × N₂` gauge field on `[0,1]^4`. -/
def directSumField {N₁ N₂ : ℕ}
    (U₁ : V4 → Fin 4 → Matrix (Fin N₁) (Fin N₁) ℂ)
    (U₂ : V4 → Fin 4 → Matrix (Fin N₂) (Fin N₂) ℂ) :
    V4 → Fin 4 → Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ :=
  fun v μ => Matrix.of fun r c =>
    if hr : r.val < N₁ then
      if hc : c.val < N₁ then U₁ v μ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < N₁ then 0
      else U₂ v μ ⟨r.val - N₁, by omega⟩ ⟨c.val - N₁, by omega⟩

lemma directSum_mul {N₁ N₂ : ℕ}
    (A₁ B₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (A₂ B₂ : Matrix (Fin N₂) (Fin N₂) ℂ) :
    let bd (X₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (X₂ : Matrix (Fin N₂) (Fin N₂) ℂ) :
        Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ :=
      Matrix.of fun r c =>
        if hr : r.val < N₁ then
          if hc : c.val < N₁ then X₁ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
        else
          if hc : c.val < N₁ then 0 else X₂ ⟨r.val - N₁, by omega⟩ ⟨c.val - N₁, by omega⟩
    bd A₁ A₂ * bd B₁ B₂ = bd (A₁ * B₁) (A₂ * B₂) := by
  intro bd
  ext r c
  simp only [bd, Matrix.mul_apply, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  by_cases hr : r.val < N₁ <;> by_cases hc : c.val < N₁
  · simp only [hr, hc, dite_true]
    have h1 : ∀ k : Fin N₁, (Fin.castAdd N₂ k).val < N₁ := fun k => k.isLt
    have h2 : ∀ k : Fin N₂, ¬(Fin.natAdd N₁ k).val < N₁ := fun k => by simp
    simp only [h1, h2, dite_true, dite_false, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · simp only [hr, hc, dite_true, dite_false]
    simp
  · simp only [hr, hc, dite_true, dite_false]
    simp
  · simp only [hr, hc, dite_false]
    have h1 : ∀ k : Fin N₁, (Fin.castAdd N₂ k).val < N₁ := fun k => k.isLt
    have h2 : ∀ k : Fin N₂, ¬(Fin.natAdd N₁ k).val < N₁ := fun k => by simp
    simp only [h1, h2, dite_true, dite_false, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1 <;> simp

lemma directSum_star {N₁ N₂ : ℕ}
    (X₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (X₂ : Matrix (Fin N₂) (Fin N₂) ℂ) :
    let bd (A₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℂ) :
        Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ :=
      Matrix.of fun r c =>
        if hr : r.val < N₁ then
          if hc : c.val < N₁ then A₁ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
        else
          if hc : c.val < N₁ then 0 else A₂ ⟨r.val - N₁, by omega⟩ ⟨c.val - N₁, by omega⟩
    star (bd X₁ X₂) = bd (star X₁) (star X₂) := by
  intro bd
  ext r c
  simp only [bd, Matrix.star_apply, Matrix.of_apply]
  by_cases hr : r.val < N₁ <;> by_cases hc : c.val < N₁ <;>
    simp [hr, hc]

lemma directSum_one {N₁ N₂ : ℕ} :
    (Matrix.of fun r c : Fin (N₁ + N₂) =>
      if hr : r.val < N₁ then
        if hc : c.val < N₁ then (1 : Matrix (Fin N₁) (Fin N₁) ℂ) ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < N₁ then 0
        else (1 : Matrix (Fin N₂) (Fin N₂) ℂ) ⟨r.val - N₁, by omega⟩ ⟨c.val - N₁, by omega⟩) =
      (1 : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ) := by
  ext r c
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases hr : r.val < N₁ <;> by_cases hc : c.val < N₁
  · simp only [hr, hc, dite_true]
    by_cases h : r = c
    · subst h; simp
    · have hne : (⟨r.val, hr⟩ : Fin N₁) ≠ ⟨c.val, hc⟩ := by
        intro hc'
        have hv : r.val = c.val := by injection hc'
        exact h (Fin.ext hv)
      simp [h, hne]
  · have hne : r ≠ c := fun hc' => hc (hc' ▸ hr)
    simp [hr, hc, hne]
  · have hne : r ≠ c := fun hc' => hr (hc' ▸ hc)
    simp [hr, hc, hne]
  · simp only [hr, hc, dite_false]
    by_cases h : r = c
    · subst h; simp
    · have hne : (⟨r.val - N₁, by omega⟩ : Fin N₂) ≠ ⟨c.val - N₁, by omega⟩ := by
        intro hc'
        have hval : r.val - N₁ = c.val - N₁ := congr_arg Fin.val hc'
        exact h (Fin.ext (by omega))
      simp [h, hne]

lemma directSum_tr {N₁ N₂ : ℕ}
    (X₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (X₂ : Matrix (Fin N₂) (Fin N₂) ℂ) :
    tr (Matrix.of fun r c : Fin (N₁ + N₂) =>
      if hr : r.val < N₁ then
        if hc : c.val < N₁ then X₁ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < N₁ then 0 else X₂ ⟨r.val - N₁, by omega⟩ ⟨c.val - N₁, by omega⟩) =
    tr X₁ + tr X₂ := by
  unfold tr
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Fin.sum_univ_add, Complex.add_re]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬(Fin.natAdd N₁ k).val < N₁ := by simp
    simp only [hnot, dite_false]
    have hsub : (Fin.natAdd N₁ k).val - N₁ = k.val := by simp
    congr 1 <;> exact Fin.ext hsub

lemma directSumField_unitary {N₁ N₂ : ℕ}
    (U₁ : V4 → Fin 4 → Matrix (Fin N₁) (Fin N₁) ℂ)
    (U₂ : V4 → Fin 4 → Matrix (Fin N₂) (Fin N₂) ℂ)
    (h₁ : ∀ v μ, U₁ v μ * star (U₁ v μ) = 1 ∧ star (U₁ v μ) * U₁ v μ = 1)
    (h₂ : ∀ v μ, U₂ v μ * star (U₂ v μ) = 1 ∧ star (U₂ v μ) * U₂ v μ = 1) :
    ∀ v μ, directSumField U₁ U₂ v μ * star (directSumField U₁ U₂ v μ) = 1 ∧
           star (directSumField U₁ U₂ v μ) * directSumField U₁ U₂ v μ = 1 := by
  intro v μ
  unfold directSumField
  constructor
  · rw [directSum_star, directSum_mul, (h₁ v μ).1, (h₂ v μ).1]
    exact directSum_one
  · rw [directSum_star, directSum_mul, (h₁ v μ).2, (h₂ v μ).2]
    exact directSum_one

lemma orientLink4_directSum {N₁ N₂ : ℕ}
    (U₁ : V4 → Fin 4 → Matrix (Fin N₁) (Fin N₁) ℂ)
    (U₂ : V4 → Fin 4 → Matrix (Fin N₂) (Fin N₂) ℂ) (v : V4) (μ : Fin 4) :
    orientLink4 (directSumField U₁ U₂) v μ =
      Matrix.of fun r c : Fin (N₁ + N₂) =>
        if hr : r.val < N₁ then
          if hc : c.val < N₁ then orientLink4 U₁ v μ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
        else
          if hc : c.val < N₁ then 0
          else orientLink4 U₂ v μ ⟨r.val - N₁, by omega⟩ ⟨c.val - N₁, by omega⟩ := by
  unfold orientLink4 directSumField
  cases hv : v μ
  · simp
  · simp [directSum_star]

lemma pairSum_directSum {N₁ N₂ : ℕ}
    (U₁ : V4 → Fin 4 → Matrix (Fin N₁) (Fin N₁) ℂ)
    (U₂ : V4 → Fin 4 → Matrix (Fin N₂) (Fin N₂) ℂ) :
    pairSum (covReflection4 (directSumField U₁ U₂)) =
      pairSum (covReflection4 U₁) + pairSum (covReflection4 U₂) := by
  unfold pairSum
  simp_rw [tr_covReflection4_pair]
  have hpt : ∀ i j : Fin 4, ∀ v : V4,
      tr (plaqHol4 (directSumField U₁ U₂) v i j) =
        tr (plaqHol4 U₁ v i j) + tr (plaqHol4 U₂ v i j) := by
    intro i j v
    unfold plaqHol4
    simp only [orientLink4_directSum, directSum_mul, directSum_tr]
  simp_rw [hpt, Finset.sum_add_distrib]

lemma hexSum_directSum {N₁ N₂ : ℕ}
    (U₁ : V4 → Fin 4 → Matrix (Fin N₁) (Fin N₁) ℂ)
    (U₂ : V4 → Fin 4 → Matrix (Fin N₂) (Fin N₂) ℂ) :
    hexSum (covReflection4 (directSumField U₁ U₂)) =
      hexSum (covReflection4 U₁) + hexSum (covReflection4 U₂) := by
  unfold hexSum
  simp_rw [tr_covReflection4_hex]
  have hpt : ∀ i j k : Fin 4, ∀ v : V4,
      tr (hexHol4 (directSumField U₁ U₂) v i j k) =
        tr (hexHol4 U₁ v i j k) + tr (hexHol4 U₂ v i j k) := by
    intro i j k v
    unfold hexHol4
    simp only [orientLink4_directSum, directSum_mul, directSum_tr]
  simp_rw [hpt, Finset.sum_add_distrib]

lemma dim_V4_prod (N : ℕ) : dim (V4 × Fin N) = 16 * (N : ℝ) := by
  unfold dim V4
  simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]

lemma cellPlaqMean4_directSum {N₁ N₂ : ℕ} (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (U₁ : V4 → Fin 4 → Matrix (Fin N₁) (Fin N₁) ℂ)
    (U₂ : V4 → Fin 4 → Matrix (Fin N₂) (Fin N₂) ℂ) :
    cellPlaqMean4 (directSumField U₁ U₂) =
      ((N₁ : ℝ) * cellPlaqMean4 U₁ + (N₂ : ℝ) * cellPlaqMean4 U₂) / ((N₁ : ℝ) + (N₂ : ℝ)) := by
  unfold cellPlaqMean4
  rw [pairSum_directSum, dim_V4_prod, dim_V4_prod, dim_V4_prod]
  have h1 : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast h₁
  have h2 : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast h₂
  have h12 : (0 : ℝ) < (N₁ : ℝ) + (N₂ : ℝ) := by linarith
  push_cast
  field_simp [h1.ne', h2.ne', h12.ne']

lemma cellHexMean4_directSum {N₁ N₂ : ℕ} (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (U₁ : V4 → Fin 4 → Matrix (Fin N₁) (Fin N₁) ℂ)
    (U₂ : V4 → Fin 4 → Matrix (Fin N₂) (Fin N₂) ℂ) :
    cellHexMean4 (directSumField U₁ U₂) =
      ((N₁ : ℝ) * cellHexMean4 U₁ + (N₂ : ℝ) * cellHexMean4 U₂) / ((N₁ : ℝ) + (N₂ : ℝ)) := by
  unfold cellHexMean4
  rw [hexSum_directSum, dim_V4_prod, dim_V4_prod, dim_V4_prod]
  have h1 : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast h₁
  have h2 : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast h₂
  have h12 : (0 : ℝ) < (N₁ : ℝ) + (N₂ : ℝ) := by linarith
  push_cast
  field_simp [h1.ne', h2.ne', h12.ne']

/-- Repeated direct sum of `k` identical copies of a `1 × 1` `U(1)` field. -/
def repeatU1 (k : ℕ) (U : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ) :
    V4 → Fin 4 → Matrix (Fin k) (Fin k) ℂ :=
  fun v μ => (U v μ 0 0) • (1 : Matrix (Fin k) (Fin k) ℂ)

lemma repeatU1_unitary (k : ℕ) (U : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    ∀ v μ, repeatU1 k U v μ * star (repeatU1 k U v μ) = 1 ∧
           star (repeatU1 k U v μ) * repeatU1 k U v μ = 1 := by
  intro v μ
  have hsc : U v μ 0 0 * starRingEnd ℂ (U v μ 0 0) = 1 := by
    have h00 := congr_fun (congr_fun (hU v μ).1 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply] using h00
  have hsc2 : starRingEnd ℂ (U v μ 0 0) * U v μ 0 0 = 1 := by
    rw [mul_comm]; exact hsc
  unfold repeatU1
  constructor
  · simp [star_smul, smul_smul, hsc2]
  · simp [star_smul, smul_smul, hsc]

lemma orientLink4_repeatU1 (k : ℕ) (U : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ) (v : V4) (μ : Fin 4) :
    orientLink4 (repeatU1 k U) v μ = (orientLink4 U v μ 0 0) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  unfold orientLink4 repeatU1
  cases hv : v μ <;> simp [star_smul, Matrix.star_apply]

lemma cellPlaqMean4_repeatU1 (k : ℕ) (hk : 0 < k)
    (U : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ) :
    cellPlaqMean4 (repeatU1 k U) = cellPlaqMean4 U := by
  unfold cellPlaqMean4 pairSum
  simp_rw [tr_covReflection4_pair]
  have hpt : ∀ i j : Fin 4, ∀ v : V4,
      tr (plaqHol4 (repeatU1 k U) v i j) = (k : ℝ) * tr (plaqHol4 U v i j) := by
    intro i j v
    unfold plaqHol4
    simp only [orientLink4_repeatU1, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have htr_smul : ∀ (z : ℂ), tr (z • (1 : Matrix (Fin k) (Fin k) ℂ)) = (k : ℝ) * z.re := by
      intro z; unfold tr; simp [Matrix.trace, Matrix.diag]
    rw [htr_smul]
    congr 1
    unfold tr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply]
    congr 1; ring
  simp_rw [hpt, ← Finset.mul_sum, dim_V4_prod]
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [Nat.cast_one, mul_one]
  field_simp [hkr.ne']

lemma cellHexMean4_repeatU1 (k : ℕ) (hk : 0 < k)
    (U : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ) :
    cellHexMean4 (repeatU1 k U) = cellHexMean4 U := by
  unfold cellHexMean4 hexSum
  simp_rw [tr_covReflection4_hex]
  have hpt : ∀ i j l : Fin 4, ∀ v : V4,
      tr (hexHol4 (repeatU1 k U) v i j l) = (k : ℝ) * tr (hexHol4 U v i j l) := by
    intro i j l v
    unfold hexHol4
    simp only [orientLink4_repeatU1, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have htr_smul : ∀ (z : ℂ), tr (z • (1 : Matrix (Fin k) (Fin k) ℂ)) = (k : ℝ) * z.re := by
      intro z; unfold tr; simp [Matrix.trace, Matrix.diag]
    rw [htr_smul]
    congr 1
    unfold tr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply]
    congr 1; ring
  simp_rw [hpt, ← Finset.mul_sum, dim_V4_prod]
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [Nat.cast_one, mul_one]
  field_simp [hkr.ne']

end HolonomyReduction

/-! ### Step 3: Theorem 2(a)–(b) — `ℤ₂`-Twisted Tetrahedral `SU(2)` Field & `SU(3)` Embedding -/

section TwistedTetrahedral

/-- The `ℤ₂` `π`-flux sign `(-1)^{∑_{ν < μ} v_ν}` on `[0,1]^4` (in `ℤ`). -/
def z2TwistZ (v : V4) (μ : Fin 4) : ℤ :=
  let parity : Bool :=
    match μ with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => v 0
    | ⟨2, _⟩ => xor (v 0) (v 1)
    | ⟨3, _⟩ => xor (xor (v 0) (v 1)) (v 2)
  if parity then -1 else 1

def z2OrientZ (v : V4) (μ : Fin 4) : ℤ :=
  if v μ = false then z2TwistZ v μ else z2TwistZ (flipBit4 v μ) μ

lemma z2Twist_plaq_neg_one (v : V4) (i j : Fin 4) (h : i ≠ j) :
    z2OrientZ v i * z2OrientZ (flipBit4 v i) j *
    z2OrientZ (flipBit4 (flipBit4 v i) j) i * z2OrientZ (flipBit4 v j) j = -1 := by
  revert v i j h; decide

lemma z2Twist_hex_neg_one (v : V4) (i j k : Fin 4)
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    let v1 := flipBit4 v i
    let v2 := flipBit4 v1 j
    let v3 := flipBit4 v2 k
    let v4 := flipBit4 v3 i
    let v5 := flipBit4 v4 j
    z2OrientZ v i * z2OrientZ v1 j * z2OrientZ v2 k *
    z2OrientZ v3 i * z2OrientZ v4 j * z2OrientZ v5 k = -1 := by
  revert v i j k h1 h2 h3; decide

/-- The 4 constant tetrahedral `SU(2)` matrices `A_μ = (i/√3)(v_μ · σ) ∈ SU(2)`. -/
def s3c : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

lemma s3c_sq : s3c ^ 2 = 3 := by
  unfold s3c
  norm_cast
  exact Real.sq_sqrt (by norm_num)

lemma s3c_ne_zero : s3c ≠ 0 := by
  intro h
  have := s3c_sq
  rw [h] at this
  norm_num at this

lemma s3c_star : star s3c = s3c := by
  unfold s3c
  simp

def tetMat (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  let vx : ℂ := match μ with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -1
  let vy : ℂ := match μ with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => -1
  let vz : ℂ := match μ with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => 1
  (s3c⁻¹) • !![Complex.I * vz, vy + Complex.I * vx;
                -vy + Complex.I * vx, -Complex.I * vz]

lemma tetMat_skew (μ : Fin 4) : star (tetMat μ) = -tetMat μ := by
  fin_cases μ <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [tetMat, Matrix.star_apply, s3c_star] <;> ring)

lemma tetMat_sq (μ : Fin 4) : tetMat μ * tetMat μ = -1 := by
  fin_cases μ <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [tetMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [s3c_sq] <;> norm_num)

lemma tetMat_unitary (μ : Fin 4) :
    tetMat μ * star (tetMat μ) = 1 ∧ star (tetMat μ) * tetMat μ = 1 := by
  rw [tetMat_skew]
  simp [tetMat_sq]

lemma tetMat_det (μ : Fin 4) : (tetMat μ).det = 1 := by
  fin_cases μ <;>
    (simp [tetMat, Matrix.det_fin_two] ; ring_nf ; simp [s3c_sq] ; norm_num)

/-- Every plaquette of `tetMat` alone has `tr ((A_i A_j)^2) = -14 / 9`. -/
lemma tetMat_plaq_tr (i j : Fin 4) (h : i ≠ j) :
    tr (tetMat i * tetMat j * tetMat i * tetMat j) = -(14 : ℝ) / 9 := by
  have hinv4 : (s3c⁻¹) ^ 4 = (9 : ℂ)⁻¹ := by
    have h2 : (s3c⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by rw [inv_pow, s3c_sq]
    calc (s3c⁻¹) ^ 4 = ((s3c⁻¹) ^ 2) ^ 2 := by ring
      _ = ((3 : ℂ)⁻¹) ^ 2 := by rw [h2]
      _ = (9 : ℂ)⁻¹ := by norm_num
  have htr : Matrix.trace (tetMat i * tetMat j * tetMat i * tetMat j) = -(14 : ℂ) / 9 := by
    fin_cases i <;> fin_cases j <;> first | contradiction |
      (simp [tetMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two];
       ring_nf; simp [hinv4]; norm_num)
  unfold tr
  rw [htr]
  norm_num

/-- Every skew-hexagon of `tetMat` alone has `tr ((A_i A_j A_k)^2) = 10 / 27`. -/
lemma tetMat_hex_tr (i j k : Fin 4) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    tr (tetMat i * tetMat j * tetMat k * tetMat i * tetMat j * tetMat k) = (10 : ℝ) / 27 := by
  have hinv6 : (s3c⁻¹) ^ 6 = (27 : ℂ)⁻¹ := by
    have h2 : (s3c⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by rw [inv_pow, s3c_sq]
    calc (s3c⁻¹) ^ 6 = ((s3c⁻¹) ^ 2) ^ 3 := by ring
      _ = ((3 : ℂ)⁻¹) ^ 3 := by rw [h2]
      _ = (27 : ℂ)⁻¹ := by norm_num
  have htr : Matrix.trace (tetMat i * tetMat j * tetMat k * tetMat i * tetMat j * tetMat k) =
      (10 : ℂ) / 27 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction |
      (simp [tetMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two];
       ring_nf; simp [hinv6]; norm_num)
  unfold tr
  rw [htr]
  norm_num

/-- The explicit `ℤ₂`-twisted tetrahedral `SU(2)` gauge field on `[0,1]^4`. -/
def tetField : V4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun v μ => ((z2TwistZ v μ : ℤ) : ℂ) • tetMat μ

theorem tetField_in_SU2 (v : V4) (μ : Fin 4) :
    tetField v μ * star (tetField v μ) = 1 ∧
    star (tetField v μ) * tetField v μ = 1 ∧
    (tetField v μ).det = 1 := by
  have hz2 : (z2TwistZ v μ : ℤ) ^ 2 = 1 := by
    unfold z2TwistZ; dsimp only; split_ifs <;> norm_num
  have hz2c : ((z2TwistZ v μ : ℤ) : ℂ) * ((z2TwistZ v μ : ℤ) : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using hz2)
  have hst : star ((z2TwistZ v μ : ℤ) : ℂ) = ((z2TwistZ v μ : ℤ) : ℂ) := by simp
  refine ⟨?_, ?_, ?_⟩
  · unfold tetField
    rw [star_smul, hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz2c, one_smul]
    exact (tetMat_unitary μ).1
  · unfold tetField
    rw [star_smul, hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz2c, one_smul]
    exact (tetMat_unitary μ).2
  · unfold tetField
    rw [Matrix.det_smul, Fintype.card_fin, sq, hz2c, one_mul]
    exact tetMat_det μ

def tetOrientZ (v : V4) (μ : Fin 4) : ℤ :=
  z2OrientZ v μ * if v μ = false then 1 else -1

lemma tetOrientZ_plaq (v : V4) (i j : Fin 4) (h : i ≠ j) :
    tetOrientZ v i * tetOrientZ (flipBit4 v i) j *
    tetOrientZ (flipBit4 (flipBit4 v i) j) i * tetOrientZ (flipBit4 v j) j = -1 := by
  revert v i j h; decide

lemma tetOrientZ_hex (v : V4) (i j k : Fin 4) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    let v1 := flipBit4 v i; let v2 := flipBit4 v1 j; let v3 := flipBit4 v2 k
    let v4 := flipBit4 v3 i; let v5 := flipBit4 v4 j
    tetOrientZ v i * tetOrientZ v1 j * tetOrientZ v2 k *
    tetOrientZ v3 i * tetOrientZ v4 j * tetOrientZ v5 k = 1 := by
  revert v i j k h1 h2 h3; decide

lemma orientLink4_tetField (v : V4) (μ : Fin 4) :
    orientLink4 tetField v μ = ((tetOrientZ v μ : ℤ) : ℂ) • tetMat μ := by
  unfold orientLink4 tetField tetOrientZ z2OrientZ
  cases hv : v μ
  · simp
  · simp [star_smul, tetMat_skew]

/-- **Theorem 2(a):** Exact cell means of the `ℤ₂`-twisted tetrahedral `SU(2)` field on `[0,1]^4`:
    `m = 7/9`, `Sf_bar = 4/3`, `hexMean = 5/27`, `Sh_bar = 88/27`! -/
theorem tetField_means :
    cellPlaqMean4 tetField = 7 / 9 ∧
    cellSfBar4 tetField = 4 / 3 ∧
    cellHexMean4 tetField = 5 / 27 ∧
    cellShBar4 tetField = 88 / 27 := by
  have hplaq_v : ∀ i j : Fin 4, i ≠ j → ∀ v : V4,
      tr (plaqHol4 tetField v i j) = 14 / 9 := by
    intro i j hij v
    have hsc : ((tetOrientZ v i : ℤ) : ℂ) * ((tetOrientZ (flipBit4 v i) j : ℤ) : ℂ) *
        ((tetOrientZ (flipBit4 (flipBit4 v i) j) i : ℤ) : ℂ) *
        ((tetOrientZ (flipBit4 v j) j : ℤ) : ℂ) = -1 := by
      exact_mod_cast tetOrientZ_plaq v i j hij
    have hmat : plaqHol4 tetField v i j = -(tetMat i * tetMat j * tetMat i * tetMat j) := by
      unfold plaqHol4
      simp only [orientLink4_tetField, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsc_rev : ((tetOrientZ (flipBit4 v j) j : ℤ) : ℂ) *
          (((tetOrientZ (flipBit4 (flipBit4 v i) j) i : ℤ) : ℂ) *
          (((tetOrientZ (flipBit4 v i) j : ℤ) : ℂ) *
          ((tetOrientZ v i : ℤ) : ℂ))) = -1 := by
        linear_combination hsc
      rw [hsc_rev, neg_one_smul]
    rw [hmat]
    have htr_neg : tr (-(tetMat i * tetMat j * tetMat i * tetMat j)) =
        -tr (tetMat i * tetMat j * tetMat i * tetMat j) := by
      unfold tr; simp [Matrix.trace_neg]
    rw [htr_neg, tetMat_plaq_tr i j hij]
    norm_num
  have hhex_v : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ∀ v : V4,
      tr (hexHol4 tetField v i j k) = 10 / 27 := by
    intro i j k h1 h2 h3 v
    have hsc : ((tetOrientZ v i : ℤ) : ℂ) * ((tetOrientZ (flipBit4 v i) j : ℤ) : ℂ) *
        ((tetOrientZ (flipBit4 (flipBit4 v i) j) k : ℤ) : ℂ) *
        ((tetOrientZ (flipBit4 (flipBit4 (flipBit4 v i) j) k) i : ℤ) : ℂ) *
        ((tetOrientZ (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j : ℤ) : ℂ) *
        ((tetOrientZ (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k : ℤ) : ℂ) = 1 := by
      exact_mod_cast tetOrientZ_hex v i j k h1 h2 h3
    have hmat : hexHol4 tetField v i j k =
        tetMat i * tetMat j * tetMat k * tetMat i * tetMat j * tetMat k := by
      unfold hexHol4
      simp only [orientLink4_tetField, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsc_rev :
          ((tetOrientZ (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k : ℤ) : ℂ) *
          (((tetOrientZ (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j : ℤ) : ℂ) *
          (((tetOrientZ (flipBit4 (flipBit4 (flipBit4 v i) j) k) i : ℤ) : ℂ) *
          (((tetOrientZ (flipBit4 (flipBit4 v i) j) k : ℤ) : ℂ) *
          (((tetOrientZ (flipBit4 v i) j : ℤ) : ℂ) *
          ((tetOrientZ v i : ℤ) : ℂ))))) = 1 := by
        linear_combination hsc
      rw [hsc_rev, one_smul]
    rw [hmat, tetMat_hex_tr i j k h1 h2 h3]
  have hcardV : (Finset.univ : Finset V4).card = 16 := by decide
  have hm : cellPlaqMean4 tetField = 7 / 9 := by
    unfold cellPlaqMean4 pairSum
    simp_rw [tr_covReflection4_pair]
    have hsum : ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ v : V4, tr (plaqHol4 tetField v i j) =
        12 * (16 * (14 / 9 : ℝ)) := by
      have hinner : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
          ∑ v : V4, tr (plaqHol4 tetField v i j) = 16 * (14 / 9 : ℝ) := by
        intro i j hj
        rw [Finset.sum_congr rfl fun v _ => hplaq_v i j (Ne.symm (Finset.mem_erase.mp hj).1) v,
            Finset.sum_const, hcardV, nsmul_eq_mul]
        norm_num
      have h1 : ∀ i : Fin 4,
          ∑ j ∈ Finset.univ.erase i, ∑ v : V4, tr (plaqHol4 tetField v i j) = 3 * (16 * (14 / 9 : ℝ)) := by
        intro i
        rw [Finset.sum_congr rfl (hinner i), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum, dim_V4_prod]
    norm_num
  have hhex : cellHexMean4 tetField = 5 / 27 := by
    unfold cellHexMean4 hexSum
    simp_rw [tr_covReflection4_hex]
    have hsum : ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ v : V4, tr (hexHol4 tetField v i j k) = 24 * (16 * (10 / 27 : ℝ)) := by
      have hinner : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i, ∀ k ∈ (Finset.univ.erase i).erase j,
          ∑ v : V4, tr (hexHol4 tetField v i j k) = 16 * (10 / 27 : ℝ) := by
        intro i j hj k hk
        have h1 : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
        have h3 : j ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
        have h2 : i ≠ k := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [Finset.sum_congr rfl fun v _ => hhex_v i j k h1 h2 h3 v,
            Finset.sum_const, hcardV, nsmul_eq_mul]
        norm_num
      have h2 : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
          ∑ k ∈ (Finset.univ.erase i).erase j, ∑ v : V4, tr (hexHol4 tetField v i j k) =
            2 * (16 * (10 / 27 : ℝ)) := by
        intro i j hj
        rw [Finset.sum_congr rfl (hinner i j hj), Finset.sum_const,
            Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      have h1 : ∀ i : Fin 4,
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
            ∑ v : V4, tr (hexHol4 tetField v i j k) = 6 * (16 * (10 / 27 : ℝ)) := by
        intro i
        rw [Finset.sum_congr rfl (h2 i), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum, dim_V4_prod]
    norm_num
  refine ⟨hm, ?_, hhex, ?_⟩
  · unfold cellSfBar4; rw [hm]; norm_num
  · unfold cellShBar4; rw [hhex]; norm_num

/-- **Refutation of the abelian `α_max = 9/5` conjecture for `SU(2)` (and all `U(N), N ≥ 2`):**
    `tetField` violates `Sh_bar - (9/5)*Sf_bar ≤ 4/5` (giving `116/135 > 4/5`), and forces
    `α ≤ 16/9 < 9/5` for every Turán-tight linear envelope `Sh_bar - α * Sf_bar ≤ 8 - 4 * α`! -/
theorem refute_abelian_nine_fifths :
    cellShBar4 tetField - (9 / 5 : ℝ) * cellSfBar4 tetField = 116 / 135 ∧
    (4 / 5 : ℝ) < cellShBar4 tetField - (9 / 5 : ℝ) * cellSfBar4 tetField ∧
    (∀ α : ℝ, cellShBar4 tetField - α * cellSfBar4 tetField ≤ 8 - 4 * α → α ≤ 16 / 9) ∧
    ((16 : ℝ) / 9 < 9 / 5) := by
  have ⟨_, hsf, _, hsh⟩ := tetField_means
  rw [hsf, hsh]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  intro α h
  linarith

/-- Trivial `1 × 1` identity gauge field on `[0,1]^4`. -/
def trivField1 : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 1

lemma trivField1_unitary (v : V4) (μ : Fin 4) :
    trivField1 v μ * star (trivField1 v μ) = 1 ∧ star (trivField1 v μ) * trivField1 v μ = 1 := by
  simp [trivField1]

lemma trivField1_means :
    cellPlaqMean4 trivField1 = 1 ∧ cellHexMean4 trivField1 = 1 := by
  have hcardV : (Finset.univ : Finset V4).card = 16 := by decide
  have h1 : ∀ v : V4, ∀ i j : Fin 4, tr (plaqHol4 trivField1 v i j) = 1 := by
    intro v i j; unfold plaqHol4 orientLink4 trivField1 tr
    cases v i <;> cases flipBit4 v i j <;> cases flipBit4 (flipBit4 v i) j i <;>
      cases flipBit4 v j j <;> simp
  have h2 : ∀ v : V4, ∀ i j k : Fin 4, tr (hexHol4 trivField1 v i j k) = 1 := by
    intro v i j k; unfold hexHol4 orientLink4 trivField1 tr; simp
  constructor
  · unfold cellPlaqMean4 pairSum
    simp_rw [tr_covReflection4_pair, h1, Finset.sum_const, hcardV, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, dim_V4_prod]
    norm_num
  · unfold cellHexMean4 hexSum
    simp_rw [tr_covReflection4_hex, h2]
    have hV : ∑ _v : V4, (1 : ℝ) = 16 := by rw [Finset.sum_const, hcardV, nsmul_eq_mul]; norm_num
    simp_rw [hV]
    have hsum : ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
        ∑ _k ∈ (Finset.univ.erase i).erase j, (16 : ℝ) = 24 * 16 := by
      have hc2 : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
          ((Finset.univ.erase i).erase j).card = 2 := by
        intro i j hj
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
      have hs1 : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
          ∑ _k ∈ (Finset.univ.erase i).erase j, (16 : ℝ) = 2 * 16 := by
        intro i j hj; rw [Finset.sum_const, hc2 i j hj, nsmul_eq_mul]; norm_num
      have hs2 : ∀ i : Fin 4,
          ∑ j ∈ Finset.univ.erase i, ∑ _k ∈ (Finset.univ.erase i).erase j, (16 : ℝ) = 6 * 16 := by
        intro i
        rw [Finset.sum_congr rfl (hs1 i), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        norm_num
      simp_rw [hs2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum, dim_V4_prod]
    norm_num

/-- **Theorem 2(b):** Block-diagonal `SU(3)` embedding `tetField ⊕ 1 ∈ SU(3)` attains
    `m = 23/27`, `Sf_bar = 8/9`, `Sh_bar = 176/81`, strictly lowering the `SU(3)` slope cap
    below the abelian maximal-torus value `11/6` to `α ≤ 310/171`! -/
def tetSU3Field : V4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  directSumField tetField trivField1

theorem tetSU3Field_unitary_and_means :
    (∀ v μ, tetSU3Field v μ * star (tetSU3Field v μ) = 1 ∧
            star (tetSU3Field v μ) * tetSU3Field v μ = 1) ∧
    cellPlaqMean4 tetSU3Field = 23 / 27 ∧
    cellSfBar4 tetSU3Field = 8 / 9 ∧
    cellShBar4 tetSU3Field = 176 / 81 ∧
    (∀ α : ℝ, cellShBar4 tetSU3Field - α * cellSfBar4 tetSU3Field ≤ 6 - 3 * α → α ≤ 310 / 171) ∧
    ((310 : ℝ) / 171 < 11 / 6) := by
  have hunit := directSumField_unitary tetField trivField1
    (fun v μ => ⟨(tetField_in_SU2 v μ).1, (tetField_in_SU2 v μ).2.1⟩) trivField1_unitary
  have ⟨hm2, _, hh2, _⟩ := tetField_means
  have ⟨hm1, hh1⟩ := trivField1_means
  have hm3 : cellPlaqMean4 tetSU3Field = 23 / 27 := by
    unfold tetSU3Field
    rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm2, hm1]
    norm_num
  have hh3 : cellHexMean4 tetSU3Field = 37 / 81 := by
    unfold tetSU3Field
    rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh2, hh1]
    norm_num
  have hsf3 : cellSfBar4 tetSU3Field = 8 / 9 := by unfold cellSfBar4; rw [hm3]; norm_num
  have hsh3 : cellShBar4 tetSU3Field = 176 / 81 := by unfold cellShBar4; rw [hh3]; norm_num
  refine ⟨hunit, hm3, hsf3, hsh3, ?_, by norm_num⟩
  intro α h
  rw [hsf3, hsh3] at h
  linarith

end TwistedTetrahedral

/-! ### Step 4: Theorem 2(c) — 4D Turán `U(1)`, Lifted `ℤ₆` Monopole, and `U(27)` Barrier -/

section UniversalObstruction

/-- The 4D Turán `K_{2,2}` crystal realized as a `ℤ₂ ⊂ U(1)` gauge field on `[0,1]^4`:
    `U_0 = 1`, `U_1(v) = (-1)^{v_0}`, `U_2 = 1`, `U_3(v) = (-1)^{v_2}`. -/
def turanPhaseZ (v : V4) (μ : Fin 4) : ℤ :=
  match μ with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => if v 0 then -1 else 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => if v 2 then -1 else 1

def turanOrientZ (v : V4) (μ : Fin 4) : ℤ :=
  if v μ = false then turanPhaseZ v μ else turanPhaseZ (flipBit4 v μ) μ

def turanU1Field : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun v μ => Matrix.of fun _ _ => ((turanPhaseZ v μ : ℤ) : ℂ)

lemma turanU1Field_unitary (v : V4) (μ : Fin 4) :
    turanU1Field v μ * star (turanU1Field v μ) = 1 ∧
    star (turanU1Field v μ) * turanU1Field v μ = 1 := by
  have hz : (turanPhaseZ v μ : ℤ) ^ 2 = 1 := by
    unfold turanPhaseZ; fin_cases μ <;> (split_ifs <;> norm_num)
  have hzc : ((turanPhaseZ v μ : ℤ) : ℂ) * ((turanPhaseZ v μ : ℤ) : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using hz)
  constructor
  · ext r c; fin_cases r; fin_cases c
    simp [turanU1Field, Matrix.mul_apply, Matrix.star_apply, hzc]
  · ext r c; fin_cases r; fin_cases c
    simp [turanU1Field, Matrix.mul_apply, Matrix.star_apply, hzc]

lemma turanU1_pair_sum_Z :
    ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ v : V4,
      (turanOrientZ v i * turanOrientZ (flipBit4 v i) j *
       turanOrientZ (flipBit4 (flipBit4 v i) j) i * turanOrientZ (flipBit4 v j) j) = 64 := by
  decide

lemma turanU1_hex_sum_Z :
    ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, ∑ v : V4,
      (let v1 := flipBit4 v i
       let v2 := flipBit4 v1 j
       let v3 := flipBit4 v2 k
       let v4 := flipBit4 v3 i
       let v5 := flipBit4 v4 j
       turanOrientZ v i * turanOrientZ v1 j * turanOrientZ v2 k *
       turanOrientZ v3 i * turanOrientZ v4 j * turanOrientZ v5 k) = -384 := by
  decide

theorem turanU1Field_means :
    cellPlaqMean4 turanU1Field = 1 / 3 ∧
    cellSfBar4 turanU1Field = 4 ∧
    cellHexMean4 turanU1Field = -1 ∧
    cellShBar4 turanU1Field = 8 := by
  have horient : ∀ v μ, orientLink4 turanU1Field v μ 0 0 = ((turanOrientZ v μ : ℤ) : ℂ) := by
    intro v μ; unfold orientLink4 turanU1Field turanOrientZ
    cases hv : v μ <;> simp [Matrix.star_apply]
  have hplaq_tr : ∀ v i j,
      tr (plaqHol4 turanU1Field v i j) =
        ((turanOrientZ v i * turanOrientZ (flipBit4 v i) j *
          turanOrientZ (flipBit4 (flipBit4 v i) j) i * turanOrientZ (flipBit4 v j) j : ℤ) : ℝ) := by
    intro v i j
    unfold plaqHol4 tr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply, horient]
    norm_cast
  have hhex_tr : ∀ v i j k,
      tr (hexHol4 turanU1Field v i j k) =
        ((let v1 := flipBit4 v i; let v2 := flipBit4 v1 j; let v3 := flipBit4 v2 k
          let v4 := flipBit4 v3 i; let v5 := flipBit4 v4 j
          turanOrientZ v i * turanOrientZ v1 j * turanOrientZ v2 k *
          turanOrientZ v3 i * turanOrientZ v4 j * turanOrientZ v5 k : ℤ) : ℝ) := by
    intro v i j k
    unfold hexHol4 tr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply, horient]
    norm_cast
  have hm : cellPlaqMean4 turanU1Field = 1 / 3 := by
    unfold cellPlaqMean4 pairSum
    simp_rw [tr_covReflection4_pair, hplaq_tr]
    have hcast : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ v : V4,
        ((turanOrientZ v i * turanOrientZ (flipBit4 v i) j *
          turanOrientZ (flipBit4 (flipBit4 v i) j) i * turanOrientZ (flipBit4 v j) j : ℤ) : ℝ)) = 64 := by
      exact_mod_cast turanU1_pair_sum_Z
    rw [hcast, dim_V4_prod]
    norm_num
  have hh : cellHexMean4 turanU1Field = -1 := by
    unfold cellHexMean4 hexSum
    simp_rw [tr_covReflection4_hex, hhex_tr]
    have hcast : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ v : V4,
        ((let v1 := flipBit4 v i; let v2 := flipBit4 v1 j; let v3 := flipBit4 v2 k
          let v4 := flipBit4 v3 i; let v5 := flipBit4 v4 j
          turanOrientZ v i * turanOrientZ v1 j * turanOrientZ v2 k *
          turanOrientZ v3 i * turanOrientZ v4 j * turanOrientZ v5 k : ℤ) : ℝ)) = -384 := by
      exact_mod_cast turanU1_hex_sum_Z
    rw [hcast, dim_V4_prod]
    norm_num
  exact ⟨hm, by unfold cellSfBar4; rw [hm]; norm_num, hh, by unfold cellShBar4; rw [hh]; norm_num⟩

/-- Primitive 6th root of unity `ζ = 1/2 + (√3/2) i ∈ U(1)` (with `ζ^3 = -1, ζ^6 = 1`). -/
def zeta6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma zeta6_mul_star : zeta6 * star zeta6 = 1 := by
  apply Complex.ext <;> simp [zeta6, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma zeta6_pow_six : zeta6 ^ 6 = 1 := by
  have h2 : zeta6 ^ 2 = ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := by
    apply Complex.ext <;> simp [zeta6, sq, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have h3 : zeta6 ^ 3 = -1 := by
    have : zeta6 ^ 3 = zeta6 ^ 2 * zeta6 := by ring
    rw [this, h2]
    apply Complex.ext <;> simp [zeta6, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  calc zeta6 ^ 6 = (zeta6 ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [h3]
    _ = 1 := by norm_num

lemma zeta6_star_eq_pow5 : star zeta6 = zeta6 ^ 5 := by
  have h5 : zeta6 ^ 5 * zeta6 = 1 := by simpa [pow_succ] using zeta6_pow_six
  calc star zeta6 = (zeta6 ^ 5 * zeta6) * star zeta6 := by rw [h5, one_mul]
    _ = zeta6 ^ 5 * (zeta6 * star zeta6) := by ring
    _ = zeta6 ^ 5 := by rw [zeta6_mul_star, mul_one]

/-- Integer exponent (mod 6) of the lifted 3D → 4D `ℤ₆` monopole on `[0,1]^4`:
    `U_0 = 1`, `U_1 = ζ^{-v_2 + v_3 - 2 v_2 v_3}`, `U_2 = ζ^{v_3 (2 v_1 - 1)}`, `U_3 = 1`. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

def z6Exp (v : V4) (μ : Fin 4) : ZMod 6 :=
  match μ with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ((-b2i (v 2) + b2i (v 3) - 2 * b2i (v 2) * b2i (v 3) : ℤ) : ZMod 6)
  | ⟨2, _⟩ => ((b2i (v 3) * (2 * b2i (v 1) - 1) : ℤ) : ZMod 6)
  | ⟨3, _⟩ => 0

def z6OrientExp (v : V4) (μ : Fin 4) : ZMod 6 :=
  if v μ = false then z6Exp v μ else -z6Exp (flipBit4 v μ) μ

/-- Exact doubled real part `2 * Re(ζ^e) ∈ {-2, -1, 1, 2}` for `e : ZMod 6`. -/
def z6TwiceReZ (e : ZMod 6) : ℤ :=
  match e.val with
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | _ => 1

lemma zeta6_pow_zmod_add (a b : ZMod 6) :
    zeta6 ^ (a + b).val = zeta6 ^ a.val * zeta6 ^ b.val := by
  have hmod : (a + b).val = (a.val + b.val) % 6 := ZMod.val_add a b
  rw [hmod, ← pow_add]
  have hdiv : a.val + b.val = 6 * ((a.val + b.val) / 6) + (a.val + b.val) % 6 :=
    (Nat.div_add_mod (a.val + b.val) 6).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zeta6_pow_six, one_pow, one_mul]

lemma zeta6_pow_zmod_neg (a : ZMod 6) :
    star (zeta6 ^ a.val) = zeta6 ^ (-a).val := by
  have h0 : zeta6 ^ a.val * zeta6 ^ (-a).val = 1 := by
    rw [← zeta6_pow_zmod_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hu : zeta6 ^ a.val * star (zeta6 ^ a.val) = 1 := by
    rw [star_pow, ← mul_pow, zeta6_mul_star, one_pow]
  calc star (zeta6 ^ a.val) = (zeta6 ^ (-a).val * zeta6 ^ a.val) * star (zeta6 ^ a.val) := by
        rw [mul_comm (zeta6 ^ (-a).val), h0, one_mul]
    _ = zeta6 ^ (-a).val * (zeta6 ^ a.val * star (zeta6 ^ a.val)) := by ring
    _ = zeta6 ^ (-a).val := by rw [hu, mul_one]

lemma zeta6_pow_zmod_re (e : ZMod 6) :
    (zeta6 ^ e.val).re = ((z6TwiceReZ e : ℤ) : ℝ) / 2 := by
  have h2 : zeta6 ^ 2 = ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := by
    apply Complex.ext <;> simp [zeta6, sq, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have h3 : zeta6 ^ 3 = -1 := by
    have : zeta6 ^ 3 = zeta6 ^ 2 * zeta6 := by ring
    rw [this, h2]
    apply Complex.ext <;> simp [zeta6, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have h4 : zeta6 ^ 4 = -zeta6 := by
    calc zeta6 ^ 4 = zeta6 ^ 3 * zeta6 := by ring
      _ = -zeta6 := by rw [h3]; ring
  have h5 : zeta6 ^ 5 = -(zeta6 ^ 2) := by
    calc zeta6 ^ 5 = zeta6 ^ 3 * zeta6 ^ 2 := by ring
      _ = -(zeta6 ^ 2) := by rw [h3]; ring
  have hlt : e.val < 6 := ZMod.val_lt e
  have hnat : ∀ n : ℕ, n < 6 →
      (zeta6 ^ n).re = ((match n with | 0 => (2 : ℤ) | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | _ => 1 : ℤ) : ℝ) / 2 := by
    intro n hn
    interval_cases n
    · simp
    · simp [zeta6]
    · rw [h2]; norm_num
    · simp [h3]
    · rw [h4]; simp [zeta6]; norm_num
    · simp [h5, h2]
  simpa [z6TwiceReZ] using hnat e.val hlt

def z6U1Field : V4 → Fin 4 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun v μ => Matrix.of fun _ _ => zeta6 ^ (z6Exp v μ).val

lemma z6U1Field_unitary (v : V4) (μ : Fin 4) :
    z6U1Field v μ * star (z6U1Field v μ) = 1 ∧
    star (z6U1Field v μ) * z6U1Field v μ = 1 := by
  have hz : zeta6 * starRingEnd ℂ zeta6 = 1 := by simpa [Complex.star_def] using zeta6_mul_star
  have hu : zeta6 ^ (z6Exp v μ).val * (starRingEnd ℂ zeta6) ^ (z6Exp v μ).val = 1 := by
    rw [← mul_pow, hz, one_pow]
  have hu2 : (starRingEnd ℂ zeta6) ^ (z6Exp v μ).val * zeta6 ^ (z6Exp v μ).val = 1 := by
    rw [mul_comm]; exact hu
  constructor
  · ext r c; fin_cases r; fin_cases c
    simp [z6U1Field, Matrix.mul_apply, Matrix.star_apply, hu]
  · ext r c; fin_cases r; fin_cases c
    simp [z6U1Field, Matrix.mul_apply, Matrix.star_apply, hu2]

lemma z6U1_pair_sum_Z :
    ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ v : V4,
      z6TwiceReZ (z6OrientExp v i + z6OrientExp (flipBit4 v i) j +
        z6OrientExp (flipBit4 (flipBit4 v i) j) i + z6OrientExp (flipBit4 v j) j) = 288 := by
  decide

lemma z6U1_hex_sum_Z :
    ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, ∑ v : V4,
      (let v1 := flipBit4 v i; let v2 := flipBit4 v1 j; let v3 := flipBit4 v2 k
       let v4 := flipBit4 v3 i; let v5 := flipBit4 v4 j
       z6TwiceReZ (z6OrientExp v i + z6OrientExp v1 j + z6OrientExp v2 k +
         z6OrientExp v3 i + z6OrientExp v4 j + z6OrientExp v5 k)) = 96 := by
  decide

theorem z6U1Field_means :
    cellPlaqMean4 z6U1Field = 3 / 4 ∧
    cellHexMean4 z6U1Field = 1 / 8 ∧
    cellShBar4 z6U1Field = 7 / 2 := by
  have horient : ∀ v μ, orientLink4 z6U1Field v μ 0 0 = zeta6 ^ (z6OrientExp v μ).val := by
    intro v μ; unfold orientLink4 z6U1Field z6OrientExp
    cases hv : v μ
    · simp
    · simp only [Bool.true_eq_false, ite_false, Matrix.star_apply, Matrix.of_apply]
      exact zeta6_pow_zmod_neg _
  have hplaq_tr : ∀ v i j,
      tr (plaqHol4 z6U1Field v i j) =
        ((z6TwiceReZ (z6OrientExp v i + z6OrientExp (flipBit4 v i) j +
          z6OrientExp (flipBit4 (flipBit4 v i) j) i + z6OrientExp (flipBit4 v j) j) : ℤ) : ℝ) / 2 := by
    intro v i j
    unfold plaqHol4 tr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply, horient]
    rw [← zeta6_pow_zmod_add, ← zeta6_pow_zmod_add, ← zeta6_pow_zmod_add, zeta6_pow_zmod_re]
  have hhex_tr : ∀ v i j k,
      tr (hexHol4 z6U1Field v i j k) =
        ((let v1 := flipBit4 v i; let v2 := flipBit4 v1 j; let v3 := flipBit4 v2 k
          let v4 := flipBit4 v3 i; let v5 := flipBit4 v4 j
          z6TwiceReZ (z6OrientExp v i + z6OrientExp v1 j + z6OrientExp v2 k +
            z6OrientExp v3 i + z6OrientExp v4 j + z6OrientExp v5 k) : ℤ) : ℝ) / 2 := by
    intro v i j k
    unfold hexHol4 tr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply, horient]
    rw [← zeta6_pow_zmod_add, ← zeta6_pow_zmod_add, ← zeta6_pow_zmod_add,
        ← zeta6_pow_zmod_add, ← zeta6_pow_zmod_add, zeta6_pow_zmod_re]
  have hm : cellPlaqMean4 z6U1Field = 3 / 4 := by
    unfold cellPlaqMean4 pairSum
    simp_rw [tr_covReflection4_pair, hplaq_tr, ← Finset.sum_div]
    have hcast : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ v : V4,
        ((z6TwiceReZ (z6OrientExp v i + z6OrientExp (flipBit4 v i) j +
          z6OrientExp (flipBit4 (flipBit4 v i) j) i + z6OrientExp (flipBit4 v j) j) : ℤ) : ℝ)) = 288 := by
      exact_mod_cast z6U1_pair_sum_Z
    rw [hcast, dim_V4_prod]
    norm_num
  have hh : cellHexMean4 z6U1Field = 1 / 8 := by
    unfold cellHexMean4 hexSum
    simp_rw [tr_covReflection4_hex, hhex_tr, ← Finset.sum_div]
    have hcast : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ v : V4,
        ((let v1 := flipBit4 v i; let v2 := flipBit4 v1 j; let v3 := flipBit4 v2 k
          let v4 := flipBit4 v3 i; let v5 := flipBit4 v4 j
          z6TwiceReZ (z6OrientExp v i + z6OrientExp v1 j + z6OrientExp v2 k +
            z6OrientExp v3 i + z6OrientExp v4 j + z6OrientExp v5 k) : ℤ) : ℝ)) = 96 := by
      exact_mod_cast z6U1_hex_sum_Z
    rw [hcast, dim_V4_prod]
    norm_num
  exact ⟨hm, hh, by unfold cellShBar4; rw [hh]; norm_num⟩

/-- **Theorem 2(c): Universal `U(N)` Obstruction Barrier at `-201368/19683 ≈ -10.23055 < -10`.**
    - `u5ObstructionField = 3 Turán ⊕ 2 ℤ₆ ∈ U(5)` attains `m = 1/2`, `Sh_bar = 31/5 > 6`.
    - `u27ObstructionField = 15 Turán ⊕ 12 ℤ₆ ∈ U(27)` attains `m = 14/27`, `Sh_bar = 6`, and
      `4 * (4 * (1 - m^3) - Sh_bar) = -201368/19683 < -1023/100 < -10`! -/
def u5ObstructionField : V4 → Fin 4 → Matrix (Fin 5) (Fin 5) ℂ :=
  directSumField (repeatU1 3 turanU1Field) (repeatU1 2 z6U1Field)

def u27ObstructionField : V4 → Fin 4 → Matrix (Fin 27) (Fin 27) ℂ :=
  directSumField (repeatU1 15 turanU1Field) (repeatU1 12 z6U1Field)

theorem universal_u5_and_u27_obstruction_barrier :
    (∀ v μ, u5ObstructionField v μ * star (u5ObstructionField v μ) = 1 ∧
            star (u5ObstructionField v μ) * u5ObstructionField v μ = 1) ∧
    (∀ v μ, u27ObstructionField v μ * star (u27ObstructionField v μ) = 1 ∧
            star (u27ObstructionField v μ) * u27ObstructionField v μ = 1) ∧
    cellPlaqMean4 u5ObstructionField = 1 / 2 ∧
    cellShBar4 u5ObstructionField = 31 / 5 ∧
    cellPlaqMean4 u27ObstructionField = 14 / 27 ∧
    cellShBar4 u27ObstructionField = 6 ∧
    4 * (4 * (1 - cellPlaqMean4 u27ObstructionField ^ 3) - cellShBar4 u27ObstructionField) =
      -(201368 : ℝ) / 19683 ∧
    4 * (4 * (1 - cellPlaqMean4 u27ObstructionField ^ 3) - cellShBar4 u27ObstructionField) <
      -(1023 : ℝ) / 100 := by
  have hu5 := directSumField_unitary (repeatU1 3 turanU1Field) (repeatU1 2 z6U1Field)
    (repeatU1_unitary 3 turanU1Field turanU1Field_unitary)
    (repeatU1_unitary 2 z6U1Field z6U1Field_unitary)
  have hu27 := directSumField_unitary (repeatU1 15 turanU1Field) (repeatU1 12 z6U1Field)
    (repeatU1_unitary 15 turanU1Field turanU1Field_unitary)
    (repeatU1_unitary 12 z6U1Field z6U1Field_unitary)
  have ⟨hmt, _, hht, _⟩ := turanU1Field_means
  have ⟨hmz, hhz, _⟩ := z6U1Field_means
  have hm5 : cellPlaqMean4 u5ObstructionField = 1 / 2 := by
    unfold u5ObstructionField
    rw [cellPlaqMean4_directSum (by norm_num) (by norm_num),
        cellPlaqMean4_repeatU1 3 (by norm_num), cellPlaqMean4_repeatU1 2 (by norm_num), hmt, hmz]
    norm_num
  have hh5 : cellHexMean4 u5ObstructionField = -(11 / 20 : ℝ) := by
    unfold u5ObstructionField
    rw [cellHexMean4_directSum (by norm_num) (by norm_num),
        cellHexMean4_repeatU1 3 (by norm_num), cellHexMean4_repeatU1 2 (by norm_num), hht, hhz]
    norm_num
  have hsh5 : cellShBar4 u5ObstructionField = 31 / 5 := by
    unfold cellShBar4; rw [hh5]; norm_num
  have hm27 : cellPlaqMean4 u27ObstructionField = 14 / 27 := by
    unfold u27ObstructionField
    rw [cellPlaqMean4_directSum (by norm_num) (by norm_num),
        cellPlaqMean4_repeatU1 15 (by norm_num), cellPlaqMean4_repeatU1 12 (by norm_num), hmt, hmz]
    norm_num
  have hh27 : cellHexMean4 u27ObstructionField = -(1 / 2 : ℝ) := by
    unfold u27ObstructionField
    rw [cellHexMean4_directSum (by norm_num) (by norm_num),
        cellHexMean4_repeatU1 15 (by norm_num), cellHexMean4_repeatU1 12 (by norm_num), hht, hhz]
    norm_num
  have hsh27 : cellShBar4 u27ObstructionField = 6 := by
    unfold cellShBar4; rw [hh27]; norm_num
  refine ⟨hu5, hu27, hm5, hsh5, hm27, hsh27, ?_, ?_⟩
  · rw [hm27, hsh27]; norm_num
  · rw [hm27, hsh27]; norm_num

/-- For every rank `N = 2 + k ≥ 3` (`k ≥ 1`), the unitary direct sum `tetField ⊕ (turanU1Field)^{⊕k} ∈ U(2+k)`
    strictly violates EVERY Turán-tight linear 4-cell inequality `Sh_bar - α * Sf_bar ≤ 8 - 4 * α`
    for every `α > 16 / 9` (since `turanU1Field` lies identically on the Turán line `Sh_bar = 8, Sf_bar = 4`).
    Together with `refute_abelian_nine_fifths` (`N = 2`), this caps `α_max^{U(N)} ≤ 16 / 9 < 9 / 5`
    for EVERY `N ≥ 2`! -/
def tetPlusTuranField (k : ℕ) : V4 → Fin 4 → Matrix (Fin (2 + k)) (Fin (2 + k)) ℂ :=
  directSumField tetField (repeatU1 k turanU1Field)

theorem refute_turan_tight_above_16_9_all_N_ge_3 (k : ℕ) (hk : 0 < k) :
    (∀ v μ, tetPlusTuranField k v μ * star (tetPlusTuranField k v μ) = 1 ∧
            star (tetPlusTuranField k v μ) * tetPlusTuranField k v μ = 1) ∧
    ∀ α : ℝ, (16 / 9 : ℝ) < α →
      8 - 4 * α < cellShBar4 (tetPlusTuranField k) - α * cellSfBar4 (tetPlusTuranField k) := by
  have hu := directSumField_unitary tetField (repeatU1 k turanU1Field)
    (fun v μ => ⟨(tetField_in_SU2 v μ).1, (tetField_in_SU2 v μ).2.1⟩)
    (repeatU1_unitary k turanU1Field turanU1Field_unitary)
  have ⟨hm_tet, hsf_tet, hh_tet, hsh_tet⟩ := tetField_means
  have ⟨hm_tur, _, hh_tur, _⟩ := turanU1Field_means
  have hm_sum : cellPlaqMean4 (tetPlusTuranField k) =
      (2 * (7 / 9 : ℝ) + (k : ℝ) * (1 / 3 : ℝ)) / (2 + (k : ℝ)) := by
    unfold tetPlusTuranField
    rw [cellPlaqMean4_directSum (by norm_num) hk, cellPlaqMean4_repeatU1 k hk, hm_tet, hm_tur]
    norm_num
  have hh_sum : cellHexMean4 (tetPlusTuranField k) =
      (2 * (5 / 27 : ℝ) + (k : ℝ) * (-1 : ℝ)) / (2 + (k : ℝ)) := by
    unfold tetPlusTuranField
    rw [cellHexMean4_directSum (by norm_num) hk, cellHexMean4_repeatU1 k hk, hh_tet, hh_tur]
    norm_num
  refine ⟨hu, ?_⟩
  intro α hα
  unfold cellShBar4 cellSfBar4
  rw [hm_sum, hh_sum]
  have hkpos : (0 : ℝ) < 2 + (k : ℝ) := by positivity
  have hdiff :
      4 * (1 - (2 * (5 / 27 : ℝ) + (k : ℝ) * (-1 : ℝ)) / (2 + (k : ℝ))) -
      α * (6 * (1 - (2 * (7 / 9 : ℝ) + (k : ℝ) * (1 / 3 : ℝ)) / (2 + (k : ℝ)))) -
      (8 - 4 * α) =
      (16 / 3 : ℝ) * (α - 16 / 9) / (2 + (k : ℝ)) := by
    field_simp [hkpos.ne']
    ring
  have hpos : 0 < (16 / 3 : ℝ) * (α - 16 / 9) / (2 + (k : ℝ)) := by
    have : 0 < α - 16 / 9 := by linarith
    positivity
  linarith

/-- Binary-doubled direct sum of `27` copies of `tetField` (`rank = 54`) plus `74` copies of
    `turanU1Field` (`rank = 74`), forming the exact `U(128)` tetrahedral two-invariant barrier
    at `(m_C, Sh_bar) = (25/48, 6)` with defect `-70921 / 6912 ≈ -10.260561 < -10.26`
    (strictly sharpening the abelian `U(27)` barrier `-201368 / 19683 ≈ -10.230554`). -/
def tetField2 : V4 → Fin 4 → Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℂ := directSumField tetField tetField
def tetField4 : V4 → Fin 4 → Matrix (Fin ((2 + 2) + (2 + 2))) (Fin ((2 + 2) + (2 + 2))) ℂ :=
  directSumField tetField2 tetField2
def tetField8 := directSumField tetField4 tetField4
def tetField16 := directSumField tetField8 tetField8
def tetField24 := directSumField tetField16 tetField8
def tetField26 := directSumField tetField24 tetField2
def tetField27 := directSumField tetField26 tetField

def u128ObstructionField := directSumField tetField27 (repeatU1 74 turanU1Field)

theorem universal_u128_tetrahedral_barrier :
    (∀ v μ, u128ObstructionField v μ * star (u128ObstructionField v μ) = 1 ∧
            star (u128ObstructionField v μ) * u128ObstructionField v μ = 1) ∧
    cellPlaqMean4 u128ObstructionField = 25 / 48 ∧
    cellShBar4 u128ObstructionField = 6 ∧
    4 * (4 * (1 - cellPlaqMean4 u128ObstructionField ^ 3) - cellShBar4 u128ObstructionField) =
      -(70921 : ℝ) / 6912 ∧
    4 * (4 * (1 - cellPlaqMean4 u128ObstructionField ^ 3) - cellShBar4 u128ObstructionField) <
      -(1026 : ℝ) / 100 ∧
    cellShBar4 tetField = 8 - 2 * (1 + cellPlaqMean4 tetField) * (3 * cellPlaqMean4 tetField - 1) := by
  have hu1 : ∀ v μ, tetField v μ * star (tetField v μ) = 1 ∧ star (tetField v μ) * tetField v μ = 1 :=
    fun v μ => ⟨(tetField_in_SU2 v μ).1, (tetField_in_SU2 v μ).2.1⟩
  have hu2 := directSumField_unitary _ _ hu1 hu1
  have hu4 := directSumField_unitary _ _ hu2 hu2
  have hu8 := directSumField_unitary _ _ hu4 hu4
  have hu16 := directSumField_unitary _ _ hu8 hu8
  have hu24 := directSumField_unitary _ _ hu16 hu8
  have hu26 := directSumField_unitary _ _ hu24 hu2
  have hu27 := directSumField_unitary _ _ hu26 hu1
  have hu128 := directSumField_unitary _ _ hu27 (repeatU1_unitary 74 turanU1Field turanU1Field_unitary)
  have ⟨hm_tet, _, hh_tet, hsh_tet⟩ := tetField_means
  have ⟨hm_tur, _, hh_tur, _⟩ := turanU1Field_means
  have hm2 : cellPlaqMean4 tetField2 = 7 / 9 := by
    unfold tetField2; rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm_tet]; norm_num
  have hm4 : cellPlaqMean4 tetField4 = 7 / 9 := by
    unfold tetField4; rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm2]; norm_num
  have hm8 : cellPlaqMean4 tetField8 = 7 / 9 := by
    unfold tetField8; rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm4]; norm_num
  have hm16 : cellPlaqMean4 tetField16 = 7 / 9 := by
    unfold tetField16; rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm8]; norm_num
  have hm24 : cellPlaqMean4 tetField24 = 7 / 9 := by
    unfold tetField24; rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm16, hm8]; norm_num
  have hm26 : cellPlaqMean4 tetField26 = 7 / 9 := by
    unfold tetField26; rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm24, hm2]; norm_num
  have hm27 : cellPlaqMean4 tetField27 = 7 / 9 := by
    unfold tetField27; rw [cellPlaqMean4_directSum (by norm_num) (by norm_num), hm26, hm_tet]; norm_num
  have hh2 : cellHexMean4 tetField2 = 5 / 27 := by
    unfold tetField2; rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh_tet]; norm_num
  have hh4 : cellHexMean4 tetField4 = 5 / 27 := by
    unfold tetField4; rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh2]; norm_num
  have hh8 : cellHexMean4 tetField8 = 5 / 27 := by
    unfold tetField8; rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh4]; norm_num
  have hh16 : cellHexMean4 tetField16 = 5 / 27 := by
    unfold tetField16; rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh8]; norm_num
  have hh24 : cellHexMean4 tetField24 = 5 / 27 := by
    unfold tetField24; rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh16, hh8]; norm_num
  have hh26 : cellHexMean4 tetField26 = 5 / 27 := by
    unfold tetField26; rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh24, hh2]; norm_num
  have hh27 : cellHexMean4 tetField27 = 5 / 27 := by
    unfold tetField27; rw [cellHexMean4_directSum (by norm_num) (by norm_num), hh26, hh_tet]; norm_num
  have hm128 : cellPlaqMean4 u128ObstructionField = 25 / 48 := by
    unfold u128ObstructionField
    rw [cellPlaqMean4_directSum (by norm_num) (by norm_num),
        cellPlaqMean4_repeatU1 74 (by norm_num), hm27, hm_tur]
    norm_num
  have hh128 : cellHexMean4 u128ObstructionField = -(1 / 2 : ℝ) := by
    unfold u128ObstructionField
    rw [cellHexMean4_directSum (by norm_num) (by norm_num),
        cellHexMean4_repeatU1 74 (by norm_num), hh27, hh_tur]
    norm_num
  have hsh128 : cellShBar4 u128ObstructionField = 6 := by
    unfold cellShBar4; rw [hh128]; norm_num
  refine ⟨hu128, hm128, hsh128, ?_, ?_, ?_⟩
  · rw [hm128, hsh128]; norm_num
  · rw [hm128, hsh128]; norm_num
  · rw [hm_tet, hsh_tet]; norm_num

end UniversalObstruction

end Envelope7
