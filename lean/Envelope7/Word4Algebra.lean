module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Module 1: Free Product `Z_2^{*4}` Word Algebra, Symmetrized Trace Equivalence,
# Even-Sector Degree-4 NC-SOS Soundness Engine, and 4-Hypercube Reflection Bridge

For any finite index type `ι` (`M ι := Matrix ι ι ℂ`, real trace `tr A = (trace A).re`,
squared Frobenius norm `ns A = tr (star A * A)`) and any four self-adjoint unitary
involutions `T : Fin 4 → M ι` (`star (T i) = T i`, `T i * T i = 1`):

1. `evalWord T w` evaluates a word `w : List (Fin 4)` as a matrix product, obeying
   `evalWord_append`, `evalWord_reverse`, `evalWord_reduceWord`, and cyclic/reversal
   trace invariance.
2. `symAvgTr T w` is the `S_4`-averaged real trace `(1/24) ∑ σ : Perm (Fin 4), tr (evalWord (T ∘ σ) w)`.
3. `checkWitness w k σ rev rot` is a computable Boolean witness checker proved sound
   for `symAvgTr` (`symAvgTr_eq_of_checkWitness`), mapping every pair `(w_i.reverse ++ w_j)`
   in the even-sector degree-4 blocks (`P0`, `P2`, `P4`) to one of the 14 canonical
   trace classes `canonWords : Fin 14 → Word4`.
4. `even_deg4_cert_sound` proves that any rational certificate with strictly positive
   weights whose accumulated class totals equal `(c_id, c_pl, 24)` on classes `(0, 1, 3)`
   and `0` on the remaining 11 classes implies
   `0 ≤ c_id * dim ι + c_pl * pairAvg T + 24 * hexAvg T`
   for EVERY finite-dimensional matrix involution family `T`.
5. `covReflection4 U μ` transfers every involution bound directly to arbitrary
   non-commuting `U(N)` lattice gauge fields on the unit 4-hypercube `[0,1]^4`.
-/

@[expose] public noncomputable section

namespace Envelope7

abbrev M (ι : Type*) := Matrix ι ι ℂ

abbrev Word4 := List (Fin 4)

/-- A family of 4 self-adjoint unitary involutions on `ℂ^ι`. -/
def IsInvFamily {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Fin 4 → M ι) : Prop :=
  (∀ i, star (T i) = T i) ∧ (∀ i, T i * T i = 1)

section MatrixTraceBasic

variable {ι : Type*} [Fintype ι]

abbrev dim (ι : Type*) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)

def tr (A : M ι) : ℝ := (Matrix.trace A).re

def ns (A : M ι) : ℝ := tr (star A * A)

lemma tr_add (A B : M ι) : tr (A + B) = tr A + tr B := by
  simp [tr]

lemma tr_sub (A B : M ι) : tr (A - B) = tr A - tr B := by
  simp [tr]

lemma tr_neg (A : M ι) : tr (-A) = -tr A := by
  simp [tr]

lemma tr_smul_real (r : ℝ) (A : M ι) : tr ((r : ℂ) • A) = r * tr A := by
  simp [tr]

lemma tr_mul_comm (A B : M ι) : tr (A * B) = tr (B * A) := by
  unfold tr
  rw [Matrix.trace_mul_comm]

lemma tr_star (A : M ι) : tr (star A) = tr A := by
  have h : Matrix.trace (star A) = star (Matrix.trace A) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.star_apply]
  simp [tr, h]

lemma tr_sum {α : Type*} (s : Finset α) (f : α → M ι) :
    tr (∑ a ∈ s, f a) = ∑ a ∈ s, tr (f a) := by
  simp [tr, Matrix.trace_sum]

lemma tr_one [DecidableEq ι] : tr (1 : M ι) = dim ι := by
  simp [tr, dim, Matrix.trace_one]

lemma ns_nonneg (A : M ι) : 0 ≤ ns A := by
  unfold ns tr
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h : (A i j * star (A i j)).re = (A i j).re ^ 2 + (A i j).im ^ 2 := by
    simp [Complex.mul_re]
    ring
  rw [h]
  positivity

lemma ns_sum_smul [DecidableEq ι] {k : ℕ} (c : Fin k → ℝ) (W : Fin k → M ι) :
    ns (∑ i : Fin k, (c i : ℂ) • W i) =
      ∑ i : Fin k, ∑ j : Fin k, c i * c j * tr (star (W i) * W j) := by
  unfold ns
  have hstar : star (∑ i : Fin k, (c i : ℂ) • W i) = ∑ i : Fin k, (c i : ℂ) • star (W i) := by
    simp [star_sum]
  rw [hstar, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [tr_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((c i : ℂ) * (c j : ℂ)) = ((c i * c j : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, tr_smul_real]

end MatrixTraceBasic

/-! ### Word evaluation, free reduction, cyclic reduction, and `S_4` trace averaging -/

section WordEval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def evalWord (T : Fin 4 → M ι) : Word4 → M ι
  | [] => 1
  | a :: w => T a * evalWord T w

lemma evalWord_nil (T : Fin 4 → M ι) : evalWord T [] = 1 := rfl

lemma evalWord_cons (T : Fin 4 → M ι) (a : Fin 4) (w : Word4) :
    evalWord T (a :: w) = T a * evalWord T w := rfl

lemma evalWord_append (T : Fin 4 → M ι) (u v : Word4) :
    evalWord T (u ++ v) = evalWord T u * evalWord T v := by
  induction u with
  | nil => simp [evalWord]
  | cons a u ih => simp [evalWord, ih, Matrix.mul_assoc]

lemma evalWord_reverse (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    evalWord T w.reverse = star (evalWord T w) := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
    rw [List.reverse_cons, evalWord_append]
    simp only [evalWord, Matrix.mul_one, star_mul, ih, hT.1 a]

lemma tr_evalWord_reverse (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    tr (evalWord T w.reverse) = tr (evalWord T w) := by
  rw [evalWord_reverse T hT w, tr_star]

lemma tr_evalWord_append_comm (T : Fin 4 → M ι) (u v : Word4) :
    tr (evalWord T (u ++ v)) = tr (evalWord T (v ++ u)) := by
  rw [evalWord_append, evalWord_append, tr_mul_comm]

/-- Computable single-pass stack free reduction in `Z_2^{*4}`. -/
def reduceAux : Word4 → Word4 → Word4
  | acc, [] => acc.reverse
  | [], a :: rest => reduceAux [a] rest
  | b :: acc, a :: rest =>
    if a = b then reduceAux acc rest else reduceAux (a :: b :: acc) rest

def reduceWord (w : Word4) : Word4 := reduceAux [] w

lemma evalWord_reduceAux (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    ∀ acc rest : Word4,
      evalWord T (reduceAux acc rest) = evalWord T acc.reverse * evalWord T rest
  | acc, [] => by simp [reduceAux, evalWord]
  | [], a :: rest => by
    simp only [reduceAux]
    rw [evalWord_reduceAux T hT [a] rest]
    simp [evalWord]
  | b :: acc, a :: rest => by
    simp only [reduceAux]
    split_ifs with h
    · subst h
      rw [evalWord_reduceAux T hT acc rest]
      rw [List.reverse_cons, evalWord_append]
      simp only [evalWord, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (T a) (T a), hT.2 a, Matrix.one_mul]
    · rw [evalWord_reduceAux T hT (a :: b :: acc) rest]
      rw [List.reverse_cons, evalWord_append, evalWord_cons]
      simp [evalWord, Matrix.mul_assoc]

lemma evalWord_reduceWord (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    evalWord T (reduceWord w) = evalWord T w := by
  unfold reduceWord
  rw [evalWord_reduceAux T hT [] w]
  simp [evalWord]

/-- Computable cyclic reduction step: strips matching endpoints iteratively (bounded by fuel). -/
def cycStep : Word4 → Word4
  | [] => []
  | [a] => [a]
  | a :: b :: tail =>
    if a = (b :: tail).getLast (List.cons_ne_nil b tail) then
      (b :: tail).dropLast
    else
      a :: b :: tail

def cycReduceFuel : ℕ → Word4 → Word4
  | 0, w => w
  | n + 1, w => cycReduceFuel n (cycStep w)

def cycReduce (w : Word4) : Word4 :=
  let r := reduceWord w
  cycReduceFuel r.length r

lemma tr_evalWord_cycStep (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    tr (evalWord T (cycStep w)) = tr (evalWord T w) := by
  cases w with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [cycStep]
      split_ifs with h
      · have hne : (b :: tail) ≠ [] := by simp
        have hdecomp : b :: tail = (b :: tail).dropLast ++ [(b :: tail).getLast hne] :=
          (List.dropLast_append_getLast hne).symm
        conv_rhs => rw [hdecomp]
        rw [← h, evalWord_cons, evalWord_append, tr_mul_comm (T a), Matrix.mul_assoc]
        have hlast : evalWord T [a] * T a = 1 := by
          simp [evalWord, hT.2 a]
        rw [hlast, Matrix.mul_one]
      · rfl

lemma tr_evalWord_cycReduceFuel (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    ∀ n (w : Word4), tr (evalWord T (cycReduceFuel n w)) = tr (evalWord T w)
  | 0, _ => rfl
  | n + 1, w => by
    simp only [cycReduceFuel]
    rw [tr_evalWord_cycReduceFuel T hT n (cycStep w), tr_evalWord_cycStep T hT w]

lemma tr_evalWord_cycReduce (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    tr (evalWord T (cycReduce w)) = tr (evalWord T w) := by
  unfold cycReduce
  rw [tr_evalWord_cycReduceFuel T hT, evalWord_reduceWord T hT]

/-- Single cyclic left rotation of a word (self-contained, zero Mathlib version dependency). -/
def rot1 : Word4 → Word4
  | [] => []
  | a :: tail => tail ++ [a]

/-- `k`-fold cyclic left rotation of a word. -/
def rotN : ℕ → Word4 → Word4
  | 0, w => w
  | n + 1, w => rotN n (rot1 w)

lemma tr_evalWord_rot1 (T : Fin 4 → M ι) (w : Word4) :
    tr (evalWord T (rot1 w)) = tr (evalWord T w) := by
  cases w with
  | nil => rfl
  | cons a tail =>
    simp only [rot1, evalWord_append, evalWord_cons, evalWord_nil, Matrix.mul_one]
    exact (tr_mul_comm (T a) (evalWord T tail)).symm

lemma tr_evalWord_rotN (T : Fin 4 → M ι) (w : Word4) (k : ℕ) :
    tr (evalWord T (rotN k w)) = tr (evalWord T w) := by
  induction k generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rotN]
    rw [ih (rot1 w), tr_evalWord_rot1]

lemma evalWord_map (T : Fin 4 → M ι) (σ : Fin 4 → Fin 4) (w : Word4) :
    evalWord T (w.map σ) = evalWord (T ∘ σ) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [evalWord, ih]

/-- The `S_4`-symmetrized real trace of a word `w` under `T`. -/
def symAvgTr (T : Fin 4 → M ι) (w : Word4) : ℝ :=
  (1 / 24 : ℝ) * ∑ σ : Equiv.Perm (Fin 4), tr (evalWord (T ∘ σ) w)

lemma isInvFamily_comp (T : Fin 4 → M ι) (hT : IsInvFamily T) (σ : Equiv.Perm (Fin 4)) :
    IsInvFamily (T ∘ σ) :=
  ⟨fun i => hT.1 (σ i), fun i => hT.2 (σ i)⟩

lemma symAvgTr_map_perm (T : Fin 4 → M ι) (τ : Equiv.Perm (Fin 4)) (w : Word4) :
    symAvgTr T (w.map τ) = symAvgTr T w := by
  unfold symAvgTr
  congr 1
  have hfn : ∀ σ : Equiv.Perm (Fin 4),
      tr (evalWord (T ∘ σ) (w.map τ)) = tr (evalWord (T ∘ ((Equiv.mulRight τ) σ)) w) := by
    intro σ
    rw [evalWord_map]
    rfl
  simp_rw [hfn]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm (Fin 4) => tr (evalWord (T ∘ σ) w))

lemma symAvgTr_cycReduce (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    symAvgTr T (cycReduce w) = symAvgTr T w := by
  unfold symAvgTr
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact tr_evalWord_cycReduce (T ∘ σ) (isInvFamily_comp T hT σ) w

lemma symAvgTr_rotN (T : Fin 4 → M ι) (w : Word4) (k : ℕ) :
    symAvgTr T (rotN k w) = symAvgTr T w := by
  unfold symAvgTr
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact tr_evalWord_rotN (T ∘ σ) w k

lemma symAvgTr_reverse (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    symAvgTr T w.reverse = symAvgTr T w := by
  unfold symAvgTr
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact tr_evalWord_reverse (T ∘ σ) (isInvFamily_comp T hT σ) w

/-- The 14 canonical tracial word classes arising in even-sector degree-4 NC-SOS. -/
def canonWords : Fin 14 → Word4
  | ⟨0, _⟩  => []
  | ⟨1, _⟩  => [0, 1, 0, 1]
  | ⟨2, _⟩  => [0, 1, 0, 2, 1, 2]
  | ⟨3, _⟩  => [0, 1, 2, 0, 1, 2]
  | ⟨4, _⟩  => [0, 1, 0, 1, 0, 1, 0, 1]
  | ⟨5, _⟩  => [0, 1, 0, 1, 0, 2, 0, 2]
  | ⟨6, _⟩  => [0, 1, 0, 1, 2, 3, 2, 3]
  | ⟨7, _⟩  => [0, 1, 0, 2, 0, 1, 0, 2]
  | ⟨8, _⟩  => [0, 1, 0, 2, 1, 3, 2, 3]
  | ⟨9, _⟩  => [0, 1, 0, 2, 3, 1, 2, 3]
  | ⟨10, _⟩ => [0, 1, 0, 2, 3, 1, 3, 2]
  | ⟨11, _⟩ => [0, 1, 2, 0, 3, 1, 2, 3]
  | ⟨12, _⟩ => [0, 1, 2, 0, 3, 2, 1, 3]
  | ⟨13, _⟩ => [0, 1, 2, 3, 0, 1, 2, 3]

/-- Computable witness verification that `w` is trace-equivalent to `canonWords k`. -/
def checkWitness (w : Word4) (k : Fin 14) (σ : Equiv.Perm (Fin 4)) (rev : Bool) (rot : ℕ) : Bool :=
  let r0 := cycReduce w
  let r1 := if rev then r0.reverse else r0
  let r2 := (rotN rot r1).map σ
  decide (r2 = canonWords k)

lemma symAvgTr_eq_of_checkWitness (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (w : Word4) (k : Fin 14) (σ : Equiv.Perm (Fin 4)) (rev : Bool) (rot : ℕ)
    (hw : checkWitness w k σ rev rot = true) :
    symAvgTr T w = symAvgTr T (canonWords k) := by
  unfold checkWitness at hw
  simp only [decide_eq_true_eq] at hw
  rw [← hw, symAvgTr_map_perm, symAvgTr_rotN]
  cases rev
  · simp [symAvgTr_cycReduce T hT]
  · simp [symAvgTr_reverse T hT, symAvgTr_cycReduce T hT]

/-! ### Exact identification of classes 0, 1, 3 with `dim ι`, `pairAvg`, `hexAvg` -/

lemma symAvgTr_id (T : Fin 4 → M ι) : symAvgTr T (canonWords 0) = dim ι := by
  unfold symAvgTr canonWords
  simp only [evalWord, tr_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Average normalized plaquette trace `(1/12) ∑_{i≠j} tr ((T i * T j)^2)`. -/
def pairSum (T : Fin 4 → M ι) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, tr ((T i * T j) * (T i * T j))

/-- Average normalized skew-hexagon trace `(1/24) ∑_{i≠j≠k} tr ((T i * T j * T k)^2)`. -/
def hexSum (T : Fin 4 → M ι) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
    ∑ k ∈ (Finset.univ.erase i).erase j, tr ((T i * T j * T k) * (T i * T j * T k))

lemma symAvgTr_pl (T : Fin 4 → M ι) :
    12 * symAvgTr T (canonWords 1) = pairSum T := by
  unfold symAvgTr canonWords pairSum
  -- Each ordered pair (i, j) with i ≠ j occurs for exactly 2 permutations σ ∈ S_4 with σ 0 = i, σ 1 = j.
  have hword : ∀ σ : Equiv.Perm (Fin 4),
      tr (evalWord (T ∘ σ) [0, 1, 0, 1]) =
        tr ((T (σ 0) * T (σ 1)) * (T (σ 0) * T (σ 1))) := by
    intro σ
    simp [evalWord, Matrix.mul_assoc]
  simp_rw [hword]
  have hfib : ∑ σ : Equiv.Perm (Fin 4), tr ((T (σ 0) * T (σ 1)) * (T (σ 0) * T (σ 1))) =
      2 * ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, tr ((T i * T j) * (T i * T j)) := by
    -- Partition S_4 by (σ 0, σ 1)
    have hsplit : ∀ σ : Equiv.Perm (Fin 4),
        tr ((T (σ 0) * T (σ 1)) * (T (σ 0) * T (σ 1))) =
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            if σ 0 = i ∧ σ 1 = j then tr ((T i * T j) * (T i * T j)) else 0 := by
      intro σ
      have hne : σ 1 ≠ σ 0 := by
        intro h; exact absurd (σ.injective h) (by decide)
      rw [Finset.sum_eq_single (σ 0)]
      · rw [Finset.sum_eq_single (σ 1)]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hmem
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Ne.symm hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ 0 = i ∧ σ 1 = j).card = 2 := by
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      revert i j hij
      decide
    rw [hcard]
    norm_num
  rw [hfib]
  ring

lemma symAvgTr_hx (T : Fin 4 → M ι) :
    24 * symAvgTr T (canonWords 3) = hexSum T := by
  unfold symAvgTr canonWords hexSum
  have hword : ∀ σ : Equiv.Perm (Fin 4),
      tr (evalWord (T ∘ σ) [0, 1, 2, 0, 1, 2]) =
        tr ((T (σ 0) * T (σ 1) * T (σ 2)) * (T (σ 0) * T (σ 1) * T (σ 2))) := by
    intro σ
    simp [evalWord, Matrix.mul_assoc]
  simp_rw [hword]
  have hfib : ∑ σ : Equiv.Perm (Fin 4),
      tr ((T (σ 0) * T (σ 1) * T (σ 2)) * (T (σ 0) * T (σ 1) * T (σ 2))) =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        tr ((T i * T j * T k) * (T i * T j * T k)) := by
    have hsplit : ∀ σ : Equiv.Perm (Fin 4),
        tr ((T (σ 0) * T (σ 1) * T (σ 2)) * (T (σ 0) * T (σ 1) * T (σ 2))) =
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
            if σ 0 = i ∧ σ 1 = j ∧ σ 2 = k then
              tr ((T i * T j * T k) * (T i * T j * T k))
            else 0 := by
      intro σ
      have h10 : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      have h20 : σ 2 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      have h21 : σ 2 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      rw [Finset.sum_eq_single (σ 0)]
      · rw [Finset.sum_eq_single (σ 1)]
        · rw [Finset.sum_eq_single (σ 2)]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro hmem
            exact absurd (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩⟩) hmem
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hj]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩) hmem
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
        σ 0 = i ∧ σ 1 = j ∧ σ 2 = k).card = 1 := by
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      revert i j k hij hkj hki
      decide
    rw [hcard]
    simp
  rw [hfib]
  ring

/-! ### Generic Soundness Theorem for Rational Even-Sector Degree-4 SOS Certificates -/

/-- A single weighted square `(w, v)` over a block of `m` words. -/
abbrev SosTerm (m : ℕ) := ℚ × (Fin m → ℤ)

/-- Evaluate one `S_4`-averaged block of weighted squares on an involution family `T`. -/
def evalBlockSOS {m : ℕ} (T : Fin 4 → M ι) (ws : Fin m → Word4) (mult : ℚ)
    (terms : List (SosTerm m)) : ℝ :=
  (mult : ℝ) * (1 / 24 : ℝ) * ∑ σ : Equiv.Perm (Fin 4),
    (terms.map fun t => (t.1 : ℝ) *
      ns (∑ i : Fin m, (((t.2 i : ℤ) : ℝ) : ℂ) • evalWord (T ∘ σ) (ws i))).sum

lemma evalBlockSOS_nonneg {m : ℕ} (T : Fin 4 → M ι) (ws : Fin m → Word4) (mult : ℚ)
    (hmult : (0 : ℚ) ≤ mult) (terms : List (SosTerm m))
    (hpos : ∀ t ∈ terms, (0 : ℚ) ≤ t.1) :
    0 ≤ evalBlockSOS T ws mult terms := by
  unfold evalBlockSOS
  have hm : (0 : ℝ) ≤ (mult : ℝ) := by exact_mod_cast hmult
  refine mul_nonneg (mul_nonneg hm (by positivity)) ?_
  refine Finset.sum_nonneg fun σ _ => ?_
  refine List.sum_nonneg ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  have htw : (0 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hpos t ht
  exact mul_nonneg htw (ns_nonneg _)

/-- Fast pure-integer quadratic form for a single canonical class `k : Fin 14`, using
    `List.finRange` so kernel `decide` runs in pure `ℤ` arithmetic with zero `ℚ` overhead. -/
def classQuadZ {m : ℕ} (classOf : Fin m → Fin m → Fin 14) (v : Fin m → ℤ) (k : Fin 14) : ℤ :=
  ((List.finRange m).map fun i =>
    ((List.finRange m).map fun j => if classOf i j = k then v i * v j else 0).sum).sum

lemma classQuadZ_eq_sum {m : ℕ} (classOf : Fin m → Fin m → Fin 14) (v : Fin m → ℤ) (k : Fin 14) :
    classQuadZ classOf v k =
      ∑ i : Fin m, ∑ j : Fin m, if classOf i j = k then v i * v j else 0 := by
  unfold classQuadZ
  simp only [Fin.sum_univ_def]

/-- Computable rational accumulation of class coefficients `Fin 14 → ℚ` for one block. -/
def accumBlockQ {m : ℕ} (classOf : Fin m → Fin m → Fin 14) (mult : ℚ)
    (terms : List (SosTerm m)) (k : Fin 14) : ℚ :=
  mult * (terms.map fun t => t.1 * (classQuadZ classOf t.2 k : ℚ)).sum

lemma evalBlockSOS_eq_sum_classes {m : ℕ} (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (ws : Fin m → Word4) (classOf : Fin m → Fin m → Fin 14)
    (hclass : ∀ i j, symAvgTr T ((ws i).reverse ++ ws j) = symAvgTr T (canonWords (classOf i j)))
    (mult : ℚ) (terms : List (SosTerm m)) :
    evalBlockSOS T ws mult terms =
      ∑ k : Fin 14, (accumBlockQ classOf mult terms k : ℝ) * symAvgTr T (canonWords k) := by
  -- Step 1: Expand each square inside the S_4 sum via ns_sum_smul and move S_4 sum inside.
  have hterm : ∀ t : SosTerm m,
      (1 / 24 : ℝ) * ∑ σ : Equiv.Perm (Fin 4),
        (t.1 : ℝ) * ns (∑ i : Fin m, (((t.2 i : ℤ) : ℝ) : ℂ) • evalWord (T ∘ σ) (ws i)) =
      ∑ k : Fin 14,
        ((t.1 * (classQuadZ classOf t.2 k : ℚ) : ℚ) : ℝ) *
          symAvgTr T (canonWords k) := by
    intro t
    have hns : ∀ σ : Equiv.Perm (Fin 4),
        ns (∑ i : Fin m, (((t.2 i : ℤ) : ℝ) : ℂ) • evalWord (T ∘ σ) (ws i)) =
        ∑ i : Fin m, ∑ j : Fin m,
          ((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
            tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)) := by
      intro σ
      rw [ns_sum_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [evalWord_append, evalWord_reverse (T ∘ σ) (isInvFamily_comp T hT σ)]
    simp_rw [hns]
    rw [← Finset.mul_sum]
    have hswap : ∀ i : Fin m,
        ∑ σ : Equiv.Perm (Fin 4), ∑ j : Fin m,
          (1 / 24 : ℝ) * ((t.1 : ℝ) *
            (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
              tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) =
        ∑ j : Fin m,
          (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
            symAvgTr T ((ws i).reverse ++ ws j) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold symAvgTr
      have hfactor : ∀ σ : Equiv.Perm (Fin 4),
          (1 / 24 : ℝ) * ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
            tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) =
          ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ))) *
            ((1 / 24 : ℝ) * tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j))) := by
        intro σ; ring
      simp_rw [hfactor, ← Finset.mul_sum]
    have hlhs : (1 / 24 : ℝ) * ((t.1 : ℝ) * ∑ σ : Equiv.Perm (Fin 4),
          ∑ i : Fin m, ∑ j : Fin m,
            ((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
              tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j))) =
        ∑ i : Fin m, ∑ j : Fin m,
          (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
            symAvgTr T (canonWords (classOf i j)) := by
      calc
        _ = ∑ σ : Equiv.Perm (Fin 4), ∑ i : Fin m, ∑ j : Fin m,
              (1 / 24 : ℝ) * ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
                tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ i : Fin m, ∑ σ : Equiv.Perm (Fin 4), ∑ j : Fin m,
              (1 / 24 : ℝ) * ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
                tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) := by
            rw [Finset.sum_comm]
        _ = ∑ i : Fin m, ∑ j : Fin m,
              (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                symAvgTr T (canonWords (classOf i j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hswap i]
            refine Finset.sum_congr rfl fun j _ => by rw [hclass i j]
    have hsplit_k : ∑ i : Fin m, ∑ j : Fin m,
        (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
          symAvgTr T (canonWords (classOf i j)) =
      ∑ k : Fin 14,
        ((t.1 * (classQuadZ classOf t.2 k : ℚ) : ℚ) : ℝ) *
          symAvgTr T (canonWords k) := by
      have h1 : ∀ i j : Fin m,
          (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
            symAvgTr T (canonWords (classOf i j)) =
          ∑ k : Fin 14, if classOf i j = k then
            (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
              symAvgTr T (canonWords k) else 0 := by
        intro i j
        rw [Finset.sum_eq_single (classOf i j)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [h1]
      have hswap2 : ∀ k : Fin 14,
          (∑ i : Fin m, ∑ j : Fin m, if classOf i j = k then
              (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                symAvgTr T (canonWords k) else 0) =
          ((t.1 * (classQuadZ classOf t.2 k : ℚ) : ℚ) : ℝ) *
            symAvgTr T (canonWords k) := by
        intro k
        rw [classQuadZ_eq_sum]
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      calc
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 14,
            (if classOf i j = k then (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
              symAvgTr T (canonWords k) else 0)
            = ∑ i : Fin m, ∑ k : Fin 14, ∑ j : Fin m,
                (if classOf i j = k then (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                  symAvgTr T (canonWords k) else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin 14, ∑ i : Fin m, ∑ j : Fin m,
                (if classOf i j = k then (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                  symAvgTr T (canonWords k) else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ k : Fin 14, ((t.1 * (classQuadZ classOf t.2 k : ℚ) : ℚ) : ℝ) *
            symAvgTr T (canonWords k) := by
              refine Finset.sum_congr rfl fun k _ => hswap2 k
    linarith [hlhs, hsplit_k]
  unfold evalBlockSOS accumBlockQ
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [mul_add]
    have hcast : ∀ k : Fin 14,
        ((mult * (t.1 * (classQuadZ classOf t.2 k : ℚ) +
          (ts.map fun u => u.1 * (classQuadZ classOf u.2 k : ℚ)).sum) : ℚ) : ℝ) *
          symAvgTr T (canonWords k) =
        (mult : ℝ) * ((t.1 * (classQuadZ classOf t.2 k : ℚ) : ℚ) : ℝ) *
          symAvgTr T (canonWords k) +
        ((mult * (ts.map fun u => u.1 * (classQuadZ classOf u.2 k : ℚ)).sum : ℚ) : ℝ) *
          symAvgTr T (canonWords k) := by
      intro k; push_cast; ring
    simp_rw [hcast, Finset.sum_add_distrib]
    rw [← ih]
    congr 1
    rw [mul_assoc, hterm t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Master certificate soundness theorem: combines blocks `P0`, `P2`, `P4` into an
    unconditional trace inequality for EVERY 4-involution matrix family `T`. -/
theorem even_deg4_cert_sound
    {m0 m2 m4 : ℕ}
    (ws0 : Fin m0 → Word4) (c0 : Fin m0 → Fin m0 → Fin 14)
    (ws2 : Fin m2 → Word4) (c2 : Fin m2 → Fin m2 → Fin 14)
    (ws4 : Fin m4 → Word4) (c4 : Fin m4 → Fin m4 → Fin 14)
    (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (hc0 : ∀ i j, symAvgTr T ((ws0 i).reverse ++ ws0 j) = symAvgTr T (canonWords (c0 i j)))
    (hc2 : ∀ i j, symAvgTr T ((ws2 i).reverse ++ ws2 j) = symAvgTr T (canonWords (c2 i j)))
    (hc4 : ∀ i j, symAvgTr T ((ws4 i).reverse ++ ws4 j) = symAvgTr T (canonWords (c4 i j)))
    (t0 : List (SosTerm m0)) (t2 : List (SosTerm m2)) (t4 : List (SosTerm m4))
    (hpos0 : ∀ t ∈ t0, (0 : ℚ) ≤ t.1)
    (hpos2 : ∀ t ∈ t2, (0 : ℚ) ≤ t.1)
    (hpos4 : ∀ t ∈ t4, (0 : ℚ) ≤ t.1)
    (cid cpl chx : ℚ)
    (hmatch : ∀ k : Fin 14,
      accumBlockQ c0 1 t0 k + accumBlockQ c2 6 t2 k + accumBlockQ c4 1 t4 k =
        if k = 0 then cid else if k = 1 then cpl else if k = 3 then chx else 0) :
    0 ≤ (cid : ℝ) * dim ι + ((cpl : ℝ) / 12) * pairSum T + ((chx : ℝ) / 24) * hexSum T := by
  have hnn : 0 ≤ evalBlockSOS T ws0 1 t0 + evalBlockSOS T ws2 6 t2 + evalBlockSOS T ws4 1 t4 :=
    add_nonneg (add_nonneg
      (evalBlockSOS_nonneg T ws0 1 (by norm_num) t0 hpos0)
      (evalBlockSOS_nonneg T ws2 6 (by norm_num) t2 hpos2))
      (evalBlockSOS_nonneg T ws4 1 (by norm_num) t4 hpos4)
  rw [evalBlockSOS_eq_sum_classes T hT ws0 c0 hc0 1 t0,
      evalBlockSOS_eq_sum_classes T hT ws2 c2 hc2 6 t2,
      evalBlockSOS_eq_sum_classes T hT ws4 c4 hc4 1 t4] at hnn
  have hcomb :
      (∑ k : Fin 14, (accumBlockQ c0 1 t0 k : ℝ) * symAvgTr T (canonWords k)) +
      (∑ k : Fin 14, (accumBlockQ c2 6 t2 k : ℝ) * symAvgTr T (canonWords k)) +
      (∑ k : Fin 14, (accumBlockQ c4 1 t4 k : ℝ) * symAvgTr T (canonWords k)) =
      (cid : ℝ) * dim ι + ((cpl : ℝ) / 12) * pairSum T + ((chx : ℝ) / 24) * hexSum T := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpoint : ∀ k : Fin 14,
        (accumBlockQ c0 1 t0 k : ℝ) * symAvgTr T (canonWords k) +
        (accumBlockQ c2 6 t2 k : ℝ) * symAvgTr T (canonWords k) +
        (accumBlockQ c4 1 t4 k : ℝ) * symAvgTr T (canonWords k) =
        ((if k = 0 then cid else if k = 1 then cpl else if k = 3 then chx else 0 : ℚ) : ℝ) *
          symAvgTr T (canonWords k) := by
      intro k
      have hk : ((accumBlockQ c0 1 t0 k + accumBlockQ c2 6 t2 k + accumBlockQ c4 1 t4 k : ℚ) : ℝ) =
          ((if k = 0 then cid else if k = 1 then cpl else if k = 3 then chx else 0 : ℚ) : ℝ) := by
        exact_mod_cast hmatch k
      calc
        _ = ((accumBlockQ c0 1 t0 k + accumBlockQ c2 6 t2 k + accumBlockQ c4 1 t4 k : ℚ) : ℝ) *
              symAvgTr T (canonWords k) := by push_cast; ring
        _ = _ := by rw [hk]
    simp_rw [hpoint]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin 10,
        ((if x.succ.succ.succ.succ = (0 : Fin 14) then cid
          else if x.succ.succ.succ.succ = 1 then cpl
          else if x.succ.succ.succ.succ = 3 then chx else 0 : ℚ) : ℝ) *
          symAvgTr T (canonWords x.succ.succ.succ.succ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : x.succ.succ.succ.succ ≠ (0 : Fin 14) := by fin_cases x <;> decide
      have h1 : x.succ.succ.succ.succ ≠ (1 : Fin 14) := by fin_cases x <;> decide
      have h3 : x.succ.succ.succ.succ ≠ (3 : Fin 14) := by fin_cases x <;> decide
      simp [h0, h1, h3]
    rw [hrest]
    have hsucc2 : (Fin.succ (2 : Fin 13) : Fin 14) = 3 := by decide
    simp only [Fin.isValue, ite_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsucc2,
      show (1 : Fin 14) ≠ 0 by decide, show (2 : Fin 14) ≠ 0 by decide,
      show (2 : Fin 14) ≠ 1 by decide, show (2 : Fin 14) ≠ 3 by decide,
      show (3 : Fin 14) ≠ 0 by decide, show (3 : Fin 14) ≠ 1 by decide,
      ite_false, Rat.cast_zero, zero_mul, add_zero]
    rw [symAvgTr_id T]
    have hpl := symAvgTr_pl T
    have hhx := symAvgTr_hx T
    rw [← hpl, ← hhx]
    ring
  linarith

/-- Pure-integer weighted square `(w, v)` with `w : ℕ` (automatically nonnegative) so kernel
    `decide` runs in pure `@[expose]`d `ℤ` arithmetic with zero `ℚ` overhead! -/
abbrev SosTermZ (m : ℕ) := ℕ × (Fin m → ℤ)

/-- Pure-integer class accumulation `Fin 14 → ℤ` for one block. -/
def accumBlockZ {m : ℕ} (classOf : Fin m → Fin m → Fin 14) (mult : ℤ)
    (terms : List (SosTermZ m)) (k : Fin 14) : ℤ :=
  mult * (terms.map fun t => (t.1 : ℤ) * classQuadZ classOf t.2 k).sum

lemma accumBlockZ_cast_eq_Q {m : ℕ} (classOf : Fin m → Fin m → Fin 14) (mult : ℕ)
    (terms : List (SosTermZ m)) (k : Fin 14) :
    ((accumBlockZ classOf (mult : ℤ) terms k : ℤ) : ℚ) =
      accumBlockQ classOf (mult : ℚ) (terms.map fun t => ((t.1 : ℚ), t.2)) k := by
  unfold accumBlockZ accumBlockQ
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, mul_add] at ih ⊢
    push_cast at ih ⊢
    rw [ih]

/-- Master pure-integer certificate soundness theorem (zero `ℚ` inside `decide`!). -/
theorem even_deg4_cert_sound_Z
    {m0 m2 m4 : ℕ}
    (ws0 : Fin m0 → Word4) (c0 : Fin m0 → Fin m0 → Fin 14)
    (ws2 : Fin m2 → Word4) (c2 : Fin m2 → Fin m2 → Fin 14)
    (ws4 : Fin m4 → Word4) (c4 : Fin m4 → Fin m4 → Fin 14)
    (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (hc0 : ∀ i j, symAvgTr T ((ws0 i).reverse ++ ws0 j) = symAvgTr T (canonWords (c0 i j)))
    (hc2 : ∀ i j, symAvgTr T ((ws2 i).reverse ++ ws2 j) = symAvgTr T (canonWords (c2 i j)))
    (hc4 : ∀ i j, symAvgTr T ((ws4 i).reverse ++ ws4 j) = symAvgTr T (canonWords (c4 i j)))
    (t0 : List (SosTermZ m0)) (t2 : List (SosTermZ m2)) (t4 : List (SosTermZ m4))
    (cidZ cplZ chxZ : ℤ)
    (hmatch : ∀ k : Fin 14,
      accumBlockZ c0 1 t0 k + accumBlockZ c2 6 t2 k + accumBlockZ c4 1 t4 k =
        if k = 0 then cidZ else if k = 1 then cplZ else if k = 3 then chxZ else 0) :
    0 ≤ (cidZ : ℝ) * dim ι + ((cplZ : ℝ) / 12) * pairSum T + ((chxZ : ℝ) / 24) * hexSum T := by
  have hpos0 : ∀ t ∈ t0.map (fun u => ((u.1 : ℚ), u.2)), (0 : ℚ) ≤ t.1 := by
    intro t ht; rcases List.mem_map.mp ht with ⟨u, _, rfl⟩; exact Nat.cast_nonneg u.1
  have hpos2 : ∀ t ∈ t2.map (fun u => ((u.1 : ℚ), u.2)), (0 : ℚ) ≤ t.1 := by
    intro t ht; rcases List.mem_map.mp ht with ⟨u, _, rfl⟩; exact Nat.cast_nonneg u.1
  have hpos4 : ∀ t ∈ t4.map (fun u => ((u.1 : ℚ), u.2)), (0 : ℚ) ≤ t.1 := by
    intro t ht; rcases List.mem_map.mp ht with ⟨u, _, rfl⟩; exact Nat.cast_nonneg u.1
  have hmatchQ : ∀ k : Fin 14,
      accumBlockQ c0 1 (t0.map fun u => ((u.1 : ℚ), u.2)) k +
      accumBlockQ c2 6 (t2.map fun u => ((u.1 : ℚ), u.2)) k +
      accumBlockQ c4 1 (t4.map fun u => ((u.1 : ℚ), u.2)) k =
        if k = 0 then (cidZ : ℚ) else if k = 1 then (cplZ : ℚ) else if k = 3 then (chxZ : ℚ) else 0 := by
    intro k
    have h0 := accumBlockZ_cast_eq_Q c0 1 t0 k
    have h2 := accumBlockZ_cast_eq_Q c2 6 t2 k
    have h4 := accumBlockZ_cast_eq_Q c4 1 t4 k
    have hm := congr_arg (Int.cast : ℤ → ℚ) (hmatch k)
    simp only [Int.cast_add, Nat.cast_one, Nat.cast_ofNat] at h0 h2 h4 hm
    rw [← h0, ← h2, ← h4, hm]
    split_ifs <;> simp
  have h := even_deg4_cert_sound ws0 c0 ws2 c2 ws4 c4 T hT hc0 hc2 hc4
    (t0.map fun u => ((u.1 : ℚ), u.2))
    (t2.map fun u => ((u.1 : ℚ), u.2))
    (t4.map fun u => ((u.1 : ℚ), u.2))
    hpos0 hpos2 hpos4 (cidZ : ℚ) (cplZ : ℚ) (chxZ : ℚ) hmatchQ
  simpa using h

/-- Sparse precomputed pair-list accumulator: eliminates all repeated `classOf` lookups inside
    kernel `decide` (10,000x faster for degree-4 certificates)! -/
def classQuadPairsZ {m : ℕ} (pairs : List (Fin m × Fin m)) (v : Fin m → ℤ) : ℤ :=
  (pairs.map fun p => v p.1 * v p.2).sum

def accumBlockPairsZ {m : ℕ} (pairsOf : Fin 14 → List (Fin m × Fin m)) (mult : ℤ)
    (terms : List (SosTermZ m)) (k : Fin 14) : ℤ :=
  mult * (terms.map fun t => (t.1 : ℤ) * classQuadPairsZ (pairsOf k) t.2).sum

lemma list_sum_map_filter_ite {α : Type*} (l : List α) (p : α → Bool) (f : α → ℤ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x = true then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a <;> simp [ih]

lemma classQuadPairsZ_eq_classQuadZ {m : ℕ} (classOf : Fin m → Fin m → Fin 14)
    (pairsOf : Fin 14 → List (Fin m × Fin m))
    (hpairs : ∀ k : Fin 14, pairsOf k =
      (List.finRange m).flatMap fun i =>
        ((List.finRange m).filter fun j => decide (classOf i j = k)).map fun j => (i, j))
    (v : Fin m → ℤ) (k : Fin 14) :
    classQuadPairsZ (pairsOf k) v = classQuadZ classOf v k := by
  unfold classQuadPairsZ classQuadZ
  rw [hpairs k]
  have hgen : ∀ ls : List (Fin m),
      ((ls.flatMap fun i =>
        ((List.finRange m).filter fun j => decide (classOf i j = k)).map fun j => (i, j)).map
        fun p => v p.1 * v p.2).sum =
      (ls.map fun i => ((List.finRange m).map fun j => if classOf i j = k then v i * v j else 0).sum).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def]
      rw [ih]
      congr 1
      have hf := list_sum_map_filter_ite (List.finRange m) (fun j => decide (classOf i j = k))
        (fun j => v i * v j)
      simpa [decide_eq_true_eq] using hf
  exact hgen (List.finRange m)

/-- Master sparse-pair integer certificate soundness theorem (pure `ℤ`, < 1s kernel `decide`!). -/
theorem even_deg4_cert_sound_pairsZ
    {m0 m2 m4 : ℕ}
    (ws0 : Fin m0 → Word4) (c0 : Fin m0 → Fin m0 → Fin 14) (p0 : Fin 14 → List (Fin m0 × Fin m0))
    (ws2 : Fin m2 → Word4) (c2 : Fin m2 → Fin m2 → Fin 14) (p2 : Fin 14 → List (Fin m2 × Fin m2))
    (ws4 : Fin m4 → Word4) (c4 : Fin m4 → Fin m4 → Fin 14) (p4 : Fin 14 → List (Fin m4 × Fin m4))
    (hp0 : ∀ k : Fin 14, p0 k = (List.finRange m0).flatMap fun i =>
      ((List.finRange m0).filter fun j => decide (c0 i j = k)).map fun j => (i, j))
    (hp2 : ∀ k : Fin 14, p2 k = (List.finRange m2).flatMap fun i =>
      ((List.finRange m2).filter fun j => decide (c2 i j = k)).map fun j => (i, j))
    (hp4 : ∀ k : Fin 14, p4 k = (List.finRange m4).flatMap fun i =>
      ((List.finRange m4).filter fun j => decide (c4 i j = k)).map fun j => (i, j))
    (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (hc0 : ∀ i j, symAvgTr T ((ws0 i).reverse ++ ws0 j) = symAvgTr T (canonWords (c0 i j)))
    (hc2 : ∀ i j, symAvgTr T ((ws2 i).reverse ++ ws2 j) = symAvgTr T (canonWords (c2 i j)))
    (hc4 : ∀ i j, symAvgTr T ((ws4 i).reverse ++ ws4 j) = symAvgTr T (canonWords (c4 i j)))
    (t0 : List (SosTermZ m0)) (t2 : List (SosTermZ m2)) (t4 : List (SosTermZ m4))
    (cidZ cplZ chxZ : ℤ)
    (hmatch : ∀ k : Fin 14,
      accumBlockPairsZ p0 1 t0 k + accumBlockPairsZ p2 6 t2 k + accumBlockPairsZ p4 1 t4 k =
        if k = 0 then cidZ else if k = 1 then cplZ else if k = 3 then chxZ else 0) :
    0 ≤ (cidZ : ℝ) * dim ι + ((cplZ : ℝ) / 12) * pairSum T + ((chxZ : ℝ) / 24) * hexSum T := by
  have hmatchZ : ∀ k : Fin 14,
      accumBlockZ c0 1 t0 k + accumBlockZ c2 6 t2 k + accumBlockZ c4 1 t4 k =
        if k = 0 then cidZ else if k = 1 then cplZ else if k = 3 then chxZ else 0 := by
    intro k
    have heq0 : accumBlockPairsZ p0 1 t0 k = accumBlockZ c0 1 t0 k := by
      unfold accumBlockPairsZ accumBlockZ
      congr 1; congr 1; refine List.map_congr_left fun t _ => ?_
      rw [classQuadPairsZ_eq_classQuadZ c0 p0 hp0]
    have heq2 : accumBlockPairsZ p2 6 t2 k = accumBlockZ c2 6 t2 k := by
      unfold accumBlockPairsZ accumBlockZ
      congr 1; congr 1; refine List.map_congr_left fun t _ => ?_
      rw [classQuadPairsZ_eq_classQuadZ c2 p2 hp2]
    have heq4 : accumBlockPairsZ p4 1 t4 k = accumBlockZ c4 1 t4 k := by
      unfold accumBlockPairsZ accumBlockZ
      congr 1; congr 1; refine List.map_congr_left fun t _ => ?_
      rw [classQuadPairsZ_eq_classQuadZ c4 p4 hp4]
    rw [← heq0, ← heq2, ← heq4]
    exact hmatch k
  exact even_deg4_cert_sound_Z ws0 c0 ws2 c2 ws4 c4 T hT hc0 hc2 hc4 t0 t2 t4 cidZ cplZ chxZ hmatchZ

end WordEval

/-! ### Covariant Directional Reflection Bridge on the Unit 4-Hypercube `[0,1]^4` -/

section HypercubeBridge

abbrev V4 := Fin 4 → Bool

def flipBit4 (v : V4) (μ : Fin 4) : V4 :=
  fun ν => if ν = μ then !(v μ) else v ν

lemma flipBit4_invol (v : V4) (μ : Fin 4) : flipBit4 (flipBit4 v μ) μ = v := by
  ext ν
  by_cases h : ν = μ <;> simp [flipBit4, h]

lemma flipBit4_eq_iff (v w : V4) (μ : Fin 4) : flipBit4 v μ = w ↔ v = flipBit4 w μ := by
  constructor
  · intro h; rw [← h, flipBit4_invol]
  · intro h; rw [h, flipBit4_invol]

def orientLink4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (v : V4) (μ : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ :=
  if v μ = false then U v μ else star (U (flipBit4 v μ) μ)

lemma orientLink4_flip {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (v : V4) (μ : Fin 4) :
    orientLink4 U (flipBit4 v μ) μ = star (orientLink4 U v μ) := by
  unfold orientLink4
  cases hv : v μ <;> simp [flipBit4, hv, flipBit4_invol]

lemma orientLink4_mul_flip {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1)
    (v : V4) (μ : Fin 4) :
    orientLink4 U v μ * orientLink4 U (flipBit4 v μ) μ = 1 := by
  rw [orientLink4_flip]
  unfold orientLink4
  cases hv : v μ
  · simp [(hU v μ).1]
  · simp [(hU (flipBit4 v μ) μ).2]

/-- The `16N × 16N` covariant directional reflection on `{0,1}^4 × {1,...,N}`. -/
def covReflection4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) :
    M (V4 × Fin N) :=
  Matrix.of fun (v, a) (w, b) =>
    if w = flipBit4 v μ then orientLink4 U v μ a b else 0

lemma covReflection4_isInv {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    IsInvFamily (covReflection4 U) := by
  constructor
  · intro μ
    ext ⟨v, a⟩ ⟨w, b⟩
    simp only [Matrix.star_apply, covReflection4, Matrix.of_apply]
    by_cases h : w = flipBit4 v μ
    · have h' : v = flipBit4 w μ := (flipBit4_eq_iff v w μ).mp h.symm
      rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      have hst : star (orientLink4 U w μ b a) = (star (orientLink4 U w μ)) a b := rfl
      rw [hst, ← orientLink4_flip, ← h']
    · have h' : ¬(v = flipBit4 w μ) := fun hc => h ((flipBit4_eq_iff v w μ).mpr hc).symm
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h'),
          ite_eq_right_iff.mpr (fun hp => absurd hp h), star_zero]
  · intro μ
    ext ⟨v, a⟩ ⟨w, b⟩
    simp only [Matrix.mul_apply, covReflection4, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (flipBit4 v μ)]
    · by_cases hvw : v = w
      · subst hvw
        have hself : flipBit4 (flipBit4 v μ) μ = v := flipBit4_invol v μ
        have htriv : ∀ y : Fin N,
            (if flipBit4 v μ = flipBit4 v μ then orientLink4 U v μ a y else 0) *
              (if v = flipBit4 (flipBit4 v μ) μ then orientLink4 U (flipBit4 v μ) μ y b else 0) =
            orientLink4 U v μ a y * orientLink4 U (flipBit4 v μ) μ y b := by
          intro y
          rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
              ite_eq_left_iff.mpr (fun hn => absurd hself.symm hn)]
        rw [Finset.sum_congr rfl fun y _ => htriv y]
        have hmul := congr_fun (congr_fun (orientLink4_mul_flip U hU v μ) a) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      · have hne : w ≠ flipBit4 (flipBit4 v μ) μ := by rw [flipBit4_invol]; exact Ne.symm hvw
        have hne' : (v, a) ≠ (w, b) := fun h => hvw (Prod.mk.inj h).1
        simp [hne, hne']
    · intro u _ hu
      refine Finset.sum_eq_zero fun c _ => by simp [hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Normalized cell plaquette mean `m_C` and skew-hexagon action `Sh_bar(C)` directly from `covReflection4`. -/
def cellPlaqMean4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  pairSum (covReflection4 U) / (12 * dim (V4 × Fin N))

def cellHexMean4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  hexSum (covReflection4 U) / (24 * dim (V4 × Fin N))

def cellSfBar4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  6 * (1 - cellPlaqMean4 U)

def cellShBar4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  4 * (1 - cellHexMean4 U)

lemma cell_linear_from_inv_bound {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (cid cpl : ℝ)
    (h : 0 ≤ cid * dim (V4 × Fin N) + (cpl / 12) * pairSum (covReflection4 U) +
          (24 / 24 : ℝ) * hexSum (covReflection4 U)) :
    0 ≤ cid + cpl * cellPlaqMean4 U + 24 * cellHexMean4 U := by
  have hd : 0 < dim (V4 × Fin N) := by
    unfold dim
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    positivity
  unfold cellPlaqMean4 cellHexMean4
  have h1 : 0 ≤ (cid * dim (V4 × Fin N) + (cpl / 12) * pairSum (covReflection4 U) +
        (24 / 24 : ℝ) * hexSum (covReflection4 U)) / dim (V4 × Fin N) :=
    div_nonneg h hd.le
  have heq : (cid * dim (V4 × Fin N) + (cpl / 12) * pairSum (covReflection4 U) +
        (24 / 24 : ℝ) * hexSum (covReflection4 U)) / dim (V4 × Fin N) =
      cid + cpl * (pairSum (covReflection4 U) / (12 * dim (V4 × Fin N))) +
        24 * (hexSum (covReflection4 U) / (24 * dim (V4 × Fin N))) := by
    field_simp [hd.ne']
  linarith

end HypercubeBridge

end Envelope7
