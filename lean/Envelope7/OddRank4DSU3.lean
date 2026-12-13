module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Module 3: Self-Contained Odd-Rank `SU(2k+1)` 4D Improvements & New 4D QCD `SU(3)` Record Floor

1. `su3_trace_lower_bound`: Self-contained SOS proof that for any `θ₁, θ₂ : ℝ`,
   `cos θ₁ + cos θ₂ + cos (θ₁ + θ₂) ≥ -3/2` (hence `Sh_bar ≤ 6` for every `SU(3)` lattice field).
2. `deg4_27_16_strictly_beats_paper6_all_odd_rank`: Proves the exact algebraic factorization
   `6561 * (3 * m_lin^2 + 2 * m_lin - (3 - 2*c)) = -6 * (1 - c) * (512*c - 53)`
   for `m_lin = (59 - 32*c) / 81`, establishing strict improvement over Paper #6's parabolic
   odd-rank floor on the entire interval `c ∈ (53/512, 1)` (covering every odd `N = 2k+1 ≥ 3`,
   where `c_N = cos(π/N) ≥ 1/2 > 53/512`).
3. `odd_rank_4d_deg4_floor`: Unconditional 4D odd-rank floor from the `α = 27/16` degree-4
   certificate (`Sh_bar ≤ 91/8 - (81/8)*m`) and `Sh_bar ≤ 4*(1 + c)`:
   `4 * (4 * (1 - m^3) - Sh_bar) + Pstar ≥ -16*c - 16 * ((59 - 32*c)/81)^3`.
4. `su3_4d_new_record_floor` & `su3_4d_separation_626`: From `CERT_C1` (`Sh_bar ≤ 242/21 - (21/2)*m`)
   and `Sh_bar ≤ 6`, proves unconditionally for all `m ∈ [-1, 1]` and `Pstar ≥ 0`:
   `4 * (4 * (1 - m^3) - Sh_bar) + Pstar ≥ -885923656 / 85766121 > -1033 / 100`,
   widening the 4D `SU(3)` separation against the universal `SU(4)/SU(2)` floor `-448/27`
   to `537158648 / 85766121 > +6263 / 1000`.
-/

@[expose] public noncomputable section

namespace Envelope7

/-- Self-contained SOS proof of the exact `SU(3)` trace lower bound:
    `2 * (cos θ₁ + cos θ₂ + cos (θ₁ + θ₂)) + 3 = (1 + cos θ₁ + cos θ₂)^2 + (sin θ₁ - sin θ₂)^2 ≥ 0`. -/
theorem su3_trace_lower_bound (θ₁ θ₂ : ℝ) :
    -(3 : ℝ) / 2 ≤ Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂) := by
  have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  have hadd : Real.cos (θ₁ + θ₂) = Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ :=
    Real.cos_add θ₁ θ₂
  have hsos :
      2 * (Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)) + 3 =
        (1 + Real.cos θ₁ + Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 := by
    rw [hadd]
    nlinarith [h1, h2]
  have hnn : 0 ≤ (1 + Real.cos θ₁ + Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 := by
    positivity
  linarith

/-- Exact algebraic factorization showing that the degree-4 `α = 27/16` linear crossing
    `m_lin(c) = (59 - 32*c) / 81` strictly beats Paper #6's degree-3 parabolic crossing
    for EVERY `c ∈ (53/512, 1)` (in particular for EVERY odd rank `N = 2k+1 ≥ 3`,
    where `c_N = cos(π/N) ≥ 1/2 > 53/512`). -/
theorem deg4_27_16_strictly_beats_paper6_all_odd_rank (c : ℝ)
    (hc_lo : (53 : ℝ) / 512 < c) (hc_hi : c < 1) :
    let m_lin : ℝ := (59 - 32 * c) / 81
    3 * m_lin ^ 2 + 2 * m_lin - (3 - 2 * c) < 0 := by
  intro m_lin
  have hfac : 6561 * (3 * m_lin ^ 2 + 2 * m_lin - (3 - 2 * c)) =
      -6 * (1 - c) * (512 * c - 53) := by
    dsimp only [m_lin]
    ring
  have h1 : 0 < 1 - c := by linarith
  have h2 : 0 < 512 * c - 53 := by linarith
  have hprod : 0 < 6 * (1 - c) * (512 * c - 53) := by positivity
  linarith

/-- Unconditional 4D odd-rank floor from the `α = 27/16` degree-4 certificate
    (`Sh_bar ≤ 91/8 - (81/8)*m`) and odd-rank cap `Sh_bar ≤ 4*(1 + c)` for any `c ∈ [1/2, 1]`. -/
theorem odd_rank_4d_deg4_floor (c m Sh Pstar : ℝ)
    (hc_lo : (1 : ℝ) / 2 ≤ c) (hc_hi : c ≤ 1)
    (hm_lo : -1 ≤ m) (hm_hi : m ≤ 1)
    (hcap : Sh ≤ 4 * (1 + c))
    (hdeg4 : Sh ≤ 91 / 8 - (81 / 8) * m)
    (hP : 0 ≤ Pstar) :
    -16 * c - 16 * ((59 - 32 * c) / 81) ^ 3 ≤ 4 * (4 * (1 - m ^ 3) - Sh) + Pstar := by
  set m0 : ℝ := (59 - 32 * c) / 81
  have hm0_lo : (1 : ℝ) / 3 ≤ m0 := by dsimp [m0]; linarith
  have hm0_hi : m0 ≤ 43 / 81 := by dsimp [m0]; linarith
  by_cases hm : m ≤ m0
  · have hcube : m ^ 3 ≤ m0 ^ 3 := by
      have hdiff : m0 ^ 3 - m ^ 3 = (m0 - m) * (m0 ^ 2 + m0 * m + m ^ 2) := by ring
      have hq : 0 ≤ m0 ^ 2 + m0 * m + m ^ 2 := by
        nlinarith [sq_nonneg (m0 + m / 2), sq_nonneg m]
      nlinarith
    linarith
  · push Not at hm
    have hdiff :
        (4 * (1 - m ^ 3) - (91 / 8 - (81 / 8) * m)) - (-4 * c - 4 * m0 ^ 3) =
          (m - m0) * (81 / 8 - 4 * (m ^ 2 + m * m0 + m0 ^ 2)) := by
      dsimp only [m0]
      ring
    have hbr : 0 ≤ 81 / 8 - 4 * (m ^ 2 + m * m0 + m0 ^ 2) := by
      have h1 : m ^ 2 ≤ 1 := by nlinarith
      have h2 : m * m0 ≤ 43 / 81 := by nlinarith
      have h3 : m0 ^ 2 ≤ (43 / 81 : ℝ) ^ 2 := by nlinarith
      linarith
    have hprod : 0 ≤ (m - m0) * (81 / 8 - 4 * (m ^ 2 + m * m0 + m0 ^ 2)) :=
      mul_nonneg (by linarith) hbr
    linarith

/-- Theorem 1(c): New self-contained 4D QCD `SU(3)` floor from `CERT_C1`
    (`Sh_bar ≤ 242/21 - (21/2)*m`) and `Sh_bar ≤ 6`, establishing
    `Δ_4 / |Λ| ≥ -885923656 / 85766121 > -10.33`. -/
theorem su3_4d_new_record_floor (m Sh Pstar : ℝ)
    (hm_lo : -1 ≤ m) (hm_hi : m ≤ 1)
    (hcap : Sh ≤ 6)
    (hcert : Sh ≤ 242 / 21 - (21 / 2) * m)
    (hP : 0 ≤ Pstar) :
    -(885923656 : ℝ) / 85766121 ≤ 4 * (4 * (1 - m ^ 3) - Sh) + Pstar := by
  set m0 : ℝ := 232 / 441
  have hval : -(885923656 : ℝ) / 85766121 = 4 * (-2 - 4 * m0 ^ 3) := by
    dsimp only [m0]; norm_num
  rw [hval]
  by_cases hm : m ≤ m0
  · have hcube : m ^ 3 ≤ m0 ^ 3 := by
      have hdiff : m0 ^ 3 - m ^ 3 = (m0 - m) * (m0 ^ 2 + m0 * m + m ^ 2) := by ring
      have hq : 0 ≤ m0 ^ 2 + m0 * m + m ^ 2 := by
        nlinarith [sq_nonneg (m0 + m / 2), sq_nonneg m]
      nlinarith
    linarith
  · push Not at hm
    have hdiff :
        (4 * (1 - m ^ 3) - (242 / 21 - (21 / 2) * m)) - (-2 - 4 * m0 ^ 3) =
          (m - m0) * (21 / 2 - 4 * (m ^ 2 + m * m0 + m0 ^ 2)) := by
      dsimp only [m0]
      ring
    have hbr : 0 ≤ 21 / 2 - 4 * (m ^ 2 + m * m0 + m0 ^ 2) := by
      have h1 : m ^ 2 ≤ 1 := by nlinarith
      have h2 : m * m0 ≤ 232 / 441 := by dsimp [m0]; nlinarith
      have h3 : m0 ^ 2 = (232 / 441 : ℝ) ^ 2 := rfl
      linarith
    have hprod : 0 ≤ (m - m0) * (21 / 2 - 4 * (m ^ 2 + m * m0 + m0 ^ 2)) :=
      mul_nonneg (by linarith) hbr
    have hge : -2 - 4 * m0 ^ 3 ≤ 4 * (1 - m ^ 3) - (242 / 21 - (21 / 2) * m) := by
      linarith only [hdiff, hprod]
    have hge2 : -2 - 4 * m0 ^ 3 ≤ 4 * (1 - m ^ 3) - Sh :=
      le_trans hge (sub_le_sub_left hcert (4 * (1 - m ^ 3)))
    linarith only [hge2, hP]

/-- Sharp rational bounds and widened `+6.263` 4D `SU(3)` vs `SU(4)/SU(2)` separation. -/
theorem su3_4d_rational_floor_and_separation :
    (-(1033 : ℝ) / 100 < -(885923656 : ℝ) / 85766121) ∧
    (-(885923656 : ℝ) / 85766121 - (-(448 : ℝ) / 27) = 537158648 / 85766121) ∧
    ((6263 : ℝ) / 1000 < 537158648 / 85766121) ∧
    (-(5523640 : ℝ) / 531441 = -16 * (1 / 2 : ℝ) - 16 * ((59 - 32 * (1 / 2 : ℝ)) / 81) ^ 3) := by
  norm_num

end Envelope7
