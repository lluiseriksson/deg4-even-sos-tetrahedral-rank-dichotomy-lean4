module
public import Envelope7.Word4Algebra
public import Envelope7.OddRank4DSU3
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Module 2 (Theorem 1): Exact Rational Even-Sector Degree-4 NC-SOS Certificates in `ℝ[ℤ₂^{*4}]`
# and Unconditional Matrix-Level 4D Hypercube Inequalities (Including New 4D QCD `SU(3)` Floor)

Auto-generated from `src/certs_exact.py` (single source of truth). Every trace-equivalence
witness and every rational certificate identity is verified purely inside the Lean 4.36.0 kernel
via `decide` (ZERO `native_decide`, ZERO floating-point arithmetic, axioms strictly within
`[propext, Classical.choice, Quot.sound]`):

1. `four_cell_deg4_turan_3_2`: `α = 3/2` (`42 - 54*m_C + 24*h_C ≥ 0`, 28 squares, Turán-tight).
2. `four_cell_deg4_turan_5_3`: `α = 5/3` (`44 - 60*m_C + 24*h_C ≥ 0`, 28 squares, Turán-tight,
   `8*(Sh_bar - (5/3)*Sf_bar) ≤ 32/3`).
3. `four_cell_deg4_turan_27_16`: `α = 27/16` (`177/4 - (243/4)*m_C + 24*h_C ≥ 0`, 28 squares,
   Turán-tight, `Sh_bar ≤ 91/8 - (81/8)*m_C`, `8*(Sh_bar - (27/16)*Sf_bar) ≤ 10`), proving strict
   improvement over Paper #6 for EVERY odd rank `SU(2k+1)` (`k ≥ 1`)!
4. `four_cell_deg4_su3_sharp` & `four_cell_su3_new_record_floor`: `CERT_C1` (`α = 7/4`,
   `c_id = 316/7`, 51 squares, `Sh_bar ≤ 242/21 - (21/2)*m_C`), proving unconditionally for every
   unitary 4-hypercube gauge field `U` with `Sh_bar ≤ 6` (in particular every 4D `SU(3)` field):
     `4 * (4 * (1 - m_C^3) - Sh_bar) + Pstar ≥ -885923656 / 85766121 > -10.33`!
-/

@[expose] public section

set_option maxRecDepth 200000

namespace Envelope7

/-! ### Explicit `S_4` Permutations and O(1) Vector Accessors -/

def mkPerm4 (f g : Fin 4 → Fin 4) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 4) :=
  ⟨f, g, h1, h2⟩

def S4Perm (pid : Fin 24) : Equiv.Perm (Fin 4) := match pid.val with
  | 0 => mkPerm4 (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (by decide) (by decide)
  | 1 => mkPerm4 (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2) (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2) (by decide) (by decide)
  | 2 => mkPerm4 (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide) (by decide)
  | 3 => mkPerm4 (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1) (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide) (by decide)
  | 4 => mkPerm4 (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1) (by decide) (by decide)
  | 5 => mkPerm4 (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1) (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1) (by decide) (by decide)
  | 6 => mkPerm4 (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (by decide) (by decide)
  | 7 => mkPerm4 (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) (by decide) (by decide)
  | 8 => mkPerm4 (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3) (by decide) (by decide)
  | 9 => mkPerm4 (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0) (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide) (by decide)
  | 10 => mkPerm4 (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1) (by decide) (by decide)
  | 11 => mkPerm4 (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0) (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1) (by decide) (by decide)
  | 12 => mkPerm4 (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3) (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide) (by decide)
  | 13 => mkPerm4 (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1) (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide) (by decide)
  | 14 => mkPerm4 (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (by decide) (by decide)
  | 15 => mkPerm4 (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 0) (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide) (by decide)
  | 16 => mkPerm4 (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide) (by decide)
  | 17 => mkPerm4 (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0) (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1) (by decide) (by decide)
  | 18 => mkPerm4 (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0) (by decide) (by decide)
  | 19 => mkPerm4 (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1) (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0) (by decide) (by decide)
  | 20 => mkPerm4 (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 0) (by decide) (by decide)
  | 21 => mkPerm4 (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0) (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0) (by decide) (by decide)
  | 22 => mkPerm4 (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1) (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0) (by decide) (by decide)
  | _ => mkPerm4 (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0) (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0) (by decide) (by decide)

def vec13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℤ) (i : Fin 13) : ℤ := match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7
  | 8 => a8
  | 9 => a9
  | 10 => a10
  | 11 => a11
  | _ => a12

def vec14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℤ) (i : Fin 14) : ℤ := match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7
  | 8 => a8
  | 9 => a9
  | 10 => a10
  | 11 => a11
  | 12 => a12
  | _ => a13

def vec24 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℤ) (i : Fin 24) : ℤ := match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7
  | 8 => a8
  | 9 => a9
  | 10 => a10
  | 11 => a11
  | 12 => a12
  | 13 => a13
  | 14 => a14
  | 15 => a15
  | 16 => a16
  | 17 => a17
  | 18 => a18
  | 19 => a19
  | 20 => a20
  | 21 => a21
  | 22 => a22
  | _ => a23

/-! ### Even-Sector Word Basis (`P0`: 13, `P2`: 14, `P4`: 24) & Trace-Equivalence Witnesses -/

def wordsP0 (i : Fin 13) : Word4 := match i.val with
  | 0 => []
  | 1 => [0, 1, 0, 1]
  | 2 => [0, 2, 0, 2]
  | 3 => [0, 3, 0, 3]
  | 4 => [1, 0, 1, 0]
  | 5 => [1, 2, 1, 2]
  | 6 => [1, 3, 1, 3]
  | 7 => [2, 0, 2, 0]
  | 8 => [2, 1, 2, 1]
  | 9 => [2, 3, 2, 3]
  | 10 => [3, 0, 3, 0]
  | 11 => [3, 1, 3, 1]
  | _ => [3, 2, 3, 2]

def classP0 (i j : Fin 13) : Fin 14 := match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 1
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 5 | 8 => 2 | 9 => 6 | 10 => 5 | 11 => 2 | _ => 6
  | 2 => match j.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 5 | 5 => 2 | 6 => 6 | 7 => 4 | 8 => 5 | 9 => 5 | 10 => 5 | 11 => 6 | _ => 2
  | 3 => match j.val with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 5 | 5 => 6 | 6 => 2 | 7 => 5 | 8 => 6 | 9 => 2 | 10 => 4 | 11 => 5 | _ => 5
  | 4 => match j.val with | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 5 | 4 => 0 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 5 | 9 => 6 | 10 => 2 | 11 => 5 | _ => 6
  | 5 => match j.val with | 0 => 1 | 1 => 5 | 2 => 2 | 3 => 6 | 4 => 2 | 5 => 0 | 6 => 2 | 7 => 5 | 8 => 4 | 9 => 5 | 10 => 6 | 11 => 5 | _ => 2
  | 6 => match j.val with | 0 => 1 | 1 => 5 | 2 => 6 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 0 | 7 => 6 | 8 => 5 | 9 => 2 | 10 => 5 | 11 => 4 | _ => 5
  | 7 => match j.val with | 0 => 1 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 5 | 6 => 6 | 7 => 0 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 6 | _ => 5
  | 8 => match j.val with | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 5 | 7 => 2 | 8 => 0 | 9 => 2 | 10 => 6 | 11 => 2 | _ => 5
  | 9 => match j.val with | 0 => 1 | 1 => 6 | 2 => 5 | 3 => 2 | 4 => 6 | 5 => 5 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 0 | 10 => 5 | 11 => 5 | _ => 4
  | 10 => match j.val with | 0 => 1 | 1 => 5 | 2 => 5 | 3 => 4 | 4 => 2 | 5 => 6 | 6 => 5 | 7 => 2 | 8 => 6 | 9 => 5 | 10 => 0 | 11 => 2 | _ => 2
  | 11 => match j.val with | 0 => 1 | 1 => 2 | 2 => 6 | 3 => 5 | 4 => 5 | 5 => 5 | 6 => 4 | 7 => 6 | 8 => 2 | 9 => 5 | 10 => 2 | 11 => 0 | _ => 2
  | _ => match j.val with | 0 => 1 | 1 => 6 | 2 => 2 | 3 => 5 | 4 => 6 | 5 => 2 | 6 => 5 | 7 => 5 | 8 => 5 | 9 => 4 | 10 => 2 | 11 => 2 | _ => 0

def witP0 (i j : Fin 13) : Fin 24 × Bool × ℕ := match i.val with
  | 0 => match j.val with | 0 => (0, false, 0) | 1 => (0, false, 0) | 2 => (2, false, 0) | 3 => (3, false, 0) | 4 => (6, false, 0) | 5 => (12, false, 0) | 6 => (13, false, 0) | 7 => (8, false, 0) | 8 => (14, false, 0) | 9 => (16, false, 0) | 10 => (9, false, 0) | 11 => (15, false, 0) | _ => (17, false, 0)
  | 1 => match j.val with | 0 => (6, false, 0) | 1 => (0, false, 0) | 2 => (6, false, 0) | 3 => (7, false, 0) | 4 => (6, false, 0) | 5 => (6, false, 0) | 6 => (7, false, 0) | 7 => (2, false, 3) | 8 => (0, false, 0) | 9 => (6, false, 0) | 10 => (3, false, 3) | 11 => (1, false, 0) | _ => (7, false, 0)
  | 2 => match j.val with | 0 => (8, false, 0) | 1 => (8, false, 0) | 2 => (0, false, 0) | 3 => (10, false, 0) | 4 => (0, false, 3) | 5 => (2, false, 0) | 6 => (8, false, 0) | 7 => (8, false, 0) | 8 => (8, false, 0) | 9 => (10, false, 0) | 10 => (5, false, 3) | 11 => (10, false, 0) | _ => (4, false, 0)
  | 3 => match j.val with | 0 => (9, false, 0) | 1 => (9, false, 0) | 2 => (11, false, 0) | 3 => (0, false, 0) | 4 => (1, false, 3) | 5 => (9, false, 0) | 6 => (3, false, 0) | 7 => (4, false, 3) | 8 => (11, false, 0) | 9 => (5, false, 0) | 10 => (9, false, 0) | 11 => (9, false, 0) | _ => (11, false, 0)
  | 4 => match j.val with | 0 => (0, false, 0) | 1 => (0, false, 0) | 2 => (0, false, 0) | 3 => (1, false, 0) | 4 => (0, false, 0) | 5 => (0, false, 0) | 6 => (1, false, 0) | 7 => (6, false, 0) | 8 => (12, false, 3) | 9 => (0, false, 0) | 10 => (7, false, 0) | 11 => (13, false, 3) | _ => (1, false, 0)
  | 5 => match j.val with | 0 => (14, false, 0) | 1 => (6, false, 3) | 2 => (12, false, 0) | 3 => (14, false, 0) | 4 => (14, false, 0) | 5 => (0, false, 0) | 6 => (20, false, 0) | 7 => (14, false, 0) | 8 => (14, false, 0) | 9 => (20, false, 0) | 10 => (20, false, 0) | 11 => (19, false, 3) | _ => (18, false, 0)
  | 6 => match j.val with | 0 => (15, false, 0) | 1 => (7, false, 3) | 2 => (15, false, 0) | 3 => (13, false, 0) | 4 => (15, false, 0) | 5 => (21, false, 0) | 6 => (0, false, 0) | 7 => (21, false, 0) | 8 => (18, false, 3) | 9 => (19, false, 0) | 10 => (15, false, 0) | 11 => (15, false, 0) | _ => (21, false, 0)
  | 7 => match j.val with | 0 => (2, false, 0) | 1 => (2, false, 0) | 2 => (2, false, 0) | 3 => (4, false, 0) | 4 => (8, false, 0) | 5 => (14, false, 3) | 6 => (2, false, 0) | 7 => (0, false, 0) | 8 => (2, false, 0) | 9 => (4, false, 0) | 10 => (10, false, 0) | 11 => (4, false, 0) | _ => (16, false, 3)
  | 8 => match j.val with | 0 => (12, false, 0) | 1 => (14, false, 0) | 2 => (8, false, 3) | 3 => (12, false, 0) | 4 => (12, false, 0) | 5 => (12, false, 0) | 6 => (18, false, 0) | 7 => (12, false, 0) | 8 => (0, false, 0) | 9 => (18, false, 0) | 10 => (18, false, 0) | 11 => (20, false, 0) | _ => (22, false, 3)
  | 9 => match j.val with | 0 => (17, false, 0) | 1 => (17, false, 0) | 2 => (10, false, 3) | 3 => (16, false, 0) | 4 => (23, false, 0) | 5 => (20, false, 3) | 6 => (22, false, 0) | 7 => (17, false, 0) | 8 => (23, false, 0) | 9 => (0, false, 0) | 10 => (17, false, 0) | 11 => (23, false, 0) | _ => (17, false, 0)
  | 10 => match j.val with | 0 => (3, false, 0) | 1 => (3, false, 0) | 2 => (5, false, 0) | 3 => (3, false, 0) | 4 => (9, false, 0) | 5 => (3, false, 0) | 6 => (15, false, 3) | 7 => (11, false, 0) | 8 => (5, false, 0) | 9 => (17, false, 3) | 10 => (0, false, 0) | 11 => (3, false, 0) | _ => (5, false, 0)
  | 11 => match j.val with | 0 => (13, false, 0) | 1 => (15, false, 0) | 2 => (13, false, 0) | 3 => (9, false, 3) | 4 => (13, false, 0) | 5 => (19, false, 0) | 6 => (13, false, 0) | 7 => (19, false, 0) | 8 => (21, false, 0) | 9 => (23, false, 3) | 10 => (13, false, 0) | 11 => (0, false, 0) | _ => (19, false, 0)
  | _ => match j.val with | 0 => (16, false, 0) | 1 => (16, false, 0) | 2 => (17, false, 0) | 3 => (11, false, 3) | 4 => (22, false, 0) | 5 => (23, false, 0) | 6 => (21, false, 3) | 7 => (16, false, 0) | 8 => (22, false, 0) | 9 => (16, false, 0) | 10 => (16, false, 0) | 11 => (22, false, 0) | _ => (0, false, 0)

lemma classP0_valid : ∀ i j : Fin 13,
    checkWitness ((wordsP0 i).reverse ++ wordsP0 j) (classP0 i j)
      (S4Perm (witP0 i j).1) (witP0 i j).2.1 (witP0 i j).2.2 = true := by
  decide

lemma symAvgTr_classP0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) (i j : Fin 13) :
    symAvgTr T ((wordsP0 i).reverse ++ wordsP0 j) = symAvgTr T (canonWords (classP0 i j)) :=
  symAvgTr_eq_of_checkWitness T hT _ _ _ _ _ (classP0_valid i j)

def pairsP0 (k : Fin 14) : List (Fin 13 × Fin 13) := match k.val with
  | 0 => [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12)]
  | 1 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0)]
  | 2 => [(1, 2), (1, 3), (1, 8), (1, 11), (2, 1), (2, 3), (2, 5), (2, 12), (3, 1), (3, 2), (3, 6), (3, 9), (4, 5), (4, 6), (4, 7), (4, 10), (5, 2), (5, 4), (5, 6), (5, 12), (6, 3), (6, 4), (6, 5), (6, 9), (7, 4), (7, 8), (7, 9), (7, 10), (8, 1), (8, 7), (8, 9), (8, 11), (9, 3), (9, 6), (9, 7), (9, 8), (10, 4), (10, 7), (10, 11), (10, 12), (11, 1), (11, 8), (11, 10), (11, 12), (12, 2), (12, 5), (12, 10), (12, 11)]
  | 3 => []
  | 4 => [(1, 4), (2, 7), (3, 10), (4, 1), (5, 8), (6, 11), (7, 2), (8, 5), (9, 12), (10, 3), (11, 6), (12, 9)]
  | 5 => [(1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 8), (2, 9), (2, 10), (3, 4), (3, 7), (3, 11), (3, 12), (4, 2), (4, 3), (4, 8), (4, 11), (5, 1), (5, 7), (5, 9), (5, 11), (6, 1), (6, 8), (6, 10), (6, 12), (7, 1), (7, 3), (7, 5), (7, 12), (8, 2), (8, 4), (8, 6), (8, 12), (9, 2), (9, 5), (9, 10), (9, 11), (10, 1), (10, 2), (10, 6), (10, 9), (11, 3), (11, 4), (11, 5), (11, 9), (12, 3), (12, 6), (12, 7), (12, 8)]
  | 6 => [(1, 9), (1, 12), (2, 6), (2, 11), (3, 5), (3, 8), (4, 9), (4, 12), (5, 3), (5, 10), (6, 2), (6, 7), (7, 6), (7, 11), (8, 3), (8, 10), (9, 1), (9, 4), (10, 5), (10, 8), (11, 2), (11, 7), (12, 1), (12, 4)]
  | 7 => []
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => []
  | 12 => []
  | _ => []

lemma pairsP0_valid (k : Fin 14) :
    pairsP0 k = (List.finRange 13).flatMap fun i =>
      ((List.finRange 13).filter fun j => decide (classP0 i j = k)).map fun j => (i, j) := by
  fin_cases k <;> decide

def wordsP2 (i : Fin 14) : Word4 := match i.val with
  | 0 => [0, 1]
  | 1 => [1, 0]
  | 2 => [0, 2, 1, 2]
  | 3 => [0, 3, 1, 3]
  | 4 => [1, 2, 0, 2]
  | 5 => [1, 3, 0, 3]
  | 6 => [2, 0, 1, 2]
  | 7 => [2, 0, 2, 1]
  | 8 => [2, 1, 0, 2]
  | 9 => [2, 1, 2, 0]
  | 10 => [3, 0, 1, 3]
  | 11 => [3, 0, 3, 1]
  | 12 => [3, 1, 0, 3]
  | _ => [3, 1, 3, 0]

def classP2 (i j : Fin 14) : Fin 14 := match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 1 | 8 => 3 | 9 => 2 | 10 => 2 | 11 => 1 | 12 => 3 | _ => 2
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 3 | 7 => 2 | 8 => 2 | 9 => 1 | 10 => 3 | 11 => 2 | 12 => 2 | _ => 1
  | 2 => match j.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 8 | 6 => 1 | 7 => 5 | 8 => 2 | 9 => 7 | 10 => 8 | 11 => 6 | 12 => 9 | _ => 10
  | 3 => match j.val with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 8 | 5 => 3 | 6 => 8 | 7 => 6 | 8 => 9 | 9 => 10 | 10 => 1 | 11 => 5 | 12 => 2 | _ => 7
  | 4 => match j.val with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 8 | 4 => 0 | 5 => 2 | 6 => 2 | 7 => 7 | 8 => 1 | 9 => 5 | 10 => 9 | 11 => 10 | 12 => 8 | _ => 6
  | 5 => match j.val with | 0 => 2 | 1 => 1 | 2 => 8 | 3 => 3 | 4 => 2 | 5 => 0 | 6 => 9 | 7 => 10 | 8 => 8 | 9 => 6 | 10 => 2 | 11 => 7 | 12 => 1 | _ => 5
  | 6 => match j.val with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 8 | 4 => 2 | 5 => 9 | 6 => 0 | 7 => 1 | 8 => 1 | 9 => 2 | 10 => 12 | 11 => 8 | 12 => 11 | _ => 9
  | 7 => match j.val with | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 10 | 6 => 1 | 7 => 0 | 8 => 2 | 9 => 3 | 10 => 8 | 11 => 2 | 12 => 9 | _ => 8
  | 8 => match j.val with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 9 | 4 => 1 | 5 => 8 | 6 => 1 | 7 => 2 | 8 => 0 | 9 => 1 | 10 => 11 | 11 => 9 | 12 => 12 | _ => 8
  | 9 => match j.val with | 0 => 2 | 1 => 1 | 2 => 7 | 3 => 10 | 4 => 5 | 5 => 6 | 6 => 2 | 7 => 3 | 8 => 1 | 9 => 0 | 10 => 9 | 11 => 8 | 12 => 8 | _ => 2
  | 10 => match j.val with | 0 => 2 | 1 => 3 | 2 => 8 | 3 => 1 | 4 => 9 | 5 => 2 | 6 => 12 | 7 => 8 | 8 => 11 | 9 => 9 | 10 => 0 | 11 => 1 | 12 => 1 | _ => 2
  | 11 => match j.val with | 0 => 1 | 1 => 2 | 2 => 6 | 3 => 5 | 4 => 10 | 5 => 7 | 6 => 8 | 7 => 2 | 8 => 9 | 9 => 8 | 10 => 1 | 11 => 0 | 12 => 2 | _ => 3
  | 12 => match j.val with | 0 => 3 | 1 => 2 | 2 => 9 | 3 => 2 | 4 => 8 | 5 => 1 | 6 => 11 | 7 => 9 | 8 => 12 | 9 => 8 | 10 => 1 | 11 => 2 | 12 => 0 | _ => 1
  | _ => match j.val with | 0 => 2 | 1 => 1 | 2 => 10 | 3 => 7 | 4 => 6 | 5 => 5 | 6 => 9 | 7 => 8 | 8 => 8 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 1 | _ => 0

def witP2 (i j : Fin 14) : Fin 24 × Bool × ℕ := match i.val with
  | 0 => match j.val with | 0 => (0, false, 0) | 1 => (6, false, 0) | 2 => (12, false, 0) | 3 => (13, false, 0) | 4 => (6, false, 0) | 5 => (7, false, 0) | 6 => (2, false, 1) | 7 => (2, false, 0) | 8 => (6, false, 0) | 9 => (14, false, 2) | 10 => (3, false, 1) | 11 => (3, false, 0) | 12 => (7, false, 0) | _ => (15, false, 2)
  | 1 => match j.val with | 0 => (0, false, 0) | 1 => (0, false, 0) | 2 => (0, false, 0) | 3 => (1, false, 0) | 4 => (2, false, 0) | 5 => (3, false, 0) | 6 => (0, false, 0) | 7 => (8, false, 2) | 8 => (12, false, 1) | 9 => (12, false, 0) | 10 => (1, false, 0) | 11 => (9, false, 2) | 12 => (13, false, 1) | _ => (13, false, 0)
  | 2 => match j.val with | 0 => (14, false, 0) | 1 => (14, false, 0) | 2 => (0, false, 0) | 3 => (20, false, 0) | 4 => (12, false, 0) | 5 => (14, false, 0) | 6 => (8, false, 0) | 7 => (8, false, 2) | 8 => (8, false, 1) | 9 => (14, false, 0) | 10 => (3, false, 3) | 11 => (3, false, 3) | 12 => (14, false, 0) | _ => (14, false, 0)
  | 3 => match j.val with | 0 => (15, false, 0) | 1 => (15, false, 0) | 2 => (21, false, 0) | 3 => (0, false, 0) | 4 => (15, false, 0) | 5 => (13, false, 0) | 6 => (2, false, 3) | 7 => (2, false, 3) | 8 => (15, false, 0) | 9 => (15, false, 0) | 10 => (9, false, 0) | 11 => (9, false, 2) | 12 => (9, false, 1) | _ => (15, false, 0)
  | 4 => match j.val with | 0 => (8, false, 0) | 1 => (8, false, 0) | 2 => (2, false, 0) | 3 => (8, false, 0) | 4 => (0, false, 0) | 5 => (10, false, 0) | 6 => (14, false, 1) | 7 => (8, false, 0) | 8 => (14, false, 0) | 9 => (14, false, 2) | 10 => (8, false, 0) | 11 => (8, false, 0) | 12 => (13, false, 3) | _ => (13, false, 3)
  | 5 => match j.val with | 0 => (9, false, 0) | 1 => (9, false, 0) | 2 => (9, false, 0) | 3 => (3, false, 0) | 4 => (11, false, 0) | 5 => (0, false, 0) | 6 => (9, false, 0) | 7 => (9, false, 0) | 8 => (12, false, 3) | 9 => (12, false, 3) | 10 => (15, false, 1) | 11 => (9, false, 0) | 12 => (15, false, 0) | _ => (15, false, 2)
  | 6 => match j.val with | 0 => (2, false, 2) | 1 => (14, false, 0) | 2 => (2, false, 0) | 3 => (21, false, 5) | 4 => (14, false, 2) | 5 => (11, false, 5) | 6 => (0, false, 0) | 7 => (14, false, 0) | 8 => (6, false, 0) | 9 => (6, false, 1) | 10 => (14, false, 0) | 11 => (12, false, 7) | 12 => (14, false, 0) | _ => (15, false, 4)
  | 7 => match j.val with | 0 => (8, false, 0) | 1 => (8, false, 1) | 2 => (8, false, 1) | 3 => (10, false, 1) | 4 => (8, false, 1) | 5 => (8, false, 1) | 6 => (12, false, 0) | 7 => (0, false, 0) | 8 => (0, false, 2) | 9 => (12, false, 0) | 10 => (10, false, 1) | 11 => (10, false, 0) | 12 => (10, false, 1) | _ => (15, false, 4)
  | 8 => match j.val with | 0 => (8, false, 0) | 1 => (12, false, 2) | 2 => (8, false, 2) | 3 => (21, false, 5) | 4 => (12, false, 0) | 5 => (11, false, 5) | 6 => (0, false, 0) | 7 => (0, false, 1) | 8 => (0, false, 0) | 9 => (8, false, 0) | 10 => (8, false, 0) | 11 => (9, false, 4) | 12 => (8, false, 0) | _ => (2, false, 7)
  | 9 => match j.val with | 0 => (14, false, 1) | 1 => (14, false, 0) | 2 => (14, false, 1) | 3 => (14, false, 1) | 4 => (14, false, 1) | 5 => (20, false, 1) | 6 => (6, false, 2) | 7 => (2, false, 0) | 8 => (2, false, 0) | 9 => (0, false, 0) | 10 => (20, false, 1) | 11 => (9, false, 4) | 12 => (20, false, 1) | _ => (20, false, 0)
  | 10 => match j.val with | 0 => (3, false, 2) | 1 => (15, false, 0) | 2 => (20, false, 5) | 3 => (3, false, 0) | 4 => (10, false, 5) | 5 => (15, false, 2) | 6 => (15, false, 0) | 7 => (13, false, 7) | 8 => (15, false, 0) | 9 => (14, false, 4) | 10 => (0, false, 0) | 11 => (15, false, 0) | 12 => (6, false, 0) | _ => (7, false, 1)
  | 11 => match j.val with | 0 => (9, false, 0) | 1 => (9, false, 1) | 2 => (11, false, 1) | 3 => (9, false, 1) | 4 => (9, false, 1) | 5 => (9, false, 1) | 6 => (11, false, 1) | 7 => (11, false, 0) | 8 => (11, false, 1) | 9 => (14, false, 4) | 10 => (13, false, 0) | 11 => (0, false, 0) | 12 => (1, false, 2) | _ => (13, false, 0)
  | 12 => match j.val with | 0 => (9, false, 0) | 1 => (13, false, 2) | 2 => (20, false, 5) | 3 => (9, false, 2) | 4 => (10, false, 5) | 5 => (13, false, 0) | 6 => (9, false, 0) | 7 => (8, false, 4) | 8 => (9, false, 0) | 9 => (3, false, 7) | 10 => (0, false, 0) | 11 => (1, false, 1) | 12 => (0, false, 0) | _ => (9, false, 0)
  | _ => match j.val with | 0 => (15, false, 1) | 1 => (15, false, 0) | 2 => (15, false, 1) | 3 => (15, false, 1) | 4 => (21, false, 1) | 5 => (15, false, 1) | 6 => (21, false, 1) | 7 => (8, false, 4) | 8 => (21, false, 1) | 9 => (21, false, 0) | 10 => (7, false, 2) | 11 => (3, false, 0) | 12 => (3, false, 0) | _ => (0, false, 0)

lemma classP2_valid : ∀ i j : Fin 14,
    checkWitness ((wordsP2 i).reverse ++ wordsP2 j) (classP2 i j)
      (S4Perm (witP2 i j).1) (witP2 i j).2.1 (witP2 i j).2.2 = true := by
  decide

lemma symAvgTr_classP2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) (i j : Fin 14) :
    symAvgTr T ((wordsP2 i).reverse ++ wordsP2 j) = symAvgTr T (canonWords (classP2 i j)) :=
  symAvgTr_eq_of_checkWitness T hT _ _ _ _ _ (classP2_valid i j)

def pairsP2 (k : Fin 14) : List (Fin 14 × Fin 14) := match k.val with
  | 0 => [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]
  | 1 => [(0, 1), (0, 2), (0, 3), (0, 7), (0, 11), (1, 0), (1, 4), (1, 5), (1, 9), (1, 13), (2, 0), (2, 6), (3, 0), (3, 10), (4, 1), (4, 8), (5, 1), (5, 12), (6, 2), (6, 7), (6, 8), (7, 0), (7, 6), (8, 4), (8, 6), (8, 9), (9, 1), (9, 8), (10, 3), (10, 11), (10, 12), (11, 0), (11, 10), (12, 5), (12, 10), (12, 13), (13, 1), (13, 12)]
  | 2 => [(0, 4), (0, 5), (0, 6), (0, 9), (0, 10), (0, 13), (1, 2), (1, 3), (1, 7), (1, 8), (1, 11), (1, 12), (2, 1), (2, 3), (2, 8), (3, 1), (3, 2), (3, 12), (4, 0), (4, 5), (4, 6), (5, 0), (5, 4), (5, 10), (6, 0), (6, 4), (6, 9), (7, 1), (7, 8), (7, 11), (8, 1), (8, 2), (8, 7), (9, 0), (9, 6), (9, 13), (10, 0), (10, 5), (10, 13), (11, 1), (11, 7), (11, 12), (12, 1), (12, 3), (12, 11), (13, 0), (13, 9), (13, 10)]
  | 3 => [(0, 8), (0, 12), (1, 6), (1, 10), (2, 4), (3, 5), (4, 2), (5, 3), (6, 1), (7, 9), (8, 0), (9, 7), (10, 1), (11, 13), (12, 0), (13, 11)]
  | 4 => []
  | 5 => [(2, 7), (3, 11), (4, 9), (5, 13), (7, 2), (9, 4), (11, 3), (13, 5)]
  | 6 => [(2, 11), (3, 7), (4, 13), (5, 9), (7, 3), (9, 5), (11, 2), (13, 4)]
  | 7 => [(2, 9), (3, 13), (4, 7), (5, 11), (7, 4), (9, 2), (11, 5), (13, 3)]
  | 8 => [(2, 5), (2, 10), (3, 4), (3, 6), (4, 3), (4, 12), (5, 2), (5, 8), (6, 3), (6, 11), (7, 10), (7, 13), (8, 5), (8, 13), (9, 11), (9, 12), (10, 2), (10, 7), (11, 6), (11, 9), (12, 4), (12, 9), (13, 7), (13, 8)]
  | 9 => [(2, 12), (3, 8), (4, 10), (5, 6), (6, 5), (6, 13), (7, 12), (8, 3), (8, 11), (9, 10), (10, 4), (10, 9), (11, 8), (12, 2), (12, 7), (13, 6)]
  | 10 => [(2, 13), (3, 9), (4, 11), (5, 7), (7, 5), (9, 3), (11, 4), (13, 2)]
  | 11 => [(6, 12), (8, 10), (10, 8), (12, 6)]
  | 12 => [(6, 10), (8, 12), (10, 6), (12, 8)]
  | _ => []

lemma pairsP2_valid (k : Fin 14) :
    pairsP2 k = (List.finRange 14).flatMap fun i =>
      ((List.finRange 14).filter fun j => decide (classP2 i j = k)).map fun j => (i, j) := by
  fin_cases k <;> decide

def wordsP4 (i : Fin 24) : Word4 := match i.val with
  | 0 => [0, 1, 2, 3]
  | 1 => [0, 1, 3, 2]
  | 2 => [0, 2, 1, 3]
  | 3 => [0, 2, 3, 1]
  | 4 => [0, 3, 1, 2]
  | 5 => [0, 3, 2, 1]
  | 6 => [1, 0, 2, 3]
  | 7 => [1, 0, 3, 2]
  | 8 => [1, 2, 0, 3]
  | 9 => [1, 2, 3, 0]
  | 10 => [1, 3, 0, 2]
  | 11 => [1, 3, 2, 0]
  | 12 => [2, 0, 1, 3]
  | 13 => [2, 0, 3, 1]
  | 14 => [2, 1, 0, 3]
  | 15 => [2, 1, 3, 0]
  | 16 => [2, 3, 0, 1]
  | 17 => [2, 3, 1, 0]
  | 18 => [3, 0, 1, 2]
  | 19 => [3, 0, 2, 1]
  | 20 => [3, 1, 0, 2]
  | 21 => [3, 1, 2, 0]
  | 22 => [3, 2, 0, 1]
  | _ => [3, 2, 1, 0]

def classP4 (i j : Fin 24) : Fin 14 := match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 1 | 7 => 6 | 8 => 2 | 9 => 10 | 10 => 8 | 11 => 9 | 12 => 2 | 13 => 8 | 14 => 3 | 15 => 9 | 16 => 12 | 17 => 11 | 18 => 10 | 19 => 9 | 20 => 9 | 21 => 11 | 22 => 11 | _ => 13
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 2 | 6 => 6 | 7 => 1 | 8 => 8 | 9 => 9 | 10 => 2 | 11 => 10 | 12 => 10 | 13 => 9 | 14 => 9 | 15 => 11 | 16 => 11 | 17 => 13 | 18 => 2 | 19 => 8 | 20 => 3 | 21 => 9 | 22 => 12 | _ => 11
  | 2 => match j.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 2 | 6 => 2 | 7 => 8 | 8 => 3 | 9 => 9 | 10 => 12 | 11 => 11 | 12 => 1 | 13 => 6 | 14 => 2 | 15 => 10 | 16 => 8 | 17 => 9 | 18 => 9 | 19 => 10 | 20 => 11 | 21 => 13 | 22 => 9 | _ => 11
  | 3 => match j.val with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 1 | 6 => 10 | 7 => 9 | 8 => 9 | 9 => 11 | 10 => 11 | 11 => 13 | 12 => 6 | 13 => 1 | 14 => 8 | 15 => 9 | 16 => 2 | 17 => 10 | 18 => 8 | 19 => 2 | 20 => 12 | 21 => 11 | 22 => 3 | _ => 9
  | 4 => match j.val with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 8 | 7 => 2 | 8 => 12 | 9 => 11 | 10 => 3 | 11 => 9 | 12 => 9 | 13 => 10 | 14 => 11 | 15 => 13 | 16 => 9 | 17 => 11 | 18 => 1 | 19 => 6 | 20 => 2 | 21 => 10 | 22 => 8 | _ => 9
  | 5 => match j.val with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 0 | 6 => 9 | 7 => 10 | 8 => 11 | 9 => 13 | 10 => 9 | 11 => 11 | 12 => 8 | 13 => 2 | 14 => 12 | 15 => 11 | 16 => 3 | 17 => 9 | 18 => 6 | 19 => 1 | 20 => 8 | 21 => 9 | 22 => 2 | _ => 10
  | 6 => match j.val with | 0 => 1 | 1 => 6 | 2 => 2 | 3 => 10 | 4 => 8 | 5 => 9 | 6 => 0 | 7 => 1 | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 3 | 13 => 9 | 14 => 2 | 15 => 8 | 16 => 11 | 17 => 12 | 18 => 9 | 19 => 11 | 20 => 10 | 21 => 9 | 22 => 13 | _ => 11
  | 7 => match j.val with | 0 => 6 | 1 => 1 | 2 => 8 | 3 => 9 | 4 => 2 | 5 => 10 | 6 => 1 | 7 => 0 | 8 => 2 | 9 => 3 | 10 => 1 | 11 => 2 | 12 => 9 | 13 => 11 | 14 => 10 | 15 => 9 | 16 => 13 | 17 => 11 | 18 => 3 | 19 => 9 | 20 => 2 | 21 => 8 | 22 => 11 | _ => 12
  | 8 => match j.val with | 0 => 2 | 1 => 8 | 2 => 3 | 3 => 9 | 4 => 12 | 5 => 11 | 6 => 1 | 7 => 2 | 8 => 0 | 9 => 1 | 10 => 3 | 11 => 2 | 12 => 2 | 13 => 10 | 14 => 1 | 15 => 6 | 16 => 9 | 17 => 8 | 18 => 11 | 19 => 13 | 20 => 9 | 21 => 10 | 22 => 11 | _ => 9
  | 9 => match j.val with | 0 => 10 | 1 => 9 | 2 => 9 | 3 => 11 | 4 => 11 | 5 => 13 | 6 => 2 | 7 => 3 | 8 => 1 | 9 => 0 | 10 => 2 | 11 => 1 | 12 => 8 | 13 => 9 | 14 => 6 | 15 => 1 | 16 => 10 | 17 => 2 | 18 => 12 | 19 => 11 | 20 => 8 | 21 => 2 | 22 => 9 | _ => 3
  | 10 => match j.val with | 0 => 8 | 1 => 2 | 2 => 12 | 3 => 11 | 4 => 3 | 5 => 9 | 6 => 2 | 7 => 1 | 8 => 3 | 9 => 2 | 10 => 0 | 11 => 1 | 12 => 11 | 13 => 13 | 14 => 9 | 15 => 10 | 16 => 11 | 17 => 9 | 18 => 2 | 19 => 10 | 20 => 1 | 21 => 6 | 22 => 9 | _ => 8
  | 11 => match j.val with | 0 => 9 | 1 => 10 | 2 => 11 | 3 => 13 | 4 => 9 | 5 => 11 | 6 => 3 | 7 => 2 | 8 => 2 | 9 => 1 | 10 => 1 | 11 => 0 | 12 => 12 | 13 => 11 | 14 => 8 | 15 => 2 | 16 => 9 | 17 => 3 | 18 => 8 | 19 => 9 | 20 => 6 | 21 => 1 | 22 => 10 | _ => 2
  | 12 => match j.val with | 0 => 2 | 1 => 10 | 2 => 1 | 3 => 6 | 4 => 9 | 5 => 8 | 6 => 3 | 7 => 9 | 8 => 2 | 9 => 8 | 10 => 11 | 11 => 12 | 12 => 0 | 13 => 1 | 14 => 1 | 15 => 2 | 16 => 2 | 17 => 3 | 18 => 11 | 19 => 9 | 20 => 13 | 21 => 11 | 22 => 10 | _ => 9
  | 13 => match j.val with | 0 => 8 | 1 => 9 | 2 => 6 | 3 => 1 | 4 => 10 | 5 => 2 | 6 => 9 | 7 => 11 | 8 => 10 | 9 => 9 | 10 => 13 | 11 => 11 | 12 => 1 | 13 => 0 | 14 => 2 | 15 => 3 | 16 => 1 | 17 => 2 | 18 => 9 | 19 => 3 | 20 => 11 | 21 => 12 | 22 => 2 | _ => 8
  | 14 => match j.val with | 0 => 3 | 1 => 9 | 2 => 2 | 3 => 8 | 4 => 11 | 5 => 12 | 6 => 2 | 7 => 10 | 8 => 1 | 9 => 6 | 10 => 9 | 11 => 8 | 12 => 1 | 13 => 2 | 14 => 0 | 15 => 1 | 16 => 3 | 17 => 2 | 18 => 13 | 19 => 11 | 20 => 11 | 21 => 9 | 22 => 9 | _ => 10
  | 15 => match j.val with | 0 => 9 | 1 => 11 | 2 => 10 | 3 => 9 | 4 => 13 | 5 => 11 | 6 => 8 | 7 => 9 | 8 => 6 | 9 => 1 | 10 => 10 | 11 => 2 | 12 => 2 | 13 => 3 | 14 => 1 | 15 => 0 | 16 => 2 | 17 => 1 | 18 => 11 | 19 => 12 | 20 => 9 | 21 => 3 | 22 => 8 | _ => 2
  | 16 => match j.val with | 0 => 12 | 1 => 11 | 2 => 8 | 3 => 2 | 4 => 9 | 5 => 3 | 6 => 11 | 7 => 13 | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 9 | 12 => 2 | 13 => 1 | 14 => 3 | 15 => 2 | 16 => 0 | 17 => 1 | 18 => 10 | 19 => 2 | 20 => 9 | 21 => 8 | 22 => 1 | _ => 6
  | 17 => match j.val with | 0 => 11 | 1 => 13 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 9 | 6 => 12 | 7 => 11 | 8 => 8 | 9 => 2 | 10 => 9 | 11 => 3 | 12 => 3 | 13 => 2 | 14 => 2 | 15 => 1 | 16 => 1 | 17 => 0 | 18 => 9 | 19 => 8 | 20 => 10 | 21 => 2 | 22 => 6 | _ => 1
  | 18 => match j.val with | 0 => 10 | 1 => 2 | 2 => 9 | 3 => 8 | 4 => 1 | 5 => 6 | 6 => 9 | 7 => 3 | 8 => 11 | 9 => 12 | 10 => 2 | 11 => 8 | 12 => 11 | 13 => 9 | 14 => 13 | 15 => 11 | 16 => 10 | 17 => 9 | 18 => 0 | 19 => 1 | 20 => 1 | 21 => 2 | 22 => 2 | _ => 3
  | 19 => match j.val with | 0 => 9 | 1 => 8 | 2 => 10 | 3 => 2 | 4 => 6 | 5 => 1 | 6 => 11 | 7 => 9 | 8 => 13 | 9 => 11 | 10 => 10 | 11 => 9 | 12 => 9 | 13 => 3 | 14 => 11 | 15 => 12 | 16 => 2 | 17 => 8 | 18 => 1 | 19 => 0 | 20 => 2 | 21 => 3 | 22 => 1 | _ => 2
  | 20 => match j.val with | 0 => 9 | 1 => 3 | 2 => 11 | 3 => 12 | 4 => 2 | 5 => 8 | 6 => 10 | 7 => 2 | 8 => 9 | 9 => 8 | 10 => 1 | 11 => 6 | 12 => 13 | 13 => 11 | 14 => 11 | 15 => 9 | 16 => 9 | 17 => 10 | 18 => 1 | 19 => 2 | 20 => 0 | 21 => 1 | 22 => 3 | _ => 2
  | 21 => match j.val with | 0 => 11 | 1 => 9 | 2 => 13 | 3 => 11 | 4 => 10 | 5 => 9 | 6 => 9 | 7 => 8 | 8 => 10 | 9 => 2 | 10 => 6 | 11 => 1 | 12 => 11 | 13 => 12 | 14 => 9 | 15 => 3 | 16 => 8 | 17 => 2 | 18 => 2 | 19 => 3 | 20 => 1 | 21 => 0 | 22 => 2 | _ => 1
  | 22 => match j.val with | 0 => 11 | 1 => 12 | 2 => 9 | 3 => 3 | 4 => 8 | 5 => 2 | 6 => 13 | 7 => 11 | 8 => 11 | 9 => 9 | 10 => 9 | 11 => 10 | 12 => 10 | 13 => 2 | 14 => 9 | 15 => 8 | 16 => 1 | 17 => 6 | 18 => 2 | 19 => 1 | 20 => 3 | 21 => 2 | 22 => 0 | _ => 1
  | _ => match j.val with | 0 => 13 | 1 => 11 | 2 => 11 | 3 => 9 | 4 => 9 | 5 => 10 | 6 => 11 | 7 => 12 | 8 => 9 | 9 => 3 | 10 => 8 | 11 => 2 | 12 => 9 | 13 => 8 | 14 => 10 | 15 => 2 | 16 => 6 | 17 => 1 | 18 => 3 | 19 => 2 | 20 => 2 | 21 => 1 | 22 => 1 | _ => 0

def witP4 (i j : Fin 24) : Fin 24 × Bool × ℕ := match i.val with
  | 0 => match j.val with | 0 => (0, false, 0) | 1 => (17, false, 0) | 2 => (14, false, 0) | 3 => (20, false, 1) | 4 => (19, false, 2) | 5 => (23, false, 0) | 6 => (6, false, 0) | 7 => (7, false, 2) | 8 => (6, false, 1) | 9 => (6, false, 2) | 10 => (7, false, 2) | 11 => (7, false, 2) | 12 => (2, false, 2) | 13 => (21, false, 6) | 14 => (14, false, 0) | 15 => (11, false, 6) | 16 => (14, false, 1) | 17 => (14, false, 1) | 18 => (3, false, 3) | 19 => (5, false, 3) | 20 => (22, false, 7) | 21 => (7, false, 2) | 22 => (5, false, 3) | _ => (23, false, 0)
  | 1 => match j.val with | 0 => (16, false, 0) | 1 => (0, false, 0) | 2 => (18, false, 2) | 3 => (22, false, 0) | 4 => (15, false, 0) | 5 => (21, false, 1) | 6 => (6, false, 2) | 7 => (6, false, 0) | 8 => (6, false, 2) | 9 => (6, false, 2) | 10 => (7, false, 1) | 11 => (7, false, 2) | 12 => (2, false, 3) | 13 => (4, false, 3) | 14 => (23, false, 7) | 15 => (6, false, 2) | 16 => (4, false, 3) | 17 => (22, false, 0) | 18 => (3, false, 2) | 19 => (20, false, 6) | 20 => (15, false, 0) | 21 => (10, false, 6) | 22 => (15, false, 1) | _ => (15, false, 1)
  | 2 => match j.val with | 0 => (12, false, 0) | 1 => (18, false, 1) | 2 => (0, false, 0) | 3 => (15, false, 0) | 4 => (21, false, 0) | 5 => (22, false, 2) | 6 => (0, false, 2) | 7 => (23, false, 6) | 8 => (12, false, 0) | 9 => (9, false, 6) | 10 => (12, false, 1) | 11 => (12, false, 1) | 12 => (8, false, 0) | 13 => (10, false, 2) | 14 => (8, false, 1) | 15 => (8, false, 2) | 16 => (10, false, 2) | 17 => (10, false, 2) | 18 => (3, false, 3) | 19 => (5, false, 3) | 20 => (3, false, 3) | 21 => (21, false, 0) | 22 => (19, false, 7) | _ => (10, false, 2)
  | 3 => match j.val with | 0 => (20, false, 2) | 1 => (19, false, 0) | 2 => (13, false, 0) | 3 => (0, false, 0) | 4 => (23, false, 1) | 5 => (17, false, 0) | 6 => (0, false, 3) | 7 => (1, false, 3) | 8 => (21, false, 7) | 9 => (8, false, 2) | 10 => (1, false, 3) | 11 => (19, false, 0) | 12 => (8, false, 2) | 13 => (8, false, 0) | 14 => (8, false, 2) | 15 => (8, false, 2) | 16 => (10, false, 1) | 17 => (10, false, 2) | 18 => (18, false, 6) | 19 => (5, false, 2) | 20 => (17, false, 1) | 21 => (17, false, 1) | 22 => (17, false, 0) | _ => (7, false, 6)
  | 4 => match j.val with | 0 => (19, false, 1) | 1 => (13, false, 0) | 2 => (20, false, 0) | 3 => (23, false, 2) | 4 => (0, false, 0) | 5 => (14, false, 0) | 6 => (22, false, 6) | 7 => (1, false, 2) | 8 => (13, false, 1) | 9 => (13, false, 1) | 10 => (13, false, 0) | 11 => (8, false, 6) | 12 => (2, false, 3) | 13 => (4, false, 3) | 14 => (2, false, 3) | 15 => (20, false, 0) | 16 => (18, false, 7) | 17 => (11, false, 2) | 18 => (9, false, 0) | 19 => (11, false, 2) | 20 => (9, false, 1) | 21 => (9, false, 2) | 22 => (11, false, 2) | _ => (11, false, 2)
  | 5 => match j.val with | 0 => (18, false, 0) | 1 => (21, false, 2) | 2 => (22, false, 1) | 3 => (16, false, 0) | 4 => (12, false, 0) | 5 => (0, false, 0) | 6 => (0, false, 3) | 7 => (1, false, 3) | 8 => (0, false, 3) | 9 => (18, false, 0) | 10 => (20, false, 7) | 11 => (9, false, 2) | 12 => (19, false, 6) | 13 => (4, false, 2) | 14 => (16, false, 1) | 15 => (16, false, 1) | 16 => (16, false, 0) | 17 => (6, false, 6) | 18 => (9, false, 2) | 19 => (9, false, 0) | 20 => (9, false, 2) | 21 => (9, false, 2) | 22 => (11, false, 1) | _ => (11, false, 2)
  | 6 => match j.val with | 0 => (0, false, 0) | 1 => (1, false, 2) | 2 => (0, false, 1) | 3 => (0, false, 2) | 4 => (1, false, 2) | 5 => (1, false, 2) | 6 => (0, false, 0) | 7 => (17, false, 0) | 8 => (8, false, 0) | 9 => (10, false, 1) | 10 => (5, false, 2) | 11 => (17, false, 0) | 12 => (8, false, 0) | 13 => (21, false, 6) | 14 => (12, false, 2) | 15 => (11, false, 6) | 16 => (8, false, 1) | 17 => (8, false, 1) | 18 => (16, false, 7) | 19 => (1, false, 2) | 20 => (13, false, 3) | 21 => (19, false, 3) | 22 => (17, false, 0) | _ => (19, false, 3)
  | 7 => match j.val with | 0 => (0, false, 2) | 1 => (0, false, 0) | 2 => (0, false, 2) | 3 => (0, false, 2) | 4 => (1, false, 1) | 5 => (1, false, 2) | 6 => (16, false, 0) | 7 => (0, false, 0) | 8 => (4, false, 2) | 9 => (16, false, 0) | 10 => (9, false, 0) | 11 => (11, false, 1) | 12 => (17, false, 7) | 13 => (0, false, 2) | 14 => (12, false, 3) | 15 => (18, false, 3) | 16 => (16, false, 0) | 17 => (18, false, 3) | 18 => (9, false, 0) | 19 => (20, false, 6) | 20 => (13, false, 2) | 21 => (10, false, 6) | 22 => (9, false, 1) | _ => (9, false, 1)
  | 8 => match j.val with | 0 => (6, false, 2) | 1 => (17, false, 6) | 2 => (2, false, 0) | 3 => (15, false, 6) | 4 => (2, false, 1) | 5 => (2, false, 1) | 6 => (2, false, 0) | 7 => (4, false, 1) | 8 => (0, false, 0) | 9 => (9, false, 0) | 10 => (11, false, 0) | 11 => (16, false, 2) | 12 => (14, false, 1) | 13 => (14, false, 2) | 14 => (14, false, 0) | 15 => (20, false, 2) | 16 => (20, false, 2) | 17 => (20, false, 2) | 18 => (13, false, 3) | 19 => (11, false, 0) | 20 => (13, false, 3) | 21 => (19, false, 3) | 22 => (20, false, 2) | _ => (5, false, 7)
  | 9 => match j.val with | 0 => (6, false, 3) | 1 => (7, false, 3) | 2 => (11, false, 7) | 3 => (14, false, 2) | 4 => (7, false, 3) | 5 => (5, false, 0) | 6 => (10, false, 2) | 7 => (5, false, 0) | 8 => (3, false, 0) | 9 => (0, false, 0) | 10 => (17, false, 1) | 11 => (17, false, 0) | 12 => (14, false, 2) | 13 => (14, false, 2) | 14 => (14, false, 2) | 15 => (14, false, 0) | 16 => (20, false, 2) | 17 => (20, false, 1) | 18 => (23, false, 1) | 19 => (23, false, 1) | 20 => (4, false, 6) | 21 => (19, false, 2) | 22 => (1, false, 6) | _ => (23, false, 0)
  | 10 => match j.val with | 0 => (16, false, 6) | 1 => (7, false, 2) | 2 => (3, false, 1) | 3 => (3, false, 1) | 4 => (3, false, 0) | 5 => (14, false, 6) | 6 => (5, false, 1) | 7 => (3, false, 0) | 8 => (10, false, 0) | 9 => (17, false, 2) | 10 => (0, false, 0) | 11 => (8, false, 0) | 12 => (12, false, 3) | 13 => (10, false, 0) | 14 => (12, false, 3) | 15 => (18, false, 3) | 16 => (21, false, 2) | 17 => (4, false, 7) | 18 => (15, false, 1) | 19 => (15, false, 2) | 20 => (15, false, 0) | 21 => (21, false, 2) | 22 => (21, false, 2) | _ => (21, false, 2)
  | 11 => match j.val with | 0 => (6, false, 3) | 1 => (7, false, 3) | 2 => (6, false, 3) | 3 => (4, false, 0) | 4 => (10, false, 7) | 5 => (15, false, 2) | 6 => (4, false, 0) | 7 => (11, false, 2) | 8 => (16, false, 1) | 9 => (16, false, 0) | 10 => (2, false, 0) | 11 => (0, false, 0) | 12 => (22, false, 1) | 13 => (22, false, 1) | 14 => (5, false, 6) | 15 => (18, false, 2) | 16 => (0, false, 6) | 17 => (22, false, 0) | 18 => (15, false, 2) | 19 => (15, false, 2) | 20 => (15, false, 2) | 21 => (15, false, 0) | 22 => (21, false, 2) | _ => (21, false, 1)
  | 12 => match j.val with | 0 => (2, false, 1) | 1 => (2, false, 2) | 2 => (2, false, 0) | 3 => (4, false, 2) | 4 => (4, false, 2) | 5 => (4, false, 2) | 6 => (6, false, 0) | 7 => (23, false, 6) | 8 => (14, false, 2) | 9 => (9, false, 6) | 10 => (6, false, 1) | 11 => (6, false, 1) | 12 => (0, false, 0) | 13 => (15, false, 0) | 14 => (6, false, 0) | 15 => (7, false, 1) | 16 => (3, false, 2) | 17 => (15, false, 0) | 18 => (4, false, 2) | 19 => (13, false, 7) | 20 => (15, false, 0) | 21 => (22, false, 3) | 22 => (16, false, 3) | _ => (22, false, 3)
  | 13 => match j.val with | 0 => (2, false, 2) | 1 => (2, false, 2) | 2 => (2, false, 2) | 3 => (2, false, 0) | 4 => (4, false, 2) | 5 => (4, false, 1) | 6 => (15, false, 7) | 7 => (2, false, 2) | 8 => (14, false, 3) | 9 => (20, false, 3) | 10 => (13, false, 0) | 11 => (20, false, 3) | 12 => (13, false, 0) | 13 => (0, false, 0) | 14 => (1, false, 2) | 15 => (13, false, 0) | 16 => (9, false, 0) | 17 => (9, false, 1) | 18 => (18, false, 6) | 19 => (11, false, 0) | 20 => (11, false, 1) | 21 => (11, false, 1) | 22 => (16, false, 2) | _ => (7, false, 6)
  | 14 => match j.val with | 0 => (0, false, 0) | 1 => (17, false, 6) | 2 => (8, false, 2) | 3 => (15, false, 6) | 4 => (0, false, 1) | 5 => (0, false, 1) | 6 => (12, false, 1) | 7 => (12, false, 2) | 8 => (12, false, 0) | 9 => (18, false, 2) | 10 => (18, false, 2) | 11 => (18, false, 2) | 12 => (0, false, 0) | 13 => (1, false, 1) | 14 => (0, false, 0) | 15 => (9, false, 0) | 16 => (9, false, 0) | 17 => (13, false, 2) | 18 => (9, false, 0) | 19 => (16, false, 3) | 20 => (18, false, 2) | 21 => (3, false, 7) | 22 => (16, false, 3) | _ => (22, false, 3)
  | 15 => match j.val with | 0 => (9, false, 7) | 1 => (12, false, 2) | 2 => (8, false, 3) | 3 => (10, false, 3) | 4 => (3, false, 0) | 5 => (10, false, 3) | 6 => (12, false, 2) | 7 => (12, false, 2) | 8 => (12, false, 2) | 9 => (12, false, 0) | 10 => (18, false, 2) | 11 => (18, false, 1) | 12 => (7, false, 2) | 13 => (3, false, 0) | 14 => (3, false, 0) | 15 => (0, false, 0) | 16 => (15, false, 1) | 17 => (15, false, 0) | 18 => (21, false, 1) | 19 => (21, false, 1) | 20 => (4, false, 6) | 21 => (21, false, 0) | 22 => (1, false, 6) | _ => (22, false, 2)
  | 16 => match j.val with | 0 => (5, false, 1) | 1 => (5, false, 1) | 2 => (13, false, 6) | 3 => (10, false, 2) | 4 => (12, false, 6) | 5 => (5, false, 0) | 6 => (14, false, 3) | 7 => (7, false, 0) | 8 => (14, false, 3) | 9 => (20, false, 3) | 10 => (23, false, 2) | 11 => (1, false, 7) | 12 => (3, false, 1) | 13 => (3, false, 0) | 14 => (7, false, 0) | 15 => (15, false, 2) | 16 => (0, false, 0) | 17 => (6, false, 0) | 18 => (17, false, 2) | 19 => (17, false, 1) | 20 => (23, false, 2) | 21 => (23, false, 2) | 22 => (17, false, 0) | _ => (23, false, 2)
  | 17 => match j.val with | 0 => (8, false, 3) | 1 => (1, false, 0) | 2 => (8, false, 3) | 3 => (10, false, 3) | 4 => (17, false, 2) | 5 => (7, false, 7) | 6 => (19, false, 1) | 7 => (19, false, 1) | 8 => (3, false, 6) | 9 => (20, false, 2) | 10 => (2, false, 6) | 11 => (19, false, 0) | 12 => (1, false, 0) | 13 => (9, false, 2) | 14 => (13, false, 1) | 15 => (13, false, 0) | 16 => (0, false, 0) | 17 => (0, false, 0) | 18 => (17, false, 2) | 19 => (17, false, 2) | 20 => (23, false, 2) | 21 => (23, false, 1) | 22 => (17, false, 2) | _ => (17, false, 0)
  | 18 => match j.val with | 0 => (3, false, 2) | 1 => (3, false, 1) | 2 => (5, false, 2) | 3 => (5, false, 2) | 4 => (3, false, 0) | 5 => (5, false, 2) | 6 => (22, false, 6) | 7 => (7, false, 0) | 8 => (7, false, 1) | 9 => (7, false, 1) | 10 => (15, false, 2) | 11 => (8, false, 6) | 12 => (5, false, 2) | 13 => (12, false, 7) | 14 => (14, false, 0) | 15 => (23, false, 3) | 16 => (17, false, 3) | 17 => (23, false, 3) | 18 => (0, false, 0) | 19 => (14, false, 0) | 20 => (6, false, 0) | 21 => (6, false, 1) | 22 => (2, false, 2) | _ => (14, false, 0)
  | 19 => match j.val with | 0 => (3, false, 2) | 1 => (3, false, 2) | 2 => (5, false, 2) | 3 => (5, false, 1) | 4 => (3, false, 2) | 5 => (3, false, 0) | 6 => (3, false, 2) | 7 => (14, false, 7) | 8 => (12, false, 0) | 9 => (21, false, 3) | 10 => (15, false, 3) | 11 => (21, false, 3) | 12 => (19, false, 6) | 13 => (10, false, 0) | 14 => (10, false, 1) | 15 => (10, false, 1) | 16 => (17, false, 2) | 17 => (6, false, 6) | 18 => (12, false, 0) | 19 => (0, false, 0) | 20 => (0, false, 2) | 21 => (12, false, 0) | 22 => (8, false, 0) | _ => (8, false, 1)
  | 20 => match j.val with | 0 => (16, false, 6) | 1 => (1, false, 0) | 2 => (1, false, 1) | 3 => (1, false, 1) | 4 => (9, false, 2) | 5 => (14, false, 6) | 6 => (13, false, 2) | 7 => (13, false, 1) | 8 => (19, false, 2) | 9 => (19, false, 2) | 10 => (13, false, 0) | 11 => (19, false, 2) | 12 => (8, false, 0) | 13 => (17, false, 3) | 14 => (19, false, 2) | 15 => (2, false, 7) | 16 => (17, false, 3) | 17 => (23, false, 3) | 18 => (0, false, 0) | 19 => (0, false, 1) | 20 => (0, false, 0) | 21 => (8, false, 0) | 22 => (8, false, 0) | _ => (12, false, 2)
  | 21 => match j.val with | 0 => (13, false, 2) | 1 => (8, false, 7) | 2 => (2, false, 0) | 3 => (11, false, 3) | 4 => (9, false, 3) | 5 => (11, false, 3) | 6 => (13, false, 2) | 7 => (13, false, 2) | 8 => (19, false, 2) | 9 => (19, false, 1) | 10 => (13, false, 2) | 11 => (13, false, 0) | 12 => (20, false, 1) | 13 => (20, false, 1) | 14 => (5, false, 6) | 15 => (20, false, 0) | 16 => (0, false, 6) | 17 => (23, false, 2) | 18 => (6, false, 2) | 19 => (2, false, 0) | 20 => (2, false, 0) | 21 => (0, false, 0) | 22 => (14, false, 1) | _ => (14, false, 0)
  | 22 => match j.val with | 0 => (4, false, 1) | 1 => (4, false, 1) | 2 => (13, false, 6) | 3 => (4, false, 0) | 4 => (12, false, 6) | 5 => (11, false, 2) | 6 => (6, false, 0) | 7 => (15, false, 3) | 8 => (22, false, 2) | 9 => (0, false, 7) | 10 => (15, false, 3) | 11 => (21, false, 3) | 12 => (16, false, 2) | 13 => (16, false, 1) | 14 => (22, false, 2) | 15 => (22, false, 2) | 16 => (16, false, 0) | 17 => (22, false, 2) | 18 => (2, false, 1) | 19 => (2, false, 0) | 20 => (6, false, 0) | 21 => (14, false, 2) | 22 => (0, false, 0) | _ => (6, false, 0)
  | _ => match j.val with | 0 => (0, false, 0) | 1 => (9, false, 3) | 2 => (16, false, 2) | 3 => (6, false, 7) | 4 => (9, false, 3) | 5 => (11, false, 3) | 6 => (18, false, 1) | 7 => (18, false, 1) | 8 => (3, false, 6) | 9 => (18, false, 0) | 10 => (2, false, 6) | 11 => (21, false, 2) | 12 => (16, false, 2) | 13 => (16, false, 2) | 14 => (22, false, 2) | 15 => (22, false, 1) | 16 => (16, false, 2) | 17 => (16, false, 0) | 18 => (0, false, 0) | 19 => (8, false, 2) | 20 => (12, false, 1) | 21 => (12, false, 0) | 22 => (0, false, 0) | _ => (0, false, 0)

lemma classP4_valid : ∀ i j : Fin 24,
    checkWitness ((wordsP4 i).reverse ++ wordsP4 j) (classP4 i j)
      (S4Perm (witP4 i j).1) (witP4 i j).2.1 (witP4 i j).2.2 = true := by
  decide

lemma symAvgTr_classP4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) (i j : Fin 24) :
    symAvgTr T ((wordsP4 i).reverse ++ wordsP4 j) = symAvgTr T (canonWords (classP4 i j)) :=
  symAvgTr_eq_of_checkWitness T hT _ _ _ _ _ (classP4_valid i j)

def pairsP4 (k : Fin 14) : List (Fin 24 × Fin 24) := match k.val with
  | 0 => [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23)]
  | 1 => [(0, 1), (0, 2), (0, 6), (1, 0), (1, 4), (1, 7), (2, 0), (2, 3), (2, 12), (3, 2), (3, 5), (3, 13), (4, 1), (4, 5), (4, 18), (5, 3), (5, 4), (5, 19), (6, 0), (6, 7), (6, 8), (7, 1), (7, 6), (7, 10), (8, 6), (8, 9), (8, 14), (9, 8), (9, 11), (9, 15), (10, 7), (10, 11), (10, 20), (11, 9), (11, 10), (11, 21), (12, 2), (12, 13), (12, 14), (13, 3), (13, 12), (13, 16), (14, 8), (14, 12), (14, 15), (15, 9), (15, 14), (15, 17), (16, 13), (16, 17), (16, 22), (17, 15), (17, 16), (17, 23), (18, 4), (18, 19), (18, 20), (19, 5), (19, 18), (19, 22), (20, 10), (20, 18), (20, 21), (21, 11), (21, 20), (21, 23), (22, 16), (22, 19), (22, 23), (23, 17), (23, 21), (23, 22)]
  | 2 => [(0, 3), (0, 4), (0, 8), (0, 12), (1, 2), (1, 5), (1, 10), (1, 18), (2, 1), (2, 5), (2, 6), (2, 14), (3, 0), (3, 4), (3, 16), (3, 19), (4, 0), (4, 3), (4, 7), (4, 20), (5, 1), (5, 2), (5, 13), (5, 22), (6, 2), (6, 9), (6, 10), (6, 14), (7, 4), (7, 8), (7, 11), (7, 20), (8, 0), (8, 7), (8, 11), (8, 12), (9, 6), (9, 10), (9, 17), (9, 21), (10, 1), (10, 6), (10, 9), (10, 18), (11, 7), (11, 8), (11, 15), (11, 23), (12, 0), (12, 8), (12, 15), (12, 16), (13, 5), (13, 14), (13, 17), (13, 22), (14, 2), (14, 6), (14, 13), (14, 17), (15, 11), (15, 12), (15, 16), (15, 23), (16, 3), (16, 12), (16, 15), (16, 19), (17, 9), (17, 13), (17, 14), (17, 21), (18, 1), (18, 10), (18, 21), (18, 22), (19, 3), (19, 16), (19, 20), (19, 23), (20, 4), (20, 7), (20, 19), (20, 23), (21, 9), (21, 17), (21, 18), (21, 22), (22, 5), (22, 13), (22, 18), (22, 21), (23, 11), (23, 15), (23, 19), (23, 20)]
  | 3 => [(0, 5), (0, 14), (1, 3), (1, 20), (2, 4), (2, 8), (3, 1), (3, 22), (4, 2), (4, 10), (5, 0), (5, 16), (6, 11), (6, 12), (7, 9), (7, 18), (8, 2), (8, 10), (9, 7), (9, 23), (10, 4), (10, 8), (11, 6), (11, 17), (12, 6), (12, 17), (13, 15), (13, 19), (14, 0), (14, 16), (15, 13), (15, 21), (16, 5), (16, 14), (17, 11), (17, 12), (18, 7), (18, 23), (19, 13), (19, 21), (20, 1), (20, 22), (21, 15), (21, 19), (22, 3), (22, 20), (23, 9), (23, 18)]
  | 4 => []
  | 5 => []
  | 6 => [(0, 7), (1, 6), (2, 13), (3, 12), (4, 19), (5, 18), (6, 1), (7, 0), (8, 15), (9, 14), (10, 21), (11, 20), (12, 3), (13, 2), (14, 9), (15, 8), (16, 23), (17, 22), (18, 5), (19, 4), (20, 11), (21, 10), (22, 17), (23, 16)]
  | 7 => []
  | 8 => [(0, 10), (0, 13), (1, 8), (1, 19), (2, 7), (2, 16), (3, 14), (3, 18), (4, 6), (4, 22), (5, 12), (5, 20), (6, 4), (6, 15), (7, 2), (7, 21), (8, 1), (8, 17), (9, 12), (9, 20), (10, 0), (10, 23), (11, 14), (11, 18), (12, 5), (12, 9), (13, 0), (13, 23), (14, 3), (14, 11), (15, 6), (15, 22), (16, 2), (16, 21), (17, 8), (17, 19), (18, 3), (18, 11), (19, 1), (19, 17), (20, 5), (20, 9), (21, 7), (21, 16), (22, 4), (22, 15), (23, 10), (23, 13)]
  | 9 => [(0, 11), (0, 15), (0, 19), (0, 20), (1, 9), (1, 13), (1, 14), (1, 21), (2, 9), (2, 17), (2, 18), (2, 22), (3, 7), (3, 8), (3, 15), (3, 23), (4, 11), (4, 12), (4, 16), (4, 23), (5, 6), (5, 10), (5, 17), (5, 21), (6, 5), (6, 13), (6, 18), (6, 21), (7, 3), (7, 12), (7, 15), (7, 19), (8, 3), (8, 16), (8, 20), (8, 23), (9, 1), (9, 2), (9, 13), (9, 22), (10, 5), (10, 14), (10, 17), (10, 22), (11, 0), (11, 4), (11, 16), (11, 19), (12, 4), (12, 7), (12, 19), (12, 23), (13, 1), (13, 6), (13, 9), (13, 18), (14, 1), (14, 10), (14, 21), (14, 22), (15, 0), (15, 3), (15, 7), (15, 20), (16, 4), (16, 8), (16, 11), (16, 20), (17, 2), (17, 5), (17, 10), (17, 18), (18, 2), (18, 6), (18, 13), (18, 17), (19, 0), (19, 7), (19, 11), (19, 12), (20, 0), (20, 8), (20, 15), (20, 16), (21, 1), (21, 5), (21, 6), (21, 14), (22, 2), (22, 9), (22, 10), (22, 14), (23, 3), (23, 4), (23, 8), (23, 12)]
  | 10 => [(0, 9), (0, 18), (1, 11), (1, 12), (2, 15), (2, 19), (3, 6), (3, 17), (4, 13), (4, 21), (5, 7), (5, 23), (6, 3), (6, 20), (7, 5), (7, 14), (8, 13), (8, 21), (9, 0), (9, 16), (10, 15), (10, 19), (11, 1), (11, 22), (12, 1), (12, 22), (13, 4), (13, 8), (14, 7), (14, 23), (15, 2), (15, 10), (16, 9), (16, 18), (17, 3), (17, 20), (18, 0), (18, 16), (19, 2), (19, 10), (20, 6), (20, 17), (21, 4), (21, 8), (22, 11), (22, 12), (23, 5), (23, 14)]
  | 11 => [(0, 17), (0, 21), (0, 22), (1, 15), (1, 16), (1, 23), (2, 11), (2, 20), (2, 23), (3, 9), (3, 10), (3, 21), (4, 9), (4, 14), (4, 17), (5, 8), (5, 11), (5, 15), (6, 16), (6, 19), (6, 23), (7, 13), (7, 17), (7, 22), (8, 5), (8, 18), (8, 22), (9, 3), (9, 4), (9, 19), (10, 3), (10, 12), (10, 16), (11, 2), (11, 5), (11, 13), (12, 10), (12, 18), (12, 21), (13, 7), (13, 11), (13, 20), (14, 4), (14, 19), (14, 20), (15, 1), (15, 5), (15, 18), (16, 1), (16, 6), (16, 10), (17, 0), (17, 4), (17, 7), (18, 8), (18, 12), (18, 15), (19, 6), (19, 9), (19, 14), (20, 2), (20, 13), (20, 14), (21, 0), (21, 3), (21, 12), (22, 0), (22, 7), (22, 8), (23, 1), (23, 2), (23, 6)]
  | 12 => [(0, 16), (1, 22), (2, 10), (3, 20), (4, 8), (5, 14), (6, 17), (7, 23), (8, 4), (9, 18), (10, 2), (11, 12), (12, 11), (13, 21), (14, 5), (15, 19), (16, 0), (17, 6), (18, 9), (19, 15), (20, 3), (21, 13), (22, 1), (23, 7)]
  | _ => [(0, 23), (1, 17), (2, 21), (3, 11), (4, 15), (5, 9), (6, 22), (7, 16), (8, 19), (9, 5), (10, 13), (11, 3), (12, 20), (13, 10), (14, 18), (15, 4), (16, 7), (17, 1), (18, 14), (19, 8), (20, 12), (21, 2), (22, 6), (23, 0)]

lemma pairsP4_valid (k : Fin 14) :
    pairsP4 k = (List.finRange 24).flatMap fun i =>
      ((List.finRange 24).filter fun j => decide (classP4 i j = k)).map fun j => (i, j) := by
  fin_cases k <;> decide

/-! ### Exact Scaled-Integer SOS Certificates (`cert_32`, `cert_A`, `cert_B`, `cert_C1`) -/

def cert_32_P0 : List (SosTermZ 13) := []

def cert_32_P2 : List (SosTermZ 14) := [
  (43546962887302306950, vec14 (-18) (-18) 28 28 28 28 (-9) (-7) (-9) (-7) (-9) (-7) (-9) (-7)),
  (2903130859153487130, vec14 (-74) (-74) 0 0 0 0 (-37) 105 (-37) 105 (-37) 105 (-37) 105),
  (4081801987969802904780, vec14 2 2 0 0 0 0 1 0 1 0 1 0 1 0),
  (24386299216889291892, vec14 0 0 25 (-25) 25 (-25) (-19) 14 (-19) 14 19 (-14) 19 (-14)),
  (64343797406040348, vec14 0 0 0 0 0 0 (-209) 379 (-209) 379 209 (-379) 209 (-379)),
  (1188751657076595429300, vec14 0 0 0 0 0 0 1 0 1 0 (-1) 0 (-1) 0),
  (7172440946143909380, vec14 170 (-170) (-42) (-42) 42 42 3 (-46) (-3) 46 3 (-46) (-3) 46),
  (146376345839671620, vec14 0 0 343 343 (-343) (-343) (-67) (-276) 67 276 (-67) (-276) 67 276),
  (2326652017121580399900, vec14 0 0 0 0 0 0 1 (-1) (-1) 1 1 (-1) (-1) 1),
  (6706232284644555270300, vec14 0 0 0 0 0 0 1 0 (-1) 0 (-1) 0 1 0)
]

def cert_32_P4 : List (SosTermZ 24) := [
  (3251506562251905585600, vec24 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1),
  (47858112213145235338050, vec24 1 0 (-1) 0 (-1) 1 0 1 (-1) 1 (-1) 0 0 (-1) 1 (-1) 1 0 1 (-1) 0 (-1) 0 1),
  (15952704071048411779350, vec24 (-1) 2 (-1) 2 (-1) (-1) 2 (-1) (-1) (-1) (-1) 2 2 (-1) (-1) (-1) (-1) 2 (-1) (-1) 2 (-1) 2 (-1)),
  (823861460030043645, vec24 185 185 (-68) 83 (-68) 83 (-185) (-185) 68 (-83) 68 (-83) (-253) (-102) 253 102 151 (-151) (-253) (-102) 253 102 151 (-151)),
  (12388894135790130, vec24 0 0 532 (-127) 532 (-127) 0 0 (-532) 127 (-532) 127 532 (-127) (-532) 127 (-659) 659 532 (-127) (-532) 127 (-659) 659),
  (1592902063509215964750, vec24 0 0 0 1 0 1 0 0 0 (-1) 0 (-1) 0 1 0 (-1) 1 (-1) 0 1 0 (-1) 1 (-1)),
  (191716188812022735, vec24 (-403) (-17) 530 337 294 (-285) (-403) (-17) 530 337 294 (-285) (-127) (-320) (-127) (-320) (-9) (-9) 75 (-504) 75 (-504) 429 429),
  (241608303480810, vec24 (-984) 3174 0 (-2079) 3502 (-2735) (-984) 3174 0 (-2079) 3502 (-2735) 984 (-1095) 984 (-1095) (-767) (-767) 3830 (-2407) 3830 (-2407) (-1423) (-1423)),
  (44498209293578181750, vec24 6 0 0 3 (-2) 7 6 0 0 3 (-2) 7 (-6) (-3) (-6) (-3) (-5) (-5) (-4) 5 (-4) 5 (-1) (-1)),
  (4064383202814881982, vec24 24 (-89) 24 (-89) 100 100 24 (-89) 24 (-89) 100 100 24 (-89) 24 (-89) 100 100 (-35) (-35) (-35) (-35) (-35) (-35)),
  (3447313997298458, vec24 (-964) 1179 (-964) 1179 0 0 (-964) 1179 (-964) 1179 0 0 (-964) 1179 (-964) 1179 0 0 (-215) (-215) (-215) (-215) (-215) (-215)),
  (958353291248971324000, vec24 1 0 1 0 0 0 1 0 1 0 0 0 1 0 1 0 0 0 (-1) (-1) (-1) (-1) (-1) (-1)),
  (18289724412666968919, vec24 (-23) 23 50 (-27) (-50) 27 (-23) 23 50 (-27) (-50) 27 (-27) 4 (-27) 4 23 23 27 (-4) 27 (-4) (-23) (-23)),
  (12119990710793978070324, vec24 1 (-1) 0 (-1) 0 1 1 (-1) 0 (-1) 0 1 (-1) 2 (-1) 2 (-1) (-1) 1 (-2) 1 (-2) 1 1),
  (550232383052556225, vec24 (-175) 277 (-164) 215 (-164) 11 175 (-277) 164 (-215) 164 (-11) 11 (-62) (-11) 62 175 (-175) 215 (-62) (-215) 62 (-277) 277),
  (1458482636677975700400, vec24 4 0 (-1) 3 (-1) (-5) (-4) 0 1 (-3) 1 5 (-5) 3 5 (-3) (-4) 4 3 3 (-3) (-3) 0 0),
  (20321916014074409910, vec24 40 (-3) (-40) 3 (-40) 40 (-40) 3 40 (-3) 40 (-40) 40 (-3) (-40) 3 (-40) 40 3 (-3) (-3) 3 3 (-3)),
  (30299976776984945175810, vec24 0 1 0 (-1) 0 0 0 (-1) 0 1 0 0 0 1 0 (-1) 0 0 (-1) 1 1 (-1) (-1) 1)
]

lemma cert_32_match (k : Fin 14) :
    accumBlockPairsZ pairsP0 1 cert_32_P0 k + accumBlockPairsZ pairsP2 6 cert_32_P2 k +
      accumBlockPairsZ pairsP4 1 cert_32_P4 k =
      if k = 0 then (13110074458999683321139200 : ℤ) else if k = 1 then (-16855810018713878555750400 : ℤ) else if k = 3 then (7491471119428390469222400 : ℤ) else 0 := by
  fin_cases k <;> decide

theorem four_cell_deg4_turan_3_2_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    0 ≤ (42 : ℝ) * dim ι + ((-54 : ℝ) / 12) * pairSum T + (24 / 24 : ℝ) * hexSum T := by
  have h := even_deg4_cert_sound_pairsZ wordsP0 classP0 pairsP0 wordsP2 classP2 pairsP2 wordsP4 classP4 pairsP4
    pairsP0_valid pairsP2_valid pairsP4_valid T hT
    (symAvgTr_classP0 T hT) (symAvgTr_classP2 T hT) (symAvgTr_classP4 T hT)
    cert_32_P0 cert_32_P2 cert_32_P4 (13110074458999683321139200 : ℤ) (-16855810018713878555750400 : ℤ) (7491471119428390469222400 : ℤ) cert_32_match
  have hD : (0 : ℝ) < (312144629976182936217600 : ℝ) := by norm_num
  have hdiv : 0 ≤ ((13110074458999683321139200 : ℝ) * dim ι + ((-16855810018713878555750400 : ℝ) / 12) * pairSum T + ((7491471119428390469222400 : ℝ) / 24) * hexSum T) / (312144629976182936217600 : ℝ) :=
    div_nonneg (by simpa using h) hD.le
  linarith

theorem four_cell_deg4_turan_3_2 {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    0 ≤ (42 : ℝ) + (-54 : ℝ) * cellPlaqMean4 U + 24 * cellHexMean4 U := by
  have h := four_cell_deg4_turan_3_2_inv (covReflection4 U) (covReflection4_isInv U hU)
  exact cell_linear_from_inv_bound hN U _ _ h

def cert_A_P0 : List (SosTermZ 13) := []

def cert_A_P2 : List (SosTermZ 14) := [
  (25544484653690481608514361420566408, vec14 (-322) (-322) 480 480 480 480 (-161) (-144) (-161) (-144) (-161) (-144) (-161) (-144)),
  (2324548103485833826374806889271543128, vec14 (-46) (-46) 0 0 0 0 (-23) 48 (-23) 48 (-23) 48 (-23) 48),
  (94514593218654781951503137256095709600, vec14 2 2 0 0 0 0 1 0 1 0 1 0 1 0),
  (217015090863211171187378645696847360, vec14 0 0 72 (-72) 72 (-72) (-89) 113 (-89) 113 89 (-113) 89 (-113)),
  (36151106257406491951920480709120, vec14 0 0 6003 (-6003) 6003 (-6003) (-3310) 0 (-3310) 0 3310 0 3310 0),
  (312696151492476418623542678148713845760, vec14 0 0 0 0 0 0 1 0 1 0 (-1) 0 (-1) 0),
  (14093508774449920887456199404450432, vec14 1740 (-1740) (-449) (-449) 449 449 42 (-463) (-42) 463 42 (-463) (-42) 463),
  (60536266647408932084206499712, vec14 0 0 (-207887) (-207887) 207887 207887 (-24924) 232811 24924 (-232811) (-24924) 232811 24924 (-232811)),
  (501555793176509589425823568418818990080, vec14 0 0 (-1) (-1) 1 1 1 0 (-1) 0 1 0 (-1) 0),
  (907340094899085906734430117658518812160, vec14 0 0 0 0 0 0 1 0 (-1) 0 (-1) 0 1 0)
]

def cert_A_P4 : List (SosTermZ 24) := [
  (752029628204647778554662800221475051520, vec24 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1),
  (9809082107017144937669514785497500672000, vec24 1 0 (-1) 0 (-1) 1 0 1 (-1) 1 (-1) 0 0 (-1) 1 (-1) 1 0 1 (-1) 0 (-1) 0 1),
  (3269694035672381645889838261832500224000, vec24 (-1) 2 (-1) 2 (-1) (-1) 2 (-1) (-1) (-1) (-1) 2 2 (-1) (-1) (-1) (-1) 2 (-1) (-1) 2 (-1) 2 (-1)),
  (7112153499867419473368267680900160, vec24 862 862 (-397) 421 (-397) 421 (-862) (-862) 397 (-421) 397 (-421) (-1259) (-441) 1259 441 818 (-818) (-1259) (-441) 1259 441 818 (-818)),
  (1998357263238948995045874594240, vec24 0 0 10677 (-4915) 10677 (-4915) 0 0 (-10677) 4915 (-10677) 4915 10677 (-4915) (-10677) 4915 (-15592) 15592 10677 (-4915) (-10677) 4915 (-15592) 15592),
  (39908825206408614413446073080641699840, vec24 0 0 0 1 0 1 0 0 0 (-1) 0 (-1) 0 1 0 (-1) 1 (-1) 0 1 0 (-1) 1 (-1)),
  (3499244473108285151851282386378960, vec24 (-1383) (-5) 1752 1063 1040 (-1027) (-1383) (-5) 1752 1063 1040 (-1027) (-369) (-1058) (-369) (-1058) (-13) (-13) 333 (-1734) 333 (-1734) 1401 1401),
  (3386969249372190441096695785746480, vec24 (-135) 187 0 (-161) 232 (-251) (-135) 187 0 (-161) 232 (-251) 135 (-26) 135 (-26) 19 19 277 (-206) 277 (-206) (-71) (-71)),
  (1398799587453425303054476261746524160, vec24 6 0 0 3 (-2) 7 6 0 0 3 (-2) 7 (-6) (-3) (-6) (-3) (-5) (-5) (-4) 5 (-4) 5 (-1) (-1)),
  (77115425369631642591741468439445760, vec24 100 (-309) 100 (-309) 318 318 100 (-309) 100 (-309) 318 318 100 (-309) 100 (-309) 318 318 (-109) (-109) (-109) (-109) (-109) (-109)),
  (16826407455734593626825544062720, vec24 (-3762) 4583 (-3762) 4583 0 0 (-3762) 4583 (-3762) 4583 0 0 (-3762) 4583 (-3762) 4583 0 0 (-821) (-821) (-821) (-821) (-821) (-821)),
  (20661213020526330452753592856790138880, vec24 1 0 1 0 0 0 1 0 1 0 0 0 1 0 1 0 0 0 (-1) (-1) (-1) (-1) (-1) (-1)),
  (3684300671205357924304955974120155, vec24 (-781) 781 1664 (-883) (-1664) 883 (-781) 781 1664 (-883) (-1664) 883 (-883) 102 (-883) 102 781 781 883 (-102) 883 (-102) (-781) (-781)),
  (2571431863363081125763173887445343341165, vec24 1 (-1) 0 (-1) 0 1 1 (-1) 0 (-1) 0 1 (-1) 2 (-1) 2 (-1) (-1) 1 (-2) 1 (-2) 1 1),
  (468921241921807831271488965958080, vec24 (-2766) 4358 (-2577) 3373 (-2577) 189 2766 (-4358) 2577 (-3373) 2577 (-189) 189 (-985) (-189) 985 2766 (-2766) 3373 (-985) (-3373) 985 (-4358) 4358),
  (327280298350632323181116823367680229440, vec24 4 0 (-1) 3 (-1) (-5) (-4) 0 1 (-3) 1 5 (-5) 3 5 (-3) (-4) 4 3 3 (-3) (-3) 0 0),
  (9708117683112772107748925955559680, vec24 842 (-51) (-842) 51 (-842) 842 (-842) 51 842 (-51) 842 (-842) 842 (-51) (-842) 51 (-842) 842 51 (-51) (-51) 51 51 (-51)),
  (6775712780104777503198608628201189738240, vec24 0 1 0 (-1) 0 0 0 (-1) 0 1 0 0 0 1 0 (-1) 0 0 (-1) 1 1 (-1) (-1) 1)
]

lemma cert_A_match (k : Fin 14) :
    accumBlockPairsZ pairsP0 1 cert_A_P0 k + accumBlockPairsZ pairsP2 6 cert_A_P2 k +
      accumBlockPairsZ pairsP4 1 cert_A_P4 k =
      if k = 0 then (2589597676252526263544751903371340177408000 : ℤ) else if k = 1 then (-3531269558526172177561025322779100241920000 : ℤ) else if k = 3 then (1412507823410468871024410129111640096768000 : ℤ) else 0 := by
  fin_cases k <;> decide

theorem four_cell_deg4_turan_5_3_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    0 ≤ (44 : ℝ) * dim ι + ((-60 : ℝ) / 12) * pairSum T + (24 / 24 : ℝ) * hexSum T := by
  have h := even_deg4_cert_sound_pairsZ wordsP0 classP0 pairsP0 wordsP2 classP2 pairsP2 wordsP4 classP4 pairsP4
    pairsP0_valid pairsP2_valid pairsP4_valid T hT
    (symAvgTr_classP0 T hT) (symAvgTr_classP2 T hT) (symAvgTr_classP4 T hT)
    cert_A_P0 cert_A_P2 cert_A_P4 (2589597676252526263544751903371340177408000 : ℤ) (-3531269558526172177561025322779100241920000 : ℤ) (1412507823410468871024410129111640096768000 : ℤ) cert_A_match
  have hD : (0 : ℝ) < (58854492642102869626017088712985004032000 : ℝ) := by norm_num
  have hdiv : 0 ≤ ((2589597676252526263544751903371340177408000 : ℝ) * dim ι + ((-3531269558526172177561025322779100241920000 : ℝ) / 12) * pairSum T + ((1412507823410468871024410129111640096768000 : ℝ) / 24) * hexSum T) / (58854492642102869626017088712985004032000 : ℝ) :=
    div_nonneg (by simpa using h) hD.le
  linarith

theorem four_cell_deg4_turan_5_3 {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    0 ≤ (44 : ℝ) + (-60 : ℝ) * cellPlaqMean4 U + 24 * cellHexMean4 U := by
  have h := four_cell_deg4_turan_5_3_inv (covReflection4 U) (covReflection4_isInv U hU)
  exact cell_linear_from_inv_bound hN U _ _ h

def cert_B_P0 : List (SosTermZ 13) := []

def cert_B_P2 : List (SosTermZ 14) := [
  (1758534508943639227805648669471415737202435, vec14 (-1738) (-1738) 2432 2432 2432 2432 (-869) (-704) (-869) (-704) (-869) (-704) (-869) (-704)),
  (1329202198748026627215153945178696702345, vec14 (-82730) (-82730) 0 0 0 0 (-41365) 84672 (-41365) 84672 (-41365) 84672 (-41365) 84672),
  (92791440673527094090588122233835614632313359220, vec14 2 2 0 0 0 0 1 0 1 0 1 0 1 0),
  (15898720913572232721276347822135624806231680, vec14 0 0 538 (-538) 538 (-538) (-427) 352 (-427) 352 427 (-352) 427 (-352)),
  (1766279229392832408973903382545271468544, vec14 0 0 0 0 0 0 (-20797) 36005 (-20797) 36005 20797 (-36005) 20797 (-36005)),
  (32376604344892567841247136319931998490681070464, vec14 0 0 0 0 0 0 1 0 1 0 (-1) 0 (-1) 0),
  (903031234322409333197495262701537810995845, vec14 9472 (-9472) (-2469) (-2469) 2469 2469 224 (-2491) (-224) 2491 224 (-2491) (-224) 2491),
  (131241587396012709384857986065261555, vec14 0 0 6880679 6880679 (-6880679) (-6880679) (-730400) (-6150279) 730400 6150279 (-730400) (-6150279) 730400 6150279),
  (808453476739811371719018312140738216687289216000, vec14 0 0 0 0 0 0 1 (-1) (-1) 1 1 (-1) (-1) 1),
  (1539632133270335016728401523095613906235475891200, vec14 0 0 0 0 0 0 1 0 (-1) 0 (-1) 0 1 0)
]

def cert_B_P4 : List (SosTermZ 24) := [
  (1362859555005963218511436903777228605889921251840, vec24 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1),
  (18479862355169771131342841614711521357898587016320, vec24 1 0 (-1) 0 (-1) 1 0 1 (-1) 1 (-1) 0 0 (-1) 1 (-1) 1 0 1 (-1) 0 (-1) 0 1),
  (6159954118389923710447613871570507119299529005440, vec24 (-1) 2 (-1) 2 (-1) (-1) 2 (-1) (-1) (-1) (-1) 2 2 (-1) (-1) (-1) (-1) 2 (-1) (-1) 2 (-1) 2 (-1)),
  (443003514165209302053380729661744672972480, vec24 4827 4827 (-2165) 2352 (-2165) 2352 (-4827) (-4827) 2165 (-2352) 2165 (-2352) (-6992) (-2475) 6992 2475 4517 (-4517) (-6992) (-2475) 6992 2475 4517 (-4517)),
  (215965797804580925863566629630245440, vec24 0 0 2051267 (-251409) 2051267 (-251409) 0 0 (-2051267) 251409 (-2051267) 251409 2051267 (-251409) (-2051267) 251409 (-2302676) 2302676 2051267 (-251409) (-2051267) 251409 (-2302676) 2302676),
  (138102629774728606059926959459392059574310517760, vec24 0 0 0 1 0 1 0 0 0 (-1) 0 (-1) 0 1 0 (-1) 1 (-1) 0 1 0 (-1) 1 (-1)),
  (24274371825766985662848712505985123920880, vec24 (-23271) (-197) 29364 17827 17348 (-17263) (-23271) (-197) 29364 17827 17348 (-17263) (-6093) (-17630) (-6093) (-17630) (-85) (-85) 5529 (-29082) 5529 (-29082) 23553 23553),
  (11833843095885121567718250479330640, vec24 6153801 (-1283429) 0 3718615 (-3334696) 7821149 6153801 (-1283429) 0 3718615 (-3334696) 7821149 (-6153801) (-2435186) (-6153801) (-2435186) (-4486453) (-4486453) (-5385963) 5769882 (-5385963) 5769882 (-383919) (-383919)),
  (46034209924909535353308986486464019858103505920, vec24 0 2 0 (-1) 2 (-1) 0 2 0 (-1) 2 (-1) 0 (-1) 0 (-1) (-1) (-1) 2 (-1) 2 (-1) (-1) (-1)),
  (531142067281536339049098058141391340396960, vec24 (-1807) 5368 (-1807) 5368 (-5199) (-5199) (-1807) 5368 (-1807) 5368 (-5199) (-5199) (-1807) 5368 (-1807) 5368 (-5199) (-5199) 1638 1638 1638 1638 1638 1638),
  (324754446314311444287163926644319840, vec24 (-451505) 0 (-451505) 0 1635519 1635519 (-451505) 0 (-451505) 0 1635519 1635519 (-451505) 0 (-451505) 0 1635519 1635519 (-1184014) (-1184014) (-1184014) (-1184014) (-1184014) (-1184014)),
  (115472159834327094770010088275501037434933381120, vec24 1 0 1 0 0 0 1 0 1 0 0 0 1 0 1 0 0 0 (-1) (-1) (-1) (-1) (-1) (-1)),
  (11305623670791734975137221657508074588419280, vec24 (-637) 637 1324 (-687) (-1324) 687 (-637) 637 1324 (-687) (-1324) 687 (-687) 50 (-687) 50 637 637 687 (-50) 687 (-50) (-637) (-637)),
  (4917618433707951753870412441587944711799322640880, vec24 1 (-1) 0 (-1) 0 1 1 (-1) 0 (-1) 0 1 (-1) 2 (-1) 2 (-1) (-1) 1 (-2) 1 (-2) 1 1),
  (1474888731907405370684962210517360405465280, vec24 3383 (-2105) 733 (-94) 733 (-2650) (-3383) 2105 (-733) 94 (-733) 2650 (-2650) 2011 2650 (-2011) (-3383) 3383 (-94) 2011 94 (-2011) 2105 (-2105)),
  (641533826606496021492208697670946772925638306880, vec24 0 4 (-3) 5 (-3) (-3) 0 (-4) 3 (-5) 3 3 (-3) 1 3 (-1) 0 0 5 1 (-5) (-1) (-4) 4),
  (30148329788777959933699257753354865569118080, vec24 (-25) 662 25 (-662) 25 (-25) 25 (-662) (-25) 662 (-25) 25 (-25) 662 25 (-662) 25 (-25) (-662) 662 662 (-662) (-662) 662),
  (13113649156554538010321099844234519231464860375680, vec24 1 0 (-1) 0 (-1) 1 (-1) 0 1 0 1 (-1) 1 0 (-1) 0 (-1) 1 0 0 0 0 0 0)
]

lemma cert_B_match (k : Fin 14) :
    accumBlockPairsZ pairsP0 1 cert_B_P0 k + accumBlockPairsZ pairsP2 6 cert_B_P2 k +
      accumBlockPairsZ pairsP4 1 cert_B_P4 k =
      if k = 0 then (4844709112690654185972036792674198424954297470976000 : ℤ) else if k = 1 then (-6651210815727847272266694579773052074937255849984000 : ℤ) else if k = 3 then (2627638840781371761883138599416514399975212187648000 : ℤ) else 0 := by
  fin_cases k <;> decide

theorem four_cell_deg4_turan_27_16_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    0 ≤ (177 / 4 : ℝ) * dim ι + ((-(243 / 4) : ℝ) / 12) * pairSum T + (24 / 24 : ℝ) * hexSum T := by
  have h := even_deg4_cert_sound_pairsZ wordsP0 classP0 pairsP0 wordsP2 classP2 pairsP2 wordsP4 classP4 pairsP4
    pairsP0_valid pairsP2_valid pairsP4_valid T hT
    (symAvgTr_classP0 T hT) (symAvgTr_classP2 T hT) (symAvgTr_classP4 T hT)
    cert_B_P0 cert_B_P2 cert_B_P4 (4844709112690654185972036792674198424954297470976000 : ℤ) (-6651210815727847272266694579773052074937255849984000 : ℤ) (2627638840781371761883138599416514399975212187648000 : ℤ) cert_B_match
  have hD : (0 : ℝ) < (109484951699223823411797441642354766665633841152000 : ℝ) := by norm_num
  have hdiv : 0 ≤ ((4844709112690654185972036792674198424954297470976000 : ℝ) * dim ι + ((-6651210815727847272266694579773052074937255849984000 : ℝ) / 12) * pairSum T + ((2627638840781371761883138599416514399975212187648000 : ℝ) / 24) * hexSum T) / (109484951699223823411797441642354766665633841152000 : ℝ) :=
    div_nonneg (by simpa using h) hD.le
  linarith

theorem four_cell_deg4_turan_27_16 {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    0 ≤ (177 / 4 : ℝ) + (-(243 / 4) : ℝ) * cellPlaqMean4 U + 24 * cellHexMean4 U := by
  have h := four_cell_deg4_turan_27_16_inv (covReflection4 U) (covReflection4_isInv U hU)
  exact cell_linear_from_inv_bound hN U _ _ h

def cert_C1_P0 : List (SosTermZ 13) := [
  (129678668043024151231499305464239958319968767896051278262454312461592531957318185181518795299679957760875600643565385620738209816024152058210035617327840, vec13 0 1 1 1 1 1 1 1 1 1 1 1 1),
  (1414676378651172558889083332337163181672386558866013944681319772308282166807107474707477766905599539209552007020713297680780470720263476998654934007212800, vec13 1 0 0 0 0 0 0 0 0 0 0 0 0),
  (194518002064536226847248958196359937479953151844076917393681468692388797935977277772278192949519936641313400965348078431107314724036228087315053425991760, vec13 0 1 (-1) 0 1 0 (-1) (-1) 0 1 0 (-1) 1),
  (64839334021512075615749652732119979159984383948025639131227156230796265978659092590759397649839978880437800321782692810369104908012076029105017808663920, vec13 0 1 1 (-2) 1 (-2) 1 1 (-2) 1 (-2) 1 1),
  (220343593255658995017239535153569165037316918606239867277849043709391769694829459389481796375507691082306178978728988225007549580124273712004220040, vec13 0 26754 40127 40127 (-26754) (-40127) (-40127) 13373 (-13373) 0 13373 (-13373) 0),
  (315386378426961690268980619007174535115348160960936765389609172373957106243227503573081484942322803046057043913234971276994081008465497810666408307833560000, vec13 0 1 0 0 (-1) 0 0 (-1) 1 0 (-1) 1 0),
  (20029783649397362867090224763455209978167306617627267701619623035475158049299936607974863552598486098692428553356163982214303867669878352445338520, vec13 0 (-53500) 147143 13381 (-53500) 147143 13381 (-93643) (-93643) (-26762) (-66881) (-66881) 133762),
  (28669410498944771968818055222699216794940014486767995724768529615973977247126921964522133222512764494016321993132258398138639483646736011110758391878280000, vec13 0 3 0 2 3 0 2 (-3) (-3) (-4) 1 1 (-2)),
  (293776815322911227725809957125180289747312118182613975072333344195860468075271307264795569061775677442238781392657283942780464402357288785054643360, vec13 0 (-13375) (-13375) 40129 (-13375) (-13375) 40129 (-13375) (-13375) 40129 (-13379) (-13379) (-13379)),
  (105123553266870108445458274555399607686656994981846126116514634136989681628597689417271306256328234093624153779946171035343861784301419843077832043064760000, vec13 0 1 1 0 1 1 0 1 1 0 (-2) (-2) (-2)),
  (79575546299128456437510937443965428969071743936213284388324237192340871882899795452295624388439974080537300394915122994543901478014820581174340037905720, vec13 0 0 1 (-1) 0 1 (-1) (-1) (-1) 2 1 1 (-2)),
  (26525182099709485479170312481321809656357247978737761462774745730780290627633265150765208129479991360179100131638374331514633826004940193724780012635240, vec13 0 2 1 (-3) (-2) (-1) 3 (-1) 1 0 3 (-3) 0),
  (212201456797675883833362499850574477250857983829902091702197965846242325021066121206121665035839930881432801053106994652117070608039521549798240101081920, vec13 0 1 (-1) 0 (-1) 1 0 1 (-1) 0 0 0 0)
]

def cert_C1_P2 : List (SosTermZ 14) := [
  (219797957301794921015517036622180194128012119561559586293239467536746470366382119143904460541085005592185950228508129941361902430156044488299160, vec14 (-1655682) (-1655682) 1915553 1915553 1915553 1915553 (-826098) (-258636) (-826098) (-258636) (-826098) (-258636) (-826098) (-258636)),
  (3874806415327392902070819781437672902752847404745470243763347078252806810970338064248515771087098115202266618113333618287287643667370784, vec14 (-14284464836) (-14284464836) 0 0 0 0 (-7127034648) 14294671605 (-7127034648) 14294671605 (-7127034648) 14294671605 (-7127034648) 14294671605),
  (39675407987315717509969848711649981872422648506080077187106521714977490253367644013893178710244830645784903712018336608328740853685824, vec14 2332247443 2332247443 0 0 0 0 3367404489 0 3367404489 0 3367404489 0 3367404489 0),
  (1205285509314105639743530044630388099831230648651546989107206377691639233268144549295932212135056573223234544384092082029700881713496348260691457274673760, vec14 1 1 0 0 0 0 0 0 0 0 0 0 0 0),
  (34190747743889514667659593298945359185817540575841404308809932625393517179212767660176860182366578190486079055991717364674702018567852789023949487800, vec14 0 0 (-2575) 2575 (-2575) 2575 2586 (-2576) 2586 (-2576) (-2586) 2576 (-2586) 2576),
  (21494304114421828071431066133425133726392130814932465140531064059762487902936867856880775816366701650769881320900595647435553950179035835278240, vec14 0 0 181793 (-181793) 181793 (-181793) 0 75971 0 75971 0 (-75971) 0 (-75971)),
  (438395104937006204337662995684296684125660394518621725738075767395335943663982183719237322451735171986405865732556645824469914898526011625385233427025280, vec14 0 0 0 0 0 0 0 1 0 1 0 (-1) 0 (-1)),
  (69177599650813918044133342934210167163117829256349850986278663794688789335464758527538384839921111633177636246044644560016883719851396826914478590, vec14 255624 (-255624) (-60565) (-60565) 60565 60565 10338 (-60548) (-10338) 60548 10338 (-60548) (-10338) 60548),
  (391829351713707410252544533308074123479533367818274699338156779014241992055070400790774250794525268853667966967865960681595516361247438010, vec14 0 0 (-464537717) (-464537717) 464537717 464537717 1059301954 (-464013156) (-1059301954) 464013156 1059301954 (-464013156) (-1059301954) 464013156),
  (2244579096711723592244063684744302822044181949372920865996365106211958742789152170995191535867955805130652327446828422623825297120, vec14 0 0 (-9883147265710) (-9883147265710) 9883147265710 9883147265710 0 9916334410531 0 (-9916334410531) 0 9916334410531 0 (-9916334410531)),
  (830457919450820850375135717479462815629218474099253237845888970234789063143549432957501393759028887553663042930831954028951287271265069810280639423307680, vec14 0 0 1 1 (-1) (-1) 0 0 0 0 0 0 0 0),
  (803793396960893499368797347918842716859310544810235195841658961538796685685856519720157822105454283641790913079950737318625267454695157385599394322280, vec14 0 0 1 (-1) (-1) 1 22 0 (-22) 0 (-22) 0 22 0),
  (16277217114929548502350016664516928745771403153209910509839898778668057586056651169368241590584617389949493496146345034448634963593555428360811120, vec14 0 0 4703 (-4703) (-4703) 4703 0 462 0 (-462) 0 (-462) 0 462),
  (314827910866634803199508152818920564537074544370219401414434681414449462648200905956987862595699153247968821889869031508642751470890019479846315182925600, vec14 0 0 0 0 0 0 0 1 0 (-1) 0 (-1) 0 1)
]

def cert_C1_P4 : List (SosTermZ 24) := [
  (75213627464954007714269597169259175825581885379709741392223501227723668535244547405280901273814375501307848373267923660028161693294008193761820658050147200, vec24 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1),
  (70733818932558627944454166616858159083619327943300697234065988615414108340355373735373888345279976960477600351035664884039023536013173849932746700360640, vec24 1 (-1) (-1) 1 1 (-1) (-1) 1 1 (-1) (-1) 1 1 (-1) (-1) 1 1 (-1) (-1) 1 1 (-1) (-1) 1),
  (292177432267727260481363145485427684862033144190228083679204552878302911043551103445689607030715500555481388691223439370317992895317374592852083920, vec24 60523 21 (-60523) (-21) (-60502) 60502 21 60523 (-60502) 60502 (-60523) (-21) (-21) (-60523) 60502 (-60502) 60523 21 60502 (-60502) (-21) (-60523) 21 60523),
  (123655332884347531180922510432342704787309667284188329574712950869155358011851698000284755487539414145090833321899584010305980953156219275186858956622400, vec24 0 1 0 (-1) 1 (-1) 1 0 1 (-1) 0 (-1) (-1) 0 (-1) 1 0 1 (-1) 1 (-1) 0 1 0),
  (608896650109141202890782997411129467557273722215054655996408526808032803927058358429693479271945755432493856708568897968092745077897839062426801200, vec24 (-24191) 48403 (-24191) 48403 (-24212) (-24212) 48403 (-24191) (-24212) (-24212) (-24191) 48403 48403 (-24191) (-24212) (-24212) (-24191) 48403 (-24212) (-24212) 48403 (-24191) 48403 (-24191)),
  (92771006493308666359477384859161756773452178497707955343888006017650431580083469843661354747090237741090418013032190439300236165872452441280097489391040, vec24 1 0 1 0 (-1) (-1) 0 1 (-1) (-1) 1 0 0 1 (-1) (-1) 1 0 (-1) (-1) 0 1 0 1),
  (148505616019514066529893023398623902137331048958859672045722875758788732280970501476733112351103448554867480329864256617704288723196055145312125660, vec24 59538 59538 (-29513) 29719 (-29513) 29719 (-59538) (-59538) 29513 (-29719) 29513 (-29719) (-89051) (-29819) 89051 29819 59232 (-59232) (-89051) (-29819) 89051 29819 59232 (-59232)),
  (63308292057822825561724965671417196157196025736238927135859093331134493819669207063460267279250393607028310452918212879917147595333377020220, vec24 0 0 2345753 340259 2345753 340259 0 0 (-2345753) (-340259) (-2345753) (-340259) 2345753 340259 (-2345753) (-340259) (-2005494) 2005494 2345753 340259 (-2345753) (-340259) (-2005494) 2005494),
  (120504190110148646061212145895916553507020702914806875767234347282880632897753428247159237301209443179788285867967075103998997969438681124683326040475840, vec24 0 0 0 1 0 1 0 0 0 (-1) 0 (-1) 0 1 0 (-1) 1 (-1) 0 1 0 (-1) 1 (-1)),
  (7946770068253219199974807932551277558133032055818377318972845670374821518007891036304194017143332191936053621122287243436322714245978840233353320, vec24 (-295979) (-261) 370873 223014 222023 (-221554) (-295979) (-261) 370873 223014 222023 (-221554) (-74894) (-222753) (-74894) (-222753) (-469) (-469) 73434 (-370143) 73434 (-370143) 296709 296709),
  (370608149718888788826888337787239656011076316279643963325233645439544400323221958000174420654115130625596618321849087531686361306903665640, vec24 5083287 21442513 0 (-8179613) 19748084 (-4790755) 5083287 21442513 0 (-8179613) 19748084 (-4790755) (-5083287) (-13262900) (-5083287) (-13262900) (-14957329) (-14957329) 18053655 (-6485184) 18053655 (-6485184) (-11568471) (-11568471)),
  (4394277627556240212205639871778460903638087801315032015318000457655609882134676371982122965671420368923454555593077644808251742442761482982728223279680, vec24 6 0 0 3 (-2) 7 6 0 0 3 (-2) 7 (-6) (-3) (-6) (-3) (-5) (-5) (-4) 5 (-4) 5 (-1) (-1)),
  (176391803903598537531930271560528471246220306887962956065440715343024279908318554765972130814854657211592902691832662227905515994885771338771550160, vec24 22147 (-66611) 22147 (-66611) 66834 66834 22147 (-66611) 22147 (-66611) 66834 66834 22147 (-66611) 22147 (-66611) 66834 66834 (-22370) (-22370) (-22370) (-22370) (-22370) (-22370)),
  (124165454568465251789487731447016034028983356472047013355052069093137765937467086365853287063494615524354455833571606622117201019334368566640, vec24 (-861907) 1420619 (-861907) 1420619 0 0 (-861907) 1420619 (-861907) 1420619 0 0 (-861907) 1420619 (-861907) 1420619 0 0 (-558712) (-558712) (-558712) (-558712) (-558712) (-558712)),
  (132652534077727862264748242313988452985989128647215039477681804829143302209250004198197415998248629631317010842757685359424758495559421427921812538254720, vec24 1 0 1 0 0 0 1 0 1 0 0 0 1 0 1 0 0 0 (-1) (-1) (-1) (-1) (-1) (-1)),
  (54815760584813473692067345904855392069711628670435570922685500697008434909977257868441441318049071104344726525765554098319753637664503383415850920, vec24 (-75271) 75271 161299 (-86168) (-161299) 86168 (-75271) 75271 161299 (-86168) (-161299) 86168 (-86028) 10897 (-86028) 10897 75131 75131 86028 (-10897) 86028 (-10897) (-75131) (-75131)),
  (8445535065191076345762967691656838244991695009695104910718917933805032646466887142086148964263183207657196934677619136463633359649686344, vec24 (-6477080083) 6477080083 0 6490501805 0 (-6490501805) (-6477080083) 6477080083 0 6490501805 0 (-6490501805) 6477080083 (-12967581888) 6477080083 (-12967581888) 6490501805 6490501805 (-6477080083) 12967581888 (-6477080083) 12967581888 (-6490501805) (-6490501805)),
  (315706395462899893670973843311866450212083060199550621833028360989758016470202075958525085647530640616270522942991067736705234196609655401628090915589184, vec24 1 (-1) 0 0 0 0 1 (-1) 0 0 0 0 (-1) 1 (-1) 1 0 0 1 (-1) 1 (-1) 0 0),
  (7015606966763174698171038525222900279976272197528979074928745655320713692633958200960836156611074177977281526278358946805172397870375270565116820, vec24 (-269254) 420098 (-247313) 322735 (-247909) 21643 269254 (-420098) 247313 (-322735) 247909 (-21643) 21941 (-97363) (-21941) 97363 269552 (-269552) 323033 (-96767) (-323033) 96767 (-419800) 419800),
  (4331093652241690319700104081481960316464982131082610242953434832849394799983074575558513379281160871058398796216422514173669796971460565, vec24 12958587424 0 (-3245239603) 9724533315 (-3237782607) (-16200098529) (-12958587424) 0 3245239603 (-9724533315) 3237782607 16200098529 (-16203827027) 9724533315 16203827027 (-9724533315) (-12962315922) 12962315922 9720804817 9717076319 (-9720804817) (-9717076319) (-3728498) 3728498),
  (26354376221168538202416187032025901223471548537962864451947523546429304500263231555182843843853275025921402227801150564201631345262830365122044493943855, vec24 0 0 3 (-3) (-1) 1 0 0 (-3) 3 1 (-1) 3 (-3) (-3) 3 2 (-2) (-1) 1 1 (-1) 2 (-2)),
  (145953669861995551149024758201807059962238003151464817086090040722474183174770493354491425133462043283311049107437529680332754617964092032578836520, vec24 80772 (-5444) (-80772) 5444 (-80693) 80693 (-80772) 5444 80772 (-5444) 80693 (-80693) 80772 (-5444) (-80772) 5444 (-80693) 80693 5523 (-5523) (-5523) 5523 5523 (-5523)),
  (1441674862472682311633040617578296292795567623080110848586541527388988308172764552502732910302981920158384562961760344958613645812403617440, vec24 0 809911714 0 (-809911714) (-562127) 562127 0 (-809911714) 0 809911714 562127 (-562127) 0 809911714 0 (-809911714) (-562127) 562127 (-810473841) 810473841 810473841 (-810473841) (-810473841) 810473841),
  (210835009769348305619329496256207209787772388303702915615580188371434436002105852441462750750826200207371217822409204513613050762102642920976355951550840, vec24 0 0 0 0 1 (-1) 0 0 0 0 (-1) 1 0 0 0 0 1 (-1) 1 (-1) (-1) 1 1 (-1))
]

lemma cert_C1_match (k : Fin 14) :
    accumBlockPairsZ pairsP0 1 cert_C1_P0 k + accumBlockPairsZ pairsP2 6 cert_C1_P2 k +
      accumBlockPairsZ pairsP4 1 cert_C1_P4 k =
      if k = 0 then (319312668324121806149250237870388261006052966144043147513783605749583689079318544291116410244406753135870310156103858619376163391145184808267827961628032000000 : ℤ) else if k = 1 then (-445623059275119356050061249686206402226801766042794392574615728277108882544238854532855496575263854851008882211524688769445848276882995254576304212272032000000 : ℤ) else if k = 3 then (169761165438140707066689999880459581800686387063921673361758372676993860016852896964897332028671944705146240842485595721693656486431617239838592080865536000000 : ℤ) else 0 := by
  fin_cases k <;> decide

theorem four_cell_deg4_su3_sharp_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    0 ≤ (316 / 7 : ℝ) * dim ι + ((-63 : ℝ) / 12) * pairSum T + (24 / 24 : ℝ) * hexSum T := by
  have h := even_deg4_cert_sound_pairsZ wordsP0 classP0 pairsP0 wordsP2 classP2 pairsP2 wordsP4 classP4 pairsP4
    pairsP0_valid pairsP2_valid pairsP4_valid T hT
    (symAvgTr_classP0 T hT) (symAvgTr_classP2 T hT) (symAvgTr_classP4 T hT)
    cert_C1_P0 cert_C1_P2 cert_C1_P4 (319312668324121806149250237870388261006052966144043147513783605749583689079318544291116410244406753135870310156103858619376163391145184808267827961628032000000 : ℤ) (-445623059275119356050061249686206402226801766042794392574615728277108882544238854532855496575263854851008882211524688769445848276882995254576304212272032000000 : ℤ) (169761165438140707066689999880459581800686387063921673361758372676993860016852896964897332028671944705146240842485595721693656486431617239838592080865536000000 : ℤ) cert_C1_match
  have hD : (0 : ℝ) < (7073381893255862794445416661685815908361932794330069723406598861541410834035537373537388834527997696047760035103566488403902353601317384993274670036064000000 : ℝ) := by norm_num
  have hdiv : 0 ≤ ((319312668324121806149250237870388261006052966144043147513783605749583689079318544291116410244406753135870310156103858619376163391145184808267827961628032000000 : ℝ) * dim ι + ((-445623059275119356050061249686206402226801766042794392574615728277108882544238854532855496575263854851008882211524688769445848276882995254576304212272032000000 : ℝ) / 12) * pairSum T + ((169761165438140707066689999880459581800686387063921673361758372676993860016852896964897332028671944705146240842485595721693656486431617239838592080865536000000 : ℝ) / 24) * hexSum T) / (7073381893255862794445416661685815908361932794330069723406598861541410834035537373537388834527997696047760035103566488403902353601317384993274670036064000000 : ℝ) :=
    div_nonneg (by simpa using h) hD.le
  linarith

theorem four_cell_deg4_su3_sharp {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    0 ≤ (316 / 7 : ℝ) + (-63 : ℝ) * cellPlaqMean4 U + 24 * cellHexMean4 U := by
  have h := four_cell_deg4_su3_sharp_inv (covReflection4 U) (covReflection4_isInv U hU)
  exact cell_linear_from_inv_bound hN U _ _ h

/-! ### Main Corollaries: Linear Envelope Forms & End-to-End Matrix-Level 4D `SU(3)` Floor -/

/-- Theorem 1(a) (`α = 5/3`): `Sh_bar(C) - (5/3)*Sf_bar(C) ≤ 4/3` (sum over 8 3-cells `≤ 32/3`). -/
theorem four_cell_deg4_envelope_5_3 {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    cellShBar4 U - (5 / 3 : ℝ) * cellSfBar4 U ≤ 4 / 3 ∧
    8 * (cellShBar4 U - (5 / 3 : ℝ) * cellSfBar4 U) ≤ 32 / 3 := by
  have h := four_cell_deg4_turan_5_3 hN U hU
  unfold cellSfBar4 cellShBar4
  constructor <;> linarith

/-- Theorem 1(a) (`α = 27/16`): `Sh_bar(C) ≤ 91/8 - (81/8)*m_C` and
    `8 * (Sh_bar(C) - (27/16)*Sf_bar(C)) ≤ 10`, sharp at the 4D Turán crystal! -/
theorem four_cell_deg4_envelope_27_16 {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    cellShBar4 U ≤ 91 / 8 - (81 / 8 : ℝ) * cellPlaqMean4 U ∧
    8 * (cellShBar4 U - (27 / 16 : ℝ) * cellSfBar4 U) ≤ 10 := by
  have h := four_cell_deg4_turan_27_16 hN U hU
  unfold cellSfBar4 cellShBar4
  constructor <;> linarith

/-- Theorem 1(c) (`CERT_C1`): `Sh_bar(C) ≤ 242/21 - (21/2)*m_C` for EVERY `U(N)` 4-cell field! -/
theorem four_cell_deg4_envelope_su3_sharp {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    cellShBar4 U ≤ 242 / 21 - (21 / 2 : ℝ) * cellPlaqMean4 U := by
  have h := four_cell_deg4_su3_sharp hN U hU
  unfold cellShBar4
  linarith

/-- **End-to-End Matrix-Level 4D QCD `SU(3)` Floor (`> -10.33`):**
    Combines the kernel-verified matrix-level degree-4 certificate `CERT_C1` directly with
    `su3_4d_new_record_floor` (from `OddRank4DSU3.lean`) for EVERY unitary 4-cell gauge field `U`
    obeying `cellPlaqMean4 U ∈ [-1, 1]` and `cellShBar4 U ≤ 6` (guaranteed for every `SU(3)` field
    by `su3_trace_lower_bound`)! -/
theorem four_cell_su3_new_record_floor {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1)
    (hm_lo : -1 ≤ cellPlaqMean4 U) (hm_hi : cellPlaqMean4 U ≤ 1)
    (hcap : cellShBar4 U ≤ 6) (Pstar : ℝ) (hP : 0 ≤ Pstar) :
    -(885923656 : ℝ) / 85766121 ≤
      4 * (4 * (1 - cellPlaqMean4 U ^ 3) - cellShBar4 U) + Pstar :=
  su3_4d_new_record_floor (cellPlaqMean4 U) (cellShBar4 U) Pstar hm_lo hm_hi hcap
    (four_cell_deg4_envelope_su3_sharp hN U hU) hP

end Envelope7
