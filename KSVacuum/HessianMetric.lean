import KSVacuum.InverseDecay
import KSVacuum.CompressionLoss
import Mathlib.Analysis.Matrix.Order

/-!
# Local matrices on finite grids with an integer pseudometric

Several independent coordinates can occupy the same cell.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

abbrev Mat (I : Type) := _root_.Matrix I I ℝ
variable {H K : Mat I}

structure Grid (I : Type) where
  dist : I → I → ℕ
  self : ∀ i, dist i i = 0
  sym : ∀ i j, dist i j = dist j i
  triangle : ∀ i j k, dist i k ≤ dist i j + dist j k

variable {G : Grid I}

def Grid.d (G : Grid I) (i j : I) : ℝ := G.dist i j

omit [Fintype I] in
theorem Grid.zero (G : Grid I) (i : I) : G.d i i = 0 := by simp [d,self]

omit [Fintype I] in
theorem Grid.nonneg (G : Grid I) (i j : I) : 0 ≤ G.d i j := Nat.cast_nonneg _

omit [Fintype I] in
theorem Grid.tri (G : Grid I) (i j k : I) : G.d i k ≤ G.d i j + G.d j k := by
  unfold d
  exact_mod_cast G.triangle i j k

omit [Fintype I] in
theorem Grid.flip (G : Grid I) (i j : I) : G.d i j = G.d j i := by rw [d,d,sym]

omit [Fintype I] in
theorem Grid.lip (G : Grid I) (i j k : I) : |G.d i j - G.d i k| ≤ G.d j k := by
  rw [abs_le]
  constructor
  · linarith [G.tri i j k]
  linarith [G.tri i k j,G.flip k j]

def Grid.Growth (G : Grid I) (V : ℝ) (k : ℕ) :=
  ∀ i n, ((univ.filter (fun j => G.dist i j = n)).card:ℝ) ≤ V*(1+(n:ℝ))^k

def Grid.Rows (G : Grid I) (α M : ℝ) (H : Mat I) :=
  ∀ i, ∑ j, exp (α*G.d i j) * |H i j| ≤ M

def Grid.Bound (G : Grid I) (α M : ℝ) (H : Mat I) :=
  G.Rows α M H ∧ G.Rows α M Hᵀ

theorem Grid.Bound.schur (h : G.Bound α M H) :
    Schur (fun i j => exp (α*G.d i j)*H i j) M := by
  constructor
  · intro i
    simpa only [abs_mul,abs_of_pos (exp_pos _)] using h.1 i
  intro j
  simp only [abs_mul,abs_of_pos (exp_pos _),G.flip _ j]
  exact h.2 j

theorem Grid.Bound.lower (h : G.Bound α M H) (ha : η ≤ α) : G.Bound η M H := by
  have e {K : Mat I} (u : G.Rows α M K) : G.Rows η M K := by
    intro i
    apply le_trans _ (u i)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (G.nonneg i j))) (abs_nonneg _)
  exact ⟨e h.1,e h.2⟩

end KSVacuum.Hessian
