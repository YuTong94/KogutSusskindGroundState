import KSVacuum.RegularActionDegree
import KSVacuum.RegularActionGlobal
import KSVacuum.RegularUpperAction

/-!
# Nonlinear coercivity of the full finite action on regular fields
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y : Energy.Lattice) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}
open Folding
variable [NeZero N] [NeZero M] [NeZero T]
variable {X Y : ℕ} {B β : ℝ} (p : g.Repeats N X) (q : f.Repeats M Y)
  (j : CompleteGrid g f c B β) (hc : 0 < c) (s : Assignment D γ J K)
  (l : 0 < γ) (k₀ : 0 ≤ K) (b : Curvature U δ) (m : δ < Chart.width / 4)
open Series
variable {α z : ℝ} {G : Entries} (u : 0 < α) (e : Series.Admissible G α C)
  (a₀ : 0 < K) (w : δ ≤ 1)

def interactionCost (α C : ℝ) := ∑ d ∈ Icc 3 10, degreeCost α C d

def coefficient (K : ℝ) := strength K / 2

theorem coefficient_pos (h : 0 < K) : 0 < coefficient K := half_pos (strength_pos h)

def Small (α C γ J K δ : ℝ) : Prop :=
  δ < Chart.width / 4 ∧ δ ≤ 1 ∧ frameCost γ J K * δ^2 ≤ 1/2 ∧
    interactionCost α C * δ ≤ coefficient K

include u e b

include w in
theorem higher_bound :
    |higher G U| ≤ interactionCost α C * δ * wilson U := by
  rw [higher,interactionCost,Finset.sum_mul,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨x,y⟩ := mem_Icc.mp hd
  exact degree_absorb U u b (by omega)
    (e 0 d (by unfold Local.Listed; omega) (by simp; omega)) w x

include p q j hc s l a₀

theorem classical_lower (h : Small α C γ J K δ) :
    coefficient K * wilson U ≤ classicalEnergy D G 1 U := by
  have r := quadratic_lower U p q j hc s l b h.1 a₀ h.2.2.1
  have t := (neg_le_abs (higher G U)).trans ((higher_bound U b u e h.2.1).trans
    (mul_le_mul_of_nonneg_right h.2.2.2 (wilson_nonneg U)))
  unfold coefficient at *
  rw [classicalEnergy,one_mul]
  linarith only [r,t]

theorem action_lower (h : Small α C γ J K δ) (g₀ : 0 < z) (g₁ : z ≤ 1) :
    coefficient K * wilson U / z - Mesh.correctionPrice α C * Fintype.card (Vert N M T) ≤
      Series.action D G z U := by
  rw [Series.action,div_eq_inv_mul,sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left (classical_lower U p q j hc s l b u e a₀ h)
    (inv_nonneg.mpr g₀.le)) (neg_le.mpr ((neg_le_abs _).trans (Mesh.corrections_bound u g₀ g₁ e U)))

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
