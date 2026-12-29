import KSVacuum.RectTensorSlots

/-!
# Actual monomials of the smooth cutoff coordinates and a summable envelope
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}

def component (v : Energy.Lattice) (V : Edge N M T → GroupQ) (s : Slot) :=
  chi (project N M T v) (displace v (origin s.1)) s.1.2.1 V s.2

def monomial (v : Energy.Lattice) (V : Edge N M T → GroupQ) (I : Slots d) : ℝ :=
  ∏ i, component v V (I i)

def cost (α : ℝ) (d : ℕ) := (2*logCost)^d * (d.factorial / α^d : ℝ)

theorem cost_pos (p : 0 < α) : 0 < cost α d := by
  have := logCost_pos
  unfold cost
  positivity

omit [NeZero N] [NeZero M] [NeZero T]

theorem full_curvature (V : Edge N M T → GroupQ) : Curvature V 2 :=
  ⟨by norm_num,fun _ _ _ => dist_max _ _⟩

theorem component_le (p : Curvature V δ) (i : Fin d) :
    |component v V (I i)| ≤ logCost * (2*reach v I*δ) := by
  rw [component,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (path _ _ _ _ (within v I i).1
    (fun y _ i j => p.face y i j) p.nonneg)

theorem monomial_bound (p : Curvature V δ) (e : 0 < α) :
    |monomial v V I| ≤ cost α d * δ^d * weight α v I := by
  have w := p.nonneg
  have b := logCost_pos
  rw [monomial,Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin d, logCost * (2*reach v I*δ) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => component_le v I p i)
    _ = (2*logCost)^d * δ^d * (reach v I:ℝ)^d := by
      rw [prod_const,card_univ,Fintype.card_fin,← mul_pow,← mul_pow]
      ring
    _ ≤ (2*logCost)^d * δ^d * ((d.factorial / α^d) * Real.exp (α * reach v I)) :=
      mul_le_mul_of_nonneg_left (polynomial_exp e _ (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by unfold cost weight; ring

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
