import KSVacuum.RectHessianDecay
import KSVacuum.HessianChartDiameter

/-!
# Summing fine roots uniformly at every parent cell
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (w : Window k) (q : Bounds w r C)
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
variable (j : Fin r → P.Scalar) (i : Fin r) (L : ℕ)

abbrev Offset (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1)

def identify (x : Vert N M T) : Vert n m l × Offset k :=
  (P.parentCell x,
   ⟨P.east.coord x.1,(P.east.below _).trans_le (P.east.limits _).2⟩,
   ⟨P.north.coord x.2.1,(P.north.below _).trans_le (P.north.limits _).2⟩,
   ⟨P.time.coord x.2.2,(P.time.below _).trans_le (P.time.limits _).2⟩)

theorem identify_injective : Function.Injective P.identify := by
  let f := fun z : Vert n m l × Offset k => (P.decode z.1
    (z.2.1,z.2.2.1,z.2.2.2,0)).1
  have t : Function.LeftInverse f P.identify := by
    intro y
    simp [f,decode,identify,parentCell,Partition.reconstruct]
  exact t.injective

theorem cell_sum (F : Vert n m l → ℝ) (e : ∀ v, 0 ≤ F v) :
    ∑ x, F (P.parentCell x) ≤ ((k:ℝ)+1)^3 * ∑ v, F v := by
  refine (sum_le_sum_of_injOn (g := fun z : Vert n m l × Offset k => F z.1)
    (t := univ) P.identify P.identify_injective.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun z _ _ => e z.1)).trans_eq ?_
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Offset,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_sum]
  ring

def cellCost (k : ℕ) (α : ℝ) := ((k:ℝ)+1)^3 * price 8 (2*α) 3

include p in
theorem root_sum (a : P.Scalar) :
    ∑ x, Real.exp (-α*P.siteDist (P.parentCell x) a) ≤ cellCost k α := by
  refine (P.cell_sum (fun v => Real.exp (-α*P.siteDist v a)) (fun _ => by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := (Grid.torus_volume n m l).growth.shell (by norm_num) (show 0 < 2*α by positivity)
    (P.location a)
  rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at e
  refine le_trans (le_of_eq (sum_congr rfl ?_)) e
  intro z _
  rw [siteDist,Grid.d,Grid.sym]

theorem diameter_radius : diameter P.scalarGrid j ≤ 2 * P.labelRadius v j := by
  apply diameter_le
  intro a b
  rw [two_mul]
  exact (P.triangle v _ _).trans (Nat.add_le_add (P.radius_member v j a) (P.radius_member v j b))

end KSVacuum.Haar.Forest.Rect.Mesh
