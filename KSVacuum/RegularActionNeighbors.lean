import KSVacuum.RegularActionContraction
import KSVacuum.RegularActionTrace
import KSVacuum.RectTreeHood

/-!
# Summing the nonlinear trace and changing the root with exact multiplicities
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}
open Folding
variable [NeZero N] [NeZero M] [NeZero T]
variable {X Y : ℕ} {B β : ℝ} (p : g.Repeats N X) (q : f.Repeats M Y)
  (j : CompleteGrid g f c B β) (hc : 0 < c) (s : Assignment D γ J K)
  (l : 0 < γ) (k₀ : 0 ≤ K) (b : Curvature U δ) (m : δ < Chart.width / 4)

def form (D : Responses g f c) (U : Edge N M T → GroupQ) (v : Energy.Lattice) :=
  ∑ a, D.value v (datum v U a)

def patches (D : Responses g f c) (U : Edge N M T → GroupQ) (v : Energy.Lattice) :=
  ∑ t ∈ hood v, form D U (v.1,t)

theorem hood_card (v : Energy.Lattice) : (hood v).card = 225 := by
  have e := hood_translate v (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,hood_size] at e
  exact_mod_cast e

omit [NeZero N] [NeZero M] [NeZero T] in
theorem form_nonneg (a : Assignment D γ J K) : 0 ≤ form D U v :=
  sum_nonneg fun _ _ => a.positive v _ (Series.datum_bounded ..)

include p q j hc in
theorem patches_total :
    ∑ x : Vert N M T, patches D U (root x) = 225 * classicalPart D U := by
  have h (v : Energy.Lattice) : form D U v = form D U (root (project N M T v)) :=
    sum_congr rfl fun a _ => value_datum v a p q j hc U
  unfold patches
  simp only [hood_translate _ (form D U)]
  have w := hood_sum (fun x : Vert N M T => form D U (root x))
  rw [classicalPart,Finset.sum_comm (f := fun a x => D.value (root x) (datum (root x) U a))]
  exact Eq.trans (sum_congr rfl (fun x _ => sum_congr rfl fun t _ => h (root x + (0,t)))) w

include s l k₀ b m in
theorem local_estimate :
    squares U (project N M T v) ≤
      54*K * (2 * patches D U v + 1350 * (reserve U v γ δ * J)) := by
  refine (trace_local U v s b m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have t := sum_le_sum (s := hood v) (fun i hi =>
    cell_comparison U v (v.1,i) s l b (neighbors v hi))
  refine t.trans_eq ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,hood_card,nsmul_eq_mul,Nat.cast_ofNat]
  unfold patches form
  ring

theorem reserve_mass (d : 0 < γ) :
    ∑ x : Vert N M T, reserve U (root x) γ δ =
      angleCost γ * δ^2 * (budget (γ/2) * ∑ x, squares U x) := by
  simp only [reserve,root_projects,← Finset.mul_sum,envelope_mass U (half_pos d)]

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
