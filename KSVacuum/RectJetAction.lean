import KSVacuum.RectJetRooted
import KSVacuum.RectJetTransfer
import KSVacuum.RectTensorIdentity

/-!
# Smoothness of the input list including the nonlinear quadratic cover term
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T k d : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {u : E} {W : E → Edge N M T → GroupQ}
  (h : ∀ i, FamilyAt u (fun t => W t i))
  {α γ J R c : ℝ} {P : Coefficient d} {g f : Uneven.AxisMap k} {Y : Responses g f c}
  {H : Entries} (s : Admissible H α R) (p : 0 < α)
  (a : Assignment Y γ J K) (l : 0 < γ)
include h

theorem rooted_smooth (v : Energy.Lattice) (b : Controlled P α R) (p : 0 < α) (n : ℕ) :
    ContDiffAt ℝ n (fun t => evaluate P v (W t)) u := by
  obtain ⟨C,q⟩ := logs n
  obtain ⟨D,_,r⟩ := retract_bound n
  exact transfer h (H := evaluate P v) (rooted (chart_bound (W u) · r) v q p b)

theorem entry_smooth (b : Controlled P α R) (p : 0 < α) (n : ℕ) :
    ContDiffAt ℝ n (fun t => Series.term P (W t)) u :=
  ContDiffAt.sum fun x _ => rooted_smooth h (root x) b p n

include s p in
theorem higher_smooth (n : ℕ) :
    ContDiffAt ℝ n (fun t => higher H (W t)) u := by
  refine ContDiffAt.sum fun d hd => ?_
  obtain ⟨x,y⟩ := Finset.mem_Icc.mp hd
  exact entry_smooth h (s 0 d (by unfold Local.Listed; omega) (by simp; omega)) p n

include s p a l in
theorem classical_smooth (σ : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun t => classicalEnergy Y H σ (W t)) u := by
  simp only [classicalEnergy,← tensor_term a l]
  exact (entry_smooth h (tensor_bound a l) l n).add
    (contDiffAt_const.mul (higher_smooth h s p n))

include s p in
theorem corrections_smooth (z : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun t => corrections H z (W t)) u := by
  refine ContDiffAt.sum fun j hj => contDiffAt_const.mul (ContDiffAt.sum fun d hd => ?_)
  obtain ⟨x,y⟩ := Finset.mem_Icc.mp hj
  obtain ⟨w,r⟩ := Finset.mem_Icc.mp hd
  exact entry_smooth h (s j d (by unfold Local.Listed; omega) (by simp; omega)) p n

include s p a l in
theorem action_smooth (z : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun t => Series.action Y H z (W t)) u :=
  (contDiffAt_const.mul (classical_smooth h s p a l 1 n)).add (corrections_smooth h s p z n)

end KSVacuum.Haar.Forest.Rect.Jets
