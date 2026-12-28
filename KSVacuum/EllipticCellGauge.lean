import KSVacuum.EllipticExactField

/-!
# Each assigned matrix kills all periodic gradient inputs
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)

theorem exact_lift_energy (u : Fin T → Nodes m) :
    energy k c (lifted h p' hc e (exactField 1 u)) = 0 := by
  apply le_antisymm _ (energy_nonneg hc ..)
  exact ((lifted_minimizes h p' hc e (exactField 1 u)).2 _ (exact_reads h p' u)).trans_eq
    (exact_energy ..)

theorem zero_pairing (hc : 0 < c) (q : energy k c W = 0) (Z : Finset (Site N))
    (d : Fin T) (S : Fin T → Slice N) : cellLinear k c Z d S W = 0 := by
  have r : energy k c (W-0) = 0 := by rw [sub_zero,q]
  rw [(same_of_zero hc r).pair Z d S,map_zero]

theorem assigned_gradient (x : Site m) (u : Fin T → Nodes m) :
    (assigned h p' hc e T x).mulVec (coefficients (exactField 1 u)) = 0 := by
  funext s
  rw [assigned_action]
  exact zero_pairing hc (exact_lift_energy h p' hc e u) _ _ _

theorem assigned_gauge (x : Site m) (u : Fin T → Nodes m) :
    (assigned h p' hc e T x).mulVec (coefficients (Y+exactField 1 u)) =
      (assigned h p' hc e T x).mulVec (coefficients Y) := by
  have r : coefficients (Y+exactField 1 u) = coefficients Y + coefficients (exactField 1 u) := rfl
  rw [r,Matrix.mulVec_add,assigned_gradient,add_zero]

omit [NeZero N] in
theorem gradient_shift (k : ℕ) (u : Fin T → Nodes N) (t : Fin T) :
    shifted (exactField k u) t = exactField k (fun s => u (s+t)) := by
  funext s
  simp only [shifted,exactField,add_right_comm s t 1]

theorem lifted_gauge (u : Fin T → Nodes m) :
    SameCurvature k c (lifted h p' hc e (Y+exactField 1 u)) (lifted h p' hc e Y) := by
  have a : lifted h p' hc e (Y+exactField 1 u) =
      lifted h p' hc e Y + lifted h p' hc e (exactField 1 u) := by
    simp only [lifted,Pi.add_apply,PiLp.add_apply,add_smul,sum_add_distrib]
  apply same_of_zero hc
  rw [a,add_sub_cancel_left,exact_lift_energy]

theorem assigned_invariant (u : Fin T → Nodes m) (x : Site m) (t : Fin T) :
    assignedValue h p' hc e (Y+exactField 1 u) x t = assignedValue h p' hc e Y x t := by
  have a := assigned_value h p' hc e (Y+exactField 1 u) x (-t)
  have b := assigned_value h p' hc e Y x (-t)
  rw [neg_neg] at a b
  rw [a,b]
  exact (lifted_gauge h p' hc e Y u).local_energy _ _

end KSVacuum.Uneven.Slab.Elliptic
