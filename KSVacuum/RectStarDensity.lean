import KSVacuum.RectStarPatch

/-!
# Continuity of the reciprocal determinant on the chosen branch
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

theorem Good.jac_smooth {C : Coeff k} (h : Good C 0) : ContDiffAt ℝ ω jac C := by
  have w : ContDiffAt ℝ ω derivative C :=
    h.smooth.fderiv (g := fun _ => 0) contDiffAt_const (by simp)
  exact contDiff_det w

theorem Good.jac_cont {C : Coeff k} (h : Good C 0) : ContinuousAt jac C :=
  h.jac_smooth.continuousAt

def factorOn (L : Patch k) (C : Coeff k) := |jac (recenter C (L.solve C))|⁻¹

theorem factorOn_smooth (L : Patch k) (u : ‖C-1‖ ≤ L.free) : ContDiffAt ℝ ω (factorOn L) C := by
  have m := (L.bound C u).le.trans (half_le_self L.positive.le)
  have h : Good (recenter C (L.solve C)) 0 := (L.moving _ _ u m).self_of_nhds
  have t : ContDiffAt ℝ ω (fun D => recenter D (L.solve D)) C :=
    recenter_smooth.contDiffAt.comp C (f := fun D => (D,L.solve D))
      (contDiffAt_id.prodMk (L.smooth _ u))
  have g : ContDiffAt ℝ ω (fun D => jac (recenter D (L.solve D))) C :=
    h.jac_smooth.comp C (g := jac) (f := fun D => recenter D (L.solve D)) t
  have p := (L.success C u).positive
  apply (g.inv p.ne').congr_of_eventuallyEq
  filter_upwards [g.continuousAt.eventually (lt_mem_nhds p)] with D hD
  exact congrArg Inv.inv (abs_of_pos hD)

theorem factorOn_cont (L : Patch k) (u : ‖C-1‖ ≤ L.free) : ContinuousAt (factorOn L) C :=
  (factorOn_smooth C L u).continuousAt

theorem factorOn_pos (L : Patch k) (u : ‖C-1‖ ≤ L.free) : 0 < factorOn L C :=
  inv_pos.mpr (abs_pos.mpr (L.success C u).positive.ne')

end KSVacuum.Haar.Forest.Rect.StarBlock
