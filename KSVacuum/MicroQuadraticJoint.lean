import KSVacuum.MicroQuadraticRate

/-!
# Differentiating the path of accelerations
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

set_option maxHeartbeats 180000

private theorem smooth_transfer {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (j : E →L[ℝ] F) (q : F →L[ℝ] E) (f : F → F → F)
    (a : ContDiff ℂ ω (fun p : F × F => f p.1 p.2)) :
    ContDiff ℝ ω (fun u : E × E => q (f (j u.1) (j u.2))) :=
  q.contDiff.comp ((a.restrict_scalars ℝ).comp
    ((j.contDiff.comp contDiff_fst).prodMk (j.contDiff.comp contDiff_snd)))


attribute [local irreducible] force

private theorem force_joint (ν : Weight N M) :
    ContDiff ℂ ω (fun u : Path N M × Path N M => force ν u.1 u.2) :=
  force_smooth (P := Path N M × Path N M) (ν := fun _ => ν)
    (p := Prod.fst) (v := Prod.snd) contDiff_const contDiff_fst contDiff_snd

theorem acceleration_joint (ν : Charges N M) :
    ContDiff ℝ ω (fun u : RealPath N M × RealPath N M => realForce ν u.1 u.2) := by
  unfold realForce
  exact smooth_transfer (E := RealPath N M) (F := Path N M) (post liftField)
    (post dropField) (force (weights ν)) (force_joint _)

variable {f g : ℝ → RealPath N M} {F G : RealPath N M}

theorem force_variation (ν : Charges N M) (d : HasDerivAt f F 0) (b : HasDerivAt g G 0) :
    ∃ Z, HasDerivAt (fun x => realForce ν (f x) (g x)) Z 0 := by
  have m := (acceleration_joint ν).differentiable (by simp) (f 0,g 0)
  have u := m.hasFDerivAt.comp_hasDerivAt 0 (d.prodMk b)
  exact ⟨_,u⟩

end KSVacuum.Physical.MicroEuler
