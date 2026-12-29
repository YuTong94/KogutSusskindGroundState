import KSVacuum.MicroTransportPhysical

/-!
# Preservation of real values by the characteristic integrals
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

theorem pathSum_real {p : C(I,ℂ)} (d : ∀ a : I, 0 < (a:ℝ) → (p a).im = 0) :
    (pathSum p).im = 0 := by
  change Complex.imCLM (∫ t in (0:ℝ)..1, extend p t) = 0
  rw [← Complex.imCLM.intervalIntegral_comp_comm ((extend_cont p).intervalIntegrable _ _)]
  have e : (∫ t in (0:ℝ)..1, Complex.imCLM (extend p t)) = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    let a : I := ⟨t,ht.1.le,ht.2.le⟩
    change (extend p a).im = 0
    rw [extend_val]
    exact d a ht.1
  rw [e]
  simp

theorem RealSource.regularized_real (q : RealSource r f) (h : Tube r s X Y)
    (a : I) (p : 0 < (a:ℝ)) : (regularized r f (stateData X Y s) a).im = 0 := by
  have d := q.along h
  have e := regularized_identity (x := stateData X Y s) h.small h.toNear.domain d a
  rw [← track_start (x := stateData X Y s) h.small h.toNear.domain] at e
  have m := congrArg Complex.im e
  rw [Complex.sub_im,q.along_real h a,q.along_real h 0,sub_zero] at m
  rw [← Complex.coe_smul,smul_eq_mul,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero] at m
  have w : (a:ℝ) * (regularized r f (stateData X Y s) a).im = 0 := m
  exact (mul_eq_zero.mp w).resolve_left p.ne'

theorem RealSource.initial (q : RealSource r f) : RealSource r (initialCoeff r f) := by
  intro s X Y h
  exact ⟨initialCoeff_smooth h.small h.toNear.domain (q.along h),
    pathSum_real (q.regularized_real h)⟩

theorem RealSource.next (q : RealSource r f) (j : ℕ) : RealSource r (nextCoeff r j f) := by
  intro s X Y h
  refine ⟨nextCoeff_smooth h.small h.toNear.domain (q.along h) j,pathSum_real ?_⟩
  intro a _
  rw [timesL_apply,transported_apply (q.along h)]
  change (((a:ℝ):ℂ)^j * f (track r (stateData X Y s) a)).im = 0
  rw [← Complex.ofReal_pow,Complex.mul_im,q.along_real h,Complex.ofReal_im]
  ring

end KSVacuum.Physical.MicroEuler
