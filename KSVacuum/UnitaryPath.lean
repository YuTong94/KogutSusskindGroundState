import KSVacuum.BackwardEvolution

/-!
# Existence and unitarity of the continuous-time propagators

The construction applies to any continuous Hermitian matrix path.
Neither the matrix dimension nor a bound on its norm is a parameter
in the adiabatic error estimate.
-/

noncomputable section
open Set Module ContinuousLinearMap
open scoped InnerProductSpace
namespace KSVacuum.Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H U V : ℝ → E →L[ℂ] E} {T t b M K : ℝ}

structure UnitaryPath (H : ℝ → E →L[ℂ] E) (T : ℝ) (U : ℝ → E →L[ℂ] E) : Prop where
  symm : ∀ t ∈ interval, (H t).toLinearMap.IsSymmetric
  initial : U 0 = 1
  equation : ∀ t ∈ interval, HasDerivAt U ((-phase T) • (H t * U t)) t

theorem unitary_path_exists (T : ℝ) (hc : ContinuousOn H interval)
    (hh : ∀ t ∈ interval, (H t).toLinearMap.IsSymmetric) :
    ∃ U, UnitaryPath H T U := by
  have h := hc.const_smul (-phase T)
  obtain ⟨U,h₁,h₂⟩ := Dyson.exists_evolution
    (show ‖(1 : E →L[ℂ] E)‖ ≤ 1 from norm_id_le) h
  exact ⟨U,hh,h₁,fun t ht => by simpa only [smul_mul_assoc] using! h₂ t ht⟩

omit [CompleteSpace E] in
theorem RampData.continuous (d : RampData H V b M K) : ContinuousOn H interval := by
  intro t ht
  obtain ⟨r,_,k⟩ := d.split t ht
  exact k.continuousWithinAt

namespace UnitaryPath
variable (h : UnitaryPath H T U)
include h

theorem left (ht : t ∈ interval) : back U t * U t = 1 :=
  maintains h.symm h.equation h.initial ht

theorem isometry (ht : t ∈ interval) (v : E) : ‖U t v‖ = ‖v‖ :=
  isometry_of_adjoint (h.left ht) v

theorem norm (ht : t ∈ interval) : ‖U t‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by rw [h.isometry ht,one_mul]

theorem right [FiniteDimensional ℂ E] (ht : t ∈ interval) : U t * back U t = 1 := by
  have e : Function.LeftInverse (back U t) (U t) := fun z => DFunLike.congr_fun (h.left ht) z
  have k : Function.Surjective (U t) :=
    LinearMap.injective_iff_surjective (f := (U t).toLinearMap) |>.mp e.injective
  ext1 v
  obtain ⟨w,rfl⟩ := k v
  exact congrArg (U t) (e w)

theorem evolution : Evolution H U (back U) (phase T) where
  start := h.initial
  back := by rw [Adiabatic.back,h.initial,adjoint_one]
  forward t ht := (h.equation t ht).hasDerivWithinAt
  backward t ht := (back_deriv (h.symm t ht) (h.equation t ht)).hasDerivWithinAt
  un _ ht := h.norm ht
  wn t ht := (adjoint.norm_map (U t)).le.trans (h.norm ht)

end UnitaryPath
end KSVacuum.Adiabatic
