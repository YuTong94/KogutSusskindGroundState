import KSVacuum.UnitaryPath

/-!
# Intertwining propagators in two different spaces

A constant linear inclusion intertwining the Hamiltonians intertwines
the propagators. This follows from the derivative of the projected
state in the backward frame of the larger space.
-/

noncomputable section
open Set Module ContinuousLinearMap
namespace KSVacuum.Adiabatic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {H U : ℝ → E →L[ℂ] E} {K W : ℝ → F →L[ℂ] F} {T t : ℝ}

theorem apply_deriv {A : E →L[ℂ] E} {v : ℝ → E} {w : E}
    (h : HasDerivAt U A t) (k : HasDerivAt v w t) :
    HasDerivAt (fun s => U s (v s)) (A (v t) + U t w) t := by
  let L := restrictScalarsL ℂ E E ℝ ℝ
  have e : HasDerivAt (fun s => L (U s)) (L A) t := L.hasFDerivAt.comp_hasDerivAt _ h
  exact e.clm_apply k

theorem UnitaryPath.vector_deriv (u : UnitaryPath H T U) (ht : t ∈ interval) (v : E) :
    HasDerivAt (fun s => U s v) ((-phase T) • H t (U t v)) t := by
  have e := apply_deriv (u.equation t ht) (hasDerivAt_const t v)
  rw [map_zero,add_zero] at e
  exact e

variable [CompleteSpace F] [FiniteDimensional ℂ F]

theorem UnitaryPath.intertwine (u : UnitaryPath H T U) (w : UnitaryPath K T W)
    (J : E →ₗᵢ[ℂ] F) (k : ∀ y ∈ interval, ∀ v, K y (J v) = J (H y v))
    (ht : t ∈ interval) (v : E) :
    W t (J v) = J (U t v) := by
  let f (s : ℝ) := back W s (J (U s v))
  have d (s) (hs : s ∈ interval) : HasDerivWithinAt f 0 interval s := by
    have h : HasDerivAt (fun y => J (U y v)) (J ((-phase T) • H s (U s v))) s :=
      (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
        (u.vector_deriv hs v)
    have e := apply_deriv (back_deriv (w.symm s hs) (w.equation s hs)) h
    rw [smul_apply,ContinuousLinearMap.mul_def,comp_apply,k s hs,map_smul,map_smul,
      neg_smul,add_neg_cancel] at e
    exact e.hasDerivWithinAt
  have p := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) d (fun _ _ => (norm_zero).le) (left_mem_Icc.mpr zero_le_one) ht
  have e : f t = f 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (p.trans_eq (zero_mul _))
    (norm_nonneg _)))
  have r : f t = J v := by
    rw [e]
    change adjoint (W 0) (J (U 0 v)) = _
    rw [w.initial,adjoint_one,u.initial]
    rfl
  rw [← r]
  change (W t * back W t) (J (U t v)) = _
  rw [w.right ht]
  rfl

end KSVacuum.Adiabatic
