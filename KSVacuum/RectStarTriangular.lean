import KSVacuum.RectStarJacobian

/-!
# Inverting the augmented differential by its second diagonal block
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (f : E × F → F) (x : E) (y : F)

def augmented (p : E × F) := (p.1,f p)

theorem augmented_deriv (h : DifferentiableAt ℝ f (x,y)) :
    HasFDerivAt (augmented f)
      ((ContinuousLinearMap.fst ℝ E F).prod (fderiv ℝ f (x,y))) (x,y) :=
  (hasFDerivAt_fst).prodMk h.hasFDerivAt

theorem second_block (h : DifferentiableAt ℝ f (x,y)) {D : F →L[ℝ] F}
    (d : HasFDerivAt (fun q => f (x,q)) D y) (v : F) :
    fderiv ℝ f (x,y) (0,v) = D v := by
  have e := h.hasFDerivAt.comp (f := fun q => (x,q)) y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  exact DFunLike.congr_fun (e.unique d) v

theorem augmented_inj (h : DifferentiableAt ℝ f (x,y)) {D : F →L[ℝ] F}
    (d : HasFDerivAt (fun q => f (x,q)) D y) (hd : Function.Injective D) :
    Function.Injective (fderiv ℝ (augmented f) (x,y)) := by
  rw [(augmented_deriv f x y h).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ e
  change (u,fderiv ℝ f (x,y) (u,v)) = (0,0) at e
  rw [Prod.mk.injEq] at e
  rcases e with ⟨rfl,vv⟩
  rw [second_block f x y h d] at vv
  rw [hd (vv.trans (map_zero _).symm)]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem augmented_inverse (h : DifferentiableAt ℝ f (x,y)) {D : F →L[ℝ] F}
    (d : HasFDerivAt (fun q => f (x,q)) D y) (hd : Function.Injective D) :
    ∃ L : (E × F) ≃L[ℝ] (E × F), HasFDerivAt (augmented f) L.toContinuousLinearMap (x,y) := by
  let A := fderiv ℝ (augmented f) (x,y)
  let L := LinearEquiv.ofInjectiveEndo A.toLinearMap (augmented_inj f x y h d hd)
  exact ⟨L.toContinuousLinearEquiv,(augmented_deriv f x y h).differentiableAt.hasFDerivAt⟩

end KSVacuum.Haar.Forest.Rect.StarBlock
