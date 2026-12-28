import KSVacuum.NeumannBox

/-!
# Split off a coordinate of a box and apply one-dimensional integration by parts
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

namespace Box
variable (B : Box I) (i : I)

abbrev Rest (i : I) := {j : I // j ≠ i} → ℝ

def split (i : I) : (I → ℝ) ≃ᵐ ℝ × Rest i :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (· = i)).trans
    ((MeasurableEquiv.piUnique (fun _ => ℝ)).prodCongr (MeasurableEquiv.refl _))

omit [Fintype I] in
theorem split_eq (x : I → ℝ) : split i x = (x i, fun j => x j.val) := rfl

omit [Fintype I] in
theorem merge_update (t : ℝ) (y : Rest i) :
    (split i).symm (t,y) = Function.update ((split i).symm (0,y)) i t := by
  let x := (split i).symm (0,y)
  have e : (fun j : {j : I // j ≠ i} => x j.val) = y :=
    congrArg Prod.snd ((split i).apply_symm_apply (0,y))
  apply (split i).injective
  rw [MeasurableEquiv.apply_symm_apply, split_eq, Function.update_self]
  congr 1
  funext j
  rw [Function.update_of_ne j.property]
  exact (congrFun e j).symm

abbrev restMeasure := Measure.pi (fun j : {j : I // j ≠ i} => B.marginal j.val)

theorem preserving : MeasurePreserving (split i) B.μ ((B.marginal i).prod (B.restMeasure i)) := by
  rw [B.product]
  have a := measurePreserving_piEquivPiSubtypeProd B.marginal (· = i)
  let : Fintype {j : I // j = i} := Subtype.fintype (fun j => j = i)
  have h : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {j : I // j = i} => ℝ))
      (Measure.pi (fun j => B.marginal j.val)) (B.marginal i) :=
    measurePreserving_piUnique (X := fun _ => ℝ) (fun j : {j : I // j = i} => B.marginal j.val)
  have q := h.prod (MeasurePreserving.id (B.restMeasure i))
  exact q.comp a

theorem slices (f : Fn I) :
    B.J f = ∫ y, ∫ t in B.lo i..B.hi i,
      f (Function.update ((split i).symm (0,y)) i t) ∂volume ∂B.restMeasure i := by
  have mp := (B.preserving i).symm _
  have h := (mp.integrable_comp_emb (split i).symm.measurableEmbedding).mpr (B.integrable f)
  rw [J_apply, ← mp.integral_comp' f, integral_prod_symm (fun z => f ((split i).symm z)) h]
  apply integral_congr_ae
  filter_upwards with y
  rw [intervalIntegral.integral_of_le (B.lt i).le, marginal, integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  exact congrArg f (merge_update i t y)

theorem flux {f g : Fn I} (d : Slope i f g) (v : B.Vanish i f) : B.J g = 0 := by
  rw [B.slices i]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change _ = (0 : ℝ)
  let x := (split i).symm (0,y)
  have hc : Continuous (fun t => g (Function.update x i t)) :=
    g.continuous.comp ((continuous_update (A := fun _ => ℝ) i).comp
      ((continuous_const (y := x)).prodMk (continuous_id' (X := ℝ))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d x t)
    (hc.intervalIntegrable _ _)]
  rw [v _ (Or.inr (Function.update_self ..)), v _ (Or.inl (Function.update_self ..)), sub_zero]

end Box

end KSVacuum.Neumann
