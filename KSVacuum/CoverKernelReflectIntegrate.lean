import KSVacuum.CoverKernelReflectSample
import KSVacuum.RingExtension

/-!
# Integrating out all odd planes conditional on the even links
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

open Quadrature.Hopf
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ} (c : Continuous (uncurry K))
  (p : ∀ A B, 0 ≤ K A B) (q : ∀ X Y g, K (twist g X) (twist g Y) = K X Y)

include c in
omit [NeZero T] in
theorem one_odd (A B : Layer N M) :
    (∫ z : Shot N M, K A z.1 * K z.1 B ∂shotLaw N M) = fieldChain K K A B := by
  have e : MeasurePreserving Prod.fst (shotLaw N M) (planeLaw N M) := measurePreserving_fst
  have h := integral_map (μ := shotLaw N M) e.measurable.aemeasurable
    ((field_left c A).mul (field_right c B)).aestronglyMeasurable
  rw [e.map_eq] at h
  exact h.symm

include c in
theorem integrate_halves (x : Sequence N M T) :
    (∫ y, halves K (x,y) ∂sequenceLaw N M T) = along (fieldChain K K) x := by
  let F (i : ZMod T) (u : Shot N M) :=
    K (x i).1 u.1 * K u.1 (twist (x i).2 (x (i+1)).1)
  refine (integral_fintype_prod_eq_prod (E := fun _ : ZMod T => Shot N M) F
    (μ := fun _ => shotLaw N M)).trans ?_
  exact prod_congr rfl fun _ _ => one_odd c _ _

theorem sequence_borel : BorelSpace (Sequence N M T) := by
  let : BorelSpace (Shot N M) := Prod.borelSpace
  exact Pi.borelSpace

theorem sequence_pair_borel : BorelSpace (Sequence N M T × Sequence N M T) := by
  let : BorelSpace (Sequence N M T) := sequence_borel
  exact Prod.borelSpace

include c p in
theorem skip_odd :
    MeasurePreserving Prod.fst
      (((sequenceLaw N M T).prod (sequenceLaw N M T)).withDensity
        (fun z => ENNReal.ofReal (halves K z)))
      ((sequenceLaw N M T).withDensity (fun x => ENNReal.ofReal (along (fieldChain K K) x))) := by
  let : BorelSpace (Sequence N M T) := sequence_borel
  let : BorelSpace (Sequence N M T × Sequence N M T) := sequence_pair_borel
  apply TimeRing.forget_aux (halves_continuous c).measurable.ennreal_ofReal
  filter_upwards with x
  have b : Continuous (fun y => halves K (x,y)) :=
    (halves_continuous c).comp (continuous_const.prodMk continuous_id)
  rw [← integrate_halves c x]
  exact (ofReal_integral_eq_lintegral_ofReal (int_compact b) (Eventually.of_forall fun _ =>
    prod_nonneg fun _ _ => mul_nonneg (p _ _) (p _ _))).symm

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
