import KSVacuum.HopfOrbit

/-!
# The explicit measure-preserving map from the unit cube to SU(2)
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

abbrev Square := I × I
abbrev Box := I × Square

def coords (v : Box) := azimuth v.1 v.2.1 v.2.2

@[fun_prop] theorem continuous_coords : Continuous coords := by
  unfold coords azimuth
  apply continuous_point <;> fun_prop

def moved (v : GroupQ × Square) := orbit v.2.1 v.2.2 v.1

@[fun_prop] theorem continuous_moved : Continuous moved := by
  unfold moved orbit left right
  exact ((continuous_turn.comp (by fun_prop)).mul continuous_fst).mul
    (continuous_turn.comp (by fun_prop))

theorem square_integral (f : Square → ℝ) (hf : Continuous f) :
    (∫ v, f v) = ∫ x : I, ∫ y : I, f (x,y) :=
  integral_prod f (int_compact hf)

theorem mean_orbit (q : GroupQ) (f : GroupQ → ℝ) (hf : Continuous f) :
    (∫ p : Square, f (moved (q,p))) = ∫ p : Square, f (coords (radius q,p)) := by
  rw [square_integral (fun p => f (moved (q,p))) (hf.comp (continuous_moved.comp (continuous_const.prodMk continuous_id))),
    square_integral (fun p => f (coords (radius q,p))) (hf.comp (continuous_coords.comp (continuous_const.prodMk continuous_id)))]
  exact average q f

theorem cube_integral (f : GroupQ → ℝ) (hf : Continuous f) :
    (∫ u, f (coords u)) = ∫ q, f q ∂probability := by
  let g (u : I) (v : Square) := f (coords (u,v))
  let h (q : GroupQ) (v : Square) := f (moved (q,v))
  have k : Continuous (Function.uncurry g) := hf.comp continuous_coords
  have l : Continuous (Function.uncurry h) := hf.comp continuous_moved
  have a : (∫ z : Box, f (coords z)) = ∫ x, ∫ y, g x y :=
    integral_prod (Function.uncurry g) (int_compact k)
  have b : (∫ x, ∫ y, g x y) = ∫ q, ∫ v, g (radius q) v ∂volume ∂probability := by
    have e := integral_map (μ := probability) (f := fun x => ∫ y, g x y)
      continuous_radius.measurable.aemeasurable
      k.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    rw [radial_law.map_eq] at e
    exact e
  have m (q : GroupQ) : (∫ v, g (radius q) v) = ∫ v, h q v := (mean_orbit q f hf).symm
  have n (p : Square) : (∫ q, h q p ∂probability) = ∫ q, f q ∂probability :=
    orbit_invariant p.1 p.2 f
  rw [a,b]
  simp_rw [m]
  rw [integral_integral_swap (int_compact l)]
  simp_rw [n]
  simp

theorem cube_law : MeasurePreserving coords volume probability := by
  refine ⟨continuous_coords.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map continuous_coords.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact cube_integral _ f.continuous

end KSVacuum.Quadrature.Hopf
