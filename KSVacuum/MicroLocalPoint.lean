import KSVacuum.MicroLocalCoordinates

/-!
# All-order cost of a microscopic pair of endpoints, independent of all three periods
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Perturbed.Variance.Roots Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
open Locality

theorem point_cost (c : ℝ) :
    ∃ K : ℕ → ℝ, ∀ {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T] (t : ZMod T)
      (X : Edge N M T → Color), ‖X‖ ≤ 1 →
      Costed K X (fun Y => pointData (shiftedParent 1 Y) t c) := by
  obtain ⟨A,a⟩ := cost_compact firstAngle_smooth
  obtain ⟨B,b⟩ := cost_compact lastAngle_smooth
  let D := mixedComp A (fun _ => 1)
  let H := mixedComp B (fun _ => 1)
  refine ⟨fun n => max (D n) (max (H n) (c^2)),?_⟩
  intro N M T _ _ _ t X hx
  have E (v : ℍ) : embedL v = includeQ v := rfl
  let : Nonempty (SpatialEdge N M) := ⟨(0,.x)⟩
  have f : Costed D X (fun Y => liftField (actual (plane (shiftedParent 1 Y) t))) := by
    apply cost_family
    intro e
    let j := (point e.1 t,axis e.2)
    have w := angle_cost j hx
    have g := w.comp (a _ w.value)
    simpa only [liftField_apply,actual,plane,shiftedParent,Pi.one_apply,mul_one,Function.comp_def,
      firstAngle,j,E,D] using g
  have g : Costed H X (fun Y => liftField (actual (back (shiftedParent 1 Y) t))) := by
    apply cost_family
    intro e
    let i := (point e.1 t, (2 : Fin 3))
    let j := (point e.1 (t+1),axis e.2)
    let k := (point e.1 t + step (axis e.2), (2 : Fin 3))
    have w := three_cost i j k hx
    have u := w.comp (b _ w.value)
    simpa only [liftField_apply,actual,back,shiftedParent,Pi.one_apply,mul_one,Function.comp_def,
      lastAngle,i,j,k,three,E,H] using u
  have v : ‖weights (uniform N M (c^2))‖ ≤ c^2 := by
    rw [weights_norm]
    exact square_weight N M c
  exact f.prod (g.prod (Costed.constant X v))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
