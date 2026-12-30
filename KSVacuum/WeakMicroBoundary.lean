import KSVacuum.WeakMicroMotion

/-!
# The explicit microscopic path solves the linear boundary problem for each colour
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Physical Physical.MicroEuler PW.Micro Haar.Forest.Rect.TreeChart

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) (x c : ℝ)
  (a b : Mesh.Vector N) (g : Gauge hn) (i : Fin 3)

def coordinates : Mesh.Vector N →L[ℝ] Plane N N :=
  LinearMap.toContinuousLinearMap <| (projection N i).comp
    ((Oscillator.field hn).comp (√x • expansion hn r))

theorem coordinate_eq (u : Mesh.Vector N) :
    coordinates hn r x i u = plane (N := N) i (Y hn r x u) := rfl

variable [NeZero N]

theorem motion_rate (t : ℝ) :
    HasDerivAt (fun u => plane (N := N) i (motion hn r x c a b g u))
      (plane (N := N) i (tangent hn r x c a b g t)) t := by
  let L := projection N i
  have e : ∀ u, plane (N := N) i (motion hn r x c a b g u) =
      coordinates hn r x i (path hn r a b (c/N) u) - L (start hn r x a) - u • L (drift hn g) :=
    fun u => by
      change L (_ - _ - u • _) = _
      rw [map_sub,map_sub,map_smul]
      rfl
  have k : plane (N := N) i (tangent hn r x c a b g t) =
      coordinates hn r x i (velocity hn r a b (c/N) t) - L (drift hn g) := L.map_sub _ _
  simp only [e,k]
  have d := (coordinates hn r x i).hasFDerivAt.comp_hasDerivAt t
    (path_rate hn r a b (δ := c/N) t)
  exact ((d.sub_const (L (start hn r x a))).sub
    ((hasDerivAt_id' t).smul_const (L (drift hn g)))).congr_deriv (by rw [one_smul])

theorem tangent_rate (t : ℝ) :
    HasDerivAt (fun u => plane (N := N) i (tangent hn r x c a b g u))
      (plane (N := N) i (accel hn r x c a b t)) t := by
  have e : ∀ u, plane (N := N) i (tangent hn r x c a b g u) =
      coordinates hn r x i (velocity hn r a b (c/N) u) - plane (N := N) i (drift hn g) :=
    fun _ => (projection N i).map_sub _ _
  simp only [e]
  exact ((coordinates hn r x i).hasFDerivAt.comp_hasDerivAt t
    (velocity_rate hn r a b (δ := c/N) t)).sub_const (plane (N := N) i (drift hn g))

omit [NeZero N] in
theorem accel_continuous :
    Continuous (fun t => plane (N := N) i (accel hn r x c a b t)) := by
  refine (coordinates hn r x i).continuous.comp
    (show Continuous (fun t => modes hn r (c/N) (path hn r a b (c/N) t)) from ?_)
  exact continuous_pi fun j => continuous_const.mul
    (continuous_iff_continuousAt.mpr fun t => (arc_rate _ _ _ t).continuousAt)

theorem boundary : ∃ P W Z,
    LinearBoundary c (plane (N := N) i (motion hn r x c a b g 0))
      (plane (N := N) i (motion hn r x c a b g 1)) P W Z ∧
    (∀ t : I, P t = plane (N := N) i (motion hn r x c a b g t)) ∧
    (∀ t : I, W t = plane (N := N) i (tangent hn r x c a b g t)) := by
  have p := continuous_iff_continuousAt.mpr fun t => (motion_rate hn r x c a b g i t).continuousAt
  have w := continuous_iff_continuousAt.mpr fun t => (tangent_rate hn r x c a b g i t).continuousAt
  refine ⟨_,_,_,⟨rfl,rfl,restricted_rate p w (motion_rate hn r x c a b g i),
    restricted_rate w (accel_continuous hn r x c a b i) (tangent_rate hn r x c a b g i),
    ?_⟩,fun _ => rfl,fun _ => rfl⟩
  intro t e
  change plane (N := N) i (accel hn r x c a b t) e =
    curlForce c (plane (N := N) i (motion hn r x c a b g t)) e
  rw [motion_eq hn r x c a b g,plane_force i (motion_periodic hn r x c a b g _)]

end KSVacuum.Weak.Gaussian.Micro
