import KSVacuum.WeakQuotientSpatialRows

/-!
# Unit determinant of the three-colour based gradient on the spatial tree
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

def grad : Gauge hn →ₗ[ℝ] Links where
  toFun g := Linear.gradient (basedField hn g)
  map_add' u v := by
    rw [map_add]
    funext w a
    simp only [Linear.gradient,Pi.add_apply]
    abel
  map_smul' c u := by
    rw [map_smul]
    funext w a
    simp only [Linear.gradient,Pi.smul_apply,smul_sub,RingHom.id_apply]

theorem grad_angular (u : Gauge hn) : Angular (grad hn u) := by
  intro v i
  change (based hn u (move v i 1) - based hn u v).re = 0
  rw [Quaternion.re_sub,based_skew,based_skew,sub_zero]

def incident : Gauge hn →ₗ[ℝ] Gauge hn :=
  (LinearMap.funLeft ℝ ℝ (@Sum.inl (GaugeSlot hn) (Index N))).comp
    ((rows hn).comp (grad hn))

def remaining : Gauge hn →ₗ[ℝ] Mesh.Vector N :=
  (LinearMap.funLeft ℝ ℝ (@Sum.inr (GaugeSlot hn) (Index N))).comp
    ((rows hn).comp (grad hn))

theorem tip (g : Gauge hn) (v : Coordinates.Time hn) :
    based hn g (move (liftSite (parentEdge v.val).1) (parentEdge v.val).2 1) = vertex hn g v := by
  have e : Coordinates.index hn (move (liftSite (parentEdge v.val).1) (parentEdge v.val).2 1) =
      v.val := target_parent hn _ v.property
  rw [based,e,dite_eq_right v.property]

theorem source (g : Gauge hn) (v : Coordinates.Time hn)
    (h : ∀ i : GaugeSlot hn, depth i.1.val < depth v.val → g i = 0) :
    based hn g (liftSite (parentEdge v.val).1) = 0 := by
  have t := (parent_tree hn v.val v.property).2
  rw [based,Coordinates.index_lift]
  split
  · rfl
  next q =>
    let u : Coordinates.Time hn := ⟨(parentEdge v.val).1,q⟩
    have a (i : Fin 3) : g (u,i) = 0 := h (u,i) (by change depth (parentEdge v.val).1 < _; omega)
    exact Quaternion.ext _ _ rfl (a 0) (a 1) (a 2)

theorem incident_det : (incident hn).det = 1 := by
  have z : Ranked (incident hn) (fun i => depth i.1.val) (fun _ => 1) := by
    rintro ⟨v,a⟩ g h
    change rows hn (grad hn g) (.inl (v,a)) = 1 * g (v,a)
    rw [rows_tree,one_mul]
    change part (based hn g _ - based hn g _) a = _
    rw [tip,source hn g v h,sub_zero]
    fin_cases a <;> rfl
  simp [z.det]

end KSVacuum.Weak.Gaussian.Spatial
