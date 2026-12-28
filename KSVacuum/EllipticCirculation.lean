import KSVacuum.EllipticReadback

/-!
# The three oriented circulations as readbacks of the interpolated curvatures
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {P Q U V : Slice N} {a : Fin 3}
open MeasureTheory

omit [NeZero N] in
theorem Level.difference (h : Level k r R) (a : Fin 3) (v : Nodes N) :
    Slab.difference r a N v = (R:ℂ) • Slab.difference k a N v := by
  have u : (r:ℂ) = (R:ℂ) * k := by
    rw [mul_comm]
    exact_mod_cast h.units.symm
  apply (node N).injective
  rw [difference_node,map_smul,difference_node]
  funext x y
  fin_cases a <;> simp [gradient,cdx,cdy,u,mul_assoc]

omit [NeZero N] in
theorem Level.curl (h : Level k r R) (v : Fields N) :
    magneticCurl r N v = (R:ℂ) • magneticCurl k N v := by
  simp only [magneticCurl,LinearMap.sub_apply,comp_apply,h.difference,smul_sub]

namespace Readback
variable (D : Readback r N m)

/-- Integral of the spatial link along the intermediate edge. -/
def link (a : Fin 3) (v : Fields N) := D.edge a (component a N v)

def spatialFace (k : ℕ) (c t : ℝ) (Q U : Slice N) :=
  difference 1 0 m (D.link 1 (path k c t Q U)) -
    difference 1 1 m (D.link 0 (path k c t Q U))

def temporalFace (k : ℕ) (c R t : ℝ) (a : Fin 3) (Q U : Slice N) :=
  D.link a (path k c (t+R) Q U) - D.link a (path k c t Q U) -
    difference 1 a m (D.get false false (component 2 N Q.field))

theorem spatial_read (h : Level k r R) (c t : ℝ) (Q U : Slice N) :
    D.spatialFace k c t Q U = (R:ℂ) • D.get true true (magnetic k c t Q U) := by
  rw [spatialFace,link,link,← D.spatial_curl,h.curl,map_smul,path_curl]

theorem link_deriv (k : ℕ) (c t : ℝ) (a : Fin 3) (Q U : Slice N) :
    HasDerivAt (fun s => D.link a (path k c s Q U))
      (D.edge a (slabVelocity k c t a Q U) +
        D.edge a (difference k a N (component 2 N Q.field))) t := by
  rw [← map_add,← path_velocity,sub_add_cancel]
  exact apply_deriv _ (apply_deriv _ (path_deriv ..))

theorem temporal_read (h : Level k r R) (c t : ℝ) (w : a ≠ 2) (Q U : Slice N) :
    D.temporalFace k c R t a Q U =
      ∫ s in t..t+R, D.edge a (slabVelocity k c s a Q U) := by
  have v : Continuous (fun s => D.edge a (slabVelocity k c s a Q U)) :=
    (D.edge a).continuous_of_finiteDimensional.comp (velocity_continuous ..)
  let x := D.edge a (difference k a N (component 2 N Q.field))
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := t) (b := t+R) (fun s _ => D.link_deriv k c s a Q U)
    ((v.add (continuous_const (y := x))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (v.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,add_sub_cancel_left] at u
  rw [temporalFace,← u,← D.edge_gradient w,h.difference,map_smul,Complex.coe_smul]
  exact add_sub_cancel_right _ _

def evaluate (j : Site m) : Nodes m →ₗ[ℂ] ℂ where
  toFun v := v j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem temporal_read_at (h : Level k r R) (c t : ℝ) (w : a ≠ 2) (Q U : Slice N)
    (j : Site m) :
    D.temporalFace k c R t a Q U j =
      ∫ s in t..t+R, D.edge a (slabVelocity k c s a Q U) j := by
  rw [D.temporal_read h c t w]
  have v : Continuous (fun s => D.edge a (slabVelocity k c s a Q U)) :=
    (D.edge a).continuous_of_finiteDimensional.comp (velocity_continuous ..)
  exact ((evaluate j).toContinuousLinearMap.intervalIntegral_comp_comm
    (v.intervalIntegrable (μ := MeasureTheory.volume) t (t+R))).symm

end Readback

end KSVacuum.Uneven.Slab.Elliptic
