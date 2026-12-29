import KSVacuum.MicroLocalSite
import KSVacuum.MicroQuadraticExterior

/-!
# Uniform exterior estimate on the physical curvature set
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
open Locality Finset
variable {i : ℕ} {k p C : ℝ}
variable (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S) (v : Level p)
  (h : 1/2 < k) (z : Decomposition r k p C i)
include w d e v h z

omit [NeZero T] in
theorem transported_exterior :
    ExteriorAt (fun U : Edge N M T → GroupQ => rootOrder r c U (i+1))
      δ (-Real.log p/2) (4*C*(p^2)⁻¹) := by
  intro x n U V b a f
  simp only [signed_order]
  have rU := (point_box w d e b x.2.2).mono w.short.toSmall h.le
  have rV := (point_box w d e a x.2.2).mono w.short.toSmall h.le
  have t := site_tame z (x.1,x.2.1)
  refine (signed_bound w i _ _).trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (short_decay v n)
    (show 0 ≤ 4*C by linarith only [z.pos]))
  by_cases j : 2*((n-3)/2)+1 ≤ n
  · exact (t.osc rU rV (point_agree f j c)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [z.pos]) (pow_nonneg v.pos.le _))
  rw [show (n-3)/2 = 0 by omega,pow_zero,mul_one]
  exact (norm_sub_le ..).trans ((add_le_add (t.size rU) (t.size rV)).trans_eq (by ring))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
