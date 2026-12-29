import KSVacuum.MicroLocalSite
import KSVacuum.MicroQuadraticRepeat

/-!
# Comparison at the projected reference root with exponential error in the window size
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
open TreeChart Uneven.Slab.Elliptic.Exhaustion
variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]

theorem quarter_decay (v : Level p) (L : ℕ) :
    p^(L/4) ≤ p⁻¹ * Real.exp (-(-Real.log p/4)*(L:ℝ)) := by
  rw [← div_eq_inv_mul,le_div_iff₀ v.pos,← pow_succ,
    ← Real.exp_log (pow_pos v.pos _),Real.log_pow,Real.exp_le_exp]
  have b : (L:ℝ) ≤ 4*((((L/4+1:ℕ):ℝ))) := by
    exact_mod_cast (show L ≤ 4*(L/4+1) by omega)
  have g := mul_le_mul_of_nonpos_right b (Real.log_nonpos v.pos.le v.top.le)
  linarith only [g]

omit [NeZero T] [NeZero l] in
theorem transported_compare (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S) (v : Level p)
    (b : 1/2 < k) (z : Coherent r k p C i)
    (h : ParentTiling n m l N M T) (L : ℕ) (u : FitsWindow n m l L)
    (U : Edge n m l → GroupQ) (g : Curvature U δ) (a : Energy.Lattice) :
    |rootOrder r c U (i+1) (project n m l a) -
      rootOrder r c (U ∘ h.edge) (i+1) (project N M T a)| ≤
      (2*C*p⁻¹) * Real.exp (-(-Real.log p/4)*(L:ℝ)) := by
  rw [← h.vertex_project a,signed_order,signed_order,point_repeat]
  let x := project N M T a
  have f : FitsWindow n m l (4*(L/4)) := by
    unfold FitsWindow at *
    omega
  have m := site_parallel z h f (x.1,x.2.1)
  have t := (point_box w d e g (h.vertex x).2.2).mono w.short.toSmall b.le
  refine (signed_bound w i _ _).trans ((m.change t).trans ?_)
  rw [mul_assoc (2*C)]
  exact mul_le_mul_of_nonneg_left (quarter_decay v L) (by linarith only [z.one.pos])

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
