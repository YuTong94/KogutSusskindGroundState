import KSVacuum.MicroLocalParallelOps
import KSVacuum.MicroLocalDirectional

/-!
# Cauchy comparison of marked derivatives on two different tori
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}

theorem two_periods {v : Input n m} {w y : Input N M} {R : ℝ} (b : 0 < R)
    (d : ∀ z : ℂ, ‖z‖ ≤ R → ContDiffAt ℂ ∞ f (x+z • v))
    (e : ∀ z : ℂ, ‖z‖ ≤ R → ContDiffAt ℂ ∞ F (y+z • w))
    (t : ∀ z : ℂ, ‖z‖ ≤ R → ‖f (x+z • v)-F (y+z • w)‖ ≤ C) :
    ‖fderiv ℂ f x v - fderiv ℂ F y w‖ ≤ C / R := by
  let g (z : ℂ) := f (x+z • v)-F (y+z • w)
  have a (z : ℂ) (hz : ‖z‖ ≤ R) :
      HasDerivAt g (fderiv ℂ f (x+z • v) v - fderiv ℂ F (y+z • w) w) z :=
    (along_deriv x v z (d z hz)).sub (along_deriv y w z (e z hz))
  have u : DifferentiableOn ℂ g (closedBall 0 R) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact (a z hz).differentiableAt.differentiableWithinAt
  have p := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le b
    (u.diffContOnCl_ball subset_rfl) (fun z hz => t z (by
      rw [mem_sphere,dist_zero_right] at hz
      exact hz.le))
  simpa only [(a 0 (by simpa using b.le)).deriv,zero_smul,add_zero] using p

theorem Parallel.angular (d : Parallel h j r z p a C f F)
    (s : Small r) (u : Level k) (b : k < z) (v : 0 < p) (w : FitsWindow n m l (4*j))
    {e : SpatialEdge N M} (t : NearSite a j e.1) (i : Fin 3) :
    Parallel h j r k p a (chargeMark r k z C)
      (angularC (downEdge h e) i f) (angularC e i F) := by
  refine ⟨d.base.angular s b u v _ _,d.cover.angular s b u v _ _,?_⟩
  intro x hx
  have y := repeat_box h hx
  have l₁ {c : ℂ} (hc : ‖c‖ ≤ spanRadius r k z axisPrice) :=
    hx.line s b axisPrice_pos (hx.basis s u (downEdge h e) i) hc
  have l₂ {c : ℂ} (hc : ‖c‖ ≤ spanRadius r k z axisPrice) :=
    y.line s b axisPrice_pos (y.basis s u e i) hc
  rw [chargeMark,div_mul_eq_mul_div]
  refine two_periods (spanRadius_pos s b axisPrice_pos)
    (fun _ a => d.base.smooth (l₁ a)) (fun _ a => d.cover.smooth (l₂ a)) ?_
  intro c hc
  have a' : Locality.Agree a j (repeatInput h x) (repeatInput h x) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have q' := a'.line (lifted_basis h w t x i) c
  rw [← repeat_line] at q'
  have t' := d.cover.osc (repeat_box h (l₁ hc)) (l₂ hc) q'
  rw [mul_assoc,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (d.change (l₁ hc)) t')

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
