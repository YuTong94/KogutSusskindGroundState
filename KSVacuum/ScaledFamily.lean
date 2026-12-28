import KSVacuum.BracketEstimate

/-!
# The same left preconditioner at every angle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

def pre (g f : AxisMap k) (D : ℂ) (c t : ℝ) (N m : ℕ) [NeZero N] [NeZero m] :
    System N m →ₗ[ℂ] System N m :=
  (metric k c N m).symm.toLinearMap.comp (saddle g f D c t N m)

theorem pre_eq (v : System N m) :
    gram k c N m (pre g f D c t N m v) = saddle g f D c t N m v :=
  LinearEquiv.apply_symm_apply (metric k c N m) _

theorem pre_symm (v w : System N m) :
    bracket v (gram k c N m (pre g f D c t N m w)) =
      bracket (pre g f D c t N m v) (gram k c N m w) := by
  rw [gram_symm (pre _ _ _ _ _ _ _ _),pre_eq,pre_eq,saddle_symm]

def upperConstant (B : ℝ) := 400*compareCost B^2

theorem upper_ge (B : ℝ) : 1 ≤ upperConstant B := by
  unfold upperConstant
  nlinarith [compare_ge B]

include h p' a in
theorem pre_upper (v : System N m) :
    graph k c (pre g f D c t N m v) ≤ upperConstant B * graph k c v := by
  let u := pre g f D c t N m v
  have e : 0 ≤ 5*compareCost B := by linarith [compare_ge B]
  have r := mul_le_mul (compare_graph (k := k) a u) (compare_graph (k := k) a v)
    (size_nonneg _) (mul_nonneg e (graph_nonneg _))
  have z : ‖bracket u (saddle g f D c t N m v)‖ = graph k c u ^ 2 := by
    rw [← pre_eq]
    change ‖bracket u (gram k c N m u)‖ = _
    rw [gram_self,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (graph_nonneg _)]
  have t₀ := saddle_upper (c := c) (D := D) (t := t) h p' u v
  rw [z] at t₀
  apply cancel_square (mul_nonneg (by linarith [upper_ge B]) (graph_nonneg _))
  change graph k c u ^ 2 ≤ graph k c u * _
  unfold upperConstant
  linarith only [r,t₀]

include a in
theorem reference_dual (v : System N m) :
    dual k D c t (compareCost B * size k 0 c 1 v) (mainGram k c N v.1) := by
  intro x
  have q := size_compare (m := m) (k := k) a.zero a (x,0,0)
  simp only [size,norm_zero,add_zero] at q
  have z : W k 0 c 1 v.1 ≤ size k 0 c 1 v := by
    unfold size
    linarith [norm_nonneg v.2.1,norm_nonneg v.2.2]
  have p : 0 ≤ compareCost B := by linarith [compare_ge B]
  exact (norm_part _ _).trans ((mul_le_mul q z (W_pos _) (mul_nonneg p (W_pos _))).trans_eq
    (by ring))

end KSVacuum.Uneven.Slab
