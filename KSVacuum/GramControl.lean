import KSVacuum.ReferenceGram

/-!
# Equivalence of norms and the fixed inverse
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

theorem graph_le (v : System N m) : graph k c v ≤ size k 0 c 1 v := by
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [graph_sq]
  unfold quadratic size W
  have step (x y : ℝ) (h : 0 ≤ x) (p : 0 ≤ y) : x^2+y^2 ≤ (x+y)^2 :=
    by nlinarith only [mul_nonneg h p]
  refine le_trans (add_le_add_left ?_ _) (step _ _ (by positivity) (by positivity))
  refine le_trans (add_le_add_left ?_ _) (step _ _ (by positivity) (by positivity))
  refine le_trans (add_le_add_left ?_ _) (step _ _ (by positivity) (by positivity))
  exact step _ _ (by positivity) (by positivity)

theorem size_le (v : System N m) : size k 0 c 1 v ≤ 5*graph k c v := by
  have q := graph_nonneg (k := k) (c := c) v
  have h := graph_sq (k := k) (c := c) v
  unfold quadratic at h
  unfold size W
  have s₀ := sq_nonneg ‖v.1‖
  have s₁ := sq_nonneg ‖A k 0 c 1 N v.1‖
  have s₂ := sq_nonneg ‖adjoint (G k 0 N) v.1‖
  have s₃ := sq_nonneg ‖v.2.1‖
  have s₄ := sq_nonneg ‖v.2.2‖
  have e {x : ℝ} (a : x^2 ≤ graph k c v^2) : x ≤ graph k c v := le_of_sq_le_sq a q
  rw [show 5*graph k c v = graph k c v+graph k c v+graph k c v+graph k c v+graph k c v by ring]
  repeat' apply add_le_add
  all_goals apply e; linarith only [h,s₀,s₁,s₂,s₃,s₄]

theorem size_zero (v : System N m) (h : size k D c t v ≤ 0) : v = 0 := by
  unfold size W at h
  have e : ‖v.1‖ = 0 ∧ ‖v.2.1‖ = 0 ∧ ‖v.2.2‖ = 0 := by
    refine ⟨?_,?_,?_⟩ <;>
      linarith only [h,norm_nonneg v.1,norm_nonneg (A k D c t N v.1),
        norm_nonneg (adjoint (G k D N) v.1),norm_nonneg v.2.1,norm_nonneg v.2.2]
  simp only [norm_eq_zero] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

theorem gram_injective : Function.Injective (gram k c N m) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v h
  have a := gram_self (k := k) (c := c) v
  rw [h] at a
  have e : graph k c v = 0 := by
    by_contra q
    have r := pow_ne_zero 2 (show (graph k c v:ℂ) ≠ 0 by exact_mod_cast q)
    exact r (by simpa [bracket] using a.symm)
  exact size_zero v ((size_le (k := k) (c := c) v).trans (by rw [e,mul_zero]))

def metric (k : ℕ) (c : ℝ) (N m : ℕ) [NeZero N] [NeZero m] :
    System N m ≃ₗ[ℂ] System N m :=
  LinearEquiv.ofBijective (gram k c N m)
    ⟨gram_injective,LinearMap.injective_iff_surjective.mp gram_injective⟩

include a in
theorem Parameters.zero : Parameters 0 c 1 B :=
  ⟨a.length,by norm_num,a.aspect,by norm_num⟩

include a in
theorem graph_compare (v : System N m) :
    graph k c v ≤ compareCost B * size k D c t v :=
  (graph_le v).trans (size_compare a.zero a v)

include a in
theorem compare_graph (v : System N m) :
    size k D c t v ≤ 5*compareCost B * graph k c v :=
  (size_compare a a.zero v).trans ((mul_le_mul_of_nonneg_left (size_le v)
    (by linarith [compare_ge B])).trans_eq (by ring))

end KSVacuum.Uneven.Slab
