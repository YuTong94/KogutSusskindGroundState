import KSVacuum.VarianceRootLabelled

/-!
# Algebra and arbitrary finite sums of mixed labelled jets
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}

namespace Labelled
variable (h : Labelled G c α n B x i M f) (b : Labelled G c α n C x i M g)

theorem zero : Labelled G c α n 0 x i M (fun _ => 0) := by
  refine ⟨Test.constant (by simp) (fun _ => (exp_pos _).le),?_⟩
  intro j _
  exact (Test.constant (x := x) (n := n) (w := fun _ => 1) (A := 0)
    (B := 0*attenuate G α i j) (by simp) (fun _ => zero_le_one)).bound

theorem constant {z : ℝ} (v : |z| ≤ B) (t : ∀ j ∈ M, |z| ≤ B * attenuate G α i j) :
    Labelled G c α n B x i M (fun _ => z) :=
  ⟨Test.constant v (fun _ => (exp_pos _).le),fun j hj =>
    (Test.constant (x := x) (n := n) (w := fun _ => 1) (t j hj) (fun _ => zero_le_one)).bound⟩

include h

theorem scale (z : ℝ) : Labelled G c α n (|z| * B) x i M (fun y => z*f y) := by
  refine ⟨h.test.scale z,?_⟩
  intro j hj
  rw [mul_assoc]
  exact ((h.pin hj).scale z).bound

theorem neg : Labelled G c α n B x i M (fun y => - f y) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul] using h.scale (-1)

include b in
theorem add : Labelled G c α n (B+C) x i M (fun y => f y + g y) := by
  refine ⟨h.test.add b.test,?_⟩
  intro j hj
  rw [add_mul]
  exact ((h.pin hj).add (b.pin hj)).bound

include b in
theorem sub : Labelled G c α n (B+C) x i M (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using h.add b.neg

theorem product (a : Labelled G c α n C x i N g) :
    Labelled G c α n (2^n*B*C) x i (M ∪ N) (fun y => f y*g y) := by
  refine ⟨h.test.product a.test,?_⟩
  rintro k (hk|hk)
  · rw [show 2^n*B*C*attenuate G α i k = 2^n*(B*attenuate G α i k)*C by ring]
    exact ((h.pin hk).product a.test.plain).bound
  rw [mul_assoc (2^n*B)]
  exact (h.test.plain.product (a.pin hk)).bound

include b in
theorem mul : Labelled G c α n (2^n*B*C) x i M (fun y => f y*g y) :=
  (h.product b).forget Set.subset_union_left

omit h

theorem sum {F : J → (A → ℝ) → ℝ} {E : J → ℝ} (S : Finset J)
    (t : ∀ j ∈ S, Labelled G c α n (E j) x i M (F j)) :
    Labelled G c α n (∑ j ∈ S, E j) x i M (fun y => ∑ j ∈ S, F j y) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert j S hj ih =>
    have w := ih fun k hk => t k (mem_insert_of_mem hk)
    simp only [sum_insert hj]
    exact (t j (mem_insert_self ..)).add w

theorem uniform_sum {F : J → (A → ℝ) → ℝ} (S : Finset J)
    (t : ∀ j ∈ S, Labelled G c α n B x i M (F j)) :
    Labelled G c α n (S.card*B) x i M (fun y => ∑ j ∈ S, F j y) := by
  simpa only [sum_const,nsmul_eq_mul] using sum (E := fun _ => B) S t

end Labelled

end KSVacuum.Perturbed.Variance.Roots
