import KSVacuum.CoverKernelAligned
import KSVacuum.CoverKernelBalances
import KSVacuum.LocalJetVariationBound

/-!
# Passing from repeated inputs to agreement only on a local patch
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}


theorem Aligned.discrepancy (z : Aligned H p j S R x y) (a : 0 ≤ β) (k : J) :
    |(x ∘ p) k - y k| ≤ 2*R*exp (-(β/2)*S) * exp (β/2*H.d j k) := by
  have r := (norm_nonneg _).trans z.small
  by_cases e : H.d j k < S
  · rw [Function.comp_apply,z.same k e,sub_self,abs_zero]
    positivity
  rw [mul_assoc,← exp_add]
  apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ 2*R by positivity)
    (one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt e) a])))
  have t := (norm_le_pi_norm x (p k)).trans z.small
  have u := (norm_le_pi_norm y k).trans z.large
  rw [Real.norm_eq_abs] at t u
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add t u)

def initialCost (V β B C R : ℝ) (d : ℕ) := C + B*price V β d*(2*R)

theorem of_repeated (geo : H.Growth V d) (v : 0 ≤ V)
    (a : 0 ≤ α) (b : 0 < β) (c : 0 ≤ C) (r : 0 ≤ R)
    (u : ∀ y, Test y 8 (attenuate H β j) B g)
    (t : ∀ x, |f x - g (x ∘ p)| ≤ C * exp (-α*L)) :
    Similar H p j L R (min α (β/2)) (initialCost V β B C R d) f g := by
  intro S s e x y h
  have w := Test.variation_on (convex_univ (𝕜:=ℝ) (E:=J → ℝ)) (fun z _ => u z) (by norm_num)
    geo v b (le_refl (β/2)) (show 0 ≤ 2*R*exp (-(β/2)*S) by positivity)
    (Set.mem_univ (x ∘ p)) (Set.mem_univ y) (h.discrepancy b.le)
  have z := mul_nonneg (mul_nonneg (u y).pos (price_nonneg v b d)) (mul_nonneg zero_le_two r)
  rw [← mul_assoc] at w
  rw [initialCost,add_mul]
  refine (abs_sub_le _ (g (x ∘ p)) _).trans (add_le_add (relax c le_rfl ?_ (t x))
    (relax z le_rfl ?_ w))
  · linarith only [mul_le_mul_of_nonneg_left (show S ≤ L by linarith only [e,s]) a,
      mul_le_mul_of_nonneg_right (min_le_left α (β/2)) s]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) s

end Compare

end KSVacuum.Hessian.Cover
