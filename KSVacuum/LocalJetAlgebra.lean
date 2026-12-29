import KSVacuum.LocalJetSum

/-!
# Spatial bounds under scaling and sums of arbitrary finite families
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}

theorem entry_scale (h : ContDiffAt ℝ ∞ f x) (j : Fin n → I) (u : ℝ) :
    entry (fun y => u*f y) x j = u*entry f x j := by
  let L : ℝ →L[ℝ] ℝ := u • ContinuousLinearMap.id ℝ ℝ
  change entry (L ∘ f) x j = _
  rw [entry,L.iteratedFDeriv_comp_left h (by simp)]
  rfl

namespace Spatial

theorem add (a : Spatial G α n B x f) (b : Spatial G α n C x g) :
    Spatial G α n (B+C) x (fun y => f y + g y) := by
  refine ⟨a.smooth.add b.smooth,add_nonneg a.pos b.pos,?_⟩
  intro r e j u v
  change |entry (f+g) x j| ≤ _
  rw [entry_add j (a.smooth.of_le (by simp)) (b.smooth.of_le (by simp)),add_mul]
  exact combine (a.estimate _ e j u v) (b.estimate _ e j u v)

theorem scale (a : Spatial G α n B x f) (z : ℝ) :
    Spatial G α n (|z| * B) x (fun y => z*f y) := by
  refine ⟨contDiffAt_const.mul a.smooth,mul_nonneg (abs_nonneg _) a.pos,?_⟩
  intro r e j u v
  rw [entry_scale a.smooth,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.estimate _ e j u v) (abs_nonneg _)

theorem sub (a : Spatial G α n B x f) (b : Spatial G α n C x g) :
    Spatial G α n (B+C) x (fun y => f y - g y) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,sub_eq_add_neg] using a.add (b.scale (-1))

theorem sum {J : Type} {S : Finset J} {F : J → (I → ℝ) → ℝ}
    (b : 0 ≤ B) (a : ∀ i ∈ S, Spatial G α n B x (F i)) :
    Spatial G α n (S.card*B) x (fun y => ∑ i ∈ S, F i y) := by
  refine ⟨ContDiffAt.sum (fun i hi => (a i hi).smooth),by positivity,?_⟩
  intro r e j u v
  simp only [← Finset.sum_apply,entry_sum j S (fun i hi => (a i hi).smooth.of_le (by simp))]
  simp only [Finset.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i hi => (a i hi).estimate _ e j u v).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_assoc]

end Spatial

end KSVacuum.Hessian.Coordinates
