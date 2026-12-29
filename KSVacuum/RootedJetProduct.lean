import KSVacuum.RootedJetOrder

/-!
# Only linear terms enter the first possible degree of a product
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Haar.Forest.Rect.Jets
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r m : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}

namespace FlatJet

theorem through_mul {p q : E → ℝ}
    (a : MatchJet z n f g) (b : MatchJet z m p q)
    (c : FlatJet z n g) (d : FlatJet z m p) :
    MatchJet z (n+m) (fun x => f x*p x) (fun x => g x*q x) := by
  have t := (of_match a).mul d
  rw [show n+1+m = n+m+1 by omega] at t
  have v := c.mul (of_match b)
  rw [← Nat.add_assoc] at v
  refine to_match ?_ (a.left.mul b.left) (a.right.mul b.right)
  convert t.add v using 1
  funext x
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

variable {I : Type} {u v : I → E → ℝ} {s : Finset I}

theorem product (h : ∀ i ∈ s, FlatJet z 1 (u i)) :
    FlatJet z s.card (fun x => ∏ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,card_empty] using constant z 1
  | @insert i s e ih =>
    simp only [prod_insert e,card_insert_of_notMem e]
    rw [Nat.add_comm]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem product_jet (l : ∀ i ∈ s, FlatJet z 1 (u i))
    (r : ∀ i ∈ s, FlatJet z 1 (v i)) (h : ∀ i ∈ s, MatchJet z 1 (u i) (v i)) :
    MatchJet z s.card (fun x => ∏ i ∈ s, u i x) (fun x => ∏ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact MatchJet.same contDiffAt_const _
  | @insert i s e ih =>
    have j := ih (fun x hx => l x (mem_insert_of_mem hx)) (fun x hx => r x (mem_insert_of_mem hx))
      (fun x hx => h x (mem_insert_of_mem hx))
    simp only [prod_insert e,card_insert_of_notMem e,show s.card+1 = 1+s.card by omega]
    exact through_mul (h i (mem_insert_self ..)) j (r i (mem_insert_self ..))
      (product fun x hx => l x (mem_insert_of_mem hx))

end FlatJet

end KSVacuum.Perturbed.Variance.Roots
