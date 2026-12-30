import KSVacuum.WeakMaxwellMoment

/-!
# The aggregate third length moment over all roots, colours and ordered pairs
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}

abbrev RouteSlot (L n : ℕ) := (Vert L L n × Fin 3) × Index × Index

variable {L n : ℕ} (A : Index → ℍ)

def pairF (Y : Responses g f c) (i : RouteSlot L n) : Weak.Tensor :=
  tensorAt i.1.2 (Y.matrix (root i.1.1) i.2.1 i.2.2)

def firstRoute (i : RouteSlot L n) := route A (root i.1.1) i.2.1

def secondRoute (i : RouteSlot L n) := route A (root i.1.1) i.2.2

def moment (Y : Responses g f c) (i : RouteSlot L n) :=
  ‖pairF Y i‖ * wordCost (firstRoute A i) (secondRoute A i) ^ 3

theorem moment_nonneg (i : RouteSlot L n) : 0 ≤ moment A D i := by
  unfold moment wordCost
  positivity

theorem moment_at (p : 0 < γ) (x : Vert L L n × Fin 3) (w : Index × Index) :
    moment A D (x,w) ≤ lengthPrice γ * weightedEntries (root x.1) γ
      (D.matrix (root x.1)) w := by
  simp only [moment,pairF,firstRoute,secondRoute]
  exact weighted_moment A (root x.1) p x.2 (D.matrix (root x.1)) w

private theorem summarize {I : Type} (f g : I → ℝ) (C : ℝ) (h : Summable g)
    (q : (∑' i, g i) ≤ J) (p : 0 ≤ C) (u : ∀ i, 0 ≤ f i) (w : ∀ i, f i ≤ C * g i) :
    Summable f ∧ (∑' i, f i) ≤ C * |J| := by
  have r := h.mul_left C
  have b := Summable.of_nonneg_of_le u w r
  refine ⟨b,(b.tsum_le_tsum w r).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (q.trans (le_abs_self J)) p

theorem moment_cell (s : Assignment D γ J K) (p : 0 < γ) (x : Vert L L n × Fin 3) :
    Summable (fun w => moment A D (x,w)) ∧
      (∑' w, moment A D (x,w)) ≤ lengthPrice γ * |J| := by
  have h := s.weight (root x.1)
  exact summarize (fun w => moment A D (x,w)) _ (lengthPrice γ) h.1 h.2
    (lengthPrice_nonneg _) (fun w => moment_nonneg A (D := D) (x,w)) (moment_at A p x)

variable [NeZero L] [NeZero n]

theorem moment_sum (s : Assignment D γ J K) (p : 0 < γ) :
    Summable (moment (L := L) (n := n) A D) :=
  (summable_prod_of_nonneg (moment_nonneg A)).mpr
    ⟨fun x => (moment_cell A s p x).1,(hasSum_fintype _).summable⟩

theorem moment_le (s : Assignment D (Mesh.rateOf β) (Mesh.matrixPrice B β) K)
    (p : 0 < Mesh.rateOf β) :
    (∑' i : RouteSlot L n, moment A D i) ≤ wordPrice β B * Fintype.card (Vert L L n) := by
  rw [(moment_sum (L := L) (n := n) A s p).tsum_prod,
    tsum_fintype (fun x : Vert L L n × Fin 3 => ∑' w, moment A D (x,w))]
  refine (sum_le_sum fun x _ => (moment_cell A s p x).2).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,nsmul_eq_mul,wordPrice]
  ring

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
