import KSVacuum.VarianceSymmetryDeckCoefficients
import KSVacuum.VarianceSymmetryOrders

/-!
# Deck translations of the homotopy integral and of each parent root
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n' m' l' → GroupQ)

open Perturbed.Variance
variable (z : Vert n' m' l') (hz : h.parent.vertex z = 0)

variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (b₀ : Curvature V δ)
    (size : FitsWindow n' m' l' (depthAt w α A γ J B))
    (small : δ ≤ curvatureLimit w α A γ J B)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small

theorem deck_saddleField (s : ℝ) (hs : |s| ≤ 1) :
    Q.saddleField w α A γ J B D G s (V ∘ (h.deckMorph z hz).top) =
      Q.saddleField w α A γ J B D G s V ∘ (h.deckMorph z hz).bottom := by
  rw [Mesh.saddleField,h.deck_saddle w V z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small s hs]
  exact h.translated_fields w V z hz _

theorem deck_child (x : Vert N' M' T') :
    Q.childValue w α A γ J B D G (V ∘ (h.deckMorph z hz).top) x =
      Q.childValue w α A γ J B D G V (x+h.shift z) := by
  unfold Mesh.childValue
  refine congrArg₂ (fun a b : ℝ => a+b) ?_ ?_
  · rw [h.deck_saddleField w V z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small 0 (by simp)]
    exact sum_congr rfl fun i _ => h.child.datum_shift _ q₁ q₂ grid hc _ (h.shift_zero hz) x i
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro s hs
  unfold Mesh.pathRoot higherAt
  refine sum_congr rfl fun i hi => ?_
  change evaluate (G 0 i) (root x) (Q.saddleField w α A γ J B D G s (V ∘ (h.deckMorph z hz).top)) =
    evaluate (G 0 i) (root (x+h.shift z)) (Q.saddleField w α A γ J B D G s V)
  rw [h.deck_saddleField w V z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small s ((abs_of_nonneg hs.1).le.trans hs.2)]
  exact h.child.evaluate_shift _ _ (h.shift_zero hz) (g₀ i hi) x

theorem deck_parentValue (v : Vert n' m' l') :
    Q.parentValue w α A γ J B D G (V ∘ (h.deckMorph z hz).top) v =
      Q.parentValue w α A γ J B D G V (v+z) := by
  unfold Mesh.parentValue Mesh.gather
  apply sum_bij (fun x _ => x + h.shift z)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(h.shift_cell hz x).trans (congrArg (· + z) (mem_filter.mp hx).2)⟩
  · exact fun _ _ _ _ r => add_right_cancel r
  · intro x hx
    have r := h.shift_cell hz (x - h.shift z)
    rw [sub_add_cancel,(mem_filter.mp hx).2] at r
    exact ⟨x-h.shift z,mem_filter.mpr ⟨mem_univ _,add_right_cancel r.symm⟩,sub_add_cancel ..⟩
  exact fun x _ => h.deck_child w V z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small x

theorem deck_parentOrder (g₁ : RepeatingLower N M T G) (v : Vert n' m' l')
    (j : ℕ) (hj : j ≤ 4) :
    Q.parentOrder w α A γ J B D G (V ∘ (h.deckMorph z hz).top) j v =
      Q.parentOrder w α A γ J B D G V j (v+z) := by
  cases j with
  | zero => exact h.deck_parentValue w V z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small v
  | succ i => exact h.deck_parentCoefficient w V z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ v i (by omega)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
