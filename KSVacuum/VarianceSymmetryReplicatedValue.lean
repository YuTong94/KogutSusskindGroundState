import KSVacuum.VarianceSymmetryStationary

/-!
# The order-zero parent value is exactly preserved by repeated periods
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
    (w : Window k) (V : Edge n m l → GroupQ)

variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (b₀ : Curvature V δ)
    (size : FitsWindow n m l (depthAt w α A γ J B))
    (small : δ ≤ curvatureLimit w α A γ J B)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

theorem gather {F : Vert N M T → ℝ} {Z : Vert N' M' T' → ℝ}
    (eq : ∀ x, Z x = F (h.child.vertex x)) (v : Vert n' m' l') :
    Q.gather Z v = P.gather F (h.parent.vertex v) := by
  unfold Mesh.gather
  apply sum_bij (fun y _ => h.child.vertex y)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(h.cell x).symm.trans (congrArg _ (mem_filter.mp hx).2)⟩
  · intro x hx y hy e
    exact h.child_unique ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  · intro x hx
    obtain ⟨y,t,u⟩ := h.child_exists x v (mem_filter.mp hx).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,t⟩,u⟩
  exact fun x _ => eq x

include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small

theorem pathRoot (x : Vert N' M' T') (s : ℝ) (hs : |s| ≤ 1) :
    Q.pathRoot w α A γ J B D G (V ∘ h.parent.edge) x s =
      P.pathRoot w α A γ J B D G V (h.child.vertex x) s := by
  unfold Mesh.pathRoot higherAt
  refine sum_congr rfl fun i hi => ?_
  change evaluate (G 0 i) (root x) (Q.saddleField w α A γ J B D G s (V ∘ h.parent.edge)) =
    evaluate (G 0 i) (root (h.child.vertex x)) (P.saddleField w α A γ J B D G s V)
  rw [h.saddleField w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small s hs]
  exact h.child.evaluate_project (g₀ i hi) _ _

theorem childValue (x : Vert N' M' T') :
    Q.childValue w α A γ J B D G (V ∘ h.parent.edge) x =
      P.childValue w α A γ J B D G V (h.child.vertex x) := by
  unfold Mesh.childValue
  refine congrArg₂ (fun a b : ℝ => a+b) ?_ ?_
  · rw [h.saddleField w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small 0 (by simp)]
    exact sum_congr rfl fun i _ => h.child.datum_project q₁ q₂ grid hc _ x i
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro s hs
  exact h.pathRoot w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small x s ((abs_of_nonneg hs.1).le.trans hs.2)

theorem parentValue (v : Vert n' m' l') :
    Q.parentValue w α A γ J B D G (V ∘ h.parent.edge) v =
      P.parentValue w α A γ J B D G V (h.parent.vertex v) :=
  h.gather (h.childValue w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small) v

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
