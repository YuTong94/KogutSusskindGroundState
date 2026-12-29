import KSVacuum.VarianceSymmetryPhysicalForce
import KSVacuum.VarianceSymmetryReplicate
import KSVacuum.RectHomotopyCells

/-!
# Exact replication of the constrained stationary point at all homotopy parameters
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

open Hessian.Cover

omit [NeZero N] in
theorem lift_period {r : ℕ} (q : g.Repeats N X) (h : N ∣ r) : ∃ Z, g.Repeats r Z := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨X*u,repeat_period q u⟩

include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small

theorem saddle (s : ℝ) (hs : |s| ≤ 1) :
    Q.saddle w α A γ J B D G s (V ∘ h.parent.edge) =
      P.saddle w α A γ J B D G s V ∘ h.scalar := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  have a := P.classical_well V w s₀ p lγ t hs q₁ q₂ grid hc cells bB b₀ size small
  have b := Q.classical_well (V ∘ h.parent.edge) w s₀ p lγ t hs r₁ r₂ grid hc cells bB
    (h.parent.curvature b₀) (h.parent.fits size) small
  have v := b₀.mono (small.trans (curvatureLimit_le ..))
  exact copy_stationary a b (h.classical_force w V q₁ q₂ grid hc g₀ s₀ p lγ cells v s)

theorem saddleField (s : ℝ) (hs : |s| ≤ 1) :
    Q.saddleField w α A γ J B D G s (V ∘ h.parent.edge) =
      P.saddleField w α A γ J B D G s V ∘ h.child.edge := by
  rw [Mesh.saddleField,h.saddle w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small s hs]
  exact h.fields w V _

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
