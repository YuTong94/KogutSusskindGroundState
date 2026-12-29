import KSVacuum.CoverKernelOrderOne
import KSVacuum.VarianceSymmetryStationary

/-!
# Exponential comparison of the first corrected parent order on repeated physical meshes
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Cover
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

open Hessian.Cover.Physical
include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small

theorem first_order (g₁ : RepeatingLower N M T G)
    {L : ℕ} (s : FitsWindow n m l L) (v : Energy.Lattice) :
    |P.parentOrder w α A γ J B D G V 1 (project n m l v) -
      Q.parentOrder w α A γ J B D G (V ∘ h.parent.edge) 1 (project n' m' l' v)| ≤
        bulkMultiplicity k * firstPrice w α A γ J B * exp (-firstRate w α A γ J B*L) := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  have a := P.classical_well V w s₀ p lγ t (σ:=1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have b := Q.classical_well (V ∘ h.parent.edge) w s₀ p lγ t (σ:=1) (by simp)
    r₁ r₂ grid hc cells bB (h.parent.curvature b₀) (h.parent.fits size) small
  have u := first P w V s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
  have y := first Q w (V ∘ h.parent.edge) s₀ p lγ t r₁ r₂ grid hc cells bB
    (h.parent.curvature b₀) (h.parent.fits size) small
  have z := b₀.mono (small.trans (curvatureLimit_le ..))
  rw [← h.parent.vertex_project v]
  exact h.order_one w V a b (free_pos bB w α A γ J)
    (h.classical_force w V q₁ q₂ grid hc g₀ s₀ p lγ cells z 1) g₁ u y s _

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
