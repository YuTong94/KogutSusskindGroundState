import KSVacuum.CoverKernelOrderLimit
import KSVacuum.VarianceSymmetryCompatibility

/-!
# Independence of the scalar cover prescription from the chosen period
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

open Filter Topology
attribute [local irreducible] orderRate orderPrice
variable (g₁ : RepeatingLower N M T G) (v : Energy.Lattice) {j : ℕ} (hj : j ≤ 4)

include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ hj

theorem order_invariant :
    coverOrder P w α A γ J B D G V j v =
      coverOrder Q w α A γ J B D G (V ∘ h.parent.edge) j v := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  have a := order_limit (P:=P) w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ v hj
  have b := order_limit (P:=Q) w (V ∘ h.parent.edge) r₁ r₂ grid hc (g₀.tiled h.child)
    s₀ p lγ cells t bB (h.parent.curvature b₀) (h.parent.fits size) small (g₁.tiled h.child) v hj
  have r := (order_range (P:=P) w V q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small).1
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto' (a.sub b).abs (error_decay (U:=orderPrice w α A γ J B) r)
  intro i
  have z := order_extension (P:=P) w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ v hj
    i (h.aligned i) (h.trans (Q.replica_tiling i))
  unfold orderAt
  rw [Function.comp_assoc,h.parent.edge_comp (Q.replica_tiling i).parent
    (h.trans (Q.replica_tiling i)).parent]
  exact z

theorem order_cover {L : ℕ} (s : FitsWindow n' m' l' L) :
    |Q.parentOrder w α A γ J B D G (V ∘ h.parent.edge) j (project n' m' l' v) -
      coverOrder P w α A γ J B D G V j v| ≤
      orderPrice w α A γ J B * exp (-orderRate w α A γ J B * L) := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  rw [h.order_invariant w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ v hj]
  exact order_error_limit (P:=Q) w (V ∘ h.parent.edge) r₁ r₂ grid hc (g₀.tiled h.child)
    s₀ p lγ cells t bB (h.parent.curvature b₀) (h.parent.fits size) small (g₁.tiled h.child) v hj s

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
