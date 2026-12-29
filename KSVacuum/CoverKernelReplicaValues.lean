import KSVacuum.CoverKernelMultiple
import KSVacuum.CoverKernelOrderBound
import KSVacuum.VarianceSymmetryComparison

/-!
# Closing the comparison hypothesis for the sequence of actual repeated meshes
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
    (w : Window k)

open Filter Topology

variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
    (g₁ : RepeatingLower N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B)
    (size : FitsWindow n m l (depthAt w α A γ J B))
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] orderRate orderPrice
include q₁ q₂ grid hc g₀ g₁ s₀ p lγ cells t bB size

theorem values {L : ℕ} (s : FitsWindow n m l L) :
    h.ValuesClose w α A γ J B D G (curvatureLimit w α A γ J B/2) L
      (orderRate w α A γ J B) (orderPrice w α A γ J B) :=
  fun v j hj V b₀ => h.order_bound w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size
    (half_le_self (curvatureLimit_pos bB w α A γ J).le) g₁ s v j hj

theorem replicated_values (i : ℕ) (e : MeshTiling (P.replica i) Q) :
    e.ValuesClose w α A γ J B D G (curvatureLimit w α A γ J B/2) i
      (orderRate w α A γ J B) (orderPrice w α A γ J B) :=
  e.values w (repeat_period q₁ _) (repeat_period q₂ _) grid hc
    (g₀.tiled (P.replica_tiling i).child) (g₁.tiled (P.replica_tiling i).child)
    s₀ p lγ cells t bB ((P.replica_tiling i).parent.fits size) (replica_fits i)

theorem replica_values {L : ℕ} (s : FitsWindow n m l L) :
    P.ReplicaValues w α A γ J B D G L (orderRate w α A γ J B) (orderPrice w α A γ J B) := by
  constructor
  · exact Eventually.of_forall fun i =>
      (P.replica_tiling i).values w q₁ q₂ grid hc g₀ g₁ s₀ p lγ cells t bB size s
  exact Eventually.of_forall fun i => Eventually.of_forall fun _ a =>
    replicated_values (P:=P) w q₁ q₂ grid hc g₀ g₁ s₀ p lγ cells t bB size i (P.replica_nested a)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
