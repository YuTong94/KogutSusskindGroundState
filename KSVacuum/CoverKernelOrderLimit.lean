import KSVacuum.CoverKernelReplicaValues

/-!
# Existence and exponential convergence of the rooted scalar at every periodic parent field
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

def orderAt (P : Mesh k N M T n m l) (w : Window k) (α A γ J B : ℝ)
    (D : Responses g f c) (G : Entries) (V : Edge n m l → GroupQ)
    (j : ℕ) (v : Energy.Lattice) (i : ℕ) :=
  (P.replica i).parentOrder w α A γ J B D G (V ∘ (P.replica_tiling i).parent.edge) j
    (project (n*replicaFactor i) (m*replicaFactor i) (l*replicaFactor i) v)

def coverOrder (P : Mesh k N M T n m l) (w : Window k) (α A γ J B : ℝ)
    (D : Responses g f c) (G : Entries) (V : Edge n m l → GroupQ)
    (j : ℕ) (v : Energy.Lattice) :=
  limUnder atTop (orderAt P w α A γ J B D G V j v)

theorem error_decay {ν U : ℝ} (e : 0 < ν) :
    Tendsto (fun i : ℕ => U * exp (-ν * (i:ℝ))) atTop (𝓝 0) := by
  have a : Tendsto (fun i : ℕ => -ν * (i:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos e)
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp a).const_mul U

include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ hj

theorem order_extension (i : ℕ) (e : MeshTiling (P.replica i) Q) (a : MeshTiling P Q) :
    |orderAt P w α A γ J B D G V j v i -
      Q.parentOrder w α A γ J B D G (V ∘ a.parent.edge) j (project n' m' l' v)| ≤
        orderPrice w α A γ J B * exp (-orderRate w α A γ J B * i) := by
  let u := P.replica_tiling i
  have y := e.order_bound w (V ∘ u.parent.edge) (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc (g₀.tiled u.child) s₀ p lγ cells t bB (u.parent.curvature b₀) (u.parent.fits size)
    small (g₁.tiled u.child) (replica_fits i) v j hj
  rw [Function.comp_assoc,u.parent.edge_comp e.parent a.parent] at y
  exact y

theorem order_limit :
    Tendsto (orderAt P w α A γ J B D G V j v) atTop
      (𝓝 (coverOrder P w α A γ J B D G V j v)) := by
  have a := (order_range (P:=P) w V q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small).1
  refine stabilize_limit (error_decay (U:=orderPrice w α A γ J B) a) ?_
  refine Eventually.of_forall fun i => ?_
  filter_upwards [eventually_ge_atTop i] with k u
  exact order_extension (P:=P) w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ v hj
    i (P.replica_nested u) (P.replica_tiling k)

theorem order_error_limit {L : ℕ} (s : FitsWindow n m l L) :
    |P.parentOrder w α A γ J B D G V j (project n m l v) -
      coverOrder P w α A γ J B D G V j v| ≤
      orderPrice w α A γ J B * exp (-orderRate w α A γ J B * L) := by
  have a := order_limit (P:=P) w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ v hj
  exact le_of_tendsto (a.const_sub _).abs (Eventually.of_forall fun i =>
    (P.replica_tiling i).order_bound w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small
      g₁ s v j hj)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
