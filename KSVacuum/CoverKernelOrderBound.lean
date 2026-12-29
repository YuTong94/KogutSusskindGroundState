import KSVacuum.CoverKernelOrderRange
import KSVacuum.VarianceSymmetryReplicatedValue

/-!
# The physical repeated-period estimate for every parent order through four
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

open Hessian.Cover.Compare
attribute [local irreducible] inputPeriodRate inputPeriodCost rootRate rootPrice bulkMultiplicity

include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small

theorem marked_bound (g₁ : RepeatingLower N M T G)
    {L : ℕ} (s : FitsWindow n m l L) (i : Q.BulkRoot) (j : ℕ) (hj : j ≤ 3) :
    |P.bulkRootCoefficient w α A γ J B D G V (h.bulk i) j -
      Q.bulkRootCoefficient w α A γ J B D G (V ∘ h.parent.edge) i j| ≤
      markedPrice w α A γ J B * exp (-orderRate w α A γ J B * L) := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  have u := P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
  have v := Q.physical_split (V ∘ h.parent.edge) w s₀ p lγ t r₁ r₂ grid hc cells bB
    (h.parent.curvature b₀) (h.parent.fits size) small
  obtain ⟨a,b⟩ := input_period_range (P:=P) w V q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small
  exact (h.paired s).at_zero (a:=a) (b:=u.decay) (s:=u.price) (c:=b)
    u.split v.split u.localized v.localized
    (h.repeated_inputs w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ s)
    (Nat.cast_nonneg _) i hj

attribute [local irreducible] orderRate markedPrice

theorem order_bound (g₁ : RepeatingLower N M T G)
    {L : ℕ} (s : FitsWindow n m l L) (v : Energy.Lattice) (j : ℕ) (hj : j ≤ 4) :
    |P.parentOrder w α A γ J B D G V j (project n m l v) -
      Q.parentOrder w α A γ J B D G (V ∘ h.parent.edge) j (project n' m' l' v)| ≤
      orderPrice w α A γ J B * exp (-orderRate w α A γ J B * L) := by
  rw [← h.parent.vertex_project v]
  have b := (marked_range (P:=P) w V q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small).2
  have z := mul_nonneg b (exp_pos (-orderRate w α A γ J B * L)).le
  rw [orderPrice,mul_assoc]
  cases j with
  | zero =>
    rw [parentOrder,parentOrder,h.parentValue w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small,
      sub_self,abs_zero]
    exact mul_nonneg (bulkMultiplicity_nonneg k) z
  | succ j =>
    exact h.order_error w V _ z (fun i =>
      h.marked_bound w V q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ s i j (by omega))

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
