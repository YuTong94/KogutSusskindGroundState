import KSVacuum.CoverKernelRaw
import KSVacuum.CoverKernelFirstChart
import KSVacuum.CoverKernelOrderSum
import KSVacuum.CoverKernelApart
import KSVacuum.CoverKernelRepeatOpen

/-!
# First parent coefficient comparison from the repeated force identity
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

open Metric Hessian.Coordinates Hessian.Cover.Physical

variable (a : Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B)
      (rowCost w α A γ J) (multiplicity k*8) (freeRadius w α A γ J B)
      (variationBound w α A γ J) 3 (P.classical w D G 1 V))
    (b : Well Q.scalarGrid (2*min α γ) (Linearized.gapConstant k B)
      (rowCost w α A γ J) (multiplicity k*8) (freeRadius w α A γ J B)
      (variationBound w α A γ J) 3 (Q.classical w D G 1 (V ∘ h.parent.edge)))
    (r : 0 < freeRadius w α A γ J B)
    (e : ∀ x : P.Scalar → ℝ, x ∈ closedBall 0 (freeRadius w α A γ J B) →
      Coordinates.force (Q.classical w D G 1 (V ∘ h.parent.edge)) (x ∘ h.scalar) =
        Coordinates.force (P.classical w D G 1 V) x ∘ h.scalar)
    (g₁ : RepeatingLower N M T G)


include a b r e g₁

theorem order_one (u : First P w V α A γ J B D G)
    (v : First Q w (V ∘ h.parent.edge) α A γ J B D G)
    {L : ℕ} (s : FitsWindow n m l L) (x : Vert n' m' l') :
    |P.parentOrder w α A γ J B D G V 1 (h.parent.vertex x) -
      Q.parentOrder w α A γ J B D G (V ∘ h.parent.edge) 1 x| ≤
        bulkMultiplicity k * firstPrice w α A γ J B * exp (-firstRate w α A γ J B*L) := by
  rw [mul_assoc]
  have p := mul_nonneg u.price.2 (exp_pos (-firstRate w α A γ J B*L)).le
  refine h.order_error w V x (j:=0) p ?_
  rintro (i|i)
  · change |P.bulkRootCoefficient w α A γ J B D G V (.inl (h.raw i)) 0 - _| ≤ _
    have t : Q.saddle w α A γ J B D G 1 (V ∘ h.parent.edge) =
        P.saddle w α A γ J B D G 1 V ∘ h.scalar := copy_stationary a b e
    rw [u.raw,v.raw,t,h.raw_values w V g₁,sub_self,abs_zero]
    exact p
  exact u.compare_chart v h.residual (h.scalar_window s) (copy_hessian a b e r) i

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
