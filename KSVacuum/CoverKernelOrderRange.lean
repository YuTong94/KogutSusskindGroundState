import KSVacuum.CoverKernelMatchedLimit
import KSVacuum.CoverKernelPairing
import KSVacuum.VarianceRootRepeatedPhysical

/-!
# Uniform transfer constants for every corrected rooted order of the physical mesh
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

def orderRate (w : Window k) (α A γ J B : ℝ) :=
  endRate (inputPeriodRate w α A γ J B) (rootRate w α A γ J B)

def markedPrice (w : Window k) (α A γ J B : ℝ) :=
  endPrice (multiplicity k*8) (rootRate w α A γ J B) (rootPrice w α A γ J B)
    (inputPeriodCost w α A γ J B) (bulkMultiplicity k) 3

def orderPrice (w : Window k) (α A γ J B : ℝ) :=
  bulkMultiplicity k * markedPrice w α A γ J B

theorem paired {L : ℕ} (s : FitsWindow n m l L) :
    Correspondence P.scalarGrid Q.scalarGrid h.scalar h.bulk P.bulkRootLabel Q.bulkRootLabel
      L (multiplicity k*8) (bulkMultiplicity k) 3 :=
  ⟨(P.volume 0).2,(Q.volume 0).2,by positivity,h.scalar_pairing s,h.bulk_pairing s,
    P.bulk_root_count,Q.bulk_root_count,bulkMultiplicity_nonneg k⟩

include q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small

include P in
theorem marked_range :
    0 < orderRate w α A γ J B ∧ 0 ≤ markedPrice w α A γ J B := by
  have u := P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
  obtain ⟨a,b⟩ := input_period_range (P:=P) w V q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small
  exact ⟨end_pos a u.decay,end_nonneg (by positivity) u.decay u.price b _ _⟩

include P in
theorem order_range :
    0 < orderRate w α A γ J B ∧ 0 ≤ orderPrice w α A γ J B := by
  obtain ⟨a,b⟩ := marked_range (P:=P) w V q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small
  exact ⟨a,mul_nonneg (bulkMultiplicity_nonneg k) b⟩

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
