import KSVacuum.VarianceRootRepeatedPull
import KSVacuum.CoverKernelOrderPhysical

/-!
# Uniform comparison of the actual periodic inputs at arbitrary free arrays
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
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

open Hessian.Coordinates Perturbed.Variance.Roots

def inputPeriodRate (w : Window k) (α A γ J B : ℝ) :=
  repeatedBlockRate (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B) 3

def inputPeriodCost (w : Window k) (α A γ J B : ℝ) :=
  repeatedBlockCost (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B) 3

attribute [local irreducible] repeatedBlockRate repeatedBlockCost rowCost eleven

include q₁ q₂ grid hc s₀ p lγ cells t bB b₀ size small

include P in
theorem input_period_range :
    0 < inputPeriodRate w α A γ J B ∧ 0 ≤ inputPeriodCost w α A γ J B := by
  have a := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  exact repeated_block_range a (free_pos bB w α A γ J) (lt_min p lγ)
    (B := eleven w α A γ J) (fun _ => P.leading_orders V w s₀ p lγ cells b₀ small)

include g₀ in
theorem repeated_inputs (g₁ : RepeatingLower N M T G)
    {L : ℕ} (s : FitsWindow n m l L) (x : P.Scalar → ℝ) (i : Q.BulkRoot) (r : ℕ) :
    |P.bulkRootInputs w α A γ J B D G V (h.bulk i) r x -
      Q.bulkRootInputs w α A γ J B D G (V ∘ h.parent.edge) i r (x ∘ h.scalar)| ≤
        inputPeriodCost w α A γ J B * exp (-inputPeriodRate w α A γ J B * L) := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  have a := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have b := Q.classical_well (V ∘ h.parent.edge) w s₀ p lγ t (σ := 1) (by simp)
    r₁ r₂ grid hc cells bB (h.parent.curvature b₀) (h.parent.fits size) small
  have e := h.classical_force w V q₁ q₂ grid hc g₀ s₀ p lγ cells
    (b₀.mono (small.trans (curvatureLimit_le ..))) 1
  exact repeated_pull (ρ := h.residual) (τ := h.raw) (W := P.rawTerm w G V)
    (W' := Q.rawTerm w G (V ∘ h.parent.edge)) (B := eleven w α A γ J)
    a b (free_pos bB w α A γ J) (cube_limit ..) (lt_min p lγ)
    (fun _ => P.leading_orders V w s₀ p lγ cells b₀ small)
    (fun _ => Q.leading_orders (V ∘ h.parent.edge) w s₀ p lγ cells (h.parent.curvature b₀) small)
    e (h.scalar_window s) (h.raw_values w V g₁) x i r

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
