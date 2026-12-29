import KSVacuum.VarianceSymmetryWindow
import KSVacuum.VarianceSymmetryTransfer

/-!
# Transferring both physical logarithms from the finite grid to cover tensors and scalar
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k : ℕ} (w : Window k) {α A B β μ ρ R Q : ℝ}
  (p : 0 < α) (bB : 0 < B) (hρ : 0 < ρ) (ratio₀ : RatioOK k (ratePrice B β))
  (hR : 0 < R) (hμ : 0 < μ) (m₀ : μ ≤ rateOf β)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian


def outputBudget (w : Window k) (α A B β R μ E : ℝ) (K : ℕ → ℕ → ℝ) :=
  tensorPrice k R (curvatureLimit w α A (rateOf β) (matrixPrice B β) B / 2) μ E K

def coverCharge (w : Window k) (α A B β ρ R μ E H U : ℝ) (K : ℕ → ℕ → ℝ) :=
  parentCharge k (stepConstant w α A B β ρ) E |quadraticCost (matrixPrice B β)| K +
    (U + transferPrice k (tensorRate μ) (outputBudget w α A B β R μ E K) H)

/-- A common cover prediction for the restricted mass and the scalar integral.
The scalar S is kept distinct from the nonconstant coefficients F. -/
def CoverPrediction {n m l N M T : ℕ} (P : Mesh k N M T n m l)
    [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
    (w : Window k) (α A B β ρ z : ℝ)
    {d r : ℕ} {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}
    (D : Responses g f c) (D₁ : Responses g₁ f₁ c) (G : Entries)
    (V : Edge n m l → GroupQ) (F : Entries) (S η C W : ℝ) : Prop :=
  let L := P.restrictedMass w (activity D G z) (chord (threshold ρ z)) V
  let Z := ∫ x in P.integrationBox w α A (rateOf β) (matrixPrice B β) B,
    P.scalarIntegrand D G z V w x
  let predicted := S - Series.action D₁ F (k*z) V
  let error := W * Fintype.card (Vert N M T) * z^4
  Assignment D₁ (rateOf β) (matrixPrice B β) (8192*B) ∧ BoundedEntries F η C ∧
    L ≠ ⊤ ∧ 0 < L.toReal ∧ 0 < Z ∧ |log L.toReal - predicted| ≤ error ∧
      |log Z - predicted| ≤ error

variable {n m l N M T d r : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c ν δ E U H S z : ℝ}
  {D : Responses g f c} {D₁ : Responses g₁ f₁ c} {G F : Entries} {K : ℕ → ℕ → ℝ}
  (V : Edge n m l → GroupQ)

include P in
theorem volume_error {X Y Z C : ℝ} (h : 0 ≤ U)
    (a : |X-Y| ≤ C * Fintype.card (Vert N M T) * z^4)
    (b : |Y-Z| ≤ U * Fintype.card (Vert n m l) * z^4) :
    |X-Z| ≤ (C+U) * Fintype.card (Vert N M T) * z^4 := by
  rw [add_mul,add_mul]
  have s : (Fintype.card (Vert n m l):ℝ) ≤ Fintype.card (Vert N M T) := by
    exact_mod_cast P.volume_le
  exact (abs_sub_le _ _ _).trans (add_le_add a (b.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s h) (by positivity))))

variable (hz : 0 < z) (u₀ : k*z ≤ 1) (hν : 0 < ν) (hδ : 0 < δ)
  (red : ν ≤ entryRate (tensorRate μ) δ)
  (hU : 0 ≤ U) (a : P.WindowExtraction w α A B β ρ z R μ ν E K D D₁ G V)
  (b : BoundedEntries F (tensorRate μ) (outputBudget w α A B β R μ E K))
  (near : EntryClose (P.rescaledJets w α A (rateOf β) (matrixPrice B β) B D G (treeDepth ν z))
    F (logBox ν z) δ H)
  (scalar : |P.extractedScalar w α A (rateOf β) (matrixPrice B β) B D G z - S| ≤
    U * Fintype.card (Vert n m l) * exp (-δ*logBox ν z)/z)
include hμ hz u₀ hν hδ red hU a b near scalar

theorem window_to_cover :
    P.CoverPrediction w α A B β ρ z D D₁ G V F S (tensorRate μ)
      (outputBudget w α A B β R μ E K) (coverCharge w α A B β ρ R μ E H U K) := by
  obtain ⟨q,t,r⟩ := a
  obtain ⟨_,_,_,x,y,z₀,g,f⟩ := r
  have hk : 0 < k := by have := P.east.large; omega
  have e := near.transfer_four V D₁ z (tensorRate_pos hμ) t.admissible b.admissible
    hk hz u₀ hν hδ red le_rfl hU scalar
  have p := add_nonneg hU (transferPrice_nonneg k (outputBudget w α A B β R μ E K) H
    (tensorRate_pos hμ))
  exact ⟨q,b,x,y,z₀,P.volume_error p g e,P.volume_error p f e⟩

end KSVacuum.Haar.Forest.Rect.Mesh
