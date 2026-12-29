import KSVacuum.VarianceSymmetryParity
import KSVacuum.RootedJetGridRun

/-!
# One transition of the exact regular-history density calculation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridLevel

variable (U : GridLevel X Y c B β)

abbrev Links := Edge U.N U.M U.T → GroupQ
abbrev haar : Measure U.Links := product probability (Edge U.N U.M U.T)

def sites : ℝ := Fintype.card (Vert U.N U.M U.T)

def good (ρ z : ℝ) : Set U.Links := {V | Round V (threshold ρ z)}

def energy (G : Entries) (z : ℝ) (x : U.Links) := Series.action U.D G z x

def weight (G : Entries) (z : ℝ) (x : U.Links) := activity U.D G z x

theorem good_closed (ρ z : ℝ) : IsClosed (U.good ρ z) := by
  unfold good Round
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_const
  refine isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ?_ continuous_const
  have t : Continuous reprQ := continuous_subtypeVal
  have d : Continuous roundDistance :=
    continuous_const.mul (Real.continuous_arccos.comp Quaternion.continuous_re)
  exact d.comp (t.comp (((continuous_apply (x,i)).mul (continuous_apply (x+step i,j))).mul
    ((continuous_apply (x,j)).mul (continuous_apply (x+step j,i))).inv))

end GridLevel

namespace GridMove
variable (h : GridMove U V)

def Room (α A z : ℝ) := FitsWindow V.N V.M V.T (extractionDepth h.w α A B β (physicalRate h.w α A B β) z)

def charge (α A ρ : ℝ) := 2 * physicalCharge h.w α A B β ρ

def radius (α A : ℝ) := cubeRadius h.w α A (rateOf β) (matrixPrice B β) B

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth
attribute [local irreducible] CoverPrediction gridJetRate rootJetBudget

/-- The restricted regular mass and the full cube normalization are tracked
separately. Only the second is used to normalize the reference kernel. -/
structure HistoryStep (α A ρ z : ℝ) (G F : Entries) (S W : ℝ) : Prop where
  childAngle : threshold ρ z ∈ Set.Icc (0:ℝ) (2*π)
  child : chord (threshold ρ z) < h.w.child
  parent : threshold ρ (h.k*z) < h.w.parent
  captured : angleCost h.k * threshold ρ z ≤ h.radius α A
  inside : h.radius α A < h.w.free
  measurable : Measurable (U.weight G z)
  invariant : Invariant (U.weight G z)
  prediction : ∀ x ∈ V.good ρ (h.k*z),
    h.P.CoverPrediction h.w α A B β ρ z U.D V.D G x F S
      (tensorRate (gridJetRate h.w α A B β)) (rootJetBudget h.w α A (rateOf β) (matrixPrice B β) B) W

end GridMove

/-- One small-spacing condition, chosen before any volume, field or list. -/
def HistoryReady {k : ℕ} (w : Window k) (α A B β ρ z : ℝ) : Prop :=
  ∀ {X Y : ℕ} [NeZero X] [NeZero Y] {c : ℝ} {U V : GridLevel X Y c B β}
    (P : Mesh k U.N U.M U.T V.N V.M V.T)
    (q : P.GridStep U.g U.f V.g V.f X Y c B β) (o : Ordinary P.time),
    let h : GridMove U V := ⟨k,w,P,q,o⟩
    h.Room α A z → ∀ (G : Entries), Series.Admissible G α A →
      ClassicalSymmetry G → LowerSymmetry G →
      RepeatingClassical U.N U.M 1 G → RepeatingLower U.N U.M 1 G →
      h.HistoryStep α A ρ z G (h.output α A G) (h.scalar α A G z) (h.charge α A ρ)

theorem GridMove.historyStep (h : GridMove U V)
    (ready : HistoryReady h.w α A B β ρ z) (size : h.Room α A z)
    (s : Series.Admissible G α A) (t : ClassicalSymmetry G) (l : LowerSymmetry G)
    (g₀ : RepeatingClassical U.N U.M 1 G) (g₁ : RepeatingLower U.N U.M 1 G) :
    h.HistoryStep α A ρ z G (h.output α A G) (h.scalar α A G z) (h.charge α A ρ) :=
  ready (U := U) (V := V) h.P h.step h.time size G s t l g₀ g₁

end KSVacuum.Haar.Forest.Rect.Mesh
