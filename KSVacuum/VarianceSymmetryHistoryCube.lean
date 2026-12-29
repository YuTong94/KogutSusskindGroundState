import KSVacuum.VarianceSymmetryHistoryPropagation

/-!
# The full scalar integration box with its independent internal Haar variables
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

namespace GridMove
variable {h : GridMove U V} (r : h.HistoryStep α A ρ z G F S W)
  {φ : U.Links → ℝ≥0∞} {ψ : V.Links → ℝ≥0∞}
  {x : U.Links} {y : V.Links}

open Set
attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth gridJetRate rootJetBudget

variable (h)

def fullCube (α A : ℝ) := h.P.integrationBox h.w α A (rateOf β) (matrixPrice B β) B

abbrev Draw (α A : ℝ) := (h.P.Internal → GroupQ) × h.fullCube α A

def cubeMeasure (α A : ℝ) : Measure (h.fullCube α A) := MeasureTheory.volume.comap Subtype.val

def drawMeasure (α A : ℝ) : Measure (h.Draw α A) :=
  (product probability h.P.Internal).prod (h.cubeMeasure α A)

theorem cube_compact : IsCompact (h.fullCube α A) := isCompact_closedBall _ _

theorem cubeMeasure_finite : IsFiniteMeasure (h.cubeMeasure α A) := by
  constructor
  rw [cubeMeasure,comap_subtypeVal_apply h.cube_compact.measurableSet,
    Set.image_univ,Subtype.range_coe]
  exact h.cube_compact.measure_lt_top

theorem drawMeasure_finite : IsFiniteMeasure (h.drawMeasure α A) := by
  let : IsFiniteMeasure (h.cubeMeasure α A) := h.cubeMeasure_finite
  unfold drawMeasure
  infer_instance

def sample (y : V.Links) (u : h.Draw α A) : U.Links :=
  h.P.fiber u.1 h.w.star h.P.pivot h.P.origin (y,h.P.bundle u.2.val)

def sampleJac (y : V.Links) (u : h.Draw α A) : ℝ≥0∞ :=
  ENNReal.ofReal (h.P.jacobi h.w.star h.P.pivot h.P.origin (y,h.P.bundle u.2.val))

def fullSlice (α A : ℝ) (y : V.Links) (φ : U.Links → ℝ≥0∞) :=
  ∫⁻ u, h.sampleJac y u * φ (h.sample y u) ∂h.drawMeasure α A

def fullMass (α A z : ℝ) (G : Entries) (y : V.Links) :=
  ∫ u in h.fullCube α A, h.P.scalarIntegrand U.D G z y h.w u

variable {h}
include r

theorem HistoryStep.draw_domain (a : y ∈ V.good ρ (h.k*z)) (u : h.Draw α A) :
    (y,h.P.bundle u.2.val) ∈ h.P.domain h.w :=
  ⟨r.domain a,h.P.bundle_cube h.w r.inside u.2.property⟩

theorem HistoryStep.sample_block (a : y ∈ V.good ρ (h.k*z)) (u : h.Draw α A) :
    h.P.block (h.sample y u) = y :=
  h.P.fiber_block u.1 h.w.star h.P.pivot h.P.origin (h.P.domain_fits h.w) (r.draw_domain a u)

theorem HistoryStep.sample_recovers (a : y ∈ V.good ρ (h.k*z)) (u : h.Draw α A) :
    h.P.inverseData h.P.origin (h.sample y u) = (u.1,y,h.P.bundle u.2.val) :=
  h.P.sheet_back u.1 h.w (r.draw_domain a u)

theorem HistoryStep.sample_unique (a : y ∈ V.good ρ (h.k*z)) :
    Function.Injective (fun u : h.Draw α A => h.sample y u) := by
  intro u v e
  have f := (r.sample_recovers a u).symm.trans
    ((congrArg (h.P.inverseData h.P.origin) e).trans (r.sample_recovers a v))
  have l := congrArg Prod.fst f
  have d := congrArg Prod.snd (congrArg Prod.snd f)
  have u₀ := congrArg h.P.unbundle d
  exact Prod.ext l (Subtype.ext u₀)

theorem HistoryStep.sample_covers (d : x ∈ U.good ρ z) :
    ∃ u : h.Draw α A, h.sample (h.P.block x) u = x := by
  have q := h.P.all_regular h.w (r.child_domain d)
  have b := Round.chordal d
  have a := mul_nonneg (angleCost_pos h.k).le b.nonneg
  have l : ‖h.P.residualLog x‖ ≤ angleCost h.k * threshold ρ z :=
    (pi_norm_le_iff_of_nonneg a).mpr (h.P.free_log b)
  have s : h.P.unbundle (h.P.residualLog x) ∈ h.fullCube α A := by
    apply mem_closedBall_zero_iff.mpr
    rw [← h.P.bundle_norm]
    exact l.trans r.captured
  exact ⟨((h.P.inverseData h.P.origin x).1,⟨_,s⟩),q.2⟩

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
