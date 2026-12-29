import KSVacuum.RegularUpperTailSelected
import KSVacuum.RegularUpperTailKernel

/-!
# Supplying a reflected torus from the controlled kernel, including depth zero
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

open Physical.PW.Micro MicroSlice

namespace GridRun
variable {V₀ : ℝ} {J : ℕ} {P : ℕ → ℝ}

theorem Peak.selected {t : GridRun X Y c B β n}
    {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν] {D : Set (t.level 0).Links}
    (h : t.Peak ν z ρ E r J P D) (s : t.Spacings z)
    (vol : (t.level n).sites * z n ^ 3 ≤ V₀) (w : t.ShortFailure ν z ρ S r) :
    PeakAt c B β ρ S V₀ E r z P n :=
  ⟨X,Y,inferInstance,inferInstance,t,ν,J,D,inferInstance,s,vol,w,h⟩

/-- A microscopic torus may enter the induction before any block step. -/
theorem short_initial (t : GridRun X Y c B β 0) {ν : Measure (t.level 0).Links}
    (p : 0 < z 0) (hρ : 0 < ρ) (hc : 0 < c)
    (v : ManyRange W r α A B β ρ c H L (z 0))
    (h : (∫⁻ x, (t.level 0).tilt (exponent c) (z 0) x ∂ν) ≤
      historyExp (microCost α A B β H L * (t.level 0).sites * log (2 / z 0))) :
    t.ShortFailure ν z ρ (manyRate W r ρ c B) r := by
  intro i b D f
  obtain rfl := Nat.eq_zero_of_le_zero b
  have a := t.from_zero (fun i e => (Nat.not_lt_zero i e).elim)
    (fun i e => (Nat.not_lt_zero i e).elim) p le_rfl (Nat.zero_le r) hρ
    (exponent_pos hc) (v _ p le_rfl).2 f h
  rw [earlier,ite_eq_left (Nat.zero_le r),Set.inter_univ]
  refine (ENNReal.toReal_mono (historyExp_ne _) a).trans ?_
  rw [historyExp,ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right _ _)) (t.level 0).tiles_pos.le) (rpow_nonneg p.le _)

end GridRun

namespace GridRun
variable {t : GridRun X Y c B β n} (s : t.WithMoments G α A ρ z)
  {κ : (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) →
    (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) → ℝ}
  (heat : MicroSlice.Controlled (z 0) c κ) (m : Measurable (Function.uncurry κ))
  (d : 0 ≤ H) (h : (t.level 0).InitialEstimate ρ (z 0) G R H (MicroSlice.density κ))
  (offset : baseScalar (z 0) c * (t.level 0).sites - R ≤
    L * (t.level 0).sites * log (2 / z 0))
include s heat m d h

include offset in
theorem WithMoments.selected (u : t.Uses W) (hρ : 0 < ρ) (p : 0 < B)
    (v : ManyRange W r α A B β ρ c H L (z n))
    {V₀ : ℝ} (vol : (t.level n).sites * z n ^ 3 ≤ V₀) {J : ℕ} {P : ℕ → ℝ}
    {D : Set (t.level 0).Links}
    (a : t.Peak ((t.level 0).law (MicroSlice.density κ)) z ρ E r J P D) :
    PeakAt c B β ρ (manyRate W r ρ c B) V₀ E r z P n := by
  have : IsProbabilityMeasure ((t.level 0).law (MicroSlice.density κ)) :=
    s.probability heat m d h
  exact a.selected s.iterates.steps.spacing vol (s.short heat m d h offset u hρ p v)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
