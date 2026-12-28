import KSVacuum.ActionMass
import KSVacuum.UnpinnedBox
import KSVacuum.MicroRing

/-!
# A regular-history projection at the first stopping scale

The real normalization of the measure on the fine torus is left
implicit. A constant in the projected action is kept separate.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Microscopic

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {C E B : ℝ}

structure First (μ : Measure Ω) (C E B : ℝ) where
  ι : Type
  [finite : Fintype ι]
  ρ : ℝ
  pos : 0 < ρ
  small : ρ ≤ 1
  loss : Haar.boxLoss ρ (Fintype.card ι) ≤ B
  a : RestrictedAction ι ρ E
  regular : Set Ω
  meas : MeasurableSet regular
  discarded : μ.real regularᶜ ≤ μ.real univ / 2
  block : Ω → (ι → GroupQ)
  project : MeasurePreserving block (μ.restrict regular) (a.law C)

theorem First.mass [IsFiniteMeasure μ] (z : First μ C E B) :
    Problem.RegularMass (μ.real univ) C E B := by
  let := z.finite
  have e : (z.a.law C).real univ = μ.real z.regular := by
    rw [← z.project.map_eq,Measure.real,Measure.map_apply z.project.measurable
      MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    rfl
  refine ⟨_, z.a.estimate C z.pos z.small z.loss, ?_, ?_⟩
  · rw [e]; exact measureReal_mono (subset_univ _)
  rw [e]
  linarith [measureReal_add_measureReal_compl (μ := μ) z.meas,z.discarded]

variable (hN : 2 ≤ N) (hx : 0 < x) (hδ : 0 < δ)
open Projection
local notation "Q" => physicalProblem hN hm hx (le_rfl : (0:ℝ) ≤ 0)
local notation "μ₀" => fineLaw hN hm hx (le_rfl : (0:ℝ) ≤ 0) hδ

theorem first_trace (hn : 2 ≤ n) (eq : n * duration k δ = t/x)
    (z : First (μ₀ n k) (t*A) E B) :
    Problem.RegularMass ((Q).spectrum.Z (t/x)) (t*A) E B := by
  let := fine_finite hN hm hx le_rfl hδ hn k
  rw [← eq,← fine_mass hN hm hx le_rfl hδ hn k]
  exact z.mass

end Microscopic
end KSVacuum.Physical
