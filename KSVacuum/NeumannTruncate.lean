import KSVacuum.NeumannTilt
import KSVacuum.CubeMass

/-!
# Conditioning a Gibbs measure on a smaller rectangular box
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open ProbabilityTheory
open scoped ProbabilityTheory

def window (m : I → ℝ) (u : ℝ) (s : Set I) : Set (I → ℝ) :=
  {x | ∀ i ∈ s, |x i - m i| ≤ u}

namespace Box
variable {B D : Box I} {m : I → ℝ} {u : ℝ}

open Classical in
def truncate (hm : m ∈ B.carrier) (hu : 0 < u) (s : Set I) : Box I where
  lo i := if i ∈ s then max (B.lo i) (m i - u) else B.lo i
  hi i := if i ∈ s then min (B.hi i) (m i + u) else B.hi i
  lt i := by
    split
    · exact max_lt (lt_min (B.lt i) (by linarith [hm.1 i]))
        (lt_min (by linarith [hm.2 i]) (by linarith))
    · exact B.lt i

theorem truncate_box (hm : m ∈ B.carrier) (hu : 0 < u) (s : Set I) :
    (truncate hm hu s).carrier = B.carrier ∩ window m u s := by
  ext x
  change ((∀ i, (truncate hm hu s).lo i ≤ x i) ∧ (∀ i, x i ≤ (truncate hm hu s).hi i)) ↔
    ((∀ i, B.lo i ≤ x i) ∧ (∀ i, x i ≤ B.hi i)) ∧ (∀ i ∈ s, |x i - m i| ≤ u)
  constructor
  · rintro ⟨l,h⟩
    refine ⟨⟨fun i => ?_,fun i => ?_⟩, fun i hi => ?_⟩
    · have e := l i
      by_cases p : i ∈ s <;> simp [truncate,p] at e
      · exact e.1
      · exact e
    · have e := h i
      by_cases p : i ∈ s <;> simp [truncate,p] at e
      · exact e.1
      · exact e
    · have e := l i
      have k := h i
      simp [truncate,hi] at e k
      exact abs_le.mpr ⟨by linarith [e.2], by linarith [k.2]⟩
  rintro ⟨⟨l,h⟩,a⟩
  constructor <;> intro i
  · by_cases p : i ∈ s
    · simp [truncate,p,l i]
      linarith [(abs_le.mp (a i p)).1]
    simpa [truncate,p] using l i
  · by_cases p : i ∈ s
    · simp [truncate,p,h i]
      linarith [(abs_le.mp (a i p)).2]
    simpa [truncate,p] using h i

variable [Fintype I]

theorem partition (B : Box I) (U : Fn I) :
    0 < ∫ x, exp (-U x) ∂B.μ := by
  have h := B.partition_pos U
  rw [W_apply, mul_one] at h
  exact h

theorem conditional (U : Fn I) {A : Set (I → ℝ)} (ha : MeasurableSet A)
    (e : D.carrier = B.carrier ∩ A) : (B.law U)[|A] = D.law U := by
  have m : B.μ.restrict A = D.μ := by
    rw [μ, μ, Measure.restrict_restrict ha, e, inter_comm]
  ext S hs
  rw [cond_apply' hs, law, law, tilted_apply_eq_ofReal_integral' _ ha,
    tilted_apply_eq_ofReal_integral' _ (ha.inter hs), tilted_apply_eq_ofReal_integral' _ hs,
    integral_div, integral_div, integral_div, inter_comm A S,
    ← Measure.restrict_restrict hs, m]
  have p := div_pos (D.partition U) (B.partition U)
  rw [← ENNReal.ofReal_inv_of_pos p, ← ENNReal.ofReal_mul (inv_pos.mpr p).le]
  congr 1
  have hu := B.partition U
  have hv := D.partition U
  field_simp

end Box

end KSVacuum.Neumann
