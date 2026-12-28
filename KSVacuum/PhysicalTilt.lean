import KSVacuum.SingleSlice
import KSVacuum.Tilt

/-!
# Strength interpolation on the Kogut–Susskind ring
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

open TimeRing
variable {α : ℝ} {l : ℕ}


def pathAverage (z : Paths (Config N) l) :=
  (Fintype.card (Fin l) : ℝ)⁻¹ * ∑ i, pinFunction p.pos p.hm p.x (z i)

theorem weights_tilt (hl : 0 < l) (δ α : ℝ) :
    p.weightsAt (l := l) δ α = Tilt.weight (l*δ*α) p.pathAverage := by
  funext z
  change (∏ i, exp (-(α*δ) * pinFunction p.pos p.hm p.x (z i))) =
    exp (-(↑l*δ*α) * p.pathAverage z)
  rw [← exp_sum,← Finset.mul_sum,pathAverage,Fintype.card_fin]
  congr 1
  have : (l:ℝ) ≠ 0 := by positivity
  field_simp

theorem moment_integrable (ha : 0 ≤ α) (f : Scalar N) (i : Fin l) :
    Integrable (fun z => p.weightsAt δ α z * f (z i)) (p.pathLaw hd l) :=
  (p.transition hd).weighted_integrable (p.weight δ α).continuous.measurable f.continuous.measurable
    (p.weight_unit hd ha) f.norm_coe_le_norm i

theorem moment_formula (ha : 0 ≤ α) (f : Scalar N) (i : Fin l) :
    ∫ z, p.weightsAt δ α z * f (z i) ∂p.pathLaw hd l =
      exp (log (p.inserted δ α l)) * p.meanAt δ α l f := by
  have b := p.inserted_pos hd ha l
  rw [p.marked_formula hd ha,exp_log b,meanAt,mul_div_cancel₀ _ b.ne']

theorem average_integrable (ha : 0 ≤ α) (l : ℕ) :
    Integrable (fun z => p.weightsAt δ α z * p.pathAverage z) (p.pathLaw hd l) := by
  let f := pinFunction p.pos p.hm p.x
  have h := (integrable_finsetSum (Finset.univ : Finset (Fin l)) fun i _ =>
    p.moment_integrable hd ha f i).const_mul (Fintype.card (Fin l) : ℝ)⁻¹
  apply h.congr
  filter_upwards [] with z
  change _ * ∑ i, p.weightsAt δ α z * f (z i) = _
  rw [← Finset.mul_sum, mul_left_comm]
  rfl

include hd in
theorem strength (ha : 0 ≤ α) (hl : 0 < l) :
    l*δ * α * p.meanAt δ α l (pinFunction p.pos p.hm p.x) / 2 ≤
      log (p.inserted δ (α/2) l) - log (p.inserted δ α l) := by
  have : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  have ha' : 0 ≤ α/2 := by positivity
  apply Tilt.expectation (μ := p.pathLaw hd l) (p := p.pathAverage)
  all_goals try rw [show (l:ℝ)*δ*α/2 = l*δ*(α/2) by ring]
  all_goals rw [← p.weights_tilt hl]
  · exact p.weights_integrable hd ha l
  · exact p.weights_integrable hd ha' l
  · exact p.average_integrable hd ha l
  · rw [p.sampled_formula hd ha hl,exp_log (p.inserted_pos hd ha l)]
  · rw [p.sampled_formula hd ha' hl,exp_log (p.inserted_pos hd ha' l)]
  · let f := pinFunction p.pos p.hm p.x
    have h := Tilt.stationary (μ := p.pathLaw hd l) (w := p.weightsAt δ α)
      (p := fun (i : Fin l) z => f (z i))
      (p.moment_integrable hd ha f) (p.moment_formula hd ha f)
    exact h

end Problem
end KSVacuum.Physical
