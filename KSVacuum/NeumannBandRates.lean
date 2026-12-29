import KSVacuum.NeumannBall
import KSVacuum.LogThreshold

/-!
# Choosing a strict threshold and a buffer before choosing the microscopic spacing
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal
namespace KSVacuum.Neumann

open Hessian Real
variable {α c M C V b A d L ρ z : ℝ} {k : ℕ}

structure BandRates (α c M C V : ℝ) (k : ℕ) (b L A d ρ z : ℝ) : Prop where
  cutoff : Ready α c M C V k b A z
  tight : 2 * L * ρ ≤ thin α c M V k b
  exponent : d = c*(thin α c M V k b)^2/8

/-- No assumptions about a grid realizing the constants are needed in order
to choose the thresholds. Nonnegativity of the Hessian bound will follow as
soon as a single admissible parent is supplied. -/
theorem band_rates (p : 0 < α) (q : 0 < c) (u : 0 < b) (e : 0 < L)
    (M C V : ℝ) (k : ℕ) :
    ∃ A d : ℝ, 0 ≤ A ∧ 0 < d ∧ Weak.small (fun ρ =>
      Weak.small fun z => 0 ≤ M → BandRates α c M C V k b L A d ρ z) := by
  by_cases h : 0 ≤ M
  · have w := (decay_range p q h).1
    have f := thin_pos (α := α) (V := V) (k := k) q h u
    let A := 5 / (decay α c M/2)
    have t : 5 ≤ decay α c M/2*A := by
      rw [show decay α c M/2*A = 5 from mul_div_cancel₀ _ (half_pos w).ne']
    obtain ⟨r,g,j⟩ := ready (V := V) (k := k) q h u t C
    refine ⟨A,c*(thin α c M V k b)^2/8,by unfold A; positivity,by positivity,
      min (1/2) (thin α c M V k b / (2*L)),by positivity,
      (min_le_left _ _).trans_lt (by norm_num),?_⟩
    intro ρ _ hr
    refine ⟨min (1/2) (r/2),by positivity,(min_le_left _ _).trans_lt (by norm_num),?_⟩
    intro z hz v _
    exact ⟨j z ⟨hz,v.trans_lt ((min_le_right _ _).trans_lt (half_lt_self g))⟩,
      (le_div_iff₀' (by positivity : 0 < 2*L)).mp (hr.trans (min_le_right _ _)),rfl⟩
  exact ⟨0,1,le_rfl,zero_lt_one,1/2,by norm_num,by norm_num,fun _ _ _ =>
    ⟨1/2,by norm_num,by norm_num,fun _ _ _ r => (h r).elim⟩⟩

end KSVacuum.Neumann
