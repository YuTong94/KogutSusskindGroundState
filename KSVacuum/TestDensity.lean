import KSVacuum.SliceDerivative

/-!
# Physical energy as an integral on continuous test waves
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 125000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

open Test
variable (hm : 1 < m) (s : ℝ)

def intensity (f : Functions N) (U : Config N) :=
  ∑ i, ‖D hn i f U‖^2

def energy (f : Functions N) (U : Config N) :=
  s^4/2 * intensity hn f U + Well.P hm N s (field hn U) * ‖f U‖^2

theorem potential_eq (U : Config N) :
    Well.P hm N s (field hn U) = (mag hn U + pin hn hm U)/s^4 := by
  change (mag hn U + 1*pin hn hm U)/_ = _
  rw [one_mul]

theorem potential_nonneg (U : Config N) : 0 ≤ Well.P hm N s (field hn U) := by
  rw [potential_eq]
  exact div_nonneg (add_nonneg (mag_bounds hn U).1 (pin_bounds hn hm U).1) (by positivity)

theorem test_int (f : Functions N) :
    Integrable (fun U => ‖f U‖^2) (law N) :=
  (amplitude_integrable (wave N f)).congr (by filter_upwards [wave_value f] with U e; rw [e])

theorem test_mass (f : Functions N) : (∫ U, ‖f U‖^2 ∂law N) = ‖wave N f‖^2 :=
  (integral_congr_ae (by filter_upwards [wave_value f] with U e; rw [e])).trans (amplitude_mass _)

theorem intensity_int (f : Functions N) : Integrable (intensity hn f) (law N) :=
  integrable_finsetSum _ fun i _ => test_int (D hn i f)

theorem weighted_int (f : Functions N) {W : Config N → ℝ} {R : ℝ} (h : Measurable W)
    (b : ∀ U, 0 ≤ W U ∧ W U ≤ R) :
    Integrable (fun U => W U * ‖f U‖^2) (law N) :=
  (Physical.integrable h b (wave N f)).congr (by
    filter_upwards [wave_value f] with U e
    rw [e])

theorem energy_int (f : Functions N) : Integrable (energy hn hm s f) (law N) := by
  have v := weighted_int f (mag_measurable hn) (mag_bounds hn)
  have w := weighted_int f (pin_measurable hn hm) (pin_bounds hn hm)
  unfold energy
  simp only [potential_eq,div_mul_eq_mul_div (mag _ _ + _),add_mul]
  exact ((intensity_int hn f).const_mul _).add ((v.add w).div_const _)

theorem intensity_eq {j : Sector} (v : States hn j) {f : Functions N}
    (h : ∀ i, Reg hn i f) (e : v.val = wave N f) :
    (∫ U, intensity hn f U ∂law N) = casimir v := by
  unfold intensity casimir
  rw [integral_finsetSum _ (fun i _ => test_int (D hn i f))]
  refine sum_congr rfl fun i _ => ?_
  have k : partialD hn j i v = wave N (D hn i f) := by
    change deriv (orbit hn i v.val) 0 = _
    rw [e,(wave_derivative hn i (h i).deriv).deriv]
  rw [k,test_mass]

theorem energy_eq {j : Sector} (v : States hn j) {f : Functions N}
    (h : ∀ i, Reg hn i f) (e : v.val = wave N f) :
    (∫ U, energy hn hm s f U ∂law N) = form hn hm j (s^4) 1 v := by
  have v₁ := weighted_int f (mag_measurable hn) (mag_bounds hn)
  have v₂ := weighted_int f (pin_measurable hn hm) (pin_bounds hn hm)
  have u : Integrable (fun U => (mag hn U * ‖f U‖^2 + pin hn hm U * ‖f U‖^2)/s^4)
      (law N) := (v₁.add v₂).div_const _
  have p (W : Config N → ℝ) : (∫ U, W U * ‖f U‖^2 ∂law N) = expectation W v.val := by
    rw [e,expectation]
    exact integral_congr_ae (by filter_upwards [wave_value f] with U t; rw [t])
  unfold energy
  simp only [potential_eq,div_mul_eq_mul_div (mag _ _ + _),add_mul]
  rw [integral_add ((intensity_int hn f).const_mul _) u,integral_const_mul,
    intensity_eq hn v h e,integral_div,integral_add v₁ v₂,p,p,form,one_mul]

end KSVacuum.Physical.Slice
