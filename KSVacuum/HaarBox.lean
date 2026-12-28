import KSVacuum.QuaternionHaar

/-!
# A lower bound on the unnormalized pinned integral

The number of links enters explicitly. A box with one cap of radius x²
per link costs at most 20 R times the number of links in log mass.
-/

noncomputable section
open MeasureTheory Real Set
namespace KSVacuum.Haar
open Weak
variable {ι : Type*} [Fintype ι] {x D K : ℝ}

def box (ι : Type*) (x : ℝ) : Set (ι → GroupQ) := univ.pi fun _ => cap reprQ (x^2)

theorem measurable_box (ι : Type*) [Fintype ι] (x : ℝ) :
    MeasurableSet (box ι x) := MeasurableSet.univ_pi (fun _ => cap_measurable measurable_repr _)

theorem box_mass (ι : Type*) [Fintype ι] (x : ℝ) :
    (product probability ι).real (box ι x) =
      probability.real (cap reprQ (x^2)) ^ Fintype.card ι := by
  simp only [box,product,Measure.real,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
    ENNReal.toReal_pow]

theorem cap_log (hx : 0 < x) (hx' : x ≤ 1) (hr : 1 ≤ R x) :
    exp (-20 * R x) ≤ probability.real (cap reprQ (x^2)) := by
  apply le_trans _ (cap_mass (by positivity) (pow_le_one₀ hx.le hx'))
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow,log_div
    (by positivity) (by norm_num),log_pow]
  simp only [R,one_div,log_inv] at *
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem box_lower (hx : 0 < x) (hx' : x ≤ 1) (hr : 1 ≤ R x)
    (hc : (Fintype.card ι:ℝ) ≤ D * R x^6) :
    exp (-(20*D)*R x^7) ≤ (product probability ι).real (box ι x) := by
  rw [box_mass]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (cap_log hx hx' hr) _)
  rw [← exp_natCast_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ R x)]

theorem integral_lower (hx : 0 < x) (hx' : x ≤ 1) (hr : 1 ≤ R x)
    (hc : (Fintype.card ι:ℝ) ≤ D * R x^6) {f : (ι → GroupQ) → ℝ}
    (hi : Integrable f (product probability ι)) (hf : 0 ≤ f)
    (hl : ∀ y ∈ box ι x, exp (-K*R x^7) ≤ f y) :
    exp (-(20*D + K)*R x^7) ≤ ∫ y, f y ∂product probability ι := by
  let a := exp (-K*R x^7)
  rw [show -(20*D + K)*R x^7 = -(20*D)*R x^7 + (-K)*R x^7 by ring,exp_add]
  apply (mul_le_mul_of_nonneg_right (box_lower hx hx' hr hc) (exp_pos _).le).trans
  rw [← smul_eq_mul,← integral_indicator_const _ (measurable_box ι x)]
  refine integral_mono ((integrable_const a).indicator (measurable_box ι x)) hi ?_
  intro y
  by_cases e : y ∈ box ι x
  · rw [indicator_of_mem e]
    exact hl y e
  · rw [indicator_of_notMem e]
    exact hf y

end KSVacuum.Haar
