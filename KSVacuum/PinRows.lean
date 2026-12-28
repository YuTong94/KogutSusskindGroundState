import KSVacuum.OscillatorSpace
import KSVacuum.BasisTrace

/-!
# Trace of B*B and the Gaussian gradient estimate

A row that maps into the quaternions costs at most four times its
squared operator norm. Counting the two directions separately gives
the bound 256m with no lattice-size dependence.
-/

noncomputable section
open scoped Quaternion
open Finset
namespace KSVacuum.Oscillator
open Axis Hodge

variable {N : ℕ} (m : ℕ) (hm : 1 < m) (hn : 0 < N)

theorem wind_bound (i : Axis) (u : Space N) :
    ‖wind hn (Plan.manuscript m hm N).2 i u‖^2 ≤ 32*m*‖u‖^2 := by
  apply (Linear.B_uniform m hm hn (field_periodic hn u) i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← field_norm hn u,totalMass]
  cases i
  · exact le_add_of_nonneg_right (mass_nonneg _ _)
  · exact le_add_of_nonneg_left (mass_nonneg _ _)

theorem pin_trace {ι : Type*} [Fintype ι] {v : ι → Space N} (hv : Orthonormal ℝ v) :
    (∑ j, pinMass (Plan.manuscript m hm N).2 (field hn (v j))) ≤ 256*(m:ℝ) := by
  let r := (Plan.manuscript m hm N).2
  have h (i : Axis) : (∑ j, ‖wind hn r i (v j)‖^2) ≤ 4*(32*(m:ℝ)) := by
    have e := rank_energy hv (wind hn r i) zero_le_one (by positivity : 0 ≤ 32*(m:ℝ))
      (fun x => (one_mul _).trans_le (wind_bound m hm hn i x))
    simpa only [one_mul, Quaternion.finrank_eq_four, Nat.cast_ofNat] using e
  simp only [pinMass,sum_add_distrib]
  exact (add_le_add (h x) (h y)).trans_eq (by ring)

theorem pin_form_bound (u : Space N) :
    pinMass (Plan.manuscript m hm N).2 (field hn u) ≤ 32*m*‖u‖^2 := by
  have h i := Linear.B_uniform m hm hn (field_periodic hn u) i
  rw [← field_norm hn u,totalMass,mul_add]
  exact add_le_add (h x) (h y)

theorem pin_gradient (u : Space N) :
    let r := (Plan.manuscript m hm N).2
    ‖pinOperator hn r u‖^2 ≤ 64*m * (pinMass r (field hn u) / 2) := by
  let r := (Plan.manuscript m hm N).2
  let v := pinOperator hn r u
  change ‖v‖^2 ≤ 64*m * (pinMass r (field hn u) / 2)
  have e : ‖v‖^2 = inner ℝ (wind hn r x v) (wind hn r x u) +
      inner ℝ (wind hn r y v) (wind hn r y u) := by
    rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right (wind hn r x) v (wind hn r x u),
      ← LinearMap.adjoint_inner_right (wind hn r y) v (wind hn r y u), ← inner_add_right]
    rfl
  have q (a b : ℍ) : inner ℝ a b ≤ ‖a‖*‖b‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have h : (‖v‖^2)^2 ≤ pinMass r (field hn v) * pinMass r (field hn u) := by
    apply (pow_le_pow_left₀ (sq_nonneg _) (e.trans_le
      (add_le_add (q _ _) (q _ _))) 2).trans
    change _ ≤ (‖wind hn r x v‖^2+‖wind hn r y v‖^2) *
      (‖wind hn r x u‖^2+‖wind hn r y u‖^2)
    nlinarith only [sq_nonneg (‖wind hn r x v‖*‖wind hn r y u‖ -
      ‖wind hn r y v‖*‖wind hn r x u‖)]
  have hp : 0 ≤ pinMass r (field hn u) := by unfold pinMass; positivity
  rcases (sq_nonneg ‖v‖).eq_or_lt with hz | hv
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ hv
  linarith only [h, mul_le_mul_of_nonneg_right (pin_form_bound m hm hn v) hp]

end KSVacuum.Oscillator
