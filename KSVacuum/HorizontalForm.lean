import KSVacuum.VertexEnergy
import KSVacuum.SectorReduction

/-!
# Subtracting the gauge energy

The residual quadratic form contracts under modulus. Translating by
any multiple of a gauge-invariant ground vector leaves it unchanged.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} {hn : 0 < N} {j : Sector} (hm : 1 < m) {x u a : ℝ}

theorem modulus_point (v : States hn j) :
    ∀ᵐ U ∂law N, ‖(modulus.act v).val U‖ = ‖v.val U‖ := by
  filter_upwards [modulus.act_value v] with U e
  rw [e]
  simp [modulus]

theorem modulus_sq (v : States hn j) : ‖modulus.act v‖^2 = ‖v‖^2 := by
  change ‖(modulus.act v).val‖^2 = ‖v.val‖^2
  rw [← amplitude_mass,← amplitude_mass]
  exact integral_congr_ae ((modulus_point v).mono fun _ h => congrArg (·^2) h)

theorem modulus_expectation (f : Config N → ℝ) (v : States hn j) :
    expectation f (modulus.act v).val = expectation f v.val := by
  apply integral_congr_ae
  filter_upwards [modulus_point v] with U h
  rw [h]

def horizontalForm (x u a : ℝ) (v : States hn .full) :=
  form hn hm .full x u v - a * ‖v‖^2 - x/16 * vertical v

theorem horizontal_formula (x u a : ℝ) (v : States hn .full) :
    horizontalForm hm x u a v = x/16 * horizontal v +
      (expectation (mag hn) v.val + u*expectation (pin hn hm) v.val)/x - a*‖v‖^2 := by
  rw [horizontalForm,form]
  linarith only [congrArg (x * ·) (eight v)]

theorem horizontal_lower (hx : 0 < x) (hu : 0 ≤ u) (a : ℝ) (v : States hn .full) :
    -a*‖v‖^2 ≤ horizontalForm hm x u a v := by
  rw [horizontal_formula,neg_mul]
  have h := horizontal_nonneg v
  have k := (magnetic_energy hn v.val).1
  have l := (pin_energy hn hm v.val).1
  linarith only [show 0 ≤ x/16 * horizontal v +
    (expectation (mag hn) v.val + u*expectation (pin hn hm) v.val)/x by positivity]

theorem horizontal_abs (hx : 0 < x) (u a : ℝ) (v : States hn .full) :
    horizontalForm hm x u a (modulus.act v) ≤ horizontalForm hm x u a v := by
  rw [horizontal_formula,horizontal_formula,modulus_sq,modulus_expectation,modulus_expectation]
  gcongr
  exact horizontal_contract _

theorem vertical_translate {w : States hn .full} (h : w.val ∈ invariant hn) (v : States hn .full) :
    vertical (v-w) = vertical v := by
  apply Finset.sum_congr rfl
  intro i _
  have e := (vertex_derivative hn i v).sub_const w.val
  have k : (fun t => pull hn (turnAt hn i t) v.val - w.val) =
      (fun t => pull hn (turnAt hn i t) (v-w).val) := by
    funext t
    rw [Submodule.coe_sub,map_sub,h _]
  rw [k] at e
  rw [e.unique (vertex_derivative hn i (v-w))]

theorem horizontal_translate (hN : 2 ≤ N) (hx : 0 < x) (hu : 0 ≤ u)
    {w : States hn .full} (h : w ∈ (fullProblem hN hm hx hu).bottom) (v : States hn .full) :
    let b := (fullProblem hN hm hx hu).level 0
    horizontalForm hm x u b (v-w) = horizontalForm hm x u b v := by
  let p := fullProblem hN hm hx hu
  have e : form hn hm .full x u w = p.level 0 * ‖w‖^2 := p.bottom_iff.mp h
  have k : pair hm x u v w = (p.level 0:ℂ) * ⟪v,w⟫_ℂ := h v
  dsimp only
  rw [horizontalForm,horizontalForm,vertical_translate (ground_fixed hN hx hu h),
    subtraction,e,k,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    norm_sub_sq (𝕜 := ℂ)]
  change _ + _ - 2 * (p.level 0 * (⟪v,w⟫_ℂ).re) - p.level 0 *
    (‖v‖^2 - 2 * (⟪v,w⟫_ℂ).re + ‖w‖^2) - _ = _ - p.level 0 * ‖v‖^2 - _
  ring

end KSVacuum.Physical
