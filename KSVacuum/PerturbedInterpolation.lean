import KSVacuum.PerturbedDerivative

/-!
# Exact thermodynamic integration over the interpolating parameter
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {P : (I → ℝ) → ℝ} {B D : ℝ}
variable (c : Continuous V) (e : ∀ x, |V x| ≤ B) (hz : 0 < z)

omit [DecidableEq I] in
theorem mass_zero (I : Type) [Fintype I] (V : (I → ℝ) → ℝ) (hz : 0 < z) :
    mass z V 0 = (√(2*π*z))^Fintype.card I := by
  rw [mass_eq,← CircleLog.standard hz]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight,zero_mul,sub_zero,dotProduct]
  simp_rw [sq]
  congr 1
  ring

omit [DecidableEq I] in
theorem mass_one (z : ℝ) (V : (I → ℝ) → ℝ) :
    mass z V 1 = ∫ x, weight z V x := by
  simp [mass_eq]

include c e hz

omit [DecidableEq I] in
theorem mass_pos (t : ℝ) : 0 < mass z V t := by
  have p : ∀ _x : I → ℝ, |(1:ℝ)| ≤ 1 := by simp
  have a := evaluated_integrable c (P:=fun _ => 1) continuous_const e p hz t
  have b := evaluated_continuous c (P:=fun _ => 1) continuous_const z t
  have n (x : I → ℝ) : 0 < evaluated z V (fun _ => 1) t x :=
    mul_pos one_pos (weight_pos ..)
  exact integral_pos_of_integrable_nonneg_ne_zero (x:=0) b a (fun x => (n x).le) (n _).ne'

omit [DecidableEq I] in
theorem average_continuous : Continuous (average z V) := by
  apply Continuous.div
  · exact continuous_iff_continuousAt.mpr fun t => (moment_derivative c e hz c e t).continuousAt
  · exact continuous_iff_continuousAt.mpr fun t => (mass_derivative c e hz t).continuousAt
  · exact fun t => (mass_pos c e hz t).ne'

omit [DecidableEq I] in
theorem interpolate :
    -log (∫ x, weight z V x) =
      -log ((√(2*π*z))^Fintype.card I) + ∫ t in (0:ℝ)..1, average z V t := by
  have d (t : ℝ) : HasDerivAt (fun s => -log (mass z V s)) (average z V t) t := by
    have j := ((mass_derivative c e hz t).log (mass_pos c e hz t).ne').neg
    rw [neg_div,neg_neg] at j
    exact j
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((average_continuous c e hz).intervalIntegrable 0 1),mass_one,mass_zero I V hz]
  ring

end KSVacuum.Perturbed
