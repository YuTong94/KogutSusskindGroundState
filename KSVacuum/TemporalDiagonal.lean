import KSVacuum.TemporalDecay

/-!
# Exponentially small period and twist dependence of the diagonal block
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

open KSVacuum.Measurement.Fourier
variable {T n : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : ℕ}

theorem time_zero (h : 0 < T) (σ : ℝ) (x : E) :
    coefficient σ (⟨0,h⟩ : Fin T) (fun _ => x) = x := by
  simp only [coefficient,phaseAt,Nat.cast_zero,neg_zero,zero_div,mul_zero,turn_zero,
    one_smul,sum_const,card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (by exact_mod_cast h.ne')]

theorem time_nonzero (h : 0 < T) (σ : ℝ) (x : E) (j : ℤ)
    (l : -(T:ℤ) < j) (b : j < T) (a : j ≠ 0) :
    coefficient σ (⟨0,h⟩ : Fin T) (fun τ => character j τ • x) = 0 := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast h
  have q : |(j:ℝ)/T| < 1 := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,one_mul,abs_lt]
    exact ⟨by exact_mod_cast l,by exact_mod_cast b⟩
  have z := geometric T ((j:ℝ)/T)
  rw [mul_div_cancel₀ _ hp.ne',turn_int,sub_self] at z
  have y := (mul_eq_zero.mp z).resolve_right
    (sub_ne_zero.mpr (turn_ne_one (div_ne_zero (by exact_mod_cast a) hp.ne') q))
  simp only [coefficient,smul_smul,← sum_smul,phase_char,Nat.cast_zero,sub_zero,
    ← mul_sum,y,mul_zero,zero_smul,smul_zero]

theorem Band.same_center {v : ℝ → E} (w : Band n v) (h : 0 < T) (p : 0 < U)
    (a : n < T) (b : n < U) (τ σ : ℝ) :
    coefficient τ (⟨0,h⟩ : Fin T) v = coefficient σ (⟨0,p⟩ : Fin U) v := by
  induction w with
  | term j l d x =>
    by_cases q : j = 0
    · subst j
      have z : ∀ r, character 0 r = 1 := by simp [character,wave]
      simp only [z,one_smul,time_zero]
    rw [time_nonzero _ _ _ _ (by omega) (by omega) q,
      time_nonzero _ _ _ _ (by omega) (by omega) q]
  | add _ _ r s =>
    unfold coefficient at *
    simp only [smul_add,sum_add_distrib,r,s]
  | scale d _ r =>
    unfold coefficient at *
    simpa only [smul_comm _ d,← smul_sum] using congrArg (d • ·) r

include h p' in
theorem image_bound (hc : 0 < c) (e : scale c ≤ B) (b : System N m)
    (τ σ : ℝ) (r : 0 < T) (s : 0 < U) :
    let v := solution h p' hc e b
    ‖coefficient τ (⟨0,r⟩ : Fin T) v - coefficient σ (⟨0,s⟩ : Fin U) v‖ ≤
      60 * compareCost B * inverseBound B * decayRate B ^ min T U * ‖b‖ := by
  intro v
  let j := (min T U - 1)/2
  have q := (polynomial_range g f hc B b j).same_center r s (by unfold j; omega)
    (by unfold j; omega) τ σ
  have l := coefficient_estimate τ ⟨0,r⟩ _ _ _ (polynomial_uniform h p' hc e b j)
  have u := coefficient_estimate σ ⟨0,s⟩ _ _ _ (polynomial_uniform h p' hc e b j)
  rw [q] at l
  rw [norm_sub_rev] at u
  apply (norm_sub_le_norm_sub_add_norm_sub _ (coefficient σ ⟨0,s⟩ (polynomial g f c B b j)) _).trans
  apply (add_le_add l u).trans
  have p : 0 ≤ compareCost B := by linarith [compare_ge B]
  have w := inverse_nonneg B
  have z : rate B ^ j ≤ 2 * decayRate B ^ min T U := decay_dist _ _
  linarith only [mul_le_mul_of_nonneg_right z
    (show 0 ≤ compareCost B * inverseBound B * ‖b‖ by positivity)]

end KSVacuum.Uneven.Slab
