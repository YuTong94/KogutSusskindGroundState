import KSVacuum.TemporalBand

/-!
# Exponential localization in periodic time for the linear constrained inverse

The coefficient estimate holds for the three rows of the inverse together.
Both constants depend only on the compact aspect bound B.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem coefficient_estimate (σ : ℝ) (d : Fin T) (u v : ℝ → E) (r : ℝ)
    (a : ∀ τ, ‖u τ - v τ‖ ≤ r) :
    ‖coefficient σ d u - coefficient σ d v‖ ≤ r := by
  have h : 0 < (T:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt d.isLt
  rw [coefficient,coefficient,← smul_sub,← sum_sub_distrib,norm_smul,norm_inv,
    Complex.norm_natCast,inv_mul_le_iff₀ h]
  have z (i : Fin T) : ‖phaseAt d i • u (angle σ i) - phaseAt d i • v (angle σ i)‖ ≤ r := by
    rw [← smul_sub,norm_smul,phaseAt,norm_turn,one_mul]
    exact a _
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => z i).trans ?_)
  simp

def decayRate (B : ℝ) := √((1+rate B)/2)

theorem decay_sq (B : ℝ) : decayRate B^2 = (1+rate B)/2 :=
  Real.sq_sqrt (by have := (rate_range B).1; positivity)

theorem decay_range (B : ℝ) : decayRate B ∈ Set.Ioo (0:ℝ) 1 := by
  have a := rate_range B
  exact ⟨Real.sqrt_pos.mpr (by linarith [a.1]),by nlinarith [decay_sq B,a.2]⟩

theorem decay_dist (d : ℕ) (B : ℝ) :
    rate B ^ ((d-1)/2) ≤ 2 * decayRate B ^ d := by
  let n := (d-1)/2
  have h := decay_range B
  have e : d ≤ 2*n+2 := by unfold n; omega
  have a := pow_le_pow_of_le_one h.1.le h.2.le e
  rw [pow_add,pow_mul] at a
  have r := rate_range B
  have q : rate B ≤ decayRate B^2 := by linarith [r.2,decay_sq B]
  refine le_trans (pow_le_pow_left₀ r.1 q n) ?_
  linarith only [a,mul_le_mul_of_nonneg_left
    (show 1 ≤ 2*decayRate B^2 by linarith [r.1,decay_sq B])
    (pow_nonneg (sq_nonneg (decayRate B)) n)]

include h p' in
theorem temporal_decay (hc : 0 < c) (e : scale c ≤ B) (b : System N m) (σ : ℝ) (d : Fin T) :
    ‖coefficient σ d (solution h p' hc e b)‖ ≤
      30 * compareCost B * inverseBound B * decayRate B ^ timeDistance d * ‖b‖ := by
  let j := timeDistance d
  let n := (j-1)/2
  have z : coefficient σ d (polynomial g f c B b n) = 0 := by
    by_cases q : j = 0
    · have w : n = 0 := by unfold n; omega
      rw [w]
      simp [coefficient,polynomial]
    exact (polynomial_range g f hc B b n).vanish σ d (by change 2*n < j; unfold n; omega)
  have r := coefficient_estimate σ d _ _ _ (polynomial_uniform h p' hc e b n)
  rw [z,sub_zero] at r
  apply r.trans
  have a : 0 ≤ 15*compareCost B*inverseBound B := by
    have p : 0 ≤ compareCost B := by linarith [compare_ge B]
    have := inverse_nonneg B
    positivity
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (decay_dist j B) a).trans_eq (by unfold j; ring)

end KSVacuum.Uneven.Slab
