import KSVacuum.ImageBill

/-!
# A volume bound independent of the number of reductions
-/

noncomputable section
open Finset Real
namespace KSVacuum.CircleLog
open Weak

variable {x A d : ℝ} {i n : ℕ}

def fee (A d : ℝ) := A * charge d * (1 - exp (-(d/2)))⁻¹

theorem total (s : Finset ℕ) (hd : 0 < d) (hx : 0 < x) (hR : 6/d ≤ R x)
    {t v : ℕ → ℝ} (ht : ∀ i ∈ s, R x ^ 2 + i ≤ t i) (hA : 0 ≤ A)
    (hv : ∀ i ∈ s, v i*x^2 ≤ A*(t i)^3) :
    ∑ i ∈ s, v i * exp (-d*t i) ≤ fee A d * x := by
  have e := hasSum_geometric_of_lt_one (exp_pos (-(d/2))).le
    (exp_lt_one_iff.mpr (by linarith))
  have q := e.summable.sum_le_tsum s (fun i _ => by positivity)
  rw [e.tsum_eq] at q
  apply (sum_le_sum (fun i hi => sparse hd hx hR (ht i hi) hA (hv i hi))).trans
  have hp : 0 < charge d := by unfold charge; positivity
  rw [← mul_sum,fee, mul_right_comm (A * charge d) _ x]
  exact mul_le_mul_of_nonneg_left q (by positivity)

theorem uniform_total (hd : 0 < d) (hA : 0 ≤ A) {ε : ℝ} (he : 0 < ε) :
    small (fun x => ∀ (s : Finset ℕ) (t v : ℕ → ℝ),
      (∀ i ∈ s, R x ^ 2 + i ≤ t i) → (∀ i ∈ s, v i*x^2 ≤ A*(t i)^3) →
      ∑ i ∈ s, v i * exp (-d*t i) ≤ ε) := by
  apply ((log_large (6/d)).and (eventual_decay (c:=1) (by norm_num) (fee A d) 0 he)).mono
  rintro x hx _ ⟨h,p⟩ s t v ht hv
  apply (total s hd hx ((le_max_right _ _).trans h) ht hA hv).trans
  simpa using p

end KSVacuum.CircleLog
