import KSVacuum.MatrixLogSeries

/-!
# Comparison of sampled log determinants at an arbitrary truncation order
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}

theorem growth (hm : 2 ≤ M) (n : ℕ) : ∑ i ∈ range n, M^(i+1) ≤ 2*M^n := by
  have p : 0 ≤ M := by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [pow_nonneg p n]

theorem Weighted.div (h : Weighted α b f) (ha : 0 ≤ α) {z : ℂ} (p : 1 ≤ ‖z‖) :
    Weighted α b (fun t => f t/z) := by
  simp only [div_eq_mul_inv]
  exact (h.mul ha (Weighted.const α z⁻¹)).mono (mul_le_of_le_one_right h.nonneg
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ p))

theorem Rows.polynomial_bound (h : Rows α M R) (ha : 0 ≤ α) (hm : 2 ≤ M) (n : ℕ) :
    Weighted α (Fintype.card I*(2*M^n)) (fun t => polynomial n (R t)) := by
  have q (j : ℕ) := ((h.pow ha (by linarith) (j+1)).trace).div ha
    (z:=(j:ℂ)+1) (by
      rw [← Nat.cast_succ,Complex.norm_natCast]
      simp)
  have a := Weighted.sum (range n) (b:=fun j => Fintype.card I*M^(j+1))
    (f:=fun j t => ((R t)^(j+1)).trace/((j:ℂ)+1)) (fun j _ => q j)
  rw [← mul_sum] at a
  exact a.mono (mul_le_mul_of_nonneg_left (growth hm n) (by positivity))

def ld (A : Matrix I I ℂ) : ℂ := -(log ‖(1-A).det‖ : ℂ)

structure Regular (R : ℝ → Matrix I I ℂ) (α M a : ℝ) : Prop where
  decay : 0 < α
  budget : 2 ≤ M
  charge : Rows α M R
  herm : ∀ t, (R t).IsHermitian
  spectral : ∀ t i, |(herm t).eigenvalues i| ≤ a
  pos : 0 ≤ a
  gap : a < 1

theorem Regular.compare (h : Regular R α M a) (r : 0 < T) (q : 0 < U) (s t : ℝ) (n : ℕ) :
    ‖mean T s (ld ∘ R) - mean U t (ld ∘ R)‖ ≤
      Fintype.card I * (2*(a^(n+1)/(1-a))+4*(exp (-α*(min T U:ℕ))*M^n)) := by
  let u := fun z => polynomial n (R z)
  have g : ∀ z, ‖u z - (ld ∘ R) z‖ ≤ Fintype.card I * (a^(n+1)/(1-a)) := by
    intro z
    simpa only [u,Function.comp_apply,ld,sub_neg_eq_add] using
      approx (h.herm z) (h.spectral z) h.gap n
  have v := (h.charge.polynomial_bound h.decay.le h.budget n).center h.decay.le r q s t
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mean T s u) _).trans ?_
  refine le_trans (add_le_add (le_of_eq (norm_sub_rev _ _))
    (norm_sub_le_norm_sub_add_norm_sub _ (mean U t u) _)) ?_
  apply le_trans (add_le_add (mean_diff r s g) (add_le_add v (mean_diff q t g)))
  exact le_of_eq (by ring)

end KSVacuum.CircleLog
