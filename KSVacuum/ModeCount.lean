import KSVacuum.WindowRank

/-!
# A uniform two-dimensional spectral counting estimate

Take d = 1 + floor(N/(4R)). Every mode below frequency R retains
a fixed fraction of its mass after averaging. The sum of all retained
masses is at most 8N²/d². This avoids momentum labels, and applies to
any additional positive pinning form.
-/

noncomputable section
open scoped Quaternion
open Finset
namespace KSVacuum.Oscillator
open Axis Hodge
variable {N d R : ℕ}

theorem retain {r : ℝ} (hr : 0 < r) (hn : 0 < N) (hd : 0 < d)
    (hs : 4*r*(d-1:ℝ) ≤ N)
    {A : Links} (hp : Periodic N A) (ho : Orthogonal N A)
    (hu : ‖sampleSpace N A‖ = 1) (he : (N:ℝ)^2 * mass N (curl A) ≤ r^2) :
    1 ≤ 4*(mass N (window d (component A x)) + mass N (window d (component A y))) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hd')) hs 2
  have h2 := (mul_le_mul_of_nonneg_right h1 (mass_nonneg N (curl A))).trans he
  have h3 : 16*((d:ℝ)-1)^2 * mass N (curl A) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [h2]
  have h4 := add_le_add (window_lower hn hd (periodic_component hp x))
    (window_lower hn hd (periodic_component hp y))
  have hm := sample_norm N A
  rw [hu,one_pow,totalMass] at hm
  rw [← orthogonal_energy hn hp ho] at h3
  linarith

def width (N R : ℕ) := N/(4*R)+1

theorem width_bounds (hn : 0 < N) (hr : 0 < R) :
    0 < width N R ∧ width N R ≤ N ∧ 4*(R:ℝ)*((width N R:ℝ)-1) ≤ N ∧
    (N:ℝ) ≤ 4*R*width N R := by
  have he : N / (4*R) < N := (Nat.div_lt_self hn (by omega))
  have hle := Nat.mul_div_le N (4*R)
  have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*R)).mp
    (show N/(4*R) < width N R from Nat.lt_succ_self _)
  refine ⟨Nat.succ_pos _,he,?_,?_⟩
  · rw [width,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact_mod_cast hle
  · rw [mul_comm (4 * (R:ℝ))]
    exact_mod_cast hlt.le

theorem count {ι : Type*} [Fintype ι] {A : ι → Links} (hn : 0 < N) (hr : 0 < R)
    (hp : ∀ j, Periodic N (A j)) (ho : ∀ j, Orthogonal N (A j))
    (hv : Orthonormal ℝ (fun j => sampleSpace N (A j)))
    (he : ∀ j, (N:ℝ)^2 * mass N (curl (A j)) ≤ (R:ℝ)^2) :
    Fintype.card ι ≤ 512 * R^2 := by
  obtain ⟨hd,hd',h₁,h₂⟩ := width_bounds hn hr
  have hr' : (0:ℝ) < R := by positivity
  have k := sum_le_sum (s := univ) fun j _ =>
    retain hr' hn hd h₁ (hp j) (ho j) (hv.norm_eq_one j) (he j)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,sum_add_distrib] at k
  have e := add_le_add (window_sum hn hd hd' hp hv x) (window_sum hn hd hd' hp hv y)
  have hl : (Fintype.card ι:ℝ) ≤ 512 * (R:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos (show (0:ℝ) < width N R by positivity) 2)
    linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg (width N R:ℝ)), e,
      pow_le_pow_left₀ (by positivity) h₂ 2]
  exact_mod_cast hl

end KSVacuum.Oscillator
