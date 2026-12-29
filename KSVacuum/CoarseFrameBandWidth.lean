import KSVacuum.CoarseFrameBandPins
import KSVacuum.LogThreshold

/-!
# A logarithmic family of widths with a uniform extra parent collar
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Real
variable {k K T : ℕ} {A c z y b : ℝ}

def pad (A z : ℝ) := ⌈A*(1+Weak.R z)⌉₊
def width (A z : ℝ) := 4*pad A z+100

/-- A single condition, uniform in all child and parent volumes. -/
def Budget (A c : ℝ) (K : ℕ) (b : ℝ) :=
  ∀ y, 0 < y → y ≤ b → 1 ≤ Weak.R y ∧ log K ≤ Weak.R y ∧
    20*c*(8*A+106)*Weak.R y*y ≤ 1

theorem budgets (A c : ℝ) (K : ℕ) : Weak.small (Budget A c K) := by
  obtain ⟨u,a,b,h⟩ := (Weak.log_large (log K)).and
    (Weak.eventual_decay zero_lt_one (20*c*(8*A+106)) 1 zero_lt_one)
  refine ⟨u,a,b,?_⟩
  intro x _ e y hy f
  obtain ⟨g,w⟩ := h y hy (f.trans e)
  exact ⟨(le_max_left _ _).trans g,(le_max_right _ _).trans g,
    by simpa only [pow_one,rpow_one] using w⟩

theorem pad_ge (p : 0 ≤ A) (z : ℝ) : A*log (1/z) ≤ (pad A z:ℝ) :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) p).trans (Nat.le_ceil _)

theorem width_le (p : 0 ≤ A) (h : 1 ≤ Weak.R z) :
    (width A z:ℝ)+2 ≤ (8*A+106)*Weak.R z := by
  have a := Nat.ceil_lt_add_one (mul_nonneg p
    (by linarith : 0 ≤ 1+Weak.R z))
  simp only [width,pad,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,h,mul_le_mul_of_nonneg_left h p]

theorem Budget.fits (s : Budget A c K b) (p : 0 ≤ A) (q : 0 < c)
    (a : 0 < z) (f : z ≤ b) (h : 2 ≤ c*((T:ℝ)*z)) : 20*(width A z+2) < T := by
  obtain ⟨u,_,v⟩ := s z a f
  have r := mul_le_mul_of_nonneg_left (width_le p u) (show 0 ≤ 20*c*z by positivity)
  have e : (20*((width A z:ℝ)+2))*(c*z) < T*(c*z) := by linarith only [r,h,v]
  exact_mod_cast (lt_of_mul_lt_mul_right e (by positivity : 0 ≤ c*z))

theorem Budget.step (s : Budget A c K b) (p : 0 ≤ A) (a : 0 < z)
    (h : 100 ≤ k) (u : k ≤ K) (m : y = k*z) (f : y ≤ b) :
    width A z/k + 10 + pad A z ≤ width A y := by
  have k₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hy : 0 < y := by rw [m]; exact mul_pos k₀ a
  have d := (log_le_log k₀ (Nat.cast_le.mpr u)).trans (s y hy f).2.1
  have t : Weak.R z = log k + Weak.R y := by
    rw [m,Weak.R,Weak.R,one_div,one_div,log_inv,log_inv,log_mul k₀.ne' a.ne']
    ring
  have e : pad A z ≤ 2*pad A y := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have l : A*(1+Weak.R y) ≤ (pad A y:ℝ) := Nat.le_ceil _
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [d,t] : 1+Weak.R z ≤ 2*(1+Weak.R y)) p,l]
  have g : 100*(width A z/k) ≤ width A z :=
    (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le _ _)
  unfold width at g ⊢
  omega

end KSVacuum.Haar.Forest.Rect.Mesh.Band
