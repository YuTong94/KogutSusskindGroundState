import KSVacuum.MeshAction

/-!
# Normalizations of the free-mode transfer with half pins
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

open Haar MeasureTheory
variable {t : ℝ} {n : ℕ}

def amplitude (δ : ℝ) := ∏ i, √(1/(2*π)) / radius hn r δ i

def transfer (δ α : ℝ) (x y : Index N → ℝ) :=
  amplitude hn r δ * exp (-action hn r δ α x y)

theorem transfer_eq (hd : 0 < δ) (ha : 0 ≤ α) (hw : ∀ i, 0 < rate hn r δ α i)
    (x y : Index N → ℝ) :
    jac hn r δ * transfer hn r δ α (mapModes hn r δ α x) (mapModes hn r δ α y) =
      Mehler.productKernel (rate hn r δ α) δ δ x y := by
  rw [transfer,change_cost hn r hd ha hw,Mehler.product_eq,← mul_assoc,jac,amplitude,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  have k := sinh_pos_iff.mpr (mul_pos hd (hw i))
  rw [mul_div_cancel₀ _ (radius_pos hn r hd i).ne',Mehler.width]
  congr 1
  field_simp

theorem split_transfer (δ α : ℝ) (x y : Index N → ℝ) :
    transfer hn r δ α x y =
      exp (-(α*δ/2)*potential hn r (expand (basis hn r 0) x)) *
      transfer hn r δ 0 x y *
      exp (-(α*δ/2)*potential hn r (expand (basis hn r 0) y)) := by
  unfold transfer action term
  rw [mul_left_comm _ (amplitude _ _ _),mul_assoc (amplitude _ _ _),← exp_add,← exp_add]
  congr 2
  ring

def particle (t x y : ℝ) := √(1/(2*π*t))*exp (-((x-y)^2/(2*t)))

def oscillator (w δ x y : ℝ) :=
  if w = 0 then particle δ x y else Mehler.kernel w (δ*w) x y

theorem free_one (hd : 0 < δ) (i : Index N) (x y : ℝ) :
    let a := radius hn r δ i
    oscillator (freq hn r 0 i) δ x y = √(1/(2*π))/a *
      exp (-((cosh (length hn r δ i)*(x/a)^2+cosh (length hn r δ i)*(y/a)^2)/2 -
        x/a*(y/a))) := by
  intro a
  have hp : 0 < a := radius_pos hn r hd i
  have e : a^2 = δ * ratio (length hn r δ i) := radius_sq hn r hd i
  have h₁ : √(1/(2*π))/a = √(1/(2*π*a^2)) := by
    rw [← div_div (1:ℝ) (2*π) (a^2),sqrt_div (by positivity : 0 ≤ 1/(2*π)),sqrt_sq hp.le]
  have h₂ : (cosh (length hn r δ i)*(x/a)^2+cosh (length hn r δ i)*(y/a)^2)/2 -
      x/a*(y/a) = (cosh (length hn r δ i)*(x^2+y^2)-2*x*y)/(2*a^2) := by
    field_simp
  rw [h₁,h₂,e,oscillator]
  split
  next h =>
    rw [length,h,mul_zero,particle]
    simp only [ratio,ite_true,cosh_zero,mul_one,one_mul]
    congr 4
    ring
  next h =>
    have h₃ := (freq_nonneg hn r 0 i).lt_of_ne (Ne.symm h)
    have h₄ := sinh_pos_iff.mpr (mul_pos hd h₃)
    rw [Mehler.kernel,Mehler.cost,Mehler.width,length,ratio,ite_eq_right (mul_ne_zero hd.ne' h)]
    congr 2 <;> field_simp

end KSVacuum.Oscillator.Mesh
