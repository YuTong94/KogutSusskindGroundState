import KSVacuum.MicroBarrierSums

/-!
# Linear operations on the normalized logarithmic series
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff
variable {I : Type} {E : Profile I} {b : ℕ → Profile I} {a s : ℝ} {Y : LinkField I}

def mix (a x : ℝ) (f : ℕ → ℝ) := (-1/a)*x + ∑ j ∈ range 4, a^j*f j

def layer (a : ℝ) (b : ℕ → Profile I) (j : ℕ) : Profile I :=
  fun t X => a^j * b j t X

theorem layer_regular (a : ℝ) (k : ∀ j ≤ 3, RegularAt (b j) s Y) :
    ∀ j ∈ range 4, RegularAt (layer a b j) s Y :=
  fun j hj => (RegularAt.const (a^j)).mul (k j (by rw [mem_range] at hj; omega))

variable [Fintype I]

theorem wkbLog_form (a : ℝ) (E : Profile I) (b : ℕ → Profile I) :
    wkbLog a E b = fun t X => normalization I a t +
      ((-1/a)*E t X + ∑ j ∈ range 4, layer a b j t X) := by
  funext t X
  simp only [wkbLog,layer]
  ring

variable (ha : 0 < a) (hs : 0 < s)
include ha hs

theorem log_smooth (h : SmoothAt E s Y) (k : ∀ j ≤ 3, SmoothAt (b j) s Y) :
    SmoothAt (wkbLog a E b) s Y := by
  rw [wkbLog_form]
  exact (SmoothAt.ofTime (normalization_smooth I ha hs)).add
    (((SmoothAt.const (-1/a)).mul h).add (SmoothAt.sum (U := layer a b) (range 4)
      fun j hj => (SmoothAt.const (a^j)).mul (k j (by rw [mem_range] at hj; omega))))

theorem norm_reg (Y : LinkField I) :
    RegularAt (fun t _ => normalization I a t) s Y :=
  RegularAt.ofTime ((normalization_smooth I ha hs).differentiableAt one_ne_zero)

variable (h : RegularAt E s Y) (k : ∀ j ≤ 3, RegularAt (b j) s Y)
include h k

theorem log_speed :
    speed (wkbLog a E b) s Y = -3 * (Fintype.card I:ℝ) / (2*s) +
      mix a (speed E s Y) (fun j => speed (b j) s Y) := by
  have d := layer_regular a k
  have t := (RegularAt.const (-1/a)).mul h
  rw [wkbLog_form,(norm_reg ha hs Y).speed_add (t.add (RegularAt.sum (range 4) d)),
    t.speed_add (RegularAt.sum (range 4) d),
    (RegularAt.const (-1/a)).speed_mul h,speed_sum (range 4) d,mix]
  have c (j : ℕ) (hj : j ∈ range 4) :
      speed (layer a b j) s Y = a^j * speed (b j) s Y := by
    unfold layer
    rw [(RegularAt.const (a^j)).speed_mul (k j (by rw [mem_range] at hj; omega))]
    simp [speed]
  rw [sum_congr rfl c]
  simp only [speed,deriv_const,zero_mul,zero_add,normalization_rate I ha hs]

end Barrier

end KSVacuum.Physical.PW.Micro
