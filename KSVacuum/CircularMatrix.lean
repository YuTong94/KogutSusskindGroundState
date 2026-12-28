import KSVacuum.IntegerTwist
import KSVacuum.LogPeriod

/-!
# Matrix on a time circle, its Fourier coordinates and determinant
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}
open Matrix

abbrev Space (I : Type) (T : ℕ) := I × Fin T
abbrev Square (I : Type) := Matrix I I ℂ

def forward (I : Type) [DecidableEq I] (T : ℕ) (s : ℝ) : Square (Space I T) :=
  Matrix.of fun i j => if i.1 = j.1 then character i.2.val (angle s j.2) else 0

def backward (I : Type) [DecidableEq I] (T : ℕ) (s : ℝ) : Square (Space I T) :=
  Matrix.of fun i j => if i.1 = j.1 then (T:ℂ)⁻¹ * character (-(j.2.val:ℤ)) (angle s i.2) else 0

def direct (T : ℕ) (s : ℝ) (R : ℝ → Square I) :=
  blockDiagonal (fun i : Fin T => R (angle s i))

def circle (T : ℕ) (s : ℝ) (R : ℝ → Square I) : Square (Space I T) :=
  Matrix.of fun i j => mean T s (fun t => character ((i.2.val:ℤ)-j.2.val) t * R t i.1 j.1)

omit [Fintype I] [DecidableEq I] in
theorem entry (T : ℕ) (s : ℝ) (R : ℝ → Square I) (i j : Space I T) :
    circle T s R i j = (T:ℂ)⁻¹ * ∑ k : Fin T,
      character i.2.val (angle s k) * R (angle s k) i.1 j.1 *
        character (-(j.2.val:ℤ)) (angle s k) := by
  simp only [circle,of_apply,mean,sub_eq_add_neg,← char_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem forward_direct (T : ℕ) (s : ℝ) (R : ℝ → Square I) (i j : Space I T) :
    (forward I T s * direct T s R) i j =
      character i.2.val (angle s j.2) * R (angle s j.2) i.1 j.1 := by
  rw [Matrix.mul_apply,sum_eq_single (i.1,j.2)]
  · simp [forward,direct,blockDiagonal_apply]
  · rintro ⟨x,k⟩ _ h
    by_cases v : i.1 = x
    · have e : k ≠ j.2 := by rintro rfl; exact h (by rw [v])
      simp [direct,blockDiagonal_apply,e]
    simp [forward,v]
  simp

theorem fourier (T : ℕ) (s : ℝ) (R : ℝ → Square I) :
    circle T s R = forward I T s * direct T s R * backward I T s := by
  ext i j
  rw [entry,Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single j.1]
  · rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [forward_direct]
    simp [backward]
    ring
  · intro x _ h
    simp [backward,h]
  simp

omit [Fintype I] in
theorem circle_identity (h : 0 < T) (s : ℝ) :
    circle T s (fun _ => (1 : Square I)) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    simp only [circle,of_apply,Matrix.one_apply_eq,mul_one]
    rw [mean_low h s _ (by omega) (by omega)]
    simp [Matrix.one_apply,Fin.ext_iff,sub_eq_zero]
  simp [circle,Matrix.one_apply,e,mean]

theorem inverse (I : Type) [Fintype I] [DecidableEq I] (h : 0 < T) (s : ℝ) :
    forward I T s * backward I T s = 1 := by
  have e := circle_identity (I:=I) h s
  have a : direct T s (fun _ => (1 : Square I)) = 1 := blockDiagonal_one
  rwa [fourier,a,mul_one] at e

theorem circle_det (h : 0 < T) (s : ℝ) (R : ℝ → Square I) :
    (circle T s R).det = ∏ k : Fin T, (R (angle s k)).det := by
  rw [fourier,det_mul,det_mul,mul_right_comm,← det_mul,inverse _ h,det_one,one_mul,
    direct,det_blockDiagonal]

end KSVacuum.CircleLog
