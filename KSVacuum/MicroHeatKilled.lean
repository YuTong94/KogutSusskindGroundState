import KSVacuum.MicroHeatTail
import KSVacuum.MicroHeatSkeleton
import KSVacuum.MicroHeatRestrict

/-!
# Killing at equally spaced observations of the Haar heat semigroup
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf
open Function (uncurry)

def clock (s : ℝ) (n : ℕ) := ((n:ℝ)+1)*s

theorem clock_zero (s : ℝ) : clock s 0 = s := by simp [clock]

theorem clock_step (s : ℝ) (n : ℕ) : clock s (n+1) = s + clock s n := by
  unfold clock
  push_cast
  ring

theorem clock_double (s : ℝ) (n : ℕ) : clock s (n+n+1) = 2 * clock s n := by
  unfold clock
  push_cast
  ring

def killed (D : Set GroupQ) (s : ℝ) := skeleton (probability.restrict D) (oneLink s)

def surviving (D : Set GroupQ) (s : ℝ) (n : ℕ) := mass (probability.restrict D) (killed D s n)

variable {s : ℝ} (hs : 0 < s)
include hs

theorem clock_ge (n : ℕ) : s ≤ clock s n := by
  exact le_mul_of_one_le_left hs.le (by simp)

theorem clock_pos (n : ℕ) : 0 < clock s n := hs.trans_le (clock_ge hs n)

theorem killed_continuous (D : Set GroupQ) (n : ℕ) : Continuous (uncurry (killed D s n)) :=
  skeleton_continuous _ (oneLink_continuous hs) n

theorem surviving_continuous (D : Set GroupQ) (n : ℕ) : Continuous (surviving D s n) :=
  continuous_mass _ (killed_continuous hs D n)

theorem killed_nonneg (u : s ≤ 1) (D : Set GroupQ) (n : ℕ) (p q : GroupQ) :
    0 ≤ killed D s n p q :=
  skeleton_nonneg _ (fun a b => (oneLink_pos hs u a b).le) n p q

theorem killed_symmetric (D : Set GroupQ) (n : ℕ) (p q : GroupQ) :
    killed D s n p q = killed D s n q p :=
  skeleton_symmetric _ (oneLink_continuous hs) (oneLink_symmetric s) n p q

theorem killed_upper (D : Set GroupQ) (n : ℕ) (u : clock s n ≤ 1) (p q : GroupQ) :
    killed D s n p q ≤ oneLink (clock s n) p q := by
  induction n generalizing p q with
  | zero => rw [clock_zero]; exact le_rfl
  | succ n ih =>
    have a := (clock_ge hs (n+1)).trans u
    rw [clock_step] at u ⊢
    have b : clock s n ≤ 1 := by linarith
    rw [← oneLink_add hs (clock_pos hs n)]
    have c := oneLink_left hs p
    have d := oneLink_right (clock_pos hs n) q
    refine le_trans ?_ (setIntegral_le_integral (s := D) (int_compact (c.mul d))
      (ae_of_all _ fun z => mul_nonneg (oneLink_pos hs a p z).le
        (oneLink_pos (clock_pos hs n) b z q).le))
    exact integral_mono (int_compact (c.mul (continuous_second (killed_continuous hs D n) q)))
      (int_compact (c.mul d)) (fun z => mul_le_mul_of_nonneg_left (ih b z q)
        (oneLink_pos hs a p z).le)

end KSVacuum.Physical.PW.Micro
