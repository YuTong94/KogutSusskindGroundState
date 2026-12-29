import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import KSVacuum.RectFamilyGroup

/-!
# Polynomial control of noncommutative products to a fixed derivative order
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}

structure Control (n : ℕ) (f : E → F) (C D : ℝ) : Prop where
  smooth : ContDiff ℝ n f
  size : 0 ≤ C
  scale : 0 ≤ D
  bound : ∀ i : ℕ, i ≤ n → ∀ x : E, ‖iteratedFDeriv ℝ i f x‖ ≤ C * D^i

theorem Control.mono {f : E → F} (h : Control n f C D) (p : C ≤ K) (q : D ≤ L) :
    Control n f K L where
  smooth := h.smooth
  size := h.size.trans p
  scale := h.scale.trans q
  bound i u x := (h.bound i u x).trans
    (mul_le_mul p (pow_le_pow_left₀ h.scale q _) (pow_nonneg h.scale _) (h.size.trans p))

theorem Control.const (a : F) (p : ‖a‖ ≤ C) : Control n (fun _ : E => a) C 0 where
  smooth := contDiff_const
  size := (norm_nonneg a).trans p
  scale := le_rfl
  bound i u x := by
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using p
    | succ i => simp [iteratedFDeriv_succ_const]

theorem Control.mul {f g : E → A} (h : Control n f C D) (p : Control n g K L) :
    Control n (fun x => f x * g x) (C*K) (D+L) where
  smooth := h.smooth.mul p.smooth
  size := mul_nonneg h.size p.size
  scale := add_nonneg h.scale p.scale
  bound i u x := by
    refine (norm_iteratedFDeriv_mul_le h.smooth p.smooth x (n := i) (by exact_mod_cast u)).trans ?_
    rw [add_pow,Finset.mul_sum]
    refine Finset.sum_le_sum fun j v => ?_
    have w := h.size
    have b := h.scale
    have t := mem_range.mp v
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.bound j (by omega) x)
      (Nat.cast_nonneg _)) (p.bound (i-j) (by omega) x) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

end KSVacuum.Haar.Forest.Rect.Jets
