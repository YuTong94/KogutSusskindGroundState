import KSVacuum.SaddleWork

/-!
# The a priori estimate, including arbitrary right hand sides in all three rows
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

variable {Y : Fields N} {l : Fields m} {u : Nodes m} {X : ℝ}

def C (B : ℝ) := coerceBound B + (coerceBound B + 1) * H B + H B
def inverseBound (B : ℝ) := C B * (2+4*C B)

theorem C_nonneg (B : ℝ) : 0 ≤ C B := by
  have h := coerce_nonneg B
  have v := H_nonneg B
  unfold C
  positivity

theorem combine {w l u a d x b z h r : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ l) (hu : 0 ≤ u) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hz : 0 ≤ z) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (p : w + u ≤ r*(a+d) + (r+1)*h*b)
    (q : l ≤ h*(x+a+d))
    (j : a^2+d^2 ≤ w*x + b*l + u*z) :
    let c := r + (r+1)*h + h
    w + l + u ≤ c*(2+4*c)*(x+b+z) := by
  intro c
  let s := a+d
  let y := x+b+z
  have hc : 0 ≤ c := by unfold c; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have e : w+l+u ≤ c*(s+y) := by
    have m : b ≤ s+y := by unfold s y; linarith
    have n : x+a+d ≤ s+y := by unfold s y; linarith
    unfold c
    linarith only [p,q,mul_le_mul_of_nonneg_left m (show 0 ≤ (r+1)*h by positivity),
      mul_le_mul_of_nonneg_left n hh,mul_nonneg hr hy,show a+d = s from rfl]
  have v : s^2 ≤ 2*c*(s+y)*y := by
    have t : w*x+b*l+u*z ≤ (w+l+u)*y := by
      unfold y
      nlinarith only [mul_nonneg hw (add_nonneg hb hz),mul_nonneg hl (add_nonneg hx hz),
        mul_nonneg hu (add_nonneg hx hb)]
    change (a+d)^2 ≤ _
    linarith only [AxisMap.twice_sum a d,j,t,mul_le_mul_of_nonneg_right e hy]
  have r₁ : s ≤ (1+4*c)*y := by
    rcases le_total s y with d|d
    · linarith only [d,mul_nonneg hc hy]
    apply cancel_square (by positivity)
    linarith only [v,mul_le_mul_of_nonneg_left d (show 0 ≤ 2*c*y by positivity),
      mul_nonneg hs hy]
  change w+l+u ≤ c*(2+4*c)*y
  linarith only [e,mul_le_mul_of_nonneg_left r₁ hc]

theorem estimate (h : g.Regular m N) (p' : f.Regular m N) (a : Parameters D c t B)
    (hx : 0 ≤ X) (r : dual k D c t X (row g f D c t Y l u)) :
    W k D c t Y + ‖l‖ + ‖u‖ ≤ inverseBound B *
      (X + ‖L g f N m Y‖ + ‖-M g f N m (residual g f D Y u)‖) := by
  refine combine (W_pos _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hx (norm_nonneg _) (norm_nonneg _) (H_nonneg B) (coerce_nonneg B)
    (arbitrary_control h p' a Y u) (dual_multiplier h p' a hx r) ?_
  rw [← norm_sum_self,work_identity g f D c t Y l u]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (r _) (norm_inner_le_norm _ _))) (norm_inner_le_norm _ _))

end KSVacuum.Uneven.Slab
