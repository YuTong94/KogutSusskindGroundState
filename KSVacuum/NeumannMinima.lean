import KSVacuum.NeumannRatio

/-!
# Displacement of the minimizer under an exterior perturbation
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
open Cube.Matrix

omit [DecidableEq I] in
theorem anchor_bound {b L : ℝ} {u v : I → ℝ} (hb : 0 < b) (hl : 0 ≤ L)
    (h : b * (∑ j, u j ^ 2) ≤ ∑ j, u j * v j) (d : ∑ j, v j ^ 2 ≤ L^2) (i : I) :
    b * |u i| ≤ L := by
  have z : 0 ≤ ∑ j, u j ^ 2 := by positivity
  rcases z.eq_or_lt with e|e
  · have q := (single_le_sum (f := fun j => u j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans e.ge
    have a : u i = 0 := sq_eq_zero_iff.mp (le_antisymm q (sq_nonneg _))
    rwa [a, abs_zero, mul_zero]
  have k := ((pow_le_pow_left₀ (mul_nonneg hb.le z) h 2).trans
    (univ.sum_mul_sq_le_sq_mul_sq u v)).trans (mul_le_mul_of_nonneg_left d z)
  rw [mul_pow, pow_two (∑ j, u j ^ 2), ← mul_assoc, mul_comm (∑ j, u j ^ 2) (L^2)] at k
  apply le_of_sq_le_sq _ hl
  rw [mul_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => u j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _)).trans (le_of_mul_le_mul_right k e)

theorem force_anchor {w m x : I → ℝ} {L : ℝ} (hm : m ∈ B.carrier) (hx : x ∈ B.carrier)
    (hc : 0 < c) (hl : 0 ≤ L) (i : I) (hi : w i = 0)
    (h : ∀ z ∈ B.carrier, Lower (conjugate (P.jac z) w) c)
    (d : ∑ j, exp (w j)^2 * (P.A j x - P.A j m)^2 ≤ L^2) :
    c * |x i - m i| ≤ L := by
  let u := fun j => exp (w j) * (x j - m j)
  let v := fun j => exp (w j) * (P.A j x - P.A j m)
  have a : c * (∑ j, u j^2) ≤ ∑ j, u j*v j := by
    simp only [u,v,mul_pow]
    apply (force hm hx h).trans_eq
    exact sum_congr rfl fun _ _ => by ring
  have e := anchor_bound hc hl a (by simpa only [v,mul_pow] using d) i
  simpa [u,hi] using e

/-- The comparison requires curvature of the first potential and
closeness of the gradients at the second stationary point. -/
theorem lemma_five_minimum (h : Regular B P G α c M) (growth : G.Growth V k)
    (hv : 0 ≤ V) (hC : 0 ≤ C) (i : I) (a : Agreement B P Q G α C D i)
    {m n : I → ℝ} (hm : m ∈ B.carrier) (hn : n ∈ B.carrier)
    (zm : ∀ j, P.A j m = 0) (zn : ∀ j, Q.A j n = 0) :
    |n i - m i| ≤ (2/c * C * budget V (decay α c M) k) * exp (-(decay α c M/2)*D) := by
  let s := decay α c M
  have e := h _ hm
  have hs := e.range
  have k' := (a _ hn).norm hs.1 ((half_le_self hs.1.le).trans (hs.2.trans
    (half_le_self e.exponent.le))) growth hv
  let L := C * budget V s k * attenuation s D
  have hl : 0 ≤ L := mul_nonneg (mul_nonneg hC (budget_nonneg ..)) (atten_pos ..).le
  have v := force_anchor (P := P) (w := fun j => -s * G.d i j) hm hn
    (half_pos e.gap) hl i (by simp [Hessian.Grid.zero]) (fun x hx => (h x hx).weighted i)
    (by simpa only [zm, zn, sub_zero, zero_sub, neg_sq, neg_mul, s, L] using k')
  apply ((le_div_iff₀' (half_pos e.gap)).mpr v).trans_eq
  unfold L s attenuation
  ring

end KSVacuum.Neumann
