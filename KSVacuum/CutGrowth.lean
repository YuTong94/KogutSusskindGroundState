import KSVacuum.CutAlgebra

/-!
# Energy moments suffice for the endpoint trace

Only diagonal estimates on the inserted vectors are needed for
domination, both in the original norm and in the energy form.
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum.Insertion

structure Product (D : Entries) (v : ℕ → ℝ) (H : Entries) : Prop where
  series : ∀ i j, HasSum (fun k => v k * (D i k * D k j)) (H i j)

variable {v E : ℕ → ℝ} {D B H : Entries} {C : ℝ}

theorem Product.limit (h : Product D v H) (i j : ℕ) :
    Tendsto (fun n => sandSum D v n i j) atTop (𝓝 (H i j)) :=
  (h.series i j).tendsto_sum_nat

theorem Product.partial_bound (h : Product D v H) (hs : ∀ i j, D i j = D j i)
    (hv : ∀ k, 0 ≤ v k) (n i j : ℕ) :
    |sandSum D v n i j| ≤ (H i i + H j j)/2 := by
  have r (i : ℕ) : sandSum D v n i i ≤ H i i := by
    rw [sandSum,← (h.series i i).tsum_eq]
    exact (h.series i i).summable.sum_le_tsum _ fun k _ => by
      rw [hs k i,← sq]
      exact mul_nonneg (hv _) (sq_nonneg _)
  apply le_trans _ (div_le_div_of_nonneg_right (add_le_add (r i) (r j)) (by norm_num))
  unfold sandSum
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hs k i,hs k j,abs_mul,abs_of_nonneg (hv k),abs_mul]
  nlinarith [mul_nonneg (hv k) (sq_nonneg (|D i k|-|D j k|)),
    mul_eq_mul_left_iff.mpr (Or.inl (sq_abs (D i k)) : |D i k|^2 = (D i k)^2 ∨ v k = 0),
    mul_eq_mul_left_iff.mpr (Or.inl (sq_abs (D j k)) : |D j k|^2 = (D j k)^2 ∨ v k = 0)]

structure Moments (E : ℕ → ℝ) (D B H : Entries) (C : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ E i
  large : 1 ≤ C
  symm : ∀ i j, D i j = D j i
  nonzero : D 0 0 ≠ 0
  norm : Product D (fun _ => 1) B
  energy : Product D E H
  mass : ∀ i, B i i ≤ 1
  cost : ∀ i, H i i ≤ C*(1+E i)

namespace Moments
variable (h : Moments E D B H C)
include h

theorem d_bound (i j : ℕ) : |D i j| ≤ 1 := by
  have b := (h.norm.series i i).summable.le_tsum j (fun k _ => by
    rw [one_mul,h.symm k i,← sq]; exact sq_nonneg _)
  rw [(h.norm.series i i).tsum_eq,h.symm j i,one_mul,← sq] at b
  nlinarith [h.mass i,sq_abs (D i j)]

theorem a_bound (n i j : ℕ) : |square D n i j| ≤ 1 :=
  (h.norm.partial_bound h.symm (fun _ => zero_le_one) n i j).trans
    (by linarith [h.mass i,h.mass j])

theorem radius_bound (i j : ℕ) :
    1 + (E i + E j)/2 + (C*(1+E i)+C*(1+E j))/2 ≤
      radius E (C+1) i * radius E (C+1) j := by
  have a := h.nonneg i
  have b := h.nonneg j
  have c := h.large
  unfold radius
  have hC : 0 ≤ C := by linarith
  have d : 1 + (E i + E j)/2 + (C*(1+E i)+C*(1+E j))/2 ≤
      (C+1) * ((1+E i)*(1+E j)) := by
    nlinarith [mul_nonneg (add_nonneg hC zero_le_one) (mul_nonneg a b)]
  exact d.trans (by rw [mul_mul_mul_comm,← sq]; gcongr; nlinarith)

theorem radius_one (i j : ℕ) : 1 ≤ radius E (C+1) i * radius E (C+1) j :=
  le_trans (by nlinarith [h.nonneg i,h.nonneg j,h.large]) (h.radius_bound i j)

theorem endpoint (n : ℕ) : Fits (radius E (C+1)) (edge D E n) := by
  intro i j
  have a := h.nonneg i
  have b := h.nonneg j
  apply le_trans _ (h.radius_bound i j)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (E i+E j)/2 by positivity)]
  have u := mul_le_of_le_one_right (show 0 ≤ (E i + E j)/2 by positivity) (h.a_bound n i j)
  have t := h.energy.partial_bound h.symm h.nonneg n i j
  linarith [h.cost i,h.cost j]

end Moments
end KSVacuum.Insertion
