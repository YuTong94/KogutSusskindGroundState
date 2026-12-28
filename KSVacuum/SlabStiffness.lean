import KSVacuum.SlabNumerator

/-!
# The coefficient F in the curl representation of the slab energy
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}

def stiffness (c p t : ℝ) :=
  if p = 0 then c*(2+t)/3 else
    (2*p*(cosh (c*p)-t)/sinh (c*p) - 2*(1-t)/c)/p^2

theorem stiffness_eq (hc : 0 < c) (hp : 0 < p) (t : ℝ) :
    stiffness c p t * (p^2*c*sinh (c*p)) = numerator (c*p) t := by
  have h := sinh_pos_iff.mpr (mul_pos hc hp)
  rw [stiffness,ite_eq_right hp.ne',numerator]
  field_simp

theorem stiffness_bounds (hc : 0 < c) (hp : 0 ≤ p) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    c ≤ (3+(c*p)^2) * stiffness c p t ∧ stiffness c p t ≤ c := by
  rcases hp.eq_or_lt with rfl|q
  · simp only [stiffness,↓reduceIte,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1 hc.le,
      mul_le_mul_of_nonneg_left ht.2 hc.le]
  have z := numerator_bounds (mul_pos hc q).le ht
  have a := z.1
  have b := z.2
  rw [← stiffness_eq hc q t] at a b
  have h := sinh_pos_iff.mpr (mul_pos hc q)
  have w : 0 < p^2*c*sinh (c*p) := by positivity
  constructor <;> apply le_of_mul_le_mul_right _ w <;> linarith only [a,b]

def scale (c : ℝ) := 3/c + c

theorem scale_pos (hc : 0 < c) : 0 < scale c := by unfold scale; positivity

theorem scale_c (hc : 0 < c) : c ≤ scale c := by
  unfold scale
  exact le_add_of_nonneg_left (by positivity)

theorem stiffness_pos (hc : 0 < c) (hp : 0 ≤ p) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    0 < stiffness c p t := by
  exact pos_of_mul_pos_right (hc.trans_le (stiffness_bounds hc hp ht).1) (by positivity)

theorem stiffness_floor (hc : 0 < c) (hp : 0 ≤ p) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    1 ≤ scale c * (1+p^2) * stiffness c p t := by
  have q : 3 + (c*p)^2 ≤ c * (scale c * (1+p^2)) := by
    unfold scale
    field_simp
    nlinarith [sq_nonneg p,sq_nonneg c]
  apply le_of_mul_le_mul_left _ hc
  linarith only [(stiffness_bounds hc hp ht).1,
    mul_le_mul_of_nonneg_right q (stiffness_pos hc hp ht).le]

end KSVacuum.Uneven.Slab
