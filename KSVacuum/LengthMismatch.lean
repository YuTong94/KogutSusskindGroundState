import KSVacuum.WindowVariation

/-!
# The line average on a shifted interval normalized by the home width
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

theorem twice_sum (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
  linarith only [sq_nonneg (x-y)]

theorem line_error {w V : ℝ} (p : 0 < w) (s : 0 ≤ V)
    (d : x ≤ y) (r : |((y-x:ℤ):ℝ) / w - 1| ≤ 1/100)
    (u : ℤ → ℝ) (c : ℝ) (a : ∀ i, x ≤ i → i < y → (u i-c)^2 ≤ V) :
    (segment u x y / w - c)^2 ≤ 8*V + c^2/5000 := by
  let l : ℝ := ((y-x:ℤ):ℝ)
  have h : 0 ≤ l := by unfold l; exact_mod_cast sub_nonneg.mpr d
  have h₂ : l/w ≤ 2 := by change |l/w-1| ≤ _ at r; linarith [(abs_le.mp r).2]
  have e : segment (fun i => (u i - c)^2) x y ≤ l * V := by
    unfold segment
    apply le_trans (sum_le_sum (s := range (y-x).toNat) (fun i hi => a (x+i) (by omega) (by rw [mem_range] at hi; omega)))
    rw [sum_const,card_range,nsmul_eq_mul,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have q : (segment (fun i => u i-c) x y / w)^2 ≤ 4*V := by
    rw [div_pow]
    apply le_trans (div_le_div_of_nonneg_right ((segment_sq (fun i => u i-c) d).trans
      (mul_le_mul_of_nonneg_left e h)) (sq_nonneg w))
    change l*(l*V)/w^2 ≤ _
    rw [show l*(l*V)/w^2 = (l/w)^2*V by ring]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [pow_le_pow_left₀ (show 0 ≤ l/w by positivity) h₂ 2]) s
  have z : (l/w-1)^2 ≤ (1/100:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) r 2
  have b : segment (fun i => u i-c) x y = segment u x y - l*c := by
    simp only [segment,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,l]
    rw [← Int.cast_natCast (R := ℝ) (y-x).toNat,Int.toNat_of_nonneg (by omega)]
  rw [show segment u x y / w - c =
    segment (fun i => u i-c) x y / w + (l/w-1)*c by rw [b]; ring]
  refine (twice_sum _ _).trans ?_
  rw [mul_pow]
  linarith only [q,mul_le_mul_of_nonneg_right z (sq_nonneg c)]

variable {g} [NeZero m] [NeZero N] (h : g.Regular m N)

include h in
theorem ratio (j : ℤ) (a : Draw k) :
    |((g.pos (j+1) a - g.pos j a : ℤ):ℝ) / g.width j - 1| ≤ 1/100 := by
  have q := g.width_pos j
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ q,div_le_iff₀ q]
  have e := h.straight j a
  have s := h.pitch j
  have r := (g.span j).1
  have a₁ : (99:ℝ)*g.width j ≤ 100*((g.pos (j+1) a - g.pos j a : ℤ):ℝ) := by
    unfold width
    exact_mod_cast (show 99*(g.t (j+1) - g.t j) ≤ 100*(g.pos (j+1) a - g.pos j a) by
      have := e.1; omega)
  have a₂ : (100:ℝ)*((g.pos (j+1) a - g.pos j a : ℤ):ℝ) ≤ 101*g.width j := by
    unfold width
    exact_mod_cast (show 100*(g.pos (j+1) a - g.pos j a) ≤ 101*(g.t (j+1) - g.t j) by
      have := e.2; omega)
  constructor <;> linarith

end AxisMap
end KSVacuum.Uneven
