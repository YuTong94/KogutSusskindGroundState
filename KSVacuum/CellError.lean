import KSVacuum.LengthMismatch

/-!
# A local interpolation estimate valid in both channels
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

variable {g} [NeZero m] [NeZero N] (h : g.Regular m N)
include h

theorem line_osc (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    (g.fill true (g.L u) x - u x)^2 ≤ 8*g.variation u j + (u x)^2/5000 := by
  have hk := g.large
  let : NeZero k := ⟨by omega⟩
  have q : g.fill true (g.L u) x - u x = avg fun r =>
      segment u (g.pos j r) (g.pos (j+1) r) / g.width j - u x := by
    rw [avg_sub,avg_const]
    simp only [fill,↓reduceIte,g.cell_eq a b,L,← avg_scale]
    apply congrArg (· - u x)
    apply congrArg avg
    funext r
    have kp : (k:ℝ) ≠ 0 := by positivity
    field_simp
  rw [q]
  refine (square_avg _).trans (le_trans ?_ (avg_const (ι := Draw k) _).le)
  apply avg_mono
  intro r
  refine line_error (g.width_pos j) (g.variation_pos u j) (g.ordered j r).le
    (ratio h j r) u (u x) ?_
  intro i l d
  have w := g.positions j r
  exact g.osc u (g.inner a b) ⟨w.1.1.trans l,d.le.trans w.2.2⟩

theorem point_error (e : Bool) (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    (g.fill e (g.sample e u) x - u x)^2 ≤ 8*g.variation u j + (u x)^2/5000 := by
  cases e
  · exact (g.node_osc u a b).trans (by linarith [g.variation_pos u j,sq_nonneg (u x)])
  exact line_osc h u a b

def errors (g : AxisMap k) (e : Bool) (u : ℤ → ℝ) (x : ℤ) :=
  (g.fill e (g.sample e u) x - u x)^2

theorem cell_error (e : Bool) (u : ℤ → ℝ) (j : ℤ) :
    segment (g.errors e u) (g.t j) (g.t (j+1)) ≤
      16*k*g.variation u j + segment (fun i => u i^2) (g.t j) (g.t (j+1))/5000 := by
  have r := (g.span j).2
  unfold segment
  refine le_trans (sum_le_sum fun i hi => point_error h e u (x := g.t j+i) (j := j)
    (by omega) (by rw [mem_range] at hi; omega)) ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div]
  apply add_le_add_left
  have q : ((g.t (j+1)-g.t j).toNat:ℝ) ≤ 2*k := by
    exact_mod_cast (show (g.t (j+1)-g.t j).toNat ≤ 2*k by omega)
  linarith only [mul_le_mul_of_nonneg_right q (g.variation_pos u j)]

end AxisMap
end KSVacuum.Uneven
