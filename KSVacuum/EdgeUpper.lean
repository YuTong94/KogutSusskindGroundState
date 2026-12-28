import KSVacuum.SegmentSquare

/-!
# The longitudinal average has a uniform upper bound
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

theorem line_length (j : ℤ) (a : Draw k) : g.pos (j+1) a - g.pos j a ≤ 3*(k:ℤ) := by
  have h := (g.span j).2
  have p := g.close j a
  have q := g.close (j+1) a
  linarith [neg_le_abs (g.pos j a - g.t j - shift a),
    le_abs_self (g.pos (j+1) a - g.t (j+1) - shift a),Int.natCast_nonneg k]

theorem line_sq (u : ℤ → ℝ) (j : ℤ) :
    k * (g.L u j)^2 ≤ avg (fun a => 3 * segment (fun i => u i^2)
      (g.pos j a) (g.pos (j+1) a)) := by
  have hk := g.large
  let : NeZero k := ⟨by omega⟩
  have kp : (0:ℝ) < k := by positivity
  unfold L
  refine le_trans (mul_le_mul_of_nonneg_left (square_avg _) kp.le) ?_
  rw [← avg_scale]
  apply avg_mono
  intro a
  have l : ((g.pos (j+1) a - g.pos j a:ℤ):ℝ) ≤ 3*k := by
    exact_mod_cast g.line_length j a
  have w := (segment_sq u (g.ordered j a).le).trans
    (mul_le_mul_of_nonneg_right l (segment_nonneg (fun _ => sq_nonneg _) _ _))
  field_simp
  linarith only [w]

namespace Repeats
variable {g} (h : g.Repeats m N) [NeZero m] [NeZero N]

include h in
theorem edge_upper (u : ZMod N → ℝ) :
    k * ∑ j : ZMod m, (g.L (cycle u) (j.val : ℤ))^2 ≤ 3 * ∑ i, u i^2 := by
  have hk := g.large
  let : NeZero k := ⟨by omega⟩
  rw [mul_sum]
  refine le_trans (sum_le_sum fun j _ => g.line_sq (cycle u) j.val) ?_
  rw [sum_avg]
  refine le_trans ?_ (avg_const (ι := Draw k) _).le
  apply avg_mono
  intro a
  have hp : Function.Periodic (fun i => cycle u i ^ 2) (N:ℤ) := fun i => by
    simp only [cycle_period u i]
  have v := partition_period (m := m) hp (fun j => g.pos j a)
    (fun j => (g.ordered j a).le) (by simpa using h.sample 0 a)
  rw [← mul_sum,v]
  simp [cycle]

end Repeats
end AxisMap
end KSVacuum.Uneven
