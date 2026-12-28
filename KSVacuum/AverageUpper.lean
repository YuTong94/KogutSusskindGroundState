import KSVacuum.PackedDraw
import KSVacuum.EdgeUpper
import KSVacuum.AxisLinear

/-!
# Uniform bounds for both actual one-dimensional averages
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace Pattern
variable (s : Pattern n) (hb : 0 < b) (h : ∀ j : ℤ, s.p (j+b*m) = s.p j + N)
    [NeZero m] [NeZero N]

include h in
theorem contraction (u : ℤ → ℝ) (hp : Function.Periodic u (N:ℤ)) (hu : ∀ i, 0 ≤ u i) :
    (↑(b*n):ℝ) * ∑ j : ZMod m, (s.axis hb).M u j.val ≤ ∑ i : ZMod N, u i.val := by
  have hn := s.large
  let : NeZero n := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  rw [mul_sum]
  simp only [AxisMap.M,regroup_avg,sum_avg]
  refine le_trans ?_ (avg_const (ι := Digits b n) _).le
  apply avg_mono
  intro z
  refine le_trans (sum_le_sum fun j _ => s.packed u z hu j.val) ?_
  refine (partition_period (m := m) hp (fun i => s.start z (b*i)) ?_ ?_).le
  · intro i
    simp only [start]
    apply sub_le_sub_right
    have g := s.apart (show b*i-(z.1.val:ℤ) < b*(i+1)-z.1.val by rw [mul_add,mul_one]; omega)
    omega
  simp only [start,mul_zero,show (b:ℤ)*m - z.1.val = 0-z.1.val+b*m by ring,h]
  ring

include h in
theorem node_upper (u : ZMod N → ℝ) :
    (↑(b*n):ℝ) * ∑ j : ZMod m, ((s.axis hb).M (cycle u) j.val)^2 ≤ ∑ i, u i^2 := by
  have hn := s.large
  let : NeZero (b*n) := ⟨by positivity⟩
  have q := s.contraction hb h (fun i => cycle u i^2) (fun i => by simp only [cycle_period u i])
    (fun _ => sq_nonneg _)
  simp only [cycle,Int.cast_natCast,ZMod.natCast_zmod_val] at q
  exact le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => square_avg _) (Nat.cast_nonneg _)) q

include h in
theorem read_upper (e : Bool) (u : ZMod N → ℝ) :
    (↑(b*n):ℝ) * ∑ j, ((s.axis hb).read e N m u j)^2 ≤ 3 * ∑ i, u i^2 := by
  cases e
  · exact (s.node_upper hb h u).trans (by
      have : 0 ≤ ∑ i, u i^2 := by positivity
      linarith)
  exact (s.repeats hb h).edge_upper u

end Pattern
end KSVacuum.Uneven
