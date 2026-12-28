import KSVacuum.PatternPeriod

/-!
# The two independent draws and the cumulative difference of their weights
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


theorem avg_join (u : Draw (b*n) → ℝ) :
    avg u = avg (fun a : Draw b => avg fun d : Draw n => u (join b n (a,d))) := by
  unfold avg
  rw [← Equiv.sum_comp (join b n) u,Fintype.sum_prod_type]
  simp only [smul_eq_mul,← mul_sum,Draw,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    mul_inv_rev]
  ring

namespace Pattern

variable (s : Pattern n) (hb : 0 < b)

theorem composite_node (u : ℤ → ℝ) (j : ℤ) :
    (s.axis hb).M u j = avg (fun a : Draw b => avg fun d : Draw n =>
      u (s.p (b*j + shift a) + shift d)) := by
  rw [AxisMap.M,avg_join]
  simp only [axis,spot_join]

theorem composite_line (u : ℤ → ℝ) (j : ℤ) :
    (s.axis hb).L u j = avg (fun a : Draw b => avg fun d : Draw n =>
      ((↑(b*n):ℝ)⁻¹ * segment u (s.p (b*j + shift a) + shift d)
        (s.p (b*(j+1) + shift a) + shift d))) := by
  rw [AxisMap.L,avg_join]
  simp only [axis,spot_join]

theorem actual_period (s : Grid N (b*m)) (hn : 100 ≤ s.pitch) :
    ((actual s hn).axis hb).Repeats m N :=
  (actual s hn).repeats hb (fun i => by simpa only [actual,Nat.cast_mul] using s.knot_period i)

end Pattern
end KSVacuum.Uneven
