import KSVacuum.CoverKernelFineCount
import KSVacuum.CoverKernelRunLength

/-!
# A manuscript cutoff at fixed physical length
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

/-- A retained spacing and the exact cutoff certificate in the manuscript plan. -/
structure FixedStop (m N : ℕ) (x y : ℝ) where
  q : ℕ
  j : ℕ
  b : ℝ
  large : 100 ≤ m
  room : 32*m ≤ N
  depth : j < Plan.levels m N
  count : q = 32*m^(Plan.levels m N-j)
  cut : (Plan.manuscript m (by omega) N).2.Cut (x/N) y b q
  above : y < b*m
  last : spacing m (firstPitch m N) (x/N) (j+1) = b

namespace FixedStop

theorem exists_stop (large : 100 ≤ m) (room : 32*m ≤ N)
    (hx : 0 < x) (hy : 0 < y) (small : 64*y < x)
    (size : (m:ℝ)^2 * x ≤ N*y) : Nonempty (FixedStop m N x y) := by
  have hm : 1 < m := by omega
  have hn : 0 < N := by omega
  obtain ⟨q,b,a,hb⟩ := Plan.manuscript_cut hm hx hy small size
  have qm := (Plan.nominal_le (show 0 < x/N by positivity)
    (div_mul_cancel₀ x (by positivity : (N:ℝ) ≠ 0)).le a.mem).2
  rw [a.value] at qm
  have hq := (Plan.manuscript m hm N).2.positive_input a.mem
  have w := (le_div_iff₀' (show (0:ℝ) < q by positivity)).mp qm
  have hm₀ : (1:ℝ) < m := by exact_mod_cast hm
  have y' : (m:ℝ)*x < N*(b*m) :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith)
      hx.le).trans size) (mul_lt_mul_of_pos_left hb (by positivity))
  have qn : q < N := by
    have f : (q:ℝ)*b < N*b :=
      w.trans_lt (lt_of_mul_lt_mul_left (show (m:ℝ)*x < m*(N*b) by linarith only [y'])
        (by positivity))
    exact_mod_cast lt_of_mul_lt_mul_right f a.pos.le
  obtain ⟨j,hj,_,f,r⟩ := of_terminal large room (by decide : 0 < 2) (dvd_refl _) qn a.toTerminal
  have d := Slices.schedule hm room a.mem qn f
  have h : q = 32*m^(Plan.levels m N-j) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < m) j)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hj.le,d.count]
  exact ⟨⟨q,j,b,large,room,hj,h,a,hb,r⟩⟩

variable (a : FixedStop m N x y)

theorem plan (p : 0 < l) (e : 2 ∣ l) : RunPlan N a.q l m (firstPitch m N) a.j := by
  rw [a.count]
  exact manuscript_prefix a.large a.room p e a.depth.le

theorem spatial : 32 ∣ a.q := by rw [a.count];exact dvd_mul_right _ _

theorem q_pos : 0 < a.q := (a.plan (by decide : 0 < 2) (dvd_refl _)).q_pos

include a in
theorem m_pos : 0 < m := by have := a.large;omega

include a in
theorem N_pos : 0 < N := by have := a.large;have := a.room;omega

theorem width (hx : 0 < x) : x ≤ 2*(a.q*a.b) ∧ a.q*a.b ≤ x := by
  have h := (a.plan (by decide : 0 < 2) (dvd_refl _)).final_width hx
  rw [a.last] at h
  have n : (0:ℝ) < N := Nat.cast_pos.mpr a.N_pos
  have f := (Plan.nominal_le (show 0 < x/N by positivity)
    (div_mul_cancel₀ x n.ne').le a.cut.mem).2
  rw [a.cut.value] at f
  exact ⟨h,(le_div_iff₀' (Nat.cast_pos.mpr a.q_pos)).mp f⟩

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
