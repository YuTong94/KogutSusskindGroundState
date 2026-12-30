import KSVacuum.CoverKernelLayerCount
import KSVacuum.CoverKernelRunRounded
import KSVacuum.GaussianStack

/-!
# Bounds uniform over the Gaussian layers of a weak-coupling run
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Weak Oscillator

variable {N q l m n j i : ℕ} {hm : 1 < m} {x b c : ℝ}
  (a : RunPlan N q l m n j)

/-- A choice valid before the spatial and temporal lattice counts. -/
def cellBudget (m : ℕ) : ℝ :=
  12 * (m:ℝ)^2 * (((m:ℝ)^2+1)*m)^2

theorem cellBudget_nonneg (m : ℕ) : 0 ≤ cellBudget m := by
  unfold cellBudget
  positivity

theorem enough_cells (g : GridAt m hm N x b q) (θ : Threshold) (hx : 0 < x)
    (hc : 0 < c) (hs : 2*c ≤ 1) (eq : l = θ.periods (c*b/x)) (ev : 2 ∣ l) :
    R x ^ 2 ≤ ((l/2 : ℕ) : ℝ) := by
  have hb := g.cut.pos
  have h : 1 ≤ (l:ℝ)*(c*b/x) := eq.symm ▸ θ.pos.trans (θ.time_bounds (by positivity : 0 < c*b/x)).1
  have hh : 2 * ((l/2 : ℕ) : ℝ) = l := by exact_mod_cast Nat.mul_div_cancel' ev
  have p : 0 < R x^2 := by
    by_contra! w
    have e : R x^2 = 0 := le_antisymm w (sq_nonneg _)
    have := g.lower
    rw [e,mul_zero] at this
    exact (not_lt_of_ge hx.le) this
  have t : 2*c*b*R x^2 ≤ x :=
    (show 2*c*b*R x^2 ≤ b*R x^2 by
      simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hb.le) p.le).trans
        ((le_div_iff₀ p).mp g.cut.le)
  have u : x ≤ l * (c*b) := by
    rw [← mul_div_assoc,le_div_iff₀ hx,one_mul] at h
    exact h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*c*b)
  calc
    _ = 2*c*b*R x^2 := by ring
    _ ≤ (l:ℝ) * (c*b) := t.trans u
    _ = _ := by rw [← hh]; ring

theorem depth_le (h : i ≤ j) (r : R x^2 ≤ ((l/2:ℕ):ℝ)) :
    R x^2 + i ≤ ((a.freeStep i h).cells : ℝ) := by
  have t : i+1 ≤ m^i := by
    have hm : 2 ≤ m := (show 2 ≤ 100 by decide).trans a.large
    exact (Nat.lt_two_pow_self (n := i)).trans_le (Nat.pow_le_pow_left hm i)
  have k : l/2 + i ≤ (a.freeStep i h).cells := by
    change l/2 + i ≤ l/2*m^i
    have := Nat.mul_le_mul_left (l/2) t
    rw [Nat.mul_add,Nat.mul_one] at this
    have := Nat.le_mul_of_pos_left i a.half_pos
    omega
  exact (add_le_add_left r _).trans (by exact_mod_cast k)

theorem cell_width (g : GridAt m hm N x b q) (h : i ≤ j)
    (r : R x^2 ≤ ((l/2:ℕ):ℝ)) :
    ((a.freeStep i h).child:ℝ) ≤ ((m:ℝ)^2+1)*m*(a.freeStep i h).cells := by
  let s := a.freeStep i h
  have u : (s.child:ℝ) ≤ (s.pitch+1:ℝ)*s.parent := by exact_mod_cast s.upper.le
  have v : (s.pitch:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast a.pitch_le h
  have w : (s.parent:ℝ) ≤ (m:ℝ)*s.cells := by
    change ((q*m^i:ℕ):ℝ) ≤ (m:ℝ)*((l/2*m^i:ℕ):ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (g.count.le.trans
      (mul_le_mul_of_nonneg_left r (by positivity))) (by positivity)
  rw [mul_assoc]
  exact u.trans (mul_le_mul (by gcongr) w (by positivity) (by positivity))

theorem cell_volume (g : GridAt m hm N x b q) (h : i ≤ j)
    (hx : 0 < x) (h₁ : x ≤ 1) (r : R x^2 ≤ ((l/2:ℕ):ℝ)) :
    ((a.freeStep i h).cells:ℝ) * (a.freeStep i h).size * 3 * x^2 ≤
      cellBudget m * ((a.freeStep i h).cells:ℝ)^3 := by
  let s := a.freeStep i h
  have f : (s.size:ℝ) ≤ 4 * (s.pitch:ℝ) * (s.child:ℝ)^2 := by
    rw [mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.sub_le (s.pitch * s.child^2) (s.parent^2))
  have w : (s.child:ℝ) ≤ ((m:ℝ)^2+1)*m*s.cells := a.cell_width g h r
  have v : (s.pitch:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast a.pitch_le h
  calc
    _ ≤ (s.cells:ℝ) * (4 * (m:ℝ)^2 * (((m:ℝ)^2+1)*m*s.cells)^2) * 3 * 1^2 := by
      have bound : (s.size:ℝ) ≤ 4 * (m:ℝ)^2 * (((m:ℝ)^2+1)*m*s.cells)^2 := f.trans (by gcongr)
      change (s.cells:ℝ) * s.size * 3 * x^2 ≤ _
      gcongr
    _ = _ := by change _ = cellBudget m * (s.cells:ℝ)^3; unfold cellBudget; ring

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
