import KSVacuum.CoverKernelRectMoves
import KSVacuum.CoverKernelRunActual

/-!
# All counts and knots of a physical rectangular run
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {X Y q r l m n j i : ℕ}

namespace RectPlan
variable (a : RectPlan X Y q r l m n j)
variable [NeZero X] [NeZero Y] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

def run : GridRun X Y c B β (j+1) where
  level := a.level hc sf r₀ small
  move
    | 0, _ => a.startMove hc sf r₀ small
    | _i+1, h => a.laterMove hc sf r₀ small (Nat.lt_of_succ_lt_succ h)

theorem initial_counts :
    let U := (a.run hc sf r₀ small).level 0
    U.N = X ∧ U.M = Y ∧ U.T = l*n*m^j ∧ U.d = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem retained_counts (i : ℕ) :
    let U := (a.run hc sf r₀ small).level (i+1)
    U.N = q*m^(j-i) ∧ U.M = r*m^(j-i) ∧ U.T = l*m^(j-i) ∧ U.d = m^(min i j)*n :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem terminal_counts :
    let U := (a.run hc sf r₀ small).level (j+1)
    U.N = q ∧ U.M = r ∧ U.T = l ∧ U.d = m^j*n := by
  simpa only [Nat.sub_self,pow_zero,mul_one,min_self] using a.retained_counts hc sf r₀ small j

theorem pitch (i : ℕ) (b : i < j+1) :
    ((a.run hc sf r₀ small).move i b).k = if i = 0 then n else m := by
  cases i <;> rfl

theorem start_east (b : 0 < j+1) :
    ((a.run hc sf r₀ small).move 0 b).P.east.axis.t = a.east.axis.t := rfl

theorem start_north (b : 0 < j+1) :
    ((a.run hc sf r₀ small).move 0 b).P.north.axis.t = a.north.axis.t := rfl

theorem straight_east (i : ℕ) (b : i < j+1) (u : 0 < i) (t : ℤ) :
    ((a.run hc sf r₀ small).move i b).P.east.axis.t t = t*m := by
  cases i
  · omega
  exact a.later_east (Nat.lt_of_succ_lt_succ b) t

theorem straight_north (i : ℕ) (b : i < j+1) (u : 0 < i) (t : ℤ) :
    ((a.run hc sf r₀ small).move i b).P.north.axis.t t = t*m := by
  cases i
  · omega
  exact a.later_north (Nat.lt_of_succ_lt_succ b) t

theorem straight_time (i : ℕ) (b : i < j+1) (t : ℤ) :
    ((a.run hc sf r₀ small).move i b).P.time.axis.t t =
      t*((a.run hc sf r₀ small).move i b).k := by
  cases i
  · exact a.initial_time t
  exact a.later_time (Nat.lt_of_succ_lt_succ b) t

theorem uses :
    (a.run hc sf r₀ small).Uses (standardWindows m a.m_pos) := by
  intro i e
  cases i with
  | zero => exact mem_standardWindows a.m_pos a.lower a.upper
  | succ i => exact mem_standardWindows a.m_pos le_rfl (a.lower.trans a.upper)

theorem spacings (z : ℝ) :
    (a.run hc sf r₀ small).Spacings (RunPlan.spacing m n z) := by
  intro i e
  cases i with
  | zero => rw [a.pitch,ite_eq_left rfl,RunPlan.spacing,RunPlan.spacing,pow_zero,one_mul]
  | succ i =>
    rw [a.pitch,ite_eq_right (Nat.succ_ne_zero _),RunPlan.spacing,RunPlan.spacing,pow_succ']
    ring

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
