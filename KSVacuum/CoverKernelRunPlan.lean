import KSVacuum.RootedJetGridLevel

/-!
# Counts and widths in the rectangular blocking plan
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

/-- The first spatial subdivision can have unequal lengths. All remaining
subdivisions are exact. The two terminal counts need only be positive and
even for the construction of the forest. -/
structure RunPlan (N q l m n j : ℕ) : Prop where
  q_pos : 0 < q
  l_pos : 0 < l
  spatial : 2 ∣ q
  temporal : 2 ∣ l
  large : 100 ≤ m
  lower : m ≤ n
  upper : n ≤ m^2
  pitch : N / (q*m^j) = n

namespace RunPlan
variable (a : RunPlan N q l m n j)

/-- Maximal first count in the manuscript, with final spatial count 32. -/
theorem manuscript (hm : 100 ≤ m) (room : 32*m ≤ N) (p : 0 < l) (e : 2 ∣ l) :
    RunPlan N 32 l m (N/(32*m^Plan.levels m N)) (Plan.levels m N) := by
  have u := Plan.first_pitch m (by omega) room
  exact ⟨by decide,p,by decide,e,hm,u.1,u.2.le,rfl⟩

include a

theorem m_pos : 0 < m := lt_of_lt_of_le (by decide) a.large
theorem n_pos : 0 < n := a.m_pos.trans_le a.lower

theorem spatial_pos (i : ℕ) : 0 < q*m^i := Nat.mul_pos a.q_pos (pow_pos a.m_pos i)
theorem temporal_pos (i : ℕ) : 0 < l*m^i := Nat.mul_pos a.l_pos (pow_pos a.m_pos i)

theorem first_size : q*m^j ≤ N := by
  have h : 1 ≤ N/(q*m^j) := a.pitch.symm ▸ a.n_pos
  simpa only [one_mul] using (Nat.le_div_iff_mul_le (a.spatial_pos j)).mp h

theorem initial : KSVacuum.Grid N (q*m^j) := ⟨a.spatial_pos j,a.first_size⟩

omit a

theorem factor (m : ℕ) (h : i < j) (r : ℕ) : r*m^(j-i) = r*m^(j-(i+1))*m := by
  rw [show j-i = j-(i+1)+1 by omega,pow_succ,← mul_assoc]

theorem spread (i : ℕ) : m^(min i j) * (q*m^(j-i)) = q*m^j := by
  rw [mul_left_comm,← pow_add,show min i j + (j-i) = j by omega]

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
