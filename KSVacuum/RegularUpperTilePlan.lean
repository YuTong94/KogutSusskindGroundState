import KSVacuum.RegularUpperTilePressure
import KSVacuum.RegularUpperTileLayout

/-!
# The rounded pressure grids support all grouped tilings and shifted cuts
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MicroSlice.Tile.Local
namespace RunPlan
variable {N q l m j : ℕ} [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable (a : RunPlan N q l m m j) (x : N = q*m^j*m)
include x

theorem straight_steps : Straight (a.run hc sf r₀ small) m 0 (j+1) := by
  intro i h _ _
  cases i with
  | zero => exact ⟨rfl,a.initial.uniform x,a.initial.uniform x,a.initial_time⟩
  | succ i =>
    have u := Nat.lt_of_succ_lt_succ h
    exact ⟨rfl,a.later_space u,a.later_space u,a.later_time u⟩

theorem layout_at (q4 : 32 ∣ q) (l4 : 32 ∣ l) (i : ℕ) (h : i ≤ j+1) :
    Nonempty (Layout (a.run hc sf r₀ small) m i) := by
  let t := a.run hc sf r₀ small
  have g : (32 ∣ (t.level i).N ∧ 32 ∣ (t.level i).M ∧ 32 ∣ (t.level i).T) ∧
      ((t.level 0).N = (t.level i).N*m^i ∧ (t.level 0).M = (t.level i).M*m^i ∧
        (t.level 0).T = (t.level i).T*m^i) := by
    cases i with
    | zero =>
      have n4 : 32 ∣ N := x.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left q4 _) _
      exact ⟨⟨n4,n4,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left l4 _) _⟩,by simp⟩
    | succ i =>
      have e (p : ℕ) : p*m^(j-i)*m^(i+1) = p*m^j*m := by
        rw [pow_succ,← mul_assoc,mul_assoc p,← pow_add,Nat.sub_add_cancel (by omega : i ≤ j)]
      have u := dvd_mul_of_dvd_left q4 (m^(j-i))
      have w := x.trans (e q).symm
      exact ⟨⟨u,u,dvd_mul_of_dvd_left l4 _⟩,w,w,
        show l*m*m^j = l*m^(j-i)*m^(i+1) by rw [e];ring⟩
  obtain ⟨A⟩ := Line.exists_of_count a.m_pos g.1.1 g.2.1
  obtain ⟨B⟩ := Line.exists_of_count a.m_pos g.1.2.1 g.2.2.1
  obtain ⟨C⟩ := Line.exists_of_count a.m_pos g.1.2.2 g.2.2.2
  exact ⟨⟨A,B,C⟩⟩

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
