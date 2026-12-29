import KSVacuum.CoverKernelRunSites
import KSVacuum.CoverKernelRunBoxLists

/-!
# Cumulative scalar per site on an all-uniform grid
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

namespace RunPlan
variable {N' q' l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N' q' l' m n j)
variable [NeZero N] [NeZero N'] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable (w : a.word = b.word) {G : Entries} {α A z : ℝ}
include w
variable {ρ ρ' : ℝ} {s : ℕ → ℝ}
  (u : (a.run hc sf r₀ small).Iterates G α A ρ s)
  (v : (b.run hc sf r₀ small).Iterates G α A ρ' s) (p : 0 < α)
include u v p
variable (start : 0 < s 0) (stop : s (j+1) ≤ 1)
include start stop

theorem same_box_sum {k : ℕ} (e : k ≤ j+1) :
    (∑ i ∈ range k, (a.run hc sf r₀ small).scalars α A G s i) / ((q:ℝ)*q*l) =
      (∑ i ∈ range k, (b.run hc sf r₀ small).scalars α A G s i) / ((q':ℝ)*q'*l') := by
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i h
  have t := (mem_range.mp h).trans_le e
  have r := a.same_box_scalars b hc sf r₀ small w u v p t
    ((a.run hc sf r₀ small).positive u.steps.spacing start t.le)
    (((a.run hc sf r₀ small).growing u.steps.spacing start t.le le_rfl).trans stop)
  have hm : (0:ℝ) < m := by exact_mod_cast a.m_pos
  apply (div_left_inj₀ (show ((m:ℝ)^(j-i))^3 ≠ 0 by positivity)).mp
  rw [div_div,div_div]
  rw [a.retained_sites,b.retained_sites] at r
  exact r

omit w in
theorem uniform_sum (x : N = q*m^j*n) (y : N' = q'*m^j*n) {k : ℕ} (e : k ≤ j+1) :
    (∑ i ∈ range k, (a.run hc sf r₀ small).scalars α A G s i) / ((a.run hc sf r₀ small).level 0).sites =
      (∑ i ∈ range k, (b.run hc sf r₀ small).scalars α A G s i) / ((b.run hc sf r₀ small).level 0).sites := by
  have d := a.same_box_sum b hc sf r₀ small (a.uniform_word b x y) u v p start stop e
  have r := congrArg (fun t : ℝ => t / ((n:ℝ)*m^j)^3) d
  rw [div_div,div_div] at r
  rw [a.uniform_sites hc sf r₀ small x,b.uniform_sites hc sf r₀ small y]
  exact r

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
