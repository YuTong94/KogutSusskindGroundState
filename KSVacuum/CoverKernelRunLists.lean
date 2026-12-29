import KSVacuum.CoverKernelRunMirror

/-!
# Time-independent arrays and the scalar per terminal layer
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
variable {l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N q l' m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A z : ℝ}

variable {k : ℕ} (h : k ≤ j+1) (v : ∀ i < k, (a.run hc sf r₀ small).Valid G α A i)
  (p : 0 < α) (sz : (a.run hc sf r₀ small).Fits α A k) (sz' : (b.run hc sf r₀ small).Fits α A k)
include h v p sz sz'


/-- Validity is only required on one of the two runs. The other run
uses the identical arrays at every level of the selected prefix. -/
theorem same_lists (e : i ≤ k) :
    (a.run hc sf r₀ small).lists α A G i = (b.run hc sf r₀ small).lists α A G i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have t : i < j+1 := e.trans h
    have d := v i e
    rw [GridRun.lists_next _ t,GridRun.lists_next _ t,← ih (Nat.le_of_succ_le e)]
    exact (a.same_output b hc sf r₀ small t d.1 d.2 p (sz i t e) (sz' i t e)
      (z := 1) one_pos le_rfl).1

theorem same_scalars {s : ℕ → ℝ} (e : i < k) (u : 0 < s i) (w : s i ≤ 1) :
    (a.run hc sf r₀ small).scalars α A G s i / l =
      (b.run hc sf r₀ small).scalars α A G s i / l' := by
  have t : i < j+1 := lt_of_lt_of_le e h
  have d := v i e
  rw [GridRun.scalars,GridRun.scalars,dite_eq_left t,dite_eq_left t,
    ← a.same_lists b hc sf r₀ small h v p sz sz' e.le]
  have r := (a.same_output b hc sf r₀ small t d.1 d.2 p (sz i t e) (sz' i t e) u w).2
  have z : (↑(m^(j-i)):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos a.m_pos _).ne'
  apply (div_left_inj₀ z).mp
  rw [div_div,div_div,← Nat.cast_mul,← Nat.cast_mul]
  exact r

theorem same_total {s : ℕ → ℝ} (range_s : ∀ i < k, 0 < s i ∧ s i ≤ 1) :
    (∑ i ∈ range k, (a.run hc sf r₀ small).scalars α A G s i) / l =
      (∑ i ∈ range k, (b.run hc sf r₀ small).scalars α A G s i) / l' := by
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i e
  have d := range_s i (mem_range.mp e)
  exact a.same_scalars b hc sf r₀ small h v p sz sz' (mem_range.mp e) d.1 d.2

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
