import KSVacuum.RegularUpperTailPeak
import KSVacuum.RegularUpperTailShifted

/-!
# Second induction with independent periods and origins at each maximizing level
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable {J : ℕ}
  (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ) (w : t.ShortFailure ν z ρ δ r)
  (h : t.Peak ν z ρ E r J D₀ D)
include s p hρ w h

theorem peak_bound (g : 200 ≤ r) (k : 0 < δ) (v : 0 ≤ V₀)
    (vol : (t.level n).sites * z n ^ 3 ≤ V₀)
    (e : UnequalCut δ V₀ E (z n))
    (ih : ∀ j < n, D₀ j ≤ Scales.tail (δ/2) (z j)) :
    D₀ n ≤ Scales.tail (δ/2) (z n) := by
  by_contra! a
  have q : 0 < D₀ n := (exp_pos _).trans a
  have d := pow_pos q J
  have u := t.peak_recursion s p hρ w h
  have f := first_quarter (show 0 < J by have := h.large; omega)
    (t.positive s p le_rfl) le_rfl k e.1 a.le
  split at u
  · linarith only [f,d,u]
  rename_i late
  have a' := t.shifted_quarter s p k v e (lt_of_not_ge late) g vol h.large a.le ih
  linarith only [u,a',f,d]

end GridRun

/-- There can be a different rectangular torus and true law at each level.
Only the spacing list, volume cap and fixed numerical bounds are shared. -/
def PeakAt (c B β ρ δ V₀ E : ℝ) (r : ℕ) (z P : ℕ → ℝ) (i : ℕ) :=
  ∃ (X Y : ℕ) (hx : NeZero X) (hy : NeZero Y),
    letI := hx
    letI := hy
    ∃ (t : GridRun X Y c B β i) (ν : Measure (t.level 0).Links) (J : ℕ)
        (D : Set (t.level 0).Links),
      IsFiniteMeasure ν ∧ t.Spacings z ∧ (t.level i).sites * z i ^ 3 ≤ V₀ ∧
      t.ShortFailure ν z ρ δ r ∧ t.Peak ν z ρ E r J P D

theorem peak_induction (g : 200 ≤ r) (k : 0 < δ) (v : 0 ≤ V₀) (p : 0 < z 0) (hρ : 0 < ρ)
    (small : ∀ j ≤ n, UnequalCut δ V₀ E (z j))
    (peak : ∀ j ≤ n, PeakAt c B β ρ δ V₀ E r z D₀ j) (b : i ≤ n) :
    D₀ i ≤ Scales.tail (δ/2) (z i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨X',Y',hx,hy,t,ν,J,D,a,s,vol,w,h⟩ := peak i b
    exact t.peak_bound s p hρ w h g k v vol (small i b) (fun j d => ih j d (d.le.trans b))

end KSVacuum.Haar.Forest.Rect.Mesh
