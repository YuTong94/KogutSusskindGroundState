import KSVacuum.RectFillMean

/-!
# Uniform filling bounds for the six averaged words at a cell
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

theorem shift_support (z : Draw k) : (shift z).natAbs < k := by
  unfold shift
  omega

def areaBound (k : ℕ) (δ : ℝ) := 2 * (k:ℝ) * ((k+1) * δ)

namespace Mesh

def direct (U : Edge N M T → GroupQ) :=
  walk U (P.anchor v) p.1 (P.travel v p)

theorem travel_max : (P.travel v p).natAbs ≤ k+1 := by
  unfold travel
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> exact (P.span_bounds _ _).2

theorem word_close (c : Curvature U δ) (z : Sample k) :
    dist (P.word U (shift z.1) (shift z.2) v p) (P.direct v p U) ≤ areaBound k δ := by
  refine (c.filling _ _ _ _ _).trans ?_
  have h : ((shift z.1).natAbs:ℝ) + (shift z.2).natAbs ≤ 2 * k := by
    exact_mod_cast (show (shift z.1).natAbs + (shift z.2).natAbs ≤ 2 * k by
      have := shift_support z.1
      have := shift_support z.2
      omega)
  have e : ((P.travel v p).natAbs:ℝ) ≤ k+1 := by exact_mod_cast P.travel_max v p
  have := c.nonneg
  unfold areaBound
  gcongr

theorem raw_close (c : Curvature U δ) :
    ‖P.raw U v p - reprQ (P.direct v p U)‖ ≤ areaBound k δ := by
  have : NeZero k := ⟨by have := P.east.large; omega⟩
  apply norm_avg_sub_le
  intro z
  simpa only [dist_repr] using P.word_close v p c z

theorem raw_lower (c : Curvature U δ) : 1 - areaBound k δ ≤ ‖P.raw U v p‖ := by
  have e := norm_sub_norm_le (reprQ (P.direct v p U)) (P.raw U v p)
  rw [norm_sub_rev, repr_unit] at e
  linarith [P.raw_close v p c]

theorem block_close (c : Curvature U δ) :
    dist (P.blockOut U v p) (P.direct v p U) ≤ 2 * areaBound k δ :=
  (normalized_close ..).trans (mul_le_mul_of_nonneg_left (P.raw_close v p c) (by norm_num))

end Mesh

end KSVacuum.Haar.Forest.Rect
