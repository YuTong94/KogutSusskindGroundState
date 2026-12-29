import KSVacuum.RegularUpperChessRound
import KSVacuum.RegularUpperPressureBand

/-!
# The admissible band of periods is preserved by earlier reflected shortenings
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace MicroSlice.Tile

/-- The lower physical length moves by one current lattice spacing.
One lost strip costs at most 16 spacings and at most four strips are lost. -/
def Band (L U z d : ℝ) (N : ℕ) : Prop := L+z ≤ N*d ∧ N*d ≤ U

namespace Band
variable {L U z z' d : ℝ} {N M T w : ℕ}

theorem shrink (h : Band L U z' d N) (e : z ≤ z') : Band L U z d N :=
  ⟨(add_le_add le_rfl e).trans h.1,h.2⟩

theorem shorten (h : Band L U z' d N) (p : 0 < z) (q : 0 < d) (hL : 0 ≤ L)
    (h₁ : 65*z ≤ z') (h₂ : (w+1:ℝ)*d ≤ 16*z) :
    4*(w+1) ≤ N ∧ Band L U z d (Quarter.span N w) := by
  have b : ((4*(w+1):ℕ):ℝ)*d ≤ 64*z := by
    push_cast
    linarith only [h₂]
  have e : ((4*(w+1):ℕ):ℝ) ≤ N := by
    apply le_of_mul_le_mul_right _ q
    linarith only [b,h₁,h.1,p,hL]
  refine ⟨by exact_mod_cast e,?_,?_⟩
  · have k : (N:ℝ) < (Quarter.span N w:ℝ) + ((4*(w+1):ℕ):ℝ) := by
      exact_mod_cast Quarter.loss N w
    linarith only [mul_lt_mul_of_pos_right k q,h.1,h₁,b]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Quarter.span_le N w)) q.le).trans h.2

/-- A single enclosing rectangle for the pressure comparison in all
intermediate products. The temporal unit can be chosen independently. -/
def periods (L U d t : ℝ) : PeriodBand :=
  ⟨⌈L/d⌉₊,⌊U/d⌋₊,⌈L/t⌉₊,⌊U/t⌋₊⟩

theorem counts (h : Band L U z d N) (p : 0 < d) (q : 0 ≤ z) :
    ⌈L/d⌉₊ ≤ N ∧ N ≤ ⌊U/d⌋₊ :=
  ⟨Nat.ceil_le.mpr ((div_le_iff₀ p).mpr ((le_add_of_nonneg_right q).trans h.1)),
    Nat.le_floor ((le_div_iff₀ p).mpr h.2)⟩

theorem fits {t : ℝ} (s : 0 ≤ z) (p : 0 < d) (q : 0 < t) (x : Band L U z d N)
    (y : Band L U z d M) (b : Band L U z t T) : (periods L U d t).Fits N M T :=
  ⟨⟨(x.counts p s).1,(y.counts p s).1,(b.counts q s).1⟩,
   ⟨(x.counts p s).2,(y.counts p s).2,(b.counts q s).2⟩⟩

end Band
end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
