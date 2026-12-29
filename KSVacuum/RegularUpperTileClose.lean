import KSVacuum.RegularUpperTileRoot
import KSVacuum.RegularUpperTileTiled
import KSVacuum.RegularUpperTileSingle
import KSVacuum.RegularUpperTileReplace

/-!
# The pointwise induction step at every admissible rectangular schedule
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

open RunPlan (spacing)
variable {ζ z ρ δ L U E : ℝ} {i j r s u : ℕ} (d₀ : Region m n ζ z ρ L U E)

namespace Region
variable {X Y W : ℕ} [NeZero X] [NeZero Y] {R β : ℝ}
  {t : GridRun X Y ζ R β i}
  [NeZero r] [NeZero s] [NeZero u]

include d₀

theorem close {P : Program A B C 7 7 7} (shape : Shape m n i P)
    (g : Schedule t m n) (tile : Tiled t P (2*r) (2*s) (2*u))
    (ax : (t.level 0).N = 2*(2*r)*(A+1)) (ay : (t.level 0).M = 2*(2*s)*(B+1))
    (az : (t.level 0).T = 2*(2*u)*(C+1)) (bx : (t.level i).N = 2*(2*r)*8)
    (by' : (t.level i).M = 2*(2*s)*8) (bz : (t.level i).T = 2*(2*u)*8)
    (x : Band L U (spacing m n z i) z (t.level 0).N)
    (y : Band L U (spacing m n z i) z (t.level 0).M)
    (b : Band L U (spacing m n z i) z (t.level 0).T)
    (w : t.ShortFailure (sampleLaw (t.level 0).N (t.level 0).M (t.level 0).T z ζ)
      (spacing m n z) ρ δ W) (spaces : t.Spacings (spacing m n z))
    (gap : 200 ≤ W) (k₀ : 0 < δ)
    (vol : (t.level i).sites * spacing m n z i ^ 3 ≤ U^3)
    (cut : UnequalCut δ (U^3) (14*(U^3*ζ*E)) (spacing m n z i))
    (ih : ∀ j < i, Reliable m n j ζ z ρ δ L U) :
    (sampleLaw (t.level 0).N (t.level 0).M (t.level 0).T z ζ).real
      (fullEvent ax ay az P (threshold ρ (spacing m n z i))) ≤
        Scales.tail (δ/2) (spacing m n z i) ^ tileCount r s u := by
  have : IsProbabilityMeasure
      (sampleLaw (t.level 0).N (t.level 0).M (t.level 0).T z ζ) :=
    sample_probability d₀.pos d₀.aspect d₀.small
  have n₀ : (tileCount r s u:ℝ) = (t.level i).tiles := by
    rw [mult_card]
    exact count_eq _ bx by' bz
  have n₁ : 8 ≤ tileCount r s u := by
    rw [mult_blocks]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine event_bound spaces d₀.pos d₀.rho_pos w gap k₀ (pow_nonneg d₀.cap _)
    d₀.cost vol cut n₀ n₁ (tile.many ax ay az bx by' bz) ?_
  intro q eq j h f
  obtain ⟨a,b',c,Q,px,py,pt,t₀,e⟩ := g.support d₀.m_pos d₀.n_pos h.le
    (θ := spacing m n z) (threshold_pos d₀.rho_pos (d₀.spacing_pos j)).le f
  exact d₀.block ax ay az x y b shape eq h (ih j h) t₀ e

end Region

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
