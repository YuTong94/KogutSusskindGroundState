import KSVacuum.RegularUpperTileContain
import KSVacuum.RegularUpperTileException

/-!
# An earlier failed tile can replace the eight marks of the block containing it
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

namespace Contain

variable [NeZero N] [NeZero M] [NeZero T] [NeZero m] [NeZero n] [NeZero l]
  {X : Cut N (2*(2*m)) (fun _ => a)} {Y : Cut M (2*(2*n)) (fun _ => b)}
  {S : Cut T (2*(2*l)) (fun _ => c)}
  {x : ZMod N} {y : ZMod M} {z : ZMod T}
  (p : Contain X A x) (q : Contain Y B y) (u : Contain S C z)
  {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (sm : 36*(d*σ) ≤ 1)
  {D : Set (Tile a b c)} (hD : MeasurableSet D)
  {K : Set (Tile A B C)} (hK : MeasurableSet K)
include hd hσ sm hD hK

theorem estimate {F : Set (Edge N M T → GroupQ)} (test : F ⊆ read x y z ⁻¹' K) :
    let ν := sampleLaw N M T d σ
    ν.real (repeatedEvent X Y S D ∩ F) ≤
      (ν.real (repeatedEvent X Y S D)) ^ (1 - 1/(Fintype.card (Board m n l):ℝ)) *
        (ν.real (Family.event p.pieces q.pieces u.pieces K)) ^
          (1/(Fintype.card (Board m n l):ℝ)) := by
  dsimp only [pieces]
  rw [← repeated_piece]
  apply exceptional_bound p.grouping q.grouping u.grouping D hd hσ sm hD
    (p.index,q.index,u.index) (hK.preimage (piece_measurable _ _ _))
  intro U w
  refine in_piece _ _ _ ?_
  dsimp only
  rw [p.start,q.start,u.start]
  exact test w

end Contain

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
