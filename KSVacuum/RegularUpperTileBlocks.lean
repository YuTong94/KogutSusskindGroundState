import KSVacuum.RegularUpperTileHole
import KSVacuum.RegularUpperTileEarlier
import KSVacuum.RegularUpperTileMarked

/-!
# The exceptional-block estimate for every earlier face on a straight grid
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}

namespace Layout

variable (W : Layout t k i)

abbrev Blocks := Board W.east.count W.north.count W.time.count

theorem count_blocks : W.count = 8 * Fintype.card W.Blocks := by
  simp only [count,Idx,Blocks,Board,Fintype.card_prod,ZMod.card]
  ring

variable (V : Layout t k j) (hk : 0 < k) {z P Q : ℝ} (pz : 0 < z)
  (pc : 0 < ζ) (sm : 36*(z*ζ) ≤ 1)
include pz pc sm

theorem exception (o : Offset) (θ : ℝ) (pp : 0 ≤ P)
    (u : (law t z).real (W.full hk θ o) = P^W.count)
    {ρ : ℝ} {v : ℕ → ℝ} (pθ : 0 ≤ threshold ρ (v j)) (b : j ≤ d)
    (s : Straight t k 0 j) (h : j ≤ i)
    (cap : V.Cap hk (threshold ρ (v j)) (law t z) Q) (f : (t.level j).Face) :
    (law t z).real (W.full hk θ o ∩ t.failed v ρ j b f) ≤ P^(W.count-8)*Q := by
  obtain ⟨a,w,g⟩ := V.cover hk b s pθ f
  obtain ⟨x,i₁,e₁⟩ := W.east.earlier V.east hk h o.1 a.1 w.1
  obtain ⟨y,i₂,e₂⟩ := W.north.earlier V.north hk h o.2.1 a.2.1 w.2.1
  obtain ⟨t₀,i₃,e₃⟩ := W.time.earlier V.time hk h o.2.2 a.2.2 w.2.2
  have g₀ := Contain.estimate x y t₀ pz pc sm ((Program.uniform hk i).bad_measurable θ)
    ((Program.uniform hk j).bad_measurable (threshold ρ (v j))) g
  have g₁ := V.family hk pz pc sm b s _ cap a x.pieces y.pieces t₀.pieces
    i₁ i₂ i₃ e₁ e₂ e₃
  dsimp only at g₀
  unfold full law at u
  rw [u] at g₀
  have g₂ := RepeatedArray.exceptional_power (E := 0) pp cap.1 measureReal_nonneg
    (Fintype.card_pos (α := W.Blocks)) W.count_blocks g₀
    (by simpa only [Real.exp_zero,one_mul] using g₁)
  rw [Real.exp_zero,one_mul] at g₂
  exact g₂

end Layout

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
