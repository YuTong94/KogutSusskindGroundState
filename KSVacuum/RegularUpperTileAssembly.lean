import KSVacuum.RegularUpperTileBlocks
import KSVacuum.RegularUpperTailHypotheses

/-!
# Unconditional reflected-failure data from a straight schedule and its integer counts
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

theorem reflected (hk : 0 < k) (straight : Straight t k 0 d)
    (counts : ∀ i, i ≤ d → Nonempty (Layout t k i))
    {z : ℕ → ℝ} {ρ : ℝ} (pz : 0 < z 0) (pc : 0 < ζ) (hρ : 0 < ρ)
    (sm : 36*(z 0*ζ) ≤ 1) (s : t.Spacings z) (r : ℕ) :
    ∃ J P D, t.ReflectedFailures (law t (z 0)) z ρ r J P D := by
  let W := fun i (b : i ≤ d) => Classical.choice (counts i b)
  let θ := fun i => threshold ρ (z i)
  let ν := law t (z 0)
  have p (i) (b : i ≤ d) : 0 ≤ θ i := (threshold_pos hρ (t.positive s pz b)).le
  have g (i) (b : i ≤ d) : Straight t k 0 i :=
    fun j e u h => straight j e u (h.trans_le b)
  choose P o h u using fun i (b : i ≤ d) => (W i b).max_exists hk (θ i) ν
  let J := fun i => if b : i ≤ d then (W i b).count else 0
  let Q := fun i => if b : i ≤ d then P i b else 0
  let D := fun i => if b : i ≤ d then (W i b).full hk (θ i) (o i b) else ∅
  refine ⟨J,Q,D,?_⟩
  constructor
  · intro i b
    simp only [J,dite_eq_left b]
    exact (W i b).count_eq
  · intro i b
    simp only [J,dite_eq_left b]
    exact (W i b).count_large
  · intro i b
    simp only [Q,dite_eq_left b]
    exact (h i b).1
  · intro i b
    simp only [J,D,Q,dite_eq_left b]
    exact u i b
  · intro i b U e
    simp only [D,dite_eq_left b] at e
    exact (W i b).many hk (o i b) b (g i b) e
  · intro i b f
    simp only [Q,dite_eq_left b]
    exact (W i b).single hk pz pc sm b (g i b) (p i b) (h i b) f
  intro i b _ j e a f
  simp only [J,Q,D,dite_eq_left b,dite_eq_left e]
  exact (W i b).exception (W j e) hk pz pc sm (o i b) (θ i) (h i b).1
    (u i b) (p j e) e (g j e) (a.trans (Nat.sub_le ..)) (h j e) f

end Layout

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
