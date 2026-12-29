import KSVacuum.RectLiftEstimate
import KSVacuum.LemmaTwo

/-!
# Exact transfer to the radius-two round metric
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Metric StarBlock Atlas.ArrayChart
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (w : Window k) {u y : P.Scalar → ℝ} {δ ε : ℝ}
open Real

def chord (δ : ℝ) := 2 * sin (δ/4)

theorem chord_bounds (p : 0 ≤ δ) (s : δ ≤ 2 * π) :
    δ/π ≤ chord δ ∧ chord δ ≤ δ/2 := by
  have a : 0 ≤ δ/4 := by positivity
  have u := mul_le_sin a (show δ/4 ≤ π/2 by linarith)
  unfold chord
  constructor
  · linarith only [show 2 / π * (δ/4) = δ/π/2 by ring,u]
  linarith only [sin_le a]

theorem round_chord (g h : GroupQ) (p : 0 ≤ δ) (s : δ ≤ 2*π) :
    roundDistance (reprQ (g*h⁻¹)) ≤ δ ↔ dist g h ≤ chord δ := by
  have r : roundDistance (reprQ (g*h⁻¹)) / 4 ∈ Set.Icc (-(π/2)) (π/2) := by
    unfold roundDistance
    constructor
    · linarith [pi_pos,arccos_nonneg (reprQ (g*h⁻¹)).re]
    linarith [arccos_le_pi (reprQ (g*h⁻¹)).re]
  have b : δ / 4 ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith [pi_pos],by linarith⟩
  rw [← end_dist g h,dist_repr,map_one,chord_identity (repr_unit _),chord,
    mul_le_mul_iff_right₀ zero_lt_two,strictMonoOn_sin.le_iff_le r b,div_le_div_iff_of_pos_right
      (show (0:ℝ) < 4 by norm_num)]

def Round (U : Edge N M T → GroupQ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x i j, roundDistance (reprQ
    (U (x,i) * U (x+step i,j) * (U (x,j) * U (x+step j,i))⁻¹)) ≤ δ

omit [NeZero N] [NeZero M] [NeZero T] in
theorem round_iff (p : 0 ≤ δ) (s : δ ≤ 2*π) :
    Round U δ ↔ Curvature U (chord δ) := by
  have g := (div_nonneg p pi_pos.le).trans (chord_bounds p s).1
  exact ⟨fun h => ⟨g,fun x i j => (round_chord _ _ p s).mp (h.2 x i j)⟩,
    fun h => ⟨p,fun x i j => (round_chord _ _ p s).mpr (h.face x i j)⟩⟩

omit [NeZero N] [NeZero M] [NeZero T] in
theorem Round.chordal {U : Edge N M T → GroupQ} (q : Round U δ) : Curvature U δ := by
  refine ⟨q.1,fun x i j => ?_⟩
  have a := (chord_round (repr_unit _)).1.trans (q.2 x i j)
  rw [← map_one reprQ,← dist_repr,end_dist] at a
  exact le_trans (le_mul_of_one_le_left dist_nonneg (by norm_num)) a

end KSVacuum.Haar.Forest.Rect.Mesh
