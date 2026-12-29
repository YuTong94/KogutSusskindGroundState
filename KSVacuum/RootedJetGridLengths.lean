import KSVacuum.RootedJetGridThreshold

/-!
# Terminal length bounds give a common lower bound at all earlier scales
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {D b : ℝ} {z : ℕ → ℝ} {G : Entries}
  (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0) (e : z n ≤ b)
attribute [local irreducible] physicalRate physicalCharge depthAt flatExponent uniformCap
open Real Hessian.Cover
variable {δ L x : ℝ} (a : 0 < δ) (d : 0 < L)

def GridLevel.Length (U : GridLevel X Y c B β) (z δ : ℝ) :=
  δ ≤ U.N * z ∧ δ ≤ U.M * z ∧ δ ≤ U.T * z

def pitchBound (W : Finset (Σ k : ℕ, Window k)) :=
  1 + ∑ x ∈ W, (x.1:ℝ)

theorem pitchBound_pos : 0 < pitchBound W := by
  unfold pitchBound
  have k := sum_nonneg (s := W) (f := fun x => (x.1:ℝ)) (fun _ _ => Nat.cast_nonneg _)
  positivity

theorem GridMove.pitch_le (u : h.windowData ∈ W) : (h.k:ℝ) ≤ pitchBound W :=
  (single_le_sum (f := fun x : Σ k : ℕ, Window k => (x.1:ℝ))
    (fun _ _ => Nat.cast_nonneg _) u).trans (le_add_of_nonneg_left zero_le_one)

namespace GridRun
variable (r : (t.level n).Length (z n) δ)
include s p r

theorem lower_lengths (e : i ≤ n) : (t.level i).Length (z i) (δ/2) := by
  have g := t.length_le s p (L := fun i => (t.level i).N) (R := fun i => (t.level i).N)
    le_rfl e (axis_period_bounds (t.level n).family.east.toRepeats).1
    (axis_period_bounds (t.level i).family.east.toRepeats).2
  have f := t.length_le s p (L := fun i => (t.level i).M) (R := fun i => (t.level i).M)
    le_rfl e (axis_period_bounds (t.level n).family.north.toRepeats).1
    (axis_period_bounds (t.level i).family.north.toRepeats).2
  obtain ⟨u,v,w⟩ := r
  refine ⟨by linarith only [g,u],by linarith only [f,v],?_⟩
  rw [t.time_length s e,← t.time_length s (i := n) le_rfl]
  have h := t.positive s p (i := n) le_rfl
  have v₀ : (0:ℝ) ≤ (t.level n).T * z n := by positivity
  linarith only [w,v₀]

include u in
theorem parent_lengths (e : i < n) :
    (t.level (i+1)).Length (z i) (δ/(2*pitchBound W)) := by
  obtain ⟨l,m,b⟩ := t.lower_lengths s p r (show i+1 ≤ n from e)
  rw [s i e] at l m b
  have hi := t.positive s p e.le
  have g (q : ℕ) (f : δ/2 ≤ q * ((t.move i e).k * z i)) :
      δ/(2*pitchBound W) ≤ q * z i := by
    rw [← div_div]
    apply (div_le_iff₀ pitchBound_pos).mpr
    refine f.trans ?_
    rw [mul_comm ((t.move i e).k:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((t.move i e).pitch_le (u i e)) (by positivity)
  exact ⟨g _ l,g _ m,g _ b⟩

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
