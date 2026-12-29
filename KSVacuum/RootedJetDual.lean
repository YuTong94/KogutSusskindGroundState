import KSVacuum.RootedJetProbe
import KSVacuum.RootedJetReadSlot

/-!
# Duality for finite tests of a physical circulation row
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Mesh TreeChart TreeChart.Series Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {k n m l N M T R : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {φ : Vert N M T → Vert n m l}
  {L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ)}
  {β E μ δ : ℝ}
  (g : CurlBound k β E φ L) (p : 0 ≤ μ) (q : μ ≤ β/2/2/2)
  (v x : Energy.Lattice) (i : Series.Slot) (s : Finset Series.Slot)
  (fit : FitsWindow n m l R) (c : φ (project N M T x) = project n m l v)

def boxMatrix (L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ))
    (R : ℕ) (v x : Energy.Lattice) (i a : Series.Slot) :=
  readSlot N M T x i (L (boxDirection n m l R v a))

def testSign (a b : ℝ) := if 0 ≤ b then a else -a

theorem testSign_mul (a b : ℝ) : testSign a b * b = a * |b| := by
  unfold testSign
  split
  · rw [abs_of_nonneg (by assumption)]
  rw [abs_of_neg (lt_of_not_ge (by assumption)),neg_mul,mul_neg]

theorem testSign_abs {a : ℝ} (e : 0 ≤ a) (b : ℝ) : |testSign a b| ≤ a := by
  unfold testSign
  split <;> simp [abs_of_nonneg e]

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem probe_read (f : Series.Slot → ℝ) :
    readSlot N M T x i (L (slotProbe n m l R v s f)) =
      ∑ a ∈ s, f a * boxMatrix L R v x i a := by
  simp only [slotProbe,boxMatrix,_root_.map_sum,map_smul,smul_eq_mul]

include g p q fit c

theorem CurlBound.probe :
    ∑ a ∈ s, exp (μ*slotDistance v a) * |boxMatrix L R v x i a| ≤
      exp (μ*slotDistance x i/k) *
        (Local.amplitude (rowBase E μ) k * (1+(slotDistance x i:ℝ))^2) := by
  let f (a : Series.Slot) :=
    testSign (exp (μ*slotDistance v a)) (boxMatrix L R v x i a)
  have e := probe_growing v fit s p f (fun a _ => testSign_abs (exp_pos _).le _)
  rw [← c] at e
  have h := g.reading p q zero_le_one x i e
  rw [one_mul] at h
  apply le_trans _ h
  change _ ≤ |readSlot N M T x i (L (Mesh.slotProbe n m l R v s f))|
  rw [probe_read]
  simp only [f,testSign_mul]
  exact le_abs_self _

end KSVacuum.Haar.Forest.Rect.Linearized
