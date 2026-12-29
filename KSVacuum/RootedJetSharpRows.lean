import KSVacuum.RootedJetDual

/-!
# Both absolute row tests with a single constant for the entire span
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

theorem amplitude_mono {a b p : ℝ} (h : a ≤ b) (q : 2 ≤ p) :
    Local.amplitude a p ≤ Local.amplitude b p := by
  have e := Real.log_nonneg (by linarith : 1 ≤ p)
  unfold Local.amplitude
  gcongr

include g p q fit c

theorem CurlBound.rows {C : ℝ} (z : rowBase E μ ≤ C) :
    SlotRows C μ k x v (boxMatrix L R v x) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast g.large
  constructor
  · intro i s
    have t := g.probe le_rfl (p.trans q) v x i s fit c
    simp only [zero_mul,zero_div,exp_zero,one_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right (amplitude_mono
      ((rowBase_increase g.nonneg p).trans z) h) (sq_nonneg _))
  intro i s
  apply (g.probe p q v x i s fit c).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (amplitude_mono z h) (sq_nonneg _)) (exp_pos _).le

end KSVacuum.Haar.Forest.Rect.Linearized
