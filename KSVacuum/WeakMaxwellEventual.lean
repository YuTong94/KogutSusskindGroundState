import KSVacuum.WeakMaxwellSizes
import KSVacuum.CoverKernelLayerVolume
import KSVacuum.MicroLocalRanges

/-!
# Uniform finite-size readiness of every scheduled free layer at weak coupling
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open Atlas Linearized Hessian TreeChart TreeChart.Series TreeChart.Twisted
open Uneven Uneven.Slab Uneven.Slab.Elliptic Exhaustion.Energy.Flow
variable (s : FreeStep) {k p q X Y : ℕ} {g f : AxisMap p} {u v : AxisMap q} {c B β : ℝ}

open Weak Oscillator

def testDepth (B β : ℝ) (d : ℕ) : ℕ :=
  if h : 0 < d then depthAt (window h) 1 1 (rateOf β) (matrixPrice B β) B else 0

def requiredSize (m : ℕ) (B β : ℝ) : ℕ :=
  max 16 (2 * ((range (m^2+1)).sup (testDepth B β) + 1) + 1)

variable {m N n l i j : ℕ} {hm : 1 < m} {x : ℝ}

theorem largeEnough_of_count (pitch : s.pitch ≤ m^2)
    (p : requiredSize m B β ≤ s.parent)
    (q : requiredSize m B β ≤ s.cells) : s.LargeEnough B β := by
  have h := Finset.le_sup (f := testDepth B β)
    (mem_range.mpr (Nat.lt_succ_of_le pitch))
  rw [testDepth,dite_eq_left s.pitch_pos,Nat.succ_eq_add_one] at h
  unfold requiredSize at p q
  have t : s.cells ≤ s.parentClock 1 := by unfold parentClock; omega
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem eventual_sizes (v : MicroSlice.Parameters m c) (θ : Oscillator.Threshold)
    (hc : 2*c ≤ 1) :
    Weak.small (fun x => ∀ {N l n j : ℕ} {hm : 1 < m} {g : Weak.Split m hm N x}
      (a : Slices.ScheduledRun g l n j), l = θ.periods (c*g.b/x) → ∀ (i : ℕ) (hi : i ≤ j),
        (a.plan.freeStep i hi).LargeEnough (scale c) v.β) := by
  let K := requiredSize m (scale c) v.β
  apply (log_large (2*(K:ℝ))).mono
  intro x hx _ h N l n j hm g a eq i hi
  have w : 2*(K:ℝ) ≤ R x ^ 2 := by
    have := max_le_iff.mp h
    nlinarith
  have p : K ≤ g.L := by
    have e := w.trans g.grid.counts
    exact_mod_cast (show (K:ℝ) ≤ g.L by linarith only [e])
  have q : K ≤ l/2 := by
    have e := w.trans (enough_cells g.grid θ hx v.time hc eq a.plan.temporal)
    exact_mod_cast (show (K:ℝ) ≤ ((l/2:ℕ):ℝ) by linarith only [e,Nat.cast_nonneg (α := ℝ) K])
  exact largeEnough_of_count _ (a.plan.pitch_le hi)
    (p.trans (Nat.le_mul_of_pos_right _ (pow_pos a.plan.m_pos _)))
    (q.trans (Nat.le_mul_of_pos_right _ (pow_pos a.plan.m_pos _)))

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
