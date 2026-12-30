import KSVacuum.CoverKernelLayerAmount
import KSVacuum.WeakQuotientEndpoints

/-!
# Exact endpoints and spacing of the retained masses
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

open Weak.Gaussian
variable {N l L k m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  (a : ScheduledRun g l n j) (b : ScheduledRun g L n j) [NeZero N]
  (v : Mesh.MicroSlice.Parameters m c) (σ : ℝ) (Ω : GroupQ)

/-- The retained plane count and spacing, indexed from the terminal grid. -/
def integralAt (i : ℕ) :=
  if i ≤ j then
    (b.plan.sheet v.time le_rfl v.rate v.small i).amount
      (b.plan.spatial_pos i) (b.plan.temporal_pos i) (b.suffix i) L (m^i)
      (spacing m n (x/N) (j+1-i)) σ (c*g.b/x) x Ω
  else Weak.Gaussian.mass (b.fineAction v σ Ω)

theorem integralAt_first :
    b.integralAt v σ Ω (j+1) = Weak.Gaussian.mass (b.fineAction v σ Ω) := by
  rw [integralAt,ite_eq_right (Nat.not_succ_le_self _)]

theorem integralAt_final :
    b.integralAt v σ Ω 0 = Weak.Gaussian.mass (b.free v σ Ω) := by
  rw [integralAt,ite_eq_left (Nat.zero_le _),← b.amount_zero v σ Ω]
  exact Sheet.amount_eq _ _ _ _ _ _ (by simp) (by simp) (pow_zero m) b.last_spacing b.suffix_zero

omit [NeZero N] in
theorem step_spacing (z : ℝ) (h : i ≤ j) :
    ((a.plan.freeStep i h).pitch:ℝ) * spacing m n z (j-i) = spacing m n z (j+1-i) := by
  rcases h.eq_or_lt with b|b
  · subst i
    simp [freeStep,spacing]
  rw [show j+1-i = j-i+1 by omega,show j-i = (j-i-1)+1 by omega]
  simp only [freeStep,ite_eq_right b.ne,spacing,pow_succ']
  ring

omit [NeZero N] in
theorem linear_same {P Q M : ℕ} (u : KSVacuum.Grid P M) (w : KSVacuum.Grid Q M)
    (e : P = Q) (A : Links) : Linear.block u A = Linear.block w A := by
  subst Q
  rfl

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
