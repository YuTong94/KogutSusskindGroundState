import KSVacuum.CoverKernelLayerIntegral

/-!
# Matching the clock, spatial pin and response sheet on adjacent layers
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

variable (h : i ≤ j) (hk : 0 < k)
local notation "s₀" => a.plan.freeStep i h
local notation "G" => a.plan.sheet v.time le_rfl v.rate v.small

theorem parent_integral (p : L = k*l) :
    (G i).amount (s₀).pos ((s₀).clock_pos hk) (b.suffix i) L (m^i)
      ((s₀).pitch * spacing m n (x/N) (j-i)) σ (c*g.b/x) x Ω =
      b.integralAt v σ Ω i := by
  rw [integralAt,ite_eq_left h,a.plan.sheet_common _ _ _ _ b.plan]
  exact Sheet.amount_eq _ _ _ _ _ _ rfl (by rw [a.plan.step_clock,p])
    rfl (a.step_spacing _ h) (fun _ => rfl)

theorem child_integral (p : L = k*l) :
    (G (i+1)).amount (s₀).child_pos (Nat.mul_pos ((s₀).clock_pos hk) (s₀).pitch_pos)
      (.step (s₀).division (b.suffix i)) L (m^i*(s₀).pitch)
      (spacing m n (x/N) (j-i)) σ (c*g.b/x) x Ω = b.integralAt v σ Ω (i+1) := by
  rw [a.plan.sheet_common _ _ _ _ b.plan]
  rcases h.eq_or_lt with u|u
  · subst i
    rw [b.integralAt_first,← b.amount_initial]
    have hc : (a.plan.freeStep j le_rfl).child = N := by simp [freeStep]
    refine Sheet.amount_eq _ _ _ _ _ _ hc ?_ ?_ ?_ ?_
    · change (a.plan.freeStep j le_rfl).childClock k = _
      rw [a.plan.first_clock,p]
      ring
    · simp only [freeStep,↓reduceIte,mul_comm]
    · rw [Nat.sub_self,spacing]
    · intro A
      exact congrArg (Linear.B (b.suffix j)) (linear_same _ b.plan.initial hc A)
  rw [integralAt,ite_eq_left (show i+1 ≤ j from u)]
  have hc : (s₀).child = g.L*m^(i+1) := by simp only [freeStep,ite_eq_right u.ne]
  refine Sheet.amount_eq _ _ _ _ _ _ hc ?_ ?_ ?_ ?_
  · change (s₀).childClock k = _
    rw [a.plan.adjacent_clock u,a.plan.step_clock,p]
  · simp only [freeStep,ite_eq_right u.ne,pow_succ]
  · rw [show j+1-(i+1) = j-i by omega]
  · intro A
    rw [b.suffix_step]
    exact congrArg (Linear.B (b.suffix i)) (linear_same _ (b.parentGrid i) hc A)

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
