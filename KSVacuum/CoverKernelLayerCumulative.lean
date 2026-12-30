import KSVacuum.CoverKernelLayerTransport
import KSVacuum.WeakGaussianActual

/-!
# Eliminating every block with a common kernel for arbitrary clock multiples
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

open CircleLog Weak.Gaussian.Cells
variable (hx : 0 < x) (u : a.plan.Sized (scale c) v.β)
local notation "Z" => div_pos hx (Nat.cast_pos.mpr (NeZero.pos N))
local notation "H" => a.plan.blocks v.time le_rfl v.rate v.small u

theorem level_integral (h : i ≤ j) (hk : 0 < k) (p : L = k*l) :
    b.integralAt v σ Ω (i+1) =
      ((H).layers Z i).factor k (rotation Ω) * b.integralAt v σ Ω i := by
  let s := a.plan.freeStep i h
  have g₀ := a.plan.across v.time le_rfl v.rate v.small h
  have size := u i h
  have w := s.actual_winding (FreeStep.plan_even a.plan h) hk g₀ size Ω
  have t : s.parentClock k = L*m^i := by rw [p]; exact a.plan.step_clock h k
  rw [(H).layers_eq Z h,← a.child_integral b v σ Ω h hk p,
    ← a.parent_integral b v σ Ω h hk p]
  exact s.amount_step (FreeStep.plan_even a.plan h) hk g₀ size ((H).bound i h)
    (a.plan.spacing_pos Z (j-i)) Ω w (b.suffix i) t σ (c*g.b/x) x

theorem cumulative (hk : 0 < k) (p : L = k*l) (h : i ≤ j+1) :
    b.integralAt v σ Ω i =
      stack (range i) ((H).layers Z) k (fun _ => rotation Ω) * b.integralAt v σ Ω 0 := by
  induction i with
  | zero => simp [stack]
  | succ i ih =>
    rw [a.level_integral b v σ Ω hx u (Nat.le_of_succ_le_succ h) hk p,
      ih (by omega),stack,stack,prod_range_succ,mul_comm _ (((H).layers Z i).factor k _),
      mul_assoc]

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
