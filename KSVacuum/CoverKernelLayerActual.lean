import KSVacuum.CoverKernelLayerCumulative

/-!
# The three Gaussian laws on the actual paired schedules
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

theorem integral_law (hk : 0 < k) (p : L = k*l) :
    Weak.Gaussian.mass (b.fineAction v σ Ω) =
      stack (range (j+1)) ((H).layers Z) k (fun _ => rotation Ω) *
      Weak.Gaussian.mass (b.free v σ Ω) := by
  rw [← b.integralAt_first,← b.integralAt_final]
  exact a.cumulative b v σ Ω hx u hk p le_rfl

/-- At fixed closure, the same list works for any insertion strength
and every positive multiple of the base clock. -/
theorem actual_amplitude {ρ : ℝ} (q : MicroEuler.Short ρ) (d : c < ρ)
    (hk : 0 < k) (p : L = k*l) :
    b.amplitudeLaw v ((H).layers Z) (logInitial N l m n j hm x c) k σ := by
  intro Ω
  refine ⟨fun _ => rotation Ω,?_⟩
  rw [b.initial_amplitude v hx q d σ p Ω,a.integral_law b v σ Ω hx u hk p,mul_assoc]

/-- The joint comparison contains the short and long pure traces and
the long trace with half insertion. -/
def actual_pair (b : ScheduledRun g (2*l) n j) {ρ : ℝ} (q : MicroEuler.Short ρ)
    (d : c < ρ) :
    GaussianPair a b v hx (symbolRate v.β) (symbolPrice m (scale c) v.β)
      (symbolGap m (scale c)) (symbolTop m (scale c) v.β) where
  blocks := H
  micro := logInitial N l m n j hm x c
  first := a.actual_amplitude a v 1 hx u q d one_pos (one_mul l).symm
  second := a.actual_amplitude b v 1 hx u q d (by decide) rfl
  half := a.actual_amplitude b v (1/2) hx u q d (by decide) rfl

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
