import KSVacuum.CoverKernelLayerItem
import KSVacuum.CoverKernelLayerMass
import KSVacuum.WeakQuotientChartPin

/-!
# The one-step mass recursion with the inherited spatial pin
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Weak.Gaussian.Cells CircleLog CircleLog.Probe TreeChart

namespace FreeStep
open QuotientVolume Weak.Gaussian
variable (s : FreeStep) (e : 2 ∣ s.parent) {k : ℕ} (hk : 0 < k)
  {c α M δ D z B β : ℝ} {U V : Sheet c} {N : ℕ} [NeZero N]

def Winding (U : Sheet c) (Ω : GroupQ) : Prop :=
  let : NeZero s.child := ⟨s.child_pos.ne'⟩
  let : NeZero s.parent := ⟨s.pos.ne'⟩
  let : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  let : NeZero (s.parentClock k) := ⟨(s.clock_pos hk).ne'⟩
  s.Image e hk U Ω

set_option maxRecDepth 3072 in
/-- One step of the mass recursion, with the pin at the beginning
of each marked time interval. The twist is fixed throughout. -/
theorem amount_step (a : Across s.child s.parent s.pitch N U V B β)
    (large : s.LargeEnough B β) (b : Fiber α M δ D (complexKernel (s.onSheet e U)))
    (hz : 0 < z) (Ω : GroupQ) (u : s.Winding e hk U Ω)
    {w l K : ℕ} (r : Plan s.parent w) (p : s.parentClock k = l*K)
    (σ δ₀ x : ℝ) :
    U.amount s.child_pos (Nat.mul_pos (s.clock_pos hk) s.pitch_pos)
      (.step s.division r) l (K*s.pitch) z σ δ₀ x Ω =
    (s.item e U b hz).factor k (rotation Ω) *
      V.amount s.pos (s.clock_pos hk) r l K (s.pitch*z) σ δ₀ x Ω := by
  let : NeZero s.child := ⟨s.child_pos.ne'⟩
  let : NeZero s.parent := ⟨s.pos.ne'⟩
  let : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  let : NeZero (s.parentClock k) := ⟨(s.clock_pos hk).ne'⟩
  let : NeZero (s.childClock k) := ⟨(Nat.mul_pos (s.clock_pos hk) s.pitch_pos).ne'⟩
  have transfer := s.chart_pin e hk Ω r (l := l) (K := K) p σ δ₀ x
  obtain ⟨a⟩ := s.reduce_item e hk a large b hz Ω u
    (planePin (T := s.childClock k) s.child_pos (.step s.division r) l (K*s.pitch) σ δ₀ x)
    (planePin (T := s.parentClock k) s.pos r l K σ δ₀ x) transfer
  exact a.integral

end FreeStep

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
