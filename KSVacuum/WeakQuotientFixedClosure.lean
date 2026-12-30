import KSVacuum.WeakQuotientMicroScalar
import KSVacuum.CoverKernelLayerActual

/-!
# The explicit scalar and all clock multiples at a fixed temporal closure
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Weak Weak.Gaussian Hodge
variable {N l m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  (a : ScheduledRun g l n j) [NeZero N] (v : Mesh.MicroSlice.Parameters m c)

open Uneven.Slab Uneven.Slab.Elliptic
open CircleLog Weak.Gaussian.Cells Weak.Gaussian.Spatial

/-- The power of a single microscopic normalization is exact. This is
independent of the closure, insertion strength and clock multiple. -/
theorem initial_scalar (hx : 0 < x) (hc : 0 < c) :
    logInitial N l m n j hm x c =
      microscopicSlope (NeZero.pos N) (Plan.manuscript m hm N).2 x c l (n*m^j) :=
  microLog_closed _ _ hx hc _ _

/-- The fixed-closure identity of Theorem 1, with the explicit M_*
and the same determinant stack for each temporal multiple. -/
theorem fixed_closure {L k : ℕ} (b : ScheduledRun g L n j)
    (hx : 0 < x) (u : a.plan.Sized (scale c) v.β)
    {ρ : ℝ} (q : MicroEuler.Short ρ) (d : c < ρ)
    (hk : 0 < k) (p : L = k*l) (α : ℝ) (Ω : GroupQ) :
    Weak.amplitude (NeZero.pos N) hm L (c*g.b/x) α Ω =
      exp (k * microscopicSlope (NeZero.pos N) (Plan.manuscript m hm N).2 x c l (n*m^j)) *
      stack (range (j+1)) ((a.plan.blocks v.time le_rfl v.rate v.small u).layers
        (div_pos hx (Nat.cast_pos.mpr (NeZero.pos N)))) k (fun _ => rotation Ω) *
      Weak.Gaussian.mass (b.free v α Ω) := by
  rw [b.initial_amplitude v hx q d α p Ω,logInitial,
    microLog_closed _ _ hx v.time,a.integral_law b v α Ω hx u hk p,mul_assoc]

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
