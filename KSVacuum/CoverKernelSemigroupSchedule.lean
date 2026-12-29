import KSVacuum.CoverKernelSemigroupRing
import KSVacuum.CoverKernelFineRecord
import KSVacuum.RegularUpperLimit

/-!
# The measured density for a scheduled run has the spatial limit as its representative
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices
open TimeRing Physical Mesh Physical.PW.Micro Mesh.MicroSlice

open Mesh.RunPlan Uneven.Slab.Elliptic Uneven.Slab
variable {N l m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))
variable (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x)
  (hl : 2 ≤ l) (walk : 36*(x/N*c) ≤ 1)

include hl walk in
theorem spatial_law :
    MeasurePreserving a.source (Microscopic.measure d g hx hδ l)
      (((a.plan.run hc sf r₀ small).level 0).haar.withDensity
        (MicroSlice.density (kernelLimit (x/N) c spatialPotential))) := by
  let : NeZero l := ⟨a.plan.l_pos.ne'⟩
  let : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.plan.l_pos a.plan.n_pos) (pow_pos a.plan.m_pos j)).ne'⟩
  apply walk_law d g hx hδ hc walk (subdivision g a.factor l)
  exact hl.trans ((Nat.le_mul_of_pos_right _ a.plan.n_pos).trans
    (Nat.le_mul_of_pos_right _ (pow_pos a.plan.m_pos j)))

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
