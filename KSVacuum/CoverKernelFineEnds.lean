import KSVacuum.CoverKernelFineReport
import KSVacuum.CoverKernelFinePlanes

/-!
# Exact terminal and microscopic coordinate equivalences for a selected run
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}

structure ScheduledRun (g : Weak.Split m hm N x) (l n j : ℕ) : Prop where
  plan : RunPlan N g.L l m n j
  shape : Schedule N g.L m n j
  factor : (Plan.manuscript m hm N).2.factor g.L = n*m^j

namespace ScheduledRun

variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)

def source : Microscopic.SampleSpace g l ≃ᵐ (Rect.Edge N N (l*n*m^j) → GroupQ) :=
  letI : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.plan.l_pos a.plan.n_pos) (pow_pos a.plan.m_pos j)).ne'⟩
  flatten N (subdivision g a.factor l)

omit [NeZero N] in
theorem last_count (r : ℕ) : r*m^(j-j) = r := by rw [Nat.sub_self,pow_zero,mul_one]

def target : ((t₀).level (j+1)).Links ≃ᵐ Terminal g.L l :=
  letI : NeZero (g.L*m^(j-j)) := ⟨(a.plan.spatial_pos _).ne'⟩
  letI : NeZero (l*m^(j-j)) := ⟨(a.plan.temporal_pos _).ne'⟩
  report (last_count (m := m) (j := j) g.L) (last_count (m := m) (j := j) l)

theorem target_law :
    MeasurePreserving (a.target hc sf r₀ small) ((t₀).level (j+1)).haar
      (product probability (Bond g.L l)) := by
  let : NeZero (g.L*m^(j-j)) := ⟨(a.plan.spatial_pos _).ne'⟩
  let : NeZero (l*m^(j-j)) := ⟨(a.plan.temporal_pos _).ne'⟩
  exact report_law (last_count (m := m) (j := j) g.L) (last_count (m := m) (j := j) l)

theorem target_spatial (U : ((t₀).level (j+1)).Links) (b : Fin l) :
    Terminal.spatial g.pos (a.target hc sf r₀ small U) b = read U b.val := by
  let : NeZero (g.L*m^(j-j)) := ⟨(a.plan.spatial_pos _).ne'⟩
  let : NeZero (l*m^(j-j)) := ⟨(a.plan.temporal_pos _).ne'⟩
  exact report_spatial (last_count (m := m) (j := j) g.L) (last_count (m := m) (j := j) l)
    g.pos U b

theorem source_spatial (hn : 0 < N) (z : Microscopic.SampleSpace g l) (b : Fin l) :
    read (a.source z) (b.val*(↑(n*m^j):ℤ)) = field hn (z.1 b) := by
  let : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.plan.l_pos a.plan.n_pos) (pow_pos a.plan.m_pos j)).ne'⟩
  exact retained_read g a.factor hn z b

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
