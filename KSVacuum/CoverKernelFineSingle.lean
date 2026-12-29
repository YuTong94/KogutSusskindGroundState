import KSVacuum.CoverKernelSemigroupSchedule
import KSVacuum.CoverKernelFineRegular
import KSVacuum.RegularUpperPressureKernel
import KSVacuum.RegularActionRange
import KSVacuum.CoverKernelRunAligned

/-!
# Measured microscopic history with the scalar from the fixed reference period
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))
open TreeChart TreeChart.Series
variable {G : Entries} {α A ρ S H J : ℝ} {θ : Oscillator.Threshold}

variable (k : a.plan.Canonical hc sf r₀ small α A ρ G (spacing m n (x/N)))
include k

theorem physical_scalar (S : ℝ) :
    S * ((t₀).level 0).sites + ∑ i ∈ range (j+1), (t₀).scalars α A G s₀ i =
      a.plan.square.finalRate hc sf r₀ small α A G s₀ (S*(N:ℝ)*N) * l := by
  rw [GridLevel.site_count]
  have e : S * (((((t₀).level 0).N:ℝ) * ((t₀).level 0).M) * ((t₀).level 0).T) =
      S*(N:ℝ)*N*((t₀).level 0).T := by
    rw [(a.plan.initial_counts hc sf r₀ small).1,
      (a.plan.initial_counts hc sf r₀ small).2.1]
    ring
  rw [e,k.linear]

variable (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x)
  (p : Weak.Constants m θ c) {κ b : ℝ}
  (pos : 0 < α) (hlen : MomentRange α A B β ρ b) (stop : g.b ≤ b)
  (walk : 36*(x/N*c) ≤ 1) (mφ : Measurable (((a.plan.run hc sf r₀ small).level 0).kernelDensity (x/N)))
  (h : 0 ≤ H) (init : ((a.plan.run hc sf r₀ small).level 0).InitialEstimate ρ (x/N) G (S*((a.plan.run hc sf r₀ small).level 0).sites)
    H (((a.plan.run hc sf r₀ small).level 0).kernelDensity (x/N)))
include pos hlen stop walk mφ h init

theorem from_kernel (hl : 2 ≤ l) (hρ : 0 < ρ) (u : ρ ≤ 1) (q : p.a ≤ κ/2)
    (cap : faceLossPrice (κ/2) * ((t₀).level (j+1)).sites ≤ p.A * Weak.R x^6)
    (bound : (t₀).FaceBound s₀ ρ κ
      (((t₀).level 0).law (((t₀).level 0).kernelDensity (x/N))))
    (v : x^2 ≤ √g.b) (j₀ : perBond m a.plan.m_pos α A B β ρ H ≤ J) :
    (∃ r : Microscopic.Regular d p g hx hδ l J,
      r.C = a.plan.square.finalRate hc sf r₀ small α A G s₀ (S*(N:ℝ)*N) * l) ∧
      ∀ i : Fin l, Microscopic.Tail d g hx hδ p i := by
  have law := a.spatial_law hc sf r₀ small d hx hδ hl walk
  have z : 0 < s₀ 0 := div_pos hx (Nat.cast_pos.mpr (NeZero.pos _))
  have f := k.withMoments pos z hlen (a.last_spacing.le.trans stop)
  obtain ⟨⟨r,e⟩,t⟩ := a.regular hc sf r₀ small d hx hδ law f mφ h init p hl hρ u q cap bound v j₀
  exact ⟨⟨r,e.trans (a.physical_scalar hc sf r₀ small k S)⟩,t⟩

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
