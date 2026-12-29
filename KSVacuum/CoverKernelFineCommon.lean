import KSVacuum.CoverKernelFineSingle
import KSVacuum.CoverKernelFineBox
import KSVacuum.CoverKernelRectReady
import KSVacuum.RegularUpperTileSampling

/-!
# One microscopic scalar and tensor for the two sampled time periods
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

structure Common (B β τ D ρ c z H y : ℝ) (G : Entries) (S : ℝ) : Prop where
  bound : 36*(z*c) ≤ 1
  nonneg : 0 ≤ H
  admissible : Series.Admissible G τ D
  initial : ∀ (N T : ℕ) [NeZero N] [NeZero T]
      (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B),
      2*y ≤ N*z → 2*y ≤ T*z →
      let U := RectPlan.baseLevel N N T hc sf r₀ small
      U.Invariant G ∧ U.InitialEstimate ρ z G (S*U.sites) H (U.kernelDensity z)

theorem common {τ D L z y : ℝ} (s : RectPlan.Seed B β τ D ρ c z H L y) :
    ∃ G S, Common B β τ D ρ c z H y G S := by
  obtain ⟨G,S,t,f⟩ := s.start
  refine ⟨G,S,s.bound,s.nonneg,t,?_⟩
  intro N T _ _ p v w q k u
  have b := f N N T p v w q k k u
  exact ⟨b.1,b.2.1⟩

variable {R : ℕ} {τ D L : ℝ}
variable {r : ℕ} (hx : 0 < x) (h : ClockRoom c x)
  (e : l = roundedCount θ c g.b x r) (pr : 0 < r) (ur : r ≤ 2)
  (ready : RectPlan.Ready m R a.plan.m_pos B β τ D α A ρ c H L
    (x/Weak.R x^2) (lowerLength c*x) (upperLength θ c*x))
  (ha : 0 < α) (room : FineRoom m x)
  (start : Common B β τ D ρ c (x/N) H (lowerLength c*x) G S)
include hx h e pr ur ready ha room start

theorem clock_input :
    a.plan.Canonical hc sf r₀ small α A ρ G s₀ ∧
      ((t₀).level 0).InitialEstimate ρ (x/N) G (S*((t₀).level 0).sites) H
        (((t₀).level 0).kernelDensity (x/N)) := by
  let : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.plan.l_pos a.plan.n_pos) (pow_pos a.plan.m_pos j)).ne'⟩
  obtain ⟨x₀,t₀',x₁,t₁⟩ := a.clock_lengths hc hx h e pr ur
  obtain ⟨inv,m⟩ := start.initial N (l*n*m^j) hc sf r₀ small x₀ t₀'
  refine ⟨?_,m⟩
  have z := div_pos hx (Nat.cast_pos.mpr (NeZero.pos N))
  rw [← a.last_spacing] at x₁ t₁
  exact families_of_all ready.budget.runs ha (room.small hx) hc sf r₀ small a.plan
    (x/N) z (a.last_spacing.le.trans g.grid.cut.le) x₁ t₁ G inv start.admissible

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
