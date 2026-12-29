import KSVacuum.CoverKernelFineRegular
import KSVacuum.CoverKernelThermalRealizes

/-!
# The microscopic pushforward with its complete terminal certificate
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
local notation "P₀" => Sigma.snd (Plan.manuscript m hm N)
variable (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x)
  {φ : ((a.plan.run hc sf r₀ small).level 0).Links → ℝ≥0∞}
  (q : MeasurePreserving a.source (Microscopic.measure d g hx hδ l)
    (((a.plan.run hc sf r₀ small).level 0).haar.withDensity φ))
open TreeChart TreeChart.Series TreeChart.RegularAction
variable {G : Entries} {α A ρ R H J : ℝ}
  (s : (a.plan.run hc sf r₀ small).WithMoments G α A ρ (spacing m n (x/N)))
  (mφ : Measurable φ) (h : 0 ≤ H)
  (init : ∀ y ∈ ((a.plan.run hc sf r₀ small).level 0).good ρ (x/N),
    φ y ≠ ⊤ ∧ 0 < (φ y).toReal ∧
      |log (φ y).toReal - (R - ((a.plan.run hc sf r₀ small).level 0).energy G (x/N) y)| ≤
        H * ((a.plan.run hc sf r₀ small).level 0).sites * (x/N)^4)
variable {κ : ℝ} {θ : Oscillator.Threshold} (p : Weak.Constants m θ c)

include q s mφ h init

/-- The terminal scalar retains its exact value, including the microscopic
normalization. The same measurements also control all insertion times. -/
theorem regular_resolved (hl : 2 ≤ l) (hρ : 0 < ρ) (u : ρ ≤ 1) (k : p.a ≤ κ/2)
    (cap : faceLossPrice (κ/2) * ((t₀).level (j+1)).sites ≤ p.A * Weak.R x^6)
    (bound : (t₀).FaceBound s₀ ρ κ (((t₀).level 0).law φ))
    (v : x^2 ≤ √g.b) (j₀ : perBond m a.plan.m_pos α A B β ρ H ≤ J) :
    (∃ r : Microscopic.Regular d p g hx hδ l J,
      r.C = R + ∑ i ∈ range (j+1), (t₀).scalars α A G s₀ i ∧
      a.Realizes hc sf r₀ small α A ρ H ((t₀).lists α A G (j+1)) r.C r.terminal) ∧
      ∀ i : Fin l, Microscopic.Tail d g hx hδ p i := by
  refine ⟨?_,a.tails hc sf r₀ small d hx hδ q p hl u
    (show p.a ≤ κ by linarith only [k,p.exponent]) bound⟩
  have z : x^2 ≤ √(s₀ (j+1)) := by rwa [a.last_spacing]
  obtain ⟨D,e⟩ := a.resolved_action hc sf r₀ small s mφ h init z j₀
  have f := Set.inter_eq_self_of_subset_left (a.passes hc sf r₀ small d u)
  refine ⟨{
    V := a.temporalLinks hc sf r₀ small
    measurable := a.temporal_measurable hc sf r₀ small
    other := a.event hc sf r₀ small ρ
    tests := a.event_measurable hc sf r₀ small ρ
    loss := ?_
    C := R + ∑ i ∈ range (j+1), (t₀).scalars α A G s₀ i
    terminal := D
    formula := ?_
  },rfl,⟨s.power,(s.iterates.valid _ le_rfl).2,(t₀).trace_data s.nonempty le_rfl,
    (s.iterates.valid _ le_rfl).1,⟨_,e⟩⟩⟩
  · rw [f]
    exact a.event_loss hc sf r₀ small d hx hδ q p hl hρ k (s.ready _ le_rfl).1 cap bound
  rw [f,a.endpoint hc sf r₀ small d]
  exact (a.push hc sf r₀ small d hx hδ q s mφ).trans e.law

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
