import KSVacuum.CoverKernelFineBound

/-!
# Pushforward of the original microscopic samples to the exact terminal measure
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

include s mφ q

theorem push :
    ((Microscopic.measure d g hx hδ l).restrict (a.event hc sf r₀ small ρ)).map
      (a.links hc sf r₀ small) =
      (((t₀).level (j+1)).haar.withDensity
        ((t₀).historyDensity s₀ ρ φ (j+1) le_rfl)).map (a.target hc sf r₀ small) := by
  have e : MeasurePreserving a.source
      ((Microscopic.measure d g hx hδ l).restrict (a.event hc sf r₀ small ρ))
      ((((t₀).level 0).haar.restrict ((t₀).passes s₀ ρ (j+1) le_rfl)).withDensity φ) :=
    ⟨a.source.measurable,a.event_map hc sf r₀ small d hx hδ q ρ⟩
  have f : MeasurePreserving ((t₀).historyField (j+1) le_rfl)
      ((((t₀).level 0).haar.restrict ((t₀).passes s₀ ρ (j+1) le_rfl)).withDensity φ)
      (((t₀).level (j+1)).haar.withDensity ((t₀).historyDensity s₀ ρ φ (j+1) le_rfl)) :=
    ⟨(t₀).historyField_measurable le_rfl,s.iterates.pushforward le_rfl mφ⟩
  let g₀ := a.target hc sf r₀ small
  have t : MeasurePreserving g₀
      (((t₀).level (j+1)).haar.withDensity ((t₀).historyDensity s₀ ρ φ (j+1) le_rfl))
      ((((t₀).level (j+1)).haar.withDensity ((t₀).historyDensity s₀ ρ φ (j+1) le_rfl)).map g₀) :=
    ⟨g₀.measurable,rfl⟩
  exact (t.comp (f.comp e)).map_eq

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
