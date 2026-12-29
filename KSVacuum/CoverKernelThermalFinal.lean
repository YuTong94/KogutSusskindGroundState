import KSVacuum.CoverKernelFineBound
import KSVacuum.CoverKernelFineLoss
import KSVacuum.CoverKernelThermalResolved

/-!
# The action at exactly the selected terminal spacing, with the fourth-order error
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

include s mφ h init in
theorem resolved_action (v : x^2 ≤ √(s₀ (j+1)))
    (u : perBond m a.plan.m_pos α A B β ρ H ≤ J) :
    ∃ D : RestrictedAction (Bond g.L l) x (J * Fintype.card (Bond g.L l)),
      Resolved ((t₀).level (j+1)) (a.target hc sf r₀ small) ρ g.b
        ((t₀).lists α A G (j+1)) (R + ∑ i ∈ range (j+1), (t₀).scalars α A G s₀ i)
        (4 * (H + windowCharge (standardWindows m a.plan.m_pos) α A B β ρ) *
          ((t₀).level (j+1)).sites * g.b ^ 4)
        ((t₀).historyDensity s₀ ρ φ (j+1) le_rfl) D := by
  have z := s.ready (j+1) le_rfl
  have b := (t₀).positive s.iterates.steps.spacing s.initial le_rfl
  have f := s.iterates.restricted (a.plan.uses hc sf r₀ small) le_rfl mφ h s.initial init
  let C := 4 * (H + windowCharge (standardWindows m a.plan.m_pos) α A B β ρ)
  have t : 0 ≤ C := mul_nonneg (by norm_num) (add_nonneg h windowCharge_nonneg)
  have g := ((t₀).level (j+1)).sites_nonneg
  have e : C * ((t₀).level (j+1)).sites * (s₀ (j+1))^4 ≤
      C * ((t₀).level (j+1)).sites :=
    mul_le_of_le_one_right (mul_nonneg t g) (pow_le_one₀ b.le z.1)
  rw [← a.last_spacing]
  refine resolve f ((t₀).trace_data s.nonempty le_rfl) s.power b
    (s.iterates.valid _ le_rfl).2 z e (a.target hc sf r₀ small)
    (a.target_law hc sf r₀ small) (a.target_box hc sf r₀ small) v ?_
  rw [a.bond_count hc sf r₀ small]
  exact (mul_le_mul_of_nonneg_right u g).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left g (by norm_num)) ((terminalCost_nonneg t).trans u))

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
