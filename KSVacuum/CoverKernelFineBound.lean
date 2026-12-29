import KSVacuum.CoverKernelFineRecord
import KSVacuum.CoverKernelFineTerminal
import KSVacuum.CoverKernelRunPrefix

/-!
# Quantitative terminal bounds for the selected run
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

def perBond (m : ℕ) (hm : 0 < m) (α A B β ρ H : ℝ) :=
  terminalCost α A B β (4 * (H + windowCharge (standardWindows m hm) α A B β ρ))

theorem bond_count :
    (Fintype.card (Bond g.L l) : ℝ) = 3*((t₀).level (j+1)).sites := by
  have z := a.plan.terminal_counts hc sf r₀ small
  rw [Terminal.count,GridLevel.site_count,z.1,z.2.1,z.2.2.1]
  push_cast
  ring

include s mφ h init in
theorem final_action (v : x^2 ≤ √(s₀ (j+1)))
    (u : perBond m a.plan.m_pos α A B β ρ H ≤ J) :
    ∃ D : RestrictedAction (Bond g.L l) x (J * Fintype.card (Bond g.L l)),
      (((t₀).level (j+1)).haar.withDensity
        ((t₀).historyDensity s₀ ρ φ (j+1) le_rfl)).map (a.target hc sf r₀ small) =
      D.law (R + ∑ i ∈ range (j+1), (t₀).scalars α A G s₀ i) := by
  have z := s.ready (j+1) le_rfl
  have b := (t₀).positive s.iterates.steps.spacing s.initial le_rfl
  have f := s.iterates.restricted (a.plan.uses hc sf r₀ small) le_rfl mφ h s.initial init
  let C := 4 * (H + windowCharge (standardWindows m a.plan.m_pos) α A B β ρ)
  have t : 0 ≤ C := mul_nonneg (by norm_num) (add_nonneg h windowCharge_nonneg)
  have g := ((t₀).level (j+1)).sites_nonneg
  have e : C * ((t₀).level (j+1)).sites * (s₀ (j+1))^4 ≤
      C * ((t₀).level (j+1)).sites :=
    mul_le_of_le_one_right (mul_nonneg t g) (pow_le_one₀ b.le z.1)
  refine restricted_action f ((t₀).trace_data s.nonempty le_rfl) s.power b
    (s.iterates.valid _ le_rfl).2 z e (a.target hc sf r₀ small)
    (a.target_law hc sf r₀ small) (a.target_box hc sf r₀ small) v ?_
  rw [a.bond_count hc sf r₀ small]
  exact (mul_le_mul_of_nonneg_right u g).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left g (by norm_num)) ((terminalCost_nonneg t).trans u))

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
