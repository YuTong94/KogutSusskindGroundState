import KSVacuum.CoverKernelFineTests
import KSVacuum.RegularUpperTailUnion

/-!
# Total physical loss from the normalized single-face estimate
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
variable {ρ κ : ℝ} {θ : Oscillator.Threshold} (p : Weak.Constants m θ c)

omit [NeZero N] in
include a in
theorem last_spacing : spacing m n (x/N) (j+1) = g.b := by
  rw [← g.grid.cut.value,spacing,Plan.nominal,a.factor,Nat.cast_mul,Nat.cast_pow]
  ring

theorem finite_law : IsFiniteMeasure (((t₀).level 0).law φ) := by
  constructor
  rw [GridLevel.law,_root_.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

include q in
theorem event_loss (hl : 2 ≤ l) (hρ : 0 < ρ) (k : p.a ≤ κ/2) (w : s₀ (j+1) ≤ 1)
    (cap : faceLossPrice (κ/2) * ((t₀).level (j+1)).sites ≤ p.A * Weak.R x^6)
    (bound : (t₀).FaceBound s₀ ρ κ (((t₀).level 0).law φ)) :
    (Microscopic.measure d g hx hδ l).real (a.event hc sf r₀ small ρ)ᶜ ≤
      (Microscopic.measure d g hx hδ l).real Set.univ *
        (p.A * Weak.R x^6 * Scales.tail p.a g.b) := by
  let : IsFiniteMeasure (((t₀).level 0).law φ) :=
    a.finite_law hc sf r₀ small
  have z : 0 < s₀ 0 := div_pos hx (by have := NeZero.pos N; positivity)
  have h := (t₀).history_loss (a.plan.spacings hc sf r₀ small (x/N)) z hρ
    (show 0 < κ by linarith only [k,p.exponent]) w bound
  refine a.transfer hc sf r₀ small d hx hδ q hl (h.trans ?_) (fun _ v => v)
  rw [a.last_spacing]
  refine (mul_le_mul_of_nonneg_right cap (exp_pos _).le).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.prefactor (by positivity))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg k)
    (Real.rpow_nonneg g.grid.cut.pos.le _))

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
