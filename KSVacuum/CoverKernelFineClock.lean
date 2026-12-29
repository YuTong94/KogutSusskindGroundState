import KSVacuum.CoverKernelFineCommon
import KSVacuum.CoverKernelFineRates
import KSVacuum.RegularUpperTileScheduled

/-!
# The regular measured law and all insertion tails on either weak clock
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

variable {r : ℕ} (hx : 0 < x) (h : ClockRoom c x)
  (e : l = roundedCount θ c g.b x r) (pr : 0 < r) (ur : r ≤ 2)
  (p : Weak.Constants m θ c)
include hx h e pr ur

theorem clock_cost {κ : ℝ} (q : Pays p κ) :
    faceLossPrice (κ/2) * ((t₀).level (j+1)).sites ≤ p.A * Weak.R x^6 := by
  have u := period_limits (g := g) hc hx e pr ur
  have v := a.plan.site_bound θ hc sf r₀ small g.grid hx h.1 u.2
  have k := p.exponent.trans_le q.exponent
  refine (mul_le_mul_of_nonneg_left v (faceLossPrice_pos k).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right q.volume (by positivity)

variable {R : ℕ} {τ D L : ℝ} (d : Size N) (hδ : 0 < c*g.b/x)
  (ready : RectPlan.Ready m R a.plan.m_pos B β τ D α A ρ c H L
    (x/Weak.R x^2) (lowerLength c*x) (upperLength θ c*x))
  (ha : 0 < α) (room : FineRoom m x)
  (start : Common B β τ D ρ c (x/N) H (lowerLength c*x) G S)
  (gap : 200 ≤ R) (hρ : 0 < ρ) (uρ : ρ ≤ 1)
  (q : Pays p (manyRate (standardWindows m a.plan.m_pos) R ρ c B / 2 / 2))
  (j₀ : perBond m a.plan.m_pos α A B β ρ H ≤ J)
include ready ha room start gap hρ uρ q j₀

theorem clock_regular :
    (∃ s : Microscopic.Regular d p g hx hδ l J,
      s.C = a.plan.square.finalRate hc sf r₀ small α A G s₀ (S*(N:ℝ)*N) * l) ∧
      ∀ i : Fin l, Microscopic.Tail d g hx hδ p i := by
  obtain ⟨k,z⟩ := a.clock_input hc sf r₀ small hx h e pr ur ready ha room start
  have hl := (period_limits (g := g) hc hx e pr ur).1
  have f := a.ready_faces hc sf r₀ small hx h e pr ur ready ha gap hρ
  exact a.from_kernel hc sf r₀ small k d hx hδ p ha ready.budget.moments g.grid.cut.le
    start.bound (a.walk_measurable hc sf r₀ small hx start.bound) start.nonneg z
    hl hρ uρ q.exponent (a.clock_cost hc sf r₀ small hx h e pr ur p q) f (room.box hx g) j₀

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
