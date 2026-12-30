import KSVacuum.CoverKernelLayerFixed
import KSVacuum.CoverKernelThermalComplete

/-!
# Three comparisons on a single pair of regular histories
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ThermalPair

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

open Weak.TerminalChart ScheduledRun
variable {N m : ℕ} {hm : 1 < m} {x c α B δ D J : ℝ}
  {θ : Oscillator.Threshold} {p : Weak.Constants m θ c} {g : Weak.Split m hm N x}
  {hx : 0 < x} {hδ : 0 < c*g.b/x} {d : Size N}
  [NeZero N] {v : Mesh.MicroSlice.Parameters m c} (w : ThermalPair v d p g hx hδ J)

local notation "l₀" => θ.periods (c*g.b/x)

/-- Both clocks use the same physical log scale and the same Gaussian
conversion. In particular changing the strength does not change the kernel. -/
theorem fibers_of_gaussian (h : Ready p.chart x) (h₁ : x ≤ 1)
    (hs : 2*c ≤ 1) (hC : 3*(8192*scale c)*225 ≤ p.chart.C)
    (hshort : let : NeZero g.L := ⟨g.pos.ne'⟩
              let : NeZero l₀ := ⟨w.first.plan.l_pos.ne'⟩
              w.first.accuracy v w.regular.short)
    (hlong : let : NeZero g.L := ⟨g.pos.ne'⟩
             let : NeZero (2*l₀) := ⟨w.second.plan.l_pos.ne'⟩
             w.second.accuracy v w.regular.long)
    (a : GaussianPair w.first w.second v hx α B δ D) :
    Nonempty (w.Fibers α B δ D (cellBudget m)) := by
  let : NeZero g.L := ⟨g.pos.ne'⟩
  let : NeZero l₀ := ⟨w.first.plan.l_pos.ne'⟩
  let : NeZero (2*l₀) := ⟨w.second.plan.l_pos.ne'⟩
  have ge : 1 ≤ Weak.R x := by obtain ⟨_,_,_,_,t⟩ := h; exact t
  have hb := g.grid.cut.le.trans (div_le_self hx.le (one_le_pow₀ ge))
  let b := a.blocks.conversion g.grid θ hx h₁ v.time hs rfl w.actionScale a.micro
  obtain ⟨f⟩ := w.first.fixed v w.regular.short b rfl hb hC hshort
    (w.short_physical h zero_le_one) a.first
  obtain ⟨s⟩ := w.second.fixed v w.regular.long b rfl hb hC hlong
    (w.long_physical h zero_le_one) a.second
  obtain ⟨t⟩ := w.second.fixed v w.regular.long b rfl hb hC hlong
    (w.long_physical h (_root_.half_pos zero_lt_one).le) a.half
  exact ⟨⟨b,f,s,t⟩⟩

end KSVacuum.Haar.Forest.Rect.Slices.ThermalPair
