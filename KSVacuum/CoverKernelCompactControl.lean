import KSVacuum.CoverKernelCompactStep
import KSVacuum.CoverKernelCompactMonotone
import KSVacuum.RootedJetGridRanges

/-!
# One common fine spacing for regularity, collars and matching
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {W : Finset (Σ k : ℕ, Window k)} {K : ℕ}
  {α A B β ρ a C d c δ b : ℝ}

structure BandControl (W : Finset (Σ k : ℕ, Window k)) (K : ℕ)
    (α A B β ρ a C d c δ b : ℝ) : Prop where
  widths : Band.Budget a c K b
  periods : FixedPeriods W δ (periodFactor W α A B β) b
  windows : ∀ z, 0 < z → z ≤ b → AllBands W α A B β ρ a C d z

theorem band_control (v : 0 < δ) (K : ℕ) (c : ℝ)
    (h : Weak.small (AllBands W α A B β ρ a C d)) :
    Weak.small (BandControl W K α A B β ρ a C d c δ) := by
  obtain ⟨u,m,p,e⟩ := h.and ((Band.budgets a c K).and
    (fixed_periods W v (periodFactor_pos (α := α) (A := A) (B := B) (β := β))))
  exact ⟨u,m,p,fun _ hz z => ⟨(e _ hz z).2.1,(e _ hz z).2.2,fun _ f g => (e _ f (g.trans z)).1⟩⟩

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y]
  {z : ℕ → ℝ} {G : Entries} (t : GridRun X Y c B β n)
  (target : t.Iterates G α A 1 z) (source : t.Iterates G α A ρ z)

local notation "W₀" => fun i => Band.width a (z i)

theorem band_comparison (h : BandControl W K α A B β ρ a C d c δ b)
    (uses : t.Uses W) (q : 0 < c) (x : 0 < δ) (p : 0 < z 0)
    (e : z n ≤ b) (r : (t.level n).Length (z n) δ)
    (y : 2 ≤ c*((t.level n).T*z n))
    (pitch : ∀ i, ∀ h : i < n, (t.move i h).k ≤ K)
    (time : ∀ i, ∀ h : i < n, ∀ u, (t.move i h).P.time.axis.t u = u*(t.move i h).k)
    (m : 0 ≤ a) :
    Band.width a (z n) ≤ (t.level n).T/8 ∧
    t.Comparison target.steps source.steps (t.band W₀ false) (t.band W₀ true)
      (t.bandLoss C d z) := by
  have sp := target.steps.spacing
  obtain ⟨g,f⟩ := Band.schedule t sp p pitch m q h.widths e y
  have l := t.fixed uses sp p x periodFactor_pos h.periods e r
  refine ⟨f,t.compare_locally target source m time ?_ g ?_⟩
  · intro i b'
    have v := t.positive sp p b'.le
    have w := (t.growing sp p b'.le le_rfl).trans e
    have u := l i b'
    exact (t.move i b').room_of_period (uses i b') (h.widths _ v w).1 u.1 u.2.1 u.2.2
  intro i b'
  exact h.windows _ (t.positive sp p b'.le) ((t.growing sp p b'.le le_rfl).trans e) _
    (uses i b')

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
