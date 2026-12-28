import KSVacuum.CommonReadout
import KSVacuum.SelectionWarm

/-!
# Minimum-median selection with replacements in the full lattice cutoff
-/

noncomputable section
namespace KSVacuum.Physical.Poly
open Measurement Measurement.Selection Simulation
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m n S p : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}

namespace Endpoint

variable [Nonempty (Choice S)] (f : Endpoint hn hm x g ε n)
  (u : Choice S → band hn .full n) (hu : ∀ i, ‖u i‖ ≤ 1)

def replaced (i : Choice S) := Mixed.replace (hu i) (blank_unit hn n)

def Selected (p : ℕ) (u : Choice S → band hn .full n) (hu : ∀ i, ‖u i‖ ≤ 1) :=
  Nonempty (Enclosure x) ∧ ∀ e : Enclosure x,
    ∃ q : valid (Choice S) (shared hn x n) (e.bound N n) S p,
    let run := machine (replaced u hu) q
    run.Target (band hn .full n).subtypeₗᵢ f.vacuum.val ε ∧
    ∀ {α β : Type} [Fintype α] [Fintype β]
      (w : Choice S → Mixed α (band hn .full n)) (z : Mixed β (band hn .full n)),
      (∀ i, (w i).Within (replaced u hu i) (1/4)) →
      z.Within (machine w q) (accuracy p/16) →
      z.Target (band hn .full n).subtypeₗᵢ f.vacuum.val ε

theorem select (hx : 0 < x) (hS : 1 ≤ S) (hg : 2*resolution S < g/2)
    (he : accuracy p ≤ ε) (i : Choice S)
    (h : 91/100 ≤ weight (f.spectrum.basis f.spectrum.o) (u i)) : f.Selected p u hu := by
  refine ⟨enclosure hx,fun e => ⟨f.clock_valid e S p,?_⟩⟩
  let q := f.clock_valid e S p
  let U := (band hn .full n).subtypeₗᵢ
  have hb := (bandwidth_one N n hx).trans (e.upper_bound N n)
  have main {α β : Type} [Fintype α] [Fintype β]
      (w : Choice S → Mixed α (band hn .full n)) (z : Mixed β (band hn .full n))
      (hw : ∀ j, (w j).Within (replaced u hu j) (1/4))
      (hz : z.Within (machine w q) (accuracy p/16)) :
      z.Target U f.vacuum.val ε := by
    rw [f.shared_rank e w q] at hz
    apply selected w (f.enlarged e) hb hS hg _ U f.unit he f.cutoff z hz
    refine ⟨i,?_⟩
    apply le_trans _ (stable (f.spectrum.unit f.spectrum.o) (hu i) (blank_unit hn n) (w i) (hw i))
    linarith only [h]
  exact ⟨main _ _ (fun _ => Mixed.same _ (by norm_num))
    (Mixed.same _ (by have := accuracy_pos p; positivity)),@main⟩

end Endpoint

end KSVacuum.Physical.Poly
