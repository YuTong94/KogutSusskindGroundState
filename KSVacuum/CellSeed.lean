import KSVacuum.PaperReduction
import KSVacuum.ConversionScale

/-!
# From the binned Haar wave to the actual initialization register
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X C g ε : ℝ} {A : HeatSpectrum}
  {hn : 0 < N}

theorem LocalData.project_close {x δ : ℝ} (e : LocalData hn hm x C A)
    {n : ℕ} {w : band hn .full n} (h : PhaseClose e.seed.val w.val δ) :
    PhaseClose (e.projected n).val w.val δ := by
  obtain ⟨c,hc,r⟩ := h
  refine ⟨c,hc,?_⟩
  have t := (space N n).norm_starProjection_apply_le (c • e.seed.val - w.val)
  rw [map_sub,map_smul,Submodule.starProjection_eq_self_iff.mpr w.property.1,
    embed_projection] at t
  exact t.trans r

theorem LocalData.from_cells (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (e : LocalData hn hm (initial X S) C A)
    (hc : digitConstant (floorConstant m X) ≤ (S:ℝ)^2) (h10 : 10 ≤ S)
    {f : LocalMap (Cell S)} {F : OneConversion S} (t : Converted f F)
    (h : PhaseClose e.seed.val (idealCells (X := X) hn hm hS f) (1/(S:ℝ)^7)) :
    PhaseClose (e.projected (twiceSpin S)).val (initialRegister hn hm hX hS hN F).val
      (1/(S:ℝ)^6) := by
  apply e.project_close
  apply (h.trans (PhaseClose.of_norm (conversion_error hn hm hX hS hN hc t))).mono
  have hs : 10 ≤ (S:ℝ) := by exact_mod_cast h10
  have hp : 0 < (S:ℝ) := by linarith
  rw [← add_div]
  field_simp
  linarith

/-- The two outstanding function-space estimates are a one-link taper
and approximation of the transferred oscillator wave by the exact bins. -/
def CellCharts (hm : 1 < m) (X C : ℝ) :=
  ∀ᶠ S : ℕ in atTop, ∃ (hS : 2 ≤ S) (f : LocalMap (Cell S)), Ready f ∧
    ∀ N ≤ S, ∀ s : Size N, ∃ (A : HeatSpectrum) (e : LocalData s.pos hm (initial X S) C A),
      PhaseClose e.seed.val (idealCells (X := X) s.pos hm hS f) (1/(S:ℝ)^7)

def FromCells (s : Size N) (hm : 1 < m) (hX : 0 < X) (g ε : ℝ)
    (S p : ℕ) (hS : 2 ≤ S) (hN : N ≤ S) (F : OneConversion S) :=
  ∃ i : Choice S, ratio i = m ∧
    let _ : Nonempty (Choice S) := ⟨i⟩
    ∃ f : Endpoint s.pos hm X (finalGap X g) ε (twiceSpin S),
      Nonempty (Candidate s.pos hm X S) ∧
      ∀ (c : Candidate s.pos hm X S)
        (u : Choice S → Register s.pos S) (hu : ∀ j, ‖u j‖ ≤ 1),
        u i = c.run (initialRegister s.pos hm hX hS hN F) → f.Selected p u hu

end KSVacuum.Physical
