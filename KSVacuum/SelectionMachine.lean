import KSVacuum.SelectionBranch

/-!
# The ranking procedure as a function of the operator, clock and warm outputs
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : E →ₗ[ℂ] E} {a g B : ℝ} {S p : ℕ}
variable [CompleteSpace E] {H : E →L[ℂ] E} {x : E} {e : ℝ} {M n : ℕ}

def normalize (w : Mixed α E) (R : E → β → E)
    (h : ∀ v, ∑ y, ‖R v y‖^2 = ‖v‖^2) : Mixed (α × β) E where
  law := attach w.law (fun i =>
    { weight := fun y => ‖R (w.state i) y‖^2
      nonneg := fun _ => sq_nonneg _
      total := by rw [h,w.unit,one_pow] })
  state z := Branches.normalized (w.state z.1) (R (w.state z.1) z.2)
  unit z := Branches.normalized_unit (w.unit z.1) _

def keep [Nonempty κ] (w : κ → Mixed α E) (R : E → β → E)
    (h : ∀ v, ∑ y, ‖R v y‖^2 = ‖v‖^2) (score : β → ℝ) : Mixed (κ → α × β) E where
  law := Law.joint fun i => (normalize (w i) R h).law
  state y := (normalize (w (pick score y)) R h).state (y (pick score y))
  unit y := (normalize (w (pick score y)) R h).unit _

abbrev Strings (κ : Type) [Fintype κ] (B : ℝ) (S p : ℕ) :=
  Fin (count (total κ p) p) → Fin (bins B S)

def valid (κ : Type) [Fintype κ] (H : E →L[ℂ] E) (B : ℝ) (S p : ℕ) :=
  ∀ v, ∑ y : Strings κ B S p, ‖many H B y v‖^2 = ‖v‖^2

theorem is_valid (κ : Type) [Fintype κ] (s : Spectrum ι H.toLinearMap a g B)
    (hb : 0 < B) (S p : ℕ) : valid κ H B S p := by
  intro v
  simp only [actual s hb S]
  exact Readout.branch_total _ _ _

variable [Nonempty κ]

omit [CompleteSpace E] in
theorem keep_eq (w : κ → Mixed α E) (R : E → β → E)
    (h : ∀ v, ∑ y, ‖R v y‖^2 = ‖v‖^2) (score : β → ℝ)
    (b : OrthonormalBasis ι ℂ E) (r : Readout ι β)
    (e : R = r.branch b) : keep w R h score = output w b r score := by
  subst R
  rfl

def machine (w : κ → Mixed α E) (h : valid κ H B S p) : Mixed (Records κ α B S p) E :=
  keep (fun i : Seats κ p => w i.1) (fun v y => many H B y v) h
    (estimate (clock B S) (total κ p) p)

theorem machine_eq (w : κ → Mixed α E) (s : Spectrum ι H.toLinearMap a g B)
    (hb : 0 < B) (h : valid κ H B S p) : machine w h = ranked w s S p := by
  have k : (fun v y => many H B (y : Strings κ B S p) v) =
      ((clock B S).parallel s.energy (count (total κ p) p)).branch s.basis :=
    funext fun v => funext fun y => actual s hb S y v
  exact keep_eq (fun i : Seats κ p => w i.1) (fun v y => many H B y v) h
    (estimate (clock B S) (total κ p) p) s.basis _ k

end KSVacuum.Measurement.Selection
