import KSVacuum.SelectionPolarization
import KSVacuum.SelectionPicker

/-!
# Operational trace distance after discarding arbitrary finite records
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

theorem mean_square (q : Law α) (f : α → ℝ) :
    q.mean f ^ 2 ≤ q.mean (fun i => f i ^ 2) := by
  have h : q.mean (fun i => 2*q.mean f * f i - q.mean f^2) ≤ q.mean (fun i => f i ^ 2) :=
    q.mean_mono fun i => by nlinarith [sq_nonneg (f i - q.mean f)]
  rw [q.mean_sub,q.scale,q.mean_const] at h
  exact le_trans (by linarith only) h

theorem Mixed.pure (w : Mixed α E) {v : E} (hv : ‖v‖ = 1) (D : Effect E) :
    (w.value D - D.value v)^2 ≤ 1-w.overlap v := by
  have h := mean_square w.law (fun i => D.value v - D.value (w.state i))
  rw [w.law.mean_sub,w.law.mean_const,sub_sq_comm] at h
  apply h.trans
  apply le_trans (w.law.mean_mono (g := fun i => 1-weight v (w.state i))
    (fun i => sharp_pure D hv (w.unit i)))
  rw [w.law.mean_sub,w.law.mean_const]
  exact le_rfl

theorem Mixed.close (w : Mixed α E) {v : E} {δ : ℝ} (hv : ‖v‖ = 1)
    (hd : 0 ≤ δ) (h : 1-w.overlap v ≤ δ^2) (D : Effect E) :
    |w.value D - D.value v| ≤ δ := by
  rw [← Real.sqrt_sq_eq_abs,Real.sqrt_le_iff]
  exact ⟨hd,(w.pure hv D).trans h⟩

theorem ideal [Nonempty κ] (w : κ → Mixed α E) (s : Spectrum ι T a g B)
    (hb : 1 ≤ B) (hs : 1 ≤ S) (hg : 2*(1/(S:ℝ)) < g)
    (good : ∃ i, 1/2 ≤ (w i).overlap (s.basis s.o)) (p : ℕ) (D : Effect E) :
    |(ranked w s S p).value D - D.value (s.basis s.o)| ≤ accuracy p/10 :=
  Mixed.close _ (s.unit _) (by have := accuracy_pos p; positivity)
    ((ground_error w s hb hs hg good p).trans_eq (by ring)) D

end KSVacuum.Measurement.Selection
