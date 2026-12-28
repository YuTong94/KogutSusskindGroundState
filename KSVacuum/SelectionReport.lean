import KSVacuum.SelectionDistance

/-!
# Returning one valid register with success probability one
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
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace E] [CompleteSpace F]

namespace Mixed
variable (w : Mixed α E)

def Within (z : Mixed β E) (δ : ℝ) := ∀ D : Effect E, |w.value D-z.value D| ≤ δ

omit [CompleteSpace E] in
theorem same {δ : ℝ} (hδ : 0 ≤ δ) : w.Within w δ := by
  intro D
  simpa using hδ

def report (D : Effect E) : Report where
  pass := 1
  joint := w.value D
  nonneg := w.law.le_mean fun i => (D.range _).1
  valid := w.law.mean_le fun i => (D.range _).2.trans_eq (by rw [w.unit,one_pow])
  upper := le_rfl

def Target (U : E →ₗᵢ[ℂ] F) (v : F) (ε : ℝ) := ∀ D : Effect F,
  let r := w.report (D.restrictTo U)
  r.pass = 1 ∧ |r.joint - D.value v| ≤ 23*ε/80 ∧ 23*ε/80 < ε

end Mixed

theorem selected [Nonempty κ] (w : κ → Mixed α E) (s : Spectrum ι T a g B)
    (hb : 1 ≤ B) (hs : 1 ≤ S) (hg : 2*(1/(S:ℝ)) < g)
    (good : ∃ i, 1/2 ≤ (w i).overlap (s.basis s.o))
    (U : E →ₗᵢ[ℂ] F) {v : F} (hv : ‖v‖ = 1) {ε : ℝ} (he : accuracy p ≤ ε)
    (hc : pureDistance v (U (s.basis s.o)) ≤ ε/8)
    (z : Mixed β E) (h : z.Within (ranked w s S p) (accuracy p/16)) :
    z.Target U v ε := by
  intro D
  have a := h (D.restrictTo U)
  have b := ideal w s hb hs hg good p (D.restrictTo U)
  rw [D.restrict_value] at b
  have t : ‖U (s.basis s.o)‖ = 1 := by rw [U.norm_map,s.unit]
  have c := (pure_effect D hv t).trans hc
  rw [abs_sub_comm] at c
  refine ⟨rfl,?_,by linarith [accuracy_pos p]⟩
  change |z.value (D.restrictTo U) - D.value v| ≤ 23*ε/80
  exact le_trans ((abs_sub_le _ _ _).trans (add_le_add a
    ((abs_sub_le _ _ _).trans (add_le_add b c)))) (by linarith only [he])

end KSVacuum.Measurement.Selection
