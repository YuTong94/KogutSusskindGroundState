import KSVacuum.ImplementInstrument

/-!
# Normalized output under a total error budget for each energy test
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection.Implementation
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {δ η : ℝ}
variable [Nonempty κ] {R T : E → β → E} {v : E}
  (w : κ → Mixed α E) (score : β → ℝ)

def collect (h : Contracts R) := aggregate (pick score) (fun i => measured (w i) h)

theorem exact_mass (h : KeepsMass R) (y : κ → α × β) :
    ‖(collect w score h.contracts).u y‖^2 = (keep w R h score).law.weight y := by
  simp only [collect,aggregate,retain_norm,← prod_pow,fun w => measured_exact w h]
  rfl

theorem exact_joint (h : KeepsMass R) (D : Effect E) (y : κ → α × β) :
    D.value ((collect w score h.contracts).u y) =
      (keep w R h score).law.weight y * D.value ((keep w R h score).state y) := by
  simp only [collect,aggregate,retain_value,fun w => measured_exact w h,fun w => measured_value w h]
  rw [← mul_assoc,prod_erase_mul _ _ (mem_univ _)]
  rfl

def complete (hv : ‖v‖ = 1) (h : Contracts R) := finish hv (collect w score h)

theorem exact_value (hv : ‖v‖ = 1) (h : KeepsMass R) (D : Effect E) :
    (complete w score hv h.contracts).value D = (keep w R h score).value D := by
  rw [complete,value]
  simp only [exact_mass w score h,Law.total,sub_self,zero_mul,zero_add,exact_joint w score h D]
  rfl

theorem implementation (hv : ‖v‖ = 1) (h : Contracts R) (k : KeepsMass T)
    (hd : 0 ≤ δ) (q : Approximates R T δ) :
    (complete w score hv h).Within (keep w T k score) (4*(Fintype.card κ * δ)) := by
  have b : (collect w score h).Near (collect w score k.contracts) (Fintype.card κ * δ) :=
    all_near _ _ _ hd fun i => measured_near (w i) h k.contracts q
  intro D
  rw [← exact_value w score hv k D]
  exact close hv _ _ (by positivity) b D

end KSVacuum.Measurement.Selection.Implementation
