import KSVacuum.ImplementSum

/-!
# Returning a valid register on the missing mass of a contraction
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
variable {v : E}

def finish (hv : ‖v‖ = 1) (b : Branches α E) : Mixed (Option α) E where
  law := b.law
  state a := a.elim v (fun i => Branches.normalized v (b.u i))
  unit a := by
    cases a with
    | none => exact hv
    | some i => exact Branches.normalized_unit hv _

theorem normalize_value (D : Effect E) (v x : E) :
    ‖x‖^2 * D.value (Branches.normalized v x) = D.value x := by
  by_cases h : x = 0
  · simp [h,Effect.value]
  rw [Branches.normalized,ite_eq_right h,unitVector,D.scale,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_pow,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)),one_mul]

theorem value (D : Effect E) (hv : ‖v‖ = 1) (b : Branches α E) :
    (finish hv b).value D = (1-∑ i, ‖b.u i‖^2) * D.value v + ∑ i, D.value (b.u i) := by
  simp [finish,Mixed.value,Law.mean,Fintype.sum_option,Branches.law,normalize_value]

theorem close (hv : ‖v‖ = 1) (b c : Branches α E) (hd : 0 ≤ δ) (h : b.Near c δ) :
    (finish hv b).Within (finish hv c) (4*δ) := by
  intro D
  have u : |(∑ i, ‖b.u i‖^2) - ∑ i, ‖c.u i‖^2| ≤ 2*δ := by
    simpa only [ite_true] using b.difference c hd h (fun _ => True)
      (f := fun x => ‖x‖^2) Branches.sq_bound
  have t : |(∑ i, D.value (b.u i)) - ∑ i, D.value (c.u i)| ≤ 2*δ := by
    simpa only [ite_true] using b.difference c hd h (fun _ => True) (effect_diff D)
  have k : |D.value v| ≤ 1 := by
    rw [abs_of_nonneg (D.range _).1]
    exact (D.range _).2.trans_eq (by rw [hv,one_pow])
  rw [value,value,add_sub_add_comm,← sub_mul,sub_sub_sub_cancel_left]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) k).trans u) t).trans_eq (by ring)

end KSVacuum.Measurement.Selection.Implementation
