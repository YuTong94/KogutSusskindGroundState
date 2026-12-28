import KSVacuum.SelectionPowers
import KSVacuum.SelectionPicker

/-!
# Exact repeated Fourier readout with no eigenvalue data in the operation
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

def readout (H : E →L[ℂ] E) (B : ℝ) (y : Fin M) : E →L[ℂ] E :=
  (M:ℂ)⁻¹ • ∑ j : Fin M, turn (-(j.val*(y.val/(M:ℝ)))) • controlled B j.val H

theorem readout_eigen (hb : 0 < B) (h : H x = (e:ℂ) • x) (y : Fin M) :
    readout H B y x = amplitude (Fourier.phase B e) y • x := by
  rw [readout,smul_apply,_root_.sum_apply,amplitude,div_eq_inv_mul _ (M:ℂ),mul_smul,packet,sum_smul]
  apply congrArg (fun z : E => (M:ℂ)⁻¹ • z)
  refine sum_congr rfl fun j _ => ?_
  unfold Fourier.mode Fourier.offset
  rw [smul_apply,phase_action hb h,smul_smul,← turn_add]
  rw [show -(j.val*(y.val/(M:ℝ))) + j.val * Fourier.phase B e =
    j.val * (Fourier.phase B e - y.val/(M:ℝ)) by ring]

def many (H : E →L[ℂ] E) (B : ℝ) (w : Fin n → Fin M) : E →L[ℂ] E :=
  (List.ofFn (fun i => readout H B (w i))).prod

theorem many_eigen (hb : 0 < B) (h : H x = (e:ℂ) • x) (w : Fin n → Fin M) :
    many H B w x = (∏ i, amplitude (Fourier.phase B e) (w i)) • x := by
  induction n with
  | zero => simp [many]
  | succ n ih =>
    rw [many,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    change readout H B (w 0) (many H B (fun i => w i.succ) x) = _
    rw [ih,map_smul,readout_eigen hb h,smul_smul,mul_comm]

theorem actual (s : Spectrum ι H.toLinearMap a g B) (hb : 0 < B) (S : ℕ)
    (w : Fin n → Fin (bins B S)) (x : E) :
    many H B w x = ((clock B S).parallel s.energy n).branch s.basis x w := by
  rw [Readout.branch,← s.basis.sum_repr_symm]
  conv_lhs => arg 2; rw [← s.basis.sum_repr x]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,many_eigen hb (s.eigen i),smul_smul,mul_comm]
  rfl

end KSVacuum.Measurement.Selection
