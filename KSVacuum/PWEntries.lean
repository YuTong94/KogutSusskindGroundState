import KSVacuum.HopfMoments
import KSVacuum.HopfInterpolation

/-!
# The two complex matrix entries of a unit quaternion
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature

def A (q : GroupQ) : ℂ := ⟨Hopf.a q,Hopf.b q⟩
def B (q : GroupQ) : ℂ := ⟨Hopf.c q,Hopf.d q⟩

@[fun_prop] theorem continuous_A : Continuous A := by
  have h : A = fun q => (Hopf.a q : ℂ) + Hopf.b q * Complex.I := by
    funext q
    apply Complex.ext <;> simp [A]
  rw [h]
  fun_prop

@[fun_prop] theorem continuous_B : Continuous B := by
  have h : B = fun q => (Hopf.c q : ℂ) + Hopf.d q * Complex.I := by
    funext q
    apply Complex.ext <;> simp [B]
  rw [h]
  fun_prop

theorem A_mul (p q : GroupQ) : A (p*q) = A p * A q - B p * conj (B q) := by
  apply Complex.ext <;> simp [A,B,Hopf.a,Hopf.b,Hopf.c,Hopf.d] <;> ring

theorem B_mul (p q : GroupQ) : B (p*q) = A p * B q + B p * conj (A q) := by
  apply Complex.ext <;> simp [A,B,Hopf.a,Hopf.b,Hopf.c,Hopf.d] <;> ring

theorem A_inv (p : GroupQ) : A p⁻¹ = conj (A p) := by
  have h : reprQ p⁻¹ = star (reprQ p) := rfl
  apply Complex.ext <;> simp [A,Hopf.a,Hopf.b,h]

theorem B_inv (p : GroupQ) : B p⁻¹ = -B p := by
  have h : reprQ p⁻¹ = star (reprQ p) := rfl
  apply Complex.ext <;> simp [B,Hopf.c,Hopf.d,h]

theorem norm_A (p : GroupQ) : ‖A p‖^2 = Hopf.t p := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [A,Hopf.t,sq]

theorem norm_B (p : GroupQ) : ‖B p‖^2 = 1-Hopf.t p := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Hopf.second]
  simp [B,sq]

theorem unitarity (p : GroupQ) : A p*conj (A p) + B p*conj (B p) = 1 := by
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_A,norm_B,← Complex.ofReal_add,
    add_sub_cancel,Complex.ofReal_one]

end KSVacuum.Physical.PW
