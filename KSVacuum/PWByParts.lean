import KSVacuum.PWInvariant

/-!
# Transfer of two powers from any imaginary coordinate to the real one
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Quadrature.Hopf

variable {r s t u : ℕ}

theorem transfer (i : Fin 3) (r s : ℕ) (w : GroupQ → ℝ) (hw : Continuous w)
    (hn : ∀ x q, w (twist i x q) = w q) :
    ((r:ℝ)+1)*(∫ q, a q^r * axis i q^(s+1) * w q ∂probability) =
    s*(∫ q, a q^(r+2) * axis i q^(s-1) * w q ∂probability) := by
  let f := fun q => a q^(r+1) * axis i q^s * w q
  let F := fun q => a q^r * axis i q^(s+1) * w q
  let G := fun q => a q^(r+2) * axis i q^(s-1) * w q
  let g := fun q => (-2*((r:ℝ)+1))*F q + (2*(s:ℝ))*G q
  have hf : Continuous f := by unfold f; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h := by_parts i hf hg (by
    intro q x
    obtain ⟨ha,hi⟩ := twist_deriv i q x
    simp only [f,g,F,G,hn]
    convert ((ha.pow (r+1)).mul (hi.pow s)).mul_const (w q) using 1
    push_cast
    simp only [Pi.pow_apply]
    ring)
  unfold g at h
  rw [integral_add ((int_compact hF).const_mul _) ((int_compact hG).const_mul _),integral_const_mul,integral_const_mul] at h
  change ((r:ℝ)+1)*(∫ q, F q ∂probability) = s*(∫ q, G q ∂probability)
  linarith only [h]

def moment (r s t u : ℕ) :=
  ∫ q, a q^r * b q^s * c q^t * d q^u ∂probability

theorem transfer_b (r s t u : ℕ) :
    ((r:ℝ)+1)*moment r (s+1) t u = s*moment (r+2) (s-1) t u := by
  have h := transfer 0 r s (fun q => axis 1 q^t * axis 2 q^u) (by fun_prop)
    (fun x q => by rw [stationary_axis 0 1 (by decide), stationary_axis 0 2 (by decide)])
  simp only [moment,mul_assoc]
  simp only [mul_assoc] at h
  exact h

theorem transfer_c (r s t u : ℕ) :
    ((r:ℝ)+1)*moment r s (t+1) u = t*moment (r+2) s (t-1) u := by
  have h := transfer 1 r t (fun q => axis 0 q^s * axis 2 q^u) (by fun_prop)
    (fun x q => by rw [stationary_axis 1 0 (by decide), stationary_axis 1 2 (by decide)])
  simp only [moment,mul_assoc]
  simp only [axis,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_assoc, mul_left_comm (c _ ^ _) (b _ ^ _)] at h
  exact h

theorem transfer_d (r s t u : ℕ) :
    ((r:ℝ)+1)*moment r s t (u+1) = u*moment (r+2) s t (u-1) := by
  have h := transfer 2 r u (fun q => axis 0 q^s * axis 1 q^t) (by fun_prop)
    (fun x q => by rw [stationary_axis 2 0 (by decide), stationary_axis 2 1 (by decide)])
  simp only [moment,mul_assoc]
  simp only [axis,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_assoc, mul_left_comm (d _ ^ _) (b _ ^ _),
    mul_comm (d _ ^ _) (c _ ^ _)] at h
  exact h

end KSVacuum.Physical.PW
