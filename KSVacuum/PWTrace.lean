import KSVacuum.PWIntegrate
import KSVacuum.LocalMagnetic
import KSVacuum.GridCoordinates

/-!
# A constant-size integer tensor for the real plaquette trace
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Test Quadrature.Hopf

def component (i : Fin 4) (q : GroupQ) : ℝ := ⟪frame4 i,reprQ q⟫_ℝ

theorem component_sum (q : GroupQ) :
    (∑ i, component i q • frame4 i) = reprQ q := by
  apply ext_inner_left ℝ
  intro x
  rw [inner_sum,expand4 x (reprQ q)]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,mul_comm]
  rfl

def unitZ (i : Fin 4) : ℍ[ℤ] := ⟨if i = 0 then 1 else 0,if i = 1 then 1 else 0,
  if i = 2 then 1 else 0,if i = 3 then 1 else 0⟩

def castZ (x : ℍ[ℤ]) : ℍ := ⟨x.re,x.imI,x.imJ,x.imK⟩

theorem castZ_mul (p q : ℍ[ℤ]) : castZ (p*q) = castZ p * castZ q := by
  ext <;> simp [castZ] <;> ring

theorem castZ_star (q : ℍ[ℤ]) : castZ (star q) = star (castZ q) := by
  ext <;> simp [castZ]

theorem castZ_frame (i : Fin 4) : castZ (unitZ i) = frame4 i := by
  ext <;> simp [castZ,unitZ,frame4]

abbrev Four (α : Type) := α × α × α × α
abbrev Channel := Four (Fin 4)

def sign (i : Channel) : ℤ :=
  (unitZ i.1 * unitZ i.2.1 * star (unitZ i.2.2.1 * unitZ i.2.2.2)).re

theorem sign_value (i : Channel) :
    (sign i:ℝ) = ⟪frame4 i.1 * frame4 i.2.1, frame4 i.2.2.1 * frame4 i.2.2.2⟫_ℝ := by
  change (castZ (unitZ i.1 * unitZ i.2.1 * star (unitZ i.2.2.1 * unitZ i.2.2.2))).re = _
  simp only [castZ_mul,castZ_star,castZ_frame,Quaternion.inner_def]

theorem sign_bound (i : Channel) : |sign i| ≤ 1 := by
  suffices |(sign i:ℝ)| ≤ 1 by exact_mod_cast this
  rw [sign_value]
  apply (abs_real_inner_le_norm _ _).trans
  simp only [norm_mul,Quadrature.frame_norm,one_mul,le_refl]

def onFour (p q r s : GroupQ) (i : Channel) :=
  component i.1 p * component i.2.1 q * component i.2.2.1 r * component i.2.2.2 s

theorem trace_sum (p q r s : GroupQ) :
    (reprQ p * reprQ q * star (reprQ r * reprQ s)).re =
    ∑ i, sign i * onFour p q r s i := by
  rw [← Quaternion.inner_def,← component_sum p,← component_sum q,← component_sum r,← component_sum s]
  simp only [sum_mul]
  simp only [mul_sum,smul_mul_assoc,mul_smul_comm]
  simp only [sum_inner]
  simp only [Fintype.sum_prod_type,inner_sum,real_inner_smul_left,real_inner_smul_right,
    sign_value,onFour]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

end KSVacuum.Physical.PW
