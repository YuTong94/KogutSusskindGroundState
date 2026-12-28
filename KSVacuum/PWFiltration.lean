import KSVacuum.PWMembership

/-!
# The degree-q matrix coefficients lie in the project cutoff
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature
variable {m n : ℕ} {f g : GroupQ → ℂ}
open Measurement.Fourier

theorem A_eq (q : GroupQ) : A q = letter (frame4 0) q + Complex.I * letter (frame4 1) q := by
  rw [coordinate0,coordinate1]
  apply Complex.ext <;> simp [A]

theorem B_eq (q : GroupQ) : B q = letter (frame4 2) q + Complex.I * letter (frame4 3) q := by
  rw [coordinate2,coordinate3]
  apply Complex.ext <;> simp [B]

theorem entry_linear (z t : ℂ) (q : GroupQ) :
    entry z t q = (1+z*t)*letter (frame4 0) q + (Complex.I*(1-z*t))*letter (frame4 1) q +
      (t-z)*letter (frame4 2) q + (Complex.I*(z+t))*letter (frame4 3) q := by
  simp only [entry,A_eq,B_eq,coordinate0,coordinate1,coordinate2,coordinate3,
    map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem InCut.entry_mul (h : InCut n f) (z t : ℂ) :
    InCut (n+1) (fun q => entry z t q*f q) := by
  have e (q : GroupQ) : entry z t q*f q =
      (1+z*t)*(letter (frame4 0) q*f q) + (Complex.I*(1-z*t))*(letter (frame4 1) q*f q) +
        (t-z)*(letter (frame4 2) q*f q) + (Complex.I*(z+t))*(letter (frame4 3) q*f q) := by
    rw [entry_linear]
    ring
  simp_rw [e]
  exact ((((h.coord 0).left _).add ((h.coord 1).left _)).add
    ((h.coord 2).left _)).add ((h.coord 3).left _)

theorem coherent_mem (n : ℕ) (z t : ℂ) : InCut n (coherent n z t) := by
  unfold coherent
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨1,const_mem _,fun _ => rfl⟩
  | succ n h =>
    simp_rw [pow_succ']
    exact h.entry_mul z t

theorem extract_mem (F : At n → GroupQ → ℂ) (h : ∀ z, InCut m (series F z)) (i : At n) :
    InCut m (F i) := by
  have e : F i = fun q => (∑ j : At n, series F (Hopf.root j) q * conj (mode 0 j i)) *
      ((n:ℂ)+1)⁻¹ := by
    funext q
    unfold series
    rw [extract,mul_assoc,mul_inv_cancel₀
      (by exact_mod_cast Nat.succ_ne_zero n : (n:ℂ)+1 ≠ 0),mul_one]
  rw [e]
  exact (InCut.sum univ (fun j q => series F (Hopf.root j) q * conj (mode 0 j i))
    (fun _ => (h _).right _)).right _

theorem column_mem (s : At n) (z : ℂ) : InCut n (column z s) :=
  extract_mem (column z) (fun t => by rw [columns]; exact coherent_mem _ _ _) s

theorem element_mem (r s : At n) : InCut n (element r s) :=
  extract_mem (fun i => element i s) (fun z => by rw [rows]; exact column_mem _ _) r

theorem psi_mem (r s : At n) : InCut n (psi r s) := (element_mem r s).left _

end KSVacuum.Physical.PW
