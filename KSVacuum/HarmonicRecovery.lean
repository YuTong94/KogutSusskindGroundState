import KSVacuum.HarmonicSaddle

/-!
# Recovery of the harmonic coefficients from three real angles
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

variable {r s : ℝ → ℂ}

open Complex (I)

def middle {E : Type} [AddCommGroup E] [Module ℂ E] (v : ℝ → E) :=
  (1/2:ℂ) • (v 0 + v π)

def plusCoeff {E : Type} [AddCommGroup E] [Module ℂ E] (v : ℝ → E) :=
  (1/2:ℂ) • ((1/2:ℂ) • (v 0 - v π) - I • (v (π/2) - middle v))

def minusCoeff {E : Type} [AddCommGroup E] [Module ℂ E] (v : ℝ → E) :=
  (1/2:ℂ) • ((1/2:ℂ) • (v 0 - v π) + I • (v (π/2) - middle v))

theorem Harmonic.recover (h : Harmonic r) (τ : ℝ) :
    r τ = middle r + wave τ * plusCoeff r + conj (wave τ) * minusCoeff r := by
  obtain ⟨x,y,z,e⟩ := h
  have h₀ : wave 0 = 1 := by simp [wave]
  have h₁ : wave π = -1 := Complex.exp_pi_mul_I
  have h₂ : wave (π/2) = I := by
    simp only [wave,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]
  simp only [plusCoeff,minusCoeff,middle,smul_eq_mul,e,h₀,h₁,h₂,Complex.conj_I,map_neg,map_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem first_harmonic (hc : 0 < c) (w : System N m) (τ : ℝ) :
    let v := fun σ => family g f c N m σ w
    v τ = middle v + wave τ • plusCoeff v + conj (wave τ) • minusCoeff v := by
  intro v
  apply bracket_ext
  intro z
  have r := (harmonic_family (g := g) (f := f) hc z w).recover τ
  change bracket z (v τ) = _
  simp only [plusCoeff,minusCoeff,middle,bracket_add,bracket_sub,bracket_smul]
  exact r

def iteration (g f : AxisMap k) (c : ℝ) (N m : ℕ) [NeZero N] [NeZero m] (τ : ℝ) :=
  pre g f (timePhase τ) c (cos τ) N m

theorem iteration_range (hc : 0 < c) (w : System N m) :
    ∃ x y z, ∀ τ, iteration g f c N m τ w = x + wave τ • y + conj (wave τ) • z := by
  let v := fun σ => family g f c N m σ w
  let R := (metric k c N m).symm
  refine ⟨R (middle v),R (plusCoeff v),R (minusCoeff v),?_⟩
  intro τ
  change R (v τ) = _
  have a : v τ = middle v + wave τ • plusCoeff v + conj (wave τ) • minusCoeff v :=
    first_harmonic hc w τ
  rw [a,map_add,map_add,map_smul,map_smul]

end KSVacuum.Uneven.Slab
