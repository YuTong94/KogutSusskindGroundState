import KSVacuum.PhysicalUniformSpectrum

/-!
# Weak eigenvalue equations for the normalized gauge-invariant Hamiltonian
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.UniformGap

variable {m N : ℕ} [NeZero N] {x : ℝ}

/-- Sesquilinear form, antilinear in the test vector. -/
def pairing (x : ℝ) (v w : Domain N) : ℂ :=
  electric v w / 2 + ⟪v.val,magneticOp (NeZero.pos N) w.val⟫_ℂ / (x:ℂ)^2

theorem pairing_eq (hm : 1 < m) (hx : 0 < x) (v w : Domain N) :
    pairing x v w = pair hm x 0 v w / (x:ℂ) := by
  have h : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [pairing,pair,multiplier_apply,Complex.ofReal_zero,zero_smul,add_zero,inner_smul_right]
  field_simp

theorem pairing_diag (hx : 0 < x) (v : Domain N) :
    pairing x v v = (quadratic N x v : ℂ) := by
  rw [pairing_eq (by decide : 1 < 2) hx,pair_diag,quadratic_eq (by decide : 1 < 2) hx,
    Complex.ofReal_div]

/-- An ordered resolution on the form domain, with the eigenvalue equation
tested against every gauge-invariant vector of finite kinetic energy. -/
structure Resolution (N : ℕ) [NeZero N] (x : ℝ) where
  S : HeatSpectrum
  modes : SpectralForm (Domain N) (quadratic N x) S.level
  equation : ∀ i (v : Domain N), pairing x v (modes.v i) =
    (S.level i : ℂ) * ⟪v,modes.v i⟫_ℂ

theorem resolution (hN : 2 ≤ N) (hx : 0 < x) : Nonempty (Resolution N x) := by
  let p : Problem N 2 := ⟨hN,by decide,.physical,x,0,hx,le_refl 0⟩
  refine ⟨⟨rescale p.spectrum hx,expansion hx p.diagonal,?_⟩⟩
  intro i v
  rw [pairing_eq p.hm hx]
  change pair p.hm p.x p.u v (p.vector i) / (x:ℂ) =
    ((p.level i / x : ℝ) : ℂ) * ⟪v,p.vector i⟫_ℂ
  rw [p.eigen,Complex.ofReal_div,mul_div_right_comm]

theorem Resolution.lowest (d : Resolution N x) :
    E₀ N x = d.S.level 0 ∧ E₁ N x = d.S.level 1 := by
  have e := Variational.spectrum d.modes
  exact ⟨e.1,e.2.1⟩

end KSVacuum.Physical.UniformGap
