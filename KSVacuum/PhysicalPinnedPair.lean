import KSVacuum.WeakGaussianBasis
import KSVacuum.PhysicalPinnedOperator

/-!
# Polarizing the energy expansion on the full physical form domain
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Resolution

open UniformGap (Domain Space includeState)
variable {m N : ℕ} [NeZero N] {x u : ℝ} {hm : 1 < m} (d : Resolution hm N x u)

private theorem diagonal (a : Domain N) :
    HasSum (fun i => (d.S.level i : ℂ) * (⟪a,d.modes.v i⟫_ℂ * ⟪d.modes.v i,a⟫_ℂ))
      (pair hm x u a a) := by
  have e := Complex.hasSum_ofReal.mpr (d.modes.energy a)
  rw [pair_diag,← family_eq]
  apply e.congr_fun
  intro i
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul',inner_conj_symm]

private theorem cross (a w : Domain N) :
    HasSum (fun i => (d.S.level i : ℂ) *
      (⟪a,d.modes.v i⟫_ℂ * ⟪d.modes.v i,w⟫_ℂ + ⟪w,d.modes.v i⟫_ℂ * ⟪d.modes.v i,a⟫_ℂ))
      (pair hm x u a w + pair hm x u w a) := by
  have h := ((d.diagonal (a + w)).sub (d.diagonal a)).sub (d.diagonal w)
  rw [pair_sum,pair_add,pair_add,show pair hm x u a a + pair hm x u a w +
    (pair hm x u w a + pair hm x u w w) - pair hm x u a a - pair hm x u w w =
    pair hm x u a w + pair hm x u w a by ring] at h
  apply h.congr_fun
  intro i
  rw [inner_add_left,inner_add_right]
  ring

private theorem polar (a b : ℂ) :
    (a + b - Complex.I * (Complex.I * a + -Complex.I * b)) / 2 = a := by
  rw [mul_add,← mul_assoc,Complex.I_mul_I,← mul_assoc,mul_neg,Complex.I_mul_I]
  ring

theorem paired (a w : Domain N) :
    HasSum (fun i => (d.S.level i : ℂ) * (⟪a,d.modes.v i⟫_ℂ * ⟪d.modes.v i,w⟫_ℂ))
      (pair hm x u a w) := by
  have h := ((d.cross a w).sub ((d.cross a (Complex.I • w)).mul_left Complex.I)).div_const 2
  rw [pair_smul,pair_scale,Complex.conj_I,polar] at h
  apply h.congr_fun
  intro i
  rw [inner_smul_right (𝕜 := ℂ) _ w Complex.I,inner_smul_left (𝕜 := ℂ) w _ Complex.I,
    Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

end KSVacuum.Physical.FixedBox.Resolution
