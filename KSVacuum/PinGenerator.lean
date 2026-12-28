import KSVacuum.PinSlope

/-!
# The unpinned generator on pinned eigenvectors

Preservation of the gauge and form domains supplies the strong
spectral resolution of both terms of the generator.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

variable {d : ℕ → ℝ} (h : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))

theorem potential_action (v : Hilbert N) :
    action p.potential v = (p.u/p.x:ℝ) • pinOp p.pos p.hm v := by
  have a : ∀ᵐ U ∂law N, pinOp p.pos p.hm v U = (pin p.pos p.hm U:ℂ) * v U :=
    Multiplier.value (⟨pin p.pos p.hm,pin_measurable p.pos p.hm,fun z =>
      (abs_of_nonneg (pin_bounds p.pos p.hm z).1).le.trans
        (pin_bounds p.pos p.hm z).2⟩ : Multiplier (Config N) 16) v
  apply Lp.ext
  filter_upwards [a,Scalar.value p.potential v,Lp.coeFn_smul (p.u/p.x) (pinOp p.pos p.hm v)]
    with U b c e
  rw [c,e,Pi.smul_apply,b,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul]
  have t : p.potential U = p.u/p.x * pin p.pos p.hm U := by
    change p.u * (pin p.pos p.hm U / p.x) = _
    ring
  rw [t]

def unpinnedGenerator (i : ℕ) := p.level i • p.basisReal i - onReal p.potential (p.basisReal i)

theorem resolves_bare (i : ℕ) : p.bare.ResolvesReal (p.basisReal i) :=
  p.bare.state_prefix ⟨p.vector i,p.basis_include i⟩

theorem generator_resolved (i : ℕ) : p.bare.ResolvesReal (p.unpinnedGenerator i) := by
  apply ((p.resolves_bare i).smul _).sub
  rw [potential,scale_real]
  apply ResolvesReal.smul
  apply p.bare.state_prefix
  refine ⟨(pinSymbol p.pos p.hm p.x).apply (p.vector i),?_⟩
  rw [real_action,p.basis_include]
  rfl

theorem generator_entry (i j : ℕ) :
    ⟪p.bare.basisReal j,p.unpinnedGenerator i⟫_ℝ =
      p.bare.level j * ⟪p.bare.basisReal j,p.basisReal i⟫_ℝ := by
  have a := p.split_pair (p.bare.vector j) (p.vector i)
  have b : (pair p.hm p.x 0 (p.bare.vector j) (p.vector i)).re =
      p.bare.level j * (⟪p.bare.vector j,p.vector i⟫_ℂ).re := by
    rw [← pair_flip,Complex.conj_re]
    change (pair p.bare.hm p.bare.x p.bare.u (p.vector i) (p.bare.vector j)).re = _
    rw [p.bare.eigen,Complex.re_ofReal_mul,← inner_conj_symm,Complex.conj_re]
  rw [p.eigen,Complex.re_ofReal_mul,b] at a
  have e : ⟪p.bare.basisReal j,p.basisReal i⟫_ℝ = (⟪p.bare.vector j,p.vector i⟫_ℂ).re := by
    rw [← Complex.ofReal_re ⟪_,_⟫_ℝ,← real_pair,p.bare.basis_include,p.basis_include]
    rfl
  have c : ⟪p.bare.basisReal j,onReal p.potential (p.basisReal i)⟫_ℝ =
      p.u/p.x * (⟪(p.bare.vector j).val,pinOp p.pos p.hm (p.vector i).val⟫_ℂ).re := by
    rw [← Complex.ofReal_re ⟪_,_⟫_ℝ,← real_pair,p.bare.basis_include,real_action,
      p.basis_include,p.potential_action]
    rw [show (p.u/p.x) • pinOp p.pos p.hm (p.vector i).val =
      ((p.u/p.x:ℝ):ℂ) • pinOp p.pos p.hm (p.vector i).val from (Complex.coe_smul _ _).symm,
      inner_smul_right,Complex.re_ofReal_mul]
  rw [unpinnedGenerator,inner_sub_right,real_inner_smul_right,e,c]
  linarith only [a]

include h hd0 in
theorem generator_limit (i : ℕ) :
    Tendsto (fun n => p.bare.heatDelta (h n) (p.basisReal i)) atTop (𝓝 (p.unpinnedGenerator i)) :=
  p.bare.heat_derivative h hd0 (p.resolves_bare i) (p.generator_resolved i) (p.generator_entry i)

end Problem
end KSVacuum.Physical
