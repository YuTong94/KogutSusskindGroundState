import KSVacuum.MarkedPositive

/-!
# The doubling inequality for the actual sampled physical heat trace

The real heat expansion is the one constructed from the variational
Hamiltonian in the chosen sector. There is no convergence assumption.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} (p : Problem N m)

namespace Scalar
variable (f : Scalar N)

theorem symmetric (v w : RealSpace N) : ⟪onReal f v,w⟫_ℝ = ⟪v,onReal f w⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← real_pair,← real_pair,real_action,real_action,symm]

theorem quadratic (v : RealSpace N) :
    ⟪v,onReal f v⟫_ℝ = ∫ U, f U * ‖includeReal N v U‖^2 ∂law N := by
  apply Complex.ofReal_injective
  rw [← real_pair,real_action]
  exact (mult f).quadratic _

theorem definite {a : ℝ} (ha : 0 < a) (hf : ∀ U, a ≤ f U) (v : RealSpace N) (hv : v ≠ 0) :
    0 < ⟪v,onReal f v⟫_ℝ := by
  rw [quadratic]
  have t : ∀ U, 0 ≤ f U ∧ f U ≤ ‖f‖ := fun U =>
    ⟨ha.le.trans (hf _),(le_abs_self _).trans (f.norm_coe_le_norm U)⟩
  have k := integral_mono ((amplitude_integrable (includeReal N v)).const_mul a)
    (integrable f.continuous.measurable t (includeReal N v))
    (fun U => mul_le_mul_of_nonneg_right (hf U) (sq_nonneg _))
  rw [integral_const_mul,amplitude_mass,real_norm] at k
  exact lt_of_lt_of_le (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hv))) k

end Scalar

namespace Problem
open Scalar Real
variable {δ α : ℝ} {l : ℕ}

theorem heat_entries (hd : 0 < δ) (f : Scalar N) :
    (p.heatExpansion hd 0).entries (onReal f) = p.entries f := by
  funext i j
  change ⟪p.basisReal i,onReal f (p.basisReal j)⟫_ℝ = _
  rw [entries,← p.basis_include,← p.basis_include,← real_action,real_pair,Complex.ofReal_re]

theorem heat_decay (hd : 0 < δ) : (p.heatExpansion hd 0).a = decay p.level δ := by
  funext i
  simp only [heatExpansion,sub_zero,decay]

theorem weight_range (hd : 0 < δ) (ha : 0 ≤ α) (U : Config N) :
    p.weight δ α U ∈ Set.Icc (exp (-(α*δ)*(16/p.x))) 1 := by
  have e := physicalPin_bounds (N := N) m p.hm p.hx (unitary p.pos U).ball
  change exp (-(α*δ) * physicalPin m p.hm N p.x (field p.pos U)) ∈ _
  rw [Set.mem_Icc,exp_le_exp,exp_le_one_iff]
  exact ⟨mul_le_mul_of_nonpos_left e.2 (neg_nonpos.mpr (by positivity)),
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) e.1⟩

theorem inserted_pos (hd : 0 < δ) (ha : 0 ≤ α) (l : ℕ) :
    0 < p.inserted δ α l := by
  have h := (p.heatExpansion hd 0).sampled_pos (onReal (p.weight δ α)) (fun _ => exp_pos _)
    (Scalar.symmetric _) (definite _ (exp_pos _) (fun U => (p.weight_range hd ha U).1)) l.pred
  rw [p.heat_decay,p.heat_entries] at h
  exact h

theorem insertion_step (hd : 0 < δ) (ha : 0 ≤ α) (hl : 0 < l) :
    InsertionStep (l*δ) δ α (p.meanAt δ α l (force p.pos p.hm p.x))
      (log (p.inserted δ α l)) (log (p.inserted (δ/2) α (2*l))) :=
  p.step_of_positive hd ha hl (p.inserted_pos hd ha _) (p.inserted_pos (half_pos hd) ha _)

theorem doubling (hd : 0 < δ) (ha : 0 ≤ α) (hl : 0 < l) :
    let d := log (p.inserted δ α l) - log (p.inserted (δ/2) α (2*l))
    0 ≤ d ∧ d ≤ (l*δ) * α^2 * δ^2 * p.meanAt δ α l (force p.pos p.hm p.x) / 16 :=
  (p.insertion_step hd ha hl).doubling hd

end Problem
end KSVacuum.Physical
