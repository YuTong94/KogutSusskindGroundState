import KSVacuum.PhysicalDoubling

/-!
# Exact product trace and a single multiplication observable

The sum uses the modes of the original Hamiltonian. The operator
on the right annihilates its orthogonal complement before each step.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} (p : Problem N m)
open Scalar
namespace Problem
variable {δ : ℝ} (hd : 0 < δ) (α : ℝ) {l : ℕ}

def heatOp (hd : 0 < δ) := (p.heatExpansion hd 0).op

def stepOp (hd : 0 < δ) (α : ℝ) := onReal (p.weight δ α) * p.heatOp hd

include hd in
theorem inserted_series (hl : 0 < l) :
    HasSum (fun i => ⟪p.basisReal i,((p.stepOp hd α)^l) (p.basisReal i)⟫_ℝ)
      (p.inserted δ α l) := by
  have h := (p.heatExpansion hd 0).sample_action (onReal (p.weight δ α)) l.pred
  rw [p.heat_entries,p.heat_decay,show l.pred+1=l from Nat.succ_pred_eq_of_pos hl] at h
  exact h

include hd in
theorem marked_series (l : ℕ) (f : Scalar N) :
    HasSum (fun i => decay p.level δ i *
      ⟪p.basisReal i,((p.stepOp hd α)^l.pred)
        (onReal (p.weight δ α * f) (p.basisReal i))⟫_ℝ) (p.markedAt δ α l f) := by
  have h := (p.heatExpansion hd 0).marked_hasSum (onReal (p.weight δ α))
    (onReal (p.weight δ α * f)) l.pred
  rw [p.heat_entries,p.heat_entries,p.heat_decay] at h
  exact h

theorem weight_zero (δ : ℝ) : p.weight δ 0 = 1 := by
  ext U
  simp [weight,factor]

theorem heat_mode (i : ℕ) : p.heatOp hd (p.basisReal i) = decay p.level δ i • p.basisReal i := by
  rw [← p.heat_decay hd]
  exact (p.heatExpansion hd 0).eigen i

theorem heat_power (l i : ℕ) :
    ((p.heatOp hd)^l) (p.basisReal i) = decay p.level (l*δ) i • p.basisReal i := by
  induction l with
  | zero => simp [decay]
  | succ l ih =>
    rw [pow_succ']
    change p.heatOp hd (((p.heatOp hd)^l) (p.basisReal i)) = _
    rw [ih,map_smul,p.heat_mode,smul_smul,decay,decay,decay,← Real.exp_add,Nat.cast_succ]
    congr 2
    ring

theorem zero_step : p.stepOp hd 0 = p.heatOp hd := by
  rw [stepOp,p.weight_zero]
  have h : onReal (1 : Scalar N) = 1 := by
    ext1 v
    apply real_injective
    rw [real_action]
    apply Lp.ext
    filter_upwards [Scalar.value (1 : Scalar N) (includeReal N v)] with U a
    rw [a]
    change (↑(1:ℝ):ℂ) * includeReal N v U = includeReal N v U
    rw [Complex.ofReal_one,one_mul]
  rw [h,one_mul]

include hd in
theorem inserted_zero (hl : 0 < l) :
    p.inserted δ 0 l = p.spectrum.Z (l*δ) := by
  have b := p.inserted_series hd 0 hl
  simp only [p.zero_step,p.heat_power,real_inner_smul_right,
    real_inner_self_eq_norm_sq,p.basis_orth.norm_eq_one,one_pow,mul_one] at b
  exact b.tsum_eq.symm

end Problem
end KSVacuum.Physical
