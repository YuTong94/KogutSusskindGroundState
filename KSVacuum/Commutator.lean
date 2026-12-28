import KSVacuum.InterlaceMatrix
import Mathlib.Tactic.NoncommRing

/-!
# Endpoint derivative for insertion doubling

A represents -H₀/2, so [D,[A,D]] = -[D,[H₀,D]]/2.
The reversal step uses the symmetry of K(D²K)^(l-1), not commutation
of the multiplier with the heat semigroup.
-/

noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace KSVacuum.TracePower
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sampled (A B : Mat ι) (δ : ℝ) (l : ℕ) :=
  trace ((B * flow A (2*δ))^l)

theorem at_zero (A D : Mat ι) (δ : ℝ) (l : ℕ) :
    interlace A D δ l 0 = sampled A (D^2) δ l := by
  simp only [sampled, interlace, mul_zero, sub_zero, flow_zero, mul_one, sq]

theorem at_end (A D : Mat ι) (δ : ℝ) (l : ℕ) :
    interlace A D δ l δ = interlace A D δ l 0 := by
  rw [at_zero, sampled, interlace, sub_self, mul_zero, flow_zero, mul_one,
    trace_mul_pow_comm (D * _) D, ← mul_assoc, sq]

theorem at_half (A D : Mat ι) (δ : ℝ) (l : ℕ) :
    interlace A D δ l (δ/2) = sampled A D (δ/2) (2*l) := by
  rw [interlace, sampled, show δ - δ/2 = δ/2 by ring, pow_mul, sq, ← mul_assoc]

def doubleCommutator (A D : Mat ι) := D * (A*D - D*A) - (A*D - D*A) * D

omit [DecidableEq ι] in
theorem reverse_trace {A B C : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) : trace (A * B * C) = trace (B * A * C) := by
  have h := trace_conjTranspose (A*B*C)
  rw [star_trivial, conjTranspose_mul, conjTranspose_mul, ha.eq, hb.eq, hc.eq, trace_mul_comm C] at h
  exact h.symm

theorem tail_hermitian {D K : Mat ι} (hd : D.IsHermitian) (hk : K.IsHermitian) (l : ℕ) :
    (K * (D^2*K)^l).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_pow, conjTranspose_mul,
    conjTranspose_pow, hd.eq, hk.eq, mul_pow_mul]

def endpointTerm (A D : Mat ι) (δ : ℝ) (l : ℕ) : ℝ :=
  trace (doubleCommutator A D * (flow A (2*δ) * (D^2 * flow A (2*δ))^l.pred))

theorem endpoint_identity {A D K : Mat ι} (ha : A.IsHermitian) (hd : D.IsHermitian)
    (hk : K.IsHermitian) (m : ℕ) :
    trace ((D * ((2:ℝ) • A) * D * K + D^2 * ((-2:ℝ) • (A * K))) *
      (D^2 * K)^m) =
      trace (doubleCommutator A D * (K * (D^2 * K)^m)) := by
  have e := reverse_trace ha (hd.pow 2) (tail_hermitian hd hk m)
  have r : doubleCommutator A D = (D*A*D - D^2*A) + (D*A*D - A*D^2) := by
    unfold doubleCommutator
    noncomm_ring
  simp only [r, add_mul, trace_add, sub_mul, trace_sub, e, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul]
  rw [← mul_assoc (D^2) A K, mul_assoc (D^2 * A) K, mul_assoc (D * A * D) K]
  ring

theorem deriv_interlace_zero {A D : Mat ι} (ha : A.IsHermitian) (hd : D.IsHermitian)
    (δ : ℝ) (l : ℕ) : HasDerivAt (interlace A D δ l) (l * endpointTerm A D δ l) 0 := by
  have h₁ : HasDerivAt (fun s : ℝ => 2*s) 2 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)
  have h₂ : HasDerivAt (fun s : ℝ => 2*(δ-s)) (-2) 0 := by
    simpa using! ((hasDerivAt_const (0:ℝ) δ).fun_sub (hasDerivAt_id' 0)).const_mul (2:ℝ)
  have f := (hasDerivAt_exp_smul_const' A _).scomp 0 h₁
  have g := (hasDerivAt_exp_smul_const' A _).scomp 0 h₂
  have h := deriv_trace_pow (((f.const_mul D).mul_const D).fun_mul g) l
  change HasDerivAt (interlace A D δ l) _ 0 at h
  simp only [Function.comp_apply, mul_zero, sub_zero, zero_smul, exp_zero, mul_one,
    ← sq] at h
  unfold endpointTerm
  rw [← endpoint_identity ha hd (flow_hermitian ha _) _]
  exact h

theorem tangent_doubling {A D : Mat ι} (ha : A.IsHermitian) (hd : D.IsHermitian)
    (hne : D ≠ 0) {δ : ℝ} (hδ : 0 < δ) (l : ℕ) :
    let Z := sampled A (D^2) δ l
    let Z' := sampled A D (δ/2) (2*l)
    0 ≤ Real.log Z - Real.log Z' ∧
    (Real.log Z - Real.log Z') * Z ≤ -(δ/2) * (l * endpointTerm A D δ l) := by
  have c := interlace_log_convex ha hd hne δ l
  have he := interlace_pos ha hd hne δ 0 l
  have k := c.2 (Set.left_mem_Icc.mpr hδ.le) (Set.right_mem_Icc.mpr hδ.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have m := c.le_slope_of_hasDerivAt (Set.left_mem_Icc.mpr hδ.le)
    (show δ/2 ∈ Set.Icc (0:ℝ) δ from ⟨by positivity, by linarith⟩)
    (by positivity) ((deriv_interlace_zero ha hd δ l).log he.ne')
  rw [slope_def_field, sub_zero, div_le_div_iff₀ he (by positivity)] at m
  simp only [smul_eq_mul, mul_zero, zero_add, show 1/2*δ = δ/2 by ring,
    at_end, at_zero, at_half] at k m
  dsimp only
  constructor <;> linarith

end KSVacuum.TracePower
