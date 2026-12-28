import KSVacuum.LogConvex
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Finite-dimensional interlaced traces

Write A = -H₀/2. The off-diagonal block X(s) has the two half heat
factors on either side of the insertion D. Its symmetric dilation
evolves with the fixed generator diag(A,-A).
-/

noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace KSVacuum.TracePower
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dilate (ι : Type*) : Mat ι →ₗ[ℝ] Mat (ι ⊕ ι) where
  toFun X := fromBlocks 0 X Xᴴ 0
  map_add' X Y := by simp only [conjTranspose_add, fromBlocks_add, add_zero]
  map_smul' c X := by simp only [conjTranspose_smul, star_trivial, RingHom.id_apply,
    fromBlocks_smul, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem dilate_hermitian (X : Mat ι) : (dilate ι X).IsHermitian := by
  change (fromBlocks (0 : Mat ι) X Xᴴ (0 : Mat ι)).IsHermitian
  rw [isHermitian_fromBlocks_iff]
  exact ⟨conjTranspose_zero, rfl, conjTranspose_conjTranspose X, conjTranspose_zero⟩

omit [Fintype ι] [DecidableEq ι] in
theorem dilate_ne {X : Mat ι} (h : X ≠ 0) : dilate ι X ≠ 0 := by
  intro e
  have f : fromBlocks (0 : Mat ι) X Xᴴ (0 : Mat ι) = fromBlocks 0 0 0 0 :=
    e.trans fromBlocks_zero.symm
  exact h (fromBlocks_inj.mp f).2.1

theorem positive_even_trace {H : Mat ι} (hh : H.IsHermitian) (hne : H ≠ 0) (l : ℕ) :
    0 < trace (H^(2*l)) := by
  have hp : hh.eigenvalues ≠ 0 := mt hh.eigenvalues_eq_zero_iff.mp hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  let u := star hh.eigenvectorUnitary
  rw [← trace_conjugate u, map_pow, hh.conjStarAlgAut_star_eigenvectorUnitary,
    diagonal_pow, trace_diagonal]
  change 0 < ∑ i, hh.eigenvalues i ^ (2*l)
  apply Finset.sum_pos' (fun j _ => by rw [pow_mul]; positivity)
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hi) _

theorem dilate_even_trace (X : Mat ι) (l : ℕ) :
    trace (dilate ι X ^ (2*l)) = 2 * trace ((Xᴴ * X)^l) := by
  change trace ((fromBlocks (0 : Mat ι) X Xᴴ (0 : Mat ι))^(2*l)) = _
  rw [pow_mul, sq, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, zero_add, add_zero, fromBlocks_diagonal_pow,
    trace_fromBlocks, trace_mul_pow_comm X Xᴴ, two_mul]

def generator (A : Mat ι) : Mat (ι ⊕ ι) := fromBlocks A 0 0 (-A)

omit [Fintype ι] [DecidableEq ι] in
theorem generator_hermitian {A : Mat ι} (ha : A.IsHermitian) :
    (generator A).IsHermitian := by
  rw [generator, isHermitian_fromBlocks_iff]
  exact ⟨ha, conjTranspose_zero, conjTranspose_zero, ha.neg⟩

omit [DecidableEq ι] in
theorem dilate_flow {A : Mat ι} (ha : A.IsHermitian) (X : Mat ι) :
    dilate ι (A * X - X * A) = generator A * dilate ι X + dilate ι X * generator A := by
  simp only [dilate, LinearMap.coe_mk, AddHom.coe_mk, generator, fromBlocks_multiply,
    fromBlocks_add, zero_mul, mul_zero, zero_add, add_zero, neg_mul, mul_neg, neg_zero, conjTranspose_add, conjTranspose_neg,
    conjTranspose_mul, ha.eq, sub_eq_add_neg]
  rw [add_comm (-(A * Xᴴ))]

def flow (A : Mat ι) (s : ℝ) := exp (s • A)

theorem flow_add (A : Mat ι) (s t : ℝ) : flow A s * flow A t = flow A (s+t) := by
  rw [flow, flow, flow, add_smul]
  exact (
    exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)).symm

@[simp] theorem flow_zero (A : Mat ι) : flow A 0 = 1 := by simp [flow]

theorem flow_hermitian {A : Mat ι} (ha : A.IsHermitian) (s : ℝ) :
    (flow A s).IsHermitian :=
  IsSelfAdjoint.exp (show IsSelfAdjoint (s • A) from (ha.smul (star_trivial s)).eq)

def cross (A D : Mat ι) (δ s : ℝ) := flow A s * D * flow A (δ-s)

theorem cross_ne (A : Mat ι) {D : Mat ι} (hd : D ≠ 0) (δ s : ℝ) : cross A D δ s ≠ 0 := by
  rw [cross, flow, flow, ne_eq, (isUnit_exp _).mul_left_eq_zero,
    (isUnit_exp _).mul_right_eq_zero]
  exact hd

theorem deriv_cross (A D : Mat ι) (δ s : ℝ) : HasDerivAt (cross A D δ)
    (A * cross A D δ s - cross A D δ s * A) s := by
  have e : HasDerivAt (fun u => δ-u) (-1) s := by
    simpa only [zero_sub, Pi.sub_def] using! ((hasDerivAt_const s δ).sub (hasDerivAt_id' s))
  have f := (hasDerivAt_exp_smul_const A (δ-s)).scomp s e
  have g := ((hasDerivAt_exp_smul_const' A s).mul_const D).mul f
  unfold cross
  simpa only [flow, Pi.mul_def, Function.comp_def, neg_smul, one_smul, mul_neg,
    mul_assoc, sub_eq_add_neg] using! g

theorem deriv_dilation {A : Mat ι} (ha : A.IsHermitian) (D : Mat ι) (δ s : ℝ) :
    HasDerivAt (fun u => dilate ι (cross A D δ u))
      (generator A * dilate ι (cross A D δ s) + dilate ι (cross A D δ s) * generator A) s := by
  rw [← dilate_flow ha]
  exact (dilate ι).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (deriv_cross A D δ s)

def interlace (A D : Mat ι) (δ : ℝ) (l : ℕ) (s : ℝ) :=
  trace ((D * flow A (2*s) * D * flow A (2*(δ-s))) ^ l)

theorem trace_identity {A D : Mat ι} (ha : A.IsHermitian) (hd : D.IsHermitian) (δ s : ℝ)
    (l : ℕ) : trace (dilate ι (cross A D δ s) ^ (2*l)) = 2 * interlace A D δ l s := by
  rw [dilate_even_trace, cross, conjTranspose_mul, conjTranspose_mul,
    (flow_hermitian ha _).eq, (flow_hermitian ha _).eq, hd.eq, interlace]
  have e (B E : Mat ι) :
      trace ((B * (D * E) * (E * D * B)) ^ l) = trace ((D * (E * E) * D * (B * B)) ^ l) := by
    rw [mul_assoc B, trace_mul_pow_comm]
    simp only [mul_assoc]
  rw [e, flow_add, flow_add, ← two_mul, ← two_mul]

theorem interlace_pos {A D : Mat ι} (ha : A.IsHermitian) (hd : D.IsHermitian) (hne : D ≠ 0)
    (δ s : ℝ) (l : ℕ) : 0 < interlace A D δ l s := by
  have e := positive_even_trace (dilate_hermitian _) (dilate_ne (cross_ne A hne δ s)) l
  rw [trace_identity ha hd] at e
  linarith

theorem interlace_log_convex {A D : Mat ι} (ha : A.IsHermitian) (hd : D.IsHermitian)
    (hne : D ≠ 0) (δ : ℝ) (l : ℕ) :
    ConvexOn ℝ (Set.Icc 0 δ) (fun s => Real.log (interlace A D δ l s)) := by
  have c := log_convex (convex_Icc 0 δ) (generator_hermitian ha)
    (H := fun s => dilate ι (cross A D δ s)) (fun _ _ => dilate_hermitian _)
    (fun s _ => deriv_dilation ha D δ s) l (fun s _ =>
      positive_even_trace (dilate_hermitian _) (dilate_ne (cross_ne A hne δ s)) l)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha' hb' hab
  have h := c.2 hx hy ha' hb' hab
  simp only [trace_identity ha hd, Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
    (interlace_pos ha hd hne _ _ _).ne', smul_eq_mul] at h
  simp only [smul_eq_mul]
  linarith [congrArg (· * Real.log 2) hab]

end KSVacuum.TracePower
