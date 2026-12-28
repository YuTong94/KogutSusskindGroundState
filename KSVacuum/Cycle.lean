import KSVacuum.SiteSums
import Mathlib.Tactic.Module

/-!
# Sharp pointwise estimate on a periodic row

The centred primitive of a point mass minus the constant density has
squared norm (N³-N)/(12 N²). This finite identity yields a convenient
Fourier-free proof of the oscillator bound in §5.1.
-/

noncomputable section
namespace KSVacuum.Cycle

def weight (N a : ℕ) : ℝ := a + 1 - ((N:ℝ)+1)/2

theorem weight_moment (N : ℕ) :
    ∑ a ∈ Finset.range N, (weight N a)^2 = ((N:ℝ)^3-N)/12 := by
  have h (n : ℕ) :
      ∑ a ∈ Finset.range n, (weight N a)^2 =
        (n:ℝ)^3/3 - N*(n:ℝ)^2/2 + n*((N:ℝ)^2/4-1/12) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, weight, Nat.cast_succ]
      ring
  rw [h]
  ring

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def sum (N : ℕ) (f : ℤ → E) := ∑ a : Fin N, f a.val
def mean (N : ℕ) (f : ℤ → E) := (N : ℝ)⁻¹ • sum N f
def diff (f : ℤ → E) (k : ℤ) := f (k+1) - f k

omit [Module ℝ E] in
theorem sum_range (N : ℕ) (f : ℤ → E) :
    sum N f = ∑ a ∈ Finset.range N, f a :=
  Fin.sum_univ_eq_sum_range (fun a => f a) N

omit [Module ℝ E] in
theorem sum_shift {N : ℕ} (hn : 0 < N) {f : ℤ → E} (h : Function.Periodic f (N : ℤ))
    (k : ℤ) : sum N (fun j => f (k+j)) = sum N f := by
  let e (j : Fin N) := residue hn (j.val+k)
  have he : Function.Injective e := by
    intro u v huv
    have hv := congrArg (fun z : Fin N => (z.val : ℤ)) huv
    simp only [e, residue_cast] at hv
    have hm := Int.ModEq.add_right_cancel (n := (N : ℤ)) (Int.ModEq.refl k) hv
    change (u.val : ℤ) % N = (v.val : ℤ) % N at hm
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
    exact Fin.ext (by omega)
  unfold sum
  apply Fintype.sum_equiv (Equiv.ofBijective e (Finite.injective_iff_bijective.mp he))
  intro j
  change f (k+j.val) = _
  rw [add_comm k]
  exact (periodic_residue hn h (j.val+k)).symm

theorem telescope (g : ℕ → E) (N n : ℕ) :
    ∑ a ∈ Finset.range n, weight N a • (g (a+1) - g a) =
      ((n:ℝ) - ((N:ℝ)+1)/2) • g n + (((N:ℝ)+1)/2) • g 0 -
      ∑ a ∈ Finset.range n, g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_succ, weight]
    module

theorem identity {N : ℕ} (hn : 0 < N) {f : ℤ → E} (h : Function.Periodic f (N : ℤ)) (k : ℤ) :
    ∑ a ∈ Finset.range N, weight N a • diff f (k+a) =
      (N : ℝ) • (f k - mean N f) := by
  have e := telescope (fun a => f (k+a)) N N
  simp only [Nat.cast_succ, ← add_assoc, h k, Nat.cast_zero, add_zero] at e
  have hs := sum_shift hn h k
  rw [sum_range] at hs
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hs] at e
  unfold diff
  rw [e, mean, smul_sub, smul_smul, mul_inv_cancel₀ hp, one_smul]
  module

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

def dirichlet (N : ℕ) (f : ℤ → E) : ℝ := ∑ a : Fin N, ‖diff f a.val‖^2

def mass (N : ℕ) (f : ℤ → E) : ℝ := ∑ a : Fin N, ‖f a.val‖^2

theorem weighted_cs {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    ‖∑ a ∈ s, c a • v a‖^2 ≤ (∑ a ∈ s, c a^2)*(∑ a ∈ s, ‖v a‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans
  simp only [norm_smul, Real.norm_eq_abs]
  simpa only [sq_abs] using s.sum_mul_sq_le_sq_mul_sq (fun a => |c a|) (fun a => ‖v a‖)

theorem pointwise_sharp (hn : 0 < N) {f : ℤ → E} (h : Function.Periodic f (N : ℤ)) (k : ℤ) :
    (N:ℝ)^2 * ‖f k - mean N f‖^2 ≤ ((N:ℝ)^3-N)/12 * dirichlet N f := by
  have hp : Function.Periodic (fun j => ‖diff f j‖^2) (N : ℤ) := by
    intro j
    simp only [diff, add_right_comm j (N:ℤ) 1, h j, h (j+1)]
  have e := sum_shift hn hp k
  rw [sum_range] at e
  have hw := weighted_cs (Finset.range N) (weight N) (fun a => diff f (k+a))
  rw [identity hn h, norm_smul_of_nonneg (by positivity : (0:ℝ) ≤ N), mul_pow,
    weight_moment, e] at hw
  exact hw

theorem pointwise (hn : 0 < N) {f : ℤ → E} (h : Function.Periodic f (N : ℤ)) (k : ℤ) :
    ‖f k - mean N f‖^2 ≤ N/12 * dirichlet N f := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine (pointwise_sharp hn h k).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem variance (hn : 0 < N) (f : ℤ → E) :
    (∑ a : Fin N, ‖f a.val - mean N f‖^2) =
      mass N f - N * ‖mean N f‖^2 := by
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (∑ a : Fin N, f a.val) = (N:ℝ) • mean N f := by
    rw [mean, smul_smul, mul_inv_cancel₀ hp, one_smul]
    rfl
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, e, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mass]
  ring

theorem poincare (hn : 0 < N) {f : ℤ → E} (h : Function.Periodic f (N : ℤ)) :
    mass N f ≤ N * ‖mean N f‖^2 + (N:ℝ)^2/12 * dirichlet N f := by
  have e := Finset.sum_le_sum (s := Finset.univ) fun a (_ : a ∈ (Finset.univ : Finset (Fin N))) =>
    pointwise hn h a.val
  rw [variance hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  linarith

end
end KSVacuum.Cycle
