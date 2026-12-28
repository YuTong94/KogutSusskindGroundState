import KSVacuum.LogDifferential

/-!
# Error of replacing the shifted logarithm by its tangent at identity
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

variable {K D : ℝ} {q a b z : ℍ}

def speed (a b q : ℍ) := a * q + q * b

theorem speed_bound (a b q : ℍ) : ‖speed a b q‖ ≤ (‖a‖ + ‖b‖)*‖q‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,add_mul,mul_comm ‖q‖]

theorem speed_sub (a b q : ℍ) : speed a b q - (a+b) = speed a b (q-1) := by
  simp only [speed,mul_sub,sub_mul,mul_one,one_mul]
  abel

theorem LogBound.tangent (h : LogBound K) (hq : ‖q‖ = 1)
    (hd : ‖a‖ + ‖b‖ ≤ D) (e : a + b = (1/2:ℝ) • z) :
    ‖fderiv ℝ read q (speed a b q) - part z‖ ≤ 2*K*D*‖q-1‖ := by
  have k : 0 ≤ K := zero_le_one.trans h.pos
  have m : ‖speed a b q‖ ≤ D := (speed_bound a b q).trans (by rw [hq,mul_one]; exact hd)
  have n : ‖speed a b q - (a+b)‖ ≤ D*‖q-1‖ := by
    rw [speed_sub]
    exact (speed_bound a b _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [← read_identity,← e]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ read 1 (speed a b q)) _).trans
  rw [← map_sub (fderiv ℝ read 1)]
  change ‖(fderiv ℝ read q - fderiv ℝ read 1) (speed a b q)‖ + _ ≤ _
  apply (add_le_add ((fderiv ℝ read q - fderiv ℝ read 1).le_opNorm _)
    ((fderiv ℝ read 1).le_opNorm _)).trans
  refine (add_le_add (mul_le_mul (h.change q hq) m (norm_nonneg _) (by positivity))
    (mul_le_mul h.size n (norm_nonneg _) k)).trans_eq ?_
  ring

theorem speed_at {L R : ℝ → ℍ} (l : Variation L a) (r : Variation R b) (q : ℍ) :
    HasDerivAt (fun t => read (L t * q * R t)) (fderiv ℝ read q (speed a b q)) 0 := by
  have d : HasDerivAt (fun t => L t * q * R t) (speed a b q) 0 := by
    simpa only [l.base,r.base,mul_one,one_mul,speed] using (l.deriv.mul_const q).fun_mul r.deriv
  have t := (((read_smooth 1).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 d)
  simp only [l.base,r.base,mul_one,one_mul] at t
  exact t

end KSVacuum.Physical.Slice
