import KSVacuum.PulseDecomposition

/-!
# Precision for the repeated amplified circuit

The degree is linear in the desired bit precision and logarithmic in
the number of segments. The bound includes a perturbation of every
segment and uses no measurement between segments.
-/

noncomputable section
namespace KSVacuum.LCU

def degree (p n : ℕ) := (p+Nat.log 2 n+5)*2

def allowance (p n : ℕ) := (1/2:ℝ)^(p+Nat.log 2 n+3)

theorem allocation (p n : ℕ) :
    (n:ℝ)*(allowance p n + Real.sqrt (2*(15*(1/2:ℝ)^degree p n))) ≤ (1/2:ℝ)^p := by
  have hn : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) from by decide) n).le
  have hb : Real.sqrt (2*(15*(1/2:ℝ)^degree p n)) ≤ 6*(1/2:ℝ)^(p+Nat.log 2 n+5) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [degree,pow_mul,mul_pow]
    linarith only [sq_nonneg ((1/2:ℝ)^(p+Nat.log 2 n+5))]
  unfold allowance
  apply (mul_le_mul hn (add_le_add le_rfl hb) (by positivity) (by positivity)).trans
  rw [pow_succ,pow_add _ _ 3,pow_add _ _ 5,pow_add]
  have e : (2:ℝ)^(Nat.log 2 n)*(1/2:ℝ)^(Nat.log 2 n) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (2:ℝ)^(Nat.log 2 n)*(1/2:ℝ)^(Nat.log 2 n)*(1/2:ℝ)^p*(5/8) := by ring
    _ ≤ _ := by rw [e,one_mul]; exact mul_le_of_le_one_right (by positivity) (by norm_num)

namespace Decomposition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {ι : Type} [Fintype ι] {H : E →L[ℂ] E}
  (d : Decomposition ι H) (t : ℝ) (p : ℕ)

abbrev Registers := Segment.Space ι E (degree p (d.count t))
def input := (d.segment t).init (degree p (d.count t))
def step : d.Registers t p →L[ℂ] d.Registers t p := (d.segment t).circuit (degree p (d.count t))

theorem simulation (hs : H.toLinearMap.IsSymmetric)
    {W : d.Registers t p →L[ℂ] d.Registers t p} (hw : ‖W‖ ≤ 1)
    (h : ‖W-d.step t p‖ ≤ allowance p (d.count t)) (v : E) :
    ‖(W^d.count t) (d.input t p v) - d.input t p (Simulation.pulse t H v)‖ ≤
      (1/2:ℝ)^p * ‖v‖ := by
  have hu := d.exact_unit t hs
  have r := segment_error _ hu ((d.segment t).circuit_unitary _)
    ((d.segment t).circuit_block _ hu) h
  rw [← d.exact_repeat t]
  exact (repeated _ hu hw r _ v).trans (mul_le_mul_of_nonneg_right (allocation p _) (norm_nonneg _))

private theorem self_bound {F : Type} [NormedAddCommGroup F] (v : F) {b : ℝ} (hb : 0 ≤ b) :
    ‖v-v‖ ≤ b := by rw [sub_self,norm_zero]; exact hb

theorem ideal (hs : H.toLinearMap.IsSymmetric) (v : E) :
    ‖(d.step t p ^ d.count t) (d.input t p v) - d.input t p (Simulation.pulse t H v)‖ ≤
      (1/2:ℝ)^p * ‖v‖ := by
  apply d.simulation t p hs
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
      (norm_unitary ((d.segment t).circuit_unitary _) w).trans_le (by rw [one_mul])
  · exact self_bound (d.step t p) (by unfold allowance; positivity)

end Decomposition
end KSVacuum.LCU
