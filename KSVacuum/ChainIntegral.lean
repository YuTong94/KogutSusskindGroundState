import KSVacuum.RingChain

/-!
# Fubini recursion over heat transitions
-/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
namespace KSVacuum.TimeRing

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ}

def times (f : Ω → ℝ) (z : Paths Ω n) := ∏ i, f (z i)

theorem times_meas {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun z : Paths Ω n => times f z) :=
  Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)

omit [MeasurableSpace Ω] in
theorem times_bound {f : Ω → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (z : Paths Ω n) :
    times f z ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Finset.prod_nonneg (fun i _ => (hf _).1),?_⟩
  simpa only [times,Finset.prod_const_one] using Finset.prod_le_prod₀
    (s := Finset.univ) (f := fun i => f (z i)) (fun i _ => (hf _).1) (fun i _ => (hf _).2)

omit [MeasurableSpace Ω] in
theorem times_cons (f : Ω → ℝ) (z : Paths Ω n) (x : Ω) : times f (Fin.cons x z) = f x * times f z := by
  simp only [times,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem integral_cons [IsProbabilityMeasure μ] {F : Paths Ω (n+1) → ℝ}
    (h : Integrable F (base μ (n+1))) :
    ∫ z, F z ∂base μ (n+1) = ∫ x, ∫ z, F (Fin.cons x z) ∂base μ n ∂μ := by
  have a := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have b := (a.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
  unfold base
  rw [← a.integral_comp' F]
  refine Eq.trans (integral_prod _ b) ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_zero,Fin.zero_succAbove,cast_eq]

namespace Transition
variable (K : Transition μ) {f : Ω → ℝ}

theorem chain_range (x y : Ω) (z : Paths Ω n) :
    K.chain x y z ∈ Set.Icc 0 (K.r x * K.r y * ∏ i, K.r (z i)^2) := by
  induction n generalizing x with
  | zero => simpa only [chain_nil,Finset.univ_eq_empty,Finset.prod_empty,mul_one] using K.bound x y
  | succ n ih =>
    rw [← Fin.cons_self_tail z]
    rw [chain_cons,Fin.prod_univ_succ]
    have b := K.bound x (z 0)
    have t := ih (z 0) (Fin.tail z)
    refine ⟨mul_nonneg b.1 t.1,(mul_le_mul b.2 t.2 t.1 (b.1.trans b.2)).trans ?_⟩
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact le_of_eq (by ring)

variable [IsProbabilityMeasure μ]

theorem chain_integrable (hf : Measurable f) (hf' : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (x y : Ω) :
    Integrable (fun z : Paths Ω n => K.chain x y z * times f z) (base μ n) := by
  have h := Integrable.fintype_prod (ι := Fin n) (f := fun _ x => K.r x ^ 2)
    (μ := fun _ => μ) (fun _ => K.finite)
  apply (h.const_mul (K.r x*K.r y)).mono'
    ((K.chain_measurable x y).mul (times_meas hf)).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  have u := K.chain_range x y z
  have b := times_bound hf' z
  simp only [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg u.1 b.1)]
  exact (mul_le_of_le_one_right u.1 b.2).trans u.2

def through (f : Ω → ℝ) (n : ℕ) (x y : Ω) :=
  ∫ z, K.chain x y z * times f z ∂base μ n

theorem through_zero (x y : Ω) : K.through f 0 x y = K.k x y := by
  simp [through,chain_nil,times]

theorem through_succ (hf : Measurable f) (hf' : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (x y : Ω) :
    K.through f (n+1) x y = ∫ u, K.k x u * (f u * K.through f n u y) ∂μ := by
  rw [through,integral_cons (K.chain_integrable hf hf' x y)]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [through,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [chain_cons,times_cons]
  ring

end Transition
end KSVacuum.TimeRing
