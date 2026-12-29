import KSVacuum.EllipticUnitRead

/-!
# Redistributing an integrable temporal angle density by an endpoint-zero gradient
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}

structure TimeProfile (b : Nodes N) where
  density : ℝ → Nodes N
  integrable : IntervalIntegrable density MeasureTheory.volume 0 1
  total : (∫ t in (0:ℝ)..1, density t) = b

namespace TimeProfile
variable {b : Nodes N} (p : TimeProfile b)

def flat (b : Nodes N) : TimeProfile b where
  density _ := b
  integrable := intervalIntegrable_const
  total := by simp

def accumulated (t : ℝ) := ∫ s in (0:ℝ)..t, p.density s

def correction (t : ℝ) := t • b - p.accumulated t

theorem initial : p.correction 0 = 0 := by simp [correction,accumulated]
theorem terminal : p.correction 1 = 0 := by simp [correction,accumulated,p.total]

theorem flat_zero (b : Nodes N) (t : ℝ) : (flat b).correction t = 0 := by
  simp [flat,correction,accumulated]

theorem linear_derivative (b : Nodes N) (t : ℝ) :
    HasDerivAt (fun z : ℝ => z • b) b t := by
  simpa using (hasDerivAt_id' t).smul_const b

theorem accumulated_ac : AbsolutelyContinuousOnInterval p.accumulated 0 1 := by
  have h := p.integrable.norm.absolutelyContinuousOnInterval_intervalIntegral
    (show (0:ℝ) ∈ Set.uIcc (0:ℝ) 1 by simp)
  apply squeeze_zero' _ _ h
  · exact .of_forall fun _ => sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with ⟨n,I⟩ d
  apply sum_le_sum
  intro j hj
  have a := p.integrable.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
    (d.left j hj).1)
  have b := p.integrable.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
    (d.left j hj).2)
  rw [accumulated,accumulated,dist_eq_norm,Real.dist_eq,
    intervalIntegral.integral_interval_sub_left a b,
    intervalIntegral.integral_interval_sub_left a.norm b.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem ac : AbsolutelyContinuousOnInterval p.correction 0 1 :=
  (ac_of_derivative (G := fun _ => b) (linear_derivative b) continuous_const).sub
    p.accumulated_ac

theorem derivative : AlmostDeriv p.correction (fun t => b - p.density t) := by
  filter_upwards [p.integrable.ae_hasDerivAt_integral] with t a ht
  exact (linear_derivative b t).fun_sub (a ht 0 (by simp))

def adjust (k : ℕ) (X : ℝ → Fields N) (t : ℝ) := X t + G k 0 N (p.correction t)
def adjustSpeed (k : ℕ) (V : ℝ → Fields N) (t : ℝ) :=
  V t + G k 0 N (b - p.density t)

variable {X V : ℝ → Fields N}

theorem adjusted_ac (k : ℕ) (h : AbsolutelyContinuousOnInterval X 0 1) :
    AbsolutelyContinuousOnInterval (p.adjust k X) 0 1 :=
  h.add ((G k 0 N).toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval p.ac)

theorem adjusted_deriv (k : ℕ) (h : AlmostDeriv X V) :
    AlmostDeriv (p.adjust k X) (p.adjustSpeed k V) := by
  filter_upwards [p.derivative,h] with t a v ht
  exact (v ht).fun_add (apply_deriv _ (a ht))

end TimeProfile

end KSVacuum.Uneven.Slab.Elliptic
