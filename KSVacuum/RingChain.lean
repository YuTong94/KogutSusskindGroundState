import KSVacuum.DiagonalDensity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Measurable rings and open chains of heat transitions
-/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
namespace KSVacuum.TimeRing

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ}

abbrev Paths (Ω : Type) (n : ℕ) := Fin n → Ω
def base (μ : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (base μ n) := by unfold base; infer_instance

structure Transition (μ : Measure Ω) where
  k : Ω → Ω → ℝ
  r : Ω → ℝ
  meas : Measurable (fun z : Ω × Ω => k z.1 z.2)
  nonneg : ∀ x, 0 ≤ r x
  bound : ∀ x y, k x y ∈ Set.Icc 0 (r x * r y)
  finite : Integrable (fun x => r x ^ 2) μ

namespace Transition
variable (K : Transition μ)

def chain (x y : Ω) (z : Paths Ω n) : ℝ :=
  (∏ i : Fin n, K.k (Fin.cons (α := fun _ => Ω) x z i.castSucc) (z i)) *
    K.k (Fin.cons (α := fun _ => Ω) x z (Fin.last n)) y

def ring (z : Paths Ω n) := ∏ i : Fin n, K.k (z i) (z (finRotate n i))

theorem chain_nil (x y : Ω) (z : Paths Ω 0) : K.chain x y z = K.k x y := by
  simp [chain]

theorem chain_cons (x y u : Ω) (z : Paths Ω n) :
    K.chain x y (Fin.cons (α := fun _ => Ω) u z) = K.k x u * K.chain u y z := by
  simp only [chain,Fin.prod_univ_succ,Fin.castSucc_zero,Fin.cons_zero,
    Fin.castSucc_succ,Fin.cons_succ,← Fin.succ_last, mul_assoc]

theorem chain_ring (x : Ω) (z : Paths Ω n) : K.ring (Fin.cons (α := fun _ => Ω) x z) = K.chain x x z := by
  have e (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [ring,Fin.prod_univ_castSucc,finRotate_last,e,Fin.cons_succ,Fin.cons_zero,chain]

theorem pair {X : Type*} [MeasurableSpace X] {f g : X → Ω} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => K.k (f x) (g x) :=
  K.meas.comp (hf.prodMk hg)

theorem chain_measurable (x y : Ω) : Measurable (fun z : Paths Ω n => K.chain x y z) := by
  have a (i : Fin (n+1)) : Measurable (fun z : Paths Ω n => Fin.cons (α := fun _ => Ω) x z i) := by
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp only [Fin.cons_succ]; exact measurable_pi_apply i
  exact (Finset.measurable_fun_prod _ fun i _ =>
    K.pair (a i.castSucc) (measurable_pi_apply i)).mul
      (K.pair (a (Fin.last n)) measurable_const)

theorem ring_measurable : Measurable (fun z : Paths Ω n => K.ring z) :=
  Finset.measurable_fun_prod _ fun i _ =>
    K.pair (measurable_pi_apply i) (measurable_pi_apply _)

theorem ring_nonneg (z : Paths Ω n) : 0 ≤ K.ring z :=
  Finset.prod_nonneg fun _ _ => (K.bound _ _).1

theorem ring_bound (z : Paths Ω n) : K.ring z ≤ ∏ i, K.r (z i)^2 := by
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => (K.bound _ _).1)
    (fun i _ => (K.bound (z i) (z (finRotate n i))).2)) ?_
  rw [Finset.prod_mul_distrib,Equiv.prod_comp (finRotate n) (fun i => K.r (z i)),Finset.prod_pow,sq]

theorem ring_integrable [IsProbabilityMeasure μ] : Integrable (fun z : Paths Ω n => K.ring z) (base μ n) := by
  have h := Integrable.fintype_prod (ι := Fin n) (f := fun _ x => K.r x ^ 2)
    (μ := fun _ => μ) (fun _ => K.finite)
  apply h.mono' K.ring_measurable.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (K.ring_nonneg _)]
    exact K.ring_bound z

end Transition
end KSVacuum.TimeRing
