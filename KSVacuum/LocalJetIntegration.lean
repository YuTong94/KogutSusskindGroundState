import KSVacuum.LocalJetMatrixInverse

/-!
# Differentiating a parameter integral in each coordinate direction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {U : Set (I → ℝ)} (o : IsOpen U) (a : x ∈ U) {L : (I → ℝ) → ℝ → ℝ}

def Joint (U : Set (I → ℝ)) (L : (I → ℝ) → ℝ → ℝ) :=
  ∀ z ∈ U, ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ ∞ L.uncurry (z,t)

namespace Joint
variable (h : Joint U L)
include h

theorem partialDerivative (z : I → ℝ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y : (I → ℝ) × ℝ => fderiv ℝ (fun p => L p y.2) y.1) (z,t) := by
  apply ContDiffAt.fderiv (f := fun (y : (I → ℝ) × ℝ) p => L p y.2)
    (g := Prod.fst) (n := ∞) _ contDiffAt_fst (by simp)
  exact (h z hz t ht).comp (f := fun y : ((I → ℝ) × ℝ) × (I → ℝ) => (y.2,y.1.2))
    ((z,t),z) (by fun_prop)

theorem next (k : I) : Joint U (fun z t => grad k (fun p => L p t) z) :=
  fun z hz t ht => (h.partialDerivative z hz t ht).clm_apply contDiffAt_const

theorem joint_on : ContDiffOn ℝ ∞ L.uncurry (U ×ˢ Set.uIcc (0:ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  exact (h z hz t ht).contDiffWithinAt

include o a

theorem smooth : ContDiffAt ℝ ∞ (fun z => ∫ t in (0:ℝ)..1, L z t) x :=
  (h.joint_on.parametric_intervalIntegral (μ := volume) o).contDiffAt (o.mem_nhds a)

theorem component (k : I) :
    grad k (fun y => ∫ t in (0:ℝ)..1, L y t) x =
      ∫ t in (0:ℝ)..1, grad k (fun y => L y t) x := by
  have v : ContinuousOn (fun t => fderiv ℝ (fun p => L p t) x) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    exact ((h.partialDerivative x a t ht).comp (f := fun t => (x,t)) t
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
  have d := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (o.mem_nhds a) (h.joint_on.of_le (by simp))
  rw [grad,d.fderiv,ContinuousLinearMap.intervalIntegral_apply v.intervalIntegrable]
  rfl

theorem entries (j : Fin n → I) :
    entry (fun y => ∫ t in (0:ℝ)..1, L y t) x j =
      ∫ t in (0:ℝ)..1, entry (fun y => L y t) x j := by
  induction n generalizing L with
  | zero => simp only [at_empty]
  | succ n ih =>
    let k := j (Fin.last n)
    have d : grad k (fun y => ∫ t in (0:ℝ)..1, L y t) =ᶠ[𝓝 x]
        fun z => ∫ t in (0:ℝ)..1, grad k (fun y => L y t) z := by
      filter_upwards [o.mem_nhds a] with z hz using h.component o hz k
    rw [at_last (h.smooth o a)]
    change entry (grad k _) x _ = _
    rw [entry,(d.iteratedFDeriv ℝ n).eq_of_nhds,← entry,ih (h.next k)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    exact (at_last ((h x a t ht).comp (f := fun y => (y,t)) x
      (contDiffAt_id.prodMk contDiffAt_const)) j).symm

end Joint

end KSVacuum.Hessian.Coordinates
