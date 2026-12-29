import KSVacuum.MicroHeatDyadicBound
import KSVacuum.MicroHeatWeight

/-!
# Exact factorization of a field transition chain into independent link chains
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open TimeRing

variable {I : Type} [Fintype I] {V : LinkField I → ℝ} {a h : ℝ}
  (ha : 0 < a) (hh : 0 < h) (v : Continuous V) (p : ∀ Z, 0 ≤ V Z)
  (u : a*h ≤ 1)

def fieldTransition (ha : 0 < a) (hh : 0 < h) (v : Continuous V)
    (p : ∀ Z, 0 ≤ V Z) (u : a*h ≤ 1) : Transition (lawField I) where
  k := magneticStep a h V
  r := fun _ => √((upperRatio * heatScale (a*h))^Fintype.card I)
  meas := (magnetic_continuous ha hh v).measurable
  nonneg := fun _ => sqrt_nonneg _
  bound := fun P Q => ⟨(magnetic_range ha hh p u P Q).1,
    ((magnetic_range ha hh p u P Q).2.trans (free_upper (mul_pos ha hh) u P Q)).trans_eq
      (mul_self_sqrt (pow_nonneg
        (mul_nonneg upperRatio_pos.le (heatScale_pos (mul_pos ha hh)).le) _)).symm⟩
  finite := integrable_const _

def pathFactor (a h : ℝ) (V : LinkField I → ℝ) (P Q : LinkField I)
    {m : ℕ} (X : Paths (LinkField I) m) :=
  exp (-(h/a) * ((V P + V Q)/2 + ∑ j, V (X j)))

omit [Fintype I] in
theorem pathFactor_cons (a h : ℝ) (V : LinkField I → ℝ) (P Q Z : LinkField I)
    {m : ℕ} (X : Paths (LinkField I) m) :
    pathFactor a h V P Q (Fin.cons Z X) =
      exp (-(h/(2*a))*V P) * exp (-(h/(2*a))*V Z) * pathFactor a h V Z Q X := by
  rw [pathFactor,pathFactor,Fin.sum_univ_succ,← exp_add,← exp_add]
  simp only [Fin.cons_zero,Fin.cons_succ]
  congr 1
  ring

omit [Fintype I] in
include ha hh u in
theorem density_cons (P Q Z : LinkField I) {m : ℕ} (X : Paths (LinkField I) m) (i : I) :
    chainDensity (a*h) (P i) (Q i) (fun j => Fin.cons (α := fun _ => LinkField I) Z X j i) =
      oneLink (a*h) (P i) (Z i) * chainDensity (a*h) (Z i) (Q i) (fun j => X j i) := by
  have e : (fun j => Fin.cons (α := fun _ => LinkField I) Z X j i) =
      Fin.cons (α := fun _ => GroupQ) (Z i) (fun j => X j i) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [e]
  exact (heatTransition (mul_pos ha hh) u).chain_cons (P i) (Q i) (Z i) _

include ha hh v p u

theorem field_chain (P Q : LinkField I) {m : ℕ} (X : Paths (LinkField I) m) :
    (fieldTransition ha hh v p u).chain P Q X =
      pathFactor a h V P Q X * ∏ i, chainDensity (a*h) (P i) (Q i) (fun j => X j i) := by
  induction m generalizing P with
  | zero =>
    rw [Transition.chain_nil,pathFactor,univ_eq_empty,sum_empty,add_zero]
    have e (i : I) : chainDensity (a*h) (P i) (Q i) (fun j => X j i) =
        oneLink (a*h) (P i) (Q i) := (heatTransition (mul_pos ha hh) u).chain_nil _ _ _
    simp_rw [e]
    change magneticStep _ _ _ _ _ = _ * freeDensity (a*h) P Q
    rw [magneticStep,show -(h/a)*((V P + V Q)/2) = -(h/(2*a))*V P + -(h/(2*a))*V Q by ring,
      exp_add]
    ring
  | succ m ih =>
    rw [← Fin.cons_self_tail X,Transition.chain_cons,ih,pathFactor_cons]
    simp_rw [density_cons ha hh u]
    rw [prod_mul_distrib]
    change magneticStep a h V P (X 0) * _ = _
    unfold magneticStep freeDensity
    ring

end KSVacuum.Physical.PW.Micro
