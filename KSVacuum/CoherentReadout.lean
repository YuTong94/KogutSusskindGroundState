import KSVacuum.SamplingDiagonal
import KSVacuum.EnergyTest

/-!
# Computing a predicate and uncomputing the readout

The projection onto the accepted records is diagonal. Compressing it
back through the readout isometry gives the *probability* of acceptance
on each energy, with the readout phases exactly cancelled.
-/

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace KSVacuum.Measurement
open Quadrature

abbrev Ket (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

structure Readout (ι α : Type) [Fintype α] where
  f : ι → α → ℂ
  unit : ∀ i, ∑ a, ‖f i a‖^2 = 1

namespace Readout

variable {ι α : Type} [Fintype ι] [Fintype α] (r : Readout ι α)

def law (i : ι) : Law α := ⟨fun a => ‖r.f i a‖^2,fun _ => sq_nonneg _,r.unit i⟩

def prepare : Ket ι →ₗ[ℂ] Ket (ι × α) where
  toFun v := WithLp.toLp 2 fun j => r.f j.1 j.2 * v j.1
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' _ _ := by ext; exact mul_left_comm _ _ _

theorem prepare_at (v : Ket ι) (i : ι) (a : α) :
    r.prepare v (i,a) = r.f i a * v i := rfl

theorem pair (v w : Ket ι) (i : ι) (a : α) :
    ⟪r.prepare v (i,a),r.prepare w (i,a)⟫_ℂ =
      ((r.law i).weight a:ℂ) * ⟪v i,w i⟫_ℂ := by
  rw [prepare_at,prepare_at,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right,
    ← mul_assoc,mul_comm _ (r.f i a),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem inner (v w : Ket ι) : ⟪r.prepare v,r.prepare w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [pair,← sum_mul,← Complex.ofReal_sum,Law.total,Complex.ofReal_one,one_mul]

def embed : Ket ι →ₗᵢ[ℂ] Ket (ι × α) := r.prepare.isometryOfInner r.inner

def mark (ι : Type) [Fintype ι] (P : α → Prop) : Ket (ι × α) →L[ℂ] Ket (ι × α) :=
  diagonal (fun j => if P j.2 then 1 else 0)

def filterBlock (P : α → Prop) : Ket ι →L[ℂ] Ket ι := sandwich r.embed (mark ι P)

theorem response (P : α → Prop) :
    r.filterBlock P = diagonal (fun i => ((r.law i).prob P:ℂ)) := by
  ext1 w
  apply ext_inner_left ℂ
  intro v
  rw [filterBlock,sandwich_right,PiLp.inner_apply,Fintype.sum_prod_type,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [diagonal_at,← smul_eq_mul,inner_smul_right,Law.prob_sum,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mark,diagonal_at]
  by_cases h : P a
  · simp only [ite_eq_left h,one_mul]
    exact r.pair v w i a
  · simp [h]

end Readout
end KSVacuum.Measurement
