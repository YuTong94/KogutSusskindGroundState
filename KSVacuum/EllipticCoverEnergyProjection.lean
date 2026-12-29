import KSVacuum.EllipticCoverEnergyReal

/-!
# Discarding imaginary parts cannot increase the minimized microscopic action
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G : Type} [AddCommGroup G] (e : Frame G) (k : ℕ) {c : ℝ}
    {u v : Signal G 2} {X Y : VectorField G 2} (hc : 0 < c)
variable [Fintype G]

def realField {G : Type} [Fintype G] (X : VectorField G 2) : VectorField G 2 :=
  fun a => ⟨fun v => ((X a v).re:ℂ),Memℓp.of_summable (expo 2) (hasSum_fintype _).summable⟩

omit [AddCommGroup G] in
theorem realField_at (X : VectorField G 2) (i : Fin 3) (v : G) :
    realField X i v = ((X i v).re:ℂ) := rfl

omit [AddCommGroup G] in
theorem real_work (r : ∀ i, RealSignal (Y i)) :
    (work (X-realField X) Y).re = 0 := by
  simp only [work,lp.inner_eq_tsum,tsum_fintype,Complex.re_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun z _ => ?_
  simp [RCLike.inner_apply,realField_at,Complex.mul_re,r i z]

include hc in
theorem action_real (X : VectorField G 2) :
    action e k c (realField X) ≤ action e k c X := by
  let A := realField X
  have r : ∀ i, RealSignal (A i) := fun i z => Complex.ofReal_im _
  have v : (work (X-A) (operator e k c A)).re = 0 := real_work (operator_real e k hc r)
  have w : (work A (operator e k c (X-A))).re = 0 := by
    rwa [← symmetric e k hc,Complex.conj_re]
  rw [work_sub,Complex.sub_re] at v
  rw [operator_sub,work_sub_right,Complex.sub_re] at w
  have p := action_nonneg e k hc (X-A)
  rw [action,operator_sub,work_sub,work_sub_right,work_sub_right] at p
  simp only [Complex.sub_re] at p
  change action e k c A ≤ _
  rw [action,action]
  linarith only [v,w,p]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
