import KSVacuum.HessianFunctions
import KSVacuum.MorsePencil

/-!
# Intertwining the finite matrix functions with duplication of coordinates
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Matrix intervalIntegral
open scoped MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J]
variable {p : J → I} {A B : Mat I} {H K : Mat J} {U : ℝ → Mat I} {V : ℝ → Mat J}


def Intertwines (p : J → I) (A : Mat I) (H : Mat J) :=
  ∀ x : I → ℝ, H *ᵥ (x ∘ p) = (A *ᵥ x) ∘ p

namespace Intertwines

theorem add (h : Intertwines p A H) (k : Intertwines p B K) :
    Intertwines p (A+B) (H+K) := by
  intro x
  rw [add_mulVec,add_mulVec,h x,k x]
  rfl

theorem smul (h : Intertwines p A H) (a : ℝ) : Intertwines p (a • A) (a • H) := by
  intro x
  rw [smul_mulVec,smul_mulVec,h x]
  rfl

theorem mul (h : Intertwines p A H) (k : Intertwines p B K) :
    Intertwines p (A*B) (H*K) := by
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,k x,h]

theorem applied_integral (u : Regular U) (x : I → ℝ) (i : I) :
    (Hessian.integral U *ᵥ x) i = ∫ t in (0:ℝ)..1, (U t *ᵥ x) i := by
  have m (k : I) (_ : k ∈ (univ : Finset I)) :
      IntervalIntegrable (fun t => U t i k * x k) MeasureTheory.volume 0 1 :=
    (u i k).intervalIntegrable.mul_const _
  simp only [Matrix.mulVec,dotProduct,Hessian.integral,Matrix.of_apply,
    integral_finsetSum m,integral_mul_const]

theorem integrate (u : Regular U) (v : Regular V)
    (e : ∀ t ∈ Set.Icc (0:ℝ) 1, Intertwines p (U t) (V t)) :
    Intertwines p (Hessian.integral U) (Hessian.integral V) := by
  intro x
  funext j
  rw [Function.comp_apply,applied_integral u,applied_integral v]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun t ht => congrFun (e t ht x) j

variable [DecidableEq I] [DecidableEq J]

theorem identity : Intertwines p 1 1 := fun x => by rw [one_mulVec,one_mulVec]

theorem inverse (h : Intertwines p A H) (a : A.det ≠ 0) (b : H.det ≠ 0) :
    Intertwines p A⁻¹ H⁻¹ := by
  intro x
  have z := congrArg (H⁻¹ *ᵥ ·) (h (A⁻¹ *ᵥ x))
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr b),one_mulVec,
    mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a),one_mulVec] at z
  exact z.symm

theorem average {f g : ℝ → ℝ} (h : Intertwines p A H) (a : A.PosDef) (b : H.PosDef)
    (t : Path f g) :
    Intertwines p (a.isHermitian.cfc (Hessian.average f g))
      (b.isHermitian.cfc (Hessian.average f g)) := by
  rw [t.eval a,t.eval b]
  apply integrate (t.regular a) (t.regular b)
  intro s hs
  obtain ⟨u,v,w⟩ := t.positive s hs
  exact ((h.smul (f s)).add (identity.smul (g s))).inverse
    (pencil_nonsingular a u v w) (pencil_nonsingular b u v w)

theorem inverse_root (h : Intertwines p A H) (a : A.PosDef) (b : H.PosDef) :
    Intertwines p (CFC.sqrt A)⁻¹ (CFC.sqrt H)⁻¹ := by
  rw [root_expansion a,root_expansion b]
  exact ((h.average a b first_path).add (h.average a b second_path)).smul _

theorem root (h : Intertwines p A H) (a : A.PosDef) (b : H.PosDef) :
    Intertwines p (CFC.sqrt A) (CFC.sqrt H) := by
  rw [root_product a,root_product b]
  exact h.mul (h.inverse_root a b)

end Intertwines

end KSVacuum.Hessian.Cover
