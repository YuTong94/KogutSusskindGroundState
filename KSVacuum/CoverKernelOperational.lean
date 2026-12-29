import KSVacuum.CoverKernelFunctions

/-!
# The cover functional calculus on periodic input vectors
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open scoped MatrixOrder
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {c V : ℝ} {k : ℕ}


variable [Countable X]

namespace Coercive
variable (h : Coercive G α c C V k A)
include h

theorem inverse_roots :
    ∃ R, Rows G (decay α c C/2) (inverseMass (bill V α c C k)) R ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (q : Period X I), q.Compatible A →
        q.Compatible R ∧ q.Compatible (comp A R) ∧
        ((q.matrix A).PosDef → q.matrix R = (CFC.sqrt (q.matrix A))⁻¹ ∧
          q.matrix (comp A R) = CFC.sqrt (q.matrix A)) := by
  obtain ⟨K,b,r⟩ := h.path first_path
  obtain ⟨U,d,t⟩ := h.path second_path
  have v := b.averaged.affine_rows d.averaged (2/π) (2/π)
  rw [abs_of_pos (by positivity : (0:ℝ) < 2/π)] at v
  refine ⟨inverseRoot K U,v,?_⟩
  intro I _ _ q j
  have w := inverse_compatible (r I q j) (t I q j)
  exact ⟨w,Period.Compatible.product h.reduced v j w,
    fun p => ⟨inverse_root_matrix (r I q j) (t I q j) h.reduced p,
      principal_matrix (r I q j) (t I q j) h.reduced p⟩⟩

theorem logs :
    ∃ L, Rows G (decay α c C/2) ((C+1)*bill V α c C k) L ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (q : Period X I), q.Compatible A →
        q.Compatible L ∧ ((q.matrix A).PosDef → q.matrix L = cfc log (q.matrix A)) := by
  obtain ⟨K,b,r⟩ := h.path segment
  have a := h.reduced.affine_rows (Rows.unit_rows G h.reduced.rate) 1 (-1)
  simp only [abs_neg,abs_one,one_mul] at a
  refine ⟨logarithm A K,a.product b.averaged,?_⟩
  intro I _ _ q j
  have w := j.affine_compatible q.compatible_unit h.reduced
    (Rows.unit_rows G h.reduced.rate) 1 (-1)
  exact ⟨Period.Compatible.product a b.averaged w
    (b.compatible_integral q (r I q j).compatible),(r I q j).log_matrix h.reduced⟩

end Coercive

end KSVacuum.Hessian.Cover
