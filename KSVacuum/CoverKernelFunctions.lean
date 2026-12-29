import KSVacuum.CoverKernelCoercive

/-!
# The same cover logarithm, square root and inverse root for every compatible period
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open scoped MatrixOrder
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable [Countable X] {c V : ℝ} {k : ℕ}

namespace Coercive
variable (h : Coercive G α c C V k A)
include h

theorem logarithm_exists :
    ∃ L, Rows G (decay α c C/2) ((C+1) * bill V α c C k) L ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (q : Period X I), q.Compatible A →
      (q.matrix A).PosDef → q.matrix L = cfc log (q.matrix A) ∧
      ∀ P, q.Separated G P →
        |log (q.matrix A).det - q.fundamental L| ≤
          Fintype.card I * (exp (-(decay α c C/2)*P) * ((C+1) * bill V α c C k)) := by
  obtain ⟨K,b,r⟩ := h.path segment
  have a := h.reduced.affine_rows (Rows.unit_rows G h.reduced.rate) 1 (-1)
  simp only [abs_neg,abs_one,one_mul] at a
  refine ⟨logarithm A K,a.product b.averaged,?_⟩
  intro I _ _ q j p
  exact ⟨(r I q j).log_matrix h.reduced p,fun _ s => (r I q j).log_trace_bound h.reduced p s⟩

theorem roots_exist :
    ∃ R S, Rows G (decay α c C/2) (inverseMass (bill V α c C k)) R ∧
      Rows G (decay α c C/2) (C * inverseMass (bill V α c C k)) S ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (q : Period X I), q.Compatible A →
      (q.matrix A).PosDef → q.matrix R = (CFC.sqrt (q.matrix A))⁻¹ ∧
        q.matrix S = CFC.sqrt (q.matrix A) := by
  obtain ⟨K,b,r⟩ := h.path first_path
  obtain ⟨U,d,t⟩ := h.path second_path
  have v := b.averaged.affine_rows d.averaged (2/π) (2/π)
  rw [abs_of_pos (by positivity : (0:ℝ) < 2/π)] at v
  refine ⟨inverseRoot K U,principal A K U,v,h.reduced.product v,?_⟩
  intro I _ _ q j p
  exact ⟨inverse_root_matrix (r I q j) (t I q j) h.reduced p,
    principal_matrix (r I q j) (t I q j) h.reduced p⟩

end Coercive

end KSVacuum.Hessian.Cover
