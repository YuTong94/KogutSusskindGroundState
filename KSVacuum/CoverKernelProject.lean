import KSVacuum.CoverKernelDiagonal

/-!
# Exponential row bounds descend under a distance-decreasing projection
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}

theorem Rows.already_charged (h : Rows G α C A) : Rows G 0 C (charged G α A) := by
  refine ⟨le_rfl,h.pos,fun x => ?_⟩
  have e : charged G 0 (charged G α A) x = charged G α A x := by
    ext y
    rw [charged,zero_mul,exp_zero,one_mul,abs_of_nonneg ((h.total x).nonneg y)]
  rw [e]
  exact h.total x

namespace Period
variable [DecidableEq I] {q : Period X I} {F : Grid I}

def Contracts (q : Period X I) (G : Grid X) (F : Grid I) :=
  ∀ x y, F.d (q.project x) (q.project y) ≤ G.d x y

theorem Contracts.entry (p : q.Contracts G F) (h : Rows G α C A) (x : X) (j : I) :
    exp (α*F.d (q.project x) j) * |q.row A x j| ≤ q.row (charged G α A) x j := by
  let f (y : X) := if q.project y = j then charged G α A x y else 0
  have b : Mass f (q.row (charged G α A) x j) := by
    refine ⟨?_,q.masked h.already_charged x j,le_rfl⟩
    intro y
    unfold f
    split
    · exact (h.total x).nonneg y
    exact le_rfl
  rw [← abs_of_pos (exp_pos (α*F.d (q.project x) j)),← abs_mul,row,← tsum_mul_left]
  refine (b.dominates ?_).2
  intro y
  unfold f
  by_cases e : q.project y = j
  · rw [ite_eq_left e,ite_eq_left e,abs_mul,abs_of_pos (exp_pos _),← e]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (p x y) h.rate)) (abs_nonneg _)
  simp [e]

theorem Contracts.rows [Fintype I] (p : q.Contracts G F) (h : Rows G α C A) :
    F.Rows α C (q.matrix A) := by
  intro i
  have t := q.action h.already_charged (q.lift i) (fun _ => 1)
  simp only [mul_one] at t
  apply le_trans _ (t.trans_le (h.total (q.lift i)).bound)
  exact sum_le_sum fun j _ => by simpa only [q.section_eq,matrix_apply] using p.entry h (q.lift i) j

end Period

end KSVacuum.Hessian.Cover
