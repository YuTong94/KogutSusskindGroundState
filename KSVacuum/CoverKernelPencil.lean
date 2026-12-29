import KSVacuum.CoverKernelIdentity
import KSVacuum.PencilLower

/-!
# Periodization of affine pencils and their inverse kernels
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}

theorem Mass.add {f g : X → ℝ} (h : Mass f C) (k : Mass g D) :
    Mass (fun x => f x + g x) (C+D) := by
  refine ⟨fun x => add_nonneg (h.nonneg x) (k.nonneg x),h.summable.add k.summable,?_⟩
  rw [h.summable.tsum_add k.summable]
  exact add_le_add h.bound k.bound

def affine (A B : X → X → ℝ) (a b : ℝ) (x y : X) := a*A x y + b*B x y

theorem Rows.affine_rows (h : Rows G α C A) (k : Rows G α D B) (a b : ℝ) :
    Rows G α (|a| * C + |b| * D) (affine A B a b) := by
  refine ⟨h.rate,add_nonneg (mul_nonneg (abs_nonneg _) h.pos)
    (mul_nonneg (abs_nonneg _) k.pos),fun x => ?_⟩
  have u := ((h.total x).scale (abs_nonneg a)).add ((k.total x).scale (abs_nonneg b))
  apply u.mono (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _))
  intro y
  simp only [charged,affine]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le).trans
  rw [abs_mul,abs_mul]
  exact le_of_eq (by ring)

namespace Period
variable [DecidableEq I] (q : Period X I)

theorem affine_matrix (h : Rows G α C A) (k : Rows G α D B) (a b : ℝ) :
    q.matrix (affine A B a b) = a • q.matrix A + b • q.matrix B := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,matrix_apply]
  have u := (q.masked h (q.lift i) j).mul_left a
  have v := (q.masked k (q.lift i) j).mul_left b
  rw [row,row,row,← tsum_mul_left,← tsum_mul_left,← u.tsum_add v]
  apply tsum_congr
  intro y
  by_cases e : q.project y = j <;> simp [affine,e]

theorem pencil_matrix (h : Rows G α C A) (a b : ℝ) :
    q.matrix (affine A unit a b) = pencil (q.matrix A) a b := by
  rw [q.affine_matrix h (Rows.unit_rows G h.rate),q.unit_matrix,pencil]

variable [Fintype I]

theorem resolvent (h : Rows G α C A) (k : Rows G α D B) (l : q.Compatible B)
    {a b : ℝ} (r : comp (affine A unit a b) B = unit) :
    (pencil (q.matrix A) a b).det ≠ 0 ∧ (pencil (q.matrix A) a b)⁻¹ = q.matrix B := by
  rw [← q.pencil_matrix h]
  exact q.inverse (h.affine_rows (Rows.unit_rows G h.rate) _ _) k l r

theorem resolvent_diagonal (h : Rows G α C A) (k : Rows G α D B) (l : q.Compatible B)
    {a b : ℝ} (r : comp (affine A unit a b) B = unit) (s : q.Separated G P) (i : I) :
    |(pencil (q.matrix A) a b)⁻¹ i i - B (q.lift i) (q.lift i)| ≤ exp (-α*P) * D := by
  rw [(q.resolvent h k l r).2]
  exact q.diagonal_bound k s i

end Period

end KSVacuum.Hessian.Cover
