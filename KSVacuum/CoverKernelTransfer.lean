import KSVacuum.CoverKernelDifference

/-!
# A periodic cover operator passes compatibility to its inverse
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Matrix
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {K U : ℝ → X → X → ℝ} {f g : ℝ → ℝ}
variable [DecidableEq I] {q : Period X I}

namespace Period

theorem compatible_unit (q : Period X I) : q.Compatible unit := by
  intro x j
  rw [q.unit_matrix,row,tsum_eq_single x]
  · simp only [unit,ite_true,Matrix.one_apply]
  intro y hy
  simp [unit,hy]

variable [Fintype I]

theorem push_row (a : Rows G α C A) (b : Rows G α D B)
    (h : q.Compatible A) (x : X) :
    q.row B x ᵥ* q.matrix A = q.row (comp B A) x := by
  ext j
  rw [q.row_product b a]
  exact (q.action b x (fun k => q.matrix A k j)).trans
    (tsum_congr (fun y => congrArg (B x y * ·) (h y j).symm))

theorem Compatible.inverse (h : q.Compatible A) (a : Rows G α C A)
    (b : Rows G α D B) (l : comp B A = unit) : q.Compatible B := by
  have u : q.matrix B * q.matrix A = 1 := by
    rw [← q.product b a h,l,q.unit_matrix]
  have v : q.matrix A * q.matrix B = 1 := mul_eq_one_comm.mp u
  intro x j
  have t : q.row B x ᵥ* q.matrix A = q.row B (q.lift (q.project x)) ᵥ* q.matrix A := by
    rw [push_row a b h,push_row a b h,l]
    ext i
    rw [q.compatible_unit x i,q.compatible_unit (q.lift (q.project x)) i,q.section_eq]
  have y := congrArg (fun w => w ᵥ* q.matrix B) t
  simp only [vecMul_vecMul,v,vecMul_one] at y
  exact congrFun y j

end Period

variable [Fintype I]

theorem Resolves.of_inverse (h : Rows G α C A) (c : q.Compatible A)
    (k : ∀ t ∈ Set.Icc (0:ℝ) 1, Rows G α D (K t)) (r : Path f g)
    (m : ∀ t ∈ Set.Icc (0:ℝ) 1, comp (K t) (affine A unit (f t) (g t)) = unit)
    (n : ∀ t ∈ Set.Icc (0:ℝ) 1, comp (affine A unit (f t) (g t)) (K t) = unit) :
    Resolves q G α D A f g K := by
  refine ⟨⟨k,fun x y => (continuous_pencil h k r m n x y).intervalIntegrable⟩,?_,n⟩
  intro t ht
  have w := Rows.unit_rows G h.rate
  exact (c.affine_compatible q.compatible_unit h w (f t) (g t)).inverse
    (h.affine_rows w _ _) (k t ht) (m t ht)

end KSVacuum.Hessian.Cover
