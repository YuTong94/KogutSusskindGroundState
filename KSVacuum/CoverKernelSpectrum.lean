import KSVacuum.CoverKernelFunctions

/-!
# Coercivity on finite supports passes to the spectrum of any Hermitian quotient
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {c V : ℝ} {k : ℕ}


namespace Coercive
variable (h : Coercive G α c C V k A)
include h

theorem shift {t : ℝ} (v : t < c) :
    Coercive G α (c-t) (C+|t|) V k (affine A unit 1 (-t)) := by
  refine ⟨h.rate,sub_pos.mpr v,h.volume,h.growth,?_,?_,?_⟩
  · simpa only [abs_one,one_mul,abs_neg,mul_one] using
      h.row.affine_rows (Rows.unit_rows G h.rate.le) 1 (-t)
  · have e : (fun x y => affine A unit 1 (-t) y x) =
        affine (fun x y => A y x) unit 1 (-t) := by
      ext x y
      simp [affine,unit,eq_comm]
    rw [e]
    simpa only [abs_one,one_mul,abs_neg,mul_one] using
      h.column.affine_rows (Rows.unit_rows G h.rate.le) 1 (-t)
  intro s
  rw [restrict_pencil]
  simpa only [one_mul,sub_eq_add_neg] using pencil_lower (h.lower s) zero_le_one (-t)

variable [Countable X] [Fintype I] [DecidableEq I] {q : Period X I}

theorem invertible (j : q.Compatible A) : (q.matrix A).det ≠ 0 := by
  obtain ⟨B,u,w,y⟩ := h.solve (a:=1) (b:=0) zero_le_one le_rfl (by simp)
  have a : affine A unit 1 0 = A := by ext; simp [affine]
  rw [a] at w y
  exact (q.inverse h.reduced u (j.inverse h.reduced u y) w).1

theorem shifted_det (j : q.Compatible A) {t : ℝ} (v : t < c) :
    (pencil (q.matrix A) 1 (-t)).det ≠ 0 := by
  rw [← q.pencil_matrix h.row]
  exact (h.shift v).invertible (j.affine_compatible q.compatible_unit h.row
    (Rows.unit_rows G h.rate.le) 1 (-t))

open Matrix _root_.Unitary

theorem gap_periodic (j : q.Compatible A) (p : (q.matrix A).IsHermitian) (i : I) :
    c ≤ p.eigenvalues i := by
  by_contra! v
  apply h.shifted_det j v
  have z : (∏ k, ((1:ℝ)*p.eigenvalues k + -p.eigenvalues i)) = 0 :=
    prod_eq_zero (mem_univ i) (by simp)
  rw [pencil_eval p,diagonal_eval,conjStarAlgAut_apply,det_mul,det_mul,det_diagonal,z,
    mul_zero,zero_mul]

theorem posDef (j : q.Compatible A) (p : (q.matrix A).IsHermitian) :
    (q.matrix A).PosDef :=
  p.posDef_iff_eigenvalues_pos.mpr (fun i => h.gap.trans_le (h.gap_periodic j p i))

end Coercive

end KSVacuum.Hessian.Cover
