import KSVacuum.WeakGaussianLocalized
import KSVacuum.WeakGaussianRelabel

/-!
# The pulled-back child field for one color and cell
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

open Uneven.Slab.Elliptic.Exhaustion
open Energy.Flow
variable {k : ℕ} {L : Type} {g f : Uneven.AxisMap k}
  {c γ C R A W : ℝ} {D : Responses g f c}
  {roots : L → Energy.Lattice} {U : Index → I × ℤ → ℝ}

/-- Relative to a root in one time cell, the same finite slot map is
evaluated on translates of the winding continuation. -/
def contribution (U : Index → I × ℤ → ℝ) (y : I → ℤ → J → ℝ) (s : ℤ) (a : J)
    (p : Index) (b : I × ℤ) := U p b * y b.1 (s+b.2) a

def field (U : Index → I × ℤ → ℝ) (y : I → ℤ → J → ℝ) (s : ℤ) (a : J) : Index → ℂ :=
  fun p => ((∑' b, contribution U y s a p b : ℝ) : ℂ)

variable [Fintype I] [Fintype J] [DecidableEq J] {T : ℕ}
  (h : 0 < T) (O : Rotation J) (z : Space I T × J → ℝ)

theorem Stencil.field_bounded (u : Stencil roots U A R) (s : ℤ) (a : J) :
    BoundedData (field U (continuation h O z) s a) := by
  refine ⟨cap z*A,mul_nonneg (cap_nonneg z) u.nonneg,fun v => ?_⟩
  rw [field,Complex.norm_real,Real.norm_eq_abs]
  refine (((u.rows v).scale (cap_nonneg z)).dominates ?_).2
  intro b
  rw [contribution,abs_mul,mul_comm (cap z)]
  exact mul_le_mul_of_nonneg_left (continuation_le h O z _ _ _) (abs_nonneg _)

def reorder (L I : Type) :
    (L × (Index × Index) × (I × ℤ) × (I × ℤ)) ≃ Atom L I where
  toFun w := (w.2.1,(w.1,w.2.2.1),w.2.2.2)
  invFun z := (z.2.1.1,z.1,z.2.1.2,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem contracted (D : Responses g f c) (roots : L → Energy.Lattice)
    (U : Index → I × ℤ → ℝ) (y : I → ℤ → J → ℝ) (s : ℤ) (a : J) (v : L)
    (p : Index × Index) (b d : I × ℤ) :
    occurrence (terms D roots U) y s a (reorder L I (v,p,b,d)) =
    2 * response D roots p v * (contribution U y s a (link roots p.1 v) b *
      contribution U y s a (link roots p.2 v) d) := by
  simp only [occurrence,terms,reorder,Equiv.coe_fn_mk,contribution]
  ring

end Cells

end KSVacuum.Weak.Gaussian
