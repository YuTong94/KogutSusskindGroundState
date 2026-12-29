import KSVacuum.RegularUpperHolderSingular

/-!
# Trace factors for a marked strip and an unmarked single step
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

open CircleLog (cx cx_star cx_apply)
variable {A B X : Matrix I I ℝ} {t b : ℝ}

def markedMass (X : Matrix I I ℝ) (m : ℕ) := ((X * Xᵀ)^m).trace

theorem marked_flip (X : Matrix I I ℝ) (m : ℕ) : markedMass Xᵀ m = markedMass X m := by
  rw [markedMass,markedMass,transpose_transpose,trace_mul_pow_comm Xᵀ]

theorem marked_spectrum (X : Matrix I I ℝ) (m : ℕ) :
    markedMass X m = ((star X * X)^m).trace := by
  rw [markedMass,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
    trace_mul_pow_comm]

theorem marked_nonneg (X : Matrix I I ℝ) (m : ℕ) : 0 ≤ markedMass X m := by
  rw [marked_spectrum]
  exact ((posSemidef_conjTranspose_mul_self X).pow m).trace_nonneg

theorem marked_factor (X : Matrix I I ℝ) (m : ℕ) [NeZero m] {p : ℝ}
    (g : ((2*m:ℕ):ℝ) ≤ p) :
    Factor (cx X) (1/p) ((markedMass X m) ^ (1/((2*m:ℕ):ℝ))) := by
  obtain ⟨U,V,x,a,u,v,e,d⟩ := singular_basis X
  have h := diag_compare x a (Nat.cast_pos.mpr (NeZero.pos (2*m))) g
  rw [← cx_diag] at h
  have f := h.real_around u v
  rw [← e] at f
  rw [marked_spectrum,d]
  simpa only [rpow_natCast] using f

theorem positive_factor (h : A.PosSemidef) (L : ℕ) [NeZero L] :
    Factor (cx A) (1/(L:ℝ)) ((A ^ L).trace ^ (1/(L:ℝ))) := by
  obtain ⟨U,x,a,e,d⟩ := positive_basis h
  have f := diag_holder x a (Nat.cast_pos.mpr (NeZero.pos L))
  rw [← cx_diag] at f
  have v : ‖cx (star U.val)‖ ≤ 1 := by
    apply cx_orthogonal
    rw [star_star,Unitary.mul_star_self_of_mem U.prop]
  have k := f.real_around (cx_orthogonal (Unitary.coe_star_mul_self U)) v
  rw [← e] at k
  rw [d]
  simpa only [rpow_natCast] using k

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
