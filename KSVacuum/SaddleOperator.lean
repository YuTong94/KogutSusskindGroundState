import KSVacuum.ProjectedCoercivity

/-!
# The full complex saddle system on a periodic grid

A is a factor of the oscillator energy. Eliminating the last variable
leaves precisely the projected penalty in ProjectedCoercivity.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

abbrev System (N m : ℕ) := Fields N × Fields m × Nodes m

def row (g f : AxisMap k) (D : ℂ) (c t : ℝ) (Y : Fields N) (l : Fields m) (u : Nodes m) :=
  adjoint (A k D c t N) (A k D c t N Y) +
  G k D N (residual g f D Y u) + adjoint (L g f N m) l

def saddle (g f : AxisMap k) (D : ℂ) (c t : ℝ) (N m : ℕ) [NeZero N] [NeZero m] :
    System N m →ₗ[ℂ] System N m where
  toFun v := (row g f D c t v.1 v.2.1 v.2.2,L g f N m v.1,
    -(M g f N m (residual g f D v.1 v.2.2)))
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,row,residual,map_add,map_sub,Prod.mk_add_mk,
      Prod.mk.injEq]
    exact ⟨by abel,trivial,by abel⟩
  map_smul' b u := by
    simp only [Prod.smul_fst,Prod.smul_snd,row,residual,map_smul,map_sub,Prod.smul_mk,
      RingHom.id_apply,smul_add,smul_sub,smul_neg]

def dual (k : ℕ) (D : ℂ) (c t X : ℝ) (x : Fields N) : Prop :=
  ∀ v : Fields N, ‖⟪v,x⟫_ℂ‖ ≤ W k D c t v * X

theorem dual_zero : dual k D c t 0 (0 : Fields N) := by
  intro v
  simp

theorem dual_norm (x : Fields N) : dual k D c t ‖x‖ x := by
  intro v
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold W
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem row_pair (Y Z : Fields N) (l : Fields m) (u : Nodes m) :
    ⟪Z,row g f D c t Y l u⟫_ℂ =
      ⟪A k D c t N Z,A k D c t N Y⟫_ℂ +
      ⟪adjoint (G k D N) Z,residual g f D Y u⟫_ℂ + ⟪L g f N m Z,l⟫_ℂ := by
  rw [row,inner_add_right,inner_add_right,adjoint_inner_right,adjoint_inner_right,
    adjoint_inner_left]

end KSVacuum.Uneven.Slab
