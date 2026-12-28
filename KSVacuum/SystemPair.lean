import KSVacuum.SlabGraphNorm

/-!
# Pairing of the product space and self-adjointness of the saddle family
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

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

def bracket (v w : System N m) :=
  ⟪v.1,w.1⟫_ℂ + ⟪v.2.1,w.2.1⟫_ℂ + ⟪v.2.2,w.2.2⟫_ℂ

theorem bracket_symm (v w : System N m) : conj (bracket v w) = bracket w v := by
  simp only [bracket,map_add,inner_conj_symm]

theorem bracket_add (v u w : System N m) :
    bracket v (u+w) = bracket v u + bracket v w := by
  simp only [bracket,Prod.fst_add,Prod.snd_add,inner_add_right]
  ring

theorem bracket_smul (v w : System N m) (b : ℂ) :
    bracket v (b • w) = b * bracket v w := by
  simp only [bracket,Prod.smul_fst,Prod.smul_snd,inner_smul_right,mul_add]

theorem bracket_ext {v w : System N m} (e : ∀ z, bracket z v = bracket z w) : v = w := by
  apply Prod.ext
  · apply ext_inner_left ℂ
    intro a
    simpa [bracket] using e (a,0,0)
  apply Prod.ext
  · apply ext_inner_left ℂ
    intro a
    simpa [bracket] using e (0,a,0)
  apply ext_inner_left ℂ
  intro a
  simpa [bracket] using e (0,0,a)

theorem saddle_pair (v w : System N m) :
    bracket v (saddle g f D c t N m w) =
      ⟪A k D c t N v.1,A k D c t N w.1⟫_ℂ +
      ⟪residual g f D v.1 v.2.2,residual g f D w.1 w.2.2⟫_ℂ +
      ⟪L g f N m v.1,w.2.1⟫_ℂ + ⟪v.2.1,L g f N m w.1⟫_ℂ := by
  change ⟪v.1,row g f D c t w.1 w.2.1 w.2.2⟫_ℂ + ⟪v.2.1,L g f N m w.1⟫_ℂ +
    ⟪v.2.2,-M g f N m (residual g f D w.1 w.2.2)⟫_ℂ = _
  rw [row_pair,inner_neg_right]
  have e : ⟪residual g f D v.1 v.2.2,residual g f D w.1 w.2.2⟫_ℂ =
      ⟪adjoint (G k D N) v.1,residual g f D w.1 w.2.2⟫_ℂ -
      ⟪v.2.2,M g f N m (residual g f D w.1 w.2.2)⟫_ℂ := by
    conv_lhs => lhs; unfold residual
    rw [inner_sub_left,adjoint_inner_left (M g f N m)]
  rw [e]
  ring

theorem saddle_symm (v w : System N m) :
    bracket v (saddle g f D c t N m w) = bracket (saddle g f D c t N m v) w := by
  rw [← bracket_symm w]
  simp only [saddle_pair,map_add,inner_conj_symm]
  ring

end KSVacuum.Uneven.Slab
