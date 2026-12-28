import KSVacuum.SlabWeighting

/-!
# Weighted penalty and linear constraints at arbitrary time frequency
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {w : Weighting N m} (r : w.Slow g f ε) (e : Tolerance c ε δ)

theorem W_size (x : System N m) : W k D c t x.1 ≤ size k D c t x := by
  unfold size
  linarith [norm_nonneg x.2.1,norm_nonneg x.2.2]

include r e

theorem penalty_delta (x : System N m) :
    ‖w.point.up (residual g f D (w.field.down x.1) (w.scalar.down x.2.2)) -
      residual g f D x.1 x.2.2‖ ≤ δ * (3*size k D c t x) := by
  apply (r.penalty e.nonneg x).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [e.nonneg,e.id]) (size_nonneg _)

include h p' in
theorem penalty_change (x y : System N m) :
    ‖⟪residual g f D (w.up x).1 (w.up x).2.2,
        residual g f D (w.down y).1 (w.down y).2.2⟫_ℂ -
      ⟪residual g f D x.1 x.2.2,residual g f D y.1 y.2.2⟫_ℂ‖ ≤
      27*δ*size k D c t x*size k D c t y := by
  have k := paired_changes (e.nonneg.trans e.id) e.unit (penalty_part h p' x)
    (penalty_part h p' y) (penalty_delta (D := D) (c := c) (t := t) r.flip e x)
    (penalty_delta (D := D) (c := c) (t := t) r e y)
  rw [← w.point.flip.dual
    (residual g f D (w.up x).1 (w.up x).2.2)
    (residual g f D (w.down y).1 (w.down y).2.2)]
  exact k.trans_eq (by ring)

theorem block_change (x y : System N m) :
    ‖⟪(w.up x).2.1,L g f N m (w.down y).1⟫_ℂ - ⟪x.2.1,L g f N m y.1⟫_ℂ‖ ≤
      δ*size k D c t x*size k D c t y := by
  rw [Weighting.up,Weighting.down,w.link.move,← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  have a := (bound_parts (k := k) (D := D) (c := c) (t := t) x).2.1
  have b := (bound_parts (k := k) (D := D) (c := c) (t := t) y).1
  have k' := (r.block.1 y.1).trans (mul_le_mul e.id b (norm_nonneg _) (e.nonneg.trans e.id))
  exact (mul_le_mul a k' (norm_nonneg _) (size_nonneg _)).trans_eq (by ring)

theorem block_change' (x y : System N m) :
    ‖⟪L g f N m (w.up x).1,(w.down y).2.1⟫_ℂ - ⟪L g f N m x.1,y.2.1⟫_ℂ‖ ≤
      δ*size k D c t x*size k D c t y := by
  rw [← RCLike.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  exact (block_change (D := D) (t := t) r.flip e y x).trans_eq (by ring)

end KSVacuum.Uneven.Slab
