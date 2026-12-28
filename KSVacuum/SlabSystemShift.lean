import KSVacuum.SlabPenaltyChange

/-!
# Relative form error for the full unequal-grid saddle system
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

theorem add_four {x y z u x' y' z' u' : ℂ} {A B C D : ℝ}
    (a : ‖x-y‖ ≤ A) (b : ‖z-u‖ ≤ B) (c : ‖x'-y'‖ ≤ C) (d : ‖z'-u'‖ ≤ D) :
    ‖(x+z+x'+z')-(y+u+y'+u')‖ ≤ A+B+C+D := by
  rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add a b)) c)) d)

include h p' a r e in
theorem saddle_change (x y : System N m) :
    ‖bracket (w.up x) (saddle g f D c t N m (w.down y)) -
      bracket x (saddle g f D c t N m y)‖ ≤ 42*δ*size k D c t x*size k D c t y := by
  rw [saddle_pair,saddle_pair]
  have q := energy_change a r.aligned (r.gradient 0) e x.1 y.1
  have b := e.nonneg.trans e.id
  have u := q.trans (mul_le_mul (mul_le_mul_of_nonneg_left (W_size x)
    (by positivity : 0 ≤ 13*δ)) (W_size y) (W_pos _) (mul_nonneg (by positivity)
      (size_nonneg _)))
  exact (add_four u (penalty_change h p' (D := D) (t := t) r e x y)
    (block_change' (D := D) (t := t) r e x y)
    (block_change (D := D) (t := t) r e x y)).trans_eq (by ring)

theorem inverseBound_nonneg (B : ℝ) : 0 ≤ inverseBound B := by
  have := C_nonneg B
  unfold inverseBound
  positivity

def tested (k : ℕ) (D : ℂ) (c t X : ℝ) (v : System N m) :=
  ∀ z, ‖bracket z v‖ ≤ X * size k D c t z

include h p' a in
theorem tested_estimate {X : ℝ} (hx : 0 ≤ X) (y : System N m)
    (s : tested k D c t X (saddle g f D c t N m y)) :
    size k D c t y ≤ 3 * inverseBound B * X := by
  let J := saddle g f D c t N m y
  have b : ‖J.2.1‖ ≤ X := by
    apply cancel_square hx
    rw [← norm_self,mul_comm]
    simpa [J,size,W,bracket] using s (0,J.2.1,0)
  have u : ‖J.2.2‖ ≤ X := by
    apply cancel_square hx
    rw [← norm_self,mul_comm]
    simpa [J,size,W,bracket] using s (0,0,J.2.2)
  have j : dual k D c t X J.1 := by
    intro z
    rw [mul_comm]
    simpa [J,size,bracket] using s (z,0,0)
  apply (estimate h p' a hx (Y := y.1) (l := y.2.1) (u := y.2.2) j).trans
  change inverseBound B * (X+‖J.2.1‖+‖J.2.2‖) ≤ _
  linarith only [mul_le_mul_of_nonneg_left b (inverseBound_nonneg B),
    mul_le_mul_of_nonneg_left u (inverseBound_nonneg B)]

end KSVacuum.Uneven.Slab
