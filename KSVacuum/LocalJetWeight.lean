import KSVacuum.LocalJetExtensive

/-!
# Sharing exponential decay between a fixed direction and the other labels
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)

omit [Fintype I] in
theorem attenuate_pos (G : Grid I) (α : ℝ) (i j : I) : 0 < attenuate G α i j :=
  exp_pos _

omit [Fintype I] in
theorem attenuate_le (G : Grid I) (e : 0 ≤ α) (i j : I) : attenuate G α i j ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e) (G.nonneg _ _))

omit [Fintype I] in
theorem attenuate_symm (G : Grid I) (α : ℝ) (i j : I) :
    attenuate G α i j = attenuate G α j i := by rw [attenuate,attenuate,G.flip]

namespace Test

theorem weaken (h : Test x n (attenuate G α i) B f)
    (e : β ≤ α) (l : r ≤ n) (b : B ≤ C) : Test x r (attenuate G β i) C f :=
  ⟨h.smooth,h.pos.trans b,fun _ hr j => (h.bound _ (hr.trans l) j).trans b,
    fun _ hr j a => (h.leg _ (hr.trans l) j a).trans
      (mul_le_mul b (attenuate_mono G e _ _) (exp_pos _).le (h.pos.trans b))⟩

theorem move (h : Test x n (attenuate G α j) B f) (e : 0 ≤ α) (i : I) :
    Test x n (attenuate G α i) (B*exp (α*G.d i j)) f := by
  have a := h.pos
  refine ⟨h.smooth,by positivity,fun r b u => (h.bound r b u).trans
    (le_mul_of_one_le_right a (one_le_exp_iff.mpr (mul_nonneg e (G.nonneg ..)))),?_⟩
  intro r b u k
  apply (h.leg r b u k).trans
  rw [mul_assoc,attenuate,attenuate,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left (G.tri i j (u k)) e])) a

theorem separate (h : Test x (n+1) (attenuate G α i) B f) (j : I) :
    Test x n (attenuate G (α/2) i) (B*attenuate G (α/2) i j) (grad j f) := by
  have a := h.pos
  have v := h.charged j
  have u := h.derivative j
  refine ⟨v.smooth,mul_nonneg a (exp_pos _).le,?_,?_⟩
  · intro r e l
    rcases le_total α 0 with b|b
    · exact (u.bound r e l).trans (le_mul_of_one_le_right a (one_le_exp_iff.mpr
        (mul_nonneg (by linarith) (G.nonneg ..))))
    exact (v.bound r e l).trans (mul_le_mul_of_nonneg_left (attenuate_mono G (half_le_self b) _ _) a)
  intro r e l b
  rw [mul_assoc,attenuate,attenuate,← exp_add]
  rcases le_total (-α*G.d i j) (-α*G.d i (l b)) with k|k
  · exact (v.bound r e l).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) a)
  exact (u.leg r e l b).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) a)

end Test

end KSVacuum.Hessian.Coordinates
