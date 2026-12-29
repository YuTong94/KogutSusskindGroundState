import KSVacuum.VarianceRootLabelledAlgebra

/-!
# A common weight for two rooted factors with one shared position
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {w : I → ℝ} {K : ℝ} (p : 0 < β) (l : β < α)

structure LegWeight (w : I → ℝ) (c : A → I) (n : ℕ) (B : ℝ)
    (x : A → ℝ) (M : Set I) (f : (A → ℝ) → ℝ) : Prop where
  test : Test x n (fun a => w (c a)) B f
  pin : ∀ j ∈ M, Test x n (fun _ => 1) (B*w j) f

namespace LegWeight

theorem product (h : LegWeight w c n B x M f) (b : LegWeight w c n C x N g) :
    LegWeight w c n (2^n*B*C) x (M ∪ N) (fun y => f y*g y) := by
  refine ⟨h.test.product b.test,?_⟩
  rintro k (hk|hk)
  · rw [show 2^n*B*C*w k = 2^n*(B*w k)*C by ring]
    exact (h.pin k hk).product b.test.plain
  rw [mul_assoc (2^n*B)]
  exact h.test.plain.product (b.pin k hk)

theorem normalize (d : 1 ≤ D)
    (h : LegWeight (fun j => D * attenuate G α i j) c n B x M f) :
    Labelled G c α n (B*D) x i M f := by
  have v := le_mul_of_one_le_right h.test.pos d
  refine ⟨⟨h.test.smooth,h.test.pos.trans v,fun _ e u => (h.test.bound _ e u).trans v,?_⟩,?_⟩
  · intro r e u a
    rw [mul_assoc]
    exact h.test.leg r e u a
  intro j hj
  rw [mul_assoc]
  exact (h.pin j hj).bound

end LegWeight

include p l

theorem shared_mark (b : 0 ≤ B) {t : ℝ} (e : t ≤ B * attenuate G α i j)
    (m : t ≤ B * attenuate G α i k) :
    t ≤ B * attenuate G α i j * (exp (β * G.d i j) * attenuate G β i k) := by
  rw [mul_assoc,attenuate,attenuate,← exp_add,← exp_add]
  rcases le_total (G.d i j) (G.d i k) with y|y
  · apply m.trans
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) b
    linarith only [mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr y)]
  apply e.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) b
  linarith only [mul_le_mul_of_nonneg_left y p.le]

theorem remote_mark (b : 0 ≤ B) (i j k : I) :
    B * attenuate G α j k ≤ B * (exp (β * G.d i j) * attenuate G β i k) := by
  apply mul_le_mul_of_nonneg_left _ b
  rw [attenuate,attenuate,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (G.tri i j k) p.le,
    mul_le_mul_of_nonneg_right l.le (G.nonneg j k)]

theorem Labelled.shared (h : Labelled G c α n B x i M f) (hj : j ∈ M) :
    LegWeight (fun k => exp (β * G.d i j) * attenuate G β i k) c n
      (B * attenuate G α i j) x M f := by
  have b := h.pin hj
  refine ⟨⟨h.smooth,b.pos,b.bound,fun r e u a =>
    shared_mark p l h.price (b.bound _ e u) (h.leg e u a)⟩,?_⟩
  intro k hk
  have t (r) (e : r ≤ n) (u : Fin r → A) :=
    shared_mark p l h.price (b.bound _ e u) (h.mark _ hk _ e u)
  exact ⟨h.smooth,(abs_nonneg _).trans (t 0 (Nat.zero_le _) Fin.elim0),t,
    fun r e u _ => by rw [mul_one]; exact t r e u⟩

theorem Labelled.remote (h : Labelled G c α n B x j M f) (i : I) :
    LegWeight (fun k => exp (β * G.d i j) * attenuate G β i k) c n B x M f := by
  refine ⟨⟨h.smooth,h.price,h.test.bound,fun r e u a =>
    (h.leg e u a).trans (remote_mark p l h.price i j _)⟩,?_⟩
  intro k hk
  have t (r) (e : r ≤ n) (u : Fin r → A) :=
    (h.mark _ hk _ e u).trans (remote_mark p l h.price i j k)
  exact ⟨h.smooth,(abs_nonneg _).trans (t 0 (Nat.zero_le _) Fin.elim0),t,
    fun r e u _ => by rw [mul_one]; exact t r e u⟩

end KSVacuum.Perturbed.Variance.Roots
