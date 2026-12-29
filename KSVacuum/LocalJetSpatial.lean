import KSVacuum.LocalJetProduct

/-!
# Spatial decay of scalar derivatives and bounds with a fixed coordinate
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}

def attenuate (G : Grid I) (α : ℝ) (i j : I) := exp (-α*G.d i j)

structure Spatial (G : Grid I) (α : ℝ) (n : ℕ) (B : ℝ)
    (x : I → ℝ) (f : (I → ℝ) → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  pos : 0 ≤ B
  estimate : ∀ r ≤ n, ∀ j : Fin r → I, ∀ a b,
    |entry f x j| ≤ B * attenuate G α (j a) (j b)

omit [Fintype I] in
theorem attenuate_self (G : Grid I) (α : ℝ) (i : I) : attenuate G α i i = 1 := by
  rw [attenuate,G.zero,mul_zero,exp_zero]

omit [Fintype I] in
theorem attenuate_mono (G : Grid I) (a : β ≤ α) (i j : I) :
    attenuate G α i j ≤ attenuate G β i j :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg a) (G.nonneg _ _))

namespace Spatial
variable (a : Spatial G α n B x f)
include a

theorem weaken (e : β ≤ α) (l : r ≤ n) (b : B ≤ C) : Spatial G β r C x f :=
  ⟨a.smooth,a.pos.trans b,fun _ m j i k =>
    (a.estimate _ (m.trans l) j i k).trans (mul_le_mul b (attenuate_mono G e _ _)
      (exp_pos _).le (a.pos.trans b))⟩

theorem anchored (e : r+1 ≤ n) (i : I) : Test x r (attenuate G α i) B (grad i f) := by
  refine ⟨grad_at a.smooth i,a.pos,?_,?_⟩
  · intro m h j
    rw [← at_snoc a.smooth]
    have t := a.estimate (m+1) (by omega) (Fin.snoc (α := fun _ => I) j i)
      (Fin.last m) (Fin.last m)
    rwa [attenuate_self,mul_one] at t
  intro m h j u
  rw [← at_snoc a.smooth]
  simpa only [Fin.snoc_castSucc,Fin.snoc_last] using a.estimate (m+1) (by omega)
    (Fin.snoc (α := fun _ => I) j i) (Fin.last m) u.castSucc

theorem axis_bound (e : 1 ≤ n) (i : I) : |grad i f x| ≤ B :=
  (a.anchored (r := 0) e i).value

end Spatial

end KSVacuum.Hessian.Coordinates
