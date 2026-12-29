import KSVacuum.LocalJetWeight

/-!
# Reassembling labelled derivative bounds and adding an entire family of tests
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

namespace Test

theorem total {A : I → (I → ℝ) → ℝ} {c : I → ℝ}
    (a : ∀ i, Test x n (attenuate G α j) (c i) (A i)) (l : ∑ i, c i ≤ B) :
    Test x n (attenuate G α j) B (fun y => ∑ i, A i y) := by
  have d (r) (u : Fin r → I) :=
    entry_total u (x := x) (F := A) (fun i => (a i).smooth.of_le (by simp))
  refine ⟨ContDiffAt.sum (fun i _ => (a i).smooth),(sum_nonneg (fun i _ => (a i).pos)).trans l,
    ?_,?_⟩
  · intro r e u
    rw [d]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (a i).bound r e u).trans l)
  intro r e u k
  rw [d]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => (a i).leg r e u k).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right l (exp_pos _).le

theorem congr (h : Test x n w B f) (e : g =ᶠ[𝓝 x] f) : Test x n w B g := by
  have d (r) (u : Fin r → I) : entry g x u = entry f x u := by
    rw [entry,entry,(e.iteratedFDeriv ℝ r).eq_of_nhds]
  exact ⟨h.smooth.congr_of_eventuallyEq e,h.pos,fun r l u => by rw [d]; exact h.bound r l u,
    fun r l u k => by rw [d]; exact h.leg r l u k⟩

theorem assemble (a : ContDiffAt ℝ ∞ f x) (v : |f x| ≤ B) (e : 0 ≤ α)
    (h : ∀ j, Test x n (attenuate G α i) (B*attenuate G α i j) (grad j f)) :
    Test x (n+1) (attenuate G α i) B f := by
  have y := (abs_nonneg _).trans v
  refine ⟨a,y,?_,?_⟩
  · rintro (_|r) l u
    · rwa [at_empty]
    rw [at_last a]
    exact ((h _).bound r (by omega) _).trans (mul_le_of_le_one_right y (attenuate_le G e ..))
  rintro (_|r) l u k
  · exact Fin.elim0 k
  rw [at_last a]
  refine Fin.lastCases ?_ (fun j => ?_) k
  · exact (h _).bound _ (by omega) _
  exact ((h _).leg r (by omega) (Fin.init u) j).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right y (attenuate_le G e ..)) (exp_pos _).le)

end Test

end KSVacuum.Hessian.Coordinates
