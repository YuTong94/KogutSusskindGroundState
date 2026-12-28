import KSVacuum.HessianFrozen

/-!
# Uniform injectivity and an inner product cube in the image
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open Metric
variable {R : ℝ} {F : (I → ℝ) → (I → ℝ)} {x y z : I → ℝ}
open Filter Topology
open scoped NNReal

namespace Frozen
variable (h : Frozen F H R M)
include h

theorem injective : Set.InjOn F (closedBall 0 R) := by
  intro x hx y hy e
  have a := h.inverse_bound hx hy
  rw [e,sub_self,norm_zero,mul_zero] at a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp a)

theorem solve (hR : 0 ≤ R) (hz : 2*M*‖F 0 - z‖ ≤ R) :
    ∃ x ∈ closedBall 0 R, F x = z ∧ ‖x‖ ≤ 2*M*‖F 0-z‖ ∧
      Tendsto (fun n : ℕ => (iterate F H z)^[n] 0) atTop (𝓝 x) := by
  have ho : (0 : I → ℝ) ∈ closedBall 0 R := mem_closedBall_self hR
  let f := iterate F H z
  let s := closedBall (0 : I → ℝ) R
  have m : Set.MapsTo f s s := by
    intro x hx
    have a := h.contraction z hx ho
    have p : ‖f 0‖ ≤ M*‖F 0-z‖ := by
      rw [show f 0 = -(H⁻¹ *ᵥ (F 0-z)) by simp [f,iterate],norm_neg]
      exact h.bound _
    rw [sub_zero] at a
    change ‖f x - f 0‖ ≤ _ at a
    have q : ‖x‖ ≤ R := by simpa [s,mem_closedBall] using hx
    change dist (f x) 0 ≤ R
    rw [dist_zero_right]
    linarith only [q,norm_sub_norm_le (f x) (f 0),a,p,hz]
  have u : ContractingWith (1/2 : ℝ≥0) (m.restrict f s s) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr (fun i j => ?_)⟩
    change dist (f i.val) (f j.val) ≤ ((1/2:ℝ≥0):ℝ) * dist i.val j.val
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    simpa using h.contraction z i.property j.property
  obtain ⟨x,hx,e,l,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete m u ho (edist_ne_top _ _)
  have g := (h.fixed z x).mp e
  refine ⟨x,hx,g,?_,l⟩
  have v := h.inverse_bound ho hx
  rwa [zero_sub,norm_neg,g] at v

theorem image (hR : 0 ≤ R) (hz : 2*M*‖F 0-z‖ ≤ R) :
    ∃! x, x ∈ closedBall 0 R ∧ F x = z := by
  obtain ⟨x,hx,e,_⟩ := h.solve hR hz
  exact ⟨x,⟨hx,e⟩,fun _ hy => h.injective hy.1 hx (hy.2.trans e.symm)⟩

end Frozen
end KSVacuum.Hessian
