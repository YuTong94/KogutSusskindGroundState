import KSVacuum.HessianContraction

/-!
# A unique stationary point in a dimension-independent cube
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

def sensitivity (α c M V : ℝ) (k : ℕ) := 2/c * price V (decay α c M) k

theorem Localized.freeze (h : Localized G α c M H) (v : G.Growth V k) (hv : 0 ≤ V)
    (D : (I → ℝ) → Mat I) (hl : 0 ≤ L)
    (p : sensitivity α c M V k * L ≤ 1/2)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivWithinAt F (linear (D x)) (closedBall 0 R) x)
    (e : ∀ x ∈ closedBall 0 R, Schur (D x-H) L) :
    Frozen F H R (sensitivity α c M V k) := by
  have l : 0 ≤ sensitivity α c M V k := mul_nonneg (div_nonneg (by norm_num) h.gap.le)
    (price_nonneg hv h.range.1 k)
  exact Hessian.freeze D hl l (unit h.positive h.gap)
    ((h.stationary v hv).1.norm (half_pos h.range.1).le l) p d e

theorem Localized.interior (h : Localized G α c M H) (v : G.Growth V k) (hv : 0 ≤ V)
    (D : (I → ℝ) → Mat I) (hl : 0 ≤ L) (hR : 0 ≤ R)
    (p : sensitivity α c M V k * L ≤ 1/2)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivWithinAt F (linear (D x)) (closedBall 0 R) x)
    (e : ∀ x ∈ closedBall 0 R, Schur (D x-H) L)
    (g : 2*sensitivity α c M V k * ‖F 0‖ ≤ R) :
    ∃ x ∈ closedBall 0 R, F x = 0 ∧ ‖x‖ ≤ 2*sensitivity α c M V k * ‖F 0‖ ∧
      Tendsto (fun n : ℕ => (iterate F H 0)^[n] 0) atTop (𝓝 x) ∧
      ∀ y ∈ closedBall 0 R, F y = 0 → y = x := by
  have u := h.freeze v hv D hl p d e
  obtain ⟨x,hx,q,l,t⟩ := u.solve (z:=0) hR (by rwa [sub_zero])
  rw [sub_zero] at l
  exact ⟨x,hx,q,l,t,fun y hy f => u.injective hy hx (f.trans q.symm)⟩

end KSVacuum.Hessian
