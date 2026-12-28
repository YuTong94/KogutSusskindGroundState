import KSVacuum.CenteredCube

/-!
# Quadratic coordinates for an actual energy on a finite product cube
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}
variable [DecidableEq I] {u : I → ℝ}

def coordinates (Q : (I → ℝ) → Mat I) (u : I → ℝ) :=
  chart (radial (fun x => Q (u+x)))

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem stationary (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (b : sensitivity α c M V k * (L*R) ≤ 1/2)
    (j : 2*sensitivity α c M V k * ‖F 0‖ ≤ R/2) :
    ∃ u, F u = 0 ∧ ‖u‖ ≤ 2*sensitivity α c M V k * ‖F 0‖ ∧
      ∀ y ∈ closedBall 0 R, F y = 0 → y = u := by
  have d (x) (hx : x ∈ closedBall 0 R) : Schur (Q x - Q 0) (L*R) := by
    have t := h.lipschitz x hx _ (mem_closedBall_self h.radius)
    have e : L * ‖x-0‖ ≤ L*R := mul_le_mul_of_nonneg_left (by
      rwa [mem_closedBall,dist_eq_norm_sub] at hx) h.constant
    exact ⟨fun i => (t.row i).trans e,fun i => (t.col i).trans e⟩
  obtain ⟨v,_,e,q,_,m⟩ := h.center.interior h.geometry h.volume Q
    (mul_nonneg h.constant h.radius) h.radius b
    (fun _ hx => (g _ hx).hasFDerivWithinAt) d (j.trans (half_le_self h.radius))
  exact ⟨v,e,q,m⟩

theorem quadratic (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (b : sensitivity α c M V k * (L*R) ≤ 1/2)
    (j : 2*sensitivity α c M V k * ‖F 0‖ ≤ R/2)
    (s : Small V α c (2*M) k (2*L) (R/2)) :
    ∃ u, F u = 0 ∧ ‖u‖ ≤ 2*sensitivity α c M V k * ‖F 0‖ ∧
      (∀ y ∈ closedBall 0 R, F y = 0 → y = u) ∧
      (∀ x ∈ closedBall 0 (R/2), E (u+x) = E u + (∑ i, (coordinates Q u x i)^2)/2) ∧
      Set.InjOn (coordinates Q u) (closedBall 0 (R/2)) ∧
      (∀ z : I → ℝ, 2*rootCost V α c (2*M) k*‖z‖ ≤ R/2 →
        ∃! x, x ∈ closedBall 0 (R/2) ∧ coordinates Q u x = z) ∧
      ∀ x ∈ closedBall 0 (R/2), ∀ y ∈ closedBall 0 (R/2),
        ‖x-y‖ ≤ 2*rootCost V α c (2*M) k*‖coordinates Q u x-coordinates Q u y‖ := by
  obtain ⟨u,o,q,m⟩ := h.stationary g b j
  have hu := q.trans j
  have a := (h.recenter hu).average
  refine ⟨u,o,q,m,?_,a.inverse s⟩
  intro x hx
  rw [coordinates,a.mass hx]
  exact h.translated_energy d g hu o hx

end Family
end KSVacuum.Hessian
