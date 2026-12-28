import KSVacuum.SegmentEnergy

/-!
# Recentering the energy around the stationary point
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
variable {u : I → ℝ}

theorem in_cube (hu : ‖u‖ ≤ R/2) (hx : x ∈ closedBall 0 (R/2)) :
    u+x ∈ closedBall 0 R := by
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  linarith only [norm_add_le u x,hx,hu]

omit [Fintype I] in
theorem translate_derivative {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : (I → ℝ) → P} {D : (I → ℝ) →L[ℝ] P} (h : HasFDerivAt A D (u+x)) :
    HasFDerivAt (fun y => A (u+y)) D x := by
  have e := h.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).const_add u)
  exact e

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem recenter (hu : ‖u‖ ≤ R/2) : Family G α c M V k (R/2) L (fun x => Q (u+x)) := by
  refine ⟨div_nonneg h.radius (by norm_num),h.volume,h.constant,h.geometry,
    fun _ hx => h.control _ (in_cube hu hx),fun _ hx => h.symmetry _ (in_cube hu hx),
    fun x hx y hy => ?_⟩
  have q := h.lipschitz _ (in_cube hu hx) _ (in_cube hu hy)
  rwa [add_sub_add_left_eq_sub] at q

theorem translated_energy (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (hu : ‖u‖ ≤ R/2) (e : F u = 0) (hx : x ∈ closedBall 0 (R/2)) :
    E (u+x) = E u + form (radial (fun y => Q (u+y)) x) x / 2 := by
  have p := (h.recenter hu).energy (F:=fun y => F (u+y)) (E:=fun y => E (u+y))
    (fun _ hy => translate_derivative (d _ (in_cube hu hy)))
    (fun _ hy => translate_derivative (g _ (in_cube hu hy)))
    (by simpa using e) hx
  simpa using p

end Family
end KSVacuum.Hessian
