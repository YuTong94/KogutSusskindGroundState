import KSVacuum.HessianLocalization
import KSVacuum.HessianFunctions

/-!
# From local comparison in independent frames to a uniform gap on the cube

The reference quadratic forms can act on different coordinates. The
comparison only needs to hold on vectors supported in a single window.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

structure Frames (G : Grid I) (R c L : ℝ) (H : Mat I) (J : Type) [Fintype J] where
  frame : I → (I → ℝ) → (J → ℝ)
  flat : I → Mat J
  perturb : I → Mat I
  lower : ∀ i, Lower (flat i) c
  error : ∀ i, Schur (perturb i) L
  orthogonal : ∀ i x, ∑ j, frame i x j ^ 2 = ∑ j, x j ^ 2
  local_form : ∀ i x, (∀ j, R ≤ G.d i j → x j = 0) →
    ∑ j, x j * act H x j =
      (∑ j, frame i x j * act (flat i) (frame i x) j) + ∑ j, x j * act (perturb i) x j

theorem Frames.window (f : Frames G R c L H J) : G.WindowGap R (c-L) H := by
  intro i x hx
  rw [f.local_form i x hx]
  have e := f.lower i (f.frame i x)
  rw [f.orthogonal i x] at e
  linarith only [e,bilinear (f.error i) x x,
    neg_le_abs (∑ j, x j * act (f.perturb i) x j)]

def radius (C α M c : ℝ) := max 1 (√(16*C*Local.cost α 2*M/c))

theorem radius_pos (C α M c : ℝ) : 0 < radius C α M c :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem radius_bill (hc : 0 < c) (hr : radius C α M c ≤ R) :
    penalty C R α * M ≤ c/4 := by
  have p := (radius_pos _ _ _ _).trans_le hr
  have l := (Real.sqrt_le_iff.mp ((le_max_right _ _).trans hr)).2
  rw [div_le_iff₀ hc] at l
  rw [penalty,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem Frames.cube (f : Frames G R c L H J) (hc : 0 < c) (ha : 0 < α)
    (d : G.Doubling R C) (hC : 0 ≤ C) (hr : radius C α M c ≤ R)
    (l : G.Bound α M H) (q : Schur (K-H) B) (h : L+B ≤ c/4) :
    Lower K (c/2) := by
  have e := f.window.lower d ((radius_pos _ _ _ _).trans_le hr) hC l ha
  have r := lower_add e q
  have a : (fun i j => H i j + (K-H) i j) = K := by
    funext i j
    rw [Matrix.sub_apply,add_sub_cancel]
  rw [a] at r
  intro x
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [radius_bill hc hr])
    (by positivity)) (r x)

theorem Frames.uniform (f : Frames G R c L H J) (hc : 0 < c) (ha : 0 < α)
    (d : G.Doubling R C) (hC : 0 ≤ C) (hr : radius C α M c ≤ R)
    (l : G.Bound α M H) (q : Schur (K-H) B) (h : L+B ≤ c/4)
    (hu : 0 ≤ U) (b : G.Bound α U K) : Localized G α (c/2) U K :=
  ⟨ha,half_pos hc,hu,b,f.cube hc ha d hC hr l q h⟩

end KSVacuum.Hessian
