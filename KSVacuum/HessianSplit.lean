import KSVacuum.HessianWindows

/-!
# Exact localization identity for a possibly long-range matrix
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

def mask (w : J → I → ℝ) (u : J) (x : I → ℝ) (i : I) := w u i * x i

def localized (w : J → I → ℝ) (H : Mat I) : Mat I :=
  Matrix.of fun i j => ∑ u, w u i * H i j * w u j

def correction (w : J → I → ℝ) (H : Mat I) : Mat I :=
  Matrix.of fun i j => variation w i j / 2 * H i j

omit [Fintype I] in
theorem assemble (h : ∀ i, mass w i = 1) (H : Mat I) :
    (fun i j => localized w H i j + correction w H i j) = H := by
  funext i j
  have e : localized w H i j = (∑ u, w u i * w u j) * H i j := by
    rw [localized,Matrix.of_apply,sum_mul]
    exact sum_congr rfl fun u _ => by ring
  rw [e,correction,Matrix.of_apply,variation_eq,h,h]
  ring

theorem split_form (w : J → I → ℝ) (H : Mat I) (x : I → ℝ) :
    ∑ i, x i * act (localized w H) x i =
      ∑ u, ∑ i, mask w u x i * act H (mask w u x) i := by
  rw [sum_comm (f:=fun u i => mask w u x i * act H (mask w u x) i)]
  apply sum_congr rfl
  intro i _
  simp only [act,localized,mask,Matrix.of_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun j _ => by ring

theorem split_mass (h : ∀ i, mass w i = 1) (x : I → ℝ) :
    ∑ u, ∑ i, mask w u x i ^ 2 = ∑ i, x i ^ 2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mask,mul_pow,← sum_mul]
  rw [show ∑ u, w u i ^ 2 = 1 from h i,one_mul]

theorem local_to_global (h : ∀ i, mass w i = 1)
    (l : ∀ u x, c * ∑ i, mask w u x i ^ 2 ≤ ∑ i, mask w u x i * act H (mask w u x) i)
    (e : Schur (correction w H) B) : Lower H (c-B) := by
  have p : Lower (localized w H) c := by
    intro x
    rw [split_form,← split_mass h x,mul_sum]
    exact sum_le_sum fun u _ => l u x
  have q := lower_add p e
  rwa [assemble h] at q

end KSVacuum.Hessian
