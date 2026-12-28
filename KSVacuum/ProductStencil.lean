import KSVacuum.AxisLinear

/-!
# Tensoring the one-dimensional maps in either spatial order
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable {I J A B : Type}

def tensor (L : (I → ℝ) →ₗ[ℝ] (A → ℝ)) (R : (J → ℝ) →ₗ[ℝ] (B → ℝ)) :
    (I → J → ℝ) →ₗ[ℝ] (A → B → ℝ) where
  toFun u x y := L (fun i => R (u i) y) x
  map_add' u v := by
    ext x y
    simp only [Pi.add_apply,map_add]
    exact congrFun (L.map_add (fun i => R (u i) y) (fun i => R (v i) y)) x
  map_smul' a u := by
    ext x y
    simp only [Pi.smul_apply,RingHom.id_apply,map_smul]
    exact congrFun (L.map_smul a (fun i => R (u i) y)) x

theorem expand [Fintype I] [DecidableEq I] (L : (I → ℝ) →ₗ[ℝ] (A → ℝ)) (u : I → ℝ) (x : A) :
    L u x = ∑ i, L (Pi.single i 1) x * u i := by
  have h : u = ∑ i, u i • (Pi.single i 1 : I → ℝ) := by
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  conv_lhs => rw [h,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem tensor_swap [Fintype I] (L : (I → ℝ) →ₗ[ℝ] (A → ℝ))
    (R : (J → ℝ) →ₗ[ℝ] (B → ℝ)) (u : I → J → ℝ) (x : A) (y : B) :
    tensor L R u x y = R (fun j => L (fun i => u i j) x) y := by
  classical
  have a : (fun j => L (fun i => u i j) x) = ∑ i, L (Pi.single i 1) x • u i := by
    funext j
    rw [Finset.sum_apply,expand L]
    rfl
  change L (fun i => R (u i) y) x = _
  rw [expand L,a,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

theorem tensor_inverse [Fintype A] {L : (I → ℝ) →ₗ[ℝ] (A → ℝ)}
    {R : (J → ℝ) →ₗ[ℝ] (B → ℝ)} {P : (A → ℝ) →ₗ[ℝ] (I → ℝ)}
    {Q : (B → ℝ) →ₗ[ℝ] (J → ℝ)}
    (l : ∀ u, P (L u) = u) (r : ∀ u, Q (R u) = u) (u : I → J → ℝ) :
    tensor P Q (tensor L R u) = u := by
  ext i j
  rw [tensor_swap]
  have h (y : B) : P (fun x => tensor L R u x y) i = R (u i) y :=
    congrFun (l (fun a => R (u a) y)) i
  simp only [h,r]

end KSVacuum.Uneven
