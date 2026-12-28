import KSVacuum.RadialControl

/-!
# The exact radial Taylor formula for the energy at a stationary point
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

def dual (x : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun y => x ⬝ᵥ y
     map_add' := dotProduct_add x
     map_smul' := fun a y => dotProduct_smul a x y } :
      (I → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem dual_apply (x y : I → ℝ) : dual x y = x ⬝ᵥ y := rfl

theorem radial_derivative (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t • x) x t := by
  have e := (hasDerivAt_id' t).smul_const x
  rw [one_smul] at e
  exact e

def primitive (E : (I → ℝ) → ℝ) (F : (I → ℝ) → (I → ℝ)) (x : I → ℝ) (t : ℝ) :=
  2*(E (t • x) + (1-t) * dual x (F (t • x)))

theorem primitive_derivative (d : HasFDerivAt E (dual (F (t • x))) (t • x))
    (g : HasFDerivAt F (linear (Q (t • x))) (t • x)) :
    HasDerivAt (primitive E F x) (form (weighted Q x t) x) t := by
  have u : HasDerivAt (fun s : ℝ => E (s • x)) (dual x (F (t • x))) t := by
    rw [dual_apply,dotProduct_comm]
    exact d.comp_hasDerivAt t (radial_derivative x t)
  have v : HasDerivAt (fun s : ℝ => dual x (F (s • x))) (form (Q (t • x)) x) t := by
    have a := g.comp_hasDerivAt t (radial_derivative x t)
    have w := (dual x).hasFDerivAt.comp_hasDerivAt t a
    exact w
  have e := (u.fun_add (((hasDerivAt_id' t).const_sub 1).fun_mul v)).const_mul 2
  rw [weighted,form_scale,weight]
  unfold primitive
  convert e using 1
  ring

theorem Family.energy (h : Family G α c M V k R L Q)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (o : F 0 = 0) (hx : x ∈ closedBall 0 R) :
    E x = E 0 + form (radial Q x) x / 2 := by
  have p (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (primitive E F x) (form (weighted Q x t) x) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact primitive_derivative (d _ (h.along hx ht)) (g _ (h.along hx ht))
  have a := integral_eq_sub_of_hasDerivAt p ((h.regular hx).form x).intervalIntegrable
  rw [radial,integral_form (h.regular hx) x,a]
  simp [primitive,o]
  ring

end KSVacuum.Hessian
