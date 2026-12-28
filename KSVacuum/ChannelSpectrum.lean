import KSVacuum.PlaneParseval

/-!
# Mode-by-mode evaluation of fields and gradients
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero N]

abbrev Modes (N : ℕ) := ZMod N → ZMod N → Triple

def modes (N : ℕ) [NeZero N] : Channels N ≃ₗ[ℂ] Modes N where
  toFun u i j a := spectrum N (u a) i j
  invFun z a := (spectrum N).symm fun i j => z i j a
  left_inv u := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv z := by
    funext i j a
    exact congrFun (congrFun (LinearEquiv.apply_symm_apply (spectrum N)
      (fun i j => z i j a)) i) j
  map_add' u v := by
    funext i j a
    exact congrFun (congrFun (map_add (spectrum N) (u a) (v a)) i) j
  map_smul' r u := by
    funext i j a
    exact congrFun (congrFun (map_smul (spectrum N) r (u a)) i) j

def symbol (k : ℕ) (D : ℂ) (i j : ZMod N) : Triple := ![phase k i,phase k j,D]

theorem modes_gradient (D : ℂ) (v : CPlane N) (i j : ZMod N) :
    modes N (gradient k D v) i j = spectrum N v i j • symbol k D i j := by
  funext a
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  fin_cases a
  · exact spectrum_dx v i j
  · exact spectrum_dy v i j
  exact congrFun (congrFun (map_smul (spectrum N) D v) i) j

theorem modes_add (u v : Channels N) (i j : ZMod N) :
    modes N (u+v) i j = modes N u i j + modes N v i j := by rw [map_add]; rfl

theorem modes_sub (u v : Channels N) (i j : ZMod N) :
    modes N (u-v) i j = modes N u i j - modes N v i j := by rw [map_sub]; rfl

theorem modes_size (u : Channels N) :
    ∑ i, ∑ j, square (modes N u i j) = (N:ℝ)^2 * volume u := by
  have q : ∀ i j a, modes N u i j a = spectrum N (u a) i j := fun _ _ _ => rfl
  simp only [square,q,sum_add_distrib,volume,Fin.sum_univ_three,mul_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (parseval (u 0)) (parseval (u 1))) (parseval (u 2))

def partialX (k : ℕ) (u : Channels N) : Channels N := fun a => cdx k (u a)
def partialY (k : ℕ) (u : Channels N) : Channels N := fun a => cdy k (u a)

theorem mode_x (u : Channels N) (i j : ZMod N) :
    modes N (partialX k u) i j = phase k i • modes N u i j :=
  funext fun a => spectrum_dx (u a) i j
theorem mode_y (u : Channels N) (i j : ZMod N) :
    modes N (partialY k u) i j = phase k j • modes N u i j :=
  funext fun a => spectrum_dy (u a) i j

theorem square_smul (z : Triple) (a : ℂ) :
    square (a • z) = ‖a‖^2 * square z := by
  simp only [square,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_add]

end KSVacuum.Uneven.Slab
