import KSVacuum.WeakGaussianRotate

/-!
# Scalar coefficients of the physical inverse forest chart at zero field
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells

open Linearized
variable {d n m l N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh d N M T n m l) (w : Window d)

variable (e : Edge N M T) (r : P.Residual)

def coefficient := channel P w e (Pi.single r red) 0

theorem impulse (x : Color) :
    channel P w e (Pi.single r x) = coefficient P w e r • x := by
  let L := (channel P w e).comp (LinearMap.single ℝ (fun _ : P.Residual => Color) r)
  suffices h : ∀ g x, L (Mesh.turn g x) = Mesh.turn g (L x) from isotropic L h x
  intro g y
  have b : simultaneous g (Pi.single r y) = Pi.single r (Mesh.turn g y) := by
    funext i
    by_cases h : i = r
    · subst i
      simp [simultaneous_apply]
    simp [simultaneous_apply,Pi.single_eq_of_ne h]
  change channel P w e (Pi.single r (Mesh.turn g y)) =
    Mesh.turn g (channel P w e (Pi.single r y))
  rw [← b,channel_turn]

theorem channel_sum (Y : P.Residual → Color) (a : Fin 3) :
    colour (Linearized.velocity P w Y e) a = ∑ i, coefficient P w e i * Y i a := by
  have p : (∑ i, Pi.single i (Y i)) = Y := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i,Pi.single_eq_same]
    · intro b _ e
      exact Pi.single_eq_of_ne e.symm _
    simp
  have q := congrArg (channel P w e) p
  rw [map_sum] at q
  change channel P w e Y a = _
  rw [← q,Finset.sum_apply]
  exact sum_congr rfl fun i _ => congrFun (impulse P w e i (Y i)) a

theorem coefficient_bound : |coefficient P w e r| ≤ 2 * motion w := by
  let Y : P.Residual → Color := Pi.single r red
  have c : ‖red‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> simp [red]
  have p : ‖Y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases h : i = r
    · simpa [Y,h] using c
    simp [Y,Pi.single_eq_of_ne h]
  rw [← Real.norm_eq_abs]
  exact (TreeChart.colour_bound _ _).trans (mul_le_mul_of_nonneg_left
    ((velocity_bound P w e Y).trans (mul_le_of_le_one_right (motion_nonneg w) p)) zero_le_two)

theorem velocity_local {X Y : P.Residual → Color}
    (a : P.Same (P.parentCell e.1) 5 X Y) :
    Linearized.velocity P w X e = Linearized.velocity P w Y e := by
  unfold Linearized.velocity
  apply congrArg (fun f : ℝ → ℍ => deriv f 0)
  funext s
  exact congrArg reprQ (P.fields_local w e (fun _ _ => rfl)
    (fun i h => congrArg (s • ·) (a i h)))

theorem coefficient_support (b : coefficient P w e r ≠ 0) :
    Rect.Near 5 (P.parentCell e.1) (P.address r) := by
  by_contra h
  have q : P.Same (P.parentCell e.1) 5 (Pi.single r red) 0 := by
    intro i a
    exact Pi.single_eq_of_ne (show i ≠ r from fun d => h (d ▸ a)) _
  have g : channel P w e (Pi.single r red) = channel P w e 0 :=
    congrArg colour (velocity_local P w e q)
  exact b (by rw [coefficient,g,map_zero]; rfl)

end Cells

end KSVacuum.Weak.Gaussian
