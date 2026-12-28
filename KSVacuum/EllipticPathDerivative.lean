import KSVacuum.EllipticPath

/-!
# Electric velocity and the oscillator equation in the finite Euclidean fields
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}

theorem radial_neg (k N : ℕ) [NeZero N] (F : ℝ → ℝ) :
    radial k N (fun p => -F p) = -radial k N F := by
  apply LinearMap.ext
  intro v
  apply (freq N).injective
  funext a b
  rw [LinearMap.neg_apply,map_neg,Pi.neg_apply,Pi.neg_apply,radial_freq,radial_freq,
    Complex.ofReal_neg,neg_mul]

theorem correction_deriv (k : ℕ) (c t : ℝ) (Q U : Slice N) :
    HasDerivAt (fun s => correction k c s Q U)
      (radial k N (slopeJet c (1-t)) (magneticCurl k N Q.field) -
       radial k N (slopeJet c t) (magneticCurl k N U.field)) t := by
  have h (p : ℝ) : HasDerivAt (fun s => slopeBridge c (1-s) p) (slopeJet c (1-t) p) t := by
    simpa only [Function.comp_def,neg_mul_neg,mul_one] using
      (slopeBridge_deriv c (1-t) p).comp t ((hasDerivAt_id' t).const_sub 1)
  have a := radial_deriv (F := fun s => slopeBridge c (1-s)) h k (magneticCurl k N Q.field)
  have b := radial_deriv (F := slopeBridge c) (G := fun p => -slopeJet c t p)
    (slopeBridge_deriv c t) k (magneticCurl k N U.field)
  rw [radial_neg,LinearMap.neg_apply] at b
  rw [sub_eq_add_neg]
  exact a.fun_add b

theorem path_deriv (k : ℕ) (c t : ℝ) (Q U : Slice N) :
    HasDerivAt (fun s => path k c s Q U) (drift k c t Q U) t := by
  have h := ((hasDerivAt_id' t).const_sub 1).ofReal_comp.smul_const Q.field
  have d := (hasDerivAt_id' t).ofReal_comp.smul_const U.field
  have a := apply_deriv (adjoint (magneticCurl k N)) (correction_deriv k c t Q U)
  convert (h.fun_add d).fun_sub a using 1
  · rfl
  simp only [drift,map_sub,Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]
  abel

theorem path_velocity (k : ℕ) (c t : ℝ) (i : Fin 3) (Q U : Slice N) :
    component i N (drift k c t Q U) - difference k i N (component 2 N Q.field) =
    slabVelocity k c t i Q U := by
  rw [drift,map_add,map_sub,slabVelocity,velocity,rotate,LinearMap.comp_apply]
  abel

theorem radial_acceleration (k : ℕ) (c t : ℝ) (v : Nodes N) :
    HasDerivAt (fun s => radial k N (slopeJet c s) v)
      (((c^2:ℝ):ℂ) • radial k N (fun p => bridge t (c*p)) v) t := by
  have d := radial_deriv (F := slopeJet c) (G := fun p => c^2*bridge t (c*p))
    (slopeJet_deriv c t) k v
  rwa [radial_smul,LinearMap.smul_apply] at d

theorem drift_deriv (k : ℕ) (c t : ℝ) (Q U : Slice N) :
    HasDerivAt (fun s => drift k c s Q U)
      (((c^2:ℝ):ℂ) • adjoint (magneticCurl k N) (magnetic k c t Q U)) t := by
  have d := radial_acceleration k c t (magneticCurl k N U.field)
  have a := (radial_acceleration k c (1-t) (magneticCurl k N Q.field)).scomp t
    ((hasDerivAt_id' t).const_sub 1)
  rw [neg_smul,one_smul] at a
  have z := d.fun_sub a
  rw [sub_neg_eq_add,← smul_add,add_comm] at z
  have b := apply_deriv (adjoint (magneticCurl k N)) z
  rw [map_smul] at b
  exact b.const_add (U.field-Q.field)

theorem slabVelocity_deriv (k : ℕ) (c t : ℝ) (i : Fin 3) (Q U : Slice N) :
    HasDerivAt (fun s => slabVelocity k c s i Q U)
      (((c^2:ℝ):ℂ) • rotate k i N (magnetic k c t Q U)) t := by
  have d := apply_deriv (component i N) (drift_deriv k c t Q U)
  rw [map_smul] at d
  simp_rw [← path_velocity]
  exact d.sub_const _

end KSVacuum.Uneven.Slab.Elliptic
