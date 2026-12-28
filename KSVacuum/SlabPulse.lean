import KSVacuum.SlabSpacetime

/-!
# Localization of the inverse applied to one coarse link
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ}

abbrev Link (m : ℕ) := Fin 3 × ZMod m × ZMod m

def pulse (i : Link m) : Fields m := EuclideanSpace.single i 1

def impulse (N : ℕ) [NeZero N] (i : Link m) : System N m := (0,pulse i,0)

theorem pulse_norm (i : Link m) : ‖pulse i‖ = 1 := by
  rw [pulse,EuclideanSpace.single,PiLp.norm_single,norm_one]

omit [NeZero m] in
theorem scale_pulse (i : Link m) (ω : Link m → ℝ) (hω : ω i = 0) :
    scaleMap ω (pulse i) = pulse i := by
  ext j
  change (exp (ω j):ℂ) * pulse i j = pulse i j
  by_cases v : i = j
  · subst j
    rw [hω,exp_zero,Complex.ofReal_one,one_mul]
  simp [pulse,EuclideanSpace.single,Ne.symm v]

theorem impulse_size (i : Link m) (β : ℝ) :
    forceSize ((weights g f β (anchor g f N i.2) m).up (impulse N i)) = 1 := by
  let ω : Link m → ℝ := fun j => coarseProfile g f β (anchor g f N i.2) j.2
  have z : ω i = 0 := by
    unfold ω coarseProfile profile
    rw [Hessian.Grid.zero,mul_zero]
  simp only [Weighting.up,impulse,map_zero,forceSize,norm_zero,zero_add,add_zero]
  change ‖scaleMap ω (pulse i)‖ = 1
  rw [scale_pulse i ω z,pulse_norm]

def columnResponse (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (i : Link m) (σ : ℝ) (d : Fin T) :=
  coefficient σ d (solution h p' hc e (impulse N i))

theorem columnResponse_norm (hc : 0 < c) (e : scale c ≤ B) (i : Link m) (σ : ℝ) (d : Fin T) :
    ‖(weights g f (spatialRate B/2) (anchor g f N i.2) m).up (columnResponse h p' hc e i σ d)‖ ≤
      jointBound B * exp (-timeRate B * timeDistance d) := by
  have a := spacetime h p' hc e (anchor g f N i.2) (impulse N i) σ d
  rwa [impulse_size,mul_one] at a

variable {I : Type} [Fintype I]

theorem weighted_point (ω : I → ℝ) (u : EuclideanSpace ℂ I) (i : I) :
    exp (ω i) * ‖u i‖ ≤ ‖scaleMap ω u‖ := by
  have r := PiLp.norm_apply_le (scaleMap ω u) i
  change ‖(exp (ω i):ℂ) * u i‖ ≤ _ at r
  rwa [norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le] at r

theorem point_weighted {x a b r C : ℝ} (xp : 0 ≤ x) (ha : a ≤ b)
    (hr : exp b * x ≤ C * exp (-r)) : x ≤ C * exp (-(a+r)) := by
  rw [neg_add,exp_add,mul_left_comm C,exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) xp).trans hr

end KSVacuum.Uneven.Slab
