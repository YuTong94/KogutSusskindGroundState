import KSVacuum.EllipticNormalization

/-!
# Positive energy of a slab restricted to any set of microscopic sites
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}

def restrictedPair (Z : Finset (Site N)) (v w : Nodes N) :=
  ⟪cut Z v,cut Z w⟫_ℂ

def cellDensity (k : ℕ) (c t : ℝ) (Z : Finset (Site N)) (Q' U' Q U : Slice N) :=
  (c:ℂ)⁻¹ * (restrictedPair Z (slabVelocity k c t 0 Q' U') (slabVelocity k c t 0 Q U) +
    restrictedPair Z (slabVelocity k c t 1 Q' U') (slabVelocity k c t 1 Q U)) +
  (c:ℂ) * restrictedPair Z (magnetic k c t Q' U') (magnetic k c t Q U)

def cellPair (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q' U' Q U : Slice N) :=
  (1/2:ℂ) * ∫ t in (0:ℝ)..1, cellDensity k c t Z Q' U' Q U

def cellPower (k : ℕ) (c t : ℝ) (Z : Finset (Site N)) (Q U : Slice N) :=
  c⁻¹ * (‖cut Z (slabVelocity k c t 0 Q U)‖^2 + ‖cut Z (slabVelocity k c t 1 Q U)‖^2) +
  c * ‖cut Z (magnetic k c t Q U)‖^2

def cellEnergy (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q U : Slice N) :=
  (1/2:ℝ) * ∫ t in (0:ℝ)..1, cellPower k c t Z Q U

theorem cellPower_nonneg (hc : 0 < c) (k : ℕ) (t : ℝ) (Z : Finset (Site N)) (Q U : Slice N) :
    0 ≤ cellPower k c t Z Q U := by unfold cellPower; positivity

theorem cellEnergy_nonneg (hc : 0 < c) (k : ℕ) (Z : Finset (Site N)) (Q U : Slice N) :
    0 ≤ cellEnergy k c Z Q U :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one
    (fun t _ => cellPower_nonneg hc k t Z Q U))

theorem cellDensity_self (k : ℕ) (c t : ℝ) (Z : Finset (Site N)) (Q U : Slice N) :
    cellDensity k c t Z Q U Q U = (cellPower k c t Z Q U:ℂ) := by
  simp only [cellDensity,cellPower,restrictedPair,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem cellPair_self (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q U : Slice N) :
    cellPair k c Z Q U Q U = (cellEnergy k c Z Q U:ℂ) := by
  simp only [cellPair,cellDensity_self,intervalIntegral.integral_ofReal,cellEnergy,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

theorem cut_continuous (Z : Finset (Site N)) : Continuous (cut Z) :=
  (restrict Z).continuous_of_finiteDimensional

theorem restricted_continuous {v w : ℝ → Nodes N} (Z : Finset (Site N))
    (a : Continuous v) (b : Continuous w) :
    Continuous (fun t => restrictedPair Z (v t) (w t)) :=
  ((cut_continuous Z).comp a).inner ((cut_continuous Z).comp b)

theorem cellDensity_continuous (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q' U' Q U : Slice N) :
    Continuous (fun t => cellDensity k c t Z Q' U' Q U) := by
  have b (a : Fin 3) := restricted_continuous Z (velocity_continuous k c a Q' U')
    (velocity_continuous k c a Q U)
  exact (continuous_const.mul ((b 0).add (b 1))).add
    (continuous_const.mul (restricted_continuous Z (magnetic_continuous k c Q' U')
      (magnetic_continuous k c Q U)))

theorem cellPower_continuous (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q U : Slice N) :
    Continuous (fun t => cellPower k c t Z Q U) := by
  have a := (cellDensity_continuous k c Z Q U Q U).re
  change Continuous (fun t => (cellDensity k c t Z Q U Q U).re) at a
  simpa only [cellDensity_self,Complex.ofReal_re] using a

theorem cell_zero (hc : 0 < c) (h : cellEnergy k c Z Q U = 0) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖cut Z (slabVelocity k c t 0 Q U)‖ = 0 ∧
    ‖cut Z (slabVelocity k c t 1 Q U)‖ = 0 ∧ ‖cut Z (magnetic k c t Q U)‖ = 0 := by
  have b : cellPower k c t Z Q U = 0 := by
    apply le_antisymm _ (cellPower_nonneg hc ..)
    by_contra! p
    have v := intervalIntegral.integral_pos zero_lt_one (cellPower_continuous k c Z Q U).continuousOn
      (fun x _ => cellPower_nonneg hc k x Z Q U) ⟨t,ht,p⟩
    exact (mul_pos (by norm_num : (0:ℝ) < 1/2) v).ne' h
  unfold cellPower at b
  obtain ⟨d,e⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp b
  have u := (mul_eq_zero.mp d).resolve_left (inv_ne_zero hc.ne')
  obtain ⟨f,g⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp u
  exact ⟨sq_eq_zero_iff.mp f,sq_eq_zero_iff.mp g,
    sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hc.ne')⟩

end KSVacuum.Uneven.Slab.Elliptic
