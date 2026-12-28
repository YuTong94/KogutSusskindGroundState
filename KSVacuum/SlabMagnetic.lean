import KSVacuum.SlabRealInverse

/-!
# A weighted form estimate for the exact hyperbolic multiplier
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N m : ℕ} [NeZero N]
variable {a c t : ℝ}

theorem root_series (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (x y : Nodes N) :
    HasSum (fun n => (spectralWeight c t n:ℂ) * ⟪x,massiveInv k N (mass c n) y⟫_ℂ)
      ⟪magRoot k N c t x, magRoot k N c t y⟫_ℂ := by
  have z (i j : ZMod N) := (Complex.hasSum_ofReal.mpr
    (stiffness_series hc (fineWave_nonneg k i j) t)).mul_right (conj (freq N x i j) * freq N y i j)
  have s := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ => z i j
  rw [← root_pair hc ht] at s
  have e := s.div_const ((N:ℂ)^2)
  have hn : (N:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  rw [mul_div_cancel_left₀ _ hn] at e
  refine e.congr_fun fun n => ?_
  rw [eq_div_iff hn, mul_comm _ ((N:ℂ)^2), mul_left_comm ((N:ℂ)^2), freq_pair]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [massiveInv,radial_freq]
  push_cast
  ring

def magnetic_series (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (k N : ℕ) [NeZero N] :
    Mixture (G k 0 N) (magRoot k N c t) (c/π) where
  m := mass c
  b := spectralWeight c t
  R n := massiveInv k N (mass c n)
  gap n := by
    have hp := pi_pos
    apply le_trans _ (mul_le_mul_of_nonneg_left (mass_ge hc n) (by positivity : 0 ≤ c/π))
    exact le_of_eq (by field_simp)
  pos := spectralWeight_nonneg hc ht
  inverse n := spatial_solves (mass_pos hc n) k N
  series := root_series hc ht

theorem magnetic_change (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    {u : Weight (Nodes N)} {v : Weight (Fields N)} {ε : ℝ}
    (h : Both u v (G k 0 N) ε) (he : 0 ≤ ε) (hs : 6*(ε*(c/π)) ≤ 1)
    (x y : Nodes N) :
    let J := magRoot k N c t
    ‖⟪J (u.up x),J (u.down y)⟫_ℂ - ⟪J x,J y⟫_ℂ‖ ≤
      6*(ε*(c/π))*‖J x‖*‖J y‖ :=
  (magnetic_series hc ht k N).conjugate_bound h he (by positivity) hs x y

end KSVacuum.Uneven.Slab
