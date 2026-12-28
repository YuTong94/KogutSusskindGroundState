import KSVacuum.EllipticRotation

/-!
# The two stationarity identities used to eliminate the longitudinal projection
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}

theorem time_law (hc : 0 < c) (t : ℝ) (q z : Triple) (a : Fin 3) (w : a ≠ 2) :
    (momentum q:ℂ)^2 * current q z a =
    -(c:ℂ)*(q a * elastic c t q z 2) + rotated q a * (q 2 * spatial q z) := by
  rw [hodge q z a w,force_time hc t,mul_left_comm]

theorem space_law (hc : 0 < c) (τ : ℝ) (q z : Triple) (a : Fin 3) (w : a ≠ 2)
    (d : q 2 = timePhase τ) :
    (c:ℂ)*elastic c (cos τ) q z a =
    (conj (wave τ)*current q z a - current q z a) +
    rotated q a * (2*((slopeCosh c (momentum q)):ℂ) * spatial q z +
      (slopeDamp c (momentum q):ℂ) * (conj (wave τ)*spatial q z + wave τ*spatial q z)) := by
  rw [space_force hc _ _ _ _ w,stiffness_split hc (show 0 ≤ momentum q from sqrt_nonneg _),d,
    show timePhase τ = wave τ - 1 from rfl,map_sub,map_one,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,wave_cos,Complex.ofReal_ofNat]
  ring

variable {Y F : Fields N} {a : Fin 3}

theorem current_freq (k : ℕ) (D : ℂ) (Y : Fields N) (w : a ≠ 2) (i j : ZMod N) :
    freq N (electricCurl k D a N Y) i j =
    current (symbol k D i j) (coeffs N Y i j) a := by
  rw [elec_freq,current]
  fin_cases a
  · rfl
  · rfl
  contradiction

theorem rotated_symbol (k : ℕ) (D : ℂ) (i j : ZMod N) :
    rotated (symbol k 0 i j) = rotated (symbol k D i j) := rfl

theorem symbol_spatial (k : ℕ) (D : ℂ) (i j : ZMod N) (w : a ≠ 2) :
    symbol k 0 i j a = symbol k D i j a := by
  fin_cases a
  · rfl
  · rfl
  contradiction

theorem temporal_balance (hc : 0 < c) (τ : ℝ) (w : a ≠ 2)
    (h : adjoint (A k (timePhase τ) c (cos τ) N) (A k (timePhase τ) c (cos τ) N Y) = F) :
    radial k N (fun p => p^2) (electricCurl k (timePhase τ) a N Y) =
    -(c:ℂ) • difference k a N (component 2 N F) +
      rotate k a N (timePhase τ • magneticCurl k N Y) := by
  apply (freq N).injective
  funext i j
  let q := symbol k (timePhase τ) i j
  have r := elastic_freq hc ⟨neg_one_le_cos τ,cos_le_one τ⟩ k (timePhase τ) Y
  rw [h] at r
  rw [radial_freq,Complex.ofReal_pow,current_freq k _ _ w,map_add,Pi.add_apply,Pi.add_apply,
    map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,diff_freq,component_freq,
    symbol_spatial k (timePhase τ) i j w,mul_comm (modes _ _ _ _ _),
    rotate_at,rotated_symbol k (timePhase τ),map_smul,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,mag_freq (timePhase τ)]
  change (momentum q:ℂ)^2 * current q (coeffs N Y i j) a =
    -(c:ℂ) * (q a * coeffs N F i j 2) +
      rotated q a * (q 2 * spatial q (coeffs N Y i j))
  rw [r]
  exact time_law hc _ _ _ _ w

theorem spatial_balance (hc : 0 < c) (τ : ℝ) (w : a ≠ 2)
    (h : adjoint (A k (timePhase τ) c (cos τ) N) (A k (timePhase τ) c (cos τ) N Y) = F) :
    let J := electricCurl k (timePhase τ) a N Y
    let W := magneticCurl k N Y
    (c:ℂ) • component a N F =
      (conj (wave τ) • J - J) + rotate k a N
        ((2:ℂ) • radial k N (slopeCosh c) W +
          radial k N (slopeDamp c) (conj (wave τ) • W + wave τ • W)) := by
  dsimp only
  apply (freq N).injective
  funext i j
  let q := symbol k (timePhase τ) i j
  have r := elastic_freq hc ⟨neg_one_le_cos τ,cos_le_one τ⟩ k (timePhase τ) Y
  rw [h] at r
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    component_freq,rotate_at,rotated_symbol k (timePhase τ),current_freq k _ _ w,radial_freq,
    mag_freq (timePhase τ)]
  change (c:ℂ) * coeffs N F i j a = _
  rw [r]
  apply (space_law hc τ q (coeffs N Y i j) a w rfl).trans
  have v : momentum q = fineWave k i j := rfl
  simp only [v,coeffs,LinearEquiv.trans_apply,q]
  ring

end KSVacuum.Uneven.Slab.Elliptic
