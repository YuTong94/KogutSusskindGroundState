import KSVacuum.EllipticTangential

/-!
# The temporal stationarity equation as an exact divergence identity
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}

def divPair (k N : ℕ) [NeZero N] (x y : Nodes N) :=
  adjoint (difference k 0 N) x + adjoint (difference k 1 N) y

theorem divPair_inner (k : ℕ) (z : Nodes N) (u : Fin 3 → Nodes N) :
    ⟪z,divPair k N (u 0) (u 1)⟫_ℂ =
      pair2 (fun a => difference k a N z) u := by
  rw [divPair,inner_add_right,adjoint_inner_right,adjoint_inner_right,pair2]

theorem adjoint_diff (k : ℕ) (a : Fin 3) (v : Nodes N) :
    freq N (adjoint (difference k a N) v) =
      fun i j => conj (symbol k 0 i j a) * freq N v i j := by
  let u := (freq N).symm (fun i j => conj (symbol k 0 i j a) * freq N v i j)
  suffices adjoint (difference k a N) v = u by
    rw [this]
    exact LinearEquiv.apply_symm_apply _ _
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  apply mul_left_cancel₀ (show (N:ℂ)^2 ≠ 0 by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne N))
  rw [freq_pair,freq_pair]
  have su : freq N u = fun i j => conj (symbol k 0 i j a) * freq N v i j :=
    LinearEquiv.apply_symm_apply _ _
  rw [su]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [diff_freq,map_mul,mul_assoc]

theorem div_harmonic {Y F : Fields N} (hc : 0 < c) (τ : ℝ)
    (h : adjoint (A k (timePhase τ) c (cos τ) N) (A k (timePhase τ) c (cos τ) N Y) = F) :
    divPair k N (electricCurl k (timePhase τ) 0 N Y) (electricCurl k (timePhase τ) 1 N Y) =
      -(c:ℂ) • component 2 N F := by
  have r := elastic_freq hc ⟨neg_one_le_cos τ,cos_le_one τ⟩ k (timePhase τ) Y
  rw [h] at r
  apply (freq N).injective
  funext i j
  rw [divPair,map_add,Pi.add_apply,Pi.add_apply,adjoint_diff,adjoint_diff,map_smul,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  simp only [elec_freq]
  change _ = -(c:ℂ) * coeffs N F i j 2
  rw [r]
  exact force_time hc (cos τ) (symbol k (timePhase τ) i j) (coeffs N Y i j)

def Divergence (k : ℕ) (c : ℝ) (Q U : Slice N) :=
  divPair k N (velocity k 0 Q U) (velocity k 1 Q U) = -(c:ℂ) • component 2 N Q.force

theorem Divergence.work (h : Divergence k c Q U) (z : Nodes N) :
    pair2 (fun a => difference k a N z) (fun a => velocity k a Q U) =
      -(c:ℂ) * ⟪z,component 2 N Q.force⟫_ℂ := by
  rw [← divPair_inner,h,inner_smul_right]

section
variable {m : ℕ} [NeZero m] {g f : AxisMap k}
variable {D : ℂ} {B α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable (i : Link m)
variable [NeZero T]

theorem sampled_divergence (d : Fin T) :
    let S := sampled h p' hc e i 0 (T := T)
    Divergence k c (S d) (S (d-1)) := by
  have z (τ : ℝ) := div_harmonic hc τ (harmonic_force h p' hc e i τ)
  dsimp only [Divergence,divPair]
  rw [sampled_velocity,sampled_velocity,sampled_force,coeff_map,coeff_map,coeff_map,
    ← coeff_add,← coeff_smul]
  exact congrArg (coefficient 0 d) (funext z)

end

end KSVacuum.Uneven.Slab.Elliptic
