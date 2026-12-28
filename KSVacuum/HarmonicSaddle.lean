import KSVacuum.HarmonicSymbol

/-!
# The saddle matrix has temporal range one before inversion
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

variable {r s : ℝ → ℂ}

theorem harmonic_A (hc : 0 < c) (k : ℕ) (Y Z : Fields N) :
    Harmonic fun τ => ⟪A k (timePhase τ) c (cos τ) N Y,A k (timePhase τ) c (cos τ) N Z⟫_ℂ := by
  let b (τ : ℝ) (i j : ZMod N) :=
    dot (response c (cos τ) (symbol k (timePhase τ) i j) (modes N (field N Y) i j))
      (response c (cos τ) (symbol k (timePhase τ) i j) (modes N (field N Z) i j))
  have e : Harmonic (fun τ => ∑ i, ∑ j, b τ i j) :=
    Harmonic.sum _ fun _ => Harmonic.sum _ fun _ => harmonic_response hc _ _ _ _ _
  have h (τ : ℝ) : ⟪A k (timePhase τ) c (cos τ) N Y,A k (timePhase τ) c (cos τ) N Z⟫_ℂ =
      ((N:ℂ)^2)⁻¹ * (∑ i, ∑ j, b τ i j) := by
    rw [← div_eq_inv_mul,eq_div_iff (pow_ne_zero 2 (by exact_mod_cast NeZero.ne N : (N:ℂ) ≠ 0)),
      mul_comm,field_frequency,A_apply,A_apply,modes_factor,modes_factor]
  simp_rw [h]
  exact e.scale _

theorem adj_wave (k : ℕ) (τ : ℝ) (Y : Fields N) :
    adjoint (G k (timePhase τ) N) Y =
      adjoint (G k (-1) N) Y + conj (wave τ) • (node N).symm (field N Y 2) := by
  apply (node N).injective
  apply (spectrum N).injective
  rw [map_add,map_smul,LinearEquiv.apply_symm_apply,G_adjoint,G_adjoint,map_add,map_smul,
    spectrum_divergence,spectrum_divergence]
  funext i j
  let z := modes N (field N Y) i j
  change dot (symbol k (timePhase τ) i j) z =
    dot (symbol k (-1) i j) z + conj (wave τ)*z 2
  have h : conj (timePhase τ) = conj (wave τ) - 1 := by rw [timePhase,map_sub,map_one]; rfl
  change conj (phase k i)*z 0 + conj (phase k j)*z 1 + conj (timePhase τ)*z 2 =
    conj (phase k i)*z 0 + conj (phase k j)*z 1 + conj (-1:ℂ)*z 2 + _
  rw [h,map_neg,map_one]
  ring

theorem residual_wave (τ : ℝ) (Y : Fields N) (u : Nodes m) :
    residual g f (timePhase τ) Y u =
      residual g f (-1) Y u + conj (wave τ) • (node N).symm (field N Y 2) := by
  rw [residual,residual,adj_wave]
  abel

def family (g f : AxisMap k) (c : ℝ) (N m : ℕ) [NeZero N] [NeZero m] (τ : ℝ) :=
  saddle g f (timePhase τ) c (cos τ) N m

theorem harmonic_family (hc : 0 < c) (v w : System N m) :
    Harmonic fun τ => bracket v (family g f c N m τ w) := by
  simp only [family,saddle_pair,residual_wave]
  apply Harmonic.add _ (Harmonic.constant _)
  apply Harmonic.add _ (Harmonic.constant _)
  exact (harmonic_A hc k v.1 w.1).add (Harmonic.inner_back _ _ _ _)

end KSVacuum.Uneven.Slab
