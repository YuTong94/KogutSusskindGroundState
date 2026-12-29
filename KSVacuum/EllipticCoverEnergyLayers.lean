import KSVacuum.EllipticCoverEnergyStiffness

/-!
# The alternating time modes give a positive decomposition with trivial common kernel
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

def coupled (e : Frame G) (u : Signal G p) (n : ℕ) :=
  if Even n then u + move e.time u else u - move e.time u

theorem layer_inner (e : Frame G) (k : ℕ) (hc : 0 < c) (u v : Signal G 2) (n : ℕ) :
    ⟪u,layer e k c v n⟫_ℂ =
      2 * ⟪coupled e u n,invMass e k (Slab.mass c n) (coupled e v n)⟫_ℂ := by
  have q := invMass_comm (p := 2) e k (Slab.mass_pos hc n)
  unfold layer sides coupled Spectrum.sign
  split <;>
    simp only [map_add,map_sub,q,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      inner_smul_right,Complex.ofReal_neg,Complex.ofReal_ofNat] <;>
    rw [move_pair,move_left] <;> ring

theorem layer_left (e : Frame G) (k : ℕ) (hc : 0 < c) (u v : Signal G 2) (n : ℕ) :
    ⟪layer e k c u n,v⟫_ℂ = ⟪u,layer e k c v n⟫_ℂ := by
  rw [← inner_conj_symm,layer_inner e k hc,layer_inner e k hc,map_mul,map_ofNat,
    inner_conj_symm,invMass_left e k (Slab.mass_pos hc n)]

theorem panel_left (e : Frame G) (k : ℕ) (hc : 0 < c) (u v : Signal G 2) :
    ⟪panel e k c u,v⟫_ℂ = ⟪u,panel e k c v⟫_ℂ := by
  have a : HasSum (fun n => ⟪layer e k c u n,v⟫_ℂ) ⟪panel e k c u,v⟫_ℂ :=
    (innerSLFlip ℂ v).hasSum (panel_sum e k hc u)
  have b : HasSum (fun n => ⟪u,layer e k c v n⟫_ℂ) ⟪u,panel e k c v⟫_ℂ :=
    (innerSL ℂ u).hasSum (panel_sum e k hc v)
  exact (a.congr_fun (fun n => (layer_left e k hc u v n).symm)).unique b

theorem layer_bound (e : Frame G) (k : ℕ) (hc : 0 < c) (u : Signal G 2) (n : ℕ) :
    let m := Slab.mass c n
    2 * (m^2 * ‖invMass e k m (coupled e u n)‖^2) ≤ (⟪u,layer e k c u n⟫_ℂ).re := by
  rw [layer_inner e k hc,Complex.mul_re]
  simp only [Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (positive e k (Slab.mass_pos hc n) _) (by norm_num)

theorem layer_nonneg (e : Frame G) (k : ℕ) (hc : 0 < c) (u : Signal G 2) (n : ℕ) :
    0 ≤ (⟪u,layer e k c u n⟫_ℂ).re :=
  le_trans (by positivity) (layer_bound e k hc u n)

theorem panel_pair (e : Frame G) (k : ℕ) (hc : 0 < c) (u : Signal G 2) :
    HasSum (fun n => (⟪u,layer e k c u n⟫_ℂ).re) (⟪u,panel e k c u⟫_ℂ).re :=
  Complex.reCLM.hasSum ((innerSL ℂ u).hasSum (panel_sum e k hc u))

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
