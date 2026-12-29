import KSVacuum.EllipticCoverEnergyLayers

/-!
# Zero magnetic work forces zero curl, including at zero frequency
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

theorem panel_nonneg (e : Frame G) (k : ℕ) (hc : 0 < c) (u : Signal G 2) :
    0 ≤ (⟪u,panel e k c u⟫_ℂ).re :=
  (panel_pair e k hc u).nonneg (layer_nonneg e k hc u)

theorem zero_coupled (e : Frame G) (k : ℕ) (hc : 0 < c) (u : Signal G 2)
    (z : (⟪u,panel e k c u⟫_ℂ).re ≤ 0) (n : ℕ) : coupled e u n = 0 := by
  have t := panel_pair e k hc u
  rw [← t.tsum_eq] at z
  have l := (layer_bound e k hc u n).trans
    ((t.summable.le_tsum n (fun j _ => layer_nonneg e k hc u j)).trans z)
  have a := Slab.mass_pos hc n
  rw [← invMass_zero e k a]
  by_contra h
  exact (not_lt_of_ge l) (mul_pos (by norm_num) (mul_pos (sq_pos_of_pos a)
    (sq_pos_of_pos (norm_pos_iff.mpr h))))

theorem panel_strict (e : Frame G) (k : ℕ) (hc : 0 < c) (u : Signal G 2)
    (z : (⟪u,panel e k c u⟫_ℂ).re ≤ 0) : u = 0 := by
  have x : u + move e.time u = 0 := by simpa [coupled] using zero_coupled e k hc u z 0
  have y : u - move e.time u = 0 := by simpa [coupled] using zero_coupled e k hc u z 1
  rw [← sub_eq_zero.mp y,← two_smul ℂ] at x
  exact (smul_eq_zero.mp x).resolve_left (by norm_num)

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
