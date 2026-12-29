import KSVacuum.EllipticCoverSpectrum

/-!
# Identification with the exact finite radial operators at every lattice site
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {A : ℕ → ℝ} {φ : ℝ → ℝ} {c D H p : ℝ} {U : PlaneC} {x y : ℤ}
namespace Spectrum

variable [NeZero N] (s : Series c A φ)
include s

theorem pair (k : ℕ) (x v : Nodes N) :
    HasSum (fun n => (A n:ℂ) * ⟪x,massiveInv k N (Slab.mass c n) v⟫_ℂ)
      ⟪x,radial k N φ v⟫_ℂ := by
  have z (i j : ZMod N) := (Complex.hasSum_ofReal.mpr
    (s (fineWave_nonneg k i j))).mul_right (conj (freq N x i j)*freq N v i j)
  have u := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ => z i j
  have r := u.div_const ((N:ℂ)^2)
  have hn : (N:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  convert r using 1
  · funext n
    rw [eq_div_iff hn,mul_comm _ ((N:ℂ)^2),mul_left_comm ((N:ℂ)^2),freq_pair]
    simp only [mul_sum,massiveInv,radial_freq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [eq_div_iff hn,mul_comm _ ((N:ℂ)^2),freq_pair]
  simp only [radial_freq]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem node (k : ℕ) (v : Nodes N) (z : Site N) :
    HasSum (fun n => (A n:ℂ) * massiveInv k N (Slab.mass c n) v z) (radial k N φ v z) := by
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using
    pair s k (EuclideanSpace.single z 1) v

theorem periodic (hc : 0 < c) (k : ℕ) (v : Nodes N) :
    Spectrum.apply k c A (Walk.periodic v) = Walk.periodic (radial k N φ v) := by
  funext x y
  apply HasSum.tsum_eq
  refine (node s k v (x,y)).congr_fun fun n => ?_
  rw [term,Walk.periodic_result (Slab.mass_pos hc n)]
  rfl

end Spectrum

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
