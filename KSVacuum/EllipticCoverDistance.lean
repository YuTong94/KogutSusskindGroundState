import KSVacuum.EllipticCoverReadout

/-!
# Eventual exactness of the cyclic metric and of the periodized unit impulse
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open Fin.CommRing
variable {B c α R : ℝ} {z x y t : ℤ} {a i₀ : Fin 3} {σ : ℕ → ℕ}

theorem mod_distance [NeZero N] (h : 2*z.natAbs ≤ N) :
    (z:ZMod N).valMinAbs.natAbs = z.natAbs := by
  have a : (z.natAbs:ZMod N).valMinAbs.natAbs = z.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast,Nat.mod_eq_of_lt (by
      have := NeZero.pos N; omega),min_eq_left (by omega)]
  rcases le_total 0 z with hz|hz
  · have e : (z.natAbs:ZMod N) = z := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hz]
    rw [← e]
    exact a
  have e : (-z.natAbs:ZMod N) = z := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hz,Int.cast_neg,neg_neg]
  rw [← e,ZMod.natAbs_valMinAbs_neg]
  exact a

theorem clock_distance [NeZero N] (h : 2*t.natAbs ≤ N) :
    timeDistance (-(t:Fin N)) = t.natAbs := by
  rw [← Int.cast_neg,timeDistance,Fin.val_intCast,← ZMod.val_intCast,Int.toNat_natCast,
    ← ZMod.valMinAbs_natAbs_eq_min,Int.cast_neg,ZMod.natAbs_valMinAbs_neg]
  exact mod_distance h

theorem plane_distance [NeZero N] (a : 2*x.natAbs ≤ N) (b : 2*y.natAbs ≤ N) :
    (PlaneGrid N).d (0,0) (x,y) = (max x.natAbs y.natAbs:ℕ) := by
  change (↑(max ((0:ZMod N)-x).valMinAbs.natAbs ((0:ZMod N)-y).valMinAbs.natAbs):ℝ) = _
  rw [zero_sub,zero_sub,ZMod.natAbs_valMinAbs_neg,ZMod.natAbs_valMinAbs_neg,
    mod_distance a,mod_distance b]

theorem mod_zero [NeZero N] (h : 2*z.natAbs ≤ N) : (z:ZMod N) = 0 ↔ z = 0 := by
  refine ⟨fun e => ?_,by rintro rfl; simp⟩
  have a := mod_distance h
  rw [e] at a
  simp at a
  omega

theorem clock_zero [NeZero N] (h : 2*t.natAbs ≤ N) : -(t:Fin N) = 0 ↔ t = 0 := by
  refine ⟨fun e => ?_,by rintro rfl; simp⟩
  have a := clock_distance h
  rw [e] at a
  simpa [timeDistance] using a.symm

theorem wide (z : ℤ) : ∀ᶠ d : ℕ in atTop, 2*z.natAbs ≤ width d := by
  filter_upwards [eventually_ge_atTop z.natAbs] with d h
  unfold width
  omega

theorem wide_fine (n : ℕ) (hb : 0 < b) (z : ℤ) :
    ∀ᶠ d : ℕ in atTop, 2*z.natAbs ≤ fineCount n b d := by
  filter_upwards [eventually_ge_atTop z.natAbs] with d h
  have a := Nat.le_mul_of_pos_left (d+1) hb
  unfold fineCount
  rw [mul_assoc 2]
  omega

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
