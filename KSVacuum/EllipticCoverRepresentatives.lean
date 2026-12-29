import KSVacuum.EllipticCoverContinuity

/-!
# Centered representatives and a common summation domain for the coarse tori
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

abbrev Point := ℤ × ℤ

def reduce (m : ℕ) (u : Point) : Site m := (u.1,u.2)

def rep (p : Site m) : Point := (p.1.valMinAbs,p.2.valMinAbs)

theorem reduce_rep (p : Site m) : reduce m (rep p) = p := by
  simp [reduce,rep,ZMod.coe_valMinAbs]

theorem rep_injective : Function.Injective (rep (m := m)) :=
  Function.LeftInverse.injective (reduce_rep (m := m))

def truncate (u : Site m → ℂ) (z : Point) :=
  if rep (reduce m z) = z then u (reduce m z) else 0

theorem truncate_sum [NeZero m] (u : Site m → ℂ) :
    (∑' z, truncate u z) = ∑ i, u i := by
  have h : Function.support (truncate u) ⊆ Set.range (rep (m := m)) := by
    intro z hz
    refine ⟨reduce m z,?_⟩
    by_contra h
    exact hz (by simp [truncate,h])
  rw [← rep_injective.tsum_eq h,tsum_fintype]
  simp [truncate,reduce_rep]

theorem small_rep [NeZero m] (u : 4*z.natAbs ≤ m) : (z:ZMod m).valMinAbs = z := by
  have d := mod_distance (N := m) (z := z) (by omega)
  have e : 2*((z:ZMod m).valMinAbs - z).natAbs ≤ m := by omega
  apply sub_eq_zero.mp
  rw [← mod_zero e,Int.cast_sub,ZMod.coe_valMinAbs,sub_self]

theorem rep_agrees (z : Point) : ∀ᶠ d in atTop, rep (reduce (width d) z) = z := by
  filter_upwards [eventually_ge_atTop z.1.natAbs,eventually_ge_atTop z.2.natAbs] with d p q
  exact Prod.ext (small_rep (m := width d) (z := z.1) (by unfold width; omega))
    (small_rep (m := width d) (z := z.2) (by unfold width; omega))

theorem rep_radius [NeZero m] (p : Site m) :
    (PlaneGrid m).d (0,0) p = radius (rep p).1 (rep p).2 := by
  change (↑(max ((0:ZMod m)-p.1).valMinAbs.natAbs ((0:ZMod m)-p.2).valMinAbs.natAbs):ℝ) = _
  rw [zero_sub,zero_sub,ZMod.natAbs_valMinAbs_neg,ZMod.natAbs_valMinAbs_neg]
  rfl

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
