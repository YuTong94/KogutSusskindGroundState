import KSVacuum.EllipticCoverEnergyRectangle

/-!
# Distances to rectangular translates in physical units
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

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}
variable {α : ℝ} {U : Coeff} {a : Fin 3}
  [NeZero T] [NeZero N] [NeZero M]

def representative (v : Rect T N M) : Lattice :=
  (v.1.valMinAbs,v.2.1.valMinAbs,v.2.2.valMinAbs)

def translated (v : Rect T N M) (d : Lattice) := representative v + stride T N M d

omit [NeZero T] [NeZero N] [NeZero M] in
theorem representative_eq (v : Rect T N M) : quotient T N M (representative v) = v := by
  change ((↑v.1.valMinAbs:ZMod T),(↑v.2.1.valMinAbs:ZMod N),(↑v.2.2.valMinAbs:ZMod M)) = v
  simp [ZMod.coe_valMinAbs]

omit [NeZero T] [NeZero N] [NeZero M] in
theorem translated_eq (v : Rect T N M) (d : Lattice) : quotient T N M (translated v d) = v := by
  rw [translated,map_add,representative_eq,stride_zero,add_zero]

theorem translated_inj :
    Function.Injective (Function.uncurry (translated (T := T) (N := N) (M := M))) := by
  rintro ⟨v,d⟩ ⟨w,i⟩ e
  change translated v d = translated w i at e
  have h := congrArg (quotient T N M) e
  rw [translated_eq,translated_eq] at h
  subst w
  exact Prod.ext rfl (stride_inj (representative v) e)

theorem minimal (x : ZMod N) (j : ℤ) :
    x.valMinAbs.natAbs ≤ (x.valMinAbs + j*N).natAbs ∧
    j.natAbs * N ≤ 2*(x.valMinAbs + j*N).natAbs := by
  have t := Int.natAbs_sub_le (x.valMinAbs + j*N) (x.valMinAbs)
  rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast] at t
  by_cases h : j = 0
  · simp [h]
  have u := Nat.le_mul_of_pos_left N (show 0 < j.natAbs by omega)
  have a := ZMod.natAbs_valMinAbs_le x
  omega

def distance (k : ℕ) (u : Lattice) := radius u.2.1 u.2.2 / k + u.1.natAbs

def cyclic (k : ℕ) (v : Rect T N M) := distance k (representative v)

theorem closest (k : ℕ) (v : Rect T N M) (d : Lattice) :
    cyclic k v ≤ distance k (translated v d) := by
  apply add_le_add _ (Nat.cast_le.mpr (minimal v.1 d.1).1)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (max_le_max (minimal v.2.1 d.2.1).1 (minimal v.2.2 d.2.2).1)

theorem grows (hk : 0 < k) (h : k ≤ N) (q : k ≤ M) (v : Rect T N M) (d : Lattice) :
    distance 1 d ≤ 2 * distance k (translated v d) := by
  have t := (Nat.le_mul_of_pos_right d.1.natAbs (NeZero.pos T)).trans (minimal v.1 d.1).2
  have x := (Nat.mul_le_mul_left d.2.1.natAbs h).trans (minimal v.2.1 d.2.1).2
  have y := (Nat.mul_le_mul_left d.2.2.natAbs q).trans (minimal v.2.2 d.2.2).2
  unfold distance
  rw [Nat.cast_one,div_one,mul_add]
  apply add_le_add _ (by exact_mod_cast t)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  unfold radius
  norm_cast
  rcases le_total d.2.1.natAbs d.2.2.natAbs with h|h
  · rw [max_eq_right h]
    exact y.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  rw [max_eq_left h]
  exact x.trans (Nat.mul_le_mul_left _ (le_max_left _ _))

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
