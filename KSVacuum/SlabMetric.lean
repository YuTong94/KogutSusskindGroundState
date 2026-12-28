import KSVacuum.SlabConjugate
import KSVacuum.HessianTorus

/-!
# The fine periodic metric and the actual locations of retained knots
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
open Hessian

abbrev PlaneGrid (N : ℕ) := (Hessian.Grid.cycle N).box (Hessian.Grid.cycle N)

def knot (g : AxisMap k) (N : ℕ) (i : ZMod m) : ZMod N := g.t i.val
def anchor (g f : AxisMap k) (N : ℕ) (i : ZMod m × ZMod m) := (knot g N i.1,knot f N i.2)

theorem reduction_dist (z : ℤ) : (z:ZMod N).valMinAbs.natAbs ≤ z.natAbs := by
  have a (n : ℕ) : (n:ZMod N).valMinAbs.natAbs ≤ n := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    apply (min_le_left _ _).trans
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  rcases le_total 0 z with h|h
  · conv_lhs => rw [show z = ((z.natAbs:ℕ):ℤ) by omega,Int.cast_natCast]
    exact a _
  · have e : z = -((z.natAbs:ℕ):ℤ) := by omega
    conv_lhs => rw [e,Int.cast_neg,Int.cast_natCast,ZMod.natAbs_valMinAbs_neg]
    exact a _

theorem cycle_dist (x y : ℤ) :
    (Hessian.Grid.cycle N).dist (x:ZMod N) (y:ZMod N) ≤ (x-y).natAbs := by
  simpa only [Int.cast_sub,Hessian.Grid.cycle] using reduction_dist (N := N) (x-y)

omit [NeZero N] [NeZero m] in
theorem knot_gap (g : AxisMap k) (x : ℤ) (n : ℕ) :
    (k:ℤ)*n ≤ g.t (x+n) - g.t x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    linarith [(g.span (x+n)).1]

theorem cycle_value {z : ℤ} (hz : 0 ≤ z) (hN : z < N) :
    (z:ZMod N).valMinAbs.natAbs = min z.toNat (N-z.toNat) := by
  have h : (z:ZMod N).val = z.toNat := by
    rw [← Int.toNat_of_nonneg hz, Int.cast_natCast, ZMod.val_natCast]
    simp only [Int.toNat_natCast,Nat.mod_eq_of_lt (by omega : z.toNat < N)]
  rw [ZMod.valMinAbs_natAbs_eq_min,h]

theorem knot_separation_of_le (h : g.Regular m N) {i j : ZMod m} (hij : j.val ≤ i.val) :
    k * (Hessian.Grid.cycle m).dist i j ≤
      (Hessian.Grid.cycle N).dist (knot g N i) (knot g N j) := by
  let z := g.t i.val - g.t j.val
  have a : (k:ℤ)*(i.val-j.val : ℤ) ≤ z := by
    have d := knot_gap g j.val (i.val-j.val)
    rw [Nat.cast_sub hij, add_sub_cancel] at d
    exact d
  have b : (k:ℤ)*((m:ℤ) - (i.val-j.val : ℤ)) ≤ N-z := by
    have e := knot_gap g i.val (m-(i.val-j.val))
    have g' := i.val_lt
    rw [Nat.cast_sub (by omega),Nat.cast_sub hij,
      show (i.val:ℤ) + ((m:ℤ) - (i.val-j.val : ℤ)) = j.val + (m:ℤ) by ring,h.knot] at e
    unfold z
    linarith
  have hz : 0 ≤ z := le_trans (mul_nonneg (by omega) (by omega)) a
  have hz' : z < N := by
    have e := g.large
    have f := i.val_lt
    have l := mul_pos (show 0 < (k:ℤ) by omega) (show 0 < (m:ℤ) - (i.val-j.val : ℤ) by omega)
    omega
  have f := i.val_lt
  change k * (i-j).valMinAbs.natAbs ≤ (knot g N i - knot g N j).valMinAbs.natAbs
  rw [show knot g N i - knot g N j = (z:ZMod N) from (Int.cast_sub ..).symm,
    cycle_value hz hz', show i-j = (((i.val:ℤ)-j.val:ℤ):ZMod m) by simp,
    cycle_value (by omega) (by omega),← Nat.mul_min_mul_left]
  apply le_min
  · apply (min_le_left _ _).trans
    exact_mod_cast (show (k:ℤ)*(((i.val:ℤ)-j.val).toNat:ℤ) ≤ (z.toNat:ℤ) from by
      rw [Int.toNat_of_nonneg hz,Int.toNat_of_nonneg (by omega)]; exact a)
  · apply (min_le_right _ _).trans
    rw [← Int.ofNat_le]
    push_cast [Nat.cast_sub (by omega : z.toNat ≤ N),
      Nat.cast_sub (by omega : ((i.val:ℤ)-j.val).toNat ≤ m)]
    rw [Int.toNat_of_nonneg hz,Int.toNat_of_nonneg (by omega)]
    exact b

theorem knot_separation (h : g.Regular m N) (i j : ZMod m) :
    k * (Hessian.Grid.cycle m).dist i j ≤
      (Hessian.Grid.cycle N).dist (knot g N i) (knot g N j) := by
  rcases le_total j.val i.val with a|a
  · exact knot_separation_of_le h a
  rw [Hessian.Grid.sym, Hessian.Grid.sym (Hessian.Grid.cycle N)]
  exact knot_separation_of_le h a

theorem anchor_separation (h : g.Regular m N) (b : f.Regular m N)
    (i j : ZMod m × ZMod m) :
    (k:ℝ) * (PlaneGrid m).d i j ≤ (PlaneGrid N).d (anchor g f N i) (anchor g f N j) := by
  rw [Hessian.Grid.d,Hessian.Grid.d,← Nat.cast_mul,Nat.cast_le]
  change k * max _ _ ≤ max _ _
  rw [← Nat.mul_max_mul_left]
  exact max_le_max (knot_separation h _ _) (knot_separation b _ _)

end KSVacuum.Uneven.Slab
