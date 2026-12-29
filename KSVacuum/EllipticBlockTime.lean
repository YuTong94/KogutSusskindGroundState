import KSVacuum.EllipticCascadePlane

/-!
# Chronological enumeration of the refined time circle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime Fin.CommRing

def address (p : ℕ) [NeZero p] (t : Fin T) (j : ℕ) : Fin (T*p) :=
  (Nat.cast (j+p*t.val) : Fin (T*p))

theorem address_next (p : ℕ) [NeZero p] (t : Fin T) (j : ℕ) :
    address p t (j+1) = address p t j + 1 := by
  simp only [address,add_right_comm j 1,Nat.cast_add,Nat.cast_one]

theorem address_last (p : ℕ) [NeZero p] (t : Fin T) :
    address p t p = address p (t+1) 0 := by
  have d : (t+1).val = (t.val+1)%T := by
    have e : (Nat.cast (t.val+1):Fin T) = t+1 := by rw [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]
    exact (congrArg Fin.val e).symm.trans (Fin.val_natCast _ _)
  rw [Fin.ext_iff,address,address,Fin.val_natCast,Fin.val_natCast,zero_add,d,
    add_comm p,← Nat.mul_succ,Nat.mul_comm T p,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
    Nat.mod_mod]

theorem address_fin (t : Fin T) (x : Fin p) : address p t x.val = finProdFinEquiv (t,x) := by
  rw [address,← finProdFinEquiv_apply_val (t,x),Fin.cast_val_eq_self]

theorem address_sum {E : Type} [AddCommMonoid E] (F : Fin (T*p) → E) :
    ∑ z, F z = ∑ t : Fin T, ∑ j ∈ range p, F (address p t j) := by
  rw [← (finProdFinEquiv (m := T) (n := p)).sum_comp F,Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => F (address p t j)) p]
  simp only [address_fin]

theorem backward_sum {E : Type} [AddCommMonoid E] (F : Fin (T*p) → E) :
    ∑ z, F z = ∑ t : Fin T, ∑ j ∈ range p, F (-address p t j) := by
  rw [← Equiv.sum_comp (Equiv.neg _) F,address_sum]
  rfl

def hold (p : ℕ) [NeZero p] {E : Type} (v : Fin T → E) (z : Fin (T*p)) :=
  v (finProdFinEquiv.symm z).1

theorem hold_at {E : Type} (v : Fin T → E) (t : Fin T) (hj : j < p) :
    hold p v (address p t j) = v t := by
  have e := address_fin t (⟨j,hj⟩ : Fin p)
  rw [hold,show address p t j = _ from e,Equiv.symm_apply_apply]

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
