import KSVacuum.ConnectorError
import KSVacuum.RegularBlock

/-!
# One-sided tails of the discrete tent

Use a reflection of the upper triangle to bound twice its area.
The constants leave room for unequal knot lengths.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

def High (k : ℕ) := {a : Draw k // 2*(k:ℤ) < 5*shift a}

instance (k : ℕ) : Fintype (High k) := by unfold High; infer_instance

def side (k : ℕ) := k - 2*k/5

def triangle (a : High k) : Draw (side k) :=
  (⟨a.val.1.val - 2*k/5,by
    have h := a.property
    unfold shift at h
    unfold side
    omega⟩,
   ⟨a.val.2.val,by
    have h := a.property
    unfold shift at h
    unfold side
    omega⟩)

theorem ordered (a : High k) : (triangle a).2 < (triangle a).1 := by
  have h := a.property
  unfold shift at h
  change a.val.2.val < a.val.1.val - 2*k/5
  omega

theorem triangle_inj : Function.Injective (triangle (k := k)) := by
  intro a b h
  have t := congrArg (fun x => x.1.val) h
  have u := congrArg (fun x => x.2.val) h
  have a' := a.property
  have b' := b.property
  unfold shift at a' b'
  apply Subtype.ext
  exact Prod.ext (Fin.ext (by dsimp only [triangle] at t; omega)) (Fin.ext u)

def reflect : Bool × High k → Draw (side k)
  | (false,a) => triangle a
  | (true,a) => (triangle a).swap

theorem reflect_inj : Function.Injective (reflect (k := k)) := by
  rintro ⟨b,a⟩ ⟨c,d⟩ h
  cases b <;> cases c
  · exact Prod.ext rfl (triangle_inj h)
  · have e := ordered a
    rw [show triangle a = (triangle d).swap from h] at e
    exact False.elim (lt_asymm e (ordered d))
  · have e := ordered d
    rw [show triangle d = (triangle a).swap from h.symm] at e
    exact False.elim (lt_asymm e (ordered a))
  exact Prod.ext rfl (triangle_inj (Prod.swap_injective h))

theorem count_tail (hk : 100 ≤ k) : 5 * Fintype.card (High k) ≤ k^2 := by
  have h := Fintype.card_le_of_injective _ (reflect_inj (k := k))
  simp only [Draw,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  have a : 8 * side k ≤ 5*k := by unfold side; omega
  nlinarith [Nat.pow_le_pow_left a 2]

end KSVacuum.Uneven
