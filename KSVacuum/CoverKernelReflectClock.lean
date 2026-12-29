import KSVacuum.CoverKernelReflectLayout

/-!
# Even and odd sites on a doubled cyclic time axis
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {T : ℕ} [NeZero T]

def evenTime (t : ZMod T) : ZMod (T*2) := ↑(t.val*2)

def oddTime (t : ZMod T) : ZMod (T*2) := evenTime t+1

omit [NeZero T] in
theorem even_nat (n : ℕ) : evenTime (n : ZMod T) = ↑(n*2) := by
  rw [evenTime,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq n T).mul_right' 2

theorem odd_next (t : ZMod T) : oddTime t+1 = evenTime (t+1) := by
  rw [show t+1 = (↑(t.val+1) : ZMod T) by rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val],
    even_nat,oddTime,evenTime,Nat.add_mul,one_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem even_value (t : ZMod T) : (evenTime t).val = t.val*2 :=
  ZMod.val_natCast_of_lt (by have := t.val_lt; omega)

theorem odd_value (t : ZMod T) : (oddTime t).val = t.val*2+1 := by
  rw [oddTime,evenTime,← Nat.cast_succ]
  exact ZMod.val_natCast_of_lt (by have := t.val_lt; omega)

def interlace (T : ℕ) [NeZero T] : ZMod T ⊕ ZMod T ≃ ZMod (T*2) :=
  Equiv.ofBijective (Sum.elim evenTime oddTime) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · rintro (a|a) (b|b) e <;> have h := congrArg ZMod.val e
      all_goals simp only [Sum.elim_inl,Sum.elim_inr,even_value,odd_value] at h
      · exact congrArg Sum.inl (ZMod.val_injective _ (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (ZMod.val_injective _ (by omega))
    rw [Fintype.card_sum,ZMod.card,ZMod.card]
    omega)

theorem interlace_prod {Y : Type} [CommMonoid Y] (F : ZMod (T*2) → Y) :
    (∏ t, F t) = ∏ t, F (evenTime t) * F (oddTime t) := by
  rw [← (interlace T).prod_comp F,Fintype.prod_sum_type,prod_mul_distrib]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
