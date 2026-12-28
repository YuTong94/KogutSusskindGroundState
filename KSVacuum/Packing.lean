import KSVacuum.Rows
import KSVacuum.Potential

/-!
# Packing transverse tents on an uneven grid

For fixed second draw, every first draw occupies a separate point of the
associated knot interval. Reducing modulo the fine period and translating
by the second draw preserve injectivity. This yields the column bound.
-/

noncomputable section
namespace KSVacuum

theorem periodic_residue {α : Type*} {N : ℕ} (hn : 0 < N) {f : ℤ → α}
    (h : Function.Periodic f (N : ℤ)) (a : ℤ) : f (residue hn a).val = f a := by
  have hs := (h.int_mul (a / N)).sub_eq a
  rw [residue_cast, Int.emod_def, mul_comm]
  simpa only [Int.cast_id] using hs

namespace Grid

variable {N K : ℕ} (s : Grid N K)

include s in
theorem fine_pos : 0 < N := s.pos.trans_le s.le

def slot (w : Fin K × Fin s.pitch) : ℤ := s.knot w.1.val + w.2.val

theorem slot_lt_next (w : Fin K × Fin s.pitch) :
    s.slot w < s.knot (w.1.val + 1) := by
  have h := s.knot_step w.1.val
  have hv := w.2.isLt
  unfold slot
  omega

theorem slot_bounds (w : Fin K × Fin s.pitch) : 0 ≤ s.slot w ∧ s.slot w < N := by
  have hl := s.knot_mono (show (0 : ℤ) ≤ w.1.val by omega)
  have hu := s.knot_mono (show (w.1.val : ℤ) + 1 ≤ K by omega)
  have he : s.knot K = N := by simpa using s.knot_period 0
  rw [s.knot_zero] at hl
  rw [he] at hu
  exact ⟨add_nonneg hl (Int.natCast_nonneg _), (s.slot_lt_next w).trans_le hu⟩

theorem slot_mono {w z : Fin K × Fin s.pitch} (h : w.1.val < z.1.val) :
    s.slot w < s.slot z := by
  have k := s.knot_mono (show (w.1.val : ℤ) + 1 ≤ z.1.val by omega)
  exact ((s.slot_lt_next w).trans_le k).trans_le (le_add_of_nonneg_right (by omega))

theorem slot_injective : Function.Injective s.slot := by
  intro w z hw
  have e : w.1.val = z.1.val := by
    rcases lt_trichotomy w.1.val z.1.val with h | h | h
    · exact False.elim ((s.slot_mono h).ne hw)
    · exact h
    · exact False.elim ((s.slot_mono h).ne hw.symm)
  apply Prod.ext (Fin.ext e)
  apply Fin.ext
  rw [slot, slot, e] at hw
  omega

def position (b : ℤ) (w : Fin K × Fin s.pitch) : Fin N :=
  residue s.fine_pos (s.slot w - b)

theorem position_injective (b : ℤ) : Function.Injective (s.position b) := by
  intro w z e
  have hm := congrArg (fun t : Fin N => (t.val : ℤ)) e
  simp only [position, residue_cast, sub_eq_add_neg] at hm
  have hm' := Int.ModEq.add_right_cancel (Int.ModEq.refl (-b)) (n := (N : ℤ)) hm
  change s.slot w % (N : ℤ) = s.slot z % (N : ℤ) at hm'
  rw [Int.emod_eq_of_lt (s.slot_bounds w).1 (s.slot_bounds w).2,
      Int.emod_eq_of_lt (s.slot_bounds z).1 (s.slot_bounds z).2] at hm'
  exact s.slot_injective hm'

theorem disjoint_sum {f : ℤ → ℝ} (h : Function.Periodic f (N : ℤ))
    (hn : ∀ k, 0 ≤ f k) (b : ℤ) :
    (∑ j : Fin K, ∑ a : Fin s.pitch, f (s.knot j.val + a.val - b)) ≤
      ∑ j : Fin N, f j.val := by
  let t := Finset.univ.image (s.position b)
  have e : (∑ j ∈ t, f (j.val : ℤ)) =
      ∑ j : Fin K, ∑ a : Fin s.pitch, f (s.knot j.val + a.val - b) := by
    unfold t
    rw [Finset.sum_image (s.position_injective b).injOn, Fintype.sum_prod_type]
    simp only [position, periodic_residue s.fine_pos h, slot]
  rw [← e]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => hn _)

theorem tent_sum {f : ℤ → ℝ} (h : Function.Periodic f (N : ℤ))
    (hn : ∀ k, 0 ≤ f k) :
    (∑ j : Fin K, ∑ t : Draw s.pitch, f (s.knot j.val + shift t)) ≤
      (s.pitch : ℝ) * ∑ j : Fin N, f j.val := by
  simp only [Fintype.sum_prod_type_right, shift, ← add_sub_assoc]
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun b (_ : b ∈ (Finset.univ : Finset (Fin s.pitch))) => s.disjoint_sum h hn b.val))

end Grid
end KSVacuum
