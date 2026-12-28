import KSVacuum.DigitLaw

/-!
# Common-denominator approximation of each finite conditional list

Round down every entry, then put the unassigned mass on a fixed digit.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Initialization.Law

variable {β : Type} [Fintype β] {D : ℕ} (d : 0 < D) (b : β) (p : Law β)

def units (D : ℕ) (p : Law β) (a : β) := ⌊p.mass a * D⌋₊
def down (D : ℕ) (p : Law β) (a : β) := (units D p a : ℝ) / D
def rest (D : ℕ) (p : Law β) := 1 - ∑ a, down D p a

include d in
theorem lower (a : β) : down D p a ≤ p.mass a := by
  rw [down,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (mul_nonneg (p.pos _) (by positivity))

include d in
theorem rest_pos : 0 ≤ rest D p := by
  apply sub_nonneg.mpr
  exact (sum_le_sum (fun i _ => lower d p i)).trans_eq p.total

include d in
theorem rest_small : rest D p ≤ Fintype.card β * (1/(D:ℝ)) := by
  rw [rest]
  conv_lhs => rw [← p.total,← sum_sub_distrib]
  apply (sum_le_card_nsmul _ _ (1/(D:ℝ)) ?_).trans_eq (by simp)
  intro a _
  rw [down,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity),add_comm]
  exact (Nat.lt_floor_add_one _).le

def approximate : Law β where
  mass a := down D p a + if a = b then rest D p else 0
  pos _ := add_nonneg (by unfold down; positivity) (by split; exact rest_pos d p; exact le_rfl)
  total := by rw [sum_add_distrib]; simp [rest]

theorem quantized (a : β) : ∃ k : ℕ, (approximate d b p).mass a = k / (D : ℝ) := by
  have q : ∑ i, (units D p i:ℝ) ≤ D := by
    have h := rest_pos d p
    rw [rest,sub_nonneg] at h
    simp only [down,← sum_div,div_le_iff₀ (by positivity : 0 < (D:ℝ)),one_mul] at h
    exact h
  by_cases h : a = b
  · refine ⟨units D p a + (D - ∑ i, units D p i),?_⟩
    have ht : ∑ i, units D p i ≤ D := by exact_mod_cast q
    simp only [approximate,h,ite_true,rest,down,← sum_div,Nat.cast_add,Nat.cast_sub ht,Nat.cast_sum]
    field_simp
  · exact ⟨units D p a,by simp [approximate,down,h]⟩

theorem approximate_error : (approximate d b p).error p ≤ 2 * (Fintype.card β * (1/(D:ℝ))) := by
  let z : β → ℝ := fun i => if i = b then rest D p else 0
  have k (i : β) : |(approximate d b p).mass i - p.mass i| ≤
      (p.mass i - down D p i) + z i := by
    change |down D p i + z i - p.mass i| ≤ _
    have hz : 0 ≤ z i := by unfold z; split; exact rest_pos d p; exact le_rfl
    have t := lower d p i
    rw [abs_le]
    constructor <;> linarith
  refine (sum_le_sum (s := univ) (fun i _ => k i)).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,p.total,show ∑ i, z i = rest D p by simp [z]]
  exact (show rest D p + rest D p = 2*rest D p by ring).le.trans
    (by gcongr; exact rest_small d p)

end KSVacuum.Initialization.Law
