import KSVacuum.RectWordPorts

/-!
# Offset-by-offset identification of the selected link with the linear crossing sum
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open QuotientVolume.Star
variable {k : ℕ} (u : Six) (z : Sample k) (ε : Bool)

def signedPitch (k : ℕ) (ε : Bool) : ℤ := if ε then -(k:ℤ) else k

theorem chosen_x (hk : 0 < k) :
    u (chosen (0,ε) z) = nearTerm u z +
      straight (u 0) (u 1) (signedPitch k ε) z.1 * Z z.2 := by
  by_cases h : shift z.2 = 0
  · have eq : u (ports.symm (0,ε)) = ray (u 0) (u 1) (signedPitch k ε) := by
      cases ε <;> simp [ray,signedPitch,hk] <;> rfl
    have w : Parallel 0 (shift z.1) (shift z.2) := .inr (.inl ⟨rfl,h⟩)
    rw [chosen,selectedPort,ite_eq_left w,eq,nearTerm,straight,← ray_draw _ _ z.2]
    simp [h,ray,Z]
  rw [chosen_transverse u]
  · simp [Z,h]
  simp [Parallel,h]

theorem chosen_y (hk : 0 < k) :
    u (chosen (1,ε) z) = nearTerm u z +
      Z z.1 * straight (u 2) (u 3) (signedPitch k ε) z.2 := by
  by_cases h : shift z.1 = 0
  · have eq : u (ports.symm (1,ε)) = ray (u 2) (u 3) (signedPitch k ε) := by
      cases ε <;> simp [ray,signedPitch,hk] <;> rfl
    have w : Parallel 1 (shift z.1) (shift z.2) := .inr (.inr ⟨rfl,h⟩)
    rw [chosen,selectedPort,ite_eq_left w,eq,nearTerm,straight,← ray_draw _ _ z.1]
    simp [h,ray,Z]
  rw [chosen_transverse u]
  · simp [Z,h]
  simp [Parallel,h]

theorem chosen_t :
    u (chosen (2,ε) z) = nearTerm u z + u (ports.symm (2,ε)) * (Z z.1 * Z z.2) := by
  by_cases w : shift z.1 = 0 ∧ shift z.2 = 0
  · have a : Parallel 2 (shift z.1) (shift z.2) := .inl w
    rw [chosen,selectedPort,ite_eq_left a,← near_slot,nearSlot,ite_eq_left w]
    simp [Z,w.1,w.2]
  rw [chosen_transverse u]
  · by_cases h : shift z.1 = 0
    · simp [Z,show shift z.2 ≠ 0 from fun e => w ⟨h,e⟩]
    simp [Z,h]
  simp [Parallel,w]

end KSVacuum.Haar.Forest.Rect
