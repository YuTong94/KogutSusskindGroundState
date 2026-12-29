import KSVacuum.RectWordFactor
import KSVacuum.StarOperator

/-!
# Port numbering and the first-link term for every actual offset
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open QuotientVolume.Star

def ports : Fin 6 ≃ Port where
  toFun := ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]
  invFun p := ⟨p.1.val*2+p.2.toNat,by cases p.2 <;> simp <;> omega⟩
  left_inv := by decide
  right_inv := by decide

variable {k : ℕ}

def chosen (p : Port) (z : Sample k) := ports.symm (selectedPort p (shift z.1) (shift z.2))

def nearSlot (u : Six) (z : Sample k) : ℝ :=
  if shift z.1 = 0 ∧ shift z.2 = 0 then 0
  else u (ports.symm (startPort (shift z.1) (shift z.2)))

theorem near_slot (u : Six) (z : Sample k) : nearSlot u z = nearTerm u z := by
  rw [nearSlot,nearTerm,← ray_draw,← ray_draw]
  rcases lt_trichotomy (shift z.1) 0 with h|h|h
  · simp [h.ne,not_lt.mpr h.le,h,ray,Z,startPort,polarity]
    rfl
  · rcases lt_trichotomy (shift z.2) 0 with g|g|g
    · simp [h,g.ne,not_lt.mpr g.le,g,ray,Z,startPort,polarity]
      rfl
    · simp [h,g,ray,Z]
    simp [h,g.ne',not_lt.mpr g.le,g,ray,Z,startPort,polarity]
    rfl
  simp [h.ne',not_lt.mpr h.le,h,ray,Z,startPort,polarity]
  rfl

theorem chosen_transverse (u : Six) (z : Sample k) (p : Port)
    (h : ¬Parallel p.1 (shift z.1) (shift z.2)) :
    u (chosen p z) = nearTerm u z := by
  rw [← near_slot,chosen,selectedPort,ite_eq_right h,nearSlot,ite_eq_right]
  exact fun e => h (.inl e)

end KSVacuum.Haar.Forest.Rect
