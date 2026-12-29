import KSVacuum.RectWordSpurs

/-!
# Displacements parallel to the output segment cancel in the full group word
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)

def detour :=
  connector U x a b * walk U (offsetAt x a b) i d * (connector U (shiftAt x i d) a b)⁻¹

def Parallel (i : Fin 3) (a b : ℤ) :=
  (a = 0 ∧ b = 0) ∨ (i = 0 ∧ b = 0) ∨ (i = 1 ∧ a = 0)

theorem slide : walk U x i a * walk U (shiftAt x i a) i d *
    (walk U (shiftAt x i d) i a)⁻¹ = walk U x i d := by
  rw [walk_join,add_comm a d,← walk_join U x i d,mul_inv_cancel_right]

theorem parallel_word (h : Parallel i a b) : detour U x i a b d = walk U x i d := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [detour,connector,offsetAt]
  · simp only [detour,connector,offsetAt,walk_zero,mul_one,shift_zero]
    exact slide ..
  simp only [detour,connector,offsetAt,walk_zero,one_mul,shift_zero]
  exact slide ..

theorem offset_shift : offsetAt (shiftAt x i d) a b = shiftAt (offsetAt x a b) i d := by
  rw [offsetAt,offsetAt,shift_swap _ i d a 0,shift_swap _ i d b 1]

theorem reverse_word :
    detour U (shiftAt x i d) i a b (-d) = (detour U x i a b d)⁻¹ := by
  rw [detour,detour,offset_shift,walk_back,shift_sum,add_neg_cancel,shift_zero,
    mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

end KSVacuum.Haar.Forest.Rect
