import KSVacuum.RectLocalExpansion

/-!
# Torus neighborhoods of elementary shifts and the two forest endpoints
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

theorem near_shift (a : ℤ) : Near a.natAbs x (shiftAt x i a) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [move_x]
    exact ⟨⟨a,le_rfl,rfl⟩,.refl _,.refl _⟩
  · rw [move_y]
    exact ⟨.refl _,⟨a,le_rfl,rfl⟩,.refl _⟩
  rw [move_t]
  exact ⟨.refl _,.refl _,⟨a,le_rfl,rfl⟩⟩

theorem near_add : Near 1 x (x+step i) := by
  simpa only [shift_one,Int.natAbs_one] using near_shift (x := x) i 1

theorem near_sub : Near 1 x (x-step i) := by
  simpa only [shift_neg_one,Int.natAbs_neg,Int.natAbs_one] using near_shift (x := x) i (-1)

theorem near_tip (e : Edge N M T) : Near 1 e.1 (tip e) := near_add _

theorem near_outgoing : Near 1 x (outgoing x p).1 := by
  unfold outgoing
  split
  · exact near_sub _
  exact .refl _

theorem near_offset (a b : ℤ) :
    Near (a.natAbs + b.natAbs) x (offsetAt x a b) := (near_shift 0 a).trans (near_shift 1 b)

theorem Mesh.near_parent : Near 1 x (P.parent x) := by
  unfold parent
  split
  · exact near_add _
  exact near_sub _

theorem Mesh.near_link : Near 1 x (P.link x).1 := by
  unfold link
  split
  · exact .refl _
  exact P.near_parent

end KSVacuum.Haar.Forest.Rect
