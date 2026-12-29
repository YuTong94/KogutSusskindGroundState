import KSVacuum.RectFillExchange

/-!
# Plaquette error and regularity are invariant under all vertex gauges
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (H : Vert N M T → GroupQ)

theorem frame_product :
    changeFrame U H (x,i) * changeFrame U H (x+step i,j) =
    (H x)⁻¹ * (U (x,i) * U (x+step i,j)) * H (x + step i + step j) := by
  simp [changeFrame,tip,mul_assoc]

theorem face_frame :
    dist (changeFrame U H (x,i) * changeFrame U H (x+step i,j))
      (changeFrame U H (x,j) * changeFrame U H (x+step j,i)) =
    dist (U (x,i) * U (x+step i,j)) (U (x,j) * U (x+step j,i)) := by
  rw [frame_product,frame_product,add_right_comm x (step i) (step j),shift_right,shift_left]

theorem curvature_frame :
    Curvature (changeFrame U H) δ ↔ Curvature U δ := by
  constructor <;> intro h <;> refine ⟨h.nonneg,fun x i j => ?_⟩
  · rw [← face_frame x i j H]
    exact h.face _ _ _
  rw [face_frame]
  exact h.face _ _ _

end KSVacuum.Haar.Forest.Rect
