import KSVacuum.CoverKernelThermalFrame
import KSVacuum.MicroHeatMetric
import KSVacuum.RectMarginRatio

/-!
# The three independent plaquette angles and their invariance
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal Quaternion
namespace KSVacuum.Weak.TerminalChart

open Haar Physical PW.Micro Haar.Forest.Rect Haar.Forest.Rect.Mesh Slices

variable {N M T : ℕ} (U : Haar.Forest.Rect.Edge N M T → GroupQ)
  (x : Vert N M T) (i j : Fin 3)

def angle :=
  geodesic (U (x,i) * U (x+step i,j)) (U (x,j) * U (x+step j,i))

theorem angle_swap : angle U x i j = angle U x j i :=
  geodesic_comm _ _

theorem angle_self : angle U x i i = 0 := geodesic_self _

theorem three {δ : ℝ} (p : 0 ≤ δ) :
    Round U δ ↔ ∀ x, angle U x 0 1 ≤ δ ∧ angle U x 0 2 ≤ δ ∧ angle U x 1 2 ≤ δ := by
  refine ⟨fun h x => ⟨h.2 x 0 1,h.2 x 0 2,h.2 x 1 2⟩,fun h => ⟨p,?_⟩⟩
  intro y u v
  obtain ⟨a,b,c⟩ := h y
  change angle U y u v ≤ δ
  fin_cases u <;> fin_cases v
  · exact (angle_self ..).le.trans p
  · exact a
  · exact b
  · exact (angle_swap ..).le.trans a
  · exact (angle_self ..).le.trans p
  · exact c
  · exact (angle_swap ..).le.trans b
  · exact (angle_swap ..).le.trans c
  exact (angle_self ..).le.trans p

theorem angle_frame (H : Vert N M T → GroupQ) :
    angle (changeFrame U H) x i j = angle U x i j := by
  have e (i j : Fin 3) :
      changeFrame U H (x,i) * changeFrame U H (x+step i,j) =
        (H x)⁻¹ * (U (x,i) * U (x+step i,j)) * H (x+step i+step j) := by
    simp [changeFrame,tip,mul_assoc]
  rw [angle,e,e,add_right_comm x (step j) (step i),geodesic_right,geodesic_left]
  rfl

theorem round_frame (H : Vert N M T → GroupQ) (δ : ℝ) :
    Round (changeFrame U H) δ ↔ Round U δ :=
  ⟨fun h => ⟨h.1, fun x i j => (angle_frame U x i j H).symm.le.trans (h.2 x i j)⟩,
    fun h => ⟨h.1, fun x i j => (angle_frame U x i j H).le.trans (h.2 x i j)⟩⟩

end KSVacuum.Weak.TerminalChart
