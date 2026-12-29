import KSVacuum.CoverKernelThermalCorner

/-!
# Recognition of the closed terminal test for the logarithmic chart
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal Quaternion
namespace KSVacuum.Weak.TerminalChart

open Haar Physical PW.Micro Haar.Forest.Rect Haar.Forest.Rect.Mesh Slices

open Fin.CommRing
variable {L n : ℕ} [NeZero L] [NeZero n] (hl : 0 < L)
  (U : Terminal L n) (t : Fin n) (v : Site) (i : Axis)

theorem tests {b : ℝ} (p : 0 < b) :
    Round (latticeBonds L n U) (threshold 1 b) ↔
    (∀ t v, roundDistance (plaquette (Terminal.spatial hl U t) v) ≤ b^η) ∧
    (∀ t v i, roundDistance (mixedFace (Terminal.spatial hl U t)
      (Terminal.spatial hl U (finRotate n t))
      (fun w => reprQ (U (t,Physical.lattice hl w,none))) v i) ≤ b^η) := by
  rw [Mesh.threshold,one_mul,three _ (rpow_nonneg p.le _)]
  constructor
  · intro h
    refine ⟨fun t v => ?_,fun t v i => ?_⟩
    · rw [← space_angle]
      exact (h _).1
    rw [← mixed_angle]
    cases i
    · exact (h _).2.1
    exact (h _).2.2
  rintro ⟨a,c⟩ x
  obtain ⟨t,v,rfl⟩ := corner_cover x
  exact ⟨(space_angle hl U t v).le.trans (a t v),
    (mixed_angle hl U t v .x).le.trans (c t v .x),
    (mixed_angle hl U t v .y).le.trans (c t v .y)⟩

theorem edge_tests {b : ℝ} (p : 0 < b) (Ω : GroupQ)
    (z : Coordinates.Space hl (Fin n)) :
    Round (latticeBonds L n (edge hl Ω z)) (threshold 1 b) ↔
      (∀ j v, roundDistance (plaquette (expLinks (Coordinates.spatial hl z j) 1) v) ≤ b^η) ∧
      (∀ j v i, roundDistance (mixedFace (expLinks (Coordinates.spatial hl z j) 1)
        (expLinks (Coordinates.spatial hl z (finRotate n j)) 1)
        (timeExp (Coordinates.temporal hl z j) (twist Ω j)) v i) ≤ b^η) := by
  rw [tests hl _ p]
  simp only [edge_space,edge_time]

theorem act_tests (g : Vertex L n → GroupQ) (δ : ℝ) :
    Round (latticeBonds L n (act hl U g)) δ ↔ Round (latticeBonds L n U) δ := by
  rw [frame]
  exact round_frame ..

end KSVacuum.Weak.TerminalChart
