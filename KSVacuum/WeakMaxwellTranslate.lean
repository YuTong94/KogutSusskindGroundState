import KSVacuum.WeakMaxwellRestore

/-!
# A measurable minimizing shift in the original free coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
variable {P : Mesh d N N (S*d) M M S} {I J K : Type}
  [Fintype I] [Fintype J] [Fintype K]
variable {p q : ℕ} {g f : Uneven.AxisMap p} {u v : Uneven.AxisMap q}
    {c C : ℝ} {D : Responses g f c} {E : Responses u v c}
variable {a : Anchors (NeZero.pos N) (NeZero.pos M)} {w : a.Crossings}
variable (Ω : GroupQ)
variable {b : Block.Data I J (a.Lost S d → ℝ) (Circle.Data N (S*d)) (Circle.Data M S) (K → ℝ)}
variable (h : Anchors.Adapted w (NeZero.pos d) (finRotate S) (seamAction Ω) b (readCircle P Ω))
variable (s : PeriodicStep P D E C)
variable (addFree : ∀ x y, b.free (x+y) = b.free x + b.free y)

include h s addFree

theorem measurable_translation :
    ∃ R : Angles (NeZero.pos M) S → (K → ℝ), Measurable R ∧
      ∀ (y : Angles (NeZero.pos M) S) (z : K → ℝ),
      (d:ℝ) * circleCost D Ω (b.restore d (NeZero.pos d)
        (Circle.representative (NeZero.pos M) y) z) =
        circleCost E Ω (Circle.representative (NeZero.pos M) y) +
          (d:ℝ) * circleCost D Ω (b.U d (NeZero.pos d) (z-R y)) := by
  obtain ⟨F,t⟩ := s.select Ω
  let V := Circle.representative (T := S) (NeZero.pos M)
  let R := fun y => (b.block d (NeZero.pos d) (F (V y))).2.2
  refine ⟨R,?_,fun y z => restore_translate Ω h s addFree (V y) (R y) z ?_⟩
  · have m : Measurable F := F.continuous_of_finiteDimensional.measurable
    exact ((b.block d (NeZero.pos d)).measurable.comp (m.comp representative_meas)).snd.snd
  · exact restore_base Ω h s (F (V y)) (V y) (t (V y)).1 (t (V y)).2

omit h s addFree in
theorem prices {a e q p : ℝ} (u : (d:ℝ)*a = e + (d:ℝ)*q) :
    a/p = e/(d*p) + q/p := by
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [← div_div,← add_div]
  exact congrArg (fun z => z/p) (by field_simp; linarith)

end KSVacuum.QuotientVolume.Torus
