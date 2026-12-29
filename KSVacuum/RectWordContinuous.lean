import KSVacuum.RectWordGauge

/-!
# Continuity of the unnormalized rectangular words
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star)
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem segment_cont (r : ℕ) : Continuous (fun V : Edge N M T → G => segment V x i r) := by
  induction r generalizing x with
  | zero => exact continuous_const
  | succ r ih => exact (continuous_apply (x,i)).mul (ih _)

theorem walk_cont : Continuous (fun V : Edge N M T → G => walk V x i d) := by
  cases d
  · exact segment_cont ..
  exact (segment_cont ..).inv

theorem connector_cont : Continuous (fun V : Edge N M T → G => connector V x a b) :=
  (walk_cont ..).mul (walk_cont ..)

theorem detour_cont : Continuous (fun V : Edge N M T → G => detour V x i a b d) :=
  ((connector_cont ..).mul (walk_cont ..)).mul (connector_cont ..).inv

theorem Mesh.word_cont (p : Port) :
    Continuous (fun V : Edge N M T → G => P.word V a b v p) :=
  detour_cont ..

end KSVacuum.Haar.Forest.Rect
