import KSVacuum.RectFamilyGroup

/-!
# Analytic dependence of every actual offset word
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
  (v : Vert n m l) (p : Port)
variable {U : E → Edge N M T → GroupQ} (h : ∀ e, FamilyAt z (fun t => U t e))

include h

theorem segment_family (r : ℕ) : FamilyAt z (fun t => segment (U t) x i r) := by
  induction r generalizing x with
  | zero => exact .const _
  | succ r ih => exact (h _).mul (ih _)

theorem walk_family : FamilyAt z (fun t => walk (U t) x i d) := by
  cases d with
  | ofNat r => exact segment_family _ _ h r
  | negSucc r => exact (segment_family _ _ h (r+1)).inv

theorem connector_family : FamilyAt z (fun t => connector (U t) x a b) :=
  (walk_family _ _ _ h).mul (walk_family _ _ _ h)

theorem detour_family : FamilyAt z (fun t => detour (U t) x i a b d) :=
  ((connector_family _ _ _ h).mul (walk_family _ _ _ h)).mul
    (connector_family _ _ _ h).inv

theorem Mesh.word_family : FamilyAt z (fun t => P.word (U t) a b v p) :=
  detour_family _ _ _ _ _ h

theorem outgoing_family : FamilyAt z (fun t => outgoingValue (U t) x p) := by
  by_cases q : p.2 = true
  · simp only [outgoingValue,q,ite_true]
    exact (h _).inv
  simp only [outgoingValue,ite_eq_right q]
  exact h _

end KSVacuum.Haar.Forest.Rect
