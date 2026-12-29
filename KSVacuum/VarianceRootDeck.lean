import KSVacuum.VarianceRootDeckRows

/-!
# Deck invariance of the physical classical energy and its local translates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T N' M' T' k d : ℕ}
  {φ : Vert N' M' T' → Vert N M T}
  {U : Edge N M T → GroupQ} {x : Vert N' M' T'} {i : Fin 3}
variable {n m l X Y : ℕ} {u v : Energy.Lattice}
  {g f : Uneven.AxisMap k} {c B β : ℝ}
  {D : Responses g f c} {G : Entries} {F : Coefficient d}
  (q₁ : g.Repeats n X) (q₂ : f.Repeats m Y) (grid : CompleteGrid g f c B β) (hc : 0 < c)
variable (h : ParentTiling n m l N M T)
variable [NeZero N] [NeZero M] [NeZero T]

namespace ParentTiling

section Projection
variable [NeZero n] [NeZero m] [NeZero l]

theorem projected_root (x : Vert N M T) :
    project n m l (root x) = project n m l (root (h.vertex x)) := by
  rw [root_projects,← h.vertex_project,root_projects]

theorem evaluate_project (hf : RepeatingEntry n m l F) (V : Edge n m l → GroupQ)
    (x : Vert N M T) :
    evaluate F (root x) (V ∘ h.edge) = evaluate F (root (h.vertex x)) V :=
  h.moves.tensor V (h.projected_root x) (by rw [root_projects,root_projects]) hf

include q₁ q₂ grid hc in
theorem datum_project (V : Edge n m l → GroupQ) (x : Vert N M T) (a : Fin 3) :
    D.value (root x) (datum (root x) (V ∘ h.edge) a) =
      D.value (root (h.vertex x)) (datum (root (h.vertex x)) V a) :=
  h.moves.quadratic V q₁ q₂ grid hc (h.projected_root x)
    (by rw [root_projects,root_projects]) a

end Projection

variable (U) (z : Vert N M T) (hz : h.vertex z = 0)
include hz

theorem translated_root (x : Vert N M T) :
    project n m l (root x) = project n m l (root (x+z)) := by
  rw [← h.vertex_project,← h.vertex_project (root (x+z)),root_projects,root_projects,
    h.vertex_add,hz,add_zero]

theorem evaluate_shift (hf : RepeatingEntry n m l F) (x : Vert N M T) :
    evaluate F (root x) (U ∘ fun e : Edge N M T => (e.1+z,e.2)) =
      evaluate F (root (x+z)) U :=
  (moves_add z).tensor U (h.translated_root z hz x) (by rw [root_projects,root_projects]) hf

theorem term_shift (hf : RepeatingEntry n m l F) :
    term F (U ∘ fun e : Edge N M T => (e.1+z,e.2)) = term F U := by
  simp only [Series.term,h.evaluate_shift U z hz hf]
  exact Equiv.sum_comp (Equiv.addRight z) (fun x => evaluate F (root x) U)

include q₁ q₂ grid hc

theorem datum_shift (x : Vert N M T) (a : Fin 3) :
    D.value (root x) (datum (root x) (U ∘ fun e : Edge N M T => (e.1+z,e.2)) a) =
      D.value (root (x+z)) (datum (root (x+z)) U a) :=
  (moves_add z).quadratic U q₁ q₂ grid hc (h.translated_root z hz x)
    (by rw [root_projects,root_projects]) a

theorem classicalPart_shift :
    classicalPart D (U ∘ fun e : Edge N M T => (e.1+z,e.2)) = classicalPart D U := by
  simp only [classicalPart,h.datum_shift U q₁ q₂ grid hc z hz]
  exact sum_congr rfl fun a _ =>
    Equiv.sum_comp (Equiv.addRight z) (fun x => D.value (root x) (datum (root x) U a))

omit hz in
theorem classicalEnergy_shift (g₀ : RepeatingClassical n m l G) (σ : ℝ)
    (V : Edge N M T → GroupQ) (y : Vert N M T) (e : h.vertex y = 0) :
    classicalEnergy D G σ (V ∘ fun e : Edge N M T => (e.1+y,e.2)) = classicalEnergy D G σ V := by
  rw [classicalEnergy,classicalEnergy,h.classicalPart_shift V q₁ q₂ grid hc y e]
  have a : higher G (V ∘ fun e : Edge N M T => (e.1+y,e.2)) = higher G V :=
    sum_congr rfl fun d hd => h.term_shift V y e (g₀ d hd)
  rw [a]

end ParentTiling

end KSVacuum.Haar.Forest.Rect.Mesh
