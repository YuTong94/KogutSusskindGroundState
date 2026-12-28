import KSVacuum.SquareGrid

/-!
# Two disjoint taper supports on a periodic grid
-/

noncomputable section
open Set NormedSpace
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {r s t d e : ℝ} {u v : GroupQ}

variable {ι V : Type} {U W : ι → GroupQ} {b : ι → ℝ}

variable {A B : Set ι}

namespace Grid
variable {G : Grid V ι}

structure Taper (G : Grid V ι) (A : Set ι) (r : ℝ) where
  scale : ι → ℝ
  range : ∀ i, scale i ∈ Icc (0:ℝ) 1
  fixed : ∀ i ∈ A, scale i = 1
  gentle : ∀ f ∈ G.faces, f.Gentle scale r

structure Separated (G : Grid V ι) (A B : Set ι) (r : ℝ) where
  left : G.Taper A r
  right : G.Taper B r
  first : ∀ i ∈ A, right.scale i = 0
  second : ∀ i ∈ B, left.scale i = 0
  remote : ∀ f ∈ G.faces, (∀ i ∈ f.edges, left.scale i = 0) ∨
    ∀ i ∈ f.edges, right.scale i = 0
  disjoint : Disjoint (G.vertices A) (G.vertices B)

def small (U : ι → GroupQ) (r : ℝ) := ∀ i, ‖reprQ (U i) - 1‖ ≤ r

theorem Taper.regular (v : G.Taper A r) (a : G.regular U d) (h : small U r) :
    G.regular (attenuate v.scale U) (d+72*r^2) :=
  fun f hf => (f.taper_bound (fun i _ => h i) v.range (v.gentle f hf)).trans
    (add_le_add_left (a f hf) _)

namespace Separated
variable (v : G.Separated A B r)

def join (U W : ι → GroupQ) (i : ι) :=
  attenuate v.left.scale U i * attenuate v.right.scale W i

theorem agrees_left (U W : ι → GroupQ) {i : ι} (a : i ∈ A) :
    v.join U W i = U i := by
  rw [join,attenuate,attenuate,v.left.fixed i a,v.first i a,taper_one,taper_zero,mul_one]

theorem agrees_right (U W : ι → GroupQ) {i : ι} (a : i ∈ B) :
    v.join U W i = W i := by
  rw [join,attenuate,attenuate,v.right.fixed i a,v.second i a,taper_one,taper_zero,one_mul]

theorem regular (a : G.regular U d) (h : small U r) (b : G.regular W d) (k : small W r) :
    G.regular (v.join U W) (d+72*r^2) := by
  intro f hf
  rcases v.remote f hf with e|e
  · apply le_trans _ (v.right.regular b k f hf)
    apply le_of_eq
    refine f.same fun i hi => ?_
    rw [join,attenuate,e _ hi,taper_zero,one_mul]
  apply le_trans _ (v.left.regular a h f hf)
  apply le_of_eq
  refine f.same fun i hi => ?_
  simp only [join,attenuate,e _ hi,taper_zero,mul_one]

end Separated
end Grid
end KSVacuum.Bands.Geometry
