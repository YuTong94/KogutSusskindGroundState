import KSVacuum.MicroLocalGradient
import KSVacuum.MicroLocalRows

/-!
# Tiling comparison for the localized Laplace and gradient product terms
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}
variable {w : ℝ} {i : ℕ}

theorem parallel_row (s : Small r) (b : Level k) (t : Level z) (u : k < z) (v : z < w)
    (g : Level p) (fit : FitsWindow n m l (4*j)) (d : ∀ l ≤ i, Decomposition r w (faster p) C l)
    (y : ∀ l ≤ i, Matching h j r w (faster p) C l) (e : SpatialEdge N M) :
    Parallel h j r k p e.1 (chargeRow r k z (chargeSum r z w p C) i)
      (edgeRow i (coeff r) (downEdge h e)) (edgeRow i (coeff r) e) := by
  let G := chargeSum r z w p C
  have grad (l : ℕ) (hl : l ≤ i) (a : Fin 3) :=
    (y l hl).gradient (d l hl) s t v g fit e a
  have z' : 0 ≤ G := (grad i le_rfl 0).base.nonneg
  have lap (a : Fin 3) := (grad i le_rfl a).angular s b u g.pos fit
    (e := e) (NearSite.refl e.1 j) a
  have pair (l : ℕ) (hl : l ∈ range (i+1)) (a : Fin 3) :=
    ((grad l (Nat.le_of_lt_succ (mem_range.mp hl)) a).mul
      (grad (i-l) (Nat.sub_le ..) a)).restrict s u.le
  have b' : 0 ≤ 2*G*G := by positivity
  refine Parallel.half (Parallel.add (Parallel.sum (fun a _ => lap a) (lap 0).base.nonneg) ?_)
  exact Parallel.sum (fun l hl => Parallel.sum (fun a _ => pair l hl a) b') (by positivity)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
