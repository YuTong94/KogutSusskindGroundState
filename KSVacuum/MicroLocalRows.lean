import KSVacuum.MicroLocalDecomposition
import KSVacuum.MicroLocalAlgebra

/-!
# From an array of local coefficients to the next local transport source
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {j : ℕ}

def chargeRow (r k l G : ℝ) (j : ℕ) :=
  ((univ : Finset (Fin 3)).card : ℝ)*chargeMark r k l G +
    ((range (j+1)).card : ℝ)*(((univ : Finset (Fin 3)).card : ℝ)*(2*G*G))

theorem tame_row {z : ℝ} (s : Small r) (h : Level k) (w : Level l) (u : k < l)
    (v : l < z) (b : Level p) (g : ∀ i ≤ j, Decomposition r z (faster p) C i)
    (e : SpatialEdge N M) :
    Tame r k p e.1 (chargeRow r k l (chargeSum r l z p C) j) (edgeRow j (coeff r) e) := by
  let G := chargeSum r l z p C
  have a (m : ℕ) (hm : m ≤ j) (i : Fin 3) : Tame r l p e.1 G (angularC e i (coeff r m)) :=
    (g m hm).gradient s v w b e i
  have d (i : Fin 3) := (a j le_rfl i).angular s u h b.pos e i
  have c (m : ℕ) (hm : m ∈ range (j+1)) (i : Fin 3) :=
    ((a m (Nat.le_of_lt_succ (mem_range.mp hm)) i).mul
      (a (j-m) (Nat.sub_le ..) i)).restrict s u.le
  have z' : 0 ≤ G := (a j le_rfl 0).nonneg
  have b' : 0 ≤ 2*G*G := by positivity
  refine Tame.half (Tame.add (Tame.sum (fun i _ => d i) (d 0).nonneg) ?_)
  exact Tame.sum (fun m hm => Tame.sum (fun i _ => c m hm i) b') (by positivity)

end KSVacuum.Physical.MicroEuler.Locality
