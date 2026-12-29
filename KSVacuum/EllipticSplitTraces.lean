import KSVacuum.EllipticSplitMinimum

/-!
# A minimizing chain agrees with the single-slab solution up to a gradient
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {p : ℕ} {Z : Finset (Site N)}

namespace SplitTime
variable (w : Level k r (p:ℝ)⁻¹)

namespace Pieces
variable (A : Pieces r c N) (hc : 0 < c) (h : A.Joins p Q U)
  (he : A.value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U)

def residual (k : ℕ) (Q U : Slice N) (p j : ℕ) :=
  (A.plane j).field + G r 0 N (A.shift Q j) - Elliptic.path k c (time p j) Q U

omit [NeZero N] in
theorem trace_of_vanishes {u v : Fields N} (a : Vanishes (u - v)) (hi : i ≠ 2) :
    component i N u = component i N v := by
  rw [Vanishes,map_sub,map_sub,sub_eq_zero,sub_eq_zero] at a
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact a.1
  exact a.2

theorem initial (Q U : Slice N) (j : ℕ) (hi : i ≠ 2) :
    component i N ((part w c Q U j).gap (A.path j) (A.shift Q j) 0) =
      component i N (A.residual k Q U p j) := by
  rw [Segment.gap,zero_smul,add_zero,Segment.X,Segment.time_zero,residual,
    map_sub,map_add,trace_of_vanishes (A.path j).left hi,map_sub,map_add]
  rfl

theorem final (Q U : Slice N) (j : ℕ) (hi : i ≠ 2) :
    component i N ((part w c Q U j).gap (A.path j) (A.shift Q j) 1) =
      component i N (A.residual k Q U p (j+1)) := by
  rw [Segment.gap,one_smul,← A.move,Segment.X,Segment.time_one,residual,next,
    map_sub,map_add,trace_of_vanishes (A.path j).right hi,map_sub,map_add]
  rfl

include hc h he w in
theorem traces {j : ℕ} (hj : j ≤ p) (hi : i ≠ 2) :
    component i N (A.residual k Q U p j) = 0 := by
  induction j with
  | zero =>
    rw [residual,zero,A.start,map_zero,add_zero,path_zero,map_sub,trace_of_vanishes h.first hi,
      sub_self]
  | succ j ih =>
    rw [← A.final w Q U j hi,
      Segment.gap_constant _ _ _ hc (A.zero_excess w hc h he hj) hi (by simp),A.initial w Q U j hi]
    exact ih (by omega)

include hc h he in
theorem path_eq {j : ℕ} (hj : j < p) (hi : i ≠ 2) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    component i N ((A.path j).X t) =
      component i N ((part w c Q U j).fieldAt (A.plane j) (A.shift Q j) t) := by
  have a := (part w c Q U j).gap_constant (A.path j) (A.shift Q j) hc
    (A.zero_excess w hc h he hj) hi ht
  rw [A.initial w Q U j hi,A.traces w hc h he hj.le hi,Segment.gap,map_sub,map_add,
    sub_eq_zero,← eq_sub_iff_add_eq] at a
  rw [a,Segment.fieldAt,map_sub]

end Pieces

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
