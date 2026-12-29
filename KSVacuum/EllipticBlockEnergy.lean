import KSVacuum.EllipticBlockGradient

/-!
# A lower bound for every refined cyclic history with fixed coarse traces
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

variable (r : ℕ) (c : ℝ) (V : Fin (T*p) → Slice N)

def plane (V : Fin (T*p) → Slice N) (t : Fin T) (j : ℕ) := V (-address p t j)

def pieces (t : Fin T) : Pieces r c N where
  plane := plane V t
  path j := interpolant r c (plane V t j) (plane V t (j+1))

theorem joins (t : Fin T) : (pieces r c V t).Joins p (compress p V (-t)) (compress p V (-t-1)) where
  first := by
    simp only [pieces,plane,compress,pack,neg_neg]
    exact fill_zero _ _
  last := by
    simp only [pieces,plane,compress,pack,address_last,neg_sub,sub_neg_eq_add,add_comm (1:Fin T)]
    exact fill_zero _ _
  total := (pack_sum (forward V) t).symm

theorem piece_value (t : Fin T) (j : ℕ) :
    ((pieces r c V t).path j).value =
      cellEnergy r c univ (V (-address p t j)) (V (-address p t j-1)) := by
  simp only [pieces,Trial.interp_value,plane,address_next,neg_add,sub_eq_add_neg]

theorem sum_pieces :
    ∑ t : Fin T, (pieces r c V t).value p = energy r c V := by
  rw [energy,backward_sum (fun z => cellEnergy r c univ (V z) (V (z-1)))]
  simp only [Pieces.value,piece_value]

theorem sum_parent (k : ℕ) :
    ∑ t : Fin T, cellEnergy k c univ (compress p V (-t)) (compress p V (-t-1)) =
      energy k c (compress p V) :=
  Equiv.sum_comp (Equiv.neg _) (fun z => cellEnergy k c univ (compress p V z)
    (compress p V (z-1)))

variable {r c}
variable (w : Level k r (p:ℝ)⁻¹) (hc : 0 < c)

include w hc in
theorem lower : (p:ℝ)⁻¹ * energy k c (compress p V) ≤ energy r c V := by
  rw [← sum_parent c V k,← sum_pieces r c V,Finset.mul_sum]
  exact sum_le_sum fun t _ => (pieces r c V t).lower w hc (joins r c V t)

include w hc in
theorem slab_eq (he : (p:ℝ)⁻¹ * energy k c (compress p V) = energy r c V) (t : Fin T) :
    (pieces r c V t).value p = (p:ℝ)⁻¹ *
      cellEnergy k c univ (compress p V (-t)) (compress p V (-t-1)) := by
  rw [← sum_parent c V k,← sum_pieces r c V,Finset.mul_sum] at he
  exact ((sum_eq_sum_iff_of_le (fun t _ =>
    (pieces r c V t).lower w hc (joins r c V t))).mp he t (mem_univ _)).symm

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
