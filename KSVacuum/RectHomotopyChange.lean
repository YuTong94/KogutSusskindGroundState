import KSVacuum.EllipticCoverEnergyFlowAllCells

/-!
# Variation of a cover cell against a growing pointwise error
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open scoped ComplexConjugate
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K C E : ℝ} {D : Responses g f c}
  {v : Energy.Lattice} {A : Matrix Index Index ℂ} {F G : Coeff}
  (u : 0 ≤ C) (b : ∀ i, ‖F i‖ ≤ C) (d : ∀ i, ‖G i‖ ≤ C)
  (p : 0 < γ) (m : 0 ≤ E)
  (h : ∀ i, ‖F i - G i‖ ≤ E * exp (γ * rootDist v i))

include u b d p m h

theorem cover_term_change (z : Index × Index) :
    ‖term A F F z - term A G G z‖ ≤ 2*C*E * weightedEntries v γ A z := by
  let M := max (rootDist v z.1) (rootDist v z.2)
  have a (i) (r : rootDist v i ≤ M) : ‖F i - G i‖ ≤ E * exp (γ * M) :=
    (h i).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left r p.le)) m)
  have e : term A F F z - term A G G z =
      conj (F z.1 - G z.1) * (F z.2 * A z.1 z.2) +
      conj (G z.1) * ((F z.2 - G z.2) * A z.1 z.2) := by
    rw [term,term,map_sub]
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,RCLike.norm_conj]
  have l := mul_le_mul (a z.1 (le_max_left ..))
    (mul_le_mul_of_nonneg_right (b z.2) (norm_nonneg (A z.1 z.2)))
    (by positivity) (by positivity)
  have r := mul_le_mul (d z.1)
    (mul_le_mul_of_nonneg_right (a z.2 (le_max_right ..)) (norm_nonneg (A z.1 z.2)))
    (by positivity) u
  refine (add_le_add l r).trans_eq ?_
  unfold weightedEntries M
  ring

theorem cover_cell_change (s : Assignment D γ J K) :
    |D.value v F - D.value v G| ≤ 2*C*E * J := by
  have r := s.weight v
  have a : BoundedData F := ⟨C,u,b⟩
  have t : BoundedData G := ⟨C,u,d⟩
  have l := r.summable v p a a
  have e := r.summable v p t t
  rw [Responses.value,Responses.value,← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [pairing,pairing,← l.tsum_sub e]
  have q := (l.sub e).norm
  refine (norm_tsum_le_tsum_norm q).trans ((q.tsum_le_tsum
    (fun z => cover_term_change u b d p m h z) (r.1.mul_left (2*C*E))).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left r.2 (by positivity)

end KSVacuum.Haar.Forest.Rect.Mesh
