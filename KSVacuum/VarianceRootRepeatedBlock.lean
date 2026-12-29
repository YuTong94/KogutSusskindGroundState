import KSVacuum.VarianceRootRepeatedLog

/-!
# The entire three-colour Jacobian block differs only by the period tail
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Hessian.Cover Matrix
open scoped MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {H : Hessian.Grid J}
  {Q : (I → ℝ) → Mat I} {U : (J → ℝ) → Mat J}
  {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {ρ : J → I}
  {α β B C V c M L R t P : ℝ}
  (a : Well G α c M V R L k f) (b : Well H α c M V R L k g)
  (r : 0 < R) (s : R ≤ cubeSize V α c M L k) (p : 0 < β)
  (u : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
  (w : ∀ x ∈ closedBall 0 R, Spatial H β 11 B x g)
  (e : Coordinates.point R g = Coordinates.point R f ∘ ρ)
  (h : ∀ x ∈ ball 0 R, Intertwines ρ (Coordinates.matrix f x) (Coordinates.matrix g (x ∘ ρ)))
  (d : Apart ρ H P) (hx : x ∈ ball 0 (R/2))

def repeatedBlockRate (V α c M β B R : ℝ) (k : ℕ) :=
  blockRate V α c M β B R k / 2

def repeatedEntryCost (V α c M β B R : ℝ) (k : ℕ) :=
  diagonalCost V α c (2*M) (β/2) (2*B) (R/2) k 8 *
    price V (blockRate V α c M β B R k) k

def repeatedBlockCost (V α c M β B R : ℝ) (k : ℕ) :=
  3 * repeatedEntryCost V α c M β B R k

attribute [local irreducible] diagonalRate diagonalCost

include a r p u in
theorem repeated_block_range :
    0 < repeatedBlockRate V α c M β B R k ∧ 0 ≤ repeatedBlockCost V α c M β B R k := by
  have y := mul_nonneg zero_le_two (u 0 (mem_closedBall_self r.le)).pos
  have q := diagonal_rate a.averaged_family (half_pos p) y 8
  exact ⟨half_pos q,mul_nonneg (by norm_num) (mul_nonneg
    (diagonal_cost a.averaged_family (half_pos p) y 8)
    (price_nonneg a.family.volume q k))⟩

variable [DecidableEq I] [DecidableEq J]

include a b r s p u w e h d hx in
theorem repeated_chart_entry (j : J) :
    |chartEntry (averaged R f) (ρ j) x - chartEntry (averaged R g) j (x ∘ ρ)| ≤
      repeatedEntryCost V α c M β B R k * exp (-repeatedBlockRate V α c M β B R k*P) := by
  have y := mul_nonneg zero_le_two (w 0 (mem_closedBall_self r.le)).pos
  have m := b.averaged_family
  have q := diagonal_rate m (half_pos p) y 8
  have v := diagonal_cost m (half_pos p) y 8
  have z : ∀ t ∈ ball 0 (R/2), MatrixTest H (β/2) 9 (2*B) t (averaged R g) :=
    fun _ ht => averaged_local b.half ht w
  have i := logArray_test m z (half_pos p) y (repeated_inside ρ hx) (contractions r.le s).2
  have l := m.geometry.bound m.volume q v (H := logArray (averaged R g (x ∘ ρ))
    (jacD (chart (averaged R g)) (x ∘ ρ))) (fun t j => (i t j).value)
  have f := (repeated_logArray a b r s u w e h hx).error d (half_pos q).le l.1 j j
  rw [H.zero,sub_zero,mul_comm (exp _)] at f
  exact f

section Blocks
variable {G : Hessian.Grid (I × Fin 3)} {H : Hessian.Grid (J × Fin 3)}
  {f : (I × Fin 3 → ℝ) → ℝ} {g : (J × Fin 3 → ℝ) → ℝ}
  {x : I × Fin 3 → ℝ}

theorem repeated_block
    (a : Well G α c M V R L k f) (b : Well H α c M V R L k g)
    (r : 0 < R) (s : R ≤ cubeSize V α c M L k) (p : 0 < β)
    (u : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
    (w : ∀ x ∈ closedBall 0 R, Spatial H β 11 B x g)
    (e : Coordinates.point R g = Coordinates.point R f ∘ fun t : J × Fin 3 => (ρ t.1,t.2))
    (h : ∀ x ∈ ball 0 R, Intertwines (fun t : J × Fin 3 => (ρ t.1,t.2))
      (Coordinates.matrix f x) (Coordinates.matrix g (x ∘ fun t => (ρ t.1,t.2))))
    (d : Apart (fun t : J × Fin 3 => (ρ t.1,t.2)) H P)
    (hx : x ∈ ball 0 (R/2)) (j : J) :
    |diagBlock R f (ρ j) x - diagBlock R g j (x ∘ fun t => (ρ t.1,t.2))| ≤
      repeatedBlockCost V α c M β B R k * exp (-repeatedBlockRate V α c M β B R k*P) := by
  rw [diagBlock,diagBlock,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => repeated_chart_entry a b r s p u w e h d hx (j,i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,repeatedBlockCost,mul_assoc]
  norm_num

end Blocks

end KSVacuum.Perturbed.Variance.Roots
