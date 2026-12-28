import KSVacuum.MarkedInsertion

/-!
# The marked series equals the diagonal sum of the operator product
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer
open Insertion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Expansion
variable (e : Expansion μ) (B W : Space μ →L[ℝ] Space μ)

def entries : Entries := fun i j => ⟪e.b i,B (e.b j)⟫_ℝ

def term (l : ℕ) (v : Space μ) := ((B * e.op)^l) (W v)

theorem term_succ (l : ℕ) (v : Space μ) :
    e.term B W (l+1) v = B (e.op (e.term B W l v)) := by
  rw [term,pow_succ']
  rfl

theorem series_after (i : ℕ) (v : Space μ) :
    HasSum (fun k => e.entries B i k * e.a k * ⟪e.b k,v⟫_ℝ)
      ⟪e.b i,B (e.op v)⟫_ℝ := by
  apply ((innerSL ℝ (e.b i)).hasSum (B.hasSum (e.series v))).congr_fun
  intro k
  rw [innerSL_apply_apply,map_smul,real_inner_smul_right,entries]
  ring

theorem word_action (l i j : ℕ) :
    word e.a (e.entries B) (e.entries W) l i j =
      ⟪e.b i, e.term B W l (e.b j)⟫_ℝ := by
  induction l generalizing i with
  | zero => rw [term,pow_zero]; rfl
  | succ l ih =>
    rw [term_succ,← (e.series_after B i _).tsum_eq]
    simp only [word,ih]

theorem term_bound (l i : ℕ) :
    ‖⟪e.b i,e.term B W l (e.b i)⟫_ℝ‖ ≤ ‖(B * e.op)^l * W‖ := by
  apply (norm_inner_le_norm _ _).trans
  rw [e.orth.norm_eq_one,one_mul]
  exact (((B * e.op)^l * W).le_opNorm (e.b i)).trans_eq (by rw [e.orth.norm_eq_one,mul_one])

theorem marked_hasSum (l : ℕ) :
    HasSum (fun i => e.a i * ⟪e.b i,e.term B W l (e.b i)⟫_ℝ)
      (marked e.a (e.entries B) (e.entries W) l) := by
  simp only [marked,word_action]
  apply Summable.hasSum
  apply Summable.of_norm_bounded (e.sum.mul_right ‖(B * e.op)^l * W‖)
  intro i
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (e.pos i)]
  exact mul_le_mul_of_nonneg_left (e.term_bound B W l i) (e.pos i)

theorem sample_action (l : ℕ) :
    HasSum (fun i => ⟪e.b i,((B * e.op)^(l+1)) (e.b i)⟫_ℝ)
      (marked e.a (e.entries B) (e.entries B) l) := by
  apply (e.marked_hasSum B B l).congr_fun
  intro i
  rw [pow_succ]
  change ⟪e.b i, ((B * e.op)^l) (B (e.op (e.b i)))⟫_ℝ = _
  rw [e.eigen,map_smul,map_smul,real_inner_smul_right]
  rfl

end Expansion
end KSVacuum.Transfer
