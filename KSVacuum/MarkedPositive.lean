import KSVacuum.MarkedOperator

/-!
# Strict positivity at every positive number of insertions
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer
open Insertion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Expansion
variable (e : Expansion μ) (B W : Space μ →L[ℝ] Space μ)

def Seen (v : Space μ) := ∃ i, ⟪e.b i,B v⟫_ℝ ≠ 0

theorem seen_ne {v : Space μ} (hv : e.Seen B v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨i,hi⟩ := hv
  exact hi (by rw [map_zero,inner_zero_right])

theorem seen_heat (hp : ∀ i, 0 < e.a i) {v : Space μ} (hv : e.Seen B v) :
    0 < ⟪e.op (B v), B v⟫_ℝ := by
  obtain ⟨i,hi⟩ := hv
  have e' := e.pairing (B v) (B v)
  rw [← e'.tsum_eq]
  exact e'.summable.tsum_pos (fun j => mul_nonneg (e.pos j) (mul_self_nonneg _)) i
    (mul_pos (hp _) (mul_self_pos.mpr hi))

variable (hp : ∀ i, 0 < e.a i)
  (hs : ∀ u v, ⟪B u,v⟫_ℝ = ⟪u,B v⟫_ℝ) (hd : ∀ v, v ≠ 0 → 0 < ⟪v,B v⟫_ℝ)

include hp hd in
theorem seen_next {v : Space μ} (hv : e.Seen B v) : e.Seen B (e.op (B v)) := by
  have h : e.op (B v) ≠ 0 := by
    intro he
    have t := e.seen_heat B hp hv
    rw [he,inner_zero_left] at t
    exact t.false
  have b := hd _ h
  rw [← (e.pairing (B v) _).tsum_eq] at b
  unfold Seen
  by_contra! a
  simp only [a,mul_zero,tsum_zero,lt_self_iff_false] at b

theorem term_slide (l : ℕ) (v : Space μ) :
    e.term B B (l+1) v = e.term B B l (e.op (B v)) := by
  rw [term,pow_succ]
  rfl

include hp hs hd in
theorem term_pos (l : ℕ) {v : Space μ} (hv : e.Seen B v) :
    0 < ⟪v,e.term B B l v⟫_ℝ := by
  induction l using Nat.twoStepInduction generalizing v with
  | zero =>
    rw [term,pow_zero]
    exact hd v (e.seen_ne B hv)
  | one =>
    rw [term,pow_one]
    change 0 < ⟪v,B (e.op (B v))⟫_ℝ
    rw [← hs,real_inner_comm]
    exact e.seen_heat B hp hv
  | more l h _ =>
    rw [term_succ,term_slide,← hs,← e.symmetric]
    exact h (e.seen_next B hp hd hv)

include hp hs hd in
theorem sampled_pos (l : ℕ) : 0 < marked e.a (e.entries B) (e.entries B) l := by
  have b (i : ℕ) : e.Seen B (e.b i) := ⟨i,(hd _ (e.orth.ne_zero i)).ne'⟩
  have s := e.marked_hasSum B B l
  rw [← s.tsum_eq]
  exact s.summable.tsum_pos (fun i => mul_nonneg (e.pos i) (e.term_pos B hp hs hd l (b i)).le)
    0 (mul_pos (hp _) (e.term_pos B hp hs hd l (b 0)))

end Expansion
end KSVacuum.Transfer
