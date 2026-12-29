import KSVacuum.VarianceSymmetryTail

/-!
# Passage to the coefficient limit of the complete action on a fixed finite period
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} {u : Filter I} {j d : ℕ} {α C : ℝ}
  {F : I → Coefficient d} {H : Coefficient d} {G : I → Entries} {A : Entries}

variable {n m l : ℕ} (v : Energy.Lattice) (V : Edge n m l → GroupQ)

variable [u.NeBot] [NeZero n] [NeZero m] [NeZero l]
  {r : ℕ} {g f : Uneven.AxisMap r} {c : ℝ} (D : Responses g f c) (z : ℝ)
  (h : EntryLimit u G A) (p : 0 < α) (a : ∀ᶠ i in u, Series.Admissible (G i) α C)
include h p a

theorem EntryLimit.term_limit (l₀ : Local.Listed j d) (q : (j,d) ≠ (0,2)) :
    Tendsto (fun i => Series.term (G i j d) V) u (𝓝 (Series.term (A j d) V)) := by
  unfold Series.term
  apply tendsto_finsetSum
  intro x _
  exact evaluate_limit (root x) V p (a.mono fun _ b => b j d l₀ q) (h j d l₀ q)

theorem EntryLimit.higher_limit :
    Tendsto (fun i => higher (G i) V) u (𝓝 (higher A V)) := by
  unfold higher
  apply tendsto_finsetSum
  intro d hd
  obtain ⟨x,y⟩ := mem_Icc.mp hd
  exact h.term_limit V p a (by unfold Local.Listed; omega) (by simp; omega)

theorem EntryLimit.corrections_limit :
    Tendsto (fun i => corrections (G i) z V) u (𝓝 (corrections A z V)) := by
  unfold corrections
  apply tendsto_finsetSum
  intro j hj
  obtain ⟨x,y⟩ := mem_Icc.mp hj
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro d hd
  obtain ⟨x',y'⟩ := mem_Icc.mp hd
  exact h.term_limit V p a (by unfold Local.Listed; omega) (by simp; omega)

theorem EntryLimit.action_limit :
    Tendsto (fun i => Series.action D (G i) z V) u (𝓝 (Series.action D A z V)) := by
  have b := ((h.higher_limit V p a).const_mul (1:ℝ)).const_add (classicalPart D V)
  exact (b.const_mul z⁻¹).add (h.corrections_limit V z p a)

/-- The scalar is a separate limit. No statement about a diagonal trace
is inferred from convergence of the nonconstant tensors. -/
theorem EntryLimit.log_estimate {s : I → ℝ} {S X B : ℝ} (q : Tendsto s u (𝓝 S))
    (e : ∀ᶠ i in u, |X - (s i - Series.action D (G i) z V)| ≤ B) :
    |X - (S - Series.action D A z V)| ≤ B :=
  le_of_tendsto ((q.sub (h.action_limit V D z p a)).const_sub X).abs e

end KSVacuum.Haar.Forest.Rect.Mesh
