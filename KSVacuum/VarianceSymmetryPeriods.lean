import KSVacuum.VarianceSymmetryCauchy
import KSVacuum.VarianceSymmetryPassage

/-!
# Limits from rooted comparisons over increasing periods, including the scalar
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


structure PeriodComparisons (u : Filter I) (T : I → ℕ) (G : I → Entries) (s : I → ℝ)
    (A : Entries) (S : ℝ) (L : ℕ) (α C δ E U : ℝ) : Prop where
  growth : Tendsto T u atTop
  bounds : ∀ᶠ i in u, BoundedEntries (G i) α C
  tensors : ∀ᶠ i in u, ∀ᶠ k in u, EntryClose (G i) (G k) (T i) δ E
  scalars : ∀ᶠ i in u, ∀ᶠ k in u, |s i - s k| ≤ U * exp (-δ*T i)
  fromBase : ∀ᶠ i in u, EntryClose A (G i) L δ E
  scalarBase : ∀ᶠ i in u, |S - s i| ≤ U * exp (-δ*L)

variable [u.NeBot] {T : I → ℕ} {s : I → ℝ} {S δ E U : ℝ} {L : ℕ}
  (c : PeriodComparisons u T G s A S L α C δ E U) (p : 0 < δ)
include c p

theorem PeriodComparisons.entries : EntryLimit u G (limitEntries u G) :=
  compare_limit p c.growth c.tensors

theorem PeriodComparisons.bounded : BoundedEntries (limitEntries u G) α C :=
  (c.entries p).bounded c.bounds

theorem PeriodComparisons.close : EntryClose A (limitEntries u G) L δ E :=
  (c.entries p).close c.fromBase

theorem PeriodComparisons.scalar : Tendsto s u (𝓝 (limUnder u s)) := by
  have a : Tendsto (fun n : ℕ => -δ * (n:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos p)
  have b : Tendsto (fun i => U * exp (-δ * T i)) u (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_atBot.comp (a.comp c.growth)).const_mul U
  exact stabilize_limit b c.scalars

theorem PeriodComparisons.scalar_close : |S - limUnder u s| ≤ U * exp (-δ*L) :=
  le_of_tendsto ((c.scalar p).const_sub S).abs c.scalarBase

variable {n m l r : ℕ} [NeZero n] [NeZero m] [NeZero l] {g f : Uneven.AxisMap r}
  {b : ℝ} (D : Responses g f b) (z : ℝ) (V : Edge n m l → GroupQ)

theorem PeriodComparisons.prediction (q : 0 < α) :
    Tendsto (fun i => s i - Series.action D (G i) z V) u
      (𝓝 (limUnder u s - Series.action D (limitEntries u G) z V)) :=
  (c.scalar p).sub ((c.entries p).action_limit V D z q (c.bounds.mono fun _ t => t.admissible))

end KSVacuum.Haar.Forest.Rect.Mesh
