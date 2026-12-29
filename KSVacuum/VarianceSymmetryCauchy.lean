import KSVacuum.VarianceSymmetryDifference
import KSVacuum.VarianceSymmetryCompact

/-!
# Canonical tensor limits from exponential comparison on growing windows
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


def limitEntries (u : Filter I) (G : I → Entries) : Entries :=
  fun j d v q => if Local.Listed j d ∧ (j,d) ≠ (0,2)
    then limUnder u (fun i => G i j d v q) else 0

theorem limitEntries_linear (G : I → Entries) (u : Filter I) (j : ℕ) :
    limitEntries u G j 1 = 0 := by
  funext v q
  simp [limitEntries,Local.Listed]

variable [u.NeBot]

/-- For each fixed period only an eventual comparison with larger periods
is needed. The starting point of that comparison may depend on the period. -/
theorem stabilize_limit {F R : I → ℝ} (r : Tendsto R u (𝓝 0))
    (h : ∀ᶠ i in u, ∀ᶠ j in u, |F i - F j| ≤ R i) :
    Tendsto F u (𝓝 (limUnder u F)) := by
  apply tendsto_nhds_limUnder
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨i,t,b⟩ := ((r.eventually_lt_const (half_pos hε)).and h).exists
  refine ⟨ball (F i) (ε/2),?_,?_⟩
  · change ∀ᶠ j in u, F j ∈ ball (F i) (ε/2)
    filter_upwards [b] with j hj
    rw [mem_ball,dist_comm,Real.dist_eq]
    exact hj.trans_lt t
  intro x hx y hy
  rw [mem_ball] at hx hy
  have a := dist_triangle_right x y (F i)
  linarith only [hx,hy,a]

variable {δ E : ℝ} {T : I → ℕ} (p : 0 < δ) (t : Tendsto T u atTop)
  (h : ∀ᶠ i in u, ∀ᶠ k in u, EntryClose (G i) (G k) (T i) δ E)
include p t h

theorem compare_limit : EntryLimit u G (limitEntries u G) := by
  have a : Tendsto (fun n : ℕ => -δ * (n:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos p)
  have b : Tendsto (fun i => E * exp (-δ * T i)) u (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp (a.comp t)).const_mul E
  intro j d l e v q
  rw [limitEntries,ite_eq_left (And.intro l e)]
  apply stabilize_limit b
  filter_upwards [h,t.eventually (eventually_ge_atTop (reach v q))] with i hi yi
  exact hi.mono (fun _ r => r j d l e v q yi)

theorem compare_close : ∀ᶠ i in u, EntryClose (G i) (limitEntries u G) (T i) δ E :=
  h.mono fun _ b => (compare_limit p t h).close b

theorem compare_bounded (a : ∀ᶠ i in u, BoundedEntries (G i) α C) :
    BoundedEntries (limitEntries u G) α C :=
  (compare_limit p t h).bounded a

end KSVacuum.Haar.Forest.Rect.Mesh
