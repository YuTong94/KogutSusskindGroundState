import KSVacuum.PhysicalGaussianPath
import KSVacuum.MicroEulerGeometry

/-!
# A single small time scale for the dyadic pinned-gap reduction
-/

noncomputable section
open Filter Topology
namespace KSVacuum.Physical

open Haar.Forest.Rect.Slices Haar.Forest.Rect.Mesh.RunPlan Haar.Forest.Rect.Mesh.MicroSlice

variable {m : ℕ} {hm : 1 < m} {c J : ℝ} {θ : Oscillator.Threshold}

/-- The time scale may simultaneously be chosen inside any prescribed
right neighbourhood of zero and in the uniqueness range for the microscopic
linear boundary problem. Both choices precede the blocking ratio. -/
theorem dyadic_gaussian (θ : Oscillator.Threshold) {P : ℝ → Prop}
    (hp : ∀ᶠ c in 𝓝[>] (0:ℝ), P c) :
    ∃ c r : ℝ, 0 < c ∧ 2*c ≤ 1 ∧ MicroEuler.Short r ∧ c < r ∧ P c ∧
      ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ hm : 1 < 2^j,
        ∃ v : Parameters (2^j) c, ∀ X : ℝ, 0 < X →
          0 < sInf (unpinning hm X) ∧ (GaussianLayers hm v θ →
            ∃ γ, PathBound hm X γ ∧ γ ≤ sInf (pinned hm X) ∧ γ ≤ sInf (unpinning hm X)) := by
  obtain ⟨r,u⟩ := MicroEuler.short_eventually.exists
  have t : ∀ᶠ c in 𝓝[>] (0:ℝ), c < r ∧ c < 1/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u.pos),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with c a b
    exact ⟨a,b⟩
  obtain ⟨c,h,b,s,e⟩ := (physical_parameters.and (hp.and t)).exists
  obtain ⟨k,q⟩ := eventually_atTop.mp h
  have hs : 2*c ≤ 1 := by linarith only [e]
  refine ⟨c,r,(q k le_rfl).some.time,hs,u,s,b,?_⟩
  filter_upwards [eventually_ge_atTop k] with j l
  obtain ⟨v⟩ := q _ (l.trans (Nat.lt_two_pow_self (n := j)).le)
  refine ⟨(show 36 ≤ 100 by decide).trans v.large,fun hm => ⟨v,fun X hx => ?_⟩⟩
  exact ⟨interval_unpinning (v.compact hm hx X).some hx,fun a => path_of_gaussian a hs hx⟩

end KSVacuum.Physical
