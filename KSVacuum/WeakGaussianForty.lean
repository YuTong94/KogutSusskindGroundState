import KSVacuum.WeakMaxwellDyadic
import KSVacuum.TheoremOneThreshold

/-!
# The explicit weak-box floor at the forty-unit observation time
-/

noncomputable section
open Real Filter Topology
namespace KSVacuum.Physical

open Haar.Forest.Rect.Slices Haar.Forest.Rect.Mesh.MicroSlice
open TheoremOne

/-- The same observation time works on both count ranges and both clocks. -/
theorem GaussianLayers.small_box {m : ℕ} {c : ℝ} {hm : 1 < m} {v : Parameters m c}
    (gauss : GaussianLayers hm v forty) (hs : 2*c ≤ 1) :
    Weak.small (fun x => ∀ {N : ℕ} (d : Size N), log 2 / 41 ≤ gap d.pos hm x 1) := by
  obtain ⟨p,J,b,l,s⟩ := thermal_parameters hm v forty 32 (ThermalCost.required v forty)
  obtain ⟨a,B,d,D,A,h,t⟩ := gauss.thermal (J:=J) hs b l
  exact small_box_of_histories ((by decide : 36 ≤ 100).trans v.large) (s.complete h t) rfl

/-- Choose the time step and the pitch threshold before the lattice count.
No restriction to powers of two is needed for the weak-box estimate. -/
theorem small_box_of_layers
    (build : ∀ (θ : Oscillator.Threshold) {m : ℕ} {c r : ℝ} {hm : 1 < m},
      2*c ≤ 1 → MicroEuler.Short r → c < r → ∀ v : Parameters m c, GaussianLayers hm v θ) :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ hm : 1 < m,
      Weak.small (fun x => ∀ {N : ℕ} (d : Size N), log 2 / 41 ≤ gap d.pos hm x 1) := by
  obtain ⟨r,u⟩ := MicroEuler.short_eventually.exists
  have t : ∀ᶠ c in 𝓝[>] (0:ℝ), c < r ∧ c < 1/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u.pos),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with c a b
    exact ⟨a,b⟩
  obtain ⟨c,h,s,e⟩ := (physical_parameters.and t).exists
  have hs : 2*c ≤ 1 := by linarith only [e]
  filter_upwards [h] with m q
  obtain ⟨v⟩ := q
  exact ⟨(by decide : 36 ≤ 100).trans v.large,
    fun hm => (build forty (hm:=hm) hs u s v).small_box hs⟩

theorem dyadic_small_box_of_layers
    (build : ∀ (θ : Oscillator.Threshold) {m : ℕ} {c r : ℝ} {hm : 1 < m},
      2*c ≤ 1 → MicroEuler.Short r → c < r → ∀ v : Parameters m c, GaussianLayers hm v θ) :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ hm : 1 < 2^j,
      Weak.small (fun x => ∀ {N : ℕ} (d : Size N), log 2 / 41 ≤ gap d.pos hm x 1) := by
  obtain ⟨k,q⟩ := eventually_atTop.mp (small_box_of_layers build)
  filter_upwards [eventually_ge_atTop k] with j h
  exact q _ (h.trans (Nat.lt_two_pow_self (n := j)).le)

end KSVacuum.Physical
