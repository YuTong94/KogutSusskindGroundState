import KSVacuum.NeumannMass

/-!
# Uniform small-temperature threshold for Lemma 4
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open Filter Topology Hessian Cube Scales
variable {a c r : ℝ}

theorem Small.eventually (ha : 0 < a) (hc : 0 < c) (α M V : ℝ) (k : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Small α c M V k a r := by
  let L := price V (4 * decay α c M) k
  have hq : 0 < q := by norm_num [q]
  have e : Tendsto (fun r : ℝ => r ^ q * L) (𝓝[>] 0) (𝓝 0) := by
    have e := ((continuous_rpow_const hq.le).mul (continuous_const (y := L))).continuousAt
      (x := 0)
    simpa [zero_rpow hq.ne'] using! e.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  let K := Scales.constant (c*a^2/8) 1
  have f : Tendsto (fun r : ℝ => 2 * (K*r)) (𝓝[>] 0) (𝓝 0) := by
    have z : Continuous (fun r : ℝ => 2 * (K*r)) := by fun_prop
    simpa using (z.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    e.eventually_le_const (by positivity : 0 < c/2 * (a/4)^2),
    f.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with r hp h u
  have hr : 0 < r := hp
  constructor
  · have v : (r ^ η)^2 * r ^ q = r := by
      rw [← rpow_mul_natCast hr.le, ← rpow_add hr, show η * ((↑(2:ℕ)):ℝ) + q = 1 by
        norm_num [η,q], rpow_one]
    calc
      _ = (r ^ η)^2 * (r ^ q * L) := by rw [← mul_assoc, v]
      _ ≤ (r ^ η)^2 * (c/2 * (a/4)^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by unfold width; ring
  · apply le_trans _ u
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [K] using tail_le (show 0 < c*a^2/8 by positivity) hr 1

theorem threshold (ha : 0 < a) (hc : 0 < c) (α M V : ℝ) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, Small α c M V k a r := by
  obtain ⟨δ, hδ, e⟩ := Metric.mem_nhdsWithin_iff.mp (Small.eventually ha hc α M V k)
  refine ⟨δ, hδ, fun r hr => e ⟨?_,hr.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
  exact hr.2

theorem window_norm (m : I → ℝ) [Fintype I] {u : ℝ} (hu : 0 ≤ u) :
    window m u Set.univ = {x | ‖x - m‖ ≤ u} := by
  ext x
  simp [window, pi_norm_le_iff_of_nonneg hu, Real.norm_eq_abs]

/-- The threshold does not depend on the number of free coordinates,
the box, the potential or the chosen center. -/
theorem lemma_four (ha : 0 < a) (hc : 0 < c) (α M V : ℝ) (k : ℕ) (hv : 0 ≤ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
      ∀ {I : Type} [DecidableEq I] [Fintype I] {B : Box I} {P : Potential I}
        {G : Hessian.Grid I} {m : I → ℝ},
        Regular B P G α c M → G.Growth V k → m ∈ B.carrier → (∀ i, P.A i m = 0) →
        exp (-4 * (Fintype.card I : ℝ) * tail (c*a^2/8) r) ≤
          (B.law (r⁻¹ • P.U)).real {x | ‖x - m‖ ≤ width a r} := by
  obtain ⟨δ, hδ, d⟩ := threshold ha hc α M V k
  refine ⟨δ, hδ, ?_⟩
  intro r hr I _ _ B P G m h growth hm hz
  rw [← window_norm _ (show 0 ≤ width a r from
    mul_nonneg ha.le (rpow_nonneg hr.1.le _))]
  exact h.cube hm hz growth hv ha hr.1 (d r hr)

end KSVacuum.Neumann
