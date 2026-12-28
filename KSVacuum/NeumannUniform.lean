import KSVacuum.NeumannCollar

/-!
# A small-temperature cutoff independent of all three parents and the dimension
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open Hessian Cube Filter Topology
variable {α c M C V b a A r : ℝ} {k : ℕ}

structure Ready (α c M C V : ℝ) (k : ℕ) (b A r : ℝ) : Prop where
  positive : 0 < r
  unit : r ≤ 1
  collar : 5 ≤ decay α c M/2*A
  near : shift α c M C V k * r ≤ thin α c M V k b
  small : Small α c M V k (thin α c M V k b) r

theorem ready (hc : 0 < c) (hM : 0 ≤ M) (hb : 0 < b) (hA : 5 ≤ decay α c M/2*A)
    (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, Ready α c M C V k b A r := by
  have ha : 0 < thin α c M V k b := thin_pos hc hM hb
  obtain ⟨δ,hδ,e⟩ := threshold ha hc α M V k
  let L := shift α c M C V k
  have f : Tendsto (fun x : ℝ => L*x) (𝓝 0) (𝓝 0) := by
    have g : Continuous (fun x : ℝ => L*x) := by fun_prop
    simpa only [mul_zero] using g.tendsto 0
  obtain ⟨u,hu,d⟩ := Metric.mem_nhds_iff.mp (f.eventually_le_const ha)
  refine ⟨min 1 (min δ u), by positivity, ?_⟩
  rintro r ⟨hr,hr'⟩
  obtain ⟨h₁,h₂,h₃⟩ := (show r < 1 ∧ r < δ ∧ r < u by simpa [lt_min_iff] using hr')
  exact ⟨hr,h₁.le,hA,d (show r ∈ Metric.ball (0:ℝ) u by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr] using h₃), e r ⟨hr,h₂⟩⟩

theorem Ready.proximity (e : Ready α c M C V k b A r) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : a = thin α c M V k b) :
    width a r + shift α c M C V k * attenuation (decay α c M) (A*log (1/r)) ≤
      width (2*a) r := by
  have p := collar_small e.positive e.unit e.collar
  have h := mul_le_mul_of_nonneg_left p (shift_nonneg (α := α) (M := M) (V := V) (k := k) hc hC)
  rw [← mul_assoc] at h
  subst a
  exact (add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_right e.near
    (rpow_pos_of_pos e.positive η).le))).trans_eq (by unfold width; ring)

end KSVacuum.Neumann
