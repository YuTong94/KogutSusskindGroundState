import KSVacuum.TraceLimit

/-!
# From sampled to continuous traces

Only the Gaussian trace uses a global gradient estimate. For the
physical trace the gradient control is required while the accumulated
logarithmic loss is at most one. All constants remain explicit.
-/

noncomputable section
open Filter Topology
namespace KSVacuum

/-- Analytic data at a fixed time, initial mesh and strength. M is the
expectation of κ times the squared gradient. P is the pin expectation. -/
structure Rings (t δ α Z : ℝ) where
  L : ℕ → ℝ
  half : ℕ → ℝ
  P : ℕ → ℝ
  M : ℕ → ℝ
  step : ∀ j, InsertionStep t (Dyadic.mesh δ j) α (M j) (L j) (L (j+1))
  halfStep : ∀ j, ∃ m, InsertionStep t (Dyadic.mesh δ j) (α/2) m (half j) (half (j+1))
  tilt : ∀ j, t * α * P j / 2 ≤ half j - L j
  limit : Tendsto L atTop (𝓝 Z)

namespace Rings
variable {t δ α Z : ℝ} (r : Rings t δ α Z)

theorem mono (hd : 0 < δ) : Antitone r.L :=
  antitone_nat_of_succ_le (fun j =>
    sub_nonneg.mp ((r.step j).doubling (Dyadic.mesh_pos hd j)).1)

theorem lower (hd : 0 < δ) (j : ℕ) : Z ≤ r.L j :=
  le_of_tendsto r.limit ((eventually_ge_atTop j).mono (fun _ h => r.mono hd h))

theorem upper_half (hd : 0 < δ) (j : ℕ) : r.half j ≤ r.half 0 := by
  have hm : Antitone r.half := by
    apply antitone_nat_of_succ_le
    intro k
    obtain ⟨m,e⟩ := r.halfStep k
    exact sub_nonneg.mp (e.doubling (Dyadic.mesh_pos hd k)).1
  exact hm (Nat.zero_le j)

theorem tilted_pin (hd : 0 < δ) (j : ℕ) :
    t * α * r.P j / 2 ≤ r.half 0 - r.L j :=
  (r.tilt j).trans (sub_le_sub (r.upper_half hd j) le_rfl)

theorem loss (hd : 0 < δ) (j : ℕ) {B : ℝ} (hb : t * α^2 * r.M j ≤ B) :
    r.L j - r.L (j+1) ≤ δ^2 * B / 16 * (1/4:ℝ)^j := by
  apply ((r.step j).doubling (Dyadic.mesh_pos hd j)).2.trans
  rw [Dyadic.mesh_sq]
  linarith only [mul_le_mul_of_nonneg_right hb
    (show 0 ≤ δ^2 * (1/4:ℝ)^j by positivity)]

theorem gaussian (ht : 0 < t) (hd : 0 < δ) (ha : 0 < α)
    {C u : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u)
    (htrace : r.half 0 - Z ≤ u) (hg : ∀ j, r.M j ≤ C * r.P j) :
    0 ≤ r.L 0 - Z ∧ r.L 0 - Z ≤ δ^2 * (2*α*C*u) / 12 := by
  rw [show δ^2 * (2*α*C*u) / 12 = 4/3 * (δ^2 * (2*α*C*u) / 16) by ring]
  apply Dyadic.unconditional r.limit (by positivity)
  intro j
  refine ⟨sub_nonneg.mpr (r.mono hd (Nat.le_succ _)), r.loss hd j ?_⟩
  have e := (r.tilted_pin hd j).trans ((sub_le_sub_left (r.lower hd j) _).trans htrace)
  linarith only [mul_le_mul_of_nonneg_left (hg j) (show 0 ≤ t*α^2 by positivity),
    mul_le_mul_of_nonneg_left e (show 0 ≤ α*C by positivity)]

/-- The cancellation of the free zero-point energy here is independent
of the side length and of the number of insertions. -/
theorem gaussian_trace (ht : 0 < t) (hd : 0 < δ) (ha : 0 < α)
    {C U V ef : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hhi : r.half 0 ≤ U - t*ef) (hlo : -t*(ef + V) ≤ Z)
    (hg : ∀ j, r.M j ≤ C * r.P j) :
    0 ≤ r.L 0 - Z ∧ r.L 0 - Z ≤ δ^2 * (2*α*C*(U+t*V)) / 12 :=
  r.gaussian ht hd ha hc (by positivity) (by linarith) hg

def physicalBudget (t δ C u E : ℝ) :=
  δ^2 * (2*C*(u+1)+t*E) / 12

theorem physical (r : Rings t δ 1 Z) (ht : 0 < t) (hd : 0 < δ)
    {C u E : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u) (he : 0 ≤ E)
    (htrace : r.half 0 - r.L 0 ≤ u)
    (hg : ∀ j, r.L 0 - r.L j ≤ 1 → r.M j ≤ C * r.P j + E)
    (hs : physicalBudget t δ C u E ≤ 1) :
    0 ≤ r.L 0 - Z ∧ r.L 0 - Z ≤ physicalBudget t δ C u E := by
  have eq : physicalBudget t δ C u E = 4/3 * (δ^2 * (2*C*(u+1)+t*E) / 16) := by
    unfold physicalBudget
    ring
  rw [eq] at hs ⊢
  apply Dyadic.limit_error r.limit (by positivity) hs
  intro j
  refine ⟨sub_nonneg.mpr (r.mono hd (Nat.le_succ _)), fun h => r.loss hd j ?_⟩
  have e : t * 1 * r.P j / 2 ≤ u + 1 := by linarith [r.tilted_pin hd j]
  linarith only [mul_le_mul_of_nonneg_left (hg j h) ht.le, mul_le_mul_of_nonneg_left e hc]

end Rings
end KSVacuum
