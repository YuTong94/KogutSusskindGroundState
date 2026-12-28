import KSVacuum.StepEnergy

/-!
# The product of the differential bounds

A curvature budget is indexed backwards, with index zero at the last
input to a reduction. Every step contributes an exponential loss in its
own curvature, and only a nonuniform step can cost a factor two.
-/

noncomputable section
namespace KSVacuum

def growth (D : ℕ) : ℝ := (8 + 16*(D : ℝ)^2) * (4*(D : ℝ)^2)

private theorem radial_loss {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/4) :
    1 ≤ (1+4*r)*(1-r)^2 := by
  have h : 0 ≤ r^2 * r := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hs hr]

theorem step_scalar {L r d a b : ℝ} (hl : 1 ≤ L) (hr : 0 ≤ r) (hs : r ≤ 1/4)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1-r)^2*b ≤ (1+4*r)*(L+16*r*d^2)*a) :
    b ≤ L * Real.exp ((8+16*d^2)*r) * a := by
  have h1 : 1+4*r ≤ Real.exp (4*r) := by linarith [Real.add_one_le_exp (4*r)]
  have h2 : L+16*r*d^2 ≤ L * Real.exp (16*r*d^2) := by
    have hp : 0 ≤ 16*r*d^2 := by positivity
    nlinarith [Real.add_one_le_exp (16*r*d^2), mul_le_mul_of_nonneg_right hl hp]
  calc
    b ≤ (1+4*r)*(1-r)^2*b := le_mul_of_one_le_left hb (radial_loss hr hs)
    _ ≤ (1+4*r)*((1+4*r)*(L+16*r*d^2)*a) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ Real.exp (4*r) * (Real.exp (4*r)*(L * Real.exp (16*r*d^2))*a) := by
      have : 0 ≤ L := by linarith
      gcongr
    _ = _ := by
      rw [show (8+16*d^2)*r = 4*r + 4*r + 16*r*d^2 by ring, Real.exp_add, Real.exp_add]
      ring

namespace Grid
variable {N K : ℕ} (s : Grid N K)

def loss : ℝ := if N = K*s.pitch then 1 else 2

theorem loss_range : 1 ≤ s.loss ∧ s.loss ≤ 2 := by unfold loss; split <;> norm_num

theorem loss_ge : 0 ≤ s.loss := le_trans zero_le_one s.loss_range.1

theorem length_loss (v : Site) (i : Axis) : (s.length v i : ℝ) ≤ s.loss*s.pitch := by
  unfold loss
  split
  · rename_i h
    rw [s.length_uniform h, one_mul]
  · exact_mod_cast s.length_bound v i

theorem step_exp {U : Curve} {φ : Frame} (hu : Moving N U) (hg : GaugeRate N φ)
    (p : Profile) {δ : ℝ} (hc : Curvature (U 0) δ) (hs : s.Regular δ)
    {D : ℕ} (hd : s.pitch ≤ D) :
    energy K (tangent (s.output p U) (s.nextRate U φ)) ≤
      s.loss * Real.exp (growth D * δ) * energy N (tangent U φ) := by
  have hδ := hc.nonneg
  have hr : 0 ≤ s.radiusError δ := by unfold radiusError; positivity
  have h := s.step_energy hu hg p hc hs s.loss_ge s.length_loss
  apply (step_scalar s.loss_range.1 hr hs (energy_nonneg _ _) (energy_nonneg _ _) h).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ s.loss_ge
  rw [Real.exp_le_exp, growth, radiusError, ← mul_assoc]
  gcongr

end Grid

namespace Plan

def loss {N M : ℕ} (r : Plan N M) : ℝ :=
  match r with
  | .done => 1
  | .step s tail => s.loss * tail.loss

def Pitches {N M : ℕ} (r : Plan N M) (D : ℕ) : Prop :=
  match r with
  | .done => True
  | .step s tail => s.pitch ≤ D ∧ tail.Pitches D

def History {N M : ℕ} (r : Plan N M) (p : Profile) (U : Links) (δ : ℕ → ℝ) : Prop :=
  match r with
  | .done => True
  | .step s tail =>
    Curvature U (δ tail.depth) ∧ s.Regular (δ tail.depth) ∧ tail.History p (s.block p U) δ

def output {N M : ℕ} (r : Plan N M) (p : Profile) (U : Curve) : Curve :=
  fun t => r.reduce p (U t)

variable {N M D : ℕ} {r : Plan N M} {p : Profile} {δ : ℕ → ℝ}

theorem loss_nonneg (r : Plan N M) : 0 ≤ r.loss := by
  induction r with
  | done => exact zero_le_one
  | step s tail ih => exact mul_nonneg s.loss_ge ih

theorem regular_cost (m : ℕ) (hm : 1 < m) (j : ℕ) :
    (regular m hm j).Pitches (m^2) ∧ (regular m hm j).loss = 1 := by
  induction j with
  | zero => exact ⟨trivial, rfl⟩
  | succ j ih =>
    rw [regular, Pitches, loss, ih.2, mul_one]
    have hp : 0 < 32*m^j := by positivity
    simp only [Grid.loss, Grid.pitch, pow_succ m j, ← mul_assoc, Nat.mul_div_cancel_left _ hp,
      ↓reduceIte, ih.1, and_true]
    exact Nat.le_self_pow (by decide) _

theorem manuscript_cost (m : ℕ) (hm : 1 < m) (N : ℕ) :
    (manuscript m hm N).2.Pitches (m^2) ∧ (manuscript m hm N).2.loss ≤ 2 := by
  let f : (Σ M, Plan N M) → Prop := fun u => u.2.Pitches (m^2) ∧ u.2.loss ≤ 2
  change f (manuscript m hm N)
  unfold manuscript
  split
  · rename_i h
    obtain ⟨ha,hb⟩ := regular_cost m hm (levels m N)
    dsimp only [f]
    rw [Pitches, loss, hb, mul_one]
    exact ⟨⟨(first_pitch m hm h).2.le, ha⟩, Grid.loss_range _ |>.2⟩
  · exact ⟨trivial, one_le_two⟩

theorem History.agreement {A : Links} (h : r.History p A δ) (hu : Unitary A) :
    r.reduce p A = r.reduce Profile.exactRule A := by
  induction r generalizing A with
  | done => rfl
  | step s tail ih =>
    rw [History] at h
    rw [reduce, reduce, ih h.2.2 (s.block_regular_unitary hu h.1 h.2.1 p),
      s.block_agrees hu h.1 h.2.1 p]

theorem History.final_rate {U : Curve} {φ : Frame} (h : r.History p (U 0) δ)
    (hd : r.Pitches D) (hu : Moving N U) (hg : GaugeRate N φ) :
    Moving M (r.output p U) ∧ ∃ ψ, GaugeRate M ψ ∧
      energy M (tangent (r.output p U) ψ) ≤
      r.loss * Real.exp (growth D * ∑ j ∈ Finset.range r.depth, δ j) *
        energy N (tangent U φ) := by
  induction r generalizing U φ with
  | done =>
    refine ⟨hu, φ, hg, ?_⟩
    simp only [loss, depth, Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul]
    exact le_rfl
  | @step N K M s tail ih =>
    rw [History] at h
    rw [Pitches] at hd
    have hs := s.step_exp hu hg p h.1 h.2.1 hd.1
    obtain ⟨hout, ψ, hψ, he⟩ := ih (U := s.output p U) (φ := s.nextRate U φ) h.2.2 hd.2
      (s.moving_output p hu h.1 h.2.1) (s.on_rate hu hg)
    refine ⟨hout, ψ, hψ, ?_⟩
    apply he.trans
    apply (mul_le_mul_of_nonneg_left hs
      (mul_nonneg tail.loss_nonneg (Real.exp_pos _).le)).trans
    rw [loss, depth, Finset.sum_range_succ, mul_add, Real.exp_add]
    exact le_of_eq (by ring)

end Plan
end KSVacuum
