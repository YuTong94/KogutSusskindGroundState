import KSVacuum.RectVariationEstimate

/-!
# Choosing the enlarged window before the curvature threshold
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
variable {P} (d : P.Decays w r α B F) (s : P.Stable w r α C F) (p : 0 < α)
  {δ ε : ℝ} {L S : ℕ} (b : Curvature V δ) (h : ‖u‖ ≤ w.core)
  (j : Fin r → P.Scalar) (a : Fin r)
variable {A γ : ℝ}

theorem buffer_exists (p : 0 < α) (e : 0 < ε) (B : ℝ) :
    ∃ L : ℕ, 2*B*Real.exp (-α*L) ≤ ε/2 := by
  have a : Tendsto (fun n : ℕ => -α*(n:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos p)
  have q := (Real.tendsto_exp_atBot.comp a).const_mul (2*B)
  rw [mul_zero] at q
  obtain ⟨n,t⟩ := (q.eventually_lt_const (half_pos e)).exists
  exact ⟨n,t.le⟩

def buffer (α B ε : ℝ) :=
  if h : 0 < α ∧ 0 < ε then Nat.find (buffer_exists h.1 h.2 B) else 0

theorem buffer_le (p : 0 < α) (e : 0 < ε) (B : ℝ) :
    2*B*Real.exp (-α*buffer α B ε) ≤ ε/2 := by
  rw [buffer,dite_eq_left (show 0 < α ∧ 0 < ε from ⟨p,e⟩)]
  exact Nat.find_spec (buffer_exists p e B)

def precision (w : Window k) (C ε : ℝ) (S : ℕ) :=
  min w.parent (min (allowance w.chartSize (2*S)) (allowance (ε/2) (C*Rect.logCost*(2*S))))

theorem precision_pos (w : Window k) (C : ℝ) (e : 0 < ε) (S : ℕ) :
    0 < precision w C ε S :=
  lt_min w.parent_pos (lt_min (allowance_pos w.chartSize_pos _) (allowance_pos (half_pos e) _))

include d s b p h in
theorem aligned_small_entry (x : Vert n m l) (e : 0 < ε)
    (f : FitsWindow n m l S) (t : δ ≤ precision w C ε S)
    (r₀ : P.siteDist x (j a) + buffer α B ε ≤ S) :
    |entry (F (changeFrame V (align V x))) u j - entry (F 1) u j| ≤ ε := by
  obtain ⟨t₁,t₂⟩ := le_min_iff.mp t
  obtain ⟨t₃,t₄⟩ := le_min_iff.mp t₂
  apply (aligned_estimate d s p b h j a x f t₁ (allowance_bound b.nonneg t₃) r₀).trans
  have z : C * (Rect.logCost * (2*S*δ)) ≤ ε/2 := by
    rw [← mul_assoc,← mul_assoc]
    exact allowance_bound b.nonneg t₄
  exact (add_le_add (buffer_le p e B) z).trans_eq (add_halves _)

end KSVacuum.Haar.Forest.Rect.Mesh
