import KSVacuum.SlabWindow
import KSVacuum.UnevenSaddle

/-!
# Uniform weighted row and column sums for the unequal-grid minimum
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable [NeZero T] (hc : 0 < c) (e : scale c ≤ B)

def rowConstant (B : ℝ) := jointBound B * shellPrice (jointExponent B)

omit [NeZero m] [NeZero T] in
theorem travel_flip (i j : Link m) (d : Fin T) :
    travel i j.2 d = travel j i.2 d := by
  rw [travel,travel,Hessian.Grid.flip]

theorem entry_rows (σ : ℝ) (j : Link m) :
    ∑ d : Fin T, ∑ i : Link m, exp (jointExponent B / 2 * travel i j.2 d) *
      ‖effectiveEntry h p' hc e i j σ d‖ ≤ rowConstant B :=
  sum_decay (joint_positive ((scale_pos hc).trans_le e)) j.2 _ (joint_nonneg _) _
    fun d i => entry_decay h p' hc e i j σ d

theorem entry_columns (σ : ℝ) (i : Link m) :
    ∑ d : Fin T, ∑ j : Link m, exp (jointExponent B / 2 * travel i j.2 d) *
      ‖effectiveEntry h p' hc e i j σ d‖ ≤ rowConstant B := by
  simp_rw [travel_flip i]
  refine sum_decay (joint_positive ((scale_pos hc).trans_le e)) i.2 _ (joint_nonneg _) _
    (fun d j => ?_)
  rw [travel_flip]
  exact entry_decay h p' hc e i j σ d

theorem local_rows {R : ℝ} {x : ZMod m × ZMod m} {s : Finset (Link N)}
    (l : Nearby g f x R s) (σ : ℝ) :
    ∑ d : Fin T, ∑ i : Link m, exp (jointExponent B / 2 * travel i x d) *
      window s (columnResponse h p' hc e i σ d).1 ≤ rowConstant B * exp (spatialExponent B * R) := by
  unfold rowConstant
  rw [mul_right_comm]
  exact sum_decay (joint_positive ((scale_pos hc).trans_le e)) x _
    (mul_nonneg (joint_nonneg _) (exp_pos _).le) _ fun d i => local_response h p' hc e l i σ d

def LocalMinimum (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B) :=
  0 < jointExponent B / 2 ∧
  (∀ τ : ℝ, UniformMinimum g f N m c τ B) ∧
  ∀ (T : ℕ) [NeZero T] (σ : ℝ),
    (∀ j : Link m, ∑ d : Fin T, ∑ i : Link m, exp (jointExponent B / 2 * travel i j.2 d) *
      ‖effectiveEntry h p' hc e i j σ d‖ ≤ rowConstant B) ∧
    (∀ i : Link m, ∑ d : Fin T, ∑ j : Link m, exp (jointExponent B / 2 * travel i j.2 d) *
      ‖effectiveEntry h p' hc e i j σ d‖ ≤ rowConstant B) ∧
    ∀ (R : ℝ) (x : ZMod m × ZMod m) (s : Finset (Link N)), Nearby g f x R s →
      ∑ d : Fin T, ∑ i : Link m, exp (jointExponent B / 2 * travel i x d) *
        window s (columnResponse h p' hc e i σ d).1 ≤
        rowConstant B * exp (spatialExponent B * R)

theorem local_minimum {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (q : c ∈ Set.Icc c₀ c₁) :
    LocalMinimum h p' (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect := by
  have a := compact_parameters h₀ q 0
  refine ⟨half_pos (joint_positive a.positive),uniform_minimum h p' h₀ q,?_⟩
  intro T _ σ
  exact ⟨entry_rows h p' a.length a.aspect σ,entry_columns h p' a.length a.aspect σ,
    fun _ _ _ l => local_rows h p' a.length a.aspect l σ⟩

theorem local_patterns {b n : ℕ} (s r : Pattern n) (hb : 0 < b)
    (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (hr : ∀ i : ℤ, r.p (i+b*m) = r.p i + N)
    {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (q : c ∈ Set.Icc c₀ c₁) :
    LocalMinimum (s.regular hb hs) (r.regular hb hr) (h₀.trans_le q.1)
      (compact_parameters h₀ q 0).aspect :=
  local_minimum _ _ h₀ q

theorem local_manuscript {b : ℕ} (s : Grid N (b*m)) (hb : 0 < b) (hn : 100 ≤ s.pitch)
    {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (q : c ∈ Set.Icc c₀ c₁) :
    let r := (Pattern.actual s hn).axis hb
    ∃ h : r.Regular m N, LocalMinimum h h (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect := by
  have w : ∀ i : ℤ, (Pattern.actual s hn).p (i+b*m) = (Pattern.actual s hn).p i + N :=
    fun i => by simpa only [Pattern.actual,Nat.cast_mul] using s.knot_period i
  exact ⟨(Pattern.actual s hn).regular hb w,local_patterns _ _ hb w w h₀ q⟩

end KSVacuum.Uneven.Slab
