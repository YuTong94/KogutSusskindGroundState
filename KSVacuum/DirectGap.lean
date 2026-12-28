import KSVacuum.MeasuredComparison

/-!
# The large-count weak gap using the three chart comparisons
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator

variable {N L M m n : ℕ} {x c α δ t U Y : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

variable {d : Size N} {hx : 0 < x} {G : HeatSpectrum} {A : ℝ}
  {hδ : 0 < c*g.b/x}

theorem compare_twice {S : HeatSpectrum} (hn : 0 < N) (hm : 1 < m) (h : MeshReady q m δ)
    (e : t = 2*q.rounded δ)
    (a : Rings (q.rounded δ) δ 1 (S.logZ (q.rounded δ)))
    (b : Rings t δ 1 (S.logZ t))
    (h₁ : |a.L 0 - (q.rounded δ*A + gaussianLog hn hm (q.periods δ) δ 1)| ≤ 1/100)
    (h₂ : |b.L 0 - (t*A + gaussianLog hn hm (2*q.periods δ) δ 1)| ≤ 1/100)
    (h₃ : b.half 0 ≤ t*A + gaussianLog hn hm (2*q.periods δ) δ (1/2) + 1/100)
    (h₄ : ∀ j, b.L 0 - b.L j ≤ 1 → b.M j ≤ gradientCost m*b.P j + 1) :
    gapBound q ≤ S.gap := by
  subst t
  exact mesh_gap hn hm h a b h₁ h₂ h₃ h₄

set_option maxRecDepth 6000 in
theorem MatchData.gap (a : MatchData d p g hx hδ)
    (hm' : 36 ≤ m) (hc : 0 < c)
    (sizes : ∀ {n : ℕ}, n ≤ 2*q.periods (c*g.b/x) → TerminalSize p g n)
    (h : p.Ready x) (u : Control m p.params x) (v : MeshReady q m (c*g.b/x)) :
    gapBound q ≤ Physical.gap d.pos hm x 1 := by
  let b := unitBox d hm hx
  let δ := c*g.b/x
  let n := q.periods δ
  have h₁ : 0 < n := (q.allowed hδ).1
  have h₂ : 0 < 2*n := Nat.mul_pos (by decide) h₁
  have h₃ : n ≤ 2*q.periods (c*g.b/x) := by change n ≤ 2*n; omega
  have e : ((2*n:ℕ):ℝ)*δ = 2*q.rounded δ := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]; rfl
  have ht : 0 < ((2*n:ℕ):ℝ)*δ := mul_pos (by exact_mod_cast h₂) hδ
  have k : ∀ ht : 0 < ((2*n:ℕ):ℝ)*δ, SliceTails d p g hx ht := by rw [e]; exact a.tails
  have first := compare_strength a.short hc (sizes h₃) h₁ h₃ (by norm_num) le_rfl h a.first
  have second := compare_strength a.long hc (sizes le_rfl) h₂ le_rfl (by norm_num) le_rfl h a.second
  have half := compare_strength a.long hc (sizes le_rfl) h₂ le_rfl le_rfl (by norm_num) h a.half
  have hb : b.bare.spectrum.logZ (((2*n:ℕ):ℝ)*δ) - p.B*R x^7 ≤ (b.rings h₂ hδ).L 0 := by
    rw [(b.log_first hδ h₂).1]
    exact second.1
  change gapBound q ≤ Physical.gap b.pos b.hm b.x b.u
  rw [gap_eq b.pos b.hm b.diagonal]
  refine compare_twice (A := a.shift) d.pos hm v e (b.rings h₁ hδ) (b.rings h₂ hδ) ?_ ?_ ?_ ?_
  · rw [(b.log_first hδ h₁).1]
    exact first.2
  · rw [(b.log_first hδ h₂).1]
    exact second.2
  · rw [(b.log_first hδ h₂).2]
    exact sub_le_iff_le_add'.mp (abs_le.mp half.2).2
  · intro j hj
    exact (measuredSlice h₂ ht (k ht) hb j).gradient hm' u hx hj

end KSVacuum.Physical
