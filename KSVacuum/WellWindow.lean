import KSVacuum.WellTransfer
import KSVacuum.Fidelity

/-!
# Comparing the first two levels and transferring the vacuum

A ceiling on the first *excited* oscillator energy is unnecessary for
the physical gap or for the seed. It is used only for the two-sided
estimate on that excited energy.
-/

noncomputable section
namespace KSVacuum.Well

variable {d D M a b r t : ℝ}

def error (d M : ℝ) := 10*d*M

structure Window (d D M : ℝ) : Prop where
  delta : 0 ≤ d
  size : 1 ≤ M
  accuracy : error d M ≤ 1/10
  floor : 2*M ≤ D

namespace Window
variable (w : Window d D M)
include w

theorem small : d ≤ 1/100 := by
  have e := w.accuracy
  unfold error at e
  linarith [mul_le_mul_of_nonneg_left w.size w.delta]

theorem scale : 0 < 1-4*d := by linarith [w.small]

theorem room (hr : r ≤ M) : r + 5*d < D := by linarith [w.size,w.floor,w.small]

theorem upper (hr : r ≤ M) : r+5*d ≤ (1-4*d)*(r+error d M) := by
  have e := mul_le_mul_of_nonneg_left w.accuracy w.delta
  unfold error at e ⊢
  linarith [mul_le_mul_of_nonneg_left w.size w.delta,
    mul_le_mul_of_nonneg_left hr w.delta,w.delta]

theorem lower (hr : r ≤ M) : r-error d M + 5*d ≤ min ((1-4*d)*r) D := by
  apply le_min
  · unfold error
    linarith [mul_le_mul_of_nonneg_left w.size w.delta,
      mul_le_mul_of_nonneg_left hr w.delta,w.delta]
  · have h : 0 ≤ error d M := by
      have := w.delta
      have : 0 < M := zero_lt_one.trans_le w.size
      unfold error
      positivity
    linarith [w.room hr]

theorem sandwich (hr : r ≤ M)
    (hl : min ((1-4*d)*r) D ≤ a+5*d) (hu : min ((1-4*d)*a) D ≤ r+5*d) :
    |a-r| ≤ error d M := by
  have he := (min_le_iff.mp hu).resolve_right (not_le.mpr (w.room hr))
  exact abs_le.mpr ⟨by linarith [w.lower hr], by
    linarith [le_of_mul_le_mul_left (he.trans (w.upper hr)) w.scale]⟩

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {h : TwoLevels H a b} {f : TwoLevels F r t}

theorem semiclassical (hr : t ≤ M)
    (u : FormTransfer h f (1-4*d) D (5*d)) (v : FormTransfer f h (1-4*d) D (5*d)) :
    |a-r| ≤ error d M ∧ |b-t| ≤ error d M :=
  ⟨w.sandwich (f.ordered.trans hr) (u.first w.scale.le) (v.first w.scale.le),
   w.sandwich hr (u.second w.scale.le) (v.second w.scale.le)⟩

theorem seed (hr : r ≤ M) (v : FormTransfer f h (1-4*d) D (5*d)) :
    v.map f.ground ≠ 0 ∧ h.form (v.map f.ground) ≤ (r+error d M)*‖v.map f.ground‖^2 := by
  refine ⟨v.nonzero w.scale.le (w.room hr),le_of_mul_le_mul_left ?_ w.scale⟩
  rw [← mul_assoc]
  exact (v.retained (w.room hr)).trans (mul_le_mul_of_nonneg_right (w.upper hr) (sq_nonneg _))

theorem gap (hr : r+9/10 ≤ M) (ht : 9/10 ≤ t-r)
    (u : FormTransfer h f (1-4*d) D (5*d)) (v : FormTransfer f h (1-4*d) D (5*d)) :
    |a-r| ≤ error d M ∧ 7/10 ≤ b-a := by
  have h₁ := w.sandwich (show r ≤ M by linarith) (u.first w.scale.le) (v.first w.scale.le)
  have h₂ := (w.lower hr).trans ((min_le_min
    (mul_le_mul_of_nonneg_left (show r+9/10 ≤ t by linarith) w.scale.le) le_rfl).trans
    (u.second w.scale.le))
  exact ⟨h₁,by linarith [(abs_le.mp h₁).2,w.accuracy]⟩

theorem preparation (hr : r+9/10 ≤ M) (ht : 9/10 ≤ t-r)
    (u : FormTransfer h f (1-4*d) D (5*d)) (v : FormTransfer f h (1-4*d) D (5*d)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • h.ground - unitVector (v.map f.ground)‖^2 ≤ 40/7*error d M := by
  obtain ⟨ha,hb⟩ := w.gap hr ht u v
  obtain ⟨hv,he⟩ := w.seed (show r ≤ M by linarith) v
  have h' := he.trans (mul_le_mul_of_nonneg_right
    (show r+error d M ≤ a+2*error d M by linarith [(abs_le.mp ha).1]) (sq_nonneg _))
  obtain ⟨z,hz,e⟩ := h.approx hv (by norm_num) hb h'
  exact ⟨z,hz,e.trans_eq (by ring)⟩

end Window
end KSVacuum.Well
