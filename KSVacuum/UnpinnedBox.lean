import KSVacuum.BoundaryReadout
import KSVacuum.PinnedTraces

/-!
# A compact-box reduction using only unpinned data
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

open Set Real

namespace Rows.Distortion
variable {r k : Rows μ} {Q R D a : ℝ} (h : Distortion r k Q R D)

include h in
theorem joins {s l : Rows μ} (d : Distortion s l Q R D) {u v : Retention Ω}
    (hr : u.Acts r) (hk : u.Acts k) (hs : v.Acts s) (hl : v.Acts l) (ha : 0 < a)
    (hj : r.Joins Q a s) : k.Joins R (exp (-(3*D))*a) l := by
  intro A B hA hB
  have t := h.marginal hr hk A
  have v := d.marginal hs hl B
  have n := mul_le_mul t v (div_nonneg (l.marginal_nonneg _) d.total'.le)
    ((div_nonneg (k.marginal_nonneg _) h.total'.le).trans t)
  have e : exp (-(3*D)) * exp D * exp D = exp (-D) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  rw [mul_assoc (exp _ * a)]
  refine (mul_le_mul_of_nonneg_left n (by positivity)).trans ?_
  apply le_trans _ (h.joint _ hB)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hj A B hA hB) (exp_pos _).le)
  rw [← e]
  exact le_of_eq (by ring)

end Rows.Distortion
end KSVacuum.Transfer

namespace KSVacuum.Physical
open Transfer Bands Haar Real

def boxCap (w : Costs) (x₀ : ℝ) := traceCap w.E w.B (128/x₀^2)
def boxGap (w : Costs) (x₀ : ℝ) :=
  compactConstant x₀ w.E w.B (128/x₀^2) (exp (-(3*(64/x₀^2)))*w.factor)

theorem boxGap_pos (w : Costs) {x₀ : ℝ} (hx : 0 < x₀) : 0 < boxGap w x₀ :=
  compactConstant_pos hx (mul_pos (exp_pos _) (exp_pos _))

namespace Problem
variable {N m : ℕ} (p : Problem N m) {x₀ : ℝ} {w : Costs}

def BoxLoss (w : Costs) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (k : Retention (Config N)) : Prop :=
  (p.bare.kept ht k).rows.failureMass ≤ p.bare.spectrum.Q (2*t/p.x) *
    (exp (-(64/x₀^2)) * (1/(1000000 * boxCap w x₀)))

abbrev BoxMatching (w : Costs) {t : ℝ} (ht : 0 < t) (k l : Retention (Config N)) :=
  Matching w (p.bare.kept ht k).rows (p.bare.kept ht l).rows (p.bare.spectrum.Q (2*t/p.x))

/-- The two inputs at the first stopping scale are unshifted masses of
regular histories. The second stopping scale uses conditional endpoint
weights for each marginal, their separate losses and the band construction. -/
def BareBox (w : Costs) (x₀ : ℝ) : Prop :=
  ∃ (t A : ℝ) (pos : 0 < t) (k l : Retention (Config N)), t ≤ 2 ∧
  RegularMass (p.bare.spectrum.Z (2*t/p.x)) (2*t*A) w.E w.B ∧
  RegularMass (p.bare.spectrum.Z (4*t/p.x)) (4*t*A) w.E w.B ∧
  p.BoxLoss w x₀ pos k ∧ p.BoxLoss w x₀ pos l ∧ Nonempty (p.BoxMatching w pos k l)

theorem same_operator {t : ℝ} {ht : 0 < t} (a b : p.Retained ht) : a.rows.K = b.rows.K :=
  (rfl : (p.shiftedHeat ht).op = (p.shiftedHeat ht).op)

theorem bare_gap (hx : 0 < x₀) (h : x₀ ≤ p.x) (hu : p.u ≤ 1) (e : p.BareBox w x₀) :
    boxGap w x₀ ≤ p.spectrum.gap := by
  obtain ⟨z,A,hp,k,l,ht,hs,hl,hlo,hlo',⟨hmch⟩⟩ := e
  have s := p.distortion hp k ht hx h hu
  have s' := p.distortion hp l ht hx h hu
  have t' := p.bare.kept_acts hp l
  have r' := p.kept_acts hp l
  have t := p.bare.kept_acts hp k
  have r := p.kept_acts hp k
  have v := (p.kept hp k).slab
  have j := s.joins s' t r t' r' (show 0 < w.factor from exp_pos _) (hmch.joins s.total)
  have ha : 0 < exp (-(3*(64/x₀^2))) * w.factor := mul_pos (exp_pos _) (exp_pos _)
  exact Transfer.paired_gap (S := p.spectrum) (x := p.x) (t := z) (A := A) (E := w.E)
    (B := w.B) (b := 128/x₀^2) (p.kept hp k).rows (p.kept hp l).rows
    (p.same_operator (p.kept hp k) (p.kept hp l)) hx h hp ht ha
    (p.first_scale (t := 2*z) (by positivity) (by linarith) hx h hu hs)
    (p.first_scale (t := 4*z) (by positivity) (by linarith) hx h hu hl)
    v j (s.failure t r hlo) (s'.failure t' r' hlo') le_rfl

end Problem
end KSVacuum.Physical
