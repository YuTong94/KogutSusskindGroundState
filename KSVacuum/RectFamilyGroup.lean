import KSVacuum.RectFiberCoercive

/-!
# Real-analytic quaternion families on a normed parameter space
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
  {U V : E → GroupQ}

def FamilyAt (z : E) (U : E → GroupQ) := ContDiffAt ℝ ω (fun x => reprQ (U x)) z

def conjugation : ℍ →L[ℝ] ℍ where
  toFun q := star q
  map_add' := star_add
  map_smul' := by intro c q; simp
  cont := continuous_star

namespace FamilyAt

theorem const (g : GroupQ) : FamilyAt z (fun _ => g) := contDiffAt_const

theorem mul (u : FamilyAt z U) (v : FamilyAt z V) : FamilyAt z (fun x => U x * V x) := by
  simp only [FamilyAt,map_mul] at *
  exact u.mul v

theorem inv (u : FamilyAt z U) : FamilyAt z (fun x => (U x)⁻¹) := by
  unfold FamilyAt at *
  simp only [inv_repr]
  exact conjugation.contDiff.contDiffAt.comp z u

theorem rotation {f : E → Color} (h : ContDiffAt ℝ ω f z) :
    FamilyAt z (fun x => rotate (f x)) := by
  have u : ContDiff ℝ ω (exp : ℍ → ℍ) :=
    contDiff_iff_contDiffAt.mpr fun _ => (exp_analytic _).contDiffAt
  unfold FamilyAt
  simp_rw [show ∀ a, reprQ (rotate a) = exp (embed a) from rotate_val]
  exact u.contDiffAt.comp z (embed.contDiff.contDiffAt.comp z h)

end FamilyAt

end KSVacuum.Haar.Forest.Rect
