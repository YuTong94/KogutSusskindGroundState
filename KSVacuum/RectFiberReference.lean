import KSVacuum.RectFiberFormula
import KSVacuum.RectFillVariation
import KSVacuum.ForestContinuous

/-!
# Forest-gauged reference data and exact zero-variable coefficients
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)

def pivot (B : Edge n m l → GroupQ) := (P.separate (P.reference B)).2.1
def origin (B : Edge n m l → GroupQ) := (P.separate (P.reference B)).2.2

theorem pivot_cont : Continuous P.pivot := by
  apply continuous_pi
  intro a
  have h := (P.routing.fixed_cont (P.childEdge a)).comp P.reference_cont
  simp only [pivot,separate_eq]
  by_cases w : a.2.2 = true
  · simp only [w,ite_true]
    exact h.inv
  simp only [ite_eq_right w]
  exact h

theorem origin_cont : Continuous P.origin := by
  apply continuous_pi
  intro a
  simp only [origin,separate_eq]
  exact (P.routing.fixed_cont a.val.val).comp P.reference_cont

theorem origin_word :
    P.pivot B (s,ports (input j z)) * P.tail s j z (P.origin B) =
      P.word (P.reference B) (shift z.1) (shift z.2) s.val (ports j) := by
  rw [P.word_separate _ _ _ _ _ (shift_support z.1) (shift_support z.2)]
  simp only [pivot,origin,input,chosen,Equiv.apply_symm_apply,tail]

theorem coeff_distance :
    ‖P.coefficients B X R s j z - 1‖ =
      dist (X (s,ports (input j z)) * P.tail s j z R) (P.target s j B) := by
  rw [← end_dist,dist_repr, map_one]
  rfl

theorem origin_error {δ : ℝ} (c : Curvature B δ) :
    ‖P.coefficients B (P.pivot B) (P.origin B) s j z - 1‖ ≤ areaBound k δ := by
  rw [P.coeff_distance,P.origin_word]
  exact P.reference_word _ _ B c z

end KSVacuum.Haar.Forest.Rect.Mesh
