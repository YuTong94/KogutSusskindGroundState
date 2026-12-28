import KSVacuum.OrthonormalSum
import KSVacuum.TreeSubstitution
import KSVacuum.RampSpeed

/-!
# The residual tensor basis embeds isometrically in the scheduled full band
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Haar Test Poly Ramp

abbrev ResidualIndex (N n : ℕ) := Free N → Idx n
variable {N n S k : ℕ} (hn : 0 < N) (hd : padding N n ≤ k)

def treeState (a : ResidualIndex N n) : band hn .full k :=
  let h := of_cut (cut_mono hd (padded hn a))
  ⟨wave N (undoTree hn a),h,smooth_of_mem hn h⟩

theorem tree_ortho : Orthonormal ℂ (treeState hn hd) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪wave N (undoTree hn i),wave N (undoTree hn j)⟫_ℂ = _
  rw [L2.inner_def]
  let f (e : Free N) (q : GroupQ) := phi (j e) q * conj (phi (i e) q)
  let g := fun z : Free N → GroupQ => ∏ e, f e (z e)
  have hg : Continuous g := by unfold g f; fun_prop
  have m := tree_law hn
  calc
    _ = ∫ U, g (Haar.fix hn U) ∂law N := by
      apply integral_congr_ae
      filter_upwards [wave_value (undoTree hn i),wave_value (undoTree hn j)] with U a b
      rw [a,b,RCLike.inner_apply,undo_eval,undo_eval,map_prod,← prod_mul_distrib]
    _ = ∫ z, g z ∂Haar.product probability (Free N) := by
      rw [← m.map_eq,integral_map m.measurable.aemeasurable hg.aestronglyMeasurable]
    _ = ∏ e, (if i e = j e then (1:ℂ) else 0) := by
      unfold g
      rw [integral_fintype_prod_eq_prod (E := fun _ : Free N => GroupQ) f]
      exact prod_congr rfl fun e _ => phi_ortho _ _
    _ = _ := by
      by_cases h : i = j
      · simp [h]
      obtain ⟨e,he⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ e) (ite_eq_right he)

def treeLift : EuclideanSpace ℂ (ResidualIndex N n) →ₗ[ℂ] band hn .full k where
  toFun v := ∑ i, v i • treeState hn hd i
  map_add' v w := by simp [add_smul,sum_add_distrib]
  map_smul' c v := by simp [smul_sum,mul_smul]

def treeIsometry : EuclideanSpace ℂ (ResidualIndex N n) →ₗᵢ[ℂ] band hn .full k :=
  (treeLift hn hd).isometryOfInner fun v w => by
    classical
    change ⟪∑ i, v i • treeState hn hd i,∑ j, w j • treeState hn hd j⟫_ℂ = _
    rw [PiLp.inner_apply]
    exact Initialization.synthesis_inner (tree_ortho hn hd) v.ofLp w.ofLp

theorem enough_padding (hS : 2 ≤ S) (hN : N ≤ S) :
    padding N (2*S^140) ≤ twiceSpin S := by
  have a : N^2+1 ≤ S^3 := by
    have e : N^2 ≤ S^2 := by gcongr
    rw [pow_succ S 2]
    nlinarith [show 1 ≤ S^2 by exact Nat.one_le_pow _ _ (by omega)]
  have b : 4*N+1 ≤ S^4 := by
    have t : 8 ≤ S^3 := by simpa using Nat.pow_le_pow_left hS 3
    rw [pow_succ S 3]
    nlinarith
  unfold padding twiceSpin
  calc
    _ ≤ S^3*(S^4*(2*S^140)) := by gcongr
    _ = 2*S^147 := by ring
    _ ≤ _ := by gcongr; omega

def scheduledTree (hS : 2 ≤ S) (hN : N ≤ S) :
    EuclideanSpace ℂ (ResidualIndex N (2*S^140)) →ₗᵢ[ℂ] band hn .full (twiceSpin S) :=
  treeIsometry hn (enough_padding hS hN)

end KSVacuum.Physical.Tensor
