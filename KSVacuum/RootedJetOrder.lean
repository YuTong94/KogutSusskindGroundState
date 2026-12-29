import KSVacuum.VarianceRootJetOps
import KSVacuum.RectJetPoint

/-!
# Orders of vanishing of rooted Taylor terms
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Haar.Forest.Rect.Jets
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r m : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}

/-- All derivatives of strictly smaller degree vanish. -/
structure FlatJet (z : E) (n : ℕ) (u : E → F) : Prop where
  smooth : ContDiffAt ℝ ∞ u z
  zero : ∀ r < n, iteratedFDeriv ℝ r u z = 0

namespace FlatJet

theorem mono (a : FlatJet z n u) (e : m ≤ n) : FlatJet z m u :=
  ⟨a.smooth,fun _ h => a.zero _ (h.trans_le e)⟩

theorem first (a : ContDiffAt ℝ ∞ u z) (h : u z = 0) : FlatJet z 1 u := by
  refine ⟨a,fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  ext
  simp [h]

theorem vanishing (a : ContDiffAt ℝ ∞ u z) (h : u z = 0) (b : fderiv ℝ u z = 0) :
    FlatJet z 2 u := by
  refine ⟨a,fun i hi => ?_⟩
  interval_cases i
  · exact (first a h).zero 0 (by decide)
  ext
  simp [iteratedFDeriv_one_apply,b]

theorem match_zero (a : FlatJet z n u) (h : r < n) :
    MatchJet z r u (fun _ => (0:F)) := by
  refine ⟨a.smooth,contDiffAt_const,fun i hi => ?_⟩
  rw [a.zero _ (hi.trans_lt h)]
  cases i with
  | zero => ext; simp
  | succ i => rw [iteratedFDeriv_succ_const,Pi.zero_apply]

theorem of_match (a : MatchJet z n u v) : FlatJet z (n+1) (u-v) := by
  refine ⟨a.left.sub a.right,fun r h => ?_⟩
  rw [iteratedFDeriv_sub_apply (a.left.of_le (by simp)) (a.right.of_le (by simp)),
    a.eq _ (by omega),sub_self]

theorem to_match (a : FlatJet z (n+1) (u-v))
    (l : ContDiffAt ℝ ∞ u z) (r : ContDiffAt ℝ ∞ v z) : MatchJet z n u v := by
  refine ⟨l,r,fun i hi => ?_⟩
  have d := a.zero i (by omega)
  rw [iteratedFDeriv_sub_apply (l.of_le (by simp)) (r.of_le (by simp))] at d
  exact sub_eq_zero.mp d

theorem add (a : FlatJet z n u) (b : FlatJet z n v) : FlatJet z n (u+v) := by
  refine ⟨a.smooth.add b.smooth,fun i hi => ?_⟩
  rw [iteratedFDeriv_add_apply (a.smooth.of_le (by simp)) (b.smooth.of_le (by simp)),
    a.zero i hi,b.zero i hi,add_zero]

theorem mul (a : FlatJet z n f) (b : FlatJet z m g) :
    FlatJet z (n+m) (fun y => f y * g y) := by
  refine ⟨a.smooth.mul b.smooth,fun i hi => ?_⟩
  obtain ⟨s,o,l,k⟩ := neighborhood (a.smooth.of_le (by simp : (i:WithTop ℕ∞) ≤ ∞))
  obtain ⟨t,w,y,h⟩ := neighborhood (b.smooth.of_le (by simp : (i:WithTop ℕ∞) ≤ ∞))
  have d := o.inter w
  have e : z ∈ s ∩ t := ⟨l,y⟩
  have q := norm_iteratedFDerivWithin_mul_le (k.mono Set.inter_subset_left)
    (h.mono Set.inter_subset_right) d.uniqueDiffOn e (n := i) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ d e] at q
  apply norm_le_zero_iff.mp
  refine q.trans_eq (sum_eq_zero fun j hj => ?_)
  have := mem_range.mp hj
  by_cases p : j < n
  · rw [a.zero j p,norm_zero,mul_zero,zero_mul]
  rw [b.zero (i-j) (by omega),norm_zero,mul_zero]

theorem constant (z : E) (c : ℝ) : FlatJet z 0 (fun _ => c) :=
  ⟨contDiffAt_const,fun _ e => (Nat.not_lt_zero _ e).elim⟩

theorem scalar (a : FlatJet z n f) (c : ℝ) : FlatJet z n (fun y => c * f y) := by
  simpa only [zero_add] using (constant z c).mul a

end FlatJet

end KSVacuum.Perturbed.Variance.Roots
