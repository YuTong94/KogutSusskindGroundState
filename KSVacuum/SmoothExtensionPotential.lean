import KSVacuum.SmoothExtensionVariation

/-!
# The selected smooth representative for the differentiated Gaussian identities
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Radial

variable {I : Type} [Fintype I] {s : ℝ} (hs : 0 < s)
  (x y : Space I) (i : I) (a : Fin 3)
variable {W : Space I → ℝ} {B : ℝ}

include hs

theorem agrees (W : Space I → ℝ) :
    Set.EqOn (W ∘ truncate s) W (closedBall 0 (s/2)) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  rw [Function.comp_apply,truncate_id hs x hx]

theorem derivatives_agree (W : Space I → ℝ) (r : ℕ) :
    iteratedFDeriv ℝ r (W ∘ truncate s) 0 = iteratedFDeriv ℝ r W 0 := by
  have h : W ∘ truncate s =ᶠ[𝓝 (0 : Space I)] W :=
    (truncate_near hs 0 (by rw [norm_zero]; positivity)).fun_comp W
  exact (h.iteratedFDeriv ℝ r).eq_of_nhds

theorem extension_smooth {r : WithTop ℕ∞} (hr : r ≤ ∞)
    (q : ∀ x ∈ closedBall 0 (2*s), ContDiffAt ℝ r W x) :
    ContDiff ℝ r (W ∘ truncate s) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (q _ (truncate_mem hs x)).comp x ((truncate_smooth s).of_le hr).contDiffAt

theorem bounded (q : ContinuousOn W (closedBall 0 (2*s))) :
    ∃ D, ∀ x, |(W ∘ truncate s) x| ≤ D := by
  obtain ⟨D,h⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn q
  exact ⟨D,fun x => h _ (truncate_mem hs x)⟩

variable [DecidableEq I]

theorem extension_potential (v : Variation (closedBall 0 (2*s)) B W) :
    Potential (B*(3*slope s)) (W ∘ truncate s) := by
  have a := variation hs v
  obtain ⟨D,h⟩ := bounded hs v.lipschitz.continuousOn
  refine ⟨a.pos,continuousOn_univ.mp a.lipschitz.continuousOn,⟨-D,fun x => (abs_le.mp (h x)).1⟩,?_⟩
  intro x i t
  have z := a.estimate (x+Pi.single i t) (Set.mem_univ _) x (Set.mem_univ _)
  rw [sumDist_step] at z
  linarith

end KSVacuum.Perturbed.Radial
