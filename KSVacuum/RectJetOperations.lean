import KSVacuum.RectJetPoint

/-!
# Local product estimates and simultaneous control of finite coordinate arrays
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
variable {x : E} {f : E → F} {g : F → G}

theorem At.mul {f g : E → A} (h : At n x f C D) (p : At n x g K L) :
    At n x (fun y => f y * g y) (C*K) (D+L) := by
  refine ⟨h.smooth.mul p.smooth,mul_nonneg h.size p.size,add_nonneg h.scale p.scale,fun i u => ?_⟩
  obtain ⟨s,a,e,k⟩ := neighborhood h.smooth
  obtain ⟨t,w,z,l⟩ := neighborhood p.smooth
  have o := a.inter w
  have m : x ∈ s ∩ t := ⟨e,z⟩
  have q := norm_iteratedFDerivWithin_mul_le (k.mono Set.inter_subset_left)
    (l.mono Set.inter_subset_right) o.uniqueDiffOn m (by exact_mod_cast u : (i:ℕ∞ω) ≤ n)
  simp only [iteratedFDerivWithin_of_isOpen _ o m] at q
  refine q.trans ?_
  rw [add_pow,Finset.mul_sum]
  refine Finset.sum_le_sum fun j v => ?_
  have r := h.size
  have b := h.scale
  have d := mem_range.mp v
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.bound j (by omega))
    (Nat.cast_nonneg _)) (p.bound (i-j) (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem assemble {I : Type} [Fintype I] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E → I → F} (b : 0 ≤ C) (p : 0 ≤ D)
    (h : ∀ i, At n x (fun t => z t i) C D) : At n x z C D := by
  have u : ContDiffAt ℝ n z x := contDiffAt_pi.mpr fun i => (h i).smooth
  refine ⟨u,b,p,fun j v => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let q : (I → F) →L[ℝ] F := ContinuousLinearMap.proj i
  change ‖(q.compContinuousMultilinearMap (iteratedFDeriv ℝ j z x)) m‖ ≤ _
  rw [← q.iteratedFDeriv_comp_left u (by exact_mod_cast v : (j:ℕ∞ω) ≤ n)]
  exact ((iteratedFDeriv ℝ j (q ∘ z) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right ((h i).bound j v) (by positivity))

end KSVacuum.Haar.Forest.Rect.Jets
