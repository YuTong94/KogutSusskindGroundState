import KSVacuum.RectJetComposition

/-!
# Pointwise derivative estimates on open neighborhoods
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

structure At (n : ℕ) (x : E) (f : E → F) (C D : ℝ) : Prop where
  smooth : ContDiffAt ℝ n f x
  size : 0 ≤ C
  scale : 0 ≤ D
  bound : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ C * D^j

theorem Control.at_point (b : Control n f C D) (x : E) : At n x f C D :=
  ⟨b.smooth.contDiffAt,b.size,b.scale,fun i u => b.bound i u x⟩

theorem At.mono (h : At n x f C D) (p : C ≤ K) (q : D ≤ L) : At n x f K L :=
  ⟨h.smooth,h.size.trans p,h.scale.trans q,fun i u =>
    (h.bound i u).trans (mul_le_mul p (pow_le_pow_left₀ h.scale q _) (pow_nonneg h.scale _)
      (h.size.trans p))⟩

theorem At.unit (h : At n x f C D) (p : ‖f x‖ ≤ 1) : At n x f 1 (max 1 C * D) := by
  have d := h.scale
  refine ⟨h.smooth,zero_le_one,by positivity,fun i u => ?_⟩
  rw [one_mul]
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero,pow_zero]; exact p
  | succ i =>
    rw [mul_pow]
    exact (h.bound _ u).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))) (by positivity))

theorem neighborhood (h : ContDiffAt ℝ n f x) :
    ∃ s : Set E, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n f s := by
  obtain ⟨s,b,k⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨S,r,o,a⟩ := mem_nhds_iff.mp b
  exact ⟨S,o,a,k.mono r⟩

theorem At.compose (h : At n x f 1 D) (u : ContDiffAt ℝ n g (f x)) (q : 0 ≤ C)
    (b : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C) :
    At n x (g ∘ f) (n.factorial*C) D := by
  refine ⟨u.comp x h.smooth,mul_nonneg (by positivity) q,h.scale,fun i p => ?_⟩
  obtain ⟨s,a,e,k⟩ := neighborhood h.smooth
  obtain ⟨t,w,z,l⟩ := neighborhood u
  obtain ⟨r,y,o,m⟩ := mem_nhds_iff.mp (inter_mem (a.mem_nhds e)
    (h.smooth.continuousAt.preimage_mem_nhds (w.mem_nhds z)))
  have e' := norm_iteratedFDerivWithin_comp_le l (k.mono (y.trans Set.inter_subset_left))
    (by exact_mod_cast p : (i:ℕ∞ω) ≤ n) w.uniqueDiffOn o.uniqueDiffOn
    (fun _ hy => (y hy).2) m (C := C) (D := D)
  simp only [iteratedFDerivWithin_of_isOpen _ o m,iteratedFDerivWithin_of_isOpen _ w z] at e'
  refine (e' (fun j r => b j (r.trans p)) (fun j _ r =>
    by simpa only [one_mul] using h.bound j (r.trans p))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.factorial_le p)) q) (pow_nonneg h.scale _)

end KSVacuum.Haar.Forest.Rect.Jets
