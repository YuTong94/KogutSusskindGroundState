import KSVacuum.MicroTransportFamily
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Compactness and uniform linearization of functions on continuous sections
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {T E F : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem tube_eventually {Z : Type} [TopologicalSpace Z] {z : Z} {P : Z → T → Prop}
    (h : ∀ t : T, ∀ᶠ w : Z × T in 𝓝 (z,t), P w.1 w.2) :
    ∀ᶠ w in 𝓝 z, ∀ t, P w t := by
  let W := {w : Z × T | P w.1 w.2}
  have b : ({z} : Set Z) ×ˢ (Set.univ : Set T) ⊆ interior W := by
    rintro ⟨x,t⟩ ⟨e,_⟩
    change x = z at e
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨U,V,u,_,j,k,l⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior b
  filter_upwards [u.mem_nhds (j rfl)] with x hx
  exact fun t => interior_subset (l (show (x,t) ∈ U ×ˢ V from ⟨hx,k (Set.mem_univ _)⟩))

variable {p : C(T,E)} {f : E → F} {ε : ℝ}
omit [NormedSpace ℂ E] in
theorem paths_eventually {P : E → Prop} (h : ∀ t, ∀ᶠ x in 𝓝 (p t), P x) :
    ∀ᶠ q in 𝓝 p, ∀ t, P (q t) := by
  apply tube_eventually
  intro t
  have k : Continuous (fun z : C(T,E) × T => z.1 z.2) := by fun_prop
  exact k.continuousAt.eventually (h t)

omit [TopologicalSpace T] [CompactSpace T] in
theorem linearization {x : E} (h : ContDiffAt ℂ 1 f x) (b : 0 < ε) :
    ∀ᶠ v : E × E in 𝓝 (x,x),
      ‖f v.1 - f v.2 - fderiv ℂ f v.2 (v.1 - v.2)‖ ≤ ε * ‖v.1 - v.2‖ := by
  have h₁ := Asymptotics.isLittleO_iff.mp (h.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO
    (half_pos b)
  have c : ContinuousAt (fun v : E × E => fderiv ℂ f v.2) (x,x) :=
    (h.fderiv_right (m := 0) (by simp)).continuousAt.comp continuousAt_snd
  filter_upwards [h₁,c.eventually (ball_mem_nhds _ (half_pos b))] with v hv ht
  rw [dist_eq_norm] at ht
  have u := (fderiv ℂ f v.2 - fderiv ℂ f x).le_opNorm (v.1-v.2)
  have e := u.trans (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))
  rw [show f v.1 - f v.2 - (fderiv ℂ f v.2) (v.1 - v.2) =
      (f v.1 - f v.2 - (fderiv ℂ f x) (v.1-v.2)) -
      (fderiv ℂ f v.2 - fderiv ℂ f x) (v.1-v.2) by rw [_root_.sub_apply]; abel]
  refine (norm_sub_le ..).trans ((add_le_add hv e).trans_eq ?_)
  rw [← add_mul,add_halves]

end KSVacuum.Physical.MicroEuler
