import KSVacuum.RectTensorSlots

/-!
# Differentiating the local strip estimate at the constant field
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Folding
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T r : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i j : Fin 3) {δ ε : ℝ}
  (h : Tangent U A) (b : ∀ y, Near r x y → ∀ i j, ‖curl y i j A‖ ≤ δ)
  (q : InBox z r) (u : 0 ≤ δ)

include h b in
theorem nearby_plaquettes (p : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, LocalBound (U t) x r ((δ+ε)*|t|) := by
  have f : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ y i j, Near r x y →
      face (U t) y i j ≤ (δ+ε)*|t| := by
    apply eventually_all.mpr
    intro y
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases a : Near r x y
    · have l := (h.face y i j).tendsto_slope_zero.norm
      have e : difference y i j (U 0) = 0 := by rw [h.at_zero]; simp [difference]
      filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds
        ((b y a i j).trans_lt (lt_add_of_pos_right δ p)))] with t ht v
      intro _
      simp only [zero_add,e,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv] at v
      have z : t ≠ 0 := ht
      rw [face,dist_repr,mul_comm _ |t|]
      exact ((inv_mul_lt_iff₀ (abs_pos.mpr z)).mp v).le
    exact Eventually.of_forall fun _ e => (a e).elim
  exact f.mono fun _ e y a i j => e y i j a

omit [NeZero N] [NeZero M] [NeZero T] in
include q in
theorem chi_identity :
    chi x z i 1 = 0 := by
  apply norm_le_zero_iff.mp
  have e := path 1 x z i q (δ := 0) (fun y _ a b => (Mesh.trivial N M T).face y a b)
    le_rfl
  simpa using e

include h b q u

theorem circulation_eps (p : 0 < ε) :
    |colour (circulation x z i A) j| ≤ logCost * (2*r*(δ+ε)) := by
  have l := (chi_deriv x z i h j).tendsto_slope_zero.norm
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto l
  filter_upwards [self_mem_nhdsWithin,nearby_plaquettes x h b p] with t ht d
  have e := (norm_le_pi_norm _ j).trans (path (U t) x z i q d (by positivity))
  have v : t ≠ 0 := ht
  simp only [zero_add,h.at_zero,chi_identity x z i q,Pi.zero_apply,sub_zero,norm_smul,
    Real.norm_eq_abs,abs_inv]
  apply (inv_mul_le_iff₀ (abs_pos.mpr v)).mpr
  exact (show |chi x z i (U t) j| ≤ _ from e).trans_eq (by ring)

theorem circulation_sharp :
    |colour (circulation x z i A) j| ≤ logCost * (2*r*δ) := by
  have f : Tendsto (fun ε : ℝ => logCost * (2*r*(δ+ε))) (𝓝[>] 0)
      (𝓝 (logCost * (2*r*δ))) := by
    have y : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using ((y.const_add δ).const_mul (2*(r:ℝ))).const_mul logCost
  exact ge_of_tendsto f (eventually_mem_nhdsWithin.mono fun _ p => circulation_eps x z i j h b q u p)

end KSVacuum.Haar.Forest.Rect.TreeChart
