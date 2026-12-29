import KSVacuum.RectFiberSelected

/-!
# Exact reserved Haar substitution with arbitrary continuous parent-dependent references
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
variable (L : Patch k)
open Set
variable (A : (Edge n m l → GroupQ) → P.Slot → GroupQ)
  {S : Set (Edge n m l → GroupQ)}

theorem reserved_substitution (hs : MeasurableSet S) (a : ContinuousOn A S)
    (h : ∀ B ∈ S, P.Nearby B (A B) R L)
    (F : (P.Slot → GroupQ) → ENNReal) :
    (∫⁻ X in P.inverseBranch R L A '' S, F X ∂product probability P.Slot) =
      ∫⁻ B in S, ENNReal.ofReal (P.reservedDensity B (A B) R L) *
        F (P.inverseBranch R L A B) ∂product probability (Edge n m l) := by
  let H : P.Internal → GroupQ := fun _ => 1
  let D := P.inverseBranch R L A '' S
  let G := P.inverseBranch R L A ∘ P.orient.symm
  have m : MeasurableSet D := hs.image_of_continuousOn_injOn (P.inverse_cont R L A a h)
    (P.inverse_branch_inj R L A h)
  have w : LeftInvOn G (P.output R H) D := by
    rintro _ ⟨B,e,rfl⟩
    have t : P.output R H (P.inverseBranch R L A B) = P.orient B :=
      P.output_restored B _ _ _ _ (h B e)
    simp only [G,Function.comp_apply,t,Equiv.symm_apply_apply]
  have v : ∀ U ∈ D, ArrayChart.Regular (P.output R H) U ∧
      0 < ArrayChart.jacobian (P.output R H) U := by
    rintro _ ⟨B,e,rfl⟩
    have u := P.restored_regular B _ R H L (h B e)
    exact ⟨u.1,u.2.1⟩
  have t := ArrayChart.inverse_area (P.output R H) m (fun U u => (v U u).1)
    w.injOn (fun U u => (v U u).2) G w F
  unfold D at t
  rw [P.inverse_image R H L A h,P.orient_integral hs] at t
  apply t.trans
  apply setLIntegral_congr_fun hs
  intro B e
  simp only [G,Function.comp_apply,Equiv.symm_apply_apply]
  exact congrArg (fun r => ENNReal.ofReal r * F (P.inverseBranch R L A B))
    (P.restored_regular B _ R H L (h B e)).2.2

end KSVacuum.Haar.Forest.Rect.Mesh
