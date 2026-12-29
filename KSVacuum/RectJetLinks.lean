import KSVacuum.RectJetCompact

/-!
# Unit link families whose derivative bounds add along paths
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
open Atlas
variable {U V : E → GroupQ}

def Link (n : ℕ) (U : E → GroupQ) (D : ℝ) :=
  Control n (fun x => reprQ (U x)) 1 D

theorem Link.const (g : GroupQ) : Link n (fun _ : E => g) 0 :=
  Control.const _ (repr_unit g).le

theorem Link.mono (u : Link n U D) (e : D ≤ L) : Link n U L := Control.mono u le_rfl e

theorem Link.mul (u : Link n U D) (v : Link n V L) :
    Link n (fun x => U x * V x) (D + L) := by
  unfold Link at *
  simp only [map_mul]
  simpa only [one_mul] using u.mul v

def adjointIso : ℍ →ₗᵢ[ℝ] ℍ where
  toLinearMap := conjugation.toLinearMap
  norm_map' := norm_star

theorem Link.inv (u : Link n U D) : Link n (fun x => (U x)⁻¹) D := by
  unfold Link at *
  simp only [inv_repr]
  change Control n (adjointIso ∘ fun x => reprQ (U x)) 1 D
  refine ⟨adjointIso.toContinuousLinearMap.contDiff.comp u.smooth,u.size,u.scale,fun i p x => ?_⟩
  rw [adjointIso.norm_iteratedFDeriv_comp_left u.smooth.contDiffAt
    (by exact_mod_cast p : (i:ℕ∞ω) ≤ n)]
  exact u.bound i p x

theorem Link.read (u : Link n U D) {I : Type} [Fintype I] (i : I) :
    Link n (fun x : I → E => U (x i)) D := Control.read u i

end KSVacuum.Haar.Forest.Rect.Jets
