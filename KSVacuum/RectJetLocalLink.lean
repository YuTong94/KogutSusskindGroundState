import KSVacuum.RectJetUniform
import KSVacuum.RectJetLinks

/-!
# Local derivative estimates for products and inverses of group-valued maps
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
variable {u : E}

def AtLink (n : ℕ) (u : E) (U : E → GroupQ) (D : ℝ) :=
  At n u (fun x => reprQ (U x)) 1 D

theorem Link.here (h : Link n U D) (u : E) : AtLink n u U D := Control.at_point h u

theorem AtLink.const (g : GroupQ) (b : 0 ≤ D) : AtLink n u (fun _ => g) D :=
  ((Link.const g).mono b).here u

theorem AtLink.mono (h : AtLink n u U D) (l : D ≤ L) :
    AtLink n u U L := At.mono h le_rfl l

theorem AtLink.mul (h : AtLink n u U D) (v : AtLink n u V L) :
    AtLink n u (fun t => U t * V t) (D+L) := by
  unfold AtLink at *
  simp only [map_mul]
  simpa only [one_mul] using h.mul v

theorem AtLink.inv (u₀ : AtLink n u U D) : AtLink n u (fun t => (U t)⁻¹) D := by
  unfold AtLink at *
  simp only [inv_repr]
  change At n u (adjointIso ∘ fun x => reprQ (U x)) 1 D
  refine ⟨adjointIso.toContinuousLinearMap.contDiff.contDiffAt.comp u u₀.smooth,
    u₀.size,u₀.scale,fun i p => ?_⟩
  rw [adjointIso.norm_iteratedFDeriv_comp_left u₀.smooth
    (by exact_mod_cast p : (i:ℕ∞ω) ≤ n)]
  exact u₀.bound i p

end KSVacuum.Haar.Forest.Rect.Jets
