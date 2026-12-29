import KSVacuum.CoverKernelFineFamily
import KSVacuum.CoverKernelFinePaired

/-!
# Uniform large-count regular histories for the two weak clocks
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

open ScheduledRun

variable {m : ℕ} (hm : 1 < m) {θ : Oscillator.Threshold} {B β c : ℝ}
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (p : Weak.Constants m θ c)
  {R : ℕ} {τ D α A ρ H L J : ℝ}
  (ready : Weak.small (fun x => RectPlan.Ready m R (Nat.zero_lt_of_lt hm)
    B β τ D α A ρ c H L (x/Weak.R x^2) (lowerLength c*x) (upperLength θ c*x)))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ) (uρ : ρ ≤ 1)
  (q : Pays p (manyRate (standardWindows m (Nat.zero_lt_of_lt hm)) R ρ c B / 2 / 2))
  (j₀ : perBond m (Nat.zero_lt_of_lt hm) α A B β ρ H ≤ J)
include hc sf r₀ small ready ha gap hρ uρ q j₀

theorem uniform_pairs (large : 100 ≤ m) : Weak.small (Microscopic.PairsAt hm p J) := by
  have t := Weak.split_exists hm (by omega) p.params
  apply ((ready.and (fine_room m)).and ((clockRoom_small hc).and t)).mono
  rintro x _ _ ⟨⟨r,f⟩,h,u⟩ hx N d size
  let : NeZero N := ⟨d.pos.ne'⟩
  obtain ⟨g⟩ := u size
  have hδ := div_pos (mul_pos hc g.grid.cut.pos) hx
  exact ⟨g,hδ,paired_grid hc sf r₀ small d hx hδ p r ha gap hρ uρ f h q j₀ large size⟩

end KSVacuum.Haar.Forest.Rect.Slices
