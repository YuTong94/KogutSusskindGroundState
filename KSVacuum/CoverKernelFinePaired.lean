import KSVacuum.CoverKernelFineClock
import KSVacuum.CoverKernelFinePair
import KSVacuum.CoverKernelFinePitches

/-!
# Joint one-period and two-period history estimates
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

open ScheduledRun

variable {N m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  {θ : Oscillator.Threshold} {B β : ℝ} [NeZero N]
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x) (p : Weak.Constants m θ c)
  {R : ℕ} {τ D α A ρ H L J : ℝ}
  (ready : RectPlan.Ready m R (Nat.zero_lt_of_lt hm) B β τ D α A ρ c H L
    (x/Weak.R x^2) (lowerLength c*x) (upperLength θ c*x))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ) (uρ : ρ ≤ 1)
  (room : FineRoom m x) (h : ClockRoom c x)
  (q : Pays p (manyRate (standardWindows m (Nat.zero_lt_of_lt hm)) R ρ c B / 2 / 2))
  (j₀ : perBond m (Nat.zero_lt_of_lt hm) α A B β ρ H ≤ J)
include hc sf r₀ small ready ha gap hρ uρ room h q j₀

/-- The reference period in both scalars is the same spatial count.
It cancels exactly in the comparison of the two time lengths. -/
theorem paired (a : ScheduledRun g (θ.periods (c*g.b/x)) n j)
    (b : ScheduledRun g (2*θ.periods (c*g.b/x)) n j) :
    Nonempty (Microscopic.RegularPair d p g hx hδ J) := by
  have z := div_pos hx (Nat.cast_pos.mpr (NeZero.pos N))
  obtain ⟨G,S,w⟩ := common (ready.seed _ z (a.first_spacing hx))
  have y₁ : θ.periods (c*g.b/x) = roundedCount θ c g.b x 1 := (mul_one _).symm
  have y₂ : 2*θ.periods (c*g.b/x) = roundedCount θ c g.b x 2 := mul_comm _ _
  obtain ⟨⟨short,u⟩,f⟩ := a.clock_regular hc sf r₀ small hx h y₁ (by decide) (by decide)
    p d hδ ready ha room w gap hρ uρ q j₀
  obtain ⟨⟨long,v⟩,k⟩ := b.clock_regular hc sf r₀ small hx h y₂ (by decide) le_rfl
    p d hδ ready ha room w gap hρ uρ q j₀
  refine ⟨⟨short,long,?_,f,k⟩⟩
  rw [u,v,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]

theorem paired_grid (large : 100 ≤ m) (size : (m:ℝ)^2*Weak.R x^2 ≤ N) :
    Nonempty (Microscopic.RegularPair d p g hx hδ J) := by
  obtain ⟨j,a,b⟩ := scheduled_pair g θ large hc hx room size
  exact paired hc sf r₀ small d hx hδ p ready ha gap hρ uρ room h q j₀ a b

end KSVacuum.Haar.Forest.Rect.Slices
