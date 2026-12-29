import KSVacuum.CoverKernelRectPressure
import KSVacuum.RegularUpperTileReflects
import KSVacuum.RegularUpperTailPressure

/-!
# Pressure and the unequal tail condition at fixed physical volume
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
open RunPlan MicroSlice MicroSlice.Tile

variable {m j q : ℕ}
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}
variable {U U₀ : ℝ} {hm : 0 < m}

/-- The pressure input to the unequal-strip recursion uses microscopic
lengths on all three axes and an independent terminal scale. -/
def Bracket (δ y U z c a : ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ (Band.periods (4*y) U z z).Oscillates z c E ∧
    UnequalCut δ (U^3) (14 * (U^3 * c * E)) a

theorem cut_volume {δ V V' E a : ℝ} (k : 0 < δ) (q : 0 < a)
    (e : UnequalCut δ V E a) (v : V' ≤ V) : UnequalCut δ V' E a :=
  ⟨e.1, (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v (faceLossPrice_pos
      (half_pos (half_pos (half_pos k)))).le) q.le).trans e.2.1, e.2.2⟩

variable (p : 0 < α) (hρ : 0 < ρ) (g : 200 ≤ R) (large : 100 ≤ m)
include hc sf r₀ small p hρ g large

/-- The cap used for the equal-grid pressure comparison is fixed first.
The unequal run may then end at any sufficiently small scale. -/
theorem bracket_compact (v : 0 ≤ U) (l : 32*b ≤ 4*y)
    (d : Budget (standardWindows m hm) R B β τ D α A ρ c H L b y)
    (h : TailReady (manyRate (standardWindows m hm) R ρ c B) ((2*U)^3) b) :
    Weak.small (fun a => ∀ z, Seed B β τ D ρ c z H L y → m*z ≤ b →
      Bracket (manyRate (standardWindows m hm) R ρ c B) y U z c a) := by
  let K := pressureBudget (standardWindows m hm) α A B β ρ H
  let E := 2 * compactPrice K c m b
  have k := manyRate_pos (standardWindows m hm) R hρ hc r₀.positive
  apply (unequal_compact k (U^3) (14 * (U^3 * c * E))).mono
  intro a _ _ e z seed w
  have hp : 0 < K := pressureBudget_pos
  have q : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have u := (mul_pos q seed.pos).trans_le w
  exact ⟨E, by unfold E compactPrice; positivity,
    pressure_compact hc sf r₀ small (RunPlan.reflects m hc sf r₀ small)
      d seed h p hρ g le_rfl large v l w, e⟩

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
