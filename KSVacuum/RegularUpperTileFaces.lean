import KSVacuum.RegularUpperTileReliable

/-!
# Individual microscopic failure probabilities on any admissible first mesh
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open RunPlan (spacing)
open MicroSlice MicroSlice.Tile MicroSlice.Tile.Local
namespace RectPlan
variable {m n i j : ℕ} {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

variable {τ D α A ρ H L b y z U E : ℝ} {R : ℕ} {hm : 0 < m}
  (d₀ : Region m n c z ρ (2*y) U E)
  (d : Budget (standardWindows m hm) R B β τ D α A ρ c H L b y)
  (seed : Seed B β τ D ρ c z H L y)
  (p : 0 < α) (gap : 200 ≤ R)

include hc sf r₀ small d₀ d seed p gap


theorem individual {X Y : ℕ} [NeZero X] [NeZero Y] {t : GridRun X Y c B β j}
    (g : Schedule t m n) (spaces : t.Spacings (spacing m n z))
    (cap : spacing m n z j ≤ b)
    (cut : UnequalCut (manyRate (standardWindows m hm) R ρ c B)
      (U^3) (14*(U^3*c*E)) (spacing m n z j))
    (x : Band (2*y) U (65*spacing m n z j) z (t.level 0).N)
    (y₁ : Band (2*y) U (65*spacing m n z j) z (t.level 0).M)
    (t₁ : Band (2*y) U (65*spacing m n z j) z (t.level 0).T) :
    t.FaceBound (spacing m n z) ρ (manyRate (standardWindows m hm) R ρ c B / 2 / 2)
      (sampleLaw (t.level 0).N (t.level 0).M (t.level 0).T z c) := by
  have k₀ := manyRate_pos (standardWindows m hm) R d₀.rho_pos hc r₀.positive
  intro i h f
  have e := t.growing spaces seed.pos h le_rfl
  have k := cut.smaller k₀ (pow_nonneg d₀.cap _) (d₀.spacing_pos i) e
  have a : Reliable m n i c z ρ (manyRate (standardWindows m hm) R ρ c B) (2*y) U := by
    intro _ _ _ _ shape _ _ _ _ _ _ _ _ _ _ _ _ ex ey et x' y' t'
    exact reliable hc sf r₀ small d₀ d seed p gap (e.trans cap) k shape ex ey et x' y' t'
  refine (d₀.face (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 65)) a g h x y₁ t₁ f).trans ?_
  exact absorb_pressure (k.2.2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [k₀]) (rpow_nonneg (d₀.spacing_pos i).le _)))

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
