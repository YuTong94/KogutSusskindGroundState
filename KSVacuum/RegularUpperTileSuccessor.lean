import KSVacuum.RegularUpperTileRectangle
import KSVacuum.RegularUpperTileClose

/-!
# The reflected induction step for a nonconstant spatial word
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

theorem next_bound {X Y T r s u a f t : ℕ}
    [NeZero X] [NeZero Y] [NeZero T] [NeZero r] [NeZero s] [NeZero u]
    (P : Cuts n a (wide m j)) (Q : Cuts n f (wide m j)) (e : t+1 = (wide m j+1)*n)
    (ax : X = 2*(2*r)*(a+1)) (ay : Y = 2*(2*s)*(f+1)) (az : T = 2*(2*u)*(t+1))
    (x : Band (2*y) U (spacing m n z (j+1)) z X)
    (y₁ : Band (2*y) U (spacing m n z (j+1)) z Y)
    (t₁ : Band (2*y) U (spacing m n z (j+1)) z T)
    (cap : spacing m n z (j+1) ≤ b)
    (cut : UnequalCut (manyRate (standardWindows m hm) R ρ c B)
      (U^3) (14*(U^3*c*E)) (spacing m n z (j+1)))
    (ih : ∀ i < j+1, Reliable m n i c z ρ (manyRate (standardWindows m hm) R ρ c B) (2*y) U) :
    (sampleLaw X Y T z c).real
      (fullEvent ax ay az (Program.initial d₀.m_pos d₀.n_pos ⟨P,Q,Cuts.straight e⟩)
        (threshold ρ (spacing m n z (j+1)))) ≤
      Scales.tail (manyRate (standardWindows m hm) R ρ c B/2) (spacing m n z (j+1)) ^
        tileCount r s u := by
  have tz : T = 2*(2*u)*8*n*m^j := by rw [az,e,wide_eq d₀.m_pos];ring
  subst X Y
  subst tz
  let a₀ := tilePlan r s u P Q d₀.large d₀.lower d₀.upper
  have v := a₀.volume hc sf r₀ small seed.pos x y₁ t₁
  have w := a₀.reflected_short hc sf r₀ small d p seed cap d₀.rho_pos x y₁ t₁
  have g := a₀.terminal_counts hc sf r₀ small
  have tile := tiled hc sf r₀ small (r := r) (s := s) (u := u)
    P Q d₀.large d₀.lower d₀.upper e
  exact d₀.close (.next d₀.m_pos d₀.n_pos P Q e) (schedule hc sf r₀ small a₀)
    tile rfl rfl az g.1 g.2.1 g.2.2.1 x y₁ t₁ w (a₀.spacings hc sf r₀ small z)
    gap (manyRate_pos _ _ d₀.rho_pos hc r₀.positive) v cut ih

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
