import KSVacuum.RegularUpperTileShape
import KSVacuum.RegularUpperChessComparison

/-!
# Pointwise formulation of the bound for every admissible reflected torus
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

open RunPlan (spacing)

def tileCount (r s u : ℕ) := (2*(2*r)) * (2*(2*s)) * (2*(2*u))

theorem mult_card (r s u : ℕ) [NeZero r] [NeZero s] [NeZero u] :
    tileCount r s u = Fintype.card (Board (2*r) (2*s) (2*u)) := by
  simp only [tileCount,Board,Fintype.card_prod,ZMod.card,mul_assoc]

theorem mult_blocks (r s u : ℕ) [NeZero r] [NeZero s] [NeZero u] :
    tileCount r s u = 8 * Fintype.card (Board r s u) := by
  simp only [tileCount,Board,Fintype.card_prod,ZMod.card]
  ring

variable {r s u : ℕ}

def fullEvent [NeZero N] [NeZero M] [NeZero T] [NeZero r] [NeZero s] [NeZero u]
    (ax : N = 2*(2*r)*(A+1)) (ay : M = 2*(2*s)*(B+1)) (az : T = 2*(2*u)*(C+1))
    (P : Program A B C 7 7 7) (θ : ℝ) :=
  repeatedEvent (Cut.uniform 0 ax) (Cut.uniform 0 ay) (Cut.uniform 0 az) (P.bad θ)

/-- Uniform in the words and all allowed periods. This form permits applying
the recursive estimate directly to each torus without choosing a maximizer. -/
def Reliable (m n i : ℕ) (ζ z ρ δ L U : ℝ) : Prop :=
  ∀ {A B C : ℕ} {P : Program A B C 7 7 7}, Shape m n i P →
    ∀ {N M T r s u : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero r] [NeZero s] [NeZero u]
      (ax : N = 2*(2*r)*(A+1)) (ay : M = 2*(2*s)*(B+1)) (az : T = 2*(2*u)*(C+1)),
    Band L U (spacing m n z i) z N → Band L U (spacing m n z i) z M →
      Band L U (spacing m n z i) z T →
    (sampleLaw N M T z ζ).real (fullEvent ax ay az P (threshold ρ (spacing m n z i))) ≤
      (Scales.tail (δ/2) (spacing m n z i)) ^ tileCount r s u

structure Region (m n : ℕ) (ζ z ρ L U E : ℝ) : Prop where
  large : 100 ≤ m
  lower : m ≤ n
  upper : n ≤ m^2
  aspect : 0 < ζ
  pos : 0 < z
  rho_pos : 0 < ρ
  small : 36*(z*ζ) ≤ 1
  nonneg : 0 ≤ L
  cap : 0 ≤ U
  error : 0 ≤ E
  pressure : (Band.periods L U z z).Oscillates z ζ E

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
