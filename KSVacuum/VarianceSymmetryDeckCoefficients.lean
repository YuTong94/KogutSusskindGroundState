import KSVacuum.VarianceSymmetryReindexCoefficients
import KSVacuum.VarianceSymmetryDeckRoots
import KSVacuum.VarianceSymmetryStationary
import KSVacuum.VarianceSymmetryPhysical

/-!
# Deck translation of the complete positive-order parent coefficients
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n' m' l' → GroupQ)

open Perturbed.Variance
variable (z : Vert n' m' l') (hz : h.parent.vertex z = 0)

variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (b₀ : Curvature V δ)
    (size : FitsWindow n' m' l' (depthAt w α A γ J B))
    (small : δ ≤ curvatureLimit w α A γ J B)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small

theorem deck_saddle (s : ℝ) (hs : |s| ≤ 1) :
    Q.saddle w α A γ J B D G s (V ∘ (h.deckMorph z hz).top) =
      Q.saddle w α A γ J B D G s V ∘ h.deck z hz := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  let W := V ∘ (h.deckMorph z hz).top
  have q := size
  have v : Curvature W δ := (h.deckMorph z hz).curvature b₀
  have a := Q.classical_well V w s₀ p lγ t hs r₁ r₂ grid hc cells bB b₀ q small
  have b := Q.classical_well W w s₀ p lγ t hs r₁ r₂ grid hc cells bB v q small
  exact reorder_point (h.deck z hz) a b (h.deck_classical w V z hz q₁ q₂ grid hc g₀ s)

variable (g₁ : RepeatingLower N M T G)
include g₁

theorem deck_root (j : Q.BulkRoot) (i : ℕ) (hi : i ≤ 3) :
    Q.bulkRootCoefficient w α A γ J B D G (V ∘ (h.deckMorph z hz).top) j i =
      Q.bulkRootCoefficient w α A γ J B D G V (h.deckBulk z hz j) i := by
  have hs : |(1:ℝ)| ≤ 1 := by simp
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  let W := V ∘ (h.deckMorph z hz).top
  have q := size
  have v : Curvature W δ := (h.deckMorph z hz).curvature b₀
  have a := Q.classical_well V w s₀ p lγ t hs r₁ r₂ grid hc cells bB b₀ q small
  have b := Q.classical_well W w s₀ p lγ t hs r₁ r₂ grid hc cells bB v q small
  have f := (Q.polynomial_regularity V w s₀ p lγ cells b₀ small).1
  have g := (Q.polynomial_regularity W w s₀ p lγ cells v small).1
  have c := (Q.physical_split V w s₀ p lγ t r₁ r₂ grid hc cells bB b₀ q small).split
  have d := (Q.physical_split W w s₀ p lγ t r₁ r₂ grid hc cells bB v q small).split
  exact (reordered_root (h.deckResidual z hz) a b (free_pos bB w α A γ J) (cube_limit ..)
    f g (h.deck_classical w V z hz q₁ q₂ grid hc g₀ 1)
    (h.deckRaw z hz) (h.deck_rawTerm w V z hz g₁) c d j i hi).symm

theorem deck_parentCoefficient (v : Vert n' m' l') (i : ℕ) (hi : i ≤ 3) :
    Q.parentCoefficient w α A γ J B D G (V ∘ (h.deckMorph z hz).top) i v =
      Q.parentCoefficient w α A γ J B D G V i (v+z) := by
  unfold parentCoefficient cellField
  apply sum_bij (fun y _ => h.deckBulk z hz y)
  · intro x hx
    have u := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,(h.deck_bulkCell z hz x).trans (congrArg (· + z) u)⟩
  · exact fun _ _ _ _ e => (h.deckBulk z hz).injective e
  · intro x hx
    obtain ⟨y,rfl⟩ := (h.deckBulk z hz).surjective x
    have u := (mem_filter.mp hx).2
    rw [h.deck_bulkCell z hz] at u
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,add_right_cancel u⟩,rfl⟩
  exact fun j _ => h.deck_root w V z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t bB b₀ size small g₁ j i hi

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
