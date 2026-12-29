import KSVacuum.RegularUpperTileArray
import KSVacuum.RegularUpperTileHole

/-!
# Earlier marked arrays replace one grouped block on unequal grids
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

open RunPlan (spacing)
variable {ζ z ρ δ L U E : ℝ} {i j r s u : ℕ} (d₀ : Region m n ζ z ρ L U E)

namespace Region
include d₀

variable [NeZero N] [NeZero M] [NeZero T] [NeZero r] [NeZero s] [NeZero u]

theorem block (ax : N = 2*(2*r)*(A+1)) (ay : M = 2*(2*s)*(B+1))
    (az : T = 2*(2*u)*(C+1))
    (x : Band L U (spacing m n z i) z N) (y : Band L U (spacing m n z i) z M)
    (t : Band L U (spacing m n z i) z T)
    {P : Program A B C 7 7 7} (shape : Shape m n i P)
    {q : ℝ} (eq : (sampleLaw N M T z ζ).real
      (fullEvent ax ay az P (threshold ρ (spacing m n z i))) = q^tileCount r s u)
    (h : j < i) (earlier : Reliable m n j ζ z ρ δ L U)
    {Q : Program a b c 7 7 7} (g : Shape m n j Q)
    {F : Set (Edge N M T → GroupQ)} {px : ZMod N} {py : ZMod M} {pt : ZMod T}
    (test : F ⊆ read px py pt ⁻¹' Q.bad (threshold ρ (spacing m n z j))) :
    RepeatedArray.Block
      ((sampleLaw N M T z ζ).real
        (fullEvent ax ay az P (threshold ρ (spacing m n z i)) ∩ F))
      q (Scales.tail (δ/2) (spacing m n z j)) (U^3*ζ*E) (tileCount r s u) := by
  have margin := spacing_gap d₀.large d₀.lower d₀.pos h
  obtain ⟨a₀,b₀,c₀⟩ := shape.fits (d₀.large.trans d₀.lower) d₀.pos
  obtain ⟨a₁,b₁,c₁⟩ := g.fits (d₀.large.trans d₀.lower) d₀.pos
  have p := d₀.spacing_pos j
  obtain ⟨ex⟩ := Contain.exists_of_le 0 px (FitsAt.smaller d₀.pos p margin a₁ a₀) ax
  obtain ⟨ey⟩ := Contain.exists_of_le 0 py (FitsAt.smaller d₀.pos p margin b₁ b₀) ay
  obtain ⟨et⟩ := Contain.exists_of_le 0 pt (FitsAt.smaller d₀.pos p margin c₁ c₀) az
  have e := Contain.estimate ex ey et d₀.pos d₀.aspect d₀.small
    (P.bad_measurable (threshold ρ (spacing m n z i))) (Q.bad_measurable _) test
  dsimp only at e
  unfold fullEvent at eq
  rw [eq] at e
  refine ⟨Fintype.card (Board r s u),_,Fintype.card_pos,mult_blocks r s u,
    measureReal_nonneg,e,?_⟩
  simp only [Board,Fintype.card_prod,← mul_assoc]
  exact d₀.array x y t margin earlier g ex.pieces ey.pieces et.pieces

end Region

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
