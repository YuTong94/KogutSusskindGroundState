import KSVacuum.RegularUpperTileSupport
import KSVacuum.RegularUpperTileArray

/-!
# Transferring the bound for repeated rectangles to one specified face
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

open RunPlan (spacing)
variable {ζ z ρ δ L U E : ℝ} {i j r s u : ℕ} (d₀ : Region m n ζ z ρ L U E)

attribute [local irreducible] sampleLaw Program.bad RepeatedArray.Marked

namespace Region
include d₀

variable {w : ℝ}
  (margin : 65*spacing m n z i ≤ w) (earlier : Reliable m n i ζ z ρ δ L U)

include margin earlier

theorem one [NeZero N] [NeZero M] [NeZero T] (x : Band L U w z N)
    (y : Band L U w z M) (t : Band L U w z T)
    {P : Program A B C 7 7 7} (shape : Shape m n i P)
    (ax : ZMod N) (ay : ZMod M) (az : ZMod T) :
    RepeatedArray.Marked
      ((sampleLaw N M T z ζ).real
        (read ax ay az ⁻¹' P.bad (threshold ρ (spacing m n z i))))
      (Scales.tail (δ/2) (spacing m n z i)) (U^3*ζ*E) 1 := by
  obtain ⟨a₀,b₀,c₀⟩ := shape.fits (d₀.large.trans d₀.lower) d₀.pos
  have hx := (x.shorten (d₀.spacing_pos i) d₀.pos d₀.nonneg margin a₀.2).1
  have hy := (y.shorten (d₀.spacing_pos i) d₀.pos d₀.nonneg margin b₀.2).1
  have ht := (t.shorten (d₀.spacing_pos i) d₀.pos d₀.nonneg margin c₀.2).1
  have px : A+1 ≤ N := by omega
  have py : B+1 ≤ M := by omega
  have pt : C+1 ≤ T := by omega
  have g := d₀.array x y t margin earlier shape
    (Family.single px ax) (Family.single py ay) (Family.single pt az)
  rw [Family.single_event px py pt ax ay az,Fintype.card_unit,Nat.one_mul] at g
  exact g

variable {X Y d : ℕ} [NeZero X] [NeZero Y] {R β : ℝ} {t : GridRun X Y ζ R β d}

theorem face (g : Schedule t m n) (h : i ≤ d)
    (x : Band L U w z (t.level 0).N) (y : Band L U w z (t.level 0).M)
    (b : Band L U w z (t.level 0).T) (f : (t.level i).Face) :
    (sampleLaw (t.level 0).N (t.level 0).M (t.level 0).T z ζ).real
      (t.failed (spacing m n z) ρ i h f) ≤
      exp (14*(U^3*ζ*E)) * Scales.tail (δ/2) (spacing m n z i) := by
  obtain ⟨A,B,C,P,u,v,w,e,k⟩ := g.support d₀.m_pos d₀.n_pos h
    (θ := spacing m n z) (threshold_pos d₀.rho_pos (d₀.spacing_pos i)).le f
  have : IsProbabilityMeasure
      (sampleLaw (t.level 0).N (t.level 0).M (t.level 0).T z ζ) :=
    sample_probability d₀.pos d₀.aspect d₀.small
  exact (measureReal_mono k).trans
    ((d₀.one margin earlier x y b e u v w).single d₀.cost (exp_pos _).le)

end Region

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
