import KSVacuum.RegularUpperTileBound
import KSVacuum.CoverKernelRectVolume

/-!
# Applying the physical strip estimates to shortened reflected tori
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

theorem m_pos : 0 < m := lt_of_lt_of_le (by decide) d₀.large
theorem n_pos : 0 < n := d₀.m_pos.trans_le d₀.lower
theorem spacing_pos (i) : 0 < spacing m n z i := spacing_positive d₀.m_pos d₀.n_pos d₀.pos i

theorem cost : 0 ≤ U^3*ζ*E :=
  mul_nonneg (mul_nonneg (pow_nonneg d₀.cap _) d₀.aspect.le) d₀.error

theorem volume {w : ℝ} (x : Band L U w z N) (y : Band L U w z M) (t : Band L U w z T) :
    physicalVolume N M T z ζ ≤ U^3*ζ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (RectPlan.side_volume d₀.pos x y t) d₀.aspect.le)
  unfold physicalVolume
  exact le_of_eq (by ring)

variable [NeZero N] [NeZero M] [NeZero T] {w : ℝ}
  (x : Band L U w z N) (y : Band L U w z M) (t : Band L U w z T)
  (margin : 65*spacing m n z i ≤ w) (earlier : Reliable m n i ζ z ρ δ L U)
  {P : Program A B C 7 7 7} (shape : Shape m n i P)

include x y t margin earlier shape

theorem array {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    (ax : Family I N A) (ay : Family J M B) (az : Family H T C) :
    RepeatedArray.Marked
      ((sampleLaw N M T z ζ).real
        (Family.event ax ay az (P.bad (threshold ρ (spacing m n z i)))))
      (Scales.tail (δ/2) (spacing m n z i)) (U^3*ζ*E)
      (Fintype.card I * Fintype.card J * Fintype.card H) := by
  have p := d₀.spacing_pos i
  obtain ⟨a₀,b₀,c₀⟩ := shape.fits (d₀.large.trans d₀.lower) d₀.pos
  obtain ⟨hx,dx⟩ := x.shorten p d₀.pos d₀.nonneg margin a₀.2
  obtain ⟨hy,dy⟩ := y.shorten p d₀.pos d₀.nonneg margin b₀.2
  obtain ⟨ht,dt⟩ := t.shorten p d₀.pos d₀.nonneg margin c₀.2
  let X := N/(4*(A+1))
  let Y := M/(4*(B+1))
  let Z := T/(4*(C+1))
  have : NeZero X := ⟨(Nat.div_pos hx (by omega)).ne'⟩
  have : NeZero Y := ⟨(Nat.div_pos hy (by omega)).ne'⟩
  have : NeZero Z := ⟨(Nat.div_pos ht (by omega)).ne'⟩
  have : NeZero (Quarter.span N A) := ⟨(lt_of_lt_of_le (by omega) (Quarter.lower hx)).ne'⟩
  have : NeZero (Quarter.span M B) := ⟨(lt_of_lt_of_le (by omega) (Quarter.lower hy)).ne'⟩
  have : NeZero (Quarter.span T C) := ⟨(lt_of_lt_of_le (by omega) (Quarter.lower ht)).ne'⟩
  have hw : 0 ≤ w := (mul_nonneg (by norm_num) p.le).trans margin
  let hx' : Shorter N (Quarter.span N A) A (2*X) := Quarter.cut hx 0
  let hy' : Shorter M (Quarter.span M B) B (2*Y) := Quarter.cut hy 0
  let ht' : Shorter T (Quarter.span T C) C (2*Z) := Quarter.cut ht 0
  refine Family.marked ax ay az hx' hy' ht' d₀.pos d₀.aspect d₀.small d₀.pressure
    (Band.fits hw d₀.pos d₀.pos x y t) (Band.fits p.le d₀.pos d₀.pos dx dy dt)
    (d₀.volume x y t) (P.bad_measurable _) ?_
  exact earlier shape (r := X) (s := Y) (u := Z) rfl rfl rfl dx dy dt

end Region

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
