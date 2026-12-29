import KSVacuum.RegularUpperTileZoom
import KSVacuum.RegularUpperTileWalk

/-!
# Locality of the full quaternion block map including the fallback
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

namespace Zoom
variable (P : Zoom k A B C a b c) (U : Field) (v : Place) (i : Fin 3)

def word (x y : ℤ) := Rect.detour U (P.anchor v) i x y (P.width v i)

def raw := avg (fun z : Sample k => reprQ (P.word U v i (shift z.1) (shift z.2)))

def block (e : Edge 0 0 0) :=
  normalize (P.raw U e.1 e.2) (P.word U e.1 e.2 0 0)

theorem continuous (x y : ℤ) : Continuous (fun V => P.word V v i x y) := detour_cont ..

theorem raw_cont : Continuous (fun V => P.raw V v i) := by
  let f (z : Sample k) (V : Field) := reprQ (P.word V v i (shift z.1) (shift z.2))
  have h (z) : Continuous (f z) :=
    (show Continuous reprQ from continuous_subtypeVal).comp (P.continuous ..)
  exact (continuous_finsetSum Finset.univ (fun z _ => h z)).const_smul
    (Fintype.card (Sample k) : ℝ)⁻¹

theorem measurable : Measurable P.block := by
  let : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  refine Measurable.of_eval fun e => ?_
  exact normalize_of (P.raw_cont e.1 e.2).measurable (P.continuous e.1 e.2 0 0).measurable

variable {U V : Field}
theorem word_congr (p : 0 < k) (e : Same A B C U V)
    (u : Inside a b c v) (w : Inside a b c (v+step i))
    {x y : ℤ} (f : x.natAbs < k) (g : y.natAbs < k) :
    P.word U v i x y = P.word V v i x y := by
  obtain ⟨u₀,u₁,u₂⟩ := P.space u p f g
  obtain ⟨v₀,v₁,v₂⟩ := P.space w p f g
  rw [← P.tip] at v₀ v₁ v₂
  exact e.detour u₀ u₁ u₂ v₀ v₁ v₂

theorem localize (p : 0 < k) (e : Same A B C U V) :
    Same a b c (P.block U) (P.block V) := by
  intro v i u w
  have z : (0:ℤ).natAbs < k := p
  refine congrArg₂ normalize ?_ (P.word_congr v i p e u w z z)
  apply congrArg avg
  funext s
  exact congrArg reprQ (P.word_congr v i p e u w (offset_support s).1 (offset_support s).2)

end Zoom

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
