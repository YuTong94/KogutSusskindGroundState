import KSVacuum.RegularUpperTileSelect
import KSVacuum.RegularUpperChessFamilies

/-!
# Bounding an oriented Cartesian subarray inside an earlier uniform tiling
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}

namespace Layout

variable (W : Layout t k i) (hk : 0 < k) {z P : ℝ} (pz : 0 < z)
  (pc : 0 < ζ) (h : 36*(z*ζ) ≤ 1)

include pz pc h

theorem single {ρ : ℝ} {u : ℕ → ℝ} (b : i ≤ d) (s : Straight t k 0 i)
    (e : 0 ≤ threshold ρ (u i)) (cap : W.Cap hk (threshold ρ (u i)) (law t z) P)
    (f : (t.level i).Face) : (law t z).real (t.failed u ρ i b f) ≤ P := by
  obtain ⟨o,v,w⟩ := W.cover hk b s e f
  have g := W.subset hk _ pz pc h cap o {v} (D := t.failed u ρ i b f)
  rw [card_singleton,pow_one] at g
  apply g
  intro U d j a
  rw [mem_singleton.mp a]
  exact w d

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem family (b : i ≤ d) (s : Straight t k 0 i) (θ : ℝ)
    (cap : W.Cap hk θ (law t z) P) (o : Offset)
    (A₁ : Family I (t.level 0).N (wide k i)) (A₂ : Family J (t.level 0).M (wide k i))
    (A₃ : Family K (t.level 0).T (wide k i))
    (x : I ↪ ZMod (2*(2*W.east.count))) (y : J ↪ ZMod (2*(2*W.north.count)))
    (w : K ↪ ZMod (2*(2*W.time.count)))
    (ax : ∀ l, A₁.start l = (W.east.upper o.1).point (x l))
    (ay : ∀ l, A₂.start l = (W.north.upper o.2.1).point (y l))
    (az : ∀ l, A₃.start l = (W.time.upper o.2.2).point (w l)) :
    (law t z).real (Family.event A₁ A₂ A₃ ((Program.uniform hk i).bad θ)) ≤
      P ^ Fintype.card (I × J × K) := by
  let f : I × J × K → W.Idx := fun j => (x j.1,y j.2.1,w j.2.2)
  have g : Function.Injective f := fun _ _ d =>
    Prod.ext (x.injective (congrArg Prod.fst d)) (Prod.ext
      (y.injective (congrArg (fun a => a.2.1) d)) (w.injective (congrArg (fun a => a.2.2) d)))
  rw [← card_univ,← card_image_of_injective _ g]
  apply W.subset hk _ pz pc h cap o
  intro U d v a
  obtain ⟨j,_,rfl⟩ := mem_image.mp a
  have d₀ : orient (A₁.facing j.1) (A₂.facing j.2.1) (A₃.facing j.2.2)
      (read (A₁.start j.1) (A₂.start j.2.1) (A₃.start j.2.2) U) ∈
        (Program.uniform hk i).bad θ := d j
  rw [ax,ay,az] at d₀
  exact (W.test o _ hk b s θ false false false U).mpr
    ((W.test o (f j) hk b s θ _ _ _ U).mp d₀)

end Layout

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
