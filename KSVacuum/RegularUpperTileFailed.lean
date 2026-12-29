import KSVacuum.RegularUpperTileLayout
import KSVacuum.RegularUpperTailFace

/-!
# Every face has a tile and complete failure gives the required count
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

variable (W : Layout t k i) (hk : 0 < k) (θ : ℝ) (o : Offset)

def full :=
  repeatedEvent (W.east.upper o.1) (W.north.upper o.2.1) (W.time.upper o.2.2)
    ((Program.uniform hk i).bad θ)

theorem full_iff (b : i ≤ d) (s : Straight t k 0 i) (U : (t.level 0).Links) :
    U ∈ W.full hk θ o ↔ ∀ v, W.bad o v θ (t.historyField i b U) := by
  rw [full,repeated_iff]
  exact forall_congr' fun v => W.test o v hk b s θ _ _ _ U

variable {ρ : ℝ} {z : ℕ → ℝ}

theorem many (b : i ≤ d) (s : Straight t k 0 i) {U : (t.level 0).Links}
    (g : U ∈ W.full hk (threshold ρ (z i)) o) :
    (t.level i).many ρ (z i) (t.historyField i b U) :=
  many_of_hits _ (W.east.lower o.1) (W.north.lower o.2.1) (W.time.lower o.2.2)
    W.east.coarse W.north.coarse W.time.coarse _ ((W.full_iff hk _ o b s U).mp g)

theorem cover (b : i ≤ d) (s : Straight t k 0 i) (h : 0 ≤ threshold ρ (z i))
    (f : (t.level i).Face) :
    ∃ o : Offset, ∃ v : W.Idx,
      t.failed z ρ i b f ⊆ W.extract o v ⁻¹' (Program.uniform hk i).bad (threshold ρ (z i)) := by
  obtain ⟨x,r,a,p,p',e⟩ := W.east.contains f.1.1
  obtain ⟨y,u,c,q,q',g⟩ := W.north.contains f.1.2.1
  obtain ⟨z',w,d',v,v',l⟩ := W.time.contains f.1.2.2
  let o := (x,y,z')
  let index : W.Idx := (r,u,w)
  refine ⟨o,index,?_⟩
  intro U hu
  apply (W.test o index hk b s _ false false false U).mpr
  have t₀ : threshold ρ (z i) < angle (t.historyField i b U)
      (f.1.1,f.1.2.1,f.1.2.2) f.2.1 f.2.2 := hu
  rw [e,g,l] at t₀
  exact hit_of_face h p p' q q' v v' t₀

end Layout

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
