import KSVacuum.RegularUpperTileHit
import KSVacuum.CoverKernelReflectUniform

/-!
# One distinct coarse face for every failed tile of a complete tiling
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

theorem locate (D : Cut N n (fun _ => 7)) {r s : ZMod n}
    {x y : ℤ} (p : 2 ≤ x ∧ x ≤ 6) (q : 2 ≤ y ∧ y ≤ 6)
    (e : D.point r + ↑x = D.point s + ↑y) : r = s := by
  let i : Fin 8 := ⟨x.toNat,by omega⟩
  let j : Fin 8 := ⟨y.toNat,by omega⟩
  have u : (i.val:ℤ) = x := Int.toNat_of_nonneg (by omega)
  have w : (j.val:ℤ) = y := Int.toNat_of_nonneg (by omega)
  have d : (⟨r,i⟩ : Σ _ : ZMod n, Fin 8) = ⟨s,j⟩ := by
    apply D.cover.injective
    change D.point r + ↑i.val = D.point s + ↑j.val
    rw [← Int.cast_natCast,← Int.cast_natCast j.val,u,w]
    exact e
  exact congrArg Sigma.fst d

variable {X Y : ℕ} [NeZero X] [NeZero Y] {ζ D β ρ z : ℝ}
  (L : GridLevel X Y ζ D β) [NeZero n] [NeZero m] [NeZero l]

theorem count_eq (x : L.N = n*8) (y : L.M = m*8) (t : L.T = l*8) :
    (Fintype.card (Vert n m l):ℝ) = L.tiles := by
  simp only [GridLevel.tiles,GridLevel.sites,Vert,Fintype.card_prod,ZMod.card]
  rw [x,y,t]
  push_cast
  ring

theorem many_of_hits (E : Cut L.N n (fun _ => 7)) (F : Cut L.M m (fun _ => 7))
    (G : Cut L.T l (fun _ => 7)) (x : L.N = n*8) (y : L.M = m*8) (t : L.T = l*8)
    (U : L.Links) (h : ∀ s : Vert n m l,
      Hit (threshold ρ z) U (E.point s.1) (F.point s.2.1) (G.point s.2.2)) :
    L.many ρ z U := by
  unfold Hit at h
  choose v i j p b using h
  let f : Vert n m l → L.Face := fun s =>
    (pointAt (E.point s.1) (F.point s.2.1) (G.point s.2.2) (v s),i s,j s)
  have e : Function.Injective f := by
    intro r s a
    have d := congrArg Prod.fst a
    exact Prod.ext (locate E ((p r).bounds 0) ((p s).bounds 0) (congrArg Prod.fst d))
      (Prod.ext (locate F ((p r).bounds 1) ((p s).bounds 1) (congrArg (fun t => t.2.1) d))
        (locate G ((p r).bounds 2) ((p s).bounds 2) (congrArg (fun t => t.2.2) d)))
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ e,card_univ,count_eq L x y t]
  intro a ha
  obtain ⟨s,_,rfl⟩ := mem_image.mp ha
  exact (b s).le

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
