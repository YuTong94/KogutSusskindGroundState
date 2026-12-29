import KSVacuum.EllipticUniformAxis

/-!
# Coupling all draws in two successive averaging steps
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {m p : ℕ} [NeZero m] [NeZero l] {g f : AxisMap k} {u v : AxisMap r}
  {a b : AxisMap p}

structure Cascade (g : AxisMap k) (u : AxisMap r) (a : AxisMap p) : Prop where
  nested : Nested g u a
  units : k = r*p
  draws : ∃ σ : Draw p × Draw r ≃ Draw k,
    ∀ (j : ℤ) (x : Draw p) (y : Draw r), g.pos j (σ (x,y)) = u.pos (a.pos j x) y

namespace Cascade
variable {n q : ℕ}

def coupled (p q n : ℕ) : Draw (1*p) × Draw (q*n) ≃ Draw (p*q*n) :=
  (Equiv.prodCongr (uniformDraw p).symm (Uneven.join q n).symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (Uneven.join p q) (Equiv.refl _)).trans (Uneven.join (p*q) n)))

theorem coupled_apply (x : Draw p) (y : Draw q) (z : Draw n) :
    coupled p q n (uniformDraw p x,Uneven.join q n (y,z)) =
      Uneven.join (p*q) n (Uneven.join p q (x,y),z) := by
  simp [coupled]

theorem word (hp : 100 ≤ p) (hq : 0 < q) (hpq : 0 < p*q) (s : Pattern n) :
    Cascade (s.axis hpq) (s.axis hq) (uniformAxis hp) where
  nested := nested_word hp hq s hpq
  units := by ring
  draws := by
    refine ⟨coupled p q n,?_⟩
    intro j x y
    obtain ⟨x,rfl⟩ := (uniformDraw p).surjective x
    obtain ⟨⟨y,z⟩,rfl⟩ := (Uneven.join q n).surjective y
    rw [coupled_apply,uniform_spot]
    simp only [Pattern.axis,Pattern.spot_join,join_shift,Nat.cast_mul]
    ring_nf

theorem first (g : AxisMap k) : Cascade g identityAxis g where
  nested := nested_identity g
  units := by simp
  draws := by
    let a : Draw k × Draw 1 ≃ Draw k := {
      toFun := Prod.fst
      invFun x := (x,(0,0))
      left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
    exact ⟨a,fun _ _ _ => rfl⟩

theorem final (g : AxisMap k) : Cascade g g identityAxis where
  nested := nested_upper_identity g
  units := by simp
  draws := by
    let a : Draw 1 × Draw k ≃ Draw k := {
      toFun := Prod.snd
      invFun x := ((0,0),x)
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
    exact ⟨a,fun _ _ _ => rfl⟩

end Cascade

end KSVacuum.Uneven.Slab.Elliptic
