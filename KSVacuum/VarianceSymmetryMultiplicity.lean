import KSVacuum.CoverKernelResidual

/-!
# Each physical child vertex and scalar coordinate has the same number of lifts
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero n'] [NeZero m'] [NeZero l']

abbrev Shifts := {z : Vert n' m' l' // h.parent.vertex z = 0}

def degree := (Fintype.card h.Shifts : ℝ)

theorem degree_pos : 0 < h.degree := by
  have : Nonempty h.Shifts := ⟨⟨0,by simp only [ParentTiling.vertex,Prod.fst_zero,Prod.snd_zero,map_zero]; rfl⟩⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- Given one chosen copy of each cell, the remaining copies are indexed by
translations in the kernel of the parent projection. -/
theorem sum_along {I J : Type} [Fintype I] [Fintype J] (p : J → I)
    (a : I → Vert n m l) (b : J → Vert n' m' l')
    (comm : ∀ j, h.parent.vertex (b j) = a (p j))
    (only : ∀ {i j}, b i = b j → p i = p j → i = j)
    (lift : ∀ i v, a i = h.parent.vertex v → ∃ j, b j = v ∧ p j = i)
    (f : I → ℝ) : ∑ j, f (p j) = h.degree * ∑ i, f i := by
  choose c t using fun i => h.parent.vertex_surjective (a i)
  let d (j : J) : h.Shifts := ⟨b j - c (p j),by rw [h.parent.vertex_sub,comm,t,sub_self]⟩
  have e : Function.Bijective (fun j => (d j,p j)) := by
    constructor
    · intro i j s
      obtain ⟨w,u⟩ := Prod.mk.inj s
      have q : b i - c (p i) = b j - c (p j) := congrArg Subtype.val w
      rw [u] at q
      exact only (sub_left_inj.mp q) u
    rintro ⟨z,i⟩
    obtain ⟨j,r,s⟩ := lift i (z.val + c i) (by rw [h.parent.vertex_add,z.property,t,zero_add])
    refine ⟨j,Prod.ext (Subtype.ext ?_) s⟩
    change b j - c (p j) = z.val
    rw [r,s,add_sub_cancel_right]
  calc
    _ = ∑ u : h.Shifts × I, f u.2 :=
      Fintype.sum_equiv (Equiv.ofBijective _ e) _ _ fun _ => rfl
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [sum_const,card_univ,nsmul_eq_mul,degree]

variable [NeZero n] [NeZero m] [NeZero l]
  [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']

theorem child_sum (f : Vert N M T → ℝ) :
    ∑ x, f (h.child.vertex x) = h.degree * ∑ x, f x :=
  h.sum_along h.child.vertex P.parentCell Q.parentCell h.cell h.child_unique h.child_exists f

theorem scalar_sum (f : P.Scalar → ℝ) :
    ∑ i, f (h.scalar i) = h.degree * ∑ i, f i :=
  h.sum_along h.scalar P.location Q.location h.location h.scalar_unique h.scalar_exists f

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
