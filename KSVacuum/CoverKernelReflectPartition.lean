import KSVacuum.CoverKernelReflectBoundaries

/-!
# Unique ownership of each elementary edge by a marked strip or a gap
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Sparse

variable {I : Type} {T w : ℕ} {x : I → ZMod T} {k l : ℕ} {y z : boundary x w}

theorem positive_source (b : k ≤ size x w y.val) (p : 0 < k) :
    y.val ∈ Set.range x := by
  by_contra h
  rw [size,ite_eq_right h] at b
  omega

theorem interior (b : k ≤ size x w y.val) (p : 0 < k) :
    y.val + ↑k ∉ boundary x w := by
  have e := positive_source b p
  rw [size,ite_eq_left e] at b
  obtain ⟨i,h⟩ := e
  intro a
  exact a i (k-1) (by omega) (by rw [Nat.sub_add_cancel p,h])

variable (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))
include p

theorem unique (a : k ≤ size x w y.val) (b : l ≤ size x w z.val)
    (e : y.val + ↑k = z.val + ↑l) : y = z ∧ k = l := by
  by_cases u : k = 0
  · rw [u,Nat.cast_zero,add_zero] at e
    have v : l = 0 := by
      by_contra c
      exact interior b (Nat.pos_of_ne_zero c) (e ▸ y.property)
    rw [v,Nat.cast_zero,add_zero] at e
    exact ⟨Subtype.ext e,u.trans v.symm⟩
  have h := Nat.pos_of_ne_zero u
  have d : 0 < l := by
    by_contra! c
    rw [Nat.eq_zero_of_le_zero c,Nat.cast_zero,add_zero] at e
    exact interior a h (e.symm ▸ z.property)
  have i := positive_source a h
  have j := positive_source b d
  rw [size,ite_eq_left i] at a
  rw [size,ite_eq_left j] at b
  obtain ⟨i,r⟩ := i
  obtain ⟨j,s⟩ := j
  rw [← r,← s] at e
  obtain ⟨t,m⟩ := separate p a b e
  exact ⟨Subtype.ext (r.symm.trans ((congrArg x t).trans s)),m⟩

theorem complete (v : ZMod T) :
    ∃ y : boundary x w, ∃ k : ℕ, k ≤ size x w y.val ∧ y.val + ↑k = v := by
  by_cases b : v ∈ boundary x w
  · exact ⟨⟨v,b⟩,0,Nat.zero_le _,by simp⟩
  change ¬∀ i j, j < w → v ≠ x i + ↑(j+1:ℕ) at b
  push Not at b
  obtain ⟨i,j,a,e⟩ := b
  refine ⟨⟨x i,start p i⟩,j+1,?_,e.symm⟩
  change j+1 ≤ size x w (x i)
  rw [size,ite_eq_left (Set.mem_range_self i)]
  exact a

end Sparse

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
