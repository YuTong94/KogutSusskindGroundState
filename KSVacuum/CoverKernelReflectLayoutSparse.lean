import KSVacuum.CoverKernelReflectOrbit
import KSVacuum.CoverKernelReflectPartition

/-!
# A cyclic strip decomposition from pairwise disjoint positions
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Sparse

variable {I : Type} {T w J : ℕ} {x : I → ZMod T}
  (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))
  (e : ZMod J ≃ boundary x w) (a : ∀ i, e (i+1) = move p (e i)) (r : I → Bool)

def marks (i : ZMod J) := pattern x r (e i).val

theorem bound_offset (i : ZMod J) (n : ℕ) :
    n < width w (marks e r i)+1 ↔ n ≤ size x w (e i).val := by
  rw [marks,pattern_width,Nat.lt_succ_iff]

include p in
theorem assemble :
    Function.Bijective (fun u : Σ i, Fin (width w (marks e r i)+1) =>
      (e u.1).val + ↑u.2.val) := by
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩ b
    obtain ⟨s,t⟩ := unique p ((bound_offset e r i _).mp k.isLt)
      ((bound_offset e r j _).mp l.isLt) b
    have u := e.injective s
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext t)
  intro v
  obtain ⟨y,k,b,d⟩ := complete p v
  obtain ⟨j,rfl⟩ := e.surjective y
  exact ⟨⟨j,⟨k,(bound_offset e r j k).mpr b⟩⟩,d⟩

def cuts : Cut T J (fun i => width w (marks e r i)) where
  point i := (e i).val
  advance i := by
    rw [marks,pattern_width,a]
    rfl
  cover := assemble p e r

def assign (i : I) : ZMod J := e.symm ⟨x i,start p i⟩

theorem assigned (i : I) : (e (assign p e i)).val = x i := by
  rw [assign,Equiv.apply_symm_apply]

theorem assigned_injective : Function.Injective (assign p e) := by
  intro i j h
  apply origins p
  exact (assigned p e i).symm.trans ((congrArg (fun k => (e k).val) h).trans (assigned p e j))

theorem assigned_mark (i : I) : marks e r (assign p e i) = some (r i) := by
  rw [marks,assigned,pattern,dite_eq_left (Set.mem_range_self i)]
  have b : x (Set.mem_range_self (f := x) i).choose = x i :=
    (Set.mem_range_self (f := x) i).choose_spec
  rw [origins p b]

end Sparse

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
