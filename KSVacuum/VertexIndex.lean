import KSVacuum.Configurations

/-!
# Indexing the four incident half-edges of a vertex
-/

noncomputable section
open Finset
namespace KSVacuum.Physical
open Haar Axis

abbrev Vertex (N : ℕ) := Sites N × Fin 3

variable {N : ℕ} (hn : 0 < N)

theorem advance_inj : Function.Injective (fun i : Fin N => residue hn (i.val+1)) := by
  intro a b e
  have k := congrArg (fun i : Fin N => (i.val:ℤ)) e
  simp only [residue_cast] at k
  have h := Int.ModEq.add_right_cancel (n := (N : ℤ)) (Int.ModEq.refl 1) k
  change (a.val:ℤ) % N = (b.val:ℤ) % N at h
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by omega)

def advance (a : Axis) : Equiv.Perm (Sites N) :=
  Equiv.ofBijective (fun s => target hn (s,a)) (Finite.injective_iff_bijective.mp (by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    cases a with
    | x =>
      simp [target,liftSite,move,residue_nat] at h
      exact Prod.ext (advance_inj hn h.1) h.2
    | y =>
      simp [target,liftSite,move,residue_nat] at h
      exact Prod.ext h.1 (advance_inj hn h.2)))

def incoming (a : Axis) : Equiv.Perm (Vertex N) :=
  Equiv.prodCongr (advance hn a).symm (Equiv.refl _)

theorem target_iff (a : Axis) (s z : Sites N) :
    target hn (s,a) = z ↔ (advance hn a).symm z = s := by
  change advance hn a s = z ↔ _
  rw [(advance hn a).symm_apply_eq,eq_comm]

theorem incoming_sum (f : Generator N → ℝ) (a : Axis) :
    ∑ v, f (a,incoming hn a v) = ∑ v, f (a,v) :=
  Equiv.sum_comp (incoming hn a) (fun v => f (a,v))

theorem axis_sum (f : Generator N → ℝ) :
    (∑ v, f (x,v)) + ∑ v, f (y,v) = ∑ i, f i := by
  rw [Fintype.sum_prod_type f]
  change _ = ∑ a ∈ ({x,y} : Finset Axis), ∑ v, f (a,v)
  rw [sum_insert (by simp),sum_singleton]

end KSVacuum.Physical
