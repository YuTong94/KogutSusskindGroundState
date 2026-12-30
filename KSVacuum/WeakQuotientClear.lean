import KSVacuum.WeakQuotientTrace

/-!
# Off-star words do not change the angle of a reserved-only tangent
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock

open scoped Quaternion
open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}

def still : Subgroup Motion where
  carrier := {g | ∀ x, (g x).2 = x.2}
  one_mem' _ := rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha _).trans (hb x)
  inv_mem' := by
    intro g h x
    exact (h (g.symm x)).symm.trans (congrArg Prod.snd (g.apply_symm_apply x))

variable {U : Edge N M T → Motion} (h : ∀ e, U e ∈ still)
    (x : Vert N M T) (i : Fin 3)
include h in
theorem still_segment (s : ℕ) : segment U x i s ∈ still := by
  induction s generalizing x with
  | zero => exact still.one_mem
  | succ s ih => exact still.mul_mem (h (x,i)) (ih _)

include h in
theorem still_walk (s : ℤ) : walk U x i s ∈ still := by
  cases s with
  | ofNat d => exact still_segment h x i d
  | negSucc d => exact still.inv_mem (still_segment h _ i (d+1))

include h in
theorem still_connector (a b : ℤ) : connector U x a b ∈ still :=
  still.mul_mem (still_walk h x 0 a) (still_walk h _ 1 b)

include h in
theorem still_detour (a b d : ℤ) : detour U x i a b d ∈ still :=
  still.mul_mem (still.mul_mem (still_connector h x a b) (still_walk h _ i d))
    (still.inv_mem (still_connector h _ a b))

variable (P : Mesh k N M T n m l) (Ω : GroupQ) (A : Edge N M T → ℍ)

def ReservedOnly : Prop := ∀ e, ¬ P.reserved e → A e = 0

theorem still_clear (u : ReservedOnly P A) (e : Edge N M T) :
    P.clear (letter Ω A) e ∈ still := by
  rw [Mesh.clear]
  split
  · exact still.one_mem
  rename_i q
  intro p
  simp [letter,u e q]

theorem value {g f : Motion} {t u : ℤ} {a : ℍ}
    (q : f ∈ still) (r : Tracks (g*f) t u a) : a = (g⁻¹ (t,0)).2 := by
  have e := congrArg Prod.snd (r 0)
  rw [mul_inv_rev,Equiv.Perm.mul_apply,zero_add] at e
  exact e.symm.trans ((show ∀ x, (f⁻¹ x).2 = x.2 from still.inv_mem q) _)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock
