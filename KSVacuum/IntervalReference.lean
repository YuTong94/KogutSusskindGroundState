import KSVacuum.IntervalSeam

/-!
# Subtracting a reference field changes the translation by an internal gradient

Only the retraction property of the map assigning each site to its cube is used.
The time sums are placed at the last step of every coarse interval.
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis KSVacuum.QuotientVolume.Circle
namespace Interval
variable (hn : 0 < N)

def reference (hd : 0 < d) (π : Sites N → Sites N) (u : P N d) : P N d := fun s =>
  if s.2.1 = root hn then
    if s.1 = (⟨d-1,by omega⟩ : Fin d) then ∑ j : Fin d, u (j,root hn,s.2.2) else 0
  else relative hn u ⟨0,hd⟩ (π s.2.1) s.2.2

theorem remainder (hd : 0 < d) (A : Finset (Sites N)) (π : Sites N → Sites N)
    (hπ : ∀ v ∈ A, π v = v) (u : P N d) :
    coarse hn A (u - reference hn hd π u) = 0 := by
  rw [coarse_zero hn hd]
  constructor
  · intro a
    simp [reference,sum_sub_distrib]
  intro v hv
  by_cases q : v = root hn
  · simp [relative,q]
  funext a
  simp [relative,reference,q,hπ v hv]

theorem relative_sub (u z : P N d) (i : Fin d) (v : Sites N) :
    relative hn (u - z) i v = relative hn u i v - relative hn z i v := by
  unfold relative
  split
  · simp
  rfl

variable {I : Type} {p : I → ℕ} (hp : ∀ j, 0 < p j) (σ : I → I) (O : I → Color →ₗ[ℝ] Color)

theorem action_sub (u z : (j : I) → P N (p j)) :
    action hn hp σ O (u - z) = action hn hp σ O u - action hn hp σ O z := by
  funext j i s a
  cases s <;> simp only [action,Pi.sub_apply,relative_sub,Pi.add_apply]
  · ring
  split <;> simp only [map_sub,Pi.sub_apply] <;> ring

theorem subtract_lift (A : Finset (Sites N)) (hA : root hn ∈ A) (π : Sites N → Sites N)
    (hπ : ∀ v ∈ A, π v = v) (u : (j : I) → P N (p j)) :
    ∃ w : (j : I) → Pot N (p j), (∀ j, anchored (hp j) A (w j)) ∧
      grad hn hp σ O w = action hn hp σ O u -
        action hn hp σ O (fun j => reference hn (hp j) π (u j)) := by
  rw [← action_sub]
  exact (Set.ext_iff.mp (internal_gradients hn hp σ O A hA) _).mp
    ⟨_,fun j => remainder hn (hp j) A π hπ (u j),rfl⟩

end Interval
end KSVacuum.QuotientVolume
