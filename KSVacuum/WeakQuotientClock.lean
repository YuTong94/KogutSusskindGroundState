import KSVacuum.WeakQuotientTime

/-!
# Fine successor and parallel frames along a blocked time interval
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

variable (τ : Fin S → Fin S) (R : Twist S)

def advance (hd : 0 < d) (τ : Fin S → Fin S) (t : Fin (S*d)) : Fin (S*d) :=
  let w := finProdFinEquiv.symm t
  if p : w.2.val+1 < d then finProdFinEquiv (w.1,⟨w.2.val+1,p⟩)
  else finProdFinEquiv (τ w.1,⟨0,hd⟩)

def rotate (d : ℕ) : Twist (S*d) := fun t =>
  let w := finProdFinEquiv.symm t
  if w.2.val+1 < d then LinearMap.id else R w.1

variable (hd : 0 < d)

theorem advance_at (j : Fin S) (i : Fin d) :
    advance hd τ (finProdFinEquiv (j,i)) =
      if p : i.val+1 < d then finProdFinEquiv (j,⟨i.val+1,p⟩)
      else finProdFinEquiv (τ j,⟨0,hd⟩) := by
  simp only [advance,Equiv.symm_apply_apply]

theorem rotate_at (j : Fin S) (i : Fin d) :
    rotate R d (finProdFinEquiv (j,i)) =
      if i.val+1 < d then LinearMap.id else R j := by
  simp only [rotate,Equiv.symm_apply_apply]

theorem relative_group (u : P N (S*d)) (j : Fin S) (i : Fin d) (v : Sites N) :
    relative hn (group N S d u j) i v =
      potential hn u (finProdFinEquiv (j,i)) v := rfl

theorem action_group (u : P N (S*d)) (j : Fin S) (i : Fin d)
    (s : Edge N ⊕ Sites N) (c : Fin 3) :
    action hn (fun _ => hd) τ R (group N S d u) j i s c =
      Circle.shift hn (advance hd τ) (rotate R d) u (finProdFinEquiv (j,i),s,c) := by
  cases s with
  | inl e => rfl
  | inr v =>
    simp only [action,Circle.shift,advance_at,rotate_at]
    split <;> rfl

end KSVacuum.QuotientVolume.Interval
