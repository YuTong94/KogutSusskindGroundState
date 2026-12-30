import KSVacuum.WeakQuotientLost
import KSVacuum.WeakQuotientClock

/-!
# The coarse reference for redundant spatial gradients and time constants
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors
variable (a : Anchors hn hm)

structure Crossings (a : Anchors hn hm) where
  cut : Edge N → Bool
  next : ∀ e, a.project (target hn e) =
    if cut e then target hm (a.project e.1,e.2) else a.project e.1

/-- Place parent angles on crossings of half-open cells. -/
def Crossings.place {a : Anchors hn hm} (w : a.Crossings) (d : ℕ) (z : Data M S) : Data N (S*d) := fun s =>
  let p := finProdFinEquiv.symm s.1
  match s.2.1 with
  | .inl e => if w.cut e then z (p.1,.inl (a.project e.1,e.2),s.2.2) else 0
  | .inr v => if p.2.val+1 < d then 0 else z (p.1,.inr (a.project v),s.2.2)

def raised (hd : 0 < d) (u : P M S) (j : Fin S) :=
  a.extension hd (fun p => u (j,p))

theorem raised_relative (hd : 0 < d) (u : P M S) (j : Fin S) (i : Fin d)
    (v : Sites N) :
    relative hn (a.raised hd u j) i v = potential hm u j (a.project v) := by
  by_cases h : v = root hn
  · simp [relative,potential,h,a.project_root]
  funext c
  by_cases q : a.project v = root hm <;> simp [relative,potential,raised,extension,h,q]

theorem raised_root (hd : 0 < d) (u : P M S) (j : Fin S) (i : Fin d) (c : Fin 3) :
    a.raised hd u j (i,root hn,c) =
      if i.val+1 < d then 0 else u (j,root hm,c) := by
  simp only [raised,extension,↓reduceIte]
  split
  · rename_i e
    subst i
    rw [ite_eq_right (by simp; omega)]
  · rename_i e
    rw [ite_eq_left (by
      by_contra q
      exact e (Fin.ext (by simp; omega)))]

variable {a}
theorem Crossings.placed (w : a.Crossings) (hd : 0 < d) (τ : Fin S → Fin S) (R : Twist S)
    (u : P M S) (j : Fin S) (i : Fin d) (s : Edge N ⊕ Sites N) (c : Fin 3) :
    w.place d (Circle.shift hm τ R u) (finProdFinEquiv (j,i),s,c) =
      action hn (fun _ => hd) τ R (a.raised hd u) j i s c := by
  cases s with
  | inl e =>
    simp only [place,Equiv.symm_apply_apply,Circle.shift,action,raised_relative,
      Pi.sub_apply,w.next]
    split
    · rfl
    simp
  | inr v =>
    simp only [place,Equiv.symm_apply_apply,Circle.shift,action,raised_relative,
      Pi.add_apply,Pi.sub_apply,raised_root]
    split <;> simp

end Anchors

end KSVacuum.QuotientVolume.Interval
