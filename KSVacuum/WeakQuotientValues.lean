import KSVacuum.WeakQuotientLost
import KSVacuum.WeakQuotientClock

/-!
# The internal variables recover the anchored gradient potential
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors
variable (a : Anchors hn hm)

def values (y : a.Lost S d → ℝ) (j : Fin S) (i : Fin d) (v : Sites N) (c : Fin 3) : ℝ :=
  if v = root hn then
    if h : 0 < i.val then
      y (j,⟨(⟨i.val-1,by omega⟩,root hn,c),by simp only [kept,↓reduceIte]; omega⟩)
    else 0
  else
    if h : kept hn a.sites (i,v,c) then 0 else y (j,⟨(i,v,c),h⟩)

theorem values_full (hd : 0 < d) (u : P N (S*d)) (j : Fin S) (i : Fin d)
    (v : Sites N) :
    a.values (a.factor S hd u).1 j i v = full hn (a.rest hd u j) i v := by
  funext c
  let z := a.rest hd u j
  have q : coarse hn a.sites z = 0 := a.rest_zero hd u j
  by_cases e : v = root hn
  · subst v
    unfold values
    rw [ite_eq_left rfl]
    split
    · rename_i p
      rw [factor_internal]
      unfold vertex
      rw [root_out,show i.val-1+1=i.val by omega]
      simp [full,relative]
    · rename_i p
      simp [full,relative,show i.val = 0 by omega]
  unfold values
  rw [ite_eq_right e,← other_out hn _ i v e c]
  split
  · rename_i p
    exact (congrFun q ⟨(i,v,c),p⟩).symm
  exact a.factor_internal hd u j _

theorem values_zero (y : a.Lost S d → ℝ) (j : Fin S) (hd : 0 < d) (v : Sites M) :
    a.values y j ⟨0,hd⟩ (a.embed v) = 0 := by
  funext c
  by_cases h : a.embed v = root hn
  · simp [values,h]
  simp [values,h,kept,a.mem]

def gradient (hd : 0 < d) (τ : Fin S → Fin S) (R : Twist S) (y : a.Lost S d → ℝ) :
    Data N (S*d) := fun s =>
  let w := finProdFinEquiv.symm s.1
  grad hn (fun _ => hd) τ R (a.values y) w.1 w.2 s.2.1 s.2.2

theorem gradient_factor (hd : 0 < d) (τ : Fin S → Fin S) (R : Twist S)
    (u : P N (S*d)) (j : Fin S) (i : Fin d) (s : Edge N ⊕ Sites N) (c : Fin 3) :
    a.gradient hd τ R (a.factor S hd u).1 (finProdFinEquiv (j,i),s,c) =
      action hn (fun _ => hd) τ R (a.rest hd u) j i s c := by
  have t : a.values (a.factor S hd u).1 = fun k => full hn (a.rest hd u k) := by
    funext k l v
    exact a.values_full hd u k l v
  simp only [gradient,Equiv.symm_apply_apply,t]
  rw [gradient_action hn (fun _ => hd) τ R a.sites _ (a.rest_zero hd u),Equiv.symm_apply_apply]

end Anchors

end KSVacuum.QuotientVolume.Interval
