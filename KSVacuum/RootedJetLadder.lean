import KSVacuum.RootedJetLinearity
import KSVacuum.TensorSources

/-!
# One full circulation transfer per span of the cover ladder
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

structure CoverLadder where
  step : ℕ → CoverTransfer

namespace CoverLadder
variable (t : CoverLadder)

def span (i : ℕ) : (l : ℕ) → i < l → CoverTransfer
  | 0,e => False.elim (by omega)
  | l+1,_ => if e : i = l then t.step l else (span i l (by omega)).combine (t.step l)

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable {N n i l : ℕ} (a : 0 < α) (h : 0 ≤ C) (hr : 0 < r)
  {F G : Coefficient r} {D : ℝ} (b : Controlled F α B)
open Local.Ladder

theorem span_one (i : ℕ) : t.span i (i+1) (Nat.lt_succ_self i) = t.step i := by
  rw [span,dite_eq_left rfl]

theorem span_succ (u : i < l) :
    t.span i (l+1) (Nat.lt_succ_of_lt u) = (t.span i l u).combine (t.step l) := by
  rw [span,dite_eq_right u.ne]

def send (j i l : ℕ) (F : Coefficient r) : Coefficient r :=
  if h : i < l then (t.span i l h).diagonal j F else F

theorem send_self (j i : ℕ) (F : Coefficient r) : t.send j i i F = F := by simp [send]

def Uniform (C α : ℝ) (N : ℕ) := ∀ i l, ∀ u : i < l, l ≤ N → (t.span i l u).Control C α

variable {t} (u : t.Uniform C α N)

theorem Uniform.one (u : t.Uniform C α N) (e : i < N) : (t.step i).Control C α := by
  rw [← t.span_one]
  exact u _ _ (by omega) e

include u in
theorem Uniform.pitch (e : i < l) (q : l ≤ N) : (2:ℝ)^(l-i) ≤ (t.span i l e).pitch := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases d : i = l
    · subst l
      simpa using (u _ _ e q).large
    have m : i < l := by omega
    rw [t.span_succ m,show l+1-i = l-i+1 by omega,pow_succ]
    exact mul_le_mul (ih m (by omega)) (u.one q).large (by norm_num)
      (by linarith [(u _ _ m (by omega)).large])

include a h u b

include hr in
theorem Uniform.extend (j : ℕ) (e : i ≤ l) (q : l < N) :
    (t.step l).diagonal j (t.send j i l F) = t.send j i (l+1) F := by
  rw [send,send,dite_eq_left (show i < l+1 by omega)]
  rcases e.eq_or_lt with rfl | y
  · rw [dite_eq_right (lt_irrefl _),span_one]
  rw [dite_eq_left y,span_succ _ y]
  exact (u _ _ y q.le).composition a h hr b (u.one q) j

theorem Uniform.source (l₀ : Local.Listed j r) (d : (j,r) ≠ (0,2))
    (e : i ≤ l) (q : l ≤ N) (pB : 0 ≤ B) :
    Controlled (t.send j i l F) α (envelope C α r * (3/4)^(l-i) * B) := by
  rcases e.eq_or_lt with rfl | m
  · rw [send_self,Nat.sub_self,pow_zero,mul_one]
    exact b.increase (le_mul_of_one_le_left pB (le_max_left _ _))
  rw [send,dite_eq_left m]
  apply ((u _ _ m q).rate a h b pB l₀ d (u.pitch m q)).increase
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) pB

end CoverLadder

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
