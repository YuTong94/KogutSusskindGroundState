import KSVacuum.CoarseFrameBins

/-!
# From one-link variation to variation along a signed coordinate run
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart

variable {D : ℕ} {L : ℝ} {f : ℤ → ℝ}

def ControlledLine (D : ℕ) (L : ℝ) (f : ℤ → ℝ) :=
  ∀ j : ℤ, j.natAbs ≤ D → (j+1).natAbs ≤ D → |f j-f (j+1)| ≤ L

theorem ControlledLine.run (h : ControlledLine D L f) (j : ℤ) (n : ℕ)
    (u : j.natAbs ≤ D) (v : (j+n).natAbs ≤ D) :
    |f j - f (j+n)| ≤ n*L := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : (j+n).natAbs ≤ D := by omega
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_mul,one_mul]
    exact (abs_sub_le _ (f (j+n)) _).trans (add_le_add (ih a) (h _ a (by omega)))

theorem ControlledLine.forward (h : ControlledLine D L f) {j k : ℤ} (t : j ≤ k)
    (u : j.natAbs ≤ D) (v : k.natAbs ≤ D) :
    |f j - f k| ≤ (j-k).natAbs * L := by
  have z : j + ((j-k).natAbs:ℤ) = k := by omega
  simpa only [z] using h.run j (j-k).natAbs u (by omega)

theorem ControlledLine.between (h : ControlledLine D L f) {j k : ℤ}
    (u : j.natAbs ≤ D) (v : k.natAbs ≤ D) :
    |f j - f k| ≤ (j-k).natAbs * L := by
  rcases le_total j k with t|t
  · exact h.forward t u v
  rw [abs_sub_comm,show (j-k).natAbs = (k-j).natAbs by omega]
  exact h.forward t v u

def Variation (D : ℕ) (L : ℝ) (F : Offset → ℝ) :=
  ∀ (z : Offset) (i : Fin 3), InBox z D → InBox (advanceAt i z 1) D →
    |F z - F (advanceAt i z 1)| ≤ L

variable {F : Offset → ℝ} {z w : Offset}

theorem inBox_update (a : InBox z D) (i : Fin 3) {j : ℤ} (h : j.natAbs ≤ D) :
    InBox (Function.update z i j) D := by
  intro k
  rcases eq_or_ne k i with rfl|v
  · simpa only [Function.update_self]
  rw [Function.update_of_ne v]
  exact a _

theorem Variation.update (b : Variation D L F) (a : InBox z D) (i : Fin 3) {j : ℤ}
    (h : j.natAbs ≤ D) :
    |F z - F (Function.update z i j)| ≤ (z i-j).natAbs * L := by
  have t : ControlledLine D L (fun x => F (Function.update z i x)) := by
    intro x u v
    have e : advanceAt i (Function.update z i x) 1 = Function.update z i (x+1) := by
      simp [advanceAt]
    simpa only [e] using b _ i (inBox_update a i u) (e ▸ inBox_update a i v)
  simpa only [Function.update_eq_self] using t.between (a i) h

end KSVacuum.Haar.Forest.Rect.CoarseFrame
