import KSVacuum.RootedJetSources
import KSVacuum.TensorClosure
import KSVacuum.RectTensorList

/-!
# Uniform cover bounds by rank induction with no finite slot assumption
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable {N n i l : ℕ} (a : 0 < α) (h : 0 ≤ C) (hr : 0 < r)
  {F G : Coefficient r} {D : ℝ} (b : Controlled F α B)
open Local.Ladder

namespace CoverLadder

variable {t : CoverLadder} (u : t.Uniform C α N)
  {F₁ G₁ : ℕ → Entries} {R : ℕ → ℝ → ℝ}

def Through (α : ℝ) (N : ℕ) (F : ℕ → Entries) (m : ℕ) (B : ℝ) :=
  ∀ j r, Local.Listed j r → (j,r) ≠ (0,2) → Local.rank j r < m →
    ∀ i ≤ N, Controlled (F i j r) α B

structure Triangular (t : CoverLadder) (α : ℝ) (N : ℕ) (F G : ℕ → Entries)
    (R : ℕ → ℝ → ℝ) : Prop where
  step : ∀ j r, Local.Listed j r → (j,r) ≠ (0,2) →
    t.Recurrence N j (fun i => F i j r) (fun i => G i j r)
  earlier : ∀ j r, Local.Listed j r → (j,r) ≠ (0,2) →
    ∀ B, 0 ≤ B → Through α N F (Local.rank j r) B →
      ∀ i ≤ N, Controlled (G i j r) α (R (Local.rank j r) B)

include a h u

theorem Uniform.through (f : t.Triangular α N F₁ G₁ R) (m : ℕ) :
    Through α N F₁ m (Local.Ladder.cap C α 0 R m) := by
  induction m with
  | zero =>
    intro j r l d e
    omega
  | succ m ih =>
    intro j r l d e i hi
    by_cases q : Local.rank j r < m
    · apply (ih j r l d q i hi).increase
      rw [Local.Ladder.cap]
      exact le_max_left _ _
    have w : Local.rank j r = m := by omega
    subst m
    let B := Local.Ladder.cap C α 0 R (Local.rank j r)
    have b : 0 ≤ B := (Local.Ladder.cap_lower _ _ _ _ _).1
    have g := f.earlier j r l d B b ih
    have p := u.bound a h l d (le_max_left 0 (R (Local.rank j r) B))
      (G₀ := fun i => G₁ i j r) (fun n q => (g n q).increase (le_max_right _ _))
      (f.step j r l d) hi
    apply p.increase
    rw [Local.Ladder.cap]
    apply le_max_of_le_right
    have z : envelope C α r ≤ ∑ b ∈ range 11, envelope C α b :=
      single_le_sum (f := envelope C α) (fun _ _ => (envelope_pos _ _ _).le)
        (mem_range.mpr (by have := l.orders; omega))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (by norm_num)) (le_max_left _ _)

theorem Uniform.closure (f : t.Triangular α N F₁ G₁ R) (hi : i ≤ N) :
    Admissible (F₁ i) α (Local.Ladder.cap C α 0 R 55) := by
  intro j r l d
  have e := l.orders
  exact u.through a h f _ j r l d (by unfold Local.rank; omega) i hi

end CoverLadder

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
