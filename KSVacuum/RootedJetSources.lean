import KSVacuum.RootedJetLadder

/-!
# Inhomogeneous iteration with a single span bound for each cover source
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
  {F₀ G₀ : ℕ → Coefficient r} (l₀ : Local.Listed j r) (d : (j,r) ≠ (0,2))
  (pB : 0 ≤ B) (g : ∀ i ≤ N, Controlled (G₀ i) α B)

structure Recurrence (t : CoverLadder) (N j : ℕ) (F G : ℕ → Coefficient r) : Prop where
  initial : F 0 = G 0
  step : ∀ i < N, F (i+1) = (t.step i).diagonal j (F i) + G (i+1)

include a h u l₀ d pB g

theorem Uniform.source_term (q : n ≤ N) (i : ℕ) (hi : i ∈ range (n+1)) :
    Controlled (t.send j i n (G₀ i)) α (envelope C α r * (3/4)^(n-i) * B) := by
  have e := mem_range.mp hi
  exact u.source a h (g i (by omega)) l₀ d (by omega) q pB

theorem Uniform.iterate (e : t.Recurrence N j F₀ G₀) (q : n ≤ N) :
    F₀ n = ∑ i ∈ range (n+1), t.send j i n (G₀ i) := by
  induction n with
  | zero => simp [e.initial,send_self]
  | succ n ih =>
    have r₀ : 0 < r := by have := l₀.1; omega
    rw [e.step n q,ih (by omega),(u.one q).diagonal_sum a h r₀ j _
      (u.source_term a h l₀ d pB g (by omega : n ≤ N)),sum_range_succ _ (n+1),send_self]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have t := mem_range.mp hi
    exact u.extend a h r₀ (g i (by omega)) j (by omega) q

theorem Uniform.bound (e : t.Recurrence N j F₀ G₀) (q : n ≤ N) :
    Controlled (F₀ n) α (envelope C α r * 4 * B) := by
  rw [u.iterate a h l₀ d pB g e q]
  apply (Controlled.sum _ (u.source_term a h l₀ d pB g q)).increase
  rw [← sum_mul,← mul_sum]
  have v := sum_range_reflect (fun i => (3/4:ℝ)^i) (n+1)
  simp only [Nat.add_sub_cancel] at v
  rw [v]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Local.series _)
    (envelope_pos _ _ _).le) pB

end CoverLadder

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
