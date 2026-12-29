import KSVacuum.CoverKernelFiniteLog

/-!
# Matching lifted scalar or root labels before any contraction
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}


/-- The projection is distance nonincreasing and has a unique local lift.
Both scalar labels and the sum of interaction, Haar and chart roots use this interface. -/
structure Pairing (G : Grid I) (H : Grid J) (p : J → I) (q : Y → X)
    (ρ : X → I) (σ : Y → J) (L : ℝ) : Prop where
  project : ∀ i y, G.d (p i) (ρ (q y)) ≤ H.d i (σ y)
  lift : ∀ i x, ∃ y, q y = x ∧ H.d i (σ y) ≤ G.d (p i) (ρ x)
  apart : ∀ y z, q z = q y → z ≠ y → L ≤ H.d (σ y) (σ z)

variable (h : Pairing G H p q ρ σ L)
include h

theorem Pairing.anchor (y : Y) : G.d (p (σ y)) (ρ (q y)) = 0 :=
  le_antisymm ((h.project _ y).trans_eq (H.zero _)) (G.nonneg ..)

theorem Pairing.unique (s : 2*S ≤ L) {a b : Y}
    (u : H.d j (σ a) < S) (v : H.d j (σ b) < S) (e : q a = q b) : a = b := by
  by_contra d
  have z := (h.apart b a e d).trans (H.tri (σ b) j (σ a))
  rw [H.flip _ j] at z
  linarith only [s,u,v,z]

theorem Pairing.near (s : 2*S ≤ L) (a : Y) (v : H.d j (σ a) < S) :
    G.d (p j) (ρ (q a)) = H.d j (σ a) := by
  obtain ⟨b,e,u⟩ := h.lift j (q a)
  have t := h.project j a
  have f := h.unique s (u.trans_lt (t.trans_lt v)) v e
  exact le_antisymm t (f ▸ u)

theorem Pairing.anchor_distance (a b : Y) :
    G.d (ρ (q a)) (ρ (q b)) = G.d (p (σ a)) (ρ (q b)) := by
  have t := G.lip (ρ (q b)) (p (σ a)) (ρ (q a))
  rw [h.anchor,abs_nonpos_iff,sub_eq_zero,G.flip,G.flip (ρ (q b))] at t
  exact t.symm

variable [Fintype X] [Fintype Y]

theorem Pairing.near_sum (s : 2*S ≤ L) (j : J) (f : X → ℝ) :
    (∑ y with H.d j (σ y) < S, f (q y)) =
      ∑ x with G.d (p j) (ρ x) < S, f x := by
  refine sum_bij (fun y _ => q y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(h.project j y).trans_lt (mem_filter.mp hy).2⟩
  · intro a ha b hb
    exact h.unique s (mem_filter.mp ha).2 (mem_filter.mp hb).2
  intro x hx
  obtain ⟨y,e,v⟩ := h.lift j x
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,v.trans_lt (mem_filter.mp hx).2⟩,e⟩

end Compare

end KSVacuum.Hessian.Cover
