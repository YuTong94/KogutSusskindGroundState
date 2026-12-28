import KSVacuum.EllipticTrialEquality

/-!
# Cyclic constrained minimization over arbitrary finite-action paths
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {T : ℕ} [NeZero T] {S S' : Fin T → Slice N}
variable {m : ℕ} [NeZero m] {g f : AxisMap k} {Y : Fin T → Fields m} {W : Fin T → Slice N}
variable {X : Fin T → Fields m}

abbrev Paths (k : ℕ) (c : ℝ) (W : Fin T → Slice N) :=
  ∀ d, Trial k c (W d) (W (d-1))

def totalAction (A : Paths k c W) := ∑ d, (A d).value

def arcs (k : ℕ) (c : ℝ) (W : Fin T → Slice N) : Paths k c W :=
  fun d => interpolant k c (W d) (W (d-1))

theorem arcs_action (k : ℕ) (c : ℝ) (W : Fin T → Slice N) :
    totalAction (arcs k c W) = energy k c W := by
  simp only [totalAction,arcs,Trial.interp_value,energy]

theorem action_split (hc : 0 < c) (A : Paths k c W) :
    totalAction A = (∑ d, (A d).excess) + energy k c W := by
  simp only [totalAction,Trial.decomposition _ hc,sum_add_distrib,energy]

theorem action_lower (hc : 0 < c) (A : Paths k c W) :
    energy k c W ≤ totalAction A := sum_le_sum fun d _ => (A d).lower hc

theorem action_equal (hc : 0 < c) (A : Paths k c W) (h : totalAction A = energy k c W)
    (d : Fin T) : (A d).value = cellEnergy k c univ (W d) (W (d-1)) := by
  rw [action_split hc] at h
  have b : ∑ i, (A i).excess = 0 := by linarith
  have v := (sum_eq_zero_iff_of_nonneg (fun i _ => (A i).excess_nonneg hc)).mp b d (mem_univ _)
  rw [(A d).decomposition hc,v,zero_add]

def LeastAction (g f : AxisMap k) (Y : Fin T → Fields m) (A : Paths k c W) :=
  reads g f m W = Y ∧ ∀ (V : Fin T → Slice N) (D : Paths k c V),
    reads g f m V = Y → totalAction A ≤ totalAction D

omit [NeZero m] in
theorem Minimizes.least (hc : 0 < c) (q : Minimizes g f c Y W) :
    LeastAction g f Y (arcs k c W) := by
  refine ⟨q.1,fun V D v => ?_⟩
  rw [arcs_action]
  exact (q.2 _ v).trans (action_lower hc D)

variable {A : Paths k c W}

omit [NeZero m] in
theorem LeastAction.equality (hc : 0 < c) (q : LeastAction g f Y A) :
    totalAction A = energy k c W := by
  apply le_antisymm _ (action_lower hc _)
  exact (q.2 W (arcs k c W) q.1).trans_eq (arcs_action ..)

omit [NeZero m] in
theorem LeastAction.minimizes (hc : 0 < c) (q : LeastAction g f Y A) :
    Minimizes g f c Y W := by
  refine ⟨q.1,fun V v => ?_⟩
  rw [← q.equality hc]
  exact (q.2 V (arcs k c V) v).trans_eq (arcs_action ..)

omit [NeZero m] in
theorem LeastAction.spatial (hc : 0 < c) (q : LeastAction g f Y A) (d : Fin T)
    (i : Fin 3) (p : i ≠ 2) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    component i N ((A d).X t) = component i N (path k c t (W d) (W (d-1))) :=
  (A d).equal_path hc (action_equal hc A (q.equality hc) d) i p ht

end KSVacuum.Uneven.Slab.Elliptic
