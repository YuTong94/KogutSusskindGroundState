import KSVacuum.RegularActionFrame

/-!
# Accumulation of local frame errors along the three coordinate legs
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}

theorem integer_distance (f : ℤ → GroupQ) (x z : ℤ)
    (step : ∀ j, (j-x).natAbs ≤ r → dist (f (j+1)) (f j) ≤ C)
    (h : (z-x).natAbs ≤ r) : dist (f z) (f x) ≤ (z-x).natAbs*C := by
  induction z using Int.inductionOn' (b := x) with
  | zero => simp
  | succ k _ ih =>
    have p : (k-x).natAbs ≤ r := by omega
    have m : (k+1-x).natAbs = (k-x).natAbs + 1 := by omega
    rw [m,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ C]
    exact (dist_triangle _ (f k) _).trans (add_le_add (step k p) (ih p))
  | pred k _ ih =>
    have p : (k-x).natAbs ≤ r := by omega
    have m : (k-1-x).natAbs = (k-x).natAbs + 1 := by omega
    have d := step (k-1) h
    rw [sub_add_cancel,dist_comm] at d
    rw [m,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ C]
    exact (dist_triangle _ (f k) _).trans (add_le_add d (ih p))

theorem tree_distance (f : Energy.Lattice → GroupQ)
    (h : InBox (displace y b) r) (u : 0 ≤ C)
    (step : ∀ j, TreeEdge (displace y (origin j)) j.2.1 →
      InBox (displace y (origin j)) r → dist (f (Energy.Flow.tip j)) (f (origin j)) ≤ C) :
    dist (f b) (f y) ≤ 3*r*C := by
  rcases y with ⟨t,p,q⟩
  rcases b with ⟨s,j,k⟩
  have hj : (j-p).natAbs ≤ r := h 0
  have hk : (k-q).natAbs ≤ r := h 1
  have hs : (s-t).natAbs ≤ r := h 2
  have a₀ := integer_distance (fun i => f (t,i,q)) p j (fun i hi =>
    step (t,0,i,q)
      (by intro l hl; fin_cases l <;> simp [displace,origin] at hl ⊢)
      (by intro l; fin_cases l <;> simp [displace,origin,hi])) hj
  have a₁ := integer_distance (fun i => f (t,j,i)) q k (fun i hi =>
    step (t,1,j,i)
      (by intro l hl; fin_cases l <;> simp [displace,origin] at hl ⊢)
      (by intro l; fin_cases l <;> simp [displace,origin,hi,hj])) hk
  have a₂ := integer_distance (fun i => f (i,j,k)) t s (fun i hi =>
    step (i,2,j,k) (by intro l hl; change (2 : Fin 3) < l at hl; omega)
      (by intro l; fin_cases l <;> simp [displace,origin,hi,hj,hk])) hs
  have up {n : ℕ} (w : n ≤ r) : (n:ℝ)*C ≤ r*C := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w) u
  rw [show 3*(r:ℝ)*C = r*C+(r*C+r*C) by ring]
  refine (dist_triangle _ (f (t,j,k)) _).trans (add_le_add (a₂.trans (up hs)) ?_)
  exact (dist_triangle _ (f (t,j,q)) _).trans
    (add_le_add (a₁.trans (up hk)) (a₀.trans (up hj)))

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
