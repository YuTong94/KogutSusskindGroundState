import KSVacuum.VarianceSymmetryTree

/-!
# Injectivity of the angle coordinates on a box before periodic identifications
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l : ℕ}

theorem cast_box {a b c : ℤ} {N L : ℕ}
    (s : 2*L < N) (u : c - L ≤ a ∧ a ≤ c + L) (v : c - L ≤ b ∧ b ≤ c + L)
    (h : (a : ZMod N) = b) : a = b := by
  have e := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp h
  have t : (b-a).natAbs < (N : ℤ).natAbs := by omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e t)).symm

def linkAt (n m l : ℕ) (e : Index) : Edge n m l :=
  (project n m l (Energy.Flow.origin e),e.2.1)

variable (v : Energy.Lattice) (L : ℕ) (a : 2*L < n) (b : 2*L < m) (c : 2*L < l)

include a b c

theorem linkAt_injective :
    Set.InjOn (linkAt n m l) (slotWindow v L : Set Index) := by
  rintro ⟨t,i,x,y⟩ u ⟨t',i',x',y'⟩ u' h
  simp only [Finset.mem_coe,slotWindow,mem_product,mem_univ,mem_Icc,true_and] at u u'
  simp only [linkAt,TreeChart.project,Energy.Flow.origin,Prod.mk.injEq] at h
  have p := cast_box a u.2.1 u'.2.1 h.1.1
  have q := cast_box b u.2.2 u'.2.2 h.1.2.1
  have r := cast_box c u.1 u'.1 h.1.2.2
  rw [p,q,r,h.2]

theorem treePick_unique {e f : Index} {i : Edge n m l}
    (p : treePick n m l L v e = some i) (q : treePick n m l L v f = some i) : e = f := by
  unfold treePick at p q
  split at p
  · rename_i h
    split at q
    · rename_i g
      exact linkAt_injective v L a b c (slot_of_distance v L e h.1)
        (slot_of_distance v L f g.1) (Option.some.inj (p.trans q.symm))
    contradiction
  contradiction

end KSVacuum.Haar.Forest.Rect.Mesh
