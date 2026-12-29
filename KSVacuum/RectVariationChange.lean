import KSVacuum.RectVariationJoint

/-!
# Retaining a free label in the joint derivative estimate
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}
variable (P : Mesh k N M T n m l) (x : Vert N M T)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (q : Bounds w (r+1) C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ ≤ w.parentRadius)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
variable (g' : ‖Y‖ ≤ w.parentRadius) (j : Fin r → P.Scalar) (i : Fin r)

include q b h g s p c g'

theorem parent_change :
    |entry (P.rootAction w A (shiftedParent V X) x) u j -
     entry (P.rootAction w A (shiftedParent V Y) x) u j| ≤
       unitCost (r+1) d α (rate k (r+1) C) * J * ‖X-Y‖ := by
  exact slice_variation j (F := P.jointRoot w A V x) (x := u)
    (convex_closedBall (0 : Edge n m l → Color) w.parentRadius)
    (u := X) (v := Y) (by rwa [mem_closedBall,dist_zero_right])
    (by rwa [mem_closedBall,dist_zero_right])
    (fun _ t => P.joint_smooth w x q b h (by rwa [mem_closedBall,dist_zero_right] at t) s p c)
    (fun _ t => P.joint_bound w x q b h (by rwa [mem_closedBall,dist_zero_right] at t) s p c)

theorem parent_tail (L : ℕ) :
    |entry (P.rootAction w (farPart A (cutoff k L)) (shiftedParent V X) x) u j -
     entry (P.rootAction w (farPart A (cutoff k L)) (shiftedParent V Y) x) u j| ≤
       rootCost k (r+1) d α C J * Real.exp (-(16*α)*L) * ‖X-Y‖ := by
  apply (P.parent_change w x q b h g (s.far p _) (half_pos p) (by positivity) g' j).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (compress_rate p L P.east.large) c) (unitCost_nonneg _ _ _ (rate_nonneg _ _ _))).trans_eq ?_
  unfold rootCost
  ring

theorem parent_entry :
    |entry (P.rootAction w A (shiftedParent V X) x) u j -
     entry (P.rootAction w A (shiftedParent V Y) x) u j| ≤
       rootCost k (r+1) d α C J * Real.exp (-(16*α)*P.siteDist (P.parentCell x) (j i)) * ‖X-Y‖ := by
  let L := P.siteDist (P.parentCell x) (j i)
  have e (Z) (d : ‖Z‖ ≤ w.parentRadius) :
      entry (P.rootAction w A (shiftedParent V Z) x) u j =
        entry (P.rootAction w (farPart A (cutoff k L)) (shiftedParent V Z) x) u j := by
    have o := shifted_ok w b d
    have t := jetBound w r
    have z : entry (P.rootAction w (nearPart A (cutoff k L)) (shiftedParent V Z) x) u j = 0 :=
      entry_zero j (P.root_smooth x w t o h (s.near _) p c) i
        (fun _ _ => P.short_unchanged x w j i L le_rfl)
    rw [P.entry_parts x w t o h s p c j L,z,zero_add]
  rw [e X g,e Y g']
  exact P.parent_tail w x q b h g s p c g' j L

theorem parent_weight [NeZero r] :
    |entry (P.rootAction w A (shiftedParent V X) x) u j -
     entry (P.rootAction w A (shiftedParent V Y) x) u j| ≤
       rootCost k (r+1) d α C J * Real.exp (-(4*α)*diameter P.scalarGrid j) *
         ‖X-Y‖ * Real.exp (-α*P.siteDist (P.parentCell x) (j i)) := by
  let v := P.parentCell x
  obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => P.siteDist v (j i))
  have t : P.labelRadius v j = P.siteDist v (j a) := e
  have f := P.parent_entry w x q b h g s p c g' j a
  rw [← t] at f
  apply f.trans
  rw [mul_right_comm _ ‖X-Y‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [Nat.cast_zero,mul_zero,sub_zero] using P.reserve v p j i 0
    (rootCost k (r+1) d α C J) (rootCost_nonneg c) _ le_rfl (Nat.zero_le _)

end KSVacuum.Haar.Forest.Rect.Mesh
