import KSVacuum.RectForceQuadratic

/-!
# Linear growth of the force at each root with exponential decay to the retained free label
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open Jets Metric TreeChart TreeChart.Series Hessian.Coordinates
variable {δ ε ρ C : ℝ} {V : Edge n m l → GroupQ} (w : Window k)
  (b : Curvature V (w.parent/2)) (e : Edge N M T) {X Y : Edge n m l → Color}
  {u y : P.Scalar → ℝ}
variable (hV : Curvature V δ) (lδ : δ ≤ w.parent/2)
  (size : FitsWindow n m l 11) (q : 2*(11:ℕ)*δ ≤ w.chartSize)
variable {d : ℕ} {A : Coefficient d} {α J : ℝ}
  (hd : 2 ≤ d) (s : Controlled A α J) (p : 0 < α)
  (h : δ ≤ w.core) (i : P.Scalar)

def forceUnit (w : Window k) (α : ℝ) (d : ℕ) :=
  2*amplitude w α d + unitCost 2 d α (rate k 2 (jetConstant w 2))

theorem forceUnit_nonneg (w : Window k) (p : 0 < α) (d : ℕ) : 0 ≤ forceUnit w α d :=
  add_nonneg (mul_nonneg (by norm_num) (amplitude_nonneg w p d))
    (unitCost_nonneg _ _ _ (rate_nonneg _ _ _))

def forceRoot (w : Window k) (α J : ℝ) (d : ℕ) :=
  forceUnit w (α/2) d * (J * Real.exp (160*α))

include hV lδ size q hd s p h

theorem root_force :
    |Coordinates.force (P.rootAction w A V x) 0 i| ≤ forceUnit w α d * J * δ := by
  have c := tensor_nonneg s
  have a := hV.mono (lδ.trans (half_le_self w.parent_pos.le))
  have b := jetBound w 2
  have e := unitCost_nonneg 2 d α (rate_nonneg k 2 (jetConstant w 2))
  apply linear_small hV.nonneg h w.core_pos
  intro ρ t z l
  have e₁ (v) (b : v ∈ closedBall (0 : P.Scalar → ℝ) ρ) : ‖v‖ ≤ w.core :=
    (show ‖v‖ ≤ ρ by rwa [mem_closedBall,dist_zero_right] at b).trans l
  refine (force_test (mul_nonneg e c) t
    (fun v hv => P.root_smooth x w b a (e₁ _ hv) s p c)
    (fun v hv => P.root_bound x w b a (e₁ _ hv) s p c)
    (fun v hv => P.root_quadratic x w hV lδ size q hd s p z l hv) i).trans_eq ?_
  unfold forceUnit
  ring

theorem force_decay :
    |Coordinates.force (P.rootAction w A V x) 0 i| ≤ forceRoot w α J d * δ *
      Real.exp (-α*P.siteDist (P.parentCell x) i) := by
  let L := P.siteDist (P.parentCell x) i
  have c := tensor_nonneg s
  have a := hV.mono (lδ.trans (half_le_self w.parent_pos.le))
  have z : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  have b := jetBound w 1
  have t : entry (P.rootAction w (nearPart A (cutoff k L)) V x) 0 ![i] = 0 :=
    entry_zero _ (P.root_smooth x w b a z (s.near _) p c) 0
      (fun _ _ => P.short_unchanged x w ![i] 0 L le_rfl)
  rw [← Coordinates.one,P.entry_parts x w b a z s p c ![i] L,t,zero_add,Coordinates.one]
  refine (P.root_force x w hV lδ size q hd (s.far p _) (half_pos p) h i).trans ?_
  have e := forceUnit_nonneg w (half_pos p) d
  have y : Real.exp (-(16*α)*L) ≤ Real.exp (-α*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have v := (compress_rate p L P.east.large).trans
    (mul_le_mul_of_nonneg_left y (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right v c) e) hV.nonneg).trans_eq ?_
  unfold forceRoot L
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
