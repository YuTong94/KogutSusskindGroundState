import KSVacuum.RectForceRoot

/-!
# Summing the initial force over any number of cells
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

def forceTerm (w : Window k) (α J : ℝ) (d : ℕ) :=
  forceRoot w α J d * cellCost k α

theorem forceRoot_nonneg (w : Window k) (p : 0 < α) (c : 0 ≤ J) (d : ℕ) :
    0 ≤ forceRoot w α J d :=
  mul_nonneg (forceUnit_nonneg w (half_pos p) d) (by positivity)

include hV lδ size q hd s p h in
theorem term_force :
    |Coordinates.force (fun u => term A (P.fields w V (P.bundle u))) 0 i| ≤
      forceTerm w α J d * δ := by
  have c := tensor_nonneg s
  have k₀ := forceRoot_nonneg w p c d
  have a := hV.mono (lδ.trans (half_le_self w.parent_pos.le))
  have z : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  have y := entry_total ![i] (fun x => P.root_smooth x w (jetBound w 1) a z s p c)
  simp only [Coordinates.one] at y
  refine (congrArg abs y).le.trans ?_
  rw [forceTerm,mul_right_comm]
  exact sum_entries (mul_nonneg k₀ hV.nonneg) (P.root_sum p i)
    (fun x => P.force_decay x w hV lδ size q hd s p h i)

open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d₀ : ℕ} {g f : Uneven.AxisMap d₀} {c γ J₀ K σ Z : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α Z)
  (a₀ : Assignment D γ J₀ K) (lγ : 0 < γ) (hσ : |σ| ≤ 1)
include hV lδ size q p h s₀

def highForce (w : Window k) (α Z : ℝ) :=
  ∑ i ∈ Icc 3 10, forceTerm w α Z i

theorem higher_force :
    |Coordinates.force (fun u => higher G (P.fields w V (P.bundle u))) 0 i| ≤ highForce w α Z * δ := by
  let Q := fun j (u : P.Scalar → ℝ) => term (G 0 j) (P.fields w V (P.bundle u))
  have a := hV.mono (lδ.trans (half_le_self w.parent_pos.le))
  have z : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  have v (j) (hj : j ∈ Icc 3 10) : Controlled (G 0 j) α Z := by
    obtain ⟨u,r⟩ := mem_Icc.mp hj
    exact s₀ 0 j (by unfold Local.Listed; omega) (by simp; omega)
  have b (j) (hj : j ∈ Icc 3 10) : ContDiffAt ℝ (↑(1:ℕ)) (Q j) 0 :=
    (P.term_decay (jetBound w 1) (v j hj) p (tensor_nonneg (v j hj))).smooth a z
  have e : (fun u => higher G (P.fields w V (P.bundle u))) =
      ∑ j ∈ Icc 3 10, Q j := by
    funext u
    rw [Finset.sum_apply]
    rfl
  rw [e,← Coordinates.one,entry_sum _ _ b,highForce,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [Coordinates.one]
  exact P.term_force w hV lδ size q (le_trans (by decide : 2 ≤ 3) (mem_Icc.mp hj).1)
    (v j hj) p h i

end KSVacuum.Haar.Forest.Rect.Mesh
