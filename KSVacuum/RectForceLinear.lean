import KSVacuum.RectForceSum

/-!
# Linear dependence of the full classical force on parent curvature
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
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d₀ : ℕ} {g f : Uneven.AxisMap d₀} {c γ J₀ K σ Z : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α Z)
  (a₀ : Assignment D γ J₀ K) (lγ : 0 < γ) (hσ : |σ| ≤ 1)

def forceSlope (w : Window k) (α Z γ J : ℝ) :=
  forceTerm w γ (3*Real.exp γ*J) 2 + highForce w α Z

include hV lδ size q p h s₀ a₀ lγ hσ

theorem classical_force_entry :
    |Coordinates.force (P.classical w D G σ V) 0 i| ≤ forceSlope w α Z γ J₀ * δ := by
  have a := hV.mono (lδ.trans (half_le_self w.parent_pos.le))
  have z : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  let f := fun u => term (tensor D) (P.fields w V (P.bundle u))
  let g := fun u => higher G (P.fields w V (P.bundle u))
  have v := tensor_bound a₀ lγ
  have x : ContDiffAt ℝ (↑(1:ℕ)) f 0 :=
    (P.term_decay (jetBound w 1) v lγ (tensor_nonneg v)).smooth a z
  have y : ContDiffAt ℝ (↑(1:ℕ)) g 0 :=
    (P.higher_decay s₀ p (jetBound w 1)).smooth a z
  have e : P.classical w D G σ V = f + σ • g := by
    funext u
    change _ = term (tensor D) (P.fields w V (P.bundle u)) + σ * g u
    rw [tensor_term a₀ lγ]
    rfl
  have k : entry (σ • g) 0 ![i] = σ * entry g 0 ![i] := by
    rw [entry,iteratedFDeriv_const_smul_apply y]
    rfl
  have t : ContDiffAt ℝ (↑(1:ℕ)) (σ • g) 0 := contDiffAt_const.mul y
  rw [e,← Coordinates.one,entry_add _ x t,k,Coordinates.one,
    Coordinates.one,forceSlope,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (P.term_force w hV lδ size q le_rfl v lγ h i) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (P.higher_force w hV lδ size q p h i s₀)

theorem classical_force :
    ‖Coordinates.force (P.classical w D G σ V) 0‖ ≤ forceSlope w α Z γ J₀ * δ := by
  have a (i) := P.classical_force_entry w hV lδ size q p h i s₀ a₀ lγ hσ
  have y := P.location_surjective (0 : Vert n m l)
  obtain ⟨i,_⟩ := y
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (a i))).mpr ?_
  intro j
  rw [Real.norm_eq_abs]
  exact a j

end KSVacuum.Haar.Forest.Rect.Mesh
