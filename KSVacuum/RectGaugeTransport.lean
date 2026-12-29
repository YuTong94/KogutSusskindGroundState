import KSVacuum.RectGaugeSparse

/-!
# Transporting componentwise force and Hessian estimates in each changed frame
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
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (i i' : P.Scalar) {E : ℝ} {f₀ f₁ : (P.Scalar → ℝ) → ℝ}

theorem matrix_transport (h₀ : ContDiffAt ℝ (↑(2:ℕ)) f₀ 0)
    (h₁ : ContDiffAt ℝ (↑(2:ℕ)) f₁ 0) (l : 0 ≤ E)
    (h : ∀ a b, P.location a = P.location i → P.location b = P.location i' →
      |matrix f₀ 0 a b - matrix f₁ 0 a b| ≤ E) :
    |matrix (f₀ ∘ P.colourFrame H) 0 i i' - matrix (f₁ ∘ P.colourFrame H) 0 i i'| ≤ 9*E := by
  let G := fun a => ∑ b, (matrix f₀ 0 a b - matrix f₁ 0 a b) * P.colourFrame H (axis i') b
  have q : ∀ a, P.location a = P.location i → |G a| ≤ 3*E :=
    fun a d => P.column_bound H i' l (fun b e => h a b d e)
  have r := P.column_bound H i (by positivity : 0 ≤ 3*E) q
  rw [entry_pull _ h₀,entry_pull _ h₁,← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (r.trans_eq (by ring))
  apply congrArg abs
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sub,mul_comm]
  simp only [G,sub_mul,sum_sub_distrib]

theorem force_transport (h : ContDiffAt ℝ (↑(1:ℕ)) f₀ 0) (l : 0 ≤ E)
    (a : ∀ j, P.location j = P.location i → |force f₀ 0 j| ≤ E) :
    |force (f₀ ∘ P.colourFrame H) 0 i| ≤ 3*E := by
  rw [force_pull _ h]
  exact P.column_bound H i l a

include s₀ p a₀ lγ t b

theorem matrix_local (σ : ℝ) (l : 0 ≤ E)
    (h : ∀ a b, P.location a = P.location i → P.location b = P.location i' →
      |matrix (P.classical w D G σ (changeFrame V H)) 0 a b -
       matrix (P.classical w D G σ 1) 0 a b| ≤ E) :
    |matrix (P.classical w D G σ V) 0 i i' -
      matrix (P.classical w D G σ 1 ∘ P.colourFrame H) 0 i i'| ≤ 9*E := by
  rw [matrix_germ (P.classical_germ H V w s₀ p a₀ lγ t b σ)]
  have e := P.in_cube w (u := 0) (by simpa using w.core_pos.le)
  exact P.matrix_transport H i i'
    (P.classical_smooth s₀ p a₀ lγ w ((curvature_frame H).mpr b) e σ 2)
    (P.classical_smooth s₀ p a₀ lγ w (trivial_regular w) e σ 2) l h

theorem force_local (σ : ℝ) (l : 0 ≤ E)
    (h : ∀ a, P.location a = P.location i →
      |force (P.classical w D G σ (changeFrame V H)) 0 a| ≤ E) :
    |force (P.classical w D G σ V) 0 i| ≤ 3*E := by
  rw [force_germ (P.classical_germ H V w s₀ p a₀ lγ t b σ)]
  exact P.force_transport H i (P.classical_smooth s₀ p a₀ lγ w ((curvature_frame H).mpr b)
    (P.in_cube w (u := 0) (by simpa using w.core_pos.le)) σ 1) l h

end KSVacuum.Haar.Forest.Rect.Mesh
