import KSVacuum.VarianceRootLabelledTail
import KSVacuum.VarianceRootRawCost

/-!
# Compact support of the joint Haar jet in the mixed axes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Perturbed.Variance
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}
open Jets
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
variable (j₀ : P.Star ⊕ P.Residual)

def flatHaarPrice (w : Window k) (α : ℝ) (r : ℕ) :=
  boundedOrders (mixedHaarPrice w) r * exp (128*α)

def mixedDensity (w : Window k) (j₀ : P.Star ⊕ P.Residual) :=
  (fun y : P.Joint => P.haarRoot w (shiftedParent 1 y.1) j₀ y.2) ∘ P.jointVector

theorem mixedDensity_cost : Costed (mixedHaarPrice w) 0 (P.mixedDensity w j₀) := by
  have y := P.mixed_haar 1 w (u := 0) (X₀ := 0) ((trivial n m l).mono (half_pos w.parent_pos).le)
    (by simpa using w.core_pos.le) (by simpa using w.radius_pos.le) j₀
  constructor
  · apply ContDiffAt.comp (f := P.jointVector)
      (g := fun y : P.Joint => P.haarRoot w (shiftedParent 1 y.1) j₀ y.2) 0
    · rw [map_zero]; exact y.smooth
    exact P.jointVector.contDiff.contDiffAt
  exact fun d => (P.jointVector_cost (r := d) (y.smooth.of_le (by simp))).trans (y.bound d)

theorem mixedDensity_support {y z : P.MixedAxis → ℝ}
    (a : ∀ e, (Grid.torus n m l).dist (P.haarCell j₀) (P.mixSite e) ≤ 8 → y e = z e) :
    P.mixedDensity w j₀ y = P.mixedDensity w j₀ z := by
  apply (P.haar_short (jetBound w 0) j₀).local_eq
  · intro e he
    have h : P.mixParent y e = P.mixParent z e :=
      funext fun i => a (.inr (e,i)) ((torus_iff _ _).mpr he)
    simp only [mixed_coords,shiftedParent,h]
  intro f hf
  funext i
  exact a (.inl (f,i)) (((torus_iff _ _).mpr hf).trans (by decide : 4 ≤ 8))

include p in
theorem mixedDensity_labelled (r : ℕ) :
    Labelled (Grid.torus n m l) P.mixSite (16*α) r (flatHaarPrice w α r)
      0 (P.haarCell j₀) ∅ (P.mixedDensity w j₀) := by
  have y := P.mixedDensity_cost w j₀
  have b : 0 ≤ boundedOrders (mixedHaarPrice w) r := sum_nonneg fun _ _ => abs_nonneg _
  have d (s : ℕ) (hs : s ≤ r) (j : Fin s → P.MixedAxis) :
      |entry (P.mixedDensity w j₀) 0 j| ≤ boundedOrders (mixedHaarPrice w) r :=
    (entry_le j).trans ((y.bound s).trans (order_le hs _))
  refine ⟨⟨y.smooth,mul_nonneg b (exp_pos _).le,
    fun s hs j => (d s hs j).trans (le_mul_of_one_le_right b
      (one_le_exp_iff.mpr (by positivity))),?_⟩,by simp⟩
  intro s hs j i
  let L := (Grid.torus n m l).dist (P.haarCell j₀) (P.mixSite (j i))
  change _ ≤ _ * exp (-(16*α)*L)
  by_cases h : L ≤ 8
  · apply (d s hs j).trans
    rw [flatHaarPrice,mul_assoc,← exp_add]
    apply le_mul_of_one_le_right b
    rw [one_le_exp_iff]
    have l : (L:ℝ) ≤ 8 := by exact_mod_cast h
    nlinarith
  have e : entry (P.mixedDensity w j₀) 0 j = 0 := by
    apply entry_zero j (y.smooth.of_le (by simp)) i
    intro y z eq
    apply P.mixedDensity_support w j₀
    exact fun i' hi => eq i' (by rintro rfl; exact h hi)
  rw [e,abs_zero,flatHaarPrice]
  positivity

end KSVacuum.Haar.Forest.Rect.Mesh
