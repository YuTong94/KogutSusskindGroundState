import KSVacuum.VarianceSymmetryHaar
import KSVacuum.VarianceSymmetryBulk
import KSVacuum.VarianceRootLower

/-!
# Gauge transport before shifting each raw root to the stationary chart
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

section
open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {α A : ℝ} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (b : Curvature V w.parent) (u : P.Scalar → ℝ)
variable (q : LowerSymmetry G) (hu : ‖u‖ < w.free/2)
include s₀ p b q hu

theorem interactionRoot_frame (j : ℕ) (hj : j ∈ Icc 1 4) (x : Vert N M T) :
    P.interactionRoot w G (changeFrame V H) j x (P.colourFrame H u) =
      P.interactionRoot w G V j x u :=
  sum_congr rfl fun d hd => P.listed_frame H V w s₀ p b u hu q x j hj d hd

theorem rawTerm_frame (t : P.RawRoot) (i : ℕ) :
    P.rawTerm w G (changeFrame V H) t i (P.colourFrame H u) = P.rawTerm w G V t i u := by
  cases t with
  | inl x =>
    by_cases a : i ≤ 3
    · simp only [rawTerm,Sum.elim_inl,ite_eq_left a]
      exact P.interactionRoot_frame H V w s₀ p b u q hu _ (by rw [mem_Icc]; omega) x
    simp only [rawTerm,Sum.elim_inl,ite_eq_right a]
  | inr t =>
    by_cases a : i = 0
    · simp only [rawTerm,Sum.elim_inr,ite_eq_left a,P.haar_frame H V w b u hu t]
    simp only [rawTerm,Sum.elim_inr,ite_eq_right a]

end

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
open Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G) (s₁ : LowerSymmetry G)
variable {B β : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small

include s₁ in
theorem raw_stationary_germ :
    let z := P.stationaryAt w α A γ J B (P.classical w D G 1 V)
    (P.classical w D G 1 V =ᶠ[𝓝 z]
        P.classical w D G 1 (changeFrame V H) ∘ P.colourFrame H) ∧
    ∀ j i, P.rawTerm w G V j i =ᶠ[𝓝 z] P.rawTerm w G (changeFrame V H) j i ∘ P.colourFrame H := by
  have b := b₀.mono (small.trans (curvatureLimit_le ..))
  have h := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have a : ‖P.stationaryAt w α A γ J B (P.classical w D G 1 V)‖ < w.free/2 :=
    h.half.trans_lt (div_lt_div_of_pos_right ((below_core ..).trans_lt w.core_lt) zero_lt_two)
  have y := continuous_norm.continuousAt.eventually (gt_mem_nhds a)
  constructor
  · filter_upwards [y] with x hx
    simp only [classical,Function.comp_apply,fiberEnergy,P.bundle_colour,
      P.fields_frame H V w (P.bundle x) b (by rwa [P.bundle_norm]),classical_frame _ _ s₀ p t cells lγ]
  intro j i
  filter_upwards [y] with x hx
  exact (P.rawTerm_frame H V w s₀ p b x s₁ hx j i).symm

end KSVacuum.Haar.Forest.Rect.Mesh
