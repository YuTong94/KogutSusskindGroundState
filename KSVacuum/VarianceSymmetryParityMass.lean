import KSVacuum.VarianceSymmetryParityLaw
import KSVacuum.VarianceSymmetryParityActivity

/-!
# Equality of the two regular Haar fiber masses at each interior parent
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open MeasureTheory.Measure
open scoped ENNReal
variable {k N M T n m l : ℕ} {δ : ℝ} (P : Mesh k N M T n m l)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] (w : Window k)

open Set
variable (V : Edge n m l → GroupQ)
  (s : ∀ τ, P.time.axis.t τ = τ*k)
  {ε : ℝ} (h : Curvature V ε) (e : ε < w.parent) (t : δ < w.child)

include s h e t

theorem restricted_next {φ : (Edge N M T → GroupQ) → ℝ≥0∞}
    (a : Measurable φ) (v : Invariant φ) (r : ∀ U, φ (nextLayer k U) = φ U) :
    P.restrictedMass w φ δ (nextLayer 1 V) = P.restrictedMass w φ δ V := by
  obtain ⟨χ,u,b,d⟩ := layer_cutoff (N := N) (M := M) (T := T) t
  let f := (regular N M T δ).indicator φ
  have m : Measurable f := a.indicator (regular_closed _).measurableSet
  have i (U) : (χ U : ℝ≥0∞) * f U = f U := by
    by_cases j : Curvature U δ
    · rw [b U j,ENNReal.coe_one,one_mul]
    rw [show f U = 0 from indicator_of_notMem j _,mul_zero]
  have j (U) : f (nextLayer k U) = f U := by
    simp only [f,Set.indicator,regular,mem_ofPred_eq,next_curvature,r]
  have p := h.mono e.le
  have q := (next_curvature V 1).mpr p
  calc
    _ = ∫⁻ U, f U ∂P.cutLaw w (nextLayer 1 V) id χ := by
      rw [P.cutLaw_test w _ continuous_id u q m]
      simp only [id_eq,i]
      exact (P.slice_mass w _ a q t.le v).symm
    _ = ∫⁻ U, f U ∂P.cutLaw w V (nextLayer k) χ := by
      rw [P.cutLaw_next w V u d s h e]
    _ = _ := by
      rw [P.cutLaw_test w _ (layer_cont k) u p m]
      simp_rw [i,j]
      exact P.slice_mass w _ a p t.le v

open TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow

theorem restricted_activity_next {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A : ℝ}
    {D : Responses g f c} {G : Entries}
    (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y) (grid : CompleteGrid g f c B β)
    (hc : 0 < c) (g₀ : RepeatingClassical N M 1 G) (g₁ : RepeatingLower N M 1 G)
    (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ) (cells : Assignment D γ J (8192*B))
    (a : ClassicalSymmetry G) (b : LowerSymmetry G) (z : ℝ) :
    P.restrictedMass w (activity D G z) δ (nextLayer 1 V) =
      P.restrictedMass w (activity D G z) δ V :=
  P.restricted_next w V s h e t (activity_measurable cells lγ G z)
    (activity_invariant cells lγ s₀ p a b z) (fun U => activity_next U q₁ q₂ grid hc g₀ g₁ D z k)

end KSVacuum.Haar.Forest.Rect.Mesh
