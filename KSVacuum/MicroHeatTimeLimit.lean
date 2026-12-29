import KSVacuum.MicroHeatTimeContinuity
import KSVacuum.MicroHeatSpatialLimit

/-!
# Passing joint continuity to the limiting magnetic kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type} [Fintype I] {a l u s K : ℝ}

theorem unitError_mono (ha : 0 < a) (hK : 0 ≤ K) (hs : 0 < s) (w : s ≤ u) :
    unitError I a K s ≤ unitError I a K u := by
  have hu : 0 < u := hs.trans_le w
  unfold unitError
  gcongr

variable {A : Type} [TopologicalSpace A] [FirstCountableTopology A] [LocallyCompactSpace A] {t : A → ℝ}
  {V : LinkField I → ℝ} {P Q : A → LinkField I}

theorem limit_parametric (ha : 0 < a) (v : Continuous V)
    (b : ∀ Z, 0 ≤ V Z) (hK : 0 ≤ K) (lip : ∀ X Y, |V X-V Y| ≤ K*displacement X Y)
    (hl : 0 < l) (wu : 36*(a*u) ≤ 1) (w : ∀ x, t x ∈ Set.Icc l u) (h : Continuous t)
    (p : Continuous P) (q : Continuous Q) :
    Continuous (fun x => kernelLimit a (t x) V (P x) (Q x)) := by
  let F := fun n x => dyadicKernel a V n (t x) (P x) (Q x)
  let C := unitError I a K u * (upperRatio * heatScale (a*l)) ^ Fintype.card I
  have d (n : ℕ) (x : A) : |F (n+1) x-F n x| ≤ C * (√(1/2))^n := by
    obtain ⟨y,z⟩ := w x
    have m := hl.trans_le y
    have r : 36*(a*t x) ≤ 1 := by
      linarith only [wu,mul_le_mul_of_nonneg_left z ha.le]
    apply (dyadic_bound ha m r v b hK lip n (P x) (Q x)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (unitError_mono ha hK m z)
      (pow_le_pow_left₀ (mul_nonneg upperRatio_pos.le (heatScale_pos (mul_pos ha m)).le)
        (mul_le_mul_of_nonneg_left (heatScale_anti (mul_pos ha hl)
          (mul_le_mul_of_nonneg_left y ha.le)) upperRatio_pos.le) _)
      (pow_nonneg (mul_nonneg upperRatio_pos.le (heatScale_pos (mul_pos ha m)).le) _)
      (unitError_nonneg ha (m.trans_le z) hK)
  have y : √(1/2:ℝ) < 1 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have m := uniform_by_increments F
    ((summable_geometric_of_lt_one (sqrt_nonneg _) y).mul_left C) d
  exact m.continuous (Eventually.of_forall fun n =>
    dyadic_parametric ha v n hl (fun x => (w x).1) h p q).frequently

variable {N M : ℕ} [NeZero N] [NeZero M]

theorem spatial_interval (ha : 0 < a) (hl : 0 < l) (wu : 36*(a*u) ≤ 1)
    (B : LinkField (SpatialEdge N M)) :
    Continuous (fun z : Set.Icc l u × LinkField (SpatialEdge N M) =>
      kernelLimit a z.1 spatialPotential B z.2) :=
  limit_parametric ha spatialPotential_continuous (fun Z => (spatialPotential_range Z).1)
    (by norm_num : (0:ℝ) ≤ 8) spatial_lipschitz hl wu (fun z => z.1.property)
    (continuous_subtypeVal.comp continuous_fst) continuous_const continuous_snd

end KSVacuum.Physical.PW.Micro
