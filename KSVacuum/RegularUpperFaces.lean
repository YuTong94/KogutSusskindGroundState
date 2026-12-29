import KSVacuum.RegularUpperRestricted
import KSVacuum.RootedJetGridGeometric

/-!
# The Wilson cost forced by distinct threshold violations
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}

namespace GridLevel
variable (U : GridLevel X Y c B β)

def tiles := U.sites / 8^3

theorem tiles_pos : 0 < U.tiles := div_pos U.sites_pos (by norm_num)

abbrev Face := Vert U.N U.M U.T × Fin 3 × Fin 3

def faceAngle (v : U.Links) (a : U.Face) :=
  roundDistance (reprQ
    (v (a.1,a.2.1) * v (a.1+step a.2.1,a.2.2) *
      (v (a.1,a.2.2) * v (a.1+step a.2.2,a.2.1))⁻¹))

/-- A list of distinct directed plaquettes reaching the cutoff. Distinct
unoriented plaquettes in any chosen orientation also give witnesses. -/
def many (ρ z : ℝ) (v : U.Links) :=
  ∃ D : Finset U.Face, U.tiles ≤ D.card ∧ ∀ a ∈ D, threshold ρ z ≤ U.faceAngle v a

theorem faceAngle_bound (v : U.Links) (a : U.Face) :
    U.faceAngle v a ≤ π * face v a.1 a.2.1 a.2.2 := by
  rw [faceAngle,face,← end_dist,dist_repr,map_one]
  exact (chord_round (repr_unit _)).2

theorem faceAngle_continuous (a : U.Face) : Continuous (fun v => U.faceAngle v a) := by
  have t : Continuous reprQ := continuous_subtypeVal
  have d : Continuous roundDistance :=
    continuous_const.mul (Real.continuous_arccos.comp Quaternion.continuous_re)
  have f (i : Edge U.N U.M U.T) : Continuous (fun x : U.Links => x i) := continuous_apply i
  exact d.comp (t.comp (((f (a.1,a.2.1)).mul (f (a.1+step a.2.1,a.2.2))).mul
    ((f (a.1,a.2.2)).mul (f (a.1+step a.2.2,a.2.1))).inv))

theorem many_closed (ρ z : ℝ) : IsClosed {x | U.many ρ z x} := by
  simp only [many,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine isClosed_iUnion_of_finite fun D => IsClosed.inter isClosed_const ?_
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_le continuous_const (U.faceAngle_continuous a)

variable {U} {v : U.Links}

theorem many.cost (e : U.many ρ z v) (p : 0 < ρ) (b : 0 < z) :
    U.tiles * threshold ρ z ^ 2 ≤ 4 * π^2 * wilson v := by
  obtain ⟨D,h,d⟩ := e
  let f (a : U.Face) := π^2 * face v a.1 a.2.1 a.2.2 ^ 2
  calc
    _ ≤ ∑ _a ∈ D, threshold ρ z ^ 2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ ∑ a ∈ D, f a := by
      refine sum_le_sum fun a ha => ?_
      have t := pow_le_pow_left₀ (threshold_pos p b).le
        ((d a ha).trans (U.faceAngle_bound v a)) 2
      rwa [mul_pow] at t
    _ ≤ ∑ a, f a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
      unfold f wilson squares
      simp only [Fintype.sum_prod_type,← Finset.mul_sum]
      ring

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
