import KSVacuum.AngularLog

/-!
# The potential in transverse tree coordinates, §7.1

Take shortest angular logarithms of the residual links and apply B₀⁻¹.
The based representative is recovered by exponentiating B₀A. This proves
both the small-coordinate Taylor bound and the barrier on its complement.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis Hodge

variable {N : ℕ} (hn : 0 < N)

/-- The coordinates in the slots corresponding to tree edges vanish. -/
def ZeroTree (N : ℕ) (R : Links) : Prop :=
  (∀ a b : ℕ, a < N → b+1 < N → R (a,b) y = 0) ∧
  (∀ a : ℕ, a+1 < N → R (a,0) x = 0)

theorem ZeroTree.primitive {R : Links} (h : ZeroTree N R) (v : Site) :
    Linear.primitive hn R v = 0 := by
  let a := residue hn v.1
  let b := residue hn v.2
  have ex : Linear.segment R 0 x a.val = 0 := by
    rw [Linear.segment_sum]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have e := Finset.mem_range.mp hk
    simpa [move] using h.2 k (by omega)
  have ey : Linear.segment R (a.val,0) y b.val = 0 := by
    rw [Linear.segment_sum]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have e := Finset.mem_range.mp hk
    simpa [move] using h.1 a.val k a.isLt (by omega)
  change Linear.connector R 0 (a.val,b.val) = 0
  simp [Linear.connector, Linear.line, move, ex, ey]

theorem ZeroTree.fixed {R : Links} (h : ZeroTree N R) : Linear.treeMap hn R = R := by
  funext v i
  rw [Linear.treeMap_apply, h.primitive hn, h.primitive hn, zero_add, sub_zero]

def residualLog (U : Links) : Links :=
  fun v i => angularLog (gauge (tree hn U) U v i)

theorem residualLog_zero {U : Links} (hu : Unitary U) : ZeroTree N (residualLog hn U) := by
  constructor
  · intro a b ha hb
    rw [residualLog, tree_vertical hn hu a b ha hb, angularLog_one]
  · intro a ha
    rw [residualLog, tree_bottom hn hu a ha, angularLog_one]

theorem residualLog_periodic {U : Links} (hp : Periodic N U) :
    Periodic N (residualLog hn U) := by
  intro v i
  funext j
  rw [residualLog, residualLog, periodic_gauge (tree_periodic hn U) hp v i]

theorem residualLog_spec {U : Links} (hu : Unitary U) :
    Angular (residualLog hn U) ∧ totalMass N (residualLog hn U) = residualSize hn U ∧
      expLinks (residualLog hn U) 1 = gauge (tree hn U) U := by
  have e (v : Site) (i : Axis) := angularLog_spec (gauge_unitary (tree_frame hn hu) hu v i)
  refine ⟨fun v i => (e v i).1, ?_, ?_⟩
  · simp only [residualSize, totalMass, mass, component, residualLog, siteSum_add, (e _ _).2.1]
  · funext v i
    rw [expLinks, one_smul]
    exact (e v i).2.2

/-- B₀⁻¹F in the notation of the paper, extended by a shortest-log
selection outside the chart for the global potential estimate. -/
def Coordinate (U A : Links) : Prop :=
  Periodic N A ∧ Angular A ∧ Orthogonal N A ∧ Linear.treeMap hn A = residualLog hn U

theorem exists_coordinate {U : Links} (hu : Unitary U) (hp : Periodic N U) :
    ∃! A, Coordinate hn U A := by
  obtain ⟨A,⟨h₁,h₂,h₃,h₄,_⟩,_⟩ := treeMap_inverse hn
    (residualLog_periodic hn hp) (residualLog_spec hn hu).1 ((residualLog_zero hn hu).fixed hn)
  refine ⟨A, ⟨h₁,h₂,h₃,h₄⟩, ?_⟩
  rintro D ⟨hd,_,ho,he⟩
  exact treeMap_injective hn ho h₃ hd h₁ (he.trans h₄.symm)

namespace Coordinate
variable {hn} {U A : Links} (ha : Coordinate hn U A)
include ha

theorem residual (hu : Unitary U) :
    totalMass N A ≤ residualSize hn U ∧
    residualSize hn U ≤ 50 * (N:ℝ)^4 * totalMass N A := by
  have e := Linear.mass_treeMap_lower hn ha.2.2.1
  have f := Linear.mass_treeMap_upper hn ha.1
  rw [ha.2.2.2, (residualLog_spec hn hu).2.1] at e f
  exact ⟨e,f⟩

theorem reconstruction (hu : Unitary U) :
    expLinks (Linear.treeMap hn A) 1 = gauge (tree hn U) U := by
  rw [ha.2.2.2]
  exact (residualLog_spec hn hu).2.2

theorem exterior (m : ℕ) (hm : 1 < m) (hm' : 36 ≤ m) (p : Profile)
    (hu : Unitary U) (hp : Periodic N U) {s : ℝ} (hout : s^2 ≤ totalMass N A) :
    s^2 / (32 * Real.pi^2 * (N:ℝ)^8) ≤ (Plan.manuscript m hm N).2.potential p 1 U :=
  outer_well m hm hm' hn p hu hp (hout.trans (ha.residual hu).1)

theorem expansion (m : ℕ) (hm : 1 < m) (hm' : 15 ≤ m) (p : Profile) (hu : Unitary U) :
    let r := (Plan.manuscript m hm N).2
    |r.potential p 1 U - 1/2 * stiffness r 1 A| ≤
      6250 * (N:ℝ)^9 * Real.sqrt (totalMass N A)^3 := by
  let r := (Plan.manuscript m hm N).2
  have hang : Angular (Linear.treeMap hn A) := ha.2.2.2.symm ▸ (residualLog_spec hn hu).1
  have e := potential_cubic_large_ratio m hm hm' hn p hang (Linear.treeMap_bound hn ha.1)
  change |r.potential p 1 (expLinks _ 1) - 1/2 * stiffness r 1 _| ≤ _ at e
  rw [ha.reconstruction hu, r.potential_gauge p 1 (tree_frame hn hu) (tree_periodic hn U) hu,
    Linear.stiffness_treeMap] at e
  exact e.trans_eq (by ring)

theorem interior (m : ℕ) (hm : 1 < m) (hm' : 15 ≤ m) (p : Profile) (hu : Unitary U)
    (hs : 37500 * (N:ℝ)^9 * Real.sqrt (totalMass N A) ≤ 1) :
    1/4 * totalMass N A ≤ (Plan.manuscript m hm N).2.potential p 1 U := by
  have h1 := coercive (Plan.manuscript m hm N).2 hn ha.1 ha.2.2.1 zero_le_one le_rfl
  have h2 := (abs_le.mp (ha.expansion m hm hm' p hu)).1
  have h3 := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.sqrt (totalMass N A)))
  have h4 := Real.sq_sqrt (Linear.totalMass_nonneg N A)
  linarith

end Coordinate
end KSVacuum
