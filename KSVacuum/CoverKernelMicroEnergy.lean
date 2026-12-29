import KSVacuum.MicroQuadraticRoot
import KSVacuum.RegularUpperSlice
import KSVacuum.RectMarginRound
import KSVacuum.MicroHeatMetric

/-!
# Spacetime rooting of the classical action in temporal gauge
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c a R S C H ρ : ℝ}

/-- Assign an interval's kinetic and magnetic terms to their starting site. -/
def energyAt (r c : ℝ) (U : Edge N M T → GroupQ) (x : Vert N M T) :=
  MicroEuler.rootEnergy r c (plane U x.2.2) (back U x.2.2) (x.1,x.2.1)

theorem sum_spacetime (f : Vert N M T → ℝ) :
    ∑ x, f x = ∑ t : ZMod T, ∑ y : SpatialSite N M, f (point y t) := by
  let e : ZMod T × SpatialSite N M ≃ Vert N M T :=
    ⟨fun z => point z.2 z.1,fun x => (x.2.2,x.1,x.2.1),fun _ => rfl,fun _ => rfl⟩
  rw [← e.sum_comp f,Fintype.sum_prod_type]
  rfl

theorem energyAt_sum (r c : ℝ) (U : Edge N M T → GroupQ) :
    ∑ x, energyAt r c U x = ∑ t : ZMod T, MicroEuler.energy r c (plane U t) (back U t) := by
  rw [sum_spacetime]
  exact sum_congr rfl fun t _ => MicroEuler.rootEnergy_sum r c (plane U t) (back U t)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem near_ends {δ : ℝ} {U : Edge N M T → GroupQ} (h : Round U δ) (t : ZMod T)
    (e : SpatialEdge N M) : geodesic (plane U t e) (back U t e) ≤ δ := by
  obtain ⟨x,i⟩ := e
  rw [geodesic_round,plane,back,point_time,mul_inv_rev,inv_inv,← mul_assoc]
  exact h.2 (point x t) (axis i) 2

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
