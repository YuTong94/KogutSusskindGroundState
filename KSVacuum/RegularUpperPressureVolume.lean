import KSVacuum.RegularUpperPressureRun
import KSVacuum.CoverKernelRunPressure

/-!
# Straight-grid volume and the common scalar per unit volume
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open scoped ENNReal
variable {N q l m n j i : ℕ}
namespace RunPlan
variable {N' q' l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N' q' l' m n j)
variable [NeZero N] [NeZero N'] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A ρ ρ' ξ : ℝ}

def boxVolume (q l : ℕ) (c z : ℝ) := (q*z)^2 * (c*z*l)

include hc in
theorem boxVolume_pos (h : 0 < q) (e : 0 < l) (z : 0 < ξ) : 0 < boxVolume q l c ξ := by
  unfold boxVolume
  positivity

theorem terminal_volume (z : ℝ) :
    boxVolume q l c z = ((a.run hc sf r₀ small).level (j+1)).sites * (c*z^3) := by
  rw [boxVolume,a.retained_sites,Nat.sub_self,pow_zero]
  ring

theorem initial_volume (x : N = q*m^j*n) (z : ℝ) :
    boxVolume q l c (spacing m n z (j+1)) =
      ((a.run hc sf r₀ small).level 0).sites * (c*z^3) := by
  rw [boxVolume,spacing,a.uniform_sites hc sf r₀ small x]
  ring

def boxCenter (α A : ℝ) (G : Entries) (ξ R : ℝ) :=
  (a.run hc sf r₀ small).leadingScalar α A G (spacing m n ξ)
    (R * ((a.run hc sf r₀ small).level 0).sites) / boxVolume q l c (spacing m n ξ (j+1))

theorem center_eval (x : N = q*m^j*n) (α A : ℝ) (G : Entries) (R : ℝ) :
    a.boxCenter hc sf r₀ small α A G ξ R =
      (R + (∑ i ∈ range (j+1), (a.run hc sf r₀ small).scalars α A G (spacing m n ξ) i) /
        ((a.run hc sf r₀ small).level 0).sites) / (c*ξ^3) := by
  have d := ((a.run hc sf r₀ small).level 0).sites_pos
  rw [boxCenter,GridRun.leadingScalar,a.initial_volume hc sf r₀ small x,← div_div,
    add_div,mul_div_cancel_right₀ _ d.ne']

theorem common_center (x : N = q*m^j*n) (y : N' = q'*m^j*n)
    (u : (a.run hc sf r₀ small).WithMoments G α A ρ (spacing m n ξ))
    (v : (b.run hc sf r₀ small).WithMoments G α A ρ' (spacing m n ξ)) (R : ℝ) :
    a.boxCenter hc sf r₀ small α A G ξ R = b.boxCenter hc sf r₀ small α A G ξ R := by
  rw [a.center_eval hc sf r₀ small x,b.center_eval hc sf r₀ small y,
    a.uniform_sum b hc sf r₀ small u.iterates v.iterates u.power u.initial
      (u.ready _ le_rfl).1 x y le_rfl]

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
