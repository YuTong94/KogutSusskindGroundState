import KSVacuum.CoverKernelMicroJets
import KSVacuum.MicroQuadraticPhysical
import KSVacuum.RectHomotopyFlat
import KSVacuum.RectHomotopyWindow
import KSVacuum.RectJetLine

/-!
# Identification of the classical Hessian on the lifted angle box
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms Perturbed.Variance.Roots
open Exhaustion hiding origin

variable {N M T N' M' T' j d L : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T']
  {r c R δ μ E ν D : ℝ} {K : ℕ → ℕ → ℝ}

variable {B β : ℝ} (s : MicroEuler.Short r) (p : 0 < c) (u : c < r)
  (sf : scale c ≤ B) (w : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (Y : Responses identityAxis identityAxis c) (x : Vert N M T)
include s p u sf w small

theorem scaled_energy (Z : Edge N M T → Color) :
    Tendsto (fun t : ℝ => t⁻¹^2 * chart N M T r c 0 (root x) (t • Z))
      (𝓝[≠] 0) (𝓝 (childQuadratic Y (imaginary Z) x)) := by
  have e (t : ℝ) : shiftedParent 1 (t • Z) = exponential Z t := by
    funext i
    simp [shiftedParent,Linearized.exponential]
  simp only [chart,root_projects,rootOrder,e]
  exact energyAt_quadratic (exponential_tangent Z) s p u sf w small Y x

include Y in
theorem flat_energy : chart N M T r c 0 (root x) 0 = 0 := by
  have a := scaled_energy s p u sf w small Y x 0
  simp only [smul_zero] at a
  have b : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have d := (b.pow 2).mul a
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at d
  refine tendsto_nhds_unique tendsto_const_nhds (d.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have q : t ≠ 0 := ht
  field_simp

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

theorem hessian (Z : Edge N M T → Color) :
    iteratedFDeriv ℝ 2 (chart N M T r c 0 (root x)) 0 (fun _ => Z) =
      2 * childQuadratic Y (imaginary Z) x := by
  have j := h.influence (N := N) (M := M) (T := T) (by decide : 0 ≤ 4) (root x)
  have g := j.smooth 0 (by rw [norm_zero]; exact j.radius.le) 2
  have a := flat_energy s p u sf w small Y x
  have d := scaled_energy s p u sf w small Y x Z
  have v := has_zero_slope (f := fun t : ℝ => chart N M T r c 0 (root x) (t • Z))
    (by rwa [zero_smul]) d
  rw [iteratedFDeriv_two_apply]
  exact (Jets.hessian_limit g Z a v d).2

theorem quadratic (fit : FitsWindow N M T L) (V : Edge N M T → GroupQ) :
    |evaluate (jets N M T r c L 0 2) (root x) V - rootQuadratic Y (root x) V| ≤
      quadraticCost (matrixPrice B β) * exp (-rateOf β * L) := by
  have a := Y.assignment (complete_unit p sf w small) p sf w testable_unit
  have b : 0 < rateOf β := half_pos (half_pos (half_pos w.pos))
  rw [jets,treeJet_evaluate,h.hessian s p u sf w small Y x,
    show ((2:ℕ).factorial:ℝ) = 2 by norm_num, mul_div_cancel_left₀ _ two_ne_zero]
  exact window_quadratic V a b fit x

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
