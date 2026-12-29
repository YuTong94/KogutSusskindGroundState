import KSVacuum.EllipticCoverEnergyFlowVanishing

/-!
# A dominated cutoff argument for unbounded gradients on the full lattice
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable (J : Finset Index) (F : Coeff)
variable (W : Energy.Lattice → ℂ) (I : Finset Energy.Lattice)

theorem cutoff_limit (j : Index) :
    ∀ᶠ I : Finset Energy.Lattice in atTop, gradient (cutoff I W) j = gradient W j := by
  filter_upwards [eventually_ge_atTop ({origin j,tip j} : Finset Energy.Lattice)] with I h
  simp [gradient,cutoff,show origin j ∈ I from h (by simp),show tip j ∈ I from h (by simp)]

theorem cutoff_norm (s : Energy.Lattice) : ‖cutoff I W s‖ ≤ ‖W s‖ := by
  unfold cutoff
  split <;> simp

def Controlled (v : Energy.Lattice) (γ : ℝ) (W : Energy.Lattice → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖W (tip j)‖ + ‖W (origin j)‖ ≤ C * exp (γ * rootDist v j)

theorem Localized.limit {γ C : ℝ} {M : Matrix Index Index ℂ} (l : Localized v γ C M)
    (p : 0 < γ) (u : Controlled v γ W) (i : Index)
    (h : ∀ I, ∑ j ∈ incident I, gradient (cutoff I W) j * M i j = 0) :
    HasSum (fun j => gradient W j * M i j) 0 := by
  obtain ⟨H,a,b⟩ := u
  let B (j : Index) := H * weightedEntries v γ M (i,j)
  have s : Summable B :=
    (l.1.comp_injective (show Function.Injective (fun j => (i,j)) from
      fun _ _ r => congrArg Prod.snd r)).mul_left H
  have d (j : Index) : (‖W (tip j)‖ + ‖W (origin j)‖) * ‖M i j‖ ≤ B j := by
    unfold B weightedEntries
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((b j).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right ..) p.le)) a)) (norm_nonneg _)
  have r : Summable (fun j => gradient W j * M i j) := by
    apply Summable.of_norm_bounded s
    intro j
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le ..) (norm_nonneg _)).trans (d j)
  let f (I) (j : Index) := gradient (cutoff I W) j * M i j
  have zero (I : Finset Energy.Lattice) : (∑' j, f I j) = 0 := by
    rw [tsum_eq_sum (s := incident I) (fun j l => ?_)]
    · exact h I
    have t := congrFun (gradient_trunc W I) j
    simp only [trunc,ite_eq_right l] at t
    exact (congrArg (· * M i j) t.symm).trans (zero_mul _)
  have t : Tendsto (fun I => ∑' j, f I j) atTop (𝓝 (∑' j, gradient W j * M i j)) := by
    apply tendsto_tsum_of_dominated_convergence s
    · intro j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_limit W j] with I b
      simp only [f,b]
    exact Eventually.of_forall fun I j => by
      unfold f
      rw [norm_mul]
      apply le_trans _ (d j)
      exact mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans
        (add_le_add (cutoff_norm W I _) (cutoff_norm W I _))) (norm_nonneg _)
  simp_rw [zero] at t
  exact (tendsto_nhds_unique t tendsto_const_nhds) ▸ r.hasSum

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
