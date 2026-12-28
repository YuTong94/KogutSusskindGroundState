import KSVacuum.SlabSpatialRate
import KSVacuum.TemporalDecay

/-!
# The spatial estimate after a finite time Fourier inversion
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ}

def Weighting.operator (w : Weighting N m) : System N m →ₗ[ℂ] System N m where
  toFun := w.up
  map_add' x y := by simp [Weighting.up, Prod.mk_add_mk]
  map_smul' z x := by simp [Weighting.up, Prod.smul_mk]

theorem system_norm_le (u : System N m) : ‖u‖ ≤ size k D c t u := by
  obtain ⟨a,b,q,_⟩ := bound_parts (k := k) (D := D) (c := c) (t := t) u
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le a (max_le b q)

theorem forceSize_le (u : System N m) : forceSize u ≤ 3*‖u‖ := by
  rw [Prod.norm_def,Prod.norm_def,forceSize]
  generalize ‖u.1‖ = x
  generalize ‖u.2.1‖ = y
  generalize ‖u.2.2‖ = z
  linarith [le_max_left x (max y z),(le_max_left y z).trans (le_max_right x _),
    (le_max_right y z).trans (le_max_right x _)]

theorem weighted_coefficient (w : Weighting N m) (σ : ℝ) (d : Fin T)
    (u : ℝ → System N m) {R : ℝ} (h : ∀ τ, ‖w.up (u τ)‖ ≤ R) :
    ‖w.up (coefficient σ d u)‖ ≤ R := by
  have b := coefficient_estimate σ d (fun τ => w.operator (u τ)) (fun _ => 0) R
    (by simpa only [sub_zero] using! h)
  simp only [coefficient,smul_zero, sum_const_zero, sub_zero] at b
  change ‖w.operator _‖ ≤ _
  rw [coefficient,map_smul,map_sum]
  simp_rw [map_smul]
  exact b

include h p' in
theorem spatial_time (hc : 0 < c) (e : scale c ≤ B) (z : ZMod N × ZMod N)
    (b : System N m) (σ : ℝ) (d : Fin T) :
    let w := weights g f (spatialRate B) z m
    ‖w.up (coefficient σ d (solution h p' hc e b))‖ ≤
      6*inverseBound B * forceSize (w.up b) :=
  weighted_coefficient _ σ d _ fun τ => system_norm_le _ |>.trans
    (spatial_inverse h p' (parameters hc e τ) z b)

end KSVacuum.Uneven.Slab
