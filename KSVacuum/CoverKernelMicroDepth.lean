import KSVacuum.CoverKernelMicroTransfer
import KSVacuum.RootedJetGridRanges
import KSVacuum.VarianceSymmetryReady

/-!
# Microscopic logarithmic depth from the two physical length lower bounds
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
open Hessian.Cover

variable {η₀ y a : ℝ} {N M T : ℕ}

def DepthOK (η₀ y a : ℝ) : Prop :=
  ∀ n : ℕ, 2*y ≤ n*a → 2*(treeDepth η₀ a + 1) < n

theorem DepthOK.fits (v : DepthOK η₀ y a)
    (p : 2*y ≤ N*a) (q : 2*y ≤ M*a) (t : 2*y ≤ T*a) :
    FitsWindow N M T (treeDepth η₀ a) :=
  ⟨v _ p,v _ q,v _ t⟩

def depthFactor (η₀ : ℝ) := 2*(5/η₀+12)

theorem depthFactor_pos (p : 0 < η₀) : 0 < depthFactor η₀ := by
  unfold depthFactor
  positivity

theorem sufficient_length (p : 0 < η₀) (d : 0 < y) (pa : 0 < a) (l : 1 ≤ Weak.R a)
    (w : ∀ b : ℝ, 2*y/a ≤ b → exp (-((depthFactor η₀)⁻¹/2)*b) ≤ a^1) :
    DepthOK η₀ y a := by
  intro n e
  have u := (div_le_iff₀ pa).mpr e
  have h := logarithmic_room (depthFactor_pos p) ((div_pos (mul_pos two_pos d) pa).trans_le u)
    (w n u)
  have v := logBox_size p l
  unfold depthFactor at h
  have g : (2:ℝ)*((logBox η₀ a:ℝ)+10+1) < n := by linarith only [h,v,l]
  unfold treeDepth
  exact_mod_cast g

theorem depth_fixed (p : 0 < η₀) (d : 0 < y) :
    Weak.small (DepthOK η₀ y) := by
  apply ((fixed_rate (inv_pos.mpr (depthFactor_pos p)) (mul_pos two_pos d) 1).and
    (Weak.log_large 0)).mono
  exact fun _ pa _ h => sufficient_length p d pa ((le_max_left ..).trans h.2) h.1

theorem depth_shrinking (p : 0 < η₀) (d : 0 < y) :
    Weak.small (fun x => ∀ a, 0 < a → a ≤ x/Weak.R x^2 → DepthOK η₀ (y*x) a) := by
  apply ((weak_rate (inv_pos.mpr (depthFactor_pos p)) (mul_pos two_pos d) 1).and
    (Weak.log_large 0)).mono
  rintro x px _ ⟨h,l⟩ a pa b
  have g := (le_max_left ..).trans l
  have v := b.trans (spacing_le_size x g px)
  have m : 1 ≤ Weak.R a :=
    g.trans (log_le_log (one_div_pos.mpr px) (one_div_le_one_div_of_le pa v))
  apply sufficient_length p (mul_pos d px) pa m
  intro z e
  exact h a z pa b (by rw [← mul_div_assoc, mul_assoc]; exact e)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
