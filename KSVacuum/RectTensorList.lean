import KSVacuum.RectTensorRemainder
import KSVacuum.InteractionOrder

/-!
# The input action list and its entire interpolated classical part
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}
open Mesh Local

abbrev Entries := (j d : ℕ) → Coefficient d

def Admissible (G : Entries) (α C : ℝ) : Prop :=
  ∀ j d, Listed j d → (j,d) ≠ (0,2) → Controlled (G j d) α C

def term (F : Coefficient d) (V : Edge N M T → GroupQ) :=
  ∑ x : Vert N M T, evaluate F (root x) V

def higher (G : Entries) (V : Edge N M T → GroupQ) :=
  ∑ d ∈ Finset.Icc 3 10, term (G 0 d) V

def classicalEnergy (D : Responses g f c) (G : Entries) (s : ℝ)
    (V : Edge N M T → GroupQ) :=
  classicalPart D V + s * higher G V

def corrections (G : Entries) (z : ℝ) (V : Edge N M T → GroupQ) :=
  ∑ j ∈ Finset.Icc 1 4, z^(j-1) * ∑ d ∈ Finset.Icc 2 (10-2*j), term (G j d) V

def action (D : Responses g f c) (G : Entries) (z : ℝ) (V : Edge N M T → GroupQ) :=
  z⁻¹ * classicalEnergy D G 1 V + corrections G z V

variable {G : Entries} (b : Admissible G α C) (p : 0 < α)
include h b p

theorem higher_limit :
    Tendsto (fun t : ℝ => t⁻¹^2 * higher G (U t)) (𝓝[≠] 0) (𝓝 0) := by
  simp only [higher,Finset.mul_sum]
  have r (d : ℕ) (e : d ∈ Finset.Icc 3 10) :
      Tendsto (fun t : ℝ => t⁻¹^2 * term (G 0 d) (U t)) (𝓝[≠] 0) (𝓝 0) := by
    obtain ⟨u,y⟩ := Finset.mem_Icc.mp e
    exact (b 0 d (by unfold Listed; omega) (by simp; omega)).vanish_total h p u
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 3 10) r

theorem energy_limit (w : Assignment D γ J K) (a : 0 < γ) (s : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹^2 * classicalEnergy D G s (U t))
      (𝓝[≠] 0) (𝓝 (leading D A)) := by
  simp only [classicalEnergy,mul_add,mul_left_comm (_⁻¹^2) s]
  simpa only [mul_zero,add_zero] using
    (classical_limit h w a).add ((higher_limit h b p).const_mul s)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
