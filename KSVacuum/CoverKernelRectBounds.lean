import KSVacuum.CoverKernelRectRun
import KSVacuum.RootedJetGridBothRanges

/-!
# Physical dimensions of the terminal rectangular grid
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {X Y q r l m n j i : ℕ}

namespace RectPlan
open RunPlan

theorem axis_size (P : Partition n X q) : n*q ≤ X ∧ X ≤ (n+1)*q := by
  have h := (patternOf P).distance 0 q
  dsimp only [patternOf] at h
  rw [P.periodic.knot,add_sub_cancel_left] at h
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem length_range (P : Partition n X (q*m^j)) {z : ℝ} (hz : 0 < z) :
    q*spacing m n z (j+1) ≤ X*z ∧ X*z ≤ 2*(q*spacing m n z (j+1)) := by
  have h := axis_size P
  have u : X ≤ 2*(n*(q*m^j)) := by
    rw [← mul_assoc]
    exact h.2.trans (Nat.mul_le_mul_right _ (show n+1 ≤ 2*n by have := P.large; omega))
  have f : (n:ℝ)*(q*(m:ℝ)^j) ≤ X := by exact_mod_cast h.1
  have g : (X:ℝ) ≤ 2*(n*(q*(m:ℝ)^j)) := by exact_mod_cast u
  rw [spacing]
  constructor
  · exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right f hz.le)
  exact le_trans (mul_le_mul_of_nonneg_right g hz.le) (by apply le_of_eq; ring)

variable (a : RectPlan X Y q r l m n j)
variable [NeZero X] [NeZero Y] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem final_length {s y : ℝ} (h : y ≤ q*s) (f : y ≤ r*s) (u : y ≤ l*s) :
    ((a.run hc sf r₀ small).level (j+1)).Length s y := by
  have d := a.terminal_counts hc sf r₀ small
  rw [GridLevel.Length,d.1,d.2.1,d.2.2.1]
  exact ⟨h,f,u⟩

theorem physical_length {z y : ℝ} (p : 0 < z) (h : 2*y ≤ X*z) (f : 2*y ≤ Y*z)
    (u : y ≤ ((l*n*m^j:ℕ):ℝ)*z) :
    ((a.run hc sf r₀ small).level (j+1)).Length (spacing m n z (j+1)) y := by
  refine a.final_length hc sf r₀ small ?_ ?_ (u.trans ?_)
  · linarith only [h,(length_range a.east p).2]
  · linarith only [f,(length_range a.north p).2]
  rw [spacing,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
