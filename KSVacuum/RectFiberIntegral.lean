import KSVacuum.RectFiberGauges

/-!
# The full Haar disintegration on the chosen rectangular branch
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Set
variable (A : (Edge n m l → GroupQ) → P.Slot → GroupQ)
  {S : Set (Edge n m l → GroupQ)}
open Atlas.ArrayChart
open scoped ENNReal
variable {D : Set ((Edge n m l → GroupQ) × (P.Residual → GroupQ))}
variable {F : ((P.Slot → GroupQ) × (P.Residual → GroupQ)) → ℝ≥0∞}
variable {d : ℝ} (Z : (Edge n m l → GroupQ) → P.Residual → GroupQ)
  {T₀ : Set ((Edge n m l → GroupQ) × (P.Residual → Color))}
variable {φ : (Edge N M T → GroupQ) → ℝ≥0∞}

def fiber (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :=
  P.separate.symm (H,P.chartLink L A Z z)

def branch (T₀ : Set ((Edge n m l → GroupQ) × (P.Residual → Color))) :=
  P.release (P.chartLink L A Z '' T₀)

theorem branch_meas (u : LinkBox d) (a : Continuous A) (hm : Measurable Z)
    (q : MeasurableSet T₀) (h : P.Admissible L A Z d T₀) :
    MeasurableSet (P.branch L A Z T₀) :=
  (P.separate_haar probability).measurable
    (MeasurableSet.univ.prod (P.image_meas L A Z u a hm q h))

theorem fiber_block (h : P.Admissible L A Z d T₀)
    {z : (Edge n m l → GroupQ) × (P.Residual → Color)} (e : z ∈ T₀) :
    P.block (P.fiber H L A Z z) = z.1 := by
  have v := h.2 (expand Z z) ⟨z,e,rfl⟩
  simp only [expand] at v
  have t := P.block_reconstruct z.1 (A z.1) (put (Z z.1) z.2) H L v
  simp only [fiber,chartLink,insertReserved,inverseBranch,restored,expand]
  rw [reconstruct,assemble] at t
  exact t

theorem fiber_integral (u : LinkBox d) (a : Continuous A) (hm : Measurable Z)
    (q : MeasurableSet T₀) (h : P.Admissible L A Z d T₀) (f : Measurable φ) :
    (∫⁻ U in P.branch L A Z T₀, φ U ∂product probability (Edge N M T)) =
      ∫⁻ H, ∫⁻ B, ∫⁻ y in along T₀ B, P.density L A Z d (B,y) * φ (P.fiber H L A Z (B,y))
        ∂volume ∂product probability (Edge n m l) ∂product probability P.Internal := by
  rw [branch,P.release_integral (P.image_meas L A Z u a hm q h) f]
  apply lintegral_congr
  intro H
  have t : Measurable (fun v => φ (P.separate.symm (H,v))) :=
    (f.comp P.measurable_restore).comp measurable_prodMk_left
  exact P.both_integral L A Z u a hm q h t

end KSVacuum.Haar.Forest.Rect.Mesh
