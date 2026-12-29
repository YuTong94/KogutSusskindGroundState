import KSVacuum.RectFiberIntegral

/-!
# Explicit inverse using the block and free coordinates, with the internal gauges retained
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

def inverseData (U : Edge N M T → GroupQ) :=
  let B := P.block U
  let r := P.separate U
  (r.1,B,ArrayChart.read (Z B) r.2.2)

theorem fiber_separate (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :
    P.separate (P.fiber H L A Z z) = (H,P.chartLink L A Z z) := P.separate.apply_symm_apply _

theorem fiber_residual (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :
    (P.chartLink L A Z z).2 = put (Z z.1) z.2 := rfl

theorem inverse_fiber (u : LinkBox d) (h : P.Admissible L A Z d T₀)
    {z : (Edge n m l → GroupQ) × (P.Residual → Color)} (e : z ∈ T₀) :
    P.inverseData Z (P.fiber H L A Z z) = (H,z) := by
  simp only [inverseData,P.fiber_block H L A Z h e,fiber_separate,fiber_residual,
    read_put u _ _ (h.1 z e)]

theorem branch_mem (U : Edge N M T → GroupQ) :
    U ∈ P.branch L A Z T₀ ↔ ∃ H z, z ∈ T₀ ∧ P.fiber H L A Z z = U := by
  change P.separate U ∈ univ ×ˢ (P.chartLink L A Z '' T₀) ↔ _
  constructor
  · rintro ⟨_,z,e,t⟩
    refine ⟨(P.separate U).1,z,e,P.separate.injective ?_⟩
    rw [fiber_separate,t]
  rintro ⟨H,z,e,rfl⟩
  rw [fiber_separate]
  exact ⟨mem_univ _,z,e,rfl⟩

theorem fiber_inverse (u : LinkBox d) (h : P.Admissible L A Z d T₀)
    {U : Edge N M T → GroupQ} (e : U ∈ P.branch L A Z T₀) :
    (P.inverseData Z U).2 ∈ T₀ ∧
    P.fiber (P.inverseData Z U).1 L A Z (P.inverseData Z U).2 = U := by
  obtain ⟨H,z,v,rfl⟩ := (P.branch_mem L A Z U).mp e
  rw [P.inverse_fiber H L A Z u h v]
  exact ⟨v,rfl⟩

end KSVacuum.Haar.Forest.Rect.Mesh
