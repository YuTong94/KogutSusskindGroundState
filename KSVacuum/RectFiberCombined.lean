import KSVacuum.RectFiberJoint

/-!
# Both substitutions in their triangular order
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

def chartLink (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :=
  P.insertReserved L A (expand Z z)

def density (d : ℝ) (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :=
  weight d z.2 * ENNReal.ofReal (P.detWeight L A (expand Z z))

def Admissible (d : ℝ) (T₀ : Set ((Edge n m l → GroupQ) × (P.Residual → Color))) :=
  (∀ z ∈ T₀, z.2 ∈ coords d P.Residual) ∧ P.Fits L A (D := expand Z '' T₀)

theorem chart_image :
    P.chartLink L A Z '' T₀ = P.insertReserved L A '' (expand Z '' T₀) :=
  by rw [image_image]; rfl

theorem pair_eq (I J : Type) [Fintype I] [Fintype J] :
    MeasurableEq ((I → GroupQ) × (J → GroupQ)) := by infer_instance

theorem image_meas (u : LinkBox d) (a : Continuous A) (hm : Measurable Z)
    (q : MeasurableSet T₀) (h : P.Admissible L A Z d T₀) :
    MeasurableSet (P.chartLink L A Z '' T₀) := by
  have := pair_eq (Edge n m l) P.Residual
  rw [chart_image]
  exact P.insert_image L A a (expand_image u Z hm q h.1) h.2

theorem both_integral (u : LinkBox d) (a : Continuous A) (hm : Measurable Z)
    (q : MeasurableSet T₀) (h : P.Admissible L A Z d T₀) (f : Measurable F) :
    (∫⁻ v in P.chartLink L A Z '' T₀, F v ∂P.jointLaw) =
      ∫⁻ B, ∫⁻ y in along T₀ B, P.density L A Z d (B,y) * F (P.chartLink L A Z (B,y))
        ∂volume ∂product probability (Edge n m l) := by
  have := pair_eq (Edge n m l) P.Residual
  have hd := expand_image u Z hm q h.1
  rw [chart_image,P.insert_integral L A a hd h.2 f,parentLaw,
    free_substitution u Z hm q h.1 (P.weighted_meas L A a hd h.2 f)]
  simp only [density,weighted,chartLink,mul_assoc]

end KSVacuum.Haar.Forest.Rect.Mesh
