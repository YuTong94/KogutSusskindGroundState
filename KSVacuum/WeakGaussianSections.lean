import KSVacuum.WeakGaussianCoordinates
import KSVacuum.WeakGaussianFlatten
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Disintegration of the tree and time-root real coordinates
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

open Initialization

def asVector (I : Type) [Fintype I] : (I → ℝ) ≃ᵐ EuclideanSpace ℝ I where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (PiLp.volume_preserving_toLp I).measurable
  measurable_invFun := (PiLp.volume_preserving_ofLp I).measurable

abbrev Places (hn : 0 < N) (n : ℕ) :=
  (Fin n × Label N) ⊕ (Fin n × Coordinates.Time hn × Fin 3)

def places (n : ℕ) : Places hn n ≃ Fin n × Slot hn × Fin 3 where
  toFun
    | .inl (i,e,a) => (i,.inl e,a)
    | .inr (i,v,a) => (i,.inr v,a)
  invFun
    | (i,.inl e,a) => .inl (i,e,a)
    | (i,.inr v,a) => .inr (i,v,a)
  left_inv := by rintro (⟨i,e,a⟩|⟨i,v,a⟩) <;> rfl
  right_inv := by rintro ⟨i,e|v,a⟩ <;> rfl

abbrev Separated (hn : 0 < N) (n : ℕ) := (Fin n → Residual N) × (Fin n → Gauge hn)

def separated (n : ℕ) : Coordinates.Space hn (Fin n) ≃ᵐ Separated hn n :=
  (asVector (Fin n × Slot hn × Fin 3)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (places hn n)).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Places hn n => ℝ)).trans
        (((MeasurableEquiv.curry (Fin n) (Label N) ℝ).trans
          (MeasurableEquiv.piCongrRight fun _ : Fin n => asVector (Label N))).prodCongr
          (MeasurableEquiv.curry (Fin n) (Coordinates.Time hn × Fin 3) ℝ))))

theorem separated_volume (n : ℕ) :
    MeasurePreserving (separated hn n) volume
      ((volume : Measure (Fin n → Residual N)).prod (volume : Measure (Fin n → Gauge hn))) := by
  have a := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (places hn n)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (places hn n))
  have b := (measurePreserving_sumPiEquivProdPi (X := fun _ : Places hn n => ℝ)
    (fun _ => volume)).comp (a.comp (PiLp.volume_preserving_ofLp (Fin n × Slot hn × Fin 3)))
  have c := (measurePreserving_pi _ _ (fun _ : Fin n =>
    PiLp.volume_preserving_toLp (Label N))).comp (curry_volume (Fin n) (Label N) ℝ)
  exact (c.prod (curry_volume (Fin n) (Coordinates.Time hn × Fin 3) ℝ)).comp b

theorem spatial_separated (z : Coordinates.Space hn (Fin n)) (i : Fin n) :
    Coordinates.spatial hn z i = unpack hn ((separated hn n z).1 i) := rfl

theorem temporal_separated (z : Coordinates.Space hn (Fin n)) (i : Fin n) :
    Coordinates.temporal hn z i = based hn ((separated hn n z).2 i) := rfl

end KSVacuum.Weak.Gaussian
