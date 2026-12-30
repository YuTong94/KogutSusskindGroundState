import KSVacuum.WeakGaussianGram
import KSVacuum.WeakGaussianInverse

/-!
# Decomposing a complete circle of angular variables before translating time links
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

def history (n : ℕ) (hx : 0 < x) :
    Coordinates.Space hn (Fin n) ≃ᵐ (Fin n → Mesh.Vector N) × (Fin n → Gauge hn) :=
  (separated hn n).trans ((freeCoords hn r n hx).prodCongr
    (MeasurableEquiv.refl (Fin n → Gauge hn)))

theorem history_volume (n : ℕ) (hx : 0 < x) :
    MeasurePreserving (history hn r n hx) volume
      (ENNReal.ofReal (treeJacobian hn r x ^ n) • (volume.prod volume)) := by
  rw [← Measure.prod_smul_left]
  exact ((freeCoords_volume hn r n hx).prod (MeasurePreserving.id volume)).comp
    (separated_volume hn n)

theorem history_spatial (hx : 0 < x) (z : Coordinates.Space hn (Fin n)) (i : Fin n) :
    spatial hn z i = Linear.treeMap hn (Y hn r x ((history hn r n hx z).1 i)) :=
  (spatial_separated hn z i).trans
    (freeCoords_spatial hn r hx (separated hn n z).1 i)

theorem history_temporal (hx : 0 < x) (z : Coordinates.Space hn (Fin n)) (i : Fin n) :
    temporal hn z i = based hn ((history hn r n hx z).2 i) :=
  temporal_separated hn z i

theorem longitudinal (n : ℕ) (a : ℝ) :
    mass (fun u : Fin n → Gauge hn => ∑ i, gaugeEnergy hn a (u i)) =
      mass (gaugeEnergy hn a) ^ n := by
  unfold mass
  simp only [← Finset.sum_neg_distrib,Real.exp_sum]
  simpa only [Fintype.card_fin] using
    integral_fintype_prod_volume_eq_pow (ι := Fin n) (fun v => exp (-gaugeEnergy hn a v))

end KSVacuum.Weak.Gaussian
