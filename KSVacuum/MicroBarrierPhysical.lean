import KSVacuum.MicroBarrierDrift
import KSVacuum.MicroBarrierEnergy
import KSVacuum.MicroBarrierDatum
import KSVacuum.MicroEulerGradientBound
import KSVacuum.MicroEulerInteraction

/-!
# Physical input to the comparison from the quaternion stationarity formulas
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open MicroEuler
variable {N M : ℕ} [NeZero N] [NeZero M] {X Y : State N M}
  {r s c R : ℝ} {b : ℕ → Profile (SpatialEdge N M)}

theorem energy_remainder
    (h : MicroEuler.Near r (actual X) (actual Y) (MicroEuler.uniform N M (s^2)))
    (u : MicroEuler.Short r) (p : 0 < s) :
    Remainder X (fun t => MicroEuler.energy r t X) (2*magneticConstant) s Y := by
  intro e i
  have z := h.sigma_deriv u e i
  have d := (SmoothAt.ambient_of_smooth (G := fun x : Point (SpatialEdge N M) =>
      MicroEuler.principal r x.1 (actual X) x.2) (s := s) (Y := Y)
      (energy_ambient h p)).toRegularAt.along e i
  have w : grad e i (fun t => MicroEuler.energy r t X) s Y - diff e i (sigma X) Y/s =
      MicroEuler.angular e i (MicroEuler.excess r s X) Y := by
    change _ - deriv (fun t => MicroEuler.sigma X (turnAt e i t Y)) 0 / s = _
    rw [z.deriv]
    exact (d.sub (z.div_const s)).deriv.symm
  rw [w,← sqrt_sq_eq_abs]
  exact (sqrt_le_sqrt (single_le_sum (s := (univ : Finset (Fin 3)))
    (f := fun j => (MicroEuler.angular e j (MicroEuler.excess r s X) Y)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))).trans (h.excess_bound u p e)

theorem energy_datum (u : MicroEuler.Short r) (hc : 0 < c)
    (h : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls X R,
      MicroEuler.Near r (actual X) (actual Y) (MicroEuler.uniform N M (s^2)))
    (bounds : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ Y ∈ balls X R,
      ∀ j : ℕ, j ≤ 3 → |b j s Y| ≤ C)
    (zero : ∀ j : ℕ, j ≤ 3 →
      Tendsto (Function.uncurry (b j)) (𝓝[>] 0 ×ˢ 𝓝 X) (𝓝 0)) :
    Datum X R (fun s => MicroEuler.energy r s X) b := by
  refine ⟨⟨8*(N:ℝ)*M,?_⟩,bounds,zero⟩
  filter_upwards [Ioo_mem_nhdsGT hc] with s hs
  exact fun Y hy => (h s ⟨hs.1,hs.2.le⟩ Y hy).excess_size u hs.1

end Barrier

end KSVacuum.Physical.PW.Micro
