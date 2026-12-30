import KSVacuum.WeakSymbolContinuity
import KSVacuum.WeakSymbolOrbit
import KSVacuum.WeakGaussianImage

/-!
# Testing only ordinary periodic repeats suffices for every twist and every frequency
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab

open Weak.Gaussian.Cells
variable {P I : Type} [Fintype I] {T : ℕ} {α B a : ℝ} {t : Terms P I}

/-- Uniformity is only required on repeats of one reference lattice. -/
def PeriodicBound (H : Kernel I) (T : ℕ) (a : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → T ∣ q → ∀ z : Space I q × Fin 3 → ℝ,
    a * (z ⬝ᵥ z) ≤ z ⬝ᵥ (spatial q 1 H *ᵥ z)

theorem periodic_rotation (p : 0 ≤ α) (u : t.Control α B) (h : 0 < T)
    (b : PeriodicBound t.H T a) (O : Rotation (Fin 3)) (q : ℕ) (e : 0 < q)
    (r : O^(q:ℤ) = 1) (z : Space I 1 × Fin 3 → ℝ) :
    a * (z ⬝ᵥ z) ≤ z ⬝ᵥ (spatial 1 O t.H *ᵥ z) := by
  have k := Nat.mul_pos e h
  have j : O^((q*T:ℕ):ℤ) = 1 := by rw [Nat.cast_mul,_root_.zpow_mul,r,_root_.one_zpow]
  have d := b (q*T) k (dvd_mul_left T q) (orbit _ O z)
  rw [orbit_energy k O z j u p,orbit_norm,mul_left_comm] at d
  exact le_of_mul_le_mul_left d (Nat.cast_pos.mpr k)

theorem periodic_lower (p : 0 < α) (u : t.Control α B) (h : 0 < T)
    (b : PeriodicBound t.H T a) : Lower t.H a := by
  intro θ z
  exact all_rotations (P := fun s => a * (z ⬝ᵥ z) ≤ z ⬝ᵥ (spatial 1 (rotate s) t.H *ᵥ z))
    (isClosed_le continuous_const (continuous_energy p.le (u.localized) z))
    (fun s q e r => periodic_rotation p.le u h b (rotate s) q e r z) θ

theorem periodic_fiber [DecidableEq I] (p : 0 < α) (u : t.Control α B) (h : 0 < T)
    (s : ∀ m, (t.H (-m))ᵀ = t.H m) (d : 0 < a) (b : PeriodicBound t.H T a) :
    Fiber α B a (max a B) (complexKernel t.H) :=
  fiber p u.localized s d (periodic_lower p u h b)

end KSVacuum.CircleLog.Probe
