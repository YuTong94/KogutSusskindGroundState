import KSVacuum.WeakGaussianPlanes
import KSVacuum.WeakGaussianHistory

/-!
# Microscopic insertion on the retained spatial planes
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Oscillator.Mesh Haar
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

open Hodge

/-- The first section of every interval, before taking a spatial block. -/
def observed (p : 0 < K) (z : Coordinates.Space hn (Fin (n*K))) (i : Fin n) : Links :=
  Coordinates.spatial hn z (finProdFinEquiv (i,⟨0,p⟩))

def insertPin (p : 0 < K) (α δ x : ℝ) (F : Coordinates.Space hn (Fin (n*K)) → ℝ)
    (z : Coordinates.Space hn (Fin (n*K))) :=
  F z + linearPin r α δ x (observed hn (n := n) p z)

theorem pinOne (hx : 0 < x) (y : Mesh.Vector N) :
    pinMass r (Linear.treeMap hn (Y hn r x y)) = 2*x*P hn r y := by
  simp only [pinMass,Linear.B_treeMap,Y,map_smul,Linear.B_smul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx.le,P,potential]
  ring

theorem pin_history (hx : 0 < x) (p : 0 < K)
    (z : Coordinates.Space hn (Fin (n*K))) (α δ : ℝ) :
    linearPin r α δ x (observed hn (n := n) p z) =
      α*δ*∑ i : Fin n, P hn r (retained (history hn r (n*K) hx z).1 i p) := by
  have e (i : Fin n) : pinMass r (observed hn p z i) =
      2*x*P hn r (retained (history hn r (n*K) hx z).1 i p) := by
    rw [observed,history_spatial hn r hx,pinOne hn r hx]
    rfl
  simp only [linearPin,e,← Finset.mul_sum]
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

end KSVacuum.Weak.Gaussian
