import KSVacuum.WeakGaussianObserve

/-!
# The pin observable on an arbitrary retained clock
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian

open Fin.CommRing
variable {N M T : ℕ} (hn : 0 < N) (r : Plan N M)

/-- One spatial observation at the beginning of each interval of length K. -/
def planePin [NeZero T] (l K : ℕ) (σ δ x : ℝ) (z : Coordinates.Space hn (Fin T)) :=
  linearPin r σ δ x (fun i : Fin l => Coordinates.spatial hn z ((i.val*K:ℕ):Fin T))

theorem sampled_time [NeZero T] {l K : ℕ} (p : T = l*K) (i : Fin l) :
    ((↑(i.val*K):Fin T)).val = i.val*K := by
  have u := NeZero.pos T
  rw [p] at u
  rw [Fin.val_natCast,Nat.mod_eq_of_lt]
  exact p.symm ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.pos_of_mul_pos_left u)

theorem planePin_observed {l K : ℕ} [NeZero (l*K)] (p : 0 < K) (σ δ x : ℝ)
    (z : Coordinates.Space hn (Fin (l*K))) :
    planePin hn r l K σ δ x z = linearPin r σ δ x (observed hn (n := l) p z) := by
  unfold planePin
  apply congrArg (linearPin r σ δ x)
  funext i
  apply congrArg (Coordinates.spatial hn z)
  apply Fin.ext
  rw [sampled_time (T := l*K) (K := K) rfl]
  change i.val * K = 0 + K * i.val
  rw [zero_add,mul_comm]

theorem planePin_one [NeZero T] (σ δ x : ℝ) (z : Coordinates.Space hn (Fin T)) :
    planePin hn r T 1 σ δ x z = linearPin r σ δ x (Coordinates.spatial hn z) := by
  simp only [planePin,mul_one,Fin.cast_val_eq_self]

end KSVacuum.Weak.Gaussian
