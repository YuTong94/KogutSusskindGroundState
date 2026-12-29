import KSVacuum.RegularUpperChessFamilies

/-!
# Identifying the original single mark and the final reflected array
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

namespace Family

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  {N' M' T' m n l : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T'] [NeZero m] [NeZero n] [NeZero l]
  (X : Family I N a) (Y : Family J M b) (S : Family H T c)
  (A : Shorter N N' a m) (B : Shorter M M' b n) (C : Shorter T T' c l)
  {d s : ℝ} (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem repeated_value {D : Set (Tile a b c)} (e : MeasurableSet D)
    (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1) :
    (sampleLaw N' M' T' d s).real (repeatedEvent A.cut B.cut C.cut D) =
      value (copies A.cut) (copies B.cut) (copies C.cut) d s (D.indicator fun _ => 1) /
        Z N' M' T' d s := by
  rw [repeatedEvent,occurs_probability _ _ _ p q h (copies_measurable e),indicators_copies,
    ← oriented_replica]
  rfl

theorem single_event (hx : a+1 ≤ N) (hy : b+1 ≤ M) (ht : c+1 ≤ T)
    (x : ZMod N) (y : ZMod M) (t : ZMod T) (D : Set (Tile a b c)) :
    event (single hx x) (single hy y) (single ht t) D = read x y t ⁻¹' D := by
  ext U
  exact ⟨fun e => e ((),(),()),fun e _ => e⟩

end Family
end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
