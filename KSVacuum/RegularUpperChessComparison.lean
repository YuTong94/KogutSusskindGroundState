import KSVacuum.RegularUpperChessCorrection
import KSVacuum.RegularUpperChessEndpoints
import KSVacuum.RegularUpperChessShorter

/-!
# The unequal-period array estimate under the sampled physical probability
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

variable {D : PeriodBand} {E V P : ℝ} {F : Set (Tile a b c)}
  (d₀ : D.Oscillates d s E) (u : D.Fits N M T) (v : D.Fits N' M' T')
  (j : physicalVolume N M T d s ≤ V) (e : MeasurableSet F)
  (g : (sampleLaw N' M' T' d s).real (repeatedEvent A.cut B.cut C.cut F) ≤
    P ^ ((2*m)*(2*n)*(2*l)))
include p q h d₀ u v j e g

theorem marked :
    RepeatedArray.Marked ((sampleLaw N M T d s).real (event X Y S F)) P (V*E)
      (Fintype.card I * Fintype.card J * Fintype.card H) := by
  have b := BoundedMark.of_indicator e
  rw [repeated_value A B C e p q h] at g
  rw [probability X Y S p q h e]
  exact corrected X Y S A B C p q h d₀ u v j b g
    (shrinkX X Y S A p q h b)
    (shrinkY (copies A.cut) Y S B p q h b)
    (shrinkT (copies A.cut) (copies B.cut) S C p q h b)

theorem array_estimate (a₀ : 0 ≤ V*E) (p₀ : 0 ≤ P)
    [Nonempty I] [Nonempty J] [Nonempty H] :
    (sampleLaw N M T d s).real (event X Y S F) ≤
      (exp (14*(V*E)) * P) ^ (Fintype.card I * Fintype.card J * Fintype.card H) :=
  (marked X Y S A B C p q h d₀ u v j e g).bound a₀ p₀ (by positivity)

theorem one (hx : a+1 ≤ N) (hy : b+1 ≤ M) (ht : c+1 ≤ T)
    (x : ZMod N) (y : ZMod M) (t : ZMod T) :
    RepeatedArray.Marked ((sampleLaw N M T d s).real (read x y t ⁻¹' F)) P (V*E) 1 := by
  simpa only [single_event,Fintype.card_unit,one_mul] using
    marked (single hx x) (single hy y) (single ht t) A B C p q h d₀ u v j e g

end Family
end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
