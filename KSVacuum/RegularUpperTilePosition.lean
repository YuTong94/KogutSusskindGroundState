import KSVacuum.RegularUpperTileFill
import KSVacuum.RegularUpperTileAxis

/-!
# Comparing the signed coordinates of longitudinal and transverse links
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def first (r : Bool) (x : ZMod N) := if r then x-1 else x

theorem first_int (r : Bool) (x : ℤ) :
    first (N := N) r ↑x = ↑(if r then x-1 else x) := by
  cases r <;> simp [first]

theorem longitudinal (r : Bool) (o : ℤ) {x : ℤ} (p : 1 ≤ x) (q : x ≤ a) :
    (o:ZMod N) + ↑(turn r (index a x)).val =
      first (N := N) r ↑((Axis.start o a r).pos x) := by
  rw [first_int,← Int.cast_natCast,← Int.cast_add,turn_value r (by omega) q]
  congr 1
  cases r <;> simp only [Axis.forward,Axis.backward,Bool.false_eq_true,↓reduceIte]
  omega

theorem transverse (r : Bool) (o : ℤ) {x : ℤ} (p : 1 ≤ x) (q : x ≤ a) :
    (o:ZMod N) + ↑(turn r (index (a+1) x)).val =
      ↑((Axis.start o a r).pos x) := by
  rw [← Int.cast_natCast,← Int.cast_add,turn_value r (by omega) (by omega : x ≤ (↑(a+1:ℕ):ℤ))]
  congr 1
  cases r <;> simp only [Axis.forward,Axis.backward,Nat.cast_add,Nat.cast_one,
    Bool.false_eq_true,↓reduceIte]
  omega

variable (U : Edge N M T → GroupQ) (v : Vert N M T) (r : Bool)

theorem outgoingX :
    outgoingValue U v (0,r) = inverseIf r (U ((first r v.1,v.2.1,v.2.2),0)) := by
  cases r
  · rfl
  change (U (v-step 0,0))⁻¹ = (U ((v.1-1,v.2.1,v.2.2),0))⁻¹
  congr 3
  ext <;> simp [step]

theorem outgoingY :
    outgoingValue U v (1,r) = inverseIf r (U ((v.1,first r v.2.1,v.2.2),1)) := by
  cases r
  · rfl
  change (U (v-step 1,1))⁻¹ = (U ((v.1,v.2.1-1,v.2.2),1))⁻¹
  congr 3
  ext <;> simp [step]

theorem outgoingT :
    outgoingValue U v (2,r) = inverseIf r (U ((v.1,v.2.1,first r v.2.2),2)) := by
  cases r
  · rfl
  change (U (v-step 2,2))⁻¹ = (U ((v.1,v.2.1,v.2.2-1),2))⁻¹
  congr 3
  ext <;> simp [step]

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
