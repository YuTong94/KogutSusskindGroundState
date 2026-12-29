import KSVacuum.CoverKernelReflectMerge
import KSVacuum.RectWordGaps

/-!
# Retained planes and the ordered temporal word between them
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M R T : ℕ} (k : ℕ) (U : Edge N M R → GroupQ)

def thread (U : Edge N M R → GroupQ) (j k : ℕ) : Frames N M :=
  fun x => walk U (point x (↑j)) 2 k

theorem thread_join (j d : ℕ) :
    thread U j (k+d) = thread U j k * thread U (j+k) d := by
  funext x
  rw [Pi.mul_apply,thread,thread,thread,Nat.cast_add,← walk_join,move_t,Int.cast_natCast,
    Nat.cast_add]
  rfl

def thin (T k : ℕ) (U : Edge N M R → GroupQ) : Edge N M T → GroupQ :=
  (shots N M T).symm fun t => (plane U (↑(t.val*k)),thread U (t.val*k) k)

theorem thin_shots : shots N M T (thin T k U) =
    fun t => (plane U (↑(t.val*k)),thread U (t.val*k) k) :=
  MeasurableEquiv.apply_symm_apply _ _

theorem thin_one [NeZero T] : (@thin N M T T 1) = id := by
  funext A
  apply (shots N M T).injective
  rw [thin_shots]
  funext t
  simp only [mul_one,ZMod.natCast_zmod_val]
  refine Prod.ext rfl ?_
  funext x
  change walk A (point x (↑t.val)) 2 (↑(1:ℕ)) = A (point x t,2)
  rw [ZMod.natCast_zmod_val,Nat.cast_one,walk_one]

theorem thin_double [NeZero T] :
    thin T (2*k) U = merge (thin (T*2) k U) := by
  apply (shots N M T).injective
  rw [thin_shots,merge,MeasurableEquiv.apply_symm_apply,thin_shots]
  funext t
  simp only [splitTrace,fuse,pairTime,even_value,odd_value,← Nat.mul_assoc,Nat.add_mul,one_mul]
  rw [two_mul k,thread_join]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
