import KSVacuum.ConcreteCutoff
import KSVacuum.PlaquetteWave

/-!
# A plaquette has degree one on each of four different links

All identities hold at every base point, including a periodic seam.
-/

noncomputable section
open Finset
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test Axis

variable {N : ℕ} (hn : 0 < N) (hN : 2 ≤ N)

def southAt (v : Site) : Edge N := (lattice hn v,x)
def eastAt (v : Site) : Edge N := (lattice hn (move v x 1),y)
def westAt (v : Site) : Edge N := (lattice hn v,y)
def northAt (v : Site) : Edge N := (lattice hn (move v y 1),x)

include hN in
theorem residue_step (z : ℤ) : residue hn z ≠ residue hn (z+1) := by
  intro e
  have f := congrArg (fun i : Fin N => (i.val:ℤ)) e
  simp only [residue_cast] at f
  have g := Int.modEq_iff_dvd.mp (show z ≡ z+1 [ZMOD N] from f)
  rw [add_sub_cancel_left] at g
  have k : N ∣ 1 := by exact_mod_cast g
  have := Nat.dvd_one.mp k
  omega

include hN in
theorem step_ne (v : Site) (i : Axis) : lattice hn v ≠ lattice hn (move v i 1) := by
  cases i <;> simp [lattice,move,residue_step hn hN]

include hN in
theorem face_fits (v : Site) (a b c d : ℍ) :
    Fits [(southAt hn v,a),(eastAt hn v,b),(westAt hn v,c),(northAt hn v,d)] 1 := by
  rintro ⟨u,i⟩
  cases i <;> simp [degree,southAt,eastAt,westAt,northAt] <;>
    have := step_ne hn hN v x <;> have := step_ne hn hN v y <;>
    split_ifs <;> grind

theorem expand_product (a b c : ℍ) :
    ⟪c,a*b⟫_ℝ = ∑ i, ⟪frame4 i,a⟫_ℝ * ⟪star (frame4 i)*c,b⟫_ℝ := by
  rw [inner_right,expand4]
  apply sum_congr rfl
  intro i _
  rw [← inner_left,inner_right c _ b,mul_comm]

def pathPair (e f : Edge N) (a : ℍ) :=
  ∑ i, coord e (frame4 i) * coord f (star (frame4 i)*a)

theorem pathPair_eval (e f : Edge N) (a : ℍ) (U : Config N) :
    pathPair e f a U = (⟪a,reprQ (U e) * reprQ (U f)⟫_ℝ:ℂ) := by
  simp [pathPair,coord_eval,expand_product]

def character (v : Site) :=
  ∑ i, pathPair (southAt hn v) (eastAt hn v) (frame4 i) *
    pathPair (westAt hn v) (northAt hn v) (frame4 i)

theorem character_eval (v : Site) (U : Config N) :
    character hn v U = ((plaquette (field hn U) v).re:ℂ) := by
  change _ = (⟪reprQ (U (southAt hn v))*reprQ (U (eastAt hn v)),
    reprQ (U (westAt hn v))*reprQ (U (northAt hn v))⟫_ℝ:ℂ)
  rw [expand4]
  simp only [character,sum_apply,mul_apply,pathPair_eval,Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm (frame4 i) (_ * _)]

include hN in
theorem character_mem (v : Site) : character hn v ∈ cut N 1 := by
  apply Submodule.sum_mem
  intro i _
  rw [pathPair,pathPair,sum_mul]
  apply Submodule.sum_mem
  intro j _
  rw [mul_sum]
  apply Submodule.sum_mem
  intro k _
  simpa only [word,atom,mul_one,mul_assoc] using
    word_mem (face_fits hn hN v (frame4 j) (star (frame4 j)*frame4 i)
      (frame4 k) (star (frame4 k)*frame4 i))

include hN in
theorem face_mem : face hn ∈ cut N 1 := by
  have e : face hn = character hn 0 := ContinuousMap.ext fun U => (character_eval hn 0 U).symm
  rw [e]
  exact character_mem hn hN _

end KSVacuum.Physical.Poly
