import KSVacuum.CoverKernelReflectCuts

/-!
# The retained planes of an equal cut form one congruence class
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {N J w : ℕ} (D : Cut N J (fun _ => w))

theorem constant_nat (k : ℕ) : D.point (↑k) = D.point 0 + ↑(k*(w+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,D.advance,ih,add_assoc,← Nat.cast_add,Nat.succ_mul]

theorem spacing_dvd [NeZero J] (i : ZMod J) :
    (↑(w+1) : ZMod N) ∣ D.point i - D.point 0 := by
  have t := D.constant_nat i.val
  rw [ZMod.natCast_zmod_val] at t
  rw [t,add_sub_cancel_left,Nat.cast_mul]
  exact dvd_mul_left _ _

theorem find_point [NeZero N] (v : ZMod N) (b : (↑(w+1) : ZMod N) ∣ v - D.point 0) :
    ∃ i, D.point i = v := by
  obtain ⟨k,h⟩ := b
  refine ⟨↑k.val,?_⟩
  rw [D.constant_nat,Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm,← h]
  abel

theorem coarser [NeZero J] {b : ℕ} (s : b ∣ w+1) (i : ZMod J) :
    (b : ZMod N) ∣ D.point i - D.point 0 := by
  obtain ⟨k,h⟩ := s
  refine dvd_trans ?_ (D.spacing_dvd i)
  exact ⟨↑k,by rw [h,Nat.cast_mul]⟩

theorem all_multiple [NeZero J] {b : ℕ} (s : b ∣ w+1)
    (o : (b : ZMod N) ∣ D.point 0) (i : ZMod J) :
    (b : ZMod N) ∣ D.point i := by
  simpa only [sub_add_cancel] using dvd_add (D.coarser s i) o

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
