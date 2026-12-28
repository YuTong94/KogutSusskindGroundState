import KSVacuum.StarRays

/-!
# Averages of the near connector and the displaced straight paths
-/

noncomputable section
open MeasureTheory Finset LinearMap
namespace KSVacuum.QuotientVolume.Star
open Axis
variable {n : ℕ}

theorem near_avg (hn : 0 < n) (u : Six) :
    avg (@nearTerm n u) = connector (n:ℝ)⁻¹ u := by
  have t : avg (fun z : Sample n => turn (u 0) (u 1) z.1) =
      avg (@turn n (u 0) (u 1)) := by
    let : Nonempty (Draw n) := ⟨⟨0,hn⟩,⟨0,hn⟩⟩
    simpa only [mul_one,avg_const] using joint (@turn n (u 0) (u 1)) (fun _ => 1)
  unfold nearTerm
  rw [avg_add,t,joint,z_avg hn,avg_turn hn,avg_turn hn]
  unfold connector
  ring

theorem ray_end (a b : ℝ) (k : ℤ) (h : k = n ∨ k = -(n:ℤ)) (z : Draw n) :
    ray a b (shift z + k) = ray a b k := by
  have : 0 < n := Nat.zero_lt_of_lt z.1.isLt
  unfold shift
  by_cases q : 0 < k
  · simp [ray,q,show 0 < ((z.1.val:ℤ)-z.2.val)+k by omega]
  simp [ray,q,show k < 0 by omega,show ((z.1.val:ℤ)-z.2.val)+k < 0 by omega,
    show ¬0 < ((z.1.val:ℤ)-z.2.val)+k by omega]

def straight (a b : ℝ) (k : ℤ) (z : Draw n) :=
  ray a b k - turn a b z

theorem path_x (u : Six) (k : ℤ) (h : k = n ∨ k = -(n:ℤ)) (z : Sample n) :
    Linear.detour (single u) 0 x k (offset z) =
      nearTerm u z + straight (u 0) (u 1) k z.1 * Z z.2 := by
  rw [Linear.detour,near_connector,far_connector _ _ _ _ h,zero_add,line_single]
  by_cases w : shift z.2 = 0 <;>
    simp [profile,move,offset,w,Z,straight,ray_end _ _ _ h,ray_draw]

theorem path_y (u : Six) (k : ℤ) (h : k = n ∨ k = -(n:ℤ)) (z : Sample n) :
    Linear.detour (single u) 0 y k (offset z) =
      nearTerm u z + Z z.1 * straight (u 2) (u 3) k z.2 := by
  rw [Linear.detour,near_connector,far_connector _ _ _ _ h,zero_add,line_single]
  by_cases w : shift z.1 = 0 <;>
    simp [profile,move,offset,w,Z,straight,ray_end _ _ _ h,ray_draw]

theorem straight_out (hn : 0 < n) (a b : ℝ) (k : ℤ) (h : k = n ∨ k = -(n:ℤ)) :
    avg (@straight n a b k) * (n:ℝ)⁻¹ =
      if 0 < k then pair (n:ℝ)⁻¹ a b else pair (n:ℝ)⁻¹ b a := by
  let : Nonempty (Draw n) := ⟨⟨0,hn⟩,⟨0,hn⟩⟩
  unfold straight
  rw [avg_sub,avg_const,avg_turn hn]
  by_cases q : 0 < k
  · simp [ray,q,pair]
    ring
  simp [ray,q,pair,show k < 0 by omega]
  ring

end KSVacuum.QuotientVolume.Star
