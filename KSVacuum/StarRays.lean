import KSVacuum.StarDraw
import KSVacuum.Rows

/-!
# The six-link rule from linear transport on the cover

For a single star each spatial axis separately has a primitive. This handles
negative offsets and reversed outgoing edges without assigning endpoint signs
by convention in the sum.
-/

noncomputable section
open MeasureTheory Finset LinearMap
namespace KSVacuum.QuotientVolume.Star
open Axis
variable {n : ℕ}

def ray (a b : ℝ) (k : ℤ) := if 0 < k then a else if k < 0 then b else 0

def profile (u : Six) (i : Axis) (z : Site) : ℝ :=
  match i with
    | .x => if z.2 = 0 then ray (u 0) (u 1) z.1 else 0
    | .y => if z.1 = 0 then ray (u 2) (u 3) z.2 else 0

def single (u : Six) : Cochain ℝ := fun v i => profile u i (move v i 1) - profile u i v

theorem support (u : Six) (v : Site) (i : Axis) (h : v ≠ 0) (g : move v i 1 ≠ 0) :
    single u v i = 0 := by
  rcases v with ⟨a,b⟩
  have l (c d : ℝ) (m : ℤ) (h : m ≠ 0) (k : m+1 ≠ 0) : ray c d (m+1) = ray c d m := by
    by_cases w : 0 < m
    · simp [ray,w,show 0 < m+1 by omega]
    simp [ray,w,show m < 0 by omega,show m+1 < 0 by omega,show ¬0 < m+1 by omega]
  cases i
  · by_cases z : b = 0
    · subst b
      simp [move,Prod.ext_iff] at h g
      simp [single,profile,move,l _ _ a h g]
    simp [single,profile,move,z]
  by_cases z : a = 0
  · subst a
    simp [move,Prod.ext_iff] at h g
    simp [single,profile,move,l _ _ b h g]
  simp [single,profile,move,z]

theorem outgoing (u : Six) :
    single u 0 x = u 0 ∧ -single u (-1,0) x = u 1 ∧
      single u 0 y = u 2 ∧ -single u (0,-1) y = u 3 := by
  norm_num [single,profile,move,ray]

theorem line_single (u : Six) (v : Site) (i : Axis) (k : ℤ) :
    Linear.line (single u) v i k = profile u i (move v i k) - profile u i v := by
  rw [← Linear.line_gradient]
  have q (z : Site) (n : ℕ) : Linear.segment (single u) z i n =
      Linear.segment (Linear.gradient (profile u i)) z i n := by
    rw [Linear.segment_sum,Linear.segment_sum]
    rfl
  simp only [Linear.line,q]

theorem ray_draw (a b : ℝ) (z : Draw n) :
    ray a b (shift z) = turn a b z := by
  unfold ray turn P M
  split_ifs <;> first | ring1 | omega

def nearTerm (u : Six) (z : Sample n) :=
  turn (u 0) (u 1) z.1 + Z z.1 * turn (u 2) (u 3) z.2

theorem near_connector (u : Six) (z : Sample n) :
    Linear.connector (single u) 0 (offset z) = nearTerm u z := by
  simp only [Linear.connector,line_single,profile,move,offset,Prod.fst_zero,Prod.snd_zero,
    zero_add,↓reduceIte,ray_draw,nearTerm,Z]
  by_cases h : shift z.1 = 0 <;> simp [h,ray]

theorem far_connector (u : Six) (z : Sample n) (i : Axis) (k : ℤ)
    (h : k = n ∨ k = -(n:ℤ)) :
    Linear.connector (single u) (move 0 i k) (offset z) = 0 := by
  have b := offset_support z
  change (shift z.1).natAbs < n ∧ (shift z.2).natAbs < n at b
  have l (a c : ℝ) (m : ℤ) (q : m.natAbs < n) : ray a c (k+m) = ray a c k := by
    by_cases w : 0 < k
    · simp [ray,w,show 0 < k+m by omega]
    simp [ray,w,show k < 0 by omega,show k+m < 0 by omega,show ¬0 < k+m by omega]
  have z₁ : k ≠ 0 := by omega
  have z₂ : k + shift z.1 ≠ 0 := by omega
  cases i
  · simp [Linear.connector,line_single,profile,move,offset,z₂,l _ _ _ b.1]
  by_cases g : shift z.1 = 0 <;>
    simp [Linear.connector,line_single,profile,move,offset,z₁,g,l _ _ _ b.2]

end KSVacuum.QuotientVolume.Star
