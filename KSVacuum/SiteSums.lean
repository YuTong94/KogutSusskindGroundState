import KSVacuum.Moving

/-!
# Counting translated anchors and covered segments

Site sums can be oriented along either coordinate. At fixed offset, the
longitudinal intervals tile an entire fine row. In the other coordinate
we use the disjoint packing of the tent draws.
-/

noncomputable section
namespace KSVacuum
open Axis

def point (i : Axis) (j k : ℤ) : Site := move (transverse i j) i k

@[simp] theorem point_x (j k : ℤ) : point x j k = (k,j) := by
  simp [point, transverse, move, Axis.other]

@[simp] theorem point_y (j k : ℤ) : point y j k = (j,k) := by
  simp [point, transverse, move, Axis.other]

theorem move_point (i : Axis) (j k a : ℤ) :
    move (point i j k) i a = point i j (k+a) := by rw [point, move_move, point]

theorem move_point_other (i : Axis) (j k a : ℤ) :
    move (point i j k) i.other a = point i (j+a) k := by
  cases i <;> simp [Axis.other, move]

theorem add_point (i : Axis) (j k : ℤ) (t : Site) :
    point i j k + t = point i (j + Grid.index t i.other) (k + Grid.index t i) := by
  cases i <;> ext <;> simp [Axis.other, Grid.index]

def siteSum (N : ℕ) (f : Site → ℝ) := ∑ v : Sites N, f (liftSite v)

def rowSum (N : ℕ) (f : Site → ℝ) (i : Axis) (j : ℤ) := ∑ k : Fin N, f (point i j k.val)

theorem siteSum_rows (N : ℕ) (f : Site → ℝ) (i : Axis) :
    siteSum N f = ∑ j : Fin N, rowSum N f i j.val := by
  cases i with
  | x => simp only [siteSum, rowSum, Fintype.sum_prod_type_right, point_x, liftSite]
  | y => simp only [siteSum, rowSum, Fintype.sum_prod_type, point_y, liftSite]

variable {N K : ℕ} {f : Site → ℝ}

theorem shift_sum (hn : 0 < N) {g : ℤ → ℝ} (hp : Function.Periodic g (N : ℤ)) (a : ℤ) :
    (∑ j : Fin N, g (j.val + a)) = ∑ j : Fin N, g j.val := by
  let e (j : Fin N) := residue hn (j.val+a)
  have he : Function.Injective e := by
    intro u v h
    have k := congrArg (fun z : Fin N => (z.val : ℤ)) h
    simp only [e, residue_cast] at k
    have k' := Int.ModEq.add_right_cancel (n := (N : ℤ)) (Int.ModEq.refl a) k
    change (u.val : ℤ) % N = (v.val : ℤ) % N at k'
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at k'
    exact Fin.ext (by omega)
  let eqv := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he)
  apply Fintype.sum_equiv eqv
  intro j
  exact (periodic_residue hn hp (j.val + a)).symm

namespace Periodic
variable (h : Periodic N f)
include h

theorem along (i : Axis) (j : ℤ) : Function.Periodic (fun k => f (point i j k)) (N : ℤ) := by
  intro k
  change f (point i j (k+N)) = f (point i j k)
  rw [← move_point, h]

theorem across (i : Axis) : Function.Periodic (rowSum N f i) (N : ℤ) := by
  intro j
  simp only [rowSum, ← move_point_other, h _ i.other]

theorem sum_move (hn : 0 < N) (i : Axis) (a : ℤ) :
    siteSum N (fun v => f (move v i a)) = siteSum N f := by
  rw [siteSum_rows N _ i, siteSum_rows N f i]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rowSum, move_point]
  exact shift_sum hn (h.along i j.val) a

theorem translate (t : Site) : Periodic N (fun v => f (v+t)) := by
  intro v i
  change f (move v i N+t) = f (v+t)
  rw [← move_add, h]

theorem sum_translate (hn : 0 < N) (t : Site) :
    siteSum N (fun v => f (v+t)) = siteSum N f := by
  rw [siteSum_rows N _ x, siteSum_rows N f x, ← shift_sum hn (h.across x) t.2]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rowSum, add_point]
  exact shift_sum hn (h.along x (j.val+t.2)) t.1

end Periodic

namespace Grid

variable (s : Grid N K)

theorem anchor_point (i : Axis) (a b : ℤ) :
    s.anchor (point i a b) = point i (s.knot a) (s.knot b) := by
  cases i <;> simp [anchor]

theorem sum_knots {g : ℤ → ℝ} (hp : Function.Periodic g (N : ℤ))
    (hg : ∀ z, 0 ≤ g z) :
    (∑ j : Fin K, g (s.knot j.val)) ≤ ∑ j : Fin N, g j.val := by
  apply le_trans _ (s.disjoint_sum hp hg 0)
  apply Finset.sum_le_sum
  intro j _
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  simpa using Finset.single_le_sum
    (f := fun a : Fin s.pitch => g (s.knot j.val + a.val - 0))
    (fun _ _ => hg _) (Finset.mem_univ (0 : Fin s.pitch))

theorem sum_anchors (h : Periodic N f) (hf : ∀ v, 0 ≤ f v) :
    siteSum K (fun v => f (s.anchor v)) ≤ siteSum N f := by
  rw [siteSum_rows K _ x, siteSum_rows N f x]
  apply le_trans _ (s.sum_knots (h.across x) (fun _ => Finset.sum_nonneg fun _ _ => hf _))
  apply Finset.sum_le_sum
  intro j _
  simp only [rowSum, anchor_point]
  exact s.sum_knots (h.along x _) (fun _ => hf _)

theorem sum_shifted_anchors (h : Periodic N f) (hf : ∀ v, 0 ≤ f v) (t : Site) :
    siteSum K (fun v => f (s.anchor v + t)) ≤ siteSum N f :=
  (s.sum_anchors (h.translate t) (fun _ => hf _)).trans (h.sum_translate s.fine_pos t).le

theorem knot_nonneg (k : ℕ) : 0 ≤ s.knot k := by
  simpa using s.knot_mono (Int.natCast_nonneg k)

def width (k : ℕ) := (s.knot (k+1) - s.knot k).toNat

theorem width_add (k : ℕ) :
    (s.knot k).toNat + s.width k = (s.knot ((k+1 : ℕ) : ℤ)).toNat := by
  rw [width, Nat.cast_succ]
  have a := s.knot_nonneg k
  have b := s.knot_mono (show (k : ℤ) ≤ k+1 by omega)
  omega

theorem interval_sum (g : ℤ → ℝ) (l : ℕ) :
    (∑ k ∈ Finset.range l, ∑ a ∈ Finset.range (s.width k), g (s.knot k + a)) =
    ∑ a ∈ Finset.range (s.knot l).toNat, g a := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← s.width_add, Finset.sum_range_add]
    simp only [Nat.cast_add, Int.toNat_of_nonneg (s.knot_nonneg _)]

theorem interval_period (g : ℤ → ℝ) :
    (∑ k : Fin K, ∑ a ∈ Finset.range (s.width k.val), g (s.knot k.val + a)) =
    ∑ a : Fin N, g a.val := by
  have e : s.knot K = N := by simpa using s.knot_period 0
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ a ∈ Finset.range (s.width k), g (s.knot k + a)),
    s.interval_sum, e, Int.toNat_natCast, Fin.sum_univ_eq_sum_range (fun a => g a)]

theorem length_point (i : Axis) (j : ℤ) (k : ℕ) :
    s.length (point i j k) i = s.width k := by
  cases i <;> simp [length, span, index, width]

/-- Every shifted longitudinal segment is counted, without a factor for
the number of coarse intervals. -/
theorem sum_segments (h : Periodic N f) (t : Site) (i : Axis) :
    siteSum K (fun v => ∑ a ∈ Finset.range (s.length v i),
      f (move (s.anchor v + t) i a)) =
    ∑ j : Fin K, rowSum N f i (s.knot j.val + index t i.other) := by
  rw [siteSum_rows K _ i]
  apply Finset.sum_congr rfl
  intro j _
  let b := s.knot j.val + index t i.other
  let g := fun z => f (point i b z)
  have k := s.interval_period (fun z => g (z + index t i))
  rw [shift_sum s.fine_pos (h.along i b) (index t i)] at k
  simp only [rowSum, s.length_point, s.anchor_point, add_point, move_point,
    add_right_comm (s.knot _) (index t i)]
  exact k

theorem average_segments (h : Periodic N f) (hf : ∀ v, 0 ≤ f v) (i : Axis) :
    s.pitch * avg (fun t : Sample s.pitch =>
      siteSum K (fun v => ∑ a ∈ Finset.range (s.length v i),
        f (move (s.anchor v + offset t) i a))) ≤ siteSum N f := by
  let g := rowSum N f i
  have e := Linear.avg_transverse s.pitch_pos i
    (fun b => ∑ j : Fin K, g (s.knot j.val+b))
  simp only [s.sum_segments h, e, g] at *
  have ht := s.tent_sum (h.across i) (fun _ => Finset.sum_nonneg fun _ _ => hf _)
  rw [avg, smul_eq_mul, Finset.sum_comm, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    siteSum_rows N f i]
  have hp : (0 : ℝ) < s.pitch := by exact_mod_cast s.pitch_pos
  field_simp
  exact ht

end Grid
end KSVacuum
