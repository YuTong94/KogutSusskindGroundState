import KSVacuum.EllipticCoverRows

/-!
# Absolute row sums for the unequal sampling matrices
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {g f : AxisMap k} {e l : Bool} {H : ℝ} {z p : Point} {a : Fin 3}

theorem sample_nonnegative (g : AxisMap k) (e : Bool) (i : ℤ) {u : ℤ → ℝ}
    (h : ∀ z, 0 ≤ u z) : 0 ≤ g.sample e u i := by
  cases e
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => h _)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (segment_nonneg h _ _))

theorem segment_size (g : AxisMap k) (i : ℤ) (a : Draw k) :
    (g.pos (i+1) a - g.pos i a).toNat ≤ 6*k := by
  have x := (g.inside i a).1
  have y := (g.inside (i+1) a).2
  have l := (g.span (i-1)).2
  rw [sub_add_cancel] at l
  have r := (g.span i).2
  have s := (g.span (i+1)).2
  omega

theorem sample_upper (g : AxisMap k) (e : Bool) (i : ℤ) {u : ℤ → ℝ}
    (b : 0 ≤ H) (h : ∀ z, u z ≤ H) : g.sample e u i ≤ 6 * H := by
  have k₀ := g.large
  let : NeZero k := ⟨by omega⟩
  have kp : 0 < (k:ℝ) := by positivity
  cases e
  · exact (avg_mono (fun a : Draw k => h (g.pos i a))).trans
      ((avg_const H).trans_le (by linarith))
  change avg _ ≤ _
  refine le_trans (avg_mono (g := fun _ : Draw k => 6*H) (fun a => ?_)) (avg_const _).le
  rw [inv_mul_le_iff₀ kp]
  refine (sum_le_sum (fun _ _ => h _)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (segment_size g i a)) b).trans ?_
  push_cast
  exact le_of_eq (by ring)

theorem entry_abs (g f : AxisMap k) (a : Fin 3) (p z : Point) :
    ‖entry g f a p z‖ =
      k * readR g f (decide (a=0)) (decide (a=1)) (basis p) z.1 z.2 := by
  have b : ∀ e l, 0 ≤ readR g f e l (basis p) z.1 z.2 := by
    intro e l
    exact sample_nonnegative g e _ (fun _ => sample_nonnegative f l _
      (fun _ => by unfold basis; split <;> norm_num))
  rw [entry,spatial,read_delta,norm_mul,Complex.norm_natCast,Complex.norm_real,
    norm_of_nonneg (b _ _)]

theorem row_mass (g f : AxisMap k) (a : Fin 3) (z : Point) :
    Summable (fun p => ‖entry g f a p z‖) ∧ (∑' p, ‖entry g f a p z‖) ≤ k * 36 := by
  have h := (readR_sum g f (decide (a=0)) (decide (a=1)) (fun _ _ => 1) z.1 z.2).mul_left (k:ℝ)
  simp only [mul_one] at h
  simp only [entry_abs]
  refine ⟨h.summable,h.tsum_eq.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  refine (sample_upper g _ _ (H := 6*1) (by norm_num)
    (fun _ => sample_upper f _ _ (H := 1) zero_le_one (fun _ => le_rfl))).trans ?_
  norm_num

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
