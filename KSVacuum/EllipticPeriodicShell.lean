import KSVacuum.EllipticPeriodicMetric

/-!
# Summation over links on a rectangular grid with a uniform exponential weight
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {g' f' : AxisMap k} {x y τ : ℤ}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)
variable [NeZero m] [NeZero l] (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
open Hessian
variable {β C : ℝ}

theorem growth (m l : ℕ) [NeZero m] [NeZero l] : (grid m l).Growth 4 2 := by
  convert ((Grid.cycle_volume m).box (Grid.cycle_volume l) (by norm_num)).growth using 1
  norm_num

theorem edge_shell (p : 0 < β) (x : Plane m l) :
    ∑ i : Edge m l, exp (-(β/2) * (grid m l).d i.2 x) ≤ 3*price 4 β 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Grid.flip (grid m l) _ x,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((growth _ _).shell (by norm_num) p x) (by norm_num)

theorem trip_shell (p : 0 < β) (x : Plane m l) :
    ∑ d : Fin T, ∑ i : Edge m l, exp (-(β/2) * trip d i x) ≤ shellPrice β := by
  unfold shellPrice
  apply le_trans _ (mul_le_mul (edge_shell p x) (time_shell (T := T) p)
    (sum_nonneg fun _ _ => (exp_pos _).le)
    (mul_nonneg (by norm_num) (price_nonneg (by norm_num) p _)))
  simp_rw [trip,mul_add,exp_add]
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun d _ => (sum_mul _ _ _).symm)

omit [NeZero L] in
theorem weighted_row (h : N ∣ L) (q : M ∣ L) (w : g.Regular m N) (v : f.Regular l M)
    (j : Site L) (p : Rate B β) (hC : 0 ≤ C) (a : Fin T → Edge m l → ℂ)
    (b : ∀ d i, ‖a d i‖ ≤ C * dropoff h q g f β d i j) :
    let x := inCell g f m l (projection h q j)
    ∑ d, ∑ i, exp (β/2 * trip d i x) * ‖a d i‖ ≤ C * exp 1 * shellPrice β := by
  dsimp only
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (trip_shell (T := T) p.pos (inCell g f m l (projection h q j))) (by positivity))
  simp only [mul_sum]
  refine sum_le_sum fun d _ => sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (b d i) (exp_pos _).le).trans ?_
  rw [dropoff,attenuation,cyclic_shift,mul_left_comm,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply exp_le_exp.mpr
  linarith only [p.small,p.pos,mul_le_mul_of_nonneg_left
    (trip_le w v d i (projection h q j)) p.pos.le]

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
