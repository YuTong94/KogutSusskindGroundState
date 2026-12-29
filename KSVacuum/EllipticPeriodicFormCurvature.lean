import KSVacuum.EllipticPeriodicFormNormalization

/-!
# Unweighted local curvature norms for a pulse, with uniform decay from its origin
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
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

def pairPrice (B α : ℝ) := (coverCost + 16*exp 1) * squareCost B α
def sitePrice (B α : ℝ) := pairPrice B α * budget (α/2)

theorem pairPrice_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ pairPrice B α :=
  mul_nonneg (add_nonneg coverCost_pos.le (by positivity)) (squareCost_nonneg p _)

theorem sitePrice_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ sitePrice B α :=
  mul_nonneg (pairPrice_nonneg p _) (budget_nonneg _)

variable {U₀ : Coeff} (p : Energy.Source k c B α U₀)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α) (hk : 0 < k)

include hc e u hk in
theorem square_curvature (w : k ≤ L) (d : Fin T) (z : Site L) :
    let S := history k c (periodicField T L L p.abs)
    Curvature k c (box k 4 z) (S d) (S (d-1))
      (pairPrice B α * exp (-(α/2 * separation k (0,0) z d))) := by
  have a := u.smaller (half_pos u.pos) (half_le_self u.pos.le)
  have b {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) := estimates hk w hc e a (origin_nonneg B α) (controls p u.pos hk w hc)
    (stationary _ k hc) d hτ
  have l : 1 ≤ (k:ℝ)*1 := by rw [mul_one]; exact_mod_cast hk
  have t := squareCost_nonneg u.positive α
  have y := coverCost_pos
  have v := exp_pos (-(α/2) * timeDistance d)
  have m : 0 ≤ cost B (originCost B α) := t
  constructor
  · intro τ ht
    have x := ((b ht).1 l le_rfl).four (mul_one (k:ℝ)) le_rfl hk a z
    simp only [loss,inv_one,log_one,add_zero,mul_one] at x
    apply expose
    refine x.trans ?_
    rw [pairPrice,add_mul,add_mul,← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  intro τ ht i hi
  have x := ((b ht).2 i hi).local_four (mul_nonneg t v.le) le_rfl l hk a z
  simp only [mul_one] at x
  apply expose
  refine x.trans ?_
  rw [pairPrice,add_mul,add_mul,← mul_assoc]
  exact le_add_of_nonneg_left (by positivity)

theorem gathered_bound (h : N ∣ L) (q : M ∣ L) (z : Site L) (d : Fin T) (v : Nodes L)
    (b : ∀ y, ‖cut (box k 4 y) v‖ ≤ pairPrice B α * exp (-(α/2 * separation k (0,0) y d)))
    (u : Rate B α) (hk : 0 < k) (hN : k ≤ N) (hM : k ≤ M) :
    ‖cut (box k 4 z) (gather (copies h q) v)‖ ≤
      sitePrice B α * attenuation h q k (α/2/2) d z := by
  rw [cut_norm]
  refine (gather_norm _ _ _ _ _).trans ((sum_le_sum fun y _ =>
    (cut_norm _ v).symm.trans_le (b (z+y))).trans ?_)
  rw [← mul_sum,sitePrice,mul_assoc]
  exact mul_le_mul_of_nonneg_left (image_weight h q hk hN hM (half_pos u.pos) d z)
    (pairPrice_nonneg u.positive α)

include hc e u hk in
theorem source_curvature (h : N ∣ L) (q : M ∣ L) (hN : k ≤ N) (hM : k ≤ M)
    (d : Fin T) (z : Site L) :
    let S := track h q k c (periodicField T N M p.abs)
    Curvature k c (box k 4 z) (S d) (S (d-1))
      (sitePrice B α * attenuation h q k (α/2/2) d z) := by
  have b := square_curvature p hc e u hk (hN.trans (Nat.le_of_dvd (NeZero.pos L) h)) d
  dsimp only [track]
  constructor
  · intro t ht
    rw [square_mag h q p.abs k c t d]
    exact gathered_bound h q z d _ (fun y => (b y).mag t ht) u hk hN hM
  intro t ht a ha
  rw [square_speed h q p.abs k c t d ha]
  exact gathered_bound h q z d _ (fun y => (b y).elec t ht a ha) u hk hN hM

theorem transfer_eq {S W : Fin T → Slice L} (v : SameCurvature k c S W)
    (d : Fin T) (Z : Finset (Site L)) (b : Curvature k c Z (W d) (W (d-1)) H) :
    Curvature k c Z (S d) (S (d-1)) H := by
  constructor
  · intro t ht
    rw [(v d t ht).2.2]
    exact b.mag t ht
  intro t ht i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rw [(v d t ht).1]
    exact b.elec t ht _ hi
  rw [(v d t ht).2.1]
  exact b.elec t ht _ hi

theorem gather_one (z : Site L) (v : Nodes L) : gather {z} v = shiftBy z v := by
  apply PiLp.ext
  intro y
  rw [gather_at,sum_singleton,shiftBy_at]

theorem transfer_shift {y z : Site L} {A B' C D : Slice L}
    (p₀ : Related {y} A C) (p₁ : Related {y} B' D)
    (b : Curvature k c (box k 4 (z+y)) C D H) : Curvature k c (box k 4 z) A B' H := by
  constructor
  · intro t ht
    rw [p₀.mag p₁,gather_one,cut_shift]
    exact b.mag t ht
  intro t ht a ha
  rw [p₀.speed p₁ _ _ _ ha,gather_one,cut_shift]
  exact b.elec t ht _ ha

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
