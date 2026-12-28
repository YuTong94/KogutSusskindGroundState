import KSVacuum.EllipticCirculation

/-!
# Pointwise decay of every intermediate spatial and temporal circulation
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable (i : Link m)
variable {r l : ℕ} [NeZero l] [NeZero T] {R : ℝ} (D' : Readback r N l)

def spaceEntry (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (D : Readback r N l) (j : Site l) (t : ℝ) (d : Fin T) (i : Link m) :=
  let S := sampled h p' hc e i 0 (T := T)
  D.spatialFace k c t (S d) (S (d-1)) j

def timeEntry (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (D : Readback r N l) (j : Site l) (R t : ℝ) (a : Fin 3) (d : Fin T) (i : Link m) :=
  let S := sampled h p' hc e i 0 (T := T)
  D.temporalFace k c R t a (S d) (S (d-1)) j

def spaceCost (B : ℝ) := 16*coverCost*columnCost B
def timeCost (B : ℝ) := 256*exp 1*columnCost B

theorem spaceCost_nonneg (p : 0 < B) : 0 ≤ spaceCost B :=
  mul_nonneg (mul_nonneg (by norm_num) coverCost_pos.le) (columnCost_nonneg p)

theorem timeCost_nonneg (p : 0 < B) : 0 ≤ timeCost B :=
  mul_nonneg (by positivity) (columnCost_nonneg p)

theorem space_entry_bound (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) (s : Level k r R)
    (j : Site l) (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖spaceEntry h p' hc e D' j t d i‖ ≤ spaceCost B * R^2 * loss R *
      exp (-(α * separation k (anchor g f N i.2) (D'.root j) d)) := by
  have a := (column_bounds h p' hc e i w u v b d ht).1
  have q := (D'.support true true j).spatial s w a
  dsimp only [spaceEntry]
  rw [D'.spatial_read s,PiLp.smul_apply,smul_eq_mul]
  apply expose
  apply q.trans_eq
  unfold spaceCost
  ring

theorem time_entry_bound (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) (s : Level k r R)
    (j : Site l) (d : Fin T) {a : Fin 3} (wa : a ≠ 2)
    (ht : 0 ≤ t) (he : t+R ≤ 1) :
    ‖timeEntry h p' hc e D' j R t a d i‖ ≤ timeCost B * R^2 *
      exp (-(α * separation k (anchor g f N i.2) (D'.root j) d)) := by
  let S := sampled h p' hc e i 0 (T := T)
  let E := fun τ => D'.edge a (slabVelocity k c τ a (S d) (S (d-1))) j
  have point (τ : ℝ) (hτ : τ ∈ Set.uIoc t (t+R)) :
      ‖E τ‖ ≤ timeCost B * R * exp (-(α * separation k (anchor g f N i.2) (D'.root j) d)) := by
    rw [Set.uIoc_of_le (by linarith [s.radius] : t ≤ t+R)] at hτ
    have m : τ ∈ Set.Icc (0:ℝ) 1 := ⟨ht.trans hτ.1.le,hτ.2.trans he⟩
    have q := (column_bounds h p' hc e i w u v b d m).2 a
    rw [column_velocity h p' hc e i d m wa] at q
    have p := (D'.support (decide (a = 0)) (decide (a = 1)) j).temporal s w q
      (mul_nonneg (columnCost_nonneg w.positive) (exp_pos _).le)
    apply expose
    apply p.trans_eq
    unfold timeCost
    ring
  dsimp only [timeEntry]
  rw [D'.temporal_read_at s c t wa]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (f := E) point).trans_eq
  rw [add_sub_cancel_left,abs_of_pos s.radius]
  ring

end KSVacuum.Uneven.Slab.Elliptic
