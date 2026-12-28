import KSVacuum.Blocking

/-!
# Equations (1) and (2), bounds, and the flat minimum

The trace of the fundamental SU(2) matrix corresponding to a unit
quaternion is twice its real part. We express the magnetic energy using
this trace and also as a sum of squared distances.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis

abbrev Sites (N : ℕ) := Fin N × Fin N
def liftSite {N : ℕ} (v : Sites N) : Site := (v.1.val, v.2.val)

def residue {N : ℕ} (hn : 0 < N) (a : ℤ) : Fin N :=
  ⟨(a % N).toNat, by
    have h : (0 : ℤ) < N := by exact_mod_cast hn
    have := Int.emod_lt_of_pos a h
    omega⟩

theorem residue_cast {N : ℕ} (hn : 0 < N) (a : ℤ) :
    ((residue hn a).val : ℤ) = a % N := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))

theorem Periodic.restrict {N : ℕ} (hn : 0 < N) {α : Type*} {f : Site → α}
    (h : Periodic N f) (v : Site) :
    f (liftSite (residue hn v.1, residue hn v.2)) = f v := by
  rcases v with ⟨a,b⟩
  have hx : Function.Periodic (fun u => f (u,b % N)) (N : ℤ) :=
    fun u => h (u, b % N) x
  have hy : Function.Periodic (fun u => f (a,u)) (N : ℤ) := fun u => h (a,u) y
  simp only [liftSite, residue_cast]
  have m (c : ℤ) : c % N = c - ((c / N : ℤ) : ℤ) * (N : ℤ) := by
    rw [Int.emod_def, mul_comm]
  have hx' := (hx.int_mul (a / N)).sub_eq a
  have hy' := (hy.int_mul (b / N)).sub_eq b
  simp only [Int.cast_id] at hx' hy'
  rw [m a, hx', m b, hy']

def plaquette (U : Links) (v : Site) : ℍ :=
  (U v x * U (move v x 1) y) * star (U v y * U (move v y 1) x)

theorem plaquette_gauge {g : Frame} (hg : IsFrame g) (U : Links) (v : Site) :
    plaquette (gauge g U) v = twist g v v (plaquette U v) := by
  simp only [plaquette, gauge, twist_mul hg, twist_star, move_swap v x y 1 1]

theorem plaquette_periodic {N : ℕ} {U : Links} (h : Periodic N U) :
    Periodic N (plaquette U) := by
  intro v i
  simp only [plaquette, move_swap v i x (N : ℤ) 1, move_swap v i y (N : ℤ) 1, h v i, h _ i]

theorem plaquette_unitary {U : Links} (h : Unitary U) (v : Site) : ‖plaquette U v‖ = 1 := by
  simp [plaquette, norm_mul, h _ _]

theorem plaquette_flat_iff {U : Links} (h : Unitary U) :
    (∀ v, plaquette U v = 1) ↔ Flat U := by
  have k (v : Site) : ‖U v y * U (move v y 1) x‖ = 1 := by rw [norm_mul, h, h, one_mul]
  constructor
  · intro f v
    have e := congrArg (· * (U v y * U (move v y 1) x)) (f v)
    simpa only [plaquette, mul_assoc _ (star _) _, star_unit (k v), mul_one, one_mul] using e
  · intro f v
    rw [plaquette, f v, unit_star (k v)]

def fundTrace (q : ℍ) : ℝ := 2 * q.re

theorem trace_distance {q : ℍ} (hq : ‖q‖ = 1) :
    2 - fundTrace q = ‖q - 1‖ ^ 2 := by
  rw [norm_sub_sq_real, Quaternion.inner_def, star_one, mul_one, norm_one, hq, fundTrace]
  ring

def magnetic (N : ℕ) (U : Links) : ℝ :=
  ∑ v : Sites N, (2 - fundTrace (plaquette U (liftSite v)))

theorem magnetic_eq (N : ℕ) {U : Links} (h : Unitary U) :
    magnetic N U = ∑ v : Sites N, ‖plaquette U (liftSite v) - 1‖ ^ 2 := by
  simp only [magnetic, trace_distance (plaquette_unitary h _)]

theorem magnetic_gauge (N : ℕ) {g : Frame} (hg : IsFrame g) {U : Links}
    (h : Unitary U) : magnetic N (gauge g U) = magnetic N U := by
  simp only [magnetic_eq N (gauge_unitary hg h), magnetic_eq N h, plaquette_gauge hg,
    twist_dist_one hg]

theorem sq_dist_one_le {q : ℍ} (h : ‖q‖ ≤ 1) : ‖q - 1‖^2 ≤ 4 := by
  have h2 : ‖q-1‖ ≤ 2 := by linarith [norm_sub_le q 1, norm_one (α := ℍ)]
  nlinarith [norm_nonneg (q-1)]

theorem magnetic_bounds (N : ℕ) {U : Links} (h : Unitary U) :
    0 ≤ magnetic N U ∧ magnetic N U ≤ 4 * (N : ℝ)^2 := by
  rw [magnetic_eq N h]
  constructor
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · calc
      _ ≤ ∑ _ : Sites N, (4 : ℝ) := Finset.sum_le_sum fun _ _ =>
        sq_dist_one_le (plaquette_unitary h _).le
      _ = _ := by simp [Sites, sq]; ring

theorem magnetic_zero_iff {N : ℕ} (hn : 0 < N) {U : Links} (h : Unitary U)
    (hp : Periodic N U) : magnetic N U = 0 ↔ Flat U := by
  rw [magnetic_eq N h, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    ← plaquette_flat_iff h]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · intro e v
    rw [← (plaquette_periodic hp).restrict hn v, e]
  · exact fun e v => e (liftSite v)

namespace Plan
variable {N M : ℕ} (r : Plan N M) (p : Profile)

/-- Equation (2) with the two rooted winding products after the entire plan. -/
def pin (U : Links) : ℝ := 2 * (‖r.period p U x - 1‖^2 + ‖r.period p U y - 1‖^2)

theorem pin_gauge {g : Frame} (hg : IsFrame g) (gp : Periodic N g) (U : Links) :
    r.pin p (gauge g U) = r.pin p U := by
  simp only [pin, r.period_gauge p hg gp, twist_dist_one hg]

theorem pin_bounds {U : Links} (h : Ball U) : 0 ≤ r.pin p U ∧ r.pin p U ≤ 16 := by
  rw [pin]
  refine ⟨by positivity, ?_⟩
  linarith [sq_dist_one_le (r.period_ball p h x), sq_dist_one_le (r.period_ball p h y)]

theorem pin_zero_iff (U : Links) :
    r.pin p U = 0 ↔ ∀ i, r.period p U i = 1 := by
  rw [pin, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h i => by cases i; exact h.1; exact h.2, fun h => ⟨h x, h y⟩⟩

/-- Numerator of the multiplication term in (1). -/
def potential (u : ℝ) (U : Links) : ℝ := 2 * (N : ℝ)^2 * magnetic N U + u * r.pin p U

theorem potential_gauge (u : ℝ) {g : Frame} (hg : IsFrame g) (gp : Periodic N g)
    {U : Links} (h : Unitary U) :
    r.potential p u (gauge g U) = r.potential p u U := by
  rw [potential, magnetic_gauge N hg h, r.pin_gauge p hg gp, potential]

theorem potential_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    {U : Links} (h : Unitary U) :
    0 ≤ r.potential p u U ∧ r.potential p u U ≤ 8 * (N : ℝ)^4 + 16 := by
  obtain ⟨hm, hm'⟩ := magnetic_bounds N h
  obtain ⟨ha, ha'⟩ := r.pin_bounds p h.ball
  rw [potential]
  constructor
  · positivity
  · have b := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * (N : ℝ)^2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hu' ha]

theorem endpoint_bounds {X : ℝ} (hx : 0 < X) {U : Links} (h : Unitary U) :
    0 ≤ r.potential p 0 U / X ∧ r.potential p 0 U / X ≤ 8 * (N : ℝ)^4 / X := by
  obtain ⟨hm, hm'⟩ := magnetic_bounds N h
  rw [potential, zero_mul, add_zero]
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hx.le⟩
  nlinarith [mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * (N : ℝ)^2 by positivity)]

/-- The complete classical zero set of W_N in §7.1 consists of one gauge orbit.
The theorem holds for every plan, even with no reductions. -/
theorem single_well (hn : 0 < N) {u : ℝ} (hu : 0 < u) {U : Links}
    (h : Unitary U) (hp : Periodic N U) :
    r.potential p u U = 0 ↔ PureGauge N U := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have ha := (r.pin_bounds p h.ball).1
  have hm := (magnetic_bounds N h).1
  rw [potential, add_eq_zero_iff_of_nonneg (by positivity) (by positivity), mul_eq_zero,
    or_iff_right (by positivity : 2 * (N : ℝ)^2 ≠ 0), mul_eq_zero, or_iff_right hu.ne',
    magnetic_zero_iff hn h hp, r.pin_zero_iff p, pureGauge_iff h hp]
  exact and_congr_right fun hf => forall_congr' fun i => by rw [r.period_of_flat p h hf]

end Plan

def pinN (m : ℕ) (hm : 1 < m) (N : ℕ) (p : Profile) : Links → ℝ :=
  (Plan.manuscript m hm N).2.pin p

theorem pinN_spec (m : ℕ) (hm : 1 < m) (N : ℕ) (hn : 0 < N) (p : Profile)
    (U : Links) (h : Unitary U) (hp : Periodic N U) :
    (0 ≤ pinN m hm N p U ∧ pinN m hm N p U ≤ 16) ∧
    (∀ g, IsFrame g → Periodic N g → pinN m hm N p (gauge g U) = pinN m hm N p U) ∧
    (2 * (N : ℝ)^2 * magnetic N U + pinN m hm N p U = 0 ↔ PureGauge N U) := by
  let r := (Plan.manuscript m hm N).2
  refine ⟨r.pin_bounds p h.ball, fun _ hg gp => r.pin_gauge p hg gp U, ?_⟩
  simpa only [Plan.potential, one_mul, r, pinN] using r.single_well p hn zero_lt_one h hp

end KSVacuum
