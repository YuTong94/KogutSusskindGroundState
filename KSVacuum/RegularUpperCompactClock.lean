import KSVacuum.RegularUpperCompactStop

/-!
# Two aligned stopping scales and the retained half-period
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop
variable (a : FixedStop m N x y) (d : FixedStop m N x z)

theorem nested (h : z ≤ y) : d.b ≤ a.b := by
  rw [← d.cut.value]
  exact a.cut.max d.q d.cut.mem (d.cut.value.le.trans (d.cut.le.trans h))

theorem earlier (hx : 0 < x) (h : z ≤ y) : d.j ≤ a.j := by
  by_contra! l
  have e := a.nested d h
  rw [← d.last,← a.last,spacing,spacing] at e
  have hm : 1 < m := by have := a.large;omega
  have w : (m:ℝ)^a.j < (m:ℝ)^d.j := by exact_mod_cast Nat.pow_lt_pow_right hm l
  have hn := (a.plan (by decide : 0 < 2) (dvd_refl _)).n_pos
  have hN := a.N_pos
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right w
    (Nat.cast_pos.mpr hn)) (show 0 < x/N by positivity)).not_ge e

theorem ratio (hx : 0 < x) (h : z ≤ y) :
    a.b = d.b * (m:ℝ)^(a.j-d.j) := by
  rw [← a.last,← d.last,spacing,spacing]
  conv_lhs => rw [show a.j = d.j+(a.j-d.j) from (Nat.add_sub_of_le (a.earlier d hx h)).symm,
    pow_add]
  ring

/-- Count of coarse ticks in a half-period of physical length t. -/
structure Clock (k : ℕ) (c t : ℝ) : Prop where
  pos : 0 < k
  allowed : 32 ∣ k
  eq : c*a.b*k = t
  low : 1 ≤ t
  high : t ≤ 2

theorem choose_clock (hc : 0 < c) (h : 32*c*y ≤ 1) :
    ∃ k t, a.Clock k c t := by
  have hb := a.cut.pos
  have r : 0 < 32*c*a.b := by positivity
  let k := ⌈1/(32*c*a.b)⌉₊
  have w : 1 ≤ 32*c*a.b*k := (div_le_iff₀' r).mp (Nat.le_ceil _)
  have p : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero] at w
    norm_num at w
  have h' := (mul_le_mul_of_nonneg_left a.cut.le (show 0 ≤ 32*c by positivity)).trans h
  have u : (32*c*a.b)*k < (32*c*a.b)*(1/(32*c*a.b)+1) :=
    mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity)) r
  rw [mul_add,mul_div_cancel₀ _ r.ne',mul_one] at u
  exact ⟨32*k,32*c*a.b*k,by positivity,dvd_mul_right _ _,by push_cast;ring,w,by linarith⟩

namespace Clock
variable {a d} {k r : ℕ} (s : a.Clock k c t)
include s

theorem lift (hx : 0 < x) (h : z ≤ y) : d.Clock (k*m^(a.j-d.j)) c t := by
  refine ⟨Nat.mul_pos s.pos (pow_pos a.m_pos _),dvd_mul_of_dvd_left s.allowed _,?_,s.low,s.high⟩
  rw [← s.eq,a.ratio d hx h,Nat.cast_mul,Nat.cast_pow]
  ring

theorem plan (p : 0 < r) : RunPlan N a.q (r*k) m (firstPitch m N) a.j :=
  a.plan (Nat.mul_pos p s.pos) (dvd_mul_of_dvd_right ((by decide : 2 ∣ 32).trans s.allowed) _)

theorem duration_eq (r : ℕ) :
    duration a.j (r*k) c (spacing m (firstPitch m N) (x/N)) = r*t := by
  rw [duration,a.last,← s.eq,Nat.cast_mul]
  ring

end Clock

theorem same_ticks (hx : 0 < x) (h : z ≤ y) (k r : ℕ) :
    r * (k*m^(a.j-d.j)) * firstPitch m N * m^d.j =
      r*k * firstPitch m N * m^a.j := by
  rw [show r*(k*m^(a.j-d.j))*firstPitch m N*m^d.j =
    r*k*firstPitch m N*(m^(a.j-d.j)*m^d.j) by ring,← pow_add,Nat.sub_add_cancel (a.earlier d hx h)]

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
