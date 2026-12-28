import KSVacuum.FineHistory

/-!
# Comparing terminal actions at one and two periods

One effective-action estimate at each length and three terminal
coordinate comparisons suffice, with no choice of an auxiliary path law.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator TimeRing
set_option maxHeartbeats 160000

variable {N L M m n k : ℕ} {x c α δ t : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

namespace Microscopic

variable (d : Size N) (g : Split m hm N x) (hx : 0 < x)
  (hδ : 0 < c*g.b/x)
local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "H₀" => Problem.bare (unitBox d hm hx)


variable {d g hx hδ} {J : ℝ}

def Regular.inserted (u : Regular d p g hx hδ n J) (α : ℝ) :=
  exp u.C * ∫ y in cuts g.coarse (Terminal.spatial g.pos) x,
    u.terminal.density y * Terminal.tilt g.pos g.coarse (c*g.b/x) x α y
      ∂product probability (Bond g.L n)

abbrev Chart (u : Regular d p g hx hδ n J) (A α : ℝ) :=
  ThermalChart g.pos n g.coarse p.chart x g.b α c (u.inserted α)
    (n*(c*g.b/x)*A + gaussianLog d.pos hm n (c*g.b/x) α)

structure Comparison (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) (J : ℝ) where
  shift : ℝ
  short : Regular d p g hx hδ (q.periods (c*g.b/x)) J
  long : Regular d p g hx hδ (2*q.periods (c*g.b/x)) J
  first : Chart short shift 1
  second : Chart long shift 1
  half : Chart long shift (1/2)
  tails : ∃ j : Fin (2*q.periods (c*g.b/x)), Tail d g hx hδ p j

theorem periods_ge (q : Threshold) (hδ : 0 < δ) : 2 ≤ q.periods δ := by
  obtain ⟨k,e⟩ := (q.allowed hδ).2
  have h := (q.allowed hδ).1
  omega

theorem enough_space (hJ : 0 ≤ J) (hK : 2 ≤ p.K) (hr : max 1 (J*p.D) ≤ R x)
    (t : TerminalSize p g n) : J * Fintype.card (Bond g.L n) ≤ p.K/2 * R x^7 := by
  have h : 1 ≤ R x := (le_max_left _ _).trans hr
  have b : 0 < R x := zero_lt_one.trans_le h
  have l := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hr) (pow_nonneg b.le 6)
  linarith only [l,mul_le_mul_of_nonneg_left t.count hJ,
    mul_le_mul_of_nonneg_right hK (pow_nonneg b.le 7)]

def Comparison.data (u : Comparison d p g hx hδ J) (hJ : 0 ≤ J) (hK : 2 ≤ p.K)
    (hr : max 1 (J*p.D) ≤ R x)
    (t : ∀ {k : ℕ}, k ≤ 2*q.periods (c*g.b/x) → TerminalSize p g k) :
    MatchData d p g hx hδ := by
  have hs := periods_ge q hδ
  have hl : 2 ≤ 2*q.periods (c*g.b/x) := by omega
  have h : 0 ≤ R x := zero_le_one.trans ((le_max_left _ _).trans hr)
  refine ⟨u.shift,u.short.history hs (enough_space hJ hK hr (t (by omega))) h,
    u.long.history hl (enough_space hJ hK hr (t le_rfl)) h,
    u.first,u.second,u.half,?_⟩
  intro ht
  obtain ⟨j,hj⟩ := u.tails
  exact slice_of_tail d g hx hδ hl ht
    (by rw [Nat.cast_mul,Nat.cast_ofNat,Threshold.rounded,mul_assoc]) j hj

end Microscopic
end KSVacuum.Physical
