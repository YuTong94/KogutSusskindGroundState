import KSVacuum.MeshBudget

/-!
# Cancelling the sampled vacuum energy at the two lengths
-/

noncomputable section
open Real
namespace KSVacuum.Weak
open Oscillator
variable {N m n : ℕ} {q : Threshold} {δ t L B A : ℝ} {S : HeatSpectrum}

variable (hn : 0 < N) (hm : 1 < m)

def gaussianLog (n : ℕ) (δ α : ℝ) :=
  log (Mesh.sampled hn (Plan.manuscript m hm N).2 δ α n)

def corrected (δ A : ℝ) := A - Mesh.energy hn (Plan.manuscript m hm N).2 δ 1

theorem mesh_match (h : MeshReady q m δ) (hn' : 0 < n)
    (he : t = n*δ) (ht : q.T ≤ t)
    (hL : |L - (t*A + gaussianLog hn hm n δ 1)| ≤ 1/100) :
    |L - t*corrected hn hm δ A| ≤ log (11/10) + 1/100 := by
  subst t
  have k := (Mesh.estimate hn hm h.positive h.fine (by norm_num : (1:ℝ)/2 ≤ 1)
    le_rfl hn' q ht).2
  unfold corrected
  unfold gaussianLog at hL
  rw [abs_le] at k hL ⊢
  constructor <;> linarith only [k,hL]

theorem mesh_tilt (h : MeshReady q m δ) (hn' : 0 < n)
    (he : t = n*δ) (ht : q.T ≤ t) (ht' : t ≤ 2*(q.T+1))
    (hL : |L - (t*A + gaussianLog hn hm n δ 1)| ≤ 1/100)
    (hB : B ≤ t*A + gaussianLog hn hm n δ (1/2) + 1/100) :
    B - L ≤ tiltCost q m := by
  have k := (abs_le.mp (mesh_match hn hm h hn' he ht hL)).1
  have ht₀ := zero_lt_one.trans_le (q.pos.trans ht)
  let p := (Plan.manuscript m hm N).2
  have e : Mesh.energy hn p δ 1 - Mesh.energy hn p δ (1/2) ≤ groundCost m := by
    have u : Mesh.energy hn p δ 1 ≤ vacuumEnergy hn p 0 + groundCost m :=
      Mesh.energy_le hn hm h.positive zero_le_one le_rfl
    linarith only [u,Mesh.energy_ge hn p h.positive (by norm_num : (0:ℝ) ≤ 1/2)]
  subst t
  have a := (abs_le.mp (Mesh.estimate hn hm h.positive h.fine (le_refl (1/2:ℝ))
    (by norm_num) hn' q ht).2).2
  unfold gaussianLog at hB
  unfold corrected at k
  unfold tiltCost
  unfold p at e
  linarith only [a,hB,k,mul_le_mul_of_nonneg_left e ht₀.le,
    mul_le_mul_of_nonneg_right ht' (groundCost_nonneg m),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11/10)]

theorem mesh_gap (h : MeshReady q m δ)
    (a : Rings (q.rounded δ) δ 1 (S.logZ (q.rounded δ)))
    (b : Rings (2*q.rounded δ) δ 1 (S.logZ (2*q.rounded δ)))
    (h₁ : |a.L 0 - (q.rounded δ*A + gaussianLog hn hm (q.periods δ) δ 1)| ≤ 1/100)
    (h₂ : |b.L 0 - (2*q.rounded δ*A + gaussianLog hn hm (2*q.periods δ) δ 1)| ≤ 1/100)
    (h₃ : b.half 0 ≤ 2*q.rounded δ*A + gaussianLog hn hm (2*q.periods δ) δ (1/2) + 1/100)
    (h₄ : ∀ j, b.L 0 - b.L j ≤ 1 → b.M j ≤ gradientCost m*b.P j + 1) :
    gapBound q ≤ S.gap := by
  have hn' := (q.allowed h.positive).1
  have ht := (q.time_bounds h.positive).1
  have ht' := zero_lt_one.trans_le (q.pos.trans ht)
  have e : 2*q.rounded δ = ((2*q.periods δ:ℕ):ℝ)*δ := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]; rfl
  have d := Nat.mul_pos (show 0 < 2 by decide) hn'
  have t₂ : q.T ≤ 2*q.rounded δ := by linarith
  have k := mesh_tilt hn hm h d e t₂ (by linarith [h.upper]) h₂ h₃
  have l := b.physical (by positivity) h.positive (gradientCost_nonneg m)
    (tiltCost_pos q m).le zero_le_one k h₄ (h.cost.trans (by norm_num))
  apply mesh_ratio (B := corrected hn hm δ A) h
  · linarith only [a.lower h.positive 0,(abs_le.mp (mesh_match (t := q.rounded δ) hn hm h hn' rfl ht h₁)).2]
  · linarith only [l.2,h.cost,(abs_le.mp (mesh_match hn hm h d e t₂ h₂)).1]

end KSVacuum.Weak
