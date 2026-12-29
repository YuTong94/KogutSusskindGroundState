import KSVacuum.EllipticSplitCells

/-!
# Uniform (29) after subdivision with arbitrary temporal densities
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {p : ℕ} {Z : Finset (Site N)}

namespace SplitTime
variable (w : Level k r (p:ℝ)⁻¹)

variable {T : ℕ} [NeZero T] {W : Fin T → Slice N}
  {m : ℕ} [NeZero m] {g f : AxisMap k} {Y : Fin T → Fields m} {P : Fin T → Routes g f m N}

theorem time_mem {j : ℕ} (hp : 0 < p) (hj : j < p) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    time p j + (p:ℝ)⁻¹*t ∈ Set.Icc (0:ℝ) 1 := by
  have a : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [time,mul_comm _ t,← add_mul,← div_eq_mul_inv]
  exact ⟨div_nonneg (add_nonneg (by positivity) ht.1) a.le,(div_le_iff₀ a).mpr
    (by rw [one_mul]; exact (add_le_add_right ht.2 _).trans (by exact_mod_cast hj))⟩

theorem time_le {j : ℕ} (hp : 0 < p) (hj : j < p) (ht : 0 ≤ t) (hr : t+R ≤ 1) (hR : 0 ≤ R) :
    time p j + (p:ℝ)⁻¹*t + (p:ℝ)⁻¹*R ≤ 1 := by
  rw [add_assoc,← mul_add]
  exact (time_mem hp hj ⟨add_nonneg ht hR,hr⟩).2

variable {γ C : ℝ}

theorem rows (hc : 0 < c) (a : MinimumRows g f m N c γ C)
    {l n j u : ℕ} [NeZero u] (hp : 0 < p) (hn : 0 < n) (ek : k = r*p) (er : r = l*n)
    (J : Readback l N u) (z : Site u) (P : Fin T → Routes g f m N)
    (W : Source T m → Fin T → Slice N) (A : ∀ s, Chain r p c (W s))
    (q : ∀ s, (A s).Least P (singleSource s)) (hj : j < p) :
    let x := cellRoot g f m (J.root z)
    let a := ((p*n:ℕ):ℝ)
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      ∑ s, exp (γ * trip x s) * ‖(((A s).trial 0).path j).spatialFace J t z‖ ≤
        C * a⁻¹^2 * (1+log a)) ∧
    ∀ i : Fin 3, i ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+(n:ℝ)⁻¹ ≤ 1 →
      ∑ s, exp (γ * trip x s) *
        ‖(((A s).trial 0).path j).temporalFace J (n:ℝ)⁻¹ t i z‖ ≤ C * a⁻¹^2 := by
  have b := Level.of_ratio g.large hp ek
  have d := Level.of_ratio b.pos hn er
  have m₀ (s) := ((A s).least_iff b hc).mp (q s)
  have f₀ := a l u (p*n) T (mul_pos hp hn) (by rw [ek,er,mul_assoc,mul_comm n p])
    J z P W (fun s => arcs k c (W s)) (fun s => (m₀ s).1)
  have inv : ((p*n:ℕ):ℝ)⁻¹ = (p:ℝ)⁻¹*(n:ℝ)⁻¹ := by rw [Nat.cast_mul,mul_inv]
  constructor
  · intro t ht
    have v (s) := ((A s).trial 0).spatial b hc ((m₀ s).2 0) J d hj
      (show t ∈ Set.uIcc (0:ℝ) 1 by rwa [Set.uIcc_of_le zero_le_one])
    simp only [v]
    exact f₀.1 _ (time_mem hp hj ht)
  intro i hi t ht hr
  have v (s) := ((A s).trial 0).temporal b hc ((m₀ s).2 0) J d hj hi ht hr
  have e := f₀.2 i hi _ (time_mem hp hj ⟨ht,by linarith [d.radius]⟩).1
    (by rw [inv]; exact time_le hp hj ht hr d.radius.le)
  simp only [v,← inv]
  exact e

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
