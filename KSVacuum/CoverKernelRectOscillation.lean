import KSVacuum.CoverKernelRectCubes
import KSVacuum.CoverKernelReflectTransfers

/-!
# Pressure oscillation of the full marked-period band from two uniform cubes
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
open RunPlan MicroSlice MicroSlice.Tile

variable {m j q : ℕ}
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}
variable {U U₀ : ℝ} {hm : 0 < m}

theorem CubicInputs.oscillates_at {S : ℝ}
    (h : CubicInputs hc sf r₀ small m hm α A ρ H S G z b y U)
    (large : 100 ≤ m) (p : 0 < z) (d : 36*(z*c) ≤ 1) (v : 0 ≤ U)
    (e : spacing m m z (j+1) ≤ b) (l : 32*b ≤ 4*y) :
    (Band.periods (4*y) U z z).Oscillates z c
      (2 * pressureRadius (pressureBudget (standardWindows m hm) α A B β ρ H)
        c (spacing m m z (j+1))) := by
  by_cases a : ⌈4*y/z⌉₊ ≤ ⌊U/z⌋₊
  · have w := pow_pos hm (j+1)
    have f : ((m^(j+1):ℕ):ℝ)*z ≤ b := by
      rw [Nat.cast_pow,pow_succ]
      exact e
    obtain ⟨s,t⟩ := rounded_cubes p w f l v a
    let q := roundBelow (m^(j+1)) ⌈4*y/z⌉₊
    let r := roundAbove (m^(j+1)) ⌊U/z⌋₊
    have sq : 0 < q := s.pos
    have tr : 0 < r := t.pos
    let : NeZero (q*m^(j+1)) := ⟨(Nat.mul_pos sq w).ne'⟩
    let : NeZero (r*m^(j+1)) := ⟨(Nat.mul_pos tr w).ne'⟩
    let x : RunPlan (q*m^(j+1)) q q m m j :=
      straight_plan large sq sq (dvd_trans (by decide : 2 ∣ 32) s.count)
        (dvd_trans (by decide : 2 ∣ 32) s.count)
    let y₀ : RunPlan (r*m^(j+1)) r r m m j :=
      straight_plan large tr tr (dvd_trans (by decide : 2 ∣ 32) t.count)
        (dvd_trans (by decide : 2 ∣ 32) t.count)
    apply (Band.periods (4*y) U z z).restrict (m^(j+1)) w
    rw [PeriodBand.rounded_eq _ m j]
    exact x.oscillation y₀ hc sf r₀ small (by rw [pow_succ,mul_assoc])
      (by rw [pow_succ,mul_assoc]) (h x s e) (h y₀ t e) (plane_transfers p hc d)
  intro k _
  exact (a (k.1.1.trans k.2.1)).elim

theorem pressure_spacing (large : 100 ≤ m) (p : 0 < z) (e : m*z ≤ b) :
    ∃ j, b/m ≤ spacing m m z (j+1) ∧ spacing m m z (j+1) ≤ b := by
  have a : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have u := (le_mul_of_one_le_left p.le a.le).trans e
  rcases last_spacing (show 1 < m by omega) p u with r|⟨j,g,h⟩
  · have s := (div_lt_iff₀ (zero_lt_one.trans a)).mp r
    rw [mul_comm] at s
    exact (s.not_ge e).elim
  exact ⟨j,g.le,h⟩

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
