import KSVacuum.EllipticCoverEnergyPositive

/-!
# The stiffness series as bounded operators on absolute and square sums
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

def mode (e : Frame G) (k : ℕ) (c : ℝ) (A : ℕ → ℝ) (n : ℕ) : Op G p :=
  (A n:ℂ) • invMass e k (Slab.mass c n)

def lift (e : Frame G) (k : ℕ) (c : ℝ) (A : ℕ → ℝ) : Op G p :=
  ∑' n, mode e k c A n

theorem lift_series (e : Frame G) (k : ℕ) (hc : 0 < c) {A : ℕ → ℝ} (h : ∀ n, |A n| ≤ 2) :
    HasSum (mode e k c A) (lift e k c A : Op G p) := by
  refine (Summable.of_norm_bounded ((mass_sum hc).mul_left 2).summable (fun n => ?_)).hasSum
  rw [mode,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (h n) (invMass_le e k (Slab.mass_pos hc n)) (norm_nonneg _) (by norm_num)

theorem lift_sum (e : Frame G) (k : ℕ) (hc : 0 < c) {A : ℕ → ℝ} (h : ∀ n, |A n| ≤ 2)
    (u : Signal G p) :
    HasSum (fun n => (A n:ℂ) • invMass e k (Slab.mass c n) u) (lift e k c A u) :=
  (series_action (lift_series e k hc h) u).congr_fun (fun _ => rfl)

def sides (e : Frame G) (u : Signal G p) := move (-e.time) u + move e.time u

def panel (e : Frame G) (k : ℕ) (c : ℝ) (u : Signal G p) :=
  (2:ℂ) • lift e k c (fun _ => 2) u + lift e k c Spectrum.sign (sides e u)

def layer (e : Frame G) (k : ℕ) (c : ℝ) (u : Signal G p) (n : ℕ) :=
  let m := Slab.mass c n
  (2:ℂ) • ((2:ℂ) • invMass e k m u) + (Spectrum.sign n:ℂ) • invMass e k m (sides e u)

theorem panel_sum (e : Frame G) (k : ℕ) (hc : 0 < c) (u : Signal G p) :
    HasSum (layer e k c u) (panel e k c u) := by
  have t := (lift_sum e k hc (A := fun _ => 2) (fun n => by norm_num) u).const_smul (2:ℂ)
  refine (t.add (lift_sum e k hc Spectrum.sign_bound (sides e u))).congr_fun fun n => ?_
  simp only [layer,Complex.ofReal_ofNat]

theorem panel_sub (e : Frame G) (k : ℕ) (c : ℝ) (u v : Signal G p) :
    panel e k c (u-v) = panel e k c u - panel e k c v := by
  simp only [panel,sides,map_sub,map_add,smul_sub]
  abel

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
