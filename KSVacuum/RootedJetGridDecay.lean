import KSVacuum.RootedJetGridLengths
import KSVacuum.CoverKernelRate

/-!
# Converting the two exponential period estimates into room for logarithmic windows
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {D b : ℝ} {z : ℕ → ℝ} {G : Entries}
  (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0) (e : z n ≤ b)
attribute [local irreducible] physicalRate physicalCharge depthAt flatExponent uniformCap
open Real Hessian.Cover
variable {δ L x : ℝ} (a : 0 < δ) (d : 0 < L)

theorem logarithmic_room {z y : ℝ} (d : 0 < L) (m : 0 < y)
    (w : exp (-(L⁻¹/2)*y) ≤ z^1) : L * Weak.R z < y := by
  rw [pow_one] at w
  have h := log_le_log (exp_pos _) w
  rw [log_exp] at h
  have u := mul_le_mul_of_nonneg_left h d.le
  rw [show L * (-(L⁻¹/2)*y) = -(y/2) by field_simp] at u
  rw [Weak.R,one_div,log_inv]
  linarith only [m,u]

theorem GridLevel.room {z : ℝ} (a : 0 < δ) (d : 0 < L) (p : 0 < z)
    (r : U.Length z δ)
    (w : ∀ y : ℝ, δ/z ≤ y → exp (-(L⁻¹/2)*y) ≤ z^1) :
    L * Weak.R z < U.N ∧ L * Weak.R z < U.M ∧ L * Weak.R z < U.T := by
  have e (y : ℝ) (b : δ ≤ y*z) : L * Weak.R z < y := by
    have h := (div_le_iff₀ p).mpr b
    exact logarithmic_room d ((div_pos a p).trans_le h) (w y h)
  exact ⟨e _ r.1,e _ r.2.1,e _ r.2.2⟩

def sharedLength (W : Finset (Σ k : ℕ, Window k)) (δ : ℝ) := δ/(2*pitchBound W)

theorem sharedLength_pos (W : Finset (Σ k : ℕ, Window k)) (a : 0 < δ) :
    0 < sharedLength W δ := div_pos a (mul_pos two_pos pitchBound_pos)

def FixedPeriods (W : Finset (Σ k : ℕ, Window k)) (δ L b : ℝ) :=
  ∀ z, 0 < z → z ≤ b → ∀ y, sharedLength W δ / z ≤ y → exp (-(L⁻¹/2)*y) ≤ z^1

theorem fixed_periods (W : Finset (Σ k : ℕ, Window k)) (a : 0 < δ) (d : 0 < L) :
    Weak.small (FixedPeriods W δ L) := by
  obtain ⟨ε,v,w,k⟩ := fixed_rate (inv_pos.mpr d) (sharedLength_pos W a) 1
  exact ⟨ε,v,w,fun _ _ e z hz u => k z hz (u.trans e)⟩

def ShrinkingPeriods (W : Finset (Σ k : ℕ, Window k)) (δ L x : ℝ) :=
  ∀ z, 0 < z → z ≤ x / (Weak.R x)^2 →
    ∀ y, sharedLength W (δ*x) / z ≤ y → exp (-(L⁻¹/2)*y) ≤ z^1

theorem shrinking_periods (W : Finset (Σ k : ℕ, Window k)) (a : 0 < δ) (d : 0 < L) :
    Weak.small (ShrinkingPeriods W δ L) := by
  apply (weak_rate (inv_pos.mpr d) (sharedLength_pos W a) 1).mono
  intro x _ _ v z hz b y u
  exact v z y hz b (by convert u using 1; unfold sharedLength; ring)

end KSVacuum.Haar.Forest.Rect.Mesh
