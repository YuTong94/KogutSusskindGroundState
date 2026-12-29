import KSVacuum.CoverKernelRectBracket

/-!
# The shrinking physical volume cancels the cubic pressure denominator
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

theorem stable_margin (y₀ : 0 < y) :
    Weak.small (fun x => 1 ≤ Weak.R x ∧ 32*(x/Weak.R x^2) ≤ 4*(y*x)) := by
  apply (Weak.log_large (8/y)).mono
  intro x px _ s
  have g := (le_max_left ..).trans s
  have h := (div_le_iff₀ y₀).mp ((le_max_right ..).trans s)
  have h' : 8 ≤ (Weak.R x)^2*y :=
    h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [g]) y₀.le)
  refine ⟨g,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (Weak.R x)^2)]
  nlinarith only [mul_le_mul_of_nonneg_right h' px.le]

theorem tail_budget {δ V : ℝ} (k : 0 < δ) (v : 0 ≤ V) (h : TailReady δ V y)
    (e : b ≤ y) : TailReady δ V b :=
  ⟨(mul_le_mul_of_nonneg_left e (Scales.constant_pos (half_pos k) 1).le).trans h.1,
   (mul_le_mul_of_nonneg_left e (mul_nonneg
     (faceLossPrice_pos (half_pos (half_pos k))).le v)).trans h.2⟩

variable (p : 0 < α) (hρ : 0 < ρ) (g : 200 ≤ R) (large : 100 ≤ m)
include hc sf r₀ small p hρ g large

theorem bracket_shrinking (hm : 0 < m) (v : 0 ≤ U) (y₀ : 0 < y) :
    Weak.small (fun x => ∀ z, Budget (standardWindows m hm) R B β τ D α A ρ c H L
      (x/Weak.R x^2) (y*x) → Seed B β τ D ρ c z H L (y*x) → m*z ≤ x/Weak.R x^2 →
      ∀ a, 0 < a → a ≤ x/Weak.R x^2 →
        Bracket (manyRate (standardWindows m hm) R ρ c B) (y*x) (U*x) z c a) := by
  let K := pressureBudget (standardWindows m hm) α A B β ρ H
  let J := shrinkingPrice K c m
  have k := manyRate_pos (standardWindows m hm) R hρ hc r₀.positive
  apply ((unequal_shrinking k (pow_nonneg v 3) (14 * (U^3 * c * (2*J)))).and
    ((tail_ready (manyRate (standardWindows m hm) R ρ c B) ((2*U)^3)).and (stable_margin y₀))).mono
  rintro x px sx ⟨cut,t,rx,l⟩ z d seed w a q e
  have hp : 0 < K := pressureBudget_pos
  have sr : 0 < J := by unfold J shrinkingPrice; positivity
  have f := tail_budget k (by positivity) t (spacing_le_size x rx px)
  have b : U*x ≤ U := mul_le_of_le_one_right v sx.le
  refine ⟨2*(J*Weak.R x^7/x^3), by positivity,
    pressure_shrinking hc sf r₀ small (RunPlan.reflects m hc sf r₀ small)
      d seed f p hρ g b large (by positivity) l w px rx rfl, ?_⟩
  rw [show 14*((U*x)^3*c*(2*(J*Weak.R x^7/x^3))) =
    14*(U^3*c*(2*J))*Weak.R x^7 by field_simp]
  exact cut_volume k q (cut a q e) (pow_le_pow_left₀ (by positivity) b 3)

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
