import KSVacuum.MeshCoordinates

/-!
# Pin insertion in the ordinary free-mode coordinates

The two endpoints pay half of the pin cost each. The denominator of
the free action is sinh(δω)/ω with its free-particle limit δ at zero.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

open Haar MeasureTheory
variable {t : ℝ} {n : ℕ}

def term (δ α : ℝ) (x : Index N → ℝ) :=
  (∑ i, cosh (length hn r δ i) * (x i / radius hn r δ i)^2) +
    α*δ * potential hn r (expand (basis hn r 0) x)

def mixed (δ : ℝ) (x y : Index N → ℝ) :=
  ∑ i, (x i / radius hn r δ i)*(y i / radius hn r δ i)

def action (δ α : ℝ) (x y : Index N → ℝ) :=
  (term hn r δ α x + term hn r δ α y)/2 - mixed hn r δ x y

theorem change_radius (hd : 0 < δ) (α : ℝ) (x : Index N → ℝ) (i : Index N) :
    mapModes hn r δ α x i / radius hn r δ i =
    ⟪expand (modes hn r δ α) x,basis hn r 0 i⟫_ℝ := by
  rw [map_coeff,mul_div_cancel_left₀ _ (radius_pos hn r hd i).ne']

theorem rescale_pin (hd : 0 < δ) (v : Space N) :
    potential hn r (√δ • v) = δ/2*pinMass r (field hn v) := by
  simp only [potential,pinMass,map_smul,Linear.B_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    sq_sqrt hd.le]
  ring

theorem change_term (hd : 0 < δ) (ha : 0 ≤ α) (x : Index N → ℝ) :
    term hn r δ α (mapModes hn r δ α x) =
      ∑ i, cosh (δ*rate hn r δ α i) * x i ^ 2 := by
  let v := expand (modes hn r δ α) x
  have k : ⟪v,step hn r δ α v⟫_ℝ =
      ∑ i, cosh (δ*rate hn r δ α i) * x i ^ 2 := by
    simp only [v,mode_form _ _ (step_symm hn r δ α) (mode_eigen hn r hd ha),
      averageFreq,expand_coeff]
  rw [← k,step_form,free_form,averageFreq,term,expanded,rescale_pin hn r hd]
  simp only [change_radius hn r hd, v]
  ring

theorem change_mixed (hd : 0 < δ) (α : ℝ) (x y : Index N → ℝ) :
    mixed hn r δ (mapModes hn r δ α x) (mapModes hn r δ α y) = ∑ i, x i*y i := by
  rw [← expand_inner (modes hn r δ α),← (basis hn r 0).sum_inner_mul_inner]
  simp only [mixed,change_radius hn r hd]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (basis hn r 0 i) (expand (modes hn r δ α) y)]

theorem change_cost (hd : 0 < δ) (ha : 0 ≤ α) (hw : ∀ i, 0 < rate hn r δ α i)
    (x y : Index N → ℝ) :
    action hn r δ α (mapModes hn r δ α x) (mapModes hn r δ α y) =
      Mehler.action (rate hn r δ α) δ δ x y := by
  rw [action,change_term hn r hd ha,change_term hn r hd ha,change_mixed hn r hd,
    Mehler.action,← sum_add_distrib,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := sinh_pos_iff.mpr (mul_pos hd (hw i))
  rw [Mehler.cost,Mehler.width]
  field_simp

end KSVacuum.Oscillator.Mesh
