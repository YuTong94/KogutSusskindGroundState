import KSVacuum.MicroHeatBridgeProduct

/-!
# The symmetric magnetic Riemann sum on a free bridge
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type} {m : ℕ}

def weight (a c : ℝ) (V : (I → GroupQ) → ℝ) (P Q : I → GroupQ)
    {m : ℕ} (Z : Walk I m) :=
  exp (-(c/(a*((m:ℝ)+1))) * ((V P + V Q)/2 + ∑ j, V (fun i => Z i j)))

def sliceWeight (a θ : ℝ) (V : (I → GroupQ) → ℝ)
    {m : ℕ} (j : Fin m) (Z : Walk I m) :=
  exp (-(2*θ/a)* V (fun i => Z i j))

variable (a c θ : ℝ) {V : (I → GroupQ) → ℝ} (w : Continuous V)

theorem observe_continuous (j : Fin m) :
    Continuous (fun Z : Walk I m => fun i => Z i j) :=
  continuous_pi fun i => (continuous_apply j).comp (continuous_apply i)

include w in
theorem weight_continuous (P Q : I → GroupQ) (m : ℕ) :
    Continuous (fun Z : Walk I m => weight a c V P Q Z) :=
  (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
    w.comp (observe_continuous j)))).rexp

include w in
theorem sliceWeight_continuous (j : Fin m) :
    Continuous (sliceWeight a θ V j) :=
  (continuous_const.mul (w.comp (observe_continuous j))).rexp

theorem weight_pos (V : (I → GroupQ) → ℝ) (P Q : I → GroupQ) (Z : Walk I m) :
    0 < weight a c V P Q Z := exp_pos _

theorem weight_le_one {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (p : ∀ U, 0 ≤ V U) (P Q : I → GroupQ) (Z : Walk I m) :
    weight a c V P Q Z ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by apply neg_nonpos.mpr; positivity)
    (add_nonneg (div_nonneg (add_nonneg (p P) (p Q)) zero_le_two)
      (sum_nonneg fun _ _ => p _))

theorem walkDensity_continuous [Fintype I] {s : ℝ} (hs : 0 < s)
    {W : Walk I m → ℝ} (hW : Continuous W) (P Q : I → GroupQ) :
    Continuous (walkDensity s P Q W) :=
  Survival.density_cont hW (fun i => density_continuous hs (P i) (Q i) m)

end KSVacuum.Physical.PW.Micro
