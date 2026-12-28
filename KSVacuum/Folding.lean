import KSVacuum.HorizontalForm

/-!
# Folding a wave across translates of a positive ground state

The iteration f ↦ |f - δψ| decreases the horizontal form and can
bring any fixed wave arbitrarily close to zero in L². It only uses
almost-everywhere positivity of ψ and the weak eigenvalue equation.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {x u : ℝ}

def foldWave (v ψ : States hn .full) (δ : ℝ) : ℕ → States hn .full
  | 0 => modulus.act v
  | n+1 => modulus.act (foldWave v ψ δ n - (δ:ℂ) • ψ)

theorem fold_positive (v ψ : States hn .full) (δ : ℝ) (n : ℕ) :
    Nonnegative (foldWave v ψ δ n) := by
  cases n <;> rw [foldWave] <;> exact abs_positive _

theorem fold_value (v : States hn .full) {ψ : States hn .full} (h : Nonnegative ψ)
    {δ : ℝ} (hd : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ U ∂law N, ‖(foldWave v ψ δ n).val U‖ ≤
      max (δ*‖ψ.val U‖) (‖v.val U‖ - n*(δ*‖ψ.val U‖)) := by
  induction n with
  | zero =>
    rw [foldWave]
    filter_upwards [modulus_point v] with U e
    simp [e]
  | succ n ih =>
    let w := foldWave v ψ δ n
    rw [foldWave]
    filter_upwards [ih,h,fold_positive v ψ δ n,modulus_point (w-(δ:ℂ) • ψ),
      Lp.coeFn_sub w.val ((δ:ℂ) • ψ.val),Lp.coeFn_smul (δ:ℂ) ψ.val] with U e a b c d f
    change ‖(modulus.act (w - (δ:ℂ) • ψ)).val U‖ ≤ _
    rw [c,Submodule.coe_sub,Submodule.coe_smul_of_tower,d,Pi.sub_apply,f,
      Pi.smul_apply,smul_eq_mul]
    have k : w.val U - (δ:ℂ) * ψ.val U =
        ((‖w.val U‖ - δ*‖ψ.val U‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub,Complex.ofReal_mul,← a,show (‖w.val U‖:ℂ) = w.val U from b.symm]
    rw [k,Complex.norm_real,Real.norm_eq_abs,Nat.cast_succ,abs_le]
    change ‖w.val U‖ ≤ _ at e
    have hb := le_max_left (δ * ‖ψ.val U‖) (‖v.val U‖ - (n+1:ℝ) * (δ*‖ψ.val U‖))
    constructor
    · linarith only [hb,norm_nonneg (w.val U)]
    rcases le_max_iff.mp e with e|e
    · exact le_max_of_le_left (by linarith only [e,mul_nonneg hd (norm_nonneg (ψ.val U))])
    · exact le_max_of_le_right (by linarith only [e])

theorem fold_decrease (hN : 2 ≤ N) (hx : 0 < x) (hu : 0 ≤ u)
    {ψ : States hn .full} (h : ψ ∈ (fullProblem hN hm hx hu).bottom)
    (v : States hn .full) (δ : ℝ) (n : ℕ) :
    let F := horizontalForm hm x u ((fullProblem hN hm hx hu).level 0) (hn := hn)
    F (foldWave v ψ δ n) ≤ F v := by
  induction n with
  | zero => exact horizontal_abs hm hx _ _ _
  | succ n ih =>
    rw [foldWave]
    refine (horizontal_abs hm hx _ _ _).trans ?_
    rw [horizontal_translate hm hN hx hu
      ((fullProblem hN hm hx hu).bottom.smul_mem (δ:ℂ) h)]
    exact ih

end KSVacuum.Physical
