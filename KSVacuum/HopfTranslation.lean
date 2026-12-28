import KSVacuum.TensorCut
import KSVacuum.OrthonormalSum

/-!
# Induction and translation stability of the one-link polynomial filtration
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Physical.Test Finset
open scoped InnerProductSpace ComplexConjugate

variable {n k : ℕ} {f g : Functions₁}

theorem polys_induct {P : ℕ → Functions₁ → Prop} (h : f ∈ polys n)
    (one : P 0 1) (zero : ∀ n, P n 0)
    (mono : ∀ {k n g}, k ≤ n → P k g → P n g)
    (step : ∀ {n g} (a : ℍ), P n g → P (n+1) (letter a * g))
    (add : ∀ {n g h}, P n g → P n h → P n (g+h))
    (smul : ∀ {n g} (z : ℂ), P n g → P n (z • g)) :
    P n f := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,hd,rfl⟩ := hy
    refine mono hd ?_
    suffices k : ∀ s : Finset (Fin 4),
        P (∑ i ∈ s, d i) (∏ i ∈ s, letter (frame4 i) ^ d i) from k univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty,Finset.prod_empty] using one
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi,add_comm]
      generalize d i = j
      induction j with
      | zero => rwa [pow_zero,one_mul,Nat.add_zero]
      | succ j ij =>
        rw [pow_succ',mul_assoc,← Nat.add_assoc]
        exact step _ ij
  | zero => exact zero n
  | add g h _ _ hg hh => exact add hg hh
  | smul z g _ hg => exact smul z hg

def shift (p : GroupQ) : Functions₁ →ₗ[ℂ] Functions₁ where
  toFun f := ⟨fun q => f (q*p),f.continuous.comp (continuous_id.mul continuous_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_letter (p : GroupQ) (a : ℍ) (g : Functions₁) :
    shift p (letter a * g) = letter (a * star (reprQ p)) * shift p g := by
  ext1 q
  change (⟪a,reprQ (q*p)⟫_ℝ:ℂ) * g (q*p) =
    (⟪a * star (reprQ p),reprQ q⟫_ℝ:ℂ) * g (q*p)
  rw [map_mul,Quaternion.inner_def,Quaternion.inner_def,star_mul,mul_assoc]

theorem shift_mem (p : GroupQ) (h : f ∈ polys n) : shift p f ∈ polys n := by
  refine polys_induct (P := fun k g => shift p g ∈ polys k) h (const_mem 0)
    (fun _ => by rw [map_zero]; exact Submodule.zero_mem _) (fun l k => polys_mono l k)
    ?_ ?_ ?_
  · intro k g a hg
    rw [shift_letter]
    exact letter_mul _ hg
  · intro k g h hg hh
    rw [map_add]
    exact Submodule.add_mem _ hg hh
  intro k g z hg
  rw [map_smul]
  exact Submodule.smul_mem _ _ hg

end KSVacuum.Quadrature.Hopf
