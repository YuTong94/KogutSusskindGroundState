import KSVacuum.LocalMatrix

/-!
# Sums of local Hamiltonian terms

The local register and the factorization of the basis may be
different for each term. The label count and mass bounds are
independent of the dimension of each spectator register.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.LCU

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype I] {labels : I → Type} [∀ i, Fintype (labels i)]
  {A : I → E →L[ℂ] E} (d : ∀ i, Decomposition (labels i) (A i))

def assemble : Decomposition (Σ i, labels i) (∑ i, A i) where
  w c := (d c.1).w c.2
  u c := (d c.1).u c.2
  nonneg c := (d c.1).nonneg c.2
  unit c := (d c.1).unit c.2
  eq := by
    rw [combine,Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (d i).eq

theorem assemble_mass : (assemble d).mass = ∑ i, (d i).mass := by
  rw [Decomposition.mass,Fintype.sum_sigma]
  rfl

variable [FiniteDimensional ℂ E] {L R : I → Type}
  [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
  (b : ∀ i, OrthonormalBasis (L i × R i) ℂ E) (a : ∀ i, L i → L i → ℂ)

def localSum := ∑ i, matrixOp (b i) (a i)

abbrev Choices (L : I → Type) := Σ i, Entry (L i)

def decomposition : Decomposition (Choices L) (localSum b a) :=
  assemble (fun i => matrixDecomposition (b i) (a i))

theorem total_bound {D : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i j k, ‖a i j k‖ ≤ B) (hl : ∀ i, Fintype.card (L i) ≤ D) :
    (decomposition b a).mass ≤ (Fintype.card I:ℝ)*D^2*B := by
  refine (assemble_mass (fun i => matrixDecomposition (b i) (a i))).le.trans ?_
  apply le_trans (b := ∑ _ : I, (D:ℝ)^2*B)
  · refine sum_le_sum fun i _ => (entry_bound _ _ (h i)).trans ?_
    gcongr
    exact hl i
  simp [mul_assoc]

theorem choices_bound {D : ℕ} (hl : ∀ i, Fintype.card (L i) ≤ D) :
    Fintype.card (Choices L) ≤ 2*Fintype.card I*D^2 := by
  unfold Choices Entry
  rw [Fintype.card_sigma]
  apply le_trans (b := ∑ _ : I, D*(D*2))
  · refine sum_le_sum fun i _ => ?_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_le_mul (hl i) (Nat.mul_le_mul_right _ (hl i))
  rw [sum_const,card_univ,smul_eq_mul]
  exact le_of_eq (by ring)

theorem segments_bound {D : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i j k, ‖a i j k‖ ≤ B) (hl : ∀ i, Fintype.card (L i) ≤ D) (t : ℝ) :
    (decomposition b a).count t ≤ ⌈|t| * ((Fintype.card I:ℝ)*D^2*B)/Real.log 2⌉₊ + 1 := by
  have hp := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  unfold Decomposition.count
  gcongr
  exact total_bound _ _ hb h hl

end KSVacuum.LCU
