import KSVacuum.SamplingIsometry
import KSVacuum.LinkDegrees

/-!
# One-link polynomials with the total-degree cutoff

The polynomial space uses the four real quaternion coordinates. We
allow any linear functional on a link, and impose the degree bound on
their products before restricting to the unit sphere.
-/

noncomputable section
open Finset MeasureTheory Module
open scoped InnerProductSpace Quaternion
namespace KSVacuum.Physical.Tensor
open Test Haar Quadrature

abbrev Functions₁ := C(GroupQ,ℂ)
abbrev Single := Lp ℂ 2 probability

def letter (a : ℍ) : Functions₁ :=
  ⟨fun q => (⟪a,reprQ q⟫_ℝ : ℂ),Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_subtypeVal)⟩

def power (d : Fin 4 → ℕ) := ∏ i, letter (frame4 i) ^ d i

def polys (n : ℕ) := Submodule.span ℂ {f | ∃ d : Fin 4 → ℕ, ∑ i, d i ≤ n ∧ f = power d}

variable {n : ℕ} {f : Functions₁}

theorem const_mem (n : ℕ) : (1 : Functions₁) ∈ polys n :=
  Submodule.subset_span ⟨0,by simp,by simp [power]⟩

theorem power_mul (i : Fin 4) (d : Fin 4 → ℕ) :
    letter (frame4 i) * power d = power (fun j => (if i = j then 1 else 0) + d j) := by
  simp only [power,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ h => by rw [ite_eq_right h.symm,pow_zero])]
  simp

theorem coordinate_mul (i : Fin 4) (hf : f ∈ polys n) :
    letter (frame4 i) * f ∈ polys (n+1) := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,hd,rfl⟩ := hy
    refine Submodule.subset_span ⟨_,?_,power_mul i d⟩
    simp only [sum_add_distrib]
    simpa [add_comm] using (Nat.add_le_add_left hd 1)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem letter_mul (a : ℍ) (hf : f ∈ polys n) :
    letter a * f ∈ polys (n+1) := by
  have e : letter a = ∑ i, (⟪a,frame4 i⟫_ℝ:ℂ) • letter (frame4 i) := by
    ext1 q
    simp [letter,expand4 a (reprQ q)]
  rw [e,sum_mul]
  exact (polys _).sum_mem fun i _ => by
    rw [smul_mul_assoc]
    exact (polys _).smul_mem _ (coordinate_mul i hf)

def indexed (d : Index n) := power (fun i => d i)

theorem polys_bound (n : ℕ) :
    polys n ≤ Submodule.span ℂ (Set.range (indexed (n := n))) := by
  apply Submodule.span_le.mpr
  rintro f ⟨d,hd,rfl⟩
  exact Submodule.subset_span ⟨fun i => ⟨d i,Nat.lt_succ_of_le
    ((single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hd)⟩,rfl⟩

instance finite_polys (n : ℕ) : FiniteDimensional ℂ (polys n) := by
  let _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (indexed (n := n)))) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le (polys_bound n)

theorem polys_dim (n : ℕ) : finrank ℂ (polys n) ≤ (n+1)^4 := by
  classical
  let _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (indexed (n := n)))) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  apply (Submodule.finrank_mono (polys_bound n)).trans
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_card]
  apply (Fintype.card_range_le _).trans
  simp [Index]

theorem polys_mono {k : ℕ} (h : n ≤ k) : polys n ≤ polys k := by
  apply Submodule.span_le.mpr
  rintro g ⟨d,hd,rfl⟩
  exact Submodule.subset_span ⟨d,hd.trans h,rfl⟩

end KSVacuum.Physical.Tensor
