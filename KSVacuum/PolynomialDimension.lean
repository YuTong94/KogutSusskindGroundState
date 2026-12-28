import KSVacuum.PolynomialSpace

/-!
# A dimension bound for a product polynomial cutoff

The spanning family is indexed by four exponents in {0,...,n} per
link. Linear dependencies from the sphere equations are harmless.
-/

noncomputable section
open Finset Module
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Test
open Haar

def frame4 (i : Fin 4) : ℍ :=
  ⟨if i = 0 then 1 else 0,if i = 1 then 1 else 0,
    if i = 2 then 1 else 0,if i = 3 then 1 else 0⟩

theorem expand4 (a b : ℍ) :
    ⟪a,b⟫_ℝ = ∑ i, ⟪a,frame4 i⟫_ℝ * ⟪frame4 i,b⟫_ℝ := by
  simp [Fin.sum_univ_four,Quaternion.inner_def,frame4]

abbrev Position (N : ℕ) := Edge N × Fin 4
abbrev Box (N n : ℕ) := Position N → Fin (n+1)

variable {N n : ℕ} {w : Word N}

def monomial (d : Position N → ℕ) :=
  ∏ t, coord t.1 (frame4 t.2) ^ d t

def boxWord (d : Box N n) := monomial fun t => (d t).val

def spanBox (w : Word N) : Submodule ℂ (Functions N) :=
  Submodule.span ℂ {f | ∃ d : Position N → ℕ, (∀ t, d t ≤ degree w t.1) ∧ f = monomial d}

theorem multiply_one (t : Position N) (d : Position N → ℕ) :
    coord t.1 (frame4 t.2) * monomial d =
      monomial (fun i => (if t = i then 1 else 0) + d i) := by
  simp only [monomial,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem t (mem_univ _) (fun i _ h => by rw [ite_eq_right h.symm,pow_zero])]
  simp

theorem spanBox_step (p : Letter N) (i : Fin 4) {f : Functions N} (h : f ∈ spanBox w) :
    coord p.1 (frame4 i) * f ∈ spanBox (p::w) := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨d,hd,rfl⟩ := ha
    apply Submodule.subset_span
    refine ⟨_,?_,multiply_one (p.1,i) d⟩
    intro t
    rw [degree]
    refine Nat.add_le_add ?_ (hd t)
    split
    · next he => rw [← he,ite_eq_left rfl]
    · exact Nat.zero_le _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem word_spanBox (w : Word N) : word w ∈ spanBox w := by
  induction w with
  | nil =>
    apply Submodule.subset_span
    exact ⟨0,fun _ => Nat.zero_le _,by simp [monomial,word]⟩
  | cons p w ih =>
    have e : atom p = ∑ i, (⟪p.2,frame4 i⟫_ℝ:ℂ) • coord p.1 (frame4 i) := by
      ext1 U
      simp [atom,coord_eval,expand4 p.2 (reprQ (U p.1))]
    rw [word,e,sum_mul]
    exact (spanBox _).sum_mem fun i _ => by
      rw [smul_mul_assoc]
      exact (spanBox _).smul_mem _ (spanBox_step p i ih)

theorem box_bound (N n : ℕ) : cut N n ≤
    Submodule.span ℂ (Set.range (boxWord (N := N) (n := n))) := by
  apply Submodule.span_le.mpr
  rintro f ⟨w,hw,rfl⟩
  suffices h : spanBox w ≤ Submodule.span ℂ (Set.range (boxWord (N := N) (n := n))) from
    h (word_spanBox w)
  apply Submodule.span_le.mpr
  rintro f ⟨d,hd,rfl⟩
  exact Submodule.subset_span ⟨fun t => ⟨d t,Nat.lt_succ_of_le ((hd t).trans (hw t.1))⟩,rfl⟩

instance span_finite (N n : ℕ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (boxWord (N := N) (n := n)))) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

instance cut_finite (N n : ℕ) : FiniteDimensional ℂ (cut N n) := by
  have u := box_bound N n
  exact Submodule.finiteDimensional_of_le u

theorem cut_dimension (N n : ℕ) : finrank ℂ (cut N n) ≤ (n+1)^(8*N^2) := by
  classical
  apply (Submodule.finrank_mono (box_bound N n)).trans
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_card]
  apply (Fintype.card_range_le _).trans
  simp only [Box,Fintype.card_fun,Fintype.card_fin,Position,Edge,Fintype.card_prod,
    Sites,show Fintype.card Axis = 2 by decide]
  exact le_of_eq (by congr 1; ring)

end KSVacuum.Physical.Test
