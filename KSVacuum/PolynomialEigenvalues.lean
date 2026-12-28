import KSVacuum.PolynomialWaves

/-!
# Identifying the possible electric eigenvalues

A shortest word with nonzero matrix element against the eigenvector
kills every lower term in the Casimir formula. This proves the spectral
bounds even if the words obey linear relations on the sphere.
-/

noncomputable section
open Module Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N n m : ℕ} {hn : 0 < N} {v : States hn .full} {a : ℝ}

def IsLevel (n : ℕ) (a : ℝ) (v : States hn .full) :=
  ∀ w : States hn .full, w.val ∈ space N n →
    electric v w = (a:ℂ) * ⟪v.val,w.val⟫_ℂ

theorem span_orthogonal {s : Set (Functions N)} {u : Hilbert N}
    (h : ∀ f ∈ s, ⟪u,wave N f⟫_ℂ = 0) {f : Functions N} (hf : f ∈ Submodule.span ℂ s) :
    ⟪u,wave N f⟫_ℂ = 0 := by
  induction hf using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => rw [map_zero,inner_zero_right]
  | add a b _ _ ha hb => rw [map_add,inner_add_right,ha,hb,add_zero]
  | smul c a _ ha => rw [map_smul,inner_smul_right,ha,mul_zero]

theorem word_witness (hv : v.val ∈ space N n) (h : v ≠ 0) :
    ∃ k, ∃ w : Word N, w.length = k ∧ Fits w n ∧ ⟪v.val,wave N (word w)⟫_ℂ ≠ 0 := by
  by_contra! hn
  apply h
  apply Subtype.ext
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  obtain ⟨f,hf,e⟩ := hv
  change wave N f = _ at e
  nth_rw 2 [← e]
  apply span_orthogonal _ hf
  rintro g ⟨w,hw,rfl⟩
  exact hn _ w rfl hw

theorem weight_witness (hv : v.val ∈ space N n) (h : v ≠ 0) (l : IsLevel n a v) :
    ∃ w : Word N, Fits w n ∧ ⟪v.val,wave N (word w)⟫_ℂ ≠ 0 ∧ a = value w := by
  classical
  have hw := word_witness hv h
  obtain ⟨w,e,fit,ne⟩ := Nat.find_spec hw
  refine ⟨w,fit,ne,?_⟩
  have z : ⟪v.val,wave N (laplace hn (word w) - (value w:ℂ) • word w)⟫_ℂ = 0 := by
    apply span_orthogonal _ (laplace_lower hn w)
    rintro g ⟨u,rfl,d,lt⟩
    exact by_contra fun h' => Nat.find_min hw (lt.trans_eq e)
      ⟨u,rfl,fun i => (d i).trans (fit i),h'⟩
  have eq := l (basisWord hn w) (of_cut (word_mem fit))
  rw [word_pair] at eq
  rw [map_sub,map_smul,inner_sub_right,inner_smul_right,eq] at z
  exact Complex.ofReal_injective (mul_right_cancel₀ ne (sub_eq_zero.mp z))

theorem weight_nonneg (m : ℕ) : 0 ≤ weight m := by unfold weight; positivity

theorem weight_mono : Monotone weight := by
  intro i j h
  unfold weight
  gcongr

def ceiling (N n : ℕ) : ℝ := 2*(N:ℝ)^2 * weight n

theorem high (hv : v.val ∈ space N n) (h : v ≠ 0) (l : IsLevel n a v) :
    a ≤ ceiling N n := by
  obtain ⟨w,f,_,rfl⟩ := weight_witness hv h l
  apply (sum_le_sum (s := univ) (fun i _ => weight_mono (f i))).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,ceiling,Edge,Fintype.card_prod,
    Sites,show Fintype.card Axis = 2 by decide,Fintype.card_fin]
  exact le_of_eq (by push_cast; ring)

theorem low (hv : v.val ∈ space N n) (h : v ≠ 0) (l : IsLevel n a v)
    (d : v.val ∈ (space N m)ᗮ) : weight (m+1) ≤ a := by
  obtain ⟨w,f,ne,rfl⟩ := weight_witness hv h l
  have b : ¬ Fits w m := fun hm => ne (by
    rw [← inner_conj_symm,(Submodule.mem_orthogonal _ _).mp d _ (of_cut (word_mem hm)),map_zero])
  obtain ⟨i,hi⟩ := not_forall.mp b
  exact (weight_mono (Nat.succ_le_of_lt (lt_of_not_ge hi))).trans
    (single_le_sum (f := fun e => weight (degree w e))
      (fun _ _ => weight_nonneg _) (mem_univ i))

end KSVacuum.Physical.Poly
