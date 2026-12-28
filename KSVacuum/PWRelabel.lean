import KSVacuum.PWRoute

/-!
# Spin-zero tree inputs and final relabeling into the full cutoff
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open scoped Classical
variable (u : Branch N → GroupQ) (v : Free N → GroupQ)
open Test Poly

def vacuum : Idx 0 := ⟨0,0,0⟩

theorem vacuum_one (q : GroupQ) : phi vacuum q = 1 := by
  change psi (n := 0) 0 0 q = 1
  rw [formula,occupation]
  simp

def initialLabels (i : ResidualIndex N n) : Labels N 0 n := (fun _ => vacuum,i)

theorem initial_value (i : ResidualIndex N n) :
    term u v (initialLabels i) = ∏ e, phi (i e) (v e) := by
  simp only [term,initialLabels,vacuum_one,prod_const_one,one_mul]

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def relabel (f : ι → κ) (h : Function.Injective f) : Register ι →ₗᵢ[ℂ] Register κ :=
  isometry _ ((EuclideanSpace.basisFun κ ℂ).orthonormal.comp f h)

theorem relabel_basis (f : ι → κ) (h : Function.Injective f) (i : ι) :
    relabel f h (EuclideanSpace.basisFun _ ℂ i) = EuclideanSpace.basisFun _ ℂ (f i) :=
  image _ _ _

end

def startRegister (N n : ℕ) : Register (ResidualIndex N n) →ₗᵢ[ℂ] Register (Labels N 0 n) :=
  relabel initialLabels (fun _ _ h => congrArg Prod.snd h)

def combine (a : m ≤ k) (b : n ≤ k) (i : Labels N m n) : Multi N k :=
  fun e => if he : onTree e then widen a (i.1 ⟨e,he⟩) else widen b (i.2 ⟨e,he⟩)

theorem combine_branch (a : m ≤ k) (b : n ≤ k) (i : Labels N m n) (e : Branch N) :
    combine a b i e.val = widen a (i.1 e) := by rw [combine,dite_eq_left e.property]

theorem combine_free (a : m ≤ k) (b : n ≤ k) (i : Labels N m n) (e : Free N) :
    combine a b i e.val = widen b (i.2 e) := by rw [combine,dite_eq_right e.property]

theorem combine_injective (a : m ≤ k) (b : n ≤ k) :
    Function.Injective (combine (N := N) a b) := by
  intro i j h
  apply Prod.ext
  · funext e
    apply widen_injective a
    rw [← combine_branch a b i,← combine_branch a b j,h]
  · funext e
    apply widen_injective b
    rw [← combine_free a b i,← combine_free a b j,h]

theorem combine_value (a : m ≤ k) (b : n ≤ k) (i : Labels N m n) (U : Config N) :
    Tensor.psi (combine a b i) U = term (fun e => U e.val) (fun e => U e.val) i := by
  rw [psi_apply,← Fintype.prod_subtype_mul_prod_subtype onTree]
  simp only [combine_branch,combine_free,phi_widen,term]

theorem padding_ge (N n : ℕ) : n ≤ padding N n := by
  rw [padding]
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*N+1)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

end KSVacuum.Physical.PW
