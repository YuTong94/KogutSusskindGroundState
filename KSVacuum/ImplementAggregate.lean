import KSVacuum.ImplementKeep
import KSVacuum.ImplementFallback

/-!
# Joint errors for a choice based on all visible records
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection.Implementation
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {δ η : ℝ}

omit [Fintype κ] in
theorem prod_one (f : κ → ℝ) (s : Finset κ) (h : ∀ i, 0 ≤ f i) (q : ∀ i, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 :=
  (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun i _ => h i) (fun i _ => q i)).trans_eq
    (by simp)

variable (j : (κ → α) → κ) (b c : κ → Branches α E)

def aggregate : Branches (κ → α) E where
  u y := retain (fun i => (b i).u (y i)) (j y)
  total := by
    simp only [retain_norm,← prod_pow]
    rw [← Fintype.prod_sum (fun i y => ‖(b i).u y‖^2)]
    exact prod_one _ _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun i => (b i).total)

theorem replace_at (k : κ) (h : (b k).Near (c k) δ) (e : ∀ i, i ≠ k → b i = c i) :
    (aggregate j b).Near (aggregate j c) δ := by
  let f (i : κ) (y : α) := if i = k then ‖(b i).u y - (c i).u y‖ else ‖(b i).u y‖
  have p (y : κ → α) :
      ‖(aggregate j b).u y - (aggregate j c).u y‖^2 ≤ ∏ i, f i (y i)^2 := by
    rw [prod_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (retain_change (fun i => (b i).u (y i)) (fun i => (c i).u (y i)) k (j y)
        (fun i hi => by rw [e i hi])) _
  apply (sum_le_sum (s := univ) (fun y _ => p y)).trans
  rw [← Fintype.prod_sum (fun i y => f i y^2),← mul_prod_erase _ _ (mem_univ k)]
  have he : ∏ i ∈ univ.erase k, (∑ y, f i y^2) ≤ 1 := by
    apply (prod_le_prod₀ (g := fun _ => (1:ℝ))
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_).trans_eq (by simp)
    intro i hi
    simpa only [f,ite_eq_right (mem_erase.mp hi).1] using (b i).total
  apply (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) he).trans
  simpa only [f,ite_true,Branches.Near] using h

def hybrid (s : Finset κ) (i : κ) := if i ∈ s then c i else b i

theorem all_near (hd : 0 ≤ δ) (h : ∀ i, (b i).Near (c i) δ) :
    (aggregate j b).Near (aggregate j c) (Fintype.card κ * δ) := by
  suffices u : ∀ s : Finset κ, (aggregate j b).Near (aggregate j (hybrid b c s))
      (s.card * δ) by
    simpa only [card_univ,show hybrid b c univ = c by ext i; simp [hybrid]] using u univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show hybrid b c ∅ = b by ext i; simp [hybrid]]
    simp [Branches.Near]
  | @insert k s hk ih =>
    have a : (hybrid b c s k).Near (hybrid b c (insert k s) k) δ := by
      simpa [hybrid,hk] using h k
    have t := replace_at j _ _ k a (fun i hi => by simp [hybrid,hi])
    rw [card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact triangle _ _ _ (by positivity) hd ih t

end KSVacuum.Measurement.Selection.Implementation
