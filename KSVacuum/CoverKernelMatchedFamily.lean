import KSVacuum.CoverKernelCorrespondence
import KSVacuum.VarianceRootExteriorSplit

/-!
# The scalar recursion with each root retained on its own mesh
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}

open Perturbed.Variance.Roots
variable [Fintype X] [Fintype Y]

variable (h : Correspondence G H p q ρ σ L V D d)
    (a : 0 < α) (b : 0 < β) (t : α ≤ β)
    (r : 0 < R) (s : 0 ≤ B) (c : 0 ≤ C)

variable {U : Fields I} {Z : Fields J}
    {W : X → Fields I} {T : Y → Fields J}
    {n k m u w₀ : ℕ}


/-- The two properties of the split variance recursion used for period transfer. -/
structure Family (G : Grid I) (β B : ℝ) (ρ : X → I) (U : Fields I) (W : X → Fields I) :
    Prop where
  decompose : ∀ n r x i, grad i (coeff U n r) x = ∑ k, grad i (portion U (W k) n r) x
  estimate : ∀ n ≤ 2, ∀ r, n+r ≤ 3 → ∀ k,
    LocalTest G β B (ρ k) (portion U (W k) n r)

def Transferred (H : Grid J) (p : J → I) (q : Y → X) (σ : Y → J)
    (L R α C : ℝ) (k : ℕ) (U : Fields I) (W : X → Fields I)
    (Z : Fields J) (T : Y → Fields J) :=
  ∀ n ≤ k, ∀ r, n+r ≤ 3 → ∀ i, Similar H p (σ i) L R α C
    (portion U (W (q i)) n r) (portion Z (T i) n r)

theorem family_of_split (b : 0 < β) (g : G.Growth V d) (v : 0 ≤ V)
    (s : 0 ≤ B) (o : Occupancy ρ D) (m : 0 ≤ D) {p₀ : (I → ℝ) → I → ℝ}
    (l : Split p₀ U W) (u : ∀ x k r, Test x 8 (attenuate G β (ρ k)) B (W k r)) :
    Family G (β/4/4/4) (interiorPrice V β B D d) ρ U W := by
  constructor
  · intro n r x i
    rw [l.components,grad_sum (F := fun k => portion U (W k) n r) (fun k _ => l.regular k n r)]
  intro n hn r hr k x
  exact (l.interior b g v s o m u k x).one n hn r hr

theorem Family.total (f : Family G β B ρ U W) (b : 0 < β) (g : G.Growth V d) (v : 0 ≤ V)
    (s : 0 ≤ B) (o : Occupancy ρ D) (m : 0 ≤ D) (e : n ≤ 2) (l : n+k ≤ 3)
    (x : I → ℝ) (i : I) :
    |grad i (coeff U n k) x| ≤ gradientFold V β B D d := by
  rw [f.decompose]
  exact gradient_total b g v s o m i (fun j => f.estimate n e k l j x)

end Compare

end KSVacuum.Hessian.Cover
