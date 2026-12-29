import KSVacuum.CoverKernelMass

/-!
# Products of exponentially summable rows on the cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}

/-- We keep all cover labels before dividing out the periods. -/
def charged (G : Grid X) (α : ℝ) (A : X → X → ℝ) (x y : X) :=
  exp (α * G.d x y) * |A x y|

structure Rows (G : Grid X) (α C : ℝ) (A : X → X → ℝ) : Prop where
  rate : 0 ≤ α
  pos : 0 ≤ C
  total : ∀ x, Mass (charged G α A x) C

def comp (A B : X → X → ℝ) (x z : X) := ∑' y, A x y * B y z

namespace Rows

theorem plain (a : Rows G α C A) (x : X) : Mass (fun y => |A x y|) C :=
  (a.total x).mono (fun _ => abs_nonneg _) fun y =>
    le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (mul_nonneg a.rate (G.nonneg x y)))

theorem summable (a : Rows G α C A) (x : X) : Summable (A x) :=
  ((a.plain x).dominates (g := A x) fun _ => le_rfl).1

theorem double (a : Rows G α C A) (b : Rows G α D B) (x : X) :
    Mass (fun p : X × X => |A x p.1| * |B p.1 p.2|) (C*D) := by
  rw [mul_comm C]
  exact (a.plain x).pairs (b := fun y z => |B y z|) b.pos b.plain

theorem entry (a : Rows G α C A) (b : Rows G α D B) (x z : X) :
    charged G α (comp A B) x z ≤
      ∑' y, charged G α A x y * charged G α B y z := by
  have u := (a.total x).pairs b.pos b.total
  have v := u.summable.prod_symm.prod_factor z
  have k : Mass (fun y => charged G α A x y * charged G α B y z)
      (∑' y, charged G α A x y * charged G α B y z) :=
    ⟨fun y => mul_nonneg ((a.total x).nonneg y) ((b.total y).nonneg z),v,le_rfl⟩
  have e (y : X) : |exp (α * G.d x z) * (A x y * B y z)| ≤
      charged G α A x y * charged G α B y z := by
    rw [abs_mul,abs_of_pos (exp_pos _),abs_mul,charged,charged,mul_mul_mul_comm,← exp_add,
      ← mul_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (G.tri x y z) a.rate)) (by positivity)
  have w := (k.dominates e).2
  rw [tsum_mul_left,abs_mul,abs_of_pos (exp_pos _)] at w
  exact w

theorem product (a : Rows G α C A) (b : Rows G α D B) :
    Rows G α (C*D) (comp A B) := by
  refine ⟨a.rate,mul_nonneg a.pos b.pos,fun x => ?_⟩
  rw [mul_comm C]
  exact ((a.total x).pairs b.pos b.total).by_second.mono
    (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)) (a.entry b x)

end Rows

end KSVacuum.Hessian.Cover
