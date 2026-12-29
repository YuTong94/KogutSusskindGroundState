import KSVacuum.CoverKernelPencil

/-!
# Associativity for the products of infinite matrices required in the resolvent identity
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {J : X → X → ℝ} {E β : ℝ}

theorem Mass.single {f : X → ℝ} (h : Mass f C) (x : X) : f x ≤ C :=
  (h.summable.le_tsum x (fun i _ => h.nonneg i)).trans h.bound

theorem Rows.absolute (a : Rows G α C A) (x y : X) : |A x y| ≤ C :=
  (a.plain x).single y

theorem Rows.lower (a : Rows G α C A) (p : 0 ≤ β) (v : β ≤ α) : Rows G β C A := by
  refine ⟨p,a.pos,fun x => (a.total x).mono (fun _ =>
    mul_nonneg (exp_pos _).le (abs_nonneg _)) ?_⟩
  exact fun y => mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right v (G.nonneg x y))) (abs_nonneg _)

theorem Rows.inner (a : Rows G α C A) (b : Rows G α D B) (x z : X) :
    Summable (fun y => A x y * B y z) := by
  refine (((a.plain x).scale b.pos).dominates ?_).1
  intro y
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (b.absolute y z) (abs_nonneg _)

theorem Rows.assoc (a : Rows G α C A) (b : Rows G α D B) (c : Rows G α E J) :
    comp (comp A B) J = comp A (comp B J) := by
  ext x w
  let f (y z : X) := A x y * B y z * J z w
  have t : Summable (Function.uncurry f) := by
    refine (((a.double b x).scale c.pos).dominates ?_).1
    rintro ⟨y,z⟩
    change |A x y * B y z * J z w| ≤ E * (|A x y| * |B y z|)
    rw [abs_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (c.absolute z w) (by positivity)
  have l (z : X) : comp A B x z * J z w = ∑' y, f y z := by
    rw [comp,← tsum_mul_right]
  have r (y : X) : A x y * comp B J y w = ∑' z, f y z := by
    rw [comp,← tsum_mul_left]
    exact tsum_congr fun z => (mul_assoc ..).symm
  exact (tsum_congr l).trans (t.tsum_comm.trans (tsum_congr r).symm)

theorem comp_unit (A : X → X → ℝ) : comp A unit = A := by
  ext x y
  simp [comp,unit,mul_ite]

theorem unit_comp (A : X → X → ℝ) : comp unit A = A := by
  ext x y
  simp [comp,unit,ite_mul]

theorem Rows.comp_sub (a : Rows G α C A) (b : Rows G α D B) (c : Rows G α E J) :
    comp A (B - J) = comp A B - comp A J := by
  ext x z
  simp only [comp,Pi.sub_apply,mul_sub,(a.inner b x z).tsum_sub (a.inner c x z)]

theorem Rows.sub_comp (a : Rows G α C A) (b : Rows G α D B) (c : Rows G α E J) :
    comp (A - B) J = comp A J - comp B J := by
  ext x z
  simp only [comp,Pi.sub_apply,sub_mul,(a.inner c x z).tsum_sub (b.inner c x z)]

end KSVacuum.Hessian.Cover
