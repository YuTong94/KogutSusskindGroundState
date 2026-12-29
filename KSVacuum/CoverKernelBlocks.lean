import KSVacuum.CoverKernelAlgebra

/-!
# Summing a family of pinned rows without a separate uniform bound on each term
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {T : Type} {f : T → ℝ} {u : T → X → ℝ} {w : X → ℝ}

namespace Mass

theorem blocks (a : Mass f C) (b : ∀ t, Mass (u t) (f t)) :
    Mass (Function.uncurry u) C := by
  have v : Mass (fun t => ∑' x, u t x) C :=
    a.mono (fun t => tsum_nonneg (b t).nonneg) (fun t => (b t).bound)
  have z (p : T × X) : 0 ≤ Function.uncurry u p := (b p.1).nonneg p.2
  have r := (summable_prod_of_nonneg (f:=Function.uncurry u) z).mpr
    ⟨fun t => (b t).summable,v.summable⟩
  exact ⟨z,r,r.tsum_prod.trans_le v.bound⟩

theorem absolute_blocks (a : Mass f C) (b : ∀ t, Mass (fun x => |u t x|) (f t)) :
    Summable (Function.uncurry u) :=
  ((a.blocks (u:=fun t x => |u t x|) b).dominates (fun _ => le_rfl)).1

theorem weighted (a : Mass f C) (b : ∀ t, Mass (fun x => w x * |u t x|) (f t))
    (p : ∀ x, 0 ≤ w x) : Mass (fun x => w x * |∑' t, u t x|) C := by
  let U (t : T) (x : X) := w x * |u t x|
  have m : Mass (Function.uncurry U) C := a.blocks b
  refine m.by_second.mono (fun x => mul_nonneg (p x) (abs_nonneg _)) fun x => ?_
  have v : Mass (fun t => U t x) (∑' t, U t x) :=
    ⟨fun t => (b t).nonneg x,m.summable.prod_symm.prod_factor x,le_rfl⟩
  rw [← abs_of_nonneg (p x),← abs_mul,← tsum_mul_left]
  exact (v.dominates (fun t => by unfold U; rw [abs_mul,abs_of_nonneg (p x)])).2

theorem exchange (a : Mass f C) (b : ∀ t, Mass (fun x => |u t x|) (f t))
    {g : T → ℝ} (v : ∀ t, HasSum (u t) (g t)) :
    HasSum (fun x => ∑' t, u t x) (∑' t, g t) := by
  have m := a.absolute_blocks b
  have k : Summable (fun x => ∑' t, u t x) := m.prod_symm.prod
  have e : (∑' x, ∑' t, u t x) = ∑' t, g t :=
    m.tsum_comm.trans (tsum_congr fun t => (v t).tsum_eq)
  exact e ▸ k.hasSum

end Mass

end KSVacuum.Hessian.Cover
