import KSVacuum.PWLift

/-!
# Interpretation of the lifted step on the split lattice configuration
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

theorem synthesis {ι : Type} [Fintype ι] (x : Register ι) :
    ∑ i, x i • EuclideanSpace.basisFun ι ℂ i = x :=
  (EuclideanSpace.basisFun ι ℂ).sum_repr x

def term (i : Labels N m n) := (∏ a, phi (i.1 a) (u a)) * (∏ e, phi (i.2 e) (v e))

def realize : Register (Labels N m n) →ₗ[ℂ] ℂ where
  toFun x := ∑ i, x i * term u v i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_assoc]

theorem realize_basis (i : Labels N m n) :
    realize u v (EuclideanSpace.basisFun _ ℂ i) = term u v i := by
  change (∑ j, (EuclideanSpace.basisFun _ ℂ i) j * term u v j) = _
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
    simp [EuclideanSpace.basisFun_apply,hj])]
  simp [EuclideanSpace.basisFun_apply]

namespace Step

variable (g : Step N)

def update := Function.update v g.free (shear g.side (u g.tree) (v g.free))

def spectators (i : Labels N m n) :=
  (∏ a ∈ univ.erase g.tree, phi (i.1 a) (u a)) *
  (∏ e ∈ univ.erase g.free, phi (i.2 e) (v e))

theorem factor (i : Labels N m n) :
    term u v i = pairValue (g.read i) (u g.tree) (v g.free) * g.spectators u v i := by
  rw [term,← mul_prod_erase _ _ (mem_univ g.tree),← mul_prod_erase _ _ (mem_univ g.free),
    pairValue,read,spectators]
  simp only
  ring

theorem scatter_term (i : Labels N m n) (z : Pair (m+n) n) :
    term u v (g.scatter i z) = pairValue z (u g.tree) (v g.free) * g.spectators u v i := by
  rw [g.factor,g.read_scatter,spectators,spectators]
  refine congrArg (fun t : ℂ => pairValue z (u g.tree) (v g.free) * t) ?_
  refine congrArg₂ (fun x y : ℂ => x*y) ?_ ?_
  · refine prod_congr rfl fun a ha => ?_
    simp only [scatter,Function.update_of_ne (mem_erase.mp ha).1,phi_widen]
  · refine prod_congr rfl fun e he => ?_
    simp only [scatter,Function.update_of_ne (mem_erase.mp he).1]

theorem update_term (i : Labels N m n) :
    term u (g.update u v) i = pairValue (g.read i) (u g.tree)
      (shear g.side (u g.tree) (v g.free)) * g.spectators u v i := by
  rw [g.factor,update,Function.update_self,spectators,spectators]
  refine congrArg (fun t : ℂ => pairValue (g.read i) (u g.tree)
    (shear g.side (u g.tree) (v g.free)) * ((∏ a ∈ univ.erase g.tree, phi (i.1 a) (u a))*t)) ?_
  exact prod_congr rfl fun e he => by rw [Function.update_of_ne (mem_erase.mp he).1]

theorem realize_column (i : Labels N m n) :
    realize u v (g.lift m n (EuclideanSpace.basisFun _ ℂ i)) = term u (g.update u v) i := by
  rw [lift_apply,map_sum,update_term,← gate_value,sum_mul]
  exact sum_congr rfl fun z _ => by rw [map_smul,realize_basis,scatter_term,smul_eq_mul,mul_assoc]

theorem realize_lift (x : Register (Labels N m n)) :
    realize u v (g.lift m n x) = realize u (g.update u v) x := by
  nth_rw 1 [← synthesis x]
  rw [map_sum,map_sum]
  simp only [map_smul,realize_column,smul_eq_mul]
  rfl

end Step

end KSVacuum.Physical.PW
