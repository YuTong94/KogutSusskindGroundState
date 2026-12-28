import KSVacuum.HessianTorus

/-!
# Several coordinates at a site, with nonconstant multiplicity
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

namespace Grid
variable {n m l r : ℕ} [NeZero n] [NeZero m] [NeZero l]
variable {F : Grid J} {p : I → J}

def pull (F : Grid J) (p : I → J) : Grid I where
  dist i j := F.dist (p i) (p j)
  self i := F.self (p i)
  sym i j := F.sym (p i) (p j)
  triangle i j k := F.triangle (p i) (p j) (p k)

theorem pull_upper (F : Grid J) (b : I → Fin k)
    (e : Function.Injective (fun i => (p i,b i))) (R : ℝ) (i : I) :
    (F.pull p).count R i ≤ k * F.count R (p i) := by
  have l : ((F.pull p).ball R i).card ≤ ((F.ball R (p i)) ×ˢ (univ : Finset (Fin k))).card := by
    refine card_le_card_of_injOn _ ?_ e.injOn
    exact fun _ h => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,mem_univ _⟩
  rw [card_product,card_univ,Fintype.card_fin,mul_comm] at l
  unfold count
  exact_mod_cast l

theorem pull_lower (F : Grid J) (e : Function.Surjective p) (R : ℝ) (i : I) :
    F.count R (p i) ≤ (F.pull p).count R i := by
  obtain ⟨f,u⟩ := e.hasRightInverse
  rw [count,count,Nat.cast_le]
  refine card_le_card_of_injOn f ?_ u.injective.injOn
  intro j h
  have v : F.d j (p i) < R := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change F.d (p (f j)) (p i) < R
  rwa [u j]

theorem Doubling.pull (d : F.Doubling R C) (hc : 0 ≤ C) (b : I → Fin k)
    (e : Function.Injective (fun i => (p i,b i))) (u : Function.Surjective p) :
    (F.pull p).Doubling R (k*C) := by
  intro i
  rw [mul_assoc]
  exact (F.pull_upper b e R i).trans (mul_le_mul_of_nonneg_left
    ((d _).trans (mul_le_mul_of_nonneg_left (F.pull_lower u _ _) hc)) (by positivity))

theorem Volume.pull (d : F.Volume V r) (b : I → Fin k)
    (e : Function.Injective (fun i => (p i,b i))) : (F.pull p).Volume (k*V) r := by
  intro i m
  rw [mul_assoc]
  exact (F.pull_upper b e _ i).trans (mul_le_mul_of_nonneg_left (d _ m) (by positivity))

abbrev Sites (n m l : ℕ) := ZMod n × ZMod m × ZMod l

theorem spacetime (p : I → Sites n m l) (b : I → Fin k)
    (e : Function.Injective (fun i => (p i,b i))) (u : Function.Surjective p) (r : ℕ) :
    let T := (torus n m l).pull p
    T.Doubling (2*(r:ℝ)) (k*64) ∧ T.Growth (k*8) 3 :=
  ⟨(torus_doubling _ _ _ _).pull (by norm_num) b e u,((torus_volume _ _ _).pull b e).growth⟩

end Grid
end KSVacuum.Hessian
