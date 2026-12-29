import KSVacuum.EllipticPeriodicLift
import KSVacuum.EllipticPeriodicNormalization

/-!
# The number of square copies and the pullback of elastic forces
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}

omit [NeZero N] [NeZero M] in
theorem count_pos : 0 < (copies h q).card :=
  card_pos.mpr ⟨0,(mem_copies h q _).mpr (map_zero _)⟩

omit [NeZero T] [NeZero N] [NeZero M] [NeZero L] in
theorem project_surj : Function.Surjective (project (T := T) h q) := by
  intro v
  exact ⟨Energy.quotient T L L (representative v),(project_grid h q T _).trans (representative_eq _)⟩

theorem sum_copies (F : Rect T N M → ℂ) :
    ∑ w : Rect T L L, F (project h q w) = ((copies h q).card:ℂ) * ∑ v, F v := by
  calc
    _ = ∑ w : Rect T L L, ∑ v, if project h q w = v then F v else 0 := by simp
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      obtain ⟨u,rfl⟩ := project_surj h q v
      simp_rw [indicators h q u]
      rw [sum_comm]
      simp

omit [NeZero N] [NeZero M]

theorem inflate_lift (X : VectorField (Rect T N M) 2) :
    inflate (Energy.quotient T L L) (liftSquare h q X) =
      inflate (Energy.quotient T N M) X := by
  funext z
  simp only [inflate,liftSquare_at,project_grid]

omit [NeZero T] [NeZero L] in
theorem inflate_inj : Function.Injective (inflate (p := 2) (Energy.quotient T N M)) := by
  intro X Y h
  funext i
  apply lp.ext
  funext v
  have d := congrFun h ((representative v).1,i,(representative v).2)
  simp only [inflate,Prod.mk.eta,representative_eq] at d
  exact d

theorem operator_lift (k : ℕ) (hc : 0 < c) (X : VectorField (Rect T N M) 2) :
    operator (rectFrame T L L) k c (liftSquare h q X) =
      liftSquare h q (operator (rectFrame T N M) k c X) := by
  apply inflate_inj
  rw [rectFrame,rectFrame,inflated_operator _ _ k hc,inflate_lift,inflate_lift,
    inflated_operator _ _ k hc]

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
