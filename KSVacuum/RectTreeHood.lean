import KSVacuum.RectTreePeriodic

/-!
# Counting lifted neighborhoods with multiplicities even on short tori
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
variable {X Y : ℕ} {α : ℝ} (p : g.Repeats N X) (q : f.Repeats M Y)
  (j : CompleteGrid g f c B α) (hc : 0 < c)
open Finset

theorem hood_translate (F : Energy.Lattice → ℝ) :
    ∑ t ∈ hood v, F (v.1,t) = ∑ t ∈ hood 0, F (v + (0,t)) := by
  symm
  refine sum_bij (fun t _ => v.2+t) ?_ ?_ ?_ ?_
  · intro t b
    simp only [hood,mem_product,mem_Icc,Prod.snd_zero,Prod.fst_zero,
      Prod.fst_add,Prod.snd_add] at b ⊢
    omega
  · exact fun _ _ _ _ w => add_left_cancel w
  · intro t b
    refine ⟨t-v.2,?_,by simp⟩
    simp only [hood,mem_product,mem_Icc,Prod.snd_zero,Prod.fst_zero,
      Prod.fst_sub,Prod.snd_sub] at b ⊢
    omega
  intro t _
  change F (v.1+0,v.2+t) = _
  rw [add_zero]

theorem hood_size : (hood 0).card = 225 := by
  simp [hood,Int.card_Icc]

theorem project_neighbor (t : Point) :
    project N M T (root x + (0,t)) = x + ((t.1:ZMod N),(t.2:ZMod M),0) := by
  rcases x with ⟨x,y,z⟩
  simp [project,root,Prod.mk_add_mk]

theorem hood_sum (F : Vert N M T → ℝ) :
    (∑ x : Vert N M T, ∑ t ∈ hood 0, F (project N M T (root x + (0,t)))) =
      225 * ∑ x, F x := by
  have r (t : Point) :
      ∑ x : Vert N M T, F (project N M T (root x + (0,t))) = ∑ x, F x := by
    simp only [project_neighbor]
    exact Equiv.sum_comp (Equiv.addRight _) F
  rw [Finset.sum_comm]
  simp only [r,Finset.sum_const,hood_size,nsmul_eq_mul,Nat.cast_ofNat]

end KSVacuum.Haar.Forest.Rect.TreeChart
