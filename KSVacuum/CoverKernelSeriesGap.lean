import KSVacuum.CoverKernelStencils
import KSVacuum.CoverKernelDuplicate
import KSVacuum.CoverKernelLattice

/-!
# Cover positivity and determinant control for a summable action
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
open Coordinates Haar.Forest.Rect.Jets
variable {T I : Type} {A Ω : T → Type}
variable [Fintype I] [∀ t, Fintype (A t)] [∀ t, Fintype (Ω t)]
variable {p : ∀ t, Ω t → A t → Lift I} {F : ∀ t, Ω t → (A t → ℝ) → ℝ}
variable {v : I → ℝ} {n m l k r : ℕ} {α c C : ℝ} {d : I → Grid.Sites n m l}

open scoped MatrixOrder
variable [DecidableEq I] {b : ℕ → ∀ t, Ω t → ℝ}
variable (s : Stencils 2 F b) (a : 0 < α) (c₀ : 0 ≤ C)
    (w : ∀ i, Mass (fun t => price d α (p t) (F t) v i) C)
include s a c₀ w

theorem full_intertwines (r : ℕ) [NeZero r] :
    Intertwines Prod.fst (Coordinates.matrix (fun y => ∑' t, action (p t) (F t) y) v)
      (Coordinates.matrix (fun y => ∑' t, repeated r (p t) (F t) y) (duplicate I r v)) := by
  have h : ∀ t u, ContDiffAt ℝ 2 (F t u) (sample (p t u) v) :=
    fun t u => (s.smooth t u).contDiffAt
  have m := (billed_hessian a.le c₀ w).rows
  have f := intertwines_box m (full_invariant p F v).joint.compatible r
  change Intertwines Prod.fst ((quotient I).matrix (full p F v))
    ((box I r).matrix (full p F v)) at f
  rw [full_periodic h a.le c₀ w (s.periodic p),full_tiled h a.le c₀ w r (s.tiled p r)] at f
  exact f

variable [NeZero n] [NeZero m] [NeZero l]
variable (code : I → Fin k) (e : Function.Injective (fun i => (d i,code i))) (g : 0 < c)
  (lwr : ∀ r : ℕ, Cube.Matrix.Lower (Coordinates.matrix
    (fun y => ∑' t, repeated (r+1) (p t) (F t) y) (fun x => v x.1)) c)
include code e g lwr

theorem full_coercive : Coercive (grid d) α c C (k*8) 3 (full p F v) := by
  have h : ∀ t u, ContDiffAt ℝ 2 (F t u) (sample (p t u) v) :=
    fun t u => (s.smooth t u).contDiffAt
  have j := full_invariant p F v
  have m : Rows (grid d) α C (full p F v) := (billed_hessian a.le c₀ w).rows
  have t : ∀ r : ℕ, ((box I (r+1)).matrix (full p F v)).IsHermitian := by
    intro r
    rw [full_tiled h a.le c₀ w _ (s.tiled p _)]
    exact Coordinates.symmetric (s.tiled p _).regular.contDiffAt
  have u := symmetric_limit (J:=fun r => Copies I (r+1)) (fun r => box I (r+1))
    (box_separation d) m a (fun _ => (j.copies _).compatible) t
  refine tiled_coercive code e a g m u j (fun r => ?_)
  rw [full_tiled h a.le c₀ w _ (s.tiled p _)]
  exact lwr r

theorem full_logarithm :
    let H := Coordinates.matrix (fun y => ∑' t, action (p t) (F t) y) v
    let K := (C+1) * bill (k*8) α c C 3
    H.PosDef ∧ ∃ L, Rows (grid d) (decay α c C/2) K L ∧
      (quotient I).matrix L = cfc log H ∧
      |log H.det - (quotient I).fundamental L| ≤ Fintype.card I *
        (exp (-(decay α c C/2)*(shortest n m l:ℝ))*K) := by
  have h : ∀ t u, ContDiffAt ℝ 2 (F t u) (sample (p t u) v) :=
    fun t u => (s.smooth t u).contDiffAt
  have f := full_coercive s a c₀ w code e g lwr
  have j := (full_invariant p F v).joint.compatible
  have t : ((quotient I).matrix (full p F v)).IsHermitian := by
    rw [full_periodic h a.le c₀ w (s.periodic p)]
    exact Coordinates.symmetric (s.periodic p).regular.contDiffAt
  have u := f.posDef j t
  obtain ⟨L,m,z⟩ := f.logarithm_exists
  obtain ⟨q,y⟩ := z I (quotient _) j u
  dsimp only
  rw [← full_periodic h a.le c₀ w (s.periodic p)]
  exact ⟨u,L,m,q,y _ (separated d)⟩

end Sheets

end KSVacuum.Hessian.Cover
