import KSVacuum.EllipticEstimates

/-!
# Covering a larger averaging stencil by translated squares on a torus
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}
variable {y : Site N} {u' : Nodes N} {F : ℝ → ℝ}
open Hessian

def signStep (N r : ℕ) (b : Bool) : ZMod N := if b then r else -(r:ZMod N)

theorem step_dist (r : ℕ) (b : Bool) (z : ZMod N) :
    (Grid.cycle N).dist (z + signStep N r b) z ≤ r := by
  change ((z + signStep N r b)-z).valMinAbs.natAbs ≤ r
  rw [add_sub_cancel_left,signStep]
  have p := reduction_dist (N := N) (r:ℤ)
  simp only [Int.cast_natCast,Int.natAbs_natCast] at p
  split
  · exact p
  rwa [ZMod.natAbs_valMinAbs_neg]

theorem step_cover {r : ℕ} {z x : ZMod N} (h : (Grid.cycle N).dist x z ≤ 2*r) :
    ∃ b, (Grid.cycle N).dist x (z+signStep N r b) ≤ r := by
  let w := (x-z).valMinAbs
  have t : w.natAbs ≤ 2*r := h
  by_cases p : 0 ≤ w
  · refine ⟨true,?_⟩
    have a := reduction_dist (N := N) (w-r)
    rw [Int.cast_sub,Int.cast_natCast,show (w:ZMod N) = x-z by exact ZMod.coe_valMinAbs _] at a
    change (x-(z+(r:ZMod N))).valMinAbs.natAbs ≤ r
    rw [← sub_sub]
    exact a.trans (by omega)
  refine ⟨false,?_⟩
  have a := reduction_dist (N := N) (w+r)
  rw [Int.cast_add,Int.cast_natCast,show (w:ZMod N) = x-z by exact ZMod.coe_valMinAbs _] at a
  change (x-(z+ -(r:ZMod N))).valMinAbs.natAbs ≤ r
  rw [← sub_sub,sub_neg_eq_add]
  exact a.trans (by omega)

def quadrant (z : Site N) (r : ℕ) (b : Bool × Bool) : Site N :=
  (z.1 + signStep N r b.1,z.2 + signStep N r b.2)

theorem quadrant_dist (z : Site N) (r : ℕ) (b : Bool × Bool) :
    (PlaneGrid N).d z (quadrant z r b) ≤ r := by
  rw [Grid.flip,Grid.d]
  exact Nat.cast_le.mpr (max_le (step_dist _ _ _) (step_dist _ _ _))

theorem quadrant_cover {r : ℕ} (e : (k:ℝ)*R = r) {x : Site N} (h : x ∈ box k (2*R) z) :
    ∃ b, x ∈ box k R (quadrant z r b) := by
  rw [mem_box,Grid.flip,Grid.d,show (k:ℝ)*(2*R) = 2*r by linarith] at h
  have a : (PlaneGrid N).dist x z ≤ 2*r := by exact_mod_cast h
  obtain ⟨s,l⟩ := step_cover (le_trans (le_max_left _ _) a)
  obtain ⟨t,u⟩ := step_cover (le_trans (le_max_right _ _) a)
  refine ⟨(s,t),?_⟩
  rw [mem_box,Grid.flip,Grid.d,e]
  exact Nat.cast_le.mpr (max_le l u)

theorem cut_cover {I : Type} [Fintype I] (S : Finset (Site N)) (D : I → Finset (Site N))
    (h : ∀ x ∈ S, ∃ i, x ∈ D i) (v : Nodes N) :
    ‖cut S v‖ ≤ ∑ i, ‖cut (D i) v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans _ (sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun x _ => ?_
  by_cases t : x ∈ S
  · obtain ⟨i,w⟩ := h x t
    refine le_trans ?_ (single_le_sum (f := fun j => ‖cut (D j) v x‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    simp [cut_at,t,w]
  simp only [cut_at,t,ite_false,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sum_nonneg fun _ _ => sq_nonneg _

end KSVacuum.Uneven.Slab.Elliptic
