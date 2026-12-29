import KSVacuum.CoverKernelFineSchedule
import KSVacuum.CoverKernelFineBlock

/-!
# Exact retained spatial links at every time and every selected depth
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
variable {N K q l m n j i : ℕ} (d : Schedule N q m n j) (a : RunPlan N q l m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable (U : Edge N N (l*n*m^j) → GroupQ)

/-- A time-`t` plane at the output of the physical mesh has no
temporal offsets. The microscopic time index is multiplied by all
ratios so far, and the spatial action is the original spatial plan. -/
theorem retained (h : i ≤ j) (t : ℤ) :
    read ((a.run hc sf r₀ small).historyField (i+1) (Nat.succ_le_succ h) U) t =
      (Plan.manuscript m d.large N).2.atSize (read U (t*(m:ℤ)^i*n)) (q*m^(j-i)) := by
  induction i generalizing t with
  | zero =>
    let : NeZero (q*m^j) := ⟨(a.spatial_pos _).ne'⟩
    let : NeZero (l*m^j) := ⟨(a.temporal_pos _).ne'⟩
    change read (a.initialMesh.block U) t = _
    rw [read_block a.initialMesh a.initial (fun _ => rfl) (fun _ => rfl)
        a.initial_time U t a.pitch,pow_zero,mul_one]
    exact (read_first d.large d.room a.initial d.count _).symm
  | succ i ih =>
    have u := Nat.le_of_succ_le h
    let : NeZero (q*m^(j-(i+1))) := ⟨(a.spatial_pos _).ne'⟩
    let : NeZero (l*m^(j-(i+1))) := ⟨(a.temporal_pos _).ne'⟩
    let g := RunPlan.clock (a.spatial_pos _) a.large (RunPlan.factor m h q)
    change read ((a.laterMesh h).block
      ((a.run hc sf r₀ small).historyField (i+1) (Nat.succ_le_succ u) U)) t = _
    refine (read_block (a.laterMesh h) g (fun _ => rfl) (fun _ => rfl)
        (a.later_time h) ((a.run hc sf r₀ small).historyField (i+1)
          (Nat.succ_le_succ u) U) t (has_pitch (a.spatial_pos _) a.large (RunPlan.factor m h q))).trans ?_
    refine (congrArg (g.block Profile.exactRule) (ih u (t*m))).trans ?_
    rw [d.next h g,pow_succ' (m:ℤ),← mul_assoc]

theorem final_plane (t : ℤ) :
    read ((a.run hc sf r₀ small).historyField (j+1) le_rfl U) t =
      (Plan.manuscript m d.large N).2.atSize (read U (t*(↑(n*m^j):ℤ))) q := by
  rw [retained d a hc sf r₀ small U le_rfl,Nat.sub_self,pow_zero,mul_one,
    Nat.cast_mul,Nat.cast_pow,mul_comm (n:ℤ),← mul_assoc]

end KSVacuum.Haar.Forest.Rect.Slices
