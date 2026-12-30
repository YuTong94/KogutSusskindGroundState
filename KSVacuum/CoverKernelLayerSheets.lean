import KSVacuum.CoverKernelLayerGrid
import KSVacuum.CoverKernelRunActual

/-!
# The actual response grids in the order of the Gaussian elimination
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
variable {c B β : ℝ} {X N q l m n j i : ℕ}

variable (a : RunPlan N q l m n j) [NeZero N]
  (hc : 0 < c) (sf : scale c ≤ B) (r : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

def forward : ℕ → Sheet c
  | 0 => ⟨_,_,(a.microscopic hc sf r small).D⟩
  | i+1 => ⟨_,_,(a.retained hc sf r small i).D⟩

def sheet (i : ℕ) : Sheet c := a.forward hc sf r small (j+1-i)

theorem sheet_common {l' : ℕ} (b : RunPlan N q l' m n j) (i : ℕ) :
    a.sheet hc sf r small i = b.sheet hc sf r small i := by
  unfold sheet
  cases j+1-i <;> rfl

theorem first_across :
    Across N (q*m^j) n N (a.forward hc sf r small 0) (a.forward hc sf r small 1) B β :=
  ⟨inferInstance,⟨(a.spatial_pos j).ne'⟩,_,_,a.initialMesh,a.initial,a.pitch,
    dvd_mul_of_dvd_left a.spatial _,a.large.trans a.lower,rfl,rfl,
    (a.startMove hc sf r small).step⟩

theorem later_across (h : i < j) :
    Across (q*m^(j-i)) (q*m^(j-(i+1))) m N
      (a.forward hc sf r small (i+1)) (a.forward hc sf r small (i+1+1)) B β :=
  ⟨⟨(a.spatial_pos _).ne'⟩,⟨(a.spatial_pos _).ne'⟩,_,_,a.laterMesh h,
    clock (a.spatial_pos _) a.large (factor m h q),
    has_pitch (a.spatial_pos _) a.large (factor m h q),dvd_mul_of_dvd_left a.spatial _,
    a.large,rfl,rfl,(a.laterMove hc sf r small h).step⟩

theorem across (h : i ≤ j) :
    Across (a.freeStep i h).child (a.freeStep i h).parent (a.freeStep i h).pitch N
      (a.sheet hc sf r small (i+1)) (a.sheet hc sf r small i) B β := by
  rcases h.eq_or_lt with b|b
  · subst i
    simpa only [sheet,freeStep,↓reduceIte,Nat.sub_self,Nat.add_sub_cancel_left,
      Nat.add_sub_cancel] using a.first_across hc sf r small
  have y := a.later_across hc sf r small (show j-(i+1) < j by omega)
  rw [show j-(j-(i+1)) = i+1 by omega,show j-(j-(i+1)+1) = i by omega,
    show j-(i+1)+1+1 = j+1-i by omega,show j-(i+1)+1 = j+1-(i+1) by omega] at y
  simpa only [sheet,freeStep,ite_eq_right b.ne] using y

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
