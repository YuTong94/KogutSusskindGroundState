import KSVacuum.ForestLevel
import KSVacuum.RankDeterminant

/-!
# Unit Jacobian of internal gradient elimination, in three real colors
-/

noncomputable section
open MeasureTheory
namespace KSVacuum.Haar.Forest.Tree
open QuotientVolume
variable {V : Type} [Fintype V] (t : Tree V)

abbrev Color := Fin 3 → ℝ
abbrev Slots (t : Tree V) := t.Inside × Fin 3

def parentValue (O : t.Inside → Color →ₗ[ℝ] Color) (u : Slots t → ℝ) (v : t.Inside) :=
  if h : t.d (t.p v.val) ≠ 0 then O v (fun a => u (⟨t.p v.val,h⟩,a)) else 0

def incidence (O : t.Inside → Color →ₗ[ℝ] Color) : (Slots t → ℝ) →ₗ[ℝ] (Slots t → ℝ) where
  toFun u i := u i - t.parentValue O u i.1 i.2
  map_add' u v := by
    funext i
    simp only [Pi.add_apply,parentValue]
    split
    · next h =>
        let j : t.Inside := ⟨t.p i.1.val,h⟩
        rw [show (fun a => u (j,a)+v (j,a)) =
          (fun a => u (j,a)) + (fun a => v (j,a)) from rfl,map_add,Pi.add_apply]
        ring
    simp
  map_smul' r u := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,parentValue]
    split
    · next h =>
        let j : t.Inside := ⟨t.p i.1.val,h⟩
        rw [show (fun a => r • u (j,a)) = r • (fun a => u (j,a)) from rfl,map_smul,Pi.smul_apply]
        simp [mul_sub,j]
    simp

theorem gradient_det (O : t.Inside → Color →ₗ[ℝ] Color) : (t.incidence O).det = 1 := by
  have q : Ranked (t.incidence O) (fun i => t.d i.1.val) (fun _ => 1) := by
    intro i u l
    simp only [incidence,LinearMap.coe_mk,AddHom.coe_mk,parentValue,one_mul]
    split
    · next h =>
        let j : t.Inside := ⟨t.p i.1.val,h⟩
        have b : (fun a => u (j,a)) = 0 := funext fun a => l (j,a) (t.drop _ i.1.property)
        rw [b,map_zero,Pi.zero_apply,sub_zero]
    simp
  simp [q.det]

theorem gradient_volume (O : t.Inside → Color →ₗ[ℝ] Color) :
    MeasurePreserving (t.incidence O) volume volume := preserving (t.gradient_det O)

end KSVacuum.Haar.Forest.Tree
