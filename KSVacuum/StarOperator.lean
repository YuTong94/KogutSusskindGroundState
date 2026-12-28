import KSVacuum.StarPaths
import KSVacuum.StarVolume

/-!
# The six averaged outgoing path sums give the star matrix
-/

noncomputable section
open MeasureTheory Finset LinearMap
namespace KSVacuum.QuotientVolume.Star
open Axis
variable {n : ℕ}

def spatialOut (n : ℕ) (u : Six) (i : Axis) (k : ℤ) :=
  avg (fun z : Sample n => Linear.detour (single u) 0 i k (offset z))

def timeOut (n : ℕ) (u : Six) (a : ℝ) :=
  avg (fun z : Sample n => Linear.connector (single u) 0 (offset z) +
    ∑ i : Fin n, if i.val = 0 ∧ offset z = 0 then a else 0)

theorem temporal (hn : 0 < n) (u : Six) (a : ℝ) :
    timeOut n u a = connector (n:ℝ)⁻¹ u + (n:ℝ)⁻¹^2 * a := by
  have t (z : Sample n) :
      (∑ i : Fin n, if i.val = 0 ∧ offset z = 0 then a else 0) = a*(Z z.1 * Z z.2) := by
    rw [sum_eq_single (⟨0,hn⟩ : Fin n)]
    · by_cases h : shift z.1 = 0 <;> by_cases g : shift z.2 = 0 <;>
        simp [offset,Prod.ext_iff,Z,h,g]
    · intro i _ hi
      simp [show i.val ≠ 0 from fun h => hi (Fin.ext h)]
    simp
  unfold timeOut
  simp_rw [near_connector,t]
  rw [avg_add,near_avg hn,avg_scale,joint,z_avg hn]
  ring

theorem horizontal (hn : 0 < n) (u : Six) (k : ℤ) (h : k = n ∨ k = -(n:ℤ)) :
    spatialOut n u x k = connector (n:ℝ)⁻¹ u +
      if 0 < k then pair (n:ℝ)⁻¹ (u 0) (u 1) else pair (n:ℝ)⁻¹ (u 1) (u 0) := by
  unfold spatialOut
  simp_rw [path_x _ _ h]
  rw [avg_add,near_avg hn,joint,z_avg hn,straight_out hn _ _ k h]

theorem vertical (hn : 0 < n) (u : Six) (k : ℤ) (h : k = n ∨ k = -(n:ℤ)) :
    spatialOut n u y k = connector (n:ℝ)⁻¹ u +
      if 0 < k then pair (n:ℝ)⁻¹ (u 2) (u 3) else pair (n:ℝ)⁻¹ (u 3) (u 2) := by
  unfold spatialOut
  simp_rw [path_y _ _ h]
  rw [avg_add,near_avg hn,joint,z_avg hn,mul_comm,straight_out hn _ _ k h]

def paths (n : ℕ) (u : Six) : Six :=
  ![spatialOut n u x n, spatialOut n u x (-(n:ℤ)), spatialOut n u y n,
    spatialOut n u y (-(n:ℤ)), timeOut n u (u 4), timeOut n u (u 5)]

theorem averaged_star (hn : 0 < n) : paths n = response (n:ℝ)⁻¹ := by
  funext u i
  have p : (0:ℤ) < n := by omega
  have m : ¬(0:ℤ) < -(n:ℤ) := by omega
  unfold paths
  rw [horizontal hn _ n (.inl rfl),horizontal hn _ (-(n:ℤ)) (.inr rfl),
      vertical hn _ n (.inl rfl),vertical hn _ (-(n:ℤ)) (.inr rfl),
      temporal hn,temporal hn]
  simp only [p,m,↓reduceIte]
  fin_cases i <;> rfl

end KSVacuum.QuotientVolume.Star
