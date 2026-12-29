import KSVacuum.RegularUpperTileTiled
import KSVacuum.CoverKernelRectSelected

/-!
# Specializing local programs to the reflected first step and straight later grids
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open RunPlan (spacing)
open MicroSlice MicroSlice.Tile MicroSlice.Tile.Local
namespace RectPlan
variable {m n i j : ℕ} {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem schedule {X Y q r l : ℕ} [NeZero X] [NeZero Y] (a : RectPlan X Y q r l m n j) :
    Schedule (a.run hc sf r₀ small) m n := by
  refine ⟨fun _ => rfl,fun h => a.straight_time hc sf r₀ small 0 h,?_⟩
  intro i b h _
  have e : ((a.run hc sf r₀ small).move i b).k = m := by
    rw [a.pitch,ite_eq_right (by omega : i ≠ 0)]
  refine ⟨e,a.straight_east hc sf r₀ small i b h,a.straight_north hc sf r₀ small i b h,?_⟩
  intro z
  rw [a.straight_time,e]

theorem zero_schedule (X Y T : ℕ) [NeZero X] [NeZero Y] [NeZero T] :
    Schedule (zero X Y T hc sf r₀ small) m n := by
  exact ⟨fun h => (Nat.not_lt_zero _ h).elim,fun h => (Nat.not_lt_zero _ h).elim,
    fun i h => (Nat.not_lt_zero i h).elim⟩

variable {A F C : ℕ}

def tilePlan (r s u : ℕ) [NeZero r] [NeZero s] [NeZero u]
    (P : Cuts n A (wide m j)) (Q : Cuts n F (wide m j))
    (hm : 100 ≤ m) (lo : m ≤ n) (hi : n ≤ m^2) :
    RectPlan (2*(2*r)*(A+1)) (2*(2*s)*(F+1)) (2*(2*r)*8) (2*(2*s)*8)
      (2*(2*u)*8) m n j :=
  reflected P Q (NeZero.pos _) (NeZero.pos _) (NeZero.pos _)
    (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _)
    hm lo hi (wide_eq (by omega) _) (wide_eq (by omega) _)

variable {r s u : ℕ} [NeZero r] [NeZero s] [NeZero u]
  (P : Cuts n A (wide m j)) (Q : Cuts n F (wide m j))
  (hm : 100 ≤ m) (lo : m ≤ n) (hi : n ≤ m^2)

theorem tiled (e : C+1 = (wide m j+1)*n) :
    Tiled ((tilePlan r s u P Q hm lo hi).run hc sf r₀ small)
      (Program.initial (by omega : 0 < m) (by omega : 0 < n) ⟨P,Q,Cuts.straight e⟩)
      (2*r) (2*s) (2*u) := by
  refine Tiled.next (schedule hc sf r₀ small (tilePlan r s u P Q hm lo hi))
    (by omega) (by omega) e ?_ ?_
  · exact Alternates.words (by omega)
      (reflected_east P Q (NeZero.pos (2*(2*r))) (NeZero.pos (2*(2*s)))
        (NeZero.pos (2*(2*u)*8)) (dvd_mul_right _ _) (dvd_mul_right _ _)
        (dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _) hm lo hi
        (wide_eq (by omega) _) (wide_eq (by omega) _))
  exact Alternates.words (by omega)
    (reflected_north P Q (NeZero.pos (2*(2*r))) (NeZero.pos (2*(2*s)))
      (NeZero.pos (2*(2*u)*8)) (dvd_mul_right _ _) (dvd_mul_right _ _)
      (dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _) hm lo hi
      (wide_eq (by omega) _) (wide_eq (by omega) _))

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
