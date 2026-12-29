import KSVacuum.EllipticPeriodicFormEnvelope

/-!
# Rectangular spatial and temporal trace inequalities on a single minimizing arc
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
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

open Hessian
variable (w : g.Regular m N) (p : f.Regular l M) (b₁ : ColumnMass g m N)
    (b₂ : ColumnMass f l M) {v : Nodes L}
variable (h : N ∣ L) (q : M ∣ L) (Y : VectorField (Rect T N M) 2)
    (c : ℝ) (x y : ℤ) (d : Fin T)
include w p b₁ b₂

theorem loop_envelope (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let S := track h q k c Y
    let Z := vicinity g f m l N M L x y
    ‖(t-1) • around g f x y c t (S d) (S (d-1)) +
      loop g f x y (path k c t (S d) (S (d-1)))‖ ≤
      Readback.envelope k c t Z (S d) (S (d-1)) := by
  dsimp only [Readback.envelope]
  apply (norm_add_le ..).trans
  refine add_le_add ?_ ?_
  · rw [norm_smul,Real.norm_eq_abs]
    have b : |t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (around_bound w p b₁ b₂ h q Y c x y d t)
  rw [face_flux]
  exact local_probe w p b₁ b₂ _ _ x y (invariant_mag h q Y k c t d)
    (by simp [Grid.zero])

theorem voltage_envelope (t : ℝ) (ha : a ≠ 2) :
    let S := track h q k c Y
    let Z := vicinity g f m l N M L x y
    ‖voltage g f c t (S d) (S (d-1)) a x y‖ ≤
      Readback.envelope k c t Z (S d) (S (d-1)) := by
  apply (voltage_bound w p b₁ b₂ h q Y c x y d t ha (by simp [Grid.zero])).trans
  let S := track h q k c Y
  let Z := vicinity g f m l N M L x y
  have e (i : Fin 3) := norm_nonneg (cut Z (slabVelocity k c t i (S d) (S (d-1))))
  have b := norm_nonneg (cut Z (Elliptic.magnetic k c t (S d) (S (d-1))))
  dsimp only [Readback.envelope]
  rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> linarith only [e 0,e 1,b]

theorem trace_estimate (hc : 0 < c) (e : scale c ≤ B) :
    let S := track h q k c Y
    let Z := vicinity g f m l N M L x y
    let C := 8192*B * cellEnergy k c Z (S d) (S (d-1))
    ‖loop g f x y (S d).field‖^2 ≤ C ∧
      ∀ i : Fin 3, i ≠ 2 → ‖face g f i x y (S d).field (S (d-1)).field‖^2 ≤ C := by
  let S := track h q k c Y
  dsimp only
  rw [show 8192*B = 2*(4096*B) by ring]
  constructor
  · have a := fun t => loop_deriv g f x y c t (S d) (S (d-1))
    have b := around_cont g f x y c (S d) (S (d-1))
    have r : Continuous (fun t => loop g f x y (path k c t (S d) (S (d-1)))) :=
      continuous_iff_continuousAt.mpr fun t => (a t).continuousAt
    have u := left_trace a b
    rw [path_zero] at u
    rw [u]
    exact trace_apply (((continuous_id.sub continuous_const).smul b).add r)
      (fun _ ht => Readback.envelope_power hc e (loop_envelope w p b₁ b₂ h q Y c x y d ht))
  intro i hi
  rw [temporal_integral g f x y c (S d) (S (d-1)) hi]
  exact trace_apply (voltage_cont g f x y c (S d) (S (d-1)) i)
    (fun t _ => Readback.envelope_power hc e (voltage_envelope w p b₁ b₂ h q Y c x y d t hi))

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
