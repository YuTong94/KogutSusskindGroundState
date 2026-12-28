import KSVacuum.EllipticPathDerivative

/-!
# The velocity of the actual constrained column
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable (i : Link m)
variable [NeZero T]

theorem column_velocity (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {a : Fin 3} (w : a ≠ 2) :
    let S := sampled h p' hc e i 0 (T := T)
    columnElectric h p' hc e i d t a = slabVelocity k c t a (S d) (S (d-1)) := by
  have a₀ := sampled_temporal h p' hc e i (d+1) w
  have a₁ := sampled_spatial h p' hc e i (d-1) w
  dsimp only at a₀ a₁
  rw [add_sub_cancel_right] at a₀
  rw [sub_add_cancel] at a₁
  exact electric_eq hc ht a₀ (sampled_temporal h p' hc e i d w)
    (sampled_temporal h p' hc e i (d-1) w) (sampled_spatial h p' hc e i d w) a₁

theorem column_derivative (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) {a : Fin 3} (w : a ≠ 2) :
    let S := sampled h p' hc e i 0 (T := T)
    HasDerivAt (fun s => component a N (path k c s (S d) (S (d-1))))
      (columnElectric h p' hc e i d t a + difference k a N (component 2 N (S d).field)) t := by
  dsimp only
  rw [column_velocity h p' hc e i d ht w,← path_velocity,sub_add_cancel]
  exact apply_deriv _ (path_deriv ..)

theorem magnetic_continuous (k : ℕ) (c : ℝ) (Q U : Slice N) :
    Continuous (fun t => magnetic k c t Q U) := by
  simp_rw [← path_curl]
  exact (magneticCurl k N).continuous_of_finiteDimensional.comp
    (continuous_iff_continuousAt.mpr fun t => (path_deriv k c t Q U).continuousAt)

theorem velocity_continuous (k : ℕ) (c : ℝ) (a : Fin 3) (Q U : Slice N) :
    Continuous (fun t => slabVelocity k c t a Q U) :=
  continuous_iff_continuousAt.mpr fun t => (slabVelocity_deriv k c t a Q U).continuousAt

theorem column_electric_continuous (d : Fin T) {a : Fin 3} (w : a ≠ 2) :
    ContinuousOn (fun t => columnElectric h p' hc e i d t a) (Set.Icc (0:ℝ) 1) :=
  (velocity_continuous k c a (sampled h p' hc e i 0 d)
    (sampled h p' hc e i 0 (d-1))).continuousOn.congr fun _ ht =>
      column_velocity h p' hc e i d ht w

theorem column_magnetic_continuous (d : Fin T) :
    Continuous (columnMagnetic h p' hc e i d) :=
  magnetic_continuous _ _ _ _

end KSVacuum.Uneven.Slab.Elliptic
