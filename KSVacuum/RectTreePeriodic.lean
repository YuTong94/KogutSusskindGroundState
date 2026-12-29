import KSVacuum.RectTreeAction
import KSVacuum.EllipticCoverEnergyFlowCovariant

/-!
# Independence of the chosen torus lift for classical cell values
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

omit [NeZero N] [NeZero M] [NeZero T] in
theorem project_period (w d : Energy.Lattice) :
    project N M T (w + Energy.stride T N M d) = project N M T w := by
  simp [project,Energy.stride]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem lifted_period (d : Energy.Lattice) :
    lifted A a ∘ Energy.offset (Energy.stride T N M d) = lifted A a := by
  funext e
  change (colour (A (project N M T (origin e + Energy.stride T N M d),e.2.1)) a : ℂ) = _
  rw [project_period]
  rfl

omit [NeZero N] [NeZero M] [NeZero T] in
theorem datum_period (V : Edge N M T → GroupQ) (d : Energy.Lattice) :
    datum (v + Energy.stride T N M d) V a ∘ Energy.offset (Energy.stride T N M d) =
      datum v V a := by
  funext e
  simp only [Function.comp_apply,datum,project_period,displace,origin,Energy.offset,
    Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

theorem chosen_root :
    ∃ d, root (project N M T v) + Energy.stride T N M d = v := by
  apply (Energy.translate_iff T N M _ _).mp
  simp [Energy.quotient,project,root]
  rfl

include p q j hc

theorem value_lift :
    D.value v (lifted A a) = D.value (root (project N M T v)) (lifted A a) := by
  obtain ⟨d,r⟩ := chosen_root (N := N) (M := M) (T := T) v
  conv_lhs => rw [← r,D.shift_value p q T d j hc,lifted_period]

theorem value_datum (V : Edge N M T → GroupQ) :
    D.value v (datum v V a) =
      D.value (root (project N M T v)) (datum (root (project N M T v)) V a) := by
  obtain ⟨d,r⟩ := chosen_root (N := N) (M := M) (T := T) v
  conv_lhs => rw [← r,D.shift_value p q T d j hc,datum_period]

end KSVacuum.Haar.Forest.Rect.TreeChart
