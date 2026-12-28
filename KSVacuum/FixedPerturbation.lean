import KSVacuum.AngularSpeed

/-!
# Shifting a single link before taking the based tree representative
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 140000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

variable (U : Config N) (i : Generator N)

def based : Gauge N := Haar.frame hn (fun j => U j.val)

theorem based_eq : Physical.frame hn (based hn U) = tree hn (field hn U) := by
  funext v
  exact (Haar.map_frame hn reprQ (fun e => (field_at hn U e).symm) (lattice hn v)).trans
    ((tree_periodic hn _).restrict hn v)

theorem fixed_at (j : Free N) :
    reprQ (Haar.fix hn U j) = fixedLinks hn (field hn U) (liftSite j.val.1) j.val.2 :=
  Haar.map_fix hn reprQ (unitary hn U) (fun e => (field_at hn U e).symm) j

def kicks (t : ℝ) : Links := fun v j =>
  Oscillator.Colour.turn (based hn U (lattice hn v))
    (expLinks (angularField hn (Pi.single i 1)) t v j)

def velocity := twist hn (based hn U) (axis i)

theorem kicks_varies : Varies (kicks hn U i) ((1/2:ℝ) • velocity hn U i) := by
  intro v j
  let p := based hn U (lattice hn v)
  let T := (Oscillator.Colour.turn p).toContinuousLinearMap
  have t := expLinks_varies (angularField_skew hn (Pi.single i 1)) v j
  refine ⟨?_,?_,?_⟩
  · change Oscillator.Colour.turn p (expLinks _ 0 v j) = _
    rw [t.base]
    change reprQ p * 1 * star (reprQ p) = 1
    rw [mul_one,unit_star (repr_unit p)]
  · rw [Pi.smul_apply,Pi.smul_apply,Quaternion.star_smul,velocity,
      Quaternion.star_eq_neg.mpr (twist_angular hn (based hn U) (axis i) v j),smul_neg]
  · have q := T.hasFDerivAt.comp_hasDerivAt 0 t.deriv
    rw [Pi.smul_apply,Pi.smul_apply,map_smul] at q
    exact q

theorem reframe_shift (t : ℝ) :
    gauge (tree hn (field hn U)) (field hn (shift hn i t U)) =
      kicks hn U i t * fixedLinks hn (field hn U) := by
  funext v j
  rw [shift_field,← based_eq]
  let a := Physical.frame hn (based hn U)
  let z := expLinks (angularField hn (Pi.single i 1)) t v j
  let y := field hn U v j
  let w := move v j 1
  change a v * (z * y) * star (a w) =
    (a v * z * star (a v)) * (tree hn (field hn U) v * y * star (tree hn (field hn U) w))
  rw [← based_eq]
  change _ = (a v * z * star (a v)) * (a v * y * star (a w))
  simp only [← mul_assoc]
  rw [mul_assoc (a v * z) (star (a v)) (a v),star_unit (isFrame hn (based hn U) v),mul_one]

open Axis

theorem tree_times_fixed {A : Links} (hu : Unitary A) (Z : Links) (v : Site) :
    tree hn (Z * fixedLinks hn A) v = tree hn Z v := by
  let F := Z * fixedLinks hn A
  have ex (a : ℕ) (ha : a < N) : segment F 0 x a = segment Z 0 x a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [segment,segment,ih (by omega)]
      simp [F,fixedLinks,move,tree_bottom hn hu a ha]
  have ey (a b : ℕ) (ha : a < N) (hb : b < N) :
      segment F (a,0) y b = segment Z (a,0) y b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [segment,segment,ih (by omega)]
      simp [F,fixedLinks,move,tree_vertical hn hu a b ha hb]
  rw [tree,tree,liftSite,development_formula,development_formula,line_nat,line_nat,line_nat,
    line_nat,ex _ (Fin.isLt _),ey _ _ (Fin.isLt _) (Fin.isLt _)]

theorem fixed_shift (t : ℝ) (v : Site) (j : Axis) :
    fixedLinks hn (field hn (shift hn i t U)) v j =
    (tree hn (kicks hn U i t) v * kicks hn U i t v j) *
      fixedLinks hn (field hn U) v j * star (tree hn (kicks hn U i t) (move v j 1)) := by
  rw [← fixedLinks_based hn (tree_frame hn (unitary hn U)) (tree_periodic hn _) (tree_based hn _),
    reframe_shift]
  change gauge _ _ _ _ = _
  simp only [gauge, KSVacuum.twist,tree_times_fixed hn (unitary hn U),Pi.mul_apply,mul_assoc]

end KSVacuum.Physical.Slice
