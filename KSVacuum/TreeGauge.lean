import KSVacuum.TreeChart

/-!
# Tree fixing and the based gauge quotient

Two fields have equal tree representatives exactly when they are
related by a based gauge transformation. The remaining action on tree
representatives is simultaneous conjugation. On the coordinate ball we
construct the reverse map from a transverse angular array.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis Hodge

theorem gauge_mul (g h : Frame) (U : Links) :
    gauge g (gauge h U) = gauge (fun v => g v * h v) U := by
  funext v i
  simp only [gauge, twist, star_mul, mul_assoc]

theorem gauge_undo {g : Frame} (hg : IsFrame g) (U : Links) :
    gauge (fun v => star (g v)) (gauge g U) = U := by
  rw [gauge_mul]
  funext v i
  simp [gauge, twist, star_unit (hg _)]

variable {N : ℕ} (hn : 0 < N)

def fixedLinks (U : Links) := gauge (tree hn U) U

theorem tree_transform {g : Frame} (hg : IsFrame g) (hp : Periodic N g)
    (U : Links) (v : Site) :
    tree hn (gauge g U) v = g 0 * tree hn U v * star (g v) := by
  simp only [tree, development, connector_gauge hg, twist, zero_add, hp.restrict hn v]

theorem fixedLinks_gauge {g : Frame} (hg : IsFrame g) (hp : Periodic N g) (U : Links) :
    fixedLinks hn (gauge g U) = gauge (fun _ => g 0) (fixedLinks hn U) := by
  rw [fixedLinks, fixedLinks, gauge_mul, gauge_mul]
  congr 1
  funext v
  rw [tree_transform hn hg hp, mul_assoc _ (star _) _, star_unit (hg v), mul_one]

theorem fixedLinks_based {g : Frame} (hg : IsFrame g) (hp : Periodic N g) (hb : g 0 = 1)
    (U : Links) : fixedLinks hn (gauge g U) = fixedLinks hn U := by
  rw [fixedLinks_gauge hn hg hp, hb]
  funext v i
  simp [gauge, twist]

theorem based_orbit {U V : Links} (hu : Unitary U) (hv : Unitary V) :
    fixedLinks hn U = fixedLinks hn V ↔
      ∃ g, IsFrame g ∧ Periodic N g ∧ g 0 = 1 ∧ gauge g U = V := by
  constructor
  · intro h
    refine ⟨fun v => star (tree hn V v) * tree hn U v, ?_, ?_, ?_, ?_⟩
    · intro v
      rw [norm_mul, Quaternion.norm_star, tree_frame hn hv v, tree_frame hn hu v, one_mul]
    · intro v i
      simp only [tree_periodic hn V v i, tree_periodic hn U v i]
    · simp [tree_based]
    · rw [← gauge_mul]
      change gauge _ (fixedLinks hn U) = _
      rw [h]
      exact gauge_undo (tree_frame hn hv) V
  · rintro ⟨g,hg,hp,hb,rfl⟩
    exact (fixedLinks_based hn hg hp hb U).symm

theorem fixedLinks_idem {U : Links} (hu : Unitary U) :
    fixedLinks hn (fixedLinks hn U) = fixedLinks hn U :=
  fixedLinks_based hn (tree_frame hn hu) (tree_periodic hn U) (tree_based hn U) U

theorem treeMap_angular {A : Links} (ha : Angular A) : Angular (Linear.treeMap hn A) := by
  intro v i
  have h := Quaternion.star_eq_neg.mp (((expLinks_varies ha).on_tree hn v i).skew)
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, Quaternion.re_smul, smul_eq_mul] at h
  linarith

theorem treeMap_zeroTree {A : Links} (ha : Angular A) : ZeroTree N (Linear.treeMap hn A) := by
  have e (v : Site) (i : Axis)
      (h : ∀ t, fixedLinks hn (expLinks A t) v i = 1) : Linear.treeMap hn A v i = 0 := by
    have k := tree_derivative hn ha v i
    have g : HasDerivAt (fun t => fixedLinks hn (expLinks A t) v i) 0 0 := by
      simp only [h]
      exact hasDerivAt_const _ _
    have c := k.unique g
    exact (smul_eq_zero.mp c).resolve_left (by norm_num)
  constructor
  · intro a b h₁ h₂
    exact e _ _ (fun t => tree_vertical hn (expLinks_unitary ha t) a b h₁ h₂)
  · intro a h₁
    exact e _ _ (fun t => tree_bottom hn (expLinks_unitary ha t) a h₁)

theorem tree_of_ZeroTree {R : Links} (hz : ZeroTree N R) (v : Site) :
    tree hn (expLinks R 1) v = 1 := by
  have ex (a : ℕ) (ha : a < N) : segment (expLinks R 1) 0 x a = 1 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [segment, ih (by omega)]
      simp [expLinks, move, hz.2 a ha]
  have ey (a b : ℕ) (ha : a < N) (hb : b < N) :
      segment (expLinks R 1) (a,0) y b = 1 := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [segment, ih (by omega)]
      simp [expLinks, move, hz.1 a b ha hb]
  rw [tree, liftSite, development_formula, line_nat, line_nat,
    ex _ (Fin.isLt _), ey _ _ (Fin.isLt _) (Fin.isLt _), mul_one]

theorem coordinate_chart {A : Links} (ha : Angular A) (hp : Periodic N A) (ho : Orthogonal N A)
    (hs : 5 * N * Real.sqrt (totalMass N A) < 2 * Real.pi) :
    let U := expLinks (Linear.treeMap hn A) 1
    Unitary U ∧ Periodic N U ∧ Coordinate hn U A := by
  have hang := treeMap_angular hn ha
  refine ⟨expLinks_unitary hang 1, ?_, hp, ha, ho, ?_⟩
  · intro v i
    funext j
    simp only [expLinks, Linear.periodic_treeMap hn hp v i]
  · funext v i
    simp only [residualLog, gauge, twist, tree_of_ZeroTree hn (treeMap_zeroTree hn ha),
      one_mul, star_one, mul_one, expLinks, one_smul]
    exact (angularLog_exp (hang v i) ((Linear.treeMap_bound hn hp v i).trans_lt hs)).symm

end KSVacuum
