import KSVacuum.TestDensity

/-!
# A global smooth tree section in product logarithms

This identifies the finite product used for the Haar integral with
the periodic cover used for the potential estimates.
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 130000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

def sectionCfg (z : Residual N) : Config N :=
  fun e => if h : onTree e then 1 else expArray z ⟨e,h⟩

theorem embed_part (q : ℍ) (h : q.re = 0) :
    embed (part q) = (1/2:ℝ) • q := by
  rw [embed_apply]
  ext <;> simp [Fin.sum_univ_three,gen,axisQ,part,h] <;> ring

theorem section_free (e : Free N) (z : Residual N) :
    sectionCfg z e.val = expArray z e := by
  rw [sectionCfg,dite_eq_right e.property]

theorem section_smooth (e : Edge N) :
    ContDiff ℝ 1 (fun z : Residual N => reprQ (sectionCfg z e)) := by
  by_cases h : onTree e
  · simp only [sectionCfg,dite_eq_left h]
    exact contDiff_const
  simp only [sectionCfg,dite_eq_right h,expArray]
  have u : ContDiff ℝ 1 (fun y => (rotate y : Atlas.Q)) :=
    contDiff_iff_contDiffAt.mpr (rotate_smooth 1)
  exact u.comp (gather ⟨e,h⟩).contDiff

theorem unpack_at (e : Edge N) (z : Residual N) :
    reprQ (sectionCfg z e) = expLinks (unpack hn z) 1 (liftSite e.1) e.2 := by
  rw [expLinks,one_smul]
  by_cases h : onTree e
  · rw [sectionCfg,dite_eq_left h,map_one]
    have b : unpack hn z (liftSite e.1) e.2 = 0 := by
      rw [unpack,Weak.Coordinates.spatial,Weak.Coordinates.index_lift,
        Weak.Coordinates.branchFill,dite_eq_left h]
    rw [b,smul_zero,NormedSpace.exp_zero]
  let j : Free N := ⟨e,h⟩
  have t : group z j = part (unpack hn z (liftSite e.1) e.2) := by
    have a := pack_unpack hn z
    exact (congrArg (fun y => group y j) a).symm
  rw [sectionCfg,dite_eq_right h]
  change (rotate (group z j) : Atlas.Q) = _
  rw [rotate_val,t,embed_part _ ((unpack_mem hn z).2.1 _ _)]

theorem field_section (z : Residual N) :
    field hn (sectionCfg z) = expLinks (unpack hn z) 1 := by
  funext v j
  change reprQ (sectionCfg z (lattice hn v,j)) = _
  rw [unpack_at hn]
  have e : unpack hn z (liftSite (lattice hn v)) = unpack hn z v :=
    (unpack_mem hn z).1.restrict hn v
  change expLinks _ _ (liftSite (lattice hn v)) j = _
  rw [expLinks,expLinks,e]

theorem tree_slots (U : Config N) (e : Edge N) (h : onTree e) :
    fixedLinks hn (field hn U) (liftSite e.1) e.2 = 1 := by
  obtain ⟨⟨x,y⟩,j⟩ := e
  cases j with
  | x =>
    change y.val = 0 ∧ x.val + 1 < N at h
    simpa [liftSite,h.1,fixedLinks] using tree_bottom hn (unitary hn U) x.val h.2
  | y => exact tree_vertical hn (unitary hn U) x.val y.val x.isLt h

theorem transform_section {U : Config N} (h : Haar.fix hn U = expArray z) :
    transform hn (based hn U) U = sectionCfg z := by
  funext e
  apply Subtype.ext
  change reprQ (transform hn _ U e) = reprQ (sectionCfg z e)
  rw [← field_at hn,transform_field,based_eq]
  change fixedLinks hn _ _ _ = _
  by_cases he : onTree e
  · rw [tree_slots hn U e he,sectionCfg,dite_eq_left he,map_one]
  let j : Free N := ⟨e,he⟩
  exact (fixed_at hn U j).symm.trans (congrArg reprQ ((congrFun h j).trans
    (section_free j z).symm))

end KSVacuum.Physical.Slice
