import KSVacuum.RectForestLabels

/-!
# Every parent cell supports a genuine free link with three colour coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem spare (h : P.east.coord x.1 ≠ 0) :
    ∃ e : P.Residual, e.val.val = (x,1) := by
  have b : ¬ P.reserved (x,1) := by
    have not_root {y : Vert N M T} (q : y.1 = x.1) : ¬ P.onBlack y := by
      intro p
      have t := p.1
      rw [rooted,q] at t
      omega
    exact fun p => p.elim (not_root rfl) (not_root (by simp [tip,step]))
  have a : ¬ P.routing.used (x,1) := by
    rintro ⟨i,t⟩
    change P.link i.val = (x,1) at t
    rw [link] at t
    split at t
    · exact zero_ne_one (congrArg Prod.snd t)
    next w =>
      obtain ⟨u,r⟩ := Prod.mk.inj t
      rw [parent,ite_eq_right w,r] at u
      have q := congrArg Prod.fst u
      simp [step] at q
      simp [backDir,q,h] at r
  let e : P.Free := ⟨(x,1),a⟩
  exact ⟨⟨e,mt (P.starLink_iff e).mp b⟩,rfl⟩

theorem address_surjective : Function.Surjective P.address := by
  intro u
  let z : Vert N M T := (P.east.base u.1+1,P.north.base u.2.1,P.time.base u.2.2)
  have p : P.east.owner z.1 = u.1 ∧ P.east.coord z.1 = 1 := by
    simpa [z] using P.east.decode u.1 (r := 1)
      (by have := P.east.large; have := (P.east.limits u.1).1; omega)
  obtain ⟨e,w⟩ := P.spare z (by rw [p.2]; decide)
  refine ⟨e,?_⟩
  rw [address,w,parentCell]
  exact Prod.ext p.1 (Prod.ext (P.north.at_base _).1 (P.time.at_base _).1)

end KSVacuum.Haar.Forest.Rect.Mesh
