import KSVacuum.RectLocalTransport

/-!
# Support of the routed gauge and every off-forest link
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable {G : Type} [Group G] {U W : Edge N M T → G} {a b d : ℤ}
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

namespace Mesh

theorem gauge_local (h : Agree x r U W) (b : P.height x ≤ r) :
    P.forest.gauge (P.routing.oriented U) x = P.forest.gauge (P.routing.oriented W) x := by
  induction x using (measure P.height).wf.induction generalizing r with
  | h x ih =>
    by_cases q : P.height x = 0
    · have l : P.forest.d x = 0 := q
      rw [P.forest.at_root _ x l,P.forest.at_root _ x l]
    let j : P.Internal := ⟨x,q⟩
    have z : P.height (P.parent x) < P.height x := P.forest.drop x q
    have u := ih (P.parent x) z
      (h.move P.near_parent (R := P.height (P.parent x)) (by omega)) le_rfl
    have w : P.routing.oriented U j = P.routing.oriented W j := by
      have e : U (P.routing.branch j) = W (P.routing.branch j) :=
        h (P.link x) (P.near_link.mono (by omega))
      rw [Routing.oriented,Routing.oriented,e]
    rw [P.forest.at_step _ j,P.forest.at_step _ j,w]
    exact congrArg (P.routing.oriented W j * ·) u

theorem fixed_local (e : Edge N M T) (h : Agree e.1 (3*k+2) U W) :
    P.routing.fixed U e = P.routing.fixed W e := by
  have a := P.gauge_local h (show P.height e.1 ≤ 3*k+2 from
    (P.height_bound _).trans (by omega))
  have b := P.gauge_local (h.move (near_tip e) (R := 3*k+1) (by omega)) (P.height_bound _)
  have q : P.routing.first e = e.1 := rfl
  have u : P.routing.last e = tip e := rfl
  simp only [Routing.fixed,q,u,a,b,h e (.refl _)]

end Mesh

end KSVacuum.Haar.Forest.Rect
