import KSVacuum.RegularUpperSlice
import KSVacuum.ForestSelect

/-!
# Separating adjacent planes in a rectangular product Haar field
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
open scoped ENNReal
namespace MicroSlice
variable {N M T : ℕ} {a c θ : ℝ}
  (U : Edge N M T → GroupQ) (t : ZMod T) (x : SpatialSite N M) (i : Axis)

def horizontal (t : ZMod T) (e : SpatialEdge N M) : Edge N M T := (point e.1 t,axis e.2)

theorem horizontal_injective : Function.Injective (horizontal (N := N) (M := M) t) := by
  intro e f h
  have p : point e.1 t = point f.1 t := congrArg Prod.fst h
  have q : axis e.2 = axis f.2 := congrArg Prod.snd h
  exact Prod.ext (Prod.ext (congrArg (fun x : Vert N M T => x.1) p)
    (congrArg (fun x : Vert N M T => x.2.1) p))
    (Option.some.inj (directions.symm.injective q))

abbrev Remaining (N M : ℕ) (t : ZMod T) :=
  Others (horizontal (N := N) (M := M) (t+1))

def before (h : 2 ≤ T) (t : ZMod T) (e : SpatialEdge N M) : Remaining N M t :=
  ⟨horizontal t e,by
    rintro ⟨f,a⟩
    have d : t + 1 = t := congrArg (fun e => e.1.2.2) a
    have : Fact (1 < T) := ⟨h⟩
    exact one_ne_zero (add_left_cancel (d.trans (add_zero t).symm))⟩

theorem before_injective (h : 2 ≤ T) :
    Function.Injective (before (N := N) (M := M) h t) := by
  intro e f g
  exact horizontal_injective t (congrArg Subtype.val g)

def alongTime (t : ZMod T) (v : Vert N M T) : Remaining N M t :=
  ⟨(v,2),by
    rintro ⟨f,a⟩
    have d : axis f.2 = 2 := congrArg Prod.snd a
    have w := congrArg directions d
    rw [axis,directions.apply_symm_apply] at w
    exact Option.some_ne_none _ w⟩

theorem split_selected {I E : Type} [Fintype I] [Fintype E]
    (b : I → E) (h : Function.Injective b) :
    MeasurePreserving (fun y : E → GroupQ => (fun e : Others b => y e.val,fun i => y (b i)))
      (product probability E) ((product probability (Others b)).prod (product probability I)) := by
  have u := (Measure.measurePreserving_swap.comp (selected_law b h (fun _ => true) probability))
  exact u

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
