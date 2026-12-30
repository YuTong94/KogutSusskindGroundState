import KSVacuum.WeakMaxwellSkew
import KSVacuum.WeakMaxwellEnergy
import KSVacuum.WeakMaxwellLower

/-!
# The grouped cover energy on the chosen section equals the terminal quadratic
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
open QuotientVolume Linearized

omit [NeZero n] in
theorem representative_space (t : Fin n) (e : Haar.Edge L) :
    Atlas.embed (fun i => Circle.representative hl z (t,.inl e,i)) =
      (1/2:ℝ) • Coordinates.branchFill hl z t e := by
  by_cases h : onTree e
  · simp [Circle.representative,Circle.reserved,h,Coordinates.branchFill]
    exact map_zero Atlas.embed
  simp only [Circle.representative,Circle.reserved,h,dite_false,Coordinates.branchFill]
  change Atlas.embed (TerminalChart.triples hl z (t,.inl ⟨e,h⟩)) = _
  rw [Atlas.embed_apply,Fin.sum_univ_three]
  ext <;> simp [TerminalChart.triples,Coordinates.angle,Atlas.gen,Atlas.axisQ] <;> ring

omit [NeZero n] in
theorem representative_time (t : Fin n) (v : Sites L) :
    Atlas.embed (fun i => Circle.representative hl z (t,.inr v,i)) =
      (1/2:ℝ) • Coordinates.rootFill hl z t v := by
  have h₀ : QuotientVolume.root hl = Coordinates.origin hl := rfl
  by_cases h : v = Coordinates.origin hl
  · simp [Circle.representative,Circle.reserved,h,h₀,Coordinates.rootFill]
    exact map_zero Atlas.embed
  simp only [Circle.representative,Circle.reserved,h₀,h,dite_false,Coordinates.rootFill]
  change Atlas.embed (TerminalChart.triples hl z (t,.inr ⟨v,h⟩)) = _
  rw [Atlas.embed_apply,Fin.sum_univ_three]
  ext <;> simp [TerminalChart.triples,Coordinates.angle,Atlas.gen,Atlas.axisQ] <;> ring

variable [NeZero L]

theorem representative_unfold (e : Index) :
    unfoldField Ω (fromCircle (Circle.representative hl z)) e =
      (1/2:ℝ) • letter hl Ω z e := by
  rcases e with ⟨t,i,v⟩
  rw [unfoldField,periodize,letter,← map_smul]
  apply congrArg (turn _)
  have cast : (ZMod.finEquiv n).symm (t:ZMod n) = layer n t := Slices.coord_cast _ _
  fin_cases i <;>
    simp [fromCircle,circleLabel,bonds,directions,project,Energy.Flow.origin,cast,
      Slices.coord_cast hl,representative_space,representative_time,Coordinates.spatial,
      Coordinates.temporal,Coordinates.index]

variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}

theorem representative_energy (D : Responses g f c) (b : ℝ) :
    total D Ω (fromCircle (Circle.representative hl z)) / b = F hl D b Ω z := by
  have e (a : Fin 3) :
      component (unfoldField Ω (fromCircle (Circle.representative hl z))) a = data hl Ω z a := by
    funext i
    rw [component,representative_unfold,← coord_eq,data]
  simp only [total,bill,charge,e,F,cell]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
