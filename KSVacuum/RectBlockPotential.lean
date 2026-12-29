import KSVacuum.RectBlockChannels

/-!
# Every complex gradient equivalence between skew fields has a skew quaternion representative
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
variable {k n m l r N M T X Y L : ℕ}
  (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero X] [NeZero Y] [NeZero L]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy.Flow
variable {d : ℕ} {g f : AxisMap d} {c B α : ℝ} (D : Responses g f c)
  (grid : CompleteGrid g f c B α) (fam : PeriodicGrid.Family g f N M X Y c B α)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B α)
  (U : PeriodicGrid.Forms.Columns g f T N M X Y c)
  (h : X ∣ L) (q : Y ∣ L) (A : Edge N M T → ℍ)
variable [NeZero n] [NeZero m] [NeZero l]
  (i : Fin 3) (e : Edge n m l) (z : Sample k) (φ : Vert N M T → ℍ)
open Exhaustion.Energy
variable (Z : Edge N M T → ℍ) (F : Fin 3 → Data T N M)

def Skew (A : Edge N M T → ℍ) := ∀ e, (A e).re = 0

omit [NeZero N] [NeZero M] in
theorem skew_ext (u : Skew A) (w : Skew Z) (t : ∀ a, data A a = data Z a) : A = Z := by
  have r : colourField A = colourField Z := by
    funext e a
    have x := congrFun (t a) (atLabel e)
    rw [data_atLabel,data_atLabel] at x
    exact Complex.ofReal_injective x
  exact (imaginary_colourField A u).symm.trans
    ((congrArg imaginary r).trans (imaginary_colourField Z w))

theorem skew_embed (a : Color) : (embed a).re = 0 := by
  have r := congrArg (fun q : ℍ => q.re) (embed_skew a)
  simp at r
  linarith

omit [NeZero N] [NeZero M] [NeZero T] in
theorem real_grad (φ : Rect T N M → ℂ) :
    realData (gradients φ) = gradients (fun x => (φ x).re) := by
  funext ⟨t,a,x,y⟩
  fin_cases a <;> simp [realData,gradients]

theorem skew_potential (s : Skew A) (p : Skew Z)
    (u : ∀ a, GaugeEq T N M (prescribed (data A a)) (prescribed (data Z a))) :
    ∃ φ : Vert N M T → ℍ, (∀ x, (φ x).re = 0) ∧ A = Z + gradQ φ := by
  unfold GaugeEq at u
  choose W r using u
  let φ (x : Vert N M T) := embed (fun a => (W a (x.2.2,x.1,x.2.1)).re)
  have e₀ (x) : (φ x).re = 0 := skew_embed _
  refine ⟨φ,e₀,skew_ext _ _ s ?_ ?_⟩
  · intro e
    simp [gradQ,e₀,p e]
  intro a
  rw [data_plus,gradient_data]
  have e₁ : colourPotential φ a = fun x => ((W a x).re:ℂ) := by
    funext x
    simp [colourPotential,φ,colour_embed]
  rw [e₁,← real_grad]
  apply prescribed_injective
  funext j
  have d₀ := congrArg Complex.re (congrFun (r a) j)
  simp only [coarseGrad,Pi.add_apply,prescribed_at,Complex.add_re,data,Complex.ofReal_re] at d₀
  simp only [prescribed_at,data,Pi.add_apply,realData,d₀,Complex.ofReal_add]

end KSVacuum.Haar.Forest.Rect.Linearized
