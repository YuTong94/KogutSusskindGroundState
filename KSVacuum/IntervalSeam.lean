import KSVacuum.IntervalPotential

/-!
# The twisted seam in the internal gradient identity
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis KSVacuum.QuotientVolume.Circle
namespace Interval
variable (hn : 0 < N)

theorem spatial (u : P N d) (i : Fin d) (v w : Sites N) :
    full hn u i w - full hn u i v = relative hn u i w - relative hn u i v := by
  funext a
  simp only [Pi.sub_apply,full]
  ring

theorem temporal (u : P N d) (i : Fin d) (q : i.val + 1 < d) (v : Sites N) :
    full hn u ⟨i.val+1,q⟩ v - full hn u i v =
      relative hn u ⟨i.val+1,q⟩ v - relative hn u i v + (fun a => u (i,root hn,a)) := by
  funext a
  simp only [Pi.sub_apply,Pi.add_apply,full,shift]
  ring

theorem seam {e : ℕ} (he : 0 < e) (A : Finset (Sites N)) {u : P N d} (hu : coarse hn A u = 0)
    (i : Fin d) (q : i.val + 1 = d) (z : P N e) (O : Color →ₗ[ℝ] Color) (v : Sites N) :
    O (full hn z ⟨0,he⟩ v) - full hn u i v =
      O (relative hn z ⟨0,he⟩ v) - relative hn u i v + (fun a => u (i,root hn,a)) := by
  have b : full hn z ⟨0,he⟩ v = relative hn z ⟨0,he⟩ v := by funext a; simp [full]
  rw [b]
  funext a
  have eq := shift hn u i a
  rw [q,total,((coarse_zero hn (by omega) A u).mp hu).1] at eq
  simp only [Pi.sub_apply,Pi.add_apply,full]
  linarith

variable {I : Type} {p : I → ℕ} (hp : ∀ j, 0 < p j) (σ : I → I) (O : I → Color →ₗ[ℝ] Color)

abbrev Fields (N : ℕ) (p : I → ℕ) := (j : I) → Fin (p j) → Edge N ⊕ Sites N → Color

def grad (w : (j : I) → Pot N (p j)) : Fields N p :=
  fun j i s => match s with
    | .inl e => w j i (target hn e) - w j i e.1
    | .inr v =>
      (if h : i.val+1 < p j then w j ⟨i.val+1,h⟩ v else O j (w (σ j) ⟨0,hp _⟩ v)) - w j i v

def action (u : (j : I) → P N (p j)) : Fields N p :=
  let b := fun j => relative hn (u j)
  fun j i s => match s with
    | .inl e => b j i (target hn e) - b j i e.1
    | .inr v =>
      (if h : i.val+1 < p j then b j ⟨i.val+1,h⟩ v else O j (b (σ j) ⟨0,hp _⟩ v)) -
        b j i v + (fun a => u j (i,root hn,a))

theorem gradient_action (A : Finset (Sites N)) (u : (j : I) → P N (p j))
    (hu : ∀ j, coarse hn A (u j) = 0) :
    grad hn hp σ O (fun j => full hn (u j)) = action hn hp σ O u := by
  funext j i s
  cases s with
  | inl e => exact spatial hn (u j) i e.1 (target hn e)
  | inr v =>
    simp only [grad,action]
    split
    · exact temporal hn _ _ ‹_› _
    exact seam hn _ A (hu j) i (by omega) _ _ _

theorem internal_gradients (A : Finset (Sites N)) (hA : root hn ∈ A) :
    (action hn hp σ O) '' {u | ∀ j, coarse hn A (u j) = 0} =
      (grad hn hp σ O) '' {w | ∀ j, anchored (hp j) A (w j)} := by
  ext y
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨fun j => full hn (u j),fun j => (kernel hn (hp j) A hA).mapsTo (h j),
      gradient_action hn hp σ O A u h⟩
  rintro ⟨w,h,rfl⟩
  have l (j : I) := (kernel hn (hp j) A hA).surjOn (h j)
  choose u g q using l
  refine ⟨u,g,?_⟩
  rw [← gradient_action hn hp σ O A u g,funext q]

end Interval
end KSVacuum.QuotientVolume
