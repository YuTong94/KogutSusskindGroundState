import KSVacuum.CoarseFrameReadout
import KSVacuum.CoarseFrameCollar

/-!
# Positive Haar mass of completions on the actual rectangular spacetime grid
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open MeasureTheory Bands Bands.Geometry
variable {κ : Type} {N M T D : ℕ} {p q : κ → Edge N M T}
  {ε δ r t : ℝ}

theorem Separated.injective (s : Separated D p q) (a : Function.Injective p)
    (b : Function.Injective q) : Function.Injective (Sum.elim p q) := by
  have k (i j : κ) : p i ≠ q j := by
    intro g
    exact s i j (by rw [g]; exact .refl _)
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (a h)
  · exact (k _ _ h).elim
  · exact (k _ _ h.symm).elim
  exact congrArg Sum.inr (b h)

variable (h : Function.Injective (Sum.elim p q))

theorem decode_patch {A B : κ → GroupQ} {P : Edge N M T → GroupQ}
    (a : ∀ i, P (p i) = A i) (b : ∀ i, P (q i) = B i)
    (c : 0 < r) {z : Unused p q → GroupQ} (u : z ∈ Bands.patch (P ∘ Subtype.val) r) :
    decode h ((A,B),z) ∈ Bands.patch P r := by
  intro e
  obtain ⟨i,rfl⟩ := (slots h).surjective e
  rcases i with (i|i)|i
  · change ‖reprQ (decode h _ (p i)) - reprQ (P (p i))‖ < r
    rwa [decode_left,a,sub_self,norm_zero]
  · change ‖reprQ (decode h _ (q i)) - reprQ (P (q i))‖ < r
    rwa [decode_right,b,sub_self,norm_zero]
  change ‖reprQ (decode h _ i.val) - reprQ (P i.val)‖ < r
  rw [decode_free]
  exact u i

theorem centers (sep : (board N M T).Separated (Set.range p) (Set.range q) r)
    (small : ∀ U, (board N M T).regular U δ → (board N M T).inFrame U r)
    (k : 0 < ε) (budget : δ + 72*r^2 + 4*ε^2 ≤ t)
    (i j : κ → GroupQ)
    (x : ∃ y z, (board N M T).regular (decode h ((i,y),z)) δ)
    (y : ∃ w z, (board N M T).regular (decode h ((w,j),z)) δ) :
    ∃ u, ∀ z ∈ Bands.patch u (ε^2), (board N M T).regular (decode h ((i,j),z)) t := by
  obtain ⟨_,_,a⟩ := x
  obtain ⟨_,_,b⟩ := y
  obtain ⟨P,v,w,m⟩ := sep.completion a (small _ a) b (small _ b) budget
  refine ⟨P ∘ Subtype.val,fun z d => m (decode_patch h ?_ ?_ (by positivity) d)⟩
  · exact fun l => (v (Set.mem_range_self l)).trans (decode_left ..)
  exact fun l => (w (Set.mem_range_self l)).trans (decode_right ..)

end KSVacuum.Haar.Forest.Rect.CoarseFrame
