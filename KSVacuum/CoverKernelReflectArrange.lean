import KSVacuum.CoverKernelReflectLayoutSparse
import KSVacuum.CoverKernelReflectSlot
import KSVacuum.CoverKernelReflectMarked

/-!
# Suppressing gaps without changing any marked product
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Sparse

variable {I : Type} {T w J N M : ℕ} {x : I → ZMod T}
  (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))
  (e : ZMod J ≃ boundary x w) (a : ∀ i, e (i+1) = move p (e i)) (r : I → Bool)

theorem assigned_value (F : Strip N M w → ℝ) (U : Edge N M T → GroupQ) (i : I) :
    orient (marks e r (assign p e i)) F ((cuts p e a r).localStrip (assign p e i) U) =
      F (if r i then reverseStrip (stripAt w (x i) U) else stripAt w (x i) U) := by
  change orient (marks e r (assign p e i)) F
    (stripAt (width w (marks e r (assign p e i))) (e (assign p e i)).val U) = _
  rw [assigned_mark,assigned]
  cases r i <;> rfl

variable [NeZero J] [Fintype I]

theorem occupied_image :
    occupied (marks e r) = univ.image (assign p e) := by
  ext i
  rw [occupied_iff,mem_image]
  constructor
  · intro b
    rw [marks,pattern] at b
    split at b
    · next h =>
        refine ⟨h.choose,mem_univ _,e.injective (Subtype.ext ?_)⟩
        rw [assigned]
        exact h.choose_spec
    contradiction
  rintro ⟨j,_,rfl⟩
  rw [assigned_mark]
  rfl

theorem assigned_test (F : Strip N M w → ℝ) :
    (cuts p e a r).test (fun i => orient (marks e r i) F) = slot x r F := by
  funext U
  rw [Cut.test,← prod_subset (subset_univ (occupied (marks e r)))]
  · rw [occupied_image p,prod_image (assigned_injective p e).injOn]
    exact prod_congr rfl fun i _ => assigned_value p e a r F U i
  intro j _ h
  rw [occupied_iff] at h
  change orient (marks e r j) F (stripAt (width w (marks e r j)) (e j).val U) = 1
  generalize marks e r j = o at h ⊢
  cases o
  · rfl
  exact (h rfl).elim

omit [NeZero J] in
include p in
theorem arrange [NeZero T] (F : Strip N M w → ℝ) :
    ∃ (L : ℕ) (_ : NeZero L) (s : ZMod L → Option Bool)
      (D : Cut T L (fun i => width w (s i))),
      (occupied s).card = Fintype.card I ∧
      D.test (fun i => orient (s i) F) = slot x r F := by
  obtain ⟨u,q⟩ := any_boundary p
  obtain ⟨L,b,v,t⟩ := enumerate (move p) ⟨u,q⟩ (travel p)
  refine ⟨L,b,marks v r,cuts p v t r,?_,assigned_test p v t r F⟩
  rw [occupied_image p,card_image_of_injective _ (assigned_injective p _),card_univ]

end Sparse

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
