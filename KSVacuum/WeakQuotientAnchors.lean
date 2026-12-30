import KSVacuum.IntervalReference
import KSVacuum.WeakQuotientSection

/-!
# Coarse gauge labels are the retained interval slots
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

/-- The spatial anchors with the projection onto their cells. -/
structure Anchors (hn : 0 < N) (hm : 0 < M) where
  embed : Sites M → Sites N
  project : Sites N → Sites M
  left : Function.LeftInverse project embed
  based : embed (root hm) = root hn

namespace Anchors

variable (a : Anchors hn hm)

def sites := univ.image a.embed

theorem mem (v : Sites M) : a.embed v ∈ a.sites := mem_image_of_mem _ (mem_univ _)

theorem has_root : root hn ∈ a.sites := a.based ▸ a.mem (root hm)

theorem root_iff (v : Sites M) : a.embed v = root hn ↔ v = root hm := by
  rw [← a.based,a.left.injective.eq_iff]

theorem project_root : a.project (root hn) = root hm := by
  rw [← a.based,a.left (root hm)]

def keep (hd : 0 < d) : Sites M × Fin 3 ≃ Retained hn a.sites d where
  toFun p :=
    ⟨(if a.embed p.1 = root hn then ⟨d-1,by omega⟩ else ⟨0,hd⟩,a.embed p.1,p.2),by
       by_cases q : a.embed p.1 = root hn
       · simp only [kept,q,↓reduceIte]
         omega
       simp [kept,q,a.mem]⟩
  invFun p := (a.project p.val.2.1,p.val.2.2)
  left_inv p := by simp only [a.left p.1]
  right_inv := by
    rintro ⟨⟨i,v,c⟩,q⟩
    apply Subtype.ext
    by_cases h : v = root hn
    · subst v
      simp only [kept,↓reduceIte] at q
      simp only [a.project_root,a.based,↓reduceIte]
      exact congrArg (fun t => (t,root hn,c)) (Fin.ext (by simp; omega))
    simp only [kept,h,↓reduceIte] at q
    obtain ⟨j,rfl⟩ : ∃ j, a.embed j = v := by
      obtain ⟨j,_,w⟩ := mem_image.mp q.2
      exact ⟨j,w⟩
    simp only [a.left j,h,↓reduceIte]
    exact congrArg (fun t => (t,a.embed j,c)) (Fin.ext q.1.symm)

end Anchors

end KSVacuum.QuotientVolume.Interval
