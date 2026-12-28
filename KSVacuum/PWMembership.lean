import KSVacuum.PWNormalized
import KSVacuum.LinkSpace

/-!
# Recognizing a scalar function in the one-link polynomial filtration
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature
variable {m n : ℕ} {f g : GroupQ → ℂ}

def InCut (n : ℕ) (f : GroupQ → ℂ) := ∃ v ∈ polys n, ∀ q, v q = f q

theorem InCut.representative (h : InCut n f) (c : Continuous f) :
    (⟨f,c⟩ : Functions₁) ∈ polys n := by
  obtain ⟨v,hv,e⟩ := h
  exact (show v = ⟨f,c⟩ from ContinuousMap.ext e) ▸ hv

theorem InCut.mono (h : InCut m f) (e : m ≤ n) : InCut n f := by
  obtain ⟨v,hv,k⟩ := h
  exact ⟨v,polys_mono e hv,k⟩

theorem InCut.add (h : InCut n f) (k : InCut n g) :
    InCut n (fun q => f q+g q) := by
  obtain ⟨u,hu,i⟩ := h
  obtain ⟨v,hv,j⟩ := k
  exact ⟨u+v,Submodule.add_mem _ hu hv,fun q => by simp [i,j]⟩

theorem InCut.left (h : InCut n f) (z : ℂ) : InCut n (fun q => z*f q) := by
  obtain ⟨u,hu,i⟩ := h
  exact ⟨z • u,Submodule.smul_mem _ _ hu,fun q => by simp [i]⟩

theorem InCut.right (h : InCut n f) (z : ℂ) : InCut n (fun q => f q*z) := by
  simpa only [mul_comm z] using h.left z

theorem InCut.sum {ι : Type} (s : Finset ι) (w : ι → GroupQ → ℂ) (h : ∀ i, InCut n (w i)) :
    InCut n (fun q => ∑ i ∈ s, w i q) := by
  choose v hv e using h
  exact ⟨∑ i ∈ s, v i,(polys n).sum_mem (fun i _ => hv i),
    fun q => by simp only [_root_.sum_apply,e]⟩

theorem InCut.coord (h : InCut n f) (i : Fin 4) :
    InCut (n+1) (fun q => letter (frame4 i) q * f q) := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨_,coordinate_mul i hv,fun q => by simp [e]⟩

theorem coordinate0 (q : GroupQ) : letter (frame4 0) q = Hopf.a q := by
  simp [letter,frame4,Quaternion.inner_def,Hopf.a]

theorem coordinate1 (q : GroupQ) : letter (frame4 1) q = Hopf.b q := by
  simp [letter,frame4,Quaternion.inner_def,Hopf.b]

theorem coordinate2 (q : GroupQ) : letter (frame4 2) q = Hopf.c q := by
  simp [letter,frame4,Quaternion.inner_def,Hopf.c]

theorem coordinate3 (q : GroupQ) : letter (frame4 3) q = Hopf.d q := by
  simp [letter,frame4,Quaternion.inner_def,Hopf.d]

end KSVacuum.Physical.PW
