import KSVacuum.WordCasimir

/-!
# Degree restricted functions on the finite product of spheres
-/

noncomputable section
open Finset
open scoped Quaternion
namespace KSVacuum.Physical.Test
open Haar

variable {N n k : ℕ} {w : Word N} {f g : Functions N}

def cut (N n : ℕ) : Submodule ℂ (Functions N) :=
  Submodule.span ℂ {f | ∃ w : Word N, Fits w n ∧ f = word w}

theorem word_mem (h : Fits w n) : word w ∈ cut N n := Submodule.subset_span ⟨_,h,rfl⟩

theorem cut_mono (h : n ≤ k) : cut N n ≤ cut N k := by
  apply Submodule.span_le.mpr
  rintro f ⟨w,hw,rfl⟩
  exact word_mem (fun e => (hw e).trans h)

theorem lower_le (h : Fits w n) : lower w ≤ cut N n := by
  apply Submodule.span_le.mpr
  rintro f ⟨v,rfl,hv,_⟩
  exact word_mem (fun e => (hv e).trans (h e))

theorem one_mem (N n : ℕ) : (1 : Functions N) ∈ cut N n :=
  word_mem (w := []) (fun _ => Nat.zero_le _)

theorem scalar_mem (N n : ℕ) (c : ℂ) : (ContinuousMap.const (Config N) c) ∈ cut N n := by
  have e : ContinuousMap.const (Config N) c = c • (1 : Functions N) := by ext1; simp
  rw [e]
  exact Submodule.smul_mem _ _ (one_mem _ _)

theorem coord_mem (e : Edge N) (a : ℍ) : coord e a ∈ cut N 1 := by
  have h := word_mem (w := [(e,a)]) (n := 1) (fun b => by simp [degree]; split <;> norm_num)
  simpa [word,atom] using h

theorem word_mul (h : Fits w n) (hg : g ∈ cut N k) :
    word w * g ∈ cut N (n+k) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    rw [← word_append]
    exact word_mem (fun e => by rw [degree_append]; exact Nat.add_le_add (h e) (hv e))
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem cut_mul (hf : f ∈ cut N n) (hg : g ∈ cut N k) :
    f * g ∈ cut N (n+k) := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,h,rfl⟩ := hy
    exact word_mul h hg
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem laplace_mem (hn : 0 < N) (h : Fits w n) : laplace hn (word w) ∈ cut N n := by
  have e := lower_le h (laplace_lower hn w)
  simpa only [sub_add_cancel] using (cut N n).add_mem e ((cut N n).smul_mem (value w:ℂ) (word_mem h))

end KSVacuum.Physical.Test
