import KSVacuum.CoverKernelMatchedLap

/-!
# Summing matched derivatives over all translated interaction, Haar and chart roots
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}

open Perturbed.Variance.Roots
variable [Fintype X] [Fintype Y]

variable (h : Correspondence G H p q ρ σ L V D d)
    (a : 0 < α) (b : 0 < β) (t : α ≤ β)
    (r : 0 < R) (s : 0 ≤ B) (c : 0 ≤ C)

variable {F : X → (I → ℝ) → ℝ} {U : Y → (J → ℝ) → ℝ}
    (u : ∀ k, LocalTest G β B (ρ k) (F k))
    (v : ∀ k, LocalTest H β B (σ k) (U k))
    (m : ∀ k, Similar H p (σ k) L R α C (F (q k)) (U k))


def gatherPrice (V β B C D R : ℝ) (d : ℕ) :=
  sumPrice B (slopeCost B C R) (D*price V β d)

include h b r s c in
theorem Correspondence.gather_nonneg : 0 ≤ gatherPrice V β B C D R d :=
  sumPrice_nonneg s (slope_nonneg s c r) (mul_nonneg h.sites (price_nonneg h.volume b d))

include h a b t r s c u v m

theorem Correspondence.gather (z : 0 ≤ S) (e : 2*S ≤ L)
    (l : Aligned H p j S (R/2) x y) (k : J) (w : H.d j k < S/2) :
    |(∑ i, grad (p k) (F i) x) - ∑ i, grad k (U i) y| ≤
      gatherPrice V β B C D R d * exp (-(α/16)*S) := by
  have z' : 0 ≤ S/4 := by positivity
  have e' : 2*(S/4) ≤ L := by linarith only [z,e]
  rw [show -(α/16)*S = -(α/2/2)*(S/4) by ring]
  refine h.roots.contract k (fun i => grad (p k) (F i) x) (fun i => grad k (U i) y)
    b.le (by linarith only [a,t] : α/2 ≤ β) z' e' s (slope_nonneg s c r)
    (h.first.shell h.left h.volume b h.sites _) (h.second.shell h.right h.volume b h.sites _)
    ?_ ?_ ?_
  · intro i
    rw [G.flip]
    exact ((u i x).charged _).value
  · intro i
    rw [H.flip]
    exact ((v i y).charged _).value
  intro i hi
  rw [H.flip] at hi
  have d : H.d j (σ i) + S/4 ≤ S := by
    linarith only [H.tri j k (σ i),H.flip k (σ i),w,hi]
  exact (m i).gradient h.separated r a.le c z' e' hi
    (fun z => (u _ z).plain.mono (by norm_num)) (fun z => (v _ z).plain.mono (by norm_num))
    (l.move d)

end Compare

end KSVacuum.Hessian.Cover
