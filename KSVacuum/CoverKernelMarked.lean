import KSVacuum.CoverKernelDiagonal
import KSVacuum.ConnectedBound

/-!
# Spanning-tree attachments over summable cover assignments
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Local Local.Block
variable {X I A B Ω Ξ : Type} {G : Grid X} {α C D L : ℝ}
variable {P : Block X A Ω} {Q : Block X B Ξ}


/-- A pinned majorant with no finiteness assumption on assignments or labels. -/
def Marked (P : Block X A Ω) (α C : ℝ) :=
  ∀ a x, Mass (P.pinned α a x) C

theorem marked_finite [Fintype Ω] : Marked P α C ↔ P.Bound α C := by
  constructor
  · intro h a x
    simpa only [tsum_fintype] using (h a x).bound
  intro h a x
  exact ⟨P.pin_nonneg _ _,(hasSum_fintype _).summable,by rw [tsum_fintype]; exact h a x⟩

theorem Mass.reindex {f : X → ℝ} (h : Mass f C) (e : I ≃ X) :
    Mass (fun i => f (e i)) C :=
  ⟨fun i => h.nonneg (e i),e.summable_iff.mpr h.summable,(e.tsum_eq f).trans_le h.bound⟩

theorem Marked.join (h : Marked P α C) (k : Marked Q α D)
    (c : 0 ≤ C) (d : 0 ≤ D) (a : A) (b : B) {g : Ω → Ξ → ℝ}
    (r : ∀ u v, |g u v| ≤ 1) : Marked (P.join Q a b g) α (C*D) := by
  rintro (j|j) x
  · rw [mul_comm]
    exact ((h j x).pairs d (fun u => k b (P.pos u a))).mono
      ((P.join Q a b g).pin_nonneg _ _) (fun ⟨u,v⟩ => pin_first r j x u v)
  refine (((k j x).pairs c (fun v => h a (Q.pos v b))).reindex
    (Equiv.prodComm Ω Ξ)).mono ((P.join Q a b g).pin_nonneg _ _) ?_
  rintro ⟨u,v⟩
  exact (pin_second (P:=P) (Q:=Q) (a:=a) (z:=b) (α:=α) r j x u v).trans_eq (mul_comm ..)

/-- Both the path-length charge and its pinned sum survive every attachment. -/
structure Connected (G : Grid X) (P : Block X A Ω) (α C : ℝ) : Prop where
  rate : 0 ≤ α
  cost : 0 ≤ C
  paths : P.Covers G.d
  marked : Marked P α C

theorem Connected.join (h : Connected G P α C) (k : Connected G Q α D)
    (a : A) (b : B) {g : Ω → Ξ → ℝ} (r : ∀ u v, |g u v| ≤ 1) :
    Connected G (P.join Q a b g) α (C*D) :=
  ⟨h.rate,mul_nonneg h.cost k.cost,
    P.covers_join Q G.nonneg G.tri h.paths k.paths a b g,h.marked.join k.marked h.cost k.cost a b r⟩

end KSVacuum.Hessian.Cover
