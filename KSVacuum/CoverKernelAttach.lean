import KSVacuum.CoverKernelPinned

/-!
# A unique lift at each spanning-tree edge
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

open Local Local.Block
variable {I A B Ω Ξ : Type} {α C D : ℝ}
variable {n m l : ℕ} {p : I → Grid.Sites n m l}
variable {P : Block (Lift I) A Ω} {Q : Block (Lift I) B Ξ}


def offset (P : Block (Lift I) A Ω) (Q : Block (Lift I) B Ξ) (a : A) (b : B)
    (u : Ω) (v : Ξ) : Sheet := (P.pos u a).2 - (Q.pos v b).2

theorem translate_iff (P : Block (Lift I) A Ω) (Q : Block (Lift I) B Ξ)
    (a : A) (b : B) (u : Ω) (v : Ξ) (z : Sheet) :
    (roll Q).pos (v,z) b = P.pos u a ↔
      (base P).pos u a = (base Q).pos v b ∧ z = offset P Q a b u v := by
  exact (translate_eq (P.pos u a) (Q.pos v b) z).trans (and_congr eq_comm Iff.rfl)

def attach (P : Block (Lift I) A Ω) (Q : Block (Lift I) B Ξ)
    (a : A) (b : B) (g : Ω → Ξ → ℝ) : Block (Lift I) (A ⊕ B) (Ω × Ξ) where
  pos t := (P.join (roll Q) a b (fun u v => g u v.1)).pos
    (t.1,t.2,offset P Q a b t.1 t.2)
  diam t := P.diam t.1 + Q.diam t.2
  mass := ((base P).join (base Q) a b g).mass

theorem base_attach (P : Block (Lift I) A Ω) (Q : Block (Lift I) B Ξ)
    (a : A) (b : B) (g : Ω → Ξ → ℝ) :
    base (attach P Q a b g) = (base P).join (base Q) a b g := by
  unfold base attach Local.Block.join
  rw [Block.mk.injEq]
  refine ⟨?_,rfl,rfl⟩
  funext t j
  cases j <;> rfl

theorem selected_mass (P : Block (Lift I) A Ω) (Q : Block (Lift I) B Ξ)
    (a : A) (b : B) (g : Ω → Ξ → ℝ) (u : Ω) (v : Ξ) :
    (P.join (roll Q) a b (fun i j => g i j.1)).mass
      (u,v,offset P Q a b u v) = (attach P Q a b g).mass (u,v) := by
  have e := translate_iff P Q a b u v (offset P Q a b u v)
  rw [and_iff_left rfl,eq_comm] at e
  exact ite_congr (propext e) (fun _ => rfl) (fun _ => rfl)

theorem Rooted.attach (h : Rooted p P α C) (k : Rooted p Q α D) (a : A) (b : B)
    {g : Ω → Ξ → ℝ} (r : ∀ u v, |g u v| ≤ 1) :
    Rooted p (Sheets.attach P Q a b g) α (C*D) := by
  refine ⟨h.rate,mul_nonneg h.cost k.cost,?_,?_⟩
  · rintro ⟨u,v⟩ e
    rw [← selected_mass] at e
    exact P.covers_join (roll Q) (grid p).nonneg (grid p).tri h.paths k.connected.paths
      a b (fun i j => g i j.1) (u,v,offset P Q a b u v) e
  rw [base_attach]
  exact h.marked.join k.marked h.cost k.cost a b r

end Sheets

end KSVacuum.Hessian.Cover
