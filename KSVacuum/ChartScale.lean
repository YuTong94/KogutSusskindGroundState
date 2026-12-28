import KSVacuum.VolumeError
import KSVacuum.Replacement

/-!
# A single threshold for all the errors on a retained chart
-/

noncomputable section
open Real
open scoped Quaternion
namespace KSVacuum.Weak
open Coordinates

structure ChartScale (m : ℕ) where
  C : ℝ
  k : ℕ
  positive : 0 < C
  angles : 4*Real.pi*(m:ℝ)^4 ≤ C
  degree : 8 ≤ k

variable {m N L M : ℕ} {hm : 1 < m} {x b : ℝ} {ι : Type*} [Fintype ι]

namespace ChartScale
variable (p : ChartScale m)

def d := widthAt p.C p.k
def remainder (x : ℝ) := p.C*R x^p.k*x^leftover

structure Ready (p : ChartScale m) (x : ℝ) : Prop where
  ge : 1 ≤ R x
  radius : p.d x ≤ 1
  residual : p.remainder x ≤ tolerance/4
  pin : pinCost m p.C p.C p.k x ≤ tolerance/4
  words : wordError m p.C p.k x ≤ tolerance/4
  jac : 2*(p.C*R x^6)*(p.d x)^2 ≤ tolerance/4

theorem ready : small p.Ready := by
  have h : 0 < tolerance/4 := by unfold tolerance; norm_num
  have e : 0 < leftover := by unfold leftover; norm_num
  have h₁ : small (fun x => p.d x ≤ 1) := eventual_decay eta_pos _ _ zero_lt_one
  have h₂ : small (fun x => p.remainder x ≤ tolerance/4) := eventual_decay e _ _ h
  have h₃ : small (fun x => pinCost m p.C p.C p.k x ≤ tolerance/4) := eventual_decay e _ _ h
  have h₄ : small (fun x => wordError m p.C p.k x ≤ tolerance/4) := eventual_decay e _ _ h
  have h₅ := eventual_decay (show 0 < η * (2:ℕ) by have := eta_pos; positivity)
    (2*p.C^3) (6+p.k*2) h
  apply ((log_large 1).and (h₁.and (h₂.and (h₃.and (h₄.and h₅))))).mono
  rintro x hx _ ⟨hr,h₁,h₂,h₃,h₄,h₅⟩
  refine ⟨by simpa using hr,h₁,h₂,h₃,h₄,?_⟩
  rw [rpow_mul_natCast hx.le,pow_add,pow_mul] at h₅
  unfold d widthAt
  convert h₅ using 1
  ring

theorem nonneg (hx : 0 < x) (hr : 1 ≤ R x) : 0 ≤ p.d x := by
  have := p.positive
  have : 0 < R x := by linarith
  unfold d widthAt
  positivity

theorem dominates (g : GridAt m hm N x b L) (hx : 0 < x) (hr : 1 ≤ R x) :
    4*Real.pi*(L:ℝ)^4*x^η ≤ p.d x := by
  have hR : 0 < R x := by linarith
  calc
    _ ≤ 4*Real.pi*((m:ℝ)*R x^2)^4*x^η := by have := g.count; gcongr
    _ = (4*Real.pi*(m:ℝ)^4)*R x^8*x^η := by ring
    _ ≤ _ := by
      have := p.positive
      have := p.angles
      have := p.degree
      unfold d widthAt
      gcongr

end ChartScale

theorem Retained.to_cube {hl : 0 < L} {r : Plan L M} {τ : ι → ι} {w : ι → ℍ}
    {z : Space hl ι} (t : Retained hl r τ w b x z) (hp : principal hl z) (hr : r.Large)
    (hw : ∀ j, ‖w j‖ = 1) (g : GridAt m hm N x b L) (hx : 0 < x) (h : 1 ≤ R x)
    (p : ChartScale m) :
    (∀ j v i, ‖Coordinates.spatial hl z j v i‖ ≤ p.d x) ∧ (∀ j s, ‖angle hl z j s‖ ≤ p.d x) := by
  have hb := g.cut.le.trans (div_le_self hx.le (one_le_pow₀ h))
  have e := p.dominates g hx h
  have hs (j : ι) (v : Site) (i : Axis) := (t.space_bound hr hp g.cut.pos hb j v i).trans e
  refine ⟨hs,?_⟩
  rintro j (a | a)
  · have k := hs j (liftSite a.val.1) a.val.2
    rw [Coordinates.spatial,index_lift,branchFill,Prod.mk.eta,dite_eq_right a.property] at k
    exact k
  · have k := t.time_bound hw hp g.cut.pos hb j a.val
    rw [temporal,index_lift,rootFill,dite_eq_right a.property] at k
    have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
    exact k.trans ((by have := le_self_pow₀ hL (by decide : 4 ≠ 0); gcongr; norm_num :
      2*Real.pi*L*x^η ≤ 4*Real.pi*(L:ℝ)^4*x^η).trans e)

end KSVacuum.Weak
