import KSVacuum.CoverKernelRaw

/-!
# Periodic inputs also repeat on anisotropic multiples of a rectangular mesh
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Cover
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}


open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
variable {r : ℕ} {F : Coefficient r} {G : Entries}

theorem RepeatingEntry.tiled (a : RepeatingEntry N M T F) (h : ParentTiling N M T N' M' T') :
    RepeatingEntry N' M' T' F := by
  obtain ⟨u,x⟩ := h.east
  obtain ⟨v,y⟩ := h.north
  obtain ⟨w,z⟩ := h.time
  intro i s I
  have e : Energy.stride T' N' M' s =
      Energy.stride T N M (s.1*w,s.2.1*u,s.2.2*v) := by
    simp only [Energy.stride,x,y,z,Nat.cast_mul,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  rw [e]
  exact a i _ I

theorem RepeatingClassical.tiled (a : RepeatingClassical N M T G)
    (h : ParentTiling N M T N' M' T') : RepeatingClassical N' M' T' G :=
  fun d hd => (a d hd).tiled h

theorem RepeatingLower.tiled (a : RepeatingLower N M T G)
    (h : ParentTiling N M T N' M' T') : RepeatingLower N' M' T' G :=
  fun j hj d hd => (a j hj d hd).tiled h

theorem ParentTiling.edge_comp {N₁ M₁ T₁ : ℕ} [NeZero N₁] [NeZero M₁] [NeZero T₁]
    (a : ParentTiling N M T N' M' T') (b : ParentTiling N' M' T' N₁ M₁ T₁)
    (c : ParentTiling N M T N₁ M₁ T₁) :
    a.edge ∘ b.edge = c.edge := by
  funext e
  refine Prod.ext ?_ rfl
  change a.vertex (b.vertex e.1) = c.vertex e.1
  rw [← root_projects e.1,b.vertex_project,a.vertex_project,c.vertex_project]

end KSVacuum.Haar.Forest.Rect.Mesh
