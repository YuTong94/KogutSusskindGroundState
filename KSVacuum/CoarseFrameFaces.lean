import KSVacuum.CoarseDomination
import KSVacuum.RectMarginRound

/-!
# The actual spacetime plaquettes as a grid for band completion
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open Bands Bands.Geometry
variable {N M T : ℕ} {U : Edge N M T → GroupQ}
  {x : Vert N M T} {i j : Fin 3} {δ : ℝ}

def face (x : Vert N M T) (i j : Fin 3) : Face (Edge N M T) :=
  ⟨(x,i),(x+step i,j),(x,j),(x+step j,i)⟩

def board (N M T : ℕ) : Bands.Geometry.Grid (Vert N M T) (Edge N M T) where
  src e := e.1
  dst := tip
  faces := {f | ∃ x i j, f = face x i j}
  start := by rintro _ ⟨x,i,j,rfl⟩; rfl
  endpt := by rintro _ ⟨x,i,j,rfl⟩; exact add_right_comm x (step i) (step j)
  one := by rintro _ ⟨x,i,j,rfl⟩; rfl
  two := by rintro _ ⟨x,i,j,rfl⟩; rfl

theorem regular_iff (b : 0 ≤ δ) : (board N M T).regular U δ ↔ Curvature U δ := by
  constructor
  · intro a
    refine ⟨b,fun y k l => ?_⟩
    rw [dist_repr]
    have w := a (face y k l) ⟨y,k,l,rfl⟩
    simpa only [Face.error,face] using w
  intro a f hf
  obtain ⟨y,k,l,rfl⟩ := hf
  simpa only [dist_repr,Face.error,face] using a.face y k l

theorem regular_round (b : 0 ≤ δ) (d : δ ≤ 2*Real.pi) :
    (board N M T).regular U (Mesh.chord δ) ↔ Mesh.Round U δ :=
  (regular_iff ((div_nonneg b Real.pi_pos.le).trans (Mesh.chord_bounds b d).1)).trans
    (Mesh.round_iff U b d).symm

theorem in_frame {r : ℝ} {g : Vert N M T → GroupQ}
    (a : ∀ e, dist (changeFrame U g e) 1 ≤ r) : (board N M T).inFrame U r := by
  refine ⟨g⁻¹,fun e => ?_⟩
  change ‖reprQ (g⁻¹ e.1 * U e * (g⁻¹ (tip e))⁻¹) - 1‖ ≤ r
  rw [Pi.inv_apply,Pi.inv_apply,inv_inv]
  simpa only [changeFrame,dist_repr,map_one] using a e

theorem step_clock (x : Vert N M T) (i : Fin 3) :
    (x+step i).2.2 = x.2.2 ∨ (x+step i).2.2 = x.2.2+1 := by
  fin_cases i <;> simp [step]

theorem face_clock {e : Edge N M T} (h : e ∈ (face x i j).edges) :
    e.1.2.2 = x.2.2 ∨ e.1.2.2 = x.2.2+1 := by
  simp only [face,Face.edges,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact step_clock _ _
  · exact .inl rfl
  exact step_clock _ _

theorem face_close {e d : Edge N M T} (a : e ∈ (face x i j).edges)
    (b : d ∈ (face x i j).edges) : Around 1 e.1.2.2 d.1.2.2 := by
  have h : Around 1 x.2.2 (x.2.2+1) := ⟨1,by simp,by simp⟩
  rcases face_clock a with u|u <;> rcases face_clock b with v|v <;> rw [u,v]
  · exact .refl _
  · exact h
  · exact h.symm
  exact .refl _

end KSVacuum.Haar.Forest.Rect.CoarseFrame
