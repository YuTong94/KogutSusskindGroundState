import KSVacuum.TerminalHaar
import KSVacuum.HaarTree
import KSVacuum.AngleSlots
import KSVacuum.LowerTests

/-!
# The terminal spacetime links and the single closing gauge
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

abbrev Vertex (L n : ℕ) := Fin n × Sites L
abbrev Labels (hl : 0 < L) (n : ℕ) := Fin n × Slot hl
abbrev Values (hl : 0 < L) (n : ℕ) := Labels hl n → GroupQ

def src (e : Bond L n) : Vertex L n := (e.1,e.2.1)

def dst (hl : 0 < L) (e : Bond L n) : Vertex L n :=
  match e.2.2 with
  | some i => (e.1,Haar.target hl (e.2.1,i))
  | none => (finRotate n e.1,e.2.1)

def act (hl : 0 < L) (U : Terminal L n) (g : Vertex L n → GroupQ) (e : Bond L n) :=
  (g (src e))⁻¹ * U e * g (dst hl e)

def seam (Ω : GroupQ) (j : Fin n) := if j.val+1=n then Ω else 1
def twist (Ω : GroupQ) (j : Fin n) := reprQ (seam Ω j)

theorem twist_unit (Ω : GroupQ) (j : Fin n) : ‖twist Ω j‖ = 1 := repr_unit _

def assemble (hl : 0 < L) (Ω : GroupQ) (v : Values hl n) (e : Bond L n) : GroupQ :=
  match e.2.2 with
  | some i => if h : onTree (e.2.1,i) then 1 else v (e.1,.inl ⟨(e.2.1,i),h⟩)
  | none =>
    if h : e.2.1 = origin hl then seam Ω e.1 else v (e.1,.inr ⟨e.2.1,h⟩) * seam Ω e.1

theorem seam_cont (i : Fin n) : Continuous (fun Ω => seam Ω i) := by
  unfold seam
  split
  · exact continuous_id
  exact continuous_const

theorem assemble_cont : Continuous (fun z : GroupQ × Values hl n => assemble hl z.1 z.2) := by
  apply continuous_pi
  rintro ⟨i,v,_|a⟩
  · have t : Continuous (fun z : GroupQ × Values hl n => seam z.1 i) :=
      (seam_cont i).comp continuous_fst
    simp only [assemble]
    split
    · exact t
    exact ((continuous_apply _).comp continuous_snd).mul t
  simp only [assemble]
  split
  · exact continuous_const
  exact (continuous_apply _).comp continuous_snd

theorem undo (U : Terminal L n) (g : Vertex L n → GroupQ) :
    act hl (act hl U g) g⁻¹ = U := by
  funext e
  simp [act,mul_assoc]

end KSVacuum.Weak.TerminalChart
