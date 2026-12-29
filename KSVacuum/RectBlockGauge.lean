import KSVacuum.RectBlockPeriod
import KSVacuum.EllipticPeriodicFormGauge

/-!
# Tangent gradients sample the exact anchor potential, including both connectors
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
variable {k n m l r N M T X Y L : ℕ}
  (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero X] [NeZero Y] [NeZero L]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy.Flow
variable {d : ℕ} {g f : AxisMap d} {c B α : ℝ} (D : Responses g f c)
  (grid : CompleteGrid g f c B α) (fam : PeriodicGrid.Family g f N M X Y c B α)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B α)
  (U : PeriodicGrid.Forms.Columns g f T N M X Y c)
  (h : X ∣ L) (q : Y ∣ L) (A : Edge N M T → ℍ)
variable [NeZero n] [NeZero m] [NeZero l]
  (i : Fin 3) (e : Edge n m l) (z : Sample k) (φ : Vert N M T → ℍ)

def gradQ (φ : Vert N M T → ℍ) (e : Edge N M T) := φ (tip e) - φ e.1

omit [NeZero N] [NeZero M] [NeZero T] in
theorem gaugeQ :
    TreeChart.linear (A + gradQ φ) =
      changeFrame (TreeChart.linear A) (fun x => ofAdd (φ x)) := by
  funext e
  apply Multiplicative.toAdd.injective
  simp only [TreeChart.linear,changeFrame,toAdd_ofAdd,toAdd_mul,toAdd_inv,Pi.add_apply,gradQ]
  abel

def shiftLink (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
    (v : Vert n m l) (z : Sample k) :=
  (connector (TreeChart.linear A) (P.anchor v) (shift z.1) (shift z.2)).toAdd

def bridge (P : Mesh k N M T n m l) (A : Edge N M T → ℍ) (v : Vert n m l) :=
  avg (shiftLink P A v)

def plain (P : Mesh k N M T n m l) (A : Edge N M T → ℍ) (e : Edge n m l) :=
  avg (fun z : Sample k => (Rect.segment (TreeChart.linear A)
    (offsetAt (P.anchor e.1) (shift z.1) (shift z.2)) e.2 (P.span e.1 e.2)).toAdd)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem read_gradient :
    Linearized.read P (A + gradQ φ) = Linearized.read P A + gradQ (φ ∘ P.anchor) := by
  let : NeZero k := ⟨by have := P.east.large; omega⟩
  funext e
  have l : additiveWord P (A + gradQ φ) e.1 (e.2,false) =
      fun z => additiveWord P A e.1 (e.2,false) z + gradQ (φ ∘ P.anchor) e := by
    funext z
    simp only [additiveWord,gaugeQ,word_gauge,toAdd_mul,toAdd_inv,toAdd_ofAdd,other,
      Bool.false_eq_true,↓reduceIte,gradQ,tip,Function.comp_apply]
    abel
  rw [Linearized.read,l,avg_add,avg_const]
  rfl

omit [NeZero N] [NeZero M] [NeZero T] in
theorem read_plain :
    Linearized.read P A = plain P A - gradQ (bridge P A) := by
  funext e
  simp only [Linearized.read,avg,additiveWord,word,detour,Mesh.travel,Bool.false_eq_true,↓reduceIte,
    toAdd_mul,toAdd_inv,P.reaches,walk,plain,gradQ,bridge,shiftLink,tip,Pi.sub_apply]
  simp only [smul_add,sum_add_distrib,sum_neg_distrib,smul_neg]
  abel

end KSVacuum.Haar.Forest.Rect.Linearized
