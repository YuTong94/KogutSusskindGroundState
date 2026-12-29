import KSVacuum.VarianceSymmetryProjection
import KSVacuum.RectFoldWindow
import KSVacuum.RegularUpperCompactApart

/-!
# Two spatial readouts through opposite temporal bands
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

variable {N M T r D : ℕ}

abbrev Index (N M r : ℕ) := (ZMod N × ZMod M) × Fin (2*r+1) × Fin 3

def center (T : ℕ) (a : Bool) : ZMod T := if a then ((T/2:ℕ) : ZMod T) else 0

def read (N M T r : ℕ) (a : Bool) (i : Index N M r) : Edge N M T :=
  ((i.1.1, i.1.2, center T a + (Folding.entry i.2.1:ZMod T)),i.2.2)

theorem read_injective (N M : ℕ) (a : Bool) (h : 2*r < T) :
    Function.Injective (read N M T r a) := by
  rintro ⟨⟨x,y⟩,i,e⟩ ⟨⟨x',y'⟩,j,d⟩ g
  simp only [read,Prod.mk.injEq,add_right_inj] at g
  obtain ⟨⟨rfl,rfl,t⟩,rfl⟩ := g
  have q := cast_box (c := 0) h (by unfold Folding.entry; omega)
    (by unfold Folding.entry; omega) t
  unfold Folding.entry at q
  rw [show i = j from Fin.ext (by omega)]

theorem read_time (a : Bool) (i : Index N M r) :
    Around r (center T a) (read N M T r a i).1.2.2 :=
  ⟨Folding.entry i.2.1, by unfold Folding.entry; omega, rfl⟩

theorem range_iff (a : Bool) (e : Edge N M T) :
    e ∈ Set.range (read N M T r a) ↔ Around r (center T a) e.1.2.2 := by
  refine ⟨by rintro ⟨i,rfl⟩; exact read_time a i, ?_⟩
  rintro ⟨u,v,w⟩
  obtain ⟨i,rfl⟩ := Folding.entry_exists u v
  exact ⟨((e.1.1,e.1.2.1),i,e.2),Prod.ext (Prod.ext rfl (Prod.ext rfl w.symm)) rfl⟩

def middle (r : ℕ) (e : (ZMod N × ZMod M) × Fin 3) : Index N M r :=
  (e.1,⟨r,by omega⟩,e.2)

theorem read_middle (a : Bool) (e : (ZMod N × ZMod M) × Fin 3) :
    read N M T r a (middle r e) = ((e.1.1,e.1.2,center T a),e.2) := by
  simp [middle,read,Folding.entry]

theorem apart (a : 2 ∣ T) (b : 20*D < T) (c : r ≤ T/8) (i j : Index N M r) :
    ¬ Around (4*D) (read N M T r false i).1.2.2 (read N M T r true j).1.2.2 :=
  FixedStop.apart a b ((read_time false i).mono c) ((read_time true j).mono c)

end KSVacuum.Haar.Forest.Rect.Mesh.Band
