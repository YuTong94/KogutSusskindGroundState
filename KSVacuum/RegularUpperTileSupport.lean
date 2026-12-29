import KSVacuum.RegularUpperTileSchedule
import KSVacuum.RegularUpperTailFace

/-!
# Every failed face forces a mark in a single admissible closed box
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}

namespace Schedule
variable (g : Schedule t m n) (hm : 0 < m) (hn : 0 < n)
include g hm hn

theorem local_test (h : j+1 ≤ d) (x y z : ℤ) :
    ∃ A B C, ∃ P : Program A B C 7 7 7,
    ∃ X₀ : ZMod (t.level 0).N, ∃ Y₀ : ZMod (t.level 0).M, ∃ Z₀ : ZMod (t.level 0).T,
      Shape m n (j+1) P ∧ ∀ θ U,
      read X₀ Y₀ Z₀ U ∈ P.bad θ ↔ Hit θ (t.historyField (j+1) h U) x y z := by
  have h₀ : 0 < d := by omega
  let Q := (t.move 0 h₀).P
  let factor := (m:ℤ)^j
  obtain ⟨A,a,ax⟩ := Knots.sample Q.east (g.first h₀) (x*factor) (wide m j)
  obtain ⟨B,b,by'⟩ := Knots.sample Q.north (g.first h₀) (y*factor) (wide m j)
  let C := (wide m j + 1)*n - 1
  have e : C+1 = (wide m j + 1)*n := Nat.sub_add_cancel (show 0 < (wide m j+1)*n by positivity)
  let P : Zoom n A B C (wide m j) (wide m j) (wide m j) := ⟨a,b,Cuts.straight e⟩
  let X₀ := Q.east.axis.t (x*factor)
  let Y₀ := Q.north.axis.t (y*factor)
  let Z₀ := (z*factor)*n
  refine ⟨A,B,C,Program.initial hm hn P,↑X₀,↑Y₀,↑Z₀,.next hm hn a b e,?_⟩
  intro θ U
  have p := Program.initial_physical hm hn P h (g.first h₀) (g.later h)
    (Coordinates.window A B C X₀ Y₀ Z₀ false false false) x y z false false false
    ax by' (Knots.straight e (g.clock h₀) (z*factor) false) U
  exact (((Program.initial hm hn P).test θ p).trans (front_iff x y z))

theorem support {θ : ℕ → ℝ} {ρ : ℝ} (h : i ≤ d) (p : 0 ≤ threshold ρ (θ i))
    (f : (t.level i).Face) :
    ∃ A B C, ∃ P : Program A B C 7 7 7,
    ∃ x : ZMod (t.level 0).N, ∃ y : ZMod (t.level 0).M, ∃ z : ZMod (t.level 0).T,
      Shape m n i P ∧ t.failed θ ρ i h f ⊆
        read x y z ⁻¹' P.bad (threshold ρ (θ i)) := by
  cases i with
  | zero =>
    let x := center f.1.1
    let y := center f.1.2.1
    let z := center f.1.2.2
    refine ⟨7,7,7,Program.identity 7 7 7,↑x,↑y,↑z,.zero,?_⟩
    intro U hu
    have d := (read_lift 7 7 7 x y z false false false U).fails (threshold ρ (θ 0))
    apply d.mpr
    exact (front_iff x y z).mpr (centered _ p U f.1 f.2.1 f.2.2 hu)
  | succ j =>
    obtain ⟨A,B,C,P,x,y,z,e,b⟩ :=
      g.local_test hm hn h (center f.1.1) (center f.1.2.1) (center f.1.2.2)
    exact ⟨A,B,C,P,x,y,z,e,fun U hu =>
      (b _ U).mpr (centered _ p (t.historyField _ h U) f.1 f.2.1 f.2.2 hu)⟩

end Schedule

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
