import KSVacuum.RegularUpperChessGeometry
import KSVacuum.RegularUpperChessPhysical
import KSVacuum.RegularUpperChessSlots

/-!
# Single and repeated families of physical tile events
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {I J H : Type} {m : ℕ}

namespace Family

variable {w : ℕ}

def single [NeZero N] (u : w+1 ≤ N) (x : ZMod N) : Family Unit N w where
  start _ := x
  facing _ := false
  disjoint := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ e
    have a : (i.val:ZMod N) = ↑j.val := add_left_cancel e
    refine Prod.ext rfl ?_
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le u),
      ZMod.val_natCast_of_lt (j.isLt.trans_le u)] using congrArg ZMod.val a

def copies (D : Cut N (2*m) (fun _ => w)) : Family (ZMod (2*m)) N w where
  start := D.point
  facing := sign
  disjoint := by
    rintro ⟨i,j⟩ ⟨u,v⟩ e
    have d : (⟨i,j⟩ : Σ _ : ZMod (2*m), Fin (w+1)) = ⟨u,v⟩ := D.cover.injective e
    exact congrArg (fun z => (z.1,z.2)) d

variable (X : Family I N a) (Y : Family J M b) (S : Family H T c)

def marks (f : Tile a b c → ℝ) := oriented X.facing Y.facing S.facing f

def events (E : Set (Tile a b c)) : Events I J H a b c :=
  fun i => (orientX (X.facing i.1) ∘ orientY (Y.facing i.2.1) ∘ orientT (S.facing i.2.2)) ⁻¹' E

theorem measurable {E : Set (Tile a b c)} (e : MeasurableSet E) (i : I × J × H) :
    MeasurableSet (events X Y S E i) :=
  e.preimage ((orientX_measurable _).comp ((orientY_measurable _).comp (orientT_measurable _)))

theorem indicators_eq (E : Set (Tile a b c)) :
    indicators (events X Y S E) = marks X Y S (E.indicator fun _ => 1) := by
  funext i j k U
  by_cases e : orientX (X.facing i) (orientY (Y.facing j) (orientT (S.facing k) U)) ∈ E <;>
    simp [indicators,marks,events,oriented,e]

def event (E : Set (Tile a b c)) := occurs X.start Y.start S.start (events X Y S E)

variable [Fintype I] [Fintype J] [Fintype H] [NeZero N] [NeZero M] [NeZero T] {d s : ℝ}

def value (d s : ℝ) (f : Tile a b c → ℝ) :=
  mass X.start Y.start S.start (kernelLimit d s spatialPotential) (marks X Y S f)

theorem nonneg (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)
    {f : Tile a b c → ℝ} (e : BoundedMark f) : 0 ≤ value X Y S d s f :=
  (oriented_good X.facing Y.facing S.facing e).mass_nonneg _ _ _
    (sampled_plane p q h).kernel.nonneg

theorem probability (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)
    {E : Set (Tile a b c)} (e : MeasurableSet E) :
    (sampleLaw N M T d s).real (event X Y S E) =
      value X Y S d s (E.indicator fun _ => 1) / Z N M T d s := by
  rw [event,occurs_probability _ _ _ p q h (measurable X Y S e),indicators_eq]
  rfl

end Family
end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
