import KSVacuum.IntervalParameters

/-!
# The retained coordinates and the kernel of the time blocking map
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis KSVacuum.QuotientVolume.Circle
namespace Interval
variable (hn : 0 < N)

def kept (A : Finset (Sites N)) (s : GaugeIndex N d) :=
  if s.2.1 = root hn then s.1.val + 1 = d else s.1.val = 0 ∧ s.2.1 ∈ A

instance (A : Finset (Sites N)) (s : GaugeIndex N d) : Decidable (kept hn A s) := by
  unfold kept
  split <;> infer_instance

abbrev Retained (hn : 0 < N) (A : Finset (Sites N)) (d : ℕ) := {s : GaugeIndex N d // kept hn A s}
abbrev Internal (hn : 0 < N) (A : Finset (Sites N)) (d : ℕ) := {s : GaugeIndex N d // ¬kept hn A s}

def coarse (A : Finset (Sites N)) (u : P N d) (s : Retained hn A d) := rearrange hn d u s.val

def vertex (A : Finset (Sites N)) (u : P N d) (s : Internal hn A d) := rearrange hn d u s.val

theorem law (A : Finset (Sites N)) (d : ℕ) :
    MeasurePreserving (fun u : P N d => (coarse hn A u,vertex hn A u)) volume
      (volume.prod volume) :=
  (measurePreserving_piEquivPiSubtypeProd (fun _ => (volume : Measure ℝ))
    (kept hn A)).comp (preserving (unipotent hn d))

def relative (u : P N d) (i : Fin d) (v : Sites N) : Color :=
  if v = root hn then 0 else fun a => u (i,v,a)

def full (u : P N d) (i : Fin d) (v : Sites N) : Color :=
  fun a => relative hn u i v a + accum hn u i.val a

theorem root_out (u : P N d) (i : Fin d) (a : Fin 3) :
    rearrange hn d u (i,root hn,a) = accum hn u (i.val+1) a := by
  rw [shift]
  rfl

theorem other_out (u : P N d) (i : Fin d) (v : Sites N) (h : v ≠ root hn) (a : Fin 3) :
    rearrange hn d u (i,v,a) = full hn u i v a := by simp [rearrange,full,relative,h]

theorem coarse_zero (hd : 0 < d) (A : Finset (Sites N)) (u : P N d) :
    coarse hn A u = 0 ↔
      (∀ a, (∑ j : Fin d, u (j,root hn,a)) = 0) ∧ ∀ v ∈ A, relative hn u ⟨0,hd⟩ v = 0 := by
  let last : Fin d := ⟨d-1,by omega⟩
  have hl : last.val+1 = d := by dsimp [last]; omega
  constructor
  · intro h
    constructor
    · intro a
      have w := congrFun h ⟨(last,root hn,a),by simp [kept,hl]⟩
      change rearrange hn d u (last,root hn,a) = 0 at w
      rwa [root_out,hl,total] at w
    intro v hv
    by_cases q : v = root hn
    · simp [relative,q]
    funext a
    have w := congrFun h ⟨(⟨0,hd⟩,v,a),by simp [kept,q,hv]⟩
    change rearrange hn d u (⟨0,hd⟩,v,a) = 0 at w
    simpa [other_out hn u _ v q,full] using w
  rintro ⟨h,b⟩
  funext s
  rcases s with ⟨⟨i,v,a⟩,q⟩
  change rearrange hn d u (i,v,a) = 0
  by_cases w : v = root hn
  · subst v
    simp only [kept,↓reduceIte] at q
    rw [root_out,q,total,h]
  simp only [kept,w,↓reduceIte] at q
  rw [other_out hn u i v w,show i = ⟨0,hd⟩ from Fin.ext q.1,full,b v q.2]
  simp

end Interval
end KSVacuum.QuotientVolume
