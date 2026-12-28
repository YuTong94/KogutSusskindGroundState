import KSVacuum.IntervalRetained

/-!
# Full vertex potentials biject with the kernel parameters
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis KSVacuum.QuotientVolume.Circle
namespace Interval
variable (hn : 0 < N)

abbrev Pot (N d : ℕ) := Fin d → Sites N → Color

def encode (w : Pot N d) : P N d := fun s =>
  if s.2.1 = root hn then
    if q : s.1.val + 1 < d then w ⟨s.1.val+1,q⟩ (root hn) s.2.2 else 0
  else w s.1 s.2.1 s.2.2

theorem decode (hd : 0 < d) {w : Pot N d} (h : w ⟨0,hd⟩ (root hn) = 0) {u : P N d}
    (q : rearrange hn d u = encode hn w) : full hn u = w := by
  funext i v a
  by_cases z : v = root hn
  · subst v
    by_cases t : i.val = 0
    · rw [show i = ⟨0,hd⟩ from Fin.ext t,h]
      simp [full,relative]
    let j : Fin d := ⟨i.val-1,by omega⟩
    have e : j.val + 1 = i.val := by dsimp [j]; omega
    have f := congrFun q (j,root hn,a)
    rw [root_out,e] at f
    have b : j.val+1 < d := by omega
    have k : (⟨j.val+1,b⟩ : Fin d) = i := Fin.ext e
    simpa [full,relative,encode,b,k] using f
  rw [← other_out hn u i v z,q]
  simp [encode,z]

theorem encode_full (A : Finset (Sites N)) {u : P N d} (hu : coarse hn A u = 0) :
    encode hn (full hn u) = rearrange hn d u := by
  funext s
  rcases s with ⟨i,v,a⟩
  by_cases z : v = root hn
  · subst v
    rw [root_out]
    by_cases h : i.val+1 < d
    · simp [encode,h,full,relative]
    have q : i.val+1 = d := by omega
    have t := ((coarse_zero hn (by omega) A u).mp hu).1 a
    simp [encode,q,total,t]
  rw [other_out hn u i v z]
  simp [encode,z]

def anchored (hd : 0 < d) (A : Finset (Sites N)) (w : Pot N d) : Prop :=
  ∀ v ∈ A, w ⟨0,hd⟩ v = 0

theorem kernel (hd : 0 < d) (A : Finset (Sites N)) (hA : root hn ∈ A) :
    Set.BijOn (full hn) {u : P N d | coarse hn A u = 0} {w | anchored hd A w} := by
  have b := ((rearrange hn d).equivOfDetNeZero (by rw [unipotent]; norm_num)).bijective
  refine ⟨?_,?_,?_⟩
  · intro u hu v hv
    funext a
    simp [full,((coarse_zero hn hd A u).mp hu).2 v hv]
  · intro u hu v hv p
    apply b.injective
    change rearrange hn d u = rearrange hn d v
    rw [← encode_full hn A hu,← encode_full hn A hv,p]
  intro w hw
  obtain ⟨u,q⟩ := b.surjective (encode hn w)
  change rearrange hn d u = encode hn w at q
  refine ⟨u,?_,decode hn hd (hw _ hA) q⟩
  funext s
  rcases s with ⟨⟨i,v,a⟩,z⟩
  change rearrange hn d u (i,v,a) = 0
  rw [q]
  by_cases t : v = root hn
  · simp only [kept,t,↓reduceIte] at z
    simp [encode,t,z]
  simp only [kept,t,↓reduceIte] at z
  have k := hw v z.2
  simp [encode,t,show i = ⟨0,hd⟩ from Fin.ext z.1,k]

end Interval
end KSVacuum.QuotientVolume
