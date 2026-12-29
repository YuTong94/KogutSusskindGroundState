import KSVacuum.MicroTransportContinuity

/-!
# Compact control of a finite family of transport sources on a fixed spatial torus
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}
variable {R c : ℝ} (b : Slab r R c)

def block (N M : ℕ) [NeZero N] [NeZero M] (R c : ℝ) : Set (SpaceTime N M) :=
  Set.Icc 0 c ×ˢ {p | ‖actual p.2 - actual p.1‖ ≤ R}

theorem block_compact : IsCompact (block N M R c) := by
  have a : Continuous (fun p : State N M × State N M => ‖actual p.2 - actual p.1‖) :=
    ((actual_continuous.comp continuous_snd).sub
      (actual_continuous.comp continuous_fst)).norm
  exact isCompact_Icc.prod (isClosed_le a continuous_const).isCompact

include b

theorem Slab.single (q : RealSource r f) :
    ∃ K : ℝ, ∀ z ∈ block N M R c, |(f (sample z)).re| ≤ K := by
  have h : ContinuousOn (fun z => (f (sample z)).re) (block N M R c) := by
    intro z hz
    have k : Tube r z.1 z.2.1 z.2.2 := b.tube hz.1 hz.2
    have w : ContinuousAt f (sample z) := (q k).1.continuousAt
    have a : ContinuousAt (fun z => f (sample z)) z :=
      w.comp (f := sample) (x := z) sample_continuous.continuousAt
    exact (Complex.continuous_re.continuousAt.comp a).continuousWithinAt
  exact block_compact.exists_bound_of_continuousOn h

theorem Slab.family {J : Type} [Fintype J] (F : J → Source N M)
    (q : ∀ j, RealSource r (F j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : State N M) s, s ∈ Set.Icc 0 c → ∀ Y ∈ Barrier.balls X R,
      ∀ j, |(F j (stateData X Y s)).re| ≤ K := by
  choose L h using fun j => b.single (q j)
  refine ⟨∑ j, |L j|,sum_nonneg fun j _ => abs_nonneg _,?_⟩
  intro X s hs Y hy j
  have w : (s,X,Y) ∈ block N M R c := ⟨hs,ball_chord hy b.radius.le⟩
  exact (h j _ w).trans ((le_abs_self _).trans
    (single_le_sum (f := fun i => |L i|) (fun i _ => abs_nonneg _) (mem_univ j)))

end KSVacuum.Physical.MicroEuler
