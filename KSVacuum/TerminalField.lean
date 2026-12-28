import KSVacuum.ExactEvents

/-!
# Canonical blocked spatial links on each retained plane
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator TimeRing
set_option maxHeartbeats 160000

variable {N L M m n k : ℕ} {x c α δ t : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}


namespace Terminal

def blocked (hn : 0 < N) (r : Plan N M) (L : ℕ) (U : Config N) (e : Edge L) : GroupQ :=
  Haar.unit (r.atSize (field hn U) L (liftSite e.1) e.2)
    (r.atSize_unitary (unitary hn U) L _ _)

theorem blocked_meas (hn : 0 < N) (r : Plan N M) (L : ℕ) :
    Measurable (blocked hn r L) := by
  apply Measurable.of_eval
  intro e
  exact Measurable.subtype_mk ((random hn).exact_at r L _ _)

theorem blocked_field (hn : 0 < N) (r : Plan N M) (hl : 0 < L) (h : L ∈ r.inputs)
    (U : Config N) : field hl (blocked hn r L U) = r.atSize (field hn U) L := by
  funext v i
  exact congrFun ((Plan.atSize_periodic h (periodic hn U)).restrict hl v) i

def join (Z : Paths (Config L) n) (V : Paths (Gauge L) n) (e : Bond L n) : GroupQ :=
  match e.2.2 with
  | none => V e.1 e.2.1
  | some i => Z e.1 (e.2.1,i)

theorem join_meas : Measurable (fun z : Paths (Config L) n × Paths (Gauge L) n =>
    join z.1 z.2) := by
  apply Measurable.of_eval
  rintro ⟨j,v,_|i⟩ <;> simp only [join] <;> fun_prop

theorem joined (hl : 0 < L) (Z : Paths (Config L) n) (V : Paths (Gauge L) n) (j : Fin n) :
    spatial hl (join Z V) j = field hl (Z j) := rfl

def last (hn : 0 < N) (r : Plan N M) (Z : Paths (Config N) n) (V : Paths (Gauge L) n) :=
  join (fun j => blocked hn r L (Z j)) V

theorem last_meas (hn : 0 < N) (r : Plan N M) :
    Measurable (fun z : Paths (Config N) n × Paths (Gauge L) n => last hn r z.1 z.2) := by
  have k : Measurable (fun z : Paths (Config N) n => fun j => blocked hn r L (z j)) :=
    Measurable.of_eval (fun j => (blocked_meas hn r L).comp (measurable_pi_apply j))
  exact join_meas.comp ((k.comp measurable_fst).prodMk measurable_snd)

theorem last_field (hn : 0 < N) (r : Plan N M) (hl : 0 < L) (h : L ∈ r.inputs)
    (Z : Paths (Config N) n) (V : Paths (Gauge L) n) (j : Fin n) :
    spatial hl (last hn r Z V) j = r.atSize (field hn (Z j)) L :=
  blocked_field hn r hl h (Z j)

end Terminal
end KSVacuum.Physical
