import KSVacuum.ForestJoint

/-!
# An oriented edge realization of a rooted forest
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

structure Routing {V : Type} (t : Tree V) (E : Type) where
  first : E → V
  last : E → V
  branch : t.Inside → E
  forward : t.Inside → Bool
  endpoints : ∀ i, (first (branch i),last (branch i)) =
    if forward i then (i.val,t.p i.val) else (t.p i.val,i.val)

variable {V E G : Type} {t : Tree V} (L : Routing t E)

theorem Routing.injective : Function.Injective L.branch := by
  intro i j h
  have a := t.drop i.val i.property
  have b := t.drop j.val j.property
  have e := (L.endpoints i).symm.trans ((congrArg (fun z => (L.first z,L.last z)) h).trans
    (L.endpoints j))
  apply Subtype.ext
  split_ifs at e <;> rw [Prod.mk.injEq] at e
  · exact e.1
  · rw [e.2] at a
    rw [← e.1] at b
    omega
  · rw [e.1] at a
    rw [← e.2] at b
    omega
  exact e.2

def Routing.used (e : E) := e ∈ Set.range L.branch

abbrev Routing.Rest := {e : E // ¬L.used e}

variable [Group G]

def Routing.oriented (U : E → G) (i : t.Inside) :=
  if L.forward i then U (L.branch i) else (U (L.branch i))⁻¹

def Routing.coordinates (U : E → G) :=
  let u := L.oriented U
  (t.extract u,t.fix (fun j : L.Rest => L.first j.val)
    (fun j => L.last j.val) u (fun j => U j.val))

def Routing.fixed (U : E → G) (e : E) :=
  let g := t.gauge (L.oriented U)
  (g (L.first e))⁻¹ * U e * g (L.last e)

def Routing.restore (z : (t.Inside → G) × (L.Rest → G)) (e : E) :=
  let g := t.extend z.1
  g (L.first e) * (if h : L.used e then 1 else z.2 ⟨e,h⟩) * (g (L.last e))⁻¹

end KSVacuum.Haar.Forest
