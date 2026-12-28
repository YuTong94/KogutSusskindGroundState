import KSVacuum.PWIsometry

/-!
# Changing one control and one target while embedding the untouched labels
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}

def widen (h : m ≤ k) (i : Idx m) : Idx k :=
  ⟨Fin.castLE (Nat.succ_le_succ h) i.1,i.2⟩

theorem widen_injective (h : m ≤ k) : Function.Injective (widen h) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  have f : a = b := Fin.ext (congrArg (fun x : Idx k => x.1.val) e)
  subst b
  have t : u = v := eq_of_heq (Sigma.mk.inj e).2
  rw [t]

theorem phi_widen (h : m ≤ k) (i : Idx m) : phi (widen h i) = phi i := rfl

structure Step (N : ℕ) where
  tree : Branch N
  free : Free N
  side : Bool

abbrev Labels (N m n : ℕ) := (Branch N → Idx m) × (Free N → Idx n)

namespace Step

variable (g : Step N)

def read (i : Labels N m n) : Pair m n := (i.1 g.tree, i.2 g.free)

def scatter (i : Labels N m n) (z : Pair (m+n) n) : Labels N (m+n) n :=
  (Function.update (fun a => widen (Nat.le_add_right m n) (i.1 a)) g.tree z.1,
    Function.update i.2 g.free z.2)

theorem read_scatter (i : Labels N m n) (z : Pair (m+n) n) :
    g.read (g.scatter i z) = z := by simp [read,scatter]

theorem injective (i : Labels N m n) : Function.Injective (g.scatter i) :=
  Function.LeftInverse.injective (g.read_scatter i)

def Same (i j : Labels N m n) :=
  (∀ a, a ≠ g.tree → i.1 a = j.1 a) ∧ (∀ e, e ≠ g.free → i.2 e = j.2 e)

theorem same_of_eq {i j : Labels N m n} {z w : Pair (m+n) n}
    (h : g.scatter i z = g.scatter j w) : g.Same i j := by
  constructor
  · intro a ha
    have e := congrFun (congrArg Prod.fst h) a
    simp only [scatter,Function.update_of_ne ha] at e
    exact widen_injective _ e
  · intro e he
    have a := congrFun (congrArg Prod.snd h) e
    simpa only [scatter,Function.update_of_ne he] using a

theorem same_scatter {i j : Labels N m n} (h : g.Same i j) :
    g.scatter i = g.scatter j := by
  funext z
  apply Prod.ext
  · funext a
    by_cases ha : a = g.tree
    · subst a; simp [scatter]
    simp only [scatter,Function.update_of_ne ha,h.1 _ ha]
  · funext e
    by_cases he : e = g.free
    · subst e; simp [scatter]
    simp only [scatter,Function.update_of_ne he,h.2 _ he]

theorem same_read {i j : Labels N m n} (h : g.Same i j) (k : g.read i = g.read j) : i = j := by
  apply Prod.ext
  · funext a
    by_cases ha : a = g.tree
    · subst a; exact congrArg Prod.fst k
    exact h.1 _ ha
  · funext e
    by_cases he : e = g.free
    · subst e; exact congrArg Prod.snd k
    exact h.2 _ he

end Step

end KSVacuum.Physical.PW
