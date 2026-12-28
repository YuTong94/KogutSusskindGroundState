import KSVacuum.TreeParent

/-!
# Gauge parameters and quotient coordinates on a time circle

The input slots on spatial tree links store the based vertex potential,
and the time link at the spatial root stores a constant translation.
Every other slot is an independent quotient coordinate.
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis
variable (hn : 0 < N)

namespace Circle
abbrev Color := Fin 3 → ℝ
abbrev Slot (N T : ℕ) := Fin T × (Edge N ⊕ Sites N) × Fin 3
abbrev Data (N T : ℕ) := Slot N T → ℝ
abbrev Twist (T : ℕ) := Fin T → Color →ₗ[ℝ] Color

def reserved (s : Slot N T) :=
  match s.2.1 with
  | .inl e => onTree e
  | .inr v => v = root hn

instance (s : Slot N T) : Decidable (reserved hn s) := by
  unfold reserved; split <;> infer_instance

def order (s : Slot N T) :=
  match s.2.1 with
  | .inl e => if onTree e then depth e.1 + 1 else 2*N+2
  | .inr v => if v = root hn then 0 else 2*N+2

def based (u : Data N T) (t : Fin T) (v : Sites N) : Color :=
  if v = root hn then 0 else fun a => u (t,.inl (parentEdge v),a)

def constant (u : Data N T) (t : Fin T) : Color :=
  fun a => u (t,.inr (root hn),a)

def pure (u : Data N T) (s : Slot N T) := if reserved hn s then 0 else u s

def translate (σ : Fin T → Fin T) (O : Twist T) (u : Data N T) (s : Slot N T) :=
  let p := based hn u
  let t := s.1
  let i := s.2.2
  match s.2.1 with
  | .inl e => p t (target hn e) i - p t e.1 i
  | .inr v => O t (p (σ t) v) i - p t v i + constant hn u t i

variable (σ : Fin T → Fin T) (O : Twist T)

theorem based_add (u v : Data N T) (t : Fin T) (x : Sites N) :
    based hn (u+v) t x = based hn u t x + based hn v t x := by
  unfold based
  split
  · simp
  rfl

theorem based_smul (r : ℝ) (u : Data N T) (t : Fin T) (x : Sites N) :
    based hn (r • u) t x = r • based hn u t x := by
  unfold based
  split
  · simp
  rfl

def chart : Data N T →ₗ[ℝ] Data N T where
  toFun u := pure hn u + translate hn σ O u
  map_add' u v := by
    funext s
    simp only [Pi.add_apply,pure,translate,based_add,constant,map_add]
    split <;> split <;> ring
  map_smul' r u := by
    funext s
    simp only [Pi.add_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      pure,translate,based_smul,constant,map_smul]
    split <;> split <;> ring

end Circle
end KSVacuum.QuotientVolume
