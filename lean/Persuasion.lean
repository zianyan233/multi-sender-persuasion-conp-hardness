module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert
import Lean.Elab.Tactic.Omega

/-!
Two-sender persuasion. A reduction from positive one-in-three satisfiability.
All probability variables range over the reals. We measure expected utilities in
units of one unnormalized reference cell. Zero-mass cells allow every action.
-/

@[expose] public section
noncomputable section
open Finset
namespace Persuasion

structure Formula (V C : Type) where
  i : C → V
  j : C → V
  k : C → V

variable {V C : Type}

def bit (b : Bool) : ℕ := if b then 1 else 0

def Sat (F : Formula V C) : Prop :=
  ∃ b : V → Bool, ∀ c, bit (b (F.i c)) + bit (b (F.j c)) + bit (b (F.k c)) = 1

inductive Action where
  | low | mid | high
  deriving DecidableEq

open Action

def reward (a : Action) : ℕ := if a = mid then 1 else 0

def utility (r x : ℝ) : Action → ℝ
  | low => 19*r - 20*x
  | mid => 0
  | high => 20*x - 21*r

def Best (r x : ℝ) (a : Action) : Prop := ∀ d, utility r x d ≤ utility r x a

theorem best_exists (r x : ℝ) (hr : 0 ≤ r) : ∃ a, Best r x a := by
  by_cases h : 20*x < 19*r
  · exact ⟨low, by intro d; cases d <;> simp only [utility] <;> linarith⟩
  by_cases g : 21*r < 20*x
  · exact ⟨high, by intro d; cases d <;> simp only [utility] <;> linarith⟩
  exact ⟨mid, by intro d; cases d <;> simp only [utility] <;> linarith⟩

def Band (r x : ℝ) := 19*r ≤ 20*x ∧ 20*x ≤ 21*r

theorem band {r x : ℝ} {a : Action} (h : Best r x a) (hm : reward a = 1) :
    Band r x := by
  have ha : a = mid := by simpa [reward] using hm
  subst a
  have l := h low
  have u := h high
  simp only [utility] at l u
  constructor <;> linarith

theorem center {a : Action} (h : Best 1 1 a) : a = mid := by
  have p := h mid
  cases a <;> norm_num [utility] at *

theorem below {x : ℝ} {a : Action} (h : Best 1 x a) (hx : x ≤ 1/2) : a = low := by
  have p := h low
  cases a <;> simp only [utility] at * <;> first | rfl | exfalso; linarith

theorem above {a : Action} (h : Best 1 2 a) : a = high := by
  have p := h high
  cases a <;> norm_num [utility] at *

abbrev Signal (V C : Type) := Option (C ⊕ (V ⊕ V))
abbrev bonus : Signal V C := none
abbrev clause (c : C) : Signal V C := some (.inl c)
abbrev small (v : V) : Signal V C := some (.inr (.inl v))
abbrev large (v : V) : Signal V C := some (.inr (.inr v))

def load (F : Formula V C) (s : ℝ) (x : V → ℝ) : Signal V C → ℝ
  | none => 2*s
  | some (.inl c) => (x (F.i c) + x (F.j c) + x (F.k c) + s) / 3
  | some (.inr (.inl v)) => 2*x v
  | some (.inr (.inr v)) => x v

/-- A numerical gap rules out both zero and multiple selected positions.
The hypotheses are closed on both sides to cover all receiver ties. -/
theorem decode_triple {r s x y z : ℝ} (hr : 0 < r)
    (hs : Band r (2*s)) (hc : Band r ((x+y+z+s)/3))
    (a b d : Bool)
    (hx : if a then Band r (2*x) else Band r x)
    (hy : if b then Band r (2*y) else Band r y)
    (hz : if d then Band r (2*z) else Band r z) :
    bit a + bit b + bit d = 1 := by
  cases a <;> cases b <;> cases d <;>
    norm_num [bit, Band] at * <;> linarith

theorem pair_bound {r x : ℝ} (hr : 0 < r) {a b : Action}
    (ha : Best r (2*x) a) (hb : Best r x b) :
    reward a + reward b ≤ 1 := by
  by_cases h : a = mid ∧ b = mid
  · have h1 := band ha (by simp [reward, h.1])
    have h2 := band hb (by simp [reward, h.2])
    unfold Band at *
    linarith
  cases a <;> cases b <;> simp_all [reward]

variable [Fintype V] [Fintype C]

def target (V C : Type) [Fintype V] [Fintype C] : ℕ := Fintype.card V + Fintype.card C

def points (a : Signal V C → Action) := ∑ t, reward (a t)

theorem points_split (a : Signal V C → Action) :
    points a = reward (a bonus) + ((∑ c, reward (a (clause c))) +
      ∑ v, (reward (a (small v)) + reward (a (large v)))) := by
  simp only [points, Fintype.sum_option, Fintype.sum_sum_type, sum_add_distrib,
    bonus, clause, small, large]

private theorem collect {I : Type} [Fintype I] (f : I → ℕ) (hf : ∀ i, f i ≤ 1) :
    (∑ i, f i) ≤ Fintype.card I ∧
    ((∑ i, f i) = Fintype.card I → ∀ i, f i = 1) := by
  have one : ∑ _ : I, (1 : ℕ) = Fintype.card I := by simp
  constructor
  · exact (sum_le_sum (s := univ) (fun i _ => hf i)).trans_eq one
  intro h i
  by_contra hn
  have lt := sum_lt_sum (s := univ) (g := fun _ => 1) (f := f) (fun j _ => hf j)
    ⟨i, mem_univ i, lt_of_le_of_ne (hf i) hn⟩
  omega

theorem column_bound {F : Formula V C} {s r : ℝ} {x : V → ℝ}
    {a : Signal V C → Action} (hr : 0 < r) (h : ∀ t, Best r (load F s x t) (a t)) :
    points a ≤ target V C + 1 ∧ (target V C < points a → Sat F) := by
  have f := collect (fun v => reward (a (small v)) + reward (a (large v)))
    (fun v => pair_bound (x := x v) hr (h (small v)) (h (large v)))
  have g := collect (fun c => reward (a (clause c))) (by intro c; unfold reward; split <;> omega)
  have w : reward (a bonus) ≤ 1 := by unfold reward; split <;> omega
  rw [points_split]
  unfold target
  refine ⟨by omega, fun hp => ?_⟩
  have fv := f.2 (by omega)
  have gc := g.2 (by omega)
  have hs : Band r (2*s) := band (h bonus) (by omega)
  let b := fun v => decide (a (small v) = mid)
  have vb (v : V) : if b v then Band r (2*x v) else Band r (x v) := by
    split
    next hv => exact band (h (small v)) (by simpa [b, reward] using hv)
    next hv =>
      have hne : a (small v) ≠ mid := by simpa only [b, decide_eq_true_eq] using hv
      have he : reward (a (small v)) = 0 := by simp [reward, hne]
      exact band (h (large v)) (by have := fv v; omega)
  exact ⟨b, fun c => decode_triple hr hs (band (h (clause c)) (gc c))
    _ _ _ (vb (F.i c)) (vb (F.j c)) (vb (F.k c))⟩

/-- Nonreference states consist of the switch and one copy of each variable. -/
abbrev Other (V : Type) := Option V
abbrev State (V : Type) := Option (Other V)

variable [DecidableEq V]

def atom (w v : V) : ℝ := if v = w then 1 else 0

def table (F : Formula V C) : State V → Signal V C → ℝ
  | none, _ => 1
  | some none, t => load F 1 (fun _ => 0) t
  | some (some w), t => load F 0 (atom w) t

omit [Fintype V] [Fintype C] in
theorem table_nn (F : Formula V C) (w : State V) (t : Signal V C) :
    0 ≤ table F w t := by
  have hn (u v : V) : 0 ≤ atom u v := by unfold atom; split <;> norm_num
  rcases w with _ | (_ | w)
  · simp [table]
  · rcases t with _ | (c | (v | v)) <;> norm_num [table, load]
  rcases t with _ | (c | (v | v)) <;> simp only [table, load]
  · norm_num
  · linarith [hn w (F.i c), hn w (F.j c), hn w (F.k c)]
  · linarith [hn w v]
  exact hn w v

def weight (F : Formula V C) (w : State V) : ℝ := ∑ t, table F w t

theorem weight_pos (F : Formula V C) (w : State V) : 0 < weight F w := by
  apply sum_pos' (fun i _ => table_nn F w i)
  rcases w with _ | (_ | v)
  · exact ⟨bonus, mem_univ _, by simp [table]⟩
  · exact ⟨bonus, mem_univ _, by norm_num [bonus, table, load]⟩
  · exact ⟨large v, mem_univ _, by norm_num [large, table, load, atom]⟩

def total (F : Formula V C) : ℝ := ∑ w, weight F w

theorem total_pos (F : Formula V C) : 0 < total F :=
  sum_pos (fun i _ => weight_pos F i) univ_nonempty

theorem divide_sum {I : Type} [Fintype I] (f : I → ℝ) (x : ℝ) :
    (∑ i, f i / x) = (∑ i, f i) / x := by
  simp only [div_eq_mul_inv, sum_mul]

theorem prior_sum (F : Formula V C) : ∑ w, weight F w / total F = 1 := by
  rw [divide_sum]
  exact div_self (total_pos F).ne'

structure Policy (V C : Type) [Fintype C] [Fintype V] where
  p : State V → Signal V C → ℝ
  nn : ∀ w z, 0 ≤ p w z
  row : ∀ w, ∑ z, p w z = 1

def tester (F : Formula V C) : Policy V C where
  p w t := table F w t / weight F w
  nn w t := div_nonneg (table_nn F w t) (weight_pos F w).le
  row w := by rw [divide_sum]; exact div_self (weight_pos F w).ne'

/-- Unnormalized joint mass under independent conditional signals. -/
def mass (F : Formula V C) (p q : Policy V C) (z t : Signal V C) (w : State V) : ℝ :=
  weight F w * p.p w z * q.p w t

theorem mass_nn (F : Formula V C) (p q : Policy V C) (z t : Signal V C) (w : State V) :
    0 ≤ mass F p q z t w :=
  mul_nonneg (mul_nonneg (weight_pos F w).le (p.nn w z)) (q.nn w t)

def rest (F : Formula V C) (p q : Policy V C) (z t : Signal V C) : ℝ :=
  ∑ w : Other V, mass F p q z t (some w)

theorem test_mass (F : Formula V C) (p : Policy V C) (z t : Signal V C) (w : State V) :
    mass F p (tester F) z t w = p.p w z * table F w t := by
  have ne := (weight_pos F w).ne'
  simp only [mass, tester]
  field_simp

theorem test_rest (F : Formula V C) (p : Policy V C) (z t : Signal V C) :
    rest F p (tester F) z t =
    load F (p.p (some none) z) (fun v => p.p (some (some v)) z) t := by
  unfold rest
  rw [Fintype.sum_option]
  rcases t with _ | (c | (v | v)) <;>
    simp [test_mass, table, load, atom, mul_add, mul_div_assoc', mul_ite, sum_add_distrib,
      divide_sum] <;> ring

/-- The receiver can use a different optimal tie choice at every history. -/
structure Receiver (F : Formula V C) where
  act : Policy V C → Policy V C → Signal V C → Signal V C → Action
  opt : ∀ p q z t, Best (mass F p q z t none) (rest F p q z t) (act p q z t)

variable {F : Formula V C}

theorem receiver_exists (F : Formula V C) : Nonempty (Receiver F) := by
  have h (p q : Policy V C) (z t : Signal V C) :=
    best_exists _ (rest F p q z t) (mass_nn F p q z t none)
  exact ⟨⟨fun p q z t => (h p q z t).choose, fun p q z t => (h p q z t).choose_spec⟩⟩

theorem test_best (A : Receiver F) (p : Policy V C) (z t : Signal V C) :
    Best (p.p none z)
      (load F (p.p (some none) z) (fun v => p.p (some (some v)) z) t)
      (A.act p (tester F) z t) := by
  simpa only [test_mass, test_rest, table, mul_one] using A.opt p (tester F) z t

def first (A : Receiver F) (p q : Policy V C) : ℝ :=
  ∑ z, ∑ t, mass F p q z t none * reward (A.act p q z t)

def second (A : Receiver F) (p q : Policy V C) : ℝ :=
  ∑ z, ∑ t, if A.act p q z t = low then 0 else rest F p q z t

def Nash (A : Receiver F) (p q : Policy V C) : Prop :=
  (∀ p', first A p' q ≤ first A p q) ∧ (∀ q', second A p q' ≤ second A p q)

theorem first_eq (A : Receiver F) (p : Policy V C) :
    first A p (tester F) =
      ∑ z, p.p none z * (points (A.act p (tester F) z) : ℝ) := by
  simp only [first, points, test_mass, table, mul_one, Nat.cast_sum, mul_sum]

theorem first_bound (A : Receiver F) (p : Policy V C) (n : ℕ)
    (h : ∀ z, 0 < p.p none z → points (A.act p (tester F) z) ≤ n) :
    first A p (tester F) ≤ n := by
  rw [first_eq]
  calc
    _ ≤ ∑ z, p.p none z * (n : ℝ) := by
      apply sum_le_sum
      intro z _
      rcases (p.nn none z).eq_or_lt with hz | hz
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h z hz)) hz.le
    _ = n := by rw [← sum_mul, p.row, one_mul]

theorem optimum_cap (A : Receiver F) (p : Policy V C) :
    first A p (tester F) ≤ ((target V C + 1 : ℕ) : ℝ) :=
  first_bound A p _ fun z hz => (column_bound hz (test_best A p z)).1

theorem unsat_cap (A : Receiver F) (h : ¬ Sat F) (p : Policy V C) :
    first A p (tester F) ≤ (target V C : ℝ) :=
  first_bound A p _ fun z hz =>
    le_of_not_gt (fun gt => h ((column_bound hz (test_best A p z)).2 gt))

variable [DecidableEq C]

/-- A two-message split. The active message is named by the bonus label.
The tester and the splitter use the same alphabet independently. -/
def mix (v₀ : V) (y : State V → ℝ) (hy : ∀ w, 0 ≤ y w ∧ y w ≤ 1) :
    Policy V C where
  p w z := (if z = bonus then y w else 0) + (if z = large v₀ then 1 - y w else 0)
  nn w z := by
    have := hy w
    split_ifs <;> linarith
  row w := by simp [sum_add_distrib]

theorem mix_active (v₀ : V) (y : State V → ℝ) (hy : ∀ w, 0 ≤ y w ∧ y w ≤ 1)
    (w : State V) : (mix (C := C) v₀ y hy).p w bonus = y w := by
  simp [mix, bonus, large]

theorem mix_val (A : Receiver F) (v₀ : V) (y : State V → ℝ)
    (hy : ∀ w, 0 ≤ y w ∧ y w ≤ 1) (hr : y none = 1) :
    first A (mix v₀ y hy) (tester F) =
      (points (A.act (mix v₀ y hy) (tester F) bonus) : ℝ) := by
  rw [first_eq]
  simp only [mix, hr, sub_self, ite_self, add_zero, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true]

def base : State V → ℝ
  | none => 1
  | some none => 0
  | some (some _) => 1

omit [Fintype V] [DecidableEq V] in
theorem base_valid (w : State V) : 0 ≤ base w ∧ base w ≤ 1 := by
  rcases w with _ | (_ | v) <;> norm_num [base]

def candidate (v₀ : V) : Policy V C := mix v₀ base base_valid

theorem base_best (A : Receiver F) (v₀ : V) (t : Signal V C) :
    Best 1 (load F 0 (fun _ => 1) t) (A.act (candidate v₀) (tester F) bonus t) := by
  simpa only [candidate, mix_active, base] using test_best A (candidate v₀) bonus t

theorem base_points (A : Receiver F) (v₀ : V) :
    points (A.act (candidate v₀) (tester F) bonus) = target V C := by
  let a := A.act (candidate v₀) (tester F) bonus
  have hb : a bonus = low := below (base_best A v₀ bonus) (by norm_num [bonus, load])
  have hs (v : V) : a (small v) = high := by
    apply above
    simpa [small, load] using base_best A v₀ (small v)
  have hl (v : V) : a (large v) = mid := center (base_best A v₀ (large v))
  have hc (c : C) : a (clause c) = mid := by
    apply center
    convert base_best A v₀ (clause c) using 1
    norm_num [clause, load]
  change points a = _
  rw [points_split]
  simp [hb, hs, hl, hc, reward, target, add_comm]

theorem base_first (A : Receiver F) (v₀ : V) :
    first A (candidate v₀) (tester F) = (target V C : ℝ) := by
  exact (mix_val A v₀ base base_valid rfl).trans (congrArg Nat.cast (base_points A v₀))

omit [DecidableEq C] in
theorem rest_total (F : Formula V C) (p q : Policy V C) :
    (∑ z, ∑ t, rest F p q z t) = ∑ w : Other V, weight F (some w) := by
  unfold rest
  simp_rw [show ∀ z, (∑ t, ∑ w : Other V, mass F p q z t (some w)) =
      ∑ w : Other V, ∑ t, mass F p q z t (some w) from fun z => sum_comm]
  rw [sum_comm]
  simp only [mass, ← mul_sum, q.row, mul_one, p.row]

omit [DecidableEq C] in
theorem second_cap (A : Receiver F) (p q : Policy V C) :
    second A p q ≤ ∑ w : Other V, weight F (some w) := by
  rw [← rest_total F p q]
  unfold second
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro t _
  split
  · exact sum_nonneg (fun _ _ => mass_nn _ _ _ _ _ _)
  exact le_rfl

theorem base_second (A : Receiver F) (v₀ : V) :
    second A (candidate v₀) (tester F) = ∑ w : Other V, weight F (some w) := by
  rw [← rest_total F (candidate v₀) (tester F)]
  unfold second
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro t _
  split
  next he =>
    have h := (A.opt (candidate v₀) (tester F) z t) mid
    rw [he, utility, utility, test_mass, table, mul_one] at h
    have nn : 0 ≤ rest F (candidate v₀) (tester F) z t :=
      sum_nonneg (fun _ _ => mass_nn _ _ _ _ _ _)
    by_cases hz : z = bonus
    · subst z
      rw [test_rest, candidate] at h ⊢
      simp only [mix_active, base] at h ⊢
      rcases t with _ | (c | (v | v)) <;> simp only [load] at h ⊢ <;> linarith
    · have heq : (candidate v₀ : Policy V C).p none z = 0 := by
        simp [candidate, mix, base, hz]
      rw [heq] at h
      linarith
  rfl

def value (b : Bool) : ℝ := if b then 1/2 else 1

def witness (b : V → Bool) : State V → ℝ
  | none => 1
  | some none => 1/2
  | some (some v) => value (b v)

omit [Fintype V] [DecidableEq V] in
theorem witness_valid (b : V → Bool) (w : State V) :
    0 ≤ witness b w ∧ witness b w ≤ 1 := by
  rcases w with _ | (_ | v)
  · norm_num [witness]
  · norm_num [witness]
  · cases h : b v <;> norm_num [witness, h, value]

theorem clause_exact (a b d : Bool) (h : bit a + bit b + bit d = 1) :
    (value a + value b + value d + 1/2)/3 = 1 := by
  cases a <;> cases b <;> cases d <;> norm_num [bit, value] at *

theorem pair_exact (d : Bool) {a b : Action}
    (ha : Best 1 (2*value d) a) (hb : Best 1 (value d) b) :
    reward a + reward b = 1 := by
  cases d
  · have h : a = high := above (by simpa [value] using ha)
    have g : b = mid := center hb
    simp [reward, h, g]
  · have h : a = mid := center (by convert ha using 1; norm_num [value])
    have g : b = low := below hb (by norm_num [value])
    simp [reward, h, g]

theorem sat_exact (A : Receiver F) (v₀ : V) (h : Sat F) :
    ∃ p, first A p (tester F) = ((target V C + 1 : ℕ) : ℝ) := by
  obtain ⟨b, hb⟩ := h
  let p : Policy V C := mix v₀ (witness b) (witness_valid b)
  refine ⟨p, ?_⟩
  let a := A.act p (tester F) bonus
  have hopt (t : Signal V C) :
      Best 1 (load F (1/2) (fun v => value (b v)) t) (a t) := by
    simpa only [a, p, mix_active, witness] using test_best A p bonus t
  have hw : a bonus = mid := by
    apply center
    convert hopt bonus using 1
    norm_num [load, bonus]
  have hc (c : C) : a (clause c) = mid := by
    apply center
    simpa only [clause, load, clause_exact _ _ _ (hb c)] using hopt (clause c)
  have hv (v : V) : reward (a (small v)) + reward (a (large v)) = 1 :=
    pair_exact (b v) (hopt (small v)) (hopt (large v))
  have hp : points a = target V C + 1 := by
    rw [points_split, hw]
    simp_rw [hc, hv]
    simp [reward, target, add_comm, add_assoc]
  exact (mix_val A v₀ (witness b) (witness_valid b) rfl).trans (congrArg Nat.cast hp)

/-- Every receiver selector gives the same answer, even if its tie choices
depend on both policies and both signals. -/
theorem equilibrium_iff (A : Receiver F) (v₀ : V) :
    Nash A (candidate v₀) (tester F) ↔ ¬ Sat F := by
  constructor
  · intro h g
    obtain ⟨p, hp⟩ := sat_exact A v₀ g
    have ht := h.1 p
    rw [hp, base_first, Nat.cast_add, Nat.cast_one] at ht
    linarith
  intro h
  constructor
  · intro p
    rw [base_first]
    exact unsat_cap A h p
  · intro q
    rw [base_second]
    exact second_cap A _ q

end Persuasion
