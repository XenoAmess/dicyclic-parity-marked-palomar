module

public import Foundations

@[expose] public section
section -- PSOS

/-!
Arithmetic of the PSOS test, taking the group-theoretic counts as inputs.
In the even case one order already witnesses the obstruction. In the odd
case the three rows of counts are indexed by divisors d of n. Primality
is unnecessary in the arithmetic step for the number of lines.
-/

namespace Dicyclic.PSOS

/-- Cancel 2 from a multiple of an odd number without factoring it. -/
theorem cancel_two {a b : Nat} (h : 1 + 2*a ∣ 2*b) : 1 + 2*a ∣ b := by
  have hd := Nat.dvd_mul_right_of_dvd h a
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [show b + 2*b*a = (1 + 2*a)*b by grind]
  exact Nat.dvd_mul_right _ _

theorem cancel_twos (t : Nat) {a b : Nat} (h : 1 + 2*a ∣ 2^t*b) : 1 + 2*a ∣ b := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    apply ih
    apply cancel_two
    rw [Nat.pow_succ, Nat.mul_comm (2^t), Nat.mul_assoc] at h
    exact h

/-- With n = 2^m l, the proposed count for order 2^(m+1) cannot divide
the group order. The argument works even without assuming l is odd. -/
theorem even_obstruction (m l k : Nat) (hl : 0 < l) (hk : 0 < k) :
    ¬ (1 + 2*l*k ∣ 2^(m+2)*l) := by
  rw [Nat.mul_assoc 2 l k]
  intro h
  have hle := Nat.le_of_dvd hl (cancel_twos (m+2) h)
  have := Nat.le_mul_of_pos_right l hk
  omega

/-- All three divisibility conditions for a given d. -/
def rows (n d a : Nat) : Prop :=
  a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n

theorem rows_iff {n d : Nat} (hn : 0 < n) (hd : d ∣ n) (a : Nat) :
    rows n d a ↔ a ∣ 4*d := by
  have hq : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hprod : n/d * (4*d) = 4*n := by
    rw [Nat.mul_left_comm, Nat.div_mul_cancel hd]
  constructor
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left hq
    rw [hprod]
    exact h.2.2
  · intro h
    have h1 : a ∣ 4*n := Nat.dvd_trans h (Nat.mul_dvd_mul_left _ hd)
    refine ⟨h1, h1, ?_⟩
    exact hprod ▸ Nat.mul_dvd_mul_left (n/d) h

def allRows (n : Nat) (a : Nat → Nat) : Prop :=
  ∀ d, d ∣ n → rows n d (a d)

theorem odd_reduction {n : Nat} (hn : 0 < n) (a : Nat → Nat) :
    allRows n a ↔ ∀ d, d ∣ n → a d ∣ 4*d :=
  ⟨fun h d hd => (rows_iff hn hd _).mp (h d hd),
   fun h d hd => (rows_iff hn hd _).mpr (h d hd)⟩

theorem one_or_four {n : Nat} (hn : 0 < n) (a : Nat → Nat)
    (h : ∀ d, d ∣ n → a d = 1 ∨ a d = 4) : allRows n a := by
  apply (odd_reduction hn a).mpr
  intro d hd
  rcases h d hd with e | e
  · rw [e]
    exact Nat.one_dvd _
  · rw [e]
    exact Nat.dvd_mul_right _ _

/-- Geometric sum 1 + p + ... + p^(r−1), with the empty sum at rank zero. -/
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r

theorem geometric (p r : Nat) (hp : 1 ≤ p) :
    p^r = 1 + (p-1) * lines p r := by
  induction r with
  | zero => simp [lines]
  | succ r ih =>
    rw [Nat.pow_succ, ih, lines, Nat.mul_add, Nat.mul_one,
      ← Nat.add_assoc, Nat.add_sub_of_le hp]
    grind

theorem lines_mono (p i j : Nat) (h : i ≤ j) : lines p i ≤ lines p j := by
  induction j generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      rw [lines, lines]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih i (by omega))) _

/-- Complete arithmetic test for the line count. -/
theorem rank_test {p r : Nat} (hp : 3 ≤ p) (hr : 1 ≤ r) :
    lines p r ∣ 4*p ↔ r = 1 ∨ p = 3 ∧ r = 2 := by
  constructor
  · intro hd
    by_cases h1 : r = 1
    · exact Or.inl h1
    by_cases h2 : r = 2
    · subst r
      simp [lines] at hd
      have h4 : 1 + p ∣ 4 := by
        apply (Nat.dvd_add_iff_left hd).mpr
        rw [show 4 + 4*p = (1+p)*4 by grind]
        exact Nat.dvd_mul_right _ _
      have hle := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    have hle := Nat.le_of_dvd (by omega : 0 < 4*p) hd
    have h3 := lines_mono p 3 r (by omega)
    have hp2 := Nat.mul_le_mul_left p hp
    simp [lines, Nat.mul_add] at h3
    omega
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp [lines]
    · decide

theorem rank_necessary {n p r : Nat} {a : Nat → Nat} (hn : 0 < n)
    (h : allRows n a) (hd : p ∣ n) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (count : a p = lines p r) : r = 1 ∨ p = 3 ∧ r = 2 := by
  apply (rank_test hp hr).mp
  rw [← count]
  exact (odd_reduction hn a).mp h p hd

theorem obstruction_36 : ¬ 13 ∣ 36 := by decide

theorem obstruction_100 : ¬ 6 ∣ 100 := by decide

/-- A histogram passes when every positive entry divides the group order. -/
def passes (order : Nat) (count : Nat → Nat) :=
  ∀ q, 0 < count q → count q ∣ order

theorem even_fails {m l k : Nat} {count : Nat → Nat} (hl : 0 < l) (hk : 0 < k)
    (at_sylow : count (2^(m+1)) = 1 + 2*l*k) :
    ¬ passes (4*(2^m*l)) count := by
  intro h
  have hd := h _ (at_sylow.symm ▸ (by omega : 0 < 1 + 2*l*k))
  rw [at_sylow] at hd
  apply even_obstruction m l k hl hk
  rw [Nat.pow_add]
  rw [show 2^m * 2^2 * l = 4*(2^m*l) by grind]
  exact hd

/-- Identification of the histogram by its three rows, supplied by the
subgroup parametrization when n is odd. -/
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)

variable {n : Nat} {a count : Nat → Nat}

theorem Histogram.criterion (tab : Histogram n a count) (hn : 0 < n) :
    passes (4*n) count ↔ allRows n a := by
  constructor
  · intro h d hd
    have hq : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    unfold rows
    rw [← tab.row₄ d hd, ← tab.row₁ d hd]
    have h1 := h d (by rw [tab.row₁ d hd]; exact tab.positive d hd)
    exact ⟨h1, h1, h _ (by rw [tab.row₄ d hd]; exact Nat.mul_pos hq (tab.positive d hd))⟩
  · intro h q hq
    obtain ⟨d, hd, rfl | rfl | rfl⟩ := tab.support q hq
    · rw [tab.row₁ q hd]
      exact (h q hd).1
    · rw [tab.row₂ d hd]
      exact (h d hd).2.1
    · rw [tab.row₄ d hd]
      exact (h d hd).2.2

theorem Histogram.reduction (tab : Histogram n a count) (hn : 0 < n) :
    passes (4*n) count ↔ ∀ d, d ∣ n → a d ∣ 4*d :=
  (tab.criterion hn).trans (odd_reduction hn a)

theorem Histogram.sufficient (tab : Histogram n a count) (hn : 0 < n)
    (h : ∀ d, d ∣ n → a d = 1 ∨ a d = 4) : passes (4*n) count :=
  (tab.criterion hn).mpr (one_or_four hn a h)

theorem Histogram.rank (tab : Histogram n a count) (hn : 0 < n)
    (h : passes (4*n) count) {p r : Nat} (hd : p ∣ n) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (lines_count : a p = lines p r) : r = 1 ∨ p = 3 ∧ r = 2 :=
  rank_necessary hn ((tab.criterion hn).mp h) hd hp hr lines_count

theorem Histogram.thirteen (tab : Histogram n a count) (hn : 0 < n)
    (hd : 9 ∣ n) (h9 : a 9 = 13) : ¬ passes (4*n) count := by
  intro h
  have hdvd := (tab.reduction hn).mp h 9 hd
  rw [h9] at hdvd
  exact obstruction_36 hdvd

theorem counterexample {f : Nat → Nat} (h5 : f 5 = 6) : ¬ passes 100 f := by
  intro h
  have hd := h 5 (by rw [h5]; decide)
  rw [h5] at hd
  exact obstruction_100 hd

end Dicyclic.PSOS

end
section -- OrderTypes

/-!
Subgroup orders for the inversion extension. We use only the ambient
element enumerations. In particular the subgroup families, cosets and
the order histogram are constructed from their defining predicates.
-/
namespace Dicyclic.OrderTypes

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section

variable {X Y : Type}

def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)

theorem sz_pos {d : Domain X} {p : X → Prop} (x : X) (h : p x) : 0 < sz d p := by
  have hh : ∀ y, (if x = y then 1 else 0) ≤ ind p y := by
    intro y
    by_cases he : x = y
    · subst y
      simp [ind, h]
    · simp [he]
  have hs := mono d hh
  rw [d.single x (fun _ => 1)] at hs
  exact hs

theorem sz_full (d : Domain X) : sz d (fun _ => True) = d.card := by
  apply d.congr
  intro x
  simp [ind]

theorem sz_one (d : Domain X) (x : X) : sz d (fun y => y = x) = 1 := by
  refine Eq.trans ?_ (d.single x (fun _ => 1))
  apply d.congr
  intro y
  by_cases h : x = y
  · subst y
    simp [ind]
  · simp [ind, h, Ne.symm h]

theorem sz_mono {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x) :
    sz d p ≤ sz d q := by
  apply mono
  intro x
  by_cases hp : p x
  · simp [ind, hp, h _ hp]
  · simp [ind, hp]

theorem eq_of_incl {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x)
    (e : sz d p = sz d q) : p = q := by
  have le : ∀ x, ind p x ≤ ind q x := by
    intro x
    by_cases hp : p x
    · simp [ind, hp, h _ hp]
    · simp [ind, hp]
  funext x
  have hh := eq_of_sum d le e x
  by_cases hp : p x <;> by_cases hq : q x <;> simp [ind, hp, hq] at hh ⊢

theorem sz_iff {d : Domain X} {p : X → Prop} : 0 < sz d p ↔ ∃ x, p x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have e : ind p = fun _ => 0 := by
      funext x
      exact ite_eq_right (fun hx => hn ⟨x, hx⟩)
    unfold sz at h
    rw [e, d.const, Nat.mul_zero] at h
    omega
  · rintro ⟨x, hx⟩
    exact sz_pos x hx

theorem sz_union {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → ¬ q x) :
    sz d (fun x => p x ∨ q x) = sz d p + sz d q := by
  unfold sz
  rw [← d.add]
  apply d.congr
  intro x
  by_cases hp : p x
  · simp [ind, hp, h x hp]
  · simp [ind, hp]

theorem sz_unique {d : Domain X} {p : X → Prop} (x : X) (hx : p x)
    (hu : ∀ y, p y → y = x) : sz d p = 1 := by
  rw [show p = (fun y => y = x) from funext fun y =>
    propext ⟨hu y, fun h => h.symm ▸ hx⟩]
  exact sz_one _ _

/-- Count a selected source by the exact size of its fibers. -/
theorem sum_fibers (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop)
    (w : Y → Nat) (hw : ∀ y, sz d (fun x => p x ∧ f x = y) = w y) :
    sz d p = e.sum w := by
  unfold sz
  rw [d.split e f]
  apply e.congr
  intro y
  rw [← hw y]
  apply d.congr
  intro x
  by_cases h : f x = y <;> simp [h, ind]

theorem uniform_fibers (d : Domain X) (e : Domain Y) (f : X → Y)
    (p : X → Prop) (q : Y → Prop) (k : Nat)
    (image : ∀ x, p x → q (f x))
    (hw : ∀ y, q y → sz d (fun x => p x ∧ f x = y) = k) :
    sz d p = k * sz e q := by
  unfold sz
  rw [← e.mulLeft]
  apply sum_fibers d e f p
  intro y
  by_cases hy : q y
  · simp [ind, hy, hw y hy]
  · have hh : ind (fun x => p x ∧ f x = y) = fun _ => 0 := by
      funext x
      apply ite_eq_right
      rintro ⟨hx, rfl⟩
      exact hy (image _ hx)
    simp only [sz, hh, d.const, Nat.mul_zero, ind, hy, ite_false]

theorem match_sel (d : Domain X) (e : Domain Y) {p : X → Prop} {q : Y → Prop}
    (rel : X → Y → Prop)
    (hs : ∀ x y, rel x y → p x ∧ q y)
    (hl : ∀ x, p x → ∃ y, ∀ z, rel x z ↔ y = z)
    (hr : ∀ y, q y → ∃ x, ∀ z, rel z y ↔ x = z) : sz d p = sz e q :=
  matching d e p q rel hs hl hr

variable {A B : Type} [IntModule A] [IntModule B] {z : A}

def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)

theorem size_pos (D : Domain A) (s : Point A) : 0 < size D s :=
  sz_pos _ s.property.zero

theorem size_dvd (D : Domain A) (s : Point A) : size D s ∣ D.card :=
  ⟨_, lagrange D s (spaces D s)⟩

theorem space_size (D : Domain A) (s : Point A) : (spaces D s).card = D.card / size D s := by
  rw [lagrange D s (spaces D s)]
  exact (Nat.mul_div_cancel_left _ (size_pos D s)).symm

theorem k_dvd {D : Domain A} {q : Nat} (h : 0 < k D q) : q ∣ D.card := by
  obtain ⟨s, rfl⟩ := sz_iff.mp h
  exact size_dvd _ _

def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])

def groups (D : Domain A) (z : A) :=
  restrict (predicates (doubleDom D)) (Sub z)

def order (D : Domain A) (H : A × Bool → Prop) :=
  sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))

def counts (D : Domain A) (z : A) (q : Nat) :=
  sz (groups D z) (fun H => order D H.val = q)

omit [IntModule A] in
theorem order_card (D : Domain A) (H : A × Bool → Prop) :
    order D H = sz (doubleDom D) H := by
  let d := doubleDom D
  have side (b : Bool) : sz D (fun x => H (x,b)) = sz d (fun g => H g ∧ g.2 = b) := by
    refine match_sel D d (fun x g => H (x,b) ∧ (x,b) = g) ?_ ?_ ?_
    · rintro x _ ⟨h, rfl⟩
      exact ⟨h, h, rfl⟩
    · intro x h
      exact ⟨(x,b), fun g => and_iff_right h⟩
    · rintro ⟨x,c⟩ ⟨h, rfl⟩
      exact ⟨x, fun y => by simp; grind -abstractProof⟩
  rw [order, side, side, ← sz_union (fun g h k => by simp [h.2] at k)]
  apply congrArg (sz d)
  funext g
  cases h : g.2 <;> simp

omit [IntModule A] in
theorem group_order (D : Domain A) : (doubleDom D).card = 2 * D.card := by
  simpa only [order, sz_full, Nat.two_mul] using
    (order_card D (fun _ => True)).symm

theorem inner_order (D : Domain A) (s : Point A) : order D (inner s.val) = size D s := by
  unfold order
  have h : ind (fun x => inner s.val (x,true)) = (fun _ => 0) := by
    funext x
    simp [inner, ind]
  unfold sz
  rw [h, D.const, Nat.mul_zero, Nat.add_zero]
  rfl

theorem outer_order (D : Domain A) (s : Point A) (a : A) :
    order D (outer s.val a) = 2 * size D s := by
  rw [order, Nat.two_mul]
  apply congrArg (_ + ·)
  refine Eq.trans ?_ (D.translate (ind s.val) (-a))
  apply D.congr
  intro x
  simp [ind, outer, AddCommGroup.sub_eq_add_neg]

theorem proj_fiber (D : Domain A) (p : Projection z B) (hz : z ≠ 0) (b : B) :
    sz D (fun x => p.map x = b) = 2 := by
  obtain ⟨a, rfl⟩ := p.surj b
  have e : (fun x => p.map x = p.map a) = fun x => x = a ∨ x = a+z := by
    funext x
    have h := (p.kernel (x-a))
    rw [p.map_minus] at h
    simp only [squareSpan] at h
    grind -abstractProof
  rw [e, sz_union (by intro x h; subst x; grind -abstractProof), sz_one, sz_one]

theorem pre_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : B → Prop) : sz D (p.pre s) = 2 * sz E s := by
  apply uniform_fibers D E p.map _ _ _ (fun _ h => h)
  intro b hb
  have e : (fun x => s (p.map x) ∧ p.map x = b) = fun x => p.map x = b := by
    funext x
    exact propext ⟨And.right, fun h => ⟨by rwa [h], h⟩⟩
  rw [e, proj_fiber D p hz]

theorem quotient_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) :
    D.card = 2 * E.card := by
  rw [← sz_full D, ← sz_full E]
  exact pre_card D E p hz (fun _ => True)

theorem label_order (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : Point B) (q : Space s) : order D (p.extLabel s.property q) = 4 * size E s := by
  refine Quotient.inductionOn q ?_
  intro b
  obtain ⟨a, rfl⟩ := p.surj b
  change order D (p.label s.val (p.map a)) = _
  rw [p.label_map, outer_order D ⟨_, p.pre_base s.property⟩ a]
  change 2 * sz D (p.pre s.val) = _
  rw [pre_card D E p hz]
  unfold size
  omega


def flag (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem flag_true {p : Prop} (hp : p) : flag p = 1 := ite_eq_left hp
@[simp] theorem flag_false {p : Prop} (hp : ¬p) : flag p = 0 := ite_eq_right hp

theorem single_flag (D : Domain X) (x : X) (w : X → Nat) :
    D.sum (fun y => flag (x = y) * w y) = w x := by
  refine Eq.trans ?_ (D.single x w)
  apply D.congr
  intro y
  by_cases h : x = y <;> simp [h]

theorem zero_all (D : Domain X) {w : X → Nat} (h : ∀ x, w x = 0) : D.sum w = 0 := by
  rw [show w = (fun _ => 0) from funext h, D.const, Nat.mul_zero]

/-- Sum over a disjoint union of fibers using any bijective parametrization. -/
theorem sum_labels {Z : Type} {V : Y → Type}
    (d : Domain X) (e : Domain Y) (r : ∀ y, Domain (V y)) (g : Domain Z)
    (f : Sum X (Sigma V) → Z) (hi : Function.Injective f) (hs : Function.Surjective f)
    (w : Z → Nat) :
    g.sum w = d.sum (fun x => w (f (.inl x))) +
      e.sum (fun y => (r y).sum (fun v => w (f (.inr ⟨y,v⟩)))) := by
  let c := fun j z => flag (f j = z) * w z
  have one (j) : g.sum (c j) = w (f j) := single_flag g _ _
  have coll (z : Z) : d.sum (fun x => c (.inl x) z) +
      e.sum (fun y => (r y).sum (fun v => c (.inr ⟨y,v⟩) z)) = w z := by
    obtain ⟨x | ⟨y,v⟩, rfl⟩ := hs z
    · have h1 : d.sum (fun u => c (.inl u) (f (.inl x))) = w (f (.inl x)) := by
        refine Eq.trans ?_ (single_flag d x (fun _ => w (f (.inl x))))
        apply d.congr
        intro u
        by_cases h : x = u
        · subst u
          simp [c]
        · have hne : f (.inl u) ≠ f (.inl x) := fun j => h (Sum.inl.inj (hi j)).symm
          simp [c, h, hne]
      rw [h1]
      apply Nat.add_eq_left.mpr
      apply zero_all
      intro y
      apply zero_all
      intro v
      have hne : f (.inr ⟨y,v⟩) ≠ f (.inl x) := fun j => nomatch hi j
      simp [c, hne]
    · have h0 : d.sum (fun u => c (.inl u) (f (.inr ⟨y,v⟩))) = 0 := by
        apply zero_all
        intro x
        have hne : f (.inl x) ≠ f (.inr ⟨y,v⟩) := fun j => nomatch hi j
        simp [c, hne]
      rw [h0, Nat.zero_add]
      refine Eq.trans ?_ (single_flag e y (fun _ => w (f (.inr ⟨y,v⟩))))
      apply e.congr
      intro t
      by_cases h : y = t
      · subst t
        rw [flag_true rfl, Nat.one_mul]
        refine Eq.trans ?_ (single_flag (r y) v (fun _ => w (f (.inr ⟨y,v⟩))))
        apply (r y).congr
        intro u
        by_cases hv : v = u
        · subst u
          simp [c]
        · have hne : f (.inr ⟨y,u⟩) ≠ f (.inr ⟨y,v⟩) := by
            intro eq
            have hh := hi eq
            cases hh
            exact hv rfl
          simp [c, hv, hne]
      · rw [flag_false h, Nat.zero_mul]
        apply zero_all
        intro u
        have hne : f (.inr ⟨t,u⟩) ≠ f (.inr ⟨y,v⟩) := by
          intro eq
          have hh := hi eq
          cases hh
          exact h rfl
        simp [c, hne]
  conv => rhs; simp only [← one]
  rw [d.swap g]
  have swap2 (y : Y) :
      (r y).sum (fun v => g.sum (c (.inr ⟨y,v⟩))) =
      g.sum (fun z => (r y).sum (fun v => c (.inr ⟨y,v⟩) z)) := (r y).swap g _
  simp only [swap2]
  rw [e.swap g, ← g.add]
  exact g.congr fun z => (coll z).symm

/-- Count subgroups of G, each exactly once. -/
theorem count_split (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (q : Nat) :
    counts D z q = k D q + (points E).sum
      (fun s => E.card / size E s * flag (4 * size E s = q)) := by
  let f : Sum (Point A) (Sigma (Space (B := B))) → {H // Sub z H} :=
    fun l => match l with
    | .inl u => ⟨inner u.val, inner_sub z u.property⟩
    | .inr ⟨s,r⟩ => ⟨p.extLabel s.property r, ((p.extLabel_range _).mpr ⟨_, _, r, rfl⟩).1⟩
  have hi : Function.Injective f := by
    rintro (u | ⟨s,x⟩) (v | ⟨t,y⟩) h
    · exact congrArg Sum.inl (Subtype.ext (inner_eq_iff.mp (congrArg Subtype.val h)))
    · exact (distinct_ext p _ t y (congrArg Subtype.val h)).elim
    · exact (distinct_ext p _ s x (congrArg Subtype.val h).symm).elim
    · have hh : p.extLabel s.property x = p.extLabel t.property y := congrArg Subtype.val h
      have he : s = t := Subtype.ext (p.extLabel_base x y hh)
      subst t
      rw [(p.extLabel_injective s.property x y).mp hh]
  have hs : Function.Surjective f := by
    rintro ⟨H,h⟩
    obtain ⟨u | ⟨s,x⟩, rfl⟩ := (all_range p H).mp h
    · exact ⟨.inl u.val, rfl⟩
    · exact ⟨.inr ⟨s,x⟩, rfl⟩
  unfold counts sz
  rw [sum_labels (points D) (points E) (spaces E) (groups D z) f hi hs]
  congr 1
  · apply (points D).congr
    intro x
    simp [ind, f, inner_order D x]
  · apply (points E).congr
    intro s
    rw [← space_size, ← Domain.const]
    apply (spaces E s).congr
    intro r
    by_cases h : 4 * size E s = q <;> simp [ind, f, label_order D E p hz s r, flag, h]

theorem count_order (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (q : Nat) :
    counts D z q = k D q + if 4 ∣ q then E.card / (q/4) * k E (q/4) else 0 := by
  rw [count_split D E p hz]
  apply congrArg (k D q + ·)
  by_cases h : 4 ∣ q
  · rw [ite_eq_left h, k, sz, ← Domain.mulLeft]
    apply (points E).congr
    intro s
    by_cases hq : size E s = q/4
    · have e := Nat.div_mul_cancel h
      have e' : 4*(q/4)=q := by omega
      simp [hq, e', ind]
    · have ne : 4 * size E s ≠ q := by omega
      simp [ne, hq, ind]
  · rw [ite_eq_right h]
    apply zero_all
    intro s
    have ne : 4 * size E s ≠ q := fun he => h ⟨_, he.symm⟩
    simp [ne]


/-! Elementary facts on finite modules used below. -/
theorem sz_inj (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop)
    (hi : ∀ x y, p x → p y → f x = f y → x = y) :
    sz d p = sz e (fun y => ∃ x, p x ∧ f x = y) := by
  refine match_sel d e (fun x y => p x ∧ f x = y) ?_ ?_ ?_
  · exact fun x _ h => ⟨h.1, x, h⟩
  · exact fun x hx => ⟨f x, fun _ => and_iff_right hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨x, fun y => ⟨fun h => hi x y hx h.1 h.2.symm, ?_⟩⟩
    rintro rfl
    exact ⟨hx,rfl⟩

theorem sz_le (d : Domain X) (p : X → Prop) : sz d p ≤ d.card := by
  rw [← sz_full]
  exact sz_mono fun _ _ => trivial

theorem le_of_inj (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f) :
    d.card ≤ e.card := by
  rw [← sz_full d, sz_inj d e f _ (fun _ _ _ _ h => hi h)]
  exact sz_le _ _

def finDom (n : Nat) : Domain (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem fin_card (n : Nat) : (finDom n).card = n := by
  change ((List.finRange n).map (Function.const _ 1)).sum = _
  rw [List.map_const, List.sum_replicate_nat, List.length_finRange, Nat.mul_one]

def top (A : Type) [IntModule A] : Point A :=
  ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩

def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩

theorem top_size (D : Domain A) : size D (top A) = D.card := sz_full D
theorem bot_size (D : Domain A) : size D (bot A) = 1 := sz_one _ _

theorem least {f : Nat → Prop} (a : Nat) (ha : f a) :
    ∃ m, f m ∧ ∀ n, f n → m ≤ n := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ n, n < a ∧ f n
    · obtain ⟨n,hn,hf⟩ := h
      exact ih n hn hf
    · exact ⟨a,ha, fun n hf => Nat.le_of_not_gt (fun hn => h ⟨n,hn,hf⟩)⟩

def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t

theorem smul_diff {x : A} {i j : Nat} (hij : i ≤ j) (he : i • x = j • x) :
    (j-i) • x = 0 := by
  have h : (j-i) • x + i • x = i • x := by
    rw [← NatModule.add_nsmul, Nat.sub_add_cancel hij, he]
  grind -abstractProof

theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by
  have ex : ∃ t : Nat, 0 < t ∧ t • x = 0 := by
    apply Classical.byContradiction
    intro no
    let f : Fin (D.card+1) → A := fun i => i.val • x
    have hf : Function.Injective f := by
      intro i j e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
      · exact (no ⟨_, Nat.sub_pos_of_lt lt, smul_diff (Nat.le_of_lt lt) e⟩).elim
      · exact eq
      · exact (no ⟨_, Nat.sub_pos_of_lt gt, smul_diff (Nat.le_of_lt gt) e.symm⟩).elim
    have h := le_of_inj (finDom _) D f hf
    rw [fin_card] at h
    omega
  obtain ⟨a,ha⟩ := ex
  obtain ⟨m,⟨hm,hx⟩,hmin⟩ := least (f := fun n : Nat => 0 < n ∧ n • x = 0) a ha
  refine ⟨m,hm,fun t => ⟨?_,?_⟩⟩
  · intro ht
    apply Nat.dvd_of_mod_eq_zero
    have hr : (t%m) • x = 0 := by
      have e := congrArg (fun k : Nat => k • x) (Nat.mod_add_div t m)
      change (t%m + m*(t/m)) • x = t • x at e
      rw [NatModule.add_nsmul, Nat.mul_comm m, NatModule.mul_nsmul, hx, NatModule.nsmul_zero,
        AddCommMonoid.add_zero, ht] at e
      exact e
    by_cases h0 : 0 < t%m
    · exact (Nat.not_le.mpr (Nat.mod_lt _ hm) (hmin _ ⟨h0,hr⟩)).elim
    · omega
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_comm, NatModule.mul_nsmul, hx, NatModule.nsmul_zero]

variable {x : A} {m : Nat}

theorem IsOrd.kill (h : IsOrd x m) : m • x = 0 :=
  (h.2 _).mpr (Nat.dvd_refl _)

theorem IsOrd.residue (h : IsOrd x m) (t : Nat) : (t%m) • x = t • x := by
  have e : (t%m + m*(t/m)) • x = t • x := congrArg (fun k : Nat => k • x) (Nat.mod_add_div t m)
  rw [NatModule.add_nsmul, Nat.mul_comm m, NatModule.mul_nsmul, h.kill, NatModule.nsmul_zero,
      AddCommMonoid.add_zero] at e
  exact e

def cyc (x y : A) := ∃ i : Nat, i • x = y

theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) where
  zero := ⟨0,NatModule.zero_nsmul _⟩
  plus := by
    rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i+j,NatModule.add_nsmul _ _ _⟩
  neg := by
    rintro a ⟨i,rfl⟩
    refine ⟨m-i%m, ?_⟩
    have e : (m-i%m) • x + i • x = 0 := by
      conv => lhs; rhs; rw [← h.residue i]
      rw [← NatModule.add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt i h.1)), h.kill]
    grind -abstractProof

def cycPt (D : Domain A) (x : A) : Point A :=
  ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩

theorem self_cyc (x : A) : cyc x x := ⟨1,NatModule.one_nsmul _⟩

theorem IsOrd.injective (h : IsOrd x m) {i j : Nat} (hi : i < m) (hj : j < m)
    (e : i • x = j • x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have hd := (h.2 _).mp (smul_diff (Nat.le_of_lt lt) e)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) hd
    omega
  · exact eq
  · have hd := (h.2 _).mp (smul_diff (Nat.le_of_lt gt) e.symm)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) hd
    omega

theorem IsOrd.card (h : IsOrd x m) (D : Domain A) : sz D (cyc x) = m := by
  let f : Fin m → A := fun i => i.val • x
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext (h.injective i.isLt j.isLt e)
  have he := sz_inj (finDom m) D f (fun _ => True) (fun _ _ _ _ e => hi e)
  rw [sz_full, fin_card] at he
  refine Eq.trans ?_ he.symm
  apply congrArg (sz D)
  funext y
  apply propext
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,Nat.mod_lt i h.1⟩,trivial,h.residue i⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨i.val,rfl⟩

theorem size_sub {s t : Point A} (D : Domain A) (h : ∀ a, s.val a → t.val a) :
    size D t = size D s * sz (spaces D s) (fun q => ∃ a, t.val a ∧ s.property.coset a = q) := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  rintro q ⟨b,hb,rfl⟩
  have e : (fun a => t.val a ∧ s.property.coset a = s.property.coset b) =
      (fun a => s.property.coset a = s.property.coset b) := by
    funext a
    apply propext
    refine ⟨And.right, fun he => ⟨?_,he⟩⟩
    simpa only [AddCommGroup.sub_add_cancel] using
      t.property.plus (h _ ((s.property.coset_eq_iff _ _).mp he)) hb
  rw [e]
  exact fiber_card D s _

theorem ord_dvd (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x m) :
    m ∣ size D s := by
  have hi : ∀ a, (cycPt D x).val a → s.val a := by
    rintro _ ⟨i,rfl⟩
    exact s.property.nat_mem _ hx
  have hh := size_sub D hi
  rw [show size D (cycPt D x) = m from h.card D] at hh
  exact ⟨_,hh⟩

theorem killed (D : Domain A) (s : Point A) (hx : s.val x) : size D s • x = 0 := by
  obtain ⟨m,h⟩ := has_order D x
  exact (h.2 _).mpr (ord_dvd D s hx h)

theorem all_killed (D : Domain A) (x : A) : D.card • x = 0 := by
  rw [← top_size]
  exact killed D (top A) trivial


theorem IsOrd.nonzero (h : IsOrd x m) (hm : 1 < m) : x ≠ 0 := by
  intro hz
  have hd := (h.2 1).mp (by rw [NatModule.one_nsmul,hz])
  exact Nat.not_le.mpr hm (Nat.le_of_dvd (by decide) hd)

theorem IsOrd.gt_one (h : IsOrd x m) (hx : x ≠ 0) : 1 < m := by
  have h0 := h.1
  by_cases he : m = 1
  · have hz := h.kill
    rw [he, NatModule.one_nsmul] at hz
    contradiction
  · omega

theorem IsOrd.factor (h : IsOrd x m) {a b : Nat} (he : m = a*b) : IsOrd (a • x) b := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ⟨b, he⟩ h.1
  refine ⟨Nat.pos_of_dvd_of_pos ⟨a, by rw [he, Nat.mul_comm]⟩ h.1, fun t => ?_⟩
  rw [← NatModule.mul_nsmul, h.2, he, Nat.mul_comm t, Nat.mul_dvd_mul_iff_left ha]

theorem smul_coset (s : Point A) (r : Nat) (x : A) :
    s.property.coset (r • x) = r • s.property.coset x := by
  induction r with
  | zero => rw [NatModule.zero_nsmul, NatModule.zero_nsmul]; rfl
  | succ r ih =>
    rw [NatModule.add_one_nsmul, NatModule.add_one_nsmul, ← ih]
    rfl

theorem coset_zero_of_mem (s : Point A) (x : A) (h : s.val x) : s.property.coset x = 0 :=
  (zero_iff s x).mpr h

theorem lifted_kill (s : Point A) (r : Nat) (x : A) :
    r • s.property.coset x = 0 ↔ s.val (r • x) := by
  rw [← smul_coset, zero_iff]

theorem pull_size (D : Domain A) (s : Point A) (u : Point (Space s)) :
    sz D (fun x => u.val (s.property.coset x)) = size D s * size (spaces D s) u := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun _ hx => hx)
  intro b hb
  have he : (fun x => u.val (s.property.coset x) ∧ s.property.coset x = b) =
      (fun x => s.property.coset x = b) := by
    funext x
    exact propext ⟨And.right, fun h => ⟨by rw [h]; exact hb,h⟩⟩
  rw [he]
  exact fiber_card D s _

def pull (s : Point A) (u : Point (Space s)) : Point A :=
  ⟨fun x => u.val (s.property.coset x),
    ⟨u.property.zero, fun hx hy => u.property.plus hx hy, fun hx => u.property.neg hx⟩⟩

def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p

theorem prime_factor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  obtain ⟨p,⟨hp,hd⟩,hmin⟩ := least (f := fun a => 1 < a ∧ a ∣ n) n ⟨hn,Nat.dvd_refl _⟩
  refine ⟨p,⟨hp,fun a ha => ?_⟩,hd⟩
  have hl := Nat.le_of_dvd (by omega) ha
  have hp' := Nat.pos_of_dvd_of_pos ha (by omega)
  by_cases h : 1 < a
  · exact Or.inr (Nat.le_antisymm hl (hmin a ⟨h,Nat.dvd_trans ha hd⟩))
  · omega

theorem Prime.coprime {p r : Nat} (hp : Prime p) (hr : ¬ p ∣ r) : p.Coprime r := by
  rcases hp.2 _ (Nat.gcd_dvd_left p r) with h|h
  · exact h
  · exact (hr (h ▸ Nat.gcd_dvd_right p r : p ∣ r)).elim

theorem prime_two : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro a h
  have hp := Nat.pos_of_dvd_of_pos h (by decide)
  have hl := Nat.le_of_dvd (by decide) h
  omega

theorem lt_factor {a b c : Nat} (ha : 1 < a) (hc : 0 < c) (he : c = a*b) : b < c := by
  have hb : 0 < b := Nat.pos_of_dvd_of_pos ⟨a, by rw [he, Nat.mul_comm]⟩ hc
  rw [he]
  simpa using Nat.mul_lt_mul_of_pos_right ha hb

theorem prime_order {p : Nat} (D : Domain A) (hp : Prime p) (hx : x ≠ 0)
    (hk : p • x = 0) : IsOrd x p := by
  obtain ⟨m,h⟩ := has_order D x
  have hm := h.gt_one hx
  rcases hp.2 m ((h.2 _).mp hk) with he|he
  · omega
  · rwa [← he]

private theorem cauchy_aux {p : Nat} (hp : Prime p) (n : Nat) :
    ∀ {Y : Type} [IntModule Y] (D : Domain Y), D.card = n → p ∣ n → ∃ y : Y, IsOrd y p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y inst D hn hd
    have hpos : 0 < n := hn ▸ positive D 0
    have hnp := Nat.le_of_dvd hpos hd
    have ht := hp.1
    have ex : ∃ y : Y, y ≠ 0 := by
      apply Classical.byContradiction
      intro no
      have e : (fun _ : Y => True) = (fun y => y = 0) := by
        funext y
        exact propext ⟨fun _ => Classical.byContradiction (fun hy => no ⟨y,hy⟩),fun _ => trivial⟩
      have hh : D.card = 1 := by rw [← sz_full, e, sz_one]
      omega
    obtain ⟨x,hx⟩ := ex
    obtain ⟨m,hm⟩ := has_order D x
    by_cases hpm : p ∣ m
    · exact ⟨_,hm.factor (Nat.div_mul_cancel hpm).symm⟩
    let s := cycPt D x
    have eq : n = m * (spaces D s).card := by
      rw [← hn, lagrange D s (spaces D s), ← hm.card D]
      rfl
    have hq : p ∣ (spaces D s).card := (hp.coprime hpm).dvd_of_dvd_mul_left (eq ▸ hd)
    obtain ⟨q,hord⟩ := ih _ (lt_factor (hm.gt_one hx) hpos eq) (spaces D s) rfl hq
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    change IsOrd (s.property.coset a) p at hord
    have hnz : m • a ≠ 0 := by
      intro h
      apply hpm
      apply (hord.2 _).mp
      rw [← smul_coset, h]
      rfl
    have hs : s.val (p • a) := (lifted_kill s _ a).mp hord.kill
    have hk := killed D s hs
    rw [show size D s = m from hm.card D, ← NatModule.mul_nsmul, Nat.mul_comm,
      NatModule.mul_nsmul] at hk
    exact ⟨_,prime_order D hp hnz hk⟩

theorem cauchy (D : Domain A) {p : Nat} (hp : Prime p) (hd : p ∣ D.card) :
    ∃ x : A, IsOrd x p := cauchy_aux hp _ D rfl hd

private theorem existence_aux (n : Nat) :
    ∀ {Y : Type} [IntModule Y] (D : Domain Y), n ∣ D.card → ∃ s : Point Y, size D s = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y inst D hd
    have hn := Nat.pos_of_dvd_of_pos hd (positive D 0)
    by_cases h : n = 1
    · rw [h]
      exact ⟨_, bot_size D⟩
    obtain ⟨p,hp,hdp⟩ := prime_factor (by omega : 1 < n)
    obtain ⟨x,hx⟩ := cauchy D hp (Nat.dvd_trans hdp hd)
    let s := cycPt D x
    have eq := lagrange D s (spaces D s)
    have hs : D.sum (ind s.val) = p := hx.card D
    rw [hs] at eq
    obtain ⟨b,he⟩ := hdp
    have hp' := hp.1
    have hb : b ∣ (spaces D s).card := by
      apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p)
      rwa [← he, ← eq]
    obtain ⟨u,hu⟩ := ih b (lt_factor hp.1 hn he) (spaces D s) hb
    refine ⟨pull s u, ?_⟩
    change sz D (fun a => u.val (s.property.coset a)) = _
    rw [pull_size, hu, show size D s = p from hs, ← he]

theorem k_pos (D : Domain A) {q : Nat} (h : q ∣ D.card) : 0 < k D q :=
  sz_iff.mpr (existence_aux q D h)


theorem zero_coprime {d e : Nat} (D : Domain A) (hd : d • x = 0) (he : e • x = 0)
    (h : d.Coprime e) : x = 0 := by
  obtain ⟨r,hr⟩ := has_order D x
  have hdv := (hr.2 d).mp hd
  have he' := (hr.2 e).mp he
  have hone := Nat.dvd_gcd hdv he'
  rw [h.gcd_eq_one] at hone
  simpa only [NatModule.one_nsmul] using (hr.2 _).mpr hone

theorem unique_hall (D : Domain A) {d l : Nat} (h : D.card = d*l)
    (hc : d.Coprime l) : k D d = 1 := by
  obtain ⟨t,ht⟩ := sz_iff.mp (k_pos D (show d ∣ D.card from ⟨_,h⟩))
  apply sz_unique t ht
  intro s hs
  have hh : (spaces D t).card = l := by
    rw [space_size, ht, h, Nat.mul_div_cancel_left _ (ht ▸ size_pos D t)]
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (hs.trans ht.symm)
  intro a ha
  apply (zero_iff t _).mp
  apply zero_coprime (spaces D t) (d := d) (e := l) _ _ hc
  · rw [← smul_coset, ← hs, killed D s ha]
    rfl
  · rw [← hh]
    exact all_killed _ _

theorem two_part {n : Nat} (hn : 0 < n) : ∃ r l : Nat, n = 2^r*l ∧ ¬ 2 ∣ l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨b,hb⟩ := he
      obtain ⟨r,l,h,hlo⟩ := ih b (by omega) (by omega)
      exact ⟨r+1,l,by rw [hb,h,Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc],hlo⟩
    · exact ⟨0,n,by simp,he⟩

theorem even_count (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) {t l : Nat} (he : E.card = 2^(t+1)*l) (hl : ¬ 2 ∣ l) :
    counts D z (2^(t+2)) = 1 + 2*l*k E (2^t) := by
  have hd : D.card = 2^(t+2)*l := by
    rw [quotient_card D E p hz, he, Nat.pow_succ _ (t+1)]
    ac_rfl
  have hq := unique_hall D hd ((prime_two.coprime hl).pow_left _)
  have h4 : 2^(t+2) = 4*2^t := by rw [Nat.pow_add,Nat.mul_comm]
  have h2 : E.card = 2*l*2^t := by rw [he, Nat.pow_succ]; ac_rfl
  rw [count_order D E p hz, hq, h4, ite_eq_left (Nat.dvd_mul_right 4 (2^t)),
    Nat.mul_div_cancel_left _ (by decide), h2, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem even_excluded (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (he : 2 ∣ E.card) : ¬ passes (doubleDom D).card (counts D z) := by
  obtain ⟨r,l,h,hl⟩ := two_part (positive E 0)
  cases r with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at h
    exact (hl (h ▸ he)).elim
  | succ t =>
    have hg : (doubleDom D).card = 4 * (2^(t+1)*l) := by
      rw [group_order, quotient_card D E p hz, h]; omega
    have hpos := positive E 0
    have hlp : 0 < l := Nat.pos_of_dvd_of_pos ⟨_,by rw [h,Nat.mul_comm]⟩ hpos
    have hd : 2^t ∣ E.card := by
      rw [h, Nat.pow_succ, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    rw [hg]
    exact even_fails hlp (k_pos E hd) (even_count D E p hz h hl)

theorem smul_sub (i : Nat) (x y : A) : i • (x-y) = i • x - i • y := by
  simp only [← IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_sub]

theorem map_smul (p : Projection z B) (i : Nat) (x : A) : p.map (i • x) = i • p.map x := by
  induction i with
  | zero => rw [NatModule.zero_nsmul, p.map_zero, NatModule.zero_nsmul]
  | succ i ih => rw [NatModule.add_one_nsmul, p.plus, ih, NatModule.add_one_nsmul]

theorem square_order (D : Domain A) (hz : z ≠ 0) (hz2 : z+z=0) : IsOrd z 2 := by
  apply prime_order D prime_two hz
  rw [show (2 : Nat)=1+1 from rfl, NatModule.add_nsmul, NatModule.one_nsmul,hz2]

def oddPre (E : Domain B) (p : Projection z B) (s : Point B) : Point A :=
  ⟨fun x => s.val (p.map x) ∧ E.card • x = 0, by
    constructor
    · exact ⟨by rw [p.map_zero]; exact s.property.zero,NatModule.nsmul_zero _⟩
    · rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
      rw [p.plus, NatModule.nsmul_add, hx0, hy0, AddCommMonoid.add_zero]
      exact ⟨s.property.plus hx hy,rfl⟩
    · rintro x ⟨hx,hx0⟩
      rw [p.map_neg]
      refine ⟨s.property.neg hx,?_⟩
      have e := NatModule.nsmul_add E.card (-x) x
      rw [AddCommGroup.neg_add_cancel,hx0,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩

def img (p : Projection z B) (s : Point A) : Point B := ⟨_,p.image_base s.property⟩
def prept (p : Projection z B) (s : Point B) : Point A := ⟨_,p.pre_base s.property⟩

omit [IntModule B] in
theorem odd_smul (D : Domain A) (E : Domain B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) : E.card • z = z := by
  have hmod : E.card % 2 = 1 := by omega
  rw [← (square_order D hz hz2).residue E.card, hmod, NatModule.one_nsmul]

theorem odd_image (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) :
    img p (oddPre E p s) = s := by
  apply Subtype.ext
  funext b
  apply propext
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    exact hx
  · intro hb
    obtain ⟨x,rfl⟩ := p.surj b
    have h0 : p.map (E.card • x) = 0 := by rw [map_smul, all_killed E]
    rcases (p.kernel _).mp h0 with h|h
    · exact ⟨x,⟨hb,h⟩,rfl⟩
    · have hmap : p.map (x+z) = p.map x := by rw [p.plus, p.map_z, AddCommMonoid.add_zero]
      exact ⟨x+z,⟨hmap.symm ▸ hb, by rw [NatModule.nsmul_add, h, odd_smul D E hz hz2 ho, hz2]⟩,
        hmap⟩

theorem img_card (D : Domain A) (E : Domain B) (p : Projection z B)
    (u : Point A) (hu : ¬u.val z) : size D u = size E (img p u) := by
  apply sz_inj D E p.map
  intro x y hx hy he
  have hk := (p.kernel (x-y)).mp (by rw [p.map_minus, he, AddCommGroup.sub_self])
  rcases hk with h|h
  · grind -abstractProof
  · exact (hu (h ▸ u.property.minus hx hy)).elim

theorem odd_pre_size (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) :
    size D (oddPre E p s) = size E s := by
  have h : ¬(oddPre E p s).val z := by
    rintro ⟨_,he⟩
    exact hz ((odd_smul D E hz hz2 ho).symm.trans he)
  rw [img_card D E p _ h, odd_image D E p hz hz2 ho]

theorem pre_size (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : Point B) : size D (prept p s) = 2 * size E s :=
  pre_card D E p hz s.val

theorem pre_image_eq (p : Projection z B) (s : Point B) :
    img p (prept p s) = s := Subtype.ext (p.image_pre _)

theorem even_inner (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (ho : ¬ 2 ∣ E.card) (d : Nat) : k D (2*d) = k E d := by
  apply match_sel (points D) (points E) (fun x y => size E y = d ∧ prept p y = x)
  · rintro _ y ⟨hy,rfl⟩
    exact ⟨by rw [pre_size D E p hz, hy],hy⟩
  · intro x hx
    have h : x.val z := by
      apply Classical.byContradiction
      intro hn
      have hdiv := size_dvd E (img p x)
      rw [← img_card D E p x hn, hx] at hdiv
      exact ho (Nat.dvd_trans (Nat.dvd_mul_right _ _) hdiv)
    have eq : prept p (img p x) = x := Subtype.ext (p.pre_image x.property h)
    have hs := pre_size D E p hz (img p x)
    rw [eq,hx] at hs
    refine ⟨img p x, fun y => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact pre_image_eq _ _
    · rintro rfl
      exact ⟨by omega, eq⟩
  · intro y hy
    exact ⟨prept p y, fun _ => and_iff_right hy⟩


theorem odd_inner (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) {d : Nat} (hd : d ∣ E.card) :
    k D d = k E d := by
  apply match_sel (points D) (points E) (fun x y => size E y = d ∧ oddPre E p y = x)
  · rintro _ y ⟨hy,rfl⟩
    exact ⟨by rw [odd_pre_size D E p hz hz2 ho, hy],hy⟩
  · intro x hx
    have hkill (a : A) (ha : x.val a) : E.card • a = 0 := by
      obtain ⟨t, ht⟩ := hd
      rw [ht, Nat.mul_comm, NatModule.mul_nsmul, ← hx, killed D x ha, NatModule.nsmul_zero]
    have hn : ¬ x.val z := fun h => hz ((odd_smul D E hz hz2 ho).symm.trans (hkill z h))
    have hs : size E (img p x) = d := (img_card D E p x hn).symm.trans hx
    have eq : oddPre E p (img p x) = x := by
      symm
      apply Subtype.ext
      apply eq_of_incl (d := D)
      · intro a ha
        exact ⟨⟨a,ha,rfl⟩,hkill a ha⟩
      · exact hx.trans ((odd_pre_size D E p hz hz2 ho _).trans hs).symm
    refine ⟨img p x, fun y => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact odd_image D E p hz hz2 ho _
    · rintro rfl
      exact ⟨hs,eq⟩
  · intro y hy
    exact ⟨oddPre E p y, fun _ => and_iff_right hy⟩

theorem order_divides (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) {q : Nat} (hq : 0 < counts D z q) :
    (q ∣ 2 * E.card) ∨ (4 ∣ q ∧ q/4 ∣ E.card) := by
  rw [count_order D E p hz] at hq
  by_cases h : 0 < k D q
  · exact Or.inl (quotient_card D E p hz ▸ k_dvd h)
  by_cases h4 : 4 ∣ q
  · refine Or.inr ⟨h4,k_dvd ?_⟩
    rw [ite_eq_left h4] at hq
    by_cases hx : k E (q/4) = 0
    · rw [hx, Nat.mul_zero] at hq
      omega
    · omega
  · rw [ite_eq_right h4] at hq
    omega

theorem histogram (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) :
    Histogram E.card (k E) (counts D z) where
  positive := fun _ hd => k_pos E hd
  row₁ := by
    intro d hd
    have h2 : ¬2 ∣ d := fun h => ho (Nat.dvd_trans h hd)
    rw [count_order D E p hz, odd_inner D E p hz hz2 ho hd,
      ite_eq_right (show ¬4 ∣ d by omega), Nat.add_zero]
  row₂ := by
    intro d hd
    have h2 : ¬2 ∣ d := fun h => ho (Nat.dvd_trans h hd)
    rw [count_order D E p hz, even_inner D E p hz ho,
      ite_eq_right (show ¬4 ∣ 2*d by omega), Nat.add_zero]
  row₄ := by
    intro d _
    have he : k D (4*d) = 0 := by
      by_cases h : k D (4*d) = 0
      · exact h
      have hd := k_dvd (by omega : 0 < k D (4*d))
      rw [quotient_card D E p hz] at hd
      have h4 := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
      omega
    rw [count_order D E p hz, he, Nat.zero_add,
      ite_eq_left (Nat.dvd_mul_right 4 d), Nat.mul_div_cancel_left _ (by decide)]
  support := by
    intro q hq
    rcases order_divides D E p hz hq with h|⟨h4,h⟩
    · by_cases he : 2 ∣ q
      · obtain ⟨d,rfl⟩ := he
        exact ⟨d, Nat.dvd_of_mul_dvd_mul_left (by decide) h, Or.inr (Or.inl rfl)⟩
      · exact ⟨q,(prime_two.coprime he).symm.dvd_of_dvd_mul_left h, Or.inl rfl⟩
    · exact ⟨q/4,h,Or.inr (Or.inr (by omega))⟩

/-- Structural divisibility test for the actual group, for either parity. -/
theorem reduction (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) :
    passes (doubleDom D).card (counts D z) ↔
      (¬ 2 ∣ E.card) ∧ ∀ d, d ∣ E.card → k E d ∣ 4*d := by
  by_cases ho : 2 ∣ E.card
  · exact iff_of_false (even_excluded D E p hz ho) (fun h => h.1 ho)
  · rw [and_iff_right ho, group_order, quotient_card D E p hz,
      show 2*(2*E.card) = 4 * E.card by omega]
    exact (histogram D E p hz hz2 ho).reduction (positive E 0)


/-! Count elements of prime order and of order nine. -/
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩

def tor (D : Domain A) (q : Nat) := size D (torsion A q)

theorem sz_remove (d : Domain X) {p q : X → Prop} (h : ∀ x, q x → p x) :
    sz d p = sz d q + sz d (fun x => p x ∧ ¬ q x) := by
  have e : p = (fun x => q x ∨ (p x ∧ ¬ q x)) := by
    funext x
    apply propext
    by_cases hh : q x
    · simp [hh,h _ hh]
    · simp [hh]
  conv => lhs; rw [e]
  exact sz_union (fun _ h1 h2 => h2.2 h1)

theorem cyc_eq_of_mem (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x (size D s)) :
    cycPt D x = s := by
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (h.card D)
  rintro _ ⟨i,rfl⟩
  exact s.property.nat_mem _ hx

theorem line_count (D : Domain A) {p : Nat} (hp : Prime p) :
    tor D p = 1 + (p-1) * k D p := by
  have ht := hp.1
  change sz D (fun x => p • x = 0) = _
  rw [sz_remove (q := fun x => x = 0) D (by rintro x rfl; exact NatModule.nsmul_zero _),
    sz_one]
  apply congrArg (1 + ·)
  apply uniform_fibers D (points D) (cycPt D) _ (fun s => size D s = p)
  · rintro x ⟨hx,hn⟩
    exact (prime_order D hp hn hx).card D
  · intro s hs
    have e : (fun x => (p • x = 0 ∧ x ≠ 0) ∧ cycPt D x = s) =
        (fun x => s.val x ∧ ¬x = 0) := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨_,hx⟩,rfl⟩
        exact ⟨self_cyc x,hx⟩
      · rintro ⟨hx,hn⟩
        have hk := killed D s hx
        rw [hs] at hk
        have ho := prime_order D hp hn hk
        exact ⟨⟨hk,hn⟩,cyc_eq_of_mem D s hx (hs.symm ▸ ho)⟩
    rw [e]
    have he := sz_remove D (p := s.val) (q := fun x => x = 0)
      (by rintro x rfl; exact s.property.zero)
    rw [sz_one] at he
    change sz D s.val = p at hs
    omega

theorem prime_three : Prime 3 := by
  refine ⟨by decide, ?_⟩
  intro a h
  have hp := Nat.pos_of_dvd_of_pos h (by decide)
  have hl := Nat.le_of_dvd (by decide) h
  by_cases he : a = 2
  · subst a
    omega
  · omega

def localTest (D : Domain A) := ∀ d, d ∣ D.card → k D d ∣ 4*d

theorem prime_necessary (D : Domain A) {p : Nat} (h3 : 3 ≤ p) (test : localTest D)
    (hp : Prime p) (hd : p ∣ D.card) :
    (k D p = 1 ∧ tor D p = p) ∨ (p = 3 ∧ k D p = 4 ∧ tor D p = 9) := by
  obtain ⟨x,hx⟩ := cauchy D hp hd
  have ht : p ∣ tor D p := ord_dvd D (torsion A p) hx.kill hx
  have he := line_count D hp
  have hpos := k_pos D hd
  have hp' := hp.1
  have hh : tor D p + (k D p - 1) = p * k D p := by
    rw [he, Nat.sub_mul]
    have := Nat.le_mul_of_pos_left (k D p) (by omega : 0 < p)
    omega
  have hdiv : p ∣ k D p - 1 :=
    (Nat.dvd_add_iff_right ht).mpr (by rw [hh]; exact Nat.dvd_mul_right _ _)
  have h4 : k D p ∣ 4 := by
    obtain ⟨a,ha⟩ := hdiv
    have e : k D p = 1+p*a := by omega
    have hc := Nat.dvd_mul_right_of_dvd (test p hd) a
    apply (Nat.dvd_add_iff_left hc).mpr
    rw [show 4 + 4*p*a = k D p * 4 by rw [e]; grind -abstractProof]
    exact Nat.dvd_mul_right _ _
  have hl := Nat.le_of_dvd (by decide : 0 < 4) h4
  by_cases h1 : k D p = 1
  · left
    exact ⟨h1,by rw [he,h1,Nat.mul_one]; omega⟩
  have hl' := Nat.le_of_dvd (by omega : 0 < k D p - 1) hdiv
  have h3' : p = 3 := by omega
  have h4' : k D p = 4 := by omega
  exact Or.inr ⟨h3',h4',by rw [he,h4',h3']⟩

theorem ord_nine (D : Domain A) (h : (9:Nat) • x = 0) (hn : (3:Nat) • x ≠ 0) :
    IsOrd x 9 := by
  obtain ⟨m, hm⟩ := has_order D x
  have hd := (hm.2 _).mp h
  have h3 : 3 ∣ m := by
    by_cases e : 3 ∣ m
    · exact e
    have he := ((prime_three.coprime e).symm.pow_right 2).eq_one_of_dvd hd
    exact (hn ((hm.2 _).mpr (by rw [he]; decide))).elim
  obtain ⟨a,rfl⟩ := h3
  have ha := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    (show 3*a ∣ 3*3 from hd)
  rcases prime_three.2 a ha with e|e
  · exact (hn ((hm.2 _).mpr (by rw [e]; decide))).elim
  · subst a
    exact hm

theorem non_elementary_nine (D : Domain A) (ht : tor D 3 = 9)
    {s : Point A} (hs : size D s = 9) (hn : s ≠ torsion A 3) :
    ∃ x, s.val x ∧ (3:Nat) • x ≠ 0 := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (hs.trans ht.symm)
  exact fun a ha => Classical.byContradiction (fun hz => h ⟨a,ha,hz⟩)

theorem nine_count (D : Domain A) (ht : tor D 3 = 9) :
    tor D 9 = 9 + 6 * (k D 9 - 1) := by
  let u := torsion A 3
  let q := fun s : Point A => size D s = 9
  have hh : sz (points D) (fun s => q s ∧ s ≠ u) = k D 9 - 1 := by
    have e := sz_remove (points D) (p := q) (q := fun s => s = u)
      (by rintro s rfl; exact ht)
    rw [sz_one] at e
    change _ = sz (points D) q - 1
    rw [e, Nat.add_sub_cancel_left]
  have hinc : ∀ a : A, (3:Nat) • a = 0 → (9:Nat) • a = 0 := by
    intro a ha
    rw [show (9:Nat)=3*3 from rfl,NatModule.mul_nsmul,ha,NatModule.nsmul_zero]
  change sz D (fun a => (9:Nat) • a = 0) = _
  rw [sz_remove D hinc, show sz D (fun a => (3:Nat) • a = 0) = 9 from ht, ← hh]
  apply congrArg (9 + ·)
  apply uniform_fibers D (points D) (cycPt D)
  · rintro x ⟨hx,hn⟩
    refine ⟨(ord_nine D hx hn).card D,?_⟩
    intro he
    have hx' : (cycPt D x).val x := self_cyc x
    rw [he] at hx'
    exact hn hx'
  · rintro s ⟨hs,hn⟩
    obtain ⟨x,hx,h3⟩ := non_elementary_nine D ht hs hn
    have h9 := killed D s hx
    change size D s = 9 at hs
    rw [hs] at h9
    have ho := ord_nine D h9 h3
    have he := cyc_eq_of_mem D s hx (hs.symm ▸ ho)
    have hc : (fun y => ((9:Nat) • y = 0 ∧ (3:Nat) • y ≠ 0) ∧ cycPt D y = s) =
        (fun y => s.val y ∧ ¬cyc ((3:Nat) • x) y) := by
      funext y
      apply propext
      constructor
      · rintro ⟨⟨_,hy⟩,rfl⟩
        refine ⟨self_cyc _,?_⟩
        rintro ⟨i,e⟩
        apply hy
        rw [←e,←NatModule.mul_nsmul,Nat.mul_comm 3 i,NatModule.mul_nsmul,
          ←NatModule.mul_nsmul 3 3,h9,NatModule.nsmul_zero]
      · rintro ⟨hy,ny⟩
        have h3y : (3:Nat) • y ≠ 0 := by
          intro eq
          rw [← he] at hy
          obtain ⟨i,rfl⟩ := hy
          rw [← NatModule.mul_nsmul] at eq
          have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
            (show 3*3 ∣ 3*i from (ho.2 _).mp eq)
          obtain ⟨j,rfl⟩ := hd
          exact ny ⟨j,by rw [← NatModule.mul_nsmul, Nat.mul_comm]⟩
        have h9y := killed D s hy
        rw [hs] at h9y
        exact ⟨⟨h9y,h3y⟩,cyc_eq_of_mem D s hy (hs.symm ▸ ord_nine D h9y h3y)⟩
    rw [hc]
    have he' := sz_remove D (p := s.val) (q := cyc ((3:Nat) • x)) (by
      rintro _ ⟨i,rfl⟩
      exact s.property.nat_mem _ (s.property.nat_mem _ hx))
    rw [show sz D s.val = 9 from hs, (ho.factor (show 9=3*3 from rfl)).card D] at he'
    omega


/-! Cyclic factors via an element of maximal order. -/
theorem extract {p n : Nat} (hp : Prime p) (hn : 0 < n) :
    ∃ t l : Nat, n = p^t*l ∧ ¬p ∣ l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : p ∣ n
    · obtain ⟨b,hb⟩ := he
      have hb' : 0 < b := Nat.pos_of_dvd_of_pos ⟨_,by rw [hb,Nat.mul_comm]⟩ hn
      obtain ⟨r,l,h,hlo⟩ := ih b (lt_factor hp.1 hn hb) hb'
      exact ⟨r+1,l,by rw [hb,h,Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc],hlo⟩
    · exact ⟨0,n,by simp,he⟩

theorem IsOrd.coprime_sum {y : A} {n : Nat} (D : Domain A) (hx : IsOrd x m)
    (hy : IsOrd y n) (hc : m.Coprime n) : IsOrd (x+y) (m*n) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,fun t => ?_⟩
  rw [NatModule.nsmul_add]
  constructor
  · intro h
    have he : t • x = -(t • y) := by grind -abstractProof
    have hk : n • (t • x) = 0 := by
      rw [he, ← IntModule.zsmul_natCast_eq_nsmul n, IntModule.zsmul_neg,
        IntModule.zsmul_natCast_eq_nsmul, ← NatModule.mul_nsmul, Nat.mul_comm,
        NatModule.mul_nsmul, hy.kill, NatModule.nsmul_zero]
      grind -abstractProof
    have hm : m • (t • x) = 0 := by
      rw [← NatModule.mul_nsmul, Nat.mul_comm, NatModule.mul_nsmul, hx.kill, NatModule.nsmul_zero]
    have ht := zero_coprime D hm hk hc
    rw [ht, AddCommMonoid.zero_add] at h
    exact hc.mul_dvd_of_dvd_of_dvd ((hx.2 t).mp ht) ((hy.2 t).mp h)
  · intro h
    rw [(hx.2 t).mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) h),
      (hy.2 t).mpr (Nat.dvd_trans (Nat.dvd_mul_left _ _) h), AddCommMonoid.zero_add]

theorem power_order {p i : Nat} (D : Domain A) (hp : Prime p)
    (h : IsOrd (p^i • x) p) : IsOrd x (p^(i+1)) := by
  obtain ⟨n,hn⟩ := has_order D x
  have hp' := hp.1
  have hd : n ∣ p^(i+1) := (hn.2 _).mp (by
    rw [Nat.pow_succ, Nat.mul_comm, NatModule.mul_nsmul, h.kill])
  obtain ⟨k,hk⟩ := hd
  have he : ¬ p ∣ k := by
    rintro ⟨v,rfl⟩
    have eq : p^i = n*v := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
      rw [Nat.mul_comm _ (p^i), ← Nat.pow_succ, hk]
      ac_rfl
    exact h.nonzero hp.1 ((hn.2 _).mpr ⟨_,eq⟩)
  have hc := ((hp.coprime he).symm.pow_right (i+1)).eq_one_of_dvd (show k ∣ p^(i+1) from
    ⟨n, by rw [hk, Nat.mul_comm]⟩)
  rw [hc, Nat.mul_one] at hk
  rwa [hk]

theorem largest (D : Domain A) :
    ∃ (x : A) (m : Nat), IsOrd x m ∧ ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m := by
  let f := fun t => ∃ (y : A) (n : Nat), IsOrd y n ∧ t = D.card - n
  obtain ⟨r,hr⟩ := has_order D 0
  obtain ⟨a,⟨x,m,hx,he⟩,hmin⟩ := least (f := f) _ ⟨0,r,hr,rfl⟩
  refine ⟨x,m,hx,fun y n hy => ?_⟩
  have hle := hmin _ ⟨y,n,hy,rfl⟩
  have hl := sz_le D (cyc y)
  rw [hy.card] at hl
  omega

theorem maximal_kills (D : Domain A) (hx : IsOrd x m)
    (maximal : ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m) (y : A) : m • y = 0 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨n,hy⟩ := has_order D (m • y)
  obtain ⟨p,hp,hd⟩ := prime_factor (hy.gt_one hn)
  obtain ⟨a,ha⟩ := hd
  have hz := hy.factor (show n = a*p by rw [ha,Nat.mul_comm])
  obtain ⟨i,l,he,hl⟩ := extract hp hx.1
  have hs : IsOrd (p^i • (l • (a • y))) p := by
    rw [← NatModule.mul_nsmul, ← he, ← NatModule.mul_nsmul, Nat.mul_comm m a,
      NatModule.mul_nsmul]
    exact hz
  have ht := IsOrd.coprime_sum D (power_order D hp hs) (hx.factor he)
    ((hp.coprime hl).pow_left _)
  have hl' := maximal _ _ ht
  have hp' := hp.1
  rw [Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc, ← he] at hl'
  have hl'' := Nat.mul_lt_mul_of_pos_right hp' hx.1
  omega

def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0

theorem exponent (D : Domain A) : ∃ (x : A) (m : Nat), Maximal x m := by
  obtain ⟨x,m,hx,hm⟩ := largest D
  exact ⟨x,m,hx,maximal_kills D hx hm⟩

theorem Maximal.quotient_killed (D : Domain A) (h : Maximal x m)
    (q : Space (cycPt D x)) : m • q = 0 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  change m • (cycPt D x).property.coset a = 0
  rw [← smul_coset,h.2]
  rfl

theorem factor_criterion (hx : IsOrd x m) {d a : Nat} (he : m = d*a)
    (j : Nat) : d • (j • x) = 0 ↔ a ∣ j := by
  have hd := Nat.pos_of_dvd_of_pos ⟨a,he⟩ hx.1
  rw [← NatModule.mul_nsmul,hx.2,he,Nat.mul_dvd_mul_iff_left hd]

theorem cyc_torsion (D : Domain A) (hx : IsOrd x m) {d : Nat} (hd : d ∣ m) :
    sz D (fun y => cyc x y ∧ d • y = 0) = d := by
  obtain ⟨a,he⟩ := hd
  have ha := hx.factor (show m=a*d by rw [he,Nat.mul_comm])
  rw [show (fun y => cyc x y ∧ d • y = 0) = cyc (a • x) from ?_]
  · exact ha.card D
  funext y
  apply propext
  constructor
  · rintro ⟨⟨j,rfl⟩,hj⟩
    obtain ⟨i,rfl⟩ := (factor_criterion hx he j).mp hj
    exact ⟨i,by rw [←NatModule.mul_nsmul,Nat.mul_comm]⟩
  · rintro ⟨i,rfl⟩
    rw [←NatModule.mul_nsmul,Nat.mul_comm i a]
    exact ⟨⟨_,rfl⟩,(factor_criterion hx he _).mpr (Nat.dvd_mul_right _ _)⟩

theorem Maximal.lift (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m)
    (q : Space (cycPt D x)) (hq : d • q = 0) :
    ∃ y : A, d • y = 0 ∧ (cycPt D x).property.coset y = q := by
  let s := cycPt D x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  obtain ⟨j,hj⟩ := (lifted_kill s d y).mp hq
  obtain ⟨a,he⟩ := hd
  have ha : a • (j • x) = 0 := by
    rw [hj,←NatModule.mul_nsmul,Nat.mul_comm a d, ←he,h.2]
  obtain ⟨i,rfl⟩ := (factor_criterion h.1 (show m=a*d by rw [he,Nat.mul_comm]) j).mp ha
  refine ⟨y-i • x,?_,?_⟩
  · rw [smul_sub,←NatModule.mul_nsmul,hj,AddCommGroup.sub_self]
  · change s.property.coset (y-i • x) = s.property.coset y
    rw [s.property.coset_eq_iff,show y-i • x-y = -(i • x) by grind -abstractProof]
    exact s.property.neg (show cyc x (i • x) from ⟨_,rfl⟩)


def meet (s t : Point A) : Point A :=
  ⟨fun a => s.val a ∧ t.val a,
   ⟨⟨s.property.zero,t.property.zero⟩,fun a b => ⟨s.property.plus a.1 b.1,
      t.property.plus a.2 b.2⟩,fun a => ⟨s.property.neg a.1,t.property.neg a.2⟩⟩⟩

def push (s t : Point A) : Point (Space s) :=
  ⟨fun q => ∃ a, t.val a ∧ s.property.coset a = q, by
    constructor
    · exact ⟨0,t.property.zero,rfl⟩
    · rintro q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,t.property.plus ha hb,rfl⟩
    · rintro q ⟨a,ha,rfl⟩
      exact ⟨-a,t.property.neg ha,rfl⟩⟩

theorem push_size (D : Domain A) (s t : Point A) :
    size D t = size D (meet s t) * size (spaces D s) (push s t) := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  rintro q ⟨a,ha,rfl⟩
  unfold size sz
  rw [← D.translate (ind (meet s t).val) (-a)]
  apply D.congr
  intro b
  have e : t.val b ∧ s.property.coset b = s.property.coset a ↔ (meet s t).val (b + -a) := by
    rw [s.property.coset_eq_iff,←AddCommGroup.sub_eq_add_neg]
    exact ⟨fun h => ⟨h.2,t.property.minus h.1 ha⟩,
      fun h => ⟨by simpa only [AddCommGroup.sub_add_cancel] using t.property.plus h.2 ha,h.1⟩⟩
  by_cases h : t.val b ∧ s.property.coset b = s.property.coset a
  · simp [ind,h,e.mp h]
  · simp only [ind,ite_eq_right h,ite_eq_right (mt e.mpr h)]

theorem Maximal.tor_eq (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m) :
    tor D d = d * tor (spaces D (cycPt D x)) d := by
  let s := cycPt D x
  have e : push s (torsion A d) = torsion (Space s) d := by
    apply Subtype.ext
    funext q
    apply propext
    constructor
    · rintro ⟨a,ha,rfl⟩
      change d • s.property.coset a = 0
      rw [← smul_coset,show d • a = 0 from ha]
      rfl
    · exact h.lift D hd q
  unfold tor
  rw [push_size D s (torsion A d), e, show size D (meet s (torsion A d)) = d
      from cyc_torsion D h.1 hd]

theorem tor_div {r d : Nat} (D : Domain A) (hd : r ∣ d) :
    tor D r ∣ tor D d := by
  have hi : ∀ a, (torsion A r).val a → (torsion A d).val a := by
    intro a ha
    obtain ⟨i,rfl⟩ := hd
    change (r*i) • a = 0
    rw [Nat.mul_comm,NatModule.mul_nsmul,show r • a = 0 from ha,NatModule.nsmul_zero]
  exact ⟨_, size_sub D hi⟩

theorem nine_bound (D : Domain A) (test : localTest D) (ht : tor D 3 = 9) :
    tor D 9 ≤ 27 := by
  have hd : 9 ∣ D.card := ht ▸ size_dvd D (torsion A 3)
  have hdiv := test 9 hd
  have h9 := nine_count D ht
  have hd' := tor_div D (by decide : 3 ∣ 9)
  rw [ht] at hd'
  have hk := k_pos D hd
  have h3 : ¬ 3 ∣ k D 9 := by omega
  have h4 : k D 9 ∣ 4 := ((prime_three.coprime h3).symm.pow_right 2).dvd_of_dvd_mul_right hdiv
  have hl := Nat.le_of_dvd (by decide : 0 < 4) h4
  omega

theorem Maximal.prime_factor (D : Domain A) (h : Maximal x m)
    (ho : tor D 2 = 2)
    (test : localTest D) {p : Nat} (hp : Prime p)
    (hd : p ∣ (spaces D (cycPt D x)).card) :
    p = 3 ∧ 3 ∣ m ∧ tor D 3 = 9 ∧ tor (spaces D (cycPt D x)) 3 = 3 := by
  let s := cycPt D x
  let Q := spaces D s
  obtain ⟨y,hy⟩ := cauchy Q hp hd
  have hm : p ∣ m := (hy.2 _).mp (h.quotient_killed D y)
  have hd' := Nat.dvd_trans hm ((h.1.2 _).mp (all_killed D x))
  have ht : p ∣ tor Q p := ord_dvd Q (torsion _ p) hy.kill hy
  have hl := Nat.le_of_dvd (show 0 < tor Q p from size_pos Q _) ht
  have he : tor D p = p*tor Q p := h.tor_eq D hm
  have hp' := hp.1
  have hlt : p < tor D p := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < tor Q p) (by omega : 0 < p)
  have h2 : p ≠ 2 := by
    intro eq
    rw [eq] at hlt
    omega
  rcases prime_necessary D (by omega : 3 ≤ p) test hp hd' with he' | ⟨rfl,_,ht'⟩
  · exact (Nat.ne_of_lt hlt he'.2.symm).elim
  · exact ⟨rfl, hm, ht',by change tor Q 3 = 3; omega⟩


theorem Maximal.index (D : Domain A) (h : Maximal x m)
    (ho : tor D 2 = 2) (test : localTest D) :
    (spaces D (cycPt D x)).card = 1 ∨
    ((spaces D (cycPt D x)).card = 3 ∧ 3 ∣ m) := by
  let s := cycPt D x
  let Q := spaces D s
  have hq : 0 < Q.card := positive Q 0
  by_cases h1 : Q.card = 1
  · exact Or.inl h1
  obtain ⟨p,hp,hd⟩ := Dicyclic.OrderTypes.prime_factor (by omega : 1 < Q.card)
  obtain ⟨rfl,hm,ht,htq⟩ := h.prime_factor D ho test hp hd
  obtain ⟨a,ha⟩ := hd
  by_cases h2 : a = 1
  · exact Or.inr ⟨by change Q.card = 3; omega,hm⟩
  obtain ⟨p,hp,hd⟩ := Dicyclic.OrderTypes.prime_factor (by omega : 1 < a)
  have hd' : p ∣ Q.card := Nat.dvd_trans hd ⟨3,by rw [ha,Nat.mul_comm]⟩
  obtain ⟨rfl,_⟩ := h.prime_factor D ho test hp hd'
  obtain ⟨b,rfl⟩ := hd
  have h9 : 9 ∣ Q.card := ⟨b,by omega⟩
  obtain ⟨t,hsize⟩ := sz_iff.mp (k_pos Q h9)
  have hinc : ∃ y, t.val y ∧ (3:Nat) • y ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have le : size Q t ≤ tor Q 3 := sz_mono (d := Q) (p := t.val) (q := (torsion _ 3).val)
      (fun y hy => Classical.byContradiction fun hn => no ⟨y,hy,hn⟩)
    change tor Q 3 = 3 at htq
    omega
  obtain ⟨y,hy,hn⟩ := hinc
  have hkill := killed Q t hy
  rw [hsize] at hkill
  have h9m : 9 ∣ m := ((ord_nine Q hkill hn).2 _).mp (h.quotient_killed D y)
  have le : 9 ≤ tor Q 9 := by
    rw [← hsize]
    change size Q t ≤ size Q (torsion _ (size Q t))
    exact sz_mono (p := t.val) (q := (torsion _ (size Q t)).val)
      (fun _ hy => killed Q t hy)
  have eq : tor D 9 = 9 * tor Q 9 := h.tor_eq D h9m
  have hh := nine_bound D test ht
  omega

def cyclicOrIndexThree (D : Domain A) :=
  (∃ x : A, IsOrd x D.card) ∨
  ∃ (x : A) (m : Nat), D.card = 3*m ∧ 3 ∣ m ∧ IsOrd x m

theorem necessary (D : Domain A) (ho : tor D 2 = 2) (test : localTest D) :
    cyclicOrIndexThree D := by
  obtain ⟨x,m,hx⟩ := exponent D
  have he := lagrange D (cycPt D x) (spaces D _)
  rw [show D.sum (ind (cycPt D x).val) = m from hx.1.card D] at he
  rcases hx.index D ho test with h1|⟨h3,hm⟩
  · rw [h1,Nat.mul_one] at he
    exact Or.inl ⟨x,he.symm ▸ hx.1⟩
  · rw [h3,Nat.mul_comm] at he
    exact Or.inr ⟨x,m,he,hm,hx.1⟩

theorem full_cyclic (D : Domain A) (hx : IsOrd x D.card) (a : A) : cyc x a := by
  have e := eq_of_incl (d := D) (p := cyc x) (q := fun _ => True)
    (fun _ _ => trivial) ((hx.card D).trans (sz_full D).symm)
  rw [e]
  trivial

theorem cyclic_count (D : Domain A) (hx : IsOrd x D.card) {d : Nat} (hd : d ∣ D.card) :
    k D d = 1 := by
  have ht := cyc_torsion D hx hd
  have e : (fun a => cyc x a ∧ d • a = 0) = (torsion A d).val := by
    funext a
    exact propext (and_iff_right (full_cyclic D hx a))
  rw [e] at ht
  apply sz_unique (torsion A d) ht
  intro t he
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (he.trans ht.symm)
  intro a ha
  change d • a = 0
  rw [← he]
  exact killed D t ha


theorem size_image_div (D : Domain A) (s t : Point A) :
    size (spaces D s) (push s t) ∣ (spaces D s).card :=
  size_dvd _ _

theorem third_index (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    (spaces D (cycPt D x)).card = 3 := by
  rw [space_size, show size D (cycPt D x) = m from hx.card D,
    hc, Nat.mul_div_cancel _ hx.1]

theorem small_torsion (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    tor D 3 ≤ 9 := by
  let s := cycPt D x
  let t := torsion A 3
  have hle : size (spaces D s) (push s t) ≤ 3 := by
    rw [← third_index D hx hc]
    exact sz_le _ _
  have hs : size D (meet s t) ≤ 3 := by
    by_cases h3 : 3 ∣ m
    · exact Nat.le_of_eq (cyc_torsion D hx h3)
    · have hi : ∀ a, (meet s t).val a → a = 0 := by
        rintro a ⟨⟨i,rfl⟩,ha⟩
        refine zero_coprime D (show (3:Nat) • (i • x) = 0 from ha) ?_ (prime_three.coprime h3)
        rw [←NatModule.mul_nsmul, Nat.mul_comm, NatModule.mul_nsmul, hx.kill, NatModule.nsmul_zero]
      have h := sz_mono (d := D) (q := fun a => a = 0) hi
      rw [sz_one] at h
      exact Nat.le_trans h (by decide)
  change size D t ≤ 9
  rw [push_size D s t]
  exact Nat.mul_le_mul hs hle

theorem three_count (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    k D 3 = 1 ∨ k D 3 = 4 := by
  obtain ⟨y,hy⟩ := cauchy D prime_three (show 3 ∣ D.card from ⟨_,hc⟩)
  have hd : 3 ∣ tor D 3 := ord_dvd D (torsion A 3) hy.kill hy
  have he := line_count D prime_three
  have hle := small_torsion D hx hc
  omega

theorem inside_cyclic (D : Domain A) (hx : IsOrd x m) (t : Point A)
    (hle : ∀ a, t.val a → cyc x a) :
    t = meet (cycPt D x) (torsion A (size D t)) := by
  have hd : size D t ∣ m := by
    rw [← hx.card D]
    exact ⟨_,size_sub (s := t) (t := cycPt D x) D hle⟩
  apply Subtype.ext
  exact eq_of_incl (d := D) (p := t.val)
    (q := (meet (cycPt D x) (torsion A (size D t))).val)
    (fun _ ha => ⟨hle _ ha,killed D t ha⟩) (cyc_torsion D hx hd).symm

theorem image_one (D : Domain A) (s t : Point A)
    (h : size (spaces D s) (push s t) = 1) :
    ∀ a, t.val a → s.val a := by
  intro a ha
  have hk := killed (spaces D s) (push s t)
    (show (push s t).val (s.property.coset a) from ⟨a,ha,rfl⟩)
  rw [h,NatModule.one_nsmul] at hk
  exact (zero_iff s a).mp hk

theorem prime_to_three (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {d : Nat} (hd : d ∣ D.card) (h3 : ¬3 ∣ d) : k D d = 1 := by
  let s := cycPt D x
  have hm : d ∣ m := (prime_three.coprime h3).symm.dvd_of_dvd_mul_left (hc ▸ hd)
  apply sz_unique (meet s (torsion A d)) (cyc_torsion D hx hm)
  intro t ht
  have hh : size (spaces D s) (push s t) = 1 := by
    have he : size (spaces D s) (push s t) ∣ 3 := by
      rw [← third_index D hx hc]
      exact size_image_div _ _ _
    rcases prime_three.2 _ he with h|h
    · exact h
    · have hh := push_size D s t
      rw [ht,h] at hh
      exact (h3 ⟨_,hh.trans (Nat.mul_comm _ _)⟩).elim
  have eq := inside_cyclic D hx t (image_one D s t hh)
  rw [ht] at eq
  exact eq

theorem contains_fixed (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {r : Nat} {t : Point A} (ht : size D t = 3*r) :
    ∀ a, (meet (cycPt D x) (torsion A r)).val a → t.val a := by
  let s := cycPt D x
  have he : size (spaces D s) (push s t) ∣ 3 := by
    rw [← third_index D hx hc]
    exact size_image_div _ _ _
  intro a ha
  rcases prime_three.2 _ he with h|h
  · have eq := inside_cyclic D hx t (image_one D s t h)
    rw [ht] at eq
    rw [eq]
    refine ⟨ha.1,?_⟩
    change (3*r) • a = 0
    rw [NatModule.mul_nsmul,show r • a = 0 from ha.2,NatModule.nsmul_zero]
  · have hh := push_size D s t
    rw [ht,h,Nat.mul_comm _ 3] at hh
    have eq := inside_cyclic D hx (meet s t) (fun a h => h.1)
    rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hh] at eq
    have hi : (meet s t).val a := by rw [eq]; exact ha
    exact hi.2

theorem pull_push (s t : Point A) (h : ∀ a, s.val a → t.val a) :
    pull s (push s t) = t := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b,hb,e⟩
    simpa only [AddCommGroup.sub_add_cancel] using
      t.property.plus (h _ ((s.property.coset_eq_iff _ _).mp e.symm)) hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem push_pull (s : Point A) (u : Point (Space s)) : push s (pull s u) = u := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact hb
  · intro ha
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    exact ⟨b,ha,rfl⟩

theorem quotient_count (D : Domain A) (s : Point A) (d : Nat)
    (hall : ∀ t, size D t = d * size D s → ∀ a, s.val a → t.val a) :
    k D (d * size D s) = k (spaces D s) d := by
  apply match_sel _ _ (fun t u => size (spaces D s) u = d ∧ pull s u = t)
  · rintro t u ⟨hu,rfl⟩
    refine ⟨?_,hu⟩
    have e : size D (pull s u) = _ := pull_size D s u
    rw [e,hu,Nat.mul_comm]
  · intro t ht
    have h := pull_push s t (hall t ht)
    have he : size D (pull s (push s t)) = _ := pull_size D s (push s t)
    rw [h,ht,Nat.mul_comm d] at he
    refine ⟨push s t, fun u => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact push_pull _ _
    · rintro rfl
      exact ⟨(Nat.eq_of_mul_eq_mul_left (size_pos D s) he).symm,h⟩
  · intro u hu
    exact ⟨pull s u, fun _ => and_iff_right hu⟩

theorem index_three_counts (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {d : Nat} (hd : d ∣ D.card) : k D d = 1 ∨ k D d = 4 := by
  by_cases h3 : 3 ∣ d
  · obtain ⟨r,rfl⟩ := h3
    rw [hc] at hd
    have hr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    obtain ⟨a,ha⟩ := hr
    let s := meet (cycPt D x) (torsion A r)
    have hs : size D s = r := cyc_torsion D hx ⟨a,ha⟩
    have he : k D (3*r) = k (spaces D s) 3 := by
      apply Eq.trans (congrArg (fun u => k D (3*u)) hs.symm)
      apply quotient_count
      rw [hs]
      exact fun t ht => contains_fixed D hx hc ht
    rw [he]
    apply three_count (spaces D s) (x := s.property.coset x) (m := a)
    · have hpos := Nat.pos_of_dvd_of_pos ⟨r,by rw [ha,Nat.mul_comm]⟩ hx.1
      refine ⟨hpos, fun t => ?_⟩
      rw [lifted_kill]
      change cyc x (t • x) ∧ r • (t • x) = 0 ↔ a ∣ t
      rw [and_iff_right (show cyc x (t • x) from ⟨t,rfl⟩), factor_criterion hx ha]
    · apply Nat.eq_of_mul_eq_mul_left (size_pos D s)
      rw [show size D s * (spaces D s).card = D.card from (lagrange _ _ _).symm, hs,hc,ha]
      ac_rfl
  · exact Or.inl (prime_to_three D hx hc hd h3)


/-! Passage from elements of prescribed orders to concrete additive models. -/
def cyclicModel (A : Type) [IntModule A] (n : Nat) : Prop :=
  ∃ f : Fin n → A, Function.Injective f ∧ Function.Surjective f ∧
    ∀ x y : Fin n, f (x+y) = f x + f y

def productModel (A : Type) [IntModule A] (n : Nat) : Prop :=
  ∃ f : Fin 3 × Fin n → A, Function.Injective f ∧ Function.Surjective f ∧
    ∀ x y : Fin 3 × Fin n, f (x.1+y.1,x.2+y.2) = f x + f y

theorem onto_of_card (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f)
    (hc : d.card = e.card) : Function.Surjective f := by
  have he := sz_inj d e f (fun _ => True) (fun _ _ _ _ h => hi h)
  rw [sz_full, hc, ← sz_full e] at he
  have hp := eq_of_incl (d := e) (p := fun y => ∃ x, True ∧ f x = y) (q := fun _ => True)
    (fun _ _ => trivial) he.symm
  intro y
  have hy : ∃ x, True ∧ f x = y := (congrFun hp y).mpr trivial
  obtain ⟨x,_,hx⟩ := hy
  exact ⟨x,hx⟩

theorem to_cyclic (D : Domain A) (hx : IsOrd x D.card) : cyclicModel A D.card := by
  letI : NeZero D.card := ⟨Nat.ne_of_gt hx.1⟩
  let f : Fin D.card → A := fun i => i.val • x
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext (hx.injective i.isLt j.isLt e)
  exact ⟨f,hi,onto_of_card (finDom _) D f hi (fin_card _),finite_add hx.kill⟩

theorem of_cyclic {n : Nat} (hn : 0 < n) (e : cyclicModel A n) :
    ∃ x : A, IsOrd x n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨f,hi,_,hf⟩ := e
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [AddCommMonoid.zero_add] at h
    grind -abstractProof
  have hm (n' : Nat) : f (n' • (1 : Fin n)) = n' • f 1 := by
    induction n' with
    | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,h0]
    | succ i ih => rw [NatModule.add_one_nsmul,hf,ih,NatModule.add_one_nsmul]
  refine ⟨f 1,hn,fun t => ?_⟩
  rw [←hm, fin_one, ←fin_zero_iff, ←h0]
  exact ⟨fun h => hi h,congrArg f⟩

theorem of_product {n : Nat} (hn : 0 < n) (e : productModel A n) :
    ∃ x : A, IsOrd x n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨f,hi,_,hf⟩ := e
  let g : Fin n → A := fun t => f (0,t)
  have hg (x y) : g (x+y) = g x + g y := by
    simpa only [g,AddCommMonoid.zero_add] using hf (0,x) (0,y)
  have h0 : g 0 = 0 := by
    have h := hg 0 0
    rw [AddCommMonoid.zero_add] at h
    grind -abstractProof
  have hm (n' : Nat) : g (n' • (1 : Fin n)) = n' • g 1 := by
    induction n' with
    | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,h0]
    | succ i ih => rw [NatModule.add_one_nsmul,hg,ih,NatModule.add_one_nsmul]
  refine ⟨g 1,hn,fun t => ?_⟩
  rw [←hm, fin_one, ←fin_zero_iff, ←h0]
  exact ⟨fun h => congrArg Prod.snd (hi h),congrArg g⟩

theorem to_product (D : Domain A) (hx : Maximal x m)
    (hq : (spaces D (cycPt D x)).card = 3) (hd : 3 ∣ m) : productModel A m := by
  letI : NeZero m := ⟨Nat.ne_of_gt hx.1.1⟩
  let s := cycPt D x
  obtain ⟨q,hord⟩ := cauchy (spaces D s) prime_three (show 3 ∣ (spaces D s).card from ⟨1,by
    rw [show (spaces D s).card = 3 from hq]⟩)
  obtain ⟨y,hy,hmap⟩ := hx.lift D hd q hord.kill
  have hmx (i : Nat) : s.property.coset (i • x) = 0 :=
    (zero_iff s _).mpr (show cyc x (i • x) from ⟨i,rfl⟩)
  let f : Fin 3 × Fin m → A := fun a => a.1.val • y + a.2.val • x
  have hfi (a : Fin 3 × Fin m) : s.property.coset (f a) = a.1.val • q := by
    change s.property.coset (a.1.val • y) + s.property.coset (a.2.val • x) = _
    rw [hmx,AddCommMonoid.add_zero,smul_coset,show s.property.coset y = q from hmap]
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he := congrArg s.property.coset h
    rw [hfi,hfi] at he
    have hac : a = c := Fin.ext (hord.injective a.isLt c.isLt he)
    subst c
    have h' : b.val • x = d.val • x := by
      change a.val • y + b.val • x = a.val • y + d.val • x at h
      grind -abstractProof
    rw [show b = d from Fin.ext (hx.1.injective b.isLt d.isLt h')]
  have hc : (prodDomain (finDom 3) (finDom m)).card = D.card := by
    rw [product_card (finDom 3) (finDom m), fin_card, fin_card, lagrange D s (spaces D s),
      show D.sum (ind s.val) = m from hx.1.card D,show (spaces D s).card = 3 from hq,Nat.mul_comm]
  refine ⟨f,hi,onto_of_card _ _ f hi hc,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [f,finite_add hy a c,finite_add hx.1.kill b d]
  grind -abstractProof


theorem lift_local (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬2 ∣ E.card) (test : localTest E) :
    localTest D := by
  intro d hd
  rw [quotient_card D E p hz] at hd
  by_cases h2 : 2 ∣ d
  · obtain ⟨r,rfl⟩ := h2
    have hr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    rw [even_inner D E p hz ho, Nat.mul_left_comm]
    exact Nat.dvd_mul_left_of_dvd (test r hr) 2
  · have hd' := (prime_two.coprime h2).symm.dvd_of_dvd_mul_left hd
    rw [odd_inner D E p hz hz2 ho hd']
    exact test d hd'

theorem two_elements (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (ho : ¬2 ∣ E.card) : tor D 2 = 2 := by
  have h := unique_hall E (show E.card = 1*E.card by simp) (Nat.coprime_one_left _)
  have e := even_inner D E p hz ho 1
  rw [h, Nat.mul_one] at e
  rw [line_count D prime_two,e]

theorem models_of_test (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (two : tor D 2 = 2) (test : localTest D) :
    cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3)) := by
  obtain ⟨x,m,hx⟩ := exponent D
  have e := lagrange D (cycPt D x) (spaces D _)
  rw [show D.sum (ind (cycPt D x).val) = m from hx.1.card D] at e
  rcases hx.index D two test with h|⟨h3,hd⟩
  · rw [h,Nat.mul_one] at e
    left
    rw [←hn]
    exact to_cyclic D (x := x) (e.symm ▸ hx.1)
  · rw [h3] at e
    right
    refine ⟨by omega,?_⟩
    rw [show 2*n/3 = m by omega]
    exact to_product D hx h3 hd

theorem test_of_models (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (h : cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) :
    ∀ d, d ∣ D.card → k D d = 1 ∨ k D d = 4 := by
  intro d hd
  have hp := positive D 0
  rcases h with h | ⟨h9,h⟩
  · rw [←hn] at h
    obtain ⟨x,hx⟩ := of_cyclic hp h
    exact Or.inl (cyclic_count D hx hd)
  · obtain ⟨x,hx⟩ := of_product (by omega : 0 < 2*n/3) h
    exact index_three_counts D hx (by omega) hd

/-- Appendix A.1. The predicate counts all actual subgroups of the inversion
extension by their order. The two models are additive bijections from
C_(2n) or C_3 × C_(2n/3), respectively. No input on subgroup counts,
subgroup types, quotient data or classification is required. -/
theorem classification (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (hz : z ≠ 0) (hz2 : z+z=0) :
    passes (doubleDom D).card (counts D z) ↔
    (¬ 2 ∣ n) ∧ (cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) := by
  let E := baseQuotient D hz2
  let p := canonical hz2
  have he : E.card = n := by
    have hh := quotient_card D E p hz
    omega
  rw [reduction D E p hz hz2]
  constructor
  · rintro ⟨ho,test⟩
    exact ⟨he ▸ ho, models_of_test D hn (two_elements D E p hz ho)
      (lift_local D E p hz hz2 ho test)⟩
  · rintro ⟨ho,h⟩
    have ho' : ¬2 ∣ E.card := he.symm ▸ ho
    refine ⟨ho',fun d hd => ?_⟩
    have hd' := Nat.dvd_trans hd (show E.card ∣ D.card from ⟨2,by omega⟩)
    rw [← odd_inner D E p hz hz2 ho' hd]
    rcases test_of_models D hn h d hd' with h1|h4
    · rw [h1]; exact Nat.one_dvd _
    · rw [h4]; exact Nat.dvd_mul_right _ _


/-! The local counts used in the alternative Sylow calculation. -/
theorem rank_lines (D : Domain A) {p r : Nat} (hp : Prime p) (h : tor D p = p^r) :
    k D p = lines p r := by
  have he := line_count D hp
  have hp' := hp.1
  rw [h, geometric p r (by omega)] at he
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1) (Nat.add_left_cancel he.symm)

theorem tor_product (D : Domain A) (E : Domain B) (q : Nat) :
    tor (prodDomain D E) q = tor D q * tor E q := by
  unfold tor size sz
  rw [product_sum D E, ← D.mulRight]
  apply D.congr
  intro a
  rw [← E.mulLeft]
  apply E.congr
  intro b
  have e : (torsion (A × B) q).val (a,b) ↔ (torsion A q).val a ∧ (torsion B q).val b :=
    Prod.mk.injEq _ _ _ _ |>.to_iff
  by_cases h : (torsion A q).val a
  · simp [ind,e,h]
  · simp [ind,e,h]

theorem tor_cyclic {n : Nat} [NeZero n] {r : Nat} (hr : r ∣ n) :
    tor (finDom n) r = r := by
  have hx : IsOrd (1 : Fin n) n := ⟨Nat.pos_of_ne_zero (NeZero.ne n),fun i => by
    rw [fin_one, fin_zero_iff]⟩
  have he := cyc_torsion (finDom n) hx hr
  have hall := full_cyclic (finDom n) (x := (1:Fin n)) (by rw [fin_card]; exact hx)
  have heq : (fun a : Fin n => cyc 1 a ∧ r • a = 0) = (torsion (Fin n) r).val :=
    funext fun a => propext (and_iff_right (hall a))
  rw [heq] at he
  exact he

theorem count_thirteen {a b : Nat} [NeZero a] [NeZero b] (ha : 9 ∣ a) (hb : 9 ∣ b) :
    k (prodDomain (finDom a) (finDom b)) 9 = 13 := by
  let D := prodDomain (finDom a) (finDom b)
  have h3 : tor D 3 = 9 := by
    unfold D
    rw [tor_product, tor_cyclic (Nat.dvd_trans (by decide : 3 ∣ 9) ha),
      tor_cyclic (Nat.dvd_trans (by decide : 3 ∣ 9) hb)]
  have h9 : tor D 9 = 81 := by unfold D; rw [tor_product, tor_cyclic ha, tor_cyclic hb]
  have he := nine_count D h3
  change k D 9 = _
  omega

theorem count_four (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {y : A} (hy : (3:Nat) • y = 0) (ny : ¬cyc x y) {r : Nat} (hd : 3*r ∣ m) :
    k D (3*r) = 4 := by
  obtain ⟨a,ha⟩ := hd
  have hr : m = r*(3*a) := by rw [ha]; ac_rfl
  let s := meet (cycPt D x) (torsion A r)
  let Q := spaces D s
  let g := s.property.coset x
  let v := s.property.coset y
  have hs : size D s = r := cyc_torsion D hx ⟨_,hr⟩
  have he : k D (3*r) = k Q 3 := by
    apply Eq.trans (congrArg (fun u => k D (3*u)) hs.symm)
    apply quotient_count
    rw [hs]
    exact fun t ht => contains_fixed D hx hc ht
  have hg : IsOrd g (3*a) := by
    have hpos := Nat.pos_of_dvd_of_pos ⟨r,by rw [hr,Nat.mul_comm]⟩ hx.1
    refine ⟨hpos, fun t => ?_⟩
    unfold g
    rw [lifted_kill]
    change cyc x (t • x) ∧ r • (t • x) = 0 ↔ 3*a ∣ t
    rw [and_iff_right (show cyc x (t • x) from ⟨t,rfl⟩), factor_criterion hx hr]
  have hq : Q.card = 3*(3*a) := by
    apply Nat.eq_of_mul_eq_mul_left (size_pos D s)
    rw [show size D s * Q.card = D.card from (lagrange _ _ _).symm, hs,hc,hr]
    ac_rfl
  have hv : (3:Nat) • v = 0 := by
    unfold v
    rw [← smul_coset, hy]
    rfl
  have nv : ¬cyc g v := by
    rintro ⟨i,hi⟩
    apply ny
    unfold g v at hi
    rw [←smul_coset] at hi
    obtain ⟨j,hj⟩ := ((s.property.coset_eq_iff _ _).mp hi.symm).1
    exact ⟨j+i, by rw [NatModule.add_nsmul,hj]; grind -abstractProof⟩
  rw [he]
  rcases three_count Q hg hq with h1|h4
  · have ht := line_count Q prime_three
    rw [h1] at ht
    have hle := cyc_torsion Q hg (show 3 ∣ 3*a from Nat.dvd_mul_right _ _)
    have eq := eq_of_incl (d := Q) (p := fun b => cyc g b ∧ (3:Nat) • b = 0)
      (q := (torsion _ 3).val) (fun _ h => h.2) (hle.trans ht.symm)
    exact (nv (((congrFun eq v).mpr hv).1)).elim
  · exact h4

theorem prime_five : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro a ha
  have hp := Nat.pos_of_dvd_of_pos ha (by decide)
  have hl := Nat.le_of_dvd (by decide) ha
  by_cases h2 : a = 2
  · subst a
    omega
  by_cases h3 : a = 3
  · subst a
    omega
  by_cases h4 : a = 4
  · subst a
    omega
  omega

/-- The nontrivial square on C₂ × C₅² gives six order-five subgroups. -/
theorem example_hundred :
    let E := prodDomain (finDom 5) (finDom 5)
    let D := prodDomain (finDom 2) E
    let z := ((1:Fin 2),(0 : Fin 5 × Fin 5))
    z ≠ 0 ∧ z+z=0 ∧ (doubleDom D).card = 100 ∧ counts D z 5 = 6 ∧
      ¬passes (doubleDom D).card (counts D z) := by
  intro E D z
  have he : E.card = 25 := by
    unfold E
    rw [product_card (finDom 5) (finDom 5),fin_card]
  have hd : (doubleDom D).card = 100 := by
    unfold D
    rw [group_order, product_card (finDom 2) E, fin_card, he]
  have hz : z ≠ 0 := fun h => (by decide : (1:Fin 2) ≠ 0) (congrArg Prod.fst h)
  have hz2 : z + z = 0 :=
    Prod.ext (by decide : (1:Fin 2)+1=0) (AddCommMonoid.zero_add _)
  let p := TwoFactors.short (0 : Fin 5 × Fin 5) (AddCommMonoid.zero_add _)
  have h5 : k E 5 = 6 := by
    have h := line_count E prime_five
    unfold E at h
    rw [tor_product,tor_cyclic (Nat.dvd_refl 5)] at h
    unfold E
    omega
  have hc := (histogram D E p hz hz2 (by rw [he];decide)).row₁ 5 (by rw [he];decide)
  have e : counts D z 5 = 6 := hc.trans h5
  exact ⟨hz,hz2,hd,e,by rw [hd]; exact counterexample e⟩

end
end Dicyclic.OrderTypes

end
section -- FlagCount

/-! Count the possible lifts H without identifying quotient representatives. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}

theorem translate_sz (d : Domain A) (H : A → Prop) (a : A) :
    sz d (fun y => H (y-a)) = sz d H := by
  change d.sum (fun x => ind H (x-a)) = d.sum (ind H)
  simp only [AddCommGroup.sub_eq_add_neg]
  exact d.translate (ind H) (-a)

theorem fiber_size (d : Domain A) (h : Base H) (hx : dbl H x) :
    sz d (fun y => H y ∧ y+y=x) = sz d (soc H) := by
  rw [show (fun y => H y ∧ y+y=x) = fun y => soc H (y-liftOf H x) from
    funext fun _ => propext (fiber h hx),translate_sz]

theorem subgroup_size (d : Domain A) (h : Base H) :
    sz d H = sz d (soc H) * sz d (dbl H) := by
  exact uniform_fibers d d (fun y => y+y) H (dbl H) _
    (fun y hy => ⟨y,hy,rfl⟩) (fun _ hx => fiber_size d h hx)

def adjoin (S : A → Prop) (z : A) (x : A) := S x ∨ S (x-z)

theorem adjoin_base (s : Base S) (h : S (z+z)) : Base (adjoin S z) where
  zero := .inl s.zero
  plus := by
    rintro x y (hx|hx) (hy|hy)
    · exact .inl (s.plus hx hy)
    · exact .inr (by rw [show x+y-z=x+(y-z) by grind]; exact s.plus hx hy)
    · exact .inr (by rw [show x+y-z=x-z+y by grind]; exact s.plus hx hy)
    · exact .inl (by rw [show x+y=x-z+(y-z)+(z+z) by grind]; exact s.plus (s.plus hx hy) h)
  neg := by
    rintro x (hx|hx)
    · exact .inl (s.neg hx)
    · exact .inr (by rw [show -x-z= -(x-z)-(z+z) by grind]; exact s.minus (s.neg hx) h)

theorem outside (s : Base S) (hz : ¬ S z) (x : A) (hx : S x) : ¬ S (x-z) := by
  intro e
  have aux := s.minus hx e
  rw [show x-(x-z)=z by grind] at aux
  exact hz aux

theorem adjoin_size (d : Domain A) (s : Base S) (hz : ¬ S z) :
    sz d (adjoin S z) = 2 * sz d S := by
  unfold adjoin
  rw [sz_union (outside s hz),translate_sz,Nat.two_mul]

def cut (S H : A → Prop) (x : A) := H x ∧ S (x+x)

theorem cut_flag (s : Base S) (h : realization (adjoin S z) V H) :
    realization S V (cut S H) := by
  refine ⟨⟨⟨h.1.zero,by rw [show (0:A)+0=0 by grind];exact s.zero⟩,?_,?_⟩,?_,?_⟩
  · rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨h.1.plus hx hy,by rw [show x+y+(x+y)=x+x+(y+y) by grind]; exact s.plus sx sy⟩
  · rintro x ⟨hx,sx⟩
    exact ⟨h.1.neg hx,by rw [show -x + -x= -(x+x) by grind];exact s.neg sx⟩
  · funext y
    apply propext
    constructor
    · rintro ⟨x,⟨_,hs⟩,rfl⟩; exact hs
    · intro hy
      have aux : dbl H y := by rw [h.2.1]; exact .inl hy
      obtain ⟨x,hx,rfl⟩ := aux
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rw [← h.2.2]
    funext x
    apply propext
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨a,by rw [b]; exact s.zero⟩,b⟩⟩

theorem adjoin_flag (s : Base S) (hz : ¬ S z) (vz : V z) (e : x+x=z)
    (h : realization S V H) :
    realization (adjoin S z) V (adjoin H x) ∧ cut S (adjoin H x) = H := by
  have vx := vz
  rw [← h.2.2] at vx
  have hb := adjoin_base h.1 (show H (x+x) by rw [e]; exact vx.1)
  have hc : cut S (adjoin H x) = H := by
    funext a
    apply propext
    constructor
    · rintro ⟨ha,hs⟩
      rcases ha with h1|h2
      · exact h1
      · have h3 : S (a+a-z) := by
          rw [← h.2.1]
          exact ⟨_,h2,by grind⟩
        exact False.elim (outside s hz _ hs h3)
    · intro ha
      exact ⟨.inl ha,by rw [← h.2.1]; exact ⟨_,ha,rfl⟩⟩
  refine ⟨⟨hb,?_,?_⟩,hc⟩
  · funext a
    apply propext
    constructor
    · rintro ⟨y,(hy|hy),rfl⟩
      · exact .inl (by rw [← h.2.1];exact ⟨y,hy,rfl⟩)
      · exact .inr (by rw [← h.2.1];exact ⟨_,hy,by grind⟩)
    · rintro (ha|ha)
      · rw [← h.2.1] at ha
        obtain ⟨y,hy,rfl⟩ := ha
        exact ⟨_,.inl hy,rfl⟩
      · rw [← h.2.1] at ha
        obtain ⟨y,hy,ey⟩ := ha
        exact ⟨y+x,.inr (by rwa [show y+x-x=y by grind]),by grind⟩
  · rw [← h.2.2]
    funext a
    apply propext
    constructor
    · rintro ⟨ha,wa⟩
      have aux : cut S (adjoin H x) a := ⟨ha,by rw [wa];exact s.zero⟩
      rw [hc] at aux
      exact ⟨aux,wa⟩
    · exact fun ha => ⟨.inl ha.1,ha.2⟩

theorem recover (_s : Base S) (e : x+x=z) (h : realization (adjoin S z) V H)
    (hx : H x) : adjoin (cut S H) x = H := by
  funext y
  apply propext
  constructor
  · rintro (hy|hy)
    · exact hy.1
    · have aux := h.1.plus hy.1 hx
      rwa [show y-x+x=y by grind] at aux
  · intro hy
    have aux : adjoin S z (y+y) := by rw [← h.2.1];exact ⟨_,hy,rfl⟩
    rcases aux with a|b
    · exact .inl ⟨hy,a⟩
    · exact .inr ⟨h.1.minus hy hx,by rwa [show y-x+(y-x)=y+y-z by grind]⟩

def lifts (d : Domain A) (U V : A → Prop) := sz (predicates d) (realization U V)

/-- Count a subgroup and a chosen lift of z in two orders. -/
theorem lift_step (d : Domain A) (s : Base S) (hz : ¬ S z) (vz : V z)
    (ez : ∃ x, x+x=z) :
    lifts d (adjoin S z) V * sz d V = lifts d S V * sz d W := by
  let F (H : A → Prop) (x : A) := realization (adjoin S z) V H ∧ H x ∧ x+x=z
  let R (H : A → Prop) (x : A) := realization S V H ∧ x+x=z
  have eq : (predicates d).sum (fun H => sz d (F H)) =
      (predicates d).sum (fun H => sz d (R H)) := by
    unfold sz
    rw [Domain.swap,Domain.swap (predicates d)]
    apply d.congr
    intro x
    refine match_sel _ _ (p := fun H => F H x) (q := fun H => R H x)
      (fun H K => F H x ∧ cut S H = K) ?_ ?_ ?_
    · rintro H _ ⟨⟨h,hx,e⟩,rfl⟩
      exact ⟨⟨h,hx,e⟩,cut_flag s h,e⟩
    · intro H h
      exact ⟨_,fun _ => and_iff_right h⟩
    · rintro K ⟨h,e⟩
      obtain ⟨a,b⟩ := adjoin_flag s hz vz e h
      refine ⟨adjoin K x,?_⟩
      intro H
      constructor
      · rintro ⟨⟨hh,hx,_⟩,rfl⟩
        exact recover s e hh hx
      · rintro rfl
        exact ⟨⟨a,.inr (by rw [show x-x=0 by grind];exact h.1.zero),e⟩,b⟩
  unfold lifts sz
  rw [← Domain.mulRight,← Domain.mulRight]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Domain.congr
    intro H
    by_cases h : realization (adjoin S z) V H
    · have dz : dbl H z := by rw [h.2.1];exact .inr (by rw [show z-z=0 by grind];exact s.zero)
      simpa [F,ind,h,h.2.2,sz] using (fiber_size d h.1 dz).symm
    · simp [ind,F,h,sz]
      rw [show ind (fun _ : A => False) = fun _ => 0 by funext x;simp [ind]]
      simp [Domain.const]
  · apply Domain.congr
    intro H
    by_cases h : realization S V H
    · have full : Base (fun _ : A => True) := ⟨trivial,by intros; trivial,by intros; trivial⟩
      obtain ⟨y,ey⟩ := ez
      have hw : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
      simpa [R,h,ind,hw,sz] using fiber_size d full (show dbl (fun _ => True) z from ⟨y,trivial,ey⟩)
    · simp [ind,R,h,sz]
      rw [show ind (fun _ : A => False) = fun _ => 0 by funext x;simp [ind]]
      simp [Domain.const]

theorem lift_zero (d : Domain A) (v : Base V) (wv : ∀ x, V x → W x) :
    lifts d (fun x => x=0) V = 1 := by
  have he : soc V = V := funext fun x => propext
    ⟨fun h => h.1,fun h => ⟨h,wv x h⟩⟩
  apply sz_unique V
  · refine ⟨v,?_,he⟩
    funext x
    apply propext
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact wv y hy
    · rintro rfl
      exact ⟨0,v.zero,wv _ v.zero⟩
  · intro H h
    rw [← h.2.2]
    funext x
    apply propext
    refine ⟨fun hx => ⟨hx,?_⟩,fun hx => hx.1⟩
    have aux : dbl H (x+x) := ⟨x,hx,rfl⟩
    rwa [h.2.1] at aux

/-- A basis-free count. The simultaneous induction computes dim U. -/
theorem lift_power (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, W z → ∃ x, x+x=z) :
    ∃ b : Nat, sz d U = 2^b ∧ lifts d U V * (sz d V)^b = (sz d W)^b := by
  have aux (xs : List A) :
      ∃ S : A → Prop, Base S ∧ (∀ x, S x → U x) ∧ (∀ x, x ∈ xs → U x → S x) ∧
        ∃ b : Nat, sz d S = 2^b ∧ lifts d S V * (sz d V)^b = (sz d W)^b := by
    induction xs with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl;exact u.zero,
        by simp,0,?_,?_⟩
      · exact sz_one _ _
      · simp [lift_zero d v wv]
    | cons z xs ih =>
      obtain ⟨S,s,su,all,b,szs,ct⟩ := ih
      by_cases h : U z ∧ ¬ S z
      · have vz := uv _ h.1
        have wz := wv _ vz
        refine ⟨adjoin S z,adjoin_base s (by rw [wz];exact s.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact su _ hx
          · have he := u.plus (su _ hx) h.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact s.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d s h.2,szs,Nat.pow_succ,Nat.mul_comm]
        · rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm ((sz d V)^b),
            ← Nat.mul_assoc,lift_step d s h.2 vz (onto _ wz),
            Nat.mul_right_comm,ct]
      · refine ⟨S,s,su,?_,b,szs,ct⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => h ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨S,_,su,all,e⟩ := aux d.items
  rwa [show S=U from funext fun x => propext ⟨su x,all x (d.complete x)⟩] at e

theorem lift_card (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, W z → ∃ x, x+x=z) {b c r : Nat}
    (bU : sz d U = 2^b) (cV : sz d V = 2^c) (rW : sz d W = 2^r) :
    lifts d U V = 2^(b*(r-c)) := by
  obtain ⟨t,et,ct⟩ := lift_power d u v uv wv onto
  have cr : c ≤ r := by
    have e := sz_mono (d := d) wv
    rw [cV,rW] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  have e : t=b := Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_eq (et.symm.trans bU))) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq (bU.symm.trans et)))
  rw [e,cV,rW,← Nat.pow_mul,← Nat.pow_mul] at ct
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := c*b) (by decide : 0 < 2))
  rw [ct,← Nat.pow_add,show b*(r-c)+c*b=r*b by
    rw [Nat.mul_comm b,← Nat.add_mul,Nat.sub_add_cancel cr]]

omit [IntModule A] in
theorem difference_sz (d : Domain A) (sub : ∀ x, S x → U x) :
    sz d (fun x => U x ∧ ¬ S x) = sz d U - sz d S := by
  have eq : U = fun x => (U x ∧ ¬ S x) ∨ S x := by
    funext x
    apply propext
    grind
  have h := congrArg (sz d) eq
  rw [sz_union (fun _ e => e.2)] at h
  omega

def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k

def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) :=
  Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size

/-- Binary Gaussian coefficients with a prescribed common subspace. -/
theorem subspace_count (d : Domain A) {S T : A → Prop} (s : Base S)
    (t : Base T) (wt : ∀ x, T x → W x) (st : ∀ x, S x → T x)
    {n k : Nat} (kn : k ≤ n) (size : sz d T = 2^n * sz d S) :
    sz (predicates d) (subs d S T (2^k * sz d S)) = gauss n k := by
  induction k generalizing S n with
  | zero =>
    rw [gauss,Nat.pow_zero,Nat.one_mul]
    exact sz_unique S ⟨s,fun _ a => a,st,rfl⟩
      (fun _ h => (eq_of_incl h.2.1 h.2.2.2.symm).symm)
  | succ k ih =>
    obtain _|n := n
    · omega
    let p := subs d S T (2^(k+1) * sz d S)
    let R (U : A → Prop) (z : A) := p U ∧ U z ∧ ¬ S z
    have hleft : (predicates d).sum (fun U => sz d (R U)) =
        sz (predicates d) p * ((2^(k+1)-1)*sz d S) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro U
      by_cases h : p U
      · have e := difference_sz d h.2.1
        rw [h.2.2.2,← Nat.one_mul (sz d S)] at e
        simpa [R,h,ind,sz,Nat.sub_mul] using e
      · have he : ind (R U) = fun _ => 0 := by funext x;simp [ind,R,h]
        simp [he,ind,h,Domain.const]
    have hright : d.sum (fun z => sz (predicates d) (fun U => R U z)) =
        sz d (fun z => T z ∧ ¬ S z) * gauss n k := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro z
      by_cases h : T z ∧ ¬ S z
      · have b := adjoin_base s (z := z) (by rw [wt z h.1];exact s.zero)
        have bt : ∀ x, adjoin S z x → T x := by
          rintro x (hx|hx)
          · exact st x hx
          · have e := t.plus (st _ hx) h.1
            rwa [show x-z+z=x by grind] at e
        have szb := adjoin_size d s h.2
        have hs : sz d T = 2^n * sz d (adjoin S z) := by
          rw [size,szb,Nat.pow_succ,Nat.mul_assoc]
        have e := ih b bt (n := n) (by omega) hs
        have eq : (fun U => R U z) = subs d (adjoin S z) T (2^k * sz d (adjoin S z)) := by
          rw [szb,← Nat.mul_assoc,← Nat.pow_succ]
          funext U
          apply propext
          constructor
          · rintro ⟨hu,hz,_⟩
            refine ⟨hu.1,?_,hu.2.2⟩
            rintro x (hx|hx)
            · exact hu.2.1 _ hx
            · have a := hu.1.plus (hu.2.1 _ hx) hz
              rwa [show x-z+z=x by grind] at a
          · rintro ⟨hu,a,r⟩
            exact ⟨⟨hu,fun x hx => a x (.inl hx),r⟩,
              a _ (.inr (by rw [show z-z=0 by grind];exact s.zero)),h.2⟩
        rw [eq]
        simpa [ind,h,sz] using e
      · have he : ind (fun U => R U z) = fun _ => 0 := by
          funext U
          apply ite_eq_right
          exact fun a => h ⟨a.1.2.2.1 z a.2.1,a.2.2⟩
        simp [he,h,ind,Domain.const]
    have eq : (predicates d).sum (fun U => sz d (R U)) =
        d.sum (fun z => sz (predicates d) (fun U => R U z)) :=
      Domain.swap _ _ (fun U z => ind (R U) z)
    rw [hleft,hright,difference_sz d st,size,← Nat.mul_assoc] at eq
    have hp : 0 < sz d S := sz_pos _ s.zero
    have hp' : 0 < 2^(k+1)-1 := by
      have := Nat.pow_pos (n := k) (by decide : 0 < 2)
      rw [Nat.pow_succ]
      omega
    have he : sz (predicates d) p * (2^(k+1)-1) = gauss n k * (2^(n+1)-1) := by
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [eq,Nat.mul_assoc,Nat.sub_mul (2^(n+1)),Nat.one_mul,Nat.mul_comm]
    rw [gauss,Nat.add_sub_cancel,← he,Nat.mul_div_cancel _ hp']

def classAt (d : Domain A) (E : A → Prop) (b c : Nat) (H : A → Prop) :=
  Base H ∧ (∀ x, E x → H x) ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c

theorem sum_over_flags (d : Domain A) {E : A → Prop}
    (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) (b c : Nat) :
    sz (predicates d) (classAt d E b c) =
      (predicates d).sum (fun V => if subs d E W (2^c) V then
        (predicates d).sum (fun U => if subs d (fun x => x=0) V (2^b) U then
          lifts d U V else 0) else 0) := by
  unfold sz
  rw [Domain.split _ (predicates d) soc]
  apply Domain.congr
  intro V
  rw [Domain.split _ (predicates d) dbl]
  rw [show (if subs d E W (2^c) V then (predicates d).sum (fun U =>
    if subs d (fun x => x=0) V (2^b) U then lifts d U V else 0) else 0) =
    (predicates d).sum (fun U => if subs d E W (2^c) V ∧
      subs d (fun x => x=0) V (2^b) U then lifts d U V else 0) by
        by_cases hv : subs d E W (2^c) V <;> simp [hv,Domain.const]]
  apply Domain.congr
  intro U
  by_cases hv : subs d E W (2^c) V ∧ subs d (fun x => x=0) V (2^b) U
  · rw [ite_eq_left hv]
    apply Domain.congr
    intro H
    by_cases hu : dbl H = U ∧ soc H = V
    · have e : (∀ x, E x → H x) := fun x hx => (show soc H x by
        rw [hu.2]; exact hv.1.2.1 _ hx).1
      simp [ind,realization,hu.1,hu.2,classAt,hv.1.2.2.2,hv.2.2.2.2]
      simp only [and_iff_left e]
    · by_cases h : dbl H = U
      · have k : soc H ≠ V := fun a => hu ⟨h,a⟩
        simp [h,k,ind,realization]
      · simp [h,ind,realization]
  · rw [ite_eq_right hv]
    refine Eq.trans ?_ (show (predicates d).sum (fun _ => 0) = 0 by simp [Domain.const])
    apply Domain.congr
    intro H
    by_cases h : dbl H = U ∧ soc H = V
    · have hh : ¬ classAt d E b c H := by
        rintro ⟨a,e,bb,cc⟩
        apply hv
        rw [← h.1,← h.2]
        exact ⟨⟨soc_base a,fun x hx => ⟨e x hx,we x hx⟩,fun _ hx => hx.2,cc⟩,
          ⟨dbl_base a,by rintro _ rfl;exact (dbl_base a).zero,flag four a,bb⟩⟩
      simp [ind,hh]
    · simp only [ind]; grind

/-- The type count before choosing the external coset. -/
theorem flag_count (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x)
    (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z)
    {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r)
    (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) :
    sz (predicates d) (classAt d E b c) =
    gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)) := by
  have outer := subspace_count d e wbase (fun _ h => h) we
    (Nat.sub_le_sub_right cr m) (by rw [me,rw',← Nat.pow_add,Nat.sub_add_cancel (Nat.le_trans mc cr)])
  rw [me,← Nat.pow_add,Nat.sub_add_cancel mc] at outer
  rw [sum_over_flags d four we,← outer,Nat.mul_assoc]
  unfold sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro V
  by_cases hv : subs d E W (2^c) V
  · rw [ite_eq_left hv,ind,ite_eq_left hv,Nat.one_mul]
    have z : Base (fun x : A => x=0) := ⟨rfl,by grind,by grind⟩
    have inner := subspace_count d z hv.1 hv.2.2.1
      (by rintro _ rfl;exact hv.1.zero) bc (by rw [sz_one,Nat.mul_one,hv.2.2.2])
    rw [sz_one,Nat.mul_one] at inner
    rw [← inner]
    unfold sz
    rw [← Domain.mulRight]
    apply Domain.congr
    intro U
    by_cases hu : subs d (fun x => x=0) V (2^b) U
    · have a := lift_card d hu.1 hv.1 hu.2.2.1 hv.2.2.1 onto hu.2.2.2 hv.2.2.2 rw'
      simp [hu,ind,a]
    · simp [hu,ind]
  · simp [hv,ind]

theorem cardinal_square (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) : d.card = sz d W * sz d W := by
  have h : Base (fun _ : A => True) := ⟨trivial,by intros; trivial,by intros;trivial⟩
  have e : dbl (fun _ : A => True) = W := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,_,rfl⟩
      exact four y
    · intro hx
      obtain ⟨y,rfl⟩ := onto _ hx
      exact ⟨y,trivial,rfl⟩
  have f : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
  simpa only [sz_full,e,f] using subgroup_size d h

def weight (d : Domain A) (E : A → Prop) (b c : Nat) :=
  (predicates d).sum (fun H => if classAt d E b c H then d.card / sz d H else 0)

theorem flag_weight (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x)
    (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z)
    {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r)
    (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) :
    weight d E b c = gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)+2*r-b-c) := by
  rw [show b*(r-c)+2*r-b-c=b*(r-c)+(2*r-b-c) by omega,Nat.pow_add,← Nat.mul_assoc,
    ← flag_count d e we four onto me rw' bc mc cr]
  unfold weight sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro H
  by_cases h : classAt d E b c H
  · rw [ite_eq_left h,ind,ite_eq_left h,Nat.one_mul]
    change d.card / sz d H = _
    rw [subgroup_size d h.1,h.2.2.2,h.2.2.1,cardinal_square d four onto,rw',
      ← Nat.pow_add,← Nat.pow_add,show r+r=2*r-b-c+(c+b) by omega,Nat.pow_add]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))
  · simp [h,ind]

def favorable (d : Domain A) (T : A → Prop) :=
  d.sum (fun y => sz d (fun x => T ((x-y)+(x-y))))

/-- Pulling back uniform coset choices to uniform representatives gives
the exact fraction |T ∩ W|/|W|. The event is constant on the two cosets. -/
theorem double_test (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (T : A → Prop) :
    favorable d T * sz d W = d.card^2 * sz d (soc T) := by
  have h : Base (fun _ : A => True) := ⟨trivial,by intros;trivial,by intros;trivial⟩
  have a : sz d (fun x => T (x+x)) = sz d W * sz d (soc T) := by
    apply uniform_fibers d d (fun x => x+x) _ _ _ (fun x hx => ⟨hx,four x⟩)
    rintro y ⟨hy,wy⟩
    obtain ⟨x,ex⟩ := onto _ wy
    have e : (fun a => T (a+a) ∧ a+a=y) = (fun a => True ∧ a+a=y) := by
      funext a
      apply propext
      grind
    have f : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
    rw [e,← f]
    exact fiber_size d h ⟨x,trivial,ex⟩
  have aux (y : A) : sz d (fun x => T ((x-y)+(x-y))) = sz d W * sz d (soc T) :=
    (translate_sz d (fun x => T (x+x)) y).trans a
  unfold favorable
  simp only [aux,d.const,Nat.pow_two]
  rw [cardinal_square d four onto]
  grind

end
end Dicyclic.Flags

end
section -- LiftRestricted

/-! Count lifts inside an arbitrary abelian group of exponent dividing four.
It suffices that the specified double subgroup lie inside the image of doubling. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
theorem lift_power_restricted (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, U z → ∃ x, x+x=z) :
    ∃ b : Nat, sz d U = 2^b ∧ lifts d U V * (sz d V)^b = (sz d W)^b := by
  have aux (xs : List A) :
      ∃ S : A → Prop, Base S ∧ (∀ x, S x → U x) ∧ (∀ x, x ∈ xs → U x → S x) ∧
        ∃ b : Nat, sz d S = 2^b ∧ lifts d S V * (sz d V)^b = (sz d W)^b := by
    induction xs with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl;exact u.zero,
        by simp,0,?_,?_⟩
      · exact sz_one _ _
      · simp [lift_zero d v wv]
    | cons z xs ih =>
      obtain ⟨S,s,su,all,b,szs,ct⟩ := ih
      by_cases h : U z ∧ ¬ S z
      · have vz := uv _ h.1
        have wz := wv _ vz
        refine ⟨adjoin S z,adjoin_base s (by rw [wz];exact s.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact su _ hx
          · have he := u.plus (su _ hx) h.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact s.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d s h.2,szs,Nat.pow_succ,Nat.mul_comm]
        · rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm ((sz d V)^b),
            ← Nat.mul_assoc,lift_step d s h.2 vz (onto _ h.1),
            Nat.mul_right_comm,ct]
      · refine ⟨S,s,su,?_,b,szs,ct⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => h ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨S,_,su,all,e⟩ := aux d.items
  rwa [show S=U from funext fun x => propext ⟨su x,all x (d.complete x)⟩] at e

theorem lift_card_restricted (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, U z → ∃ x, x+x=z) {b c r : Nat}
    (bU : sz d U = 2^b) (cV : sz d V = 2^c) (rW : sz d W = 2^r) :
    lifts d U V = 2^(b*(r-c)) := by
  obtain ⟨t,et,ct⟩ := lift_power_restricted d u v uv wv onto
  have cr : c ≤ r := by
    have e := sz_mono (d := d) wv
    rw [cV,rW] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  have e : t=b := Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_eq (et.symm.trans bU))) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq (bU.symm.trans et)))
  rw [e,cV,rW,← Nat.pow_mul,← Nat.pow_mul] at ct
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := c*b) (by decide : 0 < 2))
  rw [ct,← Nat.pow_add,show b*(r-c)+c*b=r*b by
    rw [Nat.mul_comm b,← Nat.add_mul,Nat.sub_add_cancel cr]]


def rangeTwo (x : A) := dbl (fun _ => True) x

theorem range_base : Base (@rangeTwo A _) :=
  dbl_base ⟨trivial,fun _ _ => trivial,fun _ => trivial⟩

theorem range_le (four : ∀ x : A, W (x+x)) : ∀ x : A, rangeTwo x → W x := by
  rintro _ ⟨x,_,rfl⟩
  exact four x

theorem soc_range (d : Domain A) :
    d.card = sz d W * sz d rangeTwo := by
  have ht := subgroup_size d (H := fun _ => True)
    ⟨trivial,fun _ _ => trivial,fun _ => trivial⟩
  rw [sz_full, show soc (fun _ : A => True) = W from
    funext fun _ => propext (and_iff_right trivial)] at ht
  exact ht

theorem lifts_trivial (d : Domain A) (h : ¬ ∀ x, U x → rangeTwo x) :
    lifts d U V = 0 := by
  apply zero_all
  intro H
  apply ite_eq_right
  rintro ⟨_,rfl,_⟩
  apply h
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,trivial,rfl⟩

theorem range_count (d : Domain A) (four : ∀ x : A, W (x+x))
    {n r b c : Nat} (nn : sz d rangeTwo = 2^n) (rr : sz d W = 2^r)
    (bn : b ≤ n) (bc : b ≤ c) (cr : c ≤ r) :
    sz (predicates d) (classAt d (fun x => x=0) b c) =
    gauss n b * gauss (r-b) (c-b) * 2^(b*(r-c)) := by
  let Z := fun x : A => x=0
  have hz : Base Z := ⟨rfl,by unfold Z; grind,by unfold Z; grind⟩
  have hw : ∀ x, Z x → W x := by rintro _ rfl; exact wbase.zero
  have outer := subspace_count d hz range_base (range_le four)
    (by rintro _ rfl; exact range_base.zero) bn (by unfold Z; rw [sz_one,Nat.mul_one,nn])
  rw [show sz d Z = 1 from sz_one _ _, Nat.mul_one] at outer
  rw [sum_over_flags d four hw,← outer,Nat.mul_assoc]
  let F := fun V U => if subs d Z W (2^c) V ∧ subs d Z V (2^b) U then lifts d U V else 0
  have eq : (predicates d).sum (fun V => if subs d Z W (2^c) V then
      (predicates d).sum (fun U => if subs d Z V (2^b) U then lifts d U V else 0) else 0) =
      (predicates d).sum (fun V => (predicates d).sum (F V)) := by
    apply Domain.congr
    intro V
    by_cases h : subs d Z W (2^c) V <;> simp [F,h,Domain.const]
  rw [eq,Domain.swap]
  unfold sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro U
  by_cases hu : subs d Z rangeTwo (2^b) U
  · rw [ind,ite_eq_left hu,Nat.one_mul]
    have hv := subspace_count d hu.1 wbase (fun _ h => h)
      (fun x hx => range_le four x (hu.2.2.1 x hx))
      (Nat.sub_le_sub_right cr b)
      (by rw [hu.2.2.2,rr,← Nat.pow_add,Nat.sub_add_cancel (Nat.le_trans bc cr)])
    rw [hu.2.2.2,← Nat.pow_add,Nat.sub_add_cancel bc] at hv
    rw [← hv]
    unfold sz
    rw [← Domain.mulRight]
    apply Domain.congr
    intro V
    have he : subs d Z W (2^c) V ∧ subs d Z V (2^b) U ↔ subs d U W (2^c) V :=
      ⟨fun h => ⟨h.1.1,h.2.2.2.1,h.1.2.2⟩,
       fun h => ⟨⟨h.1,fun x hx => h.2.1 x (hu.2.1 x hx),h.2.2⟩,
         hu.1,hu.2.1,h.2.1,hu.2.2.2⟩⟩
    by_cases hv' : subs d U W (2^c) V
    · have he' := lift_card_restricted d hu.1 hv'.1 hv'.2.1 hv'.2.2.1
        (by intro z h; obtain ⟨x,_,hx⟩ := hu.2.2.1 z h; exact ⟨x,hx⟩)
        hu.2.2.2 hv'.2.2.2 rr
      simp [F,ind,he,hv',he']
    · simp [F,ind,he,hv']
  · rw [ind,ite_eq_right hu,Nat.zero_mul]
    apply zero_all
    intro V
    unfold F
    split
    next h =>
      exact lifts_trivial d (fun h' => hu ⟨h.2.1,h.2.2.1,h',h.2.2.2.2⟩)
    next => rfl

end
end Dicyclic.Flags

end
section -- CyclicLimits

/-!
Cyclic counts and uniform convergence for the inversion extension.
The quotient is given by additive coordinates. Its two-torsion and the
two possible orders of the kernel are counted inside the proof.
-/
namespace Dicyclic.CyclicLimits

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section

variable {A B : Type} [IntModule A] [IntModule B] {z : A}

theorem twice (a : A) : (2 : Nat) • a = a+a := by
  rw [show (2 : Nat)=1+1 from rfl, NatModule.add_nsmul, NatModule.one_nsmul]

def ExpFour (A : Type) [IntModule A] := ∀ a : A, (4 : Nat) • a = 0

theorem span_eq (D : Domain A) (x : A) : cyc x = span x := by
  funext y
  apply propext
  constructor
  · rintro ⟨k,rfl⟩ U hU hx
    exact hU.nat_mem k hx
  · exact fun h => h _ (cycPt D x).property (self_cyc x)

def gen (D : Domain A) (z x : A) : CyclicPoint z :=
  ⟨cycPt D x, (inner_cyclic_iff z).mpr ⟨x,span_eq D x⟩⟩

theorem gen_surj (D : Domain A) (z : A) : Function.Surjective (gen D z) := by
  intro u
  obtain ⟨x,hx⟩ := (inner_cyclic_iff z).mp u.property
  exact ⟨x, Subtype.ext (Subtype.ext ((span_eq D x).trans hx.symm))⟩

theorem gen_twice (D : Domain A) (z x : A) (h : ExpFour A) :
    gen D z x ≠ gen D z (x+x) ∨ x = 0 := by
  by_cases he : gen D z x = gen D z (x+x)
  · right
    have hh := congrArg (fun u : CyclicPoint z => u.val.val) he
    change cyc x = cyc (x+x) at hh
    obtain ⟨i,hi⟩ := show cyc (x+x) x by rw [← hh]; exact self_cyc x
    have hk : (2:Nat) • (x+x) = 0 := by
      rw [← twice, ← NatModule.mul_nsmul]
      exact h x
    rw [← period_reduce hk] at hi
    rcases (show i%2=0 ∨ i%2=1 by omega) with h0|h1
    · rw [h0, NatModule.zero_nsmul] at hi
      exact hi.symm
    · rw [h1, NatModule.one_nsmul] at hi
      grind
  · exact .inl he

theorem gen_iff (D : Domain A) (z x y : A) (h : ExpFour A) :
    gen D z x = gen D z y ↔ y=x ∨ y= -x := by
  constructor
  · intro he
    have hh := congrArg (fun u : CyclicPoint z => u.val.val) he
    change cyc x = cyc y at hh
    obtain ⟨i,hi⟩ := show cyc x y by rw [hh]; exact self_cyc y
    rw [← period_reduce (h x)] at hi
    rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=2+1 by omega) with h0|h1|h2|h3
    · rw [h0, NatModule.zero_nsmul] at hi
      subst y
      obtain ⟨j,hj⟩ := show cyc 0 x by rw [← hh]; exact self_cyc x
      rw [NatModule.nsmul_zero] at hj
      exact .inl hj
    · rw [h1, NatModule.one_nsmul] at hi
      exact .inl hi.symm
    · rw [h2, twice] at hi
      subst y
      have := gen_twice D z x h
      grind
    · rw [h3, NatModule.add_one_nsmul, twice] at hi
      have hf := h x
      rw [show (4 : Nat)=2+2 from rfl, NatModule.add_nsmul, twice] at hf
      grind
  · rintro (rfl | rfl)
    · rfl
    apply Subtype.ext
    apply Subtype.ext
    change cyc x = cyc (-x)
    rw [span_eq D, span_eq D]
    funext y
    exact propext ⟨fun h U hU hx => h _ hU (by have hh := hU.neg hx; rwa [show - -x = x by grind] at hh),
      fun h U hU hx => h _ hU (hU.neg hx)⟩


/-- Each generator is given weight one, plus one for each self-inverse generator. -/
theorem cyclic_size (D : Domain A) (z : A) (h : ExpFour A) :
    2 * (cyclicInternal D z).card = D.card + tor D 2 := by
  let w := fun x : A => 1 + ind (torsion A 2).val x
  have hw : D.sum w = D.card + tor D 2 :=
    D.add (fun _ => 1) (ind (torsion A 2).val)
  rw [← hw, D.split (cyclicInternal D z) (gen D z), Nat.mul_comm, ← Domain.const]
  apply Domain.congr
  intro s
  obtain ⟨x,rfl⟩ := gen_surj D z s
  have hc : ∀ y, gen D z y = gen D z x ↔ x=y ∨ -x=y := by
    intro y
    rw [eq_comm, gen_iff D z x y h]
    grind
  have he : D.sum (fun y => if gen D z y = gen D z x then w y else 0) =
      D.sum (fun y => (if x=y then 1 else 0) + (if -x=y then 1 else 0)) := by
    apply D.congr
    intro y
    change (if gen D z y = gen D z x then 1 + (if (2:Nat) • y = 0 then 1 else 0) else 0) = _
    rw [twice]
    simp only [hc]
    have h0 : y+y=0 ↔ -y=y := by grind
    have h1 : -x=y ↔ x= -y := by grind
    simp only [h0,h1]
    grind
  rw [he, D.add, D.single x (fun _ => 1), D.single (-x) (fun _ => 1)]

theorem card_of_bij {X Y : Type} (D : Domain X) (E : Domain Y)
    (f : X → Y) (hi : Function.Injective f) (hs : Function.Surjective f) :
    D.card = E.card := by
  rw [← sz_full D, sz_inj D E f _ (fun _ _ _ _ he => hi he), ← sz_full E]
  congr 1
  funext y
  obtain ⟨x,rfl⟩ := hs y
  exact propext ⟨fun _ => trivial, fun _ => ⟨x,trivial,rfl⟩⟩

theorem inj_proj (p : Projection z B) (hz : z=0) : Function.Injective p.map := by
  intro x y he
  have h := p.kernel (x-y)
  rw [p.map_minus] at h
  unfold squareSpan at h
  grind

theorem kernel_size (D : Domain A) (E : Domain B) (p : Projection z B) :
    D.card = (if z=0 then 1 else 2) * E.card ∧
    tor D 2 ≤ (if z=0 then 1 else 2) * tor E 2 := by
  have h : ∀ x, (torsion A 2).val x → (torsion B 2).val (p.map x) := by
    intro x hx
    change (2:Nat) • p.map x = 0
    rw [← map_smul, show (2:Nat) • x = 0 from hx, p.map_zero]
  split
  next hz =>
    rw [Nat.one_mul, Nat.one_mul]
    refine ⟨card_of_bij D E p.map (inj_proj p hz) p.surj,?_⟩
    unfold tor size
    rw [sz_inj D E p.map _ (fun _ _ _ _ he => inj_proj p hz he)]
    apply sz_mono
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  next hz =>
    refine ⟨quotient_card D E p hz,?_⟩
    unfold tor size
    rw [← pre_card D E p hz]
    exact sz_mono h


theorem tor_bij (D : Domain A) (E : Domain B) (f : A → B)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (ha : ∀ a b, f (a+b) = f a + f b) : tor D 2 = tor E 2 := by
  unfold tor size
  rw [sz_inj D E f _ (fun _ _ _ _ he => hi he)]
  congr 1
  funext y
  obtain ⟨x,rfl⟩ := hs y
  have h0 : f 0 = 0 := by
    have hh := ha 0 0
    rw [AddCommMonoid.zero_add] at hh
    grind
  have ht : ∀ x, (torsion A 2).val x ↔ (torsion B 2).val (f x) := by
    intro x
    change (2:Nat) • x = 0 ↔ (2:Nat) • f x = 0
    rw [twice,twice,← ha, ← h0]
    exact ⟨congrArg f, fun h => hi h⟩
  apply propext
  constructor
  · rintro ⟨a,ha,he⟩
    rw [← he]
    exact (ht a).mp ha
  · exact fun h => ⟨x,(ht x).mpr h,rfl⟩

variable {j n m : Nat}
def consFin (x : A × (Fin j → A)) : Fin (j+1) → A := Fin.cases x.1 x.2

omit [IntModule A] in
theorem cons_inj : Function.Injective (consFin (A := A) (j := j)) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := fun i : Fin j => congrFun h i.succ
  simp only [consFin,Fin.cases_zero,Fin.cases_succ] at h0 h1
  exact Prod.ext h0 (funext h1)

omit [IntModule A] in
theorem cons_surj : Function.Surjective (consFin (A := A) (j := j)) := by
  intro f
  refine ⟨(f 0,fun i => f i.succ),?_⟩
  funext i
  cases i using Fin.cases <;> simp [consFin]

theorem cons_add (x y : A × (Fin j → A)) :
    consFin (x+y) = consFin x + consFin y := by
  funext i
  change consFin (x+y) i = consFin x i + consFin y i
  cases i using Fin.cases <;> simp only [consFin,Fin.cases_zero,Fin.cases_succ] <;> rfl

def vectors (D : Domain A) : (j : Nat) → Domain (Fin j → A)
  | 0 => ⟨[0], by simp, fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | j+1 => ontoDomain (prodDomain D (vectors D j)) consFin cons_surj

theorem vectors_card (D : Domain A) (j : Nat) :
    (vectors D j).card = D.card ^ j ∧ tor (vectors D j) 2 = tor D 2 ^ j := by
  induction j with
  | zero =>
    have h0 : (vectors D 0).card = 1 := by rw [card_eq_length]; rfl
    have h1 : 0 < tor (vectors D 0) 2 := size_pos _ _
    have h2 : tor (vectors D 0) 2 ≤ (vectors D 0).card := sz_le _ _
    rw [Nat.pow_zero,Nat.pow_zero]
    omega
  | succ j ih =>
    have h0 := card_of_bij (prodDomain D (vectors D j)) (vectors D (j+1)) consFin
      cons_inj cons_surj
    have h1 := tor_bij (prodDomain D (vectors D j)) (vectors D (j+1)) consFin
      cons_inj cons_surj cons_add
    rw [← h0, ← h1, product_card D (vectors D j), tor_product, ih.1, ih.2, Nat.pow_succ,
      Nat.pow_succ, Nat.mul_comm D.card, Nat.mul_comm (tor D 2)]
    exact ⟨rfl,rfl⟩

abbrev Coordinates (n m : Nat) := (Fin n → Fin 4) × (Fin m → Fin 2)

def OfType (B : Type) [IntModule B] (n m : Nat) :=
  ∃ f : Coordinates n m → B, Function.Injective f ∧ Function.Surjective f ∧
    ∀ a b, f (a+b) = f a + f b

theorem type_sizes (E : Domain B) (hb : OfType B n m) :
    tor E 2 = 2^(n+m) ∧ E.card = 2^n * tor E 2 := by
  let D := vectors (finDom 4) n
  let H := vectors (finDom 2) m
  obtain ⟨f,hi,hs,ha⟩ := hb
  have h0 := vectors_card (finDom 4) n
  have h1 := vectors_card (finDom 2) m
  have ht4 : tor (finDom 4) 2 = 2 := tor_cyclic (by decide)
  have ht2 : tor (finDom 2) 2 = 2 := tor_cyclic (by decide)
  rw [fin_card, ht4] at h0
  rw [fin_card,ht2] at h1
  rw [← card_of_bij (prodDomain D H) E f hi hs, ← tor_bij (prodDomain D H) E f hi hs ha,
    product_card D H, tor_product]
  unfold D H
  rw [h0.1,h0.2,h1.1,h1.2,Nat.pow_add, show (4:Nat) = 2*2 from rfl, Nat.mul_pow,
    Nat.mul_assoc]
  exact ⟨rfl,rfl⟩


/-- The selected family enumerates the cyclic subgroups by the intrinsic
inner selection and the quotient parametrization of cyclic outside subgroups. -/
def family (D : Domain A) (E : Domain B) (p : Projection z B) :=
  combined (inside (cyclicInternal D z)) (cyclicExt p E)

def degree (D : Domain A) (E : Domain B) (p : Projection z B) : Rat :=
  (pairs z (family D E p) : Rat) / ((family D E p (fun _ => 1))^2 : Nat)

theorem pair_identity (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z+z=0) :
    let s := family D E p (fun _ => 1)
    s = (cyclicInternal D z).card + E.card ∧
    pairs z (family D E p) + E.card^2 = s^2 + E.card * tor E 2 := by
  have h := cyclic_count p hz (cyclicInternal D z) E
  refine ⟨h.1,?_⟩
  have ht : E.sum Model.doubleZero = tor E 2 := by
    apply E.congr
    intro x
    change (if x+x=0 then 1 else 0) = (if (2:Nat) • x=0 then 1 else 0)
    simp [twice]
  unfold family
  rw [h.1,h.2,ht]
  grind

theorem error_count {b t u s p q g d : Nat} (hq : q^2 = d+4) (h8 : 8 ≤ q^2)
    (hb : b = g*u) (ht : t ≤ 2*u) (hs : 2*s=q*b+t) (hbs : b ≤ s)
    (hp : p+b^2=s^2+b*u) :
    d*s^2 ≤ q^2*p ∧ g * (q^2*p) ≤ g * (d*s^2) + 2*(q^2*s^2) := by
  have he : q^2*p = d*s^2 + (t*(2*s+q*b) + q^2*(b*u)) := by
    have hh := congrArg (fun n : Nat => n^2) hs
    grind
  have h1 := Nat.mul_le_mul ht (show 2*s+q*b ≤ 4*s by omega)
  have h2 := Nat.mul_le_mul_right (s*u) h8
  have h3 := Nat.mul_le_mul_left (q^2) (Nat.mul_le_mul_right u hbs)
  have h4 : t*(2*s+q*b) + q^2*(b*u) ≤ 2*q^2*(s*u) := by
    rw [show 2*u*(4*s) = 8*(s*u) by grind] at h1
    rw [Nat.mul_assoc 2]
    omega
  have h5 := Nat.mul_le_mul_left g h4
  have h6 := Nat.mul_le_mul_left (2*q^2*s) hbs
  rw [show g*(2*q^2*(s*u)) = (2*q^2*s)*b by rw [hb]; grind] at h5
  rw [show 2*q^2*s*s = 2*(q^2*s^2) by grind] at h6
  rw [he, Nat.mul_add g]
  omega


theorem ratio_error {r d p s g : Nat} (hr : 0 < r) (hs : 0 < s)
    (h : d*s ≤ r*p ∧ g * (r*p) ≤ g * (d*s) + 2*(r*s)) :
    (d:Rat) / r ≤ (p:Rat) / s ∧
    (g:Rat) * ((p:Rat) / s - (d:Rat) / r) ≤ 2 := by
  have hs' : 0 < (s : Rat) := Rat.natCast_pos.mpr hs
  have hr' : 0 < (r : Rat) := Rat.natCast_pos.mpr hr
  have h1 := Rat.natCast_le_natCast.mpr h.1
  have h2 := Rat.natCast_le_natCast.mpr h.2
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at h1 h2
  have h3 := Rat.div_mul_cancel (a := (p:Rat)) (show (s:Rat) ≠ 0 by grind)
  have h4 := Rat.div_mul_cancel (a := (d:Rat)) (show (r:Rat) ≠ 0 by grind)
  have e1 : (p:Rat) / s * ((s:Rat)*r) = (r:Rat)*p := by rw [← Rat.mul_assoc,h3,Rat.mul_comm]
  have e2 : (d:Rat) / r * ((s:Rat)*r) = (d:Rat)*s := by rw [Rat.mul_comm (s:Rat), ← Rat.mul_assoc,h4]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hs' hr')
  · rw [e1,e2]; exact h1
  · have sub_mul (x y z : Rat) : (x-y)*z = x*z-y*z := by grind
    rw [Rat.mul_assoc,sub_mul,e1,e2]
    clear h3 h4 e1 e2
    grind

def target (z : A) : Rat := if z=0 then 5/9 else 3/4

theorem uniform_bound (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z+z=0) (h : ExpFour A) (hb : OfType B n m) :
    target z ≤ degree D E p ∧
    (2:Rat)^n * (degree D E p - target z) ≤ 2 := by
  let s := family D E p (fun _ => 1)
  have hs := (pair_identity D E p hz).1
  have hbs : E.card ≤ s := by unfold s; rw [hs]; omega
  have hspos : 0 < s := Nat.lt_of_lt_of_le (by rw [← sz_full]; exact sz_pos 0 trivial) hbs
  have hs2 := Nat.mul_pos hspos hspos
  rw [← Nat.pow_two] at hs2
  have ht := (type_sizes E hb).2
  have hk := kernel_size D E p
  have hc := cyclic_size D z h
  have hp := (pair_identity D E p hz).2
  change pairs z (family D E p) + E.card^2 = s^2 + E.card * tor E 2 at hp
  change s = _ at hs
  have hn : (2:Rat)^n = ((2^n : Nat) : Rat) := by rw [Rat.natCast_pow, Rat.natCast_ofNat]
  rw [hn]
  unfold degree target
  split
  next hz0 =>
    rw [ite_eq_left hz0] at hk
    have h0 := error_count (q := 3) (d := 5) (t := tor D 2) rfl (by decide)
      ht (by omega) (by omega) hbs hp
    have h1 := ratio_error (by decide : 0 < (3:Nat)^2) hs2 h0
    rw [show ((5:Nat):Rat) / ↑((3:Nat)^2) = 5/9 by decide +kernel] at h1
    exact h1
  next hzn =>
    rw [ite_eq_right hzn] at hk
    have h0 := error_count (q := 4) (d := 12) (t := tor D 2) rfl (by decide)
      ht (by omega) (by omega) hbs hp
    have h1 := ratio_error (by decide : 0 < (4:Nat)^2) hs2 h0
    rw [show ((12:Nat):Rat) / ↑((4:Nat)^2) = 3/4 by decide +kernel] at h1
    exact h1

theorem uniform_limit (ε : Rat) (hε : 0 < ε) :
    ∃ N : Nat, ∀ n m : Nat, N ≤ n →
      ∀ {A B : Type} [IntModule A] [IntModule B] {z : A}
        (D : Domain A) (E : Domain B) (p : Projection z B),
        z+z=0 → ExpFour A → OfType B n m →
        target z ≤ degree D E p ∧ degree D E p < target z + ε := by
  let N := (2/ε).floor.toNat
  refine ⟨N,fun n m hn A B _ _ z D E p hz h hb => ?_⟩
  obtain ⟨hl,hu⟩ := uniform_bound D E p hz h hb
  have h1 : ((2/ε).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold N at hn
    omega
  have h2 := Rat.lt_floor_add_one (2/ε)
  have h3 := Rat.natCast_le_natCast.mpr (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat,Rat.natCast_ofNat] at h3
  have h4 := (Rat.div_lt_iff hε).mp (show 2/ε < (2:Rat)^n by grind)
  refine ⟨hl, Rat.lt_of_mul_lt_mul_left (c := (2:Rat)^n) ?_ (by grind)⟩
  grind

end
end Dicyclic.CyclicLimits

end
section -- InternalBounds

/-!
Explicit constants for the internal contribution. The argument counts
subgroups in the original base and in the quotient by their two actual
dimensions. All bounds here are integral, including the half-rank rate.
-/
namespace Dicyclic.InternalBounds

open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section

variable {n m r b c : Nat}

theorem lower_gauss (h : b ≤ n) : 2^(b*(n-b)) ≤ gauss n b := by
  induction b generalizing n with
  | zero => simp [gauss]
  | succ b ih =>
    obtain _|n := n
    · omega
    have hb : b ≤ n := by omega
    have hu : 1 < 2^(b+1) := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    rw [gauss,Nat.add_sub_cancel,Nat.add_sub_add_right,Nat.add_mul,Nat.one_mul,Nat.pow_add,
      Nat.le_div_iff_mul_le (by omega),Nat.mul_assoc]
    apply Nat.mul_le_mul (ih hb)
    have he : 2^(n-b)*2^(b+1)=2^(n+1) := by rw [← Nat.pow_add,show n-b+(b+1)=n+1 by omega]
    have hp := Nat.two_pow_pos (n-b)
    rw [Nat.mul_sub,Nat.mul_one,he]
    omega

theorem upper_step {x y t q a : Nat} (ht : 1 ≤ t)
    (hx : x*t ≤ 4*(t-1)*a) (hy : y*(2*t-1) ≤ x*(2*t*q)) :
    y*(2*t) ≤ 4*(2*t-1)*(a*q) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*t-1 by omega)
  have h1 := Nat.mul_le_mul_right (2*t) hy
  have h2 := Nat.mul_le_mul_right (4*t*q) hx
  have h3 : (t-1)*(4*t) ≤ (2*t-1)*(2*t-1) := by
    obtain _|t := t
    · omega
    rw [show 2*(t+1)-1=2*t+1 by omega,Nat.add_sub_cancel]
    grind
  have h4 := Nat.mul_le_mul_left (4*a*q) h3
  rw [show y*(2*t)*(2*t-1)=y*(2*t-1)*(2*t) by grind]
  rw [show x*(2*t*q)*(2*t)=x*t*(4*t*q) by grind] at h1
  rw [show 4*(t-1)*a*(4*t*q) = 4*a*q*((t-1)*(4*t)) by grind] at h2
  rw [show 4*(2*t-1)*(a*q)*(2*t-1)=4*a*q*((2*t-1)*(2*t-1)) by grind]
  exact Nat.le_trans h1 (Nat.le_trans h2 h4)

theorem upper_pos (h : b+1 ≤ n) :
    gauss n (b+1)*2^(b+1) ≤ 4*(2^(b+1)-1)*2^((b+1)*(n-(b+1))) := by
  induction b generalizing n with
  | zero =>
    obtain _|n := n
    · omega
    simp [gauss,Nat.pow_succ]
    omega
  | succ b ih =>
    obtain _|n := n
    · omega
    have hb : b+1 ≤ n := by omega
    have hh := ih hb
    have he : 2*2^(b+1)*2^(n-(b+1)) = 2^(n+1) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hb, Nat.mul_comm, Nat.pow_succ]
    rw [Nat.add_sub_add_right, Nat.add_mul, Nat.one_mul, Nat.pow_add 2 ((b+1)*_),
      Nat.pow_succ 2 (b+1), Nat.mul_comm _ 2]
    apply upper_step (Nat.two_pow_pos _) hh
    rw [he, gauss,Nat.add_sub_cancel,Nat.mul_comm 2 (2^(b+1)), ← Nat.pow_succ]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem upper_gauss (h : b ≤ n) : gauss n b ≤ 4*2^(b*(n-b)) := by
  obtain _|b := b
  · simp [gauss]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (b+1))
  apply Nat.le_trans (upper_pos h)
  rw [Nat.mul_right_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)


def totalTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => totalTo f n + f (n+1)

theorem total_head (f : Nat → Nat) (n : Nat) :
    totalTo f (n+1) = f 0 + totalTo (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [totalTo, ih, totalTo, Nat.add_assoc]

theorem total_mul (f : Nat → Nat) (k n : Nat) :
    totalTo (fun i => k*f i) n = k * totalTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [totalTo,ih,totalTo,Nat.mul_add]

theorem total_le {f g : Nat → Nat} (h : ∀ i, i ≤ n → f i ≤ g i) :
    totalTo f n ≤ totalTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [totalTo,totalTo]
    exact Nat.add_le_add (ih fun i hi => h _ (by omega)) (h _ (by omega))

theorem total_eq {f g : Nat → Nat} (h : ∀ i, i ≤ n → f i = g i) :
    totalTo f n = totalTo g n :=
  Nat.le_antisymm (total_le fun i hi => Nat.le_of_eq (h i hi))
    (total_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem total_term (f : Nat → Nat) (h : b ≤ n) :
    f b ≤ totalTo f n := by
  induction n with
  | zero => rw [show b=0 by omega,totalTo]; omega
  | succ n ih =>
    rw [totalTo]
    by_cases he : b=n+1
    · rw [he]; omega
    · have := ih (by omega); omega

theorem total_zero {f : Nat → Nat} (h : ∀ i, i ≤ n → f i = 0) :
    totalTo f n = 0 := by
  induction n with
  | zero => exact h _ (by omega)
  | succ n ih => rw [totalTo, ih (fun i hi => h i (by omega)), h _ (by omega)]

theorem total_single (f : Nat → Nat) (h : b ≤ n) :
    totalTo (fun i => if i=b then f i else 0) n = f b := by
  induction n with
  | zero => simp [totalTo,show b=0 by omega]
  | succ n ih =>
    rw [totalTo]
    by_cases he : b=n+1
    · rw [total_zero (fun i hi => ite_eq_right (by omega)), he]
      simp
    · rw [ih (by omega), ite_eq_right (by omega), Nat.add_zero]

theorem total_sum {X : Type} (d : Domain X) (f : X → Nat → Nat) (n : Nat) :
    totalTo (fun i => d.sum fun x => f x i) n = d.sum fun x => totalTo (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [totalTo,ih,← d.add]
    rfl

def center (n : Nat) := n^2/4
def arc (n i : Nat) := 2^(i*(n-i))

theorem center_peak (n : Nat) : center n = (n/2)*(n-n/2) := by
  unfold center
  generalize h : n / 2 = k
  rcases (show n=2*k ∨ n=2*k+1 by omega) with he|he
  · rw [he,show 2*k-k=k by omega,show (2*k)^2 = (k*k)*4 by grind,Nat.mul_div_cancel _ (by decide)]
  · rw [he,show 2*k+1-k=k+1 by omega,show (2*k+1)^2 = 1+4*(k*(k+1)) by grind,
      Nat.add_mul_div_left _ _ (by decide),show 1/4=0 from rfl,Nat.zero_add]

theorem center_step (n : Nat) : center (n+1) = center n + (n+1)/2 := by
  rw [center_peak,center_peak]
  generalize h : n / 2 = k
  rcases (show n=2*k ∨ n=2*k+1 by omega) with he|he
  · rw [show (n+1)/2=k by omega,show n-k=k by omega,show n+1-k=k+1 by omega]
    grind
  · rw [show (n+1)/2=k+1 by omega,show n-k=k+1 by omega,show n+1-(k+1)=k+1 by omega]
    grind

theorem arc_step (n : Nat) :
    totalTo (arc (n+2)) (n+2) = 2 + 2^(n+1) * totalTo (arc n) n := by
  rw [totalTo,total_head]
  have he : totalTo (fun i => arc (n+2) (i+1)) n =
      totalTo (fun i => 2^(n+1) * arc n i) n := by
    apply total_eq
    intro i hi
    unfold arc
    rw [← Nat.pow_add,show n+2-(i+1)=n-i+1 by omega]
    congr 1
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  rw [he,total_mul]
  simp [arc]
  omega

theorem arc_bound (n : Nat) : totalTo (arc n) n + 2 ≤ 4 * 2^center n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain _|(_|n) := n
    · decide +kernel
    · decide +kernel
    have h := ih n (by omega)
    have hc : center (n+2) = center n + (n+1) := by rw [center_step,center_step n];omega
    rw [arc_step,hc,Nat.pow_add 2 (center n)]
    have h1 := Nat.mul_le_mul_left (2^(n+1)) h
    have h2 : 2 ≤ 2^(n+1) := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    rw [Nat.mul_add,show 2^(n+1)*(4*2^center n) = 4*(2^center n*2^(n+1)) by grind] at h1
    omega


variable {A B : Type} [IntModule A] [IntModule B]

structure Ranks (d : Domain A) (r n : Nat) : Prop where
  four : ∀ x : A, W (x+x)
  first : sz d W = 2^r
  second : sz d rangeTwo = 2^n

variable {d : Domain A}

theorem Ranks.le (h : Ranks d r n) : n ≤ r := by
  have ht := sz_mono (d := d) (range_le h.four)
  rw [h.first,h.second] at ht
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht

theorem Ranks.card (h : Ranks d r n) : d.card = 2^(r+n) := by
  rw [soc_range d,h.first,h.second,Nat.pow_add]

theorem dim_exists {H U : A → Prop} (d : Domain A) (h : Base H) (u : Base U)
    (incl : ∀ x, H x → U x) (hu : sz d U = 2^n) : ∃ b, b ≤ n ∧ sz d H = 2^b := by
  have hd : sz d H ∣ 2^n := by
    rw [← hu]
    exact ⟨_,size_sub d (s:=⟨_,h⟩) (t:=⟨_,u⟩) incl⟩
  obtain ⟨b,l,he,hl⟩ := two_part (sz_pos (d:=d) _ h.zero)
  have hl' : l ∣ 2^n := Nat.dvd_trans (by rw [he]; exact Nat.dvd_mul_left _ _) hd
  have hl1 := ((prime_two.coprime hl).symm.pow_right n).eq_one_of_dvd hl'
  rw [hl1,Nat.mul_one] at he
  have hb := sz_mono (d:=d) incl
  rw [hu,he] at hb
  exact ⟨b,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb,he⟩

theorem Ranks.dimensions (h : Ranks d r n) {H : A → Prop} (u : Base H) :
    ∃ b c, b ≤ n ∧ c ≤ r ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c := by
  obtain ⟨b,bn,hb⟩ := dim_exists d (dbl_base u) range_base
    (fun x hx => by obtain ⟨y,_,hy⟩ := hx; exact ⟨y,trivial,hy⟩) h.second
  obtain ⟨c,cr,hc⟩ := dim_exists d (soc_base u) wbase
    (fun _ hx => hx.2) h.first
  exact ⟨b,c,bn,cr,hb,hc⟩

def mass (k : Nat) (d : Domain A) :=
  (predicates d).sum (fun H => if Base H then (d.card / sz d H)^k else 0)

def cell (k : Nat) (d : Domain A) (b c : Nat) :=
  (predicates d).sum (fun H =>
    if classAt d (fun x => x=0) b c H then (d.card / sz d H)^k else 0)

theorem pow_inj {b c : Nat} : 2^b = 2^c ↔ b=c := by
  constructor
  · intro he
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq he))
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq he.symm))
  · rintro rfl; rfl

theorem Ranks.partition (h : Ranks d r n) (k : Nat) :
    mass k d = totalTo (fun b => totalTo (cell k d b) r) n := by
  unfold mass cell
  simp only [total_sum]
  apply Domain.congr
  intro H
  by_cases u : Base H
  · obtain ⟨b,c,bn,cr,hb,hc⟩ := h.dimensions u
    have hc' (i j : Nat) : classAt d (fun x => x=0) i j H ↔ j=c ∧ i=b := by
      have h0 : ∀ x, x = 0 → H x := by rintro _ rfl; exact u.zero
      simp only [classAt,u,hb,hc,pow_inj]
      grind
    rw [ite_eq_left u]
    have ite_and (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] (a : Nat) :
        (if p ∧ q then a else 0) = if p then (if q then a else 0) else 0 := by split <;> grind
    simp only [hc',ite_and]
    have hs (i : Nat) :
        totalTo (fun j => if j=c then (if i=b then (d.card / sz d H)^k else 0) else 0) r =
        (if i=b then (d.card / sz d H)^k else 0) :=
      total_single (fun _ => if i=b then (d.card / sz d H)^k else 0) cr
    simp only [hs]
    exact (total_single (fun _ => (d.card / sz d H)^k) bn).symm
  · rw [ite_eq_right u]
    symm
    exact total_zero fun _ _ => total_zero fun _ _ => ite_eq_right fun hh => u hh.1

theorem Ranks.cell_value (h : Ranks d r n) (k : Nat)
    (bn : b ≤ n) (bc : b ≤ c) (cr : c ≤ r) :
    cell k d b c =
      gauss n b * gauss (r-b) (c-b) * 2^(b*(r-c) + k*((n-b)+(r-c))) := by
  rw [Nat.pow_add 2 (b*(r-c)),← Nat.mul_assoc,← range_count d h.four h.second h.first bn bc cr]
  unfold cell sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro H
  by_cases hH : classAt d (fun x => x=0) b c H
  · rw [ite_eq_left hH,ind,ite_eq_left hH,Nat.one_mul]
    change (d.card / sz d H)^k = _
    rw [subgroup_size d hH.1,hH.2.2.2,hH.2.2.1,h.card,← Nat.pow_add,
      show r+n=(n-b+(r-c))+(c+b) by omega,Nat.pow_add 2 (n-b+(r-c)),
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), ← Nat.pow_mul,Nat.mul_comm]
  · simp [hH,ind]

theorem Ranks.cell_vanish (h : Ranks d r n) (k : Nat) (cb : c < b) :
    cell k d b c = 0 := by
  apply zero_all
  intro H
  apply ite_eq_right
  intro hH
  have he := sz_mono (d:=d) (Flags.flag h.four hH.1)
  rw [hH.2.2.1,hH.2.2.2] at he
  exact Nat.not_le_of_lt cb ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp he)


def bump (k n i : Nat) := 2^((i+k)*(n-i))

theorem cell_exponent (k : Nat) (bc : b ≤ c) (cr : c ≤ r) (n : Nat) :
    2^(b*(n-b)) * 2^((c-b)*((r-b)-(c-b))) * 2^(b*(r-c) + k*((n-b)+(r-c))) =
    bump k n b * bump k r c := by
  unfold bump
  rw [show r-b-(c-b)=r-c by omega,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  have hx := congrArg (fun t => t*(r-c)) (Nat.sub_add_cancel bc)
  rw [Nat.add_mul] at hx
  congr 1
  grind

theorem Ranks.cell_estimate (h : Ranks d r n) (k : Nat)
    (bn : b ≤ n) (bc : b ≤ c) (cr : c ≤ r) :
    bump k n b * bump k r c ≤ cell k d b c ∧
    cell k d b c ≤ 16 * bump k n b * bump k r c := by
  rw [h.cell_value k bn bc cr,Nat.mul_assoc 16,← cell_exponent k bc cr n]
  have hh := Nat.sub_le_sub_right cr b
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (lower_gauss bn) (lower_gauss hh))
  · have hh' := Nat.mul_le_mul (upper_gauss bn) (upper_gauss hh)
    have he (x y z : Nat) : 16 * (x*y*z) = (4*x)*(4*y)*z := by grind
    rw [he]
    exact Nat.mul_le_mul_right _ hh'

theorem bump_sum (k n : Nat) (hk : k ≤ 1) :
    totalTo (bump k n) n ≤ 4*2^center (n+k) := by
  have hc := arc_bound (n+k)
  rcases (show k=0 ∨ k=1 by omega) with he|he
  · subst k
    have h : bump 0 n = arc n := rfl
    rw [h]
    simp only [Nat.add_zero] at hc ⊢
    omega
  · subst k
    rw [total_head] at hc
    have h : bump 1 n = fun i => arc (n+1) (i+1) := by
      funext i
      unfold bump arc
      rw [Nat.add_sub_add_right]
    rw [h]
    omega

theorem bump_peak (k n : Nat) (hk : k ≤ 1) :
    bump k n (n/2) = 2^center (n+k) := by
  unfold bump
  rcases (show k=0 ∨ k=1 by omega) with he|he
  · subst k
    rw [Nat.add_zero,Nat.add_zero,center_peak]
  · subst k
    rw [center_step,center_peak,Nat.add_mul,Nat.one_mul,show n-n/2=(n+1)/2 by omega]

theorem Ranks.mass_bounds (h : Ranks d r n) (k : Nat) (hk : k ≤ 1) :
    2^(center (n+k) + center (r+k)) ≤ mass k d ∧
    mass k d ≤ 256 * 2^(center (n+k) + center (r+k)) := by
  rw [h.partition k, Nat.pow_add]
  constructor
  · have hp := (h.cell_estimate k (Nat.div_le_self n 2)
      (Nat.div_le_div_right h.le (c:=2)) (Nat.div_le_self r 2)).1
    rw [bump_peak k n hk, bump_peak k r hk] at hp
    exact Nat.le_trans hp (Nat.le_trans (total_term (cell k d (n/2)) (Nat.div_le_self r 2))
      (total_term (fun b => totalTo (cell k d b) r) (Nat.div_le_self n 2)))
  · have hs : ∀ b, b ≤ n → totalTo (cell k d b) r ≤
        (16 * totalTo (bump k r) r) * bump k n b := by
      intro b bn
      rw [Nat.mul_right_comm,← total_mul]
      apply total_le
      intro c cr
      by_cases bc : b ≤ c
      · exact (h.cell_estimate k bn bc cr).2
      · rw [h.cell_vanish k (by omega)]
        exact Nat.zero_le _
    apply Nat.le_trans (total_le hs)
    rw [total_mul]
    have hu := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (bump_sum k r hk)) (bump_sum k n hk)
    apply Nat.le_trans hu
    exact Nat.le_of_eq (by grind)


theorem restrict_sum {X : Type} (d : Domain X) (p : X → Prop) (f : X → Nat) :
    d.sum (fun x => if p x then f x else 0) =
    (Types.restrict d p).sum (fun x => f x.val) := by
  let s := Types.restrict d p
  rw [s.split d Subtype.val]
  apply d.congr
  intro x
  by_cases hx : p x
  · rw [ite_eq_left hx]
    refine Eq.trans (s.single ⟨x,hx⟩ (fun y => f y.val)).symm ?_
    apply s.congr
    intro y
    by_cases he : x=y.val
    · simp [he]
    · simp [he,Ne.symm he,Subtype.ext_iff]
  · rw [ite_eq_right hx]
    symm
    apply zero_all
    intro y
    apply ite_eq_right
    rintro rfl
    exact hx y.property

theorem internal_mass (d : Domain A) : mass 0 d = (allInternal d).card := by
  rw [mass,restrict_sum]
  change (points d).sum _ = _
  have hc := card_of_bij (allInternal d) (points d) Subtype.val
    (by intro x y h; exact Subtype.ext h) (fun x => ⟨⟨x,trivial⟩,rfl⟩)
  rw [hc]
  apply Domain.congr
  intro x
  exact Nat.pow_zero _

theorem external_mass (d : Domain A) : mass 1 d = Presentation.E (model d) := by
  rw [mass,restrict_sum,Presentation.E,← Model.external_count]
  apply (points d).congr
  intro x
  rw [Nat.pow_one]
  change d.card / size d x = _
  rw [← space_size d x]
  exact (index_tag d x).symm

theorem exp_four_iff : ExpFour A ↔ ∀ x : A, W (x+x) := by
  unfold ExpFour W
  have e (x : A) : (4 : Nat) • x = x+x+(x+x) := by
    rw [show (4:Nat)=2+2 from rfl,NatModule.add_nsmul,twice]
  simp only [e]

variable {z : A}

theorem range_image (p : Projection z B) :
    (fun y => ∃ x, rangeTwo x ∧ p.map x = y) = rangeTwo := by
  funext y
  apply propext
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,rfl⟩
    exact ⟨p.map x,trivial,(p.plus _ _).symm⟩
  · rintro ⟨y,_,rfl⟩
    obtain ⟨x,rfl⟩ := p.surj y
    exact ⟨x+x,⟨x,trivial,rfl⟩,p.plus _ _⟩

theorem range_small (d : Domain A) (e : Domain B) (p : Projection z B)
    (hz : z=0 ∨ ¬ rangeTwo z) :
    sz d rangeTwo = sz e rangeTwo := by
  rw [← range_image p]
  apply sz_inj
  intro x y hx hy he
  have hk := p.kernel (x-y)
  rw [p.map_minus,he,show p.map y-p.map y=0 by grind] at hk
  rcases hk.mp rfl with hm|hm
  · grind
  rcases hz with h|h
  · grind
  have hxy := range_base.plus hx (range_base.neg hy)
  rw [← AddCommGroup.sub_eq_add_neg,hm] at hxy
  exact (h hxy).elim

theorem range_large (d : Domain A) (e : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz' : rangeTwo z) :
    sz d rangeTwo = 2 * sz e rangeTwo := by
  rw [← pre_card d e p hz]
  congr 1
  funext x
  change rangeTwo x = rangeTwo (p.map x)
  rw [← range_image p]
  apply propext
  constructor
  · exact fun h => ⟨x,h,rfl⟩
  · rintro ⟨y,hy,he⟩
    have hk := p.kernel (x-y)
    rw [p.map_minus,he,show p.map x-p.map x=0 by grind] at hk
    rcases hk.mp rfl with hm|hm
    · rwa [show x=y by grind]
    · rw [show x=y+z by grind]
      exact range_base.plus hy hz'

theorem quotient_ranks (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) : Ranks e (n+m) n := by
  obtain ⟨hw,he⟩ := type_sizes e hb
  have ht : sz e W = tor e 2 := by
    unfold tor size
    congr 1
    funext x
    change W x = ((2:Nat) • x=0)
    rw [twice];rfl
  refine ⟨?_,ht.trans hw,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := p.surj x
    unfold W
    rw [← p.plus,← p.plus,(exp_four_iff.mp h y : y+y+(y+y)=0),p.map_zero]
  · rw [soc_range,ht,Nat.mul_comm] at he
    exact Nat.eq_of_mul_eq_mul_right (size_pos _ _) he


def baseFirst (z : A) (r : Nat) :=
  if z=0 then r else if rangeTwo z then r else r+1

def baseSecond (z : A) (n : Nat) :=
  if z=0 then n else if rangeTwo z then n+1 else n

/-- Exact ranks in all three square positions, obtained from the projection. -/
theorem base_ranks (d : Domain A) {e : Domain B} (p : Projection z B)
    (h : ExpFour A) (he : Ranks e r n) :
    Ranks d (baseFirst z r) (baseSecond z n) := by
  have hh := (kernel_size d e p).1
  have h2 : sz d rangeTwo = 2^(baseSecond z n) := by
    by_cases hz : z=0
    · rw [baseSecond,ite_eq_left hz,range_small d e p (.inl hz),he.second]
    rw [baseSecond,ite_eq_right hz]
    by_cases hu : rangeTwo z
    · rw [ite_eq_left hu,range_large d e p hz hu,he.second,Nat.pow_succ,Nat.mul_comm]
    · rw [ite_eq_right hu,range_small d e p (.inr hu),he.second]
  refine ⟨exp_four_iff.mp h,?_,h2⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (baseSecond z n))
  rw [← h2,← soc_range d,hh,he.card,h2,← Nat.pow_add]
  by_cases hz : z=0
  · simp [hz,baseFirst,baseSecond]
  rw [ite_eq_right hz,Nat.mul_comm,← Nat.pow_succ]
  by_cases hu : rangeTwo z <;> simp only [baseFirst,baseSecond,ite_eq_right hz,hu,
    ite_true,ite_false] <;> congr 1 <;> omega

theorem center_gap (z : A) (nr : n ≤ r) :
    center (baseSecond z n) + center (baseFirst z r) + n/2 ≤
      center (n+1) + center (r+1) := by
  by_cases hz : z=0
  · rw [baseSecond,baseFirst,ite_eq_left hz,ite_eq_left hz,center_step n,center_step r]
    omega
  by_cases hu : rangeTwo z <;> simp only [baseFirst,baseSecond,ite_eq_right hz,hu,
    ite_true,ite_false,center_step] <;> omega

def scale (n r : Nat) := 2^(center n + center r)

theorem internal_bounds (d : Domain A) (h : Ranks d r n) :
    scale n r ≤ (allInternal d).card ∧ (allInternal d).card ≤ 256 * scale n r := by
  simpa only [internal_mass,Nat.add_zero,scale] using h.mass_bounds 0 (by decide)

theorem external_bounds (d : Domain A) (h : Ranks d r n) :
    scale (n+1) (r+1) ≤ Presentation.E (model d) ∧
    Presentation.E (model d) ≤ 256 * scale (n+1) (r+1) := by
  simpa only [external_mass,scale] using h.mass_bounds 1 (by decide)

/-- The integer bound includes ranks zero and one. -/
theorem internal_decay (d : Domain A) (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) :
    (allInternal d).card * 2^(n/2) ≤ 256 * Presentation.E (model e) := by
  have he := quotient_ranks e p h hb
  have hi := base_ranks d p h he
  have hc := Nat.mul_le_mul_right (2^(n/2)) (internal_bounds d hi).2
  unfold scale at hc
  rw [Nat.mul_assoc,← Nat.pow_add] at hc
  apply Nat.le_trans hc
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (center_gap z he.le))
    (external_bounds e he).1


theorem outside_pairs_le (e : Domain B) (p : Projection z B) :
    pairs z ((presentation e).outside p) ≤ Presentation.E (model e) ^ 2 := by
  let F := (presentation e).outside p
  let E := Presentation.E (model e)
  have hm {u v : (A × Bool → Prop) → Nat} (h : ∀ K, u K ≤ v K) :
      F u ≤ F v := by
    apply mono
    intro x
    apply mono
    intro y
    exact h _
  have hc := (presentation e).outside_linear p
  change F (fun H => F (indicator z H)) ≤ E^2
  rw [Nat.pow_two,← hc.const E]
  apply hm
  intro H
  have he : F (fun _ => 1) = E := by unfold F E; rw [hc.const,Nat.mul_one]
  rw [← he]
  apply hm
  intro K
  unfold indicator
  split <;> decide

theorem pair_decay {a e t : Nat} (h : a*t ≤ 256*e) :
    (a^2+2*a*e)*t ≤ 512*(a+e)^2 := by
  have h1 := Nat.mul_le_mul_right (a+2*e) h
  have h2 := Nat.mul_le_mul (show e ≤ a+e by omega) (show a+2*e ≤ 2*(a+e) by omega)
  have h3 := Nat.mul_le_mul_left 256 h2
  rw [show (a^2+2*a*e)*t = a*t*(a+2*e) by grind]
  apply Nat.le_trans h1
  rw [Nat.mul_assoc]
  apply Nat.le_trans h3
  exact Nat.le_of_eq (by grind)

theorem probability_decay {t c s : Nat} (hs : 0 < s) (h : c*t ≤ 512*s) :
    (t:Rat) * ((c:Rat)/s) ≤ 512 := by
  have hs' := Rat.natCast_pos.mpr hs
  have he := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at he
  apply Rat.le_of_mul_le_mul_right _ hs'
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hs'),Rat.mul_comm]
  exact he

theorem pair_estimate {c p s r : Nat} (hr : 0<r) (hs : s=c+r) (hp : p ≤ r) :
    (p:Rat)/r ≤ ((c+p:Nat):Rat)/s ∧
    ((c+p:Nat):Rat)/s - (p:Rat)/r ≤ (c:Rat)/s := by
  have hs' := Rat.natCast_pos.mpr (show 0<s by omega)
  have hr' := Rat.natCast_pos.mpr hr
  have h1 : (p:Rat)/r ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hr'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hr'),Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr hp
  have h2 : 0 ≤ (p:Rat)/r := by
    apply Rat.le_of_mul_le_mul_right _ hr'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hr'),Rat.zero_mul]
    exact Rat.natCast_nonneg
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.natCast_nonneg (a:=c))
  have h4 := Rat.mul_nonneg h2 (Rat.natCast_nonneg (a:=c))
  have he1 : (p:Rat)/r * s = (p:Rat)/r * c + (p:Rat) := by
    rw [hs,Rat.natCast_add,Rat.mul_add,Rat.div_mul_cancel (Rat.ne_of_gt hr')]
  have he2 : ((c+p:Nat):Rat)/s * s = (c:Rat)+p := by
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hs'),Rat.natCast_add]
  have hm (x y z : Rat) : (x-y)*z = x*z-y*z := by grind
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hs'
  · rw [he1,he2]
    rw [Rat.one_mul] at h3
    exact Rat.add_le_add_right.mpr h3
  · rw [hm,he1,he2,Rat.div_mul_cancel (Rat.ne_of_gt hs')]
    grind


def pairProbability (z : A) (F : Family A) : Rat :=
  (pairs z F : Rat) / ((F (fun _ => 1) ^ 2 : Nat) : Rat)

/-- Exact fraction of ordered pairs with at least one internal subgroup. -/
def internalFraction (d : Domain A) (e : Domain B) : Rat :=
  let a := (allInternal d).card
  let E := Presentation.E (model e)
  ((a^2+2*a*E : Nat) : Rat) / (((a+E)^2 : Nat) : Rat)

theorem external_pos (e : Domain B) (he : Ranks e r n) : 0 < Presentation.E (model e) :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (external_bounds e he).1

theorem internal_probability (d : Domain A) (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) :
    (2:Rat)^(n/2) * internalFraction d e ≤ 512 := by
  have he := external_pos e (quotient_ranks e p h hb)
  have hs : 0 < ((allInternal d).card + Presentation.E (model e))^2 :=
    Nat.pow_pos (by omega)
  have hc := probability_decay hs (pair_decay (internal_decay d e p h hb))
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at hc
  exact hc

theorem outside_to_all (d : Domain A) (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) :
    let O := (presentation e).outside p
    let F := combined (inside (allInternal d)) O
    pairProbability z O ≤ pairProbability z F ∧
    pairProbability z F - pairProbability z O ≤ internalFraction d e ∧
    (2:Rat)^(n/2) * (pairProbability z F - pairProbability z O) ≤ 512 := by
  intro O F
  have he := external_pos e (quotient_ranks e p h hb)
  have ht : pairProbability z O ≤ pairProbability z F ∧
      pairProbability z F - pairProbability z O ≤ internalFraction d e := by
    unfold F O pairProbability internalFraction
    have hl := (presentation e).outside_linear p
    rw [total_count _ hl,hl.const,Nat.mul_one,pair_count _ z hl]
    exact pair_estimate (Nat.pow_pos he) (by grind) (outside_pairs_le e p)
  refine ⟨ht.1,ht.2,?_⟩
  have hn : 0 ≤ (2:Rat)^(n/2) := by
    rw [show (2:Rat) = ↑(2:Nat) by rfl,← Rat.natCast_pow]
    exact Rat.natCast_nonneg
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ht.2 hn)
    (internal_probability d e p h hb)

end
end Dicyclic.InternalBounds

end
section -- Cover

/-! Free exponent-four cover of the quotient. All group maps and all
coset spaces here use the same additive groups as the subgroup count. -/

namespace Dicyclic.Cover

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A B C : Type} [IntModule A] [IntModule B] [IntModule C] {z : A}
variable {r n m i b c : Nat}

abbrev Free (r : Nat) := Fin r → Fin 4

def freeDomain (r : Nat) := vectors (finDom 4) r

theorem free_four (x : Free r) : W (x+x) := by
  funext i
  exact (by decide : ∀ a : Fin 4, a+a+(a+a)=0) (x i)

theorem free_onto (x : Free r) (hx : W x) : ∃ y, y+y=x := by
  have h (i : Fin r) : ∃ a : Fin 4, a+a=x i :=
    (by decide : ∀ u : Fin 4, u+u=0 → ∃ a, a+a=u) _ (congrFun hx i)
  exact ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

theorem free_W (D : Domain (Free r)) : sz D W = 2^r := by
  have h := (vectors_card (finDom 4) r).2
  rw [tor_cyclic (by decide : 2 ∣ 4)] at h
  refine Eq.trans ?_ h
  let E := freeDomain r
  have h₁ : sz D W = sz E W := by
    apply match_sel D E (fun x y => W x ∧ x=y)
    · rintro a _ ⟨ha,rfl⟩
      exact ⟨ha,ha⟩
    · exact fun x hx => ⟨x,fun _ => and_iff_right hx⟩
    · intro y hy
      refine ⟨y,fun x => ⟨fun h => h.2.symm,?_⟩⟩
      rintro rfl
      exact ⟨hy,rfl⟩
  rw [h₁]
  change sz E W = sz E (fun x => (2:Nat) • x=0)
  simp only [twice]
  rfl

theorem free_card (D : Domain (Free r)) : D.card = 2^(r+r) := by
  rw [cardinal_square D free_four free_onto,free_W,Nat.pow_add]

def residue (a : Fin 4) := Fin.ofNat 2 a.val

def reduce (n m : Nat) (v : Free (n+m)) : Coordinates n m :=
  (fun i => v (i.castAdd m), fun j => residue (v (j.natAdd n)))

theorem reduce_onto (n m : Nat) : Function.Surjective (reduce n m) := by
  rintro ⟨u,v⟩
  refine ⟨Fin.addCases u (fun j => Fin.ofNat 4 (v j).val),Prod.ext ?_ ?_⟩
  · funext i
    simp [reduce]
  · funext j
    simp only [reduce,Fin.addCases_right]
    exact (by decide : ∀ a : Fin 2, residue (Fin.ofNat 4 a.val) = a) _

theorem reduce_add (x y : Free (n+m)) : reduce n m (x+y) = reduce n m x+reduce n m y := by
  refine Prod.ext rfl ?_
  funext j
  exact (by decide : ∀ a b : Fin 4, residue (a+b) = residue a + residue b)
    (x (j.natAdd n)) (y (j.natAdd n))

structure Onto (A B : Type) [IntModule A] [IntModule B] where
  map : A → B
  adds : ∀ a b, map (a+b) = map a + map b
  surj : Function.Surjective map

namespace Onto
variable (q : Onto A B)

theorem zero : q.map 0 = 0 := by
  have h := q.adds 0 0
  rw [AddCommMonoid.zero_add] at h
  grind

theorem neg (x : A) : q.map (-x) = -q.map x := by
  have he := q.adds (-x) x
  rw [AddCommGroup.neg_add_cancel,q.zero] at he
  grind

theorem sub (x y : A) : q.map (x-y) = q.map x - q.map y := by
  rw [AddCommGroup.sub_eq_add_neg,q.adds,q.neg,AddCommGroup.sub_eq_add_neg]

def andThen (p : Onto B C) : Onto A C where
  map x := p.map (q.map x)
  adds x y := by rw [q.adds,p.adds]
  surj c := by
    obtain ⟨b,rfl⟩ := p.surj c
    obtain ⟨a,rfl⟩ := q.surj b
    exact ⟨a,rfl⟩

def kernel : Point A :=
  ⟨fun x => q.map x = 0,⟨q.zero,by
    intro a b ha hb
    rw [q.adds,ha,hb,AddCommMonoid.zero_add],by
    intro a ha
    rw [q.neg,ha,AddCommGroup.neg_zero]⟩⟩

def pull (s : Point B) : Point A :=
  ⟨fun a => s.val (q.map a),⟨by rw [q.zero]; exact s.property.zero,by
    intro a b ha hb
    rw [q.adds]
    exact s.property.plus ha hb,by
    intro a ha
    rw [q.neg]
    exact s.property.neg ha⟩⟩

def push (s : Point A) : Point B :=
  ⟨fun b => ∃ a, s.val a ∧ q.map a = b,⟨⟨0,s.property.zero,q.zero⟩,by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,s.property.plus ha hb,q.adds ..⟩,by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨-a,s.property.neg ha,q.neg _⟩⟩⟩

def over (s : Point A) := ∀ a, q.kernel.val a → s.val a

theorem pull_over (s : Point B) : q.over (q.pull s) := by
  intro a ha
  change s.val (q.map a)
  rw [show q.map a = 0 from ha]
  exact s.property.zero

theorem push_pull (s : Point B) : q.push (q.pull s) = s := by
  apply Subtype.ext
  funext b
  obtain ⟨a,rfl⟩ := q.surj b
  apply propext
  constructor
  · rintro ⟨x,hx,e⟩
    rw [← e]
    exact hx
  · exact fun h => ⟨a,h,rfl⟩

theorem pull_push {s : Point A} (hs : q.over s) : q.pull (q.push s) = s := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨x,hx,e⟩
    have hk : q.kernel.val (a-x) := by
      change q.map (a-x) = 0
      rw [q.sub,e,AddCommGroup.sub_self]
    have h := s.property.plus (hs _ hk) hx
    rwa [AddCommGroup.sub_add_cancel] at h
  · exact fun ha => ⟨a,ha,rfl⟩

theorem pull_inj : Function.Injective q.pull := by
  intro s t h
  rw [← q.push_pull s,← q.push_pull t,h]

theorem pull_sum (s t : Point B) (a : A) :
    SumMem (q.pull s).val (q.pull t).val a ↔ SumMem s.val t.val (q.map a) := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,hx,hy,(q.adds x y).symm⟩
  · rintro ⟨b,c,hb,hc,e⟩
    obtain ⟨x,rfl⟩ := q.surj b
    refine ⟨x,a-x,hb,?_,by grind⟩
    change t.val (q.map (a-x))
    rw [q.sub,← e,show q.map x+c-q.map x=c by grind]
    exact hc

theorem pull_join (s t : Point B) :
    Types.join (q.pull s) (q.pull t) = q.pull (Types.join s t) :=
  Subtype.ext (funext fun a => propext (q.pull_sum s t a))

def cosets (s : Point B) : Space (q.pull s) → Space s :=
  Quotient.lift (s := (q.pull s).property.congruence) (fun x => s.property.coset (q.map x))
    (by
      intro x y h
      apply (s.property.coset_eq_iff _ _).mpr
      rw [← q.sub]
      exact h)

theorem cosets_inj (s : Point B) : Function.Injective (q.cosets s) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro a b
  change s.property.coset (q.map a) = s.property.coset (q.map b) →
    (q.pull s).property.coset a = (q.pull s).property.coset b
  rw [s.property.coset_eq_iff,(q.pull s).property.coset_eq_iff,← q.sub]
  exact id

theorem cosets_onto (s : Point B) : Function.Surjective (q.cosets s) := by
  intro u
  refine Quotient.inductionOn u ?_
  intro b
  obtain ⟨a,rfl⟩ := q.surj b
  exact ⟨(q.pull s).property.coset a,rfl⟩

theorem index_eq (D : Domain A) (E : Domain B) (s : Point B) :
    (spaces D (q.pull s)).card = (spaces E s).card :=
  card_of_bij _ _ _ (q.cosets_inj _) (q.cosets_onto _)

theorem kernel_size (D : Domain A) (E : Domain B) :
    D.card = size D q.kernel * E.card := by
  have h := D.uniform E q.map q.adds q.surj (ind (fun b => b=0))
  change size D q.kernel * E.card = D.card * sz E (fun b => b=0) at h
  rw [sz_one,Nat.mul_one] at h
  exact h.symm

end Onto


def squareMap (p : Projection z B) : Onto A B := ⟨p.map,p.plus,p.surj⟩

theorem square_over (p : Projection z B) (s : Point A) :
    (squareMap p).over s ↔ s.val z := by
  constructor
  · exact fun h => h _ p.map_z
  · intro hs a ha
    rcases (p.kernel a).mp ha with rfl|rfl
    · exact s.property.zero
    · exact hs

def naturalCover (n m : Nat) : Onto (Free (n+m)) (Coordinates n m) :=
  ⟨reduce n m,reduce_add,reduce_onto n m⟩

def E0 (n m : Nat) := (naturalCover n m).kernel

theorem kernel_coordinates (x : Free (n+m)) :
    (E0 n m).val x ↔
      (∀ i : Fin n, x (i.castAdd m)=0) ∧ (∀ j : Fin m, residue (x (j.natAdd n))=0) := by
  change reduce n m x = (0,0)
    ↔ (∀ i : Fin n, x (i.castAdd m)=0) ∧ (∀ j : Fin m, residue (x (j.natAdd n))=0)
  rw [reduce,Prod.mk.injEq,funext_iff,funext_iff]
  rfl

theorem kernel_in_W (x : Free (n+m)) (hx : (E0 n m).val x) : W x := by
  obtain ⟨ha,hb⟩ := (kernel_coordinates x).mp hx
  funext i
  change x i + x i = 0
  cases i using Fin.addCases with
  | left i => rw [ha i,AddCommMonoid.zero_add]
  | right j => exact (by decide : ∀ a : Fin 4, residue a = 0 → a+a = 0) _ (hb j)

def projection (h : OfType B n m) : Onto (Free (n+m)) B :=
  (naturalCover n m).andThen ⟨h.choose,h.choose_spec.2.2,h.choose_spec.2.1⟩

theorem kernel (h : OfType B n m) : (projection h).kernel = E0 n m := by
  let q : Onto (Coordinates n m) B := ⟨h.choose,h.choose_spec.2.2,h.choose_spec.2.1⟩
  apply Subtype.ext
  funext x
  change (q.map (reduce n m x) = 0) = (reduce n m x = 0)
  exact propext ⟨fun e => h.choose_spec.1 (e.trans q.zero.symm),
    fun e => (congrArg q.map e).trans q.zero⟩

theorem kernel_dim (D : Domain (Free (n+m))) :
    size D (E0 n m) = 2^m := by
  let M := prodDomain (vectors (finDom 4) n) (vectors (finDom 2) m)
  have ht : OfType (Coordinates n m) n m := ⟨id,fun _ _ e => e,fun x => ⟨x,rfl⟩,fun _ _ => rfl⟩
  obtain ⟨hw,hc⟩ := type_sizes M ht
  have he := (naturalCover n m).kernel_size D M
  rw [free_card,hc,hw] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos (n+m)))
  rw [← Nat.pow_add, ← Nat.pow_add,show m+(n+(n+m))=n+m+(n+m) by omega]
  rw [Nat.pow_add 2 n (n+m)]
  exact he.symm

theorem lifted_over (h : OfType B n m) (s : Point (Free (n+m))) :
    (projection h).over s ↔ ∀ x, (E0 n m).val x → s.val x := by
  rw [Onto.over,kernel]

def toFree (p : Projection z B) (h : OfType B n m) (s : Point A) :=
  (projection h).pull ((squareMap p).push s)

def toBase (p : Projection z B) (h : OfType B n m) (s : Point (Free (n+m))) :=
  (squareMap p).pull ((projection h).push s)

theorem original_lift (p : Projection z B) (h : OfType B n m) (s : Point A) (hs : s.val z) :
    (∀ x, (E0 n m).val x → (toFree p h s).val x) ∧ toBase p h (toFree p h s) = s := by
  refine ⟨(lifted_over h _).mp ((projection h).pull_over _),?_⟩
  rw [toBase,toFree,Onto.push_pull,Onto.pull_push _ ((square_over p _).mpr hs)]

theorem lift_original (p : Projection z B) (h : OfType B n m) (s : Point (Free (n+m)))
    (hs : ∀ x, (E0 n m).val x → s.val x) :
    (toBase p h s).val z ∧ toFree p h (toBase p h s) = s := by
  refine ⟨(square_over p _).mp ((squareMap p).pull_over _),?_⟩
  rw [toFree,toBase,Onto.push_pull,Onto.pull_push _ ((lifted_over h _).mpr hs)]

theorem index_preserved (p : Projection z B) (h : OfType B n m)
    (D : Domain A) (E : Domain B) (F : Domain (Free (n+m))) (s : Point A) (hs : s.val z) :
    (spaces D s).card = (spaces F (toFree p h s)).card := by
  have he := (squareMap p).index_eq D E ((squareMap p).push s)
  rw [Onto.pull_push _ ((square_over p _).mpr hs)] at he
  rw [toFree,Onto.index_eq _ F E]
  exact he

theorem outer_test (p : Projection z B) (h : OfType B n m) (s t : Point A)
    (hs : s.val z) (ht : t.val z) (a b : A) (x y : Free (n+m))
    (ha : (projection h).map x = p.map a) (hb : (projection h).map y = p.map b) :
    Permutes z (outer s.val a) (outer t.val b) ↔
    SumMem (toFree p h s).val (toFree p h t).val ((x-y)+(x-y)) := by
  have he := (squareMap p).pull_sum ((squareMap p).push s) ((squareMap p).push t)
    ((a-b)+(a-b))
  rw [Onto.pull_push _ ((square_over p _).mpr hs),Onto.pull_push _ ((square_over p _).mpr ht)] at he
  rw [outer_permutes_iff s.property t.property hs,he,toFree,toFree,Onto.pull_sum,Onto.adds,
    Onto.sub,Onto.adds,Onto.sub,ha,hb]
  rfl

theorem label_test (p : Projection z B) (h : OfType B n m) (s t : Point B)
    (x y : Free (n+m)) :
    Permutes z (p.label s.val ((projection h).map x)) (p.label t.val ((projection h).map y)) ↔
      SumMem ((projection h).pull s).val ((projection h).pull t).val ((x-y)+(x-y)) := by
  rw [p.label_permutes_iff s.property t.property,Onto.pull_sum,Onto.adds,Onto.sub]


def liftedBase (p : Projection z B) (h : OfType B n m) (H : A × Bool → Prop) (x : Free (n+m)) :=
  p.image (trace H) ((projection h).map x)

theorem liftedBase_ext (p : Projection z B) (h : OfType B n m) (s : Point B) (q : Space s) :
    liftedBase p h (p.extLabel s.property q) = ((projection h).pull s).val := by
  refine Quotient.inductionOn q ?_
  intro a
  change (fun x => p.image (p.pre s.val) ((projection h).map x)) = _
  rw [p.image_pre]
  rfl

def allowed (K : Point A) (H : A → Prop) := Base H ∧ ∀ a, K.val a → H a

theorem reindex (q : Onto A B) (D : Domain A) (E : Domain B) (f : (A → Prop) → Nat) :
    (points E).sum (fun s => (spaces E s).card * f (q.pull s).val) =
      (predicates D).sum (fun H => if allowed q.kernel H then D.card / sz D H * f H else 0) := by
  rw [(points E).split (predicates D) (fun s => (q.pull s).val)]
  apply (predicates D).congr
  intro H
  by_cases ha : allowed q.kernel H
  · let T : Point A := ⟨H,ha.1⟩
    let s := q.push T
    have he : q.pull s = T := q.pull_push ha.2
    have hu (t : Point B) : (q.pull t).val = H ↔ s=t :=
      ⟨fun h => q.pull_inj (he.trans (Subtype.ext h.symm)),fun h => h ▸ congrArg Subtype.val he⟩
    have hsingle := (points E).single s
      (fun t => (spaces E t).card * f (q.pull t).val)
    simp only [hu,hsingle,ha,ite_true]
    rw [← q.index_eq D E s,he,space_size]
    rfl
  · rw [ite_eq_right ha]
    apply zero_all
    intro t
    apply ite_eq_right
    intro he
    exact ha (he ▸ (show allowed q.kernel (q.pull t).val from
      ⟨(q.pull t).property,q.pull_over t⟩))

/-- External subgroups select lifted subgroups containing E₀ with
multiplicity equal to their index. The identity holds for every statistic. -/
theorem external_cover (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : (Free (n+m) → Prop) → Nat) :
    (presentation E).outside p (fun H => f (liftedBase p h H)) =
      (predicates F).sum (fun H =>
        if allowed (E0 n m) H then F.card / sz F H * f H else 0) := by
  have hr := reindex (projection h) F E f
  rw [kernel] at hr
  refine Eq.trans ?_ hr
  apply (points E).congr
  intro s
  change (spaces E s).sum (fun q => f (liftedBase p h (p.extLabel s.property q))) = _
  simp only [liftedBase_ext,(spaces E s).const]

theorem external_weight (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ n+m) :
    (presentation E).outside p
      (fun H => if classAt F (E0 n m).val b c (liftedBase p h H) then 1 else 0) =
      gauss (n+m-m) (c-m) * gauss c b * 2^(b*(n+m-c)+2*(n+m)-b-c) := by
  refine Eq.trans (external_cover p h F E
    (fun H => if classAt F (E0 n m).val b c H then 1 else 0)) ?_
  rw [← flag_weight F (E0 n m).property kernel_in_W free_four free_onto
    (kernel_dim F) (free_W F) bc mc cr]
  apply (predicates F).congr
  intro H
  by_cases hc : classAt F (E0 n m).val b c H
  · simp [hc,show allowed (E0 n m) H from ⟨hc.1,hc.2.1⟩]
  · simp [hc]


def quotient (s : Point B) : Onto B (Space s) :=
  ⟨s.property.coset,fun _ _ => rfl, fun q => Quotient.exists_rep q⟩

theorem doubles_image (q : Onto (Free r) B) (x : B) :
    rangeTwo x ↔ ∃ a, W a ∧ q.map a = x := by
  constructor
  · rintro ⟨y,_,rfl⟩
    obtain ⟨z,rfl⟩ := q.surj y
    exact ⟨z+z,free_four z,q.adds _ _⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,rfl⟩ := free_onto a ha
    exact ⟨q.map b,trivial,(q.adds _ _).symm⟩

theorem double_size (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B) :
    sz F W = sz F (soc q.kernel.val) * sz E rangeTwo := by
  apply uniform_fibers F E q.map _ _ _
    (fun a ha => (doubles_image q _).mpr ⟨a,ha,rfl⟩)
  intro b hb
  obtain ⟨a,ha,rfl⟩ := (doubles_image q b).mp hb
  refine Eq.trans ?_ (F.translate (ind (soc q.kernel.val)) (-a))
  apply F.congr
  intro x
  have he : W x ∧ q.map x = q.map a ↔ soc q.kernel.val (x + -a) := by
    change W x ∧ q.map x = q.map a ↔ q.map (x + -a)=0 ∧ W (x + -a)
    rw [← AddCommGroup.sub_eq_add_neg,q.sub,AddCommGroup.sub_eq_zero_iff]
    exact ⟨fun ⟨hx,eq⟩ => ⟨eq,wbase.minus hx ha⟩,fun ⟨eq,hx⟩ =>
      ⟨by simpa only [AddCommGroup.sub_add_cancel] using wbase.plus hx ha,eq⟩⟩
  simp only [ind,he]

theorem double_quotient (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B) (s : Point B) :
    sz F (soc (q.pull s).val) * sz (spaces E s) rangeTwo = 2^r := by
  have he : (q.andThen (quotient s)).kernel = q.pull s := by
    apply Subtype.ext
    funext a
    exact propext (zero_iff s (q.map a))
  have h := double_size (q.andThen (quotient s)) F (spaces E s)
  rw [free_W,he] at h
  exact h.symm

/-- The statistic log₂ |2(B/(S+T))|, before passing to the cover. -/
def defect (E : Domain B) (s t : Point B) :=
  Nat.log2 (sz (spaces E (Types.join s t)) rangeTwo)

def codim (F : Domain (Free r)) (U V : Free r → Prop) :=
  r - Nat.log2 (sz F (soc (SumMem U V)))

theorem double_power (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B)
    (s t : Point B) :
    sz (spaces E (Types.join s t)) rangeTwo =
      2^(codim F (q.pull s).val (q.pull t).val) := by
  let J := Types.join (q.pull s) (q.pull t)
  have h := double_quotient q F E (Types.join s t)
  rw [← q.pull_join] at h
  obtain ⟨b,hb,he⟩ := dim_exists F (soc_base J.property) wbase (fun _ hx => hx.2) (free_W F)
  change sz F (soc J.val) * sz (spaces E (Types.join s t)) rangeTwo = 2^r at h
  change sz (spaces E (Types.join s t)) rangeTwo = 2^(r - Nat.log2 (sz F (soc J.val)))
  rw [he,Nat.log2_two_pow]
  rw [he] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b)
    (h.trans (by rw [Nat.mul_comm,Nat.pow_sub_mul_pow 2 hb]))

theorem defect_codim (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B)
    (s t : Point B) :
    defect E s t = codim F ((projection h).pull s).val ((projection h).pull t).val := by
  rw [defect,double_power (projection h) F E,Nat.log2_two_pow]

theorem actual_codim (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (s t : Point B) (a : Space s) (b : Space t) :
    defect E s t = codim F (liftedBase p h (p.extLabel s.property a))
      (liftedBase p h (p.extLabel t.property b)) := by
  rw [liftedBase_ext,liftedBase_ext,defect_codim h F]

theorem quotient_soc (E : Domain B) (s : Point B) :
    sz (spaces E s) W = 1 + (model E).above s := by
  rw [← (presentation E).quotients.involutions]
  apply (spaces E s).congr
  intro a
  by_cases h : a+a=0 <;> simp [W,ind,Model.doubleZero,h]

def good (p : Projection z B) (E : Domain B) (s t : Point B) :=
  (spaces E s).sum (fun a => (spaces E t).sum (fun b =>
    if Permutes z (p.extLabel s.property a) (p.extLabel t.property b) then 1 else 0))

theorem good_double (p : Projection z B) (E : Domain B) (s t : Point B) :
    good p E s t * sz (spaces E (Types.join s t)) rangeTwo =
      (spaces E s).card * (spaces E t).card := by
  let J := Types.join s t
  have h := (presentation E).quotients.success_at s t
  have wt (u : Point B) : (model E).wt u = (spaces E u).card := index_tag E u
  rw [(presentation E).good p s t,wt,wt,wt] at h
  change good p E s t * (spaces E J).card =
    (spaces E s).card * (spaces E t).card * (1+(model E).above J) at h
  have hh := sz_pos (d := spaces E J) (p := W) _ wbase.zero
  rw [soc_range, ← quotient_soc, Nat.mul_comm (sz (spaces E J) W),← Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right hh h

/-- Conditional on the two base subgroups, the number of successful
coset pairs is exactly 2^(-X) times the number of ordered coset pairs. -/
theorem conditional (p : Projection z B) (h : OfType B n m)
    (E : Domain B) (s t : Point B) :
    good p E s t * 2^(defect E s t) = (spaces E s).card * (spaces E t).card := by
  have he := good_double p E s t
  rw [double_power (projection h) (freeDomain _)] at he
  rw [defect_codim h (freeDomain _)]
  exact he


def sample (F : Domain (Free (n+m))) (f : (Free (n+m) → Prop) → Nat) :=
  (predicates F).sum fun H => if allowed (E0 n m) H then F.card / sz F H * f H else 0

def moment (F : Domain (Free (n+m))) (f : Nat → Nat) :=
  sample F fun H => sample F fun K => f (codim F H K)

theorem sample_eq (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : (Free (n+m) → Prop) → Nat) :
    sample F f = (presentation E).outside p (fun H => f (liftedBase p h H)) :=
  (external_cover p h F E f).symm

theorem sample_total (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (w : Nat) :
    sample F (fun _ => w) = Presentation.E (model E)*w := by
  rw [sample_eq p h F E,((presentation E).outside_linear p).const]

theorem pair_sample (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B)
    (f : (Free (n+m) → Prop) → (Free (n+m) → Prop) → Nat) :
    (sample F (fun U => sample F (f U))) =
      (presentation E).outside p (fun H =>
        (presentation E).outside p (fun K => f (liftedBase p h H) (liftedBase p h K))) := by
  simp only [sample_eq p h F E]

theorem pair_law (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : Nat → Nat) :
    moment F f = (presentation E).outside p (fun H =>
      (presentation E).outside p (fun K =>
        f (codim F (liftedBase p h H) (liftedBase p h K)))) :=
  pair_sample p h F E (fun U V => f (codim F U V))

theorem moment_const (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) :
    moment F (fun _ => 1) = (Presentation.E (model E))^2 := by
  simp only [moment,sample_total p h F E,Nat.mul_one,Nat.pow_two]

theorem reorder (p : Projection z B) (E : Domain B)
    (f : (A × Bool → Prop) → (A × Bool → Prop) → Nat) :
    (presentation E).outside p (fun H => (presentation E).outside p (f H)) =
    (points E).sum (fun s => (points E).sum (fun t =>
      (spaces E s).sum (fun a => (spaces E t).sum (fun b =>
        f (p.extLabel s.property a) (p.extLabel t.property b))))) := by
  apply (points E).congr
  intro s
  exact (spaces E s).swap (points E) (fun a t =>
    (spaces E t).sum (fun b => f (p.extLabel s.property a) (p.extLabel t.property b)))

theorem moment_quotient (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : Nat → Nat) :
    moment F f = (points E).sum fun s => (points E).sum fun t =>
      (spaces E s).card * (spaces E t).card * f (defect E s t) := by
  rw [pair_law p h F E,reorder]
  apply (points E).congr
  intro s
  apply (points E).congr
  intro t
  simp only [← actual_codim p h F E,Domain.const,Nat.mul_assoc]

theorem defect_bound (h : OfType B n m) (E : Domain B) (s t : Point B) :
    defect E s t ≤ n+m := by
  rw [defect_codim h (freeDomain _),codim]
  exact Nat.sub_le _ _

/-- Integer form of the identity between the outside probability and
the expectation of 2^(-X) under the two independent index weights. -/
theorem expected_success (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) :
    pairs z ((presentation E).outside p) * 2^(n+m) =
      moment F (fun x => 2^(n+m-x)) := by
  rw [pairs,reorder,← Domain.mulRight,moment_quotient p h F E]
  apply (points E).congr
  intro s
  rw [← Domain.mulRight]
  apply (points E).congr
  intro t
  change good p E s t * 2^(n+m) = _
  rw [← conditional p h E s t,Nat.mul_assoc,← Nat.pow_add,
    Nat.add_sub_of_le (defect_bound h E s t)]

theorem outside_mean (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) :
    pairProbability z ((presentation E).outside p) =
    (moment F (fun x => 2^(n+m-x)) : Rat) /
      (((moment F (fun _ => 1))*2^(n+m) : Nat) : Rat) := by
  rw [← expected_success p h F E,moment_const p h F E,pairProbability,
    ((presentation E).outside_linear p).const,Nat.mul_one,Rat.natCast_mul,Rat.natCast_mul,
    Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos (n+m))))
  grind

end
end Dicyclic.Cover

end
section -- Intersection

/-! Intersection counts in binary spaces. Count a second subspace through a
fixed intersection by marking one vector outside that intersection. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section

theorem two_lt (n : Nat) : 0 < 2^(n+1)-1 := by
  have := Nat.pow_pos (n := n) (by decide : 0 < 2)
  rw [Nat.pow_succ]
  omega

theorem gaussian_rules (n : Nat) : ∀ k, k ≤ n →
    gauss (n+1) (k+1) * (2^(k+1)-1) = gauss n k * (2^(n+1)-1) ∧
    gauss n k * (2^(n+1)-1) = gauss (n+1) k * (2^(n+1-k)-1) := by
  induction n with
  | zero =>
    intro k h
    have : k=0 := by omega
    subst k
    simp [gauss]
  | succ n ih =>
    have first (k : Nat) (h : k ≤ n+1) :
        gauss (n+1+1) (k+1) * (2^(k+1)-1) = gauss (n+1) k * (2^(n+1+1)-1) := by
      rw [gauss,Nat.add_sub_cancel]
      apply Nat.div_mul_cancel
      by_cases e : k = n+1
      · rw [e]
        exact Nat.dvd_mul_left _ _
      obtain ⟨aux,prev⟩ := ih k (by omega)
      have id : 2^(n+1+1)-1 = 2^(n+1-k)-1 + 2^(n+1-k)*(2^(k+1)-1) := by
        rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,show n+1-k+(k+1)=n+1+1 by omega]
        have := Nat.pow_pos (n := n+1-k) (by decide : 0 < 2)
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1-k ≤ n+1+1 by omega)
        omega
      rw [id,Nat.mul_add,← prev,← aux,← Nat.mul_assoc]
      exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    intro k h
    refine ⟨first k h,?_⟩
    cases k with
    | zero => simp [gauss]
    | succ j =>
      obtain ⟨a,b⟩ := ih j (by omega)
      apply Nat.eq_of_mul_eq_mul_right (two_lt j)
      rw [Nat.mul_right_comm,a,b,Nat.mul_right_comm (gauss (n+1+1) (j+1)),first j (by omega)]
      rw [show n+1+1-(j+1)=n+1-j by omega,Nat.mul_right_comm]
variable {A : Type} [IntModule A] {S V U T : A → Prop}

def transverse (d : Domain A) (S V T : A → Prop) (r : Nat) (U : A → Prop) :=
  subs d S T r U ∧ meet U V = S

theorem shift_transverse (d : Domain A) {z : A} {r : Nat}
    (v : Base V) (sv : ∀ x, S x → V x) (hz : ¬ V z) :
    transverse d S V T r U ∧ U z ↔
    transverse d (adjoin S z) (adjoin V z) T r U := by
  constructor
  · rintro ⟨⟨⟨u,su,ut,a⟩,b⟩,uz⟩
    have ins : ∀ x, adjoin S z x → U x := by
      rintro x (h|h)
      · exact su _ h
      · have := u.plus (su _ h) uz
        rwa [show x-z+z=x by grind] at this
    refine ⟨⟨u,ins,ut,a⟩,?_⟩
    funext x
    apply propext
    constructor
    · rintro ⟨hx,hv|hv⟩
      · exact .inl (by rw [← b];exact ⟨hx,hv⟩)
      · exact .inr (by rw [← b];exact ⟨u.minus hx uz,hv⟩)
    · exact fun h => ⟨ins _ h,h.elim (fun a => .inl (sv _ a)) (fun a => .inr (sv _ a))⟩
  · rintro ⟨⟨u,su,ut,a⟩,eq⟩
    have h0 : U z := su z (by
      by_cases e : S 0
      · exact .inr (by rw [show z-z=0 by grind];exact e)
      · have e0 : adjoin S z 0 := by rw [← eq];exact ⟨u.zero,.inl v.zero⟩
        rcases e0 with h|h
        · exact False.elim (e h)
        · have aux := v.neg (sv _ h)
          rw [show -(0-z)=z by grind] at aux
          exact False.elim (hz aux))
    refine ⟨⟨⟨u,fun _ h => su _ (.inl h),ut,a⟩,?_⟩,h0⟩
    funext x
    apply propext
    constructor
    · rintro ⟨hu,hv⟩
      have h : adjoin S z x := by rw [← eq];exact ⟨hu,.inl hv⟩
      exact h.elim id (fun b => False.elim (outside v hz x hv (sv _ b)))
    · exact fun a => ⟨su _ (.inl a),sv _ a⟩

theorem transverse_count (d : Domain A) (s : Base S) (v : Base V) (t : Base T)
    (sv : ∀ x, S x → V x) (vt : ∀ x, V x → T x) (wt : ∀ x, T x → W x)
    {n e k : Nat} (kn : k ≤ n) (svs : sz d V = 2^e * sz d S)
    (stv : sz d T = 2^n * sz d V) :
    sz (predicates d) (transverse d S V T (2^k * sz d S)) = gauss n k * 2^(e*k) := by
  induction k generalizing n S V with
  | zero =>
    rw [gauss,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    refine sz_unique S ⟨⟨s,fun _ h => h,fun x h => vt _ (sv x h),rfl⟩,?_⟩
      (fun _ h => (eq_of_incl h.1.2.1 h.1.2.2.2.symm).symm)
    exact funext fun x => propext ⟨fun h => h.1,fun h => ⟨h,sv _ h⟩⟩
  | succ k ih =>
    obtain _|n := n
    · omega
    let P := transverse d S V T (2^(k+1) * sz d S)
    let F (U : A → Prop) (z : A) := P U ∧ U z ∧ ¬ S z
    have lef : (predicates d).sum (fun U => sz d (F U)) =
        sz (predicates d) P * ((2^(k+1)-1) * sz d S) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro U
      by_cases h : P U
      · have a := difference_sz d h.1.2.1
        rw [h.1.2.2.2] at a
        simpa [F,h,ind,sz,Nat.sub_mul] using a
      · have he : ind (F U) = fun _ => 0 := by funext x;simp [ind,F,h]
        simp [he,ind,h,Domain.const]
    have rig : d.sum (fun z => sz (predicates d) (fun U => F U z)) =
        sz d (fun z => T z ∧ ¬ V z) * (gauss n k * 2^(e*k)) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro z
      by_cases h : T z ∧ ¬ V z
      · have wz := wt z h.1
        have hs := adjoin_base s (z := z) (by rw [wz];exact s.zero)
        have hv := adjoin_base v (z := z) (by rw [wz];exact v.zero)
        have szs := adjoin_size d s (fun b => h.2 (sv _ b))
        have szv := adjoin_size d v h.2
        have st : ∀ x, adjoin S z x → adjoin V z x :=
          fun _ a => a.elim (fun b => .inl (sv _ b)) (fun b => .inr (sv _ b))
        have uv : ∀ x, adjoin V z x → T x := by
          rintro x (a|a)
          · exact vt _ a
          · have b := t.plus (vt _ a) h.1
            rwa [show x-z+z=x by grind] at b
        have he := ih hs hv st uv (n := n) (by omega) (by rw [szs,szv,svs,Nat.mul_left_comm])
          (by rw [stv,szv,Nat.pow_succ,Nat.mul_assoc])
        rw [szs,← Nat.mul_assoc,← Nat.pow_succ] at he
        have eq : (fun U => F U z) =
            transverse d (adjoin S z) (adjoin V z) T (2^(k+1) * sz d S) := by
          funext U
          apply propext
          rw [← shift_transverse d v sv h.2]
          exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,fun e => h.2 (sv _ e)⟩⟩
        rw [eq]
        simpa [ind,h,sz] using he
      · have he : ind (fun U => F U z) = fun _ => 0 := by
          funext U
          apply ite_eq_right
          rintro ⟨p,hz,nz⟩
          apply h
          exact ⟨p.1.2.2.1 _ hz,fun vz => nz (by rw [← p.2];exact ⟨hz,vz⟩)⟩
        simp [he,h,ind,Domain.const]
    have eq : (predicates d).sum (fun U => sz d (F U)) =
        d.sum (fun z => sz (predicates d) (fun U => F U z)) :=
      Domain.swap _ _ (fun U z => ind (F U) z)
    rw [lef,rig,difference_sz d vt,stv,svs,show 2^(n+1)*(2^e*sz d S)-2^e*sz d S =
      (2^(n+1)-1)*(2^e*sz d S) by rw [Nat.sub_mul,Nat.one_mul]] at eq
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (two_lt k) (sz_pos (d := d) _ s.zero))
    change sz (predicates d) P * _ = _
    rw [eq,Nat.mul_succ e k,Nat.pow_add 2 (e*k) e]
    have a := (gaussian_rules n k (by omega)).1
    rw [show gauss (n+1) (k+1) * (2^(e*k)*2^e) * ((2^(k+1)-1)*sz d S) =
        gauss (n+1) (k+1)*(2^(k+1)-1) * (2^(e*k)*2^e*sz d S) by ac_rfl,a]
    ac_rfl

/-- Given V of relative dimension a inside T, count the U of relative
dimension b meeting V in relative dimension h. All objects contain E. -/
theorem intersection_count (d : Domain A) {E : A → Prop} (e : Base E)
    (v : Base V) (t : Base T) (ev : ∀ x, E x → V x) (vt : ∀ x, V x → T x)
    (wt : ∀ x, T x → W x) {r a b h : Nat}
    (ha : h ≤ a) (hb : h ≤ b) (ar : a ≤ r) (br : b-h ≤ r-a)
    (sv : sz d V = 2^a * sz d E) (st : sz d T = 2^r * sz d E) :
    sz (predicates d) (fun U => subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E) =
      gauss a h * gauss (r-a) (b-h) * 2^((a-h)*(b-h)) := by
  have choices := subspace_count d e v (fun x hx => wt x (vt x hx)) ev ha sv
  rw [← choices,Nat.mul_assoc]
  let P (U : A → Prop) := subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E
  unfold sz
  rw [← Domain.mulRight]
  apply sum_fibers (f := fun U => meet U V)
  intro S
  change sz (predicates d) (fun U => P U ∧ meet U V = S) = ind (subs d E V (2^h * sz d E)) S * _
  by_cases hs : subs d E V (2^h * sz d E) S
  · rw [ind,ite_eq_left hs,Nat.one_mul]
    have a' : sz d V = 2^(a-h)*sz d S := by rw [sv,hs.2.2.2,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel ha]
    have r' : sz d T = 2^(r-a)*sz d V := by rw [st,sv,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel ar]
    have c := transverse_count d hs.1 v t hs.2.2.1 vt wt br a' r'
    rw [hs.2.2.2,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hb] at c
    refine Eq.trans ?_ c
    apply Domain.congr
    intro U
    have he : (P U ∧ meet U V = S) ↔ transverse d S V T (2^b * sz d E) U := by
      constructor
      · rintro ⟨⟨⟨u,_,ut,a⟩,_⟩,rfl⟩
        exact ⟨⟨u,fun _ h => h.1,ut,a⟩,rfl⟩
      · rintro ⟨⟨u,su,ut,a⟩,eq⟩
        exact ⟨⟨⟨u,fun x h => su x (hs.2.1 _ h),ut,a⟩,eq.symm ▸ hs.2.2.2⟩,eq⟩
    change ind (fun U => P U ∧ meet U V = S) U = _
    simp only [ind,he]
  · have hn : ind (fun U => P U ∧ meet U V = S) = fun _ => 0 := by
      funext U
      apply ite_eq_right
      rintro ⟨⟨⟨u,eu,_,_⟩,a⟩,rfl⟩
      exact hs ⟨meet_base u v,fun x h => ⟨eu _ h,ev x h⟩,fun _ h => h.2,a⟩
    change sz (predicates d) (fun U => P U ∧ meet U V = S) = _
    rw [ind,ite_eq_right hs,Nat.zero_mul]
    unfold sz
    rw [hn,Domain.const,Nat.mul_zero]
end
end Dicyclic.Flags

end
section -- RelativeFlags

/-! Finite incidence and conditional distribution identities used when
restricting the lower spaces of two flags to the forced common space. -/

namespace Dicyclic.RelativeFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section

variable {A : Type} [IntModule A] {D D' E S U U' V : A → Prop}
variable {b b' c m r a a' h j : Nat}
variable (d : Domain A)

/-- Cardinality of a sum, with its actual intersection as a fiber. -/
theorem sum_size (u : Base U) (v : Base V) :
    sz d U * sz d V = sz d (meet U V) * sz d (SumMem U V) := by
  let P (z : A × A) := U z.1 ∧ V z.2
  let add (z : A × A) := z.1+z.2
  have he : sz (prodDomain d d) P = sz d U * sz d V := by
    unfold sz
    rw [product_sum d d, ← d.mulRight]
    apply d.congr
    intro x
    rw [← d.mulLeft]
    apply d.congr
    intro y
    by_cases hx : U x <;> by_cases hy : V y <;> simp [ind,P,hx,hy]
  rw [← he]
  apply uniform_fibers _ d add _ _ _ (fun z hz => ⟨_,_,hz.1,hz.2,rfl⟩)
  rintro _ ⟨x,y,hx,hy,rfl⟩
  symm
  let f (a : A) := (x+a,y-a)
  rw [sz_inj d (prodDomain d d) f (meet U V) (by
    intro a b _ _ e
    have h : x+a=x+b := congrArg Prod.fst e
    grind)]
  congr 1
  funext z
  apply propext
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨u.plus hx ha.1,v.minus hy ha.2⟩,by unfold f add; dsimp; grind⟩
  · rintro ⟨⟨ha,hb⟩,he⟩
    change z.1+z.2=x+y at he
    refine ⟨z.1-x,⟨u.minus ha hx,?_⟩,?_⟩
    · rw [show z.1-x=y-z.2 by grind]
      exact v.minus hy hb
    · exact Prod.ext (show x+(z.1-x)=z.1 by grind) (show y-(z.1-x)=z.2 by grind)

theorem sum_dim (u : Base U) (v : Base V) (hu : sz d U = 2^b) (hv : sz d V = 2^c)
    (hj : sz d (meet U V) = 2^j) : sz d (SumMem U V) = 2^(b+c-j) := by
  have le := sz_mono (d := d) (p := meet U V) (q := U) (fun _ ha => ha.1)
  rw [hu,hj] at le
  have lj := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le
  have he := sum_size d u v
  rw [hu,hv,hj,← Nat.pow_add] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j)
  rw [← he,← Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem relative_count (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (mb : m ≤ b) (br : b ≤ r) :
    sz (predicates d) (subs d E S (2^b)) = gauss (r-m) (b-m) := by
  have h := subspace_count d e s ws es (Nat.sub_le_sub_right br m)
    (by rw [hm,hr, Nat.pow_sub_mul_pow _ (Nat.le_trans mb br)])
  rw [hm,Nat.pow_sub_mul_pow _ mb] at h
  exact h

theorem flags_through_iff (u : Base U) (e : Base E) (hu : sz d U = 2^b) :
    (fun V => subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U) =
      subs d (SumMem U E) S (2^c) := by
  funext V
  apply propext
  constructor
  · rintro ⟨⟨v,ev,vs,hv⟩,_,_,uv,_⟩
    exact ⟨v,(u.join_le_iff e v).mpr ⟨uv,ev⟩,vs,hv⟩
  · rintro ⟨v,t,vs,hv⟩
    obtain ⟨uv,ev⟩ := (u.join_le_iff e v).mp t
    exact ⟨⟨v,ev,vs,hv⟩,u,by rintro _ rfl; exact u.zero,uv,hu⟩

/-- At fixed D = U ∩ E the number of possible upper spaces of dimension
c depends only on the dimensions, including zero when no such V exists. -/
theorem flags_through (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ha : sz d D = 2^a) (hu : transverse d D E S (2^b) U) (cr : c ≤ r) :
    sz (predicates d) (fun V => subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U) =
      if b+m-a ≤ c then gauss (r-(b+m-a)) (c-(b+m-a)) else 0 := by
  obtain ⟨⟨u,_,us,hb⟩,he⟩ := hu
  have ht := sum_dim d u e hb hm (he ▸ ha : sz d (meet U E) = 2^a)
  rw [flags_through_iff d u e hb]
  split
  · next h =>
    exact relative_count d (u.join e) s ((u.join_le_iff e s).mpr ⟨us,es⟩) ws ht hr h cr
  · next h =>
    apply zero_all
    intro V
    apply ite_eq_right
    intro hv
    have le := sz_mono (d := d) hv.2.1
    rw [ht,hv.2.2.2] at le
    exact h ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le)

/-- The conditional flag measure on U is a constant multiple of
counting measure on all b-planes meeting E exactly in D. -/
theorem conditional_uniform (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ha : sz d D = 2^a) (cr : c ≤ r) (b : Nat) (f : (A → Prop) → Nat) :
    (predicates d).sum (fun V => (predicates d).sum (fun U =>
      if subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U ∧ meet U E=D
      then f U else 0)) =
    (predicates d).sum (fun U => if transverse d D E S (2^b) U then f U else 0) *
      (if b+m-a ≤ c then gauss (r-(b+m-a)) (c-(b+m-a)) else 0) := by
  rw [Domain.swap,← Domain.mulRight]
  apply (predicates d).congr
  intro U
  by_cases hu : transverse d D E S (2^b) U
  · rw [ite_eq_left hu, ← flags_through d e s es ws hm hr ha hu cr]
    unfold sz
    rw [← Domain.mulLeft]
    apply (predicates d).congr
    intro V
    simp only [hu.2,and_true,ind]
    split <;> simp
  · rw [ite_eq_right hu,Nat.zero_mul]
    apply zero_all
    intro V
    apply ite_eq_right
    rintro ⟨hv,hu',he⟩
    apply hu
    exact ⟨⟨hu'.1,by rw [← he]; exact fun _ h => h.1,
      fun x hx => hv.2.2.1 x (hu'.2.2.1 x hx),hu'.2.2.2⟩,he⟩


/-- Number of extensions in which a given vector of S outside D lies in U. -/
def through (r a b : Nat) := if b=a then 0 else gauss (r-(a+1)) (b-(a+1))

theorem through_count (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (x : A) (hx : S x) (hn : ¬ D x) :
    sz (predicates d) (fun U => subs d D S (2^b) U ∧ U x) = through r a b := by
  by_cases h : b=a
  · rw [through,ite_eq_left h]
    apply zero_all
    intro U
    apply ite_eq_right
    rintro ⟨hU,hu⟩
    have he := eq_of_incl hU.2.1 (ha.trans (h ▸ hU.2.2.2.symm))
    exact hn (he.symm ▸ hu)
  · rw [through,ite_eq_right h]
    have hbase := adjoin_base u (z := x) (by rw [ws x hx];exact u.zero)
    have hs : ∀ t, adjoin D x t → S t := by
      rintro t (ht|ht)
      · exact ds _ ht
      · have hh := s.plus (ds _ ht) hx
        rwa [AddCommGroup.sub_add_cancel] at hh
    have he : sz d (adjoin D x) = 2^(a+1) := by
      rw [adjoin_size d u hn,ha,Nat.pow_succ,Nat.mul_comm]
    rw [← relative_count d hbase s hs ws he hr (by omega) br]
    congr 1
    funext U
    apply propext
    constructor
    · rintro ⟨⟨v,dv,vs,e⟩,hv⟩
      refine ⟨v,?_,vs,e⟩
      rintro t (ht|ht)
      · exact dv _ ht
      · have hh := v.plus (dv _ ht) hv
        rwa [AddCommGroup.sub_add_cancel] at hh
    · rintro ⟨v,dv,vs,e⟩
      exact ⟨⟨v,fun t ht => dv t (.inl ht),vs,e⟩,
        dv x (.inr (by rw [AddCommGroup.sub_self];exact u.zero))⟩

def incidents (D E U : A → Prop) := sz d (fun x => E x ∧ ¬ D x ∧ U x)

theorem incidences (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x) :
    (predicates d).sum (fun U => if subs d D S (2^b) U then incidents d D E U else 0) =
      (sz d E - sz d D) * through r a b := by
  let f (U : A → Prop) (x : A) := ind (fun x => E x ∧ ¬ D x ∧ U x ∧ subs d D S (2^b) U) x
  refine Eq.trans (b := (predicates d).sum fun U => d.sum (f U)) ?_ ?_
  · apply (predicates d).congr
    intro U
    by_cases h : subs d D S (2^b) U
    · rw [ite_eq_left h]
      apply d.congr
      intro x
      simp [h,f,ind]
    · simp [h,f,ind,d.const]
  · rw [Domain.swap,← difference_sz d de]
    unfold sz
    rw [← d.mulRight]
    apply d.congr
    intro x
    by_cases h : E x ∧ ¬ D x
    · rw [ind,ite_eq_left h,Nat.one_mul,← through_count d u s ds ws ha hr ab br x (es _ h.1) h.2]
      apply (predicates d).congr
      intro U
      simp [f,ind,h.1,h.2,and_comm]
    · rw [ind,ite_eq_right h,Nat.zero_mul]
      apply zero_all
      intro U
      exact ite_eq_right fun he => h ⟨he.1,he.2.1⟩

theorem total_incidences (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) :
    (sz d S - sz d D)*through r a b =
      sz (predicates d) (subs d D S (2^b)) * (2^b - sz d D) := by
  rw [← incidences d u s ds ws ha hr ab br ds (fun _ h => h)]
  unfold sz
  rw [← Domain.mulRight]
  apply (predicates d).congr
  intro U
  by_cases h : subs d D S (2^b) U
  · have he : (fun x => S x ∧ ¬ D x ∧ U x) = fun x => U x ∧ ¬ D x := by
      funext x
      exact propext ⟨fun hx => ⟨hx.2.2,hx.2.1⟩,fun hx => ⟨h.2.2.1 _ hx.1,hx.2,hx.1⟩⟩
    rw [ite_eq_left h,ind,ite_eq_left h,Nat.one_mul,incidents,he,difference_sz d h.2.1,h.2.2.2]
    rfl
  · simp [h,ind]

def bad (D E S : A → Prop) (b : Nat) (U : A → Prop) :=
  subs d D S (2^b) U ∧ meet U E ≠ D

theorem bad_le (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x) :
    sz (predicates d) (bad d D E S b) ≤ (sz d E - sz d D) * through r a b := by
  rw [← incidences d u s ds ws ha hr ab br de es]
  apply mono
  intro U
  by_cases h : bad d D E S b U
  · rw [ind,ite_eq_left h,ite_eq_left h.1]
    apply (sz_iff (d := d) (p := fun x => E x ∧ ¬ D x ∧ U x)).mpr
    apply Classical.byContradiction
    intro hn
    apply h.2
    funext x
    exact propext ⟨fun hu => Classical.byContradiction fun hd => hn ⟨x,hu.2,hd,hu.1⟩,
      fun hd => ⟨h.1.2.1 _ hd,de _ hd⟩⟩
  · rw [ind,ite_eq_right h]
    exact Nat.zero_le _

theorem difference_pow (h : a ≤ r) : 2^r-2^a = (2^(r-a)-1)*2^a := by
  rw [Nat.sub_mul,Nat.one_mul,Nat.pow_sub_mul_pow 2 h]

/-- The replacement error in cross-multiplied form, valid also when
b = a. The stronger first factor 2^m - 2^a counts the nonzero witnesses. -/
theorem union_bound (u : Base D) (s : Base S) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) :
    sz (predicates d) (bad d D E S b) * (2^(r-a)-1) ≤
      sz (predicates d) (subs d D S (2^b)) * ((2^m-2^a)*(2^(b-a)-1)) := by
  have ds := fun x hx => es x (de x hx)
  have h := Nat.mul_le_mul_right (sz d S - sz d D) (bad_le d u s ds ws ha hr ab br de es)
  rw [Nat.mul_assoc,Nat.mul_comm (through _ _ _),total_incidences d u s ds ws ha hr ab br,
    hr,ha,hm,difference_pow (Nat.le_trans ab br),difference_pow ab] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos a)
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))


theorem modular (u' : Base U') (du' : ∀ x, D' x → U' x) :
    meet U' (SumMem U D') = SumMem (meet U' U) D' := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx,a,b,ha,hb,rfl⟩
    have h := u'.minus hx (du' b hb)
    rw [show a+b-b=a by grind] at h
    exact ⟨a,b,⟨h,ha⟩,hb,rfl⟩
  · rintro ⟨a,b,⟨ha,hu⟩,hb,rfl⟩
    exact ⟨u'.plus ha (du' b hb),a,b,hu,hb,rfl⟩

omit [IntModule A] in
theorem meet_common (du' : ∀ x, D' x → U' x) :
    meet (meet U' U) D' = meet U D' := by
  funext x
  exact propext ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨du' _ h.2,h.1⟩,h.2⟩⟩

/-- Before and after quotienting by D', intersection cardinalities
differ by the factor |U ∩ D'|, using pullbacks for the quotient spaces. -/
theorem quotient_identity (u : Base U) (u' : Base U') (v : Base D')
    (du' : ∀ x, D' x → U' x) :
    sz d (meet U' U) * sz d D' =
    sz d (meet U D') * sz d (meet U' (SumMem U D')) := by
  rw [modular u' du',sum_size d (meet_base u' u) v,meet_common du']

theorem quotient_intersection (u : Base U) (u' : Base U') (v : Base D')
    (du' : ∀ x, D' x → U' x) (hj : sz d (meet U D') = 2^j) (h : Nat) :
    sz d (meet U' U) = 2^(h+j) ↔
      sz d (meet U' (SumMem U D')) = 2^h * sz d D' := by
  have he := quotient_identity d u u' v du'
  rw [hj] at he
  constructor
  · intro ha
    rw [ha,Nat.add_comm h j,Nat.pow_add,Nat.mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) he.symm
  · intro ha
    rw [ha,← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm j h] at he
    exact Nat.eq_of_mul_eq_mul_right (sz_pos (d := d) _ v.zero) he

omit [IntModule A] in
theorem common_dim (hu : meet U E = D) (de : ∀ x, D' x → E x)
    (hj : sz d (meet D D') = 2^j) : sz d (meet U D') = 2^j := by
  have he : meet U D' = meet D D' := by
    rw [← hu]
    funext x
    exact propext ⟨fun h => ⟨⟨h.1,de _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,hj]

/-- Exact conditional intersection law after replacing U' by a uniform
b'-plane through D'. R = r here is the dimension of S, not of W. -/
theorem quotient_law (s : Base S) (v : Base D') (vs : ∀ x, D' x → S x)
    (ws : ∀ x, S x → W x) (de : ∀ x, D' x → E x)
    (hr : sz d S = 2^r) (ha' : sz d D' = 2^a') (hj : sz d (meet D D') = 2^j)
    (hu : transverse d D E S (2^b) U) (ha'b' : a' ≤ b') (b'r : b' ≤ r)
    (hb : h ≤ b-j) (hb' : h ≤ b'-a') (hfit : b'-a'-h ≤ r-a'-(b-j)) :
    sz (predicates d) (fun U' => subs d D' S (2^b') U' ∧ sz d (meet U' U) = 2^(h+j)) =
      gauss (b-j) h * gauss (r-a'-(b-j)) (b'-a'-h) * 2^((b-j-h)*(b'-a'-h)) := by
  obtain ⟨⟨u,_,us,hu'⟩,hu⟩ := hu
  have hj' := common_dim d hu de hj
  have hjb := sz_mono (d := d) (p := meet U D') (q := U) (fun _ h => h.1)
  rw [hj',hu'] at hjb
  have jb := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hjb
  have hl := sum_dim d u v hu' ha' hj'
  have sub := (u.join_le_iff v s).mpr ⟨us,vs⟩
  have hle := sz_mono (d := d) sub
  rw [hl,hr] at hle
  have hle' := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hle
  have hi := intersection_count d v (u.join v) s u.right_in sub ws hb hb'
    (show b-j ≤ r-a' by omega) hfit
    (by rw [hl,ha',← Nat.pow_add,show b-j+a'=b+a'-j by omega])
    (by rw [hr,ha',Nat.pow_sub_mul_pow 2 (by omega)])
  rw [ha',Nat.pow_sub_mul_pow 2 ha'b',← ha'] at hi
  refine Eq.trans ?_ hi
  congr 1
  funext U'
  apply propext
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨hx,(quotient_intersection d u hx.1 v hx.2.1 hj' h).mp he⟩
  · rintro ⟨hx,he⟩
    exact ⟨hx,(quotient_intersection d u hx.1 v hx.2.1 hj' h).mpr he⟩


theorem ratio_le {i j u v : Nat} (hu : 0 < u) (hv : 0 < v) (h : i*v ≤ j*u) :
    (i:Rat)/u ≤ (j:Rat)/v := by
  have a := Rat.natCast_pos.mpr hu
  have b := Rat.natCast_pos.mpr hv
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos a b)
  rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt a),Rat.mul_comm (u:Rat),
    ← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt b),← Rat.natCast_mul,← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h

theorem ratio_error {i j u v w : Nat} (hu : 0 < u) (hv : 0 < v)
    (h₁ : i*v ≤ j*u+w*u) (h₂ : j*u ≤ i*v+w*u) :
    (i:Rat)/u ≤ (j:Rat)/v+(w:Rat)/v ∧ (j:Rat)/v ≤ (i:Rat)/u+(w:Rat)/v := by
  have a := Rat.natCast_pos.mpr hu
  have b := Rat.natCast_pos.mpr hv
  have e (x : Nat) : (x:Rat)/v*((u:Rat)*v) = (x:Rat)*u := by
    rw [Rat.mul_comm (u:Rat),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt b)]
  have f : (i:Rat)/u*((u:Rat)*v) = (i:Rat)*v := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt a)]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos a b)
  · rw [Rat.add_mul,f,e,e,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr h₁
  · rw [Rat.add_mul,e,f,e,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr h₂

def prob {X : Type} (d : Domain X) (s e : X → Prop) :=
  (sz d (fun x => s x ∧ e x) : Rat) / (sz d s : Rat)

theorem conditional_error {X : Type} (o : Domain X) {s t : X → Prop}
    (h : ∀ x, t x → s x) (hp : 0 < sz o t) (e : X → Prop) :
    let w := (sz o (fun x => s x ∧ ¬t x) : Rat) / sz o s
    prob o t e ≤ prob o s e+w ∧ prob o s e ≤ prob o t e+w := by
  let g := sz o t
  let v := sz o s
  let w := sz o (fun x => s x ∧ ¬t x)
  let i := sz o (fun x => t x ∧ e x)
  let j := sz o (fun x => s x ∧ e x)
  have hv : v = g+w := sz_remove o h
  have hig : i ≤ g := sz_mono (fun _ h => h.1)
  have hij : i ≤ j := sz_mono (fun _ he => ⟨h _ he.1,he.2⟩)
  have hji : j ≤ i+w := by
    have h' := sz_remove o (p := fun x => s x ∧ e x) (q := fun x => t x ∧ e x)
      (fun _ he => ⟨h _ he.1,he.2⟩)
    exact Nat.le_trans (Nat.le_of_eq h') (Nat.add_le_add_left (sz_mono
      (fun _ he => ⟨he.1.1,fun ht => he.2 ⟨ht,he.1.2⟩⟩)) _)
  have hgv : g ≤ v := sz_mono h
  apply ratio_error hp (Nat.lt_of_lt_of_le hp hgv)
  · change i*v ≤ j*g+w*g
    rw [hv,Nat.mul_add,Nat.mul_comm i w]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hij) (Nat.mul_le_mul_left _ hig)
  · change j*g ≤ i*v+w*g
    apply Nat.le_trans (Nat.mul_le_mul_right g hji)
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left i hgv) _

def cost (m r a b : Nat) := ((2^m*(2^(b-a)-1) : Nat) : Rat) / ((2^(r-a)-1 : Nat) : Rat)

/-- Total variation estimate for replacing the exact intersection
condition by containment. The event is an arbitrary set of subspaces. -/
theorem replacement (u : Base D) (s : Base S) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (ar : a < r)
    (hp : 0 < sz (predicates d) (transverse d D E S (2^b))) (f : (A → Prop) → Prop) :
    let o := predicates d
    let exactLaw := prob o (transverse d D E S (2^b)) f
    let relaxed := prob o (subs d D S (2^b)) f
    exactLaw ≤ relaxed + cost m r a b ∧ relaxed ≤ exactLaw + cost m r a b := by
  let P := subs d D S (2^b)
  let T := transverse d D E S (2^b)
  have ht : ∀ U, T U → P U := fun _ ht => ht.1
  have hbad : (fun U => P U ∧ ¬ T U) = bad d D E S b := by
    funext U
    exact propext ⟨fun h => ⟨h.1,fun he => h.2 ⟨h.1,he⟩⟩,fun h => ⟨h.1,fun he => h.2 he.2⟩⟩
  have herr : (sz (predicates d) (fun U => P U ∧ ¬ T U) : Rat) / sz (predicates d) P ≤
      cost m r a b := by
    rw [hbad]
    have h2 := Nat.lt_two_pow_self (n := r-a)
    apply ratio_le (Nat.lt_of_lt_of_le hp (sz_mono ht)) (by omega)
    rw [Nat.mul_comm (2^m*(2^(b-a)-1))]
    exact Nat.le_trans (union_bound d u s de es ws ha hm hr ab br)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  have h₀ := conditional_error (predicates d) ht hp f
  exact ⟨Rat.le_trans h₀.1 (Rat.add_le_add_left.mpr herr),
    Rat.le_trans h₀.2 (Rat.add_le_add_left.mpr herr)⟩

end
end Dicyclic.RelativeFlags

end
section -- FlagMoments

/-! The marked-space count in the Gaussian moment calculation.
All subspaces are actual subgroup predicates in the free exponent-four cover.
The final count of lifts is conditional on fixed lower and upper flags. -/
namespace Dicyclic.FlagMoments
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section

variable {A : Type} [IntModule A]
variable {E T S U V U' V' : A → Prop} {n m t a b c h : Nat}

theorem symmetry (kn : t ≤ n) : gauss n (n-t) = gauss n t := by
  induction n generalizing t with
  | zero => rw [show t=0 by omega]
  | succ n ih =>
    cases t with
    | zero =>
      rw [Nat.sub_zero]
      apply Nat.eq_of_mul_eq_mul_right (two_lt n)
      have hi := ih (Nat.zero_le n)
      rw [Nat.sub_zero,gauss] at hi
      rw [(gaussian_rules n n (Nat.le_refl _)).1,hi,gauss]
    | succ t =>
      rw [Nat.add_sub_add_right]
      apply Nat.eq_of_mul_eq_mul_right (two_lt t)
      have hh := (gaussian_rules n (n-t) (Nat.sub_le _ _)).2
      rw [show n+1-(n-t)=t+1 by omega, ih (by omega : t ≤ n)] at hh
      rw [(gaussian_rules n t (by omega)).1,hh]

theorem gauss_impossible (hn : n<t) : gauss n t = 0 := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    cases n with
    | zero => simp [gauss]
    | succ n => rw [gauss,Nat.add_sub_cancel,ih (by omega)];simp

theorem choose (d : Domain A) (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (me : sz d E = 2^m) (ns : sz d S = 2^(m+n)) (a : Nat) :
    sz (predicates d) (subs d E S (2^(m+a))) = gauss n a := by
  by_cases ha : a ≤ n
  · have hh := subspace_count d e s ws es ha (by rw [me,ns,Nat.pow_add,Nat.mul_comm])
    rwa [me,← Nat.pow_add,Nat.add_comm a] at hh
  rw [gauss_impossible (by omega : n < a)]
  apply zero_all
  intro V
  apply ite_eq_right
  intro hv
  have hx := sz_mono (d:=d) hv.2.2.1
  rw [ns,hv.2.2.2] at hx
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx
  omega

def marks (d : Domain A) (E : A → Prop) (r t : Nat) (S : A → Prop) :=
  t ≤ r ∧ subs d E W (2^(r-t)) S

/-- For any T in W, the count of marks through T is the Gaussian
binomial with upper argument the codimension of T in W. -/
theorem marks_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t : Nat) :
    sz (predicates d) (marks d E (m+n) t) = gauss n t := by
  by_cases ht : t ≤ n
  · have hm : marks d E (m+n) t = subs d E W (2^(m+(n-t))) := by
      funext S
      unfold marks
      rw [show m+n-t=m+(n-t) by omega]
      exact propext (and_iff_right (by omega))
    rw [hm, choose d e wbase we (fun _ h => h) me nr, symmetry ht]
  · rw [gauss_impossible (by omega : n < t)]
    apply zero_all
    intro S
    apply ite_eq_right
    intro hS
    have h0 := sz_mono (d:=d) hS.2.2.1
    rw [me,hS.2.2.2.2] at h0
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h0
    have ht0 := hS.1
    omega

theorem marks_through (d : Domain A) (u : Base T) (wt : ∀ x, T x → W x)
    (et : ∀ x, E x → T x) (mt : sz d T = 2^m)
    (nr : sz d W = 2^(m+n)) (t : Nat) :
    sz (predicates d) (fun S => marks d E (m+n) t S ∧ ∀ x, T x → S x) = gauss n t := by
  rw [← marks_count d u wt mt nr]
  congr 1
  funext S
  exact propext ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1,fun x hx => h.2.2.1 x (et x hx),h.2.2.2⟩,h.2.2.1⟩⟩

def upperTriples (d : Domain A) (E : A → Prop) (m n t a b : Nat) :=
  (predicates d).sum (fun S => if marks d E (m+n) t S then
    sz (predicates d) (subs d E S (2^(m+a))) *
    sz (predicates d) (subs d E S (2^(m+b))) else 0)

/-- Numerator of (13) after fixing the two upper dimensions m+a and m+b.
The t>n and non-inclusion cases contribute zero. -/
theorem upper_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) :
    upperTriples d E m n t a b = gauss n t * (gauss (n-t) a * gauss (n-t) b) := by
  rw [← marks_count d e we me nr t]
  unfold upperTriples sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro S
  by_cases hs : marks d E (m+n) t S
  · have hm := sz_mono (d:=d) hs.2.2.1
    rw [hs.2.2.2.2,me] at hm
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hm
    have hS : sz d S = 2^(m+(n-t)) := by rw [hs.2.2.2.2, show m+n-t=m+(n-t) by omega]
    have f := choose d e hs.2.1 hs.2.2.1 hs.2.2.2.1 me hS
    rw [ite_eq_left hs,ind,ite_eq_left hs,Nat.one_mul,← f a,← f b]
    rfl
  · simp [ind,hs]


theorem upper_mean (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) :
    (upperTriples d E m n t a b : Rat) /
      ((sz (predicates d) (subs d E W (2^(m+a))) : Rat) *
       (sz (predicates d) (subs d E W (2^(m+b))) : Rat)) =
      (gauss n t : Rat) * ((gauss (n-t) a : Rat) / gauss n a) *
        ((gauss (n-t) b : Rat) / gauss n b) := by
  have f := choose d e wbase we (fun _ h => h) me nr
  rw [upper_count d e we me nr,f a,f b,Rat.natCast_mul,Rat.natCast_mul]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem extension (d : Domain A) (u : Base T) (uw : ∀ x, T x → W x)
    {z w : A} (wz : W z) (hz : ¬ T z) (ww : W w) :
    ∃ f : A → A, LinearOn W f ∧ (∀ x, T x → f x=0) ∧ f z=w := by
  let g := fun x : A => if T x then 0 else w
  have keep {x : A} (hx : T (x-z)) : ¬ T x :=
    fun h => outside u hz x h hx
  have h : LinearOn (adjoin T z) g := by
    constructor
    · intro x _
      unfold g
      split
      · exact wbase.zero
      · exact ww
    · rintro x y (hx|hx) (hy|hy)
      · simp [g,hx,hy,u.plus hx hy,AddCommMonoid.zero_add]
      · have he : T (x+y-z) := by rw [show x+y-z=x+(y-z) by grind];exact u.plus hx hy
        simp [g,hx,keep hy,keep he,AddCommMonoid.zero_add]
      · have he : T (x+y-z) := by rw [show x+y-z=(x-z)+y by grind];exact u.plus hx hy
        simp [g,hy,keep hx,keep he,AddCommMonoid.add_zero]
      · have he := u.plus hx hy
        unfold W at wz ww
        rw [show x-z+(y-z)=x+y by grind] at he
        simp [g,keep hx,keep hy,he,ww]
  have wi : ∀ x, adjoin T z x → W x := by
    rintro x (hx|hx)
    · exact uw x hx
    · have := wbase.plus (uw _ hx) wz
      rwa [show x-z+z=x by grind] at this
  obtain ⟨f,lf,_,hf⟩ := linear_extension d (adjoin_base u (show T (z+z) by rw [wz];exact u.zero))
    wbase wi (fun _ a => a) (fun _ _ => True) (by intros; trivial)
    (fun _ _ => ⟨0,wbase.zero,trivial⟩) g h (by intros;trivial)
  refine ⟨f,lf,fun x hx => ?_,?_⟩
  · rw [hf x (.inl hx)]
    exact ite_eq_left hx
  · rw [hf z (.inr (by rw [show z-z=0 by grind];exact u.zero))]
    exact ite_eq_right hz

def vanishes (S T : A → Prop) (K : Fiber U' V') (H : Fiber U V) :=
  ∀ x, T x → S (diff H.val K.val x)

theorem diff_contains (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (K : Fiber U' V') (H : Fiber U V) :
    (∀ x, soc (SumMem H.val K.val) x → S x) ↔ vanishes S (meet U U') K H := by
  have hk : ∀ z, kernelSum H.val K.val z → S z := by
    unfold kernelSum
    rw [H.property.2.2,K.property.2.2]
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact s.plus (vs _ hx) (v's _ hy)
  have he : common H.val K.val = meet U U' := by
    unfold common
    rw [H.property.2.1,K.property.2.1]
  constructor
  · intro h x hx
    apply h
    rw [sum_image H.property.1 K.property.1,he]
    refine ⟨x,hx,?_⟩
    rw [show diff H.val K.val x-diff H.val K.val x=0 by grind]
    exact ((soc_base H.property.1).join (soc_base K.property.1)).zero
  · intro h z hz
    rw [sum_image H.property.1 K.property.1,he] at hz
    obtain ⟨x,hx,k⟩ := hz
    have hh := s.plus (hk _ k) (h _ hx)
    rwa [show z-diff H.val K.val x+diff H.val K.val x=z by grind] at hh


theorem vanish_adjoin (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) {z : A} (zj : meet U U' z)
    (K : Fiber U' V') (H : Fiber U V) :
    vanishes S (adjoin T z) K H ↔ vanishes S T K H ∧ S (diff H.val K.val z) := by
  constructor
  · exact fun h => ⟨fun x hx => h x (.inl hx),h z (.inr (by rw [show z-z=0 by grind];exact u.zero))⟩
  rintro ⟨h,he⟩ x (hx|hx)
  · exact h _ hx
  have hm : common H.val K.val = meet U U' := by
    unfold common
    rw [H.property.2.1,K.property.2.1]
  have hp := Flags.diff_add H.property.1 K.property.1
    (show common H.val K.val (x-z) by rw [hm];exact tj _ hx)
    (show common H.val K.val z by rw [hm];exact zj)
  unfold kernelSum at hp
  rw [H.property.2.2,K.property.2.2,show x-z+z=x by grind] at hp
  obtain ⟨a,b,ha,hb,hp⟩ := hp
  have hxy := s.minus (s.plus (h _ hx) he) (s.plus (vs _ ha) (v's _ hb))
  rw [show a+b=diff H.val K.val (x-z)+diff H.val K.val z-diff H.val K.val x by grind] at hxy
  rwa [show diff H.val K.val (x-z)+diff H.val K.val z-
    (diff H.val K.val (x-z)+diff H.val K.val z-diff H.val K.val x)=diff H.val K.val x by grind] at hxy

theorem translate_vanish (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x)
    {z w : A} (zj : meet U U' z) (hz : ¬ T z) (ww : W w)
    (K : Fiber U' V') (hs : Domain (Fiber U V)) :
    sz hs (fun H => vanishes S T K H ∧ S (diff H.val K.val z-w)) =
      sz hs (vanishes S (adjoin T z) K) := by
  obtain ⟨f,lf,ft,fz⟩ := extension d u (fun x hx => wj _ (tj x hx)) (wj _ zj) hz ww
  unfold sz
  rw [← hs.reindex (shift four lf) (shift four lf) (shift_twice four lf)
    (shift_twice four lf) (ind (fun H => vanishes S T K H ∧ S (diff H.val K.val z-w)))]
  apply hs.congr
  intro H
  have he (x : A) (hx : U x) :
      S (diff (shift four lf H).val K.val x-f x) ↔ S (diff H.val K.val x) := by
    have h := vs _ (section_change four lf H hx)
    rw [show liftOf (shift four lf H).val x-liftOf H.val x-f x =
        diff (shift four lf H).val K.val x-f x-diff H.val K.val x by unfold diff; grind] at h
    generalize diff (shift four lf H).val K.val x-f x=a at *
    generalize diff H.val K.val x=b at *
    constructor
    · intro ha
      have := s.minus ha h
      rwa [show a-(a-b)=b by grind] at this
    · intro hb
      have := s.plus h hb
      rwa [show a-b+b=a by grind] at this
  have hh : vanishes S T K (shift four lf H) ↔ vanishes S T K H := by
    have eq (x : A) (hx : T x) : S (diff (shift four lf H).val K.val x) ↔
        S (diff H.val K.val x) := by
      have ee := he x (tj x hx).1
      rwa [ft _ hx,show diff (shift four lf H).val K.val x-0=diff (shift four lf H).val K.val x by grind] at ee
    exact ⟨fun h x hx => (eq x hx).mp (h x hx),fun h x hx => (eq x hx).mpr (h x hx)⟩
  have hz' := he _ zj.1
  rw [fz] at hz'
  simp only [ind,hh,hz',vanish_adjoin s vs v's u tj zj]


theorem count_step (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x)
    {z : A} (zj : meet U U' z) (hz : ¬ T z) (K : Fiber U' V') (hs : Domain (Fiber U V)) :
    sz hs (vanishes S (adjoin T z) K) * sz d W =
      sz hs (vanishes S T K) * sz d S := by
  let F := fun w (H : Fiber U V) =>
    if W w then ind (fun L : Fiber U V => vanishes S T K L ∧ S (diff L.val K.val z-w)) H else 0
  have hw (w : A) : hs.sum (F w) =
      sz hs (vanishes S (adjoin T z) K) * ind W w := by
    by_cases ww : W w
    · simp only [F,ww,ite_true,ind,Nat.mul_one]
      exact translate_vanish d four s vs v's u tj wj zj hz ww K hs
    · simp [F,ind,ww,Domain.const]
  have hH (H : Fiber U V) : d.sum (fun w => F w H) = ind (vanishes S T K) H * sz d S := by
    by_cases hv : vanishes S T K H
    · rw [ind,ite_eq_left hv,Nat.one_mul]
      let a := diff H.val K.val z
      have wa : W a := by
        apply Flags.diff_mem
        unfold common
        rw [H.property.2.1,K.property.2.1]
        exact zj
      refine Eq.trans ?_ (translate_sz d S a)
      apply d.congr
      intro w
      have he : S (a-w) ↔ S (w-a) := by
        constructor <;> intro hx <;> have := s.neg hx
        · rwa [show -(a-w)=w-a by grind] at this
        · rwa [show -(w-a)=a-w by grind] at this
      have hm : S (w-a) → W w := by
        intro hh
        have := wbase.plus (ws _ hh) wa
        rwa [show w-a+a=w by grind] at this
      by_cases hwa : S (w-a)
      · have hh := he.mpr hwa
        simp only [F,ind,hm hwa,ite_true,and_iff_right hv,hwa]
        exact ite_eq_left hh
      · have hh := mt he.mp hwa
        simp only [F,ind,and_iff_right hv,hwa,ite_false]
        split
        · rfl
        · rfl
    · simp [F,ind,hv,Domain.const]
  have hswap := d.swap hs F
  simp only [hw,hH,Domain.mulLeft,Domain.mulRight] at hswap
  exact hswap

/-- For fixed flags the number of lifts yielding a sum inside S has
proportion 1/2^(t*h), where h is the dimension of the common lower space. -/
theorem conditional_count (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (K : Fiber U' V') (hs : Domain (Fiber U V))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x) * 2^(t*h) = hs.card := by
  have u : Base U := H₀.property.2.1 ▸ dbl_base H₀.property.1
  have v : Base U' := K.property.2.1 ▸ dbl_base K.property.1
  have j := meet_base u v
  have wj : ∀ x, meet U U' x → W x := by
    intro x hx
    have he := hx.1
    rw [← H₀.property.2.1] at he
    exact (Flags.flag four H₀.property.1 x he).2
  have aux (l : List A) :
      ∃ T : A → Prop, Base T ∧ (∀ x, T x → meet U U' x) ∧
        (∀ x, x ∈ l → meet U U' x → T x) ∧
        ∃ b, sz d T = 2^b ∧ sz hs (vanishes S T K) * 2^(t*b) = hs.card := by
    induction l with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl; exact j.zero,
        by simp,0,sz_one _ _,?_⟩
      have he : vanishes S (fun x => x=0) K = fun _ : Fiber U V => True := by
        funext H
        apply propext
        refine iff_true_intro ?_
        rintro _ rfl
        have hc : common H.val K.val 0 := ⟨(dbl_base H.property.1).zero,(dbl_base K.property.1).zero⟩
        have hx := Flags.diff_add H.property.1 K.property.1 hc hc
        rw [show (0:A)+0=0 by grind,show diff H.val K.val 0 + diff H.val K.val 0 -
             diff H.val K.val 0 = diff H.val K.val 0 by grind] at hx
        unfold kernelSum at hx
        rw [H.property.2.2,K.property.2.2] at hx
        obtain ⟨a,b,ha,hb,he⟩ := hx
        rw [← he]
        exact s.plus (vs _ ha) (v's _ hb)
      rw [he,sz_full,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    | cons z l ih =>
      obtain ⟨T,u,tj,all,b,hb,he⟩ := ih
      by_cases hz : meet U U' z ∧ ¬ T z
      · have wz := wj z hz.1
        refine ⟨adjoin T z,adjoin_base u (by rw [wz];exact u.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact tj _ hx
          · have he := j.plus (tj _ hx) hz.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact u.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d u hz.2,hb,Nat.pow_succ,Nat.mul_comm]
        · have hc := count_step d four s ws vs v's u tj wj hz.1 hz.2 K hs
          rw [ht,← Nat.mul_assoc] at hc
          have hp := Nat.eq_of_mul_eq_mul_right (sz_pos (d:=d) _ s.zero) hc
          rw [Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_comm _ (2^t),← Nat.mul_assoc,hp,he]
      · refine ⟨T,u,tj,?_,b,hb,he⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => hz ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨T,_,tj,all,b,hb,he⟩ := aux d.items
  rw [show T = meet U U' from funext fun x => propext ⟨tj x,all x (d.complete x)⟩] at hb he
  rw [hj,pow_inj] at hb
  rw [hb,← show (fun H : Fiber U V => ∀ x, soc (SumMem H.val K.val) x → S x) =
      vanishes S (meet U U') K from funext fun _ => propext (diff_contains s vs v's K _)] at *
  exact he


theorem pair_lift_count (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V'))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) *
      2^(t*h) = ks.card * hs.card := by
  rw [← Domain.mulRight,← ks.const hs.card]
  exact ks.congr fun K => conditional_count d four s ws vs v's H₀ K hs hj ht

theorem conditional_probability (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (K₀ : Fiber U' V') (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V'))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    (ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) : Rat) /
      ((ks.card * hs.card : Nat) : Rat) = 1 / ((2^(t*h) : Nat) : Rat) := by
  have hp := Rat.natCast_pos.mpr (Nat.mul_pos (positive ks K₀) (positive hs H₀))
  have hq := Rat.natCast_pos.mpr (Nat.two_pow_pos (t*h))
  have e := congrArg (fun n : Nat => (n:Rat)) (pair_lift_count d four s ws vs v's H₀ hs ks hj ht)
  rw [Rat.natCast_mul] at e
  rw [Rat.div_def,Rat.div_def]
  have h1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have h2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hq)
  grind

end
end Dicyclic.FlagMoments

end
section -- Bounds

/-!
Positive series truncated at L = 7. All summands are computed by the
Lean kernel, with no input tables. The coordinates j and J are shifted
up by 7. The outer sum uses p = j + J and l = a + b where a, b are
flag gaps, so its signed displacement is p − 14 − s − e.

Write P(n) = odd(n) / 2^tri(n). Each flag weight has common denominator
W. Each kernel summand has denominator K. This is checked in weight_exact,
summand_exact and tail_exact. The four certificates compare integers after
clearing the common scale W²K. The analytic majorant on the omitted tails
and the identification with the group probabilities are separate steps.
-/

namespace Dicyclic.Bounds

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)

def tri (n : Nat) := n*(n+1)/2

/-- Number of binary r by c matrices spanning a fixed nonzero vector.
The r = 0 row is a dummy value multiplied by zero. Expose the first
column, separating zero, the specified vector, and all other choices.
The last case lifts every remaining column in two ways. -/
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c

def W := 2^112 * odd 14
def K := 2^1500 * odd 23 * odd 23
def scale := W * W * K

def exponent (s e j a : Nat) : Nat :=
  let x := j - a
  (x*x + j*j + 84 + 14*s + 7*e) - (13+s)*x - (13+s+e)*j

def weight (s e j a : Nat) : Nat :=
  2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)

/-- Group flag pairs by p and l, reconstructing J = p − j, b = l − a. -/
def mass (s e p l : Nat) : Nat :=
  sigma (p+1) fun j =>
    if j ≤ 14 ∧ p-j ≤ 14 then
      sigma (l+1) fun a =>
        if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0
    else 0

def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))

def subtotal (s e p : Nat) (top : Bool) : Nat :=
  sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)

def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)

def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))

def bracket (s e target : Nat) : Prop :=
  target * (truncated s e false + tail) < truncated s e true * 10^12 ∧
  (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false


/-- Every odd denominator product divides its larger counterpart. -/
theorem odd_div {a n : Nat} (h : a ≤ n) : odd n / odd a * odd a = odd n := by
  apply Nat.div_mul_cancel
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases he : a = n+1
    · subst a
      exact Nat.dvd_refl _
    · rw [odd]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n

private theorem checked {n i : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases eq : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)

private theorem offsets :
    allBelow 2 (fun s => allBelow 2 (fun e => allBelow 15 (fun j => allBelow (j+1)
      (fun a => decide ((exponent s e j a : Int) = signed s e j a ∧
        exponent s e j a ≤ 112))))) = true := by decide +kernel

/-- Shifted natural coordinates encode exactly the signed exponent. -/
theorem exponent_correct {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    (exponent s e j a : Int) = signed s e j a ∧ exponent s e j a ≤ 112 := by
  have h := checked (i := s) offsets (by omega)
  have h' := checked (i := e) h (by omega)
  have h'' := checked (i := j) h' (by omega)
  exact of_decide_eq_true (checked (i := a) h'' (by omega))

theorem weight_exact {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    weight s e j a * 2^(exponent s e j a) * odd a = W * 2^(tri a) := by
  have h := (exponent_correct hs he hj ha).2
  have hd := odd_div (Nat.le_trans ha hj)
  have hp := Nat.pow_sub_mul_pow 2 (show exponent s e j a ≤ 112 + tri a by omega)
  unfold weight W
  rw [Nat.mul_right_comm _ (odd 14 / odd a), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

theorem kernel_exact {h k r c b : Nat} (hh : h ≤ 21) (hk : k ≤ 23)
    (hr : r ≤ 51) (hc : c ≤ 22) (ht : h ≤ 7 ∨ k ≤ 7) :
    ((odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))) *
      2^(h*k+k+r*c) * odd h * odd k = K * b * 2^(tri h) * 2^(tri k) := by
  have hrc := Nat.mul_le_mul hr hc
  have hhk : h*k ≤ 161 := by
    rcases ht with ht | ht
    · exact Nat.mul_le_mul ht hk
    · have := Nat.mul_le_mul hh ht
      omega
  have hp := Nat.pow_sub_mul_pow 2
    (show h*k+k+r*c ≤ 1500 + tri h + tri k by omega)
  have hd := odd_div (show h ≤ 23 by omega)
  have hd' := odd_div hk
  rw [Nat.mul_assoc _ (2^(1500 + tri h + tri k - (h*k+k+r*c))) _, hp, Nat.pow_add,
      Nat.pow_add]
  unfold K
  calc
    _ = (odd 23 / odd h * odd h) * (odd 23 / odd k * odd k) * b *
        2^1500 * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [hd, hd']; ac_rfl

theorem bounds {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    h ≤ 21 ∧ k ≤ 23 ∧ k+l ≤ 51 ∧ h+e ≤ 22 ∧ (h ≤ 7 ∨ k ≤ 7) := by
  omega

theorem tail_exact :
    tail * 2^64 = 512 * (432 * 2^8 + 81) * scale ∧ 0 < scale := by decide +kernel

theorem summand_exact {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    let r := k+l
    let c := h+e
    let q := 2^(r*c)
    let b := if top then q + (2^k-1)*hit r c else 2^k*q
    summand s e p l t top * 2^(h*k+k+r*c) * odd h * odd k =
      K * b * 2^(tri h) * 2^(tri k) := by
  obtain ⟨hh, hk, hr, hc, hm⟩ := bounds hs he hp hl ht
  exact kernel_exact hh hk hr hc hm

/-- Window for an arbitrary rational ratio a/b in units of 10⁻¹². -/
def window (target a b : Nat) :=
  target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b

/-- Arbitrary rational tail increments bounded by the proposed majorant.
This is a conditional arithmetic implication only. -/
theorem enclosure {s e target : Nat} (valid : bracket s e target)
    (a b d : Nat) (hd : 0 < d) (ha : a ≤ tail*d) (hb : b ≤ tail*d) :
    window target (truncated s e true*d + a) (truncated s e false*d + b) := by
  obtain ⟨lo, hi⟩ := valid
  have l := Nat.mul_lt_mul_of_pos_right lo hd
  have u := Nat.mul_lt_mul_of_pos_right hi hd
  constructor
  · calc
      _ ≤ target * (truncated s e false*d + tail*d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
      _ = target * (truncated s e false + tail) * d := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ < _ := l
      _ = truncated s e true*d * 10^12 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc
      _ ≤ (truncated s e true*d + tail*d) * 10^12 :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left ha _)
      _ = (truncated s e true + tail) * 10^12 * d := by rw [← Nat.add_mul]; ac_rfl
      _ < _ := u
      _ = (target+1) * (truncated s e false*d) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem separated {x y a b c d : Nat} (h : window x a b) (g : window y c d)
    (hxy : y < x) : c*b < a*d := by
  have hb : 0 < b := by
    have h' := h.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  have hd : 0 < d := by
    have h' := g.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^12)
  calc
    _ = c*10^12*b := by ac_rfl
    _ < (y+1)*d*b := Nat.mul_lt_mul_of_pos_right g.2 hb
    _ ≤ x*d*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy)
    _ = x*b*d := by ac_rfl
    _ < a*10^12*d := Nat.mul_lt_mul_of_pos_right h.1 hd
    _ = _ := by ac_rfl

theorem even_zero : bracket 0 0 641282638668 := by unfold bracket; decide +kernel
theorem odd_zero : bracket 1 0 640855225347 := by unfold bracket; decide +kernel
theorem even_nonzero : bracket 0 1 644055151948 := by unfold bracket; decide +kernel
theorem odd_nonzero : bracket 1 1 644055151948 := by unfold bracket; decide +kernel

/-- The two zero-square truncations stay strictly separated for all
rational perturbations in the allowed error ranges. -/
theorem parity_gap (a b c d m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≤ tail*m) (hb : b ≤ tail*m) (hc : c ≤ tail*n) (hd : d ≤ tail*n) :
    (truncated 1 0 true*n + c) * (truncated 0 0 false*m + b) <
      (truncated 0 0 true*m + a) * (truncated 1 0 false*n + d) :=
  separated (enclosure even_zero a b m hm ha hb) (enclosure odd_zero c d n hn hc hd)
    (by decide)

end Dicyclic.Bounds

end
section -- MixedBase

/-! Positive series with m = 2d. The offset coordinates are shifted up by six.
The two flag sums p and v range from 0 to 24. For each pair of sums the
intersection variables h and k are determined by t = min(h,k).
All comparisons use integer arithmetic in the kernel. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 24000

def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d

def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i

def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)

def block (s d p v : Nat) : Nat :=
  sigma (p+1) fun i =>
    if i ≤ 12 ∧ p-i ≤ 12 then
      sigma (v+1) fun j =>
        if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then
          wt s d i j * wt s d (p-i) (v-j) else 0
    else 0

def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)

def series (s d : Nat) (top : Bool) :=
  sigma 25 fun p => sigma 25 fun v =>
    block s d p v * sigma 7 (fun t => term s d p v t top)

def errorD (d : Nat) :=
  512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))

def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)

end Dicyclic.Mixed

end
section -- MixedScale

/-! Identify the unsigned terms of the even-multiplicity certificate.
No bound on d is needed for clearing denominators. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds

theorem energy_exact {s i : Nat} (hs : s ≤ 1) (hi : i ≤ 12) :
    (energy s i : Int) = ((i:Int)-6)*(i-6+1-s) ∧ energy s i ≤ 42 := by
  have h : ∀ s : Fin 2, ∀ i : Fin 13, (energy s.val i.val : Int) =
      ((i.val:Int)-6)*((i.val:Int)-6+1-s.val) ∧ energy s.val i.val ≤ 42 := by
    decide +kernel
  exact h ⟨s,by omega⟩ ⟨i,by omega⟩

theorem wt_exact {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    wt s d i j * 2^(energy s i + energy s j) * odd (d+j-i) =
    amplitude d * 2^(tri (d+j-i)) := by
  have h1 := (energy_exact hs hi).2
  have h2 := (energy_exact hs hj).2
  have hd := odd_div (show d+j-i ≤ d+12 by omega)
  have hp := Nat.pow_sub_mul_pow 2
    (show energy s i + energy s j ≤ 84 + tri (d+j-i) by omega)
  unfold wt amplitude
  rw [Nat.mul_right_comm _ (odd (d+12) / odd (d+j-i)), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

/-- The numerator and denominator terms differ by the matrix factor. -/
theorem clear (d h k a b : Nat) (hh : h ≤ 19) (hk : k ≤ 19)
    (ha : a ≤ power d) :
    ((odd 19 / odd h)*(odd 19 / odd k)*b*2^(power d+tri h+tri k-a)) *
      2^a * odd h * odd k = common d * b * 2^(tri h) * 2^(tri k) := by
  unfold common
  generalize power d = L at *
  have hp := Nat.pow_sub_mul_pow 2 (show a ≤ L+tri h+tri k by omega)
  rw [Nat.mul_assoc _ (2^(L+tri h+tri k-a)) _, hp, Nat.pow_add, Nat.pow_add]
  calc
    _ = (odd 19 / odd h * odd h) * (odd 19 / odd k * odd k) * b *
        2^(L) * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [odd_div hh, odd_div hk]; ac_rfl

theorem dimensions {s d i j u v t : Nat} (hs : s ≤ 1) (hj : j ≤ 12)
    (hv : v ≤ 12) (ht : t ≤ 6) (hi : i ≤ d+j) (hu : u ≤ d+v) :
    let h := t + (j+v-(12+s))
    let k := t + (12+s-(j+v))
    h ≤ 19 ∧ k ≤ 19 ∧ (h+2*d+12+s-(i+u)) = k+(d+j-i)+(d+v-u) := by
  omega

theorem evaluated {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24) (ht : t ≤ 6) :
    let h := t + (v-(12+s))
    let k := t + (12+s-v)
    let c := h+2*d
    let r := c+12+s-p
    term s d p v t true * 2^(h*k+k+r*c) * odd h * odd k =
      common d * (2^(r*c)+(2^k-1)*hit r c) * 2^(tri h) * 2^(tri k) ∧
    term s d p v t false * 2^(h*k) * odd h * odd k =
      common d * 2^(tri h) * 2^(tri k) := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hh : h ≤ 19 := by unfold h; omega
  have hk : k ≤ 19 := by unfold k; omega
  have rc := Nat.mul_le_mul (show r ≤ 2*d+32 by unfold r c; omega)
      (show c ≤ 2*d+19 by unfold c; omega)
  rw [Nat.mul_comm (2*d+32) (2*d+19)] at rc
  have small := Nat.mul_le_mul hh hk
  have large : h*k+k+r*c ≤ power d := by unfold power; omega
  constructor
  · exact clear d h k _ _ hh hk large
  · have eq := clear d h k (h*k) 1 hh hk (by omega)
    simp only [Nat.mul_one] at eq
    exact eq

theorem tail_scaled (d : Nat) :
    errorD d * 2^49 = 512 * (432 * 2^7 + 81) * scaleD d := by
  have dv (n : Nat) (hn : n ≤ 84) : scaleD d / 2^n * 2^n = scaleD d := by
    apply Nat.div_mul_cancel
    unfold scaleD amplitude
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hn)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _)
        (Nat.dvd_mul_right _ _)))
  have h := dv 42 (by decide)
  have g := dv 49 (by decide)
  unfold errorD
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 81, g, Nat.mul_assoc 432,
      show (2:Nat)^49 = 2^42 * 2^7 by decide, ← Nat.mul_assoc (scaleD d / 2^42), h]
  rw [Nat.mul_assoc 512, Nat.add_mul, Nat.mul_assoc 432, Nat.mul_comm (2^7)]
end Dicyclic.Mixed

end
section -- Tails

/-!
Rational truncations for the positive series of §6. The partial sums use
symmetric lists for the four signed coordinates and a nonnegative list for
the last one. Bounds on *every* larger box give bounds on the sum represented
by its lower cut, without needing a library of real analysis.
-/
namespace Dicyclic.Tails

set_option maxHeartbeats 600000

def q (n : Nat) : Rat := (1/2 : Rat)^n

@[simp] theorem q_zero : q 0 = 1 := by simp [q]
theorem q_step (n : Nat) : q (n+1) = q n * (1/2) := Rat.pow_succ _ _
theorem q_pos (n : Nat) : 0 < q n := Rat.pow_pos (by decide +kernel)
theorem q_nn (n : Nat) : 0 ≤ q n := Rat.le_of_lt (q_pos n)

theorem q_mono {n m : Nat} (h : n ≤ m) : q m ≤ q n := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [q_step]
    have := q_nn m
    grind

theorem q_one (n : Nat) : q n ≤ 1 := by
  simpa only [q_zero] using q_mono (Nat.zero_le n)

def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))

theorem P_unit (n : Nat) : 0 ≤ P n ∧ P n ≤ 1 := by
  induction n with
  | zero => rw [P]; decide +kernel
  | succ n ih =>
    rw [P]
    have hn : 0 ≤ 1 - q (n+1) := by have := q_one (n+1); grind
    have hu : 1 - q (n+1) ≤ 1 := by have := q_nn (n+1); grind
    exact ⟨Rat.mul_nonneg ih.1 hn, Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hu ih.1) (by rw [Rat.mul_one]; exact ih.2)⟩

theorem P_relative {a b : Nat} (h : a ≤ b) :
    P a * (1 - q a + q b) ≤ P b ∧ P b ≤ P a := by
  induction h with
  | refl => constructor <;> grind
  | @step b _ ih =>
    rw [P]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih.2 (q_nn (b+1))
    have h2 := Rat.mul_nonneg (P_unit b).1 (q_nn (b+1))
    rw [q_step] at h1 h2 ⊢
    grind

theorem P_floor (b : Nat) : 1/4 ≤ P b := by
  cases b with
  | zero => rw [P]; decide +kernel
  | succ n =>
    have h := (P_relative (show 1 ≤ n+1 by omega)).1
    rw [show P 1 = 1/2 by decide +kernel, show q 1 = 1/2 by decide +kernel] at h
    have := q_nn (n+1)
    grind

theorem P_pos (a : Nat) : 0 < P a := by have := P_floor a; grind

def recip (a : Nat) := (P a)⁻¹

theorem recip_pos (a : Nat) : 0 < recip a := Rat.inv_pos.mpr (P_pos a)
theorem recip_nn (a : Nat) : 0 ≤ recip a := Rat.le_of_lt (recip_pos a)
theorem recip_bound (a : Nat) : recip a ≤ 4 := by
  apply Rat.le_of_mul_le_mul_right _ (P_pos a)
  rw [recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos a))]
  have := P_floor a
  grind

/-- Relative reweighting, including all increments of the even multiplicity. -/
theorem recip_pair {a b : Nat} (h : a ≤ b) :
    recip a ≤ recip b ∧ (1 - q a) * recip b ≤ recip a := by
  have ha := P_pos a
  have hb := P_pos b
  have ea : P a * recip a = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)
  have eb : P b * recip b = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)
  obtain ⟨hl,hu⟩ := P_relative h
  have hlo : P a * (1-q a) ≤ P b := by
    have := Rat.mul_nonneg (P_unit a).1 (q_nn b)
    grind
  constructor
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← eb]
    exact Rat.mul_le_mul_of_nonneg_right hu (recip_nn b)
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← Rat.mul_assoc]
    apply Rat.le_trans (b := P b * recip b) _ (by rw [eb]; exact Rat.le_refl)
    exact Rat.mul_le_mul_of_nonneg_right hlo (recip_nn b)

def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n

def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n

def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f

def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def square (i : Nat) : Rat := q (i*i)
def Z (a : Int) (n : Nat) := sum (signed n) (gauss a)
def Y (n : Nat) := sum (unsigned n) square
def U (n : Nat) := 4 * q (n*(n+1))
def V (n : Nat) := 2 * q ((n+1)*(n+1))

private theorem gauss_each {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) :
    gauss a (n+1) ≤ q (n*(n+1)) ∧ gauss a (-(n+1)) ≤ q (n*(n+1)) := by
  have hv : (0 : Int) ≤ n+1 := by omega
  have h := Int.mul_le_mul_of_nonneg_left ha hv
  have h' := Int.mul_le_mul_of_nonneg_left ha' hv
  have hl : ((n*(n+1) : Nat) : Int) ≤ (n+1 : Int)*(n+1+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have hr : ((n*(n+1) : Nat) : Int) ≤ -(n+1 : Int)*(-(n+1)+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  unfold gauss
  constructor <;> apply q_mono <;> omega

private theorem half {a b : Nat} (h : a+1 ≤ b) : q b ≤ q a * (1/2) := by
  rw [← q_step]
  exact q_mono h

theorem gauss_tail {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Z a n + U n ≤ Z a L + U L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show n*(n+1)+1 ≤ (n+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have h1 := gauss_each ha ha' n
    have hz : Z a (n+1) = gauss a (n+1) + (gauss a (-(n+1)) + Z a n) := by
      simp only [Z, signed, sum]
    rw [hz]
    unfold U at *
    grind

theorem square_tail {L n : Nat} (h : L ≤ n) : Y n + V n ≤ Y L + V L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show (n+1)*(n+1)+1 ≤ (n+1+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have hy : Y (n+1) = q ((n+1)*(n+1)) + Y n := by simp only [Y, unsigned, sum, square]
    rw [hy]
    unfold V at *
    grind

theorem gauss_total {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) : Z a n ≤ 3 := by
  by_cases hn : 2 ≤ n
  · have h := gauss_tail ha ha' hn
    have hu : 0 ≤ U n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
    have h0 : Z a 2 + U 2 ≤ 3 := by
      have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl | rfl <;> decide +kernel
    grind
  · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have : n = 0 ∨ n = 1 := by omega
    rcases ‹a = -1 ∨ a = 0 ∨ a = 1› with rfl | rfl | rfl <;>
      rcases ‹n = 0 ∨ n = 1› with rfl | rfl <;> decide +kernel

theorem square_total (n : Nat) : Y n ≤ 2 := by
  have h := square_tail (Nat.zero_le n)
  have hv : 0 ≤ V n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have h0 : Y 0 + V 0 ≤ 2 := by decide +kernel
  grind

/-- Expose the first column. Combine the two exceptional columns into
one term of weight 2 q(R+1) and the other columns into weight 1-q(R). -/
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c

def factor (k r c : Nat) := q k + (1 - q k) * probability r c

theorem probability_unit (r c : Nat) : 0 ≤ probability r c ∧ probability r c ≤ 1 := by
  induction c generalizing r with
  | zero => cases r <;> rw [probability] <;> decide +kernel
  | succ c ih =>
    cases r with
    | zero => rw [probability]; decide +kernel
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      have hn : 0 ≤ 1 - q r := by have := q_one r; grind
      have h1 := Rat.mul_nonneg hn h.1
      have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
      have h3 := Rat.mul_nonneg (q_nn r) h'.1
      have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
      have h5 := q_nn r
      rw [probability, q_step]
      grind

theorem factor_unit (k r c : Nat) : 0 ≤ factor k r c ∧ factor k r c ≤ 1 := by
  have h := probability_unit r c
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have h1 := Rat.mul_nonneg hn h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have h3 := q_nn k
  unfold factor
  grind

/-- A single common increment of both matrix dimensions. -/
theorem first_column (r c : Nat) :
    probability (r+1) (c+1) ≤ probability r c + q r ∧
    probability r c ≤ probability (r+1) (c+1) + q r := by
  have h := probability_unit r c
  have h' := probability_unit (r+1) c
  have h1 := Rat.mul_nonneg (q_nn r) h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 (q_nn r)
  have h3 := Rat.mul_nonneg (q_nn r) h'.1
  have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
  have h5 := q_nn r
  rw [probability, q_step]
  grind

theorem diagonal (r c t : Nat) :
    probability (r+t) (c+t) + 2*q (r+t) ≤ probability r c + 2*q r ∧
    probability r c + 2*q (r+t) ≤ probability (r+t) (c+t) + 2*q r := by
  induction t with
  | zero => simp only [Nat.add_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ t ih =>
    have := first_column (r+t) (c+t)
    rw [← Nat.add_assoc, ← Nat.add_assoc, q_step]
    grind

def eps := q 50
def slack := 1 - q 20

theorem factor_shift (k r c t : Nat) (hr : 52 ≤ r) :
    factor k (r+t) (c+t) ≤ factor k r c + eps ∧
    factor k r c ≤ factor k (r+t) (c+t) + eps := by
  have h := diagonal r c t
  have hq := q_nn (r+t)
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have hl := Rat.mul_le_mul_of_nonneg_left h.1 hn
  have hu := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have hg := Rat.mul_nonneg hn hq
  have hk := Rat.mul_nonneg (q_nn k) (q_nn r)
  have h1 := q_mono hr
  have h2 : 2*q 52 ≤ eps := by decide +kernel
  unfold factor
  grind

theorem slack_pair {a b : Nat} (ha : 20 ≤ a) (h : a ≤ b) :
    recip a ≤ recip b ∧ slack * recip b ≤ recip a := by
  have h1 := recip_pair h
  have h2 := Rat.mul_le_mul_of_nonneg_right (q_mono ha) (recip_nn b)
  unfold slack
  grind


variable {α : Type}

theorem sum_nonneg (xs : List α) {f : α → Rat} (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => rw [sum]; exact Rat.le_refl
  | cons a xs ih =>
    rw [sum]
    exact Rat.add_nonneg (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem sum_mono (xs : List α) {f g : α → Rat} (h : ∀ i ∈ xs, f i ≤ g i) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp only [sum]; exact Rat.le_refl
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [sum]
    grind

theorem sum_left (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => a * f x) = a * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.mul_add]

theorem sum_right (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => f x * a) = sum xs f * a := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.add_mul]

theorem sum_sub (xs : List α) (f g : α → Rat) :
    sum xs (fun x => f x - g x) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp only [sum]; decide +kernel
  | cons x xs ih => rw [sum, sum, sum, ih]; grind

theorem signed_mono {L n : Nat} (h : L ≤ n) {f : Int → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (signed L) f ≤ sum (signed n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    have hp2 := hp (-(n+1))
    simp only [signed, sum]
    grind

theorem unsigned_mono {L n : Nat} (h : L ≤ n) {f : Nat → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (unsigned L) f ≤ sum (unsigned n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    simp only [unsigned, sum]
    grind

abbrev Kernel := Int → Int → Int → Int → Nat → Rat

def box (n : Nat) (f : Kernel) :=
  sum (signed n) fun i => sum (signed n) fun j =>
  sum (signed n) fun u => sum (signed n) fun v =>
  sum (unsigned n) fun b => f i j u v b

theorem box_sub (n : Nat) (f g : Kernel) :
    box n (fun i j u v b => f i j u v b - g i j u v b) = box n f - box n g := by
  simp only [box, sum_sub]

theorem box_left (n : Nat) (a : Rat) (f : Kernel) :
    box n (fun i j u v b => a * f i j u v b) = a * box n f := by
  simp only [box, sum_left]

theorem box_cmp (n : Nat) {f g : Kernel}
    (h : ∀ i ∈ signed n, ∀ j ∈ signed n, ∀ u ∈ signed n, ∀ v ∈ signed n,
      ∀ b ∈ unsigned n, f i j u v b ≤ g i j u v b) : box n f ≤ box n g := by
  unfold box
  exact sum_mono _ fun i hi => sum_mono _ fun j hj => sum_mono _ fun u hu =>
    sum_mono _ fun v hv => sum_mono _ fun b hb => h i hi j hj u hu v hv b hb

theorem box_mono {f : Kernel} {L n : Nat} (h : L ≤ n)
    (hp : ∀ i j u v b, 0 ≤ f i j u v b) : box L f ≤ box n f := by
  unfold box
  apply Rat.le_trans (signed_mono h fun i => sum_nonneg _ fun j _ =>
    sum_nonneg _ fun u _ => sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro i _
  apply Rat.le_trans (signed_mono h fun j => sum_nonneg _ fun u _ =>
    sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro j _
  apply Rat.le_trans (signed_mono h fun u => sum_nonneg _ fun v _ =>
    sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro u _
  apply Rat.le_trans (signed_mono h fun v => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro v _
  exact unsigned_mono h (hp i j u v)

/-- Exact product majorant: two flag-gap and two intersection denominators. -/
def major (a c : Int) : Kernel := fun i j u v b =>
  256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))

theorem major_exact (a c : Int) (n : Nat) :
    box n (major a c) = 256 * (Z a n * (Z c n * (Z a n * (Z c n * Y n)))) := by
  simp only [box, major, Z, Y, sum_left, sum_right]


theorem prod_le {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a*c ≤ b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
      (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private structure Range (l n M E : Rat) : Prop where
  nn : 0 ≤ l
  pos : 0 ≤ n
  hi : n ≤ M
  lo : l ≤ M
  err : n - l ≤ E
  em : 0 ≤ E

private theorem Range.mul {l n M E l' n' M' E' : Rat}
    (h : Range l n M E) (g : Range l' n' M' E') :
    Range (l*l') (n*n') (M*M') (E*M' + M*E') := by
  have hm := Rat.le_trans h.pos h.hi
  have gm := Rat.le_trans g.pos g.hi
  refine ⟨Rat.mul_nonneg h.nn g.nn, Rat.mul_nonneg h.pos g.pos,
    prod_le h.pos g.pos h.hi g.hi, prod_le h.nn g.nn h.lo g.lo, ?_,
    Rat.add_nonneg (Rat.mul_nonneg h.em gm) (Rat.mul_nonneg hm g.em)⟩
  have hl := Rat.mul_le_mul_of_nonneg_right h.err g.pos
  have hr := Rat.mul_le_mul_of_nonneg_left g.err h.nn
  have h1 := Rat.mul_le_mul_of_nonneg_left g.hi h.em
  have h2 := Rat.mul_le_mul_of_nonneg_right h.lo g.em
  grind

private theorem zRange {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Range (Z a L) (Z a n) 3 (U L) := by
  have hu (b : Nat) : 0 ≤ U b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hz (b : Nat) : 0 ≤ Z a b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hz _, hz _, gauss_total ha ha' n, gauss_total ha ha' L, ?_, hu _⟩
  have ht := gauss_tail ha ha' h
  have := hu n
  grind

private theorem yRange {L n : Nat} (h : L ≤ n) : Range (Y L) (Y n) 2 (V L) := by
  have hv (b : Nat) : 0 ≤ V b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hy (b : Nat) : 0 ≤ Y b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hy _, hy _, square_total n, square_total L, ?_, hv _⟩
  have ht := square_tail h
  have := hv n
  grind

def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))

theorem major_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) :
    box n (major a c) - box L (major a c) ≤ tail L := by
  have x := zRange ha ha' h
  have y := zRange hc hc' h
  have e := (x.mul (y.mul (x.mul (y.mul (yRange h))))).err
  rw [major_exact, major_exact]
  unfold U V at e
  unfold tail
  grind

theorem dominated_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) {f : Kernel}
    (hf : ∀ i j u v b, f i j u v b ≤ major a c i j u v b) :
    box n f ≤ box L f + tail L := by
  have hh := box_mono (f := fun i j u v b => major a c i j u v b - f i j u v b)
    h (fun i j u v b => (Rat.le_iff_sub_nonneg _ _).mp (hf i j u v b))
  rw [box_sub, box_sub] at hh
  have he := major_tail ha ha' hc hc' h
  grind


/-- Parameters d=0 give §6.1 and e=0 gives §6.2. The short
multiplicity is 2*d+e and the parity is s. -/
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1

namespace Params

variable (p : Params)

def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance

def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def rows (i j u v : Int) (b : Nat) := p.k j v b + p.gap i j + p.gap u v
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def F (i j u v : Int) (b : Nat) :=
  factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)

def bare (i j u v : Int) (b : Nat) :=
  gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v *
    (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))

def mass (i j u v : Int) (b : Nat) :=
  if p.ok i j ∧ p.ok u v then
    p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v))
  else 0

def kernel (top : Bool) : Kernel := fun i j u v b =>
  if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b

def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)

theorem bare_nn (i j u v : Int) (b : Nat) : 0 ≤ p.bare i j u v b := by
  unfold bare gauss
  repeat' first | apply Rat.mul_nonneg | apply q_nn | apply recip_nn

theorem mass_nn (i j u v : Int) (b : Nat) : 0 ≤ p.mass i j u v b := by
  unfold mass
  split
  · exact Rat.mul_nonneg (p.bare_nn i j u v b) (Rat.mul_nonneg (recip_nn _) (recip_nn _))
  · exact Rat.le_refl

theorem kernel_unit (top : Bool) (i j u v : Int) (b : Nat) :
    0 ≤ p.kernel top i j u v b ∧ p.kernel top i j u v b ≤ p.mass i j u v b := by
  have hn := p.mass_nn i j u v b
  have hf : 0 ≤ p.F i j u v b ∧ p.F i j u v b ≤ 1 := factor_unit _ _ _
  cases top with
  | false => exact ⟨hn, Rat.le_refl⟩
  | true =>
    have hh := Rat.mul_le_mul_of_nonneg_left hf.2 hn
    rw [Rat.mul_one] at hh
    exact ⟨Rat.mul_nonneg hn hf.1, hh⟩

theorem mass_dom (i j u v : Int) (b : Nat) :
    p.mass i j u v b ≤ major p.A p.C i j u v b := by
  have hg (a x : Int) : 0 ≤ gauss a x := q_nn _
  have g : 0 ≤ gauss p.A i * (gauss p.C j * (gauss p.A u * gauss p.C v)) :=
    Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (hg _ _)))
  have hb : 0 ≤ square b := q_nn _
  have hk : q (p.h j v b * p.k j v b) ≤ square b :=
    q_mono (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hr (m n : Nat) : recip m * recip n ≤ 16 := by
    have hh := prod_le (recip_nn _) (recip_nn _) (recip_bound m) (recip_bound n)
    exact Rat.le_trans hh (by decide +kernel)
  have hm := Rat.mul_le_mul_of_nonneg_left hk g
  unfold mass
  split
  · have h1 := Rat.mul_le_mul_of_nonneg_left (hr (p.gap i j) (p.gap u v)) (p.bare_nn i j u v b)
    have h2 := Rat.mul_le_mul_of_nonneg_left (hr (p.h j v b) (p.k j v b))
      (Rat.mul_nonneg g (q_nn (p.h j v b * p.k j v b)))
    unfold bare at h1 ⊢
    unfold major
    grind
  · unfold major
    have := Rat.mul_nonneg g hb
    grind

theorem partial_mono {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top L ≤ p.partialSum top n :=
  box_mono h fun i j u v b => (p.kernel_unit top i j u v b).1

theorem partial_tail {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  have hs := p.hs
  have he := p.he
  apply dominated_tail (a := p.A) (c := p.C) (by unfold A; omega) (by unfold A; omega)
    (by unfold C; omega) (by unfold C; omega) h
  exact fun i j u v b => Rat.le_trans (p.kernel_unit top i j u v b).2 (p.mass_dom i j u v b)

end Params


theorem tail_pos (L : Nat) : 0 < tail L := by
  have h := q_pos (L*(L+1))
  have k := q_pos ((L+1)*(L+1))
  unfold tail
  grind

theorem tail_decay (n : Nat) : tail n * ((n : Rat)+1) ≤ 262656 := by
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  have h2 : n ≤ n*(n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h3 : n ≤ (n+1)*(n+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hd : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  have hl := Rat.mul_le_mul_of_nonneg_right (q_mono h2) hd
  have hr := Rat.mul_le_mul_of_nonneg_right (q_mono h3) hd
  unfold tail
  grind

theorem tail_small (x : Rat) (hx : 0 < x) :
    ∃ L : Nat, ∀ n, L ≤ n → tail n < x := by
  let L := (262656 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((262656 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (262656 / x)
  have h : 262656 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have hd := tail_decay n
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

namespace Params

variable (p : Params)

theorem denom_pos (n : Nat) : 0 < p.partialSum false n := by
  have h : 0 < p.partialSum false 0 := by
    have h0 : p.ok 0 0 := by unfold ok; omega
    simp only [partialSum, box, signed, unsigned, sum, kernel, Bool.false_eq_true,
      ↓reduceIte, mass, h0, and_self, Rat.add_zero]
    unfold bare gauss
    repeat' first | apply Rat.mul_pos | apply q_pos | apply recip_pos
  have := p.partial_mono (Nat.zero_le n) false
  grind

theorem unit (n : Nat) : 0 ≤ p.partialSum true n ∧ p.partialSum true n ≤ p.partialSum false n := by
  constructor
  · unfold partialSum box
    exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => (p.kernel_unit true i j u v b).1
  · exact box_cmp n fun i _ j _ u _ v _ b _ => (p.kernel_unit true i j u v b).2

theorem all_boxes (top : Bool) (L n : Nat) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  cases Nat.le_total L n with
  | inl h => exact p.partial_tail h top
  | inr h =>
    have := p.partial_mono h top
    have := tail_pos L
    grind

/-- Lower Dedekind cut of the ratio of the two suprema: the numerator
has a partial sum above x times a positive upper bound for the denominator.
This definition does not refer to the truncation error estimate. -/
def meanCut (x : Rat) : Prop :=
  ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧
    x * b < p.partialSum true n

def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L

theorem lower_mem {x : Rat} {L : Nat} (hx : x < p.lower L) : p.meanCut x := by
  have hd := p.denom_pos L
  have ht := tail_pos L
  have hb : 0 < p.partialSum false L + tail L := by grind
  exact ⟨L, _, hb, p.all_boxes false L, (Rat.lt_div_iff hb).mp hx⟩

theorem upper_bound {x : Rat} (hx : p.meanCut x) (L : Nat) : x < p.upper L := by
  obtain ⟨n,b,hb,hu,hx⟩ := hx
  have hd := p.denom_pos L
  have ha := p.all_boxes true L n
  have ht := tail_pos L
  apply (Rat.lt_div_iff hd).mpr
  cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
  | inl h =>
    have := Rat.mul_le_mul_of_nonneg_left (hu L) h
    grind
  | inr h =>
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    have := (p.unit L).1
    grind

/-- Exhaustion by finite enclosures is exact as a statement about cuts. -/
theorem mean_iff (x : Rat) :
    p.meanCut x ↔ ∃ L, x < p.lower L := by
  refine ⟨?_, fun ⟨_,hx⟩ => p.lower_mem hx⟩
  rintro ⟨n,b,hb,hu,hx⟩
  have ht : 0 < p.partialSum true n - x*b := by grind
  cases (Rat.le_total : x ≤ 0 ∨ 0 ≤ x) with
  | inl h =>
    refine ⟨n, (Rat.lt_div_iff (by have := p.denom_pos n; have := tail_pos n; grind)).mpr ?_⟩
    have h0 := (p.unit n).1
    have hd := p.denom_pos n
    have ht := tail_pos n
    by_cases hz : x = 0
    · subst x; grind
    · have hz' : x < 0 := Rat.lt_of_le_of_ne h hz
      have := Rat.mul_lt_mul_of_pos_right hz'
        (show 0 < p.partialSum false n + tail n by grind)
      grind
  | inr h =>
    have hpos : 0 < x+1 := by grind
    have he : 0 < (p.partialSum true n - x*b) / (x+1) :=
      (Rat.lt_div_iff hpos).mpr (by grind)
    obtain ⟨m, hm⟩ := tail_small _ he
    let L := n+m
    have ht' := (Rat.lt_div_iff hpos).mp (hm L (by unfold L; omega))
    have hg := p.partial_mono (show n ≤ L by unfold L; omega) true
    have h1 := Rat.mul_le_mul_of_nonneg_left (hu L) h
    have h2 := tail_pos L
    have h3 := p.denom_pos L
    refine ⟨L, (Rat.lt_div_iff (by grind)).mpr ?_⟩
    grind

end Params


def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps

theorem slack_pos : 0 < slack := by decide +kernel
theorem rho_ge : 1 ≤ rho := by decide +kernel
theorem loss_pos : 0 ≤ loss := by decide +kernel
theorem loss_small : 1/100000 + 2*loss < 17/1000000 := by decide +kernel

private theorem two_weights {a b u v : Nat} (ha : 20 ≤ a) (hu : 20 ≤ u)
    (hab : a ≤ b) (huv : u ≤ v) :
    recip a * recip u ≤ recip b * recip v ∧
    recip b * recip v ≤ rho * (recip a * recip u) := by
  have x := slack_pair ha hab
  have y := slack_pair hu huv
  refine ⟨prod_le (recip_nn _) (recip_nn _) x.1 y.1, ?_⟩
  have sp := Rat.le_of_lt slack_pos
  have z := prod_le (Rat.mul_nonneg sp (recip_nn _)) (Rat.mul_nonneg sp (recip_nn _))
    x.2 y.2
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos slack_pos slack_pos)
  rw [← Rat.mul_assoc _ rho, show slack*slack*rho = 1 by decide +kernel, Rat.one_mul]
  grind

structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a

private theorem local_shift {b b' f f' : Rat} (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ f')
    (h : b ≤ b') (hu : b' ≤ rho * b) (ht : f' ≤ f + eps) (hl : f ≤ f' + eps) :
    Shift (b*f) b (b'*f') b' := by
  refine ⟨h,hu,?_,?_⟩
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hb
    have h2 := Rat.mul_le_mul_of_nonneg_right h hg
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_trans hb h)
    have h2 := Rat.mul_le_mul_of_nonneg_right hu hf
    grind

private theorem shift_sum (xs : List α) {a b a' b' : α → Rat}
    (h : ∀ i ∈ xs, Shift (a i) (b i) (a' i) (b' i)) :
    Shift (sum xs a) (sum xs b) (sum xs a') (sum xs b') := by
  constructor
  · exact sum_mono xs fun i hi => (h i hi).bd
  · rw [← sum_left]
    exact sum_mono xs fun i hi => (h i hi).bu
  · rw [← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).ad
  · rw [← sum_left, ← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).au

private theorem signed6 (i : Int) (hi : i ∈ signed 6) : -6 ≤ i ∧ i ≤ 6 := by
  simp only [signed, List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩

private theorem cell_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d)
    (i j u v : Int) (hi : i ∈ signed 6) (hj : j ∈ signed 6)
    (hu : u ∈ signed 6) (hv : v ∈ signed 6) (b : Nat) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.kernel true i j u v b) (p.kernel false i j u v b)
      (r.kernel true i j u v b) (r.kernel false i j u v b) := by
  let p := centered s 32 hs
  let r := centered s d hs
  have i' := signed6 i hi
  have j' := signed6 j hj
  have u' := signed6 u hu
  have v' := signed6 v hv
  have hp : p.ok i j ∧ p.ok u v := by unfold Params.ok p centered; dsimp; omega
  have hr : r.ok i j ∧ r.ok u v := by unfold Params.ok r centered; dsimp; omega
  have hq : 20 ≤ p.gap i j ∧ 20 ≤ p.gap u v ∧ p.gap i j ≤ r.gap i j ∧
      p.gap u v ≤ r.gap u v := by
    unfold Params.gap p r centered
    dsimp
    omega
  have hw := two_weights hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hx := p.bare_nn i j u v b
  have h1 := Rat.mul_le_mul_of_nonneg_left hw.1 hx
  have h2 := Rat.mul_le_mul_of_nonneg_left hw.2 hx
  have hm : p.mass i j u v b ≤ r.mass i j u v b ∧
      r.mass i j u v b ≤ rho * p.mass i j u v b := by
    simp only [Params.mass, ite_eq_left hp, ite_eq_left hr]
    rw [show r.bare i j u v b = p.bare i j u v b from rfl]
    exact ⟨h1, Rat.le_trans h2 (by rw [← Rat.mul_assoc, Rat.mul_comm _ rho, Rat.mul_assoc]; exact Rat.le_refl)⟩
  let t := 2*(d-32)
  have hrr : 52 ≤ p.rows i j u v b ∧ r.rows i j u v b = p.rows i j u v b + t ∧
      r.cols j v b = p.cols j v b + t := by
    unfold Params.rows Params.cols Params.gap Params.k Params.h p r centered t
    dsimp
    omega
  have hF : r.F i j u v b ≤ p.F i j u v b + eps ∧
      p.F i j u v b ≤ r.F i j u v b + eps := by
    unfold Params.F
    rw [hrr.2.1,hrr.2.2]
    exact factor_shift _ _ _ _ hrr.1
  exact local_shift (p.mass_nn i j u v b) (factor_unit _ _ _).1 (factor_unit _ _ _).1
    hm.1 hm.2 hF.1 hF.2

theorem finite_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.partialSum true 6) (p.partialSum false 6)
      (r.partialSum true 6) (r.partialSum false 6) := by
  dsimp only
  unfold Params.partialSum box
  exact shift_sum _ fun i hi => shift_sum _ fun j hj => shift_sum _ fun u hu =>
    shift_sum _ fun v hv => shift_sum _ fun b _ => cell_shift hs hd i j u v hi hj hu hv b


private theorem compare_lower {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    a / (b+t) ≤ a' / (b'+t) + loss := by
  have hb' := h.bd
  have hd : 0 < b+t := by grind
  have hd' : 0 < b'+t := by grind
  have hz : 0 ≤ a / (b+t) := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.zero_mul]
    exact ha
  have hu : a / (b+t) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.one_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h.bu hz
  have h2 := Rat.mul_le_mul_of_nonneg_left hu
    (Rat.mul_nonneg (show 0 ≤ rho-1 by have := rho_ge; grind) (Rat.le_of_lt hb))
  have h3 := Rat.mul_le_mul_of_nonneg_left (show b ≤ b'+t by grind) loss_pos
  have h4 := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hd)
  have h5 := h.ad
  apply Rat.le_of_mul_le_mul_right _ hd'
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd')]
  unfold loss at h3 ⊢
  grind

private theorem compare_upper {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    (a'+t) / b' ≤ (a+t) / b + loss := by
  have h0 := h.bd
  have hb' : 0 < b' := by grind
  have hz : 0 ≤ (a+t) / b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hle h0)
    (show 0 ≤ rho-1 by have := rho_ge; grind)
  have h3 := h.au
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at h1
  apply Rat.le_of_mul_le_mul_right _ hb'
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb')]
  unfold loss
  grind

theorem enclosure_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    p.lower 6 ≤ r.lower 6 + loss ∧ r.upper 6 ≤ p.upper 6 + loss := by
  have h := finite_shift hs hd
  have hu := (centered s 32 hs).unit 6
  have hp := (centered s 32 hs).denom_pos 6
  exact ⟨compare_lower hu.1 hp hu.2 (tail_pos 6) h, compare_upper hu.1 hp hu.2 (tail_pos 6) h⟩

def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)

/-- Transfer from a comparison in the ungrouped 6-box at min(d,32).
The cut on the odd side has a rational upper endpoint whose translate
by 10^{-5} belongs to the even cut. -/
theorem transfer (d : Nat)
    (finite : (odd (min d 32)).upper 6 + 17/1000000 < (even (min d 32)).lower 6) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) := by
  refine ⟨(odd d).upper 6, fun y hy => (odd d).upper_bound hy 6, (even d).lower_mem (L := 6) ?_⟩
  cases Nat.le_total d 32 with
  | inl h => rw [Nat.min_eq_left h] at finite; grind
  | inr h =>
    rw [Nat.min_eq_right h] at finite
    have he : (even 32).lower 6 ≤ (even d).lower 6 + loss :=
      (enclosure_shift (s := 0) (by decide) h).1
    have ho : (odd d).upper 6 ≤ (odd 32).upper 6 + loss :=
      (enclosure_shift (s := 1) (by decide) h).2
    have := loss_small
    grind


open Dicyclic.Bounds

theorem q_add (a b : Nat) : q (a+b) = q a * q b := by
  induction b with
  | zero => rw [Nat.add_zero, q_zero, Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc, q_step, ih, q_step b, Rat.mul_assoc]

theorem q_clear (n : Nat) : ((2^n : Nat) : Rat) * q n = 1 := by
  induction n with
  | zero => rw [q_zero]; decide +kernel
  | succ n ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat, q_step]
    grind

theorem cast_minus {n a : Nat} (h : a ≤ n) : ((n-a : Nat) : Rat) = (n : Rat) - a := by
  have hi := congrArg (fun z : Nat => (z : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at hi
  grind

private theorem tri_next (n : Nat) : tri (n+1) = tri n + (n+1) := by
  unfold tri
  rw [show (n+1)*(n+1+1) = n*(n+1)+(n+1)*2 by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega,
    Nat.add_mul_div_right _ _ (by decide)]

theorem P_clear (a : Nat) : (Bounds.odd a : Rat) * q (tri a) = P a := by
  induction a with
  | zero => rw [P]; decide +kernel
  | succ a ih =>
    rw [Bounds.odd, Rat.natCast_mul, cast_minus (show 1 ≤ 2^(a+1) from Nat.two_pow_pos _), Rat.natCast_ofNat,
      tri_next, q_add, P, ← ih]
    have := q_clear (a+1)
    grind

theorem odd_clear (a : Nat) : (Bounds.odd a : Rat) * (q (tri a) * recip a) = 1 := by
  rw [← Rat.mul_assoc, P_clear, recip]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))

theorem hit_clear (r c : Nat) :
    (Bounds.hit r c : Rat) * q (r*c) = probability r c := by
  induction c generalizing r with
  | zero => cases r <;> rw [Bounds.hit, probability] <;> simp
  | succ c ih =>
    cases r with
    | zero => rw [Bounds.hit, probability]; simp
    | succ r =>
      have h2 : 2 ≤ 2^(r+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ r+1 by omega)
      rw [Bounds.hit, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
        cast_minus h2, Rat.natCast_ofNat, probability, ← ih, ← ih,
        Nat.mul_succ, q_add]
      have h := q_clear ((r+1)*c)
      have h' := q_clear (r+1)
      have hc := q_clear c
      rw [Nat.succ_mul, q_add] at h ⊢
      rw [q_step] at h' ⊢
      grind


open Dicyclic.Bounds Dicyclic.Mixed

theorem clear_factor {a b c : Rat} (he : a * b = c) {x : Rat} (hx : b * x = 1) :
    a = c * x := by rw [← he, Rat.mul_assoc, hx, Rat.mul_one]

private theorem flag_scale {a g t e : Nat}
    (h : a * 2^e * Bounds.odd g = t * 2^(tri g)) :
    (a : Rat) = (t : Rat) * (q e * recip g) := by
  have hh := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul] at hh
  rw [Rat.mul_assoc] at hh
  have hf : ((2^e : Nat) : Rat) * (Bounds.odd g : Rat) *
      (q e * (q (tri g) * recip g)) = 1 := by
    have := odd_clear g
    have := q_clear e
    grind
  have he := clear_factor hh hf
  have hq := q_clear (tri g)
  grind

private theorem term_scale {a h k t u e : Nat}
    (hh : a * 2^e * Bounds.odd h * Bounds.odd k = t * u * 2^(tri h) * 2^(tri k)) :
    (a : Rat) = (t : Rat) * ((u : Rat) * q e * (recip h * recip k)) := by
  have he := congrArg (fun n : Nat => (n : Rat)) hh
  simp only [Rat.natCast_mul] at he
  rw [Rat.mul_assoc, Rat.mul_assoc] at he
  have hf : ((2^e : Nat) : Rat) * ((Bounds.odd h : Rat) * (Bounds.odd k : Rat)) *
      (q e * ((q (tri h) * recip h) * (q (tri k) * recip k))) = 1 := by
    have := odd_clear h
    have := odd_clear k
    have := q_clear e
    grind
  have hv := clear_factor he hf
  have := q_clear (tri h)
  have := q_clear (tri k)
  grind

private theorem mean_clear (k r c : Nat) :
    ((2^(r*c)+(2^k-1)*Bounds.hit r c : Nat) : Rat) * q (k+r*c) = factor k r c := by
  rw [Rat.natCast_add, Rat.natCast_mul, cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _),
    Rat.natCast_ofNat, q_add, factor, ← hit_clear]
  have := q_clear k
  have := q_clear (r*c)
  grind

def cell (s d p v t : Nat) (top : Bool) : Rat :=
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)

theorem cell_clear {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24)
    (ht : t ≤ 6) (top : Bool) :
    (Mixed.term s d p v t top : Rat) = (Mixed.common d : Rat) * cell s d p v t top := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hx := Mixed.evaluated (p := p) d hs hv ht
  cases top with
  | false =>
    have hh : Mixed.term s d p v t false * 2^(h*k) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * 1 * 2^(tri h) * 2^(tri k) := by rw [Nat.mul_one]; exact hx.2
    rw [term_scale hh, Rat.natCast_ofNat, Rat.one_mul]
    simp only [cell, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
    rfl
  | true =>
    have hh : Mixed.term s d p v t true * 2^(h*k+k+r*c) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * (2^(r*c)+(2^k-1)*Bounds.hit r c) * 2^(tri h) * 2^(tri k) := hx.1
    rw [term_scale hh, Nat.add_assoc, q_add]
    change _ = (Mixed.common d : Rat) * (q (h*k) * (recip h * recip k) * factor k r c)
    rw [← mean_clear]
    grind

def offset (i : Nat) := (i : Int) - 6

def flag (s d i j : Nat) : Rat :=
  gauss (1-(s : Int)) (offset i) * gauss (1-(s : Int)) (offset j) * recip (d+j-i)

theorem flag_clear {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    (Mixed.wt s d i j : Rat) = (Mixed.amplitude d : Rat) * flag s d i j := by
  have e (m : Nat) (hm : m ≤ 12) :
      Mixed.energy s m = (offset m * (offset m + (1 - (s : Int)))).toNat := by
    have h := (Mixed.energy_exact hs hm).1
    unfold offset
    rw [← Int.add_sub_assoc, ← h, Int.toNat_natCast]
  rw [flag_scale (Mixed.wt_exact hs hi hj d), q_add, e i hi, e j hj]
  rfl


open Dicyclic.Bounds

def R (n : Nat) (f : Nat → Rat) := sum (List.range n) f

theorem R_zero (f : Nat → Rat) : R 0 f = 0 := rfl

theorem R_step (n : Nat) (f : Nat → Rat) : R (n+1) f = R n f + f n := by
  unfold R
  rw [List.range_succ]
  induction List.range n with
  | nil => simp only [sum, List.nil_append, Rat.zero_add, Rat.add_zero]
  | cons i xs ih => simp only [List.cons_append, sum]; rw [ih, Rat.add_assoc]

theorem R_cast (n : Nat) (f : Nat → Nat) :
    (Bounds.sigma n f : Rat) = R n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rw [R_zero, Bounds.sigma]; decide +kernel
  | succ n ih => rw [R_step, Bounds.sigma, Rat.natCast_add, ih]

theorem R_ext (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) : R n f = R n g := by
  apply Rat.le_antisymm
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl

theorem R_add (n : Nat) (f g : Nat → Rat) :
    R n (fun i => f i + g i) = R n f + R n g := by
  induction n with
  | zero => simp only [R_zero, Rat.add_zero]
  | succ n ih => rw [R_step, R_step, R_step, ih]; grind

theorem R_left (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => a * f i) = a * R n f := sum_left _ _ _

theorem R_right (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => f i * a) = R n f * a := sum_right _ _ _

theorem R_nil (n : Nat) : R n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R_step, ih, Rat.add_zero]

theorem R_swap (n m : Nat) (f : Nat → Nat → Rat) :
    R n (fun i => R m (fun j => f i j)) = R m (fun j => R n (fun i => f i j)) := by
  induction n with
  | zero => simp only [R_zero, R_nil]
  | succ n ih =>
    rw [R_step,ih]
    simp only [R_step (n := n), R_add]

theorem R_pad {n m : Nat} (h : n ≤ m) (f : Nat → Rat) :
    R n f = R m (fun i => if i < n then f i else 0) := by
  induction h with
  | refl => exact R_ext n fun i hi => by simp [hi]
  | @step m h ih => rw [R_step, ite_eq_right (Nat.not_lt_of_ge h), Rat.add_zero]; exact ih

theorem R_delta {n k : Nat} (h : k < n) (f : Nat → Rat) :
    R n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [R_step]
    by_cases h0 : n = k
    · subst n
      rw [ite_eq_left rfl]
      have hz : R k (fun j => if j = k then f j else 0) = R k (fun _ => 0) :=
        R_ext k fun j hj => by rw [ite_eq_right (by omega)]
      rw [hz, R_nil, Rat.zero_add]
    · rw [ite_eq_right h0, ih (by omega), Rat.add_zero]

private theorem group_pair (f : Nat → Nat → Rat) (p : Nat) (hp : p < 25) :
    R 13 (fun i => R 13 (fun j => if p = i+j then f i j else 0)) =
      R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0) := by
  rw [R_pad (show 13 ≤ 25 by decide), R_pad (show p+1 ≤ 25 by omega)]
  apply R_ext; intro i hi
  by_cases ha : i ≤ 12 ∧ i ≤ p ∧ p-i ≤ 12
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have hx : R 13 (fun j => if p = i+j then f i j else 0) =
        R 13 (fun j => if j = p-i then f i j else 0) := by
      apply R_ext; intro j _
      split <;> split <;> first | rfl | omega
    rw [hx, R_delta (by omega)]
  · by_cases he : i < 13
    · have hx : R 13 (fun j => if p = i+j then f i j else 0) = R 13 (fun _ => 0) :=
        R_ext 13 fun j hj => by rw [ite_eq_right (by omega)]
      rw [hx, R_nil, ite_eq_left he]
      split <;> first | rfl | split <;> first | rfl | omega
    · rw [ite_eq_right he]
      split <;> first | rfl | split <;> first | rfl | omega

theorem convolution (f : Nat → Nat → Rat) :
    R 13 (fun i => R 13 (fun j => f i j)) =
    R 25 (fun p => R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)) := by
  calc
    _ = R 13 (fun i => R 13 fun j => R 25 fun p => if p = i+j then f i j else 0) := by
      apply R_ext; intro i hi
      apply R_ext; intro j hj
      exact (R_delta (show i+j < 25 by omega) (fun _ => f i j)).symm
    _ = R 13 (fun i => R 25 fun p => R 13 fun j => if p = i+j then f i j else 0) :=
      R_ext _ fun i _ => R_swap _ _ _
    _ = _ := by rw [R_swap]; exact R_ext _ (group_pair f)

theorem signed_align (f : Int → Rat) :
    sum (signed 6) f = R 13 (fun i => f (offset i)) := by
  rw [show signed 6 = [6,-6,5,-5,4,-4,3,-3,2,-2,1,-1,0] by decide +kernel]
  unfold R
  rw [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide +kernel]
  simp only [sum, offset]
  grind

theorem unsigned_align (f : Nat → Rat) : sum (unsigned 6) f = R 7 f := by
  rw [show unsigned 6 = [6,5,4,3,2,1,0] by decide +kernel]
  unfold R
  rw [show List.range 7 = [0,1,2,3,4,5,6] by decide +kernel]
  simp only [sum]
  grind


def pair (p : Nat) (f : Nat → Nat → Rat) :=
  R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)

private theorem pair_swap (p m : Nat) (f : Nat → Nat → Nat → Rat) :
    pair p (fun i u => R m (fun j => f i u j)) =
      R m (fun j => pair p fun i u => f i u j) := by
  unfold pair
  rw [R_swap m]
  apply R_ext; intro i _
  by_cases h : i ≤ 12 ∧ p-i ≤ 12
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, R_nil]

theorem box_groups (f : Kernel) :
    box 6 f = R 25 (fun p => R 25 (fun v =>
      pair p (fun i u => pair v (fun j w => R 7 fun b =>
        f (offset i) (offset j) (offset u) (offset w) b)))) := by
  let g := fun i j u w => R 7 fun b => f (offset i) (offset j) (offset u) (offset w) b
  have hx : box 6 f =
      R 13 (fun i => R 13 fun u => R 13 fun j => R 13 fun w => g i j u w) := by
    simp only [box, signed_align, unsigned_align, g]
    apply R_ext; intro i _
    rw [R_swap]
  rw [hx, convolution]
  apply R_ext; intro p _
  rw [← pair_swap]
  unfold pair
  apply R_ext; intro i _
  split
  · exact convolution _
  · rfl

open Dicyclic.Mixed

def admissible (d i j u w : Nat) := i ≤ d+j ∧ u ≤ d+w
instance (d i j u w : Nat) : Decidable (admissible d i j u w) := by
  unfold admissible; infer_instance

def unitCell (s d p v i j u w : Nat) (top : Bool) :=
  if admissible d i j u w then
    flag s d i j * flag s d u w * R 7 (fun b => cell s d p v b top)
  else 0

private theorem center_one {s i j u w b d : Nat} (hs : s ≤ 1)
    (ha : admissible d i j u w) (top : Bool) :
    (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b =
      flag s d i j * flag s d u w * cell s d (i+u) (j+w) b top := by
  let p := centered s d hs
  have hi : p.ok (offset i) (offset j) ∧ p.ok (offset u) (offset w) := by
    unfold Params.ok offset p centered
    dsimp
    unfold admissible at ha
    omega
  let h := b + (j+w-(12+s))
  let k := b + (12+s-(j+w))
  have hh : p.h (offset j) (offset w) b = h := by
    unfold Params.h offset p h centered; dsimp; omega
  have hk : p.k (offset j) (offset w) b = k := by
    unfold Params.k offset p k centered; dsimp; omega
  have hg (a z : Nat) : p.gap (offset a) (offset z) = d+z-a := by
    unfold Params.gap offset p centered; dsimp; omega
  have hr : p.rows (offset i) (offset j) (offset u) (offset w) b =
      h+2*d+12+s-(i+u) := by
    unfold Params.rows
    rw [hg,hg,hk]
    unfold h k
    unfold admissible at ha
    omega
  have hc : p.cols (offset j) (offset w) b = h+2*d := by
    unfold Params.cols
    rw [hh]
    rfl
  have hf : p.F (offset i) (offset j) (offset u) (offset w) b =
      factor k (h+2*d+12+s-(i+u)) (h+2*d) := by
    unfold Params.F
    rw [hr,hc,hk]
  change p.kernel _ _ _ _ _ _ = _
  have hA : p.A = 1-(s:Int) := rfl
  have hC : p.C = 1-(s:Int) := by simp only [Params.C, p, centered, Int.natCast_zero, Int.sub_zero]
  unfold Params.kernel Params.mass Params.bare flag cell
  rw [ite_eq_left hi, hh,hk,hg,hg,hf,hA,hC]
  dsimp only [h,k]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem center_group {s p v i j u w d : Nat} (hs : s ≤ 1)
    (hp : i+u = p) (hv : j+w = v) (top : Bool) :
    (R 7 fun b => (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b) =
      unitCell s d p v i j u w top := by
  subst p v
  unfold unitCell
  split
  next h =>
    rw [← R_left]
    exact R_ext _ fun b _ => center_one hs h top
  next h =>
    have hx : ¬ ((centered s d hs).ok (offset i) (offset j) ∧
        (centered s d hs).ok (offset u) (offset w)) := by
      unfold Params.ok offset centered
      dsimp
      unfold admissible at h; omega
    cases top <;> simp only [Params.kernel, Params.mass, ite_eq_right hx, Rat.zero_mul,
      Bool.false_eq_true, ↓reduceIte, R_nil]


open Dicyclic.Mixed Dicyclic.Bounds

theorem cast_cell_sum {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    (Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Rat) =
      (Mixed.common d : Rat) * R 7 (fun b => cell s d p v b top) := by
  rw [R_cast, ← R_left]
  exact R_ext _ fun b hb => cell_clear d hs hv (by omega) top

private theorem scaled_block {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    ((Mixed.block s d p v * Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Nat) : Rat) =
    (scaleD d : Rat) * pair p (fun i u =>
      pair v (fun j w => R 7 fun b =>
        (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b)) := by
  rw [Rat.natCast_mul, cast_cell_sum hs hv, Mixed.block, R_cast]
  unfold pair
  rw [← R_right, ← R_left (p+1)]
  apply R_ext; intro i hip
  split
  next hi =>
    rw [R_cast, ← R_right, ← R_left (v+1)]
    apply R_ext; intro j hjv
    have hx := center_group (d := d) hs (show i+(p-i) = p by omega) (show j+(v-j) = v by omega) top
    by_cases hj : j ≤ 12 ∧ v-j ≤ 12
    · simp only [ite_eq_left hj, hx]
      unfold unitCell
      by_cases ha : admissible d i j (p-i) (v-j)
      · have hall : j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) :=
          ⟨hj.1,hj.2,ha⟩
        rw [ite_eq_left hall, ite_eq_left ha, Rat.natCast_mul, flag_clear hs hi.1 hj.1,
          flag_clear hs hi.2 hj.2, scaleD, Rat.natCast_mul, Rat.natCast_mul]
        grind
      · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
          fun h => ha h.2.2
        rw [ite_eq_right hall, ite_eq_right ha, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
    · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
        fun h => hj ⟨h.1,h.2.1⟩
      rw [ite_eq_right hall, ite_eq_right hj, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
  next => rw [Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]

/-- The checked integer sums use grouped coordinates. This identity
regroups the actual five-dimensional rational box for either numerator
or denominator, without any bound on d. -/
theorem series_clear {s : Nat} (hs : s ≤ 1) (d : Nat) (top : Bool) :
    (Mixed.series s d top : Rat) =
      (scaleD d : Rat) * (centered s d hs).partialSum top 6 := by
  rw [Mixed.series, R_cast, Params.partialSum, box_groups, ← R_left]
  apply R_ext; intro p _
  rw [R_cast, ← R_left]
  exact R_ext _ fun v hv => scaled_block hs (by omega) d p top

theorem error_clear (d : Nat) :
    (Mixed.errorD d : Rat) = (scaleD d : Rat) * Tails.tail 6 := by
  have hh := congrArg (fun z : Nat => (z : Rat)) (Mixed.tail_scaled d)
  simp only [Rat.natCast_mul] at hh
  have he := clear_factor hh (q_clear 49)
  rw [he]
  have h : ((512 : Nat) : Rat) * ((432*2^7+81 : Nat) : Rat) * q 49 = Tails.tail 6 :=
    by decide +kernel
  rw [← h]
  grind


open Dicyclic.Mixed

private theorem clear_gap {a b c d x : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : 1000000 * ((x*c) * (x*b)) + 17 * ((x*b) * (x*d)) < 1000000 * ((x*a) * (x*d))) :
    c/d + 17/1000000 < a/b := by
  have xx : 0 ≤ x*x := by
    cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
    | inl hp => exact Rat.mul_nonneg hp hp
    | inr hp =>
      have hn : 0 ≤ -x := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have ht : c*b + (17/1000000)*(b*d) < a*d := by
    apply Rat.lt_of_mul_lt_mul_right _ xx
    grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
  have := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
  grind

theorem finite_gap {d : Nat} (h : Mixed.gap d) :
    (odd d).upper 6 + 17/1000000 < (even d).lower 6 := by
  unfold Mixed.gap at h
  dsimp only at h
  have hc := Rat.natCast_lt_natCast.mpr h
  simp only [Rat.natCast_add,Rat.natCast_mul,show (10:Nat)^6 = 1000000 by decide,
    Rat.natCast_ofNat,series_clear (s := 0) (by decide),series_clear (s := 1) (by decide),
    error_clear] at hc
  have h0 := (even d).denom_pos 6
  have h1 := (odd d).denom_pos 6
  have ht := tail_pos 6
  have hbb : 0 < (even d).partialSum false 6 + Tails.tail 6 := by grind
  unfold Params.lower Params.upper
  apply clear_gap (x := (Mixed.scaleD d : Rat)) hbb h1
  unfold even odd
  simp only [Rat.mul_add] at hc ⊢
  exact hc

/-- The sole input is exactly the existing kernel certificate
`Dicyclic.Mixed.verified`. The conclusion concerns the infinite positive
series for every even multiplicity, including d > 32. -/
theorem all_even (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (d : Nat) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) :=
  transfer d (finite_gap (verified (min d 32) (Nat.min_le_right _ _)))

end Dicyclic.Tails

end
section -- Variation

/-!
Uniform variation estimate for the positive series (§4). Integer offsets
follow Tails.Params. Common factors independent of all offsets cancel
from the normalized finite and limiting laws. The conditional event test
can be chosen separately for each subset of outcomes.
-/

namespace Dicyclic.Variation

set_option maxHeartbeats 600000
open Dicyclic.Tails

/-- Symmetric absolute error on rational quantities. -/
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e

theorem Close.symm {a b e : Rat} (h : Close a b e) : Close b a e := ⟨h.2,h.1⟩

theorem Close.enlarge {a b e t : Rat} (h : Close a b e) (ht : e ≤ t) :
    Close a b t := by unfold Close at *; grind

theorem Close.scale {a b e t : Rat} (h : Close a b e) (ht : 0 ≤ t) :
    Close (t*a) (t*b) (t*e) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h.1 ht
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 ht
  unfold Close; grind

theorem Close.trans {a b c e f : Rat} (h : Close a b e) (g : Close b c f) :
    Close a c (e+f) := by unfold Close at *; grind

theorem Close.product {a b c d e f u v : Rat}
    (h : Close a b e) (g : Close c d f)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : c ≤ u) (hv : b ≤ v) (he : 0 ≤ e) (hf : 0 ≤ f) :
    Close (a*c) (b*d) (u*e + v*f) := by
  have h1 := (h.scale hc).enlarge (Rat.mul_le_mul_of_nonneg_right hu he)
  have h2 := (g.scale hb).enlarge (Rat.mul_le_mul_of_nonneg_right hv hf)
  rw [Rat.mul_comm c a, Rat.mul_comm c b] at h1
  exact h1.trans h2

theorem P_down {i j : Nat} (h : i ≤ j) : P i ≤ P j + q i := by
  have h1 := (P_relative h).1
  have h2 := Rat.mul_le_mul_of_nonneg_right (P_unit i).2 (q_nn i)
  have h3 := Rat.mul_nonneg (P_unit i).1 (q_nn j)
  grind

theorem P_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (P i) (P j) z := by
  unfold Close
  cases Nat.le_total i j with
  | inl h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn i
    grind
  | inr h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn j
    grind

theorem recip_ge (a : Nat) : 1 ≤ recip a := by
  apply Rat.le_of_mul_le_mul_left _ (P_pos a)
  rw [Rat.mul_one, recip, Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))]
  exact (P_unit a).2

def ratio (i j : Nat) := P i * recip j
theorem ratio_nn (i j : Nat) : 0 ≤ ratio i j := Rat.mul_nonneg (P_unit i).1 (recip_nn j)
theorem ratio_le (i j : Nat) : ratio i j ≤ 4 := by
  have := prod_le (P_unit i).1 (recip_nn j) (P_unit i).2 (recip_bound j)
  rw [Rat.one_mul] at this
  exact this

theorem ratio_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (ratio i j) 1 (4*z) := by
  have hz := Rat.le_trans (q_nn i) hi
  have h := ((P_close hi hj).scale (recip_nn j)).enlarge
    (Rat.mul_le_mul_of_nonneg_right (recip_bound j) hz)
  rw [Rat.mul_comm _ (P i), recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos j))] at h
  exact h

/-- Exact cost of the four ratios after cancelling common products. -/
theorem joint_close {z : Rat} {a b c d e f g h : Nat}
    (ha : q a ≤ z) (hb : q b ≤ z) (hc : q c ≤ z) (hd : q d ≤ z)
    (he : q e ≤ z) (hf : q f ≤ z) (hg : q g ≤ z) (hh : q h ≤ z) :
    Close (ratio a b * (ratio c d * (ratio e f * ratio g h))) 1 (340*z) := by
  have hz := Rat.le_trans (q_nn a) ha
  have step {x y u v : Rat} (hx : Close x 1 u) (hy : Close y 1 v)
      (hn : 0 ≤ x) (hu : x ≤ 4) (he : 0 ≤ u) (hf : 0 ≤ v) :
      Close (x*y) 1 (u+4*v) := by
    have k := hy.product hx hn (by decide +kernel) hu (by decide +kernel : (1:Rat) ≤ 1) hf he
    rw [Rat.mul_comm y x, Rat.one_mul, Rat.one_mul, Rat.add_comm] at k
    exact k
  have h1 := step (ratio_close he hf) (ratio_close hg hh) (ratio_nn _ _) (ratio_le _ _)
    (by grind) (by grind)
  have h2 := step (ratio_close hc hd) h1 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  have h3 := step (ratio_close ha hb) h2 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  exact h3.enlarge (by grind)


/-- D controls all distances of large indices from n/2. -/
def D (i j u v : Int) (t : Nat) :=
  2 + 2*i.natAbs + 2*j.natAbs + 2*u.natAbs + 2*v.natAbs + t

def z (n d : Nat) := q (n/2) / q d

theorem z_pos (n d : Nat) : 0 < z n d :=
  (Rat.lt_div_iff (q_pos d)).mpr (by rw [Rat.zero_mul]; exact q_pos _)

theorem z_bound {i d n : Nat} (h : n/2 ≤ i+d) : q i ≤ z n d := by
  apply Rat.le_of_mul_le_mul_right _ (q_pos d)
  rw [z, Rat.div_mul_cancel (Rat.ne_of_gt (q_pos d)), ← q_add]
  exact q_mono h

def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j

/-- Admissibility i ≤ d+j and u ≤ d+v is included in p.mass. -/
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  0 ≤ B p n i ∧ 0 ≤ B p n u ∧
  (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧
  C p n j ≤ r p n ∧ C p n v ≤ r p n

instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance

def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) :=
  (C p n j - m p - p.h j v t).toNat

def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  ratio n (B p n i).toNat *
    (ratio n (B p n u).toNat *
      (ratio (C p n j).toNat (residual p n j v t) *
        ratio (C p n v).toNat (residual p n v j t)))

theorem corr_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ correction p n i j u v t := by
  unfold correction
  repeat' first | apply ratio_nn | apply Rat.mul_nonneg

theorem corr_pos (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 < correction p n i j u v t := by
  unfold correction ratio
  repeat' first | apply Rat.mul_pos | apply P_pos | apply recip_pos

theorem nearby (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let err := z n (D i j u v t)
    q (B p n i).toNat ≤ err ∧ q (B p n u).toNat ≤ err ∧
    Close (correction p n i j u v t) 1 (340*err) := by
  have he := p.he
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · unfold correction
    apply joint_close
    all_goals apply z_bound
    all_goals simp only [residual, B, C, r, m, D, Params.h]
    all_goals omega -splitNatAbs

theorem outside {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : ¬valid p n i j u v t) : 1 ≤ z n (D i j u v t) := by
  rw [← q_zero]
  apply z_bound
  have he := p.he
  unfold valid B C r m Params.h at h
  unfold D
  omega -splitNatAbs

/-- All potentially nonzero tuples fit in the radius-r box. -/
theorem in_box {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : valid p n i j u v t) (h1 : p.ok i j) (h2 : p.ok u v) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold valid B C r m Params.h at h
  unfold Params.ok at h1 h2
  unfold r m
  omega


def G (i : Int) := q i.natAbs

theorem Gs (n : Nat) : sum (signed n) G + 2*q n = 3 := by
  induction n with
  | zero => rw [signed, sum, sum]; decide +kernel
  | succ n ih =>
    rw [signed, sum, sum]
    have h1 : G (n+1) = q (n+1) := by unfold G; congr
    have h2 : G (-(n+1)) = q (n+1) := by unfold G; congr
    rw [h1,h2,q_step]
    grind

theorem Gu (n : Nat) : sum (unsigned n) q + q n = 2 := by
  induction n with
  | zero => rw [unsigned, sum, sum]; decide +kernel
  | succ n ih => rw [unsigned, sum, q_step]; grind

def geometric : Kernel := fun i j u v t => G i * (G j * (G u * (G v * q t)))

theorem geom_nn (i j u v : Int) (t : Nat) : 0 ≤ geometric i j u v t := by
  unfold geometric G
  repeat' first | apply q_nn | apply Rat.mul_nonneg

theorem geom_sum (n : Nat) : box n geometric ≤ 162 := by
  have h := Gs n
  have h' := Gu n
  have hn := q_nn n
  have hp : sum (signed n) G ≤ 3 := by grind
  have hu : sum (unsigned n) q ≤ 2 := by grind
  have h1 : 0 ≤ sum (signed n) G := sum_nonneg _ fun _ _ => q_nn _
  have h2 : 0 ≤ sum (unsigned n) q := sum_nonneg _ fun _ _ => q_nn _
  simp only [box, geometric, sum_left, sum_right]
  have f {x y : Rat} (hx : 0 ≤ x) (he : x ≤ y) :
      0 ≤ sum (signed n) G * x ∧ sum (signed n) G * x ≤ 3*y :=
    ⟨Rat.mul_nonneg h1 hx, prod_le h1 hx hp he⟩
  have z1 := f h2 hu
  have z2 := f z1.1 z1.2
  have z3 := f z2.1 z2.2
  exact Rat.le_trans (f z3.1 z3.2).2 (by decide +kernel)

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem gaussian_geom {a : Int} (ha : -1 ≤ a) (hb : a ≤ 1) (i : Int) :
    gauss a i ≤ 16 * (q (2*i.natAbs) * G i) := by
  have he : 2*i.natAbs + i.natAbs ≤ (i*(i+a)).toNat + 4 := by
    have h : 3*(i.natAbs : Int) ≤ i*(i+a)+4 := by
      by_cases h : 0 ≤ i
      · have := Int.mul_le_mul_of_nonneg_left ha h
        have := sq (i-2)
        rw [Int.natAbs_of_nonneg h]
        grind
      · have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ -i by omega)
        have := sq (i+2)
        rw [← Int.natAbs_neg i, Int.natAbs_of_nonneg (by omega)]
        grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 4 = 1/16 by decide +kernel] at h
  unfold gauss G
  grind

theorem square_geom (t : Nat) : square t ≤ 2*(q t * q t) := by
  have he : t+t ≤ t*t+1 := by
    have := sq (t-1)
    have h : (t:Int)+t ≤ t*t+1 := by grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 1 = 1/2 by decide +kernel] at h
  unfold square
  grind


/-- Summability with exponential slack, uniform over both lattice translates. -/
theorem tilted (p : Params) (i j u v : Int) (t : Nat) :
    p.mass i j u v t ≤ 134217728 * q (D i j u v t) * geometric i j u v t := by
  apply Rat.le_trans (p.mass_dom i j u v t)
  have h1 (x : Int) := gaussian_geom (a := p.A)
    (by unfold Params.A; have := p.hs; omega) (by unfold Params.A; omega) x
  have h2 (x : Int) := gaussian_geom (a := p.C)
    (by unfold Params.C; have := p.hs; have := p.he; omega) (by unfold Params.C; omega) x
  have h3 {x y a b : Rat} (hx : 0 ≤ x) (h : x ≤ a) (g : 0 ≤ y ∧ y ≤ b) :
      0 ≤ x*y ∧ x*y ≤ a*b := ⟨Rat.mul_nonneg hx g.1,prod_le hx g.1 h g.2⟩
  have hg (a k : Int) : 0 ≤ gauss a k := q_nn _
  have g1 := h3 (hg _ _) (h2 v) ⟨show 0 ≤ square t from q_nn _,square_geom t⟩
  have g2 := h3 (hg _ _) (h1 u) g1
  have g3 := h3 (hg _ _) (h2 j) g2
  have g4 := h3 (hg _ _) (h1 i) g3
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g4.2 (by decide +kernel : (0:Rat) ≤ 256))
  unfold D geometric
  rw [q_add, q_add, q_add, q_add, q_add, show q 2 = 1/4 by decide +kernel]
  grind

def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t =>
  if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0

/-- Conditional expectations or indicator probabilities at each coordinate. -/
def Test (g : Kernel) := ∀ i j u v t, 0 ≤ g i j u v t ∧ g i j u v t ≤ 1

def Coupled (p : Params) (n : Nat) (g f : Kernel) : Prop :=
  ∀ i j u v t, valid p n i j u v t → p.ok i j → p.ok u v →
    Close (g i j u v t) (f i j u v t) (q (B p n i).toNat + q (B p n u).toNat)

def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t

def pointBound (n : Nat) := 134217728 * 342 * q (n/2)
def summed (n : Nat) := pointBound n * 162

theorem point_nn (n : Nat) : 0 ≤ pointBound n :=
  Rat.mul_nonneg (by decide +kernel) (q_nn _)

private theorem kernel_estimate {e c f g : Rat} (he : 0 ≤ e)
    (hc : Close c 1 (340*e)) (hg : 0 ≤ g ∧ g ≤ 1) (hgf : Close g f (2*e)) :
    Close (c*g) f (342*e) := by
  have h1 := hc.product hgf hg.1 (by decide +kernel) hg.2
    (by decide +kernel : (1:Rat) ≤ 1) (by grind) (by grind)
  rw [Rat.one_mul] at h1
  exact h1.enlarge (by grind)

theorem point_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (i j u v : Int) (t : Nat) :
    Close (weightTest (finiteWeight p n) g i j u v t)
      (weightTest p.mass f i j u v t) (pointBound n * geometric i j u v t) := by
  let e := z n (D i j u v t)
  have he := Rat.le_of_lt (z_pos n (D i j u v t))
  have hc : p.mass i j u v t * (342 * e) ≤ pointBound n * geometric i j u v t := by
    have hm := Rat.mul_le_mul_of_nonneg_right (tilted p i j u v t)
      (show 0 ≤ 342 * e from Rat.mul_nonneg (by decide +kernel) he)
    apply Rat.le_trans hm
    have hq : e * q (D i j u v t) = q (n/2) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (q_pos _))
    unfold pointBound
    rw [← hq]
    grind
  apply Close.enlarge _ hc
  have hm := p.mass_nn i j u v t
  unfold weightTest finiteWeight
  split
  next hv =>
    by_cases hok : p.ok i j ∧ p.ok u v
    · have hh := nearby p n i j u v t
      have hq : q (B p n i).toNat + q (B p n u).toNat ≤ 2*e := by
        have h1 := hh.1
        have h2 := hh.2.1
        unfold e; grind
      have hu := (hgf i j u v t hv hok.1 hok.2).enlarge hq
      rw [Rat.mul_assoc]
      exact (kernel_estimate he hh.2.2 (hg i j u v t) hu).scale hm
    · simp only [Params.mass, ite_eq_right hok, Rat.zero_mul, Rat.add_zero, Close]
      exact ⟨Rat.le_refl,Rat.le_refl⟩
  next hv =>
    have ho : 1 ≤ e := outside hv
    have ht := hf i j u v t
    have hx : Close 0 (f i j u v t) (342 * e) := by unfold Close; grind
    have h := hx.scale hm
    rw [Rat.mul_zero] at h
    rw [Rat.zero_mul]
    exact h


theorem sum_add (xs : List α) (f g : α → Rat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => rw [sum, sum, sum, Rat.add_zero]
  | cons i xs ih => rw [sum,sum,sum,ih]; grind

theorem box_add (n : Nat) (f g : Kernel) :
    box n (fun i j u v t => f i j u v t + g i j u v t) = box n f + box n g := by
  simp only [box, sum_add]

theorem sum_close (L : Nat) {g f e : Kernel}
    (h : ∀ i j u v t, Close (g i j u v t) (f i j u v t) (e i j u v t)) :
    Close (box L g) (box L f) (box L e) := by
  constructor
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).1
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).2

theorem event_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (L : Nat) :
    Close (box L (weightTest (finiteWeight p n) g)) (box L (weightTest p.mass f)) (summed n) := by
  have h := sum_close L (e := fun i j u v t => pointBound n * geometric i j u v t)
    (point_estimate hg hf hgf)
  rw [box_left] at h
  exact h.enlarge (Rat.mul_le_mul_of_nonneg_left (geom_sum L) (point_nn n))

def one : Kernel := fun _ _ _ _ _ => 1

theorem one_test : Test one := fun _ _ _ _ _ => by unfold one; decide +kernel

theorem mass_estimate (p : Params) (n L : Nat) :
    Close (box L (finiteWeight p n)) (box L p.mass) (summed n) := by
  have hh : Coupled p n one one := by
    intro i j u v t _ _ _
    have h := q_nn (B p n i).toNat
    have h' := q_nn (B p n u).toNat
    unfold Close one
    grind
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest, one, Rat.mul_one]
  simpa only [eq] using event_estimate one_test one_test hh L

private theorem signed_mem (n : Nat) {i : Int} (hi : i ∈ signed n) :
    i.natAbs ≤ n := by
  induction n with
  | zero => simp only [signed,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [signed, List.mem_cons] at hi
    rcases hi with rfl | rfl | h
    · omega
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem unsigned_mem (n : Nat) {i : Nat} (hi : i ∈ unsigned n) :
    i ≤ n := by
  induction n with
  | zero => simp only [unsigned,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [unsigned, List.mem_cons] at hi
    rcases hi with rfl | h
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem sum_eq (xs : List α) {g f : α → Rat} (h : ∀ i ∈ xs, g i = f i) :
    sum xs g = sum xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum,sum,h a (by simp), ih fun i hi => h i (by simp [hi])]

theorem signed_cut {R L : Nat} (h : R ≤ L) (f : Int → Rat) :
    sum (signed L) (fun i => if i.natAbs ≤ R then f i else 0) = sum (signed R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (signed_mem R hi)
  | @step L h ih =>
    have hL : R ≤ L := h
    rw [signed,sum,sum,ite_eq_right (by omega),ite_eq_right (by omega),ih,Rat.zero_add,Rat.zero_add]

theorem unsigned_cut {R L : Nat} (h : R ≤ L) (f : Nat → Rat) :
    sum (unsigned L) (fun i => if i ≤ R then f i else 0) = sum (unsigned R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (unsigned_mem R hi)
  | @step L h ih =>
    rw [unsigned,sum,ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_le h)),ih,Rat.zero_add]

def mask (R : Nat) (f : Kernel) : Kernel := fun i j u v t =>
  if i.natAbs ≤ R then
    if j.natAbs ≤ R then
      if u.natAbs ≤ R then
        if v.natAbs ≤ R then
          if t ≤ R then f i j u v t else 0
        else 0
      else 0
    else 0
  else 0

theorem box_mask {R L : Nat} (h : R ≤ L) (f : Kernel) :
    box L (mask R f) = box R f := by
  have pull {α : Type} (xs : List α) (c : Prop) [Decidable c] (g : α → Rat) :
      sum xs (fun i => if c then g i else 0) = if c then sum xs g else 0 := by
    split
    next => rfl
    next =>
      induction xs with
      | nil => rfl
      | cons a xs ih => rw [sum,ih,Rat.add_zero]
  unfold box mask
  simp only [pull, unsigned_cut h, signed_cut h]


theorem support {p : Params} {n : Nat} (i j u v : Int) (t : Nat)
    (h : finiteWeight p n i j u v t ≠ 0) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold finiteWeight Params.mass at h
  split at h
  next hv =>
    split at h
    next hi => exact in_box hv hi.1 hi.2
    next => rw [Rat.zero_mul] at h; contradiction
  next => contradiction

theorem finite_box {p : Params} {n L : Nat} (h : r p n ≤ L) (f : Kernel) :
    box L (weightTest (finiteWeight p n) f) = box (r p n) (weightTest (finiteWeight p n) f) := by
  rw [← box_mask h]
  apply congrArg (box L)
  funext i j u v t
  by_cases hx : finiteWeight p n i j u v t = 0
  · simp only [mask,weightTest,hx,Rat.zero_mul,ite_self]
  · obtain ⟨h1,h2,h3,h4,h5⟩ := support i j u v t hx
    simp only [mask,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,ite_eq_left h4,ite_eq_left h5]

theorem finite_box_mass {p : Params} {n L : Nat} (h : r p n ≤ L) :
    box L (finiteWeight p n) = box (r p n) (finiteWeight p n) := by
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  simpa only [eq] using finite_box h one

theorem weight_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ finiteWeight p n i j u v t := by
  unfold finiteWeight
  split
  · exact Rat.mul_nonneg (p.mass_nn ..) (corr_nn ..)
  · exact Rat.le_refl

theorem zero_mass (p : Params) : 1 ≤ p.mass 0 0 0 0 0 := by
  have yes : p.ok 0 0 := by unfold Params.ok; omega
  have hh : p.h 0 0 0 = 0 := by unfold Params.h; omega
  have hx : p.mass 0 0 0 0 0 =
      (recip 0 * recip (p.k 0 0 0)) * (recip (p.gap 0 0) * recip (p.gap 0 0)) := by
    simp only [Params.mass, ite_eq_left (And.intro yes yes), Params.bare, gauss, hh,
      Int.zero_mul,Int.toNat_zero,Nat.zero_mul,q_zero,Rat.one_mul]
  have g {x y : Rat} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x*y := by
    have h := prod_le (by decide +kernel : (0:Rat) ≤ 1) (by decide +kernel) hx hy
    rw [Rat.one_mul] at h
    exact h
  rw [hx]
  exact g (g (recip_ge _) (recip_ge _)) (g (recip_ge _) (recip_ge _))

theorem mass_lower (p : Params) (L : Nat) : 1 ≤ box L p.mass := by
  have h := box_mono (f := p.mass) (Nat.zero_le L) p.mass_nn
  apply Rat.le_trans _ h
  simp only [box,signed,unsigned,sum,Rat.add_zero]
  exact zero_mass p

theorem finite_pos (p : Params) {n : Nat} (hn : 2 ≤ n) (L : Nat) :
    0 < box L (finiteWeight p n) := by
  have h := box_mono (f := finiteWeight p n) (Nat.zero_le L) (weight_nn p n)
  have hz : 0 < box 0 (finiteWeight p n) := by
    have hv : valid p n 0 0 0 0 0 := by
      have he := p.he
      unfold valid B C Params.h r m
      omega
    simp only [box,signed,unsigned,sum,Rat.add_zero,finiteWeight,ite_eq_left hv]
    exact Rat.mul_pos (by have := zero_mass p; grind) (corr_pos ..)
  grind

theorem test_box {w f : Kernel} (hw : ∀ i j u v t, 0 ≤ w i j u v t) (hf : Test f) (L : Nat) :
    0 ≤ box L (weightTest w f) ∧ box L (weightTest w f) ≤ box L w := by
  constructor
  · exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun t _ =>
        Rat.mul_nonneg (hw i j u v t) (hf i j u v t).1
  · apply box_cmp
    intro i _ j _ u _ v _ t _
    have h := Rat.mul_le_mul_of_nonneg_left (hf i j u v t).2 (hw i j u v t)
    rw [Rat.mul_one] at h
    exact h


def finiteMean (p : Params) (n : Nat) (g : Kernel) :=
  box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)

/-- Infinite normalized positive series, tested against a conditional event. -/
def limitCut (p : Params) (f : Kernel) (y : Rat) :=
  ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧
    y*b < box L (weightTest p.mass f)

/-- Absolute deviation at most e from x in terms of rational cuts. -/
def Within (cut : Rat → Prop) (x e : Rat) :=
  (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)

theorem full_event (p : Params) (y : Rat) : limitCut p one y ↔ y < 1 := by
  have eq : weightTest p.mass one = p.mass := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  unfold limitCut
  rw [eq]
  constructor
  · rintro ⟨L,b,hb,hu,hy⟩
    have h := hu L
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro hy
    obtain ⟨L,hL⟩ := tail_small (1-y) (by grind)
    have ht := hL L (Nat.le_refl _)
    have hm := mass_lower p L
    have hp := tail_pos L
    refine ⟨L,_,show 0 < box L p.mass + tail L by grind, p.all_boxes false L,?_⟩
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hy) (Rat.le_of_lt hp)
    have h2 := Rat.mul_le_mul_of_nonneg_right hm (show 0 ≤ 1-y by grind)
    grind

theorem event_mono {p : Params} {f : Kernel} (hf : Test f) {L R : Nat} (h : L ≤ R) :
    box L (weightTest p.mass f) ≤ box R (weightTest p.mass f) :=
  box_mono h fun i j u v t => Rat.mul_nonneg (p.mass_nn ..) (hf i j u v t).1

theorem finite_unit {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n) (hg : Test g) :
    0 ≤ finiteMean p n g ∧ finiteMean p n g ≤ 1 := by
  have hp := finite_pos p hn (r p n)
  have h := test_box (weight_nn p n) hg (r p n)
  unfold finiteMean
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> grind

private theorem normalized {a b c d e : Rat} (hb : 0 < b) (ha : 0 ≤ a ∧ a ≤ b)
    (h : Close a c e) (g : Close b d e) : Close (a/b*d) c (2*e) := by
  have hx : 0 ≤ a/b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    exact ha.1
  have hy : a/b ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul]
    exact ha.2
  have he : 0 ≤ e := by unfold Close at h; grind
  have h1 := (g.symm.scale hx).enlarge (Rat.mul_le_mul_of_nonneg_right hy he)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul] at h1
  exact (h1.trans h).enlarge (by grind)

theorem large_box {p : Params} {n L : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (hL : r p n ≤ L) :
    Close (finiteMean p n g * box L p.mass) (box L (weightTest p.mass f)) (2*summed n) := by
  have ha := event_estimate hg hf hgf L
  have hb := mass_estimate p n L
  rw [finite_box hL] at ha
  rw [finite_box_mass hL] at hb
  exact normalized (finite_pos p hn _) (test_box (weight_nn p n) hg _) ha hb

/-- Uniform in the number of short factors and in the chosen event.
The conditional discrepancy is the surjectivity-conditioning error.
The constant, while deliberately generous, is entirely explicit. -/
theorem uniform_tv {p : Params} {n : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) :
    Within (limitCut p f) (finiteMean p n g) (2*summed n) := by
  have hx := finite_unit (p := p) hn hg
  have he : 0 ≤ 2*summed n := Rat.mul_nonneg (by decide +kernel)
    (Rat.mul_nonneg (point_nn n) (by decide +kernel))
  constructor
  · rintro y ⟨j,b,hb,hu,hy⟩
    let L := r p n + j
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).2
    have h2 := event_mono (p := p) hf (show j ≤ L by unfold L; omega)
    have h3 := Rat.mul_le_mul_of_nonneg_left (hu L) hx.1
    have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (mass_lower p L) (hu L)) he
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro y hy
    obtain ⟨j,hj⟩ := tail_small (finiteMean p n g - 2*summed n - y) (by grind)
    let L := r p n + j
    have ht := hj L (by unfold L; omega)
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).1
    have h2 := mass_lower p L
    have hp := tail_pos L
    have h3 := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind) (Rat.le_of_lt hp)
    have h4 := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ finiteMean p n g - y by grind)
    refine ⟨L, _, show 0 < box L p.mass + tail L by grind, p.all_boxes false L, ?_⟩
    grind

theorem geometric_rate (n : Nat) : 2*summed n = 14872398004224 * q (n/2) := by
  unfold summed pointBound; grind

theorem original (p : Params) : limitCut p p.F = p.meanCut := by rfl


/-- Extra finite factors in the two flag weights and intersection
distribution. Here a = c-m and a' = c'-m. -/
def flagFactor (n b c a : Nat) := P n * P c * recip a * recip (n-a) * recip b

def interFactor (n a a' h : Nat) :=
  P a * P (n-a) * P a' * P (n-a') * recip (a-h) * recip (a'-h) * recip n

theorem P_cancel (i : Nat) : P i * recip i = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos _))

theorem cancel (n b c a b' c' a' h : Nat) :
    P n * (flagFactor n b c a * flagFactor n b' c' a' * interFactor n a a' h) =
      ratio n b * (ratio n b' * (ratio c (a-h) * ratio c' (a'-h))) := by
  unfold ratio flagFactor interFactor
  have := P_cancel n
  have := P_cancel a
  have := P_cancel a'
  have := P_cancel (n-a)
  have := P_cancel (n-a')
  grind

def a (p : Params) (n : Nat) (j : Int) := (C p n j - m p).toNat

theorem finite_formula (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let f := flagFactor n (B p n i).toNat (C p n j).toNat (a p n j)
    let g := flagFactor n (B p n u).toNat (C p n v).toNat (a p n v)
    let h := interFactor n (a p n j) (a p n v) (p.h j v t)
    finiteWeight p n i j u v t =
      if valid p n i j u v t then p.mass i j u v t * (P n * (f*g*h)) else 0 := by
  dsimp only
  have he : p.h v j t = p.h j v t := by unfold Params.h; omega
  have h1 : residual p n j v t = a p n j - p.h j v t := by unfold residual a; omega
  have h2 : residual p n v j t = a p n v - p.h j v t := by unfold residual a; rw [he]; omega
  unfold finiteWeight correction
  rw [h1,h2,cancel]

theorem offset_id {p : Params} {n : Nat} (hs : r p n % 2 = p.s)
    {i j u v : Int} {t : Nat} (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) :
    let a₁ := a p n j
    let a₂ := a p n v
    a₁ ≤ n ∧ a₂ ≤ n ∧ p.h j v t ≤ a₁ ∧ p.h j v t ≤ a₂ ∧
    p.k j v t + a₁ + a₂ = n + p.h j v t ∧
    (B p n i).toNat + p.gap i j = (C p n j).toNat ∧
    (B p n u).toNat + p.gap u v = (C p n v).toNat := by
  dsimp only
  unfold valid at hv
  unfold Params.ok at hi hu
  simp only [a,B,C,r,m,Params.gap,Params.h,Params.k] at *
  omega

theorem mean_error {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) :
    Within p.meanCut (finiteMean p n g) (14872398004224 * q (n/2)) := by
  rw [← geometric_rate]
  exact uniform_tv hn hg (fun _ _ _ _ _ => factor_unit _ _ _) hgf


/-- Unnormalized probability at |h-k|=d and t=min(h,k). -/
def piTerm (d t : Nat) :=
  q (t*(t+d)) * (recip t * recip (t+d))

def piSum (d L : Nat) := sum (unsigned L) (piTerm d)

theorem pi_zero (d : Nat) : piTerm d 0 = recip d := by
  unfold piTerm
  rw [Nat.zero_mul, Nat.zero_add, q_zero, show recip 0 = 1 by decide +kernel,
    Rat.one_mul,Rat.one_mul]

theorem pi_nn (d t : Nat) : 0 ≤ piTerm d t :=
  Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (recip_nn _) (recip_nn _))

theorem pi_le (d t : Nat) : piTerm d t ≤ 16*q (t*(t+d)) := by
  have hu := prod_le (recip_nn _) (recip_nn _) (recip_bound t) (recip_bound (t+d))
  have h := Rat.mul_le_mul_of_nonneg_left hu (q_nn (t*(t+d)))
  unfold piTerm
  grind

theorem inv_step (a : Nat) : recip (a+1) * (1-q (a+1)) = recip a := by
  have h := P_cancel (a+1)
  have := P_cancel a
  rw [P] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (P_pos a) <;> grind

theorem pi_shift (d t : Nat) :
    piTerm (d+1) t = piTerm d t * q t + piTerm d (t+1) * (1-q (t+1)) := by
  have h0 : t*(t+(d+1)) = t*(t+d)+t := by rw [← Nat.add_assoc, Nat.mul_succ]
  have h1 : (t+1)*(t+1+d) = t*(t+(d+1)) + (t+d+1) := by
    rw [Nat.succ_mul, show t+1+d = t+d+1 by omega, Nat.add_assoc]
  unfold piTerm
  rw [h1,h0,show t+1+d = t+d+1 by omega,show t+(d+1) = t+d+1 by omega,
    q_add _ (t+d+1),q_add _ t]
  have h := inv_step t
  have h' := inv_step (t+d)
  grind

theorem pi_step (d L : Nat) :
    piSum (d+1) L = piSum d L + piTerm d (L+1)*(1-q (L+1)) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero]
    rw [pi_shift,q_zero,Rat.mul_one]
  | succ L ih =>
    have h (a : Nat) : piSum a (L+1) = piTerm a (L+1) + piSum a L := by
      unfold piSum; rw [unsigned,sum]
    rw [h,h,ih,pi_shift d (L+1)]
    grind

theorem pi_distance (d L a : Nat) :
    piSum d L ≤ piSum (d+a) L ∧
    piSum (d+a) L ≤ piSum d L + (a:Rat) * (16*q ((L+1)*(L+1))) := by
  induction a with
  | zero => simp only [Nat.add_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ a ih =>
    have h : (L+1)*(L+1) ≤ (L+1)*(L+1+(d+a)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hu := q_mono h
    have hb := pi_le (d+a) (L+1)
    have hn := pi_nn (d+a) (L+1)
    have h1 := Rat.mul_nonneg hn (q_nn (L+1))
    have h2 := Rat.mul_le_mul_of_nonneg_left (q_one (L+1)) hn
    rw [← Nat.add_assoc, pi_step, Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem pi_range (d L : Nat) :
    recip d ≤ piSum d L ∧ piSum d L ≤ recip d + 16 * q d * (1 - q L) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero,pi_zero,q_zero]
    grind
  | succ L ih =>
    have h : d+(L+1) ≤ (L+1)*(L+1+d) := by rw [Nat.succ_mul]; omega
    have hu := q_mono h
    rw [q_add, q_step] at hu
    have hb := pi_le d (L+1)
    have hn := pi_nn d (L+1)
    have hh : piSum d (L+1) = piTerm d (L+1) + piSum d L := by
      unfold piSum; rw [unsigned,sum]
    rw [hh,q_step]
    grind


private theorem q_little (L : Nat) : (L : Rat) * q ((L+1)*(L+1)) ≤ q L := by
  have hp : L ≤ 2^L := by
    induction L with
    | zero => exact Nat.zero_le _
    | succ L ih =>
      have := Nat.two_pow_pos L
      rw [Nat.pow_succ]; omega
  have hs : L+L ≤ (L+1)*(L+1) := by rw [Nat.succ_mul,Nat.mul_succ]; omega
  have hq := q_mono hs
  rw [q_add] at hq
  apply Rat.le_trans (prod_le Rat.natCast_nonneg (q_nn _) (Rat.natCast_le_natCast.mpr hp) hq)
  rw [← Rat.mul_assoc, q_clear, Rat.one_mul]
  exact Rat.le_refl

theorem pi_close (d L : Nat) : Close (piSum d L) (recip L) (32*q L) := by
  have hh := pi_distance d L L
  have h1 := pi_range (d+L) L
  have h2 := recip_pair (show L ≤ d+L by omega)
  have h3 := Rat.mul_le_mul_of_nonneg_left (recip_bound (d+L)) (q_nn L)
  have h4 := q_little L
  have h5 := q_mono (show L ≤ d+L by omega)
  have h6 := Rat.mul_nonneg (q_nn (d+L)) (q_nn L)
  have h7 := q_nn L
  unfold Close
  grind

theorem pi_normalized (d L : Nat) : Close (P L * piSum d L) 1 (32*q L) := by
  have h := (pi_close d L).scale (P_unit L).1
  rw [P_cancel] at h
  have hx := Rat.mul_le_mul_of_nonneg_right (P_unit L).2
    (show 0 ≤ 32*q L by exact Rat.mul_nonneg (by decide +kernel) (q_nn _))
  rw [Rat.one_mul] at hx
  exact h.enlarge hx

theorem q_small (x : Rat) (hx : 0 < x) : ∃ L : Nat, ∀ n, L ≤ n → 32*q n < x := by
  let L := (32 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((32 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (32 / x)
  have h : 32 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    clear hn hn' h hu
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step,Rat.natCast_add,Rat.natCast_ofNat]
      grind
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

/-- The positive sum over h-k fixed is exactly 1/P∞, expressed by
equality of the lower cuts of the two increasing partial sequences. -/
theorem pi_mass (d : Nat) (x : Rat) :
    (∃ L, x < piSum d L) ↔ (∃ L, x < recip L) := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (piSum d j - x) (by grind)
    let L := j+n
    have hm : piSum d j ≤ piSum d L :=
      unsigned_mono (Nat.le_add_right _ _) (pi_nn d)
    have he := (pi_close d L).1
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (recip j - x) (by grind)
    let L := j+n
    have hm : recip j ≤ recip L := (recip_pair (Nat.le_add_right _ _)).1
    have he := (pi_close d L).2
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩

theorem pi_limit (d : Nat) (ε : Rat) (hε : 0 < ε) :
    ∃ N, ∀ L, N ≤ L → Close (P L * piSum d L) 1 ε := by
  obtain ⟨N,hN⟩ := q_small ε hε
  exact ⟨N,fun L hL => (pi_normalized d L).enlarge (Rat.le_of_lt (hN L hL))⟩

theorem pi_coordinate (p : Params) (j v : Int) (t : Nat) :
    piTerm (j+v-p.s-p.e).natAbs t =
      q (p.h j v t * p.k j v t) * (recip (p.h j v t) * recip (p.k j v t)) := by
  let d := j+v-p.s-p.e
  have hh : p.h j v t = t+d.natAbs ∧ p.k j v t = t ∨
      p.h j v t = t ∧ p.k j v t = t+d.natAbs := by
    unfold Params.h Params.k d
    omega
  change piTerm d.natAbs _ = _
  unfold piTerm
  rcases hh with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k,Nat.mul_comm t, Rat.mul_comm (recip t)]
  · rw [h,k]

end Dicyclic.Variation

end
section -- Newton

/-! Gaussian binomial expansion of the probability generating function.
The row recursion is [n+1,t] = 2^t [n,t] + [n,t-1]. -/
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]

def g : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => (2:R)^(t+1) * g n (t+1) + g n t

theorem above (n t : Nat) (h : n < t) : (g n t : R) = 0 := by
  induction n generalizing t with
  | zero => cases t with
    | zero => omega
    | succ t => rfl
  | succ n ih => cases t with
    | zero => omega
    | succ t =>
      rw [g, ih (t+1) (by omega), ih t (by omega)]
      grind

def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)

def eval (z : R) (n : Nat) : Nat → R
  | 0 => 0
  | t+1 => eval z n t + g n t * factor z t

theorem step (z : R) (n t : Nat) :
    eval z (n+1) (t+1) = z*eval z n t + 2^t * g n t * factor z t := by
  induction t with
  | zero => cases n <;> simp only [eval, g, factor] <;> grind
  | succ t ih =>
    rw [eval, ih, g, show eval z n (t+1) = eval z n t + g n t * factor z t by rfl, factor]
    grind

theorem expansion (z : R) (n : Nat) : eval z n (n+1) = z^n := by
  induction n with
  | zero => simp only [eval, g, factor]; grind
  | succ n ih =>
    rw [step z n (n+1), ih, above n (n+1) (by omega)]
    grind

end Dicyclic.Newton

end
section -- MomentLaw

/-!
Moment determinacy for the binary Gaussian coefficients. Interpolate
the point indicators by taking coefficients of the finite Newton
polynomials. The residual is controlled by one higher Gaussian moment.
All expectations are finite rational expectations and real limits are
represented by Cauchy sequences and their lower cuts.
-/
namespace Dicyclic.MomentLaw
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Newton

def prev (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => f k

def point (n k : Nat) : Rat := if n = k then 1 else 0

/-- Coefficient of z^k in the product of (z - 2^j) for j < t. -/
def basis : Nat → Nat → Rat
  | 0 => point 0
  | t+1 => fun k => prev (basis t) k - 2^t * basis t k

/-- Newton series through t-1, coefficient of z^k. -/
def poly (n : Nat) : Nat → Nat → Rat
  | 0 => fun _ => 0
  | t+1 => fun k => poly n t k + g n t * basis t k

theorem poly_next (n t k : Nat) : poly n (t+1) k = poly n t k + g n t * basis t k := rfl

theorem prev_poly (n t k : Nat) :
    prev (poly n (t+1)) k = prev (poly n t) k + g n t * prev (basis t) k := by
  cases k <;> simp only [prev, poly] <;> grind

theorem poly_step (n t k : Nat) :
    poly (n+1) (t+1) k = prev (poly n t) k + 2^t * g n t * basis t k := by
  induction t with
  | zero =>
    have e : (g n 0 : Rat) = 1 := by cases n <;> rfl
    rw [poly_next, g, e, Rat.pow_zero]
    have e' : prev (poly n 0) k = 0 := by cases k <;> rfl
    rw [e',poly];grind
  | succ t ih =>
    rw [poly_next,ih,prev_poly,g,basis]
    grind

theorem interpolate_step (n t k : Nat) :
    poly (n+1) (t+1) k = prev (poly n (t+1)) k - g n t * basis (t+1) k := by
  rw [poly_step,prev_poly,basis]
  grind

theorem poly_zero (t k : Nat) : poly 0 (t+1) k = point 0 k := by
  induction t with
  | zero => rw [poly,poly,g,basis];grind
  | succ t ih => rw [poly_next,ih,g];grind

def majorant (t : Nat) : Rat := (2:Rat)^(Bounds.tri t)

theorem pow_ge (t : Nat) : 1 ≤ (2:Rat)^t := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ 2^t from Nat.two_pow_pos _)
  rw [Rat.natCast_ofNat,Rat.natCast_pow,Rat.natCast_ofNat] at h
  exact h

theorem pow_nn (t : Nat) : 0 ≤ (2:Rat)^t :=
  Rat.le_trans (by decide +kernel) (pow_ge _)

theorem majorant_next (t : Nat) : majorant (t+1) = majorant t * 2^t * 2 := by
  have e : Bounds.tri (t+1) = Bounds.tri t + (t+1) := by
    unfold Bounds.tri
    rw [show (t+1)*(t+1+1)=t*(t+1)+(t+1)*2 by
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one];omega,
      Nat.add_mul_div_right _ _ (by decide)]
  unfold majorant
  rw [e,Lean.Grind.Semiring.pow_add,Rat.pow_succ,Rat.mul_assoc]

theorem g_nn (n t : Nat) : 0 ≤ (g n t : Rat) := by
  induction n generalizing t with
  | zero => cases t <;> rw [g] <;> decide +kernel
  | succ n ih =>
    cases t with
    | zero => rw [g];decide +kernel
    | succ t =>
      rw [g]
      exact Rat.add_nonneg (Rat.mul_nonneg (pow_nn _) (ih _)) (ih _)

theorem abs_basis (t k : Nat) : Close (basis t k) 0 (majorant t) := by
  induction t generalizing k with
  | zero =>
    have h : majorant 0 = 1 := by decide +kernel
    rw [h,basis]
    unfold Close point;split <;> grind
  | succ t ih =>
    have hn : 0 ≤ majorant t := pow_nn _
    have h1 : Close (prev (basis t) k) 0 (majorant t) := by
      cases k with
      | zero => rw [prev]; unfold Close;grind
      | succ k => exact ih k
    have h2 := (ih k).scale (pow_nn t)
    have h3 := Rat.mul_le_mul_of_nonneg_right (pow_ge t) hn
    rw [basis,majorant_next]
    unfold Close at *
    grind

theorem point_prev (n k : Nat) : point (n+1) k = prev (point n) k := by
  cases k <;> simp [point,prev]

theorem remainder (n t k : Nat) :
    Close (point n k) (poly n t k) (majorant t * g n t) := by
  cases t with
  | zero =>
    have e : (g n 0 : Rat) = 1 := by cases n <;> rfl
    rw [poly,e,show majorant 0 = 1 by decide +kernel]
    unfold Close point;split <;> grind
  | succ t =>
    induction n generalizing k with
    | zero => rw [poly_zero,g];unfold Close;grind
    | succ n ih =>
      have hn := Rat.mul_nonneg (show 0 ≤ majorant (t+1) from pow_nn _) (g_nn n (t+1))
      have h1 : Close (prev (point n) k) (prev (poly n (t+1)) k) (majorant (t+1)*g n (t+1)) := by
        cases k with
        | zero => rw [prev,prev];unfold Close;grind
        | succ k => exact ih k
      have h2 := (abs_basis (t+1) k).scale (g_nn n t)
      have h3 := Rat.mul_le_mul_of_nonneg_right (pow_ge (t+1)) hn
      rw [point_prev,interpolate_step,g]
      unfold Close at *
      grind


/-- Rational finite laws. Total mass one is unnecessary for uniqueness. -/
structure Law where
  radius : Nat
  w : Nat → Rat
  positive : ∀ i, 0 ≤ w i

namespace Law
variable (μ : Law)

def E (f : Nat → Rat) := sum (unsigned μ.radius) (fun i => μ.w i * f i)
def M (t : Nat) := μ.E (fun i => g i t)
def prob (k : Nat) := μ.E (fun i => point i k)
def approximation (t k : Nat) := μ.E (fun i => poly i t k)

theorem E_add (f h : Nat → Rat) : μ.E (fun i => f i + h i) = μ.E f + μ.E h := by
  simp only [E,Rat.mul_add,sum_add]

theorem E_mul (f : Nat → Rat) (c : Rat) : μ.E (fun i => f i * c) = μ.E f * c := by
  simp only [E,← Rat.mul_assoc,sum_right]

theorem E_mono {f h : Nat → Rat} (hf : ∀ i, f i ≤ h i) : μ.E f ≤ μ.E h :=
  sum_mono _ (fun i _ => Rat.mul_le_mul_of_nonneg_left (hf i) (μ.positive i))

theorem M_nn (t : Nat) : 0 ≤ μ.M t :=
  sum_nonneg _ fun i _ => Rat.mul_nonneg (μ.positive i) (g_nn i t)

theorem expected_error (t k : Nat) :
    Close (μ.prob k) (μ.approximation t k) (μ.M t * majorant t) := by
  unfold Close prob approximation M
  constructor
  · rw [← E_mul,← E_add]
    exact μ.E_mono (fun i => by rw [Rat.mul_comm _ (majorant t)]; exact (remainder i t k).1)
  · rw [← E_mul,← E_add]
    exact μ.E_mono (fun i => by rw [Rat.mul_comm _ (majorant t)]; exact (remainder i t k).2)

theorem approximation_step (t k : Nat) :
    μ.approximation (t+1) k = μ.approximation t k + μ.M t * basis t k := by
  unfold approximation M
  rw [← E_mul,← E_add]
  rfl

theorem approximation_zero (k : Nat) : μ.approximation 0 k = 0 := by
  unfold approximation E
  simp only [poly,Rat.mul_zero]
  induction unsigned μ.radius with
  | nil => rfl
  | cons a xs ih => rw [sum,Rat.zero_add,ih]

theorem coordinates (k : Nat) :
    μ.prob k = if k ≤ μ.radius then μ.w k else 0 := by
  unfold prob E point
  induction μ.radius with
  | zero =>
    rw [unsigned,sum,sum]
    dsimp only
    by_cases h : k=0
    · subst k;simp only [↓reduceIte,Rat.mul_one,Rat.add_zero,Nat.le_refl]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),Rat.mul_zero,Rat.add_zero]
  | succ n ih =>
    rw [unsigned,sum,ih]
    dsimp only
    by_cases h : k=n+1
    · subst k;rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left (by omega),Rat.mul_one,Rat.add_zero]
    · rw [ite_eq_right (by omega),Rat.mul_zero,Rat.zero_add]
      split <;> split <;> first | rfl | omega

end Law

def Together (f h : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Close (f n) (h n) ε

def Matched (μ ν : Nat → Law) := ∀ t, Together (fun n => (μ n).M t) (fun n => (ν n).M t)

theorem Together.add {f g h k : Nat → Rat} (hf : Together f g) (hh : Together h k) :
    Together (fun n => f n + h n) (fun n => g n + k n) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf (ε/2) (by grind)
  obtain ⟨M,hM⟩ := hh (ε/2) (by grind)
  refine ⟨N+M,fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  unfold Close at *;grind

theorem Together.mul {f g : Nat → Rat} (hf : Together f g) (c : Rat) :
    Together (fun n => f n*c) (fun n => g n*c) := by
  intro ε he
  cases (Rat.le_total : 0 ≤ c ∨ c ≤ 0) with
  | inl hc =>
    have hp : 0 < c+1 := by grind
    obtain ⟨N,hN⟩ := hf (ε/(c+1)) ((Rat.lt_div_iff hp).mpr (by grind))
    refine ⟨N,fun n hn => ?_⟩
    have h := (hN n hn).scale hc
    have hg := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
    have hb : 0 < ε/(c+1) := (Rat.lt_div_iff hp).mpr (by grind)
    unfold Close at *;grind
  | inr hc =>
    have hp : 0 < 1-c := by grind
    obtain ⟨N,hN⟩ := hf (ε/(1-c)) ((Rat.lt_div_iff hp).mpr (by grind))
    refine ⟨N,fun n hn => ?_⟩
    have h := (hN n hn).scale (show 0 ≤ -c by grind)
    have hg := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
    have hb : 0 < ε/(1-c) := (Rat.lt_div_iff hp).mpr (by grind)
    unfold Close at *;grind

theorem approximations {μ ν : Nat → Law} (h : Matched μ ν) (t k : Nat) :
    Together (fun n => (μ n).approximation t k) (fun n => (ν n).approximation t k) := by
  induction t with
  | zero =>
    simp only [Law.approximation_zero]
    exact fun _ he => ⟨0,fun _ _ => by unfold Close; grind⟩
  | succ t ih =>
    simp only [Law.approximation_step]
    exact ih.add ((h t).mul (basis t k))


/-- Lemma 5.1 with the exponent rounded toward zero in the
positive power used to clear the inequality. -/
def Growth (μ : Nat → Law) :=
  ∃ (K : Rat) (D : Nat), 0 < K ∧
    ∀ n t, (μ n).M t * (2:Rat)^(3*t*t/4) ≤ K * (2:Rat)^(D*(t+1))

def Small (μ : Nat → Law) :=
  ∀ ε : Rat, 0 < ε → ∃ T : Nat, ∀ t, T ≤ t → ∀ n, (μ n).M t * majorant t ≤ ε

theorem power_mono {i j : Nat} (h : i ≤ j) : (2:Rat)^i ≤ 2^j := by
  have he := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
  rw [Rat.natCast_pow,Rat.natCast_pow,Rat.natCast_ofNat] at he
  exact he

theorem room {D t : Nat} (ht : 8*D+8 ≤ t) :
    Bounds.tri t + t + D*(t+1) ≤ 3*t*t/4 := by
  have h := Nat.mul_le_mul_right t ht
  have h1 : D ≤ D*t := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ t by omega)
    simpa only [Nat.mul_one] using hh
  unfold Bounds.tri
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_assoc 3]
  rw [Nat.add_mul,Nat.mul_assoc 8] at h
  omega

theorem decays {μ : Nat → Law} (h : Growth μ) : Small μ := by
  obtain ⟨K,D,hK,hu⟩ := h
  intro ε he
  obtain ⟨L,hL⟩ := q_small (ε/K) ((Rat.lt_div_iff hK).mpr (by grind))
  refine ⟨L+8*D+8,fun t ht n => ?_⟩
  have h1 := (Rat.lt_div_iff hK).mp (hL t (by omega))
  have h2 := power_mono (room (t := t) (D := D) (by omega))
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 ((μ n).M_nn t)
  have h4 := Rat.le_trans h3 (hu n t)
  rw [Lean.Grind.Semiring.pow_add,Lean.Grind.Semiring.pow_add,Rat.mul_assoc,
    ← Rat.mul_assoc ((μ n).M t), ← Rat.mul_assoc] at h4
  have hp {a : Nat} : 0 < (2:Rat)^a := Rat.pow_pos (by decide +kernel)
  have h5 := Rat.le_of_mul_le_mul_right h4 hp
  have h6 := q_clear t
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at h6
  have h7 := Rat.mul_le_mul_of_nonneg_right h5 (q_nn t)
  rw [Rat.mul_assoc, h6, Rat.mul_one] at h7
  have h8 := Rat.mul_nonneg (q_nn t) (Rat.le_of_lt hK)
  unfold majorant
  grind

/-- Quantitative coefficient inversion. No interchange of infinite sums. -/
theorem coefficients {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Small μ) (hb : Small ν)
    (k : Nat) : Together (fun n => (μ n).prob k) (fun n => (ν n).prob k) := by
  intro ε he
  have hx : 0 < ε/3 := by grind
  obtain ⟨A,hA⟩ := ha _ hx
  obtain ⟨B,hB⟩ := hb _ hx
  let t := A+B
  obtain ⟨N,hN⟩ := approximations hm t k _ hx
  refine ⟨N,fun n hn => ?_⟩
  have h1 := ((μ n).expected_error t k).enlarge (hA t (by unfold t;omega) n)
  have h2 := ((ν n).expected_error t k).enlarge (hB t (by unfold t;omega) n)
  exact ((h1.trans (hN n hn)).trans h2.symm).enlarge (by grind)

theorem probabilities {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Growth μ) (hb : Growth ν)
    (k : Nat) : Together (fun n => (μ n).prob k) (fun n => (ν n).prob k) :=
  coefficients hm (decays ha) (decays hb) k

/-- A real limit represented by its open rational lower cut. -/
def cut (v : Nat → Rat) (x : Rat) :=
  ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → x+ε < v n

theorem Together.cut_eq {f g : Nat → Rat} (h : Together f g) : cut f = cut g := by
  have one {a b : Nat → Rat} (h : Together a b) (x : Rat) (hx : cut a x) : cut b x := by
    obtain ⟨ε,he,N,hN⟩ := hx
    obtain ⟨M,hM⟩ := h (ε/2) (by grind)
    refine ⟨ε/2,by grind,N+M,fun n hn => ?_⟩
    have := hN n (by omega)
    have := (hM n (by omega)).1
    grind
  have hg : Together g f := by
    intro ε he
    obtain ⟨N,hN⟩ := h ε he
    exact ⟨N, fun n hn => (hN n hn).symm⟩
  exact funext fun x => propext ⟨one h x,one hg x⟩

theorem law_eq {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Growth μ) (hb : Growth ν) :
    (fun k => cut (fun n => (μ n).prob k)) = fun k => cut (fun n => (ν n).prob k) :=
  funext fun k => (probabilities hm ha hb k).cut_eq


/-- Cauchy condition for the finite approximants of a moment. -/
def Regular (f : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (f i) (f j) ε

theorem same_moment {f h : Nat → Rat} (hf : Regular f) (hh : Regular h)
    (hc : cut f = cut h) : Together f h := by
  have side {u v : Nat → Rat} {n : Nat} {ε : Rat} (he : 0 < ε)
      (hu : ∀ i, n ≤ i → Close (u i) (u n) (ε/4))
      (hv : ∀ i, n ≤ i → Close (v i) (v n) (ε/4))
      (hc : cut u = cut v) : u n ≤ v n + ε := by
    have hx : cut u (u n - ε/2) := by
      refine ⟨ε/8,by grind,n,fun i hi => ?_⟩
      have := (hu i hi).2
      grind
    rw [hc] at hx
    obtain ⟨δ,hd,N,hN⟩ := hx
    have h1 := (hv (N+n) (by omega)).1
    have h2 := hN (N+n) (by omega)
    grind
  intro ε he
  obtain ⟨N,hN⟩ := hf (ε/4) (by grind)
  obtain ⟨M,hM⟩ := hh (ε/4) (by grind)
  refine ⟨N+M,fun n hn => ?_⟩
  have h1 (i : Nat) (hi : n ≤ i) := hN i n (by omega) (by omega)
  have h2 (i : Nat) (hi : n ≤ i) := hM i n (by omega) (by omega)
  exact ⟨side he h1 h2 hc, side he h2 h1 hc.symm⟩

theorem regular_points {μ : Nat → Law} (hg : Growth μ) (hr : ∀ t, Regular (fun n => (μ n).M t))
    (k : Nat) : Regular (fun n => (μ n).prob k) := by
  have step (t : Nat) : Regular (fun n => (μ n).approximation t k) := by
    induction t with
    | zero =>
      simp only [Law.approximation_zero]
      exact fun _ he => ⟨0,fun _ _ _ _ => by unfold Close;grind⟩
    | succ t ih =>
      intro ε he
      obtain ⟨N,hN⟩ := ih (ε/2) (by grind)
      let A := majorant t
      have ha : 0 < A := Rat.pow_pos (by decide +kernel)
      obtain ⟨M,hM⟩ := hr t (ε/2/A) ((Rat.lt_div_iff ha).mpr (by grind))
      refine ⟨N+M,fun i j hi hj => ?_⟩
      have ho := hN i j (by omega) (by omega)
      have hh := hM i j (by omega) (by omega)
      have hb : Close (basis t k) 0 A := abs_basis t k
      dsimp only at ho hh ⊢
      rw [Law.approximation_step,Law.approximation_step]
      have hd := Rat.div_mul_cancel (a := ε/2) (Rat.ne_of_gt ha)
      have hx := Rat.mul_le_mul_of_nonneg_right hb.1
        (show 0 ≤ ε/2/A from Rat.le_of_lt ((Rat.lt_div_iff ha).mpr (by grind)))
      have hy := Rat.mul_le_mul_of_nonneg_right hb.2
        (show 0 ≤ ε/2/A from Rat.le_of_lt ((Rat.lt_div_iff ha).mpr (by grind)))
      unfold Close at *
      cases (Rat.le_total : 0 ≤ basis t k ∨ basis t k ≤ 0) with
      | inl h =>
        have h1 := Rat.mul_le_mul_of_nonneg_right hh.1 h
        have h2 := Rat.mul_le_mul_of_nonneg_right hh.2 h
        grind
      | inr h =>
        have h1 := Rat.mul_le_mul_of_nonneg_right hh.1 (show 0 ≤ -basis t k by grind)
        have h2 := Rat.mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ -basis t k by grind)
        grind
  intro ε he
  obtain ⟨T,hT⟩ := decays hg (ε/3) (by grind)
  obtain ⟨N,hN⟩ := step T (ε/3) (by grind)
  refine ⟨N,fun i j hi hj => ?_⟩
  have h1 := ((μ i).expected_error T k).enlarge (hT T (Nat.le_refl _) i)
  have h2 := ((μ j).expected_error T k).enlarge (hT T (Nat.le_refl _) j)
  exact ((h1.trans (hN i j hi hj)).trans h2.symm).enlarge (by grind)

/-- Moment determinacy including existence and equality of every
coordinate limit. No Cauchy hypothesis on the coordinates is required. -/
theorem uniqueness {μ ν : Nat → Law} (ha : Growth μ) (hb : Growth ν)
    (ma : ∀ t, Regular (fun n => (μ n).M t))
    (mb : ∀ t, Regular (fun n => (ν n).M t))
    (equal : ∀ t, cut (fun n => (μ n).M t) = cut (fun n => (ν n).M t)) :
    ∀ k, Regular (fun n => (μ n).prob k) ∧ Regular (fun n => (ν n).prob k) ∧
      cut (fun n => (μ n).prob k) = cut (fun n => (ν n).prob k) := by
  have hm : Matched μ ν := fun t => same_moment (ma t) (mb t) (equal t)
  exact fun k => ⟨regular_points ha ma k,regular_points hb mb k,(probabilities hm ha hb k).cut_eq⟩

end Dicyclic.MomentLaw

end
section -- MomentTail

/-!
Uniform Gaussian moment estimate. The count for one fixed superspace
gives a two-dimensional tilted weight. Splitting the tilt into the
two nearest integers gives an integral bound with coefficient 3/4
uniform in the ambient rank and the order of the moment.
-/
namespace Dicyclic.MomentTail

set_option maxHeartbeats 600000
open Dicyclic.InternalBounds Dicyclic.Flags

/-- For a fixed codimension t superspace containing the forced m-space,
a=c-m is the free dimension of V and b is the dimension of U.
The weight includes all lifts and all coset choices. -/
def cellT (n m t a b : Nat) :=
  if a ≤ n-t ∧ b ≤ m+a then
    gauss (n-t) a * gauss (m+a) b * 2^(b*(n-a)+(n+m-b)+(n-a))
  else 0

def count (n m t : Nat) :=
  if t ≤ n then totalTo (fun a => totalTo (cellT n m t a) (n+m)) n else 0

def marked (n m t : Nat) :=
  if t ≤ n then gauss n t * count n m t * count n m t else 0

def weightPow (n m t a b : Nat) :=
  a*(n-t-a) + b*(m+a-b) + (b*(n-a)+(n+m-b)+(n-a))

theorem cell_bound {n m t a b : Nat} (ha : a ≤ n-t) (hb : b ≤ m+a) :
    2^weightPow n m t a b ≤ cellT n m t a b ∧
    cellT n m t a b ≤ 16*2^weightPow n m t a b := by
  rw [cellT,ite_eq_left (And.intro ha hb),weightPow,Nat.pow_add,Nat.pow_add]
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (lower_gauss ha) (lower_gauss hb))
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (upper_gauss ha) (upper_gauss hb)))
    exact Nat.le_of_eq (by grind)

theorem exact_weight {n m t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ m+a) :
    weightPow n m t a b + a*t = (a+1)*(n-a) + (b+1)*(n+m-b) := by
  have h1 : a*(n-t-a) + a*t = a*(n-a) := by rw [← Nat.mul_add,show n-t-a+t=n-a by omega]
  have h2 : b*(m+a-b)+b*(n-a) = b*(n+m-b) := by rw [← Nat.mul_add,show m+a-b+(n-a)=n+m-b by omega]
  unfold weightPow
  rw [Nat.add_mul a, Nat.add_mul b,Nat.one_mul,Nat.one_mul]
  omega

theorem split_tilt {n m t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ m+a) :
    weightPow n m t a b ≤
      (t+(t/2)*m) + (a+1)*(n-(t-t/2)-a) + (b+1)*(n+m-t/2-b) := by
  have he := exact_weight ht ha hb
  have h1 : (a+1)*(n-(t-t/2)-a)+(a+1)*(t-t/2) = (a+1)*(n-a) := by
    rw [← Nat.mul_add,show n-(t-t/2)-a+(t-t/2) = n-a by omega]
  have h2 : (b+1)*(n+m-t/2-b)+(b+1)*(t/2) = (b+1)*(n+m-b) := by
    rw [← Nat.mul_add,show n+m-t/2-b+t/2 = n+m-b by omega]
  have h3 : a*(t-t/2)+a*(t/2) = a*t := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 := Nat.mul_le_mul_right (t/2) hb
  rw [Nat.add_mul,Nat.mul_comm m] at h4
  rw [Nat.add_mul a (1:Nat) (t-t/2), Nat.one_mul] at h1
  rw [Nat.add_mul b (1:Nat) (t/2), Nat.one_mul] at h2
  omega

theorem dominated (n m t a b : Nat) (ht : t ≤ n) :
    cellT n m t a b ≤ 16 * 2^(t+t/2*m) * bump 1 (n-(t-t/2)) a * bump 1 (n+m-t/2) b := by
  by_cases h : a ≤ n-t ∧ b ≤ m+a
  · apply Nat.le_trans (cell_bound h.1 h.2).2
    unfold bump
    rw [Nat.mul_assoc, Nat.mul_assoc 16, ← Nat.pow_add, ← Nat.pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (show 0 < 2 by decide)
    have := split_tilt ht h.1 h.2
    omega
  · rw [cellT,ite_eq_right h];exact Nat.zero_le _


theorem trim {r n : Nat} {f : Nat → Nat} (h : r ≤ n)
    (hf : ∀ i, r < i → f i = 0) : totalTo f n = totalTo f r := by
  induction h with
  | refl => rfl
  | @step j hj ih =>
    rw [totalTo,hf (j+1) (Nat.lt_succ_of_le hj),Nat.add_zero,ih]

theorem trimmed (n m t : Nat) (ht : t ≤ n) :
    count n m t =
      totalTo (fun a => totalTo (cellT n m t a) (n+m-t/2)) (n-(t-t/2)) := by
  rw [count,ite_eq_left ht]
  have h1 (a : Nat) (ha : n-(t-t/2) < a) : totalTo (cellT n m t a) (n+m) = 0 :=
    total_zero fun b _ => by rw [cellT,ite_eq_right (by omega)]
  rw [trim (Nat.sub_le _ _) h1]
  apply total_eq; intro a _
  exact trim (Nat.sub_le _ _) (fun b hb => by rw [cellT,ite_eq_right (by omega)])

def tilt (n m t : Nat) :=
  t+t/2*m + center (n-(t-t/2)+1) + center (n+m-t/2+1)

theorem count_bound (n m t : Nat) (ht : t ≤ n) : count n m t ≤ 256*2^tilt n m t := by
  rw [trimmed _ _ _ ht]
  let r0 := n-(t-t/2)
  let r1 := n+m-t/2
  let d := 16*2^(t+t/2*m)
  have h (a : Nat) : totalTo (cellT n m t a) r1 ≤
      (d * (4*2^center (r1+1))) * bump 1 r0 a := by
    have h1 : totalTo (cellT n m t a) r1 ≤
        (d*bump 1 r0 a)*totalTo (bump 1 r1) r1 := by
      rw [← total_mul]
      exact total_le fun b _ => dominated n m t a b ht
    apply Nat.le_trans h1
    rw [Nat.mul_right_comm d]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bump_sum 1 r1 (Nat.le_refl _)))
  apply Nat.le_trans (total_le fun a _ => h a)
  rw [total_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (bump_sum 1 r0 (Nat.le_refl _)))
  unfold d r0 r1 tilt
  rw [Nat.pow_add,Nat.pow_add]
  exact Nat.le_of_eq (by grind)

def basePow (n m : Nat) := center (n+1)+center (n+m+1)

theorem count_lower (n m : Nat) : 2^basePow n m ≤ count n m 0 := by
  let a := n/2
  let b := (n+m)/2
  have ha : a ≤ n-0 := by unfold a;omega
  have hb : b ≤ m+a := by unfold a b;omega
  have he := (cell_bound (t := 0) ha hb).1
  have hz := exact_weight (t := 0) (Nat.zero_le n) ha hb
  rw [Nat.mul_zero,Nat.add_zero] at hz
  have hpow : 2^weightPow n m 0 a b = 2^basePow n m := by
    rw [hz, Nat.pow_add, basePow,Nat.pow_add]
    exact congr (congrArg Nat.mul (bump_peak 1 n (Nat.le_refl _)))
      (bump_peak 1 (n+m) (Nat.le_refl _))
  rw [← hpow,count,ite_eq_left (Nat.zero_le n)]
  apply Nat.le_trans he
  apply Nat.le_trans (total_term _ (show b ≤ n+m by unfold b;omega))
  exact total_term (fun a => totalTo (cellT n m 0 a) (n+m)) (show a ≤ n by omega)


theorem shift (n a : Nat) (h : a ≤ n) :
    4*center (n-a+1)+2*a*(n+1) ≤ 4*center (n+1)+a*a+3 := by
  have he : (n-a+1)^2+2*a*(n+1) = (n+1)^2+a*a := by
    have h1 : n+1 = n-a+1 + a := by omega
    rw [h1]
    grind
  unfold center
  omega

theorem half_square (t : Nat) :
    2*((t-t/2)*(t-t/2)) + 2*(t/2*(t/2)) ≤ t*t+1 := by
  have h : t=t/2+t/2 ∨ t=t/2+t/2+1 := by omega
  generalize t/2=b at *
  rcases h with h|h
  · rw [show t-b=b by omega,h];grind
  · rw [show t-b=b+1 by omega,h];grind

/-- Split the linear tilt into the two nearest integers, recovering
the coefficient 3/4 with no loss depending on n. -/
theorem exponent (n m t : Nat) (ht : t ≤ n) :
    t*(n-t)+2*tilt n m t + 3*t*t/4 ≤ 2*basePow n m + (m+4)*(t+1) := by
  let a := t-t/2
  let b := t/2
  have h1 := shift n a (by unfold a;omega)
  have h2 := shift (n+m) b (by unfold b;omega)
  have h3 : a*a*2+b*b*2 ≤ t*t+1 := by
    rw [Nat.mul_comm _ 2,Nat.mul_comm (b*b) 2]
    exact half_square t
  have h4 : a+b=t := by unfold a b;omega
  have h5 : 2*a*(n+1) + 2*b*(n+m+1) = 2*(t*n+t+b*m) := by
    rw [←h4];grind
  have h6 : b*m ≤ m*t := by
    rw [Nat.mul_comm];exact Nat.mul_le_mul_left m (by omega)
  have h7 : t*(n-t) + t*t = t*n := by rw [← Nat.mul_add,Nat.sub_add_cancel ht]
  unfold tilt basePow
  change t*(n-t)+2*(t+b*m+center (n-a+1)+center (n+m-b+1)) + 3*t*t/4 ≤ _
  rw [Nat.mul_assoc 3 t t,Nat.add_mul m,Nat.mul_succ m,Nat.mul_succ 4]
  omega

theorem marked_bound (n m t : Nat) :
    marked n m t * 2^(3*t*t/4) ≤
    262144 * 2^((m+4)*(t+1)) * (count n m 0 * count n m 0) := by
  unfold marked
  split
  next ht =>
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (upper_gauss ht) (count_bound n m t ht))
      (count_bound n m t ht)
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (exponent n m t ht)
    have h3 := Nat.mul_le_mul (count_lower n m) (count_lower n m)
    apply Nat.le_trans (Nat.mul_le_mul_right _ h1)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ h3)
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.mul_comm 2 (tilt n m t),
      Nat.mul_comm 2 (basePow n m),Nat.pow_mul 2 (tilt n m t),Nat.pow_mul 2 (basePow n m)] at h2
    have h4 := Nat.mul_le_mul_left 262144 h2
    grind
  next => rw [Nat.zero_mul];exact Nat.zero_le _


def denom (n m : Nat) : Rat := ((count n m 0 * count n m 0 : Nat) : Rat)

def envelope (n m t : Nat) : Rat := (marked n m t : Rat) / denom n m

theorem denom_pos (n m : Nat) : 0 < denom n m := by
  have h : 0 < count n m 0 := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (count_lower n m)
  exact Rat.natCast_pos.mpr (Nat.mul_pos h h)

theorem envelope_zero (n m : Nat) : envelope n m 0 = 1 := by
  unfold envelope marked
  rw [ite_eq_left (Nat.zero_le _),show gauss n 0 = 1 by simp [gauss],Nat.one_mul]
  change denom n m / denom n m = 1
  rw [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (denom_pos _ _))]

theorem envelope_bound (n m t : Nat) :
    envelope n m t * 2^(3*t*t/4) ≤ 262144 * 2^((m+4)*(t+1)) := by
  have h := Rat.natCast_le_natCast.mpr (marked_bound n m t)
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow,
    Rat.natCast_ofNat,Rat.natCast_ofNat] at h
  apply Rat.le_of_mul_le_mul_right _ (denom_pos n m)
  rw [Rat.mul_assoc,Rat.mul_comm _ (denom n m), ← Rat.mul_assoc, envelope,
    Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _ _))]
  exact h

/-- Dropping the lift condition only increases the count of marked pairs.
The hypothesis deals solely with a finite counting inequality. -/
def Counted (μ : MomentLaw.Law) (n m : Nat) :=
  ∀ t, μ.M t * denom n m ≤ (marked n m t : Rat)

theorem upper {μ : MomentLaw.Law} {n m : Nat} (h : Counted μ n m) (t : Nat) :
    μ.M t ≤ envelope n m t := by
  apply Rat.le_of_mul_le_mul_right _ (denom_pos n m)
  rw [envelope, Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _ _))]
  exact h t

theorem growth {μ : Nat → MomentLaw.Law} {N : Nat → Nat} {m : Nat}
    (h : ∀ i, Counted (μ i) (N i) m) : MomentLaw.Growth μ := by
  refine ⟨262144,m+4,by decide +kernel,fun i t => ?_⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (upper (h i) t)
      (Rat.le_of_lt (Rat.pow_pos (by decide +kernel)))) (envelope_bound _ _ _)

theorem tail {μ : Nat → MomentLaw.Law} {N : Nat → Nat} {m : Nat}
    (h : ∀ i, Counted (μ i) (N i) m) : MomentLaw.Small μ :=
  MomentLaw.decays (growth h)

open MomentLaw

theorem determinacy {μ ν : Nat → Law} {N N' : Nat → Nat} {m : Nat}
    (ha : ∀ i, Counted (μ i) (N i) m) (hb : ∀ i, Counted (ν i) (N' i) m)
    (ma : ∀ t, Regular (fun n => (μ n).M t))
    (mb : ∀ t, Regular (fun n => (ν n).M t))
    (equal : ∀ t, cut (fun n => (μ n).M t) = cut (fun n => (ν n).M t)) :
    ∀ k, Regular (fun n => (μ n).prob k) ∧ Regular (fun n => (ν n).prob k) ∧
      cut (fun n => (μ n).prob k) = cut (fun n => (ν n).prob k) :=
  uniqueness (growth ha) (growth hb) ma mb equal


end Dicyclic.MomentTail

end
