module

public import Std

@[expose] public section
section -- Counts

/-!
Finite counts in an enumerated lattice. A subgroup is a point of S and
its isomorphism type is a point of T. No linear ordering of S is assumed.
All sums and quotients here are in Nat. The last division is proved exact.
-/
namespace Dicyclic.Counts

private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum

private theorem total_zero {X : Type} (xs : List X) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

private theorem total_add {X : Type} (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega

private theorem total_single {X : Type} [DecidableEq X] (xs : List X)
    (h : xs.Nodup) (p : X) (f : X → Nat) :
    total xs (fun x => if p = x then f x else 0) = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    specialize ih hxs
    change (if p = x then f x else 0) + total xs _ = _
    rw [ih]
    by_cases hp : p = x
    · subst p
      simp [hx]
    · simp [hp]

/-- A finite list of all objects, with each object occurring once. -/
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items

namespace Domain
variable {X Y : Type}

def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum

theorem congr (A : Domain X) {f g : X → Nat} (h : ∀ x, f x = g x) :
    A.sum f = A.sum g := by rw [funext h]

theorem add (A : Domain X) (f g : X → Nat) :
    A.sum (fun x => f x + g x) = A.sum f + A.sum g :=
  total_add A.items f g

theorem mulRight (A : Domain X) (f : X → Nat) (k : Nat) :
    A.sum (fun x => f x * k) = A.sum f * k := by
  unfold sum
  induction A.items with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul, ih]

theorem mulLeft (A : Domain X) (k : Nat) (f : X → Nat) :
    A.sum (fun x => k * f x) = k * A.sum f := by
  simp only [Nat.mul_comm k, mulRight]

theorem swap (A : Domain X) (B : Domain Y) (f : X → Y → Nat) :
    A.sum (fun x => B.sum (f x)) = B.sum (fun y => A.sum (fun x => f x y)) := by
  unfold sum
  induction A.items with
  | nil => simpa only [total, List.map_nil, List.sum_nil] using (total_zero B.items).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (total_add B.items (f x) (fun y => (xs.map (fun z => f z y)).sum)).symm

theorem single [DecidableEq X] (A : Domain X) (p : X) (f : X → Nat) :
    A.sum (fun x => if p = x then f x else 0) = f p :=
  (total_single A.items A.distinct p f).trans (ite_eq_left (A.complete p))

theorem split [DecidableEq Y] (A : Domain X) (B : Domain Y) (t : X → Y) (f : X → Nat) :
    A.sum f = B.sum (fun y => A.sum (fun x => if t x = y then f x else 0)) := by
  rw [swap]
  exact A.congr fun x => (B.single (t x) (fun _ => f x)).symm

/-- Number of selected objects of a specified type. -/
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) :=
  A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)

theorem group [DecidableEq Y] (A : Domain X) (B : Domain Y) (t : X → Y) (p : X → Bool)
    (w : Y → Nat) :
    A.sum (fun x => if p x then w (t x) else 0) =
    B.sum (fun y => A.count t p y * w y) := by
  rw [A.split B t]
  apply B.congr
  intro y
  unfold count
  rw [← mulRight]
  apply A.congr
  intro x
  by_cases h : t x = y <;> cases p x <;> simp [h]

end Domain

namespace Domain

open Lean.Grind
variable {X Y Z : Type}

/-- Number of objects. -/
def card (A : Domain X) := A.sum fun _ => 1

theorem const (A : Domain X) (k : Nat) : A.sum (fun _ => k) = A.card * k := by
  simpa only [Nat.one_mul, card] using A.mulRight (fun _ => 1) k

/-- Reindexing a finite sum under a permutation. -/
theorem reindex [DecidableEq X] (A : Domain X) (f g : X → X)
    (lf : ∀ x, g (f x) = x) (rf : ∀ x, f (g x) = x) (w : X → Nat) :
    A.sum (fun x => w (f x)) = A.sum w := by
  rw [A.split A f]
  apply A.congr
  intro y
  refine Eq.trans ?_ (A.single (g y) (fun _ => w y))
  apply A.congr
  intro x
  by_cases h : f x = y
  · rw [← h, lf]
    simp
  · have hx : g y ≠ x := by
      intro e
      rw [← e, rf] at h
      exact h rfl
    simp [h, hx]

variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]

theorem translate (A : Domain X) (w : X → Nat) (a : X) :
    A.sum (fun x => w (x + a)) = A.sum w :=
  A.reindex (fun x => x + a) (fun x => x - a)
    (by intro x; grind) (by intro x; grind) w

/-- Uniform pushforward of a finite group under a surjective additive map.
Average the translated sum in two orders. -/
theorem uniform (A : Domain X) (B : Domain Y) (f : X → Y)
    (additive : ∀ x a, f (x + a) = f x + f a)
    (onto : ∀ y, ∃ a, f a = y) (w : Y → Nat) :
    A.sum (fun x => w (f x)) * B.card = A.card * B.sum w := by
  rw [Nat.mul_comm, ← B.const, ← A.const]
  refine Eq.trans ?_ (Eq.trans (B.swap A (fun y x => w (f x + y))) ?_)
  · apply B.congr
    intro y
    obtain ⟨a, rfl⟩ := onto y
    simpa only [additive] using (A.translate (fun x => w (f x)) a).symm
  · apply A.congr
    intro x
    simpa only [AddCommMonoid.add_comm (f x)] using B.translate w (f x)

/-- For cosets modulo U and V, f projects modulo U+V. The other map g
can even be arbitrary. This proves the difference count without assuming
equal fibers. -/
theorem differences (A : Domain X) (C : Domain Z) (B : Domain Y)
    (f : X → Y) (g : Z → Y)
    (additive : ∀ x a, f (x + a) = f x + f a)
    (onto : ∀ y, ∃ a, f a = y) (w : Y → Nat) :
    A.sum (fun x => C.sum (fun z => w (f x - g z))) * B.card =
    A.card * C.card * B.sum w := by
  rw [A.swap, ← C.mulRight, Nat.mul_comm A.card, Nat.mul_assoc, ← C.const]
  apply C.congr
  intro z
  rw [A.uniform B f additive onto (fun y => w (y - g z))]
  rw [show B.sum (fun y => w (y - g z)) = B.sum w from
    by simpa only [AddCommGroup.sub_eq_add_neg] using B.translate w (-(g z))]

end Domain

/-- The needed properties of a subgroup lattice. The data include a
representative for every realized shape. Homogeneity only requires that
isomorphic subgroups contain the same number of subgroups of each shape. -/
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)

namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)

/-- Number of type b subgroups in a group of type a. -/
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b

/-- Weight of a lattice point, including the choice of a coset. -/
def wt (u : S) := M.index (M.tag u)

theorem collect (d : S) (w : T → Nat) :
    M.points.sum (fun u => if M.below u d then w (M.tag u) else 0) =
    M.shapes.sum (fun t => M.n (M.tag d) t * w t) := by
  rw [M.points.group M.shapes M.tag (fun u => M.below u d) w]
  apply M.shapes.congr
  intro t
  rw [M.homogeneous d (M.rep (M.tag d)) (M.rep_tag _).symm t]
  rfl

theorem collect_top (w : T → Nat) :
    M.points.sum (fun u => w (M.tag u)) =
    M.shapes.sum (fun t => M.n (M.tag M.top) t * w t) := by
  simpa only [M.below_top, ite_true] using M.collect M.top w

/-- The number of external subgroups in the coset parametrization. -/
theorem external_count :
    M.points.sum M.wt = M.shapes.sum (fun t => M.n (M.tag M.top) t * M.index t) :=
  M.collect_top M.index

variable [DecidableEq S]

/-- Sum over ordered pairs with specified join, prior to collecting by type. -/
def fiber (f : S → S → Nat) (d : S) :=
  M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0

def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d

def F (t : T) := M.mass (M.rep t)

theorem regroup (f : S → S → Nat) (g : S → Nat) :
    M.points.sum (fun d => M.fiber f d * g d) =
    M.points.sum (fun u => M.points.sum (fun v => f u v * g (M.join u v))) := by
  unfold fiber
  simp only [← Domain.mulRight]
  rw [Domain.swap]
  apply M.points.congr
  intro u
  rw [Domain.swap]
  apply M.points.congr
  intro v
  have h := M.points.single (M.join u v) (fun d => f u v * g d)
  refine Eq.trans ?_ h
  apply M.points.congr
  intro d
  by_cases e : M.join u v = d <;> simp [e]


/-- The cumulative join mass on a principal ideal factors as a square. -/
theorem cumulative (d : S) :
    M.points.sum (fun x => if M.below x d then M.mass x else 0) =
    (M.shapes.sum fun t => M.n (M.tag d) t * M.index t) ^ 2 := by
  have h := M.regroup (fun u v => M.wt u * M.wt v)
    (fun x => if M.below x d then 1 else 0)
  rw [← M.collect d M.index, Nat.pow_two]
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply M.points.congr
    intro x
    cases M.below x d <;> simp [mass]
  · rw [← Domain.mulRight]
    apply M.points.congr
    intro u
    rw [← Domain.mulLeft]
    apply M.points.congr
    intro v
    by_cases hu : M.below u d = true <;> by_cases hv : M.below v d = true <;>
      simp [M.join_le, hu, hv, wt]

def properSum (t : T) :=
  M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))

def allPairs (t : T) :=
  (M.shapes.sum fun b => M.n t b * M.index b) ^ 2

private theorem peel (d : S)
    (ih : ∀ x, M.order (M.tag x) < M.order (M.tag d) → M.mass x = M.F (M.tag x)) :
    M.mass d + M.properSum (M.tag d) = M.allPairs (M.tag d) := by
  have h : M.points.sum (fun x => if M.below x d then M.mass x else 0) =
      M.mass d + M.properSum (M.tag d) := by
    unfold properSum
    rw [← M.collect d (fun t => if M.order t < M.order (M.tag d) then M.F t else 0)]
    conv => rhs; lhs; rw [← M.points.single d M.mass]
    rw [← Domain.add]
    apply M.points.congr
    intro x
    by_cases hxd : x = d
    · subst x
      simp [M.refl]
    · by_cases hle : M.below x d = true
      · have hlt := M.strict x d hle hxd
        simp [Ne.symm hxd, hle, hlt, ih x hlt]
      · simp [Ne.symm hxd, hle]
  exact h.symm.trans (M.cumulative d)

/-- The join mass is constant on each isomorphism type, even when
quotient types of two embeddings differ. -/
theorem mass_by_type (d : S) : M.mass d = M.F (M.tag d) := by
  suffices ∀ k x, M.order (M.tag x) = k → M.mass x = M.F (M.tag x) from this _ d rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx
    have low : ∀ y, M.order (M.tag y) < k → M.mass y = M.F (M.tag y) :=
      fun y hy => ih _ hy y rfl
    have hx' := M.peel x (hx.symm ▸ low)
    have hr : M.order (M.tag (M.rep (M.tag x))) = k := by rw [M.rep_tag, hx]
    have hr' := M.peel (M.rep (M.tag x)) (hr.symm ▸ low)
    rw [M.rep_tag] at hr'
    exact Nat.add_right_cancel (hx'.trans hr'.symm)

/-- The subtraction in the type recurrence is never truncated. -/
theorem mass_identity (t : T) : M.F t + M.properSum t = M.allPairs t := by
  have h := M.peel (M.rep t) (fun x _ => M.mass_by_type x)
  rw [M.rep_tag] at h
  exact h

theorem mass_recurrence (t : T) :
    M.F t = (M.shapes.sum fun b => M.n t b * M.index b) ^ 2 -
      M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0)) := by
  change M.F t = M.allPairs t - M.properSum t
  rw [← M.mass_identity, Nat.add_sub_cancel]

omit [DecidableEq S] in
theorem top_count (t : T) :
    M.points.sum (fun d => if M.tag d = t then 1 else 0) = M.n (M.tag M.top) t := by
  unfold n
  rw [← M.homogeneous M.top (M.rep (M.tag M.top)) (M.rep_tag _).symm t]
  simp [Domain.count, M.below_top]

/-- Number of overgroups of d of relative index two. -/
def above (d : S) :=
  M.points.sum fun e =>
    if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0

omit [DecidableEq S] in
/-- Count incidences with a lower point of type t, first by the lower
point and then by the upper point. Only the latter count needs uniformity. -/
theorem chains (t : T) :
    M.points.sum (fun d => if M.tag d = t then M.above d else 0) =
    M.shapes.sum (fun b => M.n (M.tag M.top) b *
      (if M.order b = 2 * M.order t then M.n b t else 0)) := by
  let g := fun b => if M.order b = 2 * M.order t then M.n b t else 0
  rw [← M.collect_top g]
  let inc := fun d e =>
    if M.tag d = t ∧ M.below d e = true ∧ M.order (M.tag e) = 2 * M.order t then 1 else 0
  refine Eq.trans ?_ (Eq.trans (M.points.swap M.points inc) ?_)
  · apply M.points.congr
    intro d
    by_cases h : M.tag d = t
    · simp [inc, above, h]
    · simp only [inc, h, false_and, ite_false]
      exact (total_zero M.points.items).symm
  · apply M.points.congr
    intro e
    unfold g n
    rw [← M.homogeneous e (M.rep (M.tag e)) (M.rep_tag _).symm t]
    by_cases h : M.order (M.tag e) = 2 * M.order t
    · simp [inc, h, Domain.count]
    · simp only [inc, h, and_false, ite_false]
      exact total_zero M.points.items

def chainFactor (t : T) :=
  M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b *
    (if M.order b = 2 * M.order t then M.n b t else 0))

omit [DecidableEq S] in
theorem chain_factor (t : T) :
    M.points.sum (fun d => if M.tag d = t then 1 + M.above d else 0) =
    M.chainFactor t := by
  unfold chainFactor
  rw [← M.top_count, ← M.chains, ← Domain.add]
  apply M.points.congr
  intro d
  by_cases h : M.tag d = t <;> simp [h]

omit [DecidableEq S] in
theorem weighted_chains (w : T → Nat) :
    M.points.sum (fun d => w (M.tag d) * (1 + M.above d)) =
    M.shapes.sum (fun t => w t * M.chainFactor t) := by
  rw [M.points.split M.shapes M.tag]
  apply M.shapes.congr
  intro t
  rw [← M.chain_factor, ← Domain.mulLeft]
  apply M.points.congr
  intro d
  by_cases h : M.tag d = t <;> simp [h]

/-- Size of each fiber of the difference map on the two coset spaces. -/
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)

omit [DecidableEq S] in
theorem scale_exact (u v : S) :
    M.scale u v * M.wt (M.join u v) = M.wt u * M.wt v := by
  have h := ((M.join_le u v _).mp (M.refl _)).1
  exact Nat.div_mul_cancel (Nat.dvd_mul_right_of_dvd (M.divides _ _ h) _)

theorem fiber_scale (d : S) :
    M.fiber M.scale d * M.wt d = M.mass d := by
  unfold mass fiber
  rw [← Domain.mulRight]
  apply M.points.congr
  intro u
  rw [← Domain.mulRight]
  apply M.points.congr
  intro v
  by_cases h : M.join u v = d
  · subst d
    simpa only [ite_true] using M.scale_exact u v
  · simp [h]

theorem exact_divisor (t : T) : M.index t ∣ M.F t := by
  refine ⟨M.fiber M.scale (M.rep t), ?_⟩
  have h := M.fiber_scale (M.rep t)
  unfold wt at h
  rw [M.rep_tag, Nat.mul_comm] at h
  exact h.symm

theorem scale_by_type (d : S) :
    M.fiber M.scale d = M.F (M.tag d) / M.index (M.tag d) := by
  rw [← M.mass_by_type d, ← M.fiber_scale d, Nat.mul_comm]
  exact (Nat.mul_div_cancel_left _ (M.positive _)).symm

/-- The type-only sum of the numbers of successful external pairs.
The hypothesis expresses the difference-map count before grouping.
No hypothesis that an individual overgroup count is type-invariant is used. -/
theorem external_pairs (ok : S → S → Nat)
    (diff : ∀ u v, ok u v * M.wt (M.join u v) =
      M.wt u * M.wt v * (1 + M.above (M.join u v))) :
    M.points.sum (fun u => M.points.sum (ok u)) =
    M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  rw [← M.weighted_chains (fun t => M.F t / M.index t)]
  simp only [← M.scale_by_type]
  rw [M.regroup M.scale (fun d => 1 + M.above d)]
  apply M.points.congr
  intro u
  apply M.points.congr
  intro v
  apply Nat.eq_of_mul_eq_mul_right (M.positive (M.tag (M.join u v)))
  change ok u v * M.wt (M.join u v) = _ * M.wt (M.join u v)
  rw [diff, Nat.mul_right_comm (M.scale u v), M.scale_exact]


end Model

/-- A relation defining a bijection of two selected subsets permits
counting on either side, without an arbitrary choice of representatives. -/
theorem matching {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Domain X) (B : Domain Y) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q]
    (rel : X → Y → Prop) [∀ x y, Decidable (rel x y)]
    (range : ∀ x y, rel x y → p x ∧ q y)
    (left : ∀ x, p x → ∃ y, ∀ z, rel x z ↔ y = z)
    (right : ∀ y, q y → ∃ x, ∀ v, rel v y ↔ x = v) :
    A.sum (fun x => if p x then 1 else 0) = B.sum (fun y => if q y then 1 else 0) := by
  refine Eq.trans ?_ (Eq.trans (A.swap B (fun x y => if rel x y then 1 else 0)) ?_)
  · apply A.congr
    intro x
    by_cases hx : p x
    · obtain ⟨y, hy⟩ := left x hx
      simp only [hy, hx, ite_true]
      exact (B.single y (fun _ => 1)).symm
    · have h : ∀ y, ¬rel x y := fun y hxy => hx (range x y hxy).1
      simp only [hx, h, ite_false]
      exact (total_zero B.items).symm
  · apply B.congr
    intro y
    by_cases hy : q y
    · obtain ⟨x, hx⟩ := right y hy
      simp only [hx, hy, ite_true]
      exact A.single x (fun _ => 1)
    · have h : ∀ x, ¬rel x y := fun x hxy => hy (range x y hxy).2
      simp only [hy, h, ite_false]
      exact total_zero A.items

namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]

def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat :=
  if x + x = 0 then 1 else 0

def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0

def covers (d e : S) : Prop :=
  M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)

instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance

instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance

/-- Quotient domains and the incidence relation between nonzero involutions
of a quotient and its relative index-two overgroups. The two projection
maps take a pair of cosets to the quotient at their join. -/
structure Quotients where
  space : ∀ d, Domain (Q d)
  cardinality : ∀ d, (space d).card = M.wt d
  project : ∀ u d, M.below u d = true → Q u → Q d
  additive : ∀ u d h x y, project u d h (x + y) = project u d h x + project u d h y
  onto : ∀ u d h t, ∃ x, project u d h x = t
  link : ∀ d, Q d → S → Prop
  link_dec : ∀ d x e, Decidable (link d x e)
  link_range : ∀ d x e, link d x e → invElt x ∧ M.covers d e
  link_up : ∀ d x, invElt x → ∃ e, ∀ f, link d x f ↔ e = f
  link_down : ∀ d e, M.covers d e → ∃ x, ∀ y, link d y e ↔ x = y

variable {M Q} (L : M.Quotients Q)

def Quotients.good (u v : S) : Nat :=
  (L.space u).sum fun x => (L.space v).sum fun y => doubleZero
    (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x -
     L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)

variable [DecidableEq S]

theorem Quotients.involutions (d : S) :
    (L.space d).sum doubleZero = 1 + M.above d := by
  letI := L.link_dec d
  have h := matching (L.space d) M.points invElt (M.covers d)
    (L.link d) (L.link_range d) (L.link_up d) (L.link_down d)
  change _ = 1 + M.points.sum (fun e => if M.covers d e then 1 else 0)
  rw [← h]
  have hz := (L.space d).single 0 (fun _ => 1)
  refine Eq.trans ?_ (congrArg (fun k => k + _) hz)
  rw [← Domain.add]
  apply Domain.congr
  intro x
  by_cases hx : x = 0
  · subst x
    simp [doubleZero, invElt, AddCommMonoid.zero_add]
  · simp [Ne.symm hx, doubleZero, invElt, hx]

theorem Quotients.success_at (u v : S) :
    L.good u v * M.wt (M.join u v) =
      M.wt u * M.wt v * (1 + M.above (M.join u v)) := by
  have h := (M.join_le u v _).mp (M.refl _)
  have g := (L.space u).differences (L.space v) (L.space (M.join u v))
    (L.project u _ h.1) (L.project v _ h.2)
    (L.additive u _ h.1) (L.onto u _ h.1) doubleZero
  rw [L.cardinality, L.cardinality, L.cardinality, L.involutions] at g
  exact g

/-- The external-pair type formula from the double-zero difference test.
The quotient data record no pair counts and no probabilities. -/
theorem Quotients.success :
    M.points.sum (fun u => M.points.sum (L.good u)) =
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) :=
  M.external_pairs L.good L.success_at

end Model
end Dicyclic.Counts

end
section -- Groups

/-!
The inversion extension of an additive abelian group with a distinguished
square z.  IntModule is Lean's bundled additive abelian group with integer
multiples.  None of the structural results require finiteness.
-/
namespace Dicyclic.Inversion

open Lean.Grind

variable {A : Type} [IntModule A]

/-- The second coordinate records membership in the outside coset. -/
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)

def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)

variable {z : A}

theorem mul_assoc (hz : z + z = 0) (g h k : A × Bool) :
    mul z (mul z g h) k = mul z g (mul z h k) := by
  rcases g with ⟨a, _ | _⟩ <;> rcases h with ⟨b, _ | _⟩ <;>
    rcases k with ⟨c, _ | _⟩ <;> simp [mul] <;> grind

theorem one_mul (z : A) (g : A × Bool) : mul z (0, false) g = g := by
  rcases g with ⟨a, i⟩
  simp [mul, AddCommMonoid.zero_add]

theorem mul_one (z : A) (g : A × Bool) : mul z g (0, false) = g := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul] <;> grind

theorem inv_mul (hz : z + z = 0) (g : A × Bool) :
    mul z (inv z g) g = (0, false) := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul, inv] <;> grind

theorem mul_inv (z : A) (g : A × Bool) :
    mul z g (inv z g) = (0, false) := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul, inv] <;> grind

theorem square (z a : A) : mul z (a, true) (a, true) = (z, false) := by
  simp [mul, AddCommGroup.sub_self, AddCommMonoid.zero_add]

theorem inverts (z a x : A) :
    mul z (mul z (x, true) (a, false)) (inv z (x, true)) = (-a, false) := by
  simp [mul, inv]
  grind

/-- Subgroups are predicates closed under the displayed group operations. -/
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)

structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)

variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}

theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by
  rw [AddCommGroup.sub_eq_add_neg]
  exact hU.plus ha (hU.neg hb)

def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)

def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False

/-- The base part U and the outside coset x + U. -/
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)

theorem Sub.base (hH : Sub z H) : Base (trace H) where
  zero := hH.one
  plus := fun {a b} ha hb => hH.mul_mem (a := (a, false)) (b := (b, false)) ha hb
  neg := fun {a} ha => hH.inv_mem (a := (a, false)) ha

theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) where
  one := hU.zero
  mul_mem := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ha hb <;> simp [inner] at ha hb
    exact hU.plus ha hb
  inv_mem := by
    rintro ⟨a, _ | _⟩ ha <;> simp [inner] at ha
    exact hU.neg ha

theorem outer_self (hU : Base U) (x : A) : outer U x (x, true) := by
  simp [outer, AddCommGroup.sub_self, hU.zero]

theorem outer_sub (hU : Base U) (uz : U z) (x : A) : Sub z (outer U x) where
  one := hU.zero
  mul_mem := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ha hb <;> simp only [outer, mul] at *
    · exact hU.plus ha hb
    · rw [show a + b - x = a + (b - x) by grind]
      exact hU.plus ha hb
    · rw [show a - b - x = (a - x) - b by grind]
      exact hU.minus ha hb
    · rw [show a - b + z = (a - x) - (b - x) + z by grind]
      exact hU.plus (hU.minus ha hb) uz
  inv_mem := by
    rintro ⟨a, _ | _⟩ ha <;> simp only [outer, inv] at *
    · exact hU.neg ha
    · rw [show a + z - x = (a - x) + z by grind]
      exact hU.plus ha uz

theorem Sub.square_mem (hH : Sub z H) (hx : H (x, true)) : trace H z := by
  have h := hH.mul_mem hx hx
  rw [square] at h
  exact h

theorem Sub.outer_eq (hH : Sub z H) (hx : H (x, true)) :
    H = outer (trace H) x := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · apply propext
    change H (a, true) ↔ H (a - x, false)
    constructor
    · intro ha
      have h := hH.mul_mem ha (hH.inv_mem hx)
      simp only [inv, mul, show a - (x + z) + z = a - x by grind] at h
      exact h
    · intro ha
      have h := hH.mul_mem ha hx
      simp only [mul, AddCommGroup.sub_add_cancel] at h
      exact h

omit [IntModule A] in
theorem Sub.inner_eq (no : ∀ a, ¬H (a, true)) :
    H = inner (trace H) := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · exact propext (iff_false_intro (no a))

theorem subgroup_iff (z : A) (H : A × Bool → Prop) :
    Sub z H ↔ (∃ U, Base U ∧ H = inner U) ∨
      (∃ U x, Base U ∧ U z ∧ H = outer U x) := by
  constructor
  · intro hH
    by_cases h : ∃ x, H (x, true)
    · obtain ⟨x, hx⟩ := h
      exact .inr ⟨trace H, x, hH.base, hH.square_mem hx, hH.outer_eq hx⟩
    · exact .inl ⟨trace H, hH.base, Sub.inner_eq (fun a ha => h ⟨a, ha⟩)⟩
  · rintro (⟨U, hU, rfl⟩ | ⟨U, x, hU, uz, rfl⟩)
    · exact inner_sub z hU
    · exact outer_sub hU uz x

theorem outer_eq_iff (hU : Base U) (x y : A) :
    outer U x = outer V y ↔ U = V ∧ U (x - y) := by
  constructor
  · intro he
    have huv : U = V := funext fun a => congrFun he (a, false)
    subst V
    have hx := outer_self hU x
    rw [he] at hx
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hxy⟩
    funext g
    rcases g with ⟨a, _ | _⟩
    · rfl
    · apply propext
      change U (a - x) ↔ U (a - y)
      constructor
      · intro ha
        rw [show a - y = (a - x) + (x - y) by grind]
        exact hU.plus ha hxy
      · intro ha
        rw [show a - x = (a - y) - (x - y) by grind]
        exact hU.minus ha hxy

theorem inner_ne_outer (hV : Base V) (y : A) : inner U ≠ outer V y := by
  intro he
  have hy := outer_self hV y
  rw [← he] at hy
  exact hy

/-- Membership in the setwise product, without assuming it is a subgroup. -/
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop :=
  ∃ a b, H a ∧ K b ∧ mul z a b = g

def Permutes (z : A) (H K : A × Bool → Prop) : Prop :=
  ∀ g, SetProd z H K g ↔ SetProd z K H g

theorem Permutes.symm (hp : Permutes z H K) : Permutes z K H :=
  fun g => (hp g).symm

/-- The base subgroups commute setwise even with an arbitrary subset. -/
theorem inner_permutes (z : A) (hU : Base U) (K : A × Bool → Prop) :
    Permutes z (inner U) K := by
  intro g
  constructor
  · rintro ⟨⟨a, i⟩, ⟨b, j⟩, ha, hb, rfl⟩
    cases i
    · change U a at ha
      cases j
      · exact ⟨(b, false), (a, false), hb, ha, by simp [mul, AddCommMonoid.add_comm]⟩
      · exact ⟨(b, true), (-a, false), hb, hU.neg ha, by simp [mul]; grind⟩
    · exact False.elim ha
  · rintro ⟨⟨b, j⟩, ⟨a, i⟩, hb, ha, rfl⟩
    cases i
    · change U a at ha
      cases j
      · exact ⟨(a, false), (b, false), ha, hb, by simp [mul, AddCommMonoid.add_comm]⟩
      · exact ⟨(-a, false), (b, true), hU.neg ha, hb, by simp [mul]; grind⟩
    · exact False.elim ha

/-- Membership in U + V. -/
def SumMem (U V : A → Prop) (d : A) : Prop :=
  ∃ u v, U u ∧ V v ∧ u + v = d

theorem SumMem.swap_neg (hU : Base U) (hV : Base V)
    (hd : SumMem U V (x - y + (x - y))) : SumMem V U (y - x + (y - x)) := by
  obtain ⟨u, v, hu, hv, he⟩ := hd
  exact ⟨-v, -u, hV.neg hv, hU.neg hu, by grind⟩

/-- Reorder an individual product by moving its discrepancy into the base. -/
theorem reverse_product (z : A) (hU : Base U) (hV : Base V)
    (hd : SumMem U V (x - y + (x - y))) {g : A × Bool}
    (hg : SetProd z (outer U x) (outer V y) g) :
    SetProd z (outer V y) (outer U x) g := by
  obtain ⟨u, v, hu, hv, he⟩ := hd
  obtain ⟨⟨a, i⟩, ⟨b, j⟩, ha, hb, rfl⟩ := hg
  cases i <;> cases j <;> simp only [outer] at ha hb
  · exact ⟨(b, false), (a, false), hb, ha, by simp [mul, AddCommMonoid.add_comm]⟩
  · exact ⟨(b, true), (-a, false), hb, hU.neg ha, by simp [mul]; grind⟩
  · exact ⟨(-b, false), (a, true), hV.neg hb, ha, by simp [mul]; grind⟩
  · refine ⟨(v - (b - y) + y, true), (-(a - x) - u + x, true), ?_, ?_, ?_⟩
    · simp only [outer, AddCommGroup.add_sub_cancel]
      exact hV.minus hv hb
    · simp only [outer, AddCommGroup.add_sub_cancel]
      exact hU.minus (hU.neg ha) hu
    · simp [mul]
      grind

/-- Necessity already follows by trying to reverse one pair of representatives. -/
theorem double_mem (hU : Base U) (hV : Base V) (uz : U z)
    (hp : Permutes z (outer U x) (outer V y)) :
    SumMem U V (x - y + (x - y)) := by
  have hg : SetProd z (outer U x) (outer V y) (x - y + z, false) :=
    ⟨(x, true), (y, true), outer_self hU x, outer_self hV y, rfl⟩
  obtain ⟨⟨b, i⟩, ⟨a, j⟩, hb, ha, he⟩ := (hp _).mp hg
  cases i <;> cases j <;> simp [outer, mul] at hb ha he
  · exact ⟨a - z + (a - z), b + b, hU.plus (hU.minus ha uz) (hU.minus ha uz),
      hV.plus hb hb, by grind⟩
  · exact ⟨-(a - x), b - y, hU.neg ha, hb, by grind⟩

/-- For two outside subgroups the condition is exactly 2(x-y) ∈ U+V.
The forward implication only needs the square to belong to U. -/
theorem outer_permutes_iff (hU : Base U) (hV : Base V) (uz : U z) (x y : A) :
    Permutes z (outer U x) (outer V y) ↔ SumMem U V (x - y + (x - y)) := by
  refine ⟨double_mem hU hV uz, ?_⟩
  intro hd g
  exact ⟨reverse_product z hU hV hd, reverse_product z hV hU (hd.swap_neg hU hV)⟩

/-- The subgroup generated by a single element, by the intersection definition. -/
def generated (z : A) (g w : A × Bool) : Prop :=
  ∀ L, Sub z L → L g → L w

def Cyclic (z : A) (H : A × Bool → Prop) : Prop :=
  ∃ g, H = generated z g

theorem generated_sub (z : A) (g : A × Bool) : Sub z (generated z g) where
  one := fun _ h _ => h.one
  mul_mem := fun ha hb L h hLg => h.mul_mem (ha L h hLg) (hb L h hLg)
  inv_mem := fun ha L h hLg => h.inv_mem (ha L h hLg)

theorem generated_self (z : A) (g : A × Bool) : generated z g g :=
  fun _ _ h => h

/-- The base part of every cyclic subgroup meeting the outside coset. -/
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z

theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) where
  zero := .inl rfl
  plus := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> unfold squareSpan <;> grind
  neg := by
    rintro a (rfl | rfl) <;> unfold squareSpan <;> grind

theorem generated_outer (hz : z + z = 0) (x : A) :
    generated z (x, true) = outer (squareSpan z) x := by
  have hZ := squareSpan_base hz
  have hG := generated_sub z (x, true)
  have hx := generated_self z (x, true)
  have hT : trace (generated z (x, true)) = squareSpan z := by
    funext a
    apply propext
    constructor
    · intro ha
      exact ha _ (outer_sub hZ (.inr rfl) x) (outer_self hZ x)
    · rintro (rfl | rfl)
      · exact hG.one
      · exact hG.square_mem hx
  exact (hG.outer_eq hx).trans (congrArg (fun U => outer U x) hT)

theorem generated_inner_no_outer (z a x : A) : ¬ generated z (a, false) (x, true) := by
  have hAll : Base (fun _ : A => True) := ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  intro h
  exact h _ (inner_sub z hAll) trivial

/-- No generator from the base can produce an outside subgroup. -/
theorem outer_cyclic_iff (hz : z + z = 0) (hU : Base U) (x : A) :
    Cyclic z (outer U x) ↔ U = squareSpan z := by
  constructor
  · rintro ⟨⟨a, _ | _⟩, he⟩
    · have hx := outer_self hU x
      rw [he] at hx
      exact (generated_inner_no_outer z a x hx).elim
    · rw [generated_outer hz] at he
      exact ((outer_eq_iff hU x a).mp he).1
  · rintro rfl
    exact ⟨(x, true), (generated_outer hz x).symm⟩

theorem generated_outer_eq_iff (hz : z + z = 0) (x y : A) :
    generated z (x, true) = generated z (y, true) ↔ x - y = 0 ∨ x - y = z := by
  rw [generated_outer hz, generated_outer hz, outer_eq_iff (squareSpan_base hz)]
  exact and_iff_right rfl

theorem cyclic_outer_permutes_iff (hz : z + z = 0) (x y : A) :
    Permutes z (generated z (x, true)) (generated z (y, true)) ↔
      x - y + (x - y) = 0 ∨ x - y + (x - y) = z := by
  have hZ := squareSpan_base hz
  rw [generated_outer hz, generated_outer hz, outer_permutes_iff hZ hZ (.inr rfl)]
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    rw [← he]
    exact hZ.plus hu hv
  · intro h
    exact ⟨_, 0, h, hZ.zero, AddCommMonoid.add_zero _⟩

/-- Any presentation of the quotient B = A / ⟨z⟩ by a surjection with
the specified kernel. This allows a concrete coordinate model for B. -/
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a

namespace Projection

variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}

theorem map_zero : p.map 0 = 0 := (p.kernel 0).mpr (.inl rfl)
theorem map_z : p.map z = 0 := (p.kernel z).mpr (.inr rfl)

theorem map_neg (a : A) : p.map (-a) = -p.map a := by
  have h := p.plus (-a) a
  rw [AddCommGroup.neg_add_cancel, p.map_zero] at h
  grind

theorem map_minus (a a' : A) : p.map (a - a') = p.map a - p.map a' := by
  rw [AddCommGroup.sub_eq_add_neg, p.plus, p.map_neg, AddCommGroup.sub_eq_add_neg]

def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b

theorem pre_base (hS : Base S) : Base (p.pre S) where
  zero := by simp only [pre, p.map_zero, hS.zero]
  plus := by
    intro a b ha hb
    unfold pre
    rw [p.plus]
    exact hS.plus ha hb
  neg := by
    intro a ha
    unfold pre
    rw [p.map_neg]
    exact hS.neg ha

theorem pre_z (hS : Base S) : p.pre S z := by
  simp only [pre, p.map_z, hS.zero]

theorem image_base (hU : Base U) : Base (p.image U) where
  zero := ⟨0, hU.zero, p.map_zero⟩
  plus := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, hU.plus ha hb, p.plus a b⟩
  neg := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, hU.neg ha, p.map_neg a⟩

theorem pre_image (hU : Base U) (uz : U z) : p.pre (p.image U) = U := by
  funext a
  apply propext
  constructor
  · rintro ⟨b, hb, h⟩
    have hk : squareSpan z (a - b) := (p.kernel _).mp (by
      rw [p.map_minus, h, AddCommGroup.sub_self])
    have hu : U (a - b) := by
      rcases hk with h0 | hz
      · rw [h0]
        exact hU.zero
      · rw [hz]
        exact uz
    simpa only [AddCommGroup.sub_add_cancel] using hU.plus hu hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem image_pre (S : B → Prop) : p.image (p.pre S) = S := by
  funext b
  apply propext
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, rfl⟩ := p.surj b
    exact ⟨a, hb, rfl⟩

/-- A quotient subgroup S and a coset representative b determine an outside
subgroup of the original group. -/
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)

theorem label_map (S : B → Prop) (x : A) :
    p.label S (p.map x) = outer (p.pre S) x := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · simp only [label, outer, pre, p.map_minus]

theorem outside_iff (H : A × Bool → Prop) :
    (Sub z H ∧ ∃ a, H (a, true)) ↔ (∃ S b, Base S ∧ H = p.label S b) := by
  constructor
  · rintro ⟨hH, x, hx⟩
    refine ⟨p.image (trace H), p.map x, p.image_base hH.base, ?_⟩
    rw [p.label_map, p.pre_image hH.base (hH.square_mem hx)]
    exact hH.outer_eq hx
  · rintro ⟨S, b, hS, rfl⟩
    obtain ⟨x, rfl⟩ := p.surj b
    rw [p.label_map]
    exact ⟨outer_sub (p.pre_base hS) (p.pre_z hS) x, x, outer_self (p.pre_base hS) x⟩

theorem label_eq_iff (hS : Base S) (b c : B) :
    p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.label_map, p.label_map, outer_eq_iff (p.pre_base hS)]
  have h : p.pre S = p.pre T ↔ S = T := by
    constructor
    · intro he
      simpa only [p.image_pre] using congrArg p.image he
    · exact congrArg p.pre
  rw [h]
  simp only [pre, p.map_minus]

theorem sum_mem_iff (T : B → Prop) (a : A) :
    SumMem (p.pre S) (p.pre T) a ↔ SumMem S T (p.map a) := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨p.map x, p.map y, hx, hy, (p.plus x y).symm⟩
  · rintro ⟨b, c, hb, hc, he⟩
    obtain ⟨x, rfl⟩ := p.surj b
    refine ⟨x, a - x, hb, ?_, by grind⟩
    unfold pre
    rw [p.map_minus, ← he, show p.map x + c - p.map x = c by grind]
    exact hc

theorem label_permutes_iff (hS : Base S) (hT : Base T) (b c : B) :
    Permutes z (p.label S b) (p.label T c) ↔ SumMem S T (b - c + (b - c)) := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.label_map, p.label_map, outer_permutes_iff (p.pre_base hS) (p.pre_base hT) (p.pre_z hS),
    p.sum_mem_iff T, p.plus, p.map_minus]

def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b

theorem point_map (hz : z + z = 0) (x : A) :
    p.point (p.map x) = generated z (x, true) := by
  have he : p.pre (fun t => t = 0) = squareSpan z :=
    funext fun a => propext (p.kernel a)
  rw [point, p.label_map, generated_outer hz, he]

theorem point_eq_iff (b c : B) : p.point b = p.point c ↔ b = c := by
  have h0 : Base (fun t : B => t = 0) := by
    constructor
    · rfl
    · intro a b ha hb
      grind
    · intro a ha
      grind
  rw [point, point, p.label_eq_iff h0]
  simp only [true_and, AddCommGroup.sub_eq_zero_iff]

/-- Cyclic outside subgroups, exactly once each as b ranges over B. -/
theorem cyclic_outside_iff (hz : z + z = 0) (H : A × Bool → Prop) :
    (Cyclic z H ∧ ∃ x, H (x, true)) ↔ ∃ b, H = p.point b := by
  constructor
  · rintro ⟨⟨⟨a, _ | _⟩, rfl⟩, x, hx⟩
    · exact (generated_inner_no_outer z a x hx).elim
    · exact ⟨p.map a, (p.point_map hz a).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := p.surj b
    rw [p.point_map hz]
    exact ⟨⟨(x, true), rfl⟩, x, generated_self _ _⟩

theorem point_permutes_iff (hz : z + z = 0) (b c : B) :
    Permutes z (p.point b) (p.point c) ↔ b - c + (b - c) = 0 := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.point_map hz, p.point_map hz, cyclic_outer_permutes_iff hz, ← p.map_minus, ← p.plus,
    p.kernel]
  rfl

end Projection

/-! The projection hypothesis has a canonical witness for every allowed square. -/
namespace Base

theorem nat_mem (hU : Base U) (n : Nat) (hx : U x) : U (n • x) := by
  induction n with
  | zero => rw [NatModule.zero_nsmul]; exact hU.zero
  | succ n ih => rw [NatModule.add_one_nsmul]; exact hU.plus ih hx

theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by
  match n with
  | (k : Nat) =>
    rw [IntModule.zsmul_natCast_eq_nsmul]
    exact hU.nat_mem k hx
  | -(k + 1 : Nat) =>
    rw [IntModule.neg_zsmul, IntModule.zsmul_natCast_eq_nsmul]
    exact hU.neg (hU.nat_mem _ hx)

def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc

def Factor (hU : Base U) := Quotient hU.congruence

def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a

def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)

instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl

theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) :=
  ⟨Quotient.exact (s := hU.congruence), Quotient.sound (s := hU.congruence)⟩

end Base

def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]

namespace Base

theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) where
  zero := ⟨0, 0, hU.zero, hV.zero, AddCommMonoid.add_zero _⟩
  plus := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨x, y, hx, hy, rfl⟩
    exact ⟨a + x, b + y, hU.plus ha hx, hV.plus hb hy, by grind⟩
  neg := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨-a, -b, hU.neg ha, hV.neg hb, by grind⟩

theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a :=
  ⟨a, 0, ha, hV.zero, AddCommMonoid.add_zero _⟩

theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a :=
  ⟨0, a, hU.zero, ha, AddCommMonoid.zero_add _⟩

theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) :
    (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by
  constructor
  · intro h
    exact ⟨fun a ha => h _ (hV.left_in a ha), fun a ha => h _ (hU.right_in a ha)⟩
  · rintro ⟨hl, hr⟩ _ ⟨a, b, ha, hb, rfl⟩
    exact hD.plus (hl a ha) (hr b hb)

def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor :=
  Quotient.lift (s := hU.congruence) hV.coset
    (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))

theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) :
    hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r :=
  Quotient.inductionOn₂ q r (fun _ _ => rfl)

theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) :
    ∃ q, hU.project hV le q = t := Quotient.inductionOn t (fun a => ⟨hU.coset a, rfl⟩)

end Base

namespace Projection

variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}

/-- The parameter for a given S is genuinely an element of B/S. -/
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) :=
  Quotient.lift (s := hS.congruence) (p.label S)
    (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)

theorem extLabel_range (H : A × Bool → Prop) :
    (Sub z H ∧ ∃ a, H (a, true)) ↔
      ∃ S : B → Prop, ∃ hS : Base S, ∃ q : hS.Factor, H = p.extLabel hS q := by
  rw [p.outside_iff]
  constructor
  · rintro ⟨S, b, hS, rfl⟩
    exact ⟨S, hS, hS.coset b, rfl⟩
  · rintro ⟨S, hS, q, rfl⟩
    exact Quotient.inductionOn q (fun b => ⟨S, b, hS, rfl⟩)

theorem extLabel_base {hS : Base S} {hT : Base T} (q : hS.Factor) (r : hT.Factor) :
    p.extLabel hS q = p.extLabel hT r → S = T := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b he
  exact ((p.label_eq_iff hS a b).mp he).1

theorem extLabel_injective (hS : Base S) (q r : hS.Factor) :
    p.extLabel hS q = p.extLabel hS r ↔ q = r := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  change p.label S a = p.label S b ↔ hS.coset a = hS.coset b
  rw [p.label_eq_iff hS, hS.coset_eq_iff, and_iff_right rfl]

/-- The actual coset product test, using the two projections to B/(S+T). -/
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  let hD := hS.join hT
  change Permutes z (p.label S a) (p.label T b) ↔
    hD.coset (a - b + (a - b)) = hD.coset 0
  rw [p.label_permutes_iff hS hT, hD.coset_eq_iff, show a - b + (a - b) - 0 =
    a - b + (a - b) by grind]

end Projection

/-! Connection with the finite sums in Counts.lean.

A model presents the subgroup lattice by points (subgroup predicates) and
types. We require the supplied sizes and coset lists to be correct. The
index-two flags, quotient maps and pair statistic are derived below.
-/
namespace Lattice

open Dicyclic.Counts
open scoped Classical

variable {B T : Type} [IntModule B] [DecidableEq T]

abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor

noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0

theorem mono {X : Type} (d : Domain X) {f g : X → Nat} (le : ∀ x, f x ≤ g x) :
    d.sum f ≤ d.sum g := by
  unfold Domain.sum
  induction d.items with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (le a) ih

theorem eq_of_sum {X : Type} (d : Domain X) {f g : X → Nat} (le : ∀ x, f x ≤ g x)
    (he : d.sum f = d.sum g) (x : X) : f x = g x := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ y, f y + (if x = y then 1 else 0) ≤ g y := by
    intro y
    by_cases hy : x = y
    · subst y
      rw [ite_eq_left rfl]
      have := le x
      omega
    · simpa [hy] using le y
  have hs := mono d h
  rw [d.add, d.single x (fun _ => 1), he] at hs
  omega

/-- Translation identifies each coset with its kernel. -/
theorem fiber_card (d : Domain B) (s : Point B) (q : Space s) :
    d.sum (ind (fun a => s.property.coset a = q)) = d.sum (ind s.val) := by
  refine Quotient.inductionOn q ?_
  intro b
  rw [← d.translate (ind s.val) (-b)]
  apply d.congr
  intro a
  change ind (fun a => s.property.coset a = s.property.coset b) a = _
  simp only [ind, s.property.coset_eq_iff, AddCommGroup.sub_eq_add_neg]

theorem zero_iff (s : Point B) (a : B) :
    s.property.coset a = 0 ↔ s.val a := by
  change s.property.coset a = s.property.coset 0 ↔ _
  rw [s.property.coset_eq_iff, show a - 0 = a by grind]

def two (s : Point B) (q : Space s) (a : B) : Prop :=
  squareSpan q (s.property.coset a)

theorem two_card (d : Domain B) (s : Point B) (q : Space s) (hq : q ≠ 0) :
    d.sum (ind (two s q)) = 2 * d.sum (ind s.val) := by
  rw [Nat.two_mul]
  refine Eq.trans ?_ ((congrArg (· + _) (fiber_card d s 0)).trans (congrArg (_ + ·) (fiber_card d s q)))
  rw [← d.add]
  apply d.congr
  intro a
  simp only [ind, two, squareSpan]
  by_cases h : s.property.coset a = q
  · simp [h, hq]
  · by_cases h0 : s.property.coset a = 0 <;> simp [h0, h, Ne.symm hq]

theorem two_base (s : Point B) (q : Space s) (hq : q + q = 0) : Base (two s q) where
  zero := (squareSpan_base hq).zero
  plus := fun ha hb => (squareSpan_base hq).plus ha hb
  neg := fun ha => (squareSpan_base hq).neg ha

/-- A finite presentation of the subgroup types with actual ambient members
and coset spaces. These hypotheses are solely single-subgroup data. -/
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s

def related (s : Point B) (q : Space s) (t : Point B) : Prop :=
  Model.invElt q ∧ t.val = two s q

theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) :
    ∃ t, ∀ f, related s q f ↔ t = f := by
  refine ⟨⟨two s q, two_base s q hq.1⟩, ?_⟩
  intro f
  constructor
  · intro h
    exact Subtype.ext h.2.symm
  · rintro rfl
    exact ⟨hq, rfl⟩

namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D

theorem order_pos (s : Point B) : 0 < M.order (M.tag s) := by
  rw [D.order]
  have hs : ∀ a : B, (if (0 : B) = a then 1 else 0) ≤ ind s.val a := by
    intro a
    by_cases h : (0 : B) = a
    · subst a
      simp [ind, s.property.zero]
    · simp [h]
  have h := mono D.carrier hs
  rw [D.carrier.single 0 (fun _ => 1)] at h
  exact h

theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) :
    Model.invElt q ∧ M.covers s t := by
  refine ⟨h.1, (D.below _ _).mpr ?_, ?_⟩
  · intro a ha
    rw [h.2]
    exact .inl ((zero_iff s a).mpr ha)
  · rw [D.order, D.order, h.2, two_card D.carrier s q h.1.2]

theorem new_element (s t : Point B) (ht : M.covers s t) :
    ∃ a, t.val a ∧ ¬s.val a := by
  apply Classical.byContradiction
  intro h
  have e : s = t := by
    apply Subtype.ext
    funext a
    exact propext ⟨(D.below s t).mp ht.1 a, fun ha => Classical.byContradiction
      (fun hna => h ⟨a, ha, hna⟩)⟩
  have hh := ht.2
  rw [← e] at hh
  have hpos := D.order_pos s
  omega

theorem covered_eq (s t : Point B) (ht : M.covers s t) (a : B) (ha : t.val a)
    (na : ¬s.val a) : t.val = two s (s.property.coset a) := by
  have hq : s.property.coset a ≠ 0 := fun h => na ((zero_iff s a).mp h)
  have hin : ∀ b, two s (s.property.coset a) b → t.val b := by
    rintro b (h | h)
    · exact (D.below s t).mp ht.1 _ ((zero_iff s b).mp h)
    · have hsub := (D.below s t).mp ht.1 _ ((s.property.coset_eq_iff _ _).mp h)
      simpa only [AddCommGroup.sub_add_cancel] using t.property.plus hsub ha
  have hle : ∀ b, ind (two s (s.property.coset a)) b ≤ ind t.val b := by
    intro b
    by_cases h : two s (s.property.coset a) b
    · simp [ind, h, hin b h]
    · simp [ind, h]
  have he := ht.2
  rw [D.order, D.order, ← two_card D.carrier s _ hq] at he
  funext b
  apply propext
  refine ⟨?_, hin b⟩
  intro hb
  have h := eq_of_sum D.carrier hle he.symm b
  by_cases hh : two s (s.property.coset a) b
  · exact hh
  · simp [ind, hh, hb] at h

theorem down (s t : Point B) (ht : M.covers s t) :
    ∃ q, ∀ r, related s r t ↔ q = r := by
  obtain ⟨a, ha, na⟩ := D.new_element s t ht
  have hq : s.property.coset a ≠ 0 := fun h => na ((zero_iff s a).mp h)
  have he := D.covered_eq s t ht a ha na
  have hsum : s.property.coset a + s.property.coset a = 0 := by
    have h := t.property.plus ha ha
    rw [he] at h
    change s.property.coset a + s.property.coset a = 0 ∨
      s.property.coset a + s.property.coset a = s.property.coset a at h
    grind
  refine ⟨s.property.coset a, ?_⟩
  intro r
  constructor
  · intro h
    rw [h.2] at ha
    exact Or.resolve_left ha hq
  · rintro rfl
    exact ⟨⟨hsum, hq⟩, he⟩

noncomputable def quotients : M.Quotients Space where
  space := D.spaces
  cardinality := D.index
  project s t h := s.property.project t.property ((D.below _ _).mp h)
  additive s t h := s.property.project_add t.property ((D.below _ _).mp h)
  onto s t h := s.property.project_onto t.property ((D.below _ _).mp h)
  link := related
  link_dec _ _ _ := inferInstance
  link_range := D.related_range
  link_up := up
  link_down := D.down

theorem join_eq (s t : Point B) :
    (M.join s t).val = SumMem s.val t.val := by
  let d : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
  have hd : M.below (M.join s t) d = true := (M.join_le s t d).mpr
    ⟨(D.below _ _).mpr t.property.left_in, (D.below _ _).mpr s.property.right_in⟩
  have h := (M.join_le s t _).mp (M.refl _)
  have h' := (s.property.join_le_iff t.property (M.join s t).property).mpr
    ⟨(D.below _ _).mp h.1, (D.below _ _).mp h.2⟩
  exact funext fun a => propext ⟨(D.below _ _).mp hd a, h' a⟩

variable (p : Projection z B)

/-- The summand in the abstract lattice calculation equals the permutation
indicator for two concrete subgroups of the inversion extension. -/
theorem good_pair (s t : Point B) (q : Space s) (r : Space t) :
    let h := (M.join_le s t _).mp (M.refl _)
    Model.doubleZero (D.quotients.project s (M.join s t) h.1 q -
      D.quotients.project t (M.join s t) h.2 r) =
    if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0 := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  let j := M.join s t
  change (if j.property.coset (a - b + (a - b)) = 0 then 1 else 0) =
    if Permutes z (p.label s.val a) (p.label t.val b) then 1 else 0
  simp only [zero_iff, j, D.join_eq, p.label_permutes_iff s.property t.property]

theorem good (s t : Point B) :
    D.quotients.good s t =
    (D.spaces s).sum (fun q => (D.spaces t).sum (fun r =>
      if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0)) := by
  apply (D.spaces s).congr
  intro q
  apply (D.spaces t).congr
  intro r
  exact D.good_pair p s t q r

theorem external_sum :
    M.points.sum (fun s => M.points.sum (fun t =>
      (D.spaces s).sum (fun q => (D.spaces t).sum (fun r =>
        if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0)))) =
    M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  refine Eq.trans ?_ D.quotients.success
  apply M.points.congr
  intro s
  apply M.points.congr
  intro t
  exact (D.good p s t).symm

end Presentation

abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat

/-- Evaluate an indicator on an actual pair of subgroups. -/
noncomputable def indicator (z : A) (H K : A × Bool → Prop) :=
  if Permutes z H K then 1 else 0

noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))

def combined (I O : Family A) : Family A := fun f => I f + O f

/-- Choose all subgroups of A, or just the cyclic ones. -/
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A :=
  fun f => I.sum fun u => f (inner u.val.val)

structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n

variable {select : Point A → Prop} (I : Domain {s : Point A // select s})

/-- With an inner and outer enumeration, the denominator is the square of
this total, and the next lemma computes the full ordered numerator. -/
theorem total_count {O : Family A} {e : Nat} (h : Linear O e) :
    combined (inside I) O (fun _ => 1) = I.card + e := by
  rw [combined, h.const, Nat.mul_one]
  rfl

theorem pair_count (z : A) {O : Family A} {e : Nat} (h : Linear O e) :
    pairs z (combined (inside I) O) = I.card^2 + 2 * I.card * e + pairs z O := by
  have hl (u : {s : Point A // select s}) :
      indicator z (inner u.val.val) = fun _ => 1 := by
    funext K
    simp [indicator, inner_permutes z u.val.property K]
  have hr (K : A × Bool → Prop) : inside I (indicator z K) = I.card := by
    apply I.congr
    intro u
    simp [indicator, (inner_permutes z u.val.property K).symm]
  change I.sum (fun u => inside I (indicator z (inner u.val.val)) +
    O (indicator z (inner u.val.val))) +
    O (fun K => inside I (indicator z K) + O (indicator z K)) = _
  simp only [hr, hl, h.const, I.const, Nat.mul_one]
  rw [h.plus (fun _ => I.card) (fun K => O (indicator z K)), h.const]
  unfold pairs
  rw [show inside I (fun _ => 1) = I.card by rfl]
  grind

variable (p : Projection z B)

def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))

theorem cyclic_linear (L : Domain B) : Linear (cyclicExt p L) L.card :=
  ⟨fun _ _ => L.add _ _, fun n => L.const n⟩

theorem cyclic_sum (hz : z + z = 0) (L : Domain B) :
    pairs z (cyclicExt p L) = L.card * L.sum Model.doubleZero := by
  unfold pairs cyclicExt
  rw [L.swap, ← L.const]
  apply L.congr
  intro c
  refine Eq.trans ?_ (L.translate Model.doubleZero (-c))
  apply L.congr
  intro b
  simp only [indicator, p.point_permutes_iff hz, Model.doubleZero, AddCommGroup.sub_eq_add_neg]

/-- The inner selection for the cyclic count is intrinsic to the ambient group. -/
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}

theorem cyclic_count (hz : z + z = 0) (J : Domain (CyclicPoint z)) (L : Domain B) :
    let F := combined (inside J) (cyclicExt p L)
    F (fun _ => 1) = J.card + L.card ∧
    pairs z F = J.card^2 + 2 * J.card * L.card + L.card * L.sum Model.doubleZero := by
  exact ⟨total_count J (cyclic_linear p L), by
    rw [pair_count J z (cyclic_linear p L), cyclic_sum p hz]⟩

namespace Presentation

variable {M : Model (Point B) T} (D : Presentation M)

def outside : Family A := fun f => M.points.sum fun s =>
  (D.spaces s).sum fun q => f (p.extLabel s.property q)

def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t

theorem outside_linear : Linear (D.outside p) (E M) where
  plus := by
    intro f g
    unfold outside
    rw [← M.points.add]
    apply M.points.congr
    intro s
    exact (D.spaces s).add _ _
  const := by
    intro n
    unfold E outside
    rw [← M.external_count, ← M.points.mulRight]
    apply M.points.congr
    intro s
    rw [(D.spaces s).const, D.index]

theorem outside_pairs :
    pairs z (D.outside p) =
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  refine Eq.trans ?_ (D.external_sum p)
  apply M.points.congr
  intro s
  exact (D.spaces s).swap M.points
    (fun q t => (D.spaces t).sum fun r => indicator z (p.extLabel s.property q) (p.extLabel t.property r))

theorem all_count (J : Domain {_s : Point A // True}) :
    let F := combined (inside J) (D.outside p)
    F (fun _ => 1) = J.card + E M ∧
    pairs z F = J.card^2 + 2 * J.card * E M +
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  exact ⟨total_count J (D.outside_linear p), by
    rw [pair_count J z (D.outside_linear p), D.outside_pairs p]⟩

end Presentation

/-- The cyclic inner selection agrees with cyclicity in A itself. -/
def span (a t : A) : Prop := ∀ U, Base U → U a → U t

theorem inner_generated (z a : A) :
    generated z (a, false) = inner (span a) := by
  funext g
  apply propext
  rcases g with ⟨b, _ | _⟩
  · constructor
    · intro h U hU ha
      exact h _ (inner_sub z hU) ha
    · intro h L hL ha
      exact h (trace L) hL.base ha
  · exact iff_false_intro (generated_inner_no_outer z a b)

omit [IntModule A] in
theorem inner_eq_iff : inner U = inner V ↔ U = V :=
  ⟨fun h => funext fun a => congrFun h (a, false), congrArg inner⟩

theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by
  constructor
  · rintro ⟨⟨a, _ | _⟩, h⟩
    · rw [inner_generated, inner_eq_iff] at h
      exact ⟨a, h⟩
    · have hx := generated_self z (a, true)
      rw [← h] at hx
      exact hx.elim
  · rintro ⟨a, rfl⟩
    exact ⟨(a, false), (inner_generated z a).symm⟩

/-- The very labels used in the two nested enumerations. -/
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] :=
  Sum {_s : Point A // True} (Sigma (Space (B := B)))

abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B

def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q

def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b

theorem distinct_ext (U : A → Prop) (s : Point B) (q : Space s) :
    inner U ≠ p.extLabel s.property q := by
  intro h
  obtain ⟨_, a, ha⟩ := (p.extLabel_range (inner U)).mpr ⟨s.val, s.property, q, h⟩
  exact ha

theorem distinct_point (hz : z + z = 0) (U : A → Prop) (b : B) :
    inner U ≠ p.point b := by
  intro h
  obtain ⟨_, a, ha⟩ := (p.cyclic_outside_iff hz (inner U)).mpr ⟨b, h⟩
  exact ha

theorem all_injective (a b : AllLabels A B) : allGroup p a = allGroup p b → a = b := by
  rcases a with u | ⟨s, q⟩ <;> rcases b with v | ⟨t, r⟩ <;> intro h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (inner_eq_iff.mp h)))
  · exact (distinct_ext p _ t r h).elim
  · exact (distinct_ext p _ s q h.symm).elim
  · have he : s = t := Subtype.ext (p.extLabel_base q r h)
    subst t
    have eq := (p.extLabel_injective s.property q r).mp h
    rw [eq]

theorem cyclic_injective (hz : z + z = 0) (a b : CyclicLabels z B) :
    cyclicGroup p a = cyclicGroup p b → a = b := by
  rcases a with u | x <;> rcases b with v | y <;> intro h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (inner_eq_iff.mp h)))
  · exact (distinct_point p hz _ y h).elim
  · exact (distinct_point p hz _ x h.symm).elim
  · exact congrArg Sum.inr ((p.point_eq_iff x y).mp h)

theorem all_range (H : A × Bool → Prop) : Sub z H ↔ ∃ a, H = allGroup p a := by
  constructor
  · intro h
    by_cases ho : ∃ a, H (a, true)
    · obtain ⟨S, hS, q, he⟩ := (p.extLabel_range H).mp ⟨h, ho⟩
      exact ⟨.inr ⟨⟨S, hS⟩, q⟩, he⟩
    · exact ⟨.inl ⟨⟨trace H, h.base⟩, trivial⟩, Sub.inner_eq (fun a ha => ho ⟨a, ha⟩)⟩
  · rintro ⟨u | ⟨s, q⟩, rfl⟩
    · exact inner_sub z u.val.property
    · exact ((p.extLabel_range _).mpr ⟨s.val, s.property, q, rfl⟩).1

theorem cyclic_range (hz : z + z = 0) (H : A × Bool → Prop) :
    Cyclic z H ↔ ∃ a, H = cyclicGroup p a := by
  constructor
  · intro h
    by_cases ho : ∃ a, H (a, true)
    · obtain ⟨b, he⟩ := (p.cyclic_outside_iff hz H).mp ⟨h, ho⟩
      exact ⟨.inr b, he⟩
    · have hsub : Sub z H := by
        obtain ⟨g, rfl⟩ := h
        exact generated_sub z g
      have he : H = inner (trace H) := Sub.inner_eq (fun a ha => ho ⟨a, ha⟩)
      exact ⟨.inl ⟨⟨trace H, hsub.base⟩, he ▸ h⟩, he⟩
  · rintro ⟨u | b, rfl⟩
    · exact u.property
    · exact ((p.cyclic_outside_iff hz _).mpr ⟨b, rfl⟩).1

end Lattice
end Dicyclic.Inversion

end
section -- Flags

/-! Binary flags for a subgroup of a group of exponent four.
All constructions use ordinary additive groups and actual subgroup predicates.
The flag U=2H ≤ V=H[2] records the possible doubles and the kernel of doubling. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]

def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x

variable {H K U V T : A → Prop}

theorem wbase : Base (@W A _) where
  zero := by unfold W; grind
  plus := by unfold W; grind
  neg := by unfold W; grind

theorem meet_base (u : Base U) (v : Base V) : Base (meet U V) where
  zero := ⟨u.zero,v.zero⟩
  plus := fun h k => ⟨u.plus h.1 k.1,v.plus h.2 k.2⟩
  neg := fun h => ⟨u.neg h.1,v.neg h.2⟩

theorem soc_base (b : Base H) : Base (soc H) := meet_base b wbase

theorem dbl_base (b : Base H) : Base (dbl H) where
  zero := ⟨0,b.zero,by grind⟩
  plus := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,b.plus hx hy,by grind⟩
  neg := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,b.neg hx,by grind⟩

theorem flag (four : ∀ x : A, W (x+x)) (b : Base H) (x : A) (hx : dbl H x) :
    soc H x := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨b.plus hy hy,four y⟩

noncomputable def liftOf (H : A → Prop) (x : A) : A :=
  if h : dbl H x then Classical.choose h else 0

theorem lift_spec {x : A} (h : dbl H x) :
    H (liftOf H x) ∧ liftOf H x + liftOf H x = x := by
  simp only [liftOf, dite_eq_left h]
  exact Classical.choose_spec h

theorem fiber (b : Base H) {x y : A} (h : dbl H x) :
    H y ∧ y+y=x ↔ soc H (y - liftOf H x) := by
  obtain ⟨h1,h2⟩ := lift_spec h
  constructor
  · intro hy
    refine ⟨b.minus hy.1 h1, ?_⟩
    unfold W
    grind
  · rintro ⟨hy,e⟩
    have := b.plus hy h1
    unfold W at e
    rw [show y-liftOf H x+liftOf H x=y by grind] at this
    exact ⟨this,by grind⟩

theorem plus_defect (b : Base H) {x y : A} (hx : dbl H x) (hy : dbl H y) :
    soc H (liftOf H x + liftOf H y - liftOf H (x+y)) := by
  obtain ⟨h1,h2⟩ := lift_spec hx
  obtain ⟨h3,h4⟩ := lift_spec hy
  exact (fiber b ((dbl_base b).plus hx hy)).mp ⟨b.plus h1 h3,by grind⟩

def common (H K : A → Prop) := meet (dbl H) (dbl K)
def kernelSum (H K : A → Prop) := SumMem (soc H) (soc K)
noncomputable def diff (H K : A → Prop) (x : A) := liftOf H x - liftOf K x

theorem diff_mem {x : A} (hx : common H K x) : W (diff H K x) := by
  have a := (lift_spec hx.1).2
  have b := (lift_spec hx.2).2
  unfold diff W
  grind

theorem diff_add (h : Base H) (k : Base K) {x y : A}
    (hx : common H K x) (hy : common H K y) :
    kernelSum H K (diff H K x + diff H K y - diff H K (x+y)) := by
  refine ⟨_,_,plus_defect h hx.1 hy.1,
    (soc_base k).neg (plus_defect k hx.2 hy.2), ?_⟩
  unfold diff
  grind

/-- The extra part of the sum in the two-torsion space is exactly
the image of the difference of the two sections, modulo V+V'. -/
theorem sum_image (h : Base H) (k : Base K) (z : A) :
    soc (SumMem H K) z ↔ ∃ x, common H K x ∧ kernelSum H K (z - diff H K x) := by
  constructor
  · rintro ⟨⟨a,b,ha,hb,rfl⟩,eq⟩
    unfold W at eq
    have x : dbl H (a+a) := ⟨a,ha,rfl⟩
    have y : dbl K (a+a) := ⟨-b,k.neg hb,by grind⟩
    refine ⟨_,⟨x,y⟩,_,_,(fiber h x).mp ⟨ha,rfl⟩,
      (soc_base k).neg ((fiber k y).mp ⟨k.neg hb,by grind⟩),?_⟩
    unfold diff
    grind
  · rintro ⟨x,hx,a,b,⟨ha,wa⟩,⟨hb,wb⟩,eq⟩
    have w := diff_mem hx
    refine ⟨⟨_,_,h.plus ha (lift_spec hx.1).1,k.minus hb (lift_spec hx.2).1,?_⟩,?_⟩
    · unfold diff at eq
      grind
    · rw [show z = a + b + diff H K x by grind]
      exact wbase.plus (wbase.plus wa wb) w

/-- A partially defined map on an elementary abelian subgroup. -/
structure LinearOn (S : A → Prop) (f : A → A) : Prop where
  target : ∀ {x}, S x → W (f x)
  plus : ∀ {x y}, S x → S y → f (x+y) = f x + f y

theorem linear_extension (d : Domain A) {S : A → Prop} (s : Base S)
    (u : Base U) (sub : ∀ x, S x → U x) (wu : ∀ x, U x → W x)
    (R : A → A → Prop)
    (add : ∀ {x y a b}, U x → U y → R x a → R y b → R (x+y) (a+b))
    (sur : ∀ x, U x → ∃ a, W a ∧ R x a)
    (f : A → A) (lf : LinearOn S f) (rf : ∀ x, S x → R x (f x)) :
    ∃ g, LinearOn U g ∧ (∀ x, U x → R x (g x)) ∧ ∀ x, S x → g x = f x := by
  have step (xs : List A) :
      ∃ (T : A → Prop) (g : A → A), Base T ∧ (∀ x, T x → U x) ∧
        LinearOn T g ∧ (∀ x, T x → R x (g x)) ∧ (∀ x, S x → T x ∧ g x = f x) ∧
        ∀ x, x ∈ xs → U x → T x := by
    induction xs with
    | nil => exact ⟨S,f,s,sub,lf,rf,fun _ h => ⟨h,rfl⟩,by simp⟩
    | cons z xs ih =>
      obtain ⟨T,g,t,tu,lg,rg,old,all⟩ := ih
      by_cases h : U z ∧ ¬ T z
      · obtain ⟨a,wa,ra⟩ := sur z h.1
        let P (x : A) := T x ∨ T (x-z)
        let k (x : A) := if T x then g x else g (x-z) + a
        have wz := wu z h.1
        unfold W at wz wa
        have alt {x : A} (hx : T (x-z)) : ¬ T x := by
          intro e
          have := t.minus e hx
          rw [show x - (x-z) = z by grind] at this
          exact h.2 this
        have pb : Base P := by
          refine ⟨.inl t.zero,?_,?_⟩
          · rintro x y (x1|x2) (y1|y2)
            · exact .inl (t.plus x1 y1)
            · exact .inr (by rw [show x+y-z=x+(y-z) by grind]; exact t.plus x1 y2)
            · exact .inr (by rw [show x+y-z=x-z+y by grind]; exact t.plus x2 y1)
            · exact .inl (by rw [show x+y=x-z+(y-z) by grind]; exact t.plus x2 y2)
          · rintro x (hx|hx)
            · exact .inl (t.neg hx)
            · exact .inr (by rw [show -x-z= -(x-z) by grind]; exact t.neg hx)
        have id1 {x : A} (hx : T x) : k x = g x := ite_eq_left hx
        have id2 {x : A} (hx : T x) : k (x+z) = g x + a := by
          have e : x+z-z=x := by grind
          unfold k
          rw [ite_eq_right (alt (e.symm ▸ hx)), e]
        refine ⟨P,k,pb,?_,⟨?_,?_⟩,?_,?_,?_⟩
        · rintro x (hx|hx)
          · exact tu x hx
          · simpa only [show x-z+z=x by grind] using u.plus (tu _ hx) h.1
        · rintro x (hx|hx)
          · rw [id1 hx]; exact lg.target hx
          · simp only [k, ite_eq_right (alt hx)]
            exact wbase.plus (lg.target hx) wa
        · rintro x y (hx|hx) (hy|hy)
          · rw [id1 (t.plus hx hy),id1 hx,id1 hy,lg.plus hx hy]
          · have aux := id2 (t.plus hx hy)
            rw [show x+(y-z)+z=x+y by grind,lg.plus hx hy] at aux
            rw [aux,id1 hx,show k y=g (y-z)+a from ite_eq_right (alt hy)]
            grind
          · have aux := id2 (t.plus hx hy)
            rw [show x-z+y+z=x+y by grind,lg.plus hx hy] at aux
            rw [aux,id1 hy,show k x=g (x-z)+a from ite_eq_right (alt hx)]
            grind
          · have aux := id1 (t.plus hx hy)
            rw [lg.plus hx hy,show x-z+(y-z)=x+y by grind] at aux
            rw [aux,show k x=g (x-z)+a from ite_eq_right (alt hx),
              show k y=g (y-z)+a from ite_eq_right (alt hy)]
            grind
        · rintro x (hx|hx)
          · rw [id1 hx]; exact rg _ hx
          · rw [show k x=g (x-z)+a from ite_eq_right (alt hx)]
            simpa only [show x-z+z=x by grind] using add (tu _ hx) h.1 (rg _ hx) ra
        · intro x hx
          exact ⟨.inl (old x hx).1,(id1 (old x hx).1).trans (old x hx).2⟩
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|he
          · exact .inr (by rw [show x-x=0 by grind]; exact t.zero)
          · exact .inl (all x he hu)
      · refine ⟨T,g,t,tu,lg,rg,old,?_⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|he
        · exact Classical.byContradiction (fun e => h ⟨hu,e⟩)
        · exact all x he hu
  obtain ⟨T,g,_,tu,lg,rg,old,all⟩ := step d.items
  have e : T=U := funext fun x => propext ⟨tu x,all x (d.complete x)⟩
  subst T
  exact ⟨g,lg,rg,fun x hx => (old x hx).2⟩

/-- A representative of a linear map with values in W/T. -/
structure ModMap (S T : A → Prop) (p : A → A) : Prop where
  mem : ∀ {x}, S x → W (p x)
  add : ∀ {x y}, S x → S y → T (p x + p y - p (x+y))

theorem diff_linear (h : Base H) (k : Base K) :
    ModMap (common H K) (kernelSum H K) (diff H K) :=
  ⟨diff_mem, diff_add h k⟩

theorem lift_and_extend (d : Domain A) (u : Base U) (t : Base T)
    (wu : ∀ x, U x → W x) {p : A → A} (hp : ModMap U T p) :
    ∃ g, LinearOn W g ∧ ∀ x, U x → T (g x - p x) := by
  let S (x : A) := x = 0
  have s : Base S := ⟨rfl,by unfold S; grind,by unfold S; grind⟩
  have f : LinearOn S (fun _ : A => 0) := ⟨fun _ => wbase.zero, by intros; grind⟩
  have e : T (0 - p 0) := by
    have a := t.neg (hp.add u.zero u.zero)
    rw [show (0:A)+0=0 by grind] at a
    rwa [show 0-p 0= -(p 0 + p 0-p 0) by grind]
  have add : ∀ {x y a b : A}, U x → U y → T (a-p x) → T (b-p y) →
      T (a+b-p (x+y)) := by
    intro x y a b hx hy ha hb
    rw [show a+b-p (x+y)=(a-p x)+(b-p y)+(p x+p y-p (x+y)) by grind]
    exact t.plus (t.plus ha hb) (hp.add hx hy)
  obtain ⟨g,lg,rg,_⟩ := linear_extension d s u (by rintro _ rfl; exact u.zero) wu
    (fun x a => T (a-p x)) add
    (fun x hx => ⟨p x,hp.mem hx,by rw [show p x-p x=0 by grind];exact t.zero⟩)
    _ f (by rintro _ rfl;exact e)
  obtain ⟨k,lk,_,eq⟩ := linear_extension d u wbase wu (fun _ h => h)
    (fun _ _ => True) (by intros; trivial) (fun _ _ => ⟨0,wbase.zero,trivial⟩)
    _ lg (fun _ _ => trivial)
  exact ⟨k,lk,fun x hx => by rw [eq x hx];exact rg x hx⟩

def twist (f : A → A) (x : A) := x + f (x+x)
def move (f : A → A) (H : A → Prop) (x : A) := H (twist f x)

variable {f : A → A}
variable (four : ∀ x : A, W (x+x)) (l : LinearOn W f)

include four l in
theorem twist_double (x : A) : twist f x + twist f x = x+x := by
  have e := l.target (four x)
  unfold W at e
  unfold twist
  grind

include four l in
theorem involution (x : A) : twist f (twist f x) = x := by
  have e := l.target (four x)
  unfold W at e
  rw [twist,twist_double four l,twist]
  grind

include four l in
theorem twist_plus (x y : A) : twist f (x+y) = twist f x + twist f y := by
  unfold twist
  rw [show x+y+(x+y)=x+x+(y+y) by grind,l.plus (four x) (four y)]
  grind

include l in
theorem twist_fix (x : A) (hx : W x) : twist f x = x := by
  have h := l.plus wbase.zero wbase.zero
  rw [show (0:A)+0=0 by grind] at h
  rw [twist,hx]
  grind

include four l in
theorem move_base (h : Base H) : Base (move f H) where
  zero := by unfold move; rw [twist_fix l _ wbase.zero];exact h.zero
  plus := by
    intro a b ha hb
    unfold move
    rw [twist_plus four l]
    exact h.plus ha hb
  neg := by
    intro a ha
    have e := twist_plus four l a (-a)
    rw [show a + -a = 0 by grind,twist_fix l _ wbase.zero] at e
    unfold move
    rw [show twist f (-a) = -twist f a by grind]
    exact h.neg ha

include four l in
theorem move_dbl (H : A → Prop) : dbl (move f H) = dbl H := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,twist_double four l y⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨twist f y,by unfold move;rw [involution four l]; exact hy,twist_double four l y⟩

include l in
theorem move_soc (H : A → Prop) : soc (move f H) = soc H := by
  funext x
  by_cases e : W x
  · simp only [soc,move,twist_fix l x e]
  · simp [soc,e]

/-- Actual subgroups with a specified flag. -/
def realization (U V H : A → Prop) := Base H ∧ dbl H = U ∧ soc H = V
abbrev Fiber (U V : A → Prop) := { H // realization U V H }

def shift (four : ∀ x : A, W (x+x)) (l : LinearOn W f) (H : Fiber U V) : Fiber U V :=
  ⟨move f H.val,move_base four l H.property.1,
   (move_dbl four l _).trans H.property.2.1,(move_soc l _).trans H.property.2.2⟩

include four l in
theorem shift_twice (H : Fiber U V) : shift four l (shift four l H) = H := by
  apply Subtype.ext
  funext x
  exact congrArg H.val (involution four l x)

include four l in
theorem section_change (H : Fiber U V) {x : A} (hx : U x) :
    V (liftOf (shift four l H).val x - liftOf H.val x - f x) := by
  have hx₁ : dbl H.val x := H.property.2.1.symm ▸ hx
  have hx₂ : dbl (shift four l H).val x := (shift four l H).property.2.1.symm ▸ hx
  obtain ⟨hy,ey⟩ := lift_spec hx₁
  have eq : twist f (liftOf H.val x) = liftOf H.val x + f x := by rw [twist,ey]
  have hy₂ : (shift four l H).val (twist f (liftOf H.val x)) := by
    change H.val (twist f (twist f _))
    rw [involution four l]
    exact hy
  have aux := (soc_base (shift four l H).property.1).neg
    ((fiber (shift four l H).property.1 hx₂).mp
      ⟨hy₂,(twist_double four l _).trans ey⟩)
  rw [(shift four l H).property.2.2,eq] at aux
  rwa [show liftOf (shift four l H).val x - liftOf H.val x - f x =
    -(liftOf H.val x + f x - liftOf (shift four l H).val x) by grind]

variable {U' V' : A → Prop}

def realizes (K : Fiber U' V') (p : A → A) (H : Fiber U V) : Prop :=
  ∀ x, meet U U' x → SumMem V V' (diff H.val K.val x - p x)

noncomputable def frequency (hs : Domain (Fiber U V)) (K : Fiber U' V') (p : A → A) :=
  hs.sum (fun H => if realizes K p H then 1 else 0)

theorem sub_map {p q : A → A} (t : Base T)
    (m : ModMap U T p) (n : ModMap U T q) : ModMap U T (fun x => q x - p x) where
  mem := fun hx => wbase.minus (n.mem hx) (m.mem hx)
  add := by
    intro x y hx hy
    rw [show q x-p x+(q y-p y)-(q (x+y)-p (x+y))=
         (q x+q y-q (x+y))-(p x+p y-p (x+y)) by grind]
    exact t.minus (n.add hx hy) (m.add hx hy)

/- Conditional uniformity, tested against any two maps to W/(V+V').
Every linear map is given by its representatives, with no assumption that
those representatives themselves are additive. -/
include four in
theorem uniform_difference (d : Domain A) (hs : Domain (Fiber U V))
    (H₀ : Fiber U V) (K : Fiber U' V') {p q : A → A}
    (m : ModMap (meet U U') (SumMem V V') p)
    (n : ModMap (meet U U') (SumMem V V') q) :
    frequency hs K p = frequency hs K q := by
  have u : Base U := H₀.property.2.1 ▸ dbl_base H₀.property.1
  have v : Base V := H₀.property.2.2 ▸ soc_base H₀.property.1
  have u' : Base U' := K.property.2.1 ▸ dbl_base K.property.1
  have v' : Base V' := K.property.2.2 ▸ soc_base K.property.1
  have j := meet_base u u'
  have t := v.join v'
  have wj : ∀ x, meet U U' x → W x := by
    intro x hx
    have he := hx.1
    rw [← H₀.property.2.1] at he
    exact (flag four H₀.property.1 x he).2
  obtain ⟨f,lf,ef⟩ := lift_and_extend d j t wj (sub_map t m n)
  unfold frequency
  rw [← hs.reindex (shift four lf) (shift four lf) (shift_twice four lf)
    (shift_twice four lf) (fun H => if realizes K q H then 1 else 0)]
  apply hs.congr
  intro H
  have he : realizes K p H ↔ realizes K q (shift four lf H) := by
    have delta (x : A) (hx : meet U U' x) :
        SumMem V V' ((diff (shift four lf H).val K.val x-q x) -
          (diff H.val K.val x-p x)) := by
      have e := t.plus (v'.left_in _ (section_change four lf H hx.1)) (ef x hx)
      unfold diff
      rwa [show liftOf (shift four lf H).val x - liftOf K.val x - q x -
        (liftOf H.val x - liftOf K.val x - p x) =
        liftOf (shift four lf H).val x - liftOf H.val x - f x + (f x - (q x - p x)) by grind]
    constructor
    · intro h x hx
      have aux := t.plus (delta x hx) (h x hx)
      rwa [show diff (shift four lf H).val K.val x - q x =
        ((diff (shift four lf H).val K.val x - q x) - (diff H.val K.val x - p x))
          + (diff H.val K.val x - p x) by grind]
    · intro h x hx
      have aux := t.minus (h x hx) (delta x hx)
      rwa [show diff H.val K.val x - p x = (diff (shift four lf H).val K.val x - q x) -
        ((diff (shift four lf H).val K.val x - q x) - (diff H.val K.val x - p x)) by grind]
  simp only [he]

end Dicyclic.Flags

end
section -- GroupTypes

/-!
Finite realization of the abelian subgroup types. The only enumeration supplied
to the construction is a list of the elements of the ambient abelian group.
-/

namespace Dicyclic.Types

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical

variable {X Y : Type}

theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨r, hr, hm⟩ := ih
    by_cases h : a ∈ r
    · refine ⟨r, hr, ?_⟩
      intro x
      rw [List.mem_cons, ← hm]
      exact ⟨Or.inr, fun hx => hx.elim (fun e => e.symm ▸ h) id⟩
    · refine ⟨a :: r, List.nodup_cons.mpr ⟨h, hr⟩, ?_⟩
      intro x
      rw [List.mem_cons, List.mem_cons, hm]

noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X :=
  ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1,
    fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩

noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)

noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)

def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)

theorem masks_cover (p : X → Prop) (l : List X) :
    ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by
  induction l with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons a l ih =>
    obtain ⟨q, hq, he⟩ := ih
    by_cases h : p a
    · refine ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
      intro x
      simp only [he, List.mem_cons]
      grind -abstractProof
    · refine ⟨q, List.mem_append.mpr (.inl hq), ?_⟩
      intro x
      rw [he, List.mem_cons]
      grind -abstractProof

noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])

noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) :=
  ontoDomain d (Quotient.mk s) Quotient.exists_rep

theorem positive (d : Domain X) (x : X) : 0 < d.card := by
  have h := mono (f := fun y => if x = y then 1 else 0) (g := fun _ => 1) d
    (by intro y; split <;> omega)
  rw [d.single x (fun _ => 1)] at h
  exact h

theorem cardinal_eq (d e : Domain X) : d.card = e.card := by
  have h := matching d e (fun _ => True) (fun _ => True) (fun x y => x = y)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun x _ => ⟨x, fun _ => Iff.rfl⟩)
    (fun y _ => ⟨y, fun _ => eq_comm⟩)
  simpa only [ite_true, Domain.card] using h

theorem uniform_divides [IntModule X] [IntModule Y] (d : Domain X) (e : Domain Y)
    (f : X → Y) (hp : ∀ x y, f (x + y) = f x + f y) (hs : Function.Surjective f) :
    e.card ∣ d.card := by
  have h := d.uniform e f hp hs (fun y => if (0 : Y) = y then 1 else 0)
  rw [e.single 0 (fun _ => 1), Nat.mul_one, Nat.mul_comm] at h
  exact ⟨_, h.symm⟩

variable {B : Type} [IntModule B] {s t u : Point B}

/-- Additive maps on subgroups. Values on the complement are ignored. -/
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b

structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a

namespace Hom

def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩

def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]

theorem zero (f : Hom s t) : f.map 0 = 0 := by
  have h := f.plus 0 0 s.property.zero s.property.zero
  rw [AddCommMonoid.zero_add] at h
  grind -abstractProof

theorem neg (f : Hom s t) (a : B) (ha : s.val a) : f.map (-a) = -f.map a := by
  have h := f.plus (-a) a (s.property.neg ha) ha
  rw [AddCommGroup.neg_add_cancel, f.zero] at h
  grind -abstractProof

def image (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : Point B :=
  ⟨fun b => ∃ a, u.val a ∧ f.map a = b, by
    constructor
    · exact ⟨0, u.property.zero, f.zero⟩
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, u.property.plus ha hb, f.plus _ _ (le _ ha) (le _ hb)⟩
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨-a, u.property.neg ha, f.neg a (le _ ha)⟩⟩

theorem image_le (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    ∀ a, (f.image u le).val a → t.val a := by
  rintro _ ⟨a, ha, rfl⟩
  exact f.mem a (le _ ha)

end Hom

namespace Iso

def identity (s : Point B) : Iso s s :=
  ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩

def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩

def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]

def restrict (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    Iso u (e.f.image u le) where
  f := ⟨e.f.map, fun a ha => ⟨a, ha, rfl⟩, fun a b ha hb => e.f.plus a b (le _ ha) (le _ hb)⟩
  g := ⟨e.g.map, by
    rintro _ ⟨a, ha, rfl⟩
    rwa [e.left _ (le _ ha)],
    fun a b ha hb => e.g.plus a b (e.f.image_le u le _ ha) (e.f.image_le u le _ hb)⟩
  left a ha := e.left _ (le _ ha)
  right a ha := e.right _ (e.f.image_le u le _ ha)

theorem inverse_image (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    e.g.image (e.f.image u le) (e.f.image_le u le) = u := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b, ⟨x, hx, rfl⟩, rfl⟩
    rwa [e.left _ (le _ hx)]
  · intro ha
    exact ⟨_, ⟨a, ha, rfl⟩, e.left a (le _ ha)⟩

theorem order_eq (e : Iso s t) (d : Domain B) :
    d.sum (ind s.val) = d.sum (ind t.val) := by
  refine matching d d s.val t.val (fun a b => s.val a ∧ e.f.map a = b) ?_ ?_ ?_
  · rintro a b ⟨ha, rfl⟩
    exact ⟨ha, e.f.mem _ ha⟩
  · intro a ha
    exact ⟨e.f.map a, fun b => and_iff_right ha⟩
  · intro b hb
    refine ⟨e.g.map b, ?_⟩
    intro a
    constructor
    · rintro ⟨ha, rfl⟩
      exact e.left _ ha
    · rintro rfl
      exact ⟨e.g.mem _ hb, e.right _ hb⟩

end Iso

noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) :=
  quotientDomain d s.property.congruence

theorem lagrange (d : Domain B) (s : Point B) (r : Domain (Space s)) :
    d.card = d.sum (ind s.val) * r.card := by
  have hh := d.uniform r s.property.coset (fun _ _ => rfl)
    (fun q => Quotient.inductionOn q (fun a => ⟨a, rfl⟩))
    (fun q => if (0 : Space s) = q then 1 else 0)
  rw [r.single 0 (fun _ => 1), Nat.mul_one] at hh
  rw [← hh]
  apply congrArg (· * r.card)
  apply d.congr
  intro a
  simp only [ind, eq_comm (a := (0 : Space s)), zero_iff]

theorem order_positive (d : Domain B) (s : Point B) : 0 < d.sum (ind s.val) := by
  have h := positive d 0
  rw [lagrange d s (spaces d s)] at h
  exact Nat.pos_of_mul_pos_right h

theorem order_strict (d : Domain B) (s t : Point B)
    (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) :
    d.sum (ind s.val) < d.sum (ind t.val) := by
  have hh : ∀ a, ind s.val a ≤ ind t.val a := by
    intro a
    by_cases h : s.val a
    · simp [ind, h, le a h]
    · simp [ind, h]
  have hl := mono d hh
  apply Nat.lt_of_le_of_ne hl
  intro he
  apply ne
  apply Subtype.ext
  funext a
  apply propext
  refine ⟨le a, ?_⟩
  intro ha
  have hm := eq_of_sum d hh he a
  by_cases hs : s.val a
  · exact hs
  · simp [ind, hs, ha] at hm

def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩

abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)

def tag (s : Point B) : Shape B := Quotient.mk _ s

theorem tag_iff (s t : Point B) : tag s = tag t ↔ Nonempty (Iso s t) :=
  ⟨Quotient.exact (s := isomorphism B), Quotient.sound (s := isomorphism B)⟩

noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)

theorem rep_tag (r : Shape B) : tag (rep r) = r := Classical.choose_spec (Quotient.exists_rep r)

noncomputable def order (d : Domain B) : Shape B → Nat :=
  Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val))
    (fun _ _ ⟨e⟩ => e.order_eq d)

theorem order_tag (d : Domain B) (s : Point B) :
    order d (tag s) = d.sum (ind s.val) := rfl

noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r

theorem index_tag (d : Domain B) (s : Point B) :
    index d (tag s) = (spaces d s).card :=
  Nat.div_eq_of_eq_mul_right (order_positive d s) (lagrange d s (spaces d s))

noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)

theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a :=
  decide_eq_true_iff

theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) :
    index d (tag t) ∣ index d (tag s) := by
  rw [index_tag, index_tag]
  have h := (below_iff s t).mp le
  exact uniform_divides _ _ (s.property.project t.property h)
    (s.property.project_add t.property h) (s.property.project_onto t.property h)

def mapsTo (e : Iso s t) (r : Shape B) (u v : Point B) : Prop :=
  tag u = r ∧ ∃ h : ∀ a, u.val a → s.val a, e.f.image u h = v

theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t)
    (r : Shape B) :
    ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by
  obtain ⟨e⟩ := (tag_iff _ _).mp ht
  refine matching ps ps (fun u => tag u = r ∧ below u s = true)
    (fun v => tag v = r ∧ below v t = true) (mapsTo e r) ?_ ?_ ?_
  · rintro u _ ⟨hu, h, rfl⟩
    exact ⟨⟨hu, (below_iff _ _).mpr h⟩, ((tag_iff _ _).mpr ⟨e.restrict u h⟩).symm.trans hu,
      (below_iff _ _).mpr (e.f.image_le u h)⟩
  · rintro u ⟨hu, h⟩
    have le := (below_iff _ _).mp h
    exact ⟨e.f.image u le, fun _ => ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨hu, le, he⟩⟩⟩
  · rintro v ⟨hv, h⟩
    have le := (below_iff _ _).mp h
    refine ⟨e.g.image v le, ?_⟩
    intro u
    constructor
    · rintro ⟨_, hu, rfl⟩
      exact e.inverse_image u hu
    · rintro rfl
      exact ⟨((tag_iff _ _).mpr ⟨e.symm.restrict v le⟩).symm.trans hv, e.g.image_le v le,
        e.symm.inverse_image v le⟩

def top (B : Type) [IntModule B] : Point B :=
  ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩

def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩

/-- No subgroup data need to be supplied. The points are actual subgroup
predicates. The type labels are their additive isomorphism classes. -/
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d

noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm

variable {A : Type} [IntModule A] {z : A}

noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)

noncomputable def cyclicInternal (d : Domain A) (z : A) :=
  restrict (points d) (fun s => Cyclic z (inner s.val))

noncomputable def baseQuotient (d : Domain A) (hz : z + z = 0) :
    Domain (squareSpan_base hz).Factor :=
  quotientDomain d (squareSpan_base hz).congruence

/-- All-pairs formula on the actual finite group without any auxiliary model
hypotheses. The inner and outer labels are the two bijections of Groups.lean. -/
theorem finite_all (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let m := model b
    let a := (allInternal d).card
    let e := Presentation.E m
    let f := combined (inside (allInternal d)) ((presentation b).outside (canonical hz))
    f (fun _ => 1) = a + e ∧
    pairs z f = a^2 + 2 * a * e + m.shapes.sum (fun t => m.F t / m.index t * m.chainFactor t) :=
  (presentation (baseQuotient d hz)).all_count (canonical hz) (allInternal d)

theorem finite_cyclic (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let c := (cyclicInternal d z).card
    let f := combined (inside (cyclicInternal d z)) (cyclicExt (canonical hz) b)
    f (fun _ => 1) = c + b.card ∧
    pairs z f = c^2 + 2 * c * b.card + b.card * b.sum Model.doubleZero :=
  cyclic_count (canonical hz) hz (cyclicInternal d z) (baseQuotient d hz)

/-- Coordinate models for the square reduction. -/
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)

instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _

def cyclicDomain (n : Nat) : Domain (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem card_eq_length (d : Domain X) : d.card = d.items.length := by
  unfold Domain.card Domain.sum
  induction d.items with
  | nil => rfl
  | cons a l ih => simp [ih, Nat.add_comm]

theorem cyclic_card (n : Nat) : (cyclicDomain n).card = n := by
  rw [card_eq_length]
  exact List.length_finRange

noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)

theorem product_sum (d : Domain X) (e : Domain Y) (a : Domain (X × Y))
    (f : X × Y → Nat) : a.sum f = d.sum fun x => e.sum fun y => f (x,y) := by
  rw [a.split d Prod.fst]
  apply d.congr
  intro x
  rw [a.split e Prod.snd]
  apply e.congr
  intro y
  refine Eq.trans ?_ (a.single (x,y) f)
  apply a.congr
  rintro ⟨u,v⟩
  simp only [Prod.mk.injEq]
  by_cases hu : u = x <;> by_cases hv : v = y <;> simp [Ne.symm, *]

theorem product_card (d : Domain X) (e : Domain Y) (a : Domain (X × Y)) :
    a.card = d.card * e.card := by
  rw [Domain.card, product_sum d e, d.const]
  rfl

theorem fin_smul (n : Nat) [NeZero n] (a b : Nat) :
    a • Fin.ofNat n b = Fin.ofNat n (a*b) := by
  induction a with
  | zero => rw [NatModule.zero_nsmul, Nat.zero_mul, Fin.ofNat_zero]
  | succ a ih =>
    rw [NatModule.add_one_nsmul, ih, Nat.succ_mul]
    exact Fin.ext (Nat.add_mod _ _ _).symm

theorem fin_one (n : Nat) [NeZero n] (a : Nat) : a • (1 : Fin n) = Fin.ofNat n a := by
  rw [show (1 : Fin n) = Fin.ofNat n 1 by rfl, fin_smul, Nat.mul_one]

theorem fin_zero_iff (n : Nat) [NeZero n] (a : Nat) :
    Fin.ofNat n a = 0 ↔ n ∣ a := by
  rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_zero]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem period_reduce {n : Nat} {a : A} (h : n • a = 0) (k : Nat) :
    (k % n) • a = k • a := by
  conv => rhs; rw [← Nat.mod_add_div k n]
  rw [NatModule.add_nsmul, Nat.mul_comm n, NatModule.mul_nsmul, h,
    NatModule.nsmul_zero, AddCommMonoid.add_zero]

theorem finite_add {n : Nat} [NeZero n] {a : A} (h : n • a = 0) (x y : Fin n) :
    (x+y).val • a = x.val • a + y.val • a := by
  rw [Fin.val_add, period_reduce h, NatModule.add_nsmul]

variable {k : Nat} [NeZero k]

def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k

theorem half_val (k : Nat) [NeZero k] : (half k).val = k := by
  have := NeZero.ne k
  exact Nat.mod_eq_of_lt (by omega)

theorem half_nonzero (k : Nat) [NeZero k] : half k ≠ 0 := by
  intro h
  have := half_val k
  rw [h, Fin.val_zero] at this
  exact NeZero.ne k this.symm

theorem half_double (k : Nat) [NeZero k] : half k + half k = 0 := by
  apply Fin.ext
  rw [Fin.val_add, half_val, ← Nat.two_mul, Nat.mod_self, Fin.val_zero]

theorem two_remainders {j : Nat} (hj : j < 2*k) : k ∣ j ↔ j = 0 ∨ j = k := by
  constructor
  · intro h
    by_cases hlt : j < k
    · exact .inl (Nat.eq_zero_of_dvd_of_lt h hlt)
    · have hsub := Nat.dvd_sub h (Nat.dvd_refl k)
      have := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
      exact .inr (by omega)
  · rintro (rfl | rfl)
    · exact Nat.dvd_zero _
    · exact Nat.dvd_refl _

theorem half_cases (x : Fin (2*k)) : x+x = 0 ↔ x = 0 ∨ x = half k := by
  constructor
  · intro h
    have hh := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_zero, ← Nat.two_mul] at hh
    have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      (Nat.dvd_of_mod_eq_zero hh)
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, half_val]
    exact (two_remainders x.isLt).mp hd
  · rintro (rfl | rfl)
    · exact AddCommMonoid.add_zero _
    · exact half_double k

omit [NeZero k] in
theorem scalar_half {a : A} (h : a+a=0) {b : A} (he : k • b = a) :
    (2*k) • b = 0 := by
  rw [NatModule.mul_nsmul, he, NatModule.add_one_nsmul, NatModule.one_nsmul, h]

def shear (k : Nat) [NeZero k] (b : A) (x : A × Fin (2*k)) : A × Fin (2*k) :=
  (x.1 - x.2.val • b, x.2)

theorem shear_bijective (b : A) :
    Function.Injective (shear k b) ∧ Function.Surjective (shear k b) := by
  constructor
  · rintro ⟨a,i⟩ ⟨c,j⟩ he
    simp only [shear, Prod.mk.injEq] at he
    obtain ⟨h, rfl⟩ := he
    have : a = c := by grind -abstractProof
    rw [this]
  · rintro ⟨a,i⟩
    refine ⟨(a + i.val • b, i), ?_⟩
    simp [shear, AddCommGroup.add_sub_cancel]

theorem shear_add {b : A} (h : (2*k) • b = 0) (x y : A × Fin (2*k)) :
    shear k b (x+y) = shear k b x + shear k b y := by
  apply Prod.ext
  · change x.1 + y.1 - (x.2+y.2).val • b = (x.1 - x.2.val • b) + (y.1 - y.2.val • b)
    rw [finite_add h]
    grind -abstractProof
  · rfl

theorem shear_square {a b : A} (he : k • b = a) :
    shear k b (a, half k) = (0, half k) := by
  simp [shear, half_val, he, AddCommGroup.sub_self]

def halve (a : Fin (2*k)) := Fin.ofNat k a.val

theorem halve_zero (a : Fin (2*k)) : halve a = 0 ↔ a = 0 ∨ a = half k := by
  rw [halve, fin_zero_iff, two_remainders a.isLt, Fin.ext_iff, Fin.ext_iff, Fin.val_zero, half_val]

theorem halve_add (a b : Fin (2*k)) : halve (a+b) = halve a + halve b := by
  apply Fin.ext
  rw [halve, halve, halve, Fin.val_add, Fin.val_ofNat, Fin.val_add, Fin.val_ofNat,
    Fin.val_ofNat, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2), Nat.add_mod]

theorem halve_onto (a : Fin k) : ∃ b : Fin (2*k), halve b = a := by
  exact ⟨⟨a.val, by omega⟩, Fin.ofNat_val_eq_self a⟩

/-- The only obstruction to removing the other coordinates of z is solving
k b = a. The next lemma supplies b for the shortest supported coordinate. -/
def reduced {a b : A} (h : a+a=0) (he : k • b = a) :
    Projection (a, half k) (A × Fin k) where
  map x := (x.1 - x.2.val • b, halve x.2)
  plus x y := Prod.ext (congrArg (@Prod.fst A (Fin (2*k))) (shear_add (scalar_half h he) x y))
    (halve_add x.2 y.2)
  surj := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := halve_onto j
    exact ⟨(x + i.val • b, i), Prod.ext AddCommGroup.add_sub_cancel rfl⟩
  kernel := by
    rintro ⟨x, j⟩
    change (x - j.val • b, halve j) = (0,0) ↔
      (x, j) = (0,0) ∨ (x, j) = (a, half k)
    simp only [Prod.mk.injEq, halve_zero, AddCommGroup.sub_eq_zero_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact .inl ⟨by rw [hx, Fin.val_zero, NatModule.zero_nsmul], rfl⟩
      · exact .inr ⟨by rw [hx, half_val, he], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [Fin.val_zero, NatModule.zero_nsmul], .inl rfl⟩
      · exact ⟨by rw [half_val, he], .inr rfl⟩

omit [NeZero k] in
theorem supports_root {m : Nat} [NeZero m] (x : Fin (2*m)) (hx : x+x = 0)
    (h : x ≠ 0 → k ∣ m) : ∃ b, k • b = x := by
  by_cases he : x = 0
  · exact ⟨0, (NatModule.nsmul_zero k).trans he.symm⟩
  obtain ⟨d, hd⟩ := h he
  refine ⟨Fin.ofNat (2*m) d, ?_⟩
  rw [fin_smul, ← hd]
  exact (Or.resolve_left ((half_cases x).mp hx) he).symm

theorem shortest_root {ι : Type} (e : ι → Nat) (j : Nat)
    (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) :
    ∃ b, (2^j) • b = x := by
  have h (i : ι) : ∃ b, (2^j) • b = x i :=
    supports_root (x i) (congrFun hx i) (fun h => Nat.pow_dvd_pow _ (hs i h))
  exact ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

/-- Fin (2 * 2^j) is replaced by Fin (2^j). Coordinates of smaller
exponent are allowed when their entries in the distinguished square vanish.
An additional direct factor can be left fixed. -/
noncomputable def shortest {ι : Type} (e : ι → Nat) (j : Nat)
    (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) (R : Type)
    [IntModule R] :
    Projection (((0 : R), x), half (2^j)) ((R × (∀ i, Fin (2*2^(e i)))) × Fin (2^j)) :=
  reduced (Prod.ext (AddCommMonoid.zero_add _) hx)
    (b := ((0 : R), Classical.choose (shortest_root e j x hx hs)))
    (Prod.ext (NatModule.nsmul_zero _) (Classical.choose_spec (shortest_root e j x hx hs)))

namespace TwoFactors

def long (k : Nat) [NeZero k] :
    Projection ((0 : Fin 2), half k) (Fin 2 × Fin k) where
  map x := (x.1, halve x.2)
  surj := by
    rintro ⟨u, v⟩
    obtain ⟨w, hw⟩ := halve_onto v
    exact ⟨(u,w), Prod.ext rfl hw⟩
  plus x y := Prod.ext rfl (halve_add x.2 y.2)
  kernel := by
    rintro ⟨x, j⟩
    change (x, halve j) = (0,0) ↔ (x,j) = (0,0) ∨ (x,j) = (0,half k)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, halve_zero]
    exact and_or_left

theorem bit (u : Fin 2) : u = 0 ∨ u = 1 := by omega

def short (a : A) (h : a+a=0) : Projection ((1 : Fin 2),a) A where
  map x := x.2 - x.1.val • a
  surj x := ⟨(0,x), by
    change x - (0 : Fin 2).val • a = x
    rw [Fin.val_zero, NatModule.zero_nsmul]
    grind -abstractProof⟩
  plus := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have hh : 2 • a = 0 := by rw [NatModule.add_one_nsmul, NatModule.one_nsmul, h]
    change u + v - (x+y).val • a = (u - x.val • a) + (v - y.val • a)
    rw [finite_add hh]
    grind -abstractProof
  kernel := by
    rintro ⟨x, u⟩
    change u - x.val • a = 0 ↔ (x,u) = (0,0) ∨ (x,u) = (1,a)
    rcases bit x with rfl | rfl
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.zero_nsmul]
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.one_nsmul]

theorem three_squares (z : Fin 2 × Fin (2*k)) (hz : z+z=0) (hn : z ≠ 0) :
    z = (0, half k) ∨ z = (1,0) ∨ z = (1,half k) := by
  obtain ⟨u,v⟩ := z
  have hv : v+v=0 := congrArg Prod.snd hz
  have he := (half_cases v).mp hv
  change (u,v) ≠ (0,0) at hn
  rcases bit u with rfl | rfl <;> rcases he with rfl | rfl <;> simp_all

/-- The long square has a half, so no additive automorphism carries it to
a short square. The two short squares are equivalent by a shear. -/
theorem long_even (h : 2 ∣ k) :
    ∃ x : Fin 2 × Fin (2*k), x+x=(0,half k) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨(0, Fin.ofNat _ d), Prod.ext (AddCommMonoid.add_zero _) ?_⟩
  change Fin.ofNat (2*k) d + Fin.ofNat (2*k) d = half k
  have he := fin_smul (2*k) 2 d
  rw [NatModule.add_one_nsmul, NatModule.one_nsmul, ← hd] at he
  exact he

theorem short_not_even (a : A) (x : Fin 2 × A) : x+x ≠ (1,a) := by
  intro h
  have hx : x.1+x.1=1 := congrArg Prod.fst h
  omega

theorem different_orbits (h : 2 ∣ k) (f : (Fin 2 × Fin (2*k)) → Fin 2 × Fin (2*k))
    (hf : ∀ a b, f (a+b) = f a + f b) (u : Fin (2*k)) :
    f (0, half k) ≠ (1,u) := by
  obtain ⟨x,hx⟩ := long_even h
  rw [← hx, hf]
  exact short_not_even u _

def toggle (a : A) (x : Fin 2 × A) : Fin 2 × A := (x.1, x.2 - x.1.val • a)

theorem toggle_iso (a : A) (h : a+a=0) :
    Function.Injective (toggle a) ∧ Function.Surjective (toggle a) ∧
    (∀ x y, toggle a (x+y) = toggle a x + toggle a y) ∧ toggle a (1,a) = (1,0) := by
  have hc : ∀ x, toggle a (toggle a x) = x := by
    rintro ⟨u,b⟩
    rcases bit u with rfl | rfl <;>
      simp [toggle, NatModule.zero_nsmul, NatModule.one_nsmul] <;> grind -abstractProof
  exact ⟨fun x y e => (hc x).symm.trans ((congrArg (toggle a) e).trans (hc y)),
    fun x => ⟨_, hc x⟩, fun x y => Prod.ext rfl ((short a h).plus x y),
    by simp [toggle, NatModule.one_nsmul, AddCommGroup.sub_self]⟩

def ab (k : Nat) [NeZero k] : Fin 2 × Fin (2*k) := (1,1)
def diag (k : Nat) [NeZero k] (i : Nat) : Fin 2 × Fin k := (Fin.ofNat 2 i, Fin.ofNat k i)

theorem ab_image (k : Nat) [NeZero k] (i : Nat) :
    (long k).map (i • ab k) = diag k i := by
  change (i • (1 : Fin 2), halve (i • (1 : Fin (2*k)))) = _
  rw [fin_one, fin_one]
  exact Prod.ext rfl (Fin.ext (Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2)))

theorem ab_half (h : 2 ∣ k) : k • ab k = (0,half k) := by
  change (k • (1 : Fin 2), k • (1 : Fin (2*k))) = _
  rw [fin_one, fin_one, (fin_zero_iff _ _).mpr h]
  rfl

theorem ab_order (h : 2 ∣ k) (i : Nat) :
    (long k).map (i • ab k) = 0 ↔ k ∣ i := by
  rw [ab_image]
  change (Fin.ofNat 2 i, Fin.ofNat k i) = (0,0) ↔ _
  rw [Prod.mk.injEq, fin_zero_iff, fin_zero_iff]
  exact ⟨And.right, fun he => ⟨Nat.dvd_trans h he, he⟩⟩

theorem ab_labels (h : 2 ∣ k) (i j : Nat) :
    generated ((0 : Fin 2), half k) (i • ab k, true) =
    generated ((0 : Fin 2), half k) (j • ab k, true) ↔ i % k = j % k := by
  have hz : ((0 : Fin 2), half k) + (0,half k) = 0 :=
    Prod.ext (AddCommMonoid.zero_add _) (half_double k)
  rw [← (long k).point_map hz, ← (long k).point_map hz, (long k).point_eq_iff,
    ab_image, ab_image, diag, diag, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.val_ofNat,
    Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat]
  exact ⟨And.right, fun e => ⟨by rw [← Nat.mod_mod_of_dvd i h, e, Nat.mod_mod_of_dvd _ h], e⟩⟩

theorem repeated (h : 2 ∣ k) (j : Fin k) (i : Fin (2*k)) :
    generated ((0 : Fin 2), half k) (i.val • ab k, true) =
    generated ((0 : Fin 2), half k) (j.val • ab k, true) ↔
      i.val = j.val ∨ i.val = j.val + k := by
  rw [ab_labels h, Nat.mod_eq_of_lt j.isLt]
  by_cases hi : i.val < k
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem omitted (h : 2 ∣ k) (j : Fin k) (u : Fin 2) (hu : u ≠ Fin.ofNat 2 j.val) (i : Nat) :
    (long k).point (u,j) ≠ generated ((0 : Fin 2), half k) (i • ab k, true) := by
  have hz : ((0 : Fin 2), half k) + (0,half k) = 0 :=
    Prod.ext (AddCommMonoid.zero_add _) (half_double k)
  rw [← (long k).point_map hz, Ne, (long k).point_eq_iff, ab_image, diag, Prod.mk.injEq]
  rintro ⟨rfl, rfl⟩
  exact hu (Fin.ext (Nat.mod_mod_of_dvd i h).symm)

end TwoFactors
end Dicyclic.Types

end
