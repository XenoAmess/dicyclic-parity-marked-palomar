module

public import Std

@[expose] public section
section -- Counts
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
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
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
def fiber (f : S → S → Nat) (d : S) := M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0
def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d
def F (t : T) := M.mass (M.rep t)
def properSum (t : T) := M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))
def allPairs (t : T) := (M.shapes.sum fun b => M.n t b * M.index b) ^ 2
def above (d : S) := M.points.sum fun e => if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0
def chainFactor (t : T) := M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b * (if M.order b = 2 * M.order t then M.n b t else 0))
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)
end Model
namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]
def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat := if x + x = 0 then 1 else 0
def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0
def covers (d e : S) : Prop := M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)
instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance
instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance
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
def Quotients.good (u v : S) : Nat := (L.space u).sum fun x => (L.space v).sum fun y => doubleZero (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x - L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
end
section -- Groups
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)
def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)
theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def generated (z : A) (g w : A × Bool) : Prop := ∀ L, Sub z L → L g → L w
def Cyclic (z : A) (H : A × Bool → Prop) : Prop := ∃ g, H = generated z g
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) := by sorry
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
theorem map_zero : p.map 0 = 0 := by sorry
theorem map_neg (a : A) : p.map (-a) = -p.map a := by sorry
def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b
theorem pre_base (hS : Base S) : Base (p.pre S) := by sorry
theorem image_base (hU : Base U) : Base (p.image U) := by sorry
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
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
theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) := by sorry
end Base
def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a := by sorry
theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor := Quotient.lift (s := hU.congruence) hV.coset (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))
theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) : hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r := by sorry
theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) : ∃ q, hU.project hV le q = t := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
theorem extLabel_injective (hS : Base S) (q r : hS.Factor) : p.extLabel hS q = p.extLabel hS r ↔ q = r := by sorry
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by sorry
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
def two (s : Point B) (q : Space s) (a : B) : Prop := squareSpan q (s.property.coset a)
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
def related (s : Point B) (q : Space s) (t : Point B) : Prop := Model.invElt q ∧ t.val = two s q
theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) : ∃ t, ∀ f, related s q f ↔ t = f := by sorry
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) : Model.invElt q ∧ M.covers s t := by sorry
theorem down (s t : Point B) (ht : M.covers s t) : ∃ q, ∀ r, related s r t ↔ q = r := by sorry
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
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
def combined (I O : Family A) : Family A := fun f => I f + O f
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A := fun f => I.sum fun u => f (inner u.val.val)
structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
def span (a t : A) : Prop := ∀ U, Base U → U a → U t
theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by sorry
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] := Sum {_s : Point A // True} (Sigma (Space (B := B)))
abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B
def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q
def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b
end Lattice
end Dicyclic.Inversion
end
section -- Flags
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]
def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x
variable {H K U V T : A → Prop}
noncomputable def liftOf (H : A → Prop) (x : A) : A := if h : dbl H x then Classical.choose h else 0
def common (H K : A → Prop) := meet (dbl H) (dbl K)
def kernelSum (H K : A → Prop) := SumMem (soc H) (soc K)
noncomputable def diff (H K : A → Prop) (x : A) := liftOf H x - liftOf K x
structure LinearOn (S : A → Prop) (f : A → A) : Prop where
  target : ∀ {x}, S x → W (f x)
  plus : ∀ {x y}, S x → S y → f (x+y) = f x + f y
structure ModMap (S T : A → Prop) (p : A → A) : Prop where
  mem : ∀ {x}, S x → W (p x)
  add : ∀ {x y}, S x → S y → T (p x + p y - p (x+y))
def twist (f : A → A) (x : A) := x + f (x+x)
def move (f : A → A) (H : A → Prop) (x : A) := H (twist f x)
variable {f : A → A}
variable (four : ∀ x : A, W (x+x)) (l : LinearOn W f)
include four l in
theorem move_base (h : Base H) : Base (move f H) := by sorry
include four l in
theorem move_dbl (H : A → Prop) : dbl (move f H) = dbl H := by sorry
include l in
theorem move_soc (H : A → Prop) : soc (move f H) = soc H := by sorry
def realization (U V H : A → Prop) := Base H ∧ dbl H = U ∧ soc H = V
abbrev Fiber (U V : A → Prop) := { H // realization U V H }
def shift (four : ∀ x : A, W (x+x)) (l : LinearOn W f) (H : Fiber U V) : Fiber U V := ⟨move f H.val,move_base four l H.property.1, (move_dbl four l _).trans H.property.2.1,(move_soc l _).trans H.property.2.2⟩
variable {U' V' : A → Prop}
def realizes (K : Fiber U' V') (p : A → A) (H : Fiber U V) : Prop := ∀ x, meet U U' x → SumMem V V' (diff H.val K.val x - p x)
noncomputable def frequency (hs : Domain (Fiber U V)) (K : Fiber U' V') (p : A → A) := hs.sum (fun H => if realizes K p H then 1 else 0)
end Dicyclic.Flags
end
section -- GroupTypes
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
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
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
variable {B : Type} [IntModule B] {s t u : Point B}
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
end Dicyclic.Types
end
section -- PSOS
namespace Dicyclic.PSOS
def rows (n d a : Nat) : Prop := a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n
def allRows (n : Nat) (a : Nat → Nat) : Prop := ∀ d, d ∣ n → rows n d (a d)
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r
def passes (order : Nat) (count : Nat → Nat) := ∀ q, 0 < count q → count q ∣ order
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)
variable {n : Nat} {a count : Nat → Nat}
end Dicyclic.PSOS
end
section -- OrderTypes
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def size (D : Domain A) (s : Point A) := sz D s.val
end
end Dicyclic.OrderTypes
end
section -- FlagCount
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def adjoin (S : A → Prop) (z : A) (x : A) := S x ∨ S (x-z)
theorem outside (s : Base S) (hz : ¬ S z) (x : A) (hx : S x) : ¬ S (x-z) := by sorry
def cut (S H : A → Prop) (x : A) := H x ∧ S (x+x)
def lifts (d : Domain A) (U V : A → Prop) := sz (predicates d) (realization U V)
def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k
def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) := Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size
def classAt (d : Domain A) (E : A → Prop) (b c : Nat) (H : A → Prop) := Base H ∧ (∀ x, E x → H x) ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c
def weight (d : Domain A) (E : A → Prop) (b c : Nat) := (predicates d).sum (fun H => if classAt d E b c H then d.card / sz d H else 0)
def favorable (d : Domain A) (T : A → Prop) := d.sum (fun y => sz d (fun x => T ((x-y)+(x-y))))
end
end Dicyclic.Flags
end
section -- LiftRestricted
end
section -- CyclicLimits
end
section -- InternalBounds
namespace Dicyclic.InternalBounds
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags
open scoped Classical
noncomputable section
variable {n m r b c : Nat}
def totalTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => totalTo f n + f (n+1)
def center (n : Nat) := n^2/4
def arc (n i : Nat) := 2^(i*(n-i))
variable {A B : Type} [IntModule A] [IntModule B]
def bump (k n i : Nat) := 2^((i+k)*(n-i))
end
end Dicyclic.InternalBounds
end
section -- Cover
end
section -- Intersection
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S V U T : A → Prop}
def transverse (d : Domain A) (S V T : A → Prop) (r : Nat) (U : A → Prop) := subs d S T r U ∧ meet U V = S
end
end Dicyclic.Flags
end
section -- RelativeFlags
namespace Dicyclic.RelativeFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {D D' E S U U' V : A → Prop}
variable {b b' c m r a a' h j : Nat}
variable (d : Domain A)
theorem sum_size (u : Base U) (v : Base V) : sz d U * sz d V = sz d (meet U V) * sz d (SumMem U V) := by sorry
theorem sum_dim (u : Base U) (v : Base V) (hu : sz d U = 2^b) (hv : sz d V = 2^c) (hj : sz d (meet U V) = 2^j) : sz d (SumMem U V) = 2^(b+c-j) := by sorry
theorem relative_count (e : Base E) (s : Base S) (es : ∀ x, E x → S x) (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r) (mb : m ≤ b) (br : b ≤ r) : sz (predicates d) (subs d E S (2^b)) = gauss (r-m) (b-m) := by sorry
theorem flags_through_iff (u : Base U) (e : Base E) (hu : sz d U = 2^b) : (fun V => subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U) = subs d (SumMem U E) S (2^c) := by sorry
theorem flags_through (e : Base E) (s : Base S) (es : ∀ x, E x → S x) (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r) (ha : sz d D = 2^a) (hu : transverse d D E S (2^b) U) (cr : c ≤ r) : sz (predicates d) (fun V => subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U) = if b+m-a ≤ c then gauss (r-(b+m-a)) (c-(b+m-a)) else 0 := by sorry
theorem conditional_uniform (e : Base E) (s : Base S) (es : ∀ x, E x → S x) (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r) (ha : sz d D = 2^a) (cr : c ≤ r) (b : Nat) (f : (A → Prop) → Nat) : (predicates d).sum (fun V => (predicates d).sum (fun U => if subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U ∧ meet U E=D then f U else 0)) = (predicates d).sum (fun U => if transverse d D E S (2^b) U then f U else 0) * (if b+m-a ≤ c then gauss (r-(b+m-a)) (c-(b+m-a)) else 0) := by sorry
def through (r a b : Nat) := if b=a then 0 else gauss (r-(a+1)) (b-(a+1))
theorem through_count (u : Base D) (s : Base S) (ds : ∀ x, D x → S x) (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r) (ab : a ≤ b) (br : b ≤ r) (x : A) (hx : S x) (hn : ¬ D x) : sz (predicates d) (fun U => subs d D S (2^b) U ∧ U x) = through r a b := by sorry
def incidents (D E U : A → Prop) := sz d (fun x => E x ∧ ¬ D x ∧ U x)
theorem incidences (u : Base D) (s : Base S) (ds : ∀ x, D x → S x) (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r) (ab : a ≤ b) (br : b ≤ r) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x) : (predicates d).sum (fun U => if subs d D S (2^b) U then incidents d D E U else 0) = (sz d E - sz d D) * through r a b := by sorry
theorem total_incidences (u : Base D) (s : Base S) (ds : ∀ x, D x → S x) (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r) (ab : a ≤ b) (br : b ≤ r) : (sz d S - sz d D)*through r a b = sz (predicates d) (subs d D S (2^b)) * (2^b - sz d D) := by sorry
def bad (D E S : A → Prop) (b : Nat) (U : A → Prop) := subs d D S (2^b) U ∧ meet U E ≠ D
theorem bad_le (u : Base D) (s : Base S) (ds : ∀ x, D x → S x) (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r) (ab : a ≤ b) (br : b ≤ r) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x) : sz (predicates d) (bad d D E S b) ≤ (sz d E - sz d D) * through r a b := by sorry
theorem difference_pow (h : a ≤ r) : 2^r-2^a = (2^(r-a)-1)*2^a := by sorry
theorem union_bound (u : Base D) (s : Base S) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x) (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hm : sz d E = 2^m) (hr : sz d S = 2^r) (ab : a ≤ b) (br : b ≤ r) : sz (predicates d) (bad d D E S b) * (2^(r-a)-1) ≤ sz (predicates d) (subs d D S (2^b)) * ((2^m-2^a)*(2^(b-a)-1)) := by sorry
theorem modular (u' : Base U') (du' : ∀ x, D' x → U' x) : meet U' (SumMem U D') = SumMem (meet U' U) D' := by sorry
omit [IntModule A] in
theorem meet_common (du' : ∀ x, D' x → U' x) : meet (meet U' U) D' = meet U D' := by sorry
theorem quotient_identity (u : Base U) (u' : Base U') (v : Base D') (du' : ∀ x, D' x → U' x) : sz d (meet U' U) * sz d D' = sz d (meet U D') * sz d (meet U' (SumMem U D')) := by sorry
theorem quotient_intersection (u : Base U) (u' : Base U') (v : Base D') (du' : ∀ x, D' x → U' x) (hj : sz d (meet U D') = 2^j) (h : Nat) : sz d (meet U' U) = 2^(h+j) ↔ sz d (meet U' (SumMem U D')) = 2^h * sz d D' := by sorry
omit [IntModule A] in
theorem common_dim (hu : meet U E = D) (de : ∀ x, D' x → E x) (hj : sz d (meet D D') = 2^j) : sz d (meet U D') = 2^j := by sorry
theorem quotient_law (s : Base S) (v : Base D') (vs : ∀ x, D' x → S x) (ws : ∀ x, S x → W x) (de : ∀ x, D' x → E x) (hr : sz d S = 2^r) (ha' : sz d D' = 2^a') (hj : sz d (meet D D') = 2^j) (hu : transverse d D E S (2^b) U) (ha'b' : a' ≤ b') (b'r : b' ≤ r) (hb : h ≤ b-j) (hb' : h ≤ b'-a') (hfit : b'-a'-h ≤ r-a'-(b-j)) : sz (predicates d) (fun U' => subs d D' S (2^b') U' ∧ sz d (meet U' U) = 2^(h+j)) = gauss (b-j) h * gauss (r-a'-(b-j)) (b'-a'-h) * 2^((b-j-h)*(b'-a'-h)) := by sorry
theorem ratio_le {i j u v : Nat} (hu : 0 < u) (hv : 0 < v) (h : i*v ≤ j*u) : (i:Rat)/u ≤ (j:Rat)/v := by sorry
theorem ratio_error {i j u v w : Nat} (hu : 0 < u) (hv : 0 < v) (h₁ : i*v ≤ j*u+w*u) (h₂ : j*u ≤ i*v+w*u) : (i:Rat)/u ≤ (j:Rat)/v+(w:Rat)/v ∧ (j:Rat)/v ≤ (i:Rat)/u+(w:Rat)/v := by sorry
def prob {X : Type} (d : Domain X) (s e : X → Prop) := (sz d (fun x => s x ∧ e x) : Rat) / (sz d s : Rat)
theorem conditional_error {X : Type} (o : Domain X) {s t : X → Prop}
    (h : ∀ x, t x → s x) (hp : 0 < sz o t) (e : X → Prop) :
    let w := (sz o (fun x => s x ∧ ¬t x) : Rat) / sz o s
    prob o t e ≤ prob o s e+w ∧ prob o s e ≤ prob o t e+w := by sorry
def cost (m r a b : Nat) := ((2^m*(2^(b-a)-1) : Nat) : Rat) / ((2^(r-a)-1 : Nat) : Rat)
theorem replacement (u : Base D) (s : Base S) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (ar : a < r)
    (hp : 0 < sz (predicates d) (transverse d D E S (2^b))) (f : (A → Prop) → Prop) :
    let o := predicates d
    let exactLaw := prob o (transverse d D E S (2^b)) f
    let relaxed := prob o (subs d D S (2^b)) f
    exactLaw ≤ relaxed + cost m r a b ∧ relaxed ≤ exactLaw + cost m r a b := by sorry
end
end Dicyclic.RelativeFlags
end
section -- FlagMoments
namespace Dicyclic.FlagMoments
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A]
variable {E T S U V U' V' : A → Prop} {n m t a b c h : Nat}
theorem symmetry (kn : t ≤ n) : gauss n (n-t) = gauss n t := by sorry
theorem gauss_impossible (hn : n<t) : gauss n t = 0 := by sorry
theorem choose (d : Domain A) (e : Base E) (s : Base S) (es : ∀ x, E x → S x) (ws : ∀ x, S x → W x) (me : sz d E = 2^m) (ns : sz d S = 2^(m+n)) (a : Nat) : sz (predicates d) (subs d E S (2^(m+a))) = gauss n a := by sorry
def marks (d : Domain A) (E : A → Prop) (r t : Nat) (S : A → Prop) := t ≤ r ∧ subs d E W (2^(r-t)) S
theorem marks_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t : Nat) : sz (predicates d) (marks d E (m+n) t) = gauss n t := by sorry
theorem marks_through (d : Domain A) (u : Base T) (wt : ∀ x, T x → W x) (et : ∀ x, E x → T x) (mt : sz d T = 2^m) (nr : sz d W = 2^(m+n)) (t : Nat) : sz (predicates d) (fun S => marks d E (m+n) t S ∧ ∀ x, T x → S x) = gauss n t := by sorry
def upperTriples (d : Domain A) (E : A → Prop) (m n t a b : Nat) := (predicates d).sum (fun S => if marks d E (m+n) t S then sz (predicates d) (subs d E S (2^(m+a))) * sz (predicates d) (subs d E S (2^(m+b))) else 0)
theorem upper_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) : upperTriples d E m n t a b = gauss n t * (gauss (n-t) a * gauss (n-t) b) := by sorry
theorem upper_mean (d : Domain A) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) : (upperTriples d E m n t a b : Rat) / ((sz (predicates d) (subs d E W (2^(m+a))) : Rat) * (sz (predicates d) (subs d E W (2^(m+b))) : Rat)) = (gauss n t : Rat) * ((gauss (n-t) a : Rat) / gauss n a) * ((gauss (n-t) b : Rat) / gauss n b) := by sorry
theorem extension (d : Domain A) (u : Base T) (uw : ∀ x, T x → W x) {z w : A} (wz : W z) (hz : ¬ T z) (ww : W w) : ∃ f : A → A, LinearOn W f ∧ (∀ x, T x → f x=0) ∧ f z=w := by sorry
def vanishes (S T : A → Prop) (K : Fiber U' V') (H : Fiber U V) := ∀ x, T x → S (diff H.val K.val x)
theorem diff_contains (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x) (K : Fiber U' V') (H : Fiber U V) : (∀ x, soc (SumMem H.val K.val) x → S x) ↔ vanishes S (meet U U') K H := by sorry
theorem vanish_adjoin (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x) (u : Base T) (tj : ∀ x, T x → meet U U' x) {z : A} (zj : meet U U' z) (K : Fiber U' V') (H : Fiber U V) : vanishes S (adjoin T z) K H ↔ vanishes S T K H ∧ S (diff H.val K.val z) := by sorry
theorem translate_vanish (d : Domain A) (four : ∀ x : A, W (x+x)) (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x) (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x) {z w : A} (zj : meet U U' z) (hz : ¬ T z) (ww : W w) (K : Fiber U' V') (hs : Domain (Fiber U V)) : sz hs (fun H => vanishes S T K H ∧ S (diff H.val K.val z-w)) = sz hs (vanishes S (adjoin T z) K) := by sorry
theorem count_step (d : Domain A) (four : ∀ x : A, W (x+x)) (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x) (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x) {z : A} (zj : meet U U' z) (hz : ¬ T z) (K : Fiber U' V') (hs : Domain (Fiber U V)) : sz hs (vanishes S (adjoin T z) K) * sz d W = sz hs (vanishes S T K) * sz d S := by sorry
theorem conditional_count (d : Domain A) (four : ∀ x : A, W (x+x)) (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x) (H₀ : Fiber U V) (K : Fiber U' V') (hs : Domain (Fiber U V)) (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) : sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x) * 2^(t*h) = hs.card := by sorry
theorem pair_lift_count (d : Domain A) (four : ∀ x : A, W (x+x)) (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x) (H₀ : Fiber U V) (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V')) (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) : ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) * 2^(t*h) = ks.card * hs.card := by sorry
theorem conditional_probability (d : Domain A) (four : ∀ x : A, W (x+x)) (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x) (H₀ : Fiber U V) (K₀ : Fiber U' V') (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V')) (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) : (ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) : Rat) / ((ks.card * hs.card : Nat) : Rat) = 1 / ((2^(t*h) : Nat) : Rat) := by sorry
end
end Dicyclic.FlagMoments
end
section -- Bounds
namespace Dicyclic.Bounds
def tri (n : Nat) := n*(n+1)/2
end Dicyclic.Bounds
end
section -- MixedBase
end
section -- MixedScale
end
section -- Tails
namespace Dicyclic.Tails
set_option maxHeartbeats 600000
def q (n : Nat) : Rat := (1/2 : Rat)^n
theorem q_pos (n : Nat) : 0 < q n := by sorry
def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))
theorem P_pos (a : Nat) : 0 < P a := by sorry
def recip (a : Nat) := (P a)⁻¹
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
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c
def factor (k r c : Nat) := q k + (1 - q k) * probability r c
def eps := q 50
def slack := 1 - q 20
variable {α : Type}
abbrev Kernel := Int → Int → Int → Int → Nat → Rat
def box (n : Nat) (f : Kernel) := sum (signed n) fun i => sum (signed n) fun j => sum (signed n) fun u => sum (signed n) fun v => sum (unsigned n) fun b => f i j u v b
def major (a c : Int) : Kernel := fun i j u v b => 256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))
def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))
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
def F (i j u v : Int) (b : Nat) := factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)
def bare (i j u v : Int) (b : Nat) := gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v * (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))
def mass (i j u v : Int) (b : Nat) := if p.ok i j ∧ p.ok u v then p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v)) else 0
def kernel (top : Bool) : Kernel := fun i j u v b => if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b
def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)
end Params
namespace Params
variable (p : Params)
def meanCut (x : Rat) : Prop := ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧ x * b < p.partialSum true n
def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L
end Params
def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps
structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a
def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩
def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)
end Dicyclic.Tails
end
section -- Variation
namespace Dicyclic.Variation
set_option maxHeartbeats 600000
open Dicyclic.Tails
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e
def ratio (i j : Nat) := P i * recip j
def D (i j u v : Int) (t : Nat) := 2 + 2*i.natAbs + 2*j.natAbs + 2*u.natAbs + 2*v.natAbs + t
def z (n d : Nat) := q (n/2) / q d
def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := 0 ≤ B p n i ∧ 0 ≤ B p n u ∧ (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧ C p n j ≤ r p n ∧ C p n v ≤ r p n
instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance
def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) := (C p n j - m p - p.h j v t).toNat
def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := ratio n (B p n i).toNat * (ratio n (B p n u).toNat * (ratio (C p n j).toNat (residual p n j v t) * ratio (C p n v).toNat (residual p n v j t)))
theorem outside {p : Params} {n : Nat} {i j u v : Int} {t : Nat} (h : ¬valid p n i j u v t) : 1 ≤ z n (D i j u v t) := by sorry
def G (i : Int) := q i.natAbs
def geometric : Kernel := fun i j u v t => G i * (G j * (G u * (G v * q t)))
def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t => if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0
def Test (g : Kernel) := ∀ i j u v t, 0 ≤ g i j u v t ∧ g i j u v t ≤ 1
def Coupled (p : Params) (n : Nat) (g f : Kernel) : Prop := ∀ i j u v t, valid p n i j u v t → p.ok i j → p.ok u v → Close (g i j u v t) (f i j u v t) (q (B p n i).toNat + q (B p n u).toNat)
def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t
def pointBound (n : Nat) := 134217728 * 342 * q (n/2)
def summed (n : Nat) := pointBound n * 162
def one : Kernel := fun _ _ _ _ _ => 1
def mask (R : Nat) (f : Kernel) : Kernel := fun i j u v t => if i.natAbs ≤ R then if j.natAbs ≤ R then if u.natAbs ≤ R then if v.natAbs ≤ R then if t ≤ R then f i j u v t else 0 else 0 else 0 else 0 else 0
def finiteMean (p : Params) (n : Nat) (g : Kernel) := box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)
def limitCut (p : Params) (f : Kernel) (y : Rat) := ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧ y*b < box L (weightTest p.mass f)
def Within (cut : Rat → Prop) (x e : Rat) := (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)
def flagFactor (n b c a : Nat) := P n * P c * recip a * recip (n-a) * recip b
def interFactor (n a a' h : Nat) := P a * P (n-a) * P a' * P (n-a') * recip (a-h) * recip (a'-h) * recip n
def a (p : Params) (n : Nat) (j : Int) := (C p n j - m p).toNat
def piTerm (d t : Nat) := q (t*(t+d)) * (recip t * recip (t+d))
def piSum (d L : Nat) := sum (unsigned L) (piTerm d)
end Dicyclic.Variation
end
section -- Newton
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]
def g : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => (2:R)^(t+1) * g n (t+1) + g n t
def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)
def eval (z : R) (n : Nat) : Nat → R
  | 0 => 0
  | t+1 => eval z n t + g n t * factor z t
end Dicyclic.Newton
end
section -- MomentLaw
namespace Dicyclic.MomentLaw
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Newton
def prev (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => f k
def point (n k : Nat) : Rat := if n = k then 1 else 0
def basis : Nat → Nat → Rat
  | 0 => point 0
  | t+1 => fun k => prev (basis t) k - 2^t * basis t k
def poly (n : Nat) : Nat → Nat → Rat
  | 0 => fun _ => 0
  | t+1 => fun k => poly n t k + g n t * basis t k
def majorant (t : Nat) : Rat := (2:Rat)^(Bounds.tri t)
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
end Law
def Together (f h : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Close (f n) (h n) ε
def Matched (μ ν : Nat → Law) := ∀ t, Together (fun n => (μ n).M t) (fun n => (ν n).M t)
def Growth (μ : Nat → Law) := ∃ (K : Rat) (D : Nat), 0 < K ∧ ∀ n t, (μ n).M t * (2:Rat)^(3*t*t/4) ≤ K * (2:Rat)^(D*(t+1))
def Small (μ : Nat → Law) := ∀ ε : Rat, 0 < ε → ∃ T : Nat, ∀ t, T ≤ t → ∀ n, (μ n).M t * majorant t ≤ ε
def cut (v : Nat → Rat) (x : Rat) := ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → x+ε < v n
def Regular (f : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (f i) (f j) ε
end Dicyclic.MomentLaw
end
section -- MomentTail
namespace Dicyclic.MomentTail
set_option maxHeartbeats 600000
open Dicyclic.InternalBounds Dicyclic.Flags
def cellT (n m t a b : Nat) := if a ≤ n-t ∧ b ≤ m+a then gauss (n-t) a * gauss (m+a) b * 2^(b*(n-a)+(n+m-b)+(n-a)) else 0
def count (n m t : Nat) := if t ≤ n then totalTo (fun a => totalTo (cellT n m t a) (n+m)) n else 0
def marked (n m t : Nat) := if t ≤ n then gauss n t * count n m t * count n m t else 0
def weightPow (n m t a b : Nat) := a*(n-t-a) + b*(m+a-b) + (b*(n-a)+(n+m-b)+(n-a))
theorem cell_bound {n m t a b : Nat} (ha : a ≤ n-t) (hb : b ≤ m+a) : 2^weightPow n m t a b ≤ cellT n m t a b ∧ cellT n m t a b ≤ 16*2^weightPow n m t a b := by sorry
theorem exact_weight {n m t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ m+a) : weightPow n m t a b + a*t = (a+1)*(n-a) + (b+1)*(n+m-b) := by sorry
theorem split_tilt {n m t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ m+a) : weightPow n m t a b ≤ (t+(t/2)*m) + (a+1)*(n-(t-t/2)-a) + (b+1)*(n+m-t/2-b) := by sorry
theorem dominated (n m t a b : Nat) (ht : t ≤ n) : cellT n m t a b ≤ 16 * 2^(t+t/2*m) * bump 1 (n-(t-t/2)) a * bump 1 (n+m-t/2) b := by sorry
theorem trim {r n : Nat} {f : Nat → Nat} (h : r ≤ n) (hf : ∀ i, r < i → f i = 0) : totalTo f n = totalTo f r := by sorry
theorem trimmed (n m t : Nat) (ht : t ≤ n) : count n m t = totalTo (fun a => totalTo (cellT n m t a) (n+m-t/2)) (n-(t-t/2)) := by sorry
def tilt (n m t : Nat) := t+t/2*m + center (n-(t-t/2)+1) + center (n+m-t/2+1)
theorem count_bound (n m t : Nat) (ht : t ≤ n) : count n m t ≤ 256*2^tilt n m t := by sorry
def basePow (n m : Nat) := center (n+1)+center (n+m+1)
theorem count_lower (n m : Nat) : 2^basePow n m ≤ count n m 0 := by sorry
theorem shift (n a : Nat) (h : a ≤ n) : 4*center (n-a+1)+2*a*(n+1) ≤ 4*center (n+1)+a*a+3 := by sorry
theorem half_square (t : Nat) : 2*((t-t/2)*(t-t/2)) + 2*(t/2*(t/2)) ≤ t*t+1 := by sorry
theorem exponent (n m t : Nat) (ht : t ≤ n) : t*(n-t)+2*tilt n m t + 3*t*t/4 ≤ 2*basePow n m + (m+4)*(t+1) := by sorry
theorem marked_bound (n m t : Nat) : marked n m t * 2^(3*t*t/4) ≤ 262144 * 2^((m+4)*(t+1)) * (count n m 0 * count n m 0) := by sorry
def denom (n m : Nat) : Rat := ((count n m 0 * count n m 0 : Nat) : Rat)
def envelope (n m t : Nat) : Rat := (marked n m t : Rat) / denom n m
theorem denom_pos (n m : Nat) : 0 < denom n m := by sorry
theorem envelope_zero (n m : Nat) : envelope n m 0 = 1 := by sorry
theorem envelope_bound (n m t : Nat) : envelope n m t * 2^(3*t*t/4) ≤ 262144 * 2^((m+4)*(t+1)) := by sorry
def Counted (μ : MomentLaw.Law) (n m : Nat) := ∀ t, μ.M t * denom n m ≤ (marked n m t : Rat)
theorem upper {μ : MomentLaw.Law} {n m : Nat} (h : Counted μ n m) (t : Nat) : μ.M t ≤ envelope n m t := by sorry
theorem growth {μ : Nat → MomentLaw.Law} {N : Nat → Nat} {m : Nat} (h : ∀ i, Counted (μ i) (N i) m) : MomentLaw.Growth μ := by sorry
theorem tail {μ : Nat → MomentLaw.Law} {N : Nat → Nat} {m : Nat} (h : ∀ i, Counted (μ i) (N i) m) : MomentLaw.Small μ := by sorry
open MomentLaw
theorem determinacy {μ ν : Nat → Law} {N N' : Nat → Nat} {m : Nat} (ha : ∀ i, Counted (μ i) (N i) m) (hb : ∀ i, Counted (ν i) (N' i) m) (ma : ∀ t, Regular (fun n => (μ n).M t)) (mb : ∀ t, Regular (fun n => (ν n).M t)) (equal : ∀ t, cut (fun n => (μ n).M t) = cut (fun n => (ν n).M t)) : ∀ k, Regular (fun n => (μ n).prob k) ∧ Regular (fun n => (ν n).prob k) ∧ cut (fun n => (μ n).prob k) = cut (fun n => (ν n).prob k) := by sorry
end Dicyclic.MomentTail
end
