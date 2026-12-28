import ProximityPrize.SubmissionLower.Slateord7_10



import ProximityPrize.SubmissionLower.Reduction7101



import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import CompPoly.ToMathlib.Polynomial.BivariateDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import ArkLib.Data.Polynomial.ResultantDegree









import ProximityPrize.SubmissionLower.Slateord9_24
import Mathlib.Algebra.Polynomial.Taylor
set_option Elab.async false




set_option linter.all false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Fibre
open Finset Polynomial Contact
open scoped Classical
abbrev B (k : Type) [Field k] := Polynomial (Polynomial k)
variable {k : Type} [Field k]
def Cap (d L : ℕ) (F : B k) : Prop :=
  ∀ j : ℕ, F.coeff j ≠ 0 → (F.coeff j).natDegree + d*j ≤ L
def shift (β : k) (F : B k) : B k :=
  Polynomial.taylor (Polynomial.C β) F
def Touch (α β : k) (a z : ℕ) (F : B k) : Prop :=
  ∀ j : ℕ, localX α ^ (if z < j then a+1-j else a-j) ∣ (shift β F).coeff j
end Aster71.Fibre
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

namespace Aster71.Fibre.Ledger

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure Pairs where
  ab : ℕ
  ac : ℕ
  ad : ℕ
  bc : ℕ
  bd : ℕ
  cd : ℕ

def dot (x y : V) : ℕ :=
  x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d

def V.map (x : V) (f : ℕ → ℕ) : V := ⟨f x.a, f x.b, f x.c, f x.d⟩

def V.Below (x y : V) : Prop := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d

def pairCost (w : Pairs) (r : V) : ℕ :=
  w.ab * (r.a*r.b) + w.ac * (r.a*r.c) + w.ad * (r.a*r.d) +
  w.bc * (r.b*r.c) + w.bd * (r.b*r.d) + w.cd * (r.c*r.d)

def polarTerm (r z : V) : V :=
  ⟨r.a*r.a-z.a, r.b*r.b-z.b, r.c*r.c-z.c, r.d*r.d-z.d⟩

def valid (m r z : ℕ) : Prop := z ≤ r ∧ r ≤ m ∧ (r = m → z = m)

def fits (m r z : V) : Prop :=
  valid m.a r.a z.a ∧ valid m.b r.b z.b ∧ valid m.c r.c z.c ∧ valid m.d r.d z.d

abbrev Entry := ℕ × ℕ

def slots (m : ℕ) : List Entry :=
  ((List.range m).flatMap fun r => (List.range (r+1)).map fun z => (r,z)) ++ [(m,m)]

theorem in_slots {m r z : ℕ} (h : valid m r z) : (r,z) ∈ slots m := by
  rcases h with ⟨h1,h2,h3⟩
  rcases h2.eq_or_lt with e|l
  · simp [slots,e,h3 e]
  · apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr l,
      List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩⟩

def pack (a b c d : Entry) : V × V :=
  (⟨a.1,b.1,c.1,d.1⟩,⟨a.2,b.2,c.2,d.2⟩)

def rows (m : V) : List (V × V) :=
  (slots m.a).flatMap fun a => (slots m.b).flatMap fun b =>
    (slots m.c).flatMap fun c => (slots m.d).map fun d => pack a b c d

theorem in_rows {m r z : V} (h : fits m r z) : (r,z) ∈ rows m :=
  List.mem_flatMap.mpr ⟨_,in_slots h.1, List.mem_flatMap.mpr ⟨_,in_slots h.2.1,
  List.mem_flatMap.mpr ⟨_,in_slots h.2.2.1,List.mem_map.mpr ⟨_,in_slots h.2.2.2,rfl⟩⟩⟩⟩

def choices (lo rest : ℕ) : List Entry :=
  (0,0) :: (List.range' lo (rest+1-lo)).flatMap fun i =>
    (List.range' 1 (rest / i)).map fun j => (i,j)

def more (rest : ℕ) (p : Entry) : ℕ :=
  if p.1 = 0 then 0 else rest-p.1*p.2

def shapes (D : ℕ) : List (V × V) :=
  (choices 1 D).flatMap fun a =>
    (choices (a.1+1) (more D a)).flatMap fun b =>
      (choices (b.1+1) (more (more D a) b)).flatMap fun c =>
        (choices (c.1+1) (more (more (more D a) b) c)).map fun d => pack a b c d

theorem in_choices {lo rest i j : ℕ} (hp : 0 < lo)
    (h : (i=0 ∧ j=0) ∨ (lo ≤ i ∧ 0 < j)) (hd : i*j ≤ rest) :
    (i,j) ∈ choices lo rest := by
  rcases h with ⟨rfl,rfl⟩|⟨h1,h2⟩
  · simp [choices]
  have h3 := Nat.mul_le_mul_left i h2
  have h4 := (Nat.le_div_iff_mul_le (by omega : 0 < i)).2 (by rw [Nat.mul_comm]; exact hd : j*i ≤ rest)
  have ha : i ∈ List.range' lo (rest+1-lo) := by simp only [List.mem_range']; exact ⟨i-lo,by omega,by omega⟩
  have hb : j ∈ List.range' 1 (rest/i) := by simp only [List.mem_range']; exact ⟨j-1,by omega,by omega⟩
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨i,ha,
    List.mem_map.mpr ⟨j,hb,rfl⟩⟩

structure Dual where
  x : ℕ
  y : ℕ
  off : ℕ
  on : ℕ
  hit : V
  disc : V
  mix : Pairs

structure Rate where
  q : ℕ
  u : ℕ
  r : ℕ
  v : ℕ

def Rate.nine (t : Rate) (h : ℕ) := t.q+t.u*h
def Rate.ten (t : Rate) (h : ℕ) := t.r+t.v*h

def gap (s cap r z : ℕ) : ℕ := s + (if cap < z then 1 else 0) - r

def localPay (a b p q : ℕ) (e : V) (w : Dual) (r z : V) : ℕ :=
  w.x * gap a p (dot e r) (dot e z) + w.y * gap b q (dot e r) (dot e z) +
  dot w.disc (polarTerm r z) + pairCost w.mix r

def eligible (a b p q : ℕ) (e : V) (w : Dual) (t : V × V) : Bool :=
  let k := localPay a b p q e w t.1 t.2
  decide (w.off ≤ k) && decide (w.on ≤ k + dot w.hit t.1)

def expenses (m : V) (w : Dual) : V :=
  ⟨w.hit.a + w.disc.a * (2*m.a-1) + w.mix.ab*m.b + w.mix.ac*m.c + w.mix.ad*m.d,
   w.hit.b + w.disc.b * (2*m.b-1) + w.mix.ab*m.a + w.mix.bc*m.c + w.mix.bd*m.d,
   w.hit.c + w.disc.c * (2*m.c-1) + w.mix.ac*m.a + w.mix.bc*m.b + w.mix.cd*m.d,
   w.hit.d + w.disc.d * (2*m.d-1) + w.mix.ad*m.a + w.mix.bd*m.b + w.mix.cd*m.c⟩

def fixed (m : V) (w : Dual) : ℕ :=
  dot w.hit m + dot w.disc (polarTerm m m) + pairCost w.mix m

def fitsCost (e m : V) (w : Dual) : Bool :=
  let z := expenses m w
  let k := w.x + w.y
  decide (0 < k) && decide (z.a ≤ k * e.a) && decide (z.b ≤ k * e.b) &&
    decide (z.c ≤ k * e.c) && decide (z.d ≤ k * e.d)

def meets (e m : V) (w : Dual) (t : Rate) (h : ℕ) : Prop :=
  w.x * t.nine h + w.y * t.ten h + fixed m w * (131071+h) ≤
  83800*w.off + 178344*w.on + (w.x+w.y) * ((2+dot e m)*(131071+h))

instance (e m : V) (w : Dual) (t : Rate) (h : ℕ) : Decidable (meets e m w t h) := by
  unfold meets
  infer_instance

def admitDual (a b p q : ℕ) (ts : List Rate) (e m : V) (w : Dual) : Bool :=
  fitsCost e m w && (ts.all fun t => decide (meets e m w t 0) && decide (meets e m w t 1007)) &&
    (rows m).all (eligible a b p q e w)

def checkList (a b p q : ℕ) (ts : List Rate) : List (V × V) → List Dual → Bool
  | [],_ => true
  | _::_,[] => false
  | (e,m)::s,w::ws => admitDual a b p q ts e m w && checkList a b p q ts s ws

theorem getDual {a b p q : ℕ} {ts : List Rate} {s : List (V × V)} {ws : List Dual}
    {e m : V} (h : checkList a b p q ts s ws = true) (hm : (e,m) ∈ s) :
    ∃ w, admitDual a b p q ts e m w = true := by
  induction s generalizing ws with
  | nil => simp at hm
  | cons a s ih =>
    rcases a with ⟨e',m'⟩
    cases ws with
    | nil => simp [checkList] at h
    | cons w ws =>
      rw [checkList,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with he|he
      · cases he
        exact ⟨w,h.1⟩
      · exact ih h.2 he

theorem interpolate {e m : V} {w : Dual} {t : Rate} {h : ℕ} (hh : h ≤ 1007)
    (h0 : meets e m w t 0) (h1 : meets e m w t 1007) : meets e m w t h := by
  unfold meets Rate.nine Rate.ten at *
  have ha := Nat.mul_le_mul_left (1007-h) h0
  have hb := Nat.mul_le_mul_left h h1
  zify [hh] at ha hb ⊢
  linarith only [ha,hb]


def irregular (x : V × V) : Bool :=
  decide (x.1.a = 1) && decide (x.1.b = 3) && decide (x.1.c = 0) &&
  decide (x.1.d = 0) && decide (x.2.a = 7) && decide (x.2.b = 1)

def regularShapes : List (V × V) := (shapes 10).filter fun x => !irregular x

end Aster71.Fibre.Ledger
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

def Single (d m c : ℕ) (t r z : ι → ℕ) : Prop :=
  (∀ i, valid m (r i) (z i)) ∧
  (∑ i, t i * r i) ≤ m*d+c ∧
  (∑ i, (r i*r i-z i)) ≤ (m*m-m)*d+(2*m-1)*c

def Mixed (d m n c b : ℕ) (r u : ι → ℕ) : Prop :=
  (∑ i, r i * u i) ≤ (m*n)*d + n*c + m*b

structure Totals (d : ℕ) (t : ι → ℕ) (m c : V) (r z : ι → V) : Prop where
  bits : ∀ i, t i = 0 ∨ t i = 1
  on : ∑ i, t i = 178344
  off : ∑ i, (1-t i) = 83800
  sa : Single d m.a c.a t (fun i => (r i).a) (fun i => (z i).a)
  sb : Single d m.b c.b t (fun i => (r i).b) (fun i => (z i).b)
  sc : Single d m.c c.c t (fun i => (r i).c) (fun i => (z i).c)
  sd : Single d m.d c.d t (fun i => (r i).d) (fun i => (z i).d)
  ab : Mixed d m.a m.b c.a c.b (fun i => (r i).a) (fun i => (r i).b)
  ac : Mixed d m.a m.c c.a c.c (fun i => (r i).a) (fun i => (r i).c)
  ad : Mixed d m.a m.d c.a c.d (fun i => (r i).a) (fun i => (r i).d)
  bc : Mixed d m.b m.c c.b c.c (fun i => (r i).b) (fun i => (r i).c)
  bd : Mixed d m.b m.d c.b c.d (fun i => (r i).b) (fun i => (r i).d)
  cd : Mixed d m.c m.d c.c c.d (fun i => (r i).c) (fun i => (r i).d)

def Charge (s p : ℕ) (e : V) (r z : ι → V) : ℕ :=
  ∑ i, gap s p (dot e (r i)) (dot e (z i))

def Credit (d s p : ℕ) (e m c : V) (r z : ι → V) (Q : ℕ) : Prop :=
  (2+dot e m)*d + dot e c + Charge s p e r z ≤ Q

variable {a b p q d h A B : ℕ} {ts : List Rate} {e m c : V} {w : Dual}
    {t : ι → ℕ} {r z : ι → V}

theorem Totals.sumPay (ht : Totals d t m c r z) (hw : (rows m).all (eligible a b p q e w) = true) :
    83800*w.off + 178344*w.on ≤
    w.x * Charge a p e r z + w.y * Charge b q e r z + fixed m w * d + dot (expenses m w) c := by
  have term (i : ι) :
      (1-t i)*w.off + t i*w.on ≤
      localPay a b p q e w (r i) (z i) + dot w.hit ((r i).map (t i * ·)) := by
    have hv : fits m (r i) (z i) := ⟨ht.sa.1 i,ht.sb.1 i,ht.sc.1 i,ht.sd.1 i⟩
    have hl := List.all_eq_true.mp hw _ (in_rows hv)
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at hl
    rcases ht.bits i with hh|hh
    · simpa [hh,V.map,dot] using hl.1
    · simpa [hh,V.map,dot] using hl.2
  have net := sum_le_sum (s := univ) (fun i _ => term i)
  simp only [sum_add_distrib,← sum_mul,ht.on,ht.off] at net
  apply net.trans
  simp only [localPay, dot, polarTerm, pairCost, V.map, sum_add_distrib, ← mul_sum, Charge]
  have cert := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (le_refl (w.x * Charge a p e r z + w.y * Charge b q e r z))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.disc.a ht.sa.2.2) (Nat.mul_le_mul_left w.disc.b ht.sb.2.2)) (Nat.mul_le_mul_left w.disc.c ht.sc.2.2)) (Nat.mul_le_mul_left w.disc.d ht.sd.2.2)))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.mix.ab ht.ab) (Nat.mul_le_mul_left w.mix.ac ht.ac)) (Nat.mul_le_mul_left w.mix.ad ht.ad)) (Nat.mul_le_mul_left w.mix.bc ht.bc)) (Nat.mul_le_mul_left w.mix.bd ht.bd)) (Nat.mul_le_mul_left w.mix.cd ht.cd)))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.hit.a ht.sa.2.1) (Nat.mul_le_mul_left w.hit.b ht.sb.2.1)) (Nat.mul_le_mul_left w.hit.c ht.sc.2.1)) (Nat.mul_le_mul_left w.hit.d ht.sd.2.1))
  refine le_trans cert ?_
  unfold fixed expenses pairCost polarTerm dot
  ring_nf
  exact le_rfl

theorem enough (hw : fitsCost e m w = true) :
    0 < w.x+w.y ∧ dot (expenses m w) c ≤ (w.x+w.y)*dot e c := by
  simp only [fitsCost,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨h,h1⟩,h2⟩,h3⟩,h4⟩ := hw
  refine ⟨h,?_⟩
  unfold dot
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,
    ← Nat.mul_assoc]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right c.a h1) (Nat.mul_le_mul_right c.b h2)) (Nat.mul_le_mul_right c.c h3)) (Nat.mul_le_mul_right c.d h4))

theorem Totals.settle (ht : Totals (131071+h) t m c r z) (hh : h ≤ 1007)
    (hA : Credit (131071+h) a p e m c r z A) (hB : Credit (131071+h) b q e m c r z B)
    (hw : admitDual a b p q ts e m w = true) {s : Rate} (hs : s ∈ ts) :
    w.x*s.nine h + w.y*s.ten h ≤ w.x*A + w.y*B := by
  simp only [admitDual,Bool.and_eq_true] at hw
  have hc := List.all_eq_true.mp hw.1.2 s hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have h0 := interpolate hh hc.1 hc.2
  unfold meets at h0
  have h1 := ht.sumPay hw.2
  have h2 := (enough (c := c) hw.1.1).2
  unfold Credit at hA hB
  have h3 := Nat.mul_le_mul_left w.x hA
  have h4 := Nat.mul_le_mul_left w.y hB
  linarith only [h0,h1,h2,h3,h4]

theorem Totals.claim (ht : Totals (131071+h) t m c r z) (hh : h ≤ 1007)
    (hA : Credit (131071+h) a p e m c r z A) (hB : Credit (131071+h) b q e m c r z B)
    {catalog : List (V × V)} {ws : List Dual} (hw : checkList a b p q ts catalog ws = true)
    (hm : (e,m) ∈ catalog) {s : Rate} (hs : s ∈ ts) :
    s.nine h ≤ A ∨ s.ten h ≤ B := by
  obtain ⟨w,hw⟩ := getDual hw hm
  have h1 := ht.settle hh hA hB hw hs
  simp only [admitDual,Bool.and_eq_true] at hw
  have h2 := (enough (c := c) hw.1.1).1
  by_contra! hn
  have h3 := Nat.mul_le_mul_left w.x hn.1
  have h4 := Nat.mul_le_mul_left w.y hn.2
  simp only [Nat.mul_succ] at h3 h4
  omega

end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]


variable {m : ℕ → ℕ} {s : Finset ℕ} {lo n : ℕ}

structure Rest (m : ℕ → ℕ) (lo n : ℕ) (s : Finset ℕ) : Prop where
  pos : 0 < lo
  term : ∀ i ∈ s, lo ≤ i ∧ 0 < m i
  bound : ∑ i ∈ s, i*m i ≤ n

theorem Rest.peel (h : Rest m lo n s) (h0 : m 0 = 0) :
    ∃ i u, (i,m i) ∈ choices lo n ∧ (i = 0 ∨ i ∈ s) ∧ (i = 0 → u = ∅) ∧ u ⊆ s ∧
      Rest m (i+1) (more n (i,m i)) u ∧
      ∀ f : ℕ → ℕ, ∑ j ∈ s, j*f j = i*f i + ∑ j ∈ u, j*f j := by
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    have hi := s.min'_mem hs
    have hip := h.term i hi
    have hi0 : i ≠ 0 := ne_of_gt (h.pos.trans_le hip.1)
    have hsum (f : ℕ → ℕ) : ∑ j ∈ s, j*f j = i*f i + ∑ j ∈ s.erase i, j*f j :=
      (add_sum_erase s (fun j => j*f j) hi).symm
    have h1 := h.bound
    rw [hsum] at h1
    refine ⟨i,s.erase i,in_choices h.pos (.inr hip) (by omega),.inr hi,
      fun he => (hi0 he).elim,erase_subset i s,⟨Nat.succ_pos _,?_,?_⟩,hsum⟩
    · intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact ⟨Nat.lt_of_le_of_ne (s.min'_le j hj) (Ne.symm hne),(h.term j hj).2⟩
    · simp only [more,if_neg hi0]
      omega
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨0,∅,by simp [h0,choices],.inl rfl,fun _ => rfl,Subset.rfl,
      ⟨by omega,by simp,by simp⟩,by simp⟩

def At (s : Finset ℕ) (i : ℕ) : Prop := i = 0 ∨ i ∈ s
def Apart (i j : ℕ) : Prop := j = 0 ∨ i < j

structure Packed (m : ℕ → ℕ) (n : ℕ) (s : Finset ℕ) (e : V) : Prop where
  key : (e,e.map m) ∈ shapes n
  sums : ∀ f : ℕ → ℕ, ∑ j ∈ s, j*f j = dot e (e.map f)
  atA : At s e.a
  atB : At s e.b
  atC : At s e.c
  atD : At s e.d
  ab : Apart e.a e.b
  ac : Apart e.a e.c
  ad : Apart e.a e.d
  bc : Apart e.b e.c
  bd : Apart e.b e.d
  cd : Apart e.c e.d

private theorem prod_ge {i : ℕ} {s : Finset ℕ} (hs : Rest m lo n s)
    (hi : i = 0 ∨ i ∈ s) : i ≤ i*m i := by
  rcases hi with rfl|hi
  · simp
  · simpa using Nat.mul_le_mul_left i (hs.term _ hi).2

theorem pack_exists (hn : n ≤ 12) (h : Rest m 1 n s) (h0 : m 0 = 0) :
    ∃ e, Packed m n s e := by
  obtain ⟨a,sa,ka,ha,za,ua,ra,ea⟩ := h.peel h0
  obtain ⟨b,sb,kb,hb,zb,ub,rb,eb⟩ := ra.peel h0
  obtain ⟨c,sc,kc,hc,zc,uc,rc,ec⟩ := rb.peel h0
  obtain ⟨d,sd,kd,hd,zd,ud,rd,ed⟩ := rc.peel h0
  have he : sd = ∅ := by
    by_contra hne
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hne
    have hd1 := hd.resolve_left (fun x => hne (zd x))
    have hc1 := hc.resolve_left (fun x => notMem_empty d (zc x ▸ hd1))
    have hb1 := hb.resolve_left (fun x => notMem_empty c (zb x ▸ hc1))
    have ha1 := ha.resolve_left (fun x => notMem_empty b (za x ▸ hb1))
    have bound := h.bound
    rw [ea,eb,ec,ed] at bound
    have low := single_le_sum (f := fun i => i*m i) (fun i _ => Nat.zero_le _) hj
    have i1 := (h.term _ ha1).1
    have i2 := (ra.term _ hb1).1
    have i3 := (rb.term _ hc1).1
    have i4 := (rc.term _ hd1).1
    have i5 := (rd.term _ hj).1
    have v1 := prod_ge h ha
    have v2 := prod_ge ra hb
    have v3 := prod_ge rb hc
    have v4 := prod_ge rc hd
    have v5 := prod_ge rd (.inr hj)
    omega
  refine ⟨⟨a,b,c,d⟩,?_,?_,ha,hb.imp_right (fun x => ua x),hc.imp_right (fun x => ua (ub x)),
    hd.imp_right (fun x => ua (ub (uc x))),?_,?_,?_,?_,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨_,ka,List.mem_flatMap.mpr ⟨_,kb,
      List.mem_flatMap.mpr ⟨_,kc,List.mem_map.mpr ⟨_,kd,rfl⟩⟩⟩⟩
  · intro f
    rw [ea,eb,ec,ed,he,sum_empty]
    simp only [dot,V.map,add_zero,add_assoc]
  · exact hb.imp_right fun hi => (ra.term _ hi).1
  · exact hc.imp_right fun hi => (ra.term _ (ub hi)).1
  · exact hd.imp_right fun hi => (ra.term _ (ub (uc hi))).1
  · exact hc.imp_right fun hi => (rb.term _ hi).1
  · exact hd.imp_right fun hi => (rb.term _ (uc hi)).1
  · exact hd.imp_right fun hi => (rc.term _ hi).1

variable {d : ℕ} {e : V} {c : ℕ → ℕ} {t : ι → ℕ} {r z : ι → ℕ → ℕ}

theorem Packed.totals (he : Packed m n s e)
    (hb : ∀ i, t i = 0 ∨ t i = 1) (hon : ∑ i, t i = 178344) (hoff : ∑ i, (1-t i) = 83800)
    (h0 : m 0=0) (hr : ∀ i, r i 0=0) (hz : ∀ i, z i 0=0)
    (hs : ∀ j ∈ s, Single d (m j) (c j) t (fun i => r i j) (fun i => z i j))
    (hp : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Mixed d (m j) (m k) (c j) (c k) (fun i => r i j) (fun i => r i k)) :
    Totals d t (e.map m) (e.map c) (fun i => e.map (r i)) (fun i => e.map (z i)) := by
  have one (j : ℕ) (hj : At s j) :
      Single d (m j) (c j) t (fun i => r i j) (fun i => z i j) := by
    rcases hj with rfl|hj
    · simp [Single,hr,hz,h0,valid]
    · exact hs j hj
  have two (j k : ℕ) (hj : At s j) (hk : At s k) (hp' : Apart j k) :
      Mixed d (m j) (m k) (c j) (c k) (fun i => r i j) (fun i => r i k) := by
    rcases hj with rfl|hj
    · simp [Mixed,hr]
    rcases hk with rfl|hk
    · simp [Mixed,hr]
    rcases hp' with rfl|hl
    · simp [Mixed,hr]
    exact hp _ hj _ hk hl.ne
  exact ⟨hb,hon,hoff,one _ he.atA,one _ he.atB,one _ he.atC,one _ he.atD,
    two _ _ he.atA he.atB he.ab,two _ _ he.atA he.atC he.ac,two _ _ he.atA he.atD he.ad,
    two _ _ he.atB he.atC he.bc,two _ _ he.atB he.atD he.bd,two _ _ he.atC he.atD he.cd⟩

end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre

open Finset Polynomial
open scoped Classical

variable {k : Type} [Field k] {α β : k} {F G : B k}

/-- Send the physical variable to the degree variable, and the jet variable to its product
with a new coefficient variable. -/
private def diagonal : B k →+* B k :=
  eval₂RingHom (mapRingHom (C : k →+* Polynomial k)) (Polynomial.C (R := Polynomial k) (Polynomial.X (R := k)) * Polynomial.X (R := Polynomial k))

private theorem diagonal_coeff (F : B k) (n j : ℕ) :
    ((diagonal F).coeff n).coeff j =
      if j ≤ n then (F.coeff j).coeff (n - j) else 0 := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, coeff_add, hP, hQ]
    split <;> simp
  | monomial m a =>
    change ((eval₂ (mapRingHom (C : k →+* Polynomial k)) (Polynomial.C (R := Polynomial k) (Polynomial.X (R := k)) * Polynomial.X (R := Polynomial k))
      (monomial m a)).coeff n).coeff j = _
    rw [eval₂_monomial, mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']
    by_cases h : m ≤ n
    · rw [if_pos h, coeff_mul_C, coe_mapRingHom, coeff_map, coeff_C_mul_X_pow]
      by_cases hj : j = m
      · subst j
        simp [h, coeff_monomial]
      · simp [hj, Finsupp.single_apply]
    · rw [if_neg h, coeff_zero]
      by_cases hj : j ≤ n
      · have hjm : j ≠ m := by omega
        simp [hj, hjm, Finsupp.single_apply]
      · simp [hj]

/-- Translate the physical and jet variables before grading by total degree. -/
private def packed (α β : k) : B k →+* B k :=
  diagonal.comp ((mapRingHom (taylorAlgHom α).toRingHom).comp
    (taylorAlgHom (C β)).toRingHom)

private theorem packed_coeff (α β : k) (F : B k) (n j : ℕ) :
    ((packed α β F).coeff n).coeff j =
      if j ≤ n then (taylor α ((shift β F).coeff j)).coeff (n - j) else 0 := by
  change ((diagonal ((shift β F).map (taylorAlgHom α).toRingHom)).coeff n).coeff j = _
  rw [diagonal_coeff]
  simp only [coeff_map]
  rfl

private theorem packed_ne (hf : F ≠ 0) : packed α β F ≠ 0 := by
  intro h
  suffices hs : shift β F = 0 from hf ((taylor_eq_zero (C β) F).mp hs)
  apply Polynomial.ext
  intro j
  rw [coeff_zero]
  apply (taylor_eq_zero α _).mp
  apply Polynomial.ext
  intro i
  have hc := congrArg (fun p : B k => (p.coeff (i + j)).coeff j) h
  simpa only [packed_coeff, if_pos (Nat.le_add_left j i),
    Nat.add_sub_cancel, coeff_zero] using hc

/-- Total order of the first nonzero term at the point. -/
def ord (α β : k) (F : B k) : ℕ :=
  (packed α β F).natTrailingDegree

/-- Maximum jet degree among the terms of minimum total order. -/
def top (α β : k) (F : B k) : ℕ :=
  (packed α β F).trailingCoeff.natDegree

theorem ord_mul (hf : F ≠ 0) (hg : G ≠ 0) :
    ord α β (F * G) = ord α β F + ord α β G := by
  rw [ord, map_mul, natTrailingDegree_mul (packed_ne hf) (packed_ne hg)]
  rfl

theorem top_mul (hf : F ≠ 0) (hg : G ≠ 0) :
    top α β (F * G) = top α β F + top α β G := by
  unfold top
  rw [map_mul]
  have hf' := packed_ne (α := α) (β := β) hf
  have hg' := packed_ne (α := α) (β := β) hg
  change ((packed α β F * packed α β G).coeff _).natDegree = _
  rw [natTrailingDegree_mul hf' hg', coeff_mul_natTrailingDegree_add_natTrailingDegree,
    natDegree_mul (mt trailingCoeff_eq_zero.mp hf') (mt trailingCoeff_eq_zero.mp hg')]

theorem top_le (hf : F ≠ 0) : top α β F ≤ ord α β F := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  change ((packed α β F).coeff (ord α β F)).coeff j = 0
  rw [packed_coeff, if_neg hj.not_ge]

private theorem pow_local_dvd_iff {p : Polynomial k} {a : ℕ} :
    Contact.localX α ^ a ∣ p ↔ ∀ i < a, (taylor α p).coeff i = 0 := by
  rw [← X_pow_dvd_iff]
  constructor
  · intro h
    have h' := map_dvd (taylorAlgHom α).toRingHom h
    rw [map_pow] at h'
    change taylor α (Contact.localX α) ^ a ∣ taylor α p at h'
    simpa only [Contact.localX, map_sub, taylor_X, taylor_C, add_sub_cancel_right] using h'
  · intro h
    have h' := map_dvd (taylorAlgHom (-α)).toRingHom h
    rw [map_pow] at h'
    change taylor (-α) (Polynomial.X (R := k)) ^ a ∣ taylor (-α) (taylor α p) at h'
    simpa only [taylor_X, taylor_taylor, neg_add_cancel, taylor_zero, map_neg,
      Contact.localX, sub_eq_add_neg] using h'

theorem ord_touch (hf : F ≠ 0) : Touch α β (ord α β F) (top α β F) F := by
  intro j
  apply pow_local_dvd_iff.mpr
  intro i hi
  have hz : (taylor α ((shift β F).coeff j)).coeff i =
      ((packed α β F).coeff (i + j)).coeff j := by
    rw [packed_coeff, if_pos (Nat.le_add_left j i), Nat.add_sub_cancel]
  rw [hz]
  by_cases hlt : i + j < ord α β F
  · rw [coeff_eq_zero_of_lt_natTrailingDegree hlt, coeff_zero]
  · have htop : top α β F < j := by
      by_contra! hj
      rw [if_neg hj.not_gt] at hi
      omega
    have he : i + j = ord α β F := by
      rw [if_pos htop] at hi
      omega
    rw [he]
    exact coeff_eq_zero_of_natDegree_lt htop

theorem touch_le {a z : ℕ} (hf : F ≠ 0) (h : Touch α β a z F) :
    a ≤ ord α β F ∧ (a = ord α β F → top α β F ≤ z) := by
  let n := ord α β F
  let j := top α β F
  have hj : j ≤ n := top_le hf
  have hlead : ((packed α β F).coeff n).coeff j ≠ 0 :=
    leadingCoeff_ne_zero.mpr (coeff_natTrailingDegree_ne_zero.mpr (packed_ne hf))
  rw [packed_coeff, if_pos hj] at hlead
  have hb : (if z < j then a + 1 - j else a - j) ≤ n - j :=
    le_of_not_gt fun hlt => hlead ((pow_local_dvd_iff.mp (h j)) _ hlt)
  change a ≤ n ∧ (a = n → j ≤ z)
  by_cases hlt : z < j
  · rw [if_pos hlt] at hb
    omega
  · rw [if_neg hlt] at hb
    omega

theorem exists_unit_coeff (hc : IsRelPrime F F.derivative) :
    ∃ j ≤ F.natDegree, ((shift β F).coeff j).eval α ≠ 0 := by
  by_contra! h
  have hshift : C (Contact.localX α) ∣ shift β F := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj : j ≤ F.natDegree
    · exact dvd_iff_isRoot.mpr (h j hj)
    · have hd : (shift β F).natDegree = F.natDegree := natDegree_taylor F (C β)
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (shift β F).natDegree < j)]
      exact dvd_zero _
  have hf : C (Contact.localX α) ∣ F := by
    obtain ⟨U, hU⟩ := hshift
    refine ⟨taylor (-C β) U, ?_⟩
    have he := congrArg (taylor (-C β)) hU
    simpa only [shift, taylor_mul, taylor_C, taylor_taylor, neg_add_cancel, taylor_zero] using he
  have hd : C (Contact.localX α) ∣ F.derivative := by
    obtain ⟨U, hU⟩ := hf
    rw [hU, derivative_mul, derivative_C, zero_mul, zero_add]
    exact dvd_mul_right _ _
  exact not_isUnit_X_sub_C α (isUnit_C.mp (hc hf hd))

theorem ord_degree (hf : F ≠ 0) (hc : IsRelPrime F F.derivative) :
    ord α β F ≤ F.natDegree ∧ (ord α β F = F.natDegree → top α β F = F.natDegree) := by
  obtain ⟨j, hj, hn⟩ := exists_unit_coeff (α := α) (β := β) hc
  have hcoeff : ((packed α β F).coeff j).coeff j ≠ 0 := by
    rwa [packed_coeff, if_pos le_rfl, Nat.sub_self, taylor_coeff_zero]
  have ho : ord α β F ≤ j :=
    natTrailingDegree_le_of_ne_zero (fun h => hcoeff (by rw [h, coeff_zero]))
  refine ⟨ho.trans hj, fun he => le_antisymm ((top_le hf).trans he.le) ?_⟩
  have hjo : j = ord α β F := by omega
  rw [hjo] at hcoeff
  exact (he.symm.le.trans (le_natDegree_of_ne_zero hcoeff))

theorem ord_dvd_eval {P : Polynomial k} (hf : F ≠ 0) (hp : P.eval α = β) :
    Contact.localX α ^ ord α β F ∣ F.eval P := by
  have hP : Contact.localX α ∣ P - C β := by
    rw [Contact.localX, dvd_iff_isRoot, IsRoot, eval_sub, eval_C, hp, sub_self]
  have he : (shift β F).eval (P - C β) = F.eval P := by
    rw [shift, taylor_eval, sub_add_cancel]
  rw [← he, eval_eq_sum_range]
  apply Finset.dvd_sum
  intro j _
  have h := ord_touch (α := α) (β := β) hf j
  have hb : ord α β F - j ≤ (if top α β F < j then ord α β F + 1 - j else ord α β F - j) := by
    split <;> omega
  apply dvd_trans (pow_dvd_pow _ (show ord α β F ≤ (ord α β F - j) + j by omega))
  rw [pow_add]
  exact mul_dvd_mul ((pow_dvd_pow _ hb).trans h) (pow_dvd_pow_of_dvd hP j)

end Aster71.Fibre
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre
open Polynomial

variable {k : Type} [Field k]

private def skew (d : ℕ) (F : B k) : B k :=
  F.comp (C ((Polynomial.X (R := k))^d) * Polynomial.X (R := Polynomial k))

private theorem skew_coeff (d : ℕ) (F : B k) (j : ℕ) :
    (skew d F).coeff j = F.coeff j * (Polynomial.X (R := k))^(d*j) := by
  rw [skew, comp_C_mul_X_coeff, ← pow_mul]

private theorem skew_ne (d : ℕ) {F : B k} (hf : F ≠ 0) : skew d F ≠ 0 := by
  intro h
  apply hf
  apply Polynomial.ext
  intro j
  rw [coeff_zero]
  have hj : (skew d F).coeff j = 0 := by rw [h, coeff_zero]
  rw [skew_coeff, mul_eq_zero] at hj
  exact hj.resolve_right (pow_ne_zero _ X_ne_zero)

private theorem cap_degreeX {d L : ℕ} {F : B k} :
    Cap d L F ↔ Bivariate.degreeX (skew d F) ≤ L := by
  constructor
  · intro h
    apply Finset.sup_le
    intro j hj
    have hne := mem_support_iff.mp hj
    have hjF : F.coeff j ≠ 0 := by
      intro hz
      exact hne (by rw [skew_coeff, hz, zero_mul])
    rw [skew_coeff, natDegree_mul hjF (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    exact h j hjF
  · intro h j hj
    have hh := (Bivariate.coeff_natDegree_le_degreeX (skew d F) j).trans h
    rwa [skew_coeff, natDegree_mul hj (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hh

theorem cap_mul_inv {d L : ℕ} {F G : B k} (hf : F ≠ 0) (hg : G ≠ 0)
    (h : Cap d L (F*G)) : ∃ l m : ℕ, l+m ≤ L ∧ Cap d l F ∧ Cap d m G := by
  refine ⟨Bivariate.degreeX (skew d F), Bivariate.degreeX (skew d G), ?_,
    cap_degreeX.mpr le_rfl, cap_degreeX.mpr le_rfl⟩
  have hbound := cap_degreeX.mp h
  have hmul : skew d (F*G) = skew d F * skew d G := mul_comp _ _ _
  rwa [hmul, Bivariate.degreeX_mul _ _ (skew_ne d hf) (skew_ne d hg)] at hbound

end Aster71.Fibre
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

noncomputable section
namespace Aster71.Fibre
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {k : Type} [Field k]

private theorem factor_derivative [CharP k 2130706433] {P : B k}
    (hp : Irreducible P) (hl : 0 < P.natDegree) (hh : P.natDegree < 2130706433) :
    IsRelPrime P P.derivative := by
  have hcast : (P.natDegree : Polynomial k) ≠ 0 := by
    intro he
    exact (not_le_of_gt hh) (Nat.le_of_dvd hl
      ((CharP.cast_eq_zero_iff (Polynomial k) 2130706433 P.natDegree).mp he))
  have hder : P.derivative ≠ 0 := by
    intro hzero
    have he := congrArg (fun Q : B k => Q.coeff (P.natDegree-1)) hzero
    have hcastEq : ((P.natDegree-1 : ℕ) : Polynomial k) + 1 = (P.natDegree : Polynomial k) := by
      calc
        ((P.natDegree-1 : ℕ) : Polynomial k) + 1 =
            ((P.natDegree-1+1 : ℕ) : Polynomial k) := (Nat.cast_succ _).symm
        _ = (P.natDegree : Polynomial k) :=
          congrArg (fun n : ℕ => (n : Polynomial k)) (Nat.sub_add_cancel hl)
    simp only [coeff_derivative, Nat.sub_add_cancel hl, hcastEq, coeff_natDegree, coeff_zero] at he
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero) hcast he
  apply hp.isRelPrime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt (natDegree_derivative_lt hl.ne')) (natDegree_le_of_dvd hdiv hder)

private theorem product_derivative {t : Finset (B k)}
    (hprime : ∀ p ∈ t, Prime p) (hsep : ∀ p ∈ t, IsRelPrime p p.derivative)
    (hdist : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → IsRelPrime p q) :
    IsRelPrime (∏ p ∈ t, p) (∏ p ∈ t, p).derivative := by
  apply IsRelPrime.prod_left (t := t) (s := id)
  intro p hp
  have h := (hprime p hp).irreducible
  apply h.isRelPrime_iff_not_dvd.mpr
  intro hdiv
  have hprod : (∏ q ∈ t, q) = p * ∏ q ∈ t.erase p, q :=
    (Finset.mul_prod_erase t id hp).symm
  rw [hprod, derivative_mul] at hdiv
  have hd : p ∣ p.derivative * (∏ q ∈ t.erase p, q) :=
    (dvd_add_left (dvd_mul_right p (∏ q ∈ t.erase p, q).derivative)).mp hdiv
  rcases (hprime p hp).dvd_mul.mp hd with hpd | hpt
  · exact (h.isRelPrime_iff_not_dvd.mp (hsep p hp)) hpd
  · have hrest : IsRelPrime p (∏ q ∈ t.erase p, q) := by
      apply IsRelPrime.prod_right (t := t.erase p) (s := id)
      intro q hq
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      exact hdist p hp q hmem hne.symm
    exact (h.isRelPrime_iff_not_dvd.mp hrest) hpt

theorem groups [CharP k 2130706433] {A : B k} (hn : A ≠ 0) (hd : A.natDegree ≤ 12) :
    ∃ (c : Polynomial k) (s : Finset ℕ) (F : ℕ → B k),
      A = C c * (∏ i ∈ s, (F i)^i) ∧ c ≠ 0 ∧
        (∀ i ∈ s, 0 < i ∧ F i ≠ 0 ∧ 0 < (F i).natDegree ∧
          IsRelPrime (F i) (F i).derivative) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsRelPrime (F i) (F j)) := by
  classical
  let t := (normalizedFactors A).toFinset
  let e (p : B k) := (normalizedFactors A).count p
  let tpos := t.filter (fun p => 0 < p.natDegree)
  let tzero := t.filter (fun p => ¬0 < p.natDegree)
  let s := tpos.image e
  let bucket (i : ℕ) := tpos.filter (fun p => e p = i)
  let F (i : ℕ) := ∏ p ∈ bucket i, p
  have hm {p : B k} (hp : p ∈ tpos) : p ∈ normalizedFactors A :=
    Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have ht {i : ℕ} {p : B k} (hp : p ∈ bucket i) : p ∈ tpos :=
    (Finset.mem_filter.mp hp).1
  have hprime {p : B k} (hp : p ∈ tpos) : Prime p :=
    prime_of_normalized_factor p (hm hp)
  have hsep {p : B k} (hp : p ∈ tpos) : IsRelPrime p p.derivative := by
    have hb := (natDegree_le_of_dvd (dvd_of_mem_normalizedFactors (hm hp)) hn).trans hd
    exact factor_derivative (hprime hp).irreducible (Finset.mem_filter.mp hp).2 (by omega)
  have hdist {p q : B k} (hp : p ∈ tpos) (hq : q ∈ tpos) (hpq : p ≠ q) :
      IsRelPrime p q := by
    have hi := (hprime hp).irreducible
    apply hi.isRelPrime_iff_not_dvd.mpr
    intro hdiv
    exact hpq ((hi.associated_of_dvd (hprime hq).irreducible hdiv).eq_of_normalized
      (normalize_normalized_factor p (hm hp)) (normalize_normalized_factor q (hm hq)))
  obtain ⟨u, hu⟩ := prod_normalizedFactors hn
  let c := (u : B k).coeff 0 * ∏ p ∈ tzero, (p.coeff 0)^e p
  have hu0 : (u : B k) = C ((u : B k).coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  have hconst : C (∏ p ∈ tzero, (p.coeff 0)^e p) = ∏ p ∈ tzero, p^e p := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hzero : p.natDegree = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hp).2
    rw [map_pow, ← eq_C_of_natDegree_eq_zero hzero]
  have hgroup : (∏ i ∈ s, (F i)^i) = ∏ p ∈ tpos, p^e p := by
    calc
      _ = ∏ i ∈ s, ∏ p ∈ bucket i, p^i := by simp only [F, Finset.prod_pow]
      _ = ∏ i ∈ s, ∏ p ∈ bucket i, p^e p := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = _ := Finset.prod_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem e hp) _
  have hA : A = C c * (∏ i ∈ s, (F i)^i) := by
    symm
    rw [hgroup]
    change (C _ : B k) * _ = _
    rw [show c = (u : B k).coeff 0 * ∏ p ∈ tzero, (p.coeff 0)^e p from rfl,
      map_mul, hconst, ← hu0]
    calc
      _ = ((∏ p ∈ tpos, p^e p) * (∏ p ∈ tzero, p^e p)) * (u : B k) := by ac_rfl
      _ = (∏ p ∈ t, p^e p) * (u : B k) := by
        rw [Finset.prod_filter_mul_prod_filter_not t (fun p : B k => 0 < p.natDegree)]
      _ = A := by simpa only [t, e, Finset.prod_multiset_count] using hu
  refine ⟨c, s, F, hA, fun hc => hn (by rw [hA, hc, map_zero, zero_mul]), ?_, ?_⟩
  · intro i hi
    obtain ⟨p, hp0, he⟩ := Finset.mem_image.mp hi
    have hp : p ∈ bucket i := Finset.mem_filter.mpr ⟨hp0, he⟩
    have hnz : F i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hprime (ht hq)).ne_zero)
    have hdegree := natDegree_le_of_dvd (Finset.dvd_prod_of_mem (fun q => q) hp) hnz
    have hcount : 0 < e p := Multiset.count_pos.mpr (hm hp0)
    refine ⟨he ▸ hcount, hnz, lt_of_lt_of_le (Finset.mem_filter.mp hp0).2 hdegree, ?_⟩
    exact product_derivative (fun _ hq => hprime (ht hq)) (fun _ hq => hsep (ht hq))
      (fun _ hq _ hr => hdist (ht hq) (ht hr))
  · intro i _ j _ hij
    apply IsRelPrime.prod_left
    intro p hp
    apply IsRelPrime.prod_right
    intro q hq
    apply hdist (ht hp) (ht hq)
    rintro rfl
    exact hij ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)

end Aster71.Fibre
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre
open Finset Polynomial Contact
open scoped Classical

variable {k : Type} [Field k] {F G : B k} {m n d L M : ℕ}

namespace Sylvester

def offset (c : Fin (m+n)) : ℕ :=
  c.addCases (fun i : Fin m => i.val) (fun i : Fin n => i.val)

def coefficient {A : Type} (f g : ℕ → A) (r c : Fin (m+n)) : A :=
  c.addCases (fun j : Fin m => g (r.val-j.val)) (fun j : Fin n => f (r.val-j.val))

theorem entry {r c : Fin (m+n)} (h : sylvester F G m n r c ≠ 0) :
    sylvester F G m n r c = coefficient F.coeff G.coeff r c ∧ offset c ≤ r.val := by
  cases c using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left] at h ⊢
    split_ifs at h ⊢
    next hr => exact ⟨by simp [coefficient], by simpa [offset] using hr.1⟩
    next => exact (h rfl).elim
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right] at h ⊢
    split_ifs at h ⊢
    next hr => exact ⟨by simp [coefficient], by simpa [offset] using hr.1⟩
    next => exact (h rfl).elim

theorem height (hx : Cap d L F) (hy : Cap d M G)
    (hbase : m*n*d ≤ n*L+m*M) :
    (resultant F G m n).natDegree + m*n*d ≤ n*L+m*M := by
  let N := sylvester F G m n
  let budget (c : Fin (m+n)) : ℕ :=
    c.addCases (fun _ : Fin m => M) (fun _ : Fin n => L)
  have hb : ∑ c, budget c = n*L+m*M := by
    simp [budget, Fin.sum_univ_add, Nat.add_comm]
  have hs : (∑ c : Fin (m+n), d*c.val) = (∑ c : Fin (m+n), d*offset c) + m*n*d := by
    simp only [offset, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Fin.addCases_left,
      Fin.addCases_right, Nat.mul_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hentry (r c : Fin (m+n)) (hne : N r c ≠ 0) :
      (N r c).natDegree + d*r.val ≤ budget c + d*offset c := by
    obtain ⟨he, ho⟩ := entry hne
    change N r c = _ at he
    cases c using Fin.addCases with
    | left j =>
      simp only [coefficient, offset, budget, Fin.addCases_left] at he ho ⊢
      have hcoeff := hy (r.val-j.val) (he ▸ hne)
      have hr : d*r.val = d*(r.val-j.val)+d*j.val := by
        rw [← Nat.mul_add, Nat.sub_add_cancel ho]
      rw [he, hr, ← Nat.add_assoc]
      exact Nat.add_le_add_right hcoeff _
    | right j =>
      simp only [coefficient, offset, budget, Fin.addCases_right] at he ho ⊢
      have hcoeff := hx (r.val-j.val) (he ▸ hne)
      have hr : d*r.val = d*(r.val-j.val)+d*j.val := by
        rw [← Nat.mul_add, Nat.sub_add_cancel ho]
      rw [he, hr, ← Nat.add_assoc]
      exact Nat.add_le_add_right hcoeff _
  suffices ht : (resultant F G m n).natDegree ≤ n*L+m*M-m*n*d by omega
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ?_
  change (∏ i, N (σ i) i).natDegree ≤ _
  by_cases hz : ∃ c, N (σ c) c = 0
  · obtain ⟨c, hc⟩ := hz
    rw [show (∏ i, N (σ i) i) = 0 from Finset.prod_eq_zero (Finset.mem_univ c) hc,
      natDegree_zero]
    exact Nat.zero_le _
  · push Not at hz
    refine (natDegree_prod_le _ _).trans ?_
    have hsum := Finset.sum_le_sum fun c (hc : c ∈ (Finset.univ : Finset (Fin (m+n)))) =>
      hentry (σ c) c (hz c)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun c => d*c.val), hs, hb] at hsum
    exact Nat.le_sub_of_add_le (by omega)

end Sylvester

theorem shift_resultant (β : k) (hn : G.natDegree ≤ n) :
    resultant (shift β F) (shift β G) F.natDegree n = resultant F G F.natDegree n := by
  have hpad (P Q : B k) (hQ : Q.natDegree ≤ n) :
      resultant P Q P.natDegree n =
        P.leadingCoeff^(n-Q.natDegree)*resultant P Q := by
    conv_lhs => rw [← Nat.add_sub_of_le hQ]
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  unfold shift
  have hs := hpad (taylor (C β) F) (taylor (C β) G) (by simpa only [natDegree_taylor] using hn)
  have hrt := resultant_taylor F G (C β)
  simp only [natDegree_taylor] at hrt
  simp only [natDegree_taylor, leadingCoeff_taylor, hrt] at hs
  exact hs.trans (hpad F G hn).symm

theorem resultant_relPrime_ne (hf : F ≠ 0) (hc : IsRelPrime F G) (hn : G.natDegree ≤ n) :
    resultant F G F.natDegree n ≠ 0 := by
  rw [← Nat.add_sub_of_le hn, resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) ?_
  exact Koala73.Slices.Orbit.resultant_ne hc hf

theorem cap_derivative (h : Cap d L F) : Cap d (L-d) F.derivative := by
  intro j hj
  have hcoeff : F.coeff (j+1) ≠ 0 := by
    intro hz
    simp [coeff_derivative, hz] at hj
  have hq := h (j+1) hcoeff
  have hle := coeff_derivative_natDegree_le F j
  rw [Nat.mul_add, Nat.mul_one] at hq
  omega

end Aster71.Fibre
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre
open Finset Polynomial Contact
open scoped Classical

variable {k : Type} [Field k] {F G : B k} {m n a b : ℕ}

namespace Sylvester

private theorem ramp_sum (a s : ℕ) (ha : a ≤ s) :
    (∑ i : Fin s, (a-i.val)) = ∑ i : Fin a, (a-i.val) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp [Fin.sum_univ_add, Nat.sub_eq_zero_of_le (Nat.le_add_right a _)]

private theorem ramp_balance (ha : a ≤ m) (hb : b ≤ n) :
    (∑ r : Fin (m+n), (a+b-r.val)) =
      (∑ j : Fin m, (a-j.val)) + (∑ j : Fin n, (b-j.val)) + a*b := by
  rw [ramp_sum _ _ (Nat.add_le_add ha hb), ramp_sum _ _ ha, ramp_sum _ _ hb, Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_add_left]
  have h (j : Fin a) : a+b-j.val = (a-j.val)+b := by
    have := j.isLt
    omega
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ac_rfl

theorem ramp_lower (ha : a ≤ m) (hb : b ≤ n) (σ : Equiv.Perm (Fin (m+n)))
    (hv : ∀ c, offset c ≤ (σ c).val) :
    a*b ≤ ∑ c, coefficient (fun j => a-j) (fun j => b-j) (σ c) c := by
  let drop (c : Fin (m+n)) : ℕ :=
    c.addCases (fun j : Fin m => a-j.val) (fun j : Fin n => b-j.val)
  have hentry (c : Fin (m+n)) :
      a+b-(σ c).val ≤ coefficient (fun j => a-j) (fun j => b-j) (σ c) c + drop c := by
    have h := hv c
    cases c using Fin.addCases
    all_goals
      simp only [offset, coefficient, drop, Fin.addCases_left, Fin.addCases_right] at h ⊢
      omega
  have hs := Finset.sum_le_sum fun c (hc : c ∈ (Finset.univ : Finset (Fin (m+n)))) => hentry c
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun r => a+b-r.val), ramp_balance ha hb] at hs
  simp only [drop, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right] at hs
  rw [Fin.sum_univ_add]
  omega

theorem pow_dvd_resultant {x : Polynomial k} {e : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j, x^f j ∣ F.coeff j) (hg : ∀ j, x^g j ∣ G.coeff j)
    (hcost : ∀ σ : Equiv.Perm (Fin (m+n)), (∀ c, offset c ≤ (σ c).val) →
      e ≤ ∑ c, coefficient f g (σ c) c) :
    x^e ∣ resultant F G m n := by
  let N := sylvester F G m n
  change x^e ∣ N.det
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  by_cases hz : ∃ c, N (σ c) c = 0
  · obtain ⟨c, hc⟩ := hz
    rw [show (∏ i, N (σ i) i) = 0 from Finset.prod_eq_zero (Finset.mem_univ c) hc]
    exact dvd_zero _
  · push Not at hz
    have hv (c : Fin (m+n)) : offset c ≤ (σ c).val := (entry (hz c)).2
    refine (pow_dvd_pow x (hcost σ hv)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro c _
    have he := (entry (hz c)).1
    change N (σ c) c = _ at he
    rw [he]
    cases c using Fin.addCases with
    | left j => simpa only [coefficient, Fin.addCases_left] using hg ((σ (Fin.castAdd n j)).val-j.val)
    | right j => simpa only [coefficient, Fin.addCases_right] using hf ((σ (Fin.natAdd m j)).val-j.val)

end Sylvester

theorem roots_order {ι : Type} [Fintype ι] {pin : ι → k} {p : Polynomial k} {e : ι → ℕ}
    (hi : Function.Injective pin) (hp : p ≠ 0) (hq : ∀ i, localX (pin i)^e i ∣ p) :
    ∑ i, e i ≤ p.natDegree := by
  have hc : Pairwise (fun i j => IsCoprime (localX (pin i)^e i) (localX (pin j)^e j)) := by
    intro i j hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hi.ne hij)).isUnit).pow
  have hprod := Fintype.prod_dvd_of_coprime hc hq
  have hdegree := natDegree_le_of_dvd hprod hp
  rwa [natDegree_prod Finset.univ (fun i => localX (pin i)^e i)
      (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero (pin i))),
    show (∑ i, (localX (pin i)^e i).natDegree) = ∑ i, e i from by
      simp [localX, natDegree_pow]] at hdegree

theorem pair {ι : Type} [Fintype ι] {pin msg : ι → k} {d L M : ℕ} {a b : ι → ℕ}
    (hi : Function.Injective pin) (hf : F ≠ 0) (hg : G ≠ 0) (hc : IsRelPrime F G)
    (hx : Cap d L F) (hy : Cap d M G) (ha : ∀ i, a i ≤ F.natDegree)
    (hb : ∀ i, b i ≤ G.natDegree) (hF : ∀ i, Touch (pin i) (msg i) (a i) (a i) F)
    (hG : ∀ i, Touch (pin i) (msg i) (b i) (b i) G) :
    F.natDegree * G.natDegree * d + (∑ i, a i * b i) ≤ G.natDegree * L + F.natDegree * M := by
  have ht (i : ι) : localX (pin i)^(a i*b i) ∣ resultant F G := by
    rw [← shift_resultant (msg i) (G := G) le_rfl]
    refine Sylvester.pow_dvd_resultant (f := fun j => a i-j) (g := fun j => b i-j)
      (fun j => ?_) (fun j => ?_) (fun σ hv => Sylvester.ramp_lower (ha i) (hb i) σ hv)
    · refine (pow_dvd_pow _ ?_).trans (hF i j)
      split_ifs <;> omega
    · refine (pow_dvd_pow _ ?_).trans (hG i j)
      split_ifs <;> omega
  have hb0 : F.natDegree*G.natDegree*d ≤ G.natDegree*L+F.natDegree*M := by
    have htop := hx F.natDegree (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hf)
    calc
      F.natDegree*G.natDegree*d = G.natDegree*(d*F.natDegree) := by ring
      _ ≤ G.natDegree*L := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  have hdegree := roots_order hi (resultant_relPrime_ne hf hc le_rfl) ht
  have hheight := Sylvester.height hx hy hb0
  omega

end Aster71.Fibre
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre
open Finset Polynomial Contact
open scoped Classical

variable {k : Type} [Field k] {F : B k} {α β : k} {a z : ℕ}

private def contactOrder (a z j : ℕ) : ℕ :=
  if z < j then a+1-j else a-j

private theorem full_contact (hc : IsRelPrime F F.derivative)
    (ha : a = F.natDegree) (hz : z ≤ a) (hF : Touch α β a z F) : z = a := by
  by_contra hza
  have hlt : z < a := lt_of_le_of_ne hz hza
  have ht : C (localX α) ∣ shift β F := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj : j ≤ a
    · have hh : 1 ≤ contactOrder a z j := by unfold contactOrder; split_ifs <;> omega
      simpa only [pow_one] using (pow_dvd_pow (localX α) hh).trans (hF j)
    · have hdeg : (shift β F).natDegree = a := by
        simp only [shift, natDegree_taylor, ha]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (shift β F).natDegree < j)]
      exact dvd_zero _
  have hdiv : C (localX α) ∣ F := by
    obtain ⟨U, hU⟩ := ht
    refine ⟨taylor (-C β) U, ?_⟩
    have h := congrArg (taylor (-C β)) hU
    simpa only [shift, taylor_mul, taylor_C, taylor_taylor, neg_add_cancel,
      taylor_zero] using h
  have hder : C (localX α) ∣ F.derivative := by
    obtain ⟨U, hU⟩ := hdiv
    rw [hU, derivative_mul, derivative_C, zero_mul, zero_add]
    exact dvd_mul_right _ _
  exact not_isUnit_X_sub_C α (isUnit_C.mp (hc hdiv hder))

private theorem ramp_contact (hz : z ≤ a) (j : ℕ) :
    z-j+(a-z)*(a+1-j) ≤ (1+(a-z))*contactOrder a z j := by
  unfold contactOrder
  split_ifs with hj
  · rw [Nat.sub_eq_zero_of_le hj.le, zero_add, Nat.add_mul, Nat.one_mul]
    exact Nat.le_add_left _ _
  · rw [show a+1-j = a-j+1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

private theorem ramp_contact_derivative (hz : z ≤ a) (j : ℕ) :
    z-1-j+(a-z)*(a-j) ≤ (1+(a-z))*contactOrder a z (j+1) := by
  simpa only [show z-(j+1)=z-1-j by omega, Nat.add_sub_add_right]
    using ramp_contact hz (j+1)

private theorem combine_weight (hz : z ≤ a) :
    (1+(a-z))*(a^2-z) = z*(z-1)+(a-z)*((a+1)*a) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hz
  rw [Nat.add_sub_cancel_left]
  have hsq : z ≤ (z+v)^2 := by
    calc
      z ≤ z*z := Nat.le_mul_self z
      _ ≤ (z+v)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have h : (1+v)*((z+v)^2-z)+(1+v)*z =
      z*(z-1)+v*((z+v+1)*(z+v))+(1+v)*z := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hsq]
    cases z <;> simp <;> ring
  exact Nat.add_right_cancel h

private theorem polar_order (hc : IsRelPrime F F.derivative)
    (ha : a ≤ F.natDegree) (hz : z ≤ a) (hF : Touch α β a z F) :
    localX α^(a^2-z) ∣ resultant F F.derivative F.natDegree (F.natDegree-1) := by
  let f (j : ℕ) := contactOrder a z j
  let g (j : ℕ) := contactOrder a z (j+1)
  have hm := natDegree_derivative_le F
  rw [← shift_resultant β hm]
  refine Sylvester.pow_dvd_resultant (f := f) (g := g) hF ?_ ?_
  · intro j
    rw [show shift β F.derivative = (shift β F).derivative by
      simp only [shift, taylor_derivative], coeff_derivative]
    exact dvd_mul_of_dvd_left (hF (j+1)) _
  · intro σ hσ
    let lo (c : Fin (F.natDegree+(F.natDegree-1))) :=
      Sylvester.coefficient (fun j => z-j) (fun j => z-1-j) (σ c) c
    let up (c : Fin (F.natDegree+(F.natDegree-1))) :=
      Sylvester.coefficient (fun j => a+1-j) (fun j => a-j) (σ c) c
    let ord (c : Fin (F.natDegree+(F.natDegree-1))) :=
      Sylvester.coefficient f g (σ c) c
    have hlo : z*(z-1) ≤ ∑ c, lo c :=
      Sylvester.ramp_lower (hz.trans ha) (Nat.sub_le_sub_right (hz.trans ha) 1) σ hσ
    have hup : (a-z)*((a+1)*a) ≤ (a-z)*∑ c, up c := by
      by_cases he : a-z = 0
      · simp [he]
      · have han : a < F.natDegree := by
          by_contra! hn
          have hf := full_contact hc (Nat.le_antisymm ha hn) hz hF
          exact he (by omega)
        exact Nat.mul_le_mul_left _ (Sylvester.ramp_lower (by omega) (by omega) σ hσ)
    have hentry (c : Fin (F.natDegree+(F.natDegree-1))) :
        lo c+(a-z)*up c ≤ (1+(a-z))*ord c := by
      cases c using Fin.addCases with
      | left j =>
        simpa only [lo, up, ord, g, Sylvester.coefficient, Fin.addCases_left]
          using ramp_contact_derivative hz ((σ (Fin.castAdd _ j)).val-j.val)
      | right j =>
        simpa only [lo, up, ord, f, Sylvester.coefficient, Fin.addCases_right]
          using ramp_contact hz ((σ (Fin.natAdd _ j)).val-j.val)
    change a^2-z ≤ ∑ c, ord c
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 1+(a-z))
    calc
      (1+(a-z))*(a^2-z) = z*(z-1)+(a-z)*((a+1)*a) := combine_weight hz
      _ ≤ (∑ c, lo c)+(a-z)*∑ c, up c := Nat.add_le_add hlo hup
      _ = ∑ c, (lo c+(a-z)*up c) := by rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ c, (1+(a-z))*ord c := Finset.sum_le_sum fun c _ => hentry c
      _ = (1+(a-z))*∑ c, ord c := (Finset.mul_sum _ _ _).symm

theorem polar {ι : Type} [Fintype ι] {pin msg : ι → k} {d L : ℕ} {a z : ι → ℕ}
    (hi : Function.Injective pin) (hf : F ≠ 0) (hc : IsRelPrime F F.derivative)
    (hx : Cap d L F) (ha : ∀ i, a i ≤ F.natDegree) (hd : 0 < F.natDegree)
    (hz : ∀ i, z i ≤ a i) (hF : ∀ i, Touch (pin i) (msg i) (a i) (z i) F) :
    F.natDegree^2*d + (∑ i, (a i^2-z i)) ≤ (2*F.natDegree-1)*L := by
  let m := F.natDegree
  let R := resultant F F.derivative m (m-1)
  have htop := hx F.natDegree (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hf)
  have hdL : d ≤ L := by
    have hh := Nat.mul_le_mul_left d hd
    omega
  have hbase : m*(m-1)*d ≤ (m-1)*L + m*(L-d) := by
    calc
      m*(m-1)*d = (m-1)*(d*m) := by ring
      _ ≤ (m-1)*L := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
      _ ≤ _ := Nat.le_add_right _ _
  have hheight : R.natDegree+m*(m-1)*d ≤ (m-1)*L+m*(L-d) :=
    Sylvester.height hx (cap_derivative hx) hbase
  have hdegree : ∑ i, (a i^2-z i) ≤ R.natDegree :=
    roots_order hi (resultant_relPrime_ne hf hc (natDegree_derivative_le F))
      (fun i => polar_order hc (ha i) (hz i) (hF i))
  change m^2*d + (∑ i, (a i^2-z i)) ≤ (2*m-1)*L
  have hm : m-1+1=m := Nat.sub_add_cancel hd
  calc
    m^2*d+(∑ i, (a i^2-z i)) =
        m*(m-1)*d+(∑ i, (a i^2-z i))+m*d := by
      rw [show m^2*d = m*(m-1+1)*d by rw [hm]; ring]
      ring
    _ ≤ (m-1)*L+m*(L-d)+m*d := Nat.add_le_add_right (by omega) _
    _ = (2*m-1)*L := by
      rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hdL, ← Nat.add_mul]
      congr 1
      omega

end Aster71.Fibre
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset Polynomial
open scoped Classical

variable {ι : Type} [Fintype ι]


variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}

def heft (d : ℕ) (F : B k) : ℕ :=
  F.support.sup fun j => (F.coeff j).natDegree + d*j

def excess (d : ℕ) (F : B k) : ℕ := heft d F - F.natDegree*d

structure Model (d n L : ℕ) (pin msg : ι → k) (t : ι → ℕ) (A : B k) where
  e : V
  m : V
  c : V
  r : ι → V
  z : ι → V
  v : ι → ℕ
  groupsAt : ℕ → B k
  key : (e,m) ∈ shapes n
  totals : Totals d t m c r z
  height : (2+dot e m)*d + dot e c + ∑ i, v i ≤ L
  degree : dot e m = A.natDegree
  orders : ∀ i, ord (pin i) (msg i) A = v i + dot e (r i)
  tops : ∀ i, dot e (z i) ≤ top (pin i) (msg i) A
  nz : ∀ j, groupsAt j ≠ 0
  rel : ∀ j, IsRelPrime (groupsAt j) (groupsAt j).derivative
  dvd : ∀ j, groupsAt j ∣ A
  degs : m = e.map fun j => (groupsAt j).natDegree
  extras : c = e.map fun j => excess d (groupsAt j)
  vals : ∀ i, r i = e.map fun j => ord (pin i) (msg i) (groupsAt j)
  peaks : ∀ i, z i = e.map fun j => top (pin i) (msg i) (groupsAt j)


end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset Polynomial
open scoped Classical

variable {ι : Type} [Fintype ι]




variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}


theorem heft_le (hx : Cap d L F) : heft d F ≤ L :=
  Finset.sup_le fun i hi => hx i (mem_support_iff.mp hi)

theorem heft_cap (d : ℕ) (F : B k) : Cap d (heft d F) F :=
  fun i hi => le_sup (f := fun j => (F.coeff j).natDegree + d*j) (mem_support_iff.mpr hi)

theorem heft_eq (d : ℕ) (hf : F ≠ 0) : heft d F = F.natDegree*d + excess d F := by
  have h := heft_cap d F F.natDegree (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hf)
  rw [Nat.mul_comm d] at h
  unfold excess
  omega

theorem excess_cap (d : ℕ) (hf : F ≠ 0) : Cap d (F.natDegree*d + excess d F) F := by
  rw [← heft_eq d hf]
  exact heft_cap _ _

theorem heft_mul_le (d : ℕ) (hf : F ≠ 0) (hg : G ≠ 0) :
    heft d F + heft d G ≤ heft d (F*G) := by
  obtain ⟨l,m,hlm,hl,hm⟩ := cap_mul_inv hf hg (heft_cap d _)
  exact (Nat.add_le_add (heft_le hl) (heft_le hm)).trans hlm

theorem heft_pow_le (d j : ℕ) (hf : F ≠ 0) : j*heft d F ≤ heft d (F^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (heft_mul_le d (pow_ne_zero _ hf) hf)

theorem heft_prod_le (d : ℕ) {s : Finset ℕ} {g : ℕ → B k} (hg : ∀ j ∈ s, g j ≠ 0) :
    ∑ j ∈ s, j*heft d (g j) ≤ heft d (∏ j ∈ s, (g j)^j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,prod_insert hj]
    have hi := hg j (mem_insert_self _ _)
    have hs := fun i (h : i ∈ s) => hg i (mem_insert_of_mem h)
    exact (Nat.add_le_add (heft_pow_le d j hi) (ih hs)).trans
      (heft_mul_le d (pow_ne_zero _ hi) (prod_ne_zero_iff.mpr fun i h => pow_ne_zero _ (hs i h)))

theorem prod_value {s : Finset ℕ} {g : ℕ → B k} (hg : ∀ j ∈ s, g j ≠ 0)
    (φ : B k → ℕ) (hmul : ∀ {P Q : B k}, P ≠ 0 → Q ≠ 0 → φ (P*Q) = φ P + φ Q) :
    φ (∏ j ∈ s, (g j)^j) = ∑ j ∈ s, j*φ (g j) := by
  have h1 : φ 1 = 0 := by
    have h := hmul (P := 1) (Q := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  have hp (P : B k) (hP : P ≠ 0) (j : ℕ) : φ (P^j) = j*φ P := by
    induction j with
    | zero => simp [h1]
    | succ j ih => rw [pow_succ,hmul (pow_ne_zero _ hP) hP,ih,Nat.succ_mul]
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert j s hj ih =>
    have hi := hg j (mem_insert_self _ _)
    have hs := fun i (h : i ∈ s) => hg i (mem_insert_of_mem h)
    rw [sum_insert hj,prod_insert hj,hmul (pow_ne_zero j hi)
      (prod_ne_zero_iff.mpr fun i h => pow_ne_zero _ (hs i h)),hp _ hi,ih hs]

theorem eval_bound {P : Polynomial k} (hP : P.natDegree ≤ d) (hx : Cap d L F) :
    (F.eval P).natDegree ≤ L := by
  rw [eval_eq_sum,Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  have h := hx i (mem_support_iff.mp hi)
  rw [Nat.mul_comm d] at h
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hP) _).trans h

theorem ord_single (hi : Function.Injective pin) (hf : F ≠ 0)
    (hd : 0 < F.natDegree) (hc : IsRelPrime F F.derivative)
    {P : Polynomial k} (hp : P.natDegree ≤ d) (he : F.eval P ≠ 0)
    (ht : ∀ i, t i = 0 ∨ t i = 1) (hh : ∀ i, t i = 1 → P.eval (pin i) = msg i) :
    Single d F.natDegree (excess d F) t (fun i => ord (pin i) (msg i) F)
      (fun i => top (pin i) (msg i) F) := by
  refine ⟨fun i => ⟨top_le hf,ord_degree hf hc⟩,?_,?_⟩
  · refine le_trans (roots_order hi he ?_) (eval_bound hp (excess_cap d hf))
    intro i
    rcases ht i with e|e
    · simp [e]
    · rw [e,one_mul]
      exact ord_dvd_eval hf (hh i e)
  · have h := polar (msg := msg) (a := fun i => ord (pin i) (msg i) F)
      (z := fun i => top (pin i) (msg i) F) hi hf hc (excess_cap d hf)
      (fun _ => (ord_degree hf hc).1) hd (fun _ => top_le hf) (fun _ => ord_touch hf)
    simp only [pow_two] at h
    have hh : (2*F.natDegree-1)*(F.natDegree*d + excess d F) =
        F.natDegree*F.natDegree*d + ((F.natDegree*F.natDegree-F.natDegree)*d +
          (2*F.natDegree-1)*excess d F) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.sub_mul, Nat.sub_mul, one_mul, Nat.mul_assoc 2]
      have hm : F.natDegree ≤ F.natDegree*F.natDegree := by simpa using Nat.mul_le_mul_left F.natDegree hd
      have heq : 2*(F.natDegree*F.natDegree)-F.natDegree =
          F.natDegree*F.natDegree + (F.natDegree*F.natDegree-F.natDegree) := by omega
      rw [← Nat.sub_mul,heq,Nat.add_mul,Nat.add_assoc]
    rw [hh] at h
    exact Nat.le_of_add_le_add_left h

theorem basic_touch {α β : k} (hf : F ≠ 0) : Touch α β (ord α β F) (ord α β F) F := by
  intro j
  refine (pow_dvd_pow _ ?_).trans (ord_touch hf j)
  split_ifs <;> omega

theorem ord_mixed (hi : Function.Injective pin) (msg : ι → k) (d : ℕ)
    (hf : F ≠ 0) (hg : G ≠ 0) (hc : IsRelPrime F F.derivative)
    (hc' : IsRelPrime G G.derivative) (hr : IsRelPrime F G) :
    Mixed d F.natDegree G.natDegree (excess d F) (excess d G)
      (fun i => ord (pin i) (msg i) F) (fun i => ord (pin i) (msg i) G) := by
  have h := pair (msg := msg) (a := fun i => ord (pin i) (msg i) F)
    (b := fun i => ord (pin i) (msg i) G) hi hf hg hr (excess_cap d hf) (excess_cap d hg)
    (fun _ => (ord_degree hf hc).1) (fun _ => (ord_degree hg hc').1)
    (fun _ => basic_touch hf) (fun _ => basic_touch hg)
  unfold Mixed
  linarith only [h]

end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset Polynomial
open scoped Classical

variable {ι : Type} [Fintype ι]




variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}

theorem model [CharP k 2130706433] (hi : Function.Injective pin) (hn : n ≤ 12)
    (ha : A ≠ 0) (hd : A.natDegree ≤ n) (hx : Cap d (L-2*d) A) (hl : 2*d ≤ L)
    (ht : ∀ i, t i = 0 ∨ t i = 1) (hon : ∑ i, t i = 178344) (hoff : ∑ i, (1-t i) = 83800)
    {P : Polynomial k} (hp : P.natDegree ≤ d) (he : A.eval P ≠ 0)
    (hh : ∀ i, t i = 1 → P.eval (pin i) = msg i) :
    Nonempty (Model d n L pin msg t A) := by
  obtain ⟨u,s,F,hA,hu,hF,hrel⟩ := groups ha (hd.trans hn)
  let g (j : ℕ) := if j ∈ s then F j else 1
  have gin (j : ℕ) (hj : j ∈ s) : g j = F j := if_pos hj
  have hg (j : ℕ) : g j ≠ 0 := by
    by_cases hj : j ∈ s
    · rw [gin j hj]
      exact (hF j hj).2.1
    · simp [g,hj]
  have cg (j : ℕ) : IsRelPrime (g j) (g j).derivative := by
    by_cases hj : j ∈ s
    · rw [gin j hj]
      exact (hF j hj).2.2.2
    · simp [g,hj]
      exact fun _ h _ => isUnit_of_dvd_one h
  have zg : g 0 = 1 := by
    have h : 0 ∉ s := fun h => (lt_irrefl 0) (hF _ h).1
    simp [g,h]
  have hrep : A = C u * (∏ j ∈ s, (g j)^j) := by
    rw [hA]
    congr 1
    exact prod_congr rfl fun j hj => by rw [gin _ hj]
  have hcu : (C u : B k) ≠ 0 := by simp [hu]
  have hpr : (∏ j ∈ s, (g j)^j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => pow_ne_zero j (hg j)
  have hdvd (j : ℕ) : g j ∣ A := by
    rw [hrep]
    by_cases hj : j ∈ s
    · exact dvd_mul_of_dvd_right
        ((dvd_pow_self (g j) (ne_of_gt (hF j hj).1)).trans
         (Finset.dvd_prod_of_mem (fun i => (g i)^i) hj)) _
    · simp [g,hj]
  have hev (j : ℕ) : (g j).eval P ≠ 0 := by
    obtain ⟨Q,hQ⟩ := hdvd j
    intro hz
    apply he
    rw [hQ,eval_mul,hz,zero_mul]
  let m (j : ℕ) := (g j).natDegree
  let c (j : ℕ) := excess d (g j)
  let r (i : ι) (j : ℕ) := ord (pin i) (msg i) (g j)
  let z (i : ι) (j : ℕ) := top (pin i) (msg i) (g j)
  let v (i : ι) := ord (pin i) (msg i) (C u)
  have m0 : m 0 = 0 := by simp [m,zg]
  have r0 (i : ι) : r i 0 = 0 := by
    have h := (ord_degree (α := pin i) (β := msg i) (hg 0) (cg 0)).1
    exact Nat.eq_zero_of_le_zero (h.trans_eq m0)
  have z0 (i : ι) : z i 0 = 0 :=
    Nat.eq_zero_of_le_zero ((top_le (hg 0)).trans_eq (r0 i))
  have hp' (j : ℕ) (hj : j ∈ s) : 0 < m j := by
    unfold m
    rw [gin j hj]
    exact (hF j hj).2.2.1
  have hm : A.natDegree = ∑ j ∈ s, j*m j := by
    rw [hrep,natDegree_mul hcu hpr,natDegree_C,zero_add]
    exact prod_value (g := g) (fun j _ => hg j) natDegree (fun h1 h2 => natDegree_mul h1 h2)
  have hrest : Rest m 1 n s :=
    ⟨Nat.one_pos,fun j hj => ⟨(hF j hj).1,hp' j hj⟩,hm.ge.trans hd⟩
  obtain ⟨e,he'⟩ := pack_exists hn hrest m0
  have hei : dot e (e.map m) = A.natDegree := (he'.sums m).symm.trans hm.symm
  refine ⟨⟨e,e.map m,e.map c,fun i => e.map (r i),fun i => e.map (z i),v,g,he'.key,
    he'.totals ht hon hoff m0 r0 z0 ?_ ?_,?_,hei,?_,?_,hg,cg,hdvd,rfl,rfl,
    fun i => rfl,fun i => rfl⟩⟩
  · intro j hj
    exact ord_single hi (hg j) (hp' j hj) (cg j) hp (hev j) ht hh
  · intro i hi' j hj' hij
    apply ord_mixed hi msg d (hg _) (hg _) (cg _) (cg _)
    rw [gin i hi', gin j hj']
    exact hrel i hi' j hj' hij
  · have hc : ∑ i, v i ≤ u.natDegree := by
      refine roots_order hi hu ?_
      intro i
      have h := ord_dvd_eval (α := pin i) (β := msg i) (P := C (msg i)) hcu eval_C
      rwa [eval_C] at h
    have hu' : u.natDegree ≤ heft d (C u) := by
      have h := heft_cap d (C u) 0 (by simpa using hu)
      simpa using h
    have hl' := heft_le hx
    rw [hrep] at hl'
    have hp'' := ((Nat.add_le_add (hc.trans hu')
      (heft_prod_le (g := g) (s := s) d fun j _ => hg j)).trans
      (heft_mul_le d hcu hpr)).trans hl'
    have heq : (∑ j ∈ s, j*heft d (g j)) = (∑ j ∈ s, j*m j)*d + (∑ j ∈ s, j*c j) := by
      rw [sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [heft_eq d (hg j),Nat.mul_add,← Nat.mul_assoc]
    rw [heq,he'.sums,he'.sums] at hp''
    rw [Nat.add_mul]
    omega
  · intro i
    rw [hrep,ord_mul hcu hpr,← he'.sums]
    exact congrArg (v i + ·) (prod_value (g := g) (fun j _ => hg j) (ord (pin i) (msg i))
      (fun h1 h2 => ord_mul h1 h2))
  · intro i
    rw [hrep,top_mul hcu hpr,← he'.sums]
    have hh' := prod_value (s := s) (g := g) (fun j _ => hg j) (top (pin i) (msg i))
      (fun h1 h2 => top_mul h1 h2)
    exact hh'.ge.trans (Nat.le_add_left _ _)

end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre

open Finset Polynomial
open Contact (localX)
open scoped Classical

variable {k : Type} [Field k] {α β : k} {F P : B k}

private theorem seven_ne_zero [CharP k 2130706433] : (7 : k) ≠ 0 :=
  (CharP.cast_eq_zero_iff k 2130706433 7).not.mpr (by decide)

private theorem derivative_degree_seven [CharP k 2130706433] (hF : F.natDegree = 7) :
    F.derivative.natDegree = 6 ∧ F.derivative ≠ 0 := by
  have h7 : F.coeff 7 ≠ 0 := by
    rw [← hF, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by
      intro h
      rw [h, natDegree_zero] at hF
      omega)
  have hcast : ((7 : ℕ) : Polynomial k) ≠ 0 := by
    rw [← C_eq_natCast]
    exact (map_ne_zero_iff C C_injective).mpr seven_ne_zero
  have h6 : F.derivative.coeff 6 ≠ 0 := by
    rw [coeff_derivative, ← Nat.cast_add_one]
    exact mul_ne_zero h7 hcast
  exact ⟨le_antisymm ((natDegree_derivative_le F).trans (by omega))
      (le_natDegree_of_ne_zero h6), fun he => h6 (by rw [he, coeff_zero])⟩

private theorem shift_derivative (β : k) (F : B k) :
    shift β F.derivative = (shift β F).derivative :=
  taylor_derivative (C β) F

private theorem touch_relaxed {a z : ℕ} (h : Touch α β a z F) : Touch α β a a F := by
  intro j
  apply dvd_trans (pow_dvd_pow (localX α) ?_) (h j)
  split_ifs <;> omega

private theorem derivative_touch (hF : F ≠ 0) (hcF : IsRelPrime F F.derivative)
    (hdeg : F.natDegree = 7) :
    let r := ord α β F
    let z := top α β F
    let e := r - if z = 0 then 0 else 1
    e ≤ 6 ∧ Touch α β e e F.derivative := by
  let r := ord α β F
  let z := top α β F
  let e := r - if z = 0 then 0 else 1
  have h := ord_touch (α := α) (β := β) hF
  have hdeg' := ord_degree (α := α) (β := β) hF hcF
  change r ≤ F.natDegree ∧ _ at hdeg'
  rw [hdeg] at hdeg'
  constructor
  · change e ≤ 6
    by_cases hz : z = 0
    · dsimp only [e]
      rw [if_pos hz, Nat.sub_zero]
      by_contra! hr
      have he : r = 7 := by omega
      have hz' : z = 7 := hdeg'.2 he
      omega
    · dsimp only [e]
      rw [if_neg hz]
      omega
  · intro j
    change localX α ^ (if e < j then e + 1 - j else e - j) ∣ _
    rw [shift_derivative, coeff_derivative]
    apply dvd_mul_of_dvd_left _ _
    apply dvd_trans (pow_dvd_pow (localX α) ?_) (h (j + 1))
    change (if e < j then e + 1 - j else e - j) ≤
      (if z < j + 1 then r + 1 - (j + 1) else r - (j + 1))
    by_cases hz : z = 0
    · simp only [e, if_pos hz, Nat.sub_zero, hz, Nat.zero_lt_succ]
      split_ifs <;> omega
    · simp only [e, if_neg hz]
      split_ifs <;> omega

private theorem linear_dvd_of_not_relPrime {G : B k}
    (hp : P ≠ 0) (hP : P.natDegree = 1) (hcP : IsRelPrime P P.derivative)
    (hn : ¬ IsRelPrime P G) : P ∣ G := by
  obtain ⟨D, hDP, hDG, hnu⟩ : ∃ D, D ∣ P ∧ D ∣ G ∧ ¬ IsUnit D := by
    simpa only [IsRelPrime, not_forall, not_imp, exists_prop] using hn
  obtain ⟨Q, hQ⟩ := hDP
  have hneq : D * Q ≠ 0 := hQ ▸ hp
  have hdeg := natDegree_mul (left_ne_zero_of_mul hneq) (right_ne_zero_of_mul hneq)
  rw [← hQ, hP] at hdeg
  have hD0 : D.natDegree ≠ 0 := by
    intro he
    have hder : D ∣ P.derivative := by
      rw [hQ, derivative_mul, derivative_of_natDegree_zero he, zero_mul, zero_add]
      exact dvd_mul_right _ _
    exact hnu (hcP ⟨Q, hQ⟩ hder)
  have hQ0 : Q.natDegree = 0 := by omega
  have hder : Q ∣ P.derivative := by
    rw [hQ, derivative_mul, derivative_of_natDegree_zero hQ0, mul_zero, add_zero]
    exact dvd_mul_left _ _
  have hunit : IsUnit Q := hcP (hQ ▸ dvd_mul_left _ _) hder
  rw [hQ, hunit.mul_right_dvd]
  exact hDG

/-- Translate the jet coordinate to the point, then specialize the physical variable. -/
private def atPoint (α β : k) : B k →+* Polynomial k :=
  (mapRingHom (evalRingHom α)).comp (taylorAlgHom (C β)).toRingHom

private theorem atPoint_coeff (α β : k) (F : B k) (j : ℕ) :
    (atPoint α β F).coeff j = ((shift β F).coeff j).eval α :=
  coeff_map _ _

private theorem atPoint_degree (α β : k) (F : B k) :
    (atPoint α β F).natDegree ≤ F.natDegree := by
  change ((shift β F).map (evalRingHom α)).natDegree ≤ F.natDegree
  exact natDegree_map_le.trans (natDegree_taylor F (C β)).le

private theorem atPoint_derivative (α β : k) (F : B k) :
    atPoint α β F.derivative = (atPoint α β F).derivative := by
  change (shift β F.derivative).map (evalRingHom α) =
    ((shift β F).map (evalRingHom α)).derivative
  rw [shift_derivative, derivative_map]

private theorem atPoint_const_ne_zero (hp : P ≠ 0) (hu : ord α β P = 0) :
    (atPoint α β P).coeff 0 ≠ 0 := by
  intro hzero
  have ht : Touch α β 1 1 P := by
    intro j
    cases j with
    | zero =>
      change localX α ^ 1 ∣ (shift β P).coeff 0
      rw [pow_one]
      exact dvd_iff_isRoot.mpr ((atPoint_coeff α β P 0).symm.trans hzero)
    | succ j =>
      have he : (if 1 < j + 1 then 1 + 1 - (j + 1) else 1 - (j + 1)) = 0 := by
        split <;> omega
      rw [he, pow_zero]
      exact one_dvd _
  have h := (touch_le hp ht).1
  omega

private theorem derivative_divisibility_excludes_miss [CharP k 2130706433]
    (hF : F ≠ 0) (hp : P ≠ 0) (hcF : IsRelPrime F F.derivative)
    (hdeg : F.natDegree = 7) (hP : P.natDegree = 1) (hdvd : P ∣ F.derivative)
    (hu : ord α β P = 0) (hr : 6 ≤ ord α β F)
    (hz : ord α β F = 6 → top α β F < 6) : False := by
  obtain ⟨Q, hQ⟩ := hdvd
  obtain ⟨hderDeg, hderNe⟩ := derivative_degree_seven hdeg
  have hq : Q ≠ 0 := by
    intro he
    rw [hQ, he, mul_zero] at hderNe
    exact hderNe rfl
  have hqdeg : Q.natDegree = 5 := by
    rw [hQ, natDegree_mul hp hq, hP] at hderDeg
    omega
  have hzero (j : ℕ) (hj : j < 7) : (atPoint α β F).coeff j = 0 := by
    have ht := ord_touch (α := α) (β := β) hF j
    have he : 1 ≤ (if top α β F < j then ord α β F + 1 - j else ord α β F - j) := by
      by_cases h6 : ord α β F = 6
      · have hlt := hz h6
        split_ifs <;> omega
      · split_ifs <;> omega
    have hdiv := dvd_trans (pow_dvd_pow (localX α) he) ht
    rw [pow_one] at hdiv
    exact (atPoint_coeff α β F j).trans (dvd_iff_isRoot.mp hdiv)
  have hlead : (atPoint α β F).coeff 7 ≠ 0 := by
    obtain ⟨j, hj, hn⟩ := exists_unit_coeff (α := α) (β := β) hcF
    rw [hdeg] at hj
    rw [atPoint_coeff]
    have he : j = 7 := by
      by_contra! hne
      exact hn ((atPoint_coeff α β F j).symm.trans (hzero j (by omega)))
    simpa only [he] using hn
  have hder6 : (atPoint α β F.derivative).coeff 6 ≠ 0 := by
    rw [atPoint_derivative, coeff_derivative, ← Nat.cast_add_one]
    exact mul_ne_zero hlead seven_ne_zero
  have hder0 : atPoint α β F.derivative ≠ 0 := fun he => hder6 (by rw [he, coeff_zero])
  have htrail : 6 ≤ (atPoint α β F.derivative).natTrailingDegree := by
    apply le_natTrailingDegree hder0
    intro j hj
    rw [atPoint_derivative, coeff_derivative, hzero (j + 1) (by omega), zero_mul]
  have hp0 := atPoint_const_ne_zero hp hu
  have hp' : atPoint α β P ≠ 0 := fun he => hp0 (by rw [he, coeff_zero])
  have hQ' : atPoint α β Q ≠ 0 := by
    intro he
    apply hder0
    rw [hQ, map_mul, he, mul_zero]
  rw [hQ, map_mul, natTrailingDegree_mul hp' hQ', natTrailingDegree_eq_zero.mpr (.inr hp0),
    zero_add] at htrail
  have hle := (natTrailingDegree_le_natDegree (atPoint α β Q)).trans (atPoint_degree α β Q)
  omega

/-- Bound the pair's contact through the derivative, or restrict the high-order points missed
by the linear polynomial. -/
theorem derivative_dichotomy [CharP k 2130706433] {ι : Type} [Fintype ι]
    {pin msg : ι → k} {d c b : ℕ} (hi : Function.Injective pin)
    (hF : F ≠ 0) (hp : P ≠ 0) (hdeg : F.natDegree = 7) (hP : P.natDegree = 1)
    (hcF : IsRelPrime F F.derivative) (hcP : IsRelPrime P P.derivative)
    (hx : Cap d (7 * d + c) F) (hy : Cap d (d + b) P) :
    let r i := ord (pin i) (msg i) F
    let z i := top (pin i) (msg i) F
    let u i := ord (pin i) (msg i) P
    (∑ i, u i * (r i - if z i = 0 then 0 else 1)) ≤ 6 * d + c + 6 * b ∨
      (∀ i, u i = 0 → (r i ≤ 5 ∨ (r i = 6 ∧ 6 ≤ z i))) := by
  let r i := ord (pin i) (msg i) F
  let z i := top (pin i) (msg i) F
  let u i := ord (pin i) (msg i) P
  let e i := r i - if z i = 0 then 0 else 1
  change (∑ i, u i * e i) ≤ 6 * d + c + 6 * b ∨
      (∀ i, u i = 0 → (r i ≤ 5 ∨ (r i = 6 ∧ 6 ≤ z i)))
  by_cases hrel : IsRelPrime P F.derivative
  · left
    obtain ⟨hderDeg, hderNe⟩ := derivative_degree_seven hdeg
    have hcap := cap_derivative hx
    rw [show 7 * d + c - d = 6 * d + c by omega] at hcap
    have hder (i : ι) : e i ≤ 6 ∧ Touch (pin i) (msg i) (e i) (e i) F.derivative :=
      derivative_touch hF hcF hdeg
    have ht := pair (a := u) (b := e) hi hp hderNe hrel hy hcap
      (fun i => (ord_degree (α := pin i) (β := msg i) hp hcP).1)
      (fun i => (hder i).1.trans hderDeg.ge)
      (fun i => touch_relaxed (ord_touch hp)) (fun i => (hder i).2)
    rw [hP, hderDeg] at ht
    omega
  · right
    have hdvd := linear_dvd_of_not_relPrime hp hP hcP hrel
    intro i hui
    by_cases hir : r i ≤ 5
    · exact Or.inl hir
    · right
      by_contra hbad
      exact derivative_divisibility_excludes_miss hF hp hcF hdeg hP hdvd hui
        (show 6 ≤ r i by omega)
        (fun he => lt_of_not_ge (fun hge => hbad ⟨he, hge⟩))

end Aster71.Fibre
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre

open Finset Contact
open scoped Classical

local notation "Coord" => Fin 4
local notation "cc" => MvPolynomial.C (σ := Coord)

variable {k : Type} [Field k] {F : Form k}

/-- Retain the order-zero jet variable and set the remaining jets to zero. -/
def lower : Form k →+* B k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)

@[simp] theorem lower_C (c : Polynomial k) : lower (cc c) = Polynomial.C c :=
  MvPolynomial.eval₂Hom_C ..

@[simp] theorem lower_X (i : Coord) :
    lower (MvPolynomial.X i : Form k) = if i = 0 then Polynomial.X else 0 :=
  MvPolynomial.eval₂Hom_X' ..

theorem lower_coeff (F : Form k) (j : ℕ) :
    (lower F).coeff j = F.coeff (Finsupp.single 0 j) := by
  induction F using MvPolynomial.induction_on generalizing j with
  | C c =>
    cases j with
    | zero => simp [MvPolynomial.coeff_C]
    | succ j =>
      have h : (0 : Shape) ≠ Finsupp.single 0 (j + 1) := by
        intro he
        have he' := congrArg (fun x : Shape => x 0) he
        simpa using he'
      simp only [lower_C, Polynomial.coeff_C, MvPolynomial.coeff_C, Nat.succ_ne_zero,
        if_false, h]
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, lower_X]
    by_cases hi : i = 0
    · subst i
      rw [if_pos rfl]
      cases j with
      | zero => simp [MvPolynomial.coeff_mul_X']
      | succ j =>
        rw [Polynomial.coeff_mul_X, hP, Finsupp.single_add, MvPolynomial.coeff_mul_X]
    · simp [hi, MvPolynomial.coeff_mul_X', Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hi]

private theorem shape_zero {x : Shape} (hi : Raw.index F ≤ 0) (hx : x ∈ F.support) :
    x = Finsupp.single 0 (x 0) := by
  have ho : Contact.ord x ≤ 0 := (Finset.le_sup (f := Contact.ord) hx).trans hi
  rw [ord_eq] at ho
  ext i
  fin_cases i
  · simp
  · simpa using (show x 1 = 0 by omega)
  · simpa using (show x 2 = 0 by omega)
  · simpa using (show x 3 = 0 by omega)

private theorem var_zero (hi : Raw.index F ≤ 0) {i : Coord} (h : i ∈ F.vars) : i = 0 := by
  obtain ⟨x, hx, hix⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp h
  by_contra hne
  rw [shape_zero hi hx, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hix
  exact hix rfl

theorem lower_ne (hn : F ≠ 0) (hi : Raw.index F ≤ 0) : lower F ≠ 0 := by
  obtain ⟨x, hx⟩ := MvPolynomial.support_nonempty.mpr hn
  intro h
  apply (MvPolynomial.mem_support_iff.mp hx)
  rw [shape_zero hi hx, ← lower_coeff, h, Polynomial.coeff_zero]

theorem lower_natDegree (hi : Raw.index F ≤ 0) : (lower F).natDegree = F.totalDegree := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [lower_coeff]
    by_contra hn
    have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
    simp at h
    omega
  · apply Finset.sup_le_iff.mpr
    intro x hx
    rw [shape_zero hi hx]
    simp only [Finsupp.sum_single_index, Pi.zero_apply]
    exact Polynomial.le_natDegree_of_ne_zero (by
      rw [lower_coeff, ← shape_zero hi hx]
      exact MvPolynomial.mem_support_iff.mp hx)

theorem lower_cap (hi : Raw.index F ≤ 0) (d : ℕ) : Cap d (Raw.altitude d F) (lower F) := by
  intro j hj
  rw [lower_coeff] at hj ⊢
  have h := Raw.ceiling d F _ (MvPolynomial.mem_support_iff.mpr hj)
  simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum] using h

theorem lower_eval (hi : Raw.index F ≤ 0) (P : Polynomial k) :
    MvPolynomial.eval (state P) F = (lower F).eval P := by
  change MvPolynomial.eval (state P) F = ((Polynomial.evalRingHom P).comp lower) F
  apply MvPolynomial.hom_congr_vars _ _ rfl
  · apply RingHom.ext
    intro c
    simp
  · intro i hi' _
    rw [var_zero hi hi']
    simp [state]

private theorem lower_tube {α β : k} (hi : Raw.index F ≤ 0) :
    lower (tube α β F) = (shift β (lower F)).comp (Polynomial.C (localX α) * Polynomial.X) := by
  rw [shift, Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  let q : B k := Polynomial.C (localX α) * Polynomial.X + Polynomial.C (Polynomial.C β)
  change (lower.comp (tube α β).toRingHom) F = ((Polynomial.compRingHom q).comp lower) F
  apply MvPolynomial.hom_congr_vars _ _ rfl
  · apply RingHom.ext
    intro c
    simp [tube_C, q]
  · intro i hi' _
    rw [var_zero hi hi']
    simp [tube_X, lead, lineX, q, add_comm]

private theorem lower_tube_coeff_dvd {α β : k} {a : ℕ} (hi : Raw.index F ≤ 0)
    (h : lineX α ^ a ∣ tube α β F) (j : ℕ) :
    localX α ^ (a - j) ∣ (shift β (lower F)).coeff j := by
  by_cases hj : j ≤ a
  · obtain ⟨Q, hQ⟩ := map_dvd lower h
    rw [map_pow, lineX, lower_C, lower_tube hi] at hQ
    have hcoeff := congrArg (fun p : B k => p.coeff j) hQ
    change (Polynomial.comp _ _).coeff j = _ at hcoeff
    rw [Polynomial.comp_C_mul_X_coeff, ← Polynomial.C_pow, Polynomial.coeff_C_mul] at hcoeff
    have hd : localX α ^ a ∣ localX α ^ j * (shift β (lower F)).coeff j :=
      ⟨Q.coeff j, by simpa [mul_comm] using hcoeff⟩
    have hp : localX α ^ j * localX α ^ (a - j) ∣
        localX α ^ j * (shift β (lower F)).coeff j := by
      rwa [← pow_add, Nat.add_sub_of_le hj]
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))).mp hp
  simp [show a - j = 0 by omega]

private theorem lower_pderiv (F : Form k) :
    lower (MvPolynomial.pderiv 0 F) = Polynomial.derivative (lower F) := by
  ext j
  rw [lower_coeff, MvPolynomial.coeff_pderiv, Polynomial.coeff_derivative, lower_coeff,
    Finsupp.single_add, Finsupp.single_eq_same]

private theorem iter_index_zero (i : ℕ) (hi : Raw.index F ≤ 0) :
    Raw.index (Triple.iter 0 i F) ≤ 0 := by
  induction i with
  | zero => exact hi
  | succ i ih =>
    rw [Triple.iter_more]
    exact Triple.index_lo 0 ih

private theorem shift_lower_iter (β : k) (n : ℕ) (F : Form k) :
    shift β (lower (Triple.iter 0 n F)) = Polynomial.derivative^[n] (shift β (lower F)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Triple.iter_more, lower_pderiv, Function.iterate_succ_apply', ← ih]
    exact Polynomial.taylor_derivative (Polynomial.C β) (lower (Triple.iter 0 n F))

private theorem descFactorial_unit [CharP k 2130706433] {j n : ℕ} (hn : n ≤ j) (hj : j ≤ 12) :
    IsUnit (j.descFactorial n : Polynomial k) := by
  have hp : 0 < j.descFactorial n := Nat.descFactorial_pos.mpr hn
  have hl : j.descFactorial n ≤ j.factorial := by
    calc
      _ ≤ (j - n).factorial * j.descFactorial n :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = _ := Nat.factorial_mul_descFactorial hn
  have hb := (hl.trans (Nat.factorial_le hj)).trans_lt
    (show (12 : ℕ).factorial < 2130706433 by decide)
  have hne : (j.descFactorial n : k) ≠ 0 :=
    (CharP.cast_eq_zero_iff k 2130706433 _).not.mpr (Nat.not_dvd_of_pos_of_lt hp hb)
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hne).map (Polynomial.C : k →+* Polynomial k)

/-- Translate the two tube divisibilities into coefficient orders in the single jet variable. -/
theorem lower_touch [CharP k 2130706433] {α β : k} {a z : ℕ}
    (hi : Raw.index F ≤ 0) (hd : F.totalDegree ≤ 12) (hz : z ≤ a)
    (h1 : lineX α ^ a ∣ tube α β F)
    (h2 : lineX α ^ (a - z) ∣ tube α β (Triple.iter 0 (z + 1) F)) :
    Touch α β a z (lower F) := by
  intro j
  by_cases hj : z < j
  · rw [if_pos hj]
    by_cases hdeg : j ≤ 12
    · have h := lower_tube_coeff_dvd (iter_index_zero (z + 1) hi) h2 (j - (z + 1))
      rw [shift_lower_iter, Polynomial.coeff_iterate_derivative,
        Nat.sub_add_cancel (show z + 1 ≤ j by omega),
        show a - z - (j - (z + 1)) = a + 1 - j by omega, nsmul_eq_mul] at h
      exact (descFactorial_unit (show z + 1 ≤ j by omega) hdeg).dvd_mul_left.mp h
    · have h := lower_natDegree hi
      have hdeg' : (shift β (lower F)).natDegree < j := by
        change (Polynomial.taylor (Polynomial.C β) (lower F)).natDegree < j
        rw [Polynomial.natDegree_taylor, h]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg']
      exact dvd_zero _
  · rw [if_neg hj]
    exact lower_tube_coeff_dvd hi h1 j

end Aster71.Fibre
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset Polynomial
open scoped Classical

variable {ι : Type} [Fintype ι]




variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}


open Contact

def Peaks (a p : ℕ) (pin msg : ι → k) (μ : ι → ℕ) (A : B k) : Prop :=
  ∀ i, Touch (pin i) (msg i) (min (μ i) (a+2) - 2) p A

theorem makePeaks [CharP k 2130706433] {G : Form k} {a p : ℕ} {μ : ι → ℕ}
    (hi : Raw.index G ≤ 0) (hd : G.totalDegree ≤ 12)
    (h1 : ∀ i, lineX (pin i) ^ (μ i - 2) ∣ tube (pin i) (msg i) G)
    (h2 : ∀ i, lineX (pin i) ^ (min (μ i) (a+2) - (p+2)) ∣
      tube (pin i) (msg i) (Triple.iter 0 (p+1) G)) :
    Peaks a p pin msg μ (lower G) := by
  intro i
  let b := min (μ i) (a+2)-2
  have hA : lineX (pin i) ^ b ∣ tube (pin i) (msg i) G :=
    (pow_dvd_pow _ (show b ≤ μ i-2 by unfold b; omega)).trans (h1 i)
  by_cases hp : p ≤ b
  · exact lower_touch hi hd hp hA (by convert h2 i using 2; omega)
  · have h : Touch (pin i) (msg i) b b (lower G) :=
      lower_touch hi hd le_rfl hA (by simp)
    change Touch _ _ b p _
    intro j
    refine (pow_dvd_pow _ ?_).trans (h j)
    split_ifs <;> omega

variable {a p : ℕ} {μ : ι → ℕ}

theorem Model.localGap (M : Model d n L pin msg t A) (ha : A ≠ 0)
    (hp : Peaks a p pin msg μ A) (i : ι) :
    gap a p (dot M.e (M.r i)) (dot M.e (M.z i)) ≤ M.v i + (a+2-μ i) := by
  obtain ⟨h,h'⟩ := touch_le ha (hp i)
  rw [M.orders] at h h'
  have htop := M.tops i
  unfold gap
  split_ifs <;> omega

theorem Model.credit (M : Model d n L pin msg t A) (ha : A ≠ 0)
    (hp : Peaks a p pin msg μ A) :
    Credit d a p M.e M.m M.c M.r M.z ((∑ i, (a+2-μ i)) + L) := by
  have h := sum_le_sum (s := univ) fun i _ => M.localGap ha hp i
  rw [sum_add_distrib] at h
  have hL := M.height
  unfold Credit Charge
  omega

theorem Model.special [CharP k 2130706433] (M : Model d n L pin msg t A)
    (hi : Function.Injective pin) (hm : M.m.a = 7) (hn : M.m.b = 1) :
    (∑ i, (M.r i).b * ((M.r i).a - if (M.z i).a = 0 then 0 else 1)) ≤
        6*d + M.c.a + 6*M.c.b ∨
    (∀ i, (M.r i).b = 0 → ((M.r i).a ≤ 5 ∨ ((M.r i).a = 6 ∧ 6 ≤ (M.z i).a))) := by
  rw [M.degs] at hm hn
  simp only [V.map] at hm hn
  have hh := excess_cap d (M.nz M.e.a)
  have hk := excess_cap d (M.nz M.e.b)
  rw [hm] at hh
  rw [hn,one_mul] at hk
  simp only [M.vals,M.peaks,M.extras,V.map]
  exact derivative_dichotomy (msg := msg) hi (M.nz _) (M.nz _) hm hn
    (M.rel _) (M.rel _) hh hk

private theorem special_local {r z u y : ℕ} (h : valid 7 r z) (k : valid 1 u y) :
    4 ≤ 4 * gap 7 3 (r + 3*u) (z + 3*y) + u*(r - if z = 0 then 0 else 1) := by
  unfold valid at *
  rcases Nat.eq_zero_or_pos u with hu|hu
  · simp only [hu,zero_mul,mul_zero,add_zero,gap]
    split_ifs <;> omega
  · have h1 : u = 1 := by omega
    simp only [h1,one_mul,mul_one,gap]
    split_ifs <;> omega

private theorem special_local' {r z u y t : ℕ} (k : valid 1 u y)
    (h : u=0 → (r≤5 ∨ (r=6 ∧ 6≤z))) (ht : t=0 ∨ t=1) :
    2*t ≤ gap 7 3 (r+3*u) (z+3*y) + 2*(t*u) := by
  unfold valid at k
  rcases ht with rfl|rfl <;> simp only [zero_mul,one_mul,gap] <;> split_ifs <;> omega

theorem irregular_credit [CharP k 2130706433] {h Q : ℕ} (hh : h ≤ 1007)
    (M : Model (131071+h) n L pin msg t A) (hi : Function.Injective pin)
    (hw : Credit (131071+h) 7 3 M.e M.m M.c M.r M.z Q)
    (hx : irregular (M.e,M.m) = true) : 1646000 ≤ Q + 9*(1007-h) := by
  simp only [irregular,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hm⟩,hn⟩ := hx
  simp only [Credit,Charge,dot,ha,hb,hc,hd,hm,hn,zero_mul,one_mul,add_zero] at hw
  have h1 (i : ι) : valid 7 (M.r i).a (M.z i).a := hm ▸ M.totals.sa.1 i
  have h2 (i : ι) : valid 1 (M.r i).b (M.z i).b := hn ▸ M.totals.sb.1 i
  rcases M.special hi hm hn with h3|h3
  · have hl := sum_le_sum (s := univ) (fun i _ => special_local (h1 i) (h2 i))
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hl
    have hv : Fintype.card ι = 262144 := by
      have h0 : (∑ i, (1-t i)) + (∑ i, t i) = ∑ _ : ι, 1 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (by rcases M.totals.bits i with he|he <;> omega))
      rw [M.totals.on,M.totals.off,sum_const,card_univ,smul_eq_mul,mul_one] at h0
      omega
    rw [hv] at hl
    omega
  · have hl := sum_le_sum (s := univ) (fun i _ => special_local' (h2 i) (h3 i) (M.totals.bits i))
    rw [← mul_sum,M.totals.on,sum_add_distrib,← mul_sum] at hl
    have hz := M.totals.sb.2.1
    simp only [hn,one_mul] at hz
    omega

end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger

theorem fibreDegree (H : Form k) :
    (pd 3 (pd 3 H)).totalDegree ≤ H.totalDegree - 2 := by
  have h (P : Form k) : (pd 3 P).totalDegree ≤ P.totalDegree-1 := by
    simpa only [weightedTotalDegree_one,Pi.one_apply] using
      (weightedTotalDegree_pderiv_le_sub (1 : Coord → ℕ) 3 P)
  have h1 := h H
  have h2 := h (pd 3 H)
  omega

theorem fibreNe (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) :
    Fibre.lower (pd 3 (pd 3 H)) ≠ 0 :=
  lower_ne (twice_ne ht) (index_lo 3 (index_lo 3 hu.le))

theorem fibrePeaks {p : ℕ} (hu : Raw.index H=6) (hb : H.totalDegree ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (h2 : ∀ i, lineX (grid ρ i) ^ (min (μ i) (a+2) - (p+2)) ∣
      tube (grid ρ i) (word ρ fam i) (iter 0 (p+1) (pd 3 (pd 3 H)))) :
    Peaks a p (grid ρ) (word ρ fam) μ (Fibre.lower (pd 3 (pd 3 H))) := by
  apply makePeaks (index_lo 3 (index_lo 3 hu.le)) ((fibreDegree H).trans (by omega)) _ h2
  intro i
  simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)

theorem Trace.fibreModel (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hn : n ≤ 12) (hb : H.totalDegree ≤ n+2) :
    ∃ t, Nonempty (Ledger.Model (131071+D.natDegree) n (altitude (131071+D.natDegree) H)
      (grid ρ) (word ρ fam) t (Fibre.lower (pd 3 (pd 3 H)))) := by
  let G := pd 3 (pd 3 H)
  let d := 131071 + D.natDegree
  have hnG : G ≠ 0 := twice_ne ht
  have hi : Raw.index G ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ G := by
    intro h
    have := Raw.index_factor hnG h
    omega
  have hb' : G.totalDegree ≤ n := (fibreDegree H).trans (by omega)
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) G ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb'.trans (by omega : n≤247),hi.trans (by decide : 0≤106)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hhit⟩ := chosen ρ fam hz
  let t := fun i => if i ∈ J then (1 : ℕ) else 0
  have hsum : (∑ i, t i) = 178344 := by
    unfold t
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_one]
  have hsum' : (∑ i, (1-t i)) = 83800 := by
    have h : (∑ i, (1-t i)) + ∑ i, t i = 262144 := by
      rw [←sum_add_distrib]
      have h1 (i) : 1-t i + t i = 1 := by unfold t; split <;> decide
      simp [h1,IRSProfile.card_index]
    omega
  have hh' := twice_height hnG d
  rw [lower_eval hi] at hne
  refine ⟨t,Ledger.model (grid_inj ρ) hn (fibreNe hu ht) ?_ ?_ ?_
    (fun i => by unfold t;split <;> simp) hsum hsum'
    ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne ?_⟩
  · rw [lower_natDegree hi]
    exact hb'
  · intro j hj
    exact (lower_cap hi d _ hj).trans (Nat.le_sub_of_add_le hh')
  · exact le_trans (Nat.le_add_left _ _) hh'
  · intro i hi'
    apply hhit
    simpa [t] using hi'

end Aster71.Swell
end
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Aster71.Fibre.Ledger

-- Low nibble gives the width of each subsequent coefficient in bits.
private def unpackFibreElevenTable (n : ℕ) : Dual :=
  let b := n % 16
  let u := fun i : ℕ => (n >>> (4+i*b)) % (1 <<< b)
  ⟨u 0,u 1,u 2,u 3,⟨u 4,u 5,u 6,u 7⟩,⟨u 8,u 9,u 10,u 11⟩,⟨u 12,u 13,u 14,u 15,u 16,u 17⟩⟩

def ratesWideEleven : List Rate := [
  ⟨1664381, 9, 1830974, 10⟩]

def tableWideEleven : List Dual := [
  0x88104,0x187104,0x1000008f883,0x208000000b483,0x20100100000088204,0x201000080d083,0x408000040b083,0x408000080ac83,
  0x100000aa204,0x102000100200a8204,0x608000000fc93,0x10002000001944805,0x100100000ff404,0x10d013,0x401000040b083,0x4000000808813,
  0x3000a000000deca15,0x18f083,0x80088813,0x1000018f083,0x1000020ec83,0x1000028e883,0x30c013,0x186104,
  0x1000000d883,0x1000080d083,0x4080000009013,0x4080000009083,0x20001010000009650c56,0x300000110200ca214,0x10004100000c60825,0x10d083,
  0xa08000000fc93,0x100100010a8204,0x1000008b013,0x1000010d083,0x1000018cc83,0x1000020c883,0x100000ffca05,0x8000000100000008d186017,
  0x100610000000000948805,0x2080000009083,0x10001c2000000cb21866,0x4100000948815,0x100180f48815,0x10010000088204,0x10000009013,0x1000008b083,
  0x1000010ac83,0x1000000a281816,0x60000001000000081006017,0x2100000000cc304,0x200007030000000b97060d7,0x1000480a161816,0x10000009013,0x10000009083,
  0x1000000c302016,0x60000001000000089107017,0xc100000e70855,0x3000001000540f272c16,0x1c0000000100000000808004218,0x1000000db62816,0xb000000020000000086861f028,0x50000001000090086c46837,
  0x1000000eba3016,0x1a000000005000000000a3518980f9,0x1000000f3c3816,0x1000000f3c3836,0x286104,0x1000008d483,0x704100000000cc214,0x200100010a8204,
  0x1000010d083,0x2000010d083,0x2000018cc83,0x1000020a413,0x10000aa024,0x100010020a8204,0x20000009013,0x10000108813,
  0x10000ee214,0x40000020002408171c06,0x200000e70a25,0x385104,0x2000008b083,0x3000008b083,0x20000108813,0x1000b483,
  0x300000948815,0x3f013,0x30000088c13,0x1001ac83,0x484104,0x583104,0x682104,0x781104,
  0x7e013].map unpackFibreElevenTable

theorem checkWideEleven : checkList 7 8 3 4 ratesWideEleven (shapes 9) tableWideEleven = true := by decide +kernel

end Aster71.Fibre.Ledger
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Aster71.Fibre.Ledger

-- Low nibble gives the width of each subsequent coefficient in bits.
private def unpackFibreTables (n : ℕ) : Dual :=
  let b := n % 16
  let u := fun i : ℕ => (n >>> (4+i*b)) % (1 <<< b)
  ⟨u 0,u 1,u 2,u 3,⟨u 4,u 5,u 6,u 7⟩,⟨u 8,u 9,u 10,u 11⟩,⟨u 12,u 13,u 14,u 15,u 16,u 17⟩⟩

def ratesHigh : List Rate := [
  ⟨1671937, 9, 1782930, 10⟩]

def tableHigh : List Dual := [
  0x88104,0x187104,0x1000008f883,0x201000040b013,0x19200000000b503,0x200403000000ee404,0x4080000009013,0x208000080ac83,
  0x201000100c883,0x200000100a483,0x100100000aa114,0x301100000000bb214,0x3808000020000008c4245,0x440010e12,0x3000140000000eba2456,0x103000100300b8214,
  0x100100000ee314,0x1000010f483,0x4080000009083,0x4000000808813,0x2000000c08413,0x80009083,0x100200000cc224,0x1000010d013,
  0x800010e12,0x80088813,0x1000018cc13,0x28e883,0x1000028e883,0x1000030e483,0x30c013,0x186104,
  0x1000000d883,0x30100000000088114,0x2004201c0000000e70c45,0x4080000009013,0x30100000030085114,0x20100000050083114,0x30004000000e70445,0x208008000d893,
  0x100400004101800828435,0x10004100000b58445,0x700003000000000a95078d7,0x1000008d483,0x603100000000ee404,0x808000040d493,0x210030e8214,0x1000008b013,
  0x510000aa044,0x1000010ac13,0x1001e0990415,0x1000020c883,0x28a013,0x100000ffca05,0x8000000100000008b145827,0x3401000000010000008610c66,
  0x7802c1000001000000eba08f6,0x408000080d093,0x3000048200000008d1820e7,0x300a00006100000f78e45,0x4100000840435,0x1000000b483,0xa00400000100000d68865,0x61000c0b28435,
  0x10000009013,0x10000088c13,0x100300e10435,0x208013,0x1000000a281816,0x70000001000000089105837,0x3c00c00000010000008201066,0x5001400000010000008a208a6,
  0x10000000088114,0x1420000009a61c76,0x1400000010000000f1e0c037,0xe100000948455,0x10000009013,0x10000088c13,0x208013,0x1000000bef1c26,
  0x110000000300000000c0c023098,0x740040000000030000000d5a8d097,0xc00001010000000e5c890f7,0x190000000200000000a9a925068,0x1c00000010000000fdf81237,0xcc12,0x1000000d342036,0x5000001000000fbe3436,
  0xb030000000ad587137,0xa0000001000000091208057,0x10000000100000009d381197,0x1000000e382836,0x1a0000000050000000009e4f084199,0x33000000005000000000b6db4a2269,0x1000000eba3036,0x16000000005000000000924907c239,
  0x1000000eba3056,0x1000000eba3076,0x286104,0x2000008d483,0x840000f12,0x840000f42,0x30008000000948815,0x2000008b013,
  0x400a12,0x1000018cc83,0x1000020c883,0x2000020c883,0x1000028c483,0x200000840225,0x10000009083,0x11000b493,
  0x20000009013,0x10000108813,0x208013,0x200000b58245,0x200160b2c625,0x100000020000009a608b6,0x200000d68645,0x200000d68475,
  0x385104,0x2000008b083,0x2000010ac83,0x20000108813,0x2000018a883,0x10009013,0x10000a12,0x1000d893,
  0x3f013,0x30000088c13,0x20000108813,0x1001ac83,0x4ec13,0x3000d823,0x5e813,0x682104,
  0x781104,0x7e013,0x7e013].map unpackFibreTables

theorem checkHigh : checkList 7 8 3 6 ratesHigh (shapes 10) tableHigh = true := by decide +kernel

def ratesMid : List Rate := [
  ⟨1660937, 9, 1804930, 10⟩,
  ⟨1640937, 9, 1811730, 10⟩]

def tableMid : List Dual := [
  0x88104,0x187104,0x1000008f883,0x208000000b483,0x4200000000111196204,0x20100100000088204,0x201000080d083,0x408000040b083,
  0x408000080ac83,0x1008013,0x100000aa204,0x102000100200a8204,0x1c00c10000800090008171426,0x4080000009083,0x10002000001944805,0x480064000000032000016c000081aa064119,
  0x100100000ff404,0x10d013,0x401000040b083,0x5c0006400000000000000880000863a864119,0x2000000c08413,0x3000a000000deca15,0x100200000cc224,0x18f083,
  0x800010e12,0x80088813,0x1000018f083,0x1000020ec83,0x1000028e883,0x30c013,0x30c013,0x186104,
  0x1000000d883,0x1000080d083,0x280400100100000b58835,0x4080000009013,0x4080000009083,0x1008013,0x210000ee214,0x1d8002000000003211000880000863a864119,
  0x18018000010100800089a1836,0x10004100000c60825,0x4200000a50835,0x10d083,0xa08000000fc93,0xa70032000000000000220000fbd932118,0x100100010a8204,0x1000008b013,
  0x510000aa044,0x1000010d083,0x1000018cc83,0x1000020c883,0x28a013,0x100000ffca05,0x8000000100000008d186017,0x100610000000000948805,
  0x2080000009083,0x4080000009083,0x10001c2000000cb21866,0x160090000007820000000b970b067,0x4100000948815,0x100180f48815,0x900400000100000c60845,0x10010000088204,
  0x10000009013,0x1000008b083,0x1000010ac83,0x208013,0x1000000a281816,0x60000001000000081006017,0x2100000000cc304,0x408000000b493,
  0x200007030000000b97060d7,0x142000000aaa2c36,0x1000480a161816,0x520000008b822000000000009cd39896066b,0x10000009013,0x10000009083,0x208013,0x1000000c302016,
  0x60000001000000089107017,0x25130000000200000000f8f844068,0xc100000e70855,0x3000001000540f272c16,0x1c0000000100000000808004218,0x10000009083,0x1000000db62816,0xb000000020000000086861f028,
  0xc100000e70875,0x50000001000090086c46837,0x1000000010000000a1402177,0x1000000eba3016,0x1a000000005000000000a3518980f9,0x33000000005000000000bbddcb61c9,0x1000000f3c3816,0x16000000005000000000974b890199,
  0x1000000f3c3836,0x1000000f3c3856,0x286104,0x1000008d483,0x704100000000cc214,0x4080000408c83,0x200100010a8204,0x1000010d083,
  0x2000c000000840815,0x2000010d083,0x2000018cc83,0x1000020a413,0x28a013,0x10000aa024,0x100010020a8204,0x11000d903,
  0x20000009013,0x75000000000000004400863a864119,0x320000000000000150008619064119,0x10000ee214,0x40000020002408171c06,0x90000100000b58455,0x200000e70a25,0x200000e70855,
  0x385104,0x2000008b083,0x3000008b083,0x20000108813,0x10000188413,0x1000b483,0x10000a12,0x300000948815,
  0x3f013,0x30000088c13,0x20000108813,0x1001ac83,0x484104,0x3000d823,0x583104,0x682104,
  0x781104,0x7e013,0x7e013].map unpackFibreTables

theorem checkMid : checkList 7 8 3 4 ratesMid (shapes 10) tableMid = true := by decide +kernel

def ratesFine : List Rate := [
  ⟨1636937, 9, 1815930, 10⟩,
  ⟨1630937, 9, 1818430, 10⟩]

def tableFine : List Dual := [
  0x88104,0x187104,0x1000008f883,0x208000000b483,0x4200000000111196204,0x20100100000088204,0x201000080d083,0x408000040b083,
  0x408000080ac83,0x1008013,0x100000aa204,0x102000100200a8204,0x608000000fc93,0x4080000009083,0x10002000001944805,0x102000100300b8214,
  0x100100000ff404,0x10d013,0x6080000009013,0x4000000808813,0x2000000c08413,0x3000a000000deca15,0x100200000cc224,0x1000010d013,
  0x800010e12,0x80088813,0x1000018f083,0x1000020ec83,0x1000028e883,0x30c013,0x30c013,0x186104,
  0x1000000d883,0x1000080d083,0x280400100100000b58835,0x4080000009013,0x4080000009083,0x1008013,0x20001010000009650c56,0x300000110200ca214,
  0x602000010000ee234,0x10004100000c60825,0x400003000000000912060d7,0x10d083,0xa08000000fc93,0x400020d12,0x100100010a8204,0x1000008b013,
  0x510000aa044,0x1000010d083,0x1000018cc83,0x1000020c883,0x28a013,0x100000ffca05,0x8000000100000008d186017,0x100610000000000948805,
  0x2080000009083,0x4080000009083,0x300003820000000850830a7,0x100400008101c00cc8835,0x4100000948815,0x100180f48815,0x900400000100000c60845,0x10010000088204,
  0x10000009013,0x1000008b083,0x1000010ac83,0x208013,0x1000000a281816,0x60000001000000081006017,0x2100000000cc304,0x408000000b493,
  0x200007030000000b97060d7,0x142000000aaa2c36,0x1000480a161816,0xe100000a50835,0x10000009013,0x10000009083,0x208013,0x1000000c302016,
  0x60000001000000089107017,0x25130000000200000000f8f844068,0xc100000e70855,0x3000001000540f272c16,0x1c0000000100000000808004218,0x10000009083,0x1000000db62816,0xb000000020000000086861f028,
  0xc100000e70875,0x50000001000090086c46837,0x1000000010000000a1402177,0x1000000eba3016,0x1a000000005000000000a3518980f9,0x1000000f3c3816,0x16000000005000000000974b890199,0x1000000f3c3836,
  0x1000000f3c3856,0x286104,0x1000008d483,0x704100000000cc214,0x4080000408c83,0x200100010a8204,0x2000008b013,0x2000c000000840815,
  0x2000010d083,0x2000018cc83,0x1000020a413,0x28a013,0x10000aa024,0x100010020a8204,0x11000d903,0x20000009013,
  0x10000108813,0x208013,0x10000ee214,0x40000020002408171c06,0x90000100000b58455,0x200000e70a25,0x200000e70855,0x385104,
  0x30000009013,0x3000008b083,0x20000108813,0x10000188413,0x1000b483,0x10000a12,0x300000948815,0x3f013,
  0x30000088c13,0x20000108813,0x1001ac83,0x484104,0x3000d823,0x583104,0x682104,0x781104,
  0x7e013,0x7e013].map unpackFibreTables

theorem checkFine : checkList 7 8 3 4 ratesFine regularShapes tableFine = true := by decide +kernel

def ratesLow : List Rate := [
  ⟨1626847, 9, 1839706, 10⟩]

def tableLow : List Dual := [
  0x88104,0x187104,0x1000000d813,0x408000000d883,0x19040000249f023,0x280200180000000c60465,0x408000040d483,0x408000080d083,
  0x200000100a413,0x140a013,0x100100000cc204,0x300100000000aa204,0x380410000000000948805,0x440010e12,0x100100000ff304,0x2800007000018000000009d389037,
  0x10002000000840805,0x1000008f883,0x608000000b483,0x4000000808813,0x2000000c08413,0x100100020c8204,0x20006000000948445,0x1000010f483,
  0x800010e12,0x80088813,0x1000018f083,0x1000020ec83,0x1000028e883,0x30c013,0x30c013,0xd813,
  0x1000000d813,0x300610000000000ad4615,0x280400100100000b58835,0x408000000b483,0x408000040b083,0x1008013,0x30000800000008201026,0x2800830000000000009242006,
  0x300410000000000840805,0x50000200000000085086037,0x400003030000000a9509077,0x1000000d883,0x500610000000000948805,0x400020d12,0x100100010a8204,0x1000008d483,
  0x510000aa044,0x1000010d083,0x1000018cc83,0x30c013,0x30c013,0xd883,0x70000001000000085081897,0x302100000000ee214,
  0x480a10000000000d68a15,0x4080000009083,0xb0000070100000000868615068,0x301100000000cc304,0x100100000ff314,0x1000000d883,0x940140000002000000cf32466,0x20002000060a38805,
  0x1000008d483,0x1000010d083,0x1000018cc83,0x28a013,0x1000000aaa1816,0x5000001000000f3c1086,0x1001430000000000008611436,0x6001c0000001000000cf32c36,
  0x1000000e0300000000eaea2a0b8,0x400005030000000e5c8d077,0x1100000010000000fffcb817,0x14100000d68865,0x1000000b483,0x1000008b083,0x208013,0x1000000cb22016,
  0xd0000000300000000b4b40f198,0x4a00090000000004000000009a9a1d108,0x120000030050000000009d4e87c139,0xb00000010000000bd789817,0x1e0000000100000000aaaa26018,0x10000009083,0x1000000e382816,0x4000001000000f3c1896,
  0x2000181000000cb22856,0x1a0000000300000000f6f638038,0x1100000010000000d3a4c837,0x1000000f3c3016,0x12000000005000000000904803c359,0x70000001000000091208837,0x1000000fbe3816,0x3000001000000db618c6,
  0x1000000fbe3836,0x1000000fbe3856,0x1f813,0x2000000d883,0x840000f12,0x400020d12,0x200100010a8204,0x2000008d483,
  0x400a12,0x2000010d083,0x2000018cc83,0x1000028c413,0x30c013,0x200000948415,0x300000001ca204,0x10010001196204,
  0x2000000b483,0x10000108813,0x208013,0x200000d68815,0xd000003000000e792c36,0x1000009cc83,0x200000f78c15,0x200000f78c35,
  0x286104,0x3000008d483,0x3000010d083,0x2000018a813,0x1000020a413,0x10003e8204,0x10000a12,0x1000d823,
  0x385104,0x30000088c13,0x20000108813,0x10005e4204,0x484104,0x3000d823,0x583104,0x682104,
  0x781104,0x7e013,0x7e013].map unpackFibreTables

theorem checkLow : checkList 7 8 1 2 ratesLow (shapes 10) tableLow = true := by decide +kernel

end Aster71.Fibre.Ledger
end
