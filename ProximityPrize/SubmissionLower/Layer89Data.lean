import ProximityPrize.SubmissionLower.Layer89Raw
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}

structure Point where
  b:ℕ
  j:ℕ
  u:ℕ

structure Probe where
  dir:Point
  x:ℕ
  y:ℕ
  ends:List ℕ

abbrev charge (b:P1_7.Bank) (q:ℕ) (g:Point):Request :=
  ⟨b,q-1,g.b,g.j,128495*g.b,g.u⟩

abbrev ceiling (t:Shape) (q h:ℕ):ℕ:=cutoffCount t agreement h (q-1)

structure Bank where
  base:P1_7.Bank
  side:ℕ

abbrev Bank.shape (u:Bank):Shape:=u.base.shape

abbrev Bank.value (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L) : Jet→Prop :=
  band Crt word u.shape (ceiling u.shape q h) u.side

abbrev Bank.push (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L):Jet→Prop:=
  Force Crt word u.shape (ceiling u.shape q h) u.side

def Bank.Fit (u:Bank) (q:ℕ):Prop :=
  u.shape.J<128496 ∧ u.shape.U<K1.p ∧ q≤u.shape.J ∧
  2*(q-1)≤u.shape.B ∧ WidthGuard u.base agreement 2401 (q-1)

instance (u:Bank) (q:ℕ):Decidable (u.Fit q):=by unfold Bank.Fit WidthGuard;infer_instance

def fits (u:Bank) (q:ℕ) (p:Probe):Prop :=
  p.x≤p.y ∧ p.y≤u.side ∧ p.y≤u.shape.U ∧ Tail (charge u.base q p.dir) ∧
    Oct86.test (charge u.base q p.dir) p.x p.y 2575 2401 p.ends=true

instance (u:Bank) (q:ℕ) (p:Probe):Decidable (fits u q p):=by unfold fits;infer_instance

def Above (x y:Point):Prop:=x.b≤y.b∧x.j≤y.j∧x.u≤y.u
instance (x y:Point):Decidable (Above x y):=by unfold Above;infer_instance

def grade (P:Jet):Point:=⟨jetDegree P,P.natDegree,seedDegree P⟩

theorem grade_mul (p:P≠0) (q:Q≠0):grade (P*Q)=
    ⟨jetDegree P+jetDegree Q,P.natDegree+Q.natDegree,seedDegree P+seedDegree Q⟩:=by
  simp only [grade,K1_14_2_2_2_1.jetDegree_mul p q,natDegree_mul p q,K1_14_2_2_2_1.seedDegree_mul p q]

theorem exclude {u:Bank} {p:Probe} (good:P3_7_1.BankOK u.base)
    (lo:2401≤h) (hi:h≤2575) (fit:u.Fit q) (hit:fits u q p)
    (nz:P≠0) (push:u.push q Crt word P) (ge:Above p.dir (grade P)):False:=by
  let row:=charge u.base q p.dir
  obtain ⟨xy,ys,yu,sl,tf⟩:=hit
  obtain ⟨l,r,lh,hr,rl,ck⟩:=covered (Oct86.cover tf) lo hi
  have narrow:u.shape.J<131071-r:=fit.1.trans_le (by omega)
  have mar:Margin row p.x p.y h:=Layer89.positive row p.x p.y (by omega) lh hr narrow sl ck
  have hw:=Lower6960.HelperSource.width_at_height u.base agreement 2401 h (q-1)
    lo (by omega) fit.2.2.2.1 fit.2.2.2.2
  have hwt:row.weight≤(131071-h-1)*jetDegree P:=by
    exact Nat.mul_le_mul (by omega:128495≤131071-h-1) ge.1
  apply Layer89.contradiction row p.x p.y xy yu (by omega) (by omega) Crt word nz
    ge.2.2 ge.1 ge.2.1 hwt good.moment.2 ((Nat.zero_le _).trans_lt hw)
    hw.le good.nodes.le good.moment.1 mar
  intro i W hW
  exact push _ (fun j=>by unfold byAxis;split <;>omega) W hW

theorem extract {u:Bank} {p:Probe} (good:P3_7_1.BankOK u.base)
    (lo:2401≤h) (hi:h≤2575) (fit:u.Fit q) (hit:fits u q p)
    (ir:Irreducible f) (us:UsesSeed f) (ge:Above p.dir (grade f)):
    ∃Q:Jet,u.value q Crt word Q∧¬f∣Q:=by
  by_contra! no
  exact exclude good lo hi fit hit ir.ne_zero (forced (by omega) fit.2.1 ir us no) ge

def OrdinaryOK (u:Bank) (q:ℕ) (a c:Probe):Prop:=
  fits u q a ∧ fits u q c ∧
  Above a.dir ⟨u.shape.B/q+1,0,1⟩ ∧ Above c.dir ⟨1,0,u.shape.U/q+1⟩
instance (u:Bank) (q:ℕ) (a c:Probe):Decidable (OrdinaryOK u q a c):=by unfold OrdinaryOK;infer_instance

theorem ordinary {u:Bank} {a c:Probe} (good:P3_7_1.BankOK u.base)
    (lo:2401≤h) (hi:h≤2575) (fit:u.Fit q)
    (proof:OrdinaryOK u q a c) :
    Stage.Ordinary P u.shape q (u.value q Crt word):=by
  intro f ir _ us jp _ no
  have up:0<seedDegree f:=by
    obtain ⟨j,i,e⟩:=us
    exact e.trans_le ((K1_14_2_2_2_1.seedDegree_le ..).mp le_rfl j i)
  constructor
  · by_contra! bad
    have le:=Nat.div_lt_of_lt_mul (bad.trans_eq (Nat.mul_comm ..))
    have test:Above a.dir (grade f):=by
      obtain ⟨e,g,h'⟩:=proof.2.2.1
      exact ⟨e.trans le,g.trans (Nat.zero_le _),h'.trans up⟩
    obtain ⟨Q,on,hq⟩:=extract good lo hi fit proof.1 ir us test
    exact hq (no _ on)
  · by_contra! bad
    have le:=Nat.div_lt_of_lt_mul (bad.trans_eq (Nat.mul_comm ..))
    have test:Above c.dir (grade f):=by
      obtain ⟨e,g,h'⟩:=proof.2.2.2
      exact ⟨e.trans jp,g.trans (Nat.zero_le _),h'.trans le⟩
    obtain ⟨Q,on,hq⟩:=extract good lo hi fit proof.2.1 ir us test
    exact hq (no _ on)

end Layer89
end
