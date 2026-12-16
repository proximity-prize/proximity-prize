import ProximityPrize.SubmissionLower.Layer89Four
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


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


namespace Dir

open Koala6978.ShaveS2Core Koala6978.ShaveS2Weighted
open K1_14_1 (evaluated evaluated_shape)
variable {u:Bank} {x:Fin 2→ℕ} {es:List Point} {H E:Jet} {q0 qm m N sideX:ℕ}

def Reserve (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (I:Ideal Ambient):Prop:=
  ∀ r : ℕ, 0 < r → r ≤ s.J → ∀Q∈evaluated Crt word s (ceiling s r h-1),orderOn I Q r

theorem reserve_caps (hq:band Crt word s (ceiling s q h) x Q):RowCaps Q s:=by
  intro j i nz
  exact evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word _ _ _ hq) j i nz

theorem reserve_order (sv:∀I∈S,Reserve Crt word s I) (pos:0<q) (sm:q≤s.J)
    (hq:band Crt word s (ceiling s q h) x Q):∀I∈S,orderOn I Q q:=by
  intro I hi
  exact sv I hi q pos sm Q (KoalaRect.rectEvaluated_le Crt word _ _ _ hq)

theorem reserve_ordinary (ord:Stage.Ordinary P u.shape qm (u.value qm Crt word))
    (le:q≤qm) (V:Jet→Prop) (incl:∀Q,u.value q Crt word Q→V Q) :
    Stage.Ordinary P u.shape q V:=by
  intro f ir dv us jd sl all
  have inc : rectEvaluated Crt word u.shape (ceiling u.shape qm h-1) (fun _=>u.side) ≤
      rectEvaluated Crt word u.shape (ceiling u.shape q h-1) (fun _=>u.side):=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R mem
    exact ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl (Nat.sub_le_sub_right
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right le 1)) _) 1) mem.1,mem.2⟩
  have ch:=ord f ir dv us jd sl (fun Q hQ=>all Q (incl Q (inc hQ)))
  exact ⟨(Nat.mul_le_mul_left _ le).trans ch.1,(Nat.mul_le_mul_left _ le).trans ch.2⟩

def Basis (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (x:Fin 2→ℕ) (q0:ℕ) (es:List Point):Prop:=
  ∃ e∈es,∃ E, Given P Crt word u x q0 e E

def Quote (u:Bank) (q0 qm:ℕ) (es:List Point) (k:Fin 4) (q L:ℕ):Prop :=
  ∃r:Four,∃ ps:List Entry,∃ A J:ℕ, r.get k=L ∧ Entries4 u q q0 ps ∧
    (∀e∈es,Guard4 u r A J ps e) ∧ u.Fit q ∧ q0≤q ∧ q≤qm

def Ledger (u:Bank) (q0 qm:ℕ) (es:List Point) (k:Fin 4) (m:ℕ) (s:Shape) (N:ℕ):Prop :=
  ∃T:Scale,Costed m q0 (pairCap s u.shape k) N T ∧
  ∀v∈T.2.2,T.1≤v.2.1*v.1∧Quote u q0 qm es k v.1 v.2.2

structure Holds (S:Finset (Ideal Ambient)) (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (q0:ℕ) (es:List Point) (H:Jet) :Prop where
  use:Basis P Crt word u (fun _=>u.side) q0 es
  st:Stage S P u.shape
  nz:P≠0
  hp:RowCaps H u.shape
  avoid:NoMovingCommon P H
  pass:∀I∈S,orderOn I H q0
  all:∀I∈S,Reserve Crt word u.shape I

theorem Holds.limit (b:Holds S P Crt word u q0 es H) (cap:RowCaps P s)
    (sm:m<K1.p) (on:∀I∈S,orderOn I P m)
    {p1 p2:Probe} (fits:u.Fit qm) (ini:q0≤qm)
    (bas:OrdinaryOK u qm p1 p2) (price:Ledger u q0 qm es k m s N):
    mass S k≤N:=by
  obtain ⟨e,he,E,ge⟩:=b.use
  have pos:=ge.old
  have sm0:=ini.trans fits.2.2.1
  have ord:=ordinary (P:=P) (Crt:=Crt) (word:=word) ge.good ge.lo ge.hi fits bas
  obtain ⟨T,cheap,book⟩:=price
  apply priced b.st.live b.st.narrow b.nz cap m q0 N T sm on _ _ cheap
  · let V:=fun Q:Jet=>u.value q0 Crt word Q∨Q=H
    apply b.st.first b.nz pos sm0 (V:=V) _ (reserve_ordinary ord ini V (fun _ p=>Or.inl p))
    · intro f ir dv us pn
      exact ⟨H,Or.inr rfl,Layer89.avoid b.avoid ir dv us pn⟩
    · rintro Q (mem|rfl)
      · exact ⟨reserve_caps mem,reserve_order b.all pos sm0 mem⟩
      · exact ⟨b.hp,b.pass⟩

  · intro v hv
    obtain ⟨de,r,ps,A,J,eq,valid,guard,fit,lo,hi⟩:=book v hv
    refine ⟨de,?_⟩
    have pq:=pos.trans_le lo
    have sq:=fit.2.2.1
    let V:=u.value v.1 Crt word
    have test:Stage.Pass S u.shape v.1 V:=fun _ mem=>⟨reserve_caps mem,
      reserve_order b.all pq sq mem⟩
    have dm:0<h:=by have:=ge.lo;omega
    refine b.st.step b.nz pq sq test (reserve_ordinary ord hi V (fun _ p=>p))
      (moving_test dm fit.2.1) ?_
    intro G dv fg
    rw [←eq]
    exact ge.four_fee lo fit dv fg valid (guard _ he)

def AxQuote (u:Bank) (sideX q0:ℕ) (es:List Point) (q L:ℕ):Prop :=
  ∃ ps:List Entry,∃ J:ℕ, Entries u sideX q q0 ps ∧ (∀e∈es,Guard u sideX L J ps e) ∧ u.Fit q ∧ q0≤q

def AxLedger (u:Bank) (sideX q0:ℕ) (es:List Point) (m:ℕ) (s:Shape) (N:ℕ):Prop :=
  ∃T:Scale,Costed m q0 (s.U*u.shape.J+sideX*s.J) N T ∧
  ∀v∈T.2.2,T.1≤v.2.1*v.1∧AxQuote u sideX q0 es v.1 v.2.2

abbrev sideBank (u:Bank) (sideX:ℕ) :Shape:={u.shape with U:=sideX}

structure AxHolds (S:Finset (Ideal Ambient)) (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (i:Fin 2) (sideX q0:ℕ) (es:List Point) (H:Jet) :Prop where
  use:Basis P Crt word u (byAxis i sideX u.side) q0 es
  st:Stage S P (sideBank u sideX)
  nz:P≠0
  hp:Ax.Fit H (sideBank u sideX) i
  avoid:NoMovingCommon P H
  pass:∀I∈S,orderOn I H q0
  all:∀I∈S,Reserve Crt word u.shape I

theorem AxHolds.limit {i:Fin 2} (b:AxHolds S P Crt word u i sideX q0 es H)
    (sx:Ax.wid P i≤s.U) (sj:P.natDegree≤s.J) (sm:m<K1.p) (on:∀I∈S,orderOn I P m)
    (ini:q0≤u.shape.J) (price:AxLedger u sideX q0 es m s N):
    (∑ I∈S,axisLength i I)≤N:=by
  obtain ⟨e,he,E,ge⟩:=b.use
  obtain ⟨T,cheap,book⟩:=price
  have pos:=ge.old
  refine Ax.priced (s:=s) b.st.live b.nz sx sj m q0 N T sm on
    (Ax.primary b.st b.nz pos ini b.avoid b.hp b.pass) ?_ cheap
  intro v hv
  obtain ⟨de,ps,J,valid,guard,fit,lo⟩:=book v hv
  refine ⟨de,?_⟩
  have pq:=pos.trans_le lo
  have sq:=fit.2.2.1
  let V:=band Crt word u.shape (ceiling u.shape v.1 h) (byAxis i sideX u.side)
  have test:Ax.Pass S (sideBank u sideX) i v.1 V:=by
    intro Q mem
    refine ⟨axisRowMap_caps i Q (fun j t=>?_) ((caps_iff ..).mp (reserve_caps mem) 1),
      reserve_order b.all pq sq mem⟩
    simpa [byAxis,sideBank] using KoalaRect.rectEvaluated_axis Crt word mem j t i
  have dm:0<h:=by have:=ge.lo;omega
  refine Ax.stage_step b.st b.nz pq sq test (moving_test dm fit.2.1) ?_
  intro G dv fg
  exact ge.axis_fee lo fit dv fg valid (guard _ he)

end Dir

end Layer89
end
