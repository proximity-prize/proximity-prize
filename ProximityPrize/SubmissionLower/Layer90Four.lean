import ProximityPrize.SubmissionLower.Layer90Ledger
import ProximityPrize.SubmissionLower.Retain6990

/- Retargeted from gunjoh001 8991a39f (Apache-2.0) to agreement 179526. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Ninety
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

structure Four where
  x:ℕ
  y:ℕ
  z:ℕ
  w:ℕ
def Four.get (r:Four) : Fin 4→ℕ:=![r.x,r.y,r.z,r.w]

def Within (u:Bank) (r:Four) (a d v:ℕ):Prop :=
  a*u.shape.J+u.shape.B*d-d*u.shape.J≤r.x ∧
  v*u.shape.J+u.shape.U*d≤r.y ∧
  v*u.shape.B+u.shape.U*a≤r.z ∧ v*u.shape.U≤r.w

instance (u:Bank) (r:Four) (a d v:ℕ):Decidable (Within u r a d v):=by
  unfold Within;infer_instance

def Guard4 (u:Bank) (r:Four) (A J:ℕ) (ps:List Entry) (e:Point):Prop:=
  0<A ∧ 0<J ∧ J≤A ∧ ∀d∈List.range J, ∀a∈List.range A,
    d≤a → ∃p∈ps,Above p.cut e∧p.seen.b≤a+1∧p.seen.j≤d+1∧
      (p.seen.u≤1 ∨ (a+1<A ∧ d+1<J ∧ Within u r (a+1) (d+1) (p.seen.u-1)))

instance (u:Bank) (r:Four) (A J:ℕ) (ps:List Entry) (e:Point):
    Decidable (Guard4 u r A J ps e):=by
  unfold Guard4;infer_instance

def Entries4 (u:Bank) (q r:ℕ) (ps:List Entry):Prop:=
  Entries u u.side q r ps ∧ ∀p∈ps, p.xs≤(p.seen.u+1)/2

instance (u:Bank) (q r:ℕ) (ps:List Entry):Decidable (Entries4 u q r ps):=by
  unfold Entries4;infer_instance

variable {G E H:Jet} {q0 qm m N:ℕ} {u:Bank} {es:List Point} {e g:Point} {v:ℕ} {i:Fin 2} {sideX:ℕ}

theorem Given.four_fee (a:Given P Crt word u (fun _=>u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P)
    (fg:(moving P Crt word u.shape (ceiling u.shape q h) (fun _=>u.side)).forced G)
    {ps:List Entry} {A J:ℕ} {r:Four}
    (valid:Entries4 u q q0 ps) (guard:Guard4 u r A J ps e):
    fee u.shape k G ≤ r.get k:=by
  obtain ⟨force,gc⟩:=fg
  rcases gc with rfl | ⟨gn,jn,un⟩
  · have jj:=jetDegree_mul (show (1:Jet)≠0 from one_ne_zero) (show (1:Jet)≠0 from one_ne_zero)
    have ss:=seedDegree_mul (show (1:Jet)≠0 from one_ne_zero) (show (1:Jet)≠0 from one_ne_zero)
    rw [one_mul] at jj ss
    have jz:jetDegree (1:Jet)=0:=by omega
    have sz:seedDegree (1:Jet)=0:=by omega
    fin_cases k <;> simp [fee,pairCap,ownShape,factorDegree,jz,sz]
  obtain ⟨ap,jp,ja,all⟩:=guard
  let d:=min J G.natDegree
  let b:=min A (jetDegree G)
  have bd:G.natDegree≤jetDegree G:=own_J_le_B gn
  have pbd:0<b:=by dsimp [b];omega
  have pd:0<d:=by dsimp [d];omega
  · have db:d≤b:=by dsimp [b,d];omega
    obtain ⟨p,hp,ec,bx,jx,fu⟩:=all (d-1) (List.mem_range.mpr (by unfold d;omega))
      (b-1) (List.mem_range.mpr (by unfold b;omega)) (by omega)
    rw [show b-1+1=b by omega] at bx fu
    rw [show d-1+1=d by omega] at jx fu
    have ux:seedDegree G < p.seen.u:=by
      by_contra! h
      obtain ⟨i,ax⟩:∃i:Fin 2,p.xs≤axis G i:=by
        have := seedDegree_le_axis_sum G
        have pe:=valid.2 p hp
        by_cases ok:p.xs≤axis G 0
        · exact ⟨0,ok⟩
        · exact ⟨1,by omega⟩
      have xi : (fun _:Fin 2=>u.side)=byAxis i u.side u.side:=by
        ext z; simp [byAxis]
      rw [xi] at force a
      exact hit a low fit dv gn force (valid.1 p hp) ec
        ⟨bx.trans (min_le_right ..),jx.trans (min_le_right ..),h⟩ ax

    obtain ⟨cb,cd,hx,hy,hz,hw⟩:=fu.resolve_left (by omega)
    have rb:b=jetDegree G:=by dsimp [b] at cb ⊢;omega
    have rd:d=G.natDegree:=by dsimp [d] at cd ⊢;omega
    rw [rb] at hx hz
    rw [rd] at hx hy
    have ub:seedDegree G ≤ p.seen.u-1:=by omega
    fin_cases k
    · exact hx
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ub) _).trans hy
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ub) _).trans hz
    · exact (Nat.mul_le_mul_right _ ub).trans hw

structure OrdinaryRow where
  dir : Point
  side : ℕ
  ends : List ℕ

def OrdFit (u : Bank) (q : ℕ) (r : OrdinaryRow) : Prop :=
  r.side ≤ u.side ∧ r.side ≤ u.shape.U ∧
    Layer89.Tail (charge u.base q r.dir) ∧
    Gate6990.test90
      (charge u.base q r.dir) r.side r.side 2619 2390 r.ends = true

instance (u : Bank) (q : ℕ) (r : OrdinaryRow) : Decidable (OrdFit u q r) := by
  unfold OrdFit
  infer_instance

def OrdinaryOK (u : Bank) (q : ℕ) (a c : OrdinaryRow) : Prop :=
  OrdFit u q a ∧ OrdFit u q c ∧
  Above a.dir ⟨u.shape.B/q+1,0,1⟩ ∧ Above c.dir ⟨1,0,u.shape.U/q+1⟩

instance (u : Bank) (q : ℕ) (a c : OrdinaryRow) : Decidable (OrdinaryOK u q a c) := by
  unfold OrdinaryOK
  infer_instance

theorem ordinary_avoid {u : Bank} {r : OrdinaryRow} (good : P3_7_1.BankOK u.base)
    (lo : 2390 ≤ h) (hi : h ≤ 2619) (fit : u.Fit q) (proof : OrdFit u q r)
    (ir : Irreducible f) (us : UsesSeed f) (ge : Above r.dir (grade f)) :
    ∃ Q : Jet, u.value q Crt word Q ∧ ¬ f ∣ Q := by
  by_contra! all
  obtain ⟨side,axes,tail,cert⟩ := proof
  have forced : Layer89.Force Crt word u.shape (ceiling u.shape q h) r.side f := by
    apply Layer89.forced (by omega) fit.2.1 ir us
    intro Q row
    apply all Q
    change Q ∈ rectEvaluated Crt word u.shape (ceiling u.shape q h - 1) (fun _ => u.side)
    have hle : rectEvaluated Crt word u.shape (ceiling u.shape q h - 1) (fun _ => r.side) ≤
        rectEvaluated Crt word u.shape (ceiling u.shape q h - 1) (fun _ => u.side) := by
      apply Submodule.span_mono
      apply Set.image_mono
      intro T mem
      exact ⟨mem.1,fun j i a e nz k=> (mem.2 j i a e nz k).trans side⟩
    exact hle row
  exact Koala6978.Band78A1.Retain6990.excludeRectangle (Gate6990.cover90 cert) good le_rfl axes le_rfl fit.1
    fit.2.2.2.1 fit.2.2.2.2 tail (by decide) (by decide) lo hi (by omega) Crt word ir.ne_zero forced ge

theorem ordinary {u : Bank} {a c : OrdinaryRow} (good : P3_7_1.BankOK u.base)
    (lo : 2390 ≤ h) (hi : h ≤ 2619) (fit : u.Fit q)
    (proof : OrdinaryOK u q a c) :
    Stage.Ordinary P u.shape q (u.value q Crt word) := by
  intro f ir _ us jp _ no
  have up : 0 < seedDegree f := by
    obtain ⟨j,i,nz⟩ := us
    exact nz.trans_le ((K1_14_2_2_2_1.seedDegree_le ..).mp le_rfl j i)
  constructor
  · by_contra! bad
    have le := Nat.div_lt_of_lt_mul (bad.trans_eq (Nat.mul_comm ..))
    obtain ⟨e,g,h'⟩ := proof.2.2.1
    obtain ⟨Q,on,hq⟩ := ordinary_avoid good lo hi fit proof.1 ir us
      ⟨e.trans le,g.trans (Nat.zero_le _),h'.trans up⟩
    exact hq (no _ on)
  · by_contra! bad
    have le := Nat.div_lt_of_lt_mul (bad.trans_eq (Nat.mul_comm ..))
    obtain ⟨e,g,h'⟩ := proof.2.2.2
    obtain ⟨Q,on,hq⟩ := ordinary_avoid good lo hi fit proof.2.1 ir us
      ⟨e.trans jp,g.trans (Nat.zero_le _),h'.trans le⟩
    exact hq (no _ on)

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
    {p1 p2:OrdinaryRow} (fits:u.Fit qm) (ini:q0≤qm)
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

end Dir

end Layer89.Ninety
end
