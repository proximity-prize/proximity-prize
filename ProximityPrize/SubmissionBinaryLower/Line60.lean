import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLines
import ProximityPrize.SubmissionBinaryLower.BlendStamp60
import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
import ProximityPrize.SubmissionBinaryLower.FlexSignal60
import ProximityPrize.SubmissionBinaryLower.GapSignal63
import ProximityPrize.SubmissionBinaryLower.UnitRate72
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
namespace Sheet
variable {w G J m e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
 (v:Sheet w G J m e g B P Q) (N:Native (F:=L) dL)
 (hd:h.natDegree<=4)
 (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
  eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem uDQC (i:I) (hc:WeightedCap w H h)
 (bj:2*G+3*H+w<=J+2)
 (bn:form B e (P i) (Q i)≠0):
 (form B e (P i) (Q i)).natDegree+2*(G+m*(Q i).natDegree)+3*(H+4*(Q i).natDegree)<=
  J+e*(Q i).natDegree+2*(form g m (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
 have r:=v.cleared N hd eq i
 have nz:=mul_ne_zero bn (pow_ne_zero (2*m+15) (v.qn i))
 rw[r] at nz
 have nz':=left_ne_zero_of_mul nz
 have nz'':=left_ne_zero_of_mul nz'
 have d0:=congrArg natDegree r
 rw[natDegree_mul bn (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz' (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz'' (right_ne_zero_of_mul nz'),
  natDegree_mul (left_ne_zero_of_mul nz'') (right_ne_zero_of_mul nz''),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
  Nat.add_mul,Nat.mul_assoc] at d0
 have f:=wxh (d:=4) hc (v.pd i)
 have f2:=uBDb _ _ (right_ne_zero_of_mul nz')
 have f3:=v.pd i
 omega
include v N hd eq in
theorem uDQE (i:I) (hc:WeightedCap w H h)
 (bj:2*G+3*H+w<=J+2) (hn:form h 4 (P i) (Q i)≠0):
 X^(3*we4 w H 4 h P Q none i+2*we4 w G m g P Q none i)∣
 form (chart w J B none) e (up w P Q none i) (dn Q none i):=by
 rw[we4,we4,up,dn,wgJ e v.bc (v.pd i),
  wgJ m v.gc (v.pd i),wgJ 4 hc (v.pd i)]
 simp only[uni]
 by_cases bn:form B e (P i) (Q i)=0
 ·simp[bn,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
 have n:=wjY bn (J+e*(Q i).natDegree) none
 rw[uni] at n
 rw[<-sub_zero (X:L[X]),<-C_0 (R:=L)]
 apply (le_rootMultiplicity_iff (a:=0) n).mp
 have a:=wxh (d:=m) v.gc (v.pd i)
 have b:=wxh (d:=4) hc (v.pd i)
 rw[uuo _ _ (v.fn i) a,uuo _ _ hn b,
  uuo _ _ bn (wxh v.bc (v.pd i))]
 have de:=v.uDQC N hd eq i hc bj bn
 omega
include v N hd eq in
theorem uDQD (hc:WeightedCap w H h) (bj:2*G+3*H+w<=J+2)
 (hn:∀i,form h 4 (P i) (Q i)≠0) {k:Option L->I->ℕ}
 (small:∀i,k none i<=3*we4 w H 4 h P Q none i):
 fixes w G J m e g B P Q k none:=by
 intro i
 refine ⟨chart w J B none,(uuZ _ _ _).trans v.bd,by simp,fun _=>rfl,?_⟩
 intro j _
 exact (pow_dvd_pow _ (show 2*we4 w G m g P Q none j+k none j<=
  3*we4 w H 4 h P Q none j+2*we4 w G m g P Q none j by have:=small j;omega)).trans
  (v.uDQE N hd eq j hc bj (hn j))
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
variable {U:Finset K} {w H G J m e:ℕ} {h f g A:BiPoly L} {P Q:K-> L[X]}
local notation "p₀" =>(fun i:↥U=>P i)
local notation "q₀" =>(fun i:↥U=>Q i)
def jU5 (H:ℕ) (h:BiPoly L) (P Q:L[X]):ℕ:=H+4*Q.natDegree-(Push.form h 4 P Q).natDegree
include NL in
theorem uBT9 (v:Curve L) (prim:v.Prim) (an:v.a≠0) (rn:resultant v.f v.h 5 4≠0)
 (view:View w H h f v.h v.f)
 (sh:Sheet w G J m e g A p₀ q₀) (hd:h.natDegree<=4)
 (eq:∀i:↥U,let y:=ψ (P i)/ψ (Q i)
  V(y) f=V(y) h*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) h)^3*dL.d2 y)
 (hn:∀i:↥U,Push.form h 4 (P i) (Q i)≠0)
 (bj:2*G+3*H+w<=J+2)
 (k:Option L->↥U->ℕ) (ke:∀i:↥U,k none i=2*jU5 H h (P i) (Q i)):
 fixes w G J m e g A p₀ q₀ k none/\
 covers w G m g p₀ q₀ k none (4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)):=by
 constructor
 ·apply sh.uDQD NL hd (fun i=>(eq i).2) view.hc bj hn
  intro i
  rw[ke,we4,up,dn,wgJ 4 view.hc (sh.pd i)]
  simp only[uni]
  rw[uuo _ _ (hn i) (wxh (d:=4) view.hc (sh.pd i))]
  unfold jU5
  omega
 let y (i:K):=ψ (P i)/ψ (Q i)
 let z (i:K):=revTag w (y i)
 let r (i:K):=jU5 H h (P i) (Q i)
 let B:=U.sup r
 have rep (i:↥U):ψ (P i)=ψ (Q i)*y i:=by
  have q:ψ (Q i)≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  exact (mul_div_cancel₀ _ q).symm
 have reg (i:K) (hi:i∈U):high 0 (z i):=uBPo (rep ⟨i,hi⟩) (sh.qn _) (sh.pd _)
 have graph (i:K) (hi:i∈U):V(z i) v.f=V(z i) v.h*dL.d1 (z i):=view.dir NL (y i) (eq ⟨i,hi⟩).1
 have ex (i:K) (hi:i∈U):high (r i) (V(z i) v.h)/\¬high (r i+1) (V(z i) v.h):=by
  let j:↥U:=⟨i,hi⟩
  exact (uAuY (zxZ h (P i) (Q i) (sh.qn j) hd) (sh.qn j) (hn j) (view.hEq (y i))
   ((reg i hi).ev v.h)).2
 obtain ⟨u,ua,up',un,mul,_,_,a⟩:=uBDh NL v prim an rn U z r B reg graph
  (fun i hi=>(ex i hi).1) (fun i hi=>(ex i hi).2) (fun i hi=>Finset.le_sup (f:=r) hi)
 choose s sr sy using fun i:↥U=>a i i.property
 have inp:Scene.inputs u false 0 false:=⟨ua,up',un,by intro h;contradiction⟩
 refine Blend.span inp s _ _ (fun i:↥U=>z i) 0 (fun i=>atZero _ (sh.qn i)) ?_ ?_ _ _ ?_ ?_ _ ?_
 ·intro i
  have t:=xlK (m:=1) (by rw[pow_one];exact rep i:ψ (P i)=ψ (Q i)^1*y i) w
  rw[pow_one,one_mul,revMap] at t
  change ψ (reflect (Q i).natDegree (Q i))*revTag w (y i)=ψ (reflect (w+(Q i).natDegree) (P i))
  rw[invRefl _ (sh.pd i)]
  exact t
 ·intro i;rw[zero_add];exact sy i
 ·intro i
  rw[ke,sr]
  simp[qcz,r]
 ·intro i;exact Nat.le_add_left _ _
 ·rw[mul];simp[allowance]
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end
section
section UnitBlendPatch60
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD ucD.Jet49 FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] Fr
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem FEX {A h f J:BiPoly L} {y:Fr} (s:ℕ) (c:L) (ah:h=C X*A+J)
 (yy:high 0 y) (hit:high 1 (y+φ (C c)))
 (ord:high (s+1) (V(y) h)) (res:high (s+2) (V(y) J))
 (slope:V(y) h*d.d1 y=V(y) f):
 high (3*s+4) (V(y) h^3*d.d2 y+V(y) (FCo A f h c)):=by
 have two:=(usU N yy).2
 have t:=zoD N c hit
 have he:V(y) h=φ X*V(y) A+V(y) J:=by
  simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) ah
 have hi:high s (V(y) A):=by
  apply peel
  have ee:φ X*V(y) A=V(y) h+V(y) J:=by
   rw[he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[ee];exact ord.add (res.down (by omega))
 have rs:=high.mul (high.pow res 2) two
 have hs:=high.mul (high.pow hi 2) t
 have z:=high.mul ord (high.add (high.down rs (show s*2+3<=(s+2)*2+0 by omega)) hs)
 rw[show s+1+(s*2+3)=3*s+4 by omega] at z
 convert z using 1
 rw[FCo,map_mul,map_pow,map_add,map_mul,map_mul,map_add]
 simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
 rw[<-slope,he]
 linear_combination (φ X*eval₂ φ y A*eval₂ φ y J*
  (φ X*eval₂ φ y A+eval₂ φ y J)*d.d2 y)*CharTwo.two_eq_zero (R:=Fr)
variable {h f B g:BiPoly L} {a b c:L[X]} {α:L} {m e:ℕ}
theorem peak3 [Fintype I] (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree<=4)
 (b0:X∣b) (tag:I->Prop) (y:I->Fr) (r:I->ℕ)
 (hy:∀i,tag i->high 0 (y i)/\high 1 (y i+φ (C α)))
 (ord:∀i,tag i->high (r i) (V(y i) h)) (pos:∀i,tag i->3<=r i)
 (i:I) (hi:tag i) (exact3:¬high 4 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,tag j->high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=xff src 1 (hy i hi).2 ((ord i hi).down (by have:=pos i hi;omega))
  rw[zwO src] at t
  simpa only [pow_one] using unpoly t
 have m3:X^2∣b->¬X^4∣h.eval (C α):=by
  intro b2 z
  apply exact3
  have p1:=(hpoly b2).mul ((hy i hi).2.pow 2)
  have p2:=(high.basic a).mul ((hy i hi).2.pow 4)
  have p:=(p1.down (show 4<=_ by decide)).add (p2.down (by decide))
  rw[zv2 src,zwO src] at p
  have w:=p.add (hpoly z)
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at w
 obtain ⟨T,te,peak⟩:=xb0 src b0 m3 tag y r hy ord
 obtain ⟨A,ad,eq⟩:=uA22 src hd b0 h0 te
 refine ⟨A,_,ad,eq,?_⟩
 intro j hj
 have q:=(high.basic a).mul (peak j hj)
 rw[zero_add] at q
 simpa only [ze3,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
theorem peak1 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree<=4)
 (tag:I->Prop) (y:I->Fr) (r:I->ℕ)
 (hy:∀i,tag i->high 0 (y i)/\high 1 (y i+φ (C α)))
 (ord:∀i,tag i->high (r i) (V(y i) h)) (pos:∀i,tag i->1<=r i)
 (i:I) (hi:tag i) (exact1:¬high 2 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,tag j->high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=xff src 1 (hy i hi).2 ((ord i hi).down (pos i hi))
  rw[zwO src] at t
  simpa only [pow_one] using unpoly t
 have t:h.map (evalRingHom 0)=(C (a.eval 0))*(X+C α)^4+C (b.eval 0)*(X+C α)^2:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow] at h0
  have e:c.eval 0=a.eval 0*α^4+b.eval 0*α^2:=by
   rw[add_comm,<-CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
  rw[src]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
   coe_evalRingHom,e]
  have sq (p q:L[X]):(p+q)^2=p^2+q^2:=by
   linear_combination (p*q)*CharTwo.two_eq_zero (R:=L[X])
  rw[show (X+C α)^4=((X+C α)^2)^2 by ring,sq,sq,map_add,map_mul,map_mul,map_pow,map_pow];ring
 obtain ⟨A,ad,eq⟩:=uBOF hd
 refine ⟨A,_,ad,eq,?_⟩
 intro j hj
 have lo:r j<=1:=by
  by_contra! z
  apply exact1
  have v:high 1 (y i+y j):=by
   have k:=(hy i hi).2.add (hy j hj).2
   rwa [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at k
  have u:=((high.basic b).mul (v.pow 2)).add (((high.basic a).mul (v.pow 4)).down (by decide))
  rw[zv2 src] at u
  have k:=u.add ((ord j hj).down (by omega))
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at k
 rw[splitH,<-Polynomial.map_map,t]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
  map_mul,map_pow,map_add,coe_eval₂RingHom,eval₂_X,eval₂_C]
 exact (((high.basic (C (a.eval 0))).mul ((hy j hj).2.pow 4)).down (by omega)).add
  (((high.basic (C (b.eval 0))).mul ((hy j hj).2.pow 2)).down (by omega))
end Blend
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end UnitBlendPatch60
section UnitBlendPlace60
section
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD ucD.Jet49 FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] Fr
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f B g:BiPoly L} {a b c:L[X]} {m e:ℕ}
include N in
theorem xDN [Fintype I] (α:L) (P Q:I->L[X]) (y:I->Fr) (r:I->ℕ) (w:ℕ)
 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree<=4) (fd:f.natDegree<=5)
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (val:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (wd:w=0\/w=2\/w=4/\X∣b)
 (win:∀i,(P i).eval 0=α*(Q i).eval 0->w<=r i+1):
 ∃J:BiPoly L,J.natDegree<=13/\∀i,(P i).eval 0=α*(Q i).eval 0->
  high (2*r i+w) (V(y i) h^3*d.d2 (y i)+V(y i) J):=by
 let tag:=fun i=>(P i).eval 0=α*(Q i).eval 0
 have hy (i:I) (hi:tag i):high 0 (y i)/\high 1 (y i+φ (C α)):=wxk (Or.inr (qn i)) hi (rep i)
 by_cases ex:∃i,tag i/\r i<w
 case neg=>
  refine ⟨0,by simp,fun i hi=>?_⟩
  have h:w<=r i:=le_of_not_gt (fun t=>ex ⟨i,hi,t⟩)
  rw[map_zero,add_zero]
  exact (((val i).pow 3).mul (usU N (hy i hi).1).2).down (by omega)
 obtain ⟨i,hi,lt⟩:=ex
 have u:=win i hi
 have patch:∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,tag j->high (r j+1) (V(y j) J):=by
  rcases wd with rfl|rfl|⟨rfl,b0⟩
  ·omega
  ·exact peak1 src hd tag y r hy (fun j _=>val j) (fun j ht=>by have:=win j ht;omega) i hi
    (by simpa only [show r i+1=2 by omega] using top i)
  ·exact peak3 src hd b0 tag y r hy (fun j _=>val j) (fun j ht=>by have:=win j ht;omega) i hi
    (by simpa only [show r i+1=4 by omega] using top i)
 obtain ⟨A,J,ad,eq,res⟩:=patch
 refine ⟨_,uAiW α ad fd hd,?_⟩
 intro j hj
 have z:=win j hj
 have lo:2<=w:=by rcases wd with h|h|h<;>omega
 exact (FEX N (r j-1) α eq (hy j hj).1 (hy j hj).2 ((val j).down (by omega))
  ((res j hj).down (by omega)) (slo j)).down (by omega)
include N in
theorem corr [Fintype I] (α:L) (P Q:I->L[X]) (y:I->Fr) (r k:I->ℕ) (w:ℕ)
 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree<=4) (fd:f.natDegree<=5)
 (gd:g.natDegree<=m) (bd:B.natDegree<=e) (room:2*m+14<=e)
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (recov:∀i,V(y i) B=V(y i) g^2*(V(y i) h^3*d.d2 (y i)))
 (val:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (wd:w=0\/w=2\/w=4/\X∣b)
 (win:∀i,(P i).eval 0=α*(Q i).eval 0->w<=r i+1)
 (ke:∀i,k i=2*r i+(if (P i).eval 0=α*(Q i).eval 0 then w else 0)):
 ziu g B m e P Q (fun i=>rootMultiplicity 0 (form g m (P i) (Q i))) k:=by
 obtain ⟨J,jd,bill⟩:=xDN N α P Q y r w src hd fd qn rep slo val top wd win
 have hn (i:I):Q i≠0:=by intro z;exact qn i (by rw[z,eval_zero])
 have dv (i:I):X^(rootMultiplicity 0 (form g m (P i) (Q i)))∣form g m (P i) (Q i):=by
  simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd (form g m (P i) (Q i)) 0
 intro i
 by_cases hit:(P i).eval 0=α*(Q i).eval 0
 ·obtain ⟨sz,dv1,be⟩:=zL2 gd bd room jd
  refine ⟨_,sz,dv1,be,?_⟩
  intro j cr
  have h:=zXy (Or.inr (qn i)) hit cr
  rw[ke,ite_eq_left h]
  exact zul gd bd room jd (hn j) (rep j) (recov j) (dv j) (bill _ h)
 have zd:(0:BiPoly L).natDegree<=13:=by simp
 obtain ⟨sz,dv1,be⟩:=zL2 gd bd room zd
 refine ⟨_,sz,dv1,be,?_⟩
 intro j cr
 have h:(P j).eval 0≠α*(Q j).eval 0:=by
  intro u
  refine hit (zXy (Or.inr (qn j)) u ?_)
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at cr ⊢
  rw[mul_comm,<-cr,mul_comm]
 have h0:high 0 (y j):=by apply divreg (qn j);rw[rep];exact high.basic _
 rw[ke,ite_eq_right h,add_zero]
 apply zul gd bd room zd (hn j) (rep j) (recov j) (dv j)
 rw[map_zero,add_zero]
 exact (((val j).pow 3).mul (usU N h0).2).down (by omega)
end Blend
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" =>mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" =>(fun i:↥U=>μ (P i))
local notation "q₀" =>(fun i:↥U=>μ (Q i))
def zvT (D:ubN) (P Q:K[X]) (v:L):ℕ:=
 2*r51 D P Q v+(if (μ P).eval v=u3w D v*(μ Q).eval v then uvq D v else 0)
theorem FBN (D:ubN) (P Q:K[X]) (qn:Q≠0):
 Push.form (h D) 4 (μ P) (μ Q)=μ (weI D P Q):=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr qn
 have b:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ q
 have k:Push.form D.f1 4 P Q=weI D P Q:=by
  apply IsFractionRing.injective K[X] EK
  rw[wsG _ _ D.uhq.le qn b,(qiK D _ _ _ b.symm).1]
 rw[<-k,Push.form_map]
theorem uDBL (P Q:K[X]):
 liftRat K L (φ P/φ Q)=ψ (μ P)/ψ (μ Q):=by
 rw[map_div₀,unS,unS]
theorem VN0 (D:ubN) (P Q:K[X]) (v:L) (qn:(μ Q).eval v≠0)
 (nn:weI D P Q≠0) (hd:(h D).natDegree<=4):
 let y:=move v (ψ (μ P)/ψ (μ Q))
 let z:=V(y) ((h D).map (shifted v))
 high (r51 D P Q v) z/\¬high (r51 D P Q v+1) z:=by
 intro y z
 have n:μ Q≠0:=fun e=>qn (by rw[e,eval_zero])
 have b:Q≠0:=fun e=>n (by rw[e,map_zero])
 have nv:μ (weI D P Q)≠0:=udI.mapped nn
 have a:=congrArg (move v) (zxZ (h D) (μ P) (μ Q) n hd)
 rw[FBN _ _ _ b,map_mul,map_pow,move_eval,move_map v (μ Q),<-map_pow ψ] at a
 change move v (ψ (μ (weI D P Q)))=ψ ((taylor v (μ Q))^4)*z at a
 constructor
 ·apply divreg (Q:=(taylor v (μ Q))^4) (by rw[eval_pow,taylor_eval,zero_add];exact pow_ne_zero _ qn)
  rw[<-a,move_map]
  exact hpoly ((uqU _ _ _).mpr (pow_rootMultiplicity_dvd _ _))
 intro r
 have h₁:=high.mul (high.basic ((taylor v (μ Q))^4)) r
 rw[zero_add,<-a] at h₁
 have ord:rootMultiplicity v (μ (weI D P Q))+1<=rootMultiplicity v (μ (weI D P Q)):=
  (le_rootMultiplicity_iff nv).mpr (high_power v h₁)
 omega
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendPlace60
section UnitBlendFinite60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" =>mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" =>(fun i:↥U=>μ (P i))
local notation "q₀" =>(fun i:↥U=>μ (Q i))
include NL in
theorem uBT7 (ct:ChartNative47 D) (S:ubh D) (kcap:∀i,D.k i<=3)
 (sh:Sheet w G J m e g A p₀ q₀) (room:2*m+14<=e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
  V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (qn:∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0/\weI D (P j) (Q j)≠0)
 (k:Option L->↥U->ℕ) (ke:∀i:↥U,k (some v) i=zvT D (P i) (Q i) v):
 fixes w G J m e g A p₀ q₀ k (some v)/\
 covers w G m g p₀ q₀ k (some v) (4*(rootMultiplicity v (uho D):ℝ)+ur3 D v):=by
 let z:=u3w D v
 let r (i:K):=r51 D (P i) (Q i) v
 let B:=U.sup r
 obtain ⟨c,an,hp,rn,rs,cf,ch,sect⟩:=uArd ct v z U P Q B qn sol (fun i hi=>Finset.le_sup (f:=r) hi)
 obtain ⟨grid,n,o,inp,fee,cap,wd,mx⟩:=uDd7 ct S kcap v c an hp rn (zDg cf) (zDg ch)
 choose s sr sy st sm using fun j:↥U=>sect j j.property
 let y (i:↥U):=move v (ψ (μ (P i))/ψ (μ (Q i)))
 let p:=up w p₀ q₀ (some v)
 let q:=dn q₀ (some v)
 have qq (i:↥U):(q i).eval 0≠0:=by
  change (taylor v (μ (Q i))).eval 0≠0
  rw[taylor_eval,zero_add];exact qn i i.property
 have rep (i:↥U):ψ (q i)*y i=ψ (p i):=by
  have b:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  have t:=congrArg (move v) (mul_div_cancel₀ (ψ (μ (P i))) b)
  rw[map_mul,move_map,move_map] at t
  exact t
 have hit (i:↥U):(p i).eval 0=z*(q i).eval 0↔(μ (P i)).eval v=z*(μ (Q i)).eval v:=by
  change (taylor v (μ (P i))).eval 0=z*(taylor v (μ (Q i))).eval 0↔_
  rw[taylor_eval,taylor_eval,zero_add]
 have ex (i:↥U):high (r i) (V(y i) ((h D).map (shifted v)))/\
  ¬high (r i+1) (V(y i) ((h D).map (shifted v))):=
  VN0 D _ _ v (qn i i.property) (sol i i.property).2 ct.hc.le
 constructor
 ·refine Blend.corr (f:=(f D).map (shifted v)) (g:=g.map (shifted v)) (B:=A.map (shifted v)) NL z p q y (fun i=>r i) (k (some v)) (uvq D v) (uBPT D v)
   (natDegree_map_le.trans ct.hc.le) (natDegree_map_le.trans ct.fc)
   (natDegree_map_le.trans sh.gd) (natDegree_map_le.trans sh.bd) room qq rep ?_ ?_
   (fun i=>(ex i).1) (fun i=>(ex i).2) wd ?_ ?_
  ·intro i
   have h₁:=congrArg (move v) (eq i).1
   rw[map_mul,move_eval,move_eval,(u4s NL v _).1] at h₁
   exact h₁.symm
  ·intro i
   have h₁:=congrArg (move v) (eq i).2
   rw[map_mul,map_mul,map_pow,map_pow,move_eval,move_eval,move_eval,(u4s NL v _).2,
    mul_assoc] at h₁
   exact h₁
  ·intro i hi
   by_cases pos:0<uvq D v
   ·have eq:=(inp.2.2.2 (mx pos).1).1.first (s i) ((st i).mpr ((hit i).mp hi))
    have t:=(s i).step 0
    rw[(s i).zero,eq,zero_add] at t
    have a:=(s i).leR (0+1)
    have b:(s i).r=r i:=sr i
    have k:=(mx pos).2
    omega
   omega
  ·intro i
   rw[ke,zvT,if_congr (hit i) rfl rfl]
 refine Blend.span inp s p q y (C z) qq rep ?_ _ _ ?_ ?_ _ ?_
 ·intro i
  have a:=sy i
  rw[uDBL] at a
  exact a
 ·intro i
  rw[ke,zvT,fee,sr,if_congr (st i) rfl rfl]
  rfl
 ·intro i;exact Nat.le_add_left _ _
 rw[rs]
 exact add_le_add le_rfl (by exact_mod_cast cap)
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendFinite60
end
section
section UnitBlendBill60
section EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49 ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
variable (P Q:I-> L[X]) (M:I->ℕ)
theorem uBiV (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (j:ℕ) (mj:∀i,j<=M i) (det:∀i k,X^j∣P i*Q k-Q i*P k):
 Cover (kernel P Q M) (fun _=>(11:ℝ)*j) (121*j):=by
 intro c
 let b:=j+∑i,M i
 have bi (i:I):M i<=b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j)=
  ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j=
   ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[znT P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 have paid:(j:ℝ)*(∑i,c i)^2<=∑n∈Finset.range b,fee (tie P Q M n) c Finset.univ:=by
  have core (n:ℕ) (nn:n∈Finset.range j):
   fee (tie P Q M n) c Finset.univ=(∑i,c i)^2:=by
   have h:∀i k,tie P Q M n i k:=by
    intro i k
    have u:=Finset.mem_range.mp nn
    exact ⟨lt_of_lt_of_le u (mj i),lt_of_lt_of_le u (mj k),
     (pow_dvd_pow X u).trans (det i k)⟩
   simp only[fee,row,h,ite_true,<-Finset.sum_mul,sq]
  have inc:Finset.range j⊆Finset.range b:=Finset.range_mono (by unfold b;omega)
  have part:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n=>fee (tie P Q M n) c Finset.univ)
   inc (fun n _ _=>zed (tie P Q M n) c (swap P Q M n) (merge P Q M n pq) _ (fun _ _ _ _=>Finset.mem_univ _))
  rw[Finset.sum_congr rfl core,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at part
  exact part
 rw[<-Finset.sum_mul]
 unfold fee at paid
 linarith only[paid,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg ((∑i,c i)+11))]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
namespace Sheet
variable {w G J m e:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
variable (v:Sheet w G J m e g B P Q)
include N v in
theorem uBVQ (hd:h.natDegree<=4) (room:2*m+14<=e)
 (eq:∀i,let y:=φ (P i)/φ (Q i);V(y) B=V(y) g^2*V(y) h^3*d.d2 y)
 (x:L) (j:ℕ) (q:∀i,(Q i).rootMultiplicity x<=j)
 (vh:∀i,4*j<=(form h 4 (P i) (Q i)).rootMultiplicity x)
 (det:∀i k,(X-C x)^j∣P i*Q k-Q i*P k)
 (k:Option L->I->ℕ) (ke:∀i,k (some x) i=11*j):
 fixes w G J m e g B P Q k (some x)/\covers w G m g P Q k (some x) (121*j):=by
 constructor
 ·intro i
  refine ⟨_,natDegree_map_le.trans v.bd,by simp[chart],fun _=>rfl,?_⟩
  intro u _
  have sec:=wgJ e v.bc (v.pd u) (some x)
  simp only[chart] at sec
  rw[ke,we4,up,dn,wgJ _ v.gc (v.pd u),sec,wsW (v.fn u)]
  by_cases bn:form B e (P u) (Q u)=0
  ·rw[bn,uni,map_zero];exact dvd_zero _
  rw[<-sub_zero (X:L[X]),<-C_0,<-le_rootMultiplicity_iff (wjY bn _ _),wsW bn]
  have r:=v.cleared N hd eq u
  have nz:=mul_ne_zero bn (pow_ne_zero (2*m+15) (v.qn u))
  rw[r] at nz
  have nz':=left_ne_zero_of_mul nz
  have nz'':=left_ne_zero_of_mul nz'
  have d0:=congrArg (rootMultiplicity x) r
  have hn:=fun a:L[X]=>show a^3≠0->a≠0 from fun e z=>e (by rw[z];simp)
  rw[rootMultiplicity_mul (mul_ne_zero bn (pow_ne_zero _ (v.qn u))),
   rootMultiplicity_mul nz,rootMultiplicity_mul nz',rootMultiplicity_mul nz'',
   u4t x (v.qn u),u4t x (v.qn u),u4t x (v.fn u),
   u4t x (hn _ (right_ne_zero_of_mul nz''))] at d0
  have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q u)) room
  rw[add_mul] at b d0
  have:=q u
  have:=vh u
  omega
 have hk:(fun i=>(k (some x) i:ℝ))=fun _=>(11:ℝ)*j:=by
  funext i;rw[ke,Nat.cast_mul,Nat.cast_ofNat]
 rw[covers,hk]
 apply uBiV _ _ _ (v.wmf _) j
 ·intro i;rw[capM,ke];omega
 intro i l
 change X^j∣shifted x (P i)*shifted x (Q l)-shifted x (Q i)*shifted x (P l)
 rw[<-map_mul,<-map_mul,<-map_sub]
 exact (uqU _ _ _).mpr (det i l)
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" =>mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" =>(fun i:↥U=>μ (P i))
local notation "q₀" =>(fun i:↥U=>μ (Q i))
open ube
def jRK (D:ubN) (H:ℕ) (W:Finset L) (P Q:K[X]):ℕ:=
 2*jU5 H (h D) (μ P) (μ Q)+∑v∈W,zvT D P Q v
private theorem uBB2 {W V:Finset L} (ws:W⊆V)
 (R:L[X]) (inc:R.roots.toFinset⊆V) (a:Option L->ℝ) (b:L->ℝ) (p:ℝ)
 (e:∀v,a (some v)=(if v∈W then b v else 0)+p*R.rootMultiplicity v):
 (∑x∈places V,a x)=a none+∑v∈W,b v+p*R.natDegree:=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
  (show Function.Injective (some:L->Option L) from fun _ _ h=>Option.some.inj h).injOn]
 simp_rw[e]
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum,zJn V R inc,
  <-Finset.sum_filter,show V.filter (·∈W)=W by ext v;simp;exact fun h=>ws h,add_assoc]
include NL in
private theorem FWH (ct:ChartNative47 D) (sh:Sheet w G J m e g A p₀ q₀) (room:2*m+14<=e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
  V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (k:Option L->↥U->ℕ) (ke:∀i:↥U,k (some v) i=0):
 fixes w G J m e g A p₀ q₀ k (some v)/\covers w G m g p₀ q₀ k (some v) 0:=by
 constructor
 ·have yes (i:↥U):ψ (μ (Q i))*(ψ (μ (P i))/ψ (μ (Q i)))=ψ (μ (P i)):=by
   have n:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
   exact mul_div_cancel₀ _ n
  exact qIJ NL v 0 0 p₀ q₀ _ ct.hc.le ct.fc sh.gd sh.bd room sh.qn (fun i=>sh.pq i v)
   (fun i=>ψ (μ (P i))/ψ (μ (Q i))) yes (fun i=>(eq i).1) (fun i=>(eq i).2)
   (Or.inl rfl) (fun i=>by rw[ke];split<;>rfl)
 rw[show (0:ℝ)=(↑(0:ℕ):ℝ)^2 by norm_num]
 apply uAsZ (sh.wmf (some v)) (fun i=>Nat.le_add_left _ _) 0 0
 intro i;rw[ke];split<;>rfl
include NL in
theorem uBgJ (ct:ChartNative47 D) (S:ubh D) (kcap:∀i,D.k i<=3)
 (ix:ℕ) (sh:Sheet (1048575+ix) G J m e g A p₀ q₀) (room:2*m+14<=e)
 (bj:2*G+3*(4*(1048575+ix)+(cost D+2))+(1048575+ix)<=J+2)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
  V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (W:Finset L) (rebate:ℕ) (qn:∀v∈W,∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0/\weI D (P j) (Q j)≠0)
 (sp:(∑v∈W,rootMultiplicity v (uho D))+rebate<=D.ResY.natDegree)
 (R:L[X]) (zero:∀x∈W,R.rootMultiplicity x=0)
 (q:∀x,0<R.rootMultiplicity x->∀i:↥U,(μ (Q i)).rootMultiplicity x<=R.rootMultiplicity x)
 (vh:∀i:↥U,R^4∣form (h D) 4 (μ (P i)) (μ (Q i)))
 (det:∀i j:↥U,R∣μ (P i)*μ (Q j)-μ (Q i)*μ (P j)):
 ∃δ:ℕ,δ<=4*ix+2/\∀s:ℝ,
  let M:=∑i:↥U,((jRK D (4*1048575+cost D+δ) W (P i) (Q i)+11*R.natDegree:ℕ):ℝ)
  2*s*(4*wz8 G m q₀+M)<=
   8*((e:ℝ)*G+m*J-m*e*(1048575+(ix:ℝ)))+4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(rebate:ℝ))+
    ((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree)+s^2*(2*wz8 G m q₀+M+zAi (1048575+ix) q₀):=by
 obtain ⟨δ,v,de,an,prim,rn,res,view⟩:=uc3.ug1.uCXX D ct ix
 let H:=4*1048575+cost D+δ
 let V:=(W∪R.roots.toFinset) ∪ Finset.univ.biUnion fun i:↥U=>(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset
 have inc (i:↥U):(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset⊆V:=
  fun x hx=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
 have ws:W⊆V:=Finset.subset_union_left.trans Finset.subset_union_left
 have incR:R.roots.toFinset⊆V:=Finset.subset_union_right.trans Finset.subset_union_left
 let k:Option L->↥U->ℕ
  | none,i=>2*jU5 H (h D) (μ (P i)) (μ (Q i))
  | some x,i=>(if x∈W then zvT D (P i) (Q i) x else 0)+11*R.rootMultiplicity x
 let b:Option L->ℝ
  | none=>4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)
  | some x=>(if x∈W then 4*(rootMultiplicity x (uho D):ℝ)+ur3 D x else 0)+121*R.rootMultiplicity x
 have both (x:Option L):fixes (1048575+ix) G J m e g A p₀ q₀ k x/\
  covers (1048575+ix) G m g p₀ q₀ k x (b x):=by
  cases x with
  | none=>
   refine uBT9 (P:=fun i=>μ (P i)) (Q:=fun i=>μ (Q i)) NL v prim an rn view sh ct.hc.le eq ?_
    (by omega) k (fun i=>rfl)
   intro i
   have n:Q i≠0:=fun h=>sh.qn i (by simp[h])
   rw[FBN D _ _ n]
   exact udI.mapped (sol i i.property).2
  | some x=>
   by_cases hx:x∈W
   ·simp only[b,if_pos hx,zero x hx,Nat.cast_zero,mul_zero,add_zero]
    exact uBT7 NL ct S kcap sh room eq x (qn _ hx) sol k (fun i=>by simp[k,hx,zero x hx])
   simp only[b,if_neg hx,zero_add]
   rcases Nat.eq_zero_or_pos (R.rootMultiplicity x) with z|pos
   ·rw[z,Nat.cast_zero,mul_zero]
    exact FWH NL ct sh room eq x k (fun i=>by simp[k,hx,z])
   refine sh.uBVQ NL ct.hc.le room (fun i=>(eq i).2) x _ (q x pos) ?_ ?_ k (fun i=>by simp[k,hx])
   ·intro i
    have ineq:form (h D) 4 (μ (P i)) (μ (Q i))≠0:=by
     have nz:Q i≠0:=by intro z;exact sh.qn i (by simp[z])
     rw[FBN D _ _ nz]
     exact udI.mapped (sol i i.property).2
    apply (le_rootMultiplicity_iff ineq).mpr
    rw[mul_comm 4,pow_mul]
    exact (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd R x) 4).trans (vh i)
   intro i j
   exact (pow_rootMultiplicity_dvd R x).trans (det i j)
 have kb:wvr V k=∑i:↥U,((jRK D H W (P i) (Q i)+11*R.natDegree:ℕ):ℝ):=by
  rw[wvr,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw[uBB2 ws R incR _ (fun x=>(zvT D (P i) (Q i) x:ℝ)) 11 (by intro x;simp[k])]
  simp[jRK,k]
 have bb:(∑x∈places V,b x)<=4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(rebate:ℝ))+((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree):=by
  rw[uBB2 ws R incR b (fun x=>4*(rootMultiplicity x (uho D):ℝ)+ur3 D x) 121
   (fun _=>rfl),Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum]
  change 4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+(_+_)+_<=_
  rw[<-add_assoc _ (∑v∈W,(ur3 D v:ℝ)) _]
  apply add_le_add_left
  rw[<-add_assoc,<-mul_add]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hsum:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
   ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(rebate:ℝ)<=20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14:=by
   have h:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
    ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(rebate:ℝ)+16*ix<=20*1048575+9*(cost D:ℝ)+9*δ+14:=by
    exact_mod_cast (show rootMultiplicity 0 (resultant v.f v.h 5 4)+
     (∑x∈W,rootMultiplicity x (uho D))+rebate+16*ix<=20*1048575+9*cost D+9*δ+14 by omega)
   linarith only[h]
  linarith only[hsum]
 refine ⟨δ,de,?_⟩
 intro s M
 have a:=sh.uCME V inc k b s (fun x _=>(both x).1) (fun x _=>(both x).2)
 rw[kb,Nat.cast_add,Nat.cast_ofNat] at a
 rw[add_assoc (8*_)]
 apply le_trans a
 exact add_le_add_left (add_le_add_right bb _) _
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendBill60
section UnitBlendIntake60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
open ube
attribute [local irreducible] Ndom
local notation "μ" =>mapRingHom ι
variable {U U₀:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:udI D U P S r t u g ix loss)
theorem uAz5 (D:ubN) (A:Finset I) (many:1476740<=A.card)
 (cap:∀i,D.k i<=3) (gap:udD.G_val D.W_F D.k A<82301):
 4*1476740+cost D<=(∑i∈A,uma D i)+318221+2*D.n3:=by
 have each (i:I) (hi:i∈A):
  1+(if D.k i=1 then 1 else 0)+3*(if D.k i=2 then 1 else 0)+
   5*(if 3<=D.k i then 1 else 0)<=uma D i+2*(if 3<=D.k i then 1 else 0)+(if D.k i=0 then 1 else 0):=by
  have:=cap i
  unfold uma
  split_ifs<;>omega
 have h:=Finset.sum_le_sum each
 simp only [Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one] at h
 simp only [Finset.sum_boole,Nat.cast_id] at h
 have h3:(A.filter fun i=>3<=D.k i).card<=D.n3:=by
  unfold ubN.n3
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 unfold udD.G_val at gap
 have lo:=D.hWF_lo
 unfold ubQ.ub2.cost
 norm_num[wY] at lo gap ⊢
 omega
include a in
theorem uCPE {j:K} (hj:j∈U) (δ:ℕ) {credit fee:ℕ}
 (many:4*1476740+credit<=(∑i∈uff D (P j) (S j*t) t,uma D i)+4*(ℓ+ucL D t)+fee):
 2*(4*1048575+cost D)+4*1476740+credit+8*(S j*t).natDegree+2*δ<=
  jRK D (4*1048575+cost D+δ) (udI.unJ D r t) (P j) (S j*t)+
  2*(4*r.natDegree+u.natDegree+5*t.natDegree)+4*(ℓ+ucL D t)+fee:=by
 let W:=udI.unJ D r t
 let F:=uff D (P j) (S j*t) t
 let B (v:L):=if (μ (P j)).eval v=u3w D v*(μ (S j*t)).eval v then uvq D v else 0
 have inc:F.image x⊆W:=by
  intro v hv
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
  exact (a.u8u hj hi).1
 have p (i:I) (hi:i∈F):uma D i<=B (x i):=by
  have he:=(Finset.mem_filter.mp hi).2.2
  have hit:(μ (P j)).eval (x i)=u3w D (x i)*(μ (S j*t)).eval (x i):=by
   rw[u3w,wfr.extend_apply]
   change ((P j).map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)*((S j*t).map ι).eval (ι (BinaryIRSProfile.domain i))
   rw[eval_map_apply,eval_map_apply,he,map_mul]
  rw[show B (x i)=uma D i by unfold B;rw[ite_eq_left hit,uvq,wfr.extend_apply]]
 have s₁:(∑i∈F,B (x i))<=∑v∈W,B v:=by
  rw[<-Finset.sum_image wfr.injOn]
  exact Finset.sum_le_sum_of_subset inc
 have p₁:=Finset.sum_le_sum p
 change 4*1476740+credit<=(∑i∈F,uma D i)+4*(ℓ+ucL D t)+fee at many
 have pay:4*1476740+credit<=(∑v∈W,B v)+4*(ℓ+ucL D t)+fee:=by clear * - many s₁ p₁;omega
 have deg:=natDegree_le_of_dvd a.gt a.tn
 have db:(∑v∈W,r51 D (P j) (S j*t) v)+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
  (weI D (P j) (S j*t)).natDegree:=a.uBOb hj
 unfold jRK jU5 zvT
 rw[FBN D (P j) (S j*t) (a.qn hj),coe_mapRingHom,natDegree_map,natDegree_map,
  Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold W B at pay
 rw[coe_mapRingHom] at pay
 unfold W at db
 omega
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendIntake60
end
section
section UnitBlendRoof60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
open udI ube ubY.ubh
attribute [local irreducible] Ndom
variable {s:ubh D} (f:Twin s)
include f in
theorem uCdS (r t:K[X]) (cap:∀i,D.k i<=3):
 (∑v∈udI.unJ D r t,ur3 D v)+56*D.n0+44*D.n1+198*D.n3<=
  56*2097152+40*D.n3+18*∑i∈ugY D,
   (f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
 let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
 have e:udI.unJ D r t⊆M:=Finset.filter_subset _ _
 apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
  (Finset.sum_le_sum_of_subset e) _) _) _).trans
 rw[wu5 M Finset.subset_union_left]
 have p0 (v:L) (hv:v∈away M):ur3 D v=0:=by
  have no:¬∃i:I,x i=v:=by
   rintro ⟨i,rfl⟩
   exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold ur3 Function.extend
  rw[dif_neg no]
 rw[Finset.sum_eq_zero p0,add_zero]
 let q (i:I):=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)
 have p (i:I):ur3 D (x i)+56*zero D i+44*one D i+198*three D i<=
  56+40*three D i+18*(if 2<=D.k i then q i else 0):=by
  rw[ur3,wfr.extend_apply]
  by_cases h3:3<=D.k i
  ·have hq:11<=q i:=f.wxJ i 11
    ((pow_dvd_pow_of_dvd (loc_factor i (uhr.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (uhr.wrN f))
   have:=cap i
   unfold u5u zero one three flag
   split_ifs<;>omega
  by_cases hi:2<=D.k i
  ·by_cases m:utl D i
   ·have hq:1<=q i:=by
     refine f.wxJ i 1 ?_
     rw[pow_one]
     by_cases os:i∈off s
     ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.u1a.zsp f)) _
     have inc:i∈jXv s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra nf
      exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
     exact (loc_factor _ _ inc).trans f.VCM
    unfold u5u zero one three flag
    split_ifs<;>omega
   unfold u5u zero one three flag
   split_ifs<;>omega
  unfold u5u zero one three flag
  split_ifs<;>omega
 have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,qK8,qRQ,qOl,
  Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
 rw[ugY,Finset.sum_filter]
 exact c
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {T r U:K[X]} {ix:ℕ}
theorem Xc0
 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix):
 (∑v∈udI.unJ D r T,ur3 D v)+56*D.n0+44*D.n1+158*D.n3+
  18*(2097166+12*r.natDegree+7*U.natDegree+18*T.natDegree+18*ix+5*ucL D T+
  5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)):=by
 obtain ⟨m⟩:=zL6 f fc tp jet ct nodes rn un ur rt cp d
 have p:=m.pool ∅ (by simp)
 rw[Finset.sum_empty,zero_add] at p
 have b:=m.deg
 unfold earmark at b
 have u:=FoN f H M ct (c:=0) (by simp)
 have k:=uCdS f r T cap
 clear*-p b u k
 omega
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitBlendRoof60
section UnitBlendTrim60
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
theorem uDKP (N d z r G w k L budget:ℝ)
 (n:72000000<=N) (dl:0<=d) (du:d<=8) (sl:0<=z) (su:z<=4*d+18)
 (rl:0<=r) (ru:r<=10400) (wl:0<=w) (wu:w<=1053375)
 (gn:0<=G) (gl:-33716<=G-d*w) (ll:0<=L) (lu:L<=15138404) (kl:N*L<=k)
 (win:2*(z/N)*(4*(N*G+d*(N*r))+k)<=
  budget+(z/N)^2*(2*(N*G+d*(N*r))+k+(N-1)*(N*w+2*(N*r)))):
 2*z*(4*(G+d*r)+L)<=
  budget+z^2*(w+2*r)+(G-d*w)/10000+150*d+200:=by
 have nn:0< N:=by linarith only [n]
 have dn:0<=d:=dl
 have z1:0<=z/N:=div_nonneg sl nn.le
 have z2:z/N<=2:=(div_le_iff₀ nn).mpr (by linarith only [n,su,du])
 have f:=mul_nonneg (sub_nonneg.mpr z2) z1
 have base:2*(z/N)*(4*(N*G+d*(N*r))+N*L)<=
  budget+(z/N)^2*(2*(N*G+d*(N*r))+N*L+N*(N*w+2*(N*r))):=by
  linarith only[win,mul_nonneg f (sub_nonneg.mpr kl),
   mul_nonneg (sq_nonneg (z/N)) (show 0<=N*w+2*(N*r) by positivity)]
 have norm:2*z*(4*(G+d*r)+L)<=budget+z^2*(w+2*r)+(z^2/N)*(2*(G+d*r)+L):=by
  field_simp at base ⊢
  linarith only[base]
 have dec:z^2/N<=(4*d+5)/1000000:=by
  apply (div_le_iff₀ nn).mpr
  have q:=mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl)
  have h:=mul_le_mul su su sl (by positivity)
  linarith only[q,h,mul_le_mul_of_nonneg_right n (sub_nonneg.mpr dl),n,dl]
 have prod:=mul_le_mul_of_nonneg_right dec (show 0<=2*(G+d*r)+L by positivity)
 have bot:2*(G+d*r)+L<=2*(G-d*w)+32500000:=by
  linarith only[lu,mul_le_mul_of_nonneg_left (show w+r<=1063775 by linarith only [wu,ru]) dn,du]
 have end1:=mul_le_mul_of_nonneg_left bot dn
 linarith only[norm,prod,end1,bot,mul_le_mul_of_nonneg_right du (show 0<=G-d*w+33716 by linarith only [gl]),gl,dl]
structure qrK (t w r L C:ℝ):Prop where
 lo:0<=L
 hi:L+8*r<=15100000
 slope:104*w+24*t+80*r+500<=8*L
 flat:C+200+324*w+360*r<36*L+23999900
 easy:10000*C+4000000+3056400*w+2256800*r+240000*t<364000*L
 edge:2*(10000*C+4000000+3056400*w+2256800*r+240000*t)<2*(364000*L)+15999*(w-3*t-6)
 hard:100*C+80000+36321*w+32562*r+2400*t<4020*L+439*(2*w-3*t-6)
theorem FTC {t w r L C:ℝ} (price:qrK t w r L C)
 (N d e G J k f δ:ℝ) (hd:0<=δ) (hm:δ<=19202)
 (nn:72000000<=N) (dl:d=0\/1<=d) (du:d<=8)
 (fl:0<=f) (fr:f<=r) (ru:r<=10400) (wl:1048575<=w) (wu:w<=1053375)
 (gn:0<=G) (gl:-33716<=G-d*w) (lead:d*w<=G\/2*(d*w)+w<=2*G+3*t+6) (em:e=2*d+14\/e=2*d+15/\2*(d*w)+2*w<=2*G+3*t+6)
 (jl:J<=2*G+13*w+3*t+5)
 (kl:N*(L+2*δ+8*f)<=k)
 (win:∀s:ℝ,2*s*(4*(N*G+d*(N*f))+k)<=
  8*(e*G+d*J-d*e*w)+C+36*δ+s^2*(2*(N*G+d*(N*f))+k+(N-1)*(N*w+2*(N*f)))):
 d=0/\G<=1000000/\G+t<=1120000/\(e<=14->2*G+3*t<=1800000):=by
 have dn:0<=d:=by rcases dl with h|h<;>linarith only[h]
 have rr:=fl.trans fr
 have ll:=price.lo
 have small (x:ℝ) (lo:0<=x) (hi:x<=18):=
  uDKP N d (4*d+x) f G w k (L+2*δ+8*f) (8*(e*G+d*J-d*e*w)+C+36*δ)
   nn dn du (by positivity) (by linarith only [hi]) fl (fr.trans ru) (by linarith only [wl]) wu gn gl (by positivity)
   (by linarith only[price.hi,fr,hm]) kl (win _)
 rcases dl with dz|dl
 ·subst d
  refine ⟨rfl,?_⟩
  have el:e<=15:=by rcases em with h|⟨h,_⟩<;>linarith only[h]
  have i:=small 18 (by norm_num) le_rfl
  have b:=mul_le_mul_of_nonneg_right el gn
  have g:G<=1000000:=by linarith only[i,price.flat,fr,b,hd]
  refine ⟨g,?_,?_⟩
  ·linarith only[i,price.easy,fr,b,price.hi,wu,ru,g,hd]
  intro e14
  have t16:=small 16 (by norm_num) (by norm_num)
  linarith only[t16,price.easy,rr,fr,price.hi,wl,ru,g,hd,mul_le_mul_of_nonneg_right e14 gn]
 have j0:=mul_le_mul_of_nonneg_left jl dn
 have jr:=mul_le_mul_of_nonneg_left fr dn
 exfalso
 rcases em with eq|⟨eq,bg⟩
 ·subst e
  have sl:0<=8*L-104*w-24*t-40-8*(1420/100-8)*r-150:=by linarith only[price.slope,rr]
  have peak:=small (1420/100) (by norm_num) (by norm_num)
  have delta:=mul_nonneg sl (sub_nonneg.mpr dl)
  rcases lead with h|h
  ·linarith only[peak,price.easy,fr,jr,j0,delta,h,hd,mul_nonneg dn hd]
  ·linarith only[peak,price.edge,fr,jr,j0,delta,h,hd,mul_nonneg dn hd]
 subst e
 have sl:0<=8*L-104*w-24*t-40-8*(161/10-8)*r-150:=by linarith only[price.slope,rr]
 have wt:3*t+6<=2*w:=by linarith only[price.slope,price.hi,wl,rr]
 linarith only[small (161/10) (by norm_num) (by norm_num),price.hard,bg,wt,fr,jr,j0,hd,mul_nonneg dn hd,
  mul_nonneg sl (sub_nonneg.mpr dl)]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
set_option maxHeartbeats 1850000
noncomputable def uw5 (t b u z ℓ J credit fee:ℝ):ℝ:=(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z))
noncomputable def u94 (t n m v i b u z J hG:ℝ):ℝ:=(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))
def uu9 (credit fee t n m v b u z i J ℓ hG limit:ℕ):Prop:=
 ℓ+J<=1476740/\qrK t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
  (uw5 t b u z ℓ J credit fee) (u94 t n m v i b u z J hG)
theorem u8O (credit fee t n m v b u z i J ℓ hG limit:ℤ) (h:ℓ+J<=1476740/\0<=(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z))/\(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z))+8*(b+z-limit)<=15100000/\
 104*(1048575+i)+24*t+80*(b+z-limit)+500<=8*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z))/\
 (4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-limit)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z))+23999900/\
 10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t<364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z))/\
 2*(10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t)<2*(364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z)))+15999*((1048575+i)-3*t-6)/\
 100*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-limit)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+credit-fee+11*(b+z))+439*(2*(1048575+i)-3*t-6)):
 ℓ+J<=1476740/\qrK t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
  (uw5 t b u z ℓ J credit fee) (u94 t n m v i b u z J hG):=by
 rcases h with ⟨j,a,c,d,e,f,edge,g⟩
 unfold uw5 u94
 refine ⟨j,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast a
 ·exact_mod_cast c
 ·exact_mod_cast d
 ·exact_mod_cast e
 ·exact_mod_cast f
 ·exact_mod_cast edge
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.ucH.Push
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open scoped Classical BigOperators
variable {L I:Type} [Field L] [CharP L 2] [Fintype I]
local notation (priority:=high) "X" =>Polynomial.X
theorem uCEZ {credit fee t n m v b u z i J ℓ hG limit:ℕ} (δ:ℕ) (de:δ<=4*i+2)
 {g A:L[X][X]} (c:Tier (1048575+i) (t+2) g A)
 (price:uu9 credit fee t n m v b u z i J ℓ hG limit)
 (sz:b+z<=10400) (ix:i<=4800)
 (Q:I->L[X]) (M:I->ℕ) (cp:ℕ) (large:72000000<=Fintype.card I)
 (dq:∀j,(Q j).natDegree+limit<=b+z)
 (signal:∀j,2*(4*1048575+t)+4*1476740+credit+2*δ+8*(Q j).natDegree+11*(b+z)<=M j+2*(4*b+u+5*z)+4*(ℓ+J)+fee)
 (charge:cp+56*n+44*m+158*v+18*(2097166+12*b+7*u+18*z+18*i+5*J+5*hG)<=
  56*2097152+18*(7*t+8*(n+m)))
 (win:∀s:ℝ,2*s*(4*wz8 c.G c.d Q+(∑j,(M j:ℝ)))<=
  8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+4*(20*1048575+9*(t:ℝ)-16*i+9*δ+14-((20*b+9*u+19*z:ℕ):ℝ))+
   (cp+121*((b:ℝ)+z))+s^2*(2*wz8 c.G c.d Q+(∑j,(M j:ℝ))+zAi (1048575+i) Q)):
 c.d=0/\c.G<=1000000/\c.G+t<=1120000/\(c.e<=14->2*c.G+3*t<=1800000):=by
 let N:ℝ:=Fintype.card I
 let f:ℝ:=(∑j,((Q j).natDegree:ℝ))/N
 have nn:72000000<=N:=by unfold N;exact_mod_cast large
 have np:0<N:=by linarith
 have fe:N*f=∑j,((Q j).natDegree:ℝ):=mul_div_cancel₀ _ np.ne'
 have s (j:I):((Q j).natDegree:ℝ)<=(b:ℝ)+z-limit:=
  le_sub_iff_add_le.mpr (by exact_mod_cast dq j)
 have fr:f<=(b:ℝ)+z-limit:=by
  apply (div_le_iff₀ np).mpr
  rw[mul_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using
   Finset.sum_le_sum (s:=Finset.univ) (fun j _=>s j)
 have a (j:I):uw5 t b u z ℓ J credit fee+2*δ+8*((Q j).natDegree:ℝ)<=(M j:ℝ):=by
  have p:2*(4*1048575+(t:ℝ))+4*1476740+credit+2*δ+8*(Q j).natDegree+11*((b:ℝ)+z)<=
   (M j:ℝ)+2*(4*(b:ℝ)+u+5*z)+4*((ℓ:ℝ)+J)+fee:=by exact_mod_cast signal j
  unfold uw5
  linarith only[p]
 have p:N*(uw5 t b u z ℓ J credit fee+2*δ+8*f)<=∑j,(M j:ℝ):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>a j)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-fe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw[mul_add,mul_left_comm N 8]
  exact h
 have cc:4*(20*1048575+9*(t:ℝ)-16*i+14-((20*b+9*u+19*z:ℕ):ℝ))+((cp:ℝ)+121*((b:ℝ)+z))<=u94 t n m v i b u z J hG:=by
  have q:(cp:ℝ)+56*n+44*m+158*v+18*(2097166+12*(b:ℝ)+7*u+18*z+18*i+5*J+5*hG)<=
   56*2097152+18*(7*(t:ℝ)+8*((n:ℝ)+m)):=by exact_mod_cast charge
  unfold u94
  push_cast
  linarith only[q]
 have dj:(c.d:ℝ)=0\/1<=(c.d:ℝ):=by exact_mod_cast (by omega:c.d=0\/1<=c.d)
 have ee:(c.e:ℝ)=2*c.d+14\/(c.e:ℝ)=2*c.d+15/\2*((c.d:ℝ)*(1048575+(i:ℝ)))+2*(1048575+(i:ℝ))<=2*c.G+3*t+6:=by
  have e0:=c.low
  have e1:=c.high
  exact_mod_cast (show c.e=2*c.d+14\/c.e=2*c.d+15/\2*(c.d*(1048575+i))+2*(1048575+i)<=2*c.G+3*t+6 from
   (by by_cases h:c.e=2*c.d+15;exact Or.inr ⟨h,by have:=c.bg h;omega⟩;left;omega))
 have jl:(c.J:ℝ)<=2*c.G+13*(1048575+(i:ℝ))+3*t+5:=by
  have h:=c.le
  exact_mod_cast (show c.J<=2*c.G+13*(1048575+i)+3*t+5 by omega)
 have ru:(b:ℝ)+z-limit<=10400:=by
  have k:(b:ℝ)+z<=10400:=by exact_mod_cast sz
  linarith only[k,Nat.cast_nonneg (α:=ℝ) limit]
 have h:=FTC price.2 N c.d c.e c.G c.J _ f δ (by positivity) (by exact_mod_cast (show δ<=19202 by clear * - de ix;omega)) nn dj (by exact_mod_cast c.dm)
  (by unfold f;positivity) fr ru (by exact_mod_cast (show 1048575<=1048575+i by clear * -;omega)) (by exact_mod_cast (by clear * - ix;omega:1048575+i<=1053375))
  (by positivity) (by
   have hh:(c.d:ℝ)*(1048575+(i:ℝ))<=(c.G:ℝ)+33716:=by exact_mod_cast c.lead.1
   linarith only[hh]) (by
   rcases c.lead.2 with hh|hh
   ·left;exact_mod_cast hh
   ·right
    have h:(2:ℝ)*(c.d*(1048575+(i:ℝ)))+(1048575+(i:ℝ))<=2*c.G+3*((t:ℝ)+2):=by exact_mod_cast hh
    linarith only[h]) ee jl p
 have g:=h (by
  intro s
  have y:=win s
  have y':2*s*(4*wz8 c.G c.d Q+(∑j,(M j:ℝ)))<=
   8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+u94 t n m v i b u z J hG+36*δ+
   s^2*(2*wz8 c.G c.d Q+(∑j,(M j:ℝ))+zAi (1048575+i) Q):=by
   linarith only [y,cc]
  simpa only [wz8,zAi,Nat.cast_add,Nat.cast_ofNat,fe] using y')
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
open ube
attribute [local irreducible] Ndom
local notation "μ" =>mapRingHom ι
variable {U U₀:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:udI D U P S r t u g ix loss)
include NL a in
theorem uAzN {limit credit fee:ℕ} {B A:BiPoly L}
 (ct:ChartNative47 D) (s:ubh D) (cap:∀i,D.k i<=3)
 (clean:∀j∈U,IsCoprime (S j) D.ResY)
 (red:∀j∈U,(S j).natDegree+limit<=r.natDegree)
 (sub:U₀⊆U) (large:72000000<=U₀.card)
 (strong:∀j∈U₀,4*1476740+credit<=(∑i∈uff D (P j) (S j*t) t,uma D i)+4*(ℓ+ucL D t)+fee)
 (costs:(∑v∈udI.unJ D r t,ur3 D v)+56*D.n0+44*D.n1+158*D.n3+
  18*(2097166+12*r.natDegree+7*u.natDegree+18*t.natDegree+18*ix+5*ucL D t+
  5*(EuclideanDomain.gcd t (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)))
 (price:uu9 credit fee (cost D) D.n0 D.n1 D.n3 r.natDegree u.natDegree t.natDegree ix
  (ucL D t) ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit)
 (fund:uol (cost D) r.natDegree t.natDegree ix)
 (c:Tier (1048575+ix) (cost D+2) B A)
 (sh:Sheet (1048575+ix) c.G c.J c.d c.e B A
  (fun j:↥U₀=>μ (P j)) (fun j:↥U₀=>μ (S j*t)))
 (eq:∀j:↥U₀,let y:=ψ (μ (P j))/ψ (μ (S j*t))
  V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) B)^2*(V(y) (h D))^3*dL.d2 y):
 c.d=0/\c.G<=1000000/\c.G+cost D<=1120000/\(c.e<=14->2*c.G+3*cost D<=1800000):=by
 let W:=udI.unJ D r t
 let R:=μ (r*t)
 have rd:R.natDegree=r.natDegree+t.natDegree:=by
  unfold R
  rw[coe_mapRingHom,natDegree_map,natDegree_mul a.rn a.tn]
 have zR:∀v∈W,R.rootMultiplicity v=0:=by
  intro v hv
  obtain ⟨_,hr,ht⟩:=Finset.mem_filter.mp hv
  apply rootMultiplicity_eq_zero
  change (μ (r*t)).eval v≠0
  rw[map_mul,eval_mul]
  exact mul_ne_zero hr ht
 have qR (v:L) (pos:0<R.rootMultiplicity v) (j:↥U₀):
  (μ (S j*t)).rootMultiplicity v<=R.rootMultiplicity v:=by
  have x:=a.base _ (sub j.property)
  have rn:R≠0:=udI.mapped (mul_ne_zero a.rn a.tn)
  have nv:R.eval v=0:=(rootMultiplicity_pos rn).mp pos
  have sn:(μ (S j)).eval v≠0:=by
   obtain ⟨i,k,eq⟩:=(x.2.2.2.2.2.mul_right x.2.2.2.2.1).map μ
   intro h
   have c:=congrArg (eval v) eq
   unfold R at nv
   simp only[eval_add,eval_mul,h,nv,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have nz:μ (S j*t)≠0:=udI.mapped (mul_ne_zero x.1 a.tn)
  rw[map_mul] at nz ⊢
  rw[rootMultiplicity_mul nz,rootMultiplicity_eq_zero (show ¬(μ (S j)).IsRoot v from sn),zero_add]
  exact (le_rootMultiplicity_iff rn).mpr ((pow_rootMultiplicity_dvd _ _).trans
   (map_dvd μ (dvd_mul_left t r)))
 have hR (j:↥U₀):R^4∣form (h D) 4 (μ (P j)) (μ (S j*t)):=by
  rw[FBN D _ _ (mul_ne_zero (a.base _ (sub j.property)).1 a.tn)]
  unfold R
  rw[<-map_pow]
  apply _root_.map_dvd μ
  rw[mul_pow]
  have cop:IsCoprime (r^4) (t^4):=a.rt.pow_left.pow_right
  apply cop.mul_dvd
  ·obtain ⟨M,hm,_⟩:=a.rm _ (sub j.property)
   rw[hm,mul_assoc];exact dvd_mul_right _ _
  obtain ⟨M,hm,_⟩:=a.tm _ (sub j.property)
  rw[hm,mul_assoc];exact dvd_mul_right _ _
 have dR (j k:↥U₀):R∣μ (P j)*μ (S k*t)-μ (S j*t)*μ (P k):=by
  rw[<-map_mul,<-map_mul,<-map_sub]
  apply _root_.map_dvd μ
  by_cases z:j=k
  ·rw[z,mul_comm (P k) (S k*t),sub_self];exact dvd_zero _
  have dv:=(a.pair _ (sub j.property) _ (sub k.property) (fun h=>z (Subtype.ext h))).2
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  convert mul_dvd_mul dv (dvd_refl t) using 1
  ring
 obtain ⟨δ,de,win⟩:=uBgJ (P:=P) (Q:=fun j=>S j*t) (U:=U₀) NL ct s cap ix sh c.low c.ge eq
  W (20*r.natDegree+9*u.natDegree+19*t.natDegree) (fun _ hv j hj=>a.uBOc clean hv j (sub hj)) (fun j hj=>a.graph j (sub hj))
  ((Nat.add_le_add_left (by omega) _).trans a.uBOd) R zR qR hR dR
 let M (j:↥U₀):=jRK D (4*1048575+cost D+δ) W (P j) (S j*t)+11*(r.natDegree+t.natDegree)
 refine uCEZ δ de c price fund.mix fund.ilo (fun j:↥U₀=>μ (S j*t)) M _ (by simpa using large)
  ?_ ?_ costs ?_
 ·intro j
  rw[coe_mapRingHom,natDegree_map,natDegree_mul (a.base _ (sub j.property)).1 a.tn]
  have:=red _ (sub j.property)
  omega
 ·intro j
  rw[coe_mapRingHom,natDegree_map]
  have k:=uCPE a (sub j.property) δ (strong j j.property)
  unfold M W
  omega
 intro z
 rw[Nat.cast_sum]
 have w:=win z
 rw[rd,Nat.cast_add r.natDegree t.natDegree] at w
 exact w
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
open ugi
open ugW (zcop zmap)
theorem xc6 (U:Finset K) (P S:K->K[X]) (t:K[X]) (nn:t≠0)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+t.natDegree/\∀y∈V,IsCoprime t (P y):=by
 let roots:=(t.map ι).roots.toFinset
 let bad (x:L):=U.filter fun y=>zmap x (P y)=0
 have tn:t.map ι≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr nn
 have bound (x:L) (hx:x∈roots):(bad x).card<=1:=by
  have tx:zmap x t=0:=(mem_roots tn).mp (Multiset.mem_toFinset.mp hx)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have a:=((zcop _ _).mp (pair i (Finset.mem_filter.mp hi).1 j
   (Finset.mem_filter.mp hj).1 ne) x).resolve_left (not_not.mpr tx)
  apply a
  rw[map_add,map_mul,map_mul,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,
   zero_mul,zero_mul,zero_add]
 have count:roots.card<=t.natDegree:=(Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans natDegree_map_le)
 have cut:(roots.biUnion bad).card<=t.natDegree:=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)).trans (by simpa using count)
 refine ⟨U \ roots.biUnion bad,Finset.sdiff_subset,?_,?_⟩
 ·have c:U.card<=(U \ roots.biUnion bad).card+(roots.biUnion bad).card:=
   Finset.card_le_card_sdiff_add_card
  omega
 intro i hi
 obtain ⟨hu,ne⟩:=Finset.mem_sdiff.mp hi
 apply (zcop _ _).mpr
 intro x
 by_cases tx:zmap x t=0
 ·right
  intro hz
  exact ne (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots tn).mpr tx),
   Finset.mem_filter.mpr ⟨hu,hz⟩⟩)
 ·exact Or.inl tx
theorem uCXo {p q A B c T:K[X]} (D:ubN)
 (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
 :
  uff D p (q*T) T⊆uff D A B T:=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
    rw[eval_mul];exact mul_ne_zero (usH unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
   exact Finset.mem_filter.mpr ⟨m,tn,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
theorem uDgt {ℓ:ℕ} {p q A B c T:K[X]} (D:ubN)
 (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
 (many:4*1476740+cost D<=(∑i∈uff D p (q*T) T,uma D i)+4*(ℓ+ucL D T)+(318221+2*D.n3)):
 4*1476740+cost D<=(∑i∈uff D A B T,uma D i)+4*(ℓ+ucL D T)+(318221+2*D.n3):=by
 have sub:uff D p (q*T) T⊆uff D A B T:=by
  intro i hi
  obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
  have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[eval_mul];exact mul_ne_zero (usH unit i) tn
  rw[qb,eval_mul] at n
  rw[pa,qb,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
  exact Finset.mem_filter.mpr ⟨m,tn,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
 exact le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset sub) _) _)
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlendTrim60
section UnitBlendRecover60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
open ugi
include N NL in
theorem FiE {ℓ bonus:ℕ} (x:Pin f w g P Az) {B:K->K[X]} (ch:Chosen u g B)
 (U:Finset K) (sub:U⊆u.V) (many:60000000000<=U.card)
 (inj:Set.InjOn u.wes ↑U)
 (M:K[X])
 (ct:ChartNative47 (x.d u.z u.hz.mem).D)
 (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
 (s:ubh (x.d u.z u.hz.mem).D)
 (k:∀i,(x.d u.z u.hz.mem).D.k i<=3)
 (res50:∀n:ugW.Normal (x.d u.z u.hz.mem).D v.t,
  u3g (x.d u.z u.hz.mem).D v.t n.G)
 (pr:ugW (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
  (uez.excess v u.z) (2241+ℓ+ucL (x.d u.z u.hz.mem).D v.t))
 (pair:∀i∈U,∀l∈U,i≠l->IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i))
 (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
 (cut:ℕ) (red:∀y∈U,cut<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
 (price:let D:=(x.d u.z u.hz.mem).D;uu9 (cost D) (318221+2*D.n3) (cost D) D.n0 D.n1 D.n3 (p.r u.z).natDegree M.natDegree v.t.natDegree (uez.excess v u.z)
  (ucL D v.t) ℓ (EuclideanDomain.gcd v.t (D.gj 0)).natDegree cut)
 (costs:let D:=(x.d u.z u.hz.mem).D;(∑v∈udI.unJ D (p.r u.z) v.t,ur3 D v)+56*D.n0+44*D.n1+158*D.n3+
  18*(2097166+12*(p.r u.z).natDegree+7*M.natDegree+18*v.t.natDegree+18*(uez.excess v u.z)+5*ucL D v.t+
  5*(EuclideanDomain.gcd v.t (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)))
 (strong:let D:=(x.d u.z u.hz.mem).D
  ∀y∈U,4*1476740+cost D<=(∑i∈uff D (u.numer y) (p.r y*v.t) v.t,uma D i)+
   4*(ℓ+ucL D v.t)+(318221+2*D.n3))
 (gain:let D:=(x.d u.z u.hz.mem).D
  ∀y∈U,5*1478981+8*(cut+bonus)<=
   5*((uff D (u.numer y) (p.r y*v.t) v.t).card+zce D ℓ v.t)+
   8*(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
 (ok:wwI s (p.r u.z) v.t M (uez.excess v u.z) cut ℓ bonus):
 let D:=(x.d u.z u.hz.mem).D
 ∃ V:Finset RatK,V⊆U.image u.wes/\73000000<=V.card/\U.card<=V.card+1250000/\
  ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V/\g.natDegree=0/\A.natDegree<=15/\(g.coeff 0).natDegree<=1000000/\(A.coeff 14).natDegree+(g.coeff 0).natDegree+cost D<=2700000/\(A.coeff 14).natDegree<=1600000/\
   (A.natDegree<=14->2*(g.coeff 0).natDegree+3*cost D<=1800000/\(A.coeff 14).natDegree<=752000):=by
 intro D
 obtain ⟨W,sw,m,A,E',G,a,divs⟩:=uCbs ct tp res50 pr pair
 have n:59000000000<=W.card:=by have:=ok.funds.zlo;omega
 have di (y:K) (hy:y∈W):u.u6P y (A y) (E' y*v.t):=by
  obtain ⟨c,cn,cp,ea,eb⟩:=divs y hy
  refine ⟨c,cn,cp,ea,?_⟩
  change p.r y*v.t=_
  rw[eb,mul_assoc]
 have safe (y:K) (hy:y∈W):IsCoprime (E' y) D.ResY:=by
  obtain ⟨c,_,_,_,eb⟩:=divs y hy
  exact (clean y (sw hy)).of_isCoprime_of_dvd_left ⟨c,eb.trans (mul_comm _ _)⟩
 have entire (y:K) (hy:y∈W):(E' y).natDegree+(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree<=(p.r u.z).natDegree:=by
  obtain ⟨c,cn,_,ea,eb⟩:=divs y hy
  let h:=EuclideanDomain.gcd (p.r y) (u.numer y)
  have ha:h∣c*A y:=by rw[<-ea];exact EuclideanDomain.gcd_dvd_right _ _
  have hb:h∣c*E' y:=by rw[<-eb];exact EuclideanDomain.gcd_dvd_left _ _
  have hc:h∣c:=by
   obtain ⟨m,n,eq⟩:=a.cop y hy
   have w:=dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)
   rwa [show m*(c*A y)+n*(c*E' y)=c*(m*A y+n*E' y) by ring,eq,mul_one] at w
  have lm:=natDegree_le_of_dvd hc cn
  unfold h at lm
  have dd:=(pr.base y (sw hy)).2.1
  rw[eb,natDegree_mul cn (a.base y hy).1] at dd
  omega
 have cap (y:K) (hy:y∈W):(E' y).natDegree+cut<=(p.r u.z).natDegree:=
  (Nat.add_le_add_left (red y (sw hy)) _).trans (entire y hy)
 have zz6 (y:K) (hy:y∈W):5*1478981+8*(cut+bonus)+8*(E' y).natDegree<=
  5*((uff D (A y) (E' y*v.t) v.t).card+zce D ℓ v.t)+8*(p.r u.z).natDegree:=by
  obtain ⟨l,_,_,ea,eb⟩:=di y hy
  have step:=Finset.card_le_card (uCXo D ea (show p.r y*v.t=l*(E' y*v.t) from eb)
   (pr.base y (sw hy)).2.2.1)
  have paid:=gain y (sw hy)
  have room:=entire y hy
  clear*-step paid room
  dsimp only [D] at *
  omega
 obtain ⟨V,sv,mv,keep71,B₀,a₀,recov,ad,bd⟩:=u.uDGj N NL x ch W (sw.trans sub) n (inj.mono (show (↑W:Set K)⊆↑U from sw))
  A E' di M G ct s k a safe cut cap zz6 ok
 change Recovered d D.f1 D.f0 B₀ a₀ 1300 V at recov
 obtain ⟨T,ts,nt,tracked⟩:=recov.clean
 have iw:=inj.mono (show (↑W:Set K)⊆↑U from sw)
 obtain ⟨Y₁,ys₁,cy,ys'⟩:=labels iw (ts.trans sv)
 obtain ⟨Y₀,yy,ny,pure⟩:=xc6 Y₁ u.numer p.r v.t a.tn (fun i hi j hj=>
  pair i (sw (ys₁ hi)) j (sw (ys₁ hj)))
 have ys:=yy.trans ys₁
 have large:72000000<=Y₀.card:=by have:=ok.funds.zlo;omega
 let R:=fun i:↥Y₀=>μ (A i)
 let S':=fun i:↥Y₀=>μ (E' i*v.t)
 let y:=fun i:↥Y₀=>ψ (R i)/ψ (S' i)
 have valid (i:↥Y₀):=u.u93 (sub (sw (ys i.property))) (di i (ys i.property))
 have up (i:↥Y₀):
  y i=liftRat K L (u.wes i)/\
  V(y i) (a₀.map μ)≠0/\
  V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i)/\
  V(y i) (B₀.map μ)=(V(y i) (a₀.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
  promote N NL (valid i).2.1 (valid i).1 (u.zTt N x (sub (sw (ys i.property))))
   (tracked _ (ys' i (yy i.property)))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a₀.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 obtain ⟨c,ctop⟩:=qlL gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
  (show 1048575<=1048575+uez.excess v u.z from Nat.le_add_right _ _)
  (show cost D+2<=372002 from Nat.add_le_add_right ok.funds.thi 2)
 have sh:Sheet (1048575+uez.excess v u.z) c.G c.J c.d c.e (a₀.map μ) (B₀.map μ) R S':=by
  refine c.assemble recov.jet.gn recov.rel
   (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (valid i).2.1)
   ?_ ?_ (fun i=>(up i).2.1) ?_
  ·intro i
   obtain ⟨l,_,_,ea,_⟩:=di i (ys i.property)
   have cop:IsCoprime (A i) v.t:=(pure i i.property).symm.of_isCoprime_of_dvd_left
    ⟨l,ea.trans (mul_comm _ _)⟩
   exact ((a.cop i (ys i.property)).mul_right cop).map μ
  ·intro i
   change ((A i).map ι).natDegree<=_+((E' i*v.t).map ι).natDegree
   rw[natDegree_map,natDegree_map]
   exact (valid i).2.2
  intro i j e
  change y i=y j at e
  rw[(up i).1,(up j).1] at e
  exact Subtype.ext (iw (ys i.property) (ys j.property) ((liftRat K L).injective e))
 have better (i:K) (hi:i∈Y₀):4*1476740+cost D<=
  (∑j∈uff D (A i) (E' i*v.t) v.t,uma D j)+4*(ℓ+ucL D v.t)+(318221+2*D.n3):=by
  obtain ⟨l,_,_,ea,eb⟩:=di i (ys hi)
  exact uDgt (ℓ:=ℓ) D ea (show p.r i*v.t=l*(E' i*v.t) from eb)
   (pr.base i (sw (ys hi))).2.2.1 (strong _ (sw (ys hi)))
 obtain ⟨h,sg,shh,s14⟩:=uAzN NL a ct s k safe cap ys large better costs price ok.funds c sh
  (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[natDegree_map_eq_of_injective mi,h] at ad' bd'
 refine ⟨V,sv.trans (Finset.image_mono _ sw),mv,by have:=ok.funds.zlo;omega,B₀,a₀,recov,Nat.eq_zero_of_le_zero ad',bd',?_⟩
 have alpha:(a₀.coeff 0).natDegree<=c.G:=by
  by_cases na:a₀.coeff 0=0
  ·rw[na,natDegree_zero];exact Nat.zero_le _
  have nz:(a₀.map μ).coeff 0≠0:=by
   rw[coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr na
  have z:=c.gc 0 nz
  rw[coeff_map,zero_mul,add_zero,coe_mapRingHom,natDegree_map] at z
  exact z
 have tight76 (ba:B₀.natDegree<=14):2*c.G+3*cost D<=1800000:=
  s14 (ctop (natDegree_map_le.trans ba) h)
 dsimp only [D] at tight76
 refine ⟨alpha.trans sg,?_⟩
 dsimp only [D]
 have upper71:=ok.funds.thi
 by_cases top:B₀.coeff 14=0
 ·rw[top,natDegree_zero]
  refine ⟨by omega,by omega,fun ba=>?_⟩
  have:=tight76 ba
  omega
 have nz:(B₀.map μ).coeff 14≠0:=by
  rw[coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr top
 have z:=c.bc 14 nz
 rw[coeff_map,coe_mapRingHom,natDegree_map] at z
 have le:=c.le
 dsimp only [D] at le
 refine ⟨by omega,by omega,fun ba=>?_⟩
 have:=tight76 ba
 omega
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlendRecover60
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
open ugi
section
set_option maxHeartbeats 1600000 in
theorem uCGW {F:Type} [Field F] [CharP F 2]
 {d:Hasse (FractionRing F[X])} (na:Native (F:=F) d)
 (A a h:F[X][X]) (P Q R T:F[X]) (y:FractionRing F[X])
 (ad:a.natDegree=0) (bd:A.natDegree<=14) (hd:h.natDegree<=4)
 (nz:Q≠0) (rn:R≠0) (tn:T≠0) (cop:IsCoprime P Q)
 (ye:algebraMap F[X] _ Q*y=algebraMap F[X] _ P)
 (ej:eval₂RingHom (algebraMap F[X] _) y A=
  (eval₂RingHom (algebraMap F[X] _) y a)^2*(eval₂RingHom (algebraMap F[X] _) y h)^3*d.d2 y)
 (four:∃w:F[X],R=w^4) (qt:T∣Q) (qr:Q∣R*T)
 (cr:IsCoprime R T) (ca:IsCoprime R (A.coeff 14)):
 2*Q.natDegree<=R.natDegree+2*T.natDegree:=by
 let mapK:=algebraMap F[X] (FractionRing F[X])
 obtain ⟨D,qd⟩:=qt
 have dn:D≠0:=right_ne_zero_of_mul (qd ▸ nz:T*D≠0)
 have rd:D∣R:=by rw[qd,mul_comm T] at qr;exact (mul_dvd_mul_iff_right tn).mp qr
 have dt:=cr.of_isCoprime_of_dvd_left rd
 have dp:IsCoprime D P:=cop.symm.of_isCoprime_of_dvd_left ⟨T,qd.trans (mul_comm _ _)⟩
 have ac:=ca.of_isCoprime_of_dvd_left rd
 have dc:IsCoprime D (Push.form A 14 P Q):=by
  rw[Push.form,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one]
  have u:D∣∑ i∈Finset.range 14,A.coeff i*P^i*Q^(14-i):=by
   apply Finset.dvd_sum
   intro k hk
   exact dvd_mul_of_dvd_right ((show D∣Q from ⟨T,qd.trans (mul_comm _ _)⟩).trans
    (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne')) _
  obtain ⟨x,xx⟩:=u
  rw[xx,add_comm,mul_comm D]
  exact (ac.mul_right dp.pow_right).add_mul_right_right _
 have dv:Q∣R*T^4:=qr.trans (mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 obtain ⟨U,hu⟩:=dv
 have rd2:mapK (R*T^4)*d.d2 y=mapK (hasseDeriv 2 (U*P)):=by
  have uu:mapK (R*T^4)*y=mapK (U*P):=by
   rw[hu,mul_comm Q,map_mul,mul_assoc,show mapK Q*y=mapK P from ye,map_mul]
  have e:=congrArg d.d2 uu
  rw[d.m2,na.map2 (U*P)] at e
  obtain ⟨w,q⟩:=four
  rw[q,<-mul_pow,map_pow] at e ⊢
  simpa only[(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,add_zero] using e
 have hdiv:Q^2∣R*T^4*Push.form A 14 P Q:=by
  refine ⟨Push.form a 0 P Q ^2*Push.form h 4 P Q ^3*hasseDeriv 2 (U*P),?_⟩
  apply IsFractionRing.injective F[X] (FractionRing F[X])
  change mapK _=mapK _
  simp only [map_mul,map_pow] at rd2 ⊢
  rw[
   wsG _ _ bd nz ye,wsG _ _ ad.le nz ye,wsG _ _ hd nz ye,ej,<-rd2]
  ring
 have hd2:D^2∣R:=by
  apply ((dt.pow_right (n:=4)).mul_right dc).pow_left.dvd_of_dvd_mul_right
  rw[<-mul_assoc]
  exact (pow_dvd_pow_of_dvd (show D∣Q from ⟨T,qd.trans (mul_comm _ _)⟩) _).trans hdiv
 have u:=natDegree_le_of_dvd hd2 rn
 rw[natDegree_pow] at u
 rw[qd,natDegree_mul tn dn]
 omega
include N NL in
theorem uD1A {ℓ:ℕ} (x:Pin f w g P Az)
 (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.wes ↑U) (M:K[X]) (ur68:M∣p.r u.z)
 (limit:ℕ) (cut:∀y∈U,limit<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
 (pr:ugW (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
  (uez.excess v u.z) (2241+(x.d u.z u.hz.mem).D.n0+ucL (x.d u.z u.hz.mem).D v.t))
 (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime v.t (u.numer i*p.r j+u.numer j*p.r i))
 (tz:v.t.natDegree<=5000)
 (strong:let D:=(x.d u.z u.hz.mem).D
  ∀y∈U,1476740<=(uff D (u.numer y) (p.r y*v.t) v.t \
   (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D v.t)
 (V:Finset RatK) (sv:V⊆U.image u.wes) (many:73000000<=V.card)
 (A a:BiPoly K)
 (recov:let D:=(x.d u.z u.hz.mem).D
  Recovered d D.f1 D.f0 A a 1300 V)
 (hq:q=1\/q=2) (ad:a.natDegree=0) (bd:A.natDegree<=15) (sz:(a.coeff 0).natDegree<=1000000/\(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost (x.d u.z u.hz.mem).D<=2700000) (tu:cost (x.d u.z u.hz.mem).D<=372000)
 (ct:ChartNative47 (x.d u.z u.hz.mem).D):
 let D:=(x.d u.z u.hz.mem).D
 let W:=1048575+uez.excess v u.z
 ∃Y₀:Finset K,70000000<=Y₀.card/\
 ∃R S:(↥Y₀)->L[X],∃c:Vert W (cost D) (a.map μ) (A.map μ),
  Sheet W c.G c.J 0 c.e (a.map μ) (A.map μ) R S/\
  (∀i,(S i).natDegree<=(p.r u.z).natDegree-limit+v.t.natDegree)/\
  (∀i,let y:=ψ (R i)/ψ (S i)
   V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y/\
   V(y) (A.map μ)=(V(y) (a.map μ))^2*(V(y) (D.f1.map μ))^3*dL.d2 y)/\
  (∀i,zzJ D v.t (R i) (S i) ℓ)/\
  (∀i,zI4 (D.f1.map μ) (a.map μ) (μ v.t) (S i))/\
  (∀i,Push.form (D.f1.map μ) 4 (R i) (S i)≠0)/\wkH D v.t (p.r u.z) M ℓ R S/\
   (((∀z:K,∃w:K[X],p.r z=w^4)\/(∀j∈U,(p.r u.z).natDegree<=(EuclideanDomain.gcd (p.r j) (u.numer j)).natDegree))->c.e=14->∀i,
    2*(S i).natDegree<=(p.r u.z).natDegree+2*v.t.natDegree):=by
 intro D W
 change Recovered d D.f1 D.f0 A a 1300 V at recov
 obtain ⟨T,ts,n,tracked⟩:=recov.clean
 obtain ⟨Y₁,ys₁,cy,ys'₁⟩:=labels inj (ts.trans sv)
 have n₀:a.coeff 0≠0:=by
  simpa only [ad] using (show a.coeff a.natDegree≠0 from leadingCoeff_ne_zero.mpr recov.jet.gn)
 obtain ⟨N₀⟩:=ugW.uAi7 ct tp
 obtain ⟨Y₂,s₂,n₂,pm⟩:=N₀.trim Y₁ u.numer p.r
  (fun i hi=>(pr.base _ (ys₁ hi)).2.2.2.2.1)
  (fun i hi j hj=>pair i (ys₁ hi) j (ys₁ hj))
 obtain ⟨Y₃,s₃,n₃,pc⟩:=N₀.uDyo Y₂ u.numer p.r
  (fun i hi j hj=>pair i (ys₁ (s₂ hi)) j (ys₁ (s₂ hj)))
 let top71:=if A.coeff 14=0 then (1:K[X]) else A.coeff 14
 have n71:top71≠0:=by dsimp only[top71];split_ifs with h;exact one_ne_zero;exact h
 have d71:top71.natDegree<=(A.coeff 14).natDegree:=by unfold top71;split<;>simp
 obtain ⟨Y₀,s₀,ns,clean0⟩:=p.clean hq Y₃ (D.gj 2*a.coeff 0*top71) (mul_ne_zero (mul_ne_zero D.ucc n₀) n71)
 have clean (i:K) (h:i∈Y₀):IsCoprime (p.r i) (D.gj 2*a.coeff 0):=(clean0 i h).of_mul_right_left
 have csub:Y₀⊆Y₁:=s₀.trans (s₃.trans s₂)
 have ys:=csub.trans ys₁
 have mys:Y₀.card>=70000000:=by
  have b:=(degABC D).1
  have t:=natDegree_mul_le (p:=D.gj 2) (q:=a.coeff 0)
  have t71:=natDegree_mul_le (p:=D.gj 2*a.coeff 0) (q:=top71)
  have size71:(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost D<=2700000:=sz.2
  change cost D<=372000 at tu
  omega
 choose R S cop sn eq cap max hit more using fun i:↥Y₀=>u.one44 pr strong sub (ys i.property) limit (cut i (ys i.property))
 let r:=fun i:↥Y₀=>μ (R i)
 let s:=fun i:↥Y₀=>μ (S i)
 let y:=fun i:↥Y₀=>ψ (r i)/ψ (s i)
 have up (i:↥Y₀):
  y i=liftRat K L (u.wes i)/\
  V(y i) (a.map μ)≠0/\
  V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i)/\
  V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
  promote N NL (sn i) (eq i) (u.zTt N x (sub (ys i.property)))
   (tracked _ (ys'₁ i (csub i.property)))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 obtain ⟨c⟩:=qX1 gn ((natDegree_map_eq_of_injective mi a).trans ad) (natDegree_map_le.trans bd)
  (show 1048575<=W from Nat.le_add_right _ _) (tu.trans (by decide))
 have eqs (i:↥Y₀):(s i).natDegree=(S i).natDegree:=natDegree_map_eq_of_injective (ι).injective _
 have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (r i) (s i)≠0:=by
  have hd:(D.f1.map μ).natDegree=4:=ct.hc
  apply zY9 ((_root_.map_ne_zero_iff μ mi).mpr (sn i)) hd.le
  change V(y i) (D.f1.map μ)≠0
  rw[(up i).1,<-urU]
  exact (_root_.map_ne_zero _).mpr (u.xTv x (sub (ys i.property)))
 choose C₀ cr pa qb using fun i=>more i
 have rc (i:↥Y₀):IsCoprime (p.r u.z) (S i):=by
  have di:=pr.base i (ys i.property)
  exact (di.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right
   (by rw[qb i];exact dvd_mul_left _ _)
 have det (i j:↥Y₀):p.r u.z∣R i*S j-S i*R j:=by
  by_cases e:i=j
  ·rw[e,mul_comm,sub_self];exact dvd_zero _
  have dv:=(pr.pair _ (ys i.property) _ (ys j.property)
   (fun h=>e (Subtype.ext h))).2
  apply ((cr i).mul_right (cr j)).dvd_of_dvd_mul_left
  have t:=dvd_mul_of_dvd_left dv v.t
  rw[show (u.numer i*p.r j+u.numer j*p.r i)*v.t=
   u.numer i*(p.r j*v.t)+u.numer j*(p.r i*v.t) by ring,pa i,pa j,qb i,qb j] at t
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  convert t using 1
  ring
 have ct₀ (i:↥Y₀):IsCoprime v.t (C₀ i):=
  (pc i (s₀ i.property)).of_isCoprime_of_dvd_right ⟨_,pa i⟩
 have dt₀ (i:↥Y₀):μ v.t∣s i:=by
  apply _root_.map_dvd μ
  exact (ct₀ i).dvd_of_dvd_mul_left (by rw[<-qb i];exact dvd_mul_left _ _)
 have payT (i:↥Y₀):∃C₁ B₁:L[X],IsCoprime (μ v.t) C₁/\IsCoprime (μ v.t) B₁/\
  C₁^4*Push.form (D.f1.map μ) 4 (r i) (s i)=(μ v.t)^4*μ N₀.G*B₁:=by
  have h:Push.form D.f1 4 (R i) (S i)=weI D (R i) (S i):=by
   apply IsFractionRing.injective K[X] RatK
   rw[wsG _ _ D.uhq.le (sn i) (eq i).symm,(qiK D _ _ _ (eq i)).1]
  have hh:weI D (u.numer i) (p.r i*v.t)=C₀ i^4*weI D (R i) (S i):=by
   rw[pa i,qb i];unfold weI;ring
  refine ⟨μ (C₀ i),μ (N₀.form (u.numer i) (p.r i)),(ct₀ i).map μ,
   (pm i (s₃ (s₀ i.property))).map μ,?_⟩
  have k:=congrArg μ (hh.symm.trans (N₀.hform _ _))
  rw[<-h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.form_map] at k
  exact k
 have joined:wkH D v.t (p.r u.z) M ℓ r s:=by
  refine ⟨?_,fun i=>(rc i).map μ,?_,?_,pr.rc,
   fun i j=>dvd_sub (dvd_mul_of_dvd_right (dt₀ j) _) (dvd_mul_of_dvd_left (dt₀ i) _),
   ur68,⟨μ N₀.G,map_dvd μ N₀.gt,
   map_dvd μ (EuclideanDomain.dvd_gcd N₀.gt ⟨_,N₀.c⟩),payT⟩,dt₀⟩
  ·intro i
   have di:=pr.base i (ys i.property)
   have sig:=uBGH (pa i) (qb i) di.2.2.1 (strong i (ys i.property))
   simp only[wage,zhK,u0n]
   exact sig
  ·intro i j
   have a:=map_dvd μ (det i j)
   rw[map_sub,map_mul,map_mul] at a
   exact a
  intro i
  have h:Push.form D.f1 4 (R i) (S i)=weI D (R i) (S i):=by
   apply IsFractionRing.injective K[X] RatK
   rw[wsG _ _ D.uhq.le (sn i) (eq i).symm,(qiK D _ _ _ (eq i)).1]
  obtain ⟨M',fac,mr⟩:=(pr.graph i (ys i.property)).2.2
  have hh:weI D (u.numer i) (p.r i*v.t)=C₀ i^4*weI D (R i) (S i):=by
   rw[pa i,qb i];unfold weI;ring
  refine ⟨μ (C₀ i),μ M',(cr i).map μ,mr.symm.map μ,?_⟩
  have k:=congrArg μ (hh.symm.trans fac)
  rw[<-h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.form_map] at k
  exact k
 have splitT (i:↥Y₀):zI4 (D.f1.map μ) (a.map μ) (μ v.t) (s i):=by
  have x:=pr.base i (ys i.property)
  have div:S i∣p.r i*v.t:=⟨C₀ i,(qb i).trans (mul_comm _ _)⟩
  refine ⟨μ (p.r i),by rw[<-map_mul];exact map_dvd μ div,
   (Polynomial.map_ne_zero_iff (ι).injective).mpr x.1,x.2.2.2.2.1.map μ,?_⟩
  rw[coeff_map,coeff_map,<-map_mul]
  rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  exact (clean i i.property).map μ
 have width71 (four:(∀z:K,∃w:K[X],p.r z=w^4)\/(∀j∈U,(p.r u.z).natDegree<=(EuclideanDomain.gcd (p.r j) (u.numer j)).natDegree)) (he:c.e=14) (i:↥Y₀):
  2*(s i).natDegree<=(p.r u.z).natDegree+2*v.t.natDegree:=by
  have di:=pr.base i (ys i.property)
  rcases four with four|full
  case inr =>
   let h:=EuclideanDomain.gcd (p.r i) (u.numer i)
   have ha:h∣C₀ i*R i:=by rw[<-pa i];exact EuclideanDomain.gcd_dvd_right _ _
   have hb:h∣C₀ i*S i:=by rw[<-qb i];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
   have hc:h∣C₀ i:=by
    obtain ⟨a,b,eh⟩:=cop i
    have k:=dvd_add (dvd_mul_of_dvd_right ha a) (dvd_mul_of_dvd_right hb b)
    rwa [show a*(C₀ i*R i)+b*(C₀ i*S i)=C₀ i*(a*R i+b*S i) by ring,eh,mul_one] at k
   have cn:C₀ i≠0:=left_ne_zero_of_mul (show C₀ i*S i≠0 from (qb i) ▸ mul_ne_zero di.1 v.tn)
   have bnd:=(full _ (ys i.property)).trans (natDegree_le_of_dvd hc cn)
   have len:=congrArg Polynomial.natDegree (qb i)
   rw[natDegree_mul di.1 v.tn,natDegree_mul cn (sn i),di.2.1] at len
   rw[eqs i]
   omega
  have ad':(A.map μ).natDegree=14:=c.actual14 he
  have an:(A.map μ).coeff 14≠0:=by
   have bn:A.map μ≠0:=by intro z;rw[z,natDegree_zero] at ad';omega
   simpa only [ad'] using (show (A.map μ).coeff (A.map μ).natDegree≠0 from leadingCoeff_ne_zero.mpr bn)
  have ac:A.coeff 14≠0:=by intro h;apply an;rw[coeff_map,h,_root_.map_zero]
  have rc:IsCoprime (p.r i) (A.coeff 14):=by
   simpa only [top71,if_neg ac] using (clean0 i i.property).of_mul_right_right
  have sh:(μ (p.r i)).natDegree=(p.r u.z).natDegree:=by rw[coe_mapRingHom,natDegree_map];exact di.2.1
  have wp:∃w:L[X],μ (p.r i)=w^4:=by
   obtain ⟨w,hw⟩:=four i
   exact ⟨μ w,by rw[hw,map_pow]⟩
  have div:S i∣p.r i*v.t:=⟨C₀ i,(qb i).trans (mul_comm _ _)⟩
  have ns:s i≠0:=(_root_.map_ne_zero_iff μ mi).mpr (sn i)
  have sy:ψ (s i)*y i=ψ (r i):=by
   unfold y
   exact mul_div_cancel₀ _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] Ω)).mpr ns)
  have ww:=uCGW NL (A.map μ) (a.map μ) (D.f1.map μ) (r i) (s i) (μ (p.r i)) (μ v.t) (y i)
   c.gd ad'.le ct.hc.le ns ((_root_.map_ne_zero_iff μ mi).mpr di.1)
   ((_root_.map_ne_zero_iff μ mi).mpr v.tn) ((cop i).map μ) sy (up i).2.2.2 wp (dt₀ i)
   (by rw[<-map_mul];exact map_dvd μ div) (di.2.2.2.2.1.map μ) (by rw[coeff_map];exact rc.map μ)
  rw[sh,coe_mapRingHom,natDegree_map] at ww
  exact ww
 refine ⟨Y₀,mys,r,s,c,?_,fun i=>(eqs i).trans_le (by have h:=max i;omega),fun i=>(up i).2.2,hit,splitT,fn,joined,width71⟩
 refine c.assemble recov.jet.gn recov.rel (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (sn i))
  (fun i=>(cop i).map μ) ?_ (fun i=>(up i).2.1) ?_
 ·intro i
  rw[eqs]
  exact (natDegree_map_le (f:=ι)).trans (cap i)
 intro i j e
 change y i=y j at e
 rw[(up i).1,(up j).1] at e
 exact Subtype.ext (inj (ys i.property) (ys j.property) ((liftRat K L).injective e))
end
include N NL in
theorem uAmd {ℓ:ℕ} (x:Pin f w g P Az) (le:ℓ<=(x.d u.z u.hz.mem).D.n0)
 (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.wes ↑U) (M:K[X]) (ur68:M∣p.r u.z)
 (limit:ℕ) (cut:∀y∈U,limit<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
 (pr:ugW (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
  (uez.excess v u.z) (2241+(x.d u.z u.hz.mem).D.n0+ucL (x.d u.z u.hz.mem).D v.t))
 (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime v.t (u.numer i*p.r j+u.numer j*p.r i))
 (tz:v.t.natDegree<=5000)
 (strong:let D:=(x.d u.z u.hz.mem).D
  ∀y∈U,1476740<=(uff D (u.numer y) (p.r y*v.t) v.t \
   (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D v.t)
 (V:Finset RatK) (sv:V⊆U.image u.wes) (many:73000000<=V.card)
 (A a:BiPoly K)
 (recov:let D:=(x.d u.z u.hz.mem).D
  Recovered d D.f1 D.f0 A a 1300 V)
 (hq:q=1\/q=2) (ad:a.natDegree=0) (bd:A.natDegree<=15) (sz:(a.coeff 0).natDegree<=1000000/\(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost (x.d u.z u.hz.mem).D<=2700000) (tu:cost (x.d u.z u.hz.mem).D<=372000)
 (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i<=3)
 {s:ubh (x.d u.z u.hz.mem).D} (t:Twin s):
 ∃t₀:Survey (x.d u.z u.hz.mem).D v.t (uez.excess v u.z) ((p.r u.z).natDegree-limit)
  dL (a.map μ) (A.map μ),wkH (x.d u.z u.hz.mem).D v.t (p.r u.z) M ℓ t₀.P t₀.Q/\
   (((∀z:K,∃w:K[X],p.r z=w^4)\/(∀j∈U,(p.r u.z).natDegree<=(EuclideanDomain.gcd (p.r j) (u.numer j)).natDegree))->t₀.tier.e=14->∀i,
    2*(t₀.Q i).natDegree<=(p.r u.z).natDegree+2*v.t.natDegree):=by
 obtain ⟨Y₀,n,R,S,c,sh,qd,eq,hits,clean,fn,joined,width71⟩:=
  u.uD1A N NL x U sub inj M ur68 limit cut pr tp pair tz strong V sv many A a recov hq ad bd sz tu ct
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have e:A.natDegree<=c.e:=by
  rw[<-natDegree_map_eq_of_injective mi]
  exact c.bd
 have rn:=xNd t ct recov e
 have hc:=(uAaE ct (uez.excess v u.z)).2.2.1
 exact ⟨⟨Y₀,n,R,S,c,⟨sh,ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,qd,eq,
  fun i=>le_trans (hits i) (Nat.add_le_add_right (Nat.add_le_add_left le _) _),clean,v.tn,ct,cap⟩,joined,width71⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
noncomputable def budget77 (t n m v b u z i a J hG:ℝ) : ℝ:=
 31*u+68*i-211/2*z+13*hG-7071/100*b+
 57/10*(7*t-2097166+8*(n+m)-11*v-12*b-7*u-18*z-18*i-2*a-5*J-5*hG)+
 28*v+135/2*(m-J)
noncomputable def zeL (t n m v b u z i a J τ hG:ℝ):ℝ:=
 31*u+68*i-(211/2)*z+13*hG-(7071/100)*b+
  (156/25)*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+2*a+5*hG)-5*J)+
  (319/10)*v+(135/2)*m-62*J+(63/100)*(n+m)+(189/200)*(t-τ-4*z)
noncomputable def zek (t n m v b u z i a J τ tags hG:ℝ):ℝ:=
 18*u+90*i-(165/16)*z+(33/2)*hG-(429/16)*b+
 6*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+2*a+5*hG)-5*J)+
 37*v+(2721/100)*m-(2721/100)*J+tags+n+z-τ
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
variable {H f:L[X][X]} [Fintype I] [Infinite L] [Nonempty I]
theorem uCnn (v:Wall h B e P Q a)
 (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
 (fixed:zEs h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13<=e) (he:e<=15)
 (trial:Trial H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14):
 umF h B e P Q a p 0<=319/10:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i<=capW a p 0 1 i:=by unfold capW wuw;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (ueJ 14) n
 have bound0:Seal H B 4 14 P Q (shade a 1) (fun i=>shade a 1 i+4):=by
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,pay⟩:=fixed y
  refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
   ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
  ·simp[fac]
  intro j meet
  have act:(P j).eval 0=y*(Q j).eval 0:=by
   unfold y
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
   rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  apply dvd_trans _ (pay j act)
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,vol,paid⟩:=
  (qbp (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).Xiq
   (V:=4) (c:=0) pos pm trial (fun _=>by simp) ⟨bn,bound0⟩
   (ue3 14) (by norm_num[ue3])
 have zf:=paid (ueJ 14/Fintype.card I) 2
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ 14 by rw[mul_assoc,d]]
 norm_num[ueJ,ue3] at zf hu vol ⊢
 linarith only[zf,hu,ar,hz,ut,vol,tn]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.Fhd [Infinite L] {I:Type} [Fintype I] [Nonempty I]
 {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I->L[X]}
 {a p:I->ℕ} {x:L} (v:Bench h B e P Q a p x g)
 (he:e<=15)
 (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
 (paint:0< d₀->Nonempty (Paint P Q p H x d₀))
 {A₄ A₂ A₀ r:L[X]}
 (src:h=C A₄*X^4+C A₂*X^2+C A₀)
 (bn:B.map (evalRingHom 0)≠0) (eq:d₀=1) (e14:e=14)
 (fd:f.natDegree<=5) (rk:X^(2*g)∣r)
 (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
 (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
 umF h B e P Q a p g<=319/10:=by
 subst d₀
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have dv:C X∣h:=by rw[fac,pow_one];exact dvd_mul_right _ _
 have hs:=zSd (VVt src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  refine uCnn v.toWall fac pr ?_ (fun i=>((paint (by decide)).some.pt i).2.1)
   v.room he (wnq red.hd v.hit hs) bn e14
  intro α
  obtain ⟨A,_,deg,pay⟩:=ziU N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov dv rk kh
  exact ⟨A,deg,by simpa only [mul_zero,add_zero] using pay⟩
 obtain ⟨T,te,no⟩:=hs
 have tr:Trial h 4 P Q p (4+1):=by
  apply wnq v.hd v.hit
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+1+1=1+5 by omega,pow_add,
   mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 refine VOm (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.room he (by norm_num) (.inr (.inr (by norm_num)))
 intro _
 simp only[zjE,pow_zero,map_one,one_mul]
 exact ziU N x P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open Twin (we2)
variable {s:ubh D}
set_option maxHeartbeats 1700000
include NL in
private theorem zrF (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
 {s:ubh D} (f:Twin s) (j:I) (hj:2<=D.k j) (eq:t.tier.e=14) (big:3<=D.k j)
 (bn:(Push.chart W₀ t.tier.J A (some (point j))).map (evalRingHom 0)≠0):
 t.wn1 (some (point j))<=319/10:=by
 apply (t.u7b _).trans
 let F:=Push.chart W₀ t.tier.J A (some (point j))
 change F.map (evalRingHom 0)≠0 at bn
 rw[t.uAlZ j hj]
 letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
 let x:=some (point j)
 have b:=t.uAZz NL clear j hj
 obtain ⟨d,u,fac,pr⟩:=wfl b.hn
 have p:=t.uBAm NL clear j hj fac
 obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.VsI (point j) (f:=D.f0.map μ) NL t.eq
 obtain ⟨b0,h0⟩:=uBPS (D:=D) (ix:=ix) j hj
 have ed:d<=1:=by
  rw[<-Xae t.ct j (by have:=t.cap j;omega)]
  exact (le_rootMultiplicity_iff D.ucc).mpr (VNj j fac 2)
 rcases show d=0\/d=1 by omega with rfl|d1
 ·have z:=b.uBCa NL t.tier.high fac pr p (u5q j) b0 h0
   (natDegree_map_le.trans t.ct.fc) (by omega) rk y ye True (by simp) (by omega) sl recov
  refine z.trans ?_
  norm_num[eq,wlB]
  split<;>norm_num
 exact b.Fhd NL t.tier.high fac pr p (u5q j) bn d1 eq
  (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
include NL in
theorem uCny (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
 {s:ubh D} (f:Twin s) (j:I) (hj:2<=D.k j):
 t.wn1 (some (point j))<=
  wlY t.tier.e*(if j∈tags47 D then (1:ℝ) else 0)+
  we2 t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
   11*(if 3<=D.k j then 1 else 0))+
   (if t.tier.e=14 then 319/10 else 37)*(if 3<=D.k j then 1 else 0):=by
 have one:=t.uBGJ NL clear f j hj
 by_cases eq:t.tier.e=14
 case neg=>simp only[if_neg eq] at one ⊢;exact (t.u7b _).trans one
 by_cases big:3<=D.k j
 case neg=>simp only[if_neg big,mul_zero] at one ⊢;exact (t.u7b _).trans one
 simp only[if_pos eq,if_pos big,mul_one] at one ⊢
 let F:=Push.chart W₀ t.tier.J A (some (point j))
 by_cases bn:F.map (evalRingHom 0)≠0
 case neg=>
  have n:F.coeff 14≠0:=by
   unfold F
   rw[wry]
   exact wjY (t.qrJ eq) _ _
  have k:0<(F.coeff 14).rootMultiplicity 0:=by
   rw[rootMultiplicity_pos n]
   have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
   rw[coeff_map,coe_evalRingHom,coeff_zero] at h
   exact h
  have m:(1:ℝ)<=(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k
  rw[wn1,urT,if_pos eq]
  unfold F at m
  linarith only[one,m]
 have hq:11<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=f.wxJ j 11
  ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
   ⟨Finset.mem_univ j,big⟩)) _).trans (uhr.wrN f))
 have lo:(11:ℝ)<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast hq
 have pos:=mul_nonneg (u80 t.tier.high) (show 0<=(if j∈tags47 D then (1:ℝ) else 0) by split<;>norm_num)
 have nu:0<=we2 t.tier.e:=by unfold we2;split_ifs<;>norm_num
 exact (t.zrF NL clear f j hj eq big bn).trans
  (le_add_of_nonneg_left (add_nonneg pos (mul_nonneg nu (sub_nonneg.mpr lo))))
include NL in
private theorem qKF (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
 {s:ubh D} (f:Twin s) (j:I) (hj:2<=D.k j) (eq:t.tier.e=14):
 let k:ℕ:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j)
 t.wn1 (some (point j))<=(156:ℝ)/25*
  (((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
   11*(if 3<=D.k j then 1 else 0))+
  (319:ℝ)/10*(if 3<=D.k j then 1 else 0)+(189:ℝ)/200*((k-k%2:ℕ):ℝ):=by
 intro k
 have fee:=t.FNf NL clear f j hj eq
 dsimp only at fee
 by_cases big:3<=D.k j
 case neg=>
  exact (t.u7b _).trans (by simpa only[if_neg big,mul_zero,add_zero] using fee)
 rw[if_pos big] at fee ⊢
 let F:=Push.chart W₀ t.tier.J A (some (point j))
 by_cases bn:F.map (evalRingHom 0)≠0
 case neg=>
  have n:F.coeff 14≠0:=by
   unfold F
   rw[wry]
   exact wjY (t.qrJ eq) _ _
  have k':0<(F.coeff 14).rootMultiplicity 0:=by
   rw[rootMultiplicity_pos n]
   have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
   rw[coeff_map,coe_evalRingHom,coeff_zero] at h
   exact h
  have m:(1:ℝ)<=(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k'
  rw[wn1,urT,if_pos eq]
  unfold F at m
  linarith only[fee,m]
 have hq:11<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=f.wxJ j 11
  ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,big⟩)) _).trans (uhr.wrN f))
 have lo:(11:ℝ)<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast hq
 exact (t.zrF NL clear f j hj eq big bn).trans
  (by have hk:=Nat.cast_nonneg (α:=ℝ) (k-k%2);linarith only[lo,hk])
theorem uCWq:
 (∑x∈(places t.W).filter (fun x=>token D x=1),t.wn1 x)=
 ∑i∈ugY D,t.wn1 (some (point i)):=by
 rw[Finset.sum_filter,ugi.zok t.inc _ (by simp[token])
  (fun x n=>by simp[token,wu1 D n]),<-Finset.sum_filter]
 have e:Finset.univ.filter (fun i:I=>token D (some (point i))=1)=ugY D:=by
  ext i
  simp only[token,wnw,badge,ugY,Finset.mem_filter]
  split_ifs<;>simp[*]
 rw[e]
include NL in
theorem uCWv (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0) (f:Twin s):
 (∑x∈(places t.W).filter (fun x=>token D x=1),t.wn1 x)<=
 wlY t.tier.e*((tags47 D).card:ℝ)+Twin.we2 t.tier.e*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
  -11*D.n3)+(if t.tier.e=14 then 319/10 else 37)*D.n3:=by
 rw[t.uCWq]
 have b:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.uCny NL clear f i (Finset.mem_filter.mp hi).2
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,zyB,<-Nat.cast_sum] at b
 have p:=qDU (ugY D) (tags47 D)
 exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (u80 t.tier.high)) le_rfl) le_rfl)
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
variable {I:Type} [Fintype I] [Nonempty I]
variable {h H f B:L[X][X]} {e d g w:ℕ} {P Q:I-> L[X]} {a p:I->ℕ} {x:L}
private theorem lowPrice77 {d g:ℕ} {R T H U ρ S:ℝ}
 (hd:0<d) (hr:H<=R) (ut:U<=T) (uo:U<=ρ)
 (kind:(H<=1/\ρ=1)\/(H<=2/\ρ=1/2))
 (vol:3*R+(2*(g:ℝ)+3*d)*T<=(if g=0 then (15:ℝ) else 14))
 (bd:∀l:ℝ,S≤3*(161/50)^2*ρ+6*(161/50)*H-(2*(g:ℝ)+3*d)*R+
  6*l*(R-89/10+(161/50)*U)+3*l^2*T+17271/1000*g) :
 S+223/10*d<=135/2:=by
 have big (large:4<=d\/5<=g):S+223/10*d<=135/2:=by
  have one:ρ<=1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have nn:0<=2*(g:ℝ)+3*d:=by positivity
  have vt:=mul_le_mul_of_nonneg_left ut nn
  have wl:=mul_le_mul_of_nonneg_left vol (div_nonneg nn (by norm_num:(0:ℝ)<=3))
  have b:=bd ((2*(g:ℝ)+3*d)/3)
  have dp:(1:ℝ)<=d:=by exact_mod_cast hd
  by_cases gz:g=0
  ·have dc:(4:ℝ)<=d:=by exact_mod_cast (show 4<=d by clear * - large gz;omega)
   rw [if_pos gz] at vol wl
   have gg:(g:ℝ)=0:=by rw[gz,Nat.cast_zero]
   linarith only [b,hr,vt,wl,one,vol,dc,gg]
  rw [if_neg gz] at vol wl
  have gp:(1:ℝ)<=g:=by exact_mod_cast Nat.pos_of_ne_zero gz
  rcases large with dl|gl
  ·have dc:(4:ℝ)<=d:=by exact_mod_cast dl
   linarith only [b,hr,vt,wl,one,vol,dc,gp]
  have gc:(5:ℝ)<=g:=by exact_mod_cast gl
  linarith only [b,hr,vt,wl,one,vol,dp,gc]
 by_cases large:4<=d\/5<=g
 ·exact big large
 have du:d<=3:=by clear * - large;omega
 have gu:g<=4:=by clear * - large;omega
 clear big large
 have b:=bd (if d=1/\g=4/\ρ=1 then 117/25 else (2*(g:ℝ)+3*d)/3)
 clear bd
 rcases kind with ⟨hw,rfl⟩|⟨hw,rfl⟩ <;>
  interval_cases d <;> interval_cases g <;> norm_num at b vol uo ⊢ <;>
  linarith only [b,vol,hr,ut,uo,hw]
private theorem Bench.trial77 (v:Bench h B e P Q a p x g)
 (he:e=14) (pos:0<d) (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
 (tr:Trial H 4 P Q p w) {ρ:ℝ}
 (kind:(w=1/\ρ=1)\/(w=4/\ρ=1/2/\uwB P Q p))
 (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
 (fa:∀i,X^(a i)∣form f 5 (P i) (Q i)) (via:w=4->Trial f 5 P Q p 2):
 uqx h B e P Q a p g<=135/2+171/10*d:=by
 subst e
 obtain ⟨wall,splitA,res⟩:=v.toWall.reduce fac
 let M:=capW a p g 0
 let V:=2*g+3*d
 have hits (i:I):2*p i<=M i:=by unfold M capW wuw;clear * -;omega
 have positive (i:I):0<M i:=by
  have si:=splitA i
  unfold M capW wuw
  clear * - si pos;omega
 have charge (i:I):X^(3*shade a d i+V)∣form B 14 (P i) (Q i):=by
  refine dvd_trans (pow_dvd_pow _ ?_) (v.raw i)
  have si:=splitA i
  unfold V
  clear * - si;omega
 have data:Inputs H B 4 14 P Q (shade a d) (fun i=>shade a d i+V) M:=by
  refine ⟨wall.hd.le,wall.hn,wall.bd,wall.rn,.inl pr,wall.qn,wall.pq,wall.fn,wall.eq,?_,?_⟩
  ·intro i
   have si:=splitA i
   unfold M V capW wuw
   clear * - si;omega
  intro i
  refine ⟨B,v.bd,by simp,fun _=>rfl,?_⟩
  intro j _
  rw[show 2*shade a d j+(shade a d j+V)=3*shade a d j+V by clear * -;omega]
  exact charge j
 have cov:FfF p ρ (kernel P Q M):=by
  intro η
  rcases kind with ⟨_,rfl⟩|⟨_,rfl,sh⟩
  ·simpa using tr.covered v.pq (fun i=>show p i<=M i by have h:=hits i;clear * - h;omega) η
  have c:=ux5 tr v.pq hits sh.fan (.inl rfl) η
  norm_num at c ⊢
  exact c
 let z:ℝ:=(89/10)/Fintype.card I
 have zn:z*Fintype.card I=89/10:=div_mul_cancel₀ _ (by positivity)
 let S:=6*z*∑i,(shade a d i:ℝ)+6*z*(161/50)*∑i,(p i:ℝ)-
  ((resultant H B 4 14).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+(17271/1000:ℝ)*g
 have finish (price:S+223/10*d<=135/2):uqx h B 14 P Q a p g<=135/2+171/10*d:=by
  have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
   exact Finset.sum_congr rfl fun i _=>by exact_mod_cast splitA i
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  unfold uqx
  simp only [ss,res,Nat.cast_add,Nat.cast_mul]
  dsimp only [S,M,z] at price
  unfold z at zn
  norm_num [ueJ,ue3,uhc] at price ⊢
  linarith only [price,congrArg (fun t:ℝ=>t*d) zn]
 apply finish
 have hitCap (H':ℝ) (hw:H'<=w)
  (test:(∃u:L[X][X],u.natDegree≤5/\(∀i,X^(shade a d i)∣form u 5 (P i) (Q i))/\Trial u 5 P Q p 2)->H'≤2):
  (H'<=1/\ρ=1)\/(H'<=2/\ρ=1/2):=by
  rcases kind with ⟨rfl,rfl⟩|⟨ww,rfl,_⟩
  ·exact .inl ⟨by simpa using hw,rfl⟩
  refine .inr ⟨test ⟨f,fd,?_,via ww⟩,rfl⟩
  intro i
  exact dvd_trans (pow_dvd_pow _ (Nat.sub_le (a i) d)) (fa i)
 have ks (i:I):shade a d i+V=shade a d i+V:=rfl
 by_cases gg:0<g
 ·obtain ⟨R,T,H',U,_,_,_,_,hr,hw,test,ut,uo,vol,bd⟩:=
   data.uAiK positive tr ks (.inr rfl) (le_refl V) v.bd (v.prim gg) charge (161/50) ρ (by norm_num) cov
  refine lowPrice77 (g:=g) pos hr ut uo (hitCap H' hw test) ?_ ?_
  ·rw [if_neg gg.ne']
   unfold V at vol
   push_cast at vol
   exact vol
  intro l
  have b:=bd z l
  rw[zn] at b
  unfold V at b
  push_cast at b
  exact add_le_add_left b _
 have gp:g=0:=Nat.eq_zero_of_not_pos gg
 have pay (i:I):X^(1*shade a d i+d)∣form f 5 (P i) (Q i):=by
  rw[one_mul,<-splitA i]
  exact fa i
 obtain ⟨R,T,H',U,_,_,_,_,hr,hw,test,ut,uo,vol,bd⟩:=
  data.uAiK positive tr ks (.inl rfl) (show d<=V by unfold V;clear * -;omega) fd fp pay
   (161/50) ρ (by norm_num) cov
 refine lowPrice77 (g:=g) pos hr ut uo (hitCap H' hw test) ?_ ?_
 ·rw[gp]
  norm_num at vol ⊢
  linarith only [vol]
 intro l
 have b:=bd z l
 rw[zn] at b
 unfold V at b
 push_cast at b
 exact add_le_add_left b _
local notation "φ" =>algebraMap L[X] (FractionRing L[X])
local notation "V("y")" =>eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])} (N:Native (F:=L) dL)
include N in
private theorem Bench.positive77 (v:Bench h B e P Q a p x g)
 (he:e=14) (pos:0<d) (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
 {a₄ a₂ a₀:L[X]} (src:h=C a₄*X^4+C a₂*X^2+C a₀)
 (ex:¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 3\/¬ucD.OrdinaryOrder (h.comp (C (C x)+X)) 3)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0) (cl:∀i,(Q i).eval 0≠0)
 (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*dL.d1 (y i)):
 uqx h B e P Q a p g<=135/2+171/10*d:=by
 have fa (i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  have reg:high 0 (y i):=divreg (cl i) (by rw [ye i];exact high.basic _)
  have kh:X^(a i)∣form h 4 (P i) (Q i):=by
   rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  apply ziA (v.qn i) (ye i) fd
  rw[slo i]
  have ordH:=zbP (h:=h) (k:=a i) (cl i) (v.qn i) (ye i) v.hd.le kh
  have ordD:=(usU N reg).1
  have product:=high.mul ordH ordD
  rw [Nat.add_zero] at product
  exact product
 have hd:=(v.toWall.reduce fac).1.hd
 by_cases cc:X^3∣h.eval (C x)
 ·have bb:X∣a₂:=by
   have c2:h.coeff 2=a₂:=by rw[src];simp[coeff_C_mul,coeff_X_pow]
   rw[<-c2,fac,coeff_C_mul]
   exact dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _
  have ho:=wgZ x src bb cc
  have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
   rw[fe,X_pow_dvd_iff]
   intro i hi
   rw[coeff_derivative,ho (i+1) 0 (by clear * - hi;omega),zero_mul]
  have trial:=uBPa (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.hit (ex.resolve_right (fun no=>no ho)) fc
  exact v.trial77 he pos fac pr (wnq (w:=4) hd v.hit (zSd (VVt src fac) pr x))
   (ρ:=1/2) (.inr ⟨rfl,rfl,uCEa N src ex fe v.pq ye slo v.hit bb cc⟩) fd fp fa (fun _=>trial)
 have no:¬X^2∣H.eval (C x):=by
  intro k
  apply cc
  rw[fac,eval_mul,eval_C,show (3:ℕ)=1+2 by decide,pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ pos) k
 exact v.trial77 he pos fac pr (wnq (w:=1) hd v.hit ⟨C x,eval_C,no⟩)
  (ρ:=1) (.inl ⟨rfl,rfl⟩) fd fp fa (by intro bad;clear * - bad;omega)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
local notation "ι" =>emb L
variable {I:Type} [Fintype I] [Nonempty I] {h H f B:L[X][X]} {d:ℕ}
 {P Q:I->L[X]} {a p M:I->ℕ} {x:L}
private theorem nonzero77 (bd:B.natDegree<=14) (zero:B.map (evalRingHom 0)=0)
 (top:B.coeff 14≠0) (ord:(B.coeff 14).rootMultiplicity 0=1)
 {C₀:L[X][X]} (div:C X∣C₀) (small:C₀.natDegree<=13):
 ∃W:L[X][X],B+C₀=C X*W/\W.natDegree≤14/\W.map (evalRingHom 0)≠0:=by
 have dv:C X∣B:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,zero,coeff_zero]
 obtain ⟨W,hw⟩:=dvd_add dv div
 have deg:W.natDegree<=14:=by
  have b:=(natDegree_add_le B C₀).trans (max_le bd (small.trans (by decide)))
  rwa [hw,natDegree_C_mul X_ne_zero] at b
 refine ⟨W,hw,deg,?_⟩
 have he:=congrArg (fun p:L[X][X]=>p.coeff 14) hw
 simp only [coeff_add,coeff_eq_zero_of_natDegree_lt (show C₀.natDegree<14 from Nat.lt_succ_of_le small),add_zero,coeff_C_mul] at he
 intro bad
 have hit:=congrArg (fun q:L[X]=>q.coeff 14) bad
 simp only [coeff_map,coe_evalRingHom,coeff_zero] at hit
 have twice:X^2∣B.coeff 14:=by
  rw[he,pow_two]
  exact mul_dvd_mul dvd_rfl (X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero];exact hit))
 have hh:2<=(B.coeff 14).rootMultiplicity 0:=(le_rootMultiplicity_iff top).mpr (by simpa using twice)
 clear * - hh ord;omega
private theorem small77 (hd:h.natDegree<=4) (fd:f.natDegree<=5) (hh:H.natDegree<=4) (x:L) (r:L[X]):
 (h*(C r*(H*(f+(X+C (C x))*H)))).natDegree<=13:=by
 have t:((X+C (C x))*H).natDegree<=5:=by
  apply natDegree_mul_le.trans
  rw [natDegree_X_add_C]
  clear * - hh;omega
 have u:=(natDegree_add_le _ _).trans (max_le fd t)
 have z:(H*(f+(X+C (C x))*H)).natDegree<=9:=natDegree_mul_le.trans (by clear * - hh u;omega)
 exact natDegree_mul_le.trans (Nat.add_le_add hd ((natDegree_C_mul_le _ _).trans z))
private theorem restrict77 {D:I->I->ℝ} {w:I->ℝ} (nn:∀i j,0≤D i j)
 (wn:∀i,0≤w i) (wv:∀i,(∑j,D i j*w j)=(a i:ℝ)+1) (i:I):
 (∑j:{k//p k=1},D i j*(3*w j))<=((3*(a i+1):ℕ):ℝ):=by
 let S:=Finset.univ.filter fun i=>p i=1
 have sub:(∑j∈S,D i j*w j)<=∑j,D i j*w j:=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>mul_nonneg (nn i j) (wn j))
 rw [Finset.sum_subtype S (p:=fun j=>p j=1) (by simp[S]) (fun j=>D i j*w j),wv] at sub
 calc
  _=3*∑j:{k//p k=1},D i j*w j:=by
   rw[Finset.mul_sum]
   exact Finset.sum_congr rfl fun _ _=>by ring
  _<=_:=by push_cast;linarith only [sub]
private theorem fromHits77 {w:I->ℝ} (one:∀i,p i=0\/p i=1)
 (cap:(∑i:{k//p k=1},3*w i)<=14):
 3*∑i,w i*p i<=14:=by
 rw [<-Fintype.sum_subtype_add_sum_subtype (fun i=>p i=1) (fun i=>w i*p i)]
 have z:(∑i:{k//¬p k=1},w i*p i)=0:=by
  exact Finset.sum_eq_zero fun j _=>by rw[(one j).resolve_right j.property,Nat.cast_zero,mul_zero]
 rw[z,add_zero,Finset.mul_sum]
 apply le_trans _ cap
 exact Finset.sum_le_sum fun i _=>by rw[i.property,Nat.cast_one,mul_one]
private theorem highCost77 {d:ℕ} {R T H U S goal:ℝ}
 (hit:0<=R) (hr:H<=R) (ut:U<=T) (uo:U<=1)
 (choice:(3<=d/\3*R+3*(d:ℝ)*T<=15/\171/10*(d:ℝ)<=goal)\/
  (d=2/\3*R+7*T<=14/\171/5<=goal)\/
  (d=1/\3*R+4*T<=14/\((H+U<=4/\171/10<=goal)\/28<=goal))\/
  (d=1/\3*R+3*T<=15/\3*(H+U)<=14/\28+2317/500<=goal))
 (bd:∀l:ℝ,S≤6*(89/10)*d+2-14*d-18*(161/50)+6*(161/50)*H-(3*(d:ℝ)+1)*R+
  6*l*(R-89/10+(161/50)*U)+3*l^2*T):S<=goal:=by
 rcases choice with ⟨le,vol,cap⟩|⟨rfl,vol,cap⟩|⟨rfl,vol,joint|cap⟩|⟨rfl,vol,joint,cap⟩
 ·have dd:(3:ℝ)<=d:=by exact_mod_cast le
  have nn:=Nat.cast_nonneg (α:=ℝ) d
  have buy:=mul_le_mul_of_nonneg_left vol nn
  have tu:=mul_le_mul_of_nonneg_left ut nn
  linarith only [bd d,buy,tu,cap,dd,vol,hr,hit]
 ·norm_num at bd
  linarith only [bd (67/25),vol,cap,hr,ut,uo]
 ·norm_num at bd
  linarith only [bd 2,vol,joint.1,joint.2,hr,ut,uo]
 ·norm_num at bd
  linarith only [bd 2,vol,cap,hr,ut,uo]
 ·norm_num at bd
  linarith only [bd (3/2),vol,joint,cap,hr,ut,uo]
private theorem Inputs.projection77
 (v:Inputs H B 4 14 P Q a (fun i=>a i+(3*d+1)) M) (pos:∀i,0<M i)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (tr:Trial H 4 P Q p 4)
 (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
 (pay:∀i,X^(a i+d)∣form f 5 (P i) (Q i))
 (sealProof:B.map (evalRingHom 0)≠0->Seal H B 4 14 P Q a (fun i=>a i+(3*d+1)))
 {goal:ℝ}
 (modes:(3<=d/\171/10*(d:ℝ)<=goal)\/
  (d=2/\B.map (evalRingHom 0)≠0/\171/5<=goal)\/
  (d=1/\B.map (evalRingHom 0)≠0/\
   (((Trial f 5 P Q p 4\/Trial H 4 P Q p 3)/\171/10<=goal)\/28<=goal))\/
  (d=1/\(∃W:L[X][X],W.natDegree≤14/\W.map (evalRingHom 0)≠0/\
   ∀i,p i=1->X^(3*(a i+1))∣form W 14 (P i) (Q i))/\28+2317/500≤goal))
 (z:ℝ) (zn:z*Fintype.card I=89/10):
 6*z*∑i,(a i:ℝ)+6*z*(161/50)*∑i,(p i:ℝ)-
  ((resultant H B 4 14).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+
  (6*(89/10)-14)*d+29-3*(161/50+3)^2<=goal:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨fac,roots⟩:=wtp m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0<R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<=R:=
  le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 let y:=v.tag m pos
 let D:=fun i j=>(Point.paths m).d (y i) (y j)
 have dd:kernel P Q M=D:=by ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val fac.z+∑j,(Point.paths m).d (y i) (fac.points R rp j):=
  v.exacts m pos fac rp mr i
 let q:=fun i=>2*(a i:ℝ)+((a i+(3*d+1):ℕ):ℝ)
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin 14) y q (fun i=>(a i:ℝ))
  (fac.points R rp) (m.val fac.z)
  (fun j=>m.val (form (B.map ι) 14 (fac.α j).x (fac.α j).y))
  fac.nn ex (v.wme m pos fac roots rp mr) (v.wk3 m pos fac rp mr)
 obtain ⟨t,tn,tv,tu⟩:=(Point.paths m).vertical y
 have weight {k:ℕ} {r:I->ℝ} {β:Fin k->Point m} (base:(Point.paths m).basal y r β):
  ∑i,r i*t i<=(k:ℝ):=by
  refine ((Point.paths m).absorbAny y base tn tu Finset.univ).trans ?_
  calc
   _<=∑_j:Fin k,(1:ℝ):=by
    apply Finset.sum_le_sum
    intro i _
    unfold Paths.around
    split <;>norm_num
   _=_:=by simp
 have cap (i:I):a i+d<=M i:=by have c:=v.cap i;clear * - c;omega
 have vertical:∑i,((a i:ℝ)+d)*t i<=(5:ℝ):=by
  obtain ⟨F⟩:=znF m (show f≠0 by intro h;apply fp;rw[h,Polynomial.map_zero]) fd
  have bf:(Point.paths m).basal y (fun i=>(a i:ℝ)+d) (F.points R rp):=by
   intro u
   refine ⟨F.points R rp,?_,le_rfl⟩
   rw[<-F.zLR fd fp]
   intro i _
   have c:(a i:ℝ)+d<=(M i:ℝ):=by exact_mod_cast cap i
   apply F.lower (y i) (zVX (v.qn i)) _ rp c (c.trans (mr i))
   have r:=zbC m (pay i)
   rw[form_map] at r
   push_cast at r
   exact r
  simpa using weight bf
 have vert14 (bn:B.map (evalRingHom 0)≠0):∑i,q i*t i<=(14:ℝ):=by
  obtain ⟨β,base⟩:=v.wo6 m pos (sealProof bn) rp mr bn
  simpa [q] using weight base
 have pp (i:I):p i=0\/p i=1:=by rw[hit];split <;>simp
 have pm (i:I):p i<=M i:=by have p0:=pp i;have mp:=pos i;clear * - p0 mp;omega
 have weak (u:I->ℝ) (un:∀i,0≤u i):∑i,u i*p i≤∑i,u i:=by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (un i) (by rcases pp i with h|h <;>rw[h] <;>norm_num)
 let s:Point m:=⟨⟨ι (C x),ι 1,wfU.pol m _,wfU.pol m _,Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have meet (i:I) (hi:p i=1):1<=(Point.paths m).d s (y i):=by
  have e:(P i).eval 0=x*(Q i).eval 0:=by
   by_contra ng
   simp only[hit i,if_neg ng] at hi
   contradiction
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,show (1:ℝ)<=M i by exact_mod_cast pos i,?_⟩
  change wfU m (ι (C x)*ι (Q i)-ι 1*ι (P i)) 1
  rw[<-map_mul,<-map_mul,<-map_sub]
  have dvd:X^1∣C x*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul,eval_C]
   exact sub_eq_zero.mpr e.symm
  simpa using zbC m dvd
 have th:∑i,t i*p i<=(1:ℝ):=by
  refine le_trans ?_ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  rcases pp i with h0|h1
  ·rw[h0,Nat.cast_zero];exact (Point.paths m).nn _ _
  rw[h1,Nat.cast_one];exact meet i h1
 let A:=fun i=>3*(a i:ℝ)+(3*(d:ℝ)+1)+0*(p i:ℝ)
 have ae:A=q:=by funext i;unfold A q;push_cast;ring
 have bill:∑i,A i*l i<=((resultant H B 4 14).rootMultiplicity 0:ℝ):=by
  rw[ae]
  exact lc.trans_eq (credit fac roots v.bd v.rn).2.symm
 have cov:=tr.covered v.pq pm (161/50)
 rw[dd] at cov ⊢
 have both:=uAvH (D:=D) (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t)
  (V:=3*(d:ℝ)+1) (c:=0) (fun _ _=>Point.sym _ _) lv tv bill
  (le_refl (∑i,A i*t i)) (by norm_num:(0:ℝ)<=6*(161/50)) cov
 have vol:3*(∑i,l i)+(3*(d:ℝ)+1)*∑i,t i+0*∑i,t i*p i<=(∑i,A i*t i):=both.1
 rw[ae] at vol
 have full:3*(∑i,l i)+3*(d:ℝ)*∑i,t i<=15:=by
  have cash:∑i,q i*t i=3*(∑i,((a i:ℝ)+d)*t i)+∑i,t i:=by
   rw[Finset.mul_sum,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro i _
   unfold q;push_cast;ring
  linarith only [vol,cash,vertical]
 have prim (bn:B.map (evalRingHom 0)≠0):3*(∑i,l i)+(3*(d:ℝ)+1)*∑i,t i<=14:=by
  linarith only [vol,vert14 bn]
 let u:=fun i=>l i+t i
 have un (i:I):0<=u i:=add_nonneg (ln i) (tn i)
 have uv (i:I):(Point.paths m).run y u (y i)=(a i:ℝ)+1:=by
  rw[<-lv i,<-tv i]
  simp only [Paths.run,u,mul_add,Finset.sum_add_distrib]
 have joint:(∑i,u i*p i)=(∑i,l i*p i)+∑i,t i*p i:=by
  simp only[u,add_mul,Finset.sum_add_distrib]
 refine highCost77 (d:=d) (Finset.sum_nonneg fun i _=>ln i) (weak l ln) (weak t tn) th ?_ ?_
 ·rcases modes with ⟨big,gap⟩|⟨d2,bn,gap⟩|⟨d1,bn,test⟩|⟨d1,⟨W,wd,wn,raw⟩,gap⟩
  ·exact .inl ⟨big,full,gap⟩
  ·refine .inr (.inl ⟨d2,?_,gap⟩)
   simpa only [d2,Nat.cast_ofNat,show 3*(2:ℝ)+1=7 by norm_num] using prim bn
  ·refine .inr (.inr (.inl ⟨d1,?_,?_⟩))
   ·simpa only [d1,Nat.cast_one,show 3*(1:ℝ)+1=4 by norm_num] using prim bn
   rcases test with ⟨tf|tg,gap⟩|gap
   ·refine .inl ⟨?_,gap⟩
    rw[<-joint]
    have run (i:I):(Point.paths m).run y u (y i)=((a i+d:ℕ):ℝ):=by
     rw[uv,d1,Nat.cast_add,Nat.cast_one]
    simpa using v.uAmm m pos rp mr fd pay tf cap un run
   ·have b3:∑i,l i*p i<=(3:ℝ):=by
     simpa using tg.upper v m pos fac rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
    exact .inl ⟨by linarith only [b3,th],gap⟩
   exact .inr gap
  refine .inr (.inr (.inr ⟨d1,by simpa [d1] using full,?_,gap⟩))
  rw[<-joint]
  apply fromHits77 pp
  obtain ⟨F⟩:=znF m (show W≠0 by intro h;apply wn;rw[h,Polynomial.map_zero]) wd
  let J:={i:I//p i=1}
  let yy:=fun i:J=>y i
  let r:=fun i:J=>3*u i
  have ub (i:J):(Point.paths m).run yy r (yy i)<=m.val F.z+∑j,(Point.paths m).d (yy i) (F.points R rp j):=by
   have cash:((3*(a i+1):ℕ):ℝ)<=(M i:ℝ):=by
    have c:=v.cap i
    exact_mod_cast (show 3*(a i+1)<=M i by clear * - c d1;omega)
   apply le_trans (restrict77 (p:=p) (D:=D) (fun _ _=>(Point.paths m).nn _ _) un uv i.val)
   apply F.lower (yy i) (zVX (v.qn i)) _ rp cash (cash.trans (mr i))
   have r0:=zbC m (raw i i.property)
   rw [form_map] at r0
   exact r0
  have upper:=(Point.paths m).uDjY yy r (m.val F.z) F.nn (F.points R rp) ub s
  rw[F.zLR wd wn,zero_add] at upper
  refine le_trans ?_ (upper.trans ?_)
  ·apply Finset.sum_le_sum
   intro i _
   exact le_mul_of_one_le_left (mul_nonneg (by norm_num) (un i)) (meet i i.property)
  calc
   _<=∑_j:Fin 14,(1:ℝ):=by
    apply Finset.sum_le_sum
    intro j _
    exact ((Point.spec s (F.points R rp j) _).mp le_rfl).1
   _=_:=by simp
 intro l₀
 have b:=both.2 z l₀
 rw[zn] at b
 linarith only [b]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
local notation "φ" =>algebraMap L[X] (FractionRing L[X])
local notation "V("y")" =>eval₂RingHom φ y
variable {I:Type} [Fintype I] [Nonempty I] {h H f B:L[X][X]} {d g e:ℕ}
 {P Q:I->L[X]} {a p:I->ℕ} {x:L} {r a₄ a₂ a₀:L[X]}
variable {dL:Hasse (FractionRing L[X])} (N:Native (F:=L) dL)
include N in
private theorem Bench.quotient77 (v:Bench h B 14 P Q a p x 0)
 (fac:h=C X*H) (fd:f.natDegree<=5) (zero:B.map (evalRingHom 0)=0)
 (top:B.coeff 14≠0) (ord:(B.coeff 14).rootMultiplicity 0=1)
 (rk:X^(2*0)∣r) (kh:∀i,X^(a i)∣form h 4 (P i) (Q i))
 (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*dL.d1 (y i))
 (recov:∀i,V(y i) B=φ r*(V(y i) h^3*dL.d2 (y i))):
 ∃W:L[X][X],W.natDegree≤14/\W.map (evalRingHom 0)≠0/\
  ∀i,p i=1->X^(3*a i)∣form W 14 (P i) (Q i):=by
 let A:=C r*(H*(f+(X+C (C x))*H))
 have deg:(h*A).natDegree<=13:=small77 v.hd.le fd (zOY v.hd.le fac) x r
 have dv:C X∣h*A:=dvd_mul_of_dvd_left ⟨H,fac⟩ _
 obtain ⟨W,hw,wd,wn⟩:=nonzero77 v.bd zero top ord dv deg
 refine ⟨W,wd,wn,?_⟩
 have split:C X*(C X*W)=C X*B+h*(C r*zFb H f h x):=by
  rw [<-hw]
  dsimp only [A,zFb]
  rw[fac];ring
 intro i hi
 have hit:(P i).eval 0=x*(Q i).eval 0:=by
  by_contra ng
  simp only [v.hit i,if_neg ng] at hi
  contradiction
 have qn:(Q i).eval 0≠0:=by
  intro z
  rw[z,mul_zero] at hit
  exact (v.pq i).elim (fun no=>no hit) (fun no=>no z)
 obtain ⟨yy,hy⟩:=wxk (v.pq i) hit (ye i)
 apply ziA (v.qn i) (ye i) wd
 apply peel
 apply peel
 have bill:=zSu N (s:=a i) x (h:=h) (A:=H) (g:=0) (by rwa [add_zero]) yy hy
  (zbP qn (v.qn i) (ye i) v.hd.le (kh i)) (by rw[map_zero];exact high.vanish _)
  (slo i).symm (recov i) rk
 rw [<-split,map_mul,map_mul] at bill
 simpa only [coe_eval₂RingHom,eval₂_C] using bill
include N in
private theorem Bench.highPositive77 (v:Bench h B e P Q a p x g)
 (he:e=14) (pos:0<d) (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
 (paint:Nonempty (Paint P Q p H x d))
 (src:h=C a₄*X^4+C a₂*X^2+C a₀)
 (fd:f.natDegree<=5) (fp:f.map (evalRingHom 0)≠0)
 (rk:X^(2*g)∣r) (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*dL.d1 (y i))
 (recov:∀i,V(y i) B=φ r*(V(y i) h^3*dL.d2 (y i)))
 (peak:Prop) (tiny:peak->d=1)
 (test:¬peak->¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 5\/¬ucD.OrdinaryOrder (h.comp (C (C x)+X)) 5)
 (top:B.coeff 14≠0)
 (fallback:d<=2->umF h B e P Q a p g<=wlB 14 d peak (X^(d+1)∣a₂/\X^(d+3)∣h.eval (C x))):
 umF h B e P Q a p g-urT e B<=if peak then 28 else (171:ℝ)/10*d:=by
 subst e
 let goal:ℝ:=(if peak then 28 else (171:ℝ)/10*d)+urT 14 B
 apply sub_le_iff_le_add.mpr
 change umF h B 14 P Q a p g<=goal
 have natural:(if peak then 28 else (171:ℝ)/10*d)<=goal:=le_add_of_nonneg_right (VAG _ _)
 have kh (i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw [v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have dv:C X∣h:=by rw [fac,map_pow];exact dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _
 obtain ⟨red,eq,rc⟩:=v.toWall.reduce fac
 have hs:=zSd (VVt src fac) pr x
 by_cases gp:0<g
 ·obtain ⟨T,te,no⟩:=hs
  have tr:Trial h 4 P Q p (4+d):=by
   apply wnq v.hd v.hit
   refine ⟨T,te,?_⟩
   rwa [fac,eval_mul,eval_C,show 4+d+1=d+5 by clear * -;omega,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  have floor:(14:ℝ)<=goal:=by
   have dd:(1:ℝ)<=d:=by exact_mod_cast pos
   by_cases h:peak <;>simp only [h,if_true,if_false] at natural <;>linarith only [dd,natural]
  refine VOm (v.repair (by intro z;clear * - gp z;omega) tr (fun _=>rfl) ?_) gp v.room (by decide)
   (le_trans (by norm_num) floor) (.inr (.inr floor))
  intro _
  simp only [zjE,pow_zero,map_one,one_mul]
  exact ziU N x P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh
 have gz:=Nat.eq_zero_of_not_pos gp
 subst g
 have unit (i:I):(Q i).eval 0≠0:=(paint.some.pt i).2.1
 have fixed:zEs h B 14 P Q a:=by
  intro α
  obtain ⟨A,_,deg,pay⟩:=ziU N α P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh
  exact ⟨A,deg,by simpa only [mul_zero,add_zero] using pay⟩
 have pay (i:I):X^(shade a d i+d)∣form f 5 (P i) (Q i):=by
  rw [<-eq i]
  have reg:high 0 (y i):=divreg (unit i) (by rw[ye i];exact high.basic _)
  apply ziA (v.qn i) (ye i) fd
  rw[slo i]
  have ordH:=zbP (h:=h) (k:=a i) (unit i) (v.qn i) (ye i) v.hd.le (kh i)
  have ordD:=(usU N reg).1
  have product:=high.mul ordH ordD
  rw [Nat.add_zero] at product
  exact product
 have sealProof:B.map (evalRingHom 0)≠0->Seal H B 4 14 P Q (shade a d) (fun i=>shade a d i+(3*d+1)):=by
  intro _ i
  let α:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,raw⟩:=fixed α
  refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
   ?_,fun lt=>False.elim ((not_lt.mpr red.hd.ge) lt),?_⟩
  ·simp [fac,pos.ne']
  intro j meet
  have act:(P j).eval 0=α*(Q j).eval 0:=by
   unfold α
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
   rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  refine dvd_trans (pow_dvd_pow _ ?_) (raw j act)
  have ej:=eq j
  dsimp only
  clear * - ej;omega
 have positive (i:I):0<capW a p 0 1 i:=by unfold capW;clear * -;omega
 let z:ℝ:=(89/10)/Fintype.card I
 have zn:z*Fintype.card I=89/10:=div_mul_cancel₀ _ (by positivity)
 have tr:=wnq (w:=4) red.hd v.hit hs
 have project:=(qbp (p:=p) (c:=3*d+1) v.toWall fac pr fixed unit pos le_rfl).projection77
  positive v.hit tr fd fp pay sealProof (goal:=goal)
 have go:(3<=d/\171/10*(d:ℝ)<=goal)\/
  (d=2/\B.map (evalRingHom 0)≠0/\171/5<=goal)\/
  (d=1/\B.map (evalRingHom 0)≠0/\
   (((Trial f 5 P Q p 4\/Trial H 4 P Q p 3)/\171/10<=goal)\/28<=goal))\/
  (d=1/\(∃W:L[X][X],W.natDegree≤14/\W.map (evalRingHom 0)≠0/\
   ∀i,p i=1->X^(3*(shade a d i+1))∣form W 14 (P i) (Q i))/\28+2317/500≤goal)\/
  umF h B 14 P Q a p 0<=goal:=by
  by_cases large:3<=d
  ·have np:¬peak:=fun h=>by have k:=tiny h;clear * - k large;omega
   exact .inl ⟨large,by rwa[if_neg np] at natural⟩
  have sm:d<=2:=by clear * - large;omega
  by_cases bn:B.map (evalRingHom 0)≠0
  ·rcases show d=1\/d=2 by clear * - sm pos;omega with d1|d2
   ·refine .inr (.inr (.inl ⟨d1,bn,?_⟩))
    by_cases pk:peak
    ·exact .inr (by rwa[if_pos pk] at natural)
    have fd1:h=C (X^1)*H:=by rwa [<-d1]
    have tight:=uCBS fd red.hd v.hit fd1 (test pk)
    exact .inl ⟨tight,by simpa [pk,d1] using natural⟩
   have np:¬peak:=fun h=>by have k:=tiny h;clear * - k d2;omega
   refine .inr (.inl ⟨d2,bn,?_⟩)
   rw [if_neg np,d2] at natural
   linarith only [natural]
  have zero:=not_ne_iff.mp bn
  have marked:0<(B.coeff 14).rootMultiplicity 0:=by
   rw [rootMultiplicity_pos top]
   have c:=congrArg (fun q:L[X]=>q.coeff 14) zero
   simpa only [Polynomial.IsRoot.def,coeff_map,coe_evalRingHom,coeff_zero] using c
  have seen:(1:ℝ)<=(B.coeff 14).rootMultiplicity 0:=by exact_mod_cast marked
  have charge:=fallback sm
  refine .inr (.inr (.inr ?_))
  by_cases pk:peak
  ·have d1:=tiny pk
   by_cases first:(B.coeff 14).rootMultiplicity 0=1
   ·have h1:h=C X*H:=by simpa only [d1,pow_one] using fac
    obtain ⟨W,wd,wn,paid⟩:=v.quotient77 N h1 fd zero top first rk kh y ye slo recov
    refine .inl ⟨d1,⟨W,wd,wn,?_⟩,?_⟩
    ·intro i hi
     have rel:shade a d i+1=a i:=by have ei:=eq i;clear * - ei d1;omega
     rw[rel];exact paid i hi
    norm_num [goal,urT,pk,first]
   have two:(2:ℝ)<=(B.coeff 14).rootMultiplicity 0:=by
    exact_mod_cast (show 2<=(B.coeff 14).rootMultiplicity 0 by clear * - marked first;omega)
   right
   norm_num [goal,urT,pk,d1,wlB] at charge ⊢
   linarith only [charge,two]
  right
  rcases show d=1\/d=2 by clear * - sm pos;omega with d1|d2
  ·norm_num [goal,urT,pk,d1,wlB] at charge ⊢
   linarith only [charge,seen]
  norm_num [goal,urT,pk,d2,wlB] at charge ⊢
  split at charge <;>linarith only [charge,seen]
 have alt:((3<=d/\171/10*(d:ℝ)<=goal)\/
  (d=2/\B.map (evalRingHom 0)≠0/\171/5<=goal)\/
  (d=1/\B.map (evalRingHom 0)≠0/\
   (((Trial f 5 P Q p 4\/Trial H 4 P Q p 3)/\171/10<=goal)\/28<=goal))\/
  (d=1/\(∃W:L[X][X],W.natDegree≤14/\W.map (evalRingHom 0)≠0/\
   ∀i,p i=1->X^(3*(shade a d i+1))∣form W 14 (P i) (Q i))/\28+2317/500≤goal))\/
  umF h B 14 P Q a p 0<=goal:=by
  rcases go with a|b|c|d|ready
  ·exact .inl (.inl a)
  ·exact .inl (.inr (.inl b))
  ·exact .inl (.inr (.inr (.inl c)))
  ·exact .inl (.inr (.inr (.inr d)))
  exact .inr ready
 rcases alt with c|ready
 case inr=>exact ready
 have fee:=project c z zn
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  exact Finset.sum_congr rfl fun i _=>by exact_mod_cast eq i
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only [ss,rc,Nat.cast_add,Nat.cast_mul]
 unfold z at fee zn
 norm_num [ueJ,ue3] at fee ⊢
 linarith only [fee,congrArg (fun t:ℝ=>t*d) zn]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
local notation "φ" =>algebraMap L[X] (FractionRing L[X])
local notation "V("y")" =>eval₂RingHom φ y
variable {I:Type} [Fintype I] [Nonempty I] {h H f B:L[X][X]} {g e:ℕ}
 {P Q:I->L[X]} {a p:I->ℕ} {x:L} {r a₄ a₂ a₀:L[X]}
variable {dL:Hasse (FractionRing L[X])} (N:Native (F:=L) dL)
private theorem fanBound77 (g:ℕ) (small:g<=1) (N:ℕ) (nonzero:(N:ℝ)≠0)
 (a p res k:ℝ) (z:ℝ) (zn:z*N=89/10)
 (paid:6*z*(a+N*((↑(2*g:ℕ):ℝ)/3))+6*z*(161/50)*p-3*(161/50)^2*(5/6)+
  (0-6*(161/50))*(5/6*(4+((↑(2*g:ℕ):ℝ)/3)))<=
   res+4*0+((↑(2*g:ℕ):ℝ)/3)*14+3*z^2*k):
 6*z*a+6*z*(161/50)*p+29-3*(161/50+3)^2+17271/1000*g-res-3*z^2*k<=5:=by
 interval_cases g <;>norm_num at paid ⊢ <;>linarith only [paid,zn]
include N in
private theorem Bench.fan77 (v:Bench h B e P Q a p x g)
 (he:e=14) (pr:h.map (evalRingHom 0)≠0)
 (no:∀U V:L[X],V.eval 0≠0->U.eval 0=x*V.eval 0->X^5∣form h 4 U V->X^5∣form f 5 U V->False)
 (src:h=C a₄*X^4+C a₂*X^2+C a₀) (b0:X^2∣a₂) (h0:X^4∣h.eval (C x))
 (fd:f.natDegree<=5) (rk:X^(2*g)∣r)
 (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*dL.d1 (y i))
 (recov:∀i,V(y i) B=φ r*(V(y i) h^3*dL.d2 (y i))):
 umF h B e P Q a p g<=5:=by
 subst e
 have tr:=wnq (w:=4) v.hd v.hit (zSd src pr x)
 by_cases gh:1<g
 ·have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
   rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  refine VOm (v.repair (u:=0) (c:=0+1) (fun _=>pr) tr (fun _=>rfl) ?_)
   (by clear * - gh;omega) v.room (by decide) (by norm_num) (.inr (.inl gh))
  intro _
  simp only[zjE,pow_zero,map_one,one_mul]
  exact qBH N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by clear * - gh;omega) rk kh
 have bd (i:I) (one:p i=1):a i<=4:=by
  have act:(P i).eval 0=x*(Q i).eval 0:=by
   by_contra ng
   simp only [v.hit i,if_neg ng] at one
   contradiction
  have qe:(Q i).eval 0≠0:=by
   intro z
   rw[z,mul_zero] at act
   exact (v.pq i).elim (fun no=>no act) (fun no=>no z)
  by_contra! hi
  have hh:X^5∣form h 4 (P i) (Q i):=by
   rw[v.eq i] at hi
   apply dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt hi))
   simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  refine no _ _ qe act hh ?_
  apply ziA (v.qn i) (ye i) fd
  rw[slo i]
  have ordH:=zbP (h:=h) (k:=5) qe (v.qn i) (ye i) v.hd.le hh
  have ordD:=(usU N (wxk (v.pq i) act (ye i)).1).1
  have product:=high.mul ordH ordD
  rw [Nat.add_zero] at product
  exact product
 have fix:Repair h B 14 P Q a p 4 (2*g) 0 0:=
  v.repair (fun _=>pr) tr (fun _=>rfl) (by intro bad;clear * - bad;omega)
 have cap (i:I):3*a i+2*g+0*p i<=capW a p g 1 i:=by unfold capW wuw;clear * -;omega
 have pm (i:I):2*p i<=capW a p g 1 i:=by unfold capW wuw;clear * -;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have fee:=fix.uDh1 cap pm (uBNx N src b0 h0 pr fd v.hd.le v.pq ye slo v.hit) bd
  (by intro i;unfold capW;clear * -;omega) (161/50) ((89/10)/Fintype.card I) (by norm_num)
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at fee
 have estimate:=fanBound77 g (le_of_not_gt gh) _ n (∑i,(a i:ℝ)) (∑i,(p i:ℝ))
  ((resultant h B 4 14).rootMultiplicity 0:ℝ) (∑i,∑j,kernel P Q (capW a p g 1) i j)
  ((89/10)/Fintype.card I) (div_mul_cancel₀ _ n) (by norm_num at fee ⊢;exact fee)
 norm_num [umF,ueJ,ue3,uhc] at estimate ⊢
 exact estimate
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
section UnitFlexFarSite60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
open Twin (we2)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:wkH D T r U ℓ t.P t.Q)
open ugW
theorem u3y (ur:U∣r^98000) {x:L} (rx:(μ r).eval x≠0):ordK(x,U)=0:=by
 apply rootMultiplicity_eq_zero
 intro u
 have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
 rw[map_pow,eval_pow] at k
 exact pow_ne_zero _ rx k
include NL sd in
private theorem zog
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
 t.wn1 (some x)<=((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (13:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+(if t.tier.e=14 then (57:ℝ)/10 else if t.tier.e=13 then 6 else we2 t.tier.e)*ordK(x,m.q):=by
 have z:token D (some x)=0:=by have:=zGq D (some x);omega
 have ml:wfg D T x=0:=by
  by_cases ongrid:∃j:I,point j=x
  case neg=>exact u7v D T ongrid
  obtain ⟨j,rfl⟩:=ongrid
  rw[u0n,wo8,if_neg]
  rintro (k|ll)
  ·apply hx
   rw[token,wnw,badge,if_pos k]
  change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
  rw[eval_map_apply] at tx
  exact ll.2 ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
 let p:=wage t.P t.Q (target D) (wfg D T)
 have px:p (some x)=fun _=>0:=by
  funext i
  simp only[p,wage,ml,ite_self]
 have n:0< Fintype.card (↥t.labels):=by
  rw[Fintype.card_coe]
  exact lt_of_lt_of_le (by decide:0<70000000) t.n
 obtain ⟨c,div,fee⟩:=t.frame.uBFw n rfl t.tier.low t.tier.high (some x) (μ T)
  (t.raw NL (some x)) p px
 have ch:=m.finite t.ct tp aux x hx div
 obtain ⟨G,dG,dgc,formT⟩:=sd.valT
 have gn:μ T≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr t.tn
 have gd:rootMultiplicity x G<=ordK(x,T):=(le_rootMultiplicity_iff gn).mpr
  ((pow_rootMultiplicity_dvd G x).trans dG)
 have va (i:↥t.labels):we4 W₀ H₀ 4 h₀ t.P t.Q (some x) i=
  4*ordK(x,T)+rootMultiplicity x G:=by
  rw[we4,up,dn,wgJ _ t.frame.hc (t.frame.sheet.pd i),wsW (t.frame.fn i)]
  obtain ⟨C₀,M,cp,cm,eq⟩:=formT i
  exact uBPw x tx cp cm (t.frame.fn i) eq
 let N:ℝ:=Fintype.card (↥t.labels)
 let a':=we4 W₀ H₀ 4 h₀ t.P t.Q (some x)
 let k:=metric W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
 have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,T)+rootMultiplicity x G):=by
  simp only[a',va,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
 have kl (i j:↥t.labels):(ordK(x,T):ℝ)<=k i j:=by
  apply uA2m t.P t.Q _ W₀ x _ sd.detT
  intro l
  rw[wuw,va l]
  omega
 have ke:N*N*ordK(x,T)<=∑i,∑j,k i j:=by
  have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
   Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
 by_cases he:t.tier.e=14
 ·obtain ⟨c',dv,rate⟩:=t.frame.uC8M n he (some x) (ordK(x,T)) (rootMultiplicity x G)
   (t.raw NL (some x)) p px va ke
  have ch':=m.finite t.ct tp aux x hx dv
  rw[ux,mul_zero,zero_add] at ch'
  let lead:=urT t.tier.e (chart W₀ t.tier.J A (some x))
  have alt:2317/500*min (10*(ordK(x,T):ℝ)+3*rootMultiplicity x G+2*wrp W₀ t.tier.G a (some x)) (14*ordK(x,T))<=lead+121*((1/N)^2*(∑i,∑j,k i j)-ordK(x,T)):=by
   let μ₀:=ordK(x,T)
   let M:=wuw (we4 W₀ H₀ 4 h₀ t.P t.Q (some x)) (p (some x)) (wrp W₀ t.tier.G a (some x))
   let L₀:=min (10*μ₀+3*rootMultiplicity x G+2*wrp W₀ t.tier.G a (some x)) (14*μ₀)
   have cap (i:↥t.labels):μ₀+L₀<=M i:=by unfold M wuw L₀ μ₀ <;>rw[va] <;>omega
   have dv (i:↥t.labels):X^μ₀∣dn t.Q (some x) i:=by
    rw[dn,uni,uqU]
    exact (pow_rootMultiplicity_dvd (μ T) x).trans (sd.zPL i)
   have nu (i:↥t.labels):(up W₀ t.P t.Q (some x) i).eval 0≠0:=by
    refine (t.frame.sheet.wmf (some x) i).resolve_right (not_not.mpr ?_)
    rw[dn,uni,taylor_eval,zero_add]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (sd.zPL i) tx
   have val (i:↥t.labels):X^L₀∣Push.form (chart W₀ t.tier.J A (some x)) 14
    (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i):=by
    have hw:=t.raw NL (some x) i
    rw[he,show tord (μ T) (some x)=μ₀ from rfl] at hw
    apply (mul_dvd_mul_iff_left (pow_ne_zero (2*μ₀) X_ne_zero)).mp
    rw[<-pow_add]
    refine dvd_trans (pow_dvd_pow _ ?_) hw
    rw[va]
    unfold L₀ μ₀
    omega
   have nz:(chart W₀ t.tier.J A (some x)).coeff 14≠0:=by
    rw[Push.chart,coeff_map]
    exact wjY (t.qrJ he) 0 (some x)
   have h:=uAQr.qzx _ _ _ M μ₀ 14 L₀ (min_le_right _ _) n cap nu dv val kl nz
   have w:(ordK(x,T):ℝ)<=(1/N)^2*(∑i,∑j,k i j):=by
    have pn:0<N:=by unfold N;exact_mod_cast n
    field_simp
    linarith only[ke]
   unfold lead urT
   rw[if_pos he]
   change (L₀:ℝ)<=rootMultiplicity 0 ((chart W₀ t.tier.J A (some x)).coeff 14)+
    26*((1/N)^2*(∑i,∑j,k i j)-ordK(x,T)) at h
   unfold L₀ μ₀ at h
   push_cast at h
   linarith only[h,w,Nat.cast_nonneg (α:=ℝ) (rootMultiplicity 0 ((chart W₀ t.tier.J A (some x)).coeff 14))]
  have bound:=rate (ordK(x,m.q)) (Nat.cast_nonneg _) (by exact_mod_cast ch') gd lead (VAG _ _) alt
  unfold lead at bound
  unfold wn1 uk6
  simp only[<-show p=wage t.P t.Q (target D) (wfg D T) from rfl,wos,capW,z,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at bound
  have drop (a b: ↥t.labels->ℕ) (u:ℕ):capW a b u 0=wuw a b u:=by
   funext i
   simp [capW]
  simp [he,we2,drop] at bound ⊢
  have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
   Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
  have hg:rootMultiplicity x G<=ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
   (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
  have hg':(rootMultiplicity x G:ℝ)<=ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg
  simp only[coe_mapRingHom] at hg'
  linarith! only [bound,hg']
 refine (t.u7b _).trans ?_
 simp only[if_neg he,zero_mul,add_zero]
 have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
  (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
 have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+(if t.tier.e=13 then 16 else 19)*tord (μ T) (some x)+
  (if t.tier.e=13 then 33/2 else if t.tier.e=14 then 14 else 12)*rootMultiplicity x G-
  (if t.tier.e=13 then 429/16 else 44)*ordK(x,T)<=(if t.tier.e=13 then (-165/16) else 3)*(ordK(x,T):ℝ)+(if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0)))+(if t.tier.e=13 then (6:ℝ) else we2 t.tier.e)*ordK(x,m.q):=by
  rw[show tord (μ T) (some x)=ordK(x,T) from rfl]
  rw[ux,mul_zero,zero_add] at ch
  have hc:3*(c:ℝ)<=3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast ch
  have hg:(rootMultiplicity x G:ℝ)<=ordK(x,T):=by exact_mod_cast gd
  have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
   Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
  have hg1:rootMultiplicity x G<=ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
   (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
  have hg2:(rootMultiplicity x G:ℝ)<=ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg1
  unfold we2
  split_ifs<;>linarith only[hc,hg,hg2,Nat.cast_nonneg (α:=ℝ) (ordK(x,T)),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
 unfold uk6
 simp only[<-show p=wage t.P t.Q (target D) (wfg D T) from rfl,wos,capW,z,
  Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
 simp only[k,metric,px] at pay
 exact pay.trans e
include NL sd in
theorem xhg
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
 t.wn1 (some x)<=((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+we2 t.tier.e*ordK(x,m.q):=by
 have fee:=t.zog NL sd m tp aux x hx tx ux
 by_cases he:t.tier.e=14
 ·norm_num[he,we2] at fee ⊢
  linarith only[fee,Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q)),
   Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))]
 by_cases h:t.tier.e=13
 ·norm_num[h,we2] at fee ⊢
  linarith only[fee,Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
 simpa only[if_neg he,if_neg h] using fee
include NL sd in
theorem uAu0
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1):
 t.wn1 (some x)<=(if x∈wkU D then uiI t.tier.e else 0)+
  ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+we2 t.tier.e*ordK(x,m.q)):=by
 by_cases h:(μ r).eval x=0
 ·have z:=t.Ftk NL sd rn rt aux x h
  have nn:0<=(if x∈wkU D then uiI t.tier.e else 0):=by
   unfold uiI;split_ifs <;>norm_num
  have nn':0<=we2 t.tier.e*ordK(x,m.q):=by unfold we2;split_ifs<;>positivity
  have nn68:0<=(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
  linarith only[z,nn,nn',nn68]
 have h':ordK(x,r)=0:=rootMultiplicity_eq_zero h
 have uz:=u3y ur h
 by_cases tx:(μ T).eval x=0
 ·have z:=t.xhg NL sd m tp aux x hx tx uz
  have nn:0<=(if x∈wkU D then uiI t.tier.e else 0):=by
   unfold uiI;split_ifs <;>norm_num
  rw[h',uz,Nat.cast_zero,mul_zero,mul_zero,zero_add,sub_zero]
  exact z.trans (le_add_of_nonneg_left nn)
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 have p:=t.uAuz NL m tp rn aux x hx 0 (.inl rfl)
 simp only[h',uz,tz,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
 have nn68:0<=(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
 linarith only [p,nn68]
theorem uAzyAt (rate:ℝ):
 (∑x∈places t.W,t.wi2 x rate)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.wi2 (some x) rate:=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
  (show Function.Injective (some:L->Option L) from fun _ _ h=>Option.some.inj h).injOn,
  show t.wi2 none rate=0 by simp[wi2,wj9],zero_add,Finset.sum_filter]
 refine Finset.sum_congr rfl fun x _=>?_
 split
 ·rfl
 rename_i eq
 have z:token D (some x)=1:=not_not.mp eq
 have n:wj9 D (some x)≠1:=by
  by_cases h:∃i,point i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[token,wnw,badge] at z
   rw[wj9,u2K]
   split_ifs at z ⊢<;>omega
  rw[wj9,u7T D h];omega
 simp[wi2,n]
theorem uAzy:
 (∑x∈places t.W,t.wi2 x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.wi2 (some x):=t.uAzyAt _
theorem wageMono (x:Option L) {r r':ℝ} (le:r<=r'):t.wi2 x r<=t.wi2 x r':=by
 unfold wi2
 split_ifs
 ·exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right le (by positivity)) (by positivity)
 all_goals exact le_rfl
def wmQ (x:Option L):ℝ:=if t.tier.e=14 then t.wi2 x else 0
theorem uCNy:
 (∑x∈places t.W,t.wmQ x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.wmQ (some x):=by
 by_cases e:t.tier.e=14
 ·simpa only [wmQ,if_pos e] using t.uAzy
 simp[wmQ,e]
def wm42 (x:Option L):ℝ:=if t.tier.e=14 then t.wi2 x 42 else 0
theorem sum42:
 (∑x∈places t.W,t.wm42 x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.wm42 (some x):=by
 by_cases e:t.tier.e=14
 ·simpa only [wm42,if_pos e] using t.uAzyAt 42
 simp[wm42,e]
include NL sd in
theorem uCDR
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1):
 t.wn1 (some x)+t.wm42 (some x)<=(if x∈wkU D then uiI t.tier.e else 0)+
  ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+we2 t.tier.e*ordK(x,m.q)):=by
 have fee:=t.uAu0 NL sd m tp rn ur rt aux x hx
 by_cases he:t.tier.e=14
 case neg=>simpa only[wm42,if_neg he,add_zero] using fee
 by_cases h:T=1/\wj9 D (some x)=1
 case neg=>simpa only[wm42,wi2,if_pos he,if_neg h,add_zero] using fee
 by_cases gp:0<wrp W₀ t.tier.G a (some x)
 case neg=>simpa only[wm42,wi2,if_pos he,if_pos h,if_neg gp,add_zero] using fee
 rw[wm42,if_pos he,wi2,if_pos h,if_pos gp]
 have on:∃i,point i=x:=by
  by_contra off
  have e:=h.2
  simp [wj9,u7T D off] at e
 have rx:(μ r).eval x≠0:=fun eq=>t.zTH sd x eq on
 have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
 have zero:wfg D T x=0:=by
  obtain ⟨j,rfl⟩:=on
  have e:=h.2
  rw[wj9,u2K] at e
  rw[u0n,wo8]
  split_ifs at e ⊢<;>omega
 have tx0:tord (μ T) (some x)=0:=rootMultiplicity_eq_zero tx
 obtain ⟨d,dv,p⟩:=t.VXB42 NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
  he tx0 gp x rfl h.2
 have bd:=m.finite t.ct tp aux x hx dv
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 rw[u3y ur rx,tz] at bd
 have bound:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3*d<=ordK(x,m.q))
 rw[show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
 have nn:0<=(if x∈wkU D then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
 rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),tz,u3y ur rx]
 have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
 rw[he] at nn
 norm_num[he,we2,uc2] at p ⊢
 simp only[coe_mapRingHom] at ng bound
 linarith only [p,nn,bound,ng,Nat.cast_nonneg (α:=ℝ) d]
theorem XhF (tp:uh7 D T):
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,T))=T.natDegree:=by
  have inc:(μ T).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have tx:(μ T).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   refine Finset.mem_filter.mpr ⟨by simp only[W,Finset.mem_union];tauto,?_⟩
   by_cases ongrid:∃j:I,point j=x
   case neg=>rw[token,wu1 D ongrid];omega
   obtain ⟨j,rfl⟩:=ongrid
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   have miss:¬2<=D.k j:=fun h=>tp.clear j h ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
   rw[token,wnw,badge,if_neg miss];omega
  have z:=zJn _ (μ T) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
private theorem XjQ (D:ubN) (T:K[X]) (S:Finset L):
 (S.filter (fun x=>x∈wkU D/\(μ T).eval x≠0)).card+ucL D T<=D.n1:=by
 let U:=Finset.univ.filter (fun j:I=>D.k j=1)
 let V:=U.filter (fun j=>T.eval (BinaryIRSProfile.domain j)=0)
 have e:V.card=ucL D T:=by simp only[V,U,Finset.filter_filter,ucL]
 have h:S.filter (fun x=>x∈wkU D/\(μ T).eval x≠0)⊆(U\V).image point:=by
  intro x hx
  obtain ⟨_,mem,ne⟩:=Finset.mem_filter.mp hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp mem
  refine Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
  intro bad
  have y:=(Finset.mem_filter.mp bad).2
  apply ne
  change eval (ι (BinaryIRSProfile.domain i)) (T.map ι)=0
  rw[eval_map_apply,y,map_zero]
 have c:=(Finset.card_le_card h).trans Finset.card_image_le
 rw[<- e]
 have hz:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
 unfold n1
 have ue:U.card=(Finset.univ.filter fun j:I=>D.k j=1).card:=rfl
 rw[<-ue]
 omega
include NL sd in
theorem uBcl
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1):
 t.wn1 (some x)+t.wm42 (some x)<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0)+
  ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+we2 t.tier.e*ordK(x,m.q)):=by
 by_cases tx:(μ T).eval x=0
 ·have notr:(μ r).eval x≠0:=by
   intro rx
   have co:=rt.map μ
   obtain ⟨a,b,h⟩:=co
   apply_fun Polynomial.eval x at h
   rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
   exact zero_ne_one h
  have tr:T≠1:=by intro e;rw[e,map_one,eval_one] at tx;exact one_ne_zero tx
  have uz:=u3y ur notr
  have p:=t.xhg NL sd m tp aux x hx tx uz
  simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,wm42,wi2,tr,
   false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
   uz,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add]
  exact p
 simpa only[tx,ne_eq,not_false_eq_true,and_true] using
  t.uCDR NL sd m tp rn ur rt aux x hx
private theorem zr1 {F:Type*} [Field F] (a:F[X]):
 Twin.core47 a∣a/\(∀b:F[X],b∣a->b∣a.derivative->b∣Twin.core47 a):=by
 unfold Twin.core47
 exact ⟨EuclideanDomain.gcd_dvd_left _ _,fun _ l r=>EuclideanDomain.dvd_gcd l r⟩
private theorem zTz (x:L):
 ordK(x,Twin.core47 (D.gj 2))=ordK(x,D.gj 2)-ordK(x,D.gj 2)%2:=by
 classical
 have dc:=(zr1 (D.gj 2)).1
 have cn:(Twin.core47 (D.gj 2)).map ι≠0:=
  (Polynomial.map_ne_zero_iff ι.injective).mpr (ne_zero_of_dvd_ne_zero D.ucc dc)
 have dn:(denominator (D.gj 2)).map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr (uta _ D.ucc).1
 have fact:Twin.core47 (D.gj 2)*denominator (D.gj 2)=D.gj 2:=
  EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero D.ucc dc) dc
 have eq:(Twin.core47 (D.gj 2)).map ι * (denominator (D.gj 2)).map ι=(D.gj 2).map ι:=by
  rw[<-Polynomial.map_mul,fact]
 have eqm:=congrArg (rootMultiplicity x) eq
 rw[rootMultiplicity_mul (mul_ne_zero cn dn),uAk9 ι _ D.ucc x] at eqm
 simp only[coe_mapRingHom]
 omega
private theorem qqj (x:L) (d:ℕ) (div:(C (X^d):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x)):
 d<=ordK(x,D.gj 2):=by
 have hn:μ (D.gj 2)≠0:=Polynomial.map_ne_zero D.ucc
 rw[<-wsW hn (H₀-4*W₀) x]
 apply (le_rootMultiplicity_iff (wjY hn _ _)).mpr
 rw[C_0,sub_zero]
 have h:((Push.chart W₀ H₀ h₀ (some x)).coeff 4)=uni (H₀-4*W₀) (μ (D.gj 2)) (some x):=by
  rw[wry,coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
 rw[<-h]
 obtain ⟨P,eq⟩:=div
 rw[eq,coeff_C_mul]
 exact dvd_mul_right _ _
private def wrZ (x:L):Prop:=
 x∈(low D).image point
private def wrL (x:L):ℝ:=
 if (μ T).eval x≠0 then
  (189:ℝ)/200*ordK(x,Twin.core47 (D.gj 2))+(if wrZ (D:=D) x then 63/100 else 0)
 else 0
private theorem zCt (x:L):0<=wrL (D:=D) (T:=T) x:=by
 unfold wrL
 split_ifs<;>positivity
private theorem zkj (x:L) (d:ℕ)
 (div:(C (X^d):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x))
 (tx:(μ T).eval x≠0) (lo:wrZ (D:=D) x):
 (63:ℝ)/100*d<=wrL (D:=D) (T:=T) x:=by
 have h:=qqj (D:=D) (ix:=ix) x d div
 have k:=zTz (D:=D) x
 have b:d<=ordK(x,Twin.core47 (D.gj 2))+1:=by omega
 have br:(d:ℝ)<=ordK(x,Twin.core47 (D.gj 2))+1:=by exact_mod_cast b
 simp only[wrL,if_pos tx,if_pos lo]
 linarith only[br,Nat.cast_nonneg (α:=ℝ) (ordK(x,Twin.core47 (D.gj 2)))]
include NL sd in
private theorem qHj
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1) (e:t.tier.e=14):
 t.wn1 (some x)+t.wmQ (some x)<=(if x∈wkU D/\(μ T).eval x≠0 then (135:ℝ)/2 else 0)+
  (31*(ordK(x,U):ℝ)-(211/2)*ordK(x,T)+13*ordK(x,(EuclideanDomain.gcd T (D.gj 0)))-
   (7071/100)*ordK(x,r)+(156/25)*ordK(x,m.q))+wrL (D:=D) (T:=T) x:=by
 have cn:=zCt (D:=D) (T:=T) x
 have ln:0<=(if x∈wkU D/\(μ T).eval x≠0 then (135:ℝ)/2 else 0):=by split <;>norm_num
 by_cases tx:(μ T).eval x=0
 ·have notr:(μ r).eval x≠0:=by
   intro rx
   obtain ⟨a,b,h⟩:=rt.map μ
   apply_fun Polynomial.eval x at h
   rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
   exact zero_ne_one h
  have tr:T≠1:=by intro z;rw[z,map_one,eval_one] at tx;exact one_ne_zero tx
  have p:=t.zog NL sd m tp aux x hx tx (u3y ur notr)
  simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,wmQ,wi2,tr,
   false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
   u3y ur notr,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add,e,if_pos rfl] at p ⊢
  norm_num at p
  simp only[coe_mapRingHom]
  linarith only[p,cn,Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 by_cases rx:(μ r).eval x=0
 ·have fee:=t.Ftk NL sd rn rt aux x rx
  have off:=t.zTH sd x rx
  have hz:t.wmQ (some x)=0:=by simp[wmQ,wi2,wj9,u7T D off]
  simp only[e,if_pos rfl,if_false,if_true,tz,Nat.cast_zero,mul_zero,sub_zero] at fee
  norm_num at fee
  rw[hz,add_zero,tz,Nat.cast_zero,mul_zero,sub_zero]
  simp only[coe_mapRingHom] at ln ⊢
  linarith only[fee,cn,ln,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),
   Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
 have rz:ordK(x,r)=0:=rootMultiplicity_eq_zero rx
 have uz:ordK(x,U)=0:=u3y ur rx
 have tt:tord (μ T) (some x)=0:=tz
 simp only[rz,uz,tz,Nat.cast_zero,mul_zero,sub_zero,zero_add]
 have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
 by_cases li:x∈wkU D
 ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp li
  have jl:D.k j=1:=(Finset.mem_filter.mp hj).2
  have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
   rw[eval_map_apply] at tx
   exact ((_root_.map_ne_zero_iff ι ι.injective).mp tx)
  obtain ⟨d,div,fee⟩:=t.uCWD NL j jl cl 0 (.inl rfl)
  have ld:wrZ (D:=D) (point j):=by
   unfold wrZ
   exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩
  have coll:=zkj (D:=D) (T:=T) (ix:=ix) _ d div tx ld
  have fin:=m.finite t.ct tp aux (point j) hx div
  rw[uz,tz] at fin
  have qd:3*(d:ℝ)<=ordK(point j,m.q):=by exact_mod_cast (by omega:3*d<=ordK(point j,m.q))
  have hz:t.wmQ (some (point j))=0:=by simp[wmQ,wi2,wj9,u2K,jl]
  have fn:point j∈wkU D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
  rw[hz,add_zero,if_pos ⟨fn,tx⟩]
  norm_num[e,uiI] at fee
  have pay:=t.u7b (some (point j))
  linarith only[fee,pay,qd,coll,ng]
 have zero:∀y,some x=some y->wfg D T y=0:=by
  intro y eq
  obtain rfl:=Option.some.inj eq
  by_cases on:∃j:I,point j=x
  case neg=>exact u7v D T on
  obtain ⟨j,rfl⟩:=on
  rw[u0n,wo8,if_neg]
  rintro (k|⟨ll,_⟩)
  ·apply hx
   rw[token,wnw,badge,if_pos k]
  exact li (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ll⟩,rfl⟩)
 by_cases h:T=1/\wj9 D (some x)=1/\0<wrp W₀ t.tier.G a (some x)
 ·obtain ⟨T1,one,gp⟩:=h
  obtain ⟨d,div,fee⟩:=t.VXB NL (some x) hx zero (.inr e) tt gp x rfl one
  have low:wrZ (D:=D) x:=by
   have on:∃j:I,point j=x:=by
    by_contra off
    simp [wj9,u7T D off] at one
   obtain ⟨j,rfl⟩:=on
   rw[wj9,u2K] at one
   have jk:D.k j=0:=by split_ifs at one<;>omega
   unfold wrZ
   exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩
  have coll:=zkj (D:=D) (T:=T) (ix:=ix) _ d div tx low
  have fin:=m.finite t.ct tp aux x hx div
  rw[uz,tz] at fin
  have qd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3*d<=ordK(x,m.q))
  rw[if_neg (fun hx=>li hx.1),zero_add]
  rw[wmQ,if_pos e,wi2,if_pos ⟨T1,one⟩,if_pos gp]
  simp only[uc2,e]
  have t0:tord (T.map ι) (some x)=0:=tt
  norm_num[e,t0,Fintype.card_coe] at fee ⊢
  simp only[coe_mapRingHom] at qd ng ⊢
  linarith only[fee,qd,coll,ng]
 have hz:t.wmQ (some x)=0:=by
  unfold wmQ wi2
  rw[if_pos e]
  by_cases hj:T=1/\wj9 D (some x)=1
  ·rw[if_pos hj,if_neg (fun gp=>h ⟨hj.1,hj.2,gp⟩)]
  rw[if_neg hj]
 obtain ⟨d,div,fee⟩:=t.Vpy NL (some x) hx zero
 have fin:=m.finite t.ct tp aux x hx div
 rw[uz,tz] at fin
 have qd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3*d<=ordK(x,m.q))
 rw[hz,add_zero,if_neg (fun hx=>li hx.1),zero_add]
 have t0:tord (T.map ι) (some x)=0:=tt
 norm_num[e,t0] at fee
 linarith only[fee,qd,ng,cn,Nat.cast_nonneg (α:=ℝ) d]
include NL sd in
theorem uCDQ
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 let S:=t.W.filter (fun x=>¬token D (some x)=1)
 ∃C₁:ℕ,(∑x∈S,t.wn1 (some x))+(∑x∈S,t.wm42 (some x))<=uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0)+
  (if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*U.natDegree+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+we2 t.tier.e*(C₁:ℝ)/\
  earmark D T r U+C₁+
  (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
  <=f.E.natDegree+2*f.C0.natDegree:=by
 intro S₁
 have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
 refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
 ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.uBcl NL sd m tp rn ur rt aux x (no x hx))
  have b:(∑x∈S₁,if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0)<=uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0):=by
   rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
   have e:=XjQ D T S₁
   have ee:(((S₁.filter (fun x=>x∈wkU D/\(μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))<=D.n1:=by exact_mod_cast e
   by_cases he:t.tier.e=14
   ·rw[he,if_pos rfl,show uiI 14=135/2 by norm_num[uiI]]
    linarith only [ee,Nat.cast_nonneg (α:=ℝ) (ucL D T)]
   simp only[if_neg he,sub_zero]
   exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) ee)
    (by unfold uiI;split_ifs<;>norm_num)
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum] at a
  have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)<=p.natDegree:=by exact_mod_cast Clip.zgV S₁ p
  have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.wdp sd
  have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.XhF tp
  split_ifs at a b ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
 rw[add_assoc]
 exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
theorem uCXI (u b t i a h j f n e c g v q l:ℕ)
 (x y:ℝ) (k:ℕ)
 (fee:x<=uiI k*n-(if k=14 then 62*(j:ℝ) else 0)+(if k=13 then 17 else if k=14 then 31 else 55/2)*u+((if k=14 then ((-211/2):ℝ) else if k=13 then (-165/16) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 429/16 else if k=14 then 7071/100 else 40)*b+we2 k*(q:ℝ))
 (fin:12*b+7*u+18*t+5*g+5*j+q+l<=e+2*c)
 (sky:y<=(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
 (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)<=7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
 y+x+we2 k*(l:ℝ)<=(if k=13 then 17 else if k=14 then 31 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*we2 k*i+((if k=14 then ((-211/2):ℝ) else if k=13 then (-165/16) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 429/16 else if k=14 then 7071/100 else 40)*b+
 we2 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(if k=14 then 62*(j:ℝ) else 0):=by
 have r:3*(v:ℤ)+q+l<=15*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have r':3*(v:ℝ)+q+l<=15*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast r
 have rSky:2*(v:ℤ)+q+l<=10*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have rSky':2*(v:ℝ)+q+l<=10*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast rSky
 unfold we2 at fee ⊢
 split_ifs at fee sky ⊢<;> (try omega) <;>linarith only[fee,sky,r',rSky',Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) v]
include NL sd in
theorem uD0C
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 ((∑x∈(places t.W).filter (fun x=>¬token D x=1),t.wn1 x)+(∑x∈places t.W,t.wm42 x))+
  we2 t.tier.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
  <=(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*we2 t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
  we2 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0):=by
 obtain ⟨m⟩:=zL6 f fc tp jet t.ct nodes rn un ur rt cp d
 obtain ⟨q,fee,fin⟩:=t.uCDQ NL sd m tp rn ur rt aux
 obtain ⟨v,dv,sky⟩:=t.Vpy NL none (by rw[token];omega) (by simp)
 rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
 have u:=FoN f H M t.ct dv
 rw[t.uD0E,t.sum42,add_assoc (t.wn1 none)]
 exact uCXI U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
  (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
  v q _ _ _ t.tier.e fee fin sky u
include NL sd in
theorem uC94At
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0):
 (∑x∈places t.W,t.wn1 x)+(∑x∈places t.W,t.wm42 x)
  <=(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*we2 t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
  we2 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
  wlY t.tier.e*(tags47 D).card+(if t.tier.e=14 then 319/10 else 37)*D.n3+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0):=by
 have a:=t.uD0C NL sd f fc tp jet nodes rn un ur rt cp d H M aux
 have b:=t.uCWv NL clear f
 have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
  (fun x=>token D x=1) (t.wn1)
 linarith only[a,b,c]
include NL sd in
theorem uC94
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0):
 (∑x∈places t.W,t.wn1 x)+(∑x∈places t.W,t.wmQ x)
  <=(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*we2 t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
  we2 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
  wlY t.tier.e*(tags47 D).card+(if t.tier.e=14 then 319/10 else 37)*D.n3+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0):=by
 refine le_trans (add_le_add le_rfl ?_) (t.uC94At NL sd f fc tp jet nodes rn un ur rt cp d H M aux clear)
 refine Finset.sum_le_sum fun x _=>?_
 unfold wmQ wm42
 split
 ·exact t.wageMono x (by unfold uc2;split_ifs<;>norm_num)
 exact le_rfl
private theorem qtF (S₁:Finset L):
 (∑x∈S₁,wrL (D:=D) (T:=T) x)<=
  (189:ℝ)/200*∑x∈S₁.filter (fun x=>(μ T).eval x≠0),ordK(x,Twin.core47 (D.gj 2))+
  (63:ℝ)/100*((D.n0:ℝ)+D.n1):=by
 have le:=Finset.sum_le_sum (s:=S₁)
  (fun x _=>show wrL (D:=D) (T:=T) x<=
   (if (μ T).eval x≠0 then (189:ℝ)/200*ordK(x,Twin.core47 (D.gj 2)) else 0)+
   (if wrZ (D:=D) x then (63:ℝ)/100 else 0) by
    unfold wrL
    split_ifs<;>(first | exact le_rfl | positivity))
 have sub:S₁.filter (wrZ (D:=D))⊆(low D).image point:=
  fun x hx=>(Finset.mem_filter.mp hx).2
 have lim:=((Finset.card_le_card sub).trans Finset.card_image_le)
 rw[low_card] at lim
 have limR:((S₁.filter (wrZ (D:=D))).card:ℝ)<=(D.n0:ℝ)+D.n1:=by exact_mod_cast lim
 rw[Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  <-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at le
 push_cast
 linarith only[le,limR]
private theorem qrU (tp:uh7 D T) (S₁:Finset L)
 (no:∀x∈S₁,¬token D (some x)=1):
 ((∑x∈S₁.filter (fun x=>(μ T).eval x≠0),ordK(x,Twin.core47 (D.gj 2)):ℕ):ℝ)+
  ((∑j∈ugY D,let k:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j);k-k%2:ℕ):ℝ)<=
  (cost D:ℝ)-(denominator (D.gj 2)).natDegree-4*T.natDegree:=by
 classical
 let B:=(ugY D).image point
 let S₀:=S₁.filter fun x=>(μ T).eval x≠0
 have dis:Disjoint S₀ B:=by
  apply Finset.disjoint_left.mpr
  intro x hx b
  obtain ⟨i,u,rfl⟩:=Finset.mem_image.mp b
  apply no _ (Finset.mem_filter.mp hx).1
  rw[token,wnw,badge,if_pos (Finset.mem_filter.mp u).2]
 obtain ⟨_,_,A,_,eA,_⟩:=tp.charges
 have dv:T^4∣D.gj 2:=⟨A,eA⟩
 have dd:T^4∣(D.gj 2).derivative:=by
  rw[eA,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 obtain ⟨V,eV⟩:=(zr1 (D.gj 2)).2 _ dv dd
 have eq:Twin.core47 (D.gj 2)=T^4*V:=eV
 have vn:V≠0:=right_ne_zero_of_mul (eq ▸ Twin.uASs D.ucc)
 have W:∀x∈S₀∪B,(μ T).eval x≠0:=by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  ·exact (Finset.mem_filter.mp h).2
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
  have clear:=tp.clear j (Finset.mem_filter.mp hj).2
  rw[point,coe_mapRingHom,eval_map_apply]
  exact fun z=>clear ((_root_.map_eq_zero_iff ι ι.injective).mp z)
 have ok (x:L) (hx:x∈S₀∪B):ordK(x,Twin.core47 (D.gj 2))=ordK(x,V):=by
  have nz:(T.map ι).eval x≠0:=W x hx
  have rz:((T.map ι)^4).rootMultiplicity x=0:=rootMultiplicity_eq_zero
   (by rw[IsRoot,eval_pow];exact pow_ne_zero _ nz)
  rw[eq,coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.map_ne_zero tp.tn)) (Polynomial.map_ne_zero vn)),rz,zero_add]
 have bound:=Clip.zgV (S₀∪B) V
 rw[<-Finset.sum_congr rfl ok,Finset.sum_union dis] at bound
 have reindex:
  (∑j∈ugY D,let k:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j);k-k%2)=
   ∑x∈B,ordK(x,Twin.core47 (D.gj 2)):=by
  unfold B
  rw[Finset.sum_image zbV.injOn]
  apply Finset.sum_congr rfl
  intro j _
  rw[zTz,point,coe_mapRingHom,<-eq_rootMultiplicity_map ι.injective]
 have hb:(∑x∈S₀,ordK(x,Twin.core47 (D.gj 2)))+
  (∑j∈ugY D,let k:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j);k-k%2)<=V.natDegree:=by
  rwa[reindex]
 have hd:=congrArg natDegree eq
 rw[natDegree_mul (pow_ne_zero _ tp.tn) vn,natDegree_pow] at hd
 have ad:=(degABC D).1
 have cd:=Twin.unP _ D.ucc
 have h:((∑x∈S₀,ordK(x,Twin.core47 (D.gj 2)):ℕ):ℝ)+
  ((∑j∈ugY D,let k:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j);k-k%2:ℕ):ℝ)+
   (denominator (D.gj 2)).natDegree+4*T.natDegree<=(cost D:ℝ):=by
  exact_mod_cast (show (∑x∈S₀,ordK(x,Twin.core47 (D.gj 2)))+
   (∑j∈ugY D,let k:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j);k-k%2)+
    (denominator (D.gj 2)).natDegree+4*T.natDegree<=cost D by omega)
 unfold S₀ at h
 linarith only[h]
include NL in
private theorem lowSite77 (j:I) (hj:D.k j=1) (cl:T.eval (BinaryIRSProfile.domain j)≠0)
 (e:t.tier.e=14):
 ∃d:ℕ,(C (X^d):BiPoly L)∣Push.chart W₀ H₀ h₀ (some (point j))/\
  t.uk6 (some (point j))<=(135:ℝ)/2+(171:ℝ)/10*d:=by
 letI:Nonempty (↥t.labels):=Finset.card_pos.mp
  (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
 let x:=some (point j)
 have tc:(μ T).eval (point j)≠0:=by
  change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
  rw [eval_map_apply]
  exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
 have bench:Bench (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
  (up W₀ t.P t.Q x) (dn t.Q x) (we4 W₀ H₀ 4 h₀ t.P t.Q x)
  (wage t.P t.Q (target D) (wfg D T) x) (ι (D.y j)) (wrp W₀ t.tier.G a x):=by
  apply t.frame.uApn _ _ _ t.tier.low
  ·intro i
   rw[wage,zhK,u0n,wo8,if_pos (Or.inr ⟨hj,cl⟩)]
  intro i
  have raw:=t.raw NL x i
  have tp:tord (μ T) x=0:=rootMultiplicity_eq_zero tc
  rw[tp,mul_zero,pow_zero,one_mul] at raw
  exact raw
 obtain ⟨d,u,fac,pr⟩:=wfl bench.hn
 by_cases pos:0<d
 case neg =>
  have dz:=Nat.eq_zero_of_not_pos pos
  rw[dz,pow_zero,C_1,one_mul] at fac
  obtain ⟨k,dv,fee⟩:=t.uCWD NL j hj cl 0 (.inl rfl)
  have kz:k=0:=by
   by_contra bad
   obtain ⟨r,er⟩:=dv
   apply pr
   dsimp only [x] at fac
   rw[<-fac,er,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,zero_pow bad,C_0,zero_mul]
  subst k
  refine ⟨0,dv,?_⟩
  norm_num [e,uiI] at fee ⊢
  exact fee
 have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
 have flat (p:BiPoly L):residue (shiftBi (point j) 0 p)=(p.map (shifted (point j))).map (evalRingHom 0):=by
  rw[shiftBi,wxs,C_0,C_0,zero_add,comp_X]
 have zero:((h₀).map (shifted (point j))).map (evalRingHom 0)=0:=by
  rw[hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,zero_pow pos.ne',C_0,zero_mul]
 have fp:=t.ct.prim (point j)
 rw[flat,flat] at fp
 have live:((D.f0.map μ).map (shifted (point j))).map (evalRingHom 0)≠0:=
  fp.resolve_right (not_not.mpr zero)
 have hc:((h₀).coeff 4).eval (point j)=0:=by
  have hz:(h₀).map (evalRingHom (point j))=0:=by rw[<-VXS];exact zero
  have k:=congrArg (fun q:L[X]=>q.coeff 4) hz
  simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
 have regular (i:↥t.labels):(dn t.Q x i).eval 0≠0:=by
  obtain ⟨R,dv,_,_,cp⟩:=t.clean i
  have rn:R.eval (point j)≠0:=(zbo cp (point j)).resolve_right (by rw[eval_mul,hc,zero_mul];simp)
  change eval 0 (taylor (point j) (t.Q i))≠0
  rw[taylor_eval,zero_add]
  intro z
  have vanish:=eval_eq_zero_of_dvd_of_eval_eq_zero dv z
  rw[eval_mul] at vanish
  exact mul_ne_zero rn tc vanish
 obtain ⟨m,mk,_,_,one⟩:=t.ct.low j hj.le
 have ex:¬OrdinaryOrder (N47.sf D j) 3\/¬OrdinaryOrder (N47.sh D j) 3:=by
  have restrict (p:BiPoly L) (o:OrdinaryOrder p 3):OrdinaryOrder p (m+1):=by
   intro i k h
   exact o i k (by clear * - mk hj h;omega)
  exact one.imp (fun no r=>no (restrict _ r)) (fun no r=>no (restrict _ r))
 have fe:=t.ct.fe j 0
 unfold N47.sf N47.sh at ex fe
 rw[shiftBi,shiftBi,wxs] at ex fe
 obtain ⟨_,y,ye,sl,_⟩:=t.frame.VsI (point j) (f:=D.f0.map μ) NL t.eq
 have paid:=bench.positive77 NL e pos fac pr (u5q j) ex fe
  (natDegree_map_le.trans t.ct.fc) live regular y ye sl
 refine ⟨d,⟨u,fac⟩,?_⟩
 have off:¬2<=D.k j:=by clear * - hj;omega
 dsimp only [x] at paid
 simpa only [uk6,uqx,wos,wsH,token,wnw,badge,if_neg off,Nat.cast_zero,mul_zero,add_zero,sub_zero] using paid
private theorem third77 {f:BiPoly L} (x:L) (fd:f.natDegree<=5)
 (fp:f.map (evalRingHom 0)≠0) (fz:(f.coeff 5).eval 0=0):
 ¬OrdinaryOrder (f.comp (C (C x)+X)) 5:=by
 intro ht
 let F:=f.map (evalRingHom 0)
 have fl:F.natDegree<5:=by
  refine lt_of_le_of_ne (natDegree_map_le.trans fd) ?_
  intro eq
  have n:=leadingCoeff_ne_zero.mpr fp
  rw[leadingCoeff,show (f.map (evalRingHom 0)).natDegree=5 from eq,coeff_map,coe_evalRingHom] at n
  exact n fz
 have z:F.comp (C x+X)=0:=by
  ext j
  rw[coeff_zero]
  by_cases sm:j<5
  ·have h:=ht 0 j (by clear * - sm;omega)
   rw[coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,Polynomial.map_comp,Polynomial.map_add,
    map_C,map_X,coe_evalRingHom,eval_C] at h
   exact h
  apply coeff_eq_zero_of_natDegree_lt
  have deg:(C x+X).natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ deg) (by rw[mul_one];clear * - sm fl;omega)
 apply fp
 have h:=congrArg (fun p:L[X]=>p.comp (X-C x)) z
 simpa only [comp_assoc,add_comp,C_comp,X_comp,zero_comp,comp_X,show C x+(X-C x)=X by ring] using h
include NL in
set_option maxHeartbeats 4200000 in
private theorem highSite77 (clear:∀j:I,2≤D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
 {s:ubh D} (f:Twin s) (j:I) (hj:2<=D.k j) (e:t.tier.e=14):
 t.wn1 (some (point j))<=(57:ℝ)/10*
  (((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
   11*(if 3<=D.k j then 1 else 0))+28*(if 3<=D.k j then 1 else 0):=by
 letI:Nonempty (↥t.labels):=Finset.card_pos.mp
  (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
 let q:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
 let x:=some (point j)
 let pk:=3<=D.k j
 change t.wn1 x<=(57:ℝ)/10*((q:ℝ)-11*(if pk then 1 else 0))+28*(if pk then 1 else 0)
 have peak (big:pk):11<=q:=f.wxJ j 11
  ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,big⟩)) _).trans (uhr.wrN f))
 have bench:=t.uAZz NL clear j hj
 obtain ⟨d,u,fac,pr⟩:=wfl bench.hn
 have paint:=t.uBAm NL clear j hj fac
 obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.VsI (point j) (f:=D.f0.map μ) NL t.eq
 obtain ⟨b0,h0⟩:=uBPS (D:=D) (ix:=ix) j hj
 have fp (hd:0<d):((D.f0.map μ).map (shifted (point j))).map (evalRingHom 0)≠0:=by
  have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
  have flat (p:BiPoly L):residue (shiftBi (point j) 0 p)=(p.map (shifted (point j))).map (evalRingHom 0):=by
   rw[shiftBi,wxs,C_0,C_0,zero_add,comp_X]
  have prim:=t.ct.prim (point j)
  rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
   zero_pow hd.ne',C_0,zero_mul] at prim
  exact prim.resolve_right (not_not.mpr rfl)
 have test:¬pk->¬OrdinaryOrder (N47.sf D j) 5\/¬OrdinaryOrder (N47.sh D j) 5:=by
  intro small
  have jl:D.k j=2:=by unfold pk at small;clear * - hj small;omega
  exact (t.ct.two j jl).2.2.2.2
 unfold N47.sf N47.sh at test
 rw[shiftBi,shiftBi,wxs] at test
 have third:d=3->¬OrdinaryOrder (((D.f0.map μ).map (shifted (point j))).comp (C (C (ι (D.y j)))+X)) 5:=by
  intro eq
  refine third77 (f:=(D.f0.map μ).map (shifted (point j))) _ (natDegree_map_le.trans t.ct.fc)
   (fp (by clear * - eq;omega)) ?_
  have h:(X-C (BinaryIRSProfile.domain j))^2∣D.gj 2:=
   (pow_dvd_pow _ (show 2<=d by clear * - eq;omega)).trans (VNj j fac 2)
  have dh:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 2).derivative:=by
   obtain ⟨A,eq⟩:=h
   rw[eq,derivative_mul,uc9,zero_mul,zero_add]
   exact dvd_mul_right _ _
  have h5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
  rw[coeff_map,coeff_map,h5,<-coeff_zero_eq_eval_zero]
  exact X_pow_dvd_iff.mp ((uxO j 2 _).mpr dh) _ (by decide)
 have base:=bench.uBCa NL t.tier.high fac pr paint (u5q j) b0 h0 (natDegree_map_le.trans t.ct.fc)
  fp rk y ye pk test third sl recov
 simp only [uBPU] at base
 have free:(if 0<d then wlY t.tier.e else 0)=0:=by norm_num [e,wlY]
 rw [free,zero_add] at base
 by_cases active:utl D j
 case neg =>
  rw [if_neg active] at base
  have off:t.wn1 x<=0:=by
   apply (t.u7b x).trans
   unfold x
   rw[t.uAlZ j hj]
   exact base
  by_cases big:pk
  ·have wk:(11:ℝ)<=q:=by exact_mod_cast peak big
   simp only [if_pos big];linarith only [wk,off]
  simp only [if_neg big]
  linarith only [off,Nat.cast_nonneg (α:=ℝ) q]
 rw [if_pos active] at base
 by_cases pos:0<d
 ·have tiny (big:pk):d=1:=by
   have ed:d<=1:=by
    have cap:=t.cap j
    have kj:D.k j=3:=by unfold pk at big;clear * - big cap;omega
    rw[<-Xae t.ct j kj]
    exact (le_rootMultiplicity_iff D.ucc).mpr (VNj j fac 2)
   clear * - ed pos;omega
  have top:(Push.chart W₀ t.tier.J A (some (point j))).coeff 14≠0:=by
   rw[wry];exact wjY (t.qrJ e) _ _
  have h:=bench.highPositive77 NL e pos fac pr (paint pos) (u5q j)
   (natDegree_map_le.trans t.ct.fc) (fp pos) rk y ye sl recov pk tiny test top
   (by intro _;simpa only [e] using base)
  have price:t.wn1 x<=(if pk then 28 else (171:ℝ)/10*d):=by
   unfold x
   rw[wn1,t.uAlZ j hj]
   by_cases peak:pk
   ·simp only [if_pos peak] at h ⊢
    exact h
   simp only [if_neg peak] at h ⊢
   exact h
  by_cases big:pk
  ·have wk:(11:ℝ)<=q:=by exact_mod_cast peak big
   simp only [if_pos big] at price ⊢
   linarith only [price,wk]
  have wk:3*(d:ℝ)<=q:=by exact_mod_cast f.qwD j hj active d (VNj j fac)
  simp only [if_neg big] at price ⊢
  linarith only [price,wk]
 have dz:=Nat.eq_zero_of_not_pos pos
 have cheap:t.wn1 x<=17:=by
  apply (t.u7b x).trans
  unfold x
  rw [t.uAlZ j hj]
  simpa [dz,e,wlB] using base
 by_cases big:pk
 ·have wk:(11:ℝ)<=q:=by exact_mod_cast peak big
  simp only [if_pos big];linarith only [cheap,wk]
 simp only [if_neg big]
 by_cases many:3<=q
 ·have wk:(3:ℝ)<=q:=by exact_mod_cast many
  linarith only [cheap,wk]
 have low:1<=q:=by
  refine f.wxJ j 1 ?_
  rw[pow_one]
  by_cases away:j∈off s
  ·exact dvd_mul_of_dvd_left ((loc_factor _ _ away).trans (Twin.Cool.Link.Root.u1a.zsp f)) _
  have inside:j∈jXv s:=Finset.mem_filter.mpr
   ⟨Finset.mem_filter.mpr ⟨by
    by_contra nf
    exact away (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,
    by unfold pk at big;clear * - big;omega,active⟩
  exact (loc_factor _ _ inside).trans f.VCM
 have wk:(1:ℝ)<=q:=by exact_mod_cast low
 have fee:t.wn1 x<=5:=by
  apply (t.u7b x).trans
  unfold x
  rw [t.uAlZ j hj]
  rw[dz,pow_zero,map_one,one_mul] at fac
  rw[<-fac] at pr
  obtain ⟨bb,hh⟩:=(uBPU (D:=D) (ix:=ix) j).mpr active
  have cap:q<=2:=by clear * - many;omega
  exact bench.fan77 NL e pr (uCbQ (ix:=ix) f j hj active cap) (u5q j)
   bb hh (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
 linarith only [fee,wk]
include NL sd in
private theorem point77
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1) (e:t.tier.e=14):
 t.wn1 (some x)+t.wmQ (some x)<=(if x∈wkU D/\(μ T).eval x≠0 then (135:ℝ)/2 else 0)+
  (31*(ordK(x,U):ℝ)-(211/2)*ordK(x,T)+13*ordK(x,(EuclideanDomain.gcd T (D.gj 0)))-
   (7071/100)*ordK(x,r)+(57/10)*ordK(x,m.q)):=by
 have ln:0<=(if x∈wkU D/\(μ T).eval x≠0 then (135:ℝ)/2 else 0):=by split <;>norm_num
 by_cases tx:(μ T).eval x=0
 ·have notr:(μ r).eval x≠0:=by
   intro rx
   obtain ⟨a,b,h⟩:=rt.map μ
   apply_fun Polynomial.eval x at h
   rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
   exact zero_ne_one h
  have tr:T≠1:=by intro z;rw[z,map_one,eval_one] at tx;exact one_ne_zero tx
  have p:=t.zog NL sd m tp aux x hx tx (u3y ur notr)
  simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,wmQ,wi2,tr,
   false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
   u3y ur notr,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add,e,if_pos rfl] at p ⊢
  norm_num at p
  simp only[coe_mapRingHom]
  linarith only[p]
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 by_cases rx:(μ r).eval x=0
 ·have fee:=t.Ftk NL sd rn rt aux x rx
  have off:=t.zTH sd x rx
  have hz:t.wmQ (some x)=0:=by simp[wmQ,wi2,wj9,u7T D off]
  simp only[e,if_pos rfl,if_false,if_true,tz,Nat.cast_zero,mul_zero,sub_zero] at fee
  norm_num at fee
  rw[hz,add_zero,tz,Nat.cast_zero,mul_zero,sub_zero]
  simp only[coe_mapRingHom] at ln ⊢
  linarith only[fee,ln,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),
   Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
 have rz:ordK(x,r)=0:=rootMultiplicity_eq_zero rx
 have uz:ordK(x,U)=0:=u3y ur rx
 have tt:tord (μ T) (some x)=0:=tz
 simp only[rz,uz,tz,Nat.cast_zero,mul_zero,sub_zero,zero_add]
 have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
 by_cases li:x∈wkU D
 ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp li
  have jl:D.k j=1:=(Finset.mem_filter.mp hj).2
  have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
   rw[eval_map_apply] at tx
   exact ((_root_.map_ne_zero_iff ι ι.injective).mp tx)
  obtain ⟨d,div,fee⟩:=t.lowSite77 NL j jl cl e
  have fin:=m.finite t.ct tp aux (point j) hx div
  rw[uz,tz] at fin
  have qd:3*(d:ℝ)<=ordK(point j,m.q):=by exact_mod_cast (by clear * - fin;omega:3*d<=ordK(point j,m.q))
  have hz:t.wmQ (some (point j))=0:=by simp[wmQ,wi2,wj9,u2K,jl]
  have fn:point j∈wkU D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
  rw[hz,add_zero,if_pos ⟨fn,tx⟩]
  have pay:=t.u7b (some (point j))
  linarith only[fee,pay,qd,ng]
 have zero:∀y,some x=some y->wfg D T y=0:=by
  intro y eq
  obtain rfl:=Option.some.inj eq
  by_cases on:∃j:I,point j=x
  case neg=>exact u7v D T on
  obtain ⟨j,rfl⟩:=on
  rw[u0n,wo8,if_neg]
  rintro (k|⟨ll,_⟩)
  ·apply hx
   rw[token,wnw,badge,if_pos k]
  exact li (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ll⟩,rfl⟩)
 by_cases h:T=1/\wj9 D (some x)=1/\0<wrp W₀ t.tier.G a (some x)
 ·obtain ⟨T1,one,gp⟩:=h
  obtain ⟨d,div,fee⟩:=t.VXB42 NL (some x) hx zero e tt gp x rfl one
  have mono:t.wmQ (some x)<=t.wi2 (some x) 42:=by
   rw [wmQ,if_pos e]
   exact t.wageMono _ (by rw [e];norm_num [uc2])
  have fin:=m.finite t.ct tp aux x hx div
  rw[uz,tz] at fin
  have qd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by clear * - fin;omega:3*d<=ordK(x,m.q))
  rw[if_neg (fun hx=>li hx.1),zero_add]
  rw[wi2,if_pos ⟨T1,one⟩,if_pos gp] at mono
  have t0:tord (T.map ι) (some x)=0:=tt
  norm_num[e,t0,Fintype.card_coe] at fee mono ⊢
  simp only[coe_mapRingHom] at qd ng ⊢
  linarith only[fee,qd,mono,ng]
 have hz:t.wmQ (some x)=0:=by
  unfold wmQ wi2
  rw[if_pos e]
  by_cases hj:T=1/\wj9 D (some x)=1
  ·rw[if_pos hj,if_neg (fun gp=>h ⟨hj.1,hj.2,gp⟩)]
  rw[if_neg hj]
 obtain ⟨d,div,fee⟩:=t.Vpy NL (some x) hx zero
 have fin:=m.finite t.ct tp aux x hx div
 rw[uz,tz] at fin
 have qd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by clear * - fin;omega:3*d<=ordK(x,m.q))
 rw[hz,add_zero,if_neg (fun hx=>li hx.1),zero_add]
 have t0:tord (T.map ι) (some x)=0:=tt
 norm_num[e,t0] at fee
 linarith only[fee,qd,ng,Nat.cast_nonneg (α:=ℝ) d]
include NL sd in
private theorem finite77
 (e:t.tier.e=14)
 (f:Twin s) (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
 ∃C₁:ℕ,(∑x∈S₁,t.wn1 (some x))+(∑x∈S₁,t.wmQ (some x))<=
  (135:ℝ)/2*D.n1-(135/2)*(ucL D T:ℝ)+31*U.natDegree-(211/2)*T.natDegree+
  13*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(7071/100)*r.natDegree+
  (57/10)*(C₁:ℝ)/\
 earmark D T r U+C₁+(∑j∈ugY D,rootMultiplicity (BinaryIRSProfile.domain j) (f.E*f.C0^2))
  <=f.E.natDegree+2*f.C0.natDegree:=by
 intro S₁
 have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
 refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
 ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.point77 NL sd m tp rn ur rt aux x (no x hx) e)
  have b:(∑x∈S₁,if x∈wkU D/\(μ T).eval x≠0 then (135:ℝ)/2 else 0)<=
   (135:ℝ)/2*D.n1-(135/2)*(ucL D T:ℝ):=by
   rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
   have d:(((S₁.filter (fun x=>x∈wkU D/\(μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))<=D.n1:=by
    exact_mod_cast XjQ D T S₁
   linarith only[d,Nat.cast_nonneg (α:=ℝ) (ucL D T)]
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum] at a
  have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)<=p.natDegree:=by exact_mod_cast Clip.zgV S₁ p
  have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.wdp sd
  have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.XhF tp
  linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
 rw[add_assoc]
 exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
private theorem sumBounds77 (u b t i a h j f n e c g v q l:ℕ) (x y:ℝ)
 (fee:x<=(135:ℝ)/2*n-(135/2)*(j:ℝ)+31*u-(211/2)*t+13*g-(7071/100)*b+(57/10)*q)
 (fin:12*b+7*u+18*t+5*g+5*j+q+l<=e+2*c)
 (sky:y<=(68:ℝ)/5*v)
 (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)<=7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
 y+x+(57:ℝ)/10*l<=31*(u:ℝ)+68*i-(211/2)*t+13*g-(7071/100)*b+
  (57/10)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+
  (135/2)*n-(135/2)*(j:ℝ):=by
 have r:3*(v:ℤ)+q+l<=15*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by clear * - fin upper;omega
 have r':3*(v:ℝ)+q+l<=15*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast r
 have rSky:2*(v:ℤ)+q+l<=10*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by clear * - fin upper;omega
 have rSky':2*(v:ℝ)+q+l<=10*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast rSky
 linarith only[fee,sky,r',rSky']
include NL sd in
private theorem total77 (e:t.tier.e=14)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0):
 (∑x∈places t.W,t.wn1 x)+(∑x∈places t.W,t.wi2 x)<=
 budget77 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix
  (uhK D ix) (ucL D T) (EuclideanDomain.gcd T (D.gj 0)).natDegree:=by
 obtain ⟨m⟩:=zL6 f fc tp jet t.ct nodes rn un ur rt cp d
 obtain ⟨q,fee,fin⟩:=t.finite77 NL sd e f m tp rn ur rt aux
 obtain ⟨v,dv,sky⟩:=t.Vpy NL none (by rw[token];decide) (by simp)
 rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
 have sk:t.wn1 none<=(68:ℝ)/5*v:=by simpa [e] using sky
 let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
 have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
 have u:=FoN f H M t.ct dv
 have pay:=sumBounds77 U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
  (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
  v q _ _ _ fee fin sk u
 have high:=Finset.sum_le_sum (s:=ugY D) fun j hj=>t.highSite77 NL clear f j (Finset.mem_filter.mp hj).2 e
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,zyB,<-Nat.cast_sum] at high
 have total:=Finset.sum_filter_add_sum_filter_not (s:=places t.W) (fun x=>token D x=1) t.wn1
 rw[t.uCWq,t.uD0E] at total
 have changeRate:(∑x∈places t.W,t.wi2 x)=∑x∈S₁,t.wmQ (some x):=by
  simpa only [wmQ,if_pos e,S₁] using t.uCNy
 rw [changeRate]
 unfold budget77
 linarith only [pay,high,total]
include NL sd in
private theorem qGR
 (e:t.tier.e=14)
 (f:Twin s) (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
 ∃C₁:ℕ,(∑x∈S₁,t.wn1 (some x))+(∑x∈S₁,t.wmQ (some x))<=
  (135:ℝ)/2*D.n1-62*(ucL D T:ℝ)+31*U.natDegree-(211/2)*T.natDegree+
  13*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(7071/100)*r.natDegree+
  (156/25)*(C₁:ℝ)+∑x∈S₁,wrL (D:=D) (T:=T) x/\
 earmark D T r U+C₁+(∑j∈ugY D,rootMultiplicity (BinaryIRSProfile.domain j) (f.E*f.C0^2))
  <=f.E.natDegree+2*f.C0.natDegree:=by
 intro S₁
 have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
 refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
 ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.qHj NL sd m tp rn ur rt aux x (no x hx) e)
  have b:(∑x∈S₁,if x∈wkU D/\(μ T).eval x≠0 then (135:ℝ)/2 else 0)<=
   (135:ℝ)/2*D.n1-62*(ucL D T:ℝ):=by
   rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
   have d:(((S₁.filter (fun x=>x∈wkU D/\(μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))<=D.n1:=by
    exact_mod_cast XjQ D T S₁
   linarith only[d,Nat.cast_nonneg (α:=ℝ) (ucL D T)]
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum] at a
  have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)<=p.natDegree:=by exact_mod_cast Clip.zgV S₁ p
  have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.wdp sd
  have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.XhF tp
  linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
 rw[add_assoc]
 exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
private theorem qLl (u b t i a h j f n e c g v q l:ℕ) (x y bonus:ℝ)
 (fee:x<=(135:ℝ)/2*n-62*(j:ℝ)+31*u-(211/2)*t+13*g-(7071/100)*b+(156/25)*q+bonus)
 (fin:12*b+7*u+18*t+5*g+5*j+q+l<=e+2*c)
 (sky:y<=(68:ℝ)/5*v)
 (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)<=7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
 y+x+(156:ℝ)/25*l<=31*(u:ℝ)+68*i-(211/2)*t+13*g-(7071/100)*b+
  (156/25)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+
  (135/2)*n-62*(j:ℝ)+bonus:=by
 have r:3*(v:ℤ)+q+l<=15*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have r':3*(v:ℝ)+q+l<=15*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast r
 have rSky:2*(v:ℤ)+q+l<=10*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have rSky':2*(v:ℝ)+q+l<=10*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast rSky
 linarith only[fee,sky,r',rSky']
include NL sd in
private theorem qJk (e:t.tier.e=14)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0):
 (∑x∈places t.W,t.wn1 x)+(∑x∈places t.W,t.wmQ x)<=
  31*(U.natDegree:ℝ)+68*ix-(211/2)*T.natDegree+13*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(7071/100)*r.natDegree+
  (156/25)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
  (319/10)*D.n3+(135/2)*D.n1-62*(ucL D T:ℝ)+
  (63/100)*((D.n0:ℝ)+D.n1)+(189/200)*((cost D:ℝ)-(denominator (D.gj 2)).natDegree-4*T.natDegree):=by
 obtain ⟨m⟩:=zL6 f fc tp jet t.ct nodes rn un ur rt cp d
 obtain ⟨q,fee,fin⟩:=t.qGR NL sd e f m tp rn ur rt aux
 obtain ⟨v,dv,sky⟩:=t.Vpy NL none (by rw[token];omega) (by simp)
 rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
 have sk:t.wn1 none<=(68:ℝ)/5*v:=by simpa [e] using sky
 let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
 have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
 have u:=FoN f H M t.ct dv
 have pay:=qLl U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
  (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
  v q _ _ _ _ fee fin sk u
 have high:=Finset.sum_le_sum (s:=ugY D) fun j hj=>t.qKF NL clear f j (Finset.mem_filter.mp hj).2 e
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,zyB,<-Nat.cast_sum] at high
 have core:=qrU (D:=D) tp S₁ no
 have site:=qtF (D:=D) (T:=T) S₁
 have total:=Finset.sum_filter_add_sum_filter_not (s:=places t.W) (fun x=>token D x=1) t.wn1
 rw[t.uCWq,t.uD0E] at total
 rw[t.uCNy]
 linarith only[pay,high,core,site,total]
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
open ubi ucD uco.Grove
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]}
namespace Outside
theorem uBVc {v:ℕ} (pos:0< Fintype.card I)
 (lo:13<=e) (hi:e<=15) (hd:g.natDegree=4) (bd:B.natDegree<=e)
 (rn:resultant g B 4 e ≠0) (hn:g.map (evalRingHom 0)≠0)
 (vp:0< v->B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
 (qu:∀i,(Q i).eval 0≠0)
 (fn:∀i,form g 4 (P i) (Q i)≠0)
 (raw:∀i,X^(3*rootMultiplicity 0 (form g 4 (P i) (Q i))+2*v)∣form B e (P i) (Q i))
 (low:(g.coeff 4).eval 0=0) (top:(B.coeff e).eval 0=0):
 let n:ℝ:=Fintype.card I
 let a:=fun i=>rootMultiplicity 0 (form g 4 (P i) (Q i))
 let M:=wuw a (fun _=>0) v
 6*(ueJ e/n)*(∑i,(a i:ℝ))+uhc e*v-
  rootMultiplicity 0 (resultant g B 4 e)-3*(ueJ e/n)^2*(∑i,∑j,kernel P Q M i j)<=-1:=by
 intro n a M
 have re:Repair g B e P Q a (fun _=>0) 0 (2*v) 0 0:=
  ⟨.inl (fun _=>rfl),hd,bd,rn,.inl hn,fun p=>⟨rfl,vp (by omega)⟩,qn,
   fun i=>.inr (qu i),fn,fun i=>rfl,raw,fun h=>by omega⟩
 have cap (i:I):3*a i+2*v+0*0<=M i:=by simp[M,wuw]
 have data:Inputs g B 4 e P Q a (demand a (fun _=>0) (2*v) 0) M:=by
  simpa only [pow_zero,C_1,one_mul] using re.inputs cap
 have fr (hv:0<2*v):B.map (evalRingHom 0)≠0/\Seal g B 4 e P Q a (demand a (fun _=>0) (2*v) 0):=by
  refine ⟨vp (by omega),?_⟩
  intro i
  refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
  rw[show 2*a j+demand a (fun _=>0) (2*v) 0 j=3*a j+2*v by unfold demand;omega]
  exact raw j
 have sh:wuQ P Q (fun _=>0) 3:=
  ⟨∅,by simp,fun _=>0,fun _ h=>False.elim (Nat.zero_ne_one h),fun _ _ h=>False.elim (Nat.zero_ne_one h)⟩
 have q:=data.uDhs (fun _=>by simp) sh re.trial (V:=2*v) (c:=0) (fun i=>rfl) fr
  hd hn low top qu 0 (ueJ e/n) (by norm_num)
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
  mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
 have w:=FmW (n:=n) (credit:=0) (z:=ueJ e) (a:=∑i,(a i:ℝ)) (b:=∑i,(a i:ℝ)) (c:=0) (t:=0) (v:=v)
  (K:=∑i,∑j,kernel P Q M i j) (by unfold n;exact_mod_cast pos) 0 (le_refl _) (.inl ⟨rfl,rfl⟩) lo hi (2*v) 0
  (by simp) (.inr rfl) (by omega) (R:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1)
  (S:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1) (by simp) (by simpa only [Nat.sub_zero,n] using q)
 simp only[Nat.cast_zero,mul_zero,add_zero] at w
 have wp:0<=(if e=13/\(if e=13 then (24:ℝ) else 28)=19 then 8 else if e=14/\(if e=13 then (24:ℝ) else 28)=68/5/\True then 8 else 0)*(v:ℝ):=by split_ifs<;>positivity
 linarith only[w,wp]
end Outside
namespace Frame
variable {w G H J:ℕ} {h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem far60 (pos:0< Fintype.card I) (lo:13<=e) (hi:e<=15) (x:Option L)
 (raw:∀i,X^(3*we4 w H 4 h P Q x i+2*wrp w G g x)∣
  form (chart w J B x) e (up w P Q x i) (dn Q x i))
 (qu:∀i,(dn Q x i).eval 0≠0)
 (low:((chart w H h x).coeff 4).eval 0=0) (top:((chart w J B x).coeff e).eval 0=0)
 (prim:(chart w H h x).map (evalRingHom 0)≠0)
 (p:Option L->I->ℕ) (pe:p x=fun _=>0):
 let n:ℝ:=Fintype.card I
 6*(ueJ e/n)*(∑i,(we4 w H 4 h P Q x i:ℝ))+uhc e*wrp w G g x-
  wsH w H J e h B x-3*(ueJ e/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)<=-1:=by
 have n:=wkL f.zjW.gn w H x
 have bd:(chart w J B x).natDegree<=e:=by
  by_cases bn:B=0
  ·subst B
   cases x
   ·exact (uuZ _ _ _).trans f.sheet.bd
   exact natDegree_map_le.trans f.sheet.bd
  exact (wkL bn w J x).2.trans_le f.sheet.bd
 have hd:=n.2.trans f.hd
 have rn:=f.zeN x
 have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
  rw[up,dn,wgJ 4 f.hc (f.sheet.pd i)]
  exact wjY (f.fn i) _ _
 unfold metric
 rw[pe]
 exact Outside.uBVc pos lo hi hd bd rn prim (f.zjC x)
  (fun i=>wjY (f.sheet.qn i) _ _) qu fn raw low top
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial ubi
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
theorem uDjG {h f B g:BiPoly L} (j:Jet51 h f B g)
 (hd:h.natDegree=4) (fd:f.natDegree<=5) (bd:B.natDegree<=13)
 (ad:g.natDegree=0) (mid:∃b:L[X],b≠0/\hasseDeriv 2 h=C b):
 h.coeff 4∣B.coeff 13:=by
 obtain ⟨b,_,hy⟩:=mid
 have dv:h∣B.derivative+g^2*(f^2*hasseDeriv 2 h):=by
  obtain ⟨a,e⟩:=j.aligned
  unfold J51 at e
  refine ⟨g^2*a-(D51 h f g)^2-g^2*(h*Hxx51 h+f*dXBi h.derivative),?_⟩
  linear_combination e
 rw[hy] at dv
 let p:=g^2*(f^2*C b)
 have dp:p.natDegree<=10:=by
  calc
   _<=(g^2).natDegree+(f^2*C b).natDegree:=natDegree_mul_le
   _<=2*g.natDegree+(2*f.natDegree+(C b).natDegree):=by
    rw[natDegree_pow]
    exact Nat.add_le_add_left (natDegree_mul_le.trans (by rw[natDegree_pow])) _
   _<=10:=by rw[ad,natDegree_C];omega
 let z:=B.derivative+p
 have zd:z.natDegree<=12:=by
  exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_derivative_le B).trans (by omega)) (by omega))
 have d:h.coeff 4∣z.coeff 12:=by
  rcases lt_or_eq_of_le zd with less|eq
  ·rw[coeff_eq_zero_of_natDegree_lt less];exact dvd_zero _
  change h∣z at dv
  rw[<-hd,<-eq]
  change h.leadingCoeff∣z.leadingCoeff
  obtain ⟨q,hq⟩:=dv
  rw[hq,leadingCoeff_mul];exact dvd_mul_right _ _
 have one:(↑(13:ℕ):L[X])=1:=by rw[CharTwo.natCast_eq_mod];norm_num
 unfold z at d
 rw[coeff_add,coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by decide:10<12)),add_zero,
  coeff_derivative,<-Nat.cast_succ,show Nat.succ 12=13 from rfl,one,mul_one] at d
 exact d
end ProximityPrize.SubmissionBinaryLower.ucH
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
open Twin (we2)
open ugW
theorem VMJ {A a:BiPoly K} {V:Finset RatK}
 (t:Survey D T ix b dL (a.map μ) (A.map μ)) (f:Twin s)
 (recov:Recovered d D.f1 D.f0 A a 1300 V) (he:t.tier.e=13):
 μ (D.gj 2)∣(A.map μ).coeff 13:=by
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have ad:a.natDegree=0:=(natDegree_map_eq_of_injective mi a).symm.trans t.tier.gd
 have bd:A.natDegree<=13:=(natDegree_map_eq_of_injective mi A).symm.trans_le (t.tier.bd.trans he.le)
 have fd:D.f0.natDegree<=5:=(natDegree_map_eq_of_injective mi D.f0).symm.trans_le t.ct.fc
 have h:=uDjG recov.jet D.uhq fd bd ad (xWj f)
 rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2] at h
 rw[coeff_map]
 exact map_dvd μ h
include NL in
theorem uCCz (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
 (x:L) (off:¬∃i,point i=x) (tx:(μ T).eval x≠0)
 (vx:(μ (D.gj 2)).eval x=0)
 (pr:(chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0):
 t.uk6 (some x)<=-1:=by
 have tok:token D (some x)=0:=by rw[token,wu1 D off]
 let p:=wage t.P t.Q (target D) (wfg D T)
 have px:p (some x)=fun _=>0:=by
  funext i
  simp only[p,wage,u7v D T off,ite_self]
 have n:0< Fintype.card (↥t.labels):=by
  rw[Fintype.card_coe]
  exact lt_of_lt_of_le (by decide:0<70000000) t.n
 have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
 have qu (i:↥t.labels):(dn t.Q (some x) i).eval 0≠0:=by
  obtain ⟨R,dv,_,_,cop⟩:=t.clean i
  have rn:R.eval x≠0:=by
   refine (zbo cop x).resolve_right ?_
   rw[hh,eval_mul,vx,zero_mul];simp
  rw[dn,uni,taylor_eval,zero_add]
  intro e
  have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
  rw[eval_mul] at w
  exact mul_ne_zero rn tx w
 have low:((chart W₀ H₀ h₀ (some x)).coeff 4).eval 0=0:=by
  rw[Push.chart,coeff_map,hh]
  change (taylor x _).eval 0=0
  rw[taylor_eval,zero_add];exact vx
 have top:((chart W₀ t.tier.J A (some x)).coeff t.tier.e).eval 0=0:=by
  rw[Push.chart,coeff_map,he]
  change (taylor x _).eval 0=0
  rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
 have pay:=t.frame.far60 n t.tier.low t.tier.high (some x)
  (by
   intro i
   have w:=t.raw NL (some x) i
   rw[show tord (μ T) (some x)=0 from rootMultiplicity_eq_zero tx,mul_zero,pow_zero,one_mul] at w
   exact w) qu low top pr p px
 unfold uk6
 simp only[<-show p=wage t.P t.Q (target D) (wfg D T) from rfl,wos,capW,tok,
  Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
 simp only[metric,px] at pay
 exact pay
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSite60
section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I-> L[X]}
section
theorem qtV [Fintype I] [Infinite L] (pos:0< Fintype.card I)
 (he:e=13) (tt:t=0) (z:ℝ) (ze:z=ueJ e) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree<=e)
 (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
 (vp:0< v->B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
 (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
 (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v)∣
  X^(2*t)*form B e (P i) (Q i)):
 let n:ℝ:=Fintype.card I
 let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
 let M:=wuw a (fun _=>0) v
 6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
  rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
 <=17*(c:ℝ):=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=wfl bn
  have sp:v=0\/r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree<=e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:Repair h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,zPo G e (P i) (Q i) (X^r),<-mul_assoc,<-pow_add] at g
   rw[zPo]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[<-pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0<=M i:=by
   change _<=3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
    rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,<-pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
    rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
   simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have h:6*(z/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
   6*(z/n)*(∑i,(a i:ℝ))-6*z*c+2*z*V:=by rw[te];field_simp;ring
  rw[h] at q
  subst e t z
  norm_num [ueJ,uhc] at q cost sum ⊢
  rcases sp with sp|sp
  ·have av:(v:ℝ)=0:=by exact_mod_cast sp
   linarith only[av,q,cost,sum,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) V]
  have ar:(r:ℝ)=0:=by exact_mod_cast sp
  linarith only[ar,q,cost,sum,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,Nat.cast_nonneg (α:=ℝ) k]
end
end Outside
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem qtV [Fintype I] [Infinite L] {z:ℝ}
 (pos:0< Fintype.card I) (ze:z=ueJ e)
 (he:e=13) (x:Option L) (T:L[X]) (tt:tord T x=0)
 (raw:∀i,X^(3*we4 w H 4 h P Q x i+2*wrp w G g x)∣
  X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
 (p:Option L->I->ℕ) (pe:p x=fun _=>0):
 ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x/\
 let n:ℝ:=Fintype.card I
 6*(z/n)*(∑i,(we4 w H 4 h P Q x i:ℝ))+uhc e*wrp w G g x-
  wsH w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
   <=17*(c:ℝ):=by
 have n:=wkL f.zjW.gn w H x
 obtain ⟨c,u,v,pr⟩:=wfl n.1
 have bd:(chart w J B x).natDegree<=e:=by
  by_cases bn:B=0
  ·subst B
   cases x
   ·exact (uuZ _ _ _).trans f.sheet.bd
   exact natDegree_map_le.trans f.sheet.bd
  exact (wkL bn w J x).2.trans_le f.sheet.bd
 have hd:=n.2.trans f.hd
 have rn:=f.zeN x
 have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
  rw[up,dn,wgJ 4 f.hc (f.sheet.pd i)]
  exact wjY (f.fn i) _ _
 refine ⟨c,⟨u,v⟩,?_⟩
 rw[v] at hd
 rw[v] at rn
 unfold we4 at raw
 rw[v] at fn raw
 unfold metric we4 wsH
 rw[pe,v]
 exact Outside.qtV (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=wrp w G g x) (t:=tord T x) pos he tt z ze hd bd rn pr (f.zjC x)
  (fun i=>wjY (f.sheet.qn i) _ _) (f.sheet.wmf x) fn raw
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
section UnitFlexFarSum60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
open Twin (we2)
def u8V (D:ubN) (r T:K[X]):Finset L:=
 (μ (D.gj 2)).roots.toFinset.filter fun x=>((¬∃i,point i=x)\/(∃i,point i=x/\D.k i=1))/\(μ r).eval x≠0/\(μ T).eval x≠0
theorem uDHI (un:U≠0) (tn:T≠0) (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 (denominator (D.gj 2)).natDegree<=(u8V D r T).card+
  ((tags47 D).card+D.n0)+U.natDegree+T.natDegree:=by
 let O:=(μ (D.gj 2)).roots.toFinset
 let L₀:=Finset.univ.filter fun i:I=>D.k i=0
 let G:=((tags47 D) ∪ L₀).image point
 have upper:G.card<=(tags47 D).card+D.n0:=by
  unfold G n0
  exact Finset.card_image_le.trans (Finset.card_union_le (tags47 D) L₀)
 have mass:(denominator (D.gj 2)).natDegree<=O.card:=by
  rw[unq ι (D.gj 2) D.ucc O (Finset.Subset.refl _)]
  exact (Finset.sum_le_sum (fun x (_:x∈O)=>show ((D.gj 2).map ι).rootMultiplicity x%2<=1 by omega)).trans (by simp)
 have sub:O⊆u8V D r T∪G∪(μ U).roots.toFinset∪(μ T).roots.toFinset:=by
  intro x hx
  by_cases tx:(μ T).eval x=0
  ·exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
    ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr tn)).mpr tx))
  apply Finset.mem_union_left
  by_cases rx:(μ r).eval x=0
  ·obtain ⟨V,eq,cp⟩:=aux
   have vg:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
   have nv:(μ V).eval x≠0:=by
    intro hv
    obtain ⟨m,n,e⟩:=cp.map μ
    have g:=congrArg (eval x) e
    simp only [eval_add,eval_mul,rx,hv,mul_zero,add_zero,eval_one] at g
    exact zero_ne_one g
   rw[eq,map_mul,eval_mul] at vg
   exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
    ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr un)).mpr ((mul_eq_zero.mp vg).resolve_right nv)))
  apply Finset.mem_union_left
  by_cases st:∃i,point i=x
  case neg=>exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inl st,rx,tx⟩)
  obtain ⟨i,rfl⟩:=st
  by_cases low:D.k i=1
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inr ⟨i,rfl,low⟩,rx,tx⟩)
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨i,?_,rfl⟩
  have q:((D.gj 2).map ι).eval (point i)=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  rw[point,eval_map_apply] at q
  have h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=((_root_.map_eq_zero_iff ι (ι).injective).mp q)
  simp only[L₀,tags47,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,h,and_true,true_and]
  omega
 have roots (p:K[X]):(μ p).roots.toFinset.card<=p.natDegree:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[coe_mapRingHom,natDegree_map]))
 refine mass.trans ((Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (roots T))))
 exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left upper _)) (roots U))
theorem uDHJ (r:K[X]):
 u8V D r T⊆t.W.filter (fun x=>¬token D (some x)=1):=by
 intro x hx
 obtain ⟨m,off,_⟩:=Finset.mem_filter.mp hx
 refine Finset.mem_filter.mpr ⟨t.uCSC m,?_⟩
 rcases off with off|⟨i,rfl,lo⟩
 ·rw[token,wu1 D off];omega
 rw[token,wnw,badge,if_neg (by omega:¬2<=D.k i)]
 omega
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
open Twin (we2)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:wkH D T r U ℓ t.P t.Q)
include NL in
theorem zHq (he:t.tier.e=13) (x:Option L) (hx:¬token D x=1) (tt:tord (μ T) x=0)
 (zero:∀y,x=some y->wfg D T y=0):
 ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x/\t.uk6 x<=17*(c:ℝ):=by
 have tx:token D x=0:=by have:=zGq D x;omega
 let p:=wage t.P t.Q (target D) (wfg D T)
 have px:p x=fun _=>0:=by
  funext i
  cases x with
  | none=>rfl
  | some y=>simp only[p,wage,zero y rfl,ite_self]
 have n:0< Fintype.card (↥t.labels):=by
  rw[Fintype.card_coe]
  exact lt_of_lt_of_le (by decide:0<70000000) t.n
 obtain ⟨c,div,fee⟩:=t.frame.qtV n rfl he x (μ T) tt (t.raw NL x) p px
 refine ⟨c,div,?_⟩
 unfold uk6
 simp only[<-show p=wage t.P t.Q (target D) (wfg D T) from rfl,wos,capW,tx,
  Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
 simp only[metric,px] at fee
 exact fee
include NL in
theorem uBEf
 (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1)
 (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:wfg D T x=0):
 t.uk6 (some x)+(ordK(x,m.q):ℝ)/3<=
  we2 t.tier.e*ordK(x,m.q):=by
 obtain ⟨d,dv,p⟩:=t.zHq NL he (some x) hx (rootMultiplicity_eq_zero tx) (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
 have b:=m.finite t.ct tp aux x hx dv
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 rw[u3y ur rx,tz] at b
 have bd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3*d<=ordK(x,m.q))
 norm_num[he,we2] at bd p ⊢
 linarith only [bd,p,Nat.cast_nonneg (α:=ℝ) d]
include NL in
theorem qbL
 (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1)
 (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:wfg D T x=0) (gp:0<wrp W₀ t.tier.G a (some x)) (one:zcY D x=1):
 t.uk6 (some x)+(104/5)/(Fintype.card (↥t.labels):ℝ)*(∑i,(wage t.P t.Q (target D) (zcY D) (some x) i:ℝ))+(ordK(x,m.q):ℝ)/3<=
  we2 t.tier.e*ordK(x,m.q):=by
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 obtain ⟨d,dv,p⟩:=t.VXB NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
 have b:=m.finite t.ct tp aux x hx dv
 rw[u3y ur rx,tz] at b
 have bd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3*d<=ordK(x,m.q))
 rw[t.qs9 he,show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
 norm_num[he,we2] at bd p ⊢
 linarith only [bd,p,Nat.cast_nonneg (α:=ℝ) d]
include NL in
private theorem qjz
 (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1)
 (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:wfg D T x=0):
 t.uk6 (some x)+(ordK(x,m.q):ℝ)/3<=
  (6:ℝ)*ordK(x,m.q):=by
 obtain ⟨d,dv,p⟩:=t.zHq NL he (some x) hx (rootMultiplicity_eq_zero tx) (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
 have b:=m.finite t.ct tp aux x hx dv
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 rw[u3y ur rx,tz] at b
 have bd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3*d<=ordK(x,m.q))
 norm_num[he,we2] at bd p ⊢
 linarith only [bd,p,Nat.cast_nonneg (α:=ℝ) d]
include NL in
private theorem ztv
 (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1)
 (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:wfg D T x=0) (gp:0<wrp W₀ t.tier.G a (some x)) (one:zcY D x=1):
 t.uk6 (some x)+(24:ℝ)/(Fintype.card (↥t.labels):ℝ)*(∑i,(wage t.P t.Q (target D) (zcY D) (some x) i:ℝ))<=
  (6:ℝ)*ordK(x,m.q):=by
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 obtain ⟨d,dv,p⟩:=t.VXB_unit NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
 have b:=m.finite t.ct tp aux x hx dv
 rw[u3y ur rx,tz] at b
 have bd:3*(d:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3*d<=ordK(x,m.q))
 rw[t.qs9 he,show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
 norm_num[he,we2,uc2_unit] at bd p ⊢
 linarith only [bd,p,Nat.cast_nonneg (α:=ℝ) d]
include NL in
private theorem znx
 (he:t.tier.e=13) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (j:I) (kj:D.k j=1) (cl:T.eval (BinaryIRSProfile.domain j)≠0)
 (rx:(μ r).eval (point j)≠0) (hx:¬token D (some (point j))=1)
 (c:ℝ) (hc:c=0\/c=1/\(μ (D.gj 2)).eval (point j)=0/\μ (D.gj 2)∣A.coeff 13)
 (ur:U∣r^98000):
 t.uk6 (some (point j))+c<=uiI t.tier.e+(6:ℝ)*ordK(point j,m.q):=by
 obtain ⟨k,dv,fee⟩:=t.uCWD NL j kj cl c (hc.imp_right fun h=>⟨h.1,h.2.1,he,h.2.2⟩)
 have fin:=m.finite t.ct tp aux (point j) hx dv
 have tx:(μ T).eval (point j)≠0:=by
  rw[point,coe_mapRingHom,eval_map_apply]
  exact fun h=>cl ((_root_.map_eq_zero_iff ι ι.injective).mp h)
 simp only[u3y ur rx,rootMultiplicity_eq_zero tx,mul_zero,zero_add] at fin
 have finR:3*(k:ℝ)<=ordK(point j,m.q):=by exact_mod_cast fin
 norm_num[he] at fee
 simp only[he,coe_mapRingHom] at finR ⊢
 linarith only[fee,finR]
include NL sd in
private theorem zVT
 (he:t.tier.e=13) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
 (ur:U∣r^98000) (rt:IsCoprime r T)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1):
 t.uk6 (some x)<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0)+
  (17*(ordK(x,U):ℝ)+((-165/16:ℝ)*ordK(x,T)+(33/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-
   (429/16)*ordK(x,r)+6*ordK(x,m.q)):=by
 have nonG:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
 have posQ:=Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))
 have nonL:0<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0):=by
  unfold uiI
  split_ifs<;>norm_num
 by_cases rx:(μ r).eval x=0
 ·have fee:=t.Ftk NL sd rn rt aux x rx
  rw[t.qs9 he] at fee
  norm_num [he] at fee
  simp only[coe_mapRingHom] at nonG posQ nonL ⊢
  linarith only[fee,nonG,posQ,nonL]
 have rz:ordK(x,r)=0:=rootMultiplicity_eq_zero rx
 have uz:=u3y ur rx
 by_cases tx:(μ T).eval x=0
 ·have fee:=t.zog NL sd m tp aux x hx tx uz
  rw[t.qs9 he] at fee
  simp only[he,show ¬(13:ℕ)=14 by decide,if_pos,if_neg,rz,uz,tx,ne_eq,not_true_eq_false,and_false,
   if_false,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero] at fee ⊢
  simpa only[coe_mapRingHom] using fee
 have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
 by_cases lx:x∈wkU D
 ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp lx
  have kj:D.k j=1:=(Finset.mem_filter.mp hj).2
  have jj:point j∈wkU D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
  have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
   rw[point,coe_mapRingHom,eval_map_apply] at tx
   exact fun h=>tx (by rw[h,map_zero])
  have fee:=t.znx NL he m tp aux j kj cl rx hx 0 (.inl rfl) ur
  rw[if_pos ⟨jj,tx⟩]
  simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
  linarith only[fee,nonG]
 have zero:∀y,some x=some y->wfg D T y=0:=by
  rintro y ⟨rfl⟩
  by_cases h:∃j,point j=x
  case neg=>exact u7v D T h
  obtain ⟨j,rfl⟩:=h
  rw[u0n,wo8,if_neg]
  rintro (hj|⟨hj,_⟩)
  ·apply hx
   rw[token,wnw,badge,if_pos hj]
  ·apply lx
   exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
 obtain ⟨c,dv,fee⟩:=t.zHq NL he (some x) hx tz zero
 have fin:=m.finite t.ct tp aux x hx dv
 simp only[tz,uz,mul_zero,zero_add] at fin
 have finR:3*(c:ℝ)<=ordK(x,m.q):=by exact_mod_cast fin
 rw[if_neg (fun h=>lx h.1)]
 simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
 linarith only[fee,finR,nonG,Nat.cast_nonneg (α:=ℝ) c]
include NL sd in
private theorem qiS
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1):
 t.uk6 (some x)+t.wi2_unit (some x)+(if x∈u8V D r T then (1:ℝ) else 0)<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0)+
  ((if t.tier.e=13 then 17 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(33/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+(6:ℝ)*ordK(x,m.q)):=by
 have fee:=t.zVT NL sd he m tp rn ur rt aux x hx
 simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at fee ⊢
 split
 case isFalse=>
  rw[add_zero,wi2_unit,wi2]
  split
  case isFalse=>simpa using fee
  rename_i h
  have on:∃i,point i=x:=by
   by_contra off
   have e:=h.2
   simp [wj9,u7T D off] at e
  have rx:(μ r).eval x≠0:=fun eq=>t.zTH sd x eq on
  have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
  have zero:wfg D T x=0:=by
   obtain ⟨j,rfl⟩:=on
   have e:=h.2
   rw[wj9,u2K] at e
   rw[u0n,wo8]
   split_ifs at e ⊢<;>omega
  by_cases gp:0<wrp W₀ t.tier.G a (some x)
  case neg=>simpa only[if_neg gp,add_zero] using fee
  have p:=t.ztv NL he ur m tp aux x hx rx tx zero gp h.2
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
   rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
  have nn:0<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
  simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
  rw[if_pos gp,show uc2_unit t.tier.e=24 by simp[uc2_unit,he]]
  linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
 case isTrue h=>
  obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
  have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
  have free:t.wi2_unit (some x)=0:=by
   rcases off with o|⟨j,rfl,kj⟩
   ·simp[wi2_unit,wi2,wj9,u7T D o]
   simp[wi2_unit,wi2,wj9,u2K,kj]
  rw[free,add_zero]
  rcases off with off|⟨j,rfl,kj⟩
  case inr=>
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
    rw[eval_map_apply] at tx
    exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
   have p:=t.znx NL he m tp aux j kj cl rx hx 1 (.inr ⟨rfl,vx,div⟩) ur
   have ll:point j∈wkU D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
   rw[if_pos ⟨ll,tx⟩]
   simp only [rootMultiplicity_eq_zero (show ¬(μ r).IsRoot (point j) from rx),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot (point j) from tx),u3y ur rx,
    Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
   linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(point j,(EuclideanDomain.gcd T (D.gj 0))))]
  have ux:(μ U).eval x≠0:=by
   intro u
   have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
   rw[map_pow,eval_pow] at k
   exact pow_ne_zero _ rx k
  by_cases p:(Push.chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
  ·have z:=t.uCCz NL he div x off tx vx p
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
   refine le_trans (b:=0) (by linarith only[z]) ?_
   rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
   rw[he];unfold uiI;norm_num;split_ifs <;>positivity
  have cv:(C (X^1):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x):=by
   rw[pow_one]
   apply (C_dvd_iff_dvd_coeff _ _).mpr
   intro i
   have b:=congrArg (·.coeff i) (not_not.mp p)
   rw[coeff_map,coe_evalRingHom,coeff_zero] at b
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
  have k:=m.finite t.ct tp aux x hx cv
  rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
   rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
  have q:(3:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3<=ordK(x,m.q))
  have pay:=t.qjz NL he ur m tp aux x hx rx tx (u7v D T off)
  have nn:0<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
   rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
  simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
  linarith only[nn,pay,q,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (wrp W₀ t.tier.G a (some x))]
include NL sd in
theorem uCDP
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (hx:¬token D (some x)=1):
 t.uk6 (some x)+t.wi2 (some x)+(if x∈u8V D r T then (1:ℝ) else 0)<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0)+
  ((if t.tier.e=13 then 17 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(33/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+we2 t.tier.e*ordK(x,m.q)):=by
 have fee:=t.uBcl NL sd m tp rn ur rt aux x hx
 rw[t.qs9 he,wm42,if_neg (show t.tier.e≠14 by clear * - he;omega),add_zero] at fee
 simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at fee ⊢
 split
 case isFalse=>
  rw[add_zero,wi2]
  split
  case isFalse=>simpa using fee
  rename_i h
  have on:∃i,point i=x:=by
   by_contra off
   have e:=h.2
   simp [wj9,u7T D off] at e
  have rx:(μ r).eval x≠0:=fun eq=>t.zTH sd x eq on
  have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
  have zero:wfg D T x=0:=by
   obtain ⟨j,rfl⟩:=on
   have e:=h.2
   rw[wj9,u2K] at e
   rw[u0n,wo8]
   split_ifs at e ⊢<;>omega
  by_cases gp:0<wrp W₀ t.tier.G a (some x)
  case neg=>simpa only[if_neg gp,add_zero] using fee
  have p:=t.qbL NL he ur m tp aux x hx rx tx zero gp h.2
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
   rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
  have nn:0<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
  simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
  rw[if_pos gp,show uc2 t.tier.e=104/5 by simp[uc2,he]]
  linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
 case isTrue h=>
  obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
  have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
  have free:t.wi2 (some x)=0:=by
   rcases off with o|⟨j,rfl,kj⟩
   ·simp[wi2,wj9,u7T D o]
   simp[wi2,wj9,u2K,kj]
  rw[free,add_zero]
  rcases off with off|⟨j,rfl,kj⟩
  case inr=>
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
    rw[eval_map_apply] at tx
    exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
   have p:=t.uAuz NL m tp rn aux _ hx 1 (.inr ⟨rfl,vx,he,div,j,rfl,kj,cl⟩)
   rw[t.qs9 he] at p
   have ze:ordK(point j,r)=0:=rootMultiplicity_eq_zero rx
   have zt:ordK(point j,T)=0:=rootMultiplicity_eq_zero tx
   have zu:=u3y ur rx
   simp only[ze,zt,zu,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
   have ll:point j∈wkU D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
   rw[if_pos ll] at p;rw[if_pos ⟨ll,tx⟩]
   linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(point j,(EuclideanDomain.gcd T (D.gj 0))))]
  have ux:(μ U).eval x≠0:=by
   intro u
   have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
   rw[map_pow,eval_pow] at k
   exact pow_ne_zero _ rx k
  by_cases p:(Push.chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
  ·have z:=t.uCCz NL he div x off tx vx p
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
   refine le_trans (b:=0) (by linarith only[z]) ?_
   rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
   rw[he];unfold we2 uiI;norm_num;split_ifs <;>positivity
  have cv:(C (X^1):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x):=by
   rw[pow_one]
   apply (C_dvd_iff_dvd_coeff _ _).mpr
   intro i
   have b:=congrArg (·.coeff i) (not_not.mp p)
   rw[coeff_map,coe_evalRingHom,coeff_zero] at b
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
  have k:=m.finite t.ct tp aux x hx cv
  rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
   rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
  have q:(3:ℝ)<=ordK(x,m.q):=by exact_mod_cast (by omega:3<=ordK(x,m.q))
  have pay:=t.uBEf NL he ur m tp aux x hx rx tx (u7v D T off)
  have nn:0<=(if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
   rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
  simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
  linarith only[nn,pay,q,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (wrp W₀ t.tier.G a (some x))]
include NL sd in
theorem uCDO
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 let S:=t.W.filter (fun x=>¬token D (some x)=1)
 ∃C₁:ℕ,(∑x∈S,(t.uk6 (some x)+t.wi2 (some x)))+(u8V D r T).card<=uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
  (if t.tier.e=13 then 17 else 55/2)*U.natDegree+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+we2 t.tier.e*(C₁:ℝ)/\
  earmark D T r U+C₁+
  (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
  <=f.E.natDegree+2*f.C0.natDegree:=by
 intro S₁
 have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
 refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
 ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.uCDP NL sd he div ur rt m tp rn aux x (no x hx))
  rw[Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.uDHJ r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
  have b:(∑x∈S₁,if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0)<=uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ):=by
   rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
   have e:=XjQ D T S₁
   have ee:(((S₁.filter (fun x=>x∈wkU D/\(μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))<=D.n1:=by exact_mod_cast e
   rw[he,show uiI 13=2721/100 by norm_num[uiI]]
   linarith only[ee]
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.sum_div,<-Finset.mul_sum,<-Nat.cast_sum] at a
  have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)<=p.natDegree:=by exact_mod_cast Clip.zgV S₁ p
  have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.wdp sd
  have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.XhF tp
  simp only [Finset.sum_add_distrib]
  split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
 rw[add_assoc]
 exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
include NL sd in
private theorem qhu
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
 {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 let S:=t.W.filter (fun x=>¬token D (some x)=1)
 ∃C₁:ℕ,(∑x∈S,(t.uk6 (some x)+t.wi2_unit (some x)))+(u8V D r T).card<=uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
  (if t.tier.e=13 then 17 else 55/2)*U.natDegree+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+(6:ℝ)*(C₁:ℝ)/\
  earmark D T r U+C₁+
  (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
  <=f.E.natDegree+2*f.C0.natDegree:=by
 intro S₁
 have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
 refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
 ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.qiS NL sd he div ur rt m tp rn aux x (no x hx))
  rw[Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.uDHJ r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
  have b:(∑x∈S₁,if x∈wkU D/\(μ T).eval x≠0 then uiI t.tier.e else 0)<=uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ):=by
   rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
   have e:=XjQ D T S₁
   have ee:(((S₁.filter (fun x=>x∈wkU D/\(μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))<=D.n1:=by exact_mod_cast e
   rw[he,show uiI 13=2721/100 by norm_num[uiI]]
   linarith only[ee]
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.sum_div,<-Finset.mul_sum,<-Nat.cast_sum] at a
  have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)<=p.natDegree:=by exact_mod_cast Clip.zgV S₁ p
  have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.wdp sd
  have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.XhF tp
  simp only [Finset.sum_add_distrib]
  split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
 rw[add_assoc]
 exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSum60
section UnitFlexSolve60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
open Twin (we2)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:wkH D T r U ℓ t.P t.Q)
theorem uCXJ (u b t i a h j f n e c g v q l:ℕ)
 (x y:ℝ) (remote:ℕ) (k:ℕ)
 (fee:x+remote<=uiI k*n-(2721/100)*(j:ℝ)+(if k=13 then 17 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+we2 k*(q:ℝ))
 (fin:12*b+7*u+18*t+5*g+5*j+q+l<=e+2*c)
 (sky:y<=(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
 (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)<=7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
 y+x+remote+we2 k*(l:ℝ)<=(if k=13 then 17 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*we2 k*i+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+
 we2 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(2721/100)*(j:ℝ):=by
 have r:3*(v:ℤ)+q+l<=15*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have r':3*(v:ℝ)+q+l<=15*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast r
 have rSky:2*(v:ℤ)+q+l<=10*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have rSky':2*(v:ℝ)+q+l<=10*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast rSky
 unfold we2 at fee ⊢
 split_ifs at fee sky ⊢<;> (try omega) <;>linarith only[fee,sky,r',rSky',Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) v]
private theorem qnq (u b t i a h j f n e c g v q l:ℕ)
 (x y:ℝ) (remote:ℕ) (k:ℕ) (hk:k=13)
 (fee:x+remote<=uiI k*n-(2721/100)*(j:ℝ)+(if k=13 then 17 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+(6:ℝ)*(q:ℝ))
 (fin:12*b+7*u+18*t+5*g+5*j+q+l<=e+2*c)
 (sky:y<=(if k=13 then 17 else if k=14 then 68/5 else 27)*(v:ℝ))
 (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)<=7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
 y+x+remote+(6:ℝ)*(l:ℝ)<=(if k=13 then 17 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*(6:ℝ)*i+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+
 (6:ℝ)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(2721/100)*(j:ℝ):=by
 have r:3*(v:ℤ)+q+l<=15*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have r':3*(v:ℝ)+q+l<=15*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast r
 have rSky:2*(v:ℤ)+q+l<=10*i+
  (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
 have rSky':2*(v:ℝ)+q+l<=10*i+
  (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
  exact_mod_cast rSky
 subst k
 norm_num at fee sky ⊢
 linarith only[fee,sky,r',Nat.cast_nonneg (α:=ℝ) v]
include NL sd in
theorem uD0A
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈places t.W,t.wi2 x)+
  we2 t.tier.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
  <=(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*we2 t.tier.e*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
  we2 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
  ((tags47 D).card+
   D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
 obtain ⟨m⟩:=zL6 f fc tp jet t.ct nodes rn un ur rt cp d
 obtain ⟨q,fee,fin⟩:=t.uCDO NL sd he div ur rt m tp rn aux
 obtain ⟨v,dv,sky⟩:=t.Vpy NL none (by rw[token];omega) (by simp)
 rw[t.qs9 he,show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
 have u:=FoN f H M t.ct dv
 rw[t.uD0D,t.uAzy]
 have z:=uCXJ U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
  (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
  v q _ _ _ (u8V D r T).card t.tier.e fee fin sky u
 have rem:((denominator (D.gj 2)).natDegree:ℝ)<=(u8V D r T).card+
  (((tags47 D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
  exact_mod_cast uDHI un t.tn aux (D:=D)
 rw[Finset.sum_add_distrib] at z
 linarith only[z,rem,Nat.cast_nonneg (α:=ℝ) (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))]
include NL sd in
private theorem qn2
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V):
 (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈places t.W,t.wi2_unit x)+
  (6:ℝ)*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
  <=(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*(6:ℝ)*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
  (6:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
  ((tags47 D).card+
   D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
 obtain ⟨m⟩:=zL6 f fc tp jet t.ct nodes rn un ur rt cp d
 obtain ⟨q,fee,fin⟩:=t.qhu NL sd he div ur rt m tp rn aux
 obtain ⟨v,dv,sky⟩:=t.zHq NL he none (by rw[token];omega) rfl (by simp)
 have u:=FoN f H M t.ct dv
 simp only [wi2_unit] at fee ⊢
 rw[t.uD0D,t.uAzyAt]
 have z:=qnq U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
  (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
  v q _ _ _ (u8V D r T).card t.tier.e he fee fin (by simpa only[he,if_pos] using sky) u
 have rem:((denominator (D.gj 2)).natDegree:ℝ)<=(u8V D r T).card+
  (((tags47 D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
  exact_mod_cast uDHI un t.tn aux (D:=D)
 rw[Finset.sum_add_distrib] at z
 linarith only[z,rem,Nat.cast_nonneg (α:=ℝ) (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))]
include NL sd in
theorem uC93
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0):
 (∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.wi2 x)
  <=(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*we2 t.tier.e*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
  we2 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
  wlY t.tier.e*(tags47 D).card+(if t.tier.e=14 then 182/5 else 37)*D.n3+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
  ((tags47 D).card+
   D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
 have a:=t.uD0A NL sd he div f fc tp jet nodes rn un ur rt cp d H M aux
 have b:=t.uCWu NL clear f
 have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
  (fun x=>token D x=1) (t.uk6)
 linarith only[a,b,c]
include NL sd in
private theorem qGi
 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0):
 (∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.wi2_unit x)
  <=(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*(6:ℝ)*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
  (6:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
  wlY t.tier.e*(tags47 D).card+(if t.tier.e=14 then 182/5 else 37)*D.n3+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
  ((tags47 D).card+
   D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
 have a:=t.qn2 NL sd he div f fc tp jet nodes rn un ur rt cp d H M aux
 have b:(∑x∈(places t.W).filter (fun x=>token D x=1),t.uk6 x)<=
  (6:ℝ)*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)-11*D.n3)+37*D.n3:=by
  rw[t.uCWp]
  have hb:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.qjr NL clear f i (Finset.mem_filter.mp hi).2 he
  simpa only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,zyB,<-Nat.cast_sum] using hb
 simp only [he,if_pos,if_neg (by decide:¬(13:ℕ)=14),wlY,Nat.cast_ofNat,sub_self,max_self,zero_mul,zero_add] at a ⊢
 have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
  (fun x=>token D x=1) (t.uk6)
 linarith only[a,b,c]
include NL sd in
theorem uAgy (gift:ℝ) (valid:t.zgL ℓ gift)
 (top:t.tier.e=13->μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (width:b+T.natDegree<=10400) (hht:H₀<=4582500) (hs:ℓ+ucL D T<=1476740):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=ueJ t.tier.e
 let η:ℝ:=ue3 t.tier.e
 let width':ℝ:=(b:ℝ)+T.natDegree
 let budget:ℝ:=(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*we2 t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
  we2 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
   (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
  wlY t.tier.e*(tags47 D).card+(if t.tier.e=14 then 319/10 else 37)*D.n3+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else if t.tier.e=13 then (2721/100)*(ucL D T:ℝ) else 0)+
  (if t.tier.e=13 then (((tags47 D).card:ℝ)+
   D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree) else 0)
 6*z*(ht+4*width'+η*(1476740-(ℓ:ℝ)-ucL D T))-3*z^2*(w+2*width')<=
  budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317) else 0)-(if t.tier.e=13\/t.tier.e=14 then uc2 t.tier.e/8*gift else 0)+
  (if t.tier.e=14/\gift≠0 then (2:ℝ)/25*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 have hn:(ℓ:ℝ)+ucL D T<=1476740:=by exact_mod_cast hs
 intro w ht z η wh budget
 by_cases he:t.tier.e=13
 ·rw[if_pos (Or.inl he:t.tier.e=13\/t.tier.e=14),if_neg (show t.tier.e≠14 by omega),add_zero]
  apply t.qBt sd (Or.inl he) gift budget valid (by unfold wqO;linarith only[hn]) (by unfold wqO;linarith) width hht
  unfold budget
  simpa only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero,sub_zero] using t.uC93 NL sd he (top he) f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
 have pay:(∑x∈places t.W,t.wn1 x)+(∑x∈places t.W,t.wmQ x)<=budget:=by
  unfold budget
  simpa only [if_neg he,add_zero] using t.uC94 NL sd f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
 by_cases q:t.tier.e=14
 ·rw[if_pos (Or.inr q:t.tier.e=13\/t.tier.e=14)]
  apply t.qBt sd (Or.inr q) gift _ valid (by unfold wqO;linarith only[hn]) (by unfold wqO;linarith) width hht
  simp only [wmQ,if_pos q] at pay
  have p:=t.uBEq (budget-∑x∈places t.W,t.wi2 x) (le_sub_iff_add_le.mpr pay)
  linarith only [p]
 rw[if_neg (show ¬(t.tier.e=13\/t.tier.e=14) by omega),sub_zero,
  if_neg (show ¬(t.tier.e=14/\gift≠0) from fun z=>q z.1),add_zero]
 apply t.xR3 (wqO D T ℓ) (budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317) else 0)) (by unfold wqO;linarith only[hn])
  (by unfold wqO;linarith) (t.uAl0 sd) width hht
 apply t.uBEq budget
 simpa [wmQ,q] using pay
include NL sd in
private theorem qQr (eq:t.tier.e=14) (gift:ℝ) (valid:t.zgL ℓ gift)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (width:b+T.natDegree<=10400) (hht:H₀<=4582500) (hs:ℓ+ucL D T<=1476740):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=ueJ t.tier.e
 let η:ℝ:=ue3 t.tier.e
 let width':ℝ:=(b:ℝ)+T.natDegree
 let budget:=zeL (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
  ix (uhK D ix) (ucL D T) (denominator (D.gj 2)).natDegree
  (EuclideanDomain.gcd T (D.gj 0)).natDegree
 6*z*(ht+4*width'+η*(1476740-(ℓ:ℝ)-ucL D T))-3*z^2*(w+2*width')<=
  budget+((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317)-uc2 t.tier.e/8*gift+
  (if t.tier.e=14/\gift≠0 then (2:ℝ)/25*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 have hn:(ℓ:ℝ)+ucL D T<=1476740:=by exact_mod_cast hs
 intro w ht z η wh budget
 have pay:(∑x∈places t.W,t.wn1 x)+(∑x∈places t.W,t.wi2 x)<=budget:=by
  unfold budget zeL
  simpa only[wmQ,if_pos eq] using t.qJk NL sd eq f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
 apply t.qBt sd (Or.inr eq) gift _ valid (by unfold wqO;linarith only[hn]) (by unfold wqO;linarith) width hht
 have p:=t.uBEq (budget-∑x∈places t.W,t.wi2 x) (le_sub_iff_add_le.mpr pay)
 rw[if_pos eq] at p
 linarith only[p]
include NL sd in
private theorem qQr77 (eq:t.tier.e=14) (gift:ℝ) (valid:t.zgL ℓ gift)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (width:b+T.natDegree<=10400) (hht:H₀<=4582500) (hs:ℓ+ucL D T<=1476740):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=ueJ t.tier.e
 let η:ℝ:=ue3 t.tier.e
 let width':ℝ:=(b:ℝ)+T.natDegree
 let budget:=budget77 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
  ix (uhK D ix) (ucL D T)
  (EuclideanDomain.gcd T (D.gj 0)).natDegree
 6*z*(ht+4*width'+η*(1476740-(ℓ:ℝ)-ucL D T))-3*z^2*(w+2*width')<=
  budget+((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317)-uc2 t.tier.e/8*gift+
  (if t.tier.e=14/\gift≠0 then (2:ℝ)/25*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 have hn:(ℓ:ℝ)+ucL D T<=1476740:=by exact_mod_cast hs
 intro w ht z η wh budget
 have pay:(∑x∈places t.W,t.wn1 x)+(∑x∈places t.W,t.wi2 x)<=budget:=by
  exact t.total77 NL sd eq f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
 apply t.qBt sd (Or.inr eq) gift _ valid (by unfold wqO;linarith only[hn]) (by unfold wqO;linarith only [hn,Nat.cast_nonneg (α:=ℝ) ℓ,Nat.cast_nonneg (α:=ℝ) (ucL D T)]) width hht
 have p:=t.uBEq (budget-∑x∈places t.W,t.wi2 x) (le_sub_iff_add_le.mpr pay)
 rw[if_pos eq] at p
 linarith only[p]
include NL sd in
private theorem qHT (eq:t.tier.e=13) (top:μ (D.gj 2)∣A.coeff 13) (gift:ℝ) (valid:t.zgL ℓ gift)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (width:b+T.natDegree<=10400) (hht:H₀<=4582500) (hs:ℓ+ucL D T<=1476740):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=ueJ 13
 let η:ℝ:=ue3 13
 let width':ℝ:=(b:ℝ)+T.natDegree
 let budget:=zek (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
  ix (uhK D ix) (ucL D T) (denominator (D.gj 2)).natDegree
  (tags47 D).card (EuclideanDomain.gcd T (D.gj 0)).natDegree
 6*z*(ht+4*width'+η*(1476740-(ℓ:ℝ)-ucL D T))-3*z^2*(w+2*width')<=
  budget-uc2 13/8*gift-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc 13*t.tier.G+
  (13*ht+4*t.tier.J-4*13*w)+70+(t.tier.G:ℝ)/100000:=by
 have hn:(ℓ:ℝ)+ucL D T<=1476740:=by exact_mod_cast hs
 intro w ht z η wh budget
 have v:=t.qGi NL sd eq top f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
 have pay:(∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.wi2 x)<=budget:=by
  have mono:(∑x∈places t.W,t.wi2 x)<=(∑x∈places t.W,t.wi2_unit x):=by
   exact Finset.sum_le_sum fun x _=>t.wageMono x (by rw[eq];norm_num[uc2,uc2_unit])
  unfold budget zek
  simp only[eq,if_pos,show ¬(13:ℕ)=14 by decide,if_neg,if_false,Nat.cast_ofNat,
   show wlY 13=0 by norm_num[wlY],show uiI 13=2721/100 by norm_num[uiI],zero_mul,zero_add,add_zero] at v
  linarith only[v,mono]
 have bill:=t.qBt sd (Or.inl eq) gift budget valid (by unfold wqO;linarith only[hn])
  (by unfold wqO;linarith) width hht pay
 simpa only[eq,show (13:ℕ)≠14 by decide,Nat.cast_ofNat,false_and,if_false,add_zero,wqO] using bill
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open ucH.Push
theorem uCET (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ)
 (blo:b<=10400) (zm:z<=4900) (ub:u<=b) (pu:0<=u) (hh:0<=hG) (tl:170000<=t) (pn:0<=n) (pm:0<=m) (il:0<=i) (iu:i<=5000) (al:0<=a) (pJ:0<=J) (pl:0<=ℓ) (gl:0<=G)
 (lo:13<=e) (hi:e<=15) (ge:13< e->(e:ℝ)*(1048575+i)<=j)
 (jhi:j+1<=2*G+3*(4*(1048575+i)+t)+(1048575+i))
 (p13:e=13->32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432+156*gift)
 (p14:e=14->712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 1800*n) <
  797967*n+878625*v+318375*u+388125*hG+5887350*limit+224912921481+5175*gift)
 (p15:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
 (pay:let w:ℝ:=1048575+i
 let ht:ℝ:=4*w+t
 let q:ℝ:=ueJ e
 let η:ℝ:=ue3 e
 let width':ℝ:=(b-limit)+z
 let budget:ℝ:=(if e=13 then 17 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*Twin.we2 e*i+((if e=14 then ((-211/2):ℝ) else if e=13 then (-165/16) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 429/16 else if e=14 then 7071/100 else 40)*b+
  Twin.we2 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
   (12*(b:ℝ)+7*u+18*z+18*i+2*a+
    5*hG)-5*J)+
  wlY e*tags+(if e=14 then 319/10 else 37)*v+uiI e*m-(if e=14 then 62*J else if e=13 then (2721/100)*J else 0)+
  (if e=13 then (tags+
   n+u+z-τ) else 0)
 6*q*(ht+4*width'+η*(1476740-(ℓ:ℝ)-J))-3*q^2*(w+2*width')<=
  budget+(if e=14 then (j-14*w)/(500/2317) else 0)-(if e=13\/e=14 then uc2 e/8*(gift/20) else 0)+
  (if e=14/\gift≠0 then (2:ℝ)/25*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
  uhc e*G+
  ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
 interval_cases e
 ·specialize p13 rfl
  norm_num[uc2,ueJ,ue3,Twin.we2,wlY,uiI,uhc,max_def] at pay
  linarith only[pu,al,p13,gl,jhi,pay,pn,pm,pJ,pl]
 ·specialize p14 rfl
  have k:=ge (by decide)
  norm_num[uc2,ueJ,ue3,Twin.we2,wlY,uiI,uhc,max_def] at pay k
  by_cases zg:gift=0<;>simp [zg] at pay p14 <;>
   linarith only[pu,al,p14,k,gl,jhi,pay,il,tl,pn,pm,pJ,pl]
 ·have k:=ge (by decide)
  norm_num[uc2,ueJ,ue3,Twin.we2,wlY,uiI,uhc,max_def] at pay k
  linarith only[pu,al,p15,k,jhi,pay,il,tl,pn,pm,pJ,pl]
theorem uCEU (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ) (ne:e=15)
 (blo:b<=10400) (zm:z<=4900) (ub:u<=b) (pu:0<=u) (hh:0<=hG) (tl:170000<=t) (pn:0<=n) (pm:0<=m) (il:0<=i) (iu:i<=5000) (al:0<=a) (pJ:0<=J) (pl:0<=ℓ) (gl:0<=G)
 (lo:13<=e) (hi:e<=15) (ge:13< e->(e:ℝ)*(1048575+i)<=j)
 (jhi:j+1<=2*G+3*(4*(1048575+i)+t)+(1048575+i))
 (p15:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
 (pay:let w:ℝ:=1048575+i
 let ht:ℝ:=4*w+t
 let q:ℝ:=ueJ e
 let η:ℝ:=ue3 e
 let width':ℝ:=(b-limit)+z
 let budget:ℝ:=(if e=13 then 17 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*Twin.we2 e*i+((if e=14 then ((-211/2):ℝ) else if e=13 then (-165/16) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 429/16 else if e=14 then 7071/100 else 40)*b+
  Twin.we2 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
   (12*(b:ℝ)+7*u+18*z+18*i+2*a+
    5*hG)-5*J)+
  wlY e*tags+(if e=14 then 319/10 else 37)*v+uiI e*m-(if e=14 then 62*J else if e=13 then (2721/100)*J else 0)+
  (if e=13 then (tags+
   n+u+z-τ) else 0)
 6*q*(ht+4*width'+η*(1476740-(ℓ:ℝ)-J))-3*q^2*(w+2*width')<=
  budget+(if e=14 then (j-14*w)/(500/2317) else 0)-(if e=13\/e=14 then uc2 e/8*(gift/20) else 0)+
  (if e=14/\gift≠0 then (2:ℝ)/25*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
  uhc e*G+
  ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
 subst e
 have k:=ge (by decide)
 norm_num[uc2,ueJ,ue3,Twin.we2,wlY,uiI,uhc,max_def] at pay k
 linarith only[pu,al,p15,k,jhi,pay,il,tl,pn,pm,pJ,pl]
theorem uCEV (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ) (ne:e≠14)
 (blo:b<=10400) (zm:z<=4900) (ub:u<=b) (pu:0<=u) (hh:0<=hG) (tl:170000<=t) (pn:0<=n) (pm:0<=m) (il:0<=i) (iu:i<=5000) (al:0<=a) (pJ:0<=J) (pl:0<=ℓ) (gl:0<=G)
 (lo:13<=e) (hi:e<=15) (ge:13< e->(e:ℝ)*(1048575+i)<=j)
 (jhi:j+1<=2*G+3*(4*(1048575+i)+t)+(1048575+i))
 (p13:32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432+156*gift)
 (p15:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
 (pay:let w:ℝ:=1048575+i
 let ht:ℝ:=4*w+t
 let q:ℝ:=ueJ e
 let η:ℝ:=ue3 e
 let width':ℝ:=(b-limit)+z
 let budget:ℝ:=(if e=13 then 17 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*Twin.we2 e*i+((if e=14 then ((-211/2):ℝ) else if e=13 then (-165/16) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 429/16 else if e=14 then 7071/100 else 40)*b+
  Twin.we2 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
   (12*(b:ℝ)+7*u+18*z+18*i+2*a+
    5*hG)-5*J)+
  wlY e*tags+(if e=14 then 319/10 else 37)*v+uiI e*m-(if e=14 then 62*J else if e=13 then (2721/100)*J else 0)+
  (if e=13 then (tags+
   n+u+z-τ) else 0)
 6*q*(ht+4*width'+η*(1476740-(ℓ:ℝ)-J))-3*q^2*(w+2*width')<=
  budget+(if e=14 then (j-14*w)/(500/2317) else 0)-(if e=13\/e=14 then uc2 e/8*(gift/20) else 0)+
  (if e=14/\gift≠0 then (2:ℝ)/25*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
  uhc e*G+
  ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
 interval_cases e
 ·norm_num[uc2,ueJ,ue3,Twin.we2,wlY,uiI,uhc,max_def] at pay
  linarith only[pu,al,p13,gl,jhi,pay,pn,pm,pJ,pl]
 ·exact (ne rfl).elim
 ·have k:=ge (by decide)
  norm_num[uc2,ueJ,ue3,Twin.we2,wlY,uiI,uhc,max_def] at pay k
  linarith only[pu,al,p15,k,jhi,pay,il,tl,pn,pm,pJ,pl]
private theorem qMq (t n m v b u z i a J τ ℓ hG limit G j gift:ℝ)
 (gl:0<=G) (ge:14*(1048575+i)<=j)
 (jhi:j+1<=2*G+3*(4*(1048575+i)+t)+(1048575+i))
 (p14:1400715*t+1394316*m+5223150*b+1802700*z+1218420*i+3543660*J+7737660*ℓ+(if gift=0 then 0 else 3600*n)<
  1643184*n+1653300*v+570600*u+819000*hG+11774700*limit+42525*τ+561600*a+430007624262+10350*gift)
 (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=ueJ 14
  let η:ℝ:=ue3 14
  let width':ℝ:=b-limit+z
  6*q*(ht+4*width'+η*(1476740-ℓ-J))-3*q^2*(w+2*width')<=
   zeL t n m v b u z i a J τ hG+(j-14*w)/(500/2317)-uc2 14/8*(gift/20)+
   (if gift=0 then 0 else (2:ℝ)/25*n)-(29-3*(η+3)^2)*(2097152-n-m)-
   uhc 14*G+(14*ht+4*j-4*14*w)+70+G/100000):False:=by
 by_cases h:gift=0 <;>
  norm_num[h,zeL,ueJ,ue3,uhc,uc2] at pay p14 <;>
  linarith only[gl,ge,jhi,pay,p14]
private theorem qMq77 (t n m v b u z i a J ℓ hG limit G j:ℝ)
 (gl:0<=G)
 (jhi:j+1<=2*G+3*(4*(1048575+i)+t)+(1048575+i))
 (p14:66005*t+65087*m+306375*b+133900*z+91990*i+189870*J+429870*ℓ <
  103663*n+86750*v+22250*u+28500*a+38750*hG+654150*limit+21058138359)
 (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=ueJ 14
  let η:ℝ:=ue3 14
  let width':ℝ:=b-limit+z
  6*q*(ht+4*width'+η*(1476740-ℓ-J))-3*q^2*(w+2*width')<=
   budget77 t n m v b u z i a J hG+(j-14*w)/(500/2317)-(29-3*(η+3)^2)*(2097152-n-m)-
   uhc 14*G+(14*ht+4*j-4*14*w)+70+G/100000):False:=by
 norm_num [budget77,ueJ,ue3,uhc] at pay
 linarith only [gl,jhi,pay,p14]
private theorem qPd (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ)
 (gl:0<=G)
 (jhi:j+1<=2*G+3*(4*(1048575+i)+t)+(1048575+i))
 (p13:30000*t+5391*n+36843*m+32625*b+10425*z+15600*i+29628*J+1200*tags+98280*ℓ < 34800*v+28800*u+1200*τ+16200*hG+151200*limit+14400*a+9219742032+156*gift)
 (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=ueJ 13
  let η:ℝ:=ue3 13
  let width':ℝ:=b-limit+z
  6*q*(ht+4*width'+η*(1476740-ℓ-J))-3*q^2*(w+2*width')<=
   zek t n m v b u z i a J τ tags hG-uc2 13/8*(gift/20)-
   (29-3*(η+3)^2)*(2097152-n-m)-uhc 13*G+(13*ht+4*j-4*13*w)+70+G/100000):False:=by
 norm_num[zek,ueJ,ue3,uhc,uc2] at pay
 linarith only[gl,jhi,pay,p13]
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
def VCk (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
def xmX (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
 (32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432+156*gift)/\
 (712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 1800*n) <
  797967*n+878625*v+318375*u+388125*hG+5887350*limit+224912921481+5175*gift)/\
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
def u9b (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
 (32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432+156*gift)/\
 (712170*t+720783*m+912375*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 1800*n) <
  797967*n+878625*v+318375*u+388125*hG+2602350*limit+224912921481+5175*gift)/\
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
def wqS (t n m v b u z i a J τ ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
 1400715*t+1394316*m+5223150*b+1802700*z+1218420*i+3543660*J+7737660*ℓ+(if gift=0 then 0 else 3600*n)<
  1643184*n+1653300*v+570600*u+819000*hG+11774700*limit+42525*τ+561600*a+430007624262+10350*gift
def zxf (t n m v b u z i a J τ ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
 1400715*t+1394316*m+1938150*b+1802700*z+1218420*i+3543660*J+7737660*ℓ+(if gift=0 then 0 else 3600*n)<
  1643184*n+1653300*v+570600*u+819000*hG+5204700*limit+42525*τ+561600*a+430007624262+10350*gift
def woP (t n m v b u z i a J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
 30000*t+5391*n+36843*m+32625*b+10425*z+15600*i+29628*J+1200*tags+98280*ℓ < 34800*v+28800*u+1200*τ+16200*hG+151200*limit+14400*a+9219742032+156*gift
def Vzr (e t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
 (e=13->(32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432+156*gift))/\
 (e=14->(712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 1800*n) <
  797967*n+878625*v+318375*u+388125*hG+5887350*limit+224912921481+5175*gift))/\
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
def billV77 (t n m v b u z i a J ℓ hG limit:ℕ):Prop:=
 66005*t+65087*m+306375*b+133900*z+91990*i+189870*J+429870*ℓ <
  103663*n+86750*v+22250*u+28500*a+38750*hG+654150*limit+21058138359
def zbO (t n m v b u z i a J τ tags ℓ hG limit k:ℕ):Prop:=
 ((32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432)\/woP t n m v b u z i a J τ tags ℓ hG limit)/\
 ((712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ <
  797967*n+878625*v+318375*u+388125*hG+5887350*k+224912921481)\/billV77 t n m v b u z i a J ℓ hG k)/\
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569)
end
section
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix limit ℓ:ℕ} {a A:BiPoly L}
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
open Twin (we2)
set_option maxHeartbeats 2000000
variable (t:Survey D T ix (r.natDegree-limit) dL a A)
include NL in
theorem uDbR {gift:ℕ} (eq:t.tier.e=15) (paid:t.zgL ℓ ((gift:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (top:t.tier.e=13->μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (gate:VCk (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (ucL D T)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
 have w:r.natDegree-limit+T.natDegree<=10400:=by have mix:=fund.mix;clear * - mix;omega
 have h:H₀<=4582500:=by have ht:=fund.joint;clear * - ht;omega
 have pay:=t.uAgy NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w h j
 rw[Nat.cast_sub db] at pay
 push_cast at pay
 simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
 have p15:=gate
 apply uCEU (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
  (ucL D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
  (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e eq
  _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
  (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ pay
 ·have bd:=fund.blo
  exact_mod_cast (show r.natDegree<=10400 by clear * - bd;omega)
 ·have zd:=fund.zlo
  exact_mod_cast (show T.natDegree<=4900 by clear * - zd;omega)
 ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
 ·exact_mod_cast fund.tlo
 ·exact_mod_cast fund.ilo.trans (by decide:4800<=5000)
 ·intro he;exact_mod_cast t.tier.lower he
 ·exact_mod_cast t.tier.le
 exact_mod_cast p15
include NL in
theorem zTs {gift:ℕ} (paid:t.zgL ℓ ((gift:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (top:t.tier.e=13->μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (gate:Vzr t.tier.e (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (ucL D T)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
 have w:r.natDegree-limit+T.natDegree<=10400:=by have mix:=fund.mix;clear * - mix;omega
 have h:H₀<=4582500:=by have ht:=fund.joint;clear * - ht;omega
 have pay:=t.uAgy NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w h j
 rw[Nat.cast_sub db] at pay
 push_cast at pay
 simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
 obtain ⟨p13,p14,p15⟩:=gate
 apply uCET (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
  (ucL D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
  (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e
  _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
  (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ _ pay
 ·have bd:=fund.blo
  exact_mod_cast (show r.natDegree<=10400 by clear * - bd;omega)
 ·have zd:=fund.zlo
  exact_mod_cast (show T.natDegree<=4900 by clear * - zd;omega)
 ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
 ·exact_mod_cast fund.tlo
 ·exact_mod_cast fund.ilo.trans (by decide:4800<=5000)
 ·intro he;exact_mod_cast t.tier.lower he
 ·exact_mod_cast t.tier.le
 ·intro hh;exact_mod_cast p13 hh
 ·intro hh;specialize p14 hh
  by_cases zg:gift=0<;>simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at p14 ⊢<;>exact_mod_cast p14
 exact_mod_cast p15
include NL in
theorem uAl7 {gift:ℕ} (paid:t.zgL ℓ ((gift:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (top:t.tier.e=13->μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (gate:xmX (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (ucL D T)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
 exact t.zTs NL paid sd top f fc tp jet nodes rn un ur rt cp d H M aux fund j db
  ⟨fun _=>gate.1,fun _=>gate.2.1,gate.2.2⟩
include NL in
theorem zUx77 (e:t.tier.e=14) (paid:t.zgL ℓ ((0:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (gate:billV77 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
  ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit):False:=by
 have w:r.natDegree-limit+T.natDegree<=10400:=by have h:=fund.mix;clear * - h;omega
 have h:H₀<=4582500:=by have ht:=fund.joint;clear * - ht;omega
 have pay:=t.qQr77 NL sd e _ paid f fc tp jet nodes rn un ur rt cp d H M aux w h j
 rw[Nat.cast_sub db] at pay
 push_cast at pay
 norm_num only[e,Nat.cast_ofNat,zero_div,mul_zero,sub_zero,ne_eq,not_true_eq_false,and_false,if_false,add_zero] at pay
 apply qMq77 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
  (ucL D T) ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J (Nat.cast_nonneg _) _ _ (by
   dsimp only
   rw [show (4:ℝ)*14=56 by norm_num]
   exact pay)
 ·exact_mod_cast t.tier.le
 ·unfold billV77 at gate
  exact_mod_cast gate
include NL in
theorem zUx {gift:ℕ} (e:t.tier.e=14) (paid:t.zgL ℓ ((gift:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (gate:wqS (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
  (denominator (D.gj 2)).natDegree ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
 have w:r.natDegree-limit+T.natDegree<=10400:=by have mix:=fund.mix;clear * - mix;omega
 have h:H₀<=4582500:=by have ht:=fund.joint;clear * - ht;omega
 have pay:=t.qQr NL sd e _ paid f fc tp jet nodes rn un ur rt cp d H M aux w h j
 rw[Nat.cast_sub db] at pay
 push_cast at pay
 simp only[e,true_and,ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
 apply qMq (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
  (ucL D T) (denominator (D.gj 2)).natDegree ℓ
  (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift
  (Nat.cast_nonneg _) _ _ _ _
 ·have lo:=t.tier.lower (by omega)
  rw[e] at lo
  exact_mod_cast lo
 ·exact_mod_cast t.tier.le
 ·unfold wqS at gate
  by_cases zg:gift=0 <;>simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at gate ⊢ <;>exact_mod_cast gate
 have cond:((if (gift:ℝ)≠0 then (2:ℝ)/25*D.n0 else 0))=
  (if (gift:ℝ)=0 then 0 else (2:ℝ)/25*D.n0):=by
  by_cases h:(gift:ℝ)=0
  ·rw[if_neg (not_not_intro h),if_pos h]
  ·rw[if_pos h,if_neg h]
 rw[cond] at pay
 exact pay
include NL in
theorem qLi {gift:ℕ} (e:t.tier.e=13) (top:μ (D.gj 2)∣A.coeff 13) (paid:t.zgL ℓ ((gift:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (gate:woP (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
 have w:r.natDegree-limit+T.natDegree<=10400:=by have mix:=fund.mix;clear * - mix;omega
 have h:H₀<=4582500:=by have ht:=fund.joint;clear * - ht;omega
 have pay:=t.qHT NL sd e top _ paid f fc tp jet nodes rn un ur rt cp d H M aux w h j
 rw[Nat.cast_sub db] at pay
 push_cast at pay
 apply qPd (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
  (ucL D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
  (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift (Nat.cast_nonneg _) _ _ pay
 ·exact_mod_cast t.tier.le
 unfold woP at gate
 exact_mod_cast gate
private theorem zOd (u v n:ℕ) (h:u<v):
 u+(if (0:ℕ)=0 then 0 else 1800*n)<v+5175*0:=by
 simpa only [if_true,Nat.mul_zero,Nat.add_zero] using h
include NL in
theorem qFk (sd:wkH D T r U ℓ t.P t.Q)
 (top:t.tier.e=13->μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (k:ℕ) (lk:limit<=k) (kr:k<=r.natDegree)
 (short:t.tier.e=14->∀i,(t.Q i).natDegree<=r.natDegree-k+T.natDegree)
 (gate:zbO (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit k):False:=by
 obtain ⟨g13,g14,g15⟩:=gate
 let r₀:=if t.tier.e=14 then k else limit
 have paid:t.zgL ℓ (((0:ℕ):ℝ)/20):=.inl (by norm_num)
 have rk:r₀<=r.natDegree:=by unfold r₀;split<;>omega
 have qd(i:↥t.labels):(t.Q i).natDegree<=r.natDegree-r₀+T.natDegree:=by
  unfold r₀
  split_ifs with he
  ·exact short he i
  exact t.qd i
 let t':Survey D T ix (r.natDegree-r₀) dL a A:={t with qd:=qd}
 have x13:t.tier.e=13->(32800*(cost D)+8591*D.n0+40043*D.n1+27825*r.natDegree+3225*T.natDegree+14400*ix+27628*(ucL D T)+1200*(tags47 D).card+98280*ℓ <
  39200*D.n3+31600*U.natDegree+1200*(denominator (D.gj 2)).natDegree+18200*(EuclideanDomain.gcd T (D.gj 0)).natDegree+151200*limit+10058608432):=by
  intro he
  rcases g13 with v|v
  ·exact v
  exact (t.qLi (gift:=0) NL he (top he) paid sd f fc tp jet nodes rn un ur rt cp d H M aux fund j (lk.trans kr) v).elim
 have x14:t.tier.e=14->(712170*(cost D)+720783*D.n1+2554875*r.natDegree+901350*T.natDegree+524160*ix+1748205*(ucL D T)+3868830*ℓ <
  797967*D.n0+878625*D.n3+318375*U.natDegree+388125*(EuclideanDomain.gcd T (D.gj 0)).natDegree+5887350*k+224912921481):=by
  intro he
  rcases g14 with v|v
  ·exact v
  have eq:r₀=k:=by simp[r₀,he]
  rw[<-eq] at v
  exact (t'.zUx77 NL he (.inl (by norm_num)) sd f fc tp jet nodes rn un ur rt cp d H M aux fund j rk v).elim
 apply t'.zTs (gift:=0) NL paid sd top f fc tp jet nodes rn un ur rt cp d H M aux fund j rk
 refine ⟨?_,?_,?_⟩
 ·change t.tier.e=13->_
  intro he
  simpa only[show r₀=limit by unfold r₀;split<;>omega,mul_zero,add_zero] using x13 he
 ·change t.tier.e=14->_
  intro he
  have eq:r₀=k:=if_pos he
  rw[eq]
  exact zOd _ _ _ (x14 he)
 have hl:limit<=r₀:=by unfold r₀;split<;>omega
 clear*-hl g15
 omega
include NL in
theorem uDbS {gift:ℕ} (paid:t.zgL ℓ ((gift:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (top:t.tier.e=13->μ (D.gj 2)∣A.coeff 13)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (half:t.tier.e=14->∀i,2*(t.Q i).natDegree<=r.natDegree+2*T.natDegree)
 (gate:u9b (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (ucL D T)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
 let k:=if t.tier.e=14 then max limit (r.natDegree-r.natDegree/2) else limit
 have lk:limit<=k:=by dsimp only[k];split_ifs<;>omega
 have kr:k<=r.natDegree:=by dsimp only[k];split_ifs<;>omega
 have qd (i:↥t.labels):(t.Q i).natDegree<=r.natDegree-k+T.natDegree:=by
  have old:=t.qd i
  dsimp only[k]
  split_ifs with h
  ·have short:=half h i;omega
  exact old
 let t':Survey D T ix (r.natDegree-k) dL a A:={t with qd:=qd}
 obtain ⟨a13,a14,a15⟩:=gate
 by_cases h:t.tier.e=14
 ·apply t'.uAl7 NL paid sd top f fc tp jet nodes rn un ur rt cp d H M aux fund j kr
  have w:r.natDegree<=2*k:=by dsimp only[k];rw[if_pos h];omega
  exact ⟨by omega,by omega,by omega⟩
 have w:r.natDegree-limit+T.natDegree<=10400:=by have mix:=fund.mix;clear * - mix;omega
 have height:H₀<=4582500:=by have ht:=fund.joint;clear * - ht;omega
 have pay:=t.uAgy NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w height j
 rw[Nat.cast_sub db] at pay
 push_cast at pay
 simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
 have okay:¬t.tier.e=14:=h
 apply uCEV (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
  (ucL D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
  (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e okay
  _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
  (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ pay
 ·have bd:=fund.blo
  exact_mod_cast (show r.natDegree<=10400 by clear * - bd;omega)
 ·have zd:=fund.zlo
  exact_mod_cast (show T.natDegree<=4900 by clear * - zd;omega)
 ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
 ·exact_mod_cast fund.tlo
 ·exact_mod_cast fund.ilo.trans (by decide:4800<=5000)
 ·intro he;exact_mod_cast t.tier.lower he
 ·exact_mod_cast t.tier.le
 ·exact_mod_cast a13
 exact_mod_cast a15
include NL in
theorem jT7 {gift:ℕ} (e:t.tier.e=14) (paid:t.zgL ℓ ((gift:ℝ)/20)) (sd:wkH D T r U ℓ t.P t.Q)
 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
 (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
 (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
 (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (fund:uol (cost D) r.natDegree T.natDegree ix)
 (j:ℓ+ucL D T<=1476740)
 (db:limit<=r.natDegree)
 (half:t.tier.e=14->∀i,2*(t.Q i).natDegree<=r.natDegree+2*T.natDegree)
 (gate:zxf (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
  (denominator (D.gj 2)).natDegree ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
 let k:=max limit (r.natDegree-r.natDegree/2)
 have lk:limit<=k:=le_max_left _ _
 have kr:k<=r.natDegree:=max_le db (Nat.sub_le _ _)
 have qd (i:↥t.labels):(t.Q i).natDegree<=r.natDegree-k+T.natDegree:=by
  have old:=t.qd i
  have h:=half e i
  unfold k
  omega
 let t':Survey D T ix (r.natDegree-k) dL a A:={t with qd:=qd}
 apply t'.zUx NL e paid sd f fc tp jet nodes rn un ur rt cp d H M aux fund j kr
 have w:r.natDegree<=2*k:=by dsimp only[k];omega
 unfold zxf at gate
 unfold wqS
 omega
end Survey
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSolve60
section UnitPlainBase60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 350000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
theorem uDHz {a b c p q w:ℕ} (lo:5242875<=w+1)
 (ea:a<=c) (eb:b<=c+2*1048575) (ec:c=w+1-5242875)
 (ep:p<=w-2*1048575) (eq:q<=w-4*1048575):
 (a+4*0+5242874<=w)/\(b+2*0+2+5242874<=2097152+w)/\
 (p+2*1048575+0<=w)/\(q+4*1048575+3*0<=w)/\
 (p+2*(1048575+0)+a+4*(1048575+0)+1048575<=2*w+1)/\
 q+4*(1048575+0)+a+4*(1048575+0)+1048575+0<=2*w+1:=by omega
theorem VXi (D:ubN):uj3 D 0/\uro D 0:=by
 have h (j:Fin 3):(Mi D j).natDegree=2*(D.Pj j).natDegree:=by
  rw[Mi,natDegree_comp,natDegree_pow,natDegree_X,mul_one,mul_comm]
 have p:(Mi D 1).natDegree<=D.W_F-2*1048575:=by
  rw[h]
  exact D.ulA 1
 have q:(Mi D 2).natDegree<=D.W_F-4*1048575:=by
  rw[h]
  exact D.ulA 2
 obtain ⟨a,b,c,d,e,f⟩:=uDHz (a:=(D.gj 2).natDegree) (c:=cost D)
  (b:=(D.gj 1).natDegree) D.hWF_lo (degABC D).1 (degABC D).2.1 rfl p q
 have sl:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 exact ⟨⟨a,b,c,d,Or.inl rfl⟩,e,by rw[sl];exact f⟩
theorem uAnE (D:ubN):uh7 D 1/\wsq D 1:=by
 refine ⟨⟨one_ne_zero,?_,by simp⟩,?_⟩
 ·refine ⟨by simp,by simp,D.gj 2,D.gj 1,?_⟩
  simp
 exact ⟨D.gj 2,D.gj 1,Mi D 1,Mi D 2,1,1,by simp[isCoprime_one_left]⟩
theorem u9D (D:ubN):ucL D 1=0:=by
 have:=ulf D (t:=1) one_ne_zero
 simpa using this
variable {P:K-> K[X]} {U:Finset K}
include N in
theorem uAl5 {p:K[X]}
 (graph:D.f0.eval p=D.f1.eval p*p.derivative/\D.f1.eval p≠0):
 E(φ p) D.f0=E(φ p) D.f1*d.d1 (φ p)/\E(φ p) D.f1≠0:=by
 have e (A:BiPoly K):E(φ p) A=φ (A.eval p):=eval₂_hom φ p
 rw[e,e,graph.1,map_mul,N.map1,hasseDeriv_one]
 exact ⟨rfl,(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr graph.2⟩
theorem uBV3 (D:ubN) (p:K[X]) (pd:p.natDegree<=1048575):
 (weI D p 1).natDegree<=4*1048575+cost D:=by
 obtain ⟨a,b,c⟩:=degABC D
 rw[show wY=1048575 from rfl] at b c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=p^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=p^2)
 rw[natDegree_pow] at m1 m2
 simp only[weI,one_pow,mul_one]
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainBase60
section UnitPlainRecover60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
variable {I₀ I₁ J₀ J₁:Type}
include N NL in
theorem xVk (D:ubN) (tag:K->RatK)
 (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)/\E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
 (A:K->K[X]) (ad:∀y∈U,(A y).natDegree<=1048575) (ae:∀y∈U,φ (A y)=tag y)
 (δ:ℕ) (h' f':BiPoly L)
 (view:
  let a:=mapRingHom (algebraMap K L)
  View (1048575+0) (4*1048575+cost D+δ)
   (D.f1.map a) (D.f0.map a) h' f')
 (bw:(1:K[X]).natDegree<=1048575+0)
 (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (S₀ T:ℕ) (st:4*T<=S₀)
 (offer:FB5 (cost D) (1:K[X]).natDegree
  (1:K[X]).natDegree 0 δ S₀ T (F.cost+R.cost) 0)
 (ok:
  ∀y∈U,FiH F R D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
   (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T):
 ∃ V:Finset RatK,V⊆U.image tag/\(U.image tag).card<=V.card/\
  ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
 obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=offer
 let m:K[X]:=1
 have md:m.natDegree<=(1:K[X]).natDegree:=le_rfl
 have tt (y:K) (hy:y∈U):Nonempty (Travel51 d D.f1 D.f0 1 m 1 (tag y)
  ((1:K[X]).natDegree+(1:K[X]).natDegree)
  (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0)
  (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+(4*1048575+cost D+4*(1:K[X]).natDegree))
  (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+3*(4*1048575+cost D+4*(1:K[X]).natDegree)-2)):=by
  have eq:φ (A y)=φ 1*tag y:=by rw[map_one,one_mul,ae y hy]
  simp only[natDegree_one,add_zero,mul_zero]
  exact travel N (u2T D) (A y) 1 1 m (weI D (A y) 1) _ (dy y hy).1 eq
   (by simpa only [map_one,one_pow,one_mul] using (qiK D _ _ _ eq).1) one_ne_zero (one_dvd _) 0 1048575
   (4*1048575+cost D) natDegree_one.le (ad _ hy) (by simpa using ad y hy)
   (by simp[m]) (uBV3 D _ (ad _ hy))
 let ι:=algebraMap K L
 let a:=mapRingHom ι
 have span:Span Q (1048575+0) (4*1048575+cost D)
  (1:K[X]).natDegree (1:K[X]).natDegree δ:=
  ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
 have tn:a (1:K[X])≠0:=Polynomial.map_ne_zero (one_ne_zero:(1:K[X])≠0)
 obtain ⟨W,wd,valid⟩:=(uBEl NL span view F R (1:K[X]) m).add (Layout.Fyi Q tn mm ce mc (pc.trans (by decide)))
 have td:(a (1:K[X])).natDegree=(1:K[X]).natDegree:=natDegree_map ι
 rw[td] at wd
 let V:Submodule K (Q.space K):=Q.projSub W
 have le:finrank L W<=finrank K V:=Q.uBCM W
 rw[Layout.dim] at wd
 have rank:11*k< finrank K V:=by omega
 refine uCSA N D tag Q m V U dy many kp ?_ rank ce mc pc
 intro _ y hy
 obtain ⟨tr⟩:=tt y hy
 have trav:Travel51 d D.f1 D.f0 (1:K[X]) m (1:K[X]) (tag y) Q.D Q.ws Q.R Q.W:=
  ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
   by rw[dd,rr,ws];exact tr.ed.trans (by omega),
   by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
 have dy:u7E D.f1 D.f0 (tag y) dL:=by
  unfold u7E
  rw[<-urU,<-urU,<-(uAA6 N NL _).1,<-map_mul]
  exact congrArg (liftRat K L) ((dy y hy).1)
 have plan:=ok y hy
 rw[<-dd] at plan
 exact pay44 N NL span view F R kp (one_ne_zero:(1:K[X])≠0) rfl trav (md.trans bw) (one_ne_zero:(1:K[X])≠0) (one_ne_zero:(1:K[X])≠0) rfl dy st
  (cut:=0) (by rw[dd];simp) p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
include N NL in
theorem uCrV (D:ubN) (tag:K->RatK)
 (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)/\E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
 (A:K->K[X]) (ad:∀y∈U,(A y).natDegree<=1048575) (ae:∀y∈U,φ (A y)=tag y)
 (δ:ℕ) (de:δ<=4*0+2) (h' f':BiPoly L)
 (view:
  let a:=mapRingHom (algebraMap K L)
  View (1048575+0) (4*1048575+cost D+δ)
   (D.f1.map a) (D.f0.map a) h' f')
 (bw:(1:K[X]).natDegree<=1048575+0)
 (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (E₀ S₀ T Debt:ℕ)
 (funds:uol (cost D) (1:K[X]).natDegree (1:K[X]).natDegree 0)
 (e:E₀+3*1476740=4*1048575+cost D+65920)
 (s:64449200+8*E₀<=S₀+Debt) (sd:Debt<=130700)
 (tr:7251860+2*E₀+Debt<=T+237000) (tmax:T<=12000000)
 (tight:13631475+4*(1:K[X]).natDegree+17*(1:K[X]).natDegree+0+3*cost D+3*δ<=2*T)
 (tax:uol.jPx (cost D) (1:K[X]).natDegree (1:K[X]).natDegree
  0 δ S₀ T E₀ 0 (P₀.cost+R₀.cost) (P₁.cost+R₁.cost))
 (pay₀:
  ∀y∈U,FiH P₀ R₀ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
   (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T)
 (pay₁:
  ∀y∈U,FiH P₁ R₁ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
   (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree (S₀+T-(7251860+2*E₀)) T):
 ∃ V:Finset RatK,V⊆U.image tag/\(U.image tag).card<=V.card/\
  ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
 rcases funds.offers de e s sd tr tight tax with a|b
 ·exact xVk N NL D tag U dy many A ad ae δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
 ·exact xVk N NL D tag U dy many A ad ae δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K-> K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" =>(fun y:K=>φ (P y))
theorem uBOz (inj:Set.InjOn P U):Set.InjOn τ U:=
 fun _ hu _ hv e=>inj hu hv (IsFractionRing.injective K[X] RatK e)
theorem uBAO (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981<=(uff D (P y) 1 1).card+(ℓ+2241)):
 udI D U P (fun _=>1) 1 1 1 1 0 (zce D ℓ 1):=by
 rw[zce,u9D,add_zero,add_comm 2241]
 exact udI.scalar inj deg graph fits
include N NL in
theorem FiE
 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981<=(uff D (P y) 1 1).card+(ℓ+2241))
 (many:59000000000<=U.card)
 (ok:wwI s 1 1 1 0 0 ℓ):
 ∃ V:Finset RatK,V⊆U.image τ/\73000000<=V.card/\
  ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
 have dy (y:K) (hy:y∈U):=uAl5 N (graph y hy)
 have eq (y:K) (_:y∈U):φ (P y)=φ ((1:K[X])*1)*τ y:=by simp
 have a:=uBAO inj deg graph fits
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,c₀,f⟩:=uAuy NL N a ct s cap (fun _ _=>isCoprime_one_left) τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=Fnh NL N a (.inl rfl) ct ne τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨W,Z₀,width,sw,nw,tr,zmax,hw,band,pay⟩:=uD1o a ok f top de many
 have m:(W.image τ).card=W.card:=Finset.card_image_of_injOn
  ((uBOz inj).mono (show (↑W:Set K)⊆↑U from sw))
 obtain ⟨e₀,e₁,dl,_⟩:=u6j a ok hw
 have tax:=jJu a ok tr hw band de c₀ c₁
 have time:7251860+2*wlM D+(zhO D ℓ 1 1 1+width)<=Z₀+237000:=by
  have tm:=And.intro ok.capMass ok.time
  clear*-tm tr e₀ hw band
  unfold zhO
  unfold wxq at tr band
  omega
 have d₀:=fun (y:K) (hy:y∈W)=>uBi9 a ok f top de (sw hy) (by omega) hw (pay y hy)
 obtain ⟨V,sv,nv,result⟩:=uCrV N NL D τ W (fun y hy=>dy y (sw hy))
  (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) P (fun j hj=>deg _ (sw hj)) (fun _ _=>rfl)
  δ de h' f' view (by simp) (F false) (F true) (R false) (R true)
  (wlM D) (uxd D ℓ 1 1 1 0 width) Z₀ (zhO D ℓ 1 1 1+width)
  ok.funds e₀ ((Nat.le_add_right _ (6*0)).trans_eq e₁.symm) dl time zmax (by
   have tm:=And.intro ok.capMass ok.time
   clear*-tm tr e₀ de
   unfold wxq at tr
   rw[natDegree_one] at tr tm ⊢
   omega) tax
  (fun y hy=>by simpa only [one_mul,Bool.false_eq_true,ite_false] using d₀ y hy false)
  (fun y hy=>by simpa only [one_mul,ite_true,Nat.mul_zero,Nat.add_zero] using d₀ y hy true)
 have sz:73000000<=V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainRecover60
section UnitPlainPrice60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K-> K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" =>(fun y:K=>φ (P y))
theorem uAnD (D:ubN):(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
 have h:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa using h
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
variable {ℓ:ℕ} {s:ubh D}
theorem uAi4 (D:ubN):∀i:I,D.k i=1->(1:K[X]).eval (BinaryIRSProfile.domain i)=0->
 Nonempty (wlA D 1 (X-C (BinaryIRSProfile.domain i))):=by simp
def UnitBills (t n m v d s loss ℓ:ℕ):Prop:=
 let g:=160*loss-(160*ℓ+6*n)
 30000*t+5511*n+36843*m+1200*s+98280*loss <
  34800*v+1200*d+9219742032+180*g/\
 72*(66005*t+65087*m+429870*loss)+27000*n <
  72*(103663*n+86750*v+21058138359)+43875*g/\
 4*(712170*t+720783*m+3868830*loss)+27000*n <
  4*(797967*n+878625*v+224912921481)+23625*g/\
 8393997*t+10986960*m+34312320*loss <
  3013040*n+12400000*v+2839899439569
theorem unitGates (t n m v d s loss ℓ:ℕ) (h:ℤ)
 (ub:loss<=n) (cap:11*(v:ℤ)<=7*t-2097166+8*((n:ℤ)+m)) (deg:d<=t)
 (re:1000000*(t:ℤ)+2457319*n+1228544*m-1085106*v-63156*d+50796*((s:ℤ)-v)<301158345376)
 (sh:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (cut:loss=0\/4*loss+t<=318221+2*v)
 (pos:0<=h) (gl:2*(loss:ℤ)<=n+h) (subloss:4*(ℓ:ℤ)+h<=n+300)
 (bad66:((if ((n:ℤ)+m+v)<=7707/\(n:ℤ)-h<=132 then 4400000000000 else 4300000000000):ℤ)+1600000000*h<=349208128000000-1100000000*t-1450000000*n-
  1420000000*m+1329750000*v+17000000*((n:ℤ)+m+v)):
 UnitBills t n m v d s loss ℓ:=by
 unfold UnitBills
 intro g
 have actual:160*(loss:ℤ)<=g+46*n-40*h+12000:=by clear*-subloss g;unfold g;omega
 have bad:4300000000000+1600000000*h<=349208128000000-1100000000*t-1433000000*n-1403000000*m+1346750000*v:=by
  clear*-bad66
  split_ifs at bad66<;>omega
 have gate:=uDKE t n m v d s loss h g (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (by exact_mod_cast ub) (by clear*-cap;omega) (by exact_mod_cast deg)
  re (by exact_mod_cast sh) (by exact_mod_cast cut) pos gl (Int.natCast_nonneg _) actual bad
 have bill:=unitGate42 t n m v d s loss h g (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (by exact_mod_cast ub) (by clear*-cap;omega) (by exact_mod_cast deg)
  re (by exact_mod_cast sh) (by exact_mod_cast cut) pos gl (Int.natCast_nonneg _) actual bad
 obtain ⟨p13,p14,p15⟩:=gate
 exact ⟨by exact_mod_cast p13,by exact_mod_cast p14,by exact_mod_cast bill,by exact_mod_cast p15⟩
theorem utq (ct:ChartNative47 D) (input:ui1 s) (le:ℓ<=D.n0)
 (half:2*ℓ<=D.n0+2) (quarter:4*ℓ<=D.n0+300) {loss:ℕ} (small:loss<=u0P D)
 (δ:ℤ) (pos:0<=δ) (gl:2*(loss:ℤ)<=(D.n0:ℤ)+δ)
 (subloss:4*(ℓ:ℤ)+δ<=D.n0+300)
 (bad66:((if ((D.n0:ℤ)+D.n1+D.n3)<=7707/\(D.n0:ℤ)-δ<=132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ<=349208128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
  1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):
 wwI s 1 1 1 0 0 ℓ/\(uu9 (cost D) (318221+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0)/\
 UnitBills (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss ℓ:=by
 have qoO:=input.qoO
 have high:=input.xmg
 obtain ⟨f,fc,_,_,_,_,tail⟩:=input
 obtain ⟨H,M⟩:=VXi D
 obtain ⟨tp,jet⟩:=uAnE D
 have width:=uA95 (r:=1) (U:=1) f fc tp jet ct (uAi4 D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
   (by simp) H M
 have wide:10*(D.n3:ℤ)+(off s).card<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have cap:11*(D.n3:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have lo:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at lo ⊢;omega
 have dg:((denominator (D.gj 2)).natDegree:ℤ)<=cost D:=by
  have e:=LinearJet.Pencil.u7o (D:=D) (T₀:=1) (by simp)
  have:=(degABC D).1
  omega
 obtain ⟨sh,tail⟩:=tail
 rw[<-nc] at tail
 have bad:4300000000000+1600000000*δ<=349208128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
  1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear*-bad66
  split_ifs at bad66<;>omega
 have base:4300000000000<=349208128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
  1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear*-bad pos
  omega
 have cash:=uDz4 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (off s).card (by clear*-qoO;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast le) cap wide (by exact_mod_cast half) (by exact_mod_cast quarter) (Int.natCast_nonneg _) (by clear*-tail;omega) dg base
 have blend:=uDKC (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss (off s).card
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (uAe6 D))) cap wide (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-tail;omega) dg δ pos gl bad
 have splitLoss:loss=0\/4*loss+cost D<=318221+2*D.n3:=by
  have h:=uCHw D
  unfold cost
  rw[show wY=1048575 from rfl] at h ⊢
  clear*-h small
  omega
 have gate:=unitGates (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss ℓ δ
  (small.trans (uAe6 D)) cap (by exact_mod_cast dg) (by clear * - tail;omega)
  (by clear * - sh;omega) splitLoss pos gl subloss bad66
 obtain ⟨tlo,thi,res,lim,time⟩:=cash
 refine ⟨⟨le,le_rfl,?_,?_,?_,?_,.inl rfl⟩,?_,?_⟩
 ·rw[natDegree_one]
  exact ⟨by clear*-tlo;omega,by exact_mod_cast thi,by decide,by decide,by decide,by decide,by clear * - thi;omega,by clear * - tlo;omega⟩
 ·rw[uAnD,natDegree_one,u9D]
  clear*-res
  omega
 ·rw[natDegree_one,u9D];exact_mod_cast lim
 ·rw[natDegree_one,u9D];exact_mod_cast time
 ·obtain ⟨j,price⟩:=u8O (cost D) (318221+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0 (by simpa only [mul_zero,add_zero,zero_add,sub_zero] using blend)
  exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast,Nat.cast_zero,Int.cast_zero,Int.cast_add,Nat.cast_add,Int.cast_mul,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using price⟩
 exact gate
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainPrice60
section UnitPlainClose60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K-> K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" =>(fun y:K=>φ (P y))
include N NL in
theorem uCC2 {loss:ℕ} (sloss:loss<=D.n0) (quarter:4*ℓ<=D.n0+300)
 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981<=(uff D (P y) 1 1).card+(ℓ+2241))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (strong:∀y∈U,1476740<=(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+ucL D 1)
 (many:59000000000<=U.card)
 (ok:wwI s 1 1 1 0 0 ℓ)
 (t:Twin s) (fc:t.C0.derivative=0)
 (pr:uu9 (cost D) (318221+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0):
 ∃ (V:Finset RatK) (A a:BiPoly K) (_:Recovered d D.f1 D.f0 A a 1300 V)
  (k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ)),
  wkH D 1 1 1 loss k.P k.Q/\k.zgL loss ((((160*loss-(160*ℓ+6*D.n0)):ℕ):ℝ) / 20):=by
 obtain ⟨V,sv,num,A,a,recov,ad,bd⟩:=FiE N NL ct cap inj deg graph fits many ok
 obtain ⟨T,ts,n,tracked⟩:=recov.clean
 have taginj:=uBOz inj
 obtain ⟨Y₀,ys,cy,ys'⟩:=labels taginj (ts.trans sv)
 have large:72000000<=Y₀.card:=by omega
 let R:=fun i:↥Y₀=>μ (P i)
 let S:=fun _:↥Y₀=>μ (1*1:K[X])
 let y:=fun i:↥Y₀=>ψ (R i)/ψ (S i)
 have sn (i:↥Y₀):S i=1:=by simp[S]
 have up (i:↥Y₀):
  y i=liftRat K L (φ (P i))/\
  V(y i) (a.map μ)≠0/\
  V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i)/\
  V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
  promote (p:=P i) (q:=1*1) N NL (by simp) (by simp) (uAl5 N (graph i (ys i.property))).1
   (tracked _ (ys' i i.property))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 have tu:=ok.funds.thi
 obtain ⟨c⟩:=xnO gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
  (show 1048575<=1048575+0 from le_rfl)
  (show cost D+2<=372002 from Nat.add_le_add_right tu 2)
 have qn (i:↥Y₀):S i≠0:=by rw[sn i];exact one_ne_zero
 have cp (i:↥Y₀):IsCoprime (R i) (S i):=by rw[sn i];exact isCoprime_one_right
 have pd (i:↥Y₀):(R i).natDegree<=1048575+0+(S i).natDegree:=
  ((natDegree_map_le (f:=ι)).trans (deg i (ys i.property))).trans (Nat.le_add_right _ _)
 have sep:Function.Injective y:=by
  intro i j e
  rw[(up i).1,(up j).1] at e
  exact Subtype.ext (taginj (ys i.property) (ys j.property) ((liftRat K L).injective e))
 have sh:=c.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 obtain ⟨H,M⟩:=VXi D
 obtain ⟨tp,jet⟩:=uAnE D
 have costs:=Xc0 (r:=1) (U:=1) ct cap t fc tp jet (uAi4 D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
   (by simp) H M
 have gr:=uBAO inj deg graph fits
 obtain ⟨h,_⟩:=uAzN (limit:=0) (credit:=cost D) (fee:=318221+2*D.n3) (ℓ:=loss) NL gr ct s cap (fun _ _=>isCoprime_one_left)
  (fun _ _=>le_rfl) ys large (fun j hj=>by
   rw[one_mul]
   obtain ⟨A,sz,gap,inc⟩:=(mass j (ys hj)).2
   have paid:=uAz5 D A sz cap gap
   have part:(∑i∈A,uma D i)<=∑i∈uff D (P j) 1 1,uma D i:=by
    let good:=A.filter fun i=>D.k i≠0
    have eq:(∑i∈good,uma D i)=∑i∈A,uma D i:=by
     refine Finset.sum_subset (Finset.filter_subset _ _) ?_
     intro i hi outside
     have k:D.k i=0:=by by_contra h;exact outside (Finset.mem_filter.mpr ⟨hi,h⟩)
     simp[uma,k]
    rw[<-eq]
    exact Finset.sum_le_sum_of_subset (fun i hi=>inc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
   clear*-paid part
   omega) costs
  (by rw[natDegree_one,u9D,uAnD];exact pr) ok.funds c sh (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[h] at ad' bd'
 obtain ⟨v⟩:=qX1 gn (Nat.eq_zero_of_le_zero ad') bd' (show 1048575<=1048575+0 from le_rfl)
  (show cost D<=372002 from tu.trans (by decide))
 have sh':=v.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 have e:A.natDegree<=v.e:=(natDegree_map_eq_of_injective mi A).symm.trans_le v.bd
 have rn:=xNd t ct recov e
 have hc:=(uAaE ct 0).2.2.1
 have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (R i) (S i)≠0:=by
  have hd:(D.f1.map μ).natDegree=4:=ct.hc
  apply zY9 (qn i) hd.le
  change V(y i) (D.f1.map μ)≠0
  rw[(up i).1,<-urU]
  exact (_root_.map_ne_zero _).mpr (uAl5 N (graph i (ys i.property))).2
 have splitT (i:↥Y₀):zI4 (D.f1.map μ) (a.map μ) (μ 1) (S i):=by
  rw[sn i]
  exact ⟨1,one_dvd _,one_ne_zero,isCoprime_one_left,isCoprime_one_left⟩
 have hits (i:↥Y₀):zzJ D 1 (R i) (S i):=by
  exact shrink (c:=1) (q:=1) (B:=1*1) (A:=P i) D (one_mul _).symm (one_mul _).symm
   isCoprime_one_left ((strong i (ys i.property)).trans (Nat.add_le_add_right (Nat.add_le_add_left sloss _) _))
 have j:wkH D 1 1 1 loss R S:=by
  have pole:∃G:L[X],G∣μ 1/\G∣μ (EuclideanDomain.gcd 1 (D.gj 0))/\∀i,∃C₀ M:L[X],IsCoprime (μ 1) C₀/\IsCoprime (μ 1) M/\
   C₀^4*Push.form (D.f1.map μ) 4 (R i) (S i)=(μ 1)^4*G*M:=by
   rw[map_one]
   exact ⟨1,one_dvd _,one_dvd _,fun i=>⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩⟩
  refine ⟨?_,?_,?_,?_,isCoprime_one_left,fun i j=>by rw[map_one];exact one_dvd _,dvd_refl _,pole,fun i=>by rw[map_one];exact one_dvd _⟩
  ·intro i
   have sig:=uBGH (c:=1) (q:=1) (B:=1*1) (A:=P i) (one_mul _).symm (one_mul _).symm
    isCoprime_one_left (strong i (ys i.property))
   simp only[wage,zhK,u0n]
   exact sig
  ·intro i;rw[map_one];exact isCoprime_one_left
  ·intro i j;rw[map_one];exact one_dvd _
  intro i
  rw[map_one]
  exact ⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩
 let k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ):=⟨Y₀,by omega,R,S,v,⟨sh',ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,
  (fun i=>by rw[sn i,natDegree_one];exact Nat.zero_le _),fun i=>(up i).2.2,hits,splitT,
  one_ne_zero,ct,cap⟩
 refine ⟨V,A,a,recov,k,j,?_⟩
 by_cases l:160*loss<=160*ℓ+6*D.n0
 ·exact Or.inl (by rw[Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_div])
 right
 refine ⟨⟨rfl,?_⟩,ℓ,?_,?_⟩
 ·intro n nk i h
  change wage R S (ugi.target D) (zcY D) (some (point n)) i=1 at h
  have hit:(μ (P i)).eval (point n)=ι (D.y n):=by
   by_contra bad;rw[wage,sn i,ugi.zhK,eval_one,mul_one] at h;change (if (μ (P i)).eval (point n)=ι (D.y n) then zcY D (point n) else 0)=1 at h;rw[if_neg bad] at h;exact Nat.zero_ne_one h
  change we4 1048575 (4*1048575+cost D) 4 (D.f1.map μ) R S (some (point n)) i=0
  have yes:=uCDs ct (P i) (graph i (ys i.property)).1 n nk hit
  simpa only [we4,Push.up,Push.dn,sn,R] using yes
 ·rw [Nat.cast_sub (by omega)]
  push_cast
  have q:(4:ℝ)*ℓ<=D.n0+300:=by exact_mod_cast quarter
  linarith only[q]
 intro i
 have s0:=uCXk (D:=D) (P i) ℓ (fits i (ys i.property))
 change (1476740:ℝ)-ℓ<=∑j:I,((wage R S (ugi.target D) (wfg D 1) (some (point j)) i:ℝ)+
  (wage R S (ugi.target D) (zcY D) (some (point j)) i:ℝ))
 simpa only [wage,sn,R] using s0
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K-> K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" =>(fun y:K=>φ (P y))
theorem uBVw {loss:ℕ} (sloss:loss<=u0P D) (δ:ℤ) (pos:0<=δ) (gl:2*(loss:ℤ)<=(D.n0:ℤ)+δ)
 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981<=(uff D (P y) 1 1).card+(ℓ+2241))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (strong:∀y∈U,1476740<=(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+ucL D 1)
 (many:59000000000<=U.card)
 (input:ui1 s) (le:ℓ<=D.n0) (half:2*ℓ<=D.n0+2) (quarter:4*ℓ<=D.n0+300)
 (subloss:4*(ℓ:ℤ)+δ<=D.n0+300)
 (bad:((if ((D.n0:ℤ)+D.n1+D.n3)<=7707/\(D.n0:ℤ)-δ<=132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ<=349208128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
  1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):False:=by
 obtain ⟨ok,pr,gate⟩:=utq ct input le half quarter sloss δ pos gl subloss bad
 obtain ⟨t,fc,_⟩:=input
 obtain ⟨d,N⟩:=FifthJet.us7 K
 obtain ⟨dL,NL⟩:=FifthJet.us7 L
 obtain ⟨V,A,a,recov,k,sd,gift⟩:=uCC2 N NL (sloss.trans (uAe6 D)) quarter ct cap inj deg graph fits mass strong many ok t fc pr
 obtain ⟨H,M⟩:=VXi D
 obtain ⟨tp,jet⟩:=uAnE D
 let g:=160*loss-(160*ℓ+6*D.n0)
 have lossOK:loss<=1476740:=by simpa only[zero_add,add_zero] using pr.1
 have hb:(1:K[X]).natDegree-0=0:=by simp
 have ht:=ok.funds.thi
 have dz:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 unfold UnitBills at gate
 obtain ⟨g13,g14,g42,g15⟩:=gate
 by_cases e13:k.tier.e=13
 ·apply k.direct13 (denominator (D.gj 2)).natDegree (tags47 D).card D.n3 g sd e13 hb lossOK ht gift k.tier.le
   (by exact_mod_cast g13)
  have pay:=k.qGi NL sd e13 (Survey.VMJ k t recov e13)
   t fc tp jet (uAi4 D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
   (by simp) H M ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ tp.clear
  have tag:wlY 13=0:=by norm_num [wlY]
  have coeff:uiI 13=2721/100:=by norm_num [uiI]
  simp only [e13,natDegree_one,u9D,uAnD,dz,tag,coeff,if_true,
   if_neg (by decide : ¬(13:ℕ)=14),Nat.cast_zero,zero_mul,mul_zero,zero_add,
   add_zero,sub_zero] at pay
  linear_combination pay
 by_cases e14:k.tier.e=14
 ·by_cases paid:(∑x∈places k.W,k.uk6 x)+(∑x∈places k.W,k.wi2_unit x)<=
   57/10*(7*(cost D:ℝ)+8*((D.n0:ℝ)+D.n1)-11*D.n3-2097166)+28*D.n3+135/2*D.n1+
    ((k.tier.J:ℝ)-14*1048575)/(500/2317)
  ·exact k.direct14 D.n3 g sd e14 hb lossOK ht gift k.tier.le (by exact_mod_cast g14) paid
  apply k.direct42 D.n3 g sd e14 hb lossOK ht gift k.tier.le (by exact_mod_cast g42)
  have pay:=k.uC94At NL sd
   t fc tp jet (uAi4 D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
   (by simp) H M ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ tp.clear
  have rebate:=k.uBEq _ (le_sub_iff_add_le.mpr pay)
  have tag:wlY 14=0:=by norm_num [wlY]
  have coeff:uiI 14=135/2:=by norm_num [uiI]
  have rate:Twin.we2 14=129/20:=by norm_num [Twin.we2]
  simp only [Survey.wm42,e14,natDegree_one,u9D,uAnD,dz,tag,coeff,rate,if_true,
   if_neg (by decide : ¬(14:ℕ)=13),Nat.cast_zero,Nat.cast_ofNat,zero_mul,mul_zero,
   zero_add,add_zero,sub_zero] at rebate
  linear_combination rebate
 have e15:k.tier.e=15:=by
  have lower:=k.tier.low
  have upper:=k.tier.high
  clear * - lower upper e13 e14
  omega
 exact k.uDbR (limit:=0) NL e15 gift sd (fun he=>Survey.VMJ k t recov he)
  t fc tp jet (uAi4 D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
   (by simp) H M
  ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ ok.funds
  (by rw[u9D];exact pr.1) (Nat.zero_le _)
  (by simp only[VCk,natDegree_one,u9D,uAnD,mul_zero,add_zero];exact g15)
theorem uC88 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
 (input:ui1 s)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (C₀:Finset I) (low:∀i∈C₀,D.k i=0) (le:ℓ<=C₀.card) (subHalf:2*ℓ<=C₀.card) (sm:C₀.card<=D.n0) (half:2*ℓ<=D.n0+2) (quarter:4*ℓ<=C₀.card+300)
 (fits:∀y∈U,1478981<=((uff D (P y) 1 1)\C₀).card+(ℓ+2241))
 (signal:∀y∈U,uzw D (uff D (P y) 1 1))
 (many:59000000000<=U.card):
 349208128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
  1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<((if ((D.n0:ℤ)+D.n1+D.n3)<=7707/\(D.n0:ℤ)-((D.n0:ℤ)-C₀.card)<=132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-C₀.card):=by
 have n:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at n ⊢;omega
 rw[<-nc]
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have zc:Z₀.card=D.n0:=by unfold n0;rfl
 have inside:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 have diff:(Z₀ \ C₀).card=D.n0-C₀.card:=by rw[Finset.card_sdiff_of_subset inside,zc]
 let loss:=min (u0P D) (ℓ+(D.n0-C₀.card))
 have sloss:loss<=u0P D:=min_le_left _ _
 have gl:2*(loss:ℤ)<=(D.n0:ℤ)+((D.n0:ℤ)-C₀.card):=by
  have k:loss<=ℓ+(D.n0-C₀.card):=min_le_right _ _
  clear*-k subHalf sm
  omega
 have improve (y:K) (hy:y∈U):
  1476740<=(uff D (P y) 1 1 \ Z₀).card+loss:=by
  let A:=uff D (P y) 1 1
  have cover:A \ C₀⊆(A \ Z₀)∪(Z₀ \ C₀):=by
   intro i hi
   obtain ⟨ia,ic⟩:=Finset.mem_sdiff.mp hi
   by_cases iz:i∈Z₀
   ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iz,ic⟩)
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ia,iz⟩)
  have bound:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw[diff] at bound
  have h:1478981<=(A \ C₀).card+(ℓ+2241):=fits y hy
  have k:1476740<=(A \ Z₀).card+u0P D:=(signal y hy).1
  change 1476740<=(A \ Z₀).card+loss
  unfold loss
  clear*-bound h k
  omega
 exact lt_of_not_ge (uBVw (ℓ:=ℓ) sloss ((D.n0:ℤ)-C₀.card) (by omega) gl ct cap inj deg graph
  (fun i hi=>(fits _ hi).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
  signal (fun y hy=>by rw[one_mul];exact (improve y hy).trans (Nat.le_add_right _ _)) many input (le.trans sm) half (by clear*-sm quarter;omega) (by clear*-quarter;omega))
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainClose60
section UnitLine60
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
private theorem jis (W T w i:ℕ) (h:i<=T):
 W*T+w*i*i<=(W-w*i)*(T-i)+i*(W+w*T):=by
 have a:=Nat.mul_le_mul_right (T-i) (show W<=W-w*i+w*i by omega)
 have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw[<-mul_add,Nat.sub_add_cancel h]
 nlinarith only[a,f W,f (w*i)]
theorem area (W T w d:ℕ) (h:d<=T):
 (d+1)*(6*W*T+w*d*(2*d+1))<=
  6*(∑i∈Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
 induction d with
 | zero=>simp;exact le_of_eq (by ring)
 | succ d ih=>
  rw[Finset.sum_range_succ]
  have a:=ih (Nat.le_of_succ_le h)
  have b:=jis W T w (d+1) h
  nlinarith only[a,b]
theorem columns (b:Box):
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))<=
  6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 simp only[Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>(b.W+1-b.w*i)*(b.T+1-i))]
 exact area _ _ _ _ (b.h.trans (Nat.le_succ _))
end
section
def scale (a:ℕ):ℕ:=(a+4)/5
theorem xwD (a:ℕ):a<=5*scale a:=by unfold scale;omega
theorem qIa (a:ℕ) (h:10000<=a/\5∣a):
 2500000*(scale a*(scale a+1))<=100050*a^2:=by
 obtain ⟨ha,k,rfl⟩:=h
 have hs:scale (5*k)=k:=by unfold scale;omega
 rw[hs]
 nlinarith only[ha]
def level (F n j r reg n3:ℕ):ℕ:=
 (10485659389*0xe8d4a51000+1000478*F+0xb0aedc310c400*n+
  0x23870f17e4c200*j+0xb10caa9ade00*r-
  2196610000000*reg-4682640000000*n3)/0xe8d4a51000
def crate (F n j r reg n3:ℕ):Box:=⟨1048575,level F n j r reg n3,20000,362279250,by decide⟩
structure Range (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 manyB:2074000<=reg+n3
 defic:level F n j r reg n3+2950*n+10050*(n1-j)<=14100*1476740+303512000
theorem ceiling {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):level F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhp (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=level F n j r reg n3
 0xe8d4a51000*L+2196610000000*reg+4682640000000*n3<=
  10485659389*0xe8d4a51000+1000478*F+0xb0aedc310c400*n+
  0x23870f17e4c200*j+0xb10caa9ade00*r/\
 10485659389*0xe8d4a51000+1000478*F+0xb0aedc310c400*n+
  0x23870f17e4c200*j+0xb10caa9ade00*r <
  0xe8d4a51000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659389*0xe8d4a51000+1000478*F+0xb0aedc310c400*n+
  0x23870f17e4c200*j+0xb10caa9ade00*r
 have hs:2196610000000*reg+4682640000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=0xe8d4a51000) (by decide)
 unfold level
 constructor<;>linarith only[eq,hd1,hd2]
theorem uAv2 {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):
 F<=0x25df36a94e4000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhp F n j r reg n3 many).2
 omega
theorem qqB {F n j r k reg n3 n1 A:ℕ} (h:Range F n j r k reg n3 n1)
 (a:2500000*(6*A)+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*reg+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*n3<=
  3*(362279250+1)*100050*F+
  2500000*((3*(362279250+1)*11150*11151-11149*11150*11151)*n+
   (3*(362279250+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575)<
 Fintype.card (Col (crate F n j r reg n3)):=by
 have c:=columns (crate F n j r reg n3)
 simp only[crate] at c ⊢
 have funds:=uAv2 h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,manyB,h9⟩
 obtain ⟨_,hhi⟩:=uAhp F n j r reg n3 h56
 have hcap:1048575*2790<=level F n j r reg n3+362279250*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4,funds,manyB,h1,h2,show r<=10933 by omega,Nat.zero_le reg,Nat.zero_le n3]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucb ubQ ubQ.ub2
open ubw ucZ udR
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] Ndom
variable {D:ubN}
set_option maxHeartbeats 2000000
open ubr
def FJx (D:ubN):Prop:=
 349208128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
  1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<=
   (4300000000000+(if D.n0<=2000 then 0 else 290000000000))+20000000*(back49 D 1 1 1:ℤ)+1000*udI.Ledger.wg8 D 1 1 1 0 D.n0 8
def xQW (D:ubN):Prop:=FJx D\/uAZQ D
def u9v:Prop:=
 ∀{D:ubN} {s:ubh D},unx s->xQW D
def VRO (D:ubN) (c:ℕ):Prop:=
 349208128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
  1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<=
   ((if ((D.n0:ℤ)+D.n1+D.n3)<=7707/\c<=132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-c)+20000000*(back49 D 1 1 1:ℤ)
private theorem unitWidth (rt:FrN D):
 1000*(H D+4*(D.n0+D.n1))+1000*D.n0<=4514680000+2680*(D.n0+D.n1+D.n3):=by
 have wh:=D.hWF_lo
 unfold wY at wh
 unfold N47.H
 obtain ⟨s,u|u⟩:=rt
 ·have np:=u.1.bound.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_⟩:=u.1
  clear * - np short wh
  omega
 obtain ⟨deg,price⟩:=u.ql1
 unfold cost wY at deg price
 clear * - deg price wh
 omega
theorem Area.uC80 (ar:Area D) (l c:ℕ) (ps:FJx D\/VRO D c) (sm:c<=D.n0) {a:ℤ} {B:ℕ}
 (exc:D.n0+D.n1+D.n3<=105441)
 (ht:1000*(H D+4*(D.n0+D.n1))+1000*D.n0<=4514680000+2680*(D.n0+D.n1+D.n3))
 (ticket:u1b a B) (buy:uxU a l c):
 ∃s:ℤ,udI.Ledger.VLk D (2*(l+2241)) s (B-8001)/\
  udI.Ledger.rate D 1 1 1 0 (l+2241) s c:=by
 obtain ⟨_,ll,cc,ia⟩:=buy
 have hx:uhK D 0=0:=by unfold uhK;omega
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by clear * - cc sm;omega) (by clear * - exc;omega)
 unfold udI.Ledger.VLk udI.Ledger.bad udI.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card<=N:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=wvs D
  clear * - u v hN;omega
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear*-u3;omega
 ·clear*-u4 u2 ll sm ht;omega
 ·clear*-u5;omega
 obtain ⟨ub,dec⟩:=zsZ D c sm
 rcases ps with ps|ps
 ·unfold FJx at ps
  clear*-ps ka sm ia dec ub cc
  split_ifs at ps ka<;>omega
 unfold VRO at ps
 clear*-ps ka sm ia dec ub cc
 split_ifs at ps ka<;>omega
theorem Area.unitTail (ar:Area D) (l c:ℕ) (ps:FJx D\/VRO D c) (sm:c<=D.n0) {a:ℤ} {B:ℕ}
 (lo:105442<=D.n0+D.n1+D.n3) (ticket:Unit77.Tail a B) (buy:uxU a l c):
 ∃s:ℤ,udI.Ledger.Xmp D (2*(l+2241)) s (B-8201)/\
  udI.Ledger.rate D 1 1 1 0 (l+2241) s c:=by
 obtain ⟨_,ll,cc,ia⟩:=buy
 have ht:=ar.ok.2
 have hx:uhK D 0=0:=by unfold uhK;clear * -;omega
 have exc:=ar.exc
 obtain ⟨s,sl,ka,x,y,p,lv⟩:=ticket
 unfold udI.Ledger.Xmp udI.Ledger.bad udI.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card<=1991710:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=wvs D
  clear * - u v lo;omega
 refine ⟨s,⟨1991710,bound,380251,815000,10000*s-7*105442,x,y,p,by decide,sl,
  by clear * - exc;omega,by clear * - ht ll sm sl exc;omega,by clear * - lo;omega,lv⟩,?_⟩
 obtain ⟨ub,dec⟩:=zsZ D c sm
 rcases ps with ps|ps
 ·unfold FJx at ps
  clear*-ps ka sm ia dec ub cc lo
  split_ifs at ps<;>omega
 unfold VRO at ps
 clear*-ps ka sm ia dec ub cc lo
 split_ifs at ps<;>omega
theorem VTz (gprice:u9v) {D:ubN} (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (rt:FrN D)
 (U:Finset K) (P:K->K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
 (fits:∀y∈U,1478981<=((uff D (P y) 1 1)\C).card+(l+2241))
 (signal:∀y∈U,uzw D (uff D (P y) 1 1))
 (sm:C.card<=D.n0) (B:ℕ) (ok:uvC l C.card B)
 (extra:Unit77.Supplement l C.card B:=by
  exact Unit77.uAnC (Nat.zero_le _) (by clear * - none;omega) (by clear * - nl;omega)):
 U.card<=B:=by
 obtain ⟨⟨b₀,leB,a,tk,buy⟩,_⟩:=ok
 obtain ⟨ofr,supp⟩:=extra
 have ht:=unitWidth rt
 by_cases special:uAZQ D
 ·obtain ⟨s,q,ok⟩:=uDz6 l C.card special sm (ofr (by have:=special.2.1;omega))
  have minB:=tk.1
  exact (uCR8 ct cap U P inj deg graph _ (by omega) C loC fits _ _ q ok sm).trans (by omega)
 have minB:=tk.1
 by_cases many:59000000000<=U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D/\(FJx D\/VRO D C.card):=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,Or.inl ((gprice t).resolve_right special)⟩
  refine ⟨Area.VMI t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=urt.uC88 (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold VRO
  clear*-p
  split_ifs at *<;>omega
 by_cases short:D.n0+D.n1+D.n3<=105441
 case neg=>
  obtain ⟨a',buy',cert⟩:=supp
  obtain ⟨s',q,b⟩:=pair.1.unitTail l C.card pair.2 sm (by clear * - short;omega) cert buy'
  exact (uCR8 ct cap U P inj deg graph _ (by omega) C loC fits _ _ q b sm).trans
   (by clear * - leB minB;omega)
 obtain ⟨s',q,b⟩:=pair.1.uC80 l C.card pair.2 sm short ht tk buy
 refine le_trans (uCR6 ct cap U P inj deg graph _ C loC fits _ _ q b sm (by omega)) ?_
 omega
theorem uDKA (gprice:u9v):uAom:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF<=5669630:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.VMI t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.uAak g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.uAab d (c z cz)
 have each (y:K) (hy:y∈U):
  (P y).natDegree<=1048575/\
  (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative/\d.D.f1.eval (P y)≠0)/\
  1478981<=((uff d.D (P y) 1 1)\(∅:Finset I)).card+2241:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[<-e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold ubN.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold ubN.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.u0K⟩
   have h:=ugW.FAF e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆uff d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1476740<=e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,uzw d.D (uff d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine uAe8 d.D (Az y) _ ?_ ?_ ?_
  ·rw[<-e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[<-e.message]
  rw[<-e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
   rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=VTz gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) _ (uAnC (by simp) (by simp) (by simp)) (Unit77.uAnC (by simp) (by simp) (by simp))
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open ucl
noncomputable def ukt (D:ubN) (r t u:K[X]):ℕ:=
 back49 D r t u+(u.natDegree+9*t.natDegree)
def upa (D:ubN) (r t u:K[X]) (i:ℕ):Prop:=
 Price72 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
  (ukt D r t u) (ukG t)/\
 ((D.n0:ℚ)+D.n1+D.n3<=24100/\(D.n0:ℚ)+D.n1<=19610/\
 ((D.W_F:ℚ)-5242874)+3*((D.n0:ℚ)+D.n1)<=348200/\
 3*((D.W_F:ℚ)-5242874)+5*((D.n0:ℚ)+D.n1)+4*i<=1048577)
def VKb (t n m v db dt du ix back j l g:ℤ):Prop:=
 1397572070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0/\
 -0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
def uAZK (t n m v db dt du ix back j l g:ℤ):Prop:=
 1295196809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0/\
 -0x661dce3114480+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j<=0
def uAZJ (t n m v db dt du ix back j l g:ℤ):Prop:=
 1397573366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0/\
 -0x6147f405aac00+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j<=0
variable {r t u:K[X]} {i:ℕ}
theorem upa.bounds (ac:upa D r t u i):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=by
 exact ⟨by exact_mod_cast ac.1.span.relax (Nat.cast_nonneg _),by exact_mod_cast ac.1.few⟩
theorem upa.diagonal (ac:upa D r t u i)
 (short:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=318339000+1197*(D.n3:ℤ))
 (few:D.n0+D.n1<=19610) (third:D.n3<=21750) {j:ℕ} (loss:j<=t.natDegree) :
 uz2 (D.W_F-1048574) D.n0 D.n1 D.n3
  (3*(r.natDegree+t.natDegree+i)+2*(2241+D.n0+j)):=by
 rcases ac.1.span with h | ⟨_,h⟩
 ·exact u9h.uCRX short few third loss (by exact_mod_cast h)
 have wf:=D.hWF_lo
 norm_num [wY] at wf
 have eq:((D.W_F:ℚ)-5242874)=((D.W_F-5242874:ℕ):ℚ):=by
  rw [Nat.cast_sub (show 5242874<=D.W_F by omega)]
  norm_num
 rw [eq] at h
 have hn:100*((D.W_F-5242874)+4*(D.n0+D.n1)+3*(r.natDegree+t.natDegree+i)+
  2*(2241+D.n0+t.natDegree))<=35870000+268*(D.n0+D.n1+D.n3):=by exact_mod_cast h
 exact .inl ⟨by omega,.inr (by omega)⟩
theorem zH7 (D:ubN):
 ((udI.Ledger.wg8 D 1 1 1 0 D.n0 8:ℤ):ℚ)=
 wgu ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 (back49 D 1 1 1):=by
 have hz:ucL D 1=0:=by simp[ucL]
 unfold udI.Ledger.wg8
 simp only[if_true,if_false,if_neg (show ¬((8:ℤ)=11/\42000<udI.Ledger.bad D) by omega),if_pos (show (8:ℤ)=8 from rfl),hz,natDegree_one,wgu]
 rw[Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 ring
theorem upa.paid (ac:upa D 1 1 1 0):xQW D:=by
 have p:=ac.1.unit (by simp) (by simp) (by simp) rfl
 by_cases easy:uwb D<=0
 ·left
  unfold FJx
  unfold uwb at easy
  split<;>omega
 right
 refine ⟨lt_of_not_ge easy,?_⟩
 simp only[ukt,natDegree_one,mul_zero,add_zero,Nat.sub_zero] at p
 rcases p with h|⟨size,lo,hi⟩
 ·exfalso
  apply easy
  unfold uwb
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[zH7]
  linarith only[h]
 unfold uwb
 refine ⟨by exact_mod_cast size,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[zH7]
  linarith only[lo]
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast;rw[zH7]
 linarith only[hi]
structure zaS (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  VKb ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g
theorem zaS.bounds {P:ℕ->ℕ->Prop} (ac:zaS D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
structure za5 (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  uAZK ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g
theorem za5.bounds {P:ℕ->ℕ->Prop} (ac:za5 D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
structure zaU (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  uAZJ ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g
theorem zaU.bounds {P:ℕ->ℕ->Prop} (ac:zaU D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
def uAZL (t n m v db dt du ix back j l g:ℤ):Prop:=
 1210616589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0/\
 -0x6ff0e74944680+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j<=0
structure za8 (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  uAZL ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g
theorem za8.bounds {P:ℕ->ℕ->Prop} (ac:za8 D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
def uAZM (t n m v db dt du ix back j l g:ℤ):Prop:=
 1119687566107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0/\
 -0x7506fdba99d80+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j<=0
structure zba (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  uAZM ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g
theorem zba.bounds {P:ℕ->ℕ->Prop} (ac:zba D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem uCSd (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x7506fdba99d80+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j<=0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (3330712000 / 61)*span+(11975527543 / 1)*area+(4496461200 / 1)*rg+(4333038983 / 1)*m0+(1238819400720 / 61)*n0+(99921360 / 1)*bb+(1049828447000 / 61)*b0+(173910628597 / 61)*d0+(4396539840 / 1)*u0+(17754646983 / 1)*jt+(7011411926252596 / 61)*hq
def uAZO (t n m v db dt du ix back j l g boost:ℤ):Prop:=
 1136682428699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0/\
 -0x6be36e0eb6c80+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j<=0
structure za3 (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  uAZO ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g (ukG t)
theorem za3.bounds {P:ℕ->ℕ->Prop} (ac:za3 D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem uCSf (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (jm:j<=m) (backroom:du+9*dt<=back)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x6be36e0eb6c80+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j<=0:=by
 have span:=room.relax d0
 linear_combination (210243996283920 / 5832209)*span+(12034357795 / 1)*area+(11597245630660020 / 5832209)*rg+(4763622886100660 / 5832209)*sz+(3021475251128280 / 5832209)*m0+(89474882135945040 / 5832209)*n0+(98640400 / 1)*bb+(83468876704111240 / 5832209)*b0+(4340177600 / 1)*u0+(95728742045812000 / 5832209)*jt+(3574640550856155 / 5832209)*jm
def uAZP (t n m v db dt du ix back j l g boost:ℤ):Prop:=
 1156866192809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0/\
 -0x6abf600fda000+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j<=0
structure zbg (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  uAZP ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g (ukG t)
theorem zbg.bounds {P:ℕ->ℕ->Prop} (ac:zbg D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem uCSg (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x6abf600fda000+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j<=0:=by
 have span:=room.relax d0
 linear_combination (218262700116864 / 5832209)*span+(12105231208 / 1)*area+(12961703858796384 / 5832209)*rg+(4176857913189472 / 5832209)*sz+(9409020897150944 / 5832209)*m0+(106846077945545872 / 5832209)*n0+(97132160 / 1)*bb+(88368880066544520 / 5832209)*b0+(2482361933618128 / 5832209)*d0+(4273815040 / 1)*u0+(16160944688 / 1)*jt
def qu5 (t n m v db dt du ix back j l g boost:ℤ):Prop:=
 1210609666844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0/\
 -0x6ff10112f9980+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j<=0
structure wrS (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  qu5 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g (ukG t)
theorem wrS.bounds {P:ℕ->ℕ->Prop} (ac:wrS D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem jIH (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x6ff10112f9980+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j<=0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (9317512000 / 183)*span+(12287838871 / 1)*area+(4192880400 / 1)*rg+(4680827351 / 1)*m0+(1316084315360 / 61)*n0+(93175120 / 1)*bb+(1005825432600 / 61)*b0+(980939942647 / 183)*d0+(4099705280 / 1)*u0+(13854113311 / 1)*jt+(23734232698483996 / 183)*hq
def qrZ (t n m v db dt du ix back j l g boost:ℤ):Prop:=
 1295180606696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0/\
 -0x661e0a8d41280+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j<=0
structure wrW (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  qrZ ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g (ukG t)
theorem wrW.bounds {P:ℕ->ℕ->Prop} (ac:wrW D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem jyx (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x661e0a8d41280+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j<=0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (8710168000 / 183)*span+(12578354989 / 1)*area+(3919575600 / 1)*rg+(5012772109 / 1)*m0+(1390414998520 / 61)*n0+(87101680 / 1)*bb+(966146772920 / 61)*b0+(1424193647773 / 183)*d0+(3832473920 / 1)*u0+(10179505749 / 1)*jt+(9236829469133044 / 183)*hq
def qrs (t n m v db dt du ix back j l g boost:ℤ):Prop:=
 1210602556110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0/\
 -0x6ff11b904ca80+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j<=0
structure wrK (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  qrs ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g (ukG t)
theorem wrK.bounds {P:ℕ->ℕ->Prop} (ac:wrK D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem jxB (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x6ff11b904ca80+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j<=0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (9317512000 / 183)*span+(12287839791 / 1)*area+(4192880400 / 1)*rg+(4680829231 / 1)*m0+(1424677474280 / 61)*n0+(93175120 / 1)*bb+(1033833106800 / 61)*b0+(980943024367 / 183)*d0+(4099705280 / 1)*u0+(13854096471 / 1)*jt+(23735529905344636 / 183)*hq
def qth (t n m v db dt du ix back j l g boost:ℤ):Prop:=
 1245087687820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0/\
 -0x68f4a92b87b00+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j<=0
structure wrB (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  qth ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g (ukG t)
theorem wrB.bounds {P:ℕ->ℕ->Prop} (ac:wrB D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem jAB (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x68f4a92b87b00+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j<=0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (9067856000 / 183)*span+(12426499478 / 1)*area+(4080535200 / 1)*rg+(4856072718 / 1)*m0+(1306047063080 / 61)*n0+(90678560 / 1)*bb+(978875055200 / 61)*b0+(1163395711046 / 183)*d0+(3989856640 / 1)*u0+(12342250198 / 1)*jt+(8201231375897048 / 183)*hq
def uAZN (t n m v db dt du ix back j l g:ℤ):Prop:=
 1326314049190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0/\
 -0x695ac0299c780+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j<=0
structure za2 (D:ubN) (r t u:K[X]) (i:ℕ) (P:ℕ->ℕ->Prop:=fun l g=>¬udI.Ledger.uij D r t u i (2241+l+ucL D t) g 515):Prop where
 base:upa D r t u i
 work:t≠0->∀ l g:ℕ,l<=D.n0->g<=r.natDegree->
  P l g->
  uAZN ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ucL D t) l g
theorem za2.bounds {P:ℕ->ℕ->Prop} (ac:za2 D r t u i P):
 150*r.natDegree+220*t.natDegree+90*D.n0+183*i<=1640000/\D.n0<=15000:=ac.base.bounds
private theorem uCSe (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (m0:0<=m) (v0:0<=v) (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x695ac0299c780+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j<=0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (8492104000 / 183)*span+(12674039447 / 1)*area+(3821446800 / 1)*rg+(5114588367 / 1)*m0+(1173200772560 / 61)*n0+(84921040 / 1)*bb+(892226881200 / 61)*b0+(1589118485119 / 183)*d0+(3736525760 / 1)*u0+(8828588647 / 1)*jt+(25846854661042972 / 183)*hq
private theorem uCSc (t n m v db dt du ix back j l g:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0)
 (backroom:du+9*dt<=back) (bad:0 < -0x6ff0e74944680+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j) (ln:0<=l) (gm:g<=db):
 1397572070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (6285565664245504207686780800 / 252872621334314731273)*span+(1463515170670571603223944817600 / 252872621334314731273)*area+(5607861732535799499800030366400 / 252872621334314731273)*low+(134033205794684639789280640000 / 252872621334314731273)*rg+(6672419202145517066201692286400 / 252872621334314731273)*n0+(134033205794684639789280640000 / 252872621334314731273)*u0+(4520724456901359524143378401600 / 252872621334314731273)*jt+(1497047733660289138073 / 252872621334314731273)*h+(47933648365982277554961792000 / 252872621334314731273)*backroom+(1583204127972741815200 / 252872621334314731273)*bad+(12200000000 / 1)*ln+(20840000000 / 1)*gm+(19442159553716783241454712945315200 / 252872621334314731273)*hq
private theorem uCSb (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x661dce3114480+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j<=0:=by
 have span:=room.relax d0
 have hq:(0:ℚ) < 1:=by norm_num
 linear_combination (2527645265624365760 / 192733893423)*span+(155945474949212728940 / 64244631141)*area+(69009687302597293520 / 64244631141)*rg+(935438096978866480 / 192733893423)*sz+(289841384560621227400 / 64244631141)*n0+(4663008359971744000 / 192733893423)*bb+(800082437611489073320 / 192733893423)*b0+(205172367838756736000 / 192733893423)*u0+(957100677394930451200 / 192733893423)*jt+(302966120947 / 385467786846)*h+(50732360065021950743360 / 21414877047)*hq
private theorem uCSa (t n m v db dt du ix back j:ℚ)
 (room:g3span t n m v db dt ix)
 (area:n+m+v<=24100) (low:n+m<=19610) (rg:t+3*(n+m)<=348200) (sz:3*t+5*(n+m)+4*ix<=1048577)
 (n0:0<=n) (bb:0<=back) (b0:0<=db) (d0:0<=dt) (u0:0<=du) (j0:0<=j) (jt:j<=dt)
 (h:-0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0):
 -0x6147f405aac00+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j<=0:=by
 have span:=room.relax d0
 linear_combination (391586828951627152189120 / 153688012945932129)*span+(49762969412541141965392120 / 51229337648644043)*area+(48587064171615052666651560 / 51229337648644043)*low+(1237624105053847070054320 / 7318476806949149)*rg+(5214224298363089593027760 / 153688012945932129)*sz+(925172868916001272227200 / 153688012945932129)*bb+(142254537852059663108652800 / 153688012945932129)*b0+(165713969096134082893145600 / 153688012945932129)*d0+(40707606232304055977996800 / 153688012945932129)*u0+(121681199792881320292398640 / 153688012945932129)*j0+(142128877351296349 / 153688012945932129)*h
theorem wnc (ac:upa D r t u i):
 ((udI.Ledger.wg8 D r t u i D.n0 11:ℤ):ℚ)=whn ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (ucL D t):=by
 have sm:D.n0+D.n1+D.n3<=24100:=by exact_mod_cast ac.2.1
 have ba:udI.Ledger.bad D<=42000:=by unfold udI.Ledger.bad;omega
 unfold udI.Ledger.wg8
 rw[if_neg (show ¬((11:ℤ)=11/\42000<udI.Ledger.bad D) from fun h=>not_lt_of_ge ba h.2),if_neg (by decide:(11:ℤ)≠8)]
 unfold whn ukt
 rw[Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 ring
private theorem xhS (w n m v dr dt du i l g bp j cut k:ℕ) (boost:ℤ)
 (b72:k<=50*cut) (no:¬(331056028000000-1100000000*((w:ℤ)-5242874)-3050000000*(n:ℤ)-1420000000*(m:ℤ)+
  1329750000*(v:ℤ)+
  7000000*((n:ℤ)+(m:ℤ)+(v:ℤ))+
  8000000000*(dr:ℤ)+9500000000*(dt:ℤ)+8400000000*(i:ℤ)+1100000000*(du:ℤ)+
  8100000000*(2241+l+j:ℤ)<=820250000*(n:ℤ)+20000000*(bp:ℤ)+1400000000*(cut:ℤ)+515*10000000000+12000000000*(g:ℤ)+2580250000*(j:ℤ)+1000*boost)):
  -344058128000+1100000*((w:ℤ)-5242874)+20000*((bp+(du+9*dt):ℤ)+k)+
   3863250*n+1413000*m-1336750*v-8000000*dr-9680000*dt-
   1120000*du-8400000*i-5519750*j+boost-8100000*l+12000000*g<=0:=by omega
set_option maxHeartbeats 14000000 in
theorem upa.uDdK77 (ac:upa D r t u i) (tn:t≠0) (l0 g0:ℚ)
 (ln:0<=l0) (lm:l0<=D.n0) (gn:0<=g0) (gm:g0<=r.natDegree)
 (hEp:-344058128000+1100000*((D.W_F:ℚ)-5242874)+20000*((ukt D r t u:ℚ)+(ukG t:ℚ))+3863250*(D.n0:ℚ)+1413000*(D.n1:ℚ)-1336750*(D.n3:ℚ)-8000000*(r.natDegree:ℚ)-9680000*(t.natDegree:ℚ)-1120000*(u.natDegree:ℚ)-8400000*(i:ℚ)-5519750*(ucL D t:ℚ)+whn ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (ucL D t)-8100000*l0+12000000*g0<=0)
 (w77:Work77 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (ukG t) (ucL D t) l0 g0):
 let P:ℕ->ℕ->Prop:=fun l g => (g:ℚ)<=g0/\8100000*l0+12000000*(g:ℚ)<=8100000*(l:ℚ)+12000000*g0
 zaS D r t u i P\/za5 D r t u i P\/zaU D r t u i P\/za8 D r t u i P\/zba D r t u i P\/za2 D r t u i P\/za3 D r t u i P\/zbg D r t u i P\/wrS D r t u i P\/wrW D r t u i P\/wrK D r t u i P\/wrB D r t u i P:=by
 intro P
 have j0:(0:ℚ)<=ucL D t:=Nat.cast_nonneg _
 have jt:(ucL D t:ℚ)<=t.natDegree:=Nat.cast_le.mpr (ulf D tn)
 have jn:(ucL D t:ℚ)<=D.n1:=Nat.cast_le.mpr (unK D t)
 obtain ⟨arms,tail⟩:=ac.1.uCDv77 (ucL D t) l0 g0 j0 jt jn ln lm gn gm hEp w77
 rcases arms with gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate
 ·left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold VKb
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact p2
 ·right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold uAZK
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSb _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold uAZJ
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSa _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·have work (l g:ℕ) (lm:l<=D.n0) (gm:g<=r.natDegree) (no:P l g):=
   And.intro (gate l g no.1 no.2) tail
  by_cases fits:(-0x6ff0e74944680+4192880400*((D.W_F:ℚ)-5242874)-93175120*(ukt D r t u:ℚ)+9626905311*(D.n0:ℚ)+38273924120*(D.n1:ℚ)+12287838271*(D.n3:ℚ)-8411034840*(r.natDegree:ℚ)-8013060320*(t.natDegree:ℚ)-4099705280*(u.natDegree:ℚ)+9317512000*(i:ℚ)-4234141329*(ucL D t:ℚ)<=0)
  ·right;right;right;left
   refine ⟨ac,?_⟩
   intro _ l g lm gm no
   unfold uAZL
   exact ⟨(Int.cast_lt (R:=ℚ)).mp (by push_cast;exact (work l g lm gm no).1),
    (Int.cast_le (R:=ℚ)).mp (by push_cast;exact fits)⟩
  ·left
   refine ⟨ac,?_⟩
   intro _ l g lm gm no
   have p2:=(work l g lm gm no).2
   unfold VKb
   refine ⟨?_,?_⟩
   ·apply (Int.cast_lt (R:=ℚ)).mp
    push_cast
    exact uCSc _ _ _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
     (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
     (by positivity) jt p2
     (by exact_mod_cast (show u.natDegree+9*t.natDegree<=ukt D r t u by unfold ukt;omega))
     (lt_of_not_ge fits) (by positivity) (by exact_mod_cast gm)
   ·apply (Int.cast_le (R:=ℚ)).mp
    push_cast
    exact p2
 ·right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold uAZM
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSd _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold uAZN
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSe _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold uAZO
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSf _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt jn
    (by exact_mod_cast (show u.natDegree+9*t.natDegree<=ukt D r t u by unfold ukt;omega)) p2
 ·right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold uAZP
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·right;right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold qu5
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact jIH _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·right;right;right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold qrZ
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact jyx _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·right;right;right;right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold qrs
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact jxB _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
 ·right;right;right;right;right;right;right;right;right;right;right
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p1:=gate l g no.1 no.2
  have p2:=tail
  unfold qth
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact jAB _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) jt p2
end
section
open ug2
section
theorem uBll220 {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:VKb ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000) (large:2074000<=reg+v)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
  3050000000*n+1420000000*m+2580250000*j+820250000*n<=
  10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1476740+9500*v<=
  E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db<=g+a):
 Range F n j db (db+dt+ix) reg v m/\
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAhp F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
  3050000000*n+1420000000*m+2580250000*j+820250000*n<=
  10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(level F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v<=
  10485659389*0xe8d4a51000+1000478*F+0xb0aedc310c400*n+
  0x23870f17e4c200*j+0xb10caa9ade00*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,large,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(level F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)<=14100*1476740+303512000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1476740+9500*v<=
   E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)<=dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(level F n j db reg v:ℤ)<E+5*(11150*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
theorem uBll {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:VKb ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000) (large:2074000<=reg+v)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
  3050000000*n+1420000000*m+2580250000*j+820250000*n<=
  10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1476740+9500*v<=
  E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db<=g+a):
 Range F n j db (db+dt+ix) reg v m/\
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 exact uBll220 ps wf shape (by clear * - sm;omega) few large jt jm sl gg money earned degree
end
noncomputable section
namespace uc7
variable (a:uc7)
def past (k:List L):=a.d.keys.filter fun j=>j.length<k.length/\
 ∀P:L[X],keyMatches k P->keyMatches j P
def wdp (k:List L):=scale (a.d.wt k)
def wmR (y:K):=a.d.keys.filter (a.scored y)
def ugd (y:K):=∑j∈a.wmR y,a.wdp j
theorem juy {y:K} {k:List L} (h:a.scored y k):
 (a.wmR y).filter (fun j=>j.length<k.length)=a.past k:=by
 ext i
 simp only[wmR,past,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hi,_,p⟩,l⟩
  refine ⟨hi,l,?_⟩
  intro s hh j
  let u:Fin k.length:=⟨j.val,j.isLt.trans l⟩
  exact (hh u).trans ((h.2 u).symm.trans (p j))
 rintro ⟨hi,l,hk⟩
 exact ⟨⟨hi,h.1,hk _ h.2⟩,l⟩
theorem qEz {i j:K} {k:List L} (hk:k∈a.d.keys) (h:a.scored i k) (g:a.scored j k):
 (a.past k).card+1<=a.cnt i j:=by
 rw[<-Finset.card_insert_of_notMem (a:=k) (by simp[past])]
 apply Finset.card_le_card
 apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hk,h,g⟩)
 intro w hw
 obtain ⟨m,_,e⟩:=Finset.mem_filter.mp hw
 exact Finset.mem_filter.mpr ⟨m,⟨h.1,e _ h.2⟩,g.1,e _ g.2⟩
theorem uoA (x:L):a.past [x]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k h
 obtain ⟨m,e,_⟩:=Finset.mem_filter.mp h
 have:=List.length_pos_iff.mpr (a.d.pos k m)
 change k.length<1 at e
 omega
theorem ws9 (y:K):a.credit y<=5*a.ugd y:=by
 rw[points,ugd,wmR,<-Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _=>xwD _
theorem wl6 {y:K} (h:a.cnt y y<=0):a.ugd y=0:=by
 have g:a.wmR y=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
  have:=a.qEz m s s
  omega
 simp only[ugd,g,Finset.sum_empty]
def uf3 (t:ℕ):=∑j∈a.d.keys,Fintype.card (TriangleT (a.wdp j) t)
theorem wmp (t:ℕ) {j:List L} (hj:j∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT (a.wdp j) t))<=3*(t+1)*100050*(a.d.wt j)^2:=by
 have h1:6*Fintype.card (TriangleT (a.wdp j) t)<=3*(t+1)*(a.wdp j*(a.wdp j+1)):=by
  have:=xs5 (a.wdp j) t
  have h0:=Nat.mul_le_mul_left 3 this
  linarith only[h0]
 calc 2500000*(6*Fintype.card (TriangleT (a.wdp j) t))
  <=2500000*(3*(t+1)*(a.wdp j*(a.wdp j+1))):=Nat.mul_le_mul_left _ h1
  _=3*(t+1)*(2500000*(a.wdp j*(a.wdp j+1))):=by ring
  _<=3*(t+1)*(100050*(a.d.wt j)^2):=Nat.mul_le_mul_left _ (qIa _ (a.d.unit j hj))
  _=3*(t+1)*100050*(a.d.wt j)^2:=by ring
theorem qCU (t:ℕ):2500000*(6*a.uf3 t)<=3*(t+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>a.wmp t hj
theorem uDPw {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)<=
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.wmp 362279250 (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have hm:a.wdp k=14100:=by unfold wdp scale;rw[hw]
 have htri:=uk8 14100 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP4 {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)<=
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.wmp 362279250 (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have hm:a.wdp k=20000:=by unfold wdp scale;rw[hw]
 have htri:=uk8 20000 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
def ulr (v:Option L) (f g:List L->L[X]) (k:List L):Center L:=
 ⟨v,f k,g k,(a.past k).card,∑j∈a.past k,a.wdp j,a.wdp k⟩
theorem through {b:Box} (v:Option L) (f g:List L->L[X]) (c:Col b->L)
 (i:K) (z:L) (P:L[X])
 (ok:∀k∈a.d.keys,Rows (fiber c v z) ((a.ulr v f g k).atZ z)
  (a.past k).card (∑j∈a.past k,a.wdp j) (a.wdp k))
 (hit:∀k∈a.d.keys,a.scored i k->(X:L[X])^((a.past k).card+1)∣P-(f k+C z*g k)):
 (X:L[X])^(a.ugd i)∣(fiber c v z).eval P:=by
 apply Order.eval (h:=(a.wmR i).card)
 apply ug2.path a.wdp List.length (fun k=>f k+C z*g k) P (fiber c v z) (a.wmR i)
 ·intro k hk j hj he
  have x:=(Finset.mem_filter.mp hk).2.2
  have y:=(Finset.mem_filter.mp hj).2.2
  refine List.ext_get he ?_
  intro l h g
  exact (x ⟨l,h⟩).symm.trans (y ⟨l,g⟩)
 intro k hk
 obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw[a.juy s]
 exact ⟨ok _ m,hit _ m s⟩
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
def J60 (D:ubN) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
def uko (D:ubN):Finset I:=
 Finset.univ.filter fun i=>D.k i=3
def ugf (D:ubN) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)≠0
theorem uv0 (D:ubN) (t:K[X]):(ugf D t).card+ucL D t=D.n1:=by
 unfold ugf ucL ubN.n1
 have e:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i=>D.k i=1)
  (fun i=>t.eval (BinaryIRSProfile.domain i)=0)
 simp only[Finset.filter_filter] at e
 rw[add_comm] at e
 exact e
abbrev zkb (M:Finset L):Type:=
 (Σ v:places M,(b.d v.val).d.keys) ⊕ (Z₀ ⊕ J60 D t)
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def usy (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.d z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVR (M:Finset L):
 ug2.wk0 362279250 (b.usy f h u₀ u₁ M)=
  (∑v∈places M,(b.d v).uf3 362279250)+
  Z₀.card*Fintype.card (TriangleT 11150 362279250)+
  ucL D t*Fintype.card (TriangleT 20000 362279250):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.usy f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.usy f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.usy f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
  smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).wdp x_2.val) 362279250))=
  ∑v∈places M,(b.d v).uf3 362279250:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.d v).uf3 362279250)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).wdp k) 362279250))
 rw[hL]
include w
theorem FIo (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.d v).uf3 362279250))+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*D.n3<=
  3*(362279250+1)*100050*b.funds M:=by
 let Creg:=3*(362279250+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(362279250+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.d v).uf3 362279250))+Creg*(regular D).card+C3*D.n3<=_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).uDPw mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).uDP4 mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).qCU 362279250
theorem utq (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:Range (b.funds M) D.n0 (ucL D t) r.natDegree
  (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=crate (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.usy f h u₀ u₁ M)+
  Fintype.card (we8 2790 (B.W+362279250*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply qqB a
 dsimp only[crate]
 rw[b.uBVR,zn]
 have sv:=b.FIo w cl kcap
 have htn:=uk8 11150 362279250 (by decide)
 have htj:=uk8 20000 362279250 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))=D.n0*(3*11150*(11150+1)*(362279250+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))
   =D.n0*(6*Fintype.card (TriangleT 11150 362279250)+(11150-1)*11150*(11150+1)):=by ring
   _=_:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 362279250))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(362279250+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 362279250))+ucL D t*((20000-1)*20000*(20000+1))
   =ucL D t*(6*Fintype.card (TriangleT 20000 362279250)+(20000-1)*20000*(20000+1)):=by ring
   _=_:=by rw[htj]
 linarith only[sv,hn,hj]
theorem uCOy
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.usy f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.wdp,uc7.uoA,
  Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOq
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.wdp,uc7.uoA,
  Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOi
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050<=k/\∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).wdp [y D i],by unfold uc7.wdp scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.uoA,
  Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOa (i:I) (hi:i∈Z₀):
 ∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCO6 (i:I) (hi:i∈J60 D t):
 ∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def ukJ (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def u5d (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.d none).ugd i
 | some v=>(b.d (some v)).ugd i+ukJ T 11150 v+ukJ (J60 D t) 20000 v
def uks (M:Finset L):=(M.filter (fun v=>(b.d (some v)).d.keys.Nonempty))∪Finset.univ.image x
theorem FUJ (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5d T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5d,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBS8 (M:Finset L)
 (h:Range (b.funds M) D.n0 (ucL D t) r.natDegree
  (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
   (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uAv2 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
theorem u47 {T:Finset I} (cost:ℕ) (grid:Finset.univ.image x⊆M):
 (∑v∈M,ukJ T cost v)=cost*T.card:=by
 have sub:T.image x⊆M:=(Finset.image_mono x (Finset.subset_univ T)).trans grid
 unfold ukJ
 rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ wfr,smul_eq_mul,mul_comm]
include w in
theorem uBjA (T:Finset I) (i:K):
 b.reward M i+5*(11150*T.card+20000*ucL D t)<=
  5*(b.u5d T i none+∑v∈M,b.u5d T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.d v).ugd i)] at z
 change b.reward M i<=_ at z
 simp only[u5d,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.d none).ugd i+
  ((∑v∈M,(b.d (some v)).ugd i)+11150*T.card+20000*ucL D t))
 omega
def umM (A:L[X]):Option L->L[X]
 | none=>reflect 1048575 A
 | some v=>taylor v A
theorem usx {B:Box} {c:Col B->L} {u₀ u₁:I->K} {z:L} {A:L[X]} {i:I} {m:ℕ}
 (hit:A.eval (x i)=ι (u₀ i)+z*ι (u₁ i))
 (a:Rows (fiber c (some (x i)) z) ((Mark (x i) (ι (u₀ i)) (ι (u₁ i)) m).atZ z) 0 0 m):
 (X:L[X])^m∣(fiber c (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber c (some (x i)) z) (taylor (x i) A) 0 0:=fun j=>by simp
 rw[<-Nat.zero_add m]
 apply (n.step a ?_).eval
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,hit]
 simp[Center.atZ,Mark]
end
section
def uhC {F:Type} [Field F] (z:K->F) (P:K->F[X]) (a b c:K):F[X]:=
 C (z b-z a)*P c-C (z c-z a)*P b+C (z c-z b)*P a
theorem uDyy (z:K->K) (P:K->K[X]) (a b c:K) (v:Option L):
 umM ((uhC z P a b c).map ι) v=
 uhC (fun i=>ι (z i)) (fun i=>umM ((P i).map ι) v) a b c:=by
 cases v<;>simp only[uhC,umM,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
  map_C,map_sub,map_add,taylor_mul,taylor_C,reflect_add,reflect_sub]
 simp only[<-map_sub C,reflect_C_mul]
theorem uDyx (z:K->L) (P:K->L[X]) (Q:K->Prop) (n:ℕ) (inj:Function.Injective z)
 (ok:∀a b c,Q a->Q b->Q c->a≠b->(X:L[X])^n∣uhC z P a b c):
 ∃f h:L[X],∀y,Q y->(X:L[X])^n∣P y-(f+C (z y)*h):=by
 by_cases e:∃a b,Q a/\Q b/\a≠b
 ·obtain ⟨a,b,ha,hb,ne⟩:=e
  let d:=z b-z a
  have dn:d≠0:=sub_ne_zero.mpr (fun h=>ne (inj h.symm))
  let h:=C d⁻¹*(P b-P a)
  refine ⟨P a-C (z a)*h,h,?_⟩
  intro c hc
  have eq:C d*(P c-(P a-C (z a)*h+C (z c)*h))=uhC z P a b c:=by
   have he:C d*h=P b-P a:=by unfold h;rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ dn,map_one,one_mul]
   unfold uhC
   rw[map_sub,map_sub,map_sub]
   unfold d at he
   rw[map_sub] at he
   linear_combination (C (z a)-C (z c))*he
  have d0:=dvd_mul_of_dvd_right (ok a b c ha hb hc ne) (C d⁻¹)
  rw[<-eq,<-mul_assoc,<-map_mul,inv_mul_cancel₀ dn,map_one,one_mul] at d0
  exact d0
 by_cases m:∃a,Q a
 ·obtain ⟨a,ha⟩:=m
  refine ⟨P a,0,?_⟩
  intro c hc
  have eq:c=a:=by by_contra ne;exact e ⟨c,a,hc,ha,ne⟩
  simp[eq]
 exact ⟨0,0,fun y hy=>False.elim (m ⟨y,hy⟩)⟩
theorem top60 (P:K[X]) (n:ℕ) (a:P≠0->P.natDegree+n<=1048575):
 (X:L[X])^n∣umM (P.map ι) none:=by
 by_cases e:P=0
 ·simp[umM,e]
 have ht:=a e
 rw[umM,X_pow_dvd_iff]
 intro j hj
 rw[coeff_reflect,revAt_le (by omega)]
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_map]
 omega
theorem uCDN (P:K[X]) (n:ℕ) (v:L) (a:P≠0->n<=ord v P):
 (X:L[X])^n∣umM (P.map ι) (some v):=by
 by_cases e:P=0
 ·simp[umM,e]
 exact (uqU _ _ _).mpr ((pow_dvd_pow _ (a e)).trans (pow_rootMultiplicity_dvd _ _))
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zBH (M:Finset L):=crate (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
def uAni (M:Finset L) (i:K) (z:L) (A:L[X]):Prop:=
 ∀v∈places M,∀k∈(b.d v).d.keys,(b.d v).scored i k->
 (X:L[X])^(((b.d v).past k).card+1)∣umM A v-(f v k+C z*h v k)
structure wib (M:Finset L) (i:K) (z:L) (A:L[X]) (T:Finset I):Prop where
 matchKey:b.uAni f h M i z A
 sub:T⊆Z₀
 avoid:∀j∈T,D.k j=0/\(b.d (some (x j))).ugd i=0
 both:∀j∈T∪J60 D t,A.eval (x j)=ι (u₀ j)+z*ι (u₁ j)
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAZ
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.usy f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5d T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.d v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.d v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5d,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).ugd i=0:=by
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhI (N:Motion L (b.zBH M)) (m:N.m=2790)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zBH M)->L}
 (check:Meets (b.usy f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zBH M).W<b.reward M i+5*(11150*T.card+20000*ucL D t+2790*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5d T i)
  (fun x hx e=>ex x (b.FUJ T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAZ f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAZ f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjA w T i
 rw[m]
 omega
end
section
/- The selected native pole account, with the exact same funds and
    reward as Ftk. The loss coordinate is independent of the pole deck. -/
include w in
theorem cost77 (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D) (tp:uh7 D t)
 (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (sd:k+(S i).natDegree<=r.natDegree) :
 Ledger77.Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree
  u.natDegree ix (ukt D r t u) (ucL D t) l k (ukG t) (zbu D t) g.natDegree b.l
  (S i).natDegree (good D P S t i Z₀) (b.funds M) (b.reward M i) 0:=by
 have money:=b.zcJ w ct
 have earned:=(b.right w i hi).1
 have cz:b.charge=0:=by simp [charge,b.cz]
 rw [cz,mul_zero,add_zero,eq] at money
 rw [cz,add_zero,wkd,cover] at earned
 have wf:5242874<=D.W_F:=by
  have sz:=D.hWF_lo
  norm_num [wY] at sz
  omega
 have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have cap:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 have qd:g.natDegree+zbu D t<=t.natDegree:=by
  unfold zbu
  clear * - gd cap
  omega
 exact Ledger77.ofPole (back:=back49 D r t u) wf sd qd b.lc (ugW.uBVz ct tp) money earned
include w in
theorem taperCost77 (b:Taper44 U D P S r t u g ix Z₀) (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D) (tp:uh7 D t)
 (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (sd:k+(S i).natDegree<=r.natDegree) :
 Ledger77.Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree
  u.natDegree ix (ukt D r t u) (ucL D t) l k (ukG t) (zbu D t) g.natDegree b.l
  (S i).natDegree (Taper44.good D P S t i Z₀) (b.funds M) (b.reward M i) 18000000:=by
 have money:=b.zcJ w ct
 have earned:=(b.right w i hi).1
 have cz:b.charge=0:=by simp [Taper44.charge,b.cz]
 rw [cz,mul_zero,add_zero,eq] at money
 rw [cz,add_zero,wkd,cover] at earned
 have wf:5242874<=D.W_F:=by
  have sz:=D.hWF_lo
  norm_num [wY] at sz
  omega
 have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have cap:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 have qd:g.natDegree+zbu D t<=t.natDegree:=by
  unfold zbu
  clear * - gd cap
  omega
 exact Ledger77.ofPole44 (back:=back49 D r t u) wf sd qd b.lc (ugW.uBVz ct tp) money earned
def qAE (M:Finset L):Prop:=
 Range (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Ftk {Q:ℕ->ℕ->Prop} (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:zaS D r t u ix Q) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476740<=good D P S t i Z₀+l+ucL D t)
 (no:Q l k):
 b.qAE M/\5*(b.zBH M).W<b.reward M i+5*(11150*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 have large:2074000<=(regular D).card+D.n3:=by
  have a0:D.n0+D.n1<=19610:=by exact_mod_cast pay.base.2.2.1
  have sz:=wvs D
  omega
 refine uBll220 (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2 large
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 clear*-er ok
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def cap60 (q:ℕ):CapWitness:=
 ⟨true,1159,9828572482,140,112,428053,11914885771,(if q=1 then 21741361101 else 37526368900),0,0⟩
theorem uBkV {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card<=14100*1476740+303512000)
 (k0:∀i∈z0,11150<=v i) (k1:∀i∈z1,4050<=v i) (k2:∀i:I,i∉z0->i∉z1->14100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1476740)<=303512000:=by
 have lb (i:I):14100<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)<=2950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)<=10050*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem pay60 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.qAE M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*362279250)
 (wt:ubm Q wY<=(b.zBH M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11150<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4050<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->14100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (ceiling ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+10050*(ugf D t).card<=14100*1476740+303512000:=by
  rw[z0c]
  change ubm Q wY<=level _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*362279250) 21500000000 303512000
   (cap60 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkV (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end UnitLine60
end
