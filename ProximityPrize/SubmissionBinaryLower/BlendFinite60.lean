import ProximityPrize.SubmissionBinaryLower.BlendStamp60
set_option Elab.async false
set_option linter.all false
section UnitBlendPatch60
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD ucD.Jet49 FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])}(N:Native (F:=L) d)
include N in
lemma jetVar {A h f J:BiPoly L} {y:Fr}(s:ℕ)(c:L)(j:h=C X*A+J)(yy:high 0 y)(g:high 1 (y+φ (C c)))(a:high (s+1) (V(y) h))(b:high (s+2) (V(y) J))(e:V(y) h*d.d1 y=V(y) f):
  high (3*s+4) (V(y) h^3*d.d2 y+V(y) (modQ A f h c)):=by
  have i:=(usU N yy).2;have t:=markTaylor N c g
  have he:V(y) h=φ X*V(y) A+V(y) J:=by
   simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) j
  have hi:high s (V(y) A):=by
   apply peel
   have ee:φ X*V(y) A=V(y) h+V(y) J:=by
    rw[he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[ee];exact a.add (b.down (by omega))
  have l:=high.mul (high.pow b 2) i;have k:=high.mul (high.pow hi 2) t;have z:=high.mul a (high.add (high.down l (show s*2+3<=(s+2)*2+0 by omega)) k)
  rw[show s+1+(s*2+3)=3*s+4 by omega] at z
  convert z using 1
  rw[modQ,map_mul,map_pow,map_add,map_mul,map_mul,map_add];simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *;rw[<-e,he]
  linear_combination (φ X*eval₂ φ y A*eval₂ φ y J*
   (φ X*eval₂ φ y A+eval₂ φ y J)*d.d2 y)*CharTwo.two_eq_zero (R:=Fr)
variable {h f B g:BiPoly L} {a b c:L[X]} {α:L} {m e:ℕ}
lemma peak3 [Fintype I](d:h=C a*X^4+C b*X^2+C c)(s:h.natDegree<=4)(l:X∣b)(e:I-> Prop)(y:I-> Fr)(r:I->ℕ)(g:∀i,e i-> high 0 (y i)/\high 1 (y i+φ (C α)))(k:∀i,e i-> high (r i) (V(y i) h))(n:∀i,e i-> 3<=r i)(i:I)(f:e i)(m:¬high 4 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,e j-> high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=valSum d 1 (g i f).2 ((k i f).down (by have:=n i f;omega))
  rw[scalarVal d] at t;simpa only [pow_one] using unpoly t
 have v:X^2∣b-> ¬X^4∣h.eval (C α):=by
  intro o z;apply m;have p1:=(hpoly o).mul ((g i f).2.pow 2);have p2:=(high.basic a).mul ((g i f).2.pow 4);have p:=(p1.down (show 4<=_ by decide)).add (p2.down (by decide))
  rw[crossSum d,scalarVal d] at p;have w:=p.add (hpoly z);rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at w
 obtain ⟨T,te,peak⟩:=valPeak d l v e y r g k;obtain ⟨A,ad,eq⟩:=uA22 d s l h0 te;refine ⟨A,_,ad,eq,?_⟩;intro j hj;have q:=(high.basic a).mul (peak j hj);rw[zero_add] at q;simpa only [liftRest,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
lemma peak1 (d:h=C a*X^4+C b*X^2+C c)(w:h.natDegree<=4)(f:I-> Prop)(y:I-> Fr)(r:I->ℕ)(g:∀i,f i-> high 0 (y i)/\high 1 (y i+φ (C α)))(m:∀i,f i-> high (r i) (V(y i) h))(s:∀i,f i-> 1<=r i)(i:I)(l:f i)(o:¬high 2 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,f j-> high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=valSum d 1 (g i l).2 ((m i l).down (s i l));rw[scalarVal d] at t;simpa only [pow_one] using unpoly t
 have t:h.map (evalRingHom 0)=(C (a.eval 0))*(X+C α)^4+C (b.eval 0)*(X+C α)^2:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,d] at h0;simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow] at h0
  have e:c.eval 0=a.eval 0*α^4+b.eval 0*α^2:=by
   rw[add_comm,<-CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
  rw[d]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
    coe_evalRingHom,e]
  have n (p q:L[X]):(p+q)^2=p^2+q^2:=by
   linear_combination (p*q)*CharTwo.two_eq_zero (R:=L[X])
  rw[show (X+C α)^4=((X+C α)^2)^2 by ring,n,n,map_add,map_mul,map_mul,map_pow,map_pow];ring
 obtain ⟨A,ad,eq⟩:=uBOF w;refine ⟨A,_,ad,eq,?_⟩;intro j hj
 have x:r j<=1:=by
  by_contra! z
  apply o
  have v:high 1 (y i+y j):=by
   have k:=(g i l).2.add (g j hj).2;rwa [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at k
  have u:=((high.basic b).mul (v.pow 2)).add (((high.basic a).mul (v.pow 4)).down (by decide))
  rw[crossSum d] at u;have k:=u.add ((m j hj).down (by omega))
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at k
 rw[splitH,<-Polynomial.map_map,t]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
   map_mul,map_pow,map_add,coe_eval₂RingHom,eval₂_X,eval₂_C]
 exact (((high.basic (C (a.eval 0))).mul ((g j hj).2.pow 4)).down (by omega)).add
       (((high.basic (C (b.eval 0))).mul ((g j hj).2.pow 2)).down (by omega))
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
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])}(N:Native (F:=L) d)
variable {h f B g:BiPoly L} {a b c:L[X]} {m e:ℕ}
include N in
lemma markPaid [Fintype I](α:L)(P Q:I-> L[X])(y:I-> Fr)(r:I->ℕ)(w:ℕ)(n:h=C a*X^4+C b*X^2+C c)(m:h.natDegree<=4)(v:f.natDegree<=5)(x:∀i,(Q i).eval 0≠0)(q:∀i,φ (Q i)*y i=φ (P i))(s:∀i,V(y i) h*d.d1 (y i)=V(y i) f)(k:∀i,high (r i) (V(y i) h))(top:∀i,¬ high (r i+1) (V(y i) h))(o:w=0\/w=2\/w=4/\X∣b)(l:∀i,(P i).eval 0=α*(Q i).eval 0-> w<=r i+1):
 ∃J:BiPoly L,J.natDegree<=13/\∀i,(P i).eval 0=α*(Q i).eval 0->
  high (2*r i+w) (V(y i) h^3*d.d2 (y i)+V(y i) J):=by
 let e:=fun i=>(P i).eval 0=α*(Q i).eval 0
 have g (i:I) (hi:e i):high 0 (y i)/\high 1 (y i+φ (C α)):=finiteHit (Or.inr (x i)) hi (q i)
 by_cases ex:∃i,e i/\r i<w
 case neg=>
  refine ⟨0,by simp,fun i hi=>?_⟩
  have h:w<=r i:=le_of_not_gt (fun t=>ex ⟨i,hi,t⟩)
  rw[map_zero,add_zero];exact (((k i).pow 3).mul (usU N (g i hi).1).2).down (by omega)
 obtain ⟨i,hi,lt⟩:=ex;have u:=l i hi
 have p:∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,e j-> high (r j+1) (V(y j) J):=by
  rcases o with rfl|rfl|⟨rfl,b0⟩
  .omega
  .exact peak1 n m e y r g (fun j _=>k j) (fun j ht=>by have:=l j ht;omega) i hi
    (by simpa only [show r i+1=2 by omega] using top i)
  .exact peak3 n m b0 e y r g (fun j _=>k j) (fun j ht=>by have:=l j ht;omega) i hi
    (by simpa only [show r i+1=4 by omega] using top i)
 obtain ⟨A,J,ad,eq,res⟩:=p;refine ⟨_,uAiW α ad v m,?_⟩;intro j hj;have z:=l j hj;have lo:2<=w:=by rcases o with h|h|h<;>omega
 exact (jetVar N (r j-1) α eq (g j hj).1 (g j hj).2 ((k j).down (by omega))
    ((res j hj).down (by omega)) (s j)).down (by omega)
include N in
lemma corr [Fintype I](α:L)(P Q:I-> L[X])(y:I-> Fr)(r k:I->ℕ)(w:ℕ)(ab:h=C a*X^4+C b*X^2+C c)(hd:h.natDegree<=4)(fd:f.natDegree<=5)(q:g.natDegree<=m)(p:B.natDegree<=e)(n:2*m+14<=e)(l:∀i,(Q i).eval 0≠0)(o:∀i,φ (Q i)*y i=φ (P i))(aa:∀i,V(y i) h*d.d1 (y i)=V(y i) f)(s:∀i,V(y i) B=V(y i) g^2*(V(y i) h^3*d.d2 (y i)))(v:∀i,high (r i) (V(y i) h))(top:∀i,¬ high (r i+1) (V(y i) h))(wd:w=0\/w=2\/w=4/\X∣b)(ac:∀i,(P i).eval 0=α*(Q i).eval 0-> w<=r i+1)(ke:∀i,k i=2*r i+(if (P i).eval 0=α*(Q i).eval 0 then w else 0)):
 Corrections g B m e P Q (fun i=>rootMultiplicity 0 (form g m (P i) (Q i))) k:=by
 obtain ⟨J,jd,bill⟩:=markPaid N α P Q y r w ab hd fd l o aa v top wd ac;have hn (i:I):Q i≠0:=by intro z;exact l i (by rw[z,eval_zero])
 have x (i:I):X^(rootMultiplicity 0 (form g m (P i) (Q i)))∣form g m (P i) (Q i):=by
  simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd (form g m (P i) (Q i)) 0
 intro i
 by_cases t:(P i).eval 0=α*(Q i).eval 0
 .obtain ⟨sz,dv1,be⟩:=patchSize q p n jd
  refine ⟨_,sz,dv1,be,?_⟩;intro j cr;have h:=sameHit (Or.inr (l i)) t cr;rw[ke,ite_eq_left h];exact chargeBound q p n jd (hn j) (o j) (s j) (x j) (bill _ h)
 have zd:(0:BiPoly L).natDegree<=13:=by simp
 obtain ⟨sz,dv1,be⟩:=patchSize q p n zd;refine ⟨_,sz,dv1,be,?_⟩;intro j cr
 have h:(P j).eval 0≠α*(Q j).eval 0:=by
  intro u;refine t (sameHit (Or.inr (l j)) u ?_);rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at cr ⊢;rw[mul_comm,<-cr,mul_comm]
 have h0:high 0 (y j):=by apply divreg (l j);rw[o];exact high.basic _
 rw[ke,ite_eq_right h,add_zero];apply chargeBound q p n zd (hn j) (o j) (s j) (x j);rw[map_zero,add_zero];exact (((v j).pow 3).mul (usU N h0).2).down (by omega)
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])}(NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])}(N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
def bill60 (D:ubN)(P Q:K[X])(v:L):ℕ:=
  2*r51 D P Q v+(if (μ P).eval v=u3w D v*(μ Q).eval v then uvq D v else 0)
lemma uAFt (D:ubN)(P Q:K[X])(a:Q≠0):
 Push.form (h D) 4 (μ P) (μ Q)=μ (liftH D P Q):=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr a;have b:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ q
 have k:Push.form D.f1 4 P Q=liftH D P Q:=by
  apply IsFractionRing.injective K[X] EK;rw[frmRat _ _ D.uhq.le a b,(hom51 D _ _ _ b.symm).1]
 rw[<-k,Push.form_map]
lemma uDBL (P Q:K[X]):
 liftRat K L (φ P/φ Q)=ψ (μ P)/ψ (μ Q):=by
 rw[map_div₀,unS,unS]
lemma uAjJ (D:ubN)(P Q:K[X])(v:L)(d:(μ Q).eval v≠0)(g:liftH D P Q≠0)(f:(h D).natDegree<=4):
 let y:=move v (ψ (μ P)/ψ (μ Q));let z:=V(y) ((h D).map (shifted v))
 high (r51 D P Q v) z/\¬high (r51 D P Q v+1) z:=by
 intro y z;have n:μ Q≠0:=fun e=>d (by rw[e,eval_zero])
 have b:Q≠0:=fun e=>n (by rw[e,map_zero])
 have i:μ (liftH D P Q)≠0:=udI.mapped g;have a:=congrArg (move v) (formFrac (h D) (μ P) (μ Q) n f);rw[uAFt _ _ _ b,map_mul,map_pow,move_eval,move_map v (μ Q),<-map_pow ψ] at a;change move v (ψ (μ (liftH D P Q)))=ψ ((taylor v (μ Q))^4)*z at a;constructor
 .apply divreg (Q:=(taylor v (μ Q))^4) (by rw[eval_pow,taylor_eval,zero_add];exact pow_ne_zero _ d)
  rw[<-a,move_map];exact hpoly ((uqU _ _ _).mpr (pow_rootMultiplicity_dvd _ _))
 intro r;have c:=high.mul (high.basic ((taylor v (μ Q))^4)) r;rw[zero_add,<-a] at c
 have j:rootMultiplicity v (μ (liftH D P Q))+1<=rootMultiplicity v (μ (liftH D P Q)):=
  (le_rootMultiplicity_iff i).mpr (high_power v c)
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])}(NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])}(N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
include NL in
lemma uBT7 (l:ChartNative47 D)(S:ubh D)(ad:∀i,D.k i<=3)(sh:Sheet w G J m e g A p₀ q₀)(ae:2*m+14<=e)(x:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (qn:∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0/\liftH D (P j) (Q j)≠0)
 (k:Option L→↥U->ℕ) (ke:∀i:↥U,k (some v) i=bill60 D (P i) (Q i) v):
 fixes w G J m e g A p₀ q₀ k (some v) /\
 covers w G m g p₀ q₀ k (some v) (4*(rootMultiplicity v (uho D):ℝ)+ur3 D v):=by
 let z:=u3w D v;let r (i:K):=r51 D (P i) (Q i) v;let B:=U.sup r;obtain ⟨c,an,hp,rn,rs,cf,ch,sect⟩:=uArd l v z U P Q B qn sol (fun i hi=>Finset.le_sup (f:=r) hi)
 obtain ⟨grid,n,o,inp,fee,cap,wd,mx⟩:=uDd7 l S ad v c an hp rn (near51 cf) (near51 ch)
 choose s sr sy st sm using fun j:↥U=>sect j j.property
 let y (i:↥U):=move v (ψ (μ (P i))/ψ (μ (Q i)));let p:=up w p₀ q₀ (some v);let q:=dn q₀ (some v)
 have qq (i:↥U):(q i).eval 0≠0:=by
  change (taylor v (μ (Q i))).eval 0≠0;rw[taylor_eval,zero_add];exact qn i i.property
 have ac (i:↥U):ψ (q i)*y i=ψ (p i):=by
  have b:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i);have t:=congrArg (move v) (mul_div_cancel₀ (ψ (μ (P i))) b);rw[map_mul,move_map,move_map] at t;exact t
 have aa (i:↥U):(p i).eval 0=z*(q i).eval 0↔(μ (P i)).eval v=z*(μ (Q i)).eval v:=by
  change (taylor v (μ (P i))).eval 0=z*(taylor v (μ (Q i))).eval 0↔_;rw[taylor_eval,taylor_eval,zero_add]
 have ex (i:↥U):high (r i) (V(y i) ((h D).map (shifted v)))/\
    ¬high (r i+1) (V(y i) ((h D).map (shifted v))):=
  uAjJ D _ _ v (qn i i.property) (sol i i.property).2 l.hc.le
 constructor
 .refine Blend.corr (f:=(f D).map (shifted v)) (g:=g.map (shifted v)) (B:=A.map (shifted v)) NL z p q y (fun i=>r i) (k (some v)) (uvq D v) (uBPT D v)
    (natDegree_map_le.trans l.hc.le) (natDegree_map_le.trans l.fc)
    (natDegree_map_le.trans sh.gd) (natDegree_map_le.trans sh.bd) ae qq ac ?_ ?_
    (fun i=>(ex i).1) (fun i=>(ex i).2) wd ?_ ?_
  .intro i
   have d:=congrArg (move v) (x i).1;rw[map_mul,move_eval,move_eval,(u4s NL v _).1] at d;exact d.symm
  .intro i
   have d:=congrArg (move v) (x i).2
   rw[map_mul,map_mul,map_pow,map_pow,move_eval,move_eval,move_eval,(u4s NL v _).2,
    mul_assoc] at d
   exact d
  .intro i hi
   by_cases ab:0<uvq D v
   .have x:=(inp.2.2.2 (mx ab).1).1.first (s i) ((st i).mpr ((aa i).mp hi))
    have t:=(s i).step 0;rw[(s i).zero,x,zero_add] at t;have a:=(s i).leR (0+1);have b:(s i).r=r i:=sr i;have k:=(mx ab).2;omega
   omega
  .intro i
   rw[ke,bill60,if_congr (aa i) rfl rfl]
 refine Blend.span inp s p q y (C z) qq ac ?_ _ _ ?_ ?_ _ ?_
 .intro i
  have a:=sy i;rw[uDBL] at a;exact a
 .intro i
  rw[ke,bill60,fee,sr,if_congr (st i) rfl rfl]
  rfl
 .intro i;exact Nat.le_add_left _ _
 rw[rs];exact add_le_add le_rfl (by exact_mod_cast cap)
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendFinite60
