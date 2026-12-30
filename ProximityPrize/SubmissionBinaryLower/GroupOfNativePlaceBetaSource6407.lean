import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ueD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubY ucP ucB
open ubY.ubh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma uAgx (D:ubN)(i j:Fin 3):
  (D.gj i*D.gj j).derivative=(D.Cj i*D.Bj j+D.Cj j*D.Bj i).comp (X^2):=by
 rw[derivative_mul,ulj,ulj];unfold ubN.gj;rw[add_comp,mul_comp,mul_comp];linear_combination CharTwo.add_self_eq_zero (X*(D.Bj i).comp (X^2)*(D.Bj j).comp (X^2))
lemma uuj {D:ubN}(S:ubh D):
  let δ:=S.p.comp (X^2)
  (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) /\
  (D.gj 2*D.gj 0).derivative=δ*S.M20.comp (X^2) /\
  (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2):=by
 dsimp only;refine ⟨?_,?_,?_⟩
 .rw[uAgx,<-mul_comp,S.u2d]
 .rw[uAgx,<-mul_comp,S.u5B]
 .rw[uAgx,<-mul_comp,S.u5A]
lemma uCZN {D:ubN}(S:ubh D)(q:K[X])(c:q≠0)(b:q^2=(D.gj 2*D.gj 1).derivative):
  2*q.natDegree=(S.p.comp (X^2)).natDegree+2*S.M21.natDegree:=by
 have e:=b.trans (uuj S).1;have a:(S.p.comp (X^2))*S.M21.comp (X^2)≠0:=e ▸ pow_ne_zero 2 c;have n:=congrArg natDegree e
 rw[natDegree_pow,natDegree_mul (left_ne_zero_of_mul a) (right_ne_zero_of_mul a),
  ujX S.M21] at n
 exact n
section Abstract
variable {F:Type*} [Field F] [CharP F 2]
lemma k_square (d p q r M k c b a Q:F)(f:p^2=d*b)(g:q^2=d*c)(h:r^2=d*a)(i:Q=b^2+c*a)(e:M^2*k=p^2+q*r):
  M^4*k^2=d^2*Q:=by
 calc
  _=(M^2*k)^2:=by ring
  _=_:=by rw[e,add_pow_char _ _ 2,mul_pow,f,g,h,i];ring
lemma uBdr (d n q r v b a P:F)(h:d≠0)(g:v=n/d)(c:q^2=d*b)(e:r^2=d*a)(f:P=d^4*a+n^4*b):
  d^4*(r+q*v^2)^2=d*P:=by
 rw[add_pow_char _ _ 2,mul_pow,e,c,g,f];field_simp
lemma uDLn (d n q r v b a P M e:F)(c:d≠0)(l:M≠0)(k:v=n/d)(g:q^2=d*b)(i:r^2=d*a)(j:P=d^4*a+n^4*b)(f:e=(r+q*v^2)/M^2):
  d^3*M^4*e^2=P:=by
 have h:=uBdr d n q r v b a P c k g i j
 apply mul_left_cancel₀ c
 calc
  _=d^4*(r+q*v^2)^2:=by rw[f];field_simp
  _=_:=h
end Abstract
lemma uA9Y {D:ubN}(S:ubh D):
  S.Q2.comp (X^2)=
   (S.M20.comp (X^2))^2+S.M21.comp (X^2)*S.M10.comp (X^2):=by
 unfold ubh.Q2;rw[add_comp,pow_comp,mul_comp]
lemma uAVc {D:ubN}(S:ubh D):
  S.P0.comp (X^2)=
   (S.p.comp (X^2))^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2):=by
 unfold ubh.P0;rw[add_comp,mul_comp,mul_comp,pow_comp,pow_comp,S.uABh];ring
private lemma uCZz {D:ubN}(S:ubh D):
  planeMap (S.p.comp (X^2))≠0:=by
 intro z
 have a:S.p.comp (X^2)=0:=
  IsFractionRing.injective K[X] E (z.trans (map_zero planeMap).symm)
 exact S.hp ((uhb _).mp a)
lemma u4q {D:ubN}(S:ubh D)(p q r M k:E)(a:p^2=planeMap (D.gj 2*D.gj 0).derivative)(b:q^2=planeMap (D.gj 2*D.gj 1).derivative)(c:r^2=planeMap (D.gj 1*D.gj 0).derivative)(e:M^2*k=p^2+q*r):
  M^4*k^2=(planeMap (S.p.comp (X^2)))^2*planeMap (S.Q2.comp (X^2)):=by
 obtain ⟨ab,ac,bc⟩:=uuj S;rw[ac,map_mul] at a;rw[ab,map_mul] at b;rw[bc,map_mul] at c;have d:=congrArg planeMap (uA9Y S);simp only[map_add,map_mul,map_pow] at d;exact k_square _ p q r M k _ _ _ _ a b c d e
lemma uAVL {D:ubN}(S:ubh D)(q r M e:E)(c:M≠0)(a:q^2=planeMap (D.gj 2*D.gj 1).derivative)(b:r^2=planeMap (D.gj 1*D.gj 0).derivative)(d:e=(r+q*(planeValue S)^2)/M^2):
  (planeMap (S.p.comp (X^2)))^3*M^4*e^2=planeMap (S.P0.comp (X^2)):=by
 obtain ⟨ab,_,bc⟩:=uuj S;rw[ab,map_mul] at a;rw[bc,map_mul] at b;have p0:=congrArg planeMap (uAVc S);simp only[map_add,map_mul,map_pow] at p0
 exact uDLn _ _ q r _ _ _ _ M e
  (uCZz S) c rfl a b p0 d
end ProximityPrize.SubmissionBinaryLower.ueD
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.ubN ujA
open ueD ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open uby
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def ugY (D:ubN):Finset I:=
 Finset.univ.filter fun i=> 2<= D.k i
lemma uk0 (D:ubN):(ugY D).card=D.n2+D.n3:=by
 let b:=(Finset.univ:Finset I).filter fun i=> D.k i=2
 let a:=(Finset.univ:Finset I).filter fun i=> 3<= D.k i
 have c:ugY D=b ∪ a:=by
  ext i;simp only[ugY,b,a,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union];omega
 have d:Disjoint b a:=Finset.disjoint_left.mpr (fun i h₂ h₃=> by
  have p:=(Finset.mem_filter.mp h₂).2;have q:=(Finset.mem_filter.mp h₃).2;omega)
 rw[c,Finset.card_union_of_disjoint d]
 have t:b.card=D.n2:=by
  unfold n2;apply congrArg Finset.card;ext i;simp only[b,Finset.mem_filter]
 have h:a.card=D.n3:=by
  unfold n3;apply congrArg Finset.card;ext i;simp only[a,Finset.mem_filter]
 rw[t,h]
lemma upT {D:ubN}(i:I)(a:2<= D.k i):
  (D.gj 1).eval (BinaryIRSProfile.domain i)=0:=by
 apply dvd_iff_isRoot.mp;rw[<- pow_one (X-C (BinaryIRSProfile.domain i))];exact (pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans (ul2 (D:=D) i)
lemma uAGj {D:ubN}(e:D.gj 1≠0)(l:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  (D.gj 2*D.gj 1).derivative≠0:=by
 intro deriv;let a:=D.gj 2;let b:=D.gj 1;obtain ⟨g,sq⟩:=(uiP (a*b)).mp deriv
 have n:g≠0:=by
  intro h;rw[h,zero_pow (by decide:2≠0)] at sq
  exact (mul_ne_zero D.ucc e) sq
 let c:=ugY D
 have j (i:I) (hi:i∈c):(X-C (BinaryIRSProfile.domain i))^1∣g:=by
  let x:=BinaryIRSProfile.domain i;have r:2<=D.k i:=(Finset.mem_filter.mp hi).2;have m:=upT i r;have v:=congrArg (eval x) sq;rw[eval_mul,eval_pow,m,mul_zero] at v;rw[pow_one];exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v.symm)
 have f:=utE c BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective g n (fun _=> 1) j
 have s:D.n2+D.n3<=g.natDegree:=by
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,c,uk0] using f
 have d:=congrArg natDegree sq;rw[natDegree_mul D.ucc e,natDegree_pow] at d;have o:=D.uh3 2;have p:=D.uh3 1;have q:=D.hWF_lo;have num:=D.n_sum_eq_N;norm_num[wY,N] at l o p q num;omega
lemma uA9X {D:ubN}(S:ubh D)(b:D.gj 1≠0)(a:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):S.M21≠0:=by
 intro m;have p:=(uuj S).1;rw[m,zero_comp,mul_zero] at p;exact uAGj b a p
lemma uAVd {D:ubN}(S:ubh D)(a:D.gj 1=0):
  S.P0=0:=by
 let δ:=S.p.comp (X^2);have b:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 obtain ⟨ab,_,bc⟩:=uuj S;change (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) at ab;change (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) at bc;rw[a,mul_zero,derivative_zero] at ab;rw[a,zero_mul,derivative_zero] at bc;have d:=(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left b);have c:=(uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left b);apply (uhb _).mp;simp only[uAVc S,d,c,zero_comp,mul_zero,add_zero]
lemma uABN {D:ubN}(c:D.gj 1≠0)(b:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  ∃ p q r:K[X],q≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative:=by
 have a (A:K[X]): ∃ Q:K[X],A.derivative=Q^2:=
  (uiP _).mp (ukK A)
 obtain ⟨p,hp⟩:=a (D.gj 2*D.gj 0);obtain ⟨q,hq⟩:=a (D.gj 2*D.gj 1);obtain ⟨r,hr⟩:=a (D.gj 1*D.gj 0);have d:q≠0:=fun z=> uAGj c b (by rw[hq,z,zero_pow (by decide)])
 exact ⟨p,q,r,d,hp.symm,hq.symm,hr.symm⟩
end
section
open Polynomial ubY ubY.ubN ucP
open ucB ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
noncomputable def udN (D:ubN):E:=
 planeMap (D.gj 2*D.gj 1)/planeMap Ndom
lemma uCZo {D:ubN}(j:D.gj 1≠0)(n:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(q:K[X])(p:q^2=(D.gj 2*D.gj 1).derivative)(s:rationalDerivative (udN D)≠0)(L:E)(m:L^2=planeMap q/rationalOdd (udN D))(aa:rationalDerivative L=0):
  ∃ d e Mn:K[X],d≠0/\e≠0/\IsCoprime d e/\L=(planeMap d/planeMap e)^2 /\
   Mn=Ndom*e^8+d^8/\Mn.derivative=C (Ndom.coeff 1)*e^8/\Squarefree Mn /\
   d.natDegree=262144+e.natDegree/\8*e.natDegree+1<= Mn.natDegree /\
   let a:=rationalOdd (udN D)/(planeMap e)^4
   planeMap q=a*(planeMap d)^4 /\
    planeMap (C (Ndom.coeff 1))*udN D=a^2*planeMap Mn /\
    (q.natDegree:ℤ)=1048576+spatialDegree a+4*e.natDegree:=by
 let f:=udN D;let O:=rationalOdd f;have h:O≠0:=fun z=> s (by change O^2=0;simp[z])
 have b (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have r:q≠0:=fun z=> uAGj j n (by rw[<- p,z,zero_pow (by decide)])
 have c:=udu;have Mn:Ndom≠0:=fun z=> by rw[z,natDegree_zero] at c;omega
 have o:=b _ Mn;have k:=mul_ne_zero D.ucc j;have fn:f≠0:=div_ne_zero (b _ k) o
 have ac:planeMap Ndom*f=planeMap (D.gj 2*D.gj 1):=by
  unfold f udN;field_simp
 have l:rationalDerivative (planeMap Ndom*f)=(planeMap q)^2:=by
  rw[ac,ufU,<- p,map_pow]
 obtain ⟨Mdot,lam_ne,_⟩:=ue4
 obtain ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,qform',src⟩:=uBU9
  Ndom (Ndom.coeff 1) lam_ne (planeMap q) O f L h (b _ r) Mdot rfl l m aa
 let a:=O/(planeMap e)^4
 have y:spatialDegree f<(Ndom.natDegree:ℤ)+2*spatialDegree O:=by
  let g:=(ugY D).map BinaryIRSProfile.domain
  have ph (x:K) (hx:x∈g):((D.gj 2*D.gj 1)).eval x=0:=by
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx;rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
  have mh (x:K) (hx:x∈g):Ndom.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx;exact ujw i
  have t:=uAcv (D.gj 2*D.gj 1) Ndom Mn O h rfl g ph mh;simp only[g,Finset.card_map,uk0,c] at t;have v:=D.uh3 2;have w:=D.uh3 1;have lo:=D.hWF_lo;have ab:=D.n_sum_eq_N;change (D.gj 2).natDegree<= D.W_F+1-5242875 at v;change (D.gj 1).natDegree<= D.W_F+1-3145725 at w;change 5242875<= D.W_F+1 at lo;change D.n0+D.n1+D.n2+D.n3=2097152 at ab;change D.W_F+1-5242875+2*(D.n0+D.n1)<531402 at n;change spatialDegree (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)<_
  rw[ufz (b _ k) o,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.ucc j,c]
  omega
 have ad:(planeMap q)^2=planeMap (C (Ndom.coeff 1))*f+planeMap Ndom*O^2:=by
  rw[<- l,ugO,ufU,Mdot]
  rfl
 have qr:planeMap q/O=(planeMap d/planeMap e)^4:=by
  rw[<- m,le,<- pow_mul]
 obtain ⟨dd,md,dq⟩:=uBU8 Ndom d e MnPoly (Ndom.coeff 1) lam_ne
  (planeMap q) O f (b _ r) h fn dn en Mn ad qr c Md y
 have ae:spatialDegree a=spatialDegree O-4*e.natDegree:=by
  unfold a;rw[ufz h (pow_ne_zero 4 (b _ en)),udA (b _ en),spatialDegree_algebraMap];norm_num
 rw[spatialDegree_algebraMap] at dq;refine ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,dd,md,qform',src,?_⟩;change (q.natDegree:ℤ)=1048576+spatialDegree a+4*e.natDegree;omega
