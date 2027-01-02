import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ueD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open lY Hv Fl
open lY.pX
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma fsZ(D:kA)(i j:Fin 3):
  (D.gj i*D.gj j).derivative=(D.Cj i*D.Bj j+D.Cj j*D.Bj i).comp (X^2):=by
 rw[derivative_mul,ulj,ulj]
 unfold kA.gj
 rw[add_comp,mul_comp,mul_comp]
 linear_combination CharTwo.add_self_eq_zero (X*(D.Bj i).comp (X^2)*(D.Bj j).comp (X^2))
lemma uuj{D:kA}(S:pX D):
  let δ:=S.p.comp (X^2)
  (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) /\
  (D.gj 2*D.gj 0).derivative=δ*S.M20.comp (X^2) /\
  (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2):=by
 dsimp only
 refine⟨?_,?_,?_⟩
 ·rw[fsZ,<-mul_comp,S.u2d]
 ·rw[fsZ,<-mul_comp,S.u5B]
 ·rw[fsZ,<-mul_comp,S.u5A]
lemma l4S{D:kA}(S:pX D)
  (q:K[X])(c:q≠0)(a:q^2=(D.gj 2*D.gj 1).derivative):
  2*q.natDegree=(S.p.comp (X^2)).natDegree+2*S.M21.natDegree:=by
 have e:=a.trans (uuj S).1
 have b:(S.p.comp (X^2))*S.M21.comp (X^2)≠0:=e ▸ pow_ne_zero 2 c
 have n:=congrArg natDegree e
 rw[natDegree_pow,natDegree_mul (left_ne_zero_of_mul b) (right_ne_zero_of_mul b),
  ujX S.M21] at n
 exact n
section Abstract
variable {F:Type*} [Field F] [CharP F 2]
lemma iNh(d p q r M k c b a Q:F)
  (f:p^2=d*b)(g:q^2=d*c)(h:r^2=d*a)
  (j:Q=b^2+c*a)(e:M^2*k=p^2+q*r):
  M^4*k^2=d^2*Q:=by
 calc
  _=(M^2*k)^2:=by ring
  _=_:=by rw[e,add_pow_char _ _ 2,mul_pow,f,g,h,j];ring
lemma lpR(d n q r v b a P:F)
  (h:d≠0)(g:v=n/d)(c:q^2=d*b)(e:r^2=d*a)
  (f:P=d^4*a+n^4*b):
  d^4*(r+q*v^2)^2=d*P:=by
 rw[add_pow_char _ _ 2,mul_pow,e,c,g,f]
 field_simp
lemma mm8(d n q r v b a P M e:F)
  (c:d≠0)(m:M≠0)(l:v=n/d)
  (g:q^2=d*b)(j:r^2=d*a)
  (k:P=d^4*a+n^4*b)(f:e=(r+q*v^2)/M^2):
  d^3*M^4*e^2=P:=by
 have h:=lpR d n q r v b a P c l g j k
 apply mul_left_cancel₀ c
 calc
  _=d^4*(r+q*v^2)^2:=by rw[f];field_simp
  _=_:=h
end Abstract
lemma hBR{D:kA}(S:pX D):
  S.Q2.comp (X^2)=
   (S.M20.comp (X^2))^2+S.M21.comp (X^2)*S.M10.comp (X^2):=by
 unfold pX.Q2
 rw[add_comp,pow_comp,mul_comp]
lemma egY{D:kA}(S:pX D):
  S.P0.comp (X^2)=
   (S.p.comp (X^2))^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2):=by
 unfold pX.P0
 rw[add_comp,mul_comp,mul_comp,pow_comp,pow_comp,S.cLZ]
 ring
private lemma l5t{D:kA}(S:pX D):
  ji (S.p.comp (X^2))≠0:=by
 intro z
 have a:S.p.comp (X^2)=0:=
  IsFractionRing.injective K[X] E (z.trans (map_zero ji).symm)
 exact S.hp ((uhb _).mp a)
lemma u4q{D:kA}(S:pX D)
  (p q r M k:E)(a:p^2=ji (D.gj 2*D.gj 0).derivative)
  (b:q^2=ji (D.gj 2*D.gj 1).derivative)
  (c:r^2=ji (D.gj 1*D.gj 0).derivative)
  (e:M^2*k=p^2+q*r):
  M^4*k^2=(ji (S.p.comp (X^2)))^2*ji (S.Q2.comp (X^2)):=by
 obtain⟨ab,ac,bc⟩:=uuj S
 rw[ac,map_mul] at a
 rw[ab,map_mul] at b
 rw[bc,map_mul] at c
 have d:=congrArg ji (hBR S)
 simp only[map_add,map_mul,map_pow] at d
 exact iNh _ p q r M k _ _ _ _ a b c d e
lemma egI{D:kA}(S:pX D)
  (q r M e:E)(d:M≠0)
  (a:q^2=ji (D.gj 2*D.gj 1).derivative)
  (b:r^2=ji (D.gj 1*D.gj 0).derivative)
  (f:e=(r+q*(Ec S)^2)/M^2):
  (ji (S.p.comp (X^2)))^3*M^4*e^2=ji (S.P0.comp (X^2)):=by
 obtain⟨ab,_,bc⟩:=uuj S
 rw[ab,map_mul] at a
 rw[bc,map_mul] at b
 have c:=congrArg ji (egY S)
 simp only[map_add,map_mul,map_pow] at c
 exact mm8 _ _ q r _ _ _ _ M e
  (l5t S) d rfl a b c f
end ProximityPrize.SubmissionBinaryLower.ueD
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY lY.kA ujA
open ueD ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open sY
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def ugY (D:kA):Finset I:=
 Finset.univ.filter fun i=>2<=D.k i
lemma uk0(D:kA):(ugY D).card=D.n2+D.n3:=by
 let b:=(Finset.univ:Finset I).filter fun i=>D.k i=2
 let a:=(Finset.univ:Finset I).filter fun i=>3<=D.k i
 have c:ugY D=b∪a:=by
  ext i
  simp only[ugY,b,a,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  omega
 have f:Disjoint b a:=Finset.disjoint_left.mpr (fun i d e=>by
  have p:=(Finset.mem_filter.mp d).2
  have q:=(Finset.mem_filter.mp e).2
  omega)
 rw[c,Finset.card_union_of_disjoint f]
 have t:b.card=D.n2:=by
  unfold n2
  apply congrArg Finset.card
  ext i
  simp only[b,Finset.mem_filter]
 have h:a.card=D.n3:=by
  unfold n3
  apply congrArg Finset.card
  ext i
  simp only[a,Finset.mem_filter]
 rw[t,h]
lemma upT{D:kA}(i:I)(a:2<=D.k i):
  (D.gj 1).eval (BinaryIRSProfile.domain i)=0:=by
 apply dvd_iff_isRoot.mp
 rw[<- pow_one (X-C (BinaryIRSProfile.domain i))]
 exact(pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans (ul2 (D:=D) i)
lemma djc{D:kA}(o:D.gj 1≠0)
  (m:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  (D.gj 2*D.gj 1).derivative≠0:=by
 intro j
 let a:=D.gj 2
 let b:=D.gj 1
 obtain⟨g,sq⟩:=(uiP (a*b)).mp j
 have q:g≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0)] at sq
  exact(mul_ne_zero D.GV o) sq
 let e:=ugY D
 have l (i:I)(hi:i∈e):(X-C (BinaryIRSProfile.domain i))^1∣g:=by
  let x:=BinaryIRSProfile.domain i
  have u:2<=D.k i:=(Finset.mem_filter.mp hi).2
  have p:=upT i u
  have v:=congrArg (eval x) sq
  rw[eval_mul,eval_pow,p,mul_zero] at v
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v.symm)
 have c:=utE e BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective g q (fun _=>1) l
 have f:D.n2+D.n3<=g.natDegree:=by
  simpa only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one,e,uk0] using c
 have d:=congrArg natDegree sq
 rw[natDegree_mul D.GV o,natDegree_pow] at d
 have r:=D.uh3 2
 have s:=D.uh3 1
 have t:=D.hWF_lo
 have n:=D.asJ
 norm_num[wY,N] at m r s t n
 omega
lemma hBQ{D:kA}(S:pX D)
  (b:D.gj 1≠0)(a:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):S.M21≠0:=by
 intro m
 have p:=(uuj S).1
 rw[m,zero_comp,mul_zero] at p
 exact djc b a p
lemma egZ{D:kA}(S:pX D)(c:D.gj 1=0):
  S.P0=0:=by
 let δ:=S.p.comp (X^2)
 have d:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 obtain⟨ab,_,bc⟩:=uuj S
 change (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) at ab
 change (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) at bc
 rw[c,mul_zero,derivative_zero] at ab
 rw[c,zero_mul,derivative_zero] at bc
 have b:=(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left d)
 have a:=(uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left d)
 apply(uhb _).mp
 simp only[egY S,b,a,zero_comp,mul_zero,add_zero]
lemma cLN{D:kA}(c:D.gj 1≠0)
  (b:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  ∃ p q r:K[X],q≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative:=by
 have a (A:K[X]): ∃ Q:K[X],A.derivative=Q^2:=
  (uiP _).mp (ukK A)
 obtain⟨p,hp⟩:=a (D.gj 2*D.gj 0)
 obtain⟨q,hq⟩:=a (D.gj 2*D.gj 1)
 obtain⟨r,hr⟩:=a (D.gj 1*D.gj 0)
 have d:q≠0:=fun z=>djc c b (by rw[hq,z,zero_pow (by decide)])
 exact⟨p,q,r,d,hp.symm,hq.symm,hr.symm⟩
end
section
open Polynomial lY lY.kA Hv
open Fl ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
noncomputable def St (D:kA):E:=
 ji (D.gj 2*D.gj 1)/ji jF
lemma l5i{D:kA}(y:D.gj 1≠0)
  (l:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (q:K[X])(G:q^2=(D.gj 2*D.gj 1).derivative)
  (b:rationalDerivative (St D)≠0)
  (L:E)(k:L^2=ji q/Hj (St D))
  (t:rationalDerivative L=0):
  ∃ d e Mn:K[X],d≠0/\e≠0/\IsCoprime d e/\L=(ji d/ji e)^2 /\
   Mn=jF*e^8+d^8/\Mn.derivative=C (jF.coeff 1)*e^8/\Squarefree Mn /\
   d.natDegree=262144+e.natDegree/\8*e.natDegree+1<=Mn.natDegree /\
   let a:=Hj (St D)/(ji e)^4
   ji q=a*(ji d)^4 /\
    ji (C (jF.coeff 1))*St D=a^2*ji Mn /\
    (q.natDegree:ℤ)=1048576+jO a+4*e.natDegree:=by
 let f:=St D
 let O:=Hj f
 have w:O≠0:=fun z=>b (by change O^2=0;simp[z])
 have m (P:K[X])(Pn:P≠0):ji P≠0:=
  fun z=>Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have H:q≠0:=fun z=>djc y l (by rw[<- G,z,zero_pow (by decide)])
 have c:=UZ
 have Mn:jF≠0:=fun z=>by rw[z,natDegree_zero] at c;omega
 have n:=m _ Mn
 have h:=mul_ne_zero D.GV y
 have J:f≠0:=div_ne_zero (m _ h) n
 have v:ji jF*f=ji (D.gj 2*D.gj 1):=by
  unfold f St
  field_simp
 have j:rationalDerivative (ji jF*f)=(ji q)^2:=by
  rw[v,ufU,<- G,map_pow]
 obtain⟨Mdot,lam_ne,_⟩:=ue4
 obtain⟨d,e,MnPoly,dn,en,XA,le,eq,Md,sqf,qform',src⟩:=lh4
  jF (jF.coeff 1) lam_ne (ji q) O f L w (m _ H) Mdot rfl j k t
 let a:=O/(ji e)^4
 have s:jO f<(jF.natDegree:ℤ)+2*jO O:=by
  let g:=(ugY D).map BinaryIRSProfile.domain
  have Q (x:K)(hx:x∈g):((D.gj 2*D.gj 1)).eval x=0:=by
   obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
  have N (x:K)(hx:x∈g):jF.eval x=0:=by
   obtain⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   exact ujw i
  have o:=fpN (D.gj 2*D.gj 1) jF Mn O w rfl g Q N
  simp only[g,Finset.card_map,uk0,c] at o
  have p:=D.uh3 2
  have r:=D.uh3 1
  have M:=D.hWF_lo
  have u:=D.asJ
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at p
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at r
  change 5242875<=D.W_F+1 at M
  change D.n0+D.n1+D.n2+D.n3=2097152 at u
  change D.W_F+1-5242875+2*(D.n0+D.n1)<537681 at l
  change jO (ji (D.gj 2*D.gj 1)/ji jF)<_
  rw[ufz (m _ h) n,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.GV y,c]
  omega
 have B:(ji q)^2=ji (C (jF.coeff 1))*f+ji jF*O^2:=by
  rw[<- j,TA,ufU,Mdot]
  rfl
 have R:ji q/O=(ji d/ji e)^4:=by
  rw[<- k,le,<- pow_mul]
 obtain⟨dd,md,dq⟩:=lh3 jF d e MnPoly (jF.coeff 1) lam_ne
  (ji q) O f (m _ H) w J dn en Mn B R c Md s
 have A:jO a=jO O-4*e.natDegree:=by
  unfold a
  rw[ufz w (pow_ne_zero 4 (m _ en)),El (m _ en),spatialDegree_algebraMap]
  norm_num
 rw[spatialDegree_algebraMap] at dq
 refine⟨d,e,MnPoly,dn,en,XA,le,eq,Md,sqf,dd,md,qform',src,?_⟩
 change (q.natDegree:ℤ)=1048576+jO a+4*e.natDegree
 omega
