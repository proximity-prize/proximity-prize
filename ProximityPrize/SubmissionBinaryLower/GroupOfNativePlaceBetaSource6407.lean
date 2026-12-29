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
private theorem uAgx (D:ubN) (i j:Fin 3):
  (D.gj i*D.gj j).derivative=(D.Cj i*D.Bj j+D.Cj j*D.Bj i).comp (X^2):=by
 rw[derivative_mul,ulj,ulj]
 unfold ubN.gj
 rw[add_comp,mul_comp,mul_comp]
 linear_combination CharTwo.add_self_eq_zero (X*(D.Bj i).comp (X^2)*(D.Bj j).comp (X^2))
theorem uuj {D:ubN} (S:ubh D):
  let δ:=S.p.comp (X^2)
  (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) /\
  (D.gj 2*D.gj 0).derivative=δ*S.M20.comp (X^2) /\
  (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2):=by
 dsimp only
 refine ⟨?_,?_,?_⟩
 .rw[uAgx,<-mul_comp,S.u2d]
 .rw[uAgx,<-mul_comp,S.u5B]
 .rw[uAgx,<-mul_comp,S.u5A]
theorem uCZN {D:ubN} (S:ubh D)
  (q:K[X]) (qn:q≠0) (square:q^2=(D.gj 2*D.gj 1).derivative):
  2*q.natDegree=(S.p.comp (X^2)).natDegree+2*S.M21.natDegree:=by
 have e:=square.trans (uuj S).1
 have ne:(S.p.comp (X^2))*S.M21.comp (X^2)≠0:=e ▸ pow_ne_zero 2 qn
 have n:=congrArg natDegree e
 rw[natDegree_pow,natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
  ujX S.M21] at n
 exact n
section Abstract
variable {F:Type*} [Field F] [CharP F 2]
theorem k_square (d p q r M k m₂₁ m₂₀ m₁₀ Q:F)
  (hp:p^2=d*m₂₀) (hq:q^2=d*m₂₁) (hr:r^2=d*m₁₀)
  (qf:Q=m₂₀^2+m₂₁*m₁₀) (hk:M^2*k=p^2+q*r):
  M^4*k^2=d^2*Q:=by
 calc
  _=(M^2*k)^2:=by ring
  _=_:=by rw[hk,add_pow_char _ _ 2,mul_pow,hp,hq,hr,qf];ring
theorem uBdr (d n q r v m₂₁ m₁₀ P:F)
  (dn:d≠0) (vp:v=n/d) (hq:q^2=d*m₂₁) (hr:r^2=d*m₁₀)
  (pf:P=d^4*m₁₀+n^4*m₂₁):
  d^4*(r+q*v^2)^2=d*P:=by
 rw[add_pow_char _ _ 2,mul_pow,hr,hq,vp,pf]
 field_simp
theorem uDLn (d n q r v m₂₁ m₁₀ P M e:F)
  (dn:d≠0) (Mn:M≠0) (vp:v=n/d)
  (hq:q^2=d*m₂₁) (hr:r^2=d*m₁₀)
  (pf:P=d^4*m₁₀+n^4*m₂₁) (ef:e=(r+q*v^2)/M^2):
  d^3*M^4*e^2=P:=by
 have h:=uBdr d n q r v m₂₁ m₁₀ P dn vp hq hr pf
 apply mul_left_cancel₀ dn
 calc
  _=d^4*(r+q*v^2)^2:=by rw[ef];field_simp
  _=_:=h
end Abstract
theorem uA9Y {D:ubN} (S:ubh D):
  S.Q2.comp (X^2)=
   (S.M20.comp (X^2))^2+S.M21.comp (X^2)*S.M10.comp (X^2):=by
 unfold ubh.Q2
 rw[add_comp,pow_comp,mul_comp]
theorem uAVc {D:ubN} (S:ubh D):
  S.P0.comp (X^2)=
   (S.p.comp (X^2))^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2):=by
 unfold ubh.P0
 rw[add_comp,mul_comp,mul_comp,pow_comp,pow_comp,S.uABh]
 ring
private theorem uCZz {D:ubN} (S:ubh D):
  planeMap (S.p.comp (X^2))≠0:=by
 intro z
 have zp:S.p.comp (X^2)=0:=
  IsFractionRing.injective K[X] E (z.trans (map_zero planeMap).symm)
 exact S.hp ((uhb _).mp zp)
theorem u4q {D:ubN} (S:ubh D)
  (p q r M k:E) (hp:p^2=planeMap (D.gj 2*D.gj 0).derivative)
  (hq:q^2=planeMap (D.gj 2*D.gj 1).derivative)
  (hr:r^2=planeMap (D.gj 1*D.gj 0).derivative)
  (hk:M^2*k=p^2+q*r):
  M^4*k^2=(planeMap (S.p.comp (X^2)))^2*planeMap (S.Q2.comp (X^2)):=by
 obtain ⟨ab,ac,bc⟩:=uuj S
 rw[ac,map_mul] at hp
 rw[ab,map_mul] at hq
 rw[bc,map_mul] at hr
 have q2:=congrArg planeMap (uA9Y S)
 simp only[map_add,map_mul,map_pow] at q2
 exact k_square _ p q r M k _ _ _ _ hp hq hr q2 hk
theorem uAVL {D:ubN} (S:ubh D)
  (q r M e:E) (Mn:M≠0)
  (hq:q^2=planeMap (D.gj 2*D.gj 1).derivative)
  (hr:r^2=planeMap (D.gj 1*D.gj 0).derivative)
  (ef:e=(r+q*(planeValue S)^2)/M^2):
  (planeMap (S.p.comp (X^2)))^3*M^4*e^2=planeMap (S.P0.comp (X^2)):=by
 obtain ⟨ab,_,bc⟩:=uuj S
 rw[ab,map_mul] at hq
 rw[bc,map_mul] at hr
 have p0:=congrArg planeMap (uAVc S)
 simp only[map_add,map_mul,map_pow] at p0
 exact uDLn _ _ q r _ _ _ _ M e
  (uCZz S) Mn rfl hq hr p0 ef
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
theorem uk0 (D:ubN):(ugY D).card=D.n2+D.n3:=by
 let highTwo:=(Finset.univ:Finset I).filter fun i=> D.k i=2
 let highThree:=(Finset.univ:Finset I).filter fun i=> 3<= D.k i
 have highEq:ugY D=highTwo ∪ highThree:=by
  ext i
  simp only[ugY,highTwo,highThree,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  omega
 have dis:Disjoint highTwo highThree:=Finset.disjoint_left.mpr (fun i h₂ h₃=> by
  have p:=(Finset.mem_filter.mp h₂).2
  have q:=(Finset.mem_filter.mp h₃).2
  omega)
 rw[highEq,Finset.card_union_of_disjoint dis]
 have t:highTwo.card=D.n2:=by
  unfold n2
  apply congrArg Finset.card
  ext i
  simp only[highTwo,Finset.mem_filter]
 have h:highThree.card=D.n3:=by
  unfold n3
  apply congrArg Finset.card
  ext i
  simp only[highThree,Finset.mem_filter]
 rw[t,h]
theorem upT {D:ubN} (i:I) (hi:2<= D.k i):
  (D.gj 1).eval (BinaryIRSProfile.domain i)=0:=by
 apply dvd_iff_isRoot.mp
 rw[<- pow_one (X-C (BinaryIRSProfile.domain i))]
 exact (pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans (ul2 (D:=D) i)
theorem uAGj {D:ubN} (bn:D.gj 1≠0)
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<529290):
  (D.gj 2*D.gj 1).derivative≠0:=by
 intro deriv
 let a:=D.gj 2
 let b:=D.gj 1
 obtain ⟨g,sq⟩:=(uiP (a*b)).mp deriv
 have gn:g≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0)] at sq
  exact (mul_ne_zero D.ucc bn) sq
 let high:=ugY D
 have roots (i:I) (hi:i∈high):(X-C (BinaryIRSProfile.domain i))^1∣g:=by
  let x:=BinaryIRSProfile.domain i
  have oi:2<=D.k i:=(Finset.mem_filter.mp hi).2
  have bv:=upT i oi
  have v:=congrArg (eval x) sq
  rw[eval_mul,eval_pow,bv,mul_zero] at v
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v.symm)
 have rootCount:=utE high BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective g gn (fun _=> 1) roots
 have rootCount':D.n2+D.n3<=g.natDegree:=by
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,high,uk0] using rootCount
 have d:=congrArg natDegree sq
 rw[natDegree_mul D.ucc bn,natDegree_pow] at d
 have la:=D.uh3 2
 have lb:=D.uh3 1
 have lo:=D.hWF_lo
 have num:=D.n_sum_eq_N
 norm_num[wY,N] at gate la lb lo num
 omega
theorem uA9X {D:ubN} (S:ubh D)
  (bn:D.gj 1≠0) (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<529290):S.M21≠0:=by
 intro m
 have p:=(uuj S).1
 rw[m,zero_comp,mul_zero] at p
 exact uAGj bn gate p
theorem uAVd {D:ubN} (S:ubh D) (bz:D.gj 1=0):
  S.P0=0:=by
 let δ:=S.p.comp (X^2)
 have dn:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 obtain ⟨ab,_,bc⟩:=uuj S
 change (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) at ab
 change (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) at bc
 rw[bz,mul_zero,derivative_zero] at ab
 rw[bz,zero_mul,derivative_zero] at bc
 have m21:=(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn)
 have m10:=(uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)
 apply (uhb _).mp
 simp only[uAVc S,m21,m10,zero_comp,mul_zero,add_zero]
theorem uABN {D:ubN} (bn:D.gj 1≠0)
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<529290):
  ∃ p q r:K[X],q≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative:=by
 have square (A:K[X]): ∃ Q:K[X],A.derivative=Q^2:=
  (uiP _).mp (ukK A)
 obtain ⟨p,hp⟩:=square (D.gj 2*D.gj 0)
 obtain ⟨q,hq⟩:=square (D.gj 2*D.gj 1)
 obtain ⟨r,hr⟩:=square (D.gj 1*D.gj 0)
 have qn:q≠0:=fun z=> uAGj bn gate (by rw[hq,z,zero_pow (by decide)])
 exact ⟨p,q,r,qn,hp.symm,hq.symm,hr.symm⟩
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
theorem uCZo {D:ubN} (bn:D.gj 1≠0)
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<529290)
  (q:K[X]) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (nonsquare:rationalDerivative (udN D)≠0)
  (L:E) (ratio:L^2=planeMap q/rationalOdd (udN D))
  (flat:rationalDerivative L=0):
  ∃ d e Mn:K[X],d≠0/\e≠0/\IsCoprime d e/\L=(planeMap d/planeMap e)^2 /\
   Mn=Ndom*e^8+d^8/\Mn.derivative=C (Ndom.coeff 1)*e^8/\Squarefree Mn /\
   d.natDegree=262144+e.natDegree/\8*e.natDegree+1<= Mn.natDegree /\
   let f₁:=rationalOdd (udN D)/(planeMap e)^4
   planeMap q=f₁*(planeMap d)^4 /\
    planeMap (C (Ndom.coeff 1))*udN D=f₁^2*planeMap Mn /\
    (q.natDegree:ℤ)=1048576+spatialDegree f₁+4*e.natDegree:=by
 let f:=udN D
 let O:=rationalOdd f
 have On:O≠0:=fun z=> nonsquare (by change O^2=0;simp[z])
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have qn:q≠0:=fun z=> uAGj bn gate (by rw[<- qd,z,zero_pow (by decide)])
 have Mdeg:=udu
 have Mn:Ndom≠0:=fun z=> by rw[z,natDegree_zero] at Mdeg;omega
 have Mn':=nz _ Mn
 have ABnon:=mul_ne_zero D.ucc bn
 have fn:f≠0:=div_ne_zero (nz _ ABnon) Mn'
 have prod:planeMap Ndom*f=planeMap (D.gj 2*D.gj 1):=by
  unfold f udN
  field_simp
 have qform:rationalDerivative (planeMap Ndom*f)=(planeMap q)^2:=by
  rw[prod,ufU,<- qd,map_pow]
 obtain ⟨Mdot,lam_ne,_⟩:=ue4
 obtain ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,qform',src⟩:=uBU9
  Ndom (Ndom.coeff 1) lam_ne (planeMap q) O f L On (nz _ qn) Mdot rfl qform ratio flat
 let f₁:=O/(planeMap e)^4
 have fdeg:spatialDegree f<(Ndom.natDegree:ℤ)+2*spatialDegree O:=by
  let high:=(ugY D).map BinaryIRSProfile.domain
  have ph (x:K) (hx:x∈high):((D.gj 2*D.gj 1)).eval x=0:=by
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
  have mh (x:K) (hx:x∈high):Ndom.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   exact ujw i
  have degO:=uAcv (D.gj 2*D.gj 1) Ndom Mn O On rfl high ph mh
  simp only[high,Finset.card_map,uk0,Mdeg] at degO
  have dega:=D.uh3 2
  have degb:=D.uh3 1
  have lo:=D.hWF_lo
  have nsum:=D.n_sum_eq_N
  change (D.gj 2).natDegree<= D.W_F+1-5242875 at dega
  change (D.gj 1).natDegree<= D.W_F+1-3145725 at degb
  change 5242875<= D.W_F+1 at lo
  change D.n0+D.n1+D.n2+D.n3=2097152 at nsum
  change D.W_F+1-5242875+2*(D.n0+D.n1)<529290 at gate
  change spatialDegree (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)<_
  rw[ufz (nz _ ABnon) Mn',spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.ucc bn,Mdeg]
  omega
 have qSq:(planeMap q)^2=planeMap (C (Ndom.coeff 1))*f+planeMap Ndom*O^2:=by
  rw[<- qform,ugO,ufU,Mdot]
  rfl
 have qr:planeMap q/O=(planeMap d/planeMap e)^4:=by
  rw[<- ratio,le,<- pow_mul]
 obtain ⟨dd,md,dq⟩:=uBU8 Ndom d e MnPoly (Ndom.coeff 1) lam_ne
  (planeMap q) O f (nz _ qn) On fn dn en Mn qSq qr Mdeg Md fdeg
 have f₁d:spatialDegree f₁=spatialDegree O-4*e.natDegree:=by
  unfold f₁
  rw[ufz On (pow_ne_zero 4 (nz _ en)),udA (nz _ en),spatialDegree_algebraMap]
  norm_num
 rw[spatialDegree_algebraMap] at dq
 refine ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,dd,md,qform',src,?_⟩
 change (q.natDegree:ℤ)=1048576+spatialDegree f₁+4*e.natDegree
 omega
