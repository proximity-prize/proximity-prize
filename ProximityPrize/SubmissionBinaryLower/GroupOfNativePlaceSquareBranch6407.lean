import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
set_option Elab.async false
set_option linter.all false
noncomputable section
section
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
 ·rw[uAgx,<-mul_comp,S.u2d]
 ·rw[uAgx,<-mul_comp,S.u5B]
 ·rw[uAgx,<-mul_comp,S.u5A]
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
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182):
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
  (bn:D.gj 1≠0) (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182):S.M21≠0:=by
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
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182):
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
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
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
  change D.W_F+1-5242875+2*(D.n0+D.n1)<527182 at gate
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
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ucP udk ubY.ubN
open ubY.ubh
open uee ucB ubl uea
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
section
private theorem uCNU (P:K[X]):
  hasseDeriv 2 P.derivative=hasseDeriv 3 P:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
 change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  norm_cast at two ⊢
 simpa only [nsmul_eq_mul,h,one_mul] using e
private theorem uAvu (P:K[X]) (hd:P.derivative=0)
  (h₂:hasseDeriv 2 P=0): ∃ U:K[X],P=U^4:=by
 obtain ⟨Q,hq⟩:=(uiP P).mp hd
 rw[hq,ulk] at h₂
 obtain ⟨U,hu⟩:=(uiP Q).mp (sq_eq_zero_iff.mp h₂)
 exact ⟨U,by rw[hq,hu,<- pow_mul]⟩
private theorem L_mul_cube (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add]
 ring
theorem uAkO (P M κ:K[X]) (μ:K) (μn:μ≠0)
  (md:M.derivative=C μ) (kd:κ.derivative=0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (flat:L κ P=0):
  ∃ A B:K[X],P=A^4+M*B^4:=by
 have p3:hasseDeriv 3 P=0:=by
  have e:=congrArg Polynomial.derivative flat
  rw[L,derivative_add,uAtF,derivative_mul,kd,
   uby.ukK,derivative_zero,zero_mul,mul_zero,
   add_zero,add_zero] at e
  exact e
 let Q:=C μ⁻¹*P.derivative
 have qd:Q.derivative=0:=by
  simp[Q,derivative_mul,uby.ukK]
 have q₂:hasseDeriv 2 Q=0:=by
  simp[Q,unR,hasseDeriv_C,uCNU,p3]
 obtain ⟨B,b⟩:=uAvu Q qd q₂
 have pd:P.derivative=M.derivative*B^4:=by
  rw[md,<- b]
  unfold Q
  rw[<- mul_assoc,<- map_mul,mul_inv_cancel₀ μn,map_one,one_mul]
 have p₂:hasseDeriv 2 P=hasseDeriv 2 M*B^4:=by
  rw[mh,mul_assoc,<- pd]
  unfold L at flat
  exact eq_neg_of_add_eq_zero_left flat |>.trans (CharTwo.neg_eq _)
 let J:=P-M*B^4
 have jd:J.derivative=0:=by
  simp only[J,derivative_sub,derivative_mul,ufG,mul_zero,add_zero,
   <- pd,sub_self]
 have j₂:hasseDeriv 2 J=0:=by
  simp only[J,map_sub,unR,ufG,uku,mul_zero,add_zero,
   <- p₂,sub_self]
 obtain ⟨A,hA⟩:=uAvu J jd j₂
 exact ⟨A,B,by exact sub_eq_iff_eq_add.mp hA⟩
theorem uA9i {D:ubN} (S:ubh D)
  (κ:K[X]) (kd:κ.natDegree<=0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (gate:op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0):
  ∃ R T:E,(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let M:=Ndom
 let H:=δ^4*c+δ^2*S.R^2*b+S.R^4*a
 have hg:op a κ (M*H)=0:=by
  have e:M*H=δ^2*(M*(b*S.R^2+c*δ^2))+S.R^4*(a*M):=by
   dsimp only[H]
   ring
  rw[e,op_add,ukk _ _ _ _ (uc9 _) (by
   rw[ulk,show δ.derivative=0 from uif _,zero_pow (by decide)]),
   ukk _ _ _ _ (ufG _) (uku _),op_aM _ _ _ mh]
  change op a κ (M*(b*S.R^2+c*δ^2))=0 at gate
  rw[gate,mul_zero,mul_zero,add_zero]
 obtain ⟨md,μn,_⟩:=ue4
 obtain ⟨A,B,parts⟩:=uAkO (a^3*(M*H)) M κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh (by rw[L_mul_cube,hg,mul_zero])
 have nz (p:K[X]) (hp:p≠0):planeMap p≠0:=
  fun h=> hp ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
 have an:planeMap a≠0:=nz _ D.ucc
 have dn:planeMap δ≠0:=nz _ (fun h=> S.hp ((uhb _).mp h))
 have mn:planeMap M≠0:=nz _ (fun h=> μn (C_eq_zero.mp (by
  change Ndom=0 at h
  rw[<- md,h,derivative_zero])))
 refine ⟨planeMap A/(planeMap a*planeMap M*planeMap δ),
  planeMap B/(planeMap a*planeMap M*planeMap δ), ?_⟩
 have e:=congrArg planeMap parts
 simp only[map_mul,map_pow,map_add] at e
 rw[(unF S).1]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 change (planeMap a*(planeMap S.R/planeMap δ)^4 +
   planeMap b*(planeMap S.R/planeMap δ)^2+planeMap c)/planeMap a=_
 calc
  _=(planeMap a^3*(planeMap M*planeMap H)) /
    (planeMap a^4*planeMap M*planeMap δ^4):=by
   simp only[H,map_add,map_mul,map_pow]
   field_simp
   ring
  _=_:=by
   rw[e]
   field_simp
   dsimp only[M]
   ring
private theorem uBXU {D:ubN} (S:ubh D):
  (ueL S).card=S.n2U+S.n3U:=by
 classical
 let s:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=> D.k i=2/\S.isU0 i
 let t:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=> 3<=D.k i/\S.isU0 i
 have dis:Disjoint s t:=by
  apply Finset.disjoint_left.mpr
  intro i hs ht
  have a:=((Finset.mem_filter.mp hs).2).1
  have b:=((Finset.mem_filter.mp ht).2).1
  omega
 have e:ueL S=s ∪ t:=by
  ext i
  simp only[ueL,planeIndices,Finset.mem_union,s,t,Finset.mem_filter,
   Finset.mem_univ,true_and]
  constructor
  ·rintro ⟨hu,hi⟩
   by_cases h₂:D.k i=2
   ·exact Or.inl ⟨h₂,hu⟩
   ·exact Or.inr ⟨by omega,hu⟩
  ·rintro (⟨hi,hu⟩ | ⟨hi,hu⟩)<;>exact ⟨hu,by omega⟩
 rw[e,Finset.card_union_of_disjoint dis]
 have s_card:s.card=S.n2U:=by
  unfold n2U
  apply congrArg Finset.card
  ext i
  simp only[s,Finset.mem_filter]
 have t_card:t.card=S.n3U:=by
  unfold n3U
  apply congrArg Finset.card
  ext i
  simp only[t,Finset.mem_filter]
 rw[s_card,t_card]
theorem uCaD {D:ubN} (S:ubh D)
  (gate:7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY):
  2*(D.gj 2).natDegree +
   (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree<4*(ueL S).card+3*D.n3:=by
 classical
 let δ:=S.p.comp (X^2)
 let e:=max δ.natDegree (S.R.natDegree-wY)
 have lo:=D.hWF_lo
 have pd:=S.uAnA
 have rd:=uAoi S
 have dδ:δ.natDegree+S.Q2.natDegree<=2*D.W_F-6*wY:=by
  simpa only [δ,ujX] using pd
 have redis:(S.R.natDegree-wY)+S.Q2.natDegree<=2*D.W_F-6*wY+1:=by
  omega
 have eb:e+S.Q2.natDegree<=2*D.W_F-6*wY+1:=by
  change max δ.natDegree (S.R.natDegree-wY)+S.Q2.natDegree<=_
  rw[<- max_add_add_right]
  exact max_le (dδ.trans (Nat.le_succ _)) redis
 have eq:=S.uARA
 have qlo:4*(D.n2+2*D.n3)<=S.Q2.natDegree+2*(ueL S).card:=by
  rw[uBXU S]
  omega
 have a:=D.uh3 2
 have b:=D.uh3 1
 have c:=D.uh3 0
 norm_num at a b c
 have dR:S.R.natDegree<=wY+e:=by
  have h:S.R.natDegree-wY<=e:=le_max_right _ _
  omega
 have dδe:δ.natDegree<=e:=le_max_left _ _
 have t₁:(D.gj 1*S.R^2).natDegree<=D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have t₂:(D.gj 0*δ^2).natDegree<=D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have dH:(Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<=2097152+(D.W_F+1-wY+2*e):=by
  refine natDegree_mul_le.trans ?_
  rw[udu]
  exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le t₁ t₂)) _
 change 2*(D.gj 2).natDegree+(Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<_
 omega
end
section
def uwT (D:ubN):Prop:=
 293160*1000000<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((uby.denominator (D.gj 2)).natDegree:ℤ)
def u1W {D:ubN} (S:ubh D):Prop:=
 ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 Ndom=κ*Ndom.derivative /\
  op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0
def u9a (D:ubN):Prop:=
 C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*(D.gj 2*D.gj 1).derivative
def utS (D:ubN):Prop:=
 ∀ S:ubh D,u1W S\/(S.P0≠0/\¬ u9a D/\D.gj 1≠0/\¬ u1W S)
theorem uCGc {D:ubN} (S:ubh D)
  (gate:utS D) (special:S.P0=0\/u9a D):
  u1W S:=by
 rcases gate S with h|⟨pn,ns,_⟩
 ·exact h
 ·exact False.elim (special.elim pn ns)
theorem uAir {D:ubN} (S:ubh D)
  (gate:utS D) (special:S.P0=0\/u9a D):
  ∃ R T:E,(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4:=by
 obtain ⟨κ,kd,mh,kill⟩:=uCGc S gate special
 exact uA9i S κ kd mh kill
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial udk
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
private theorem uBdo {F:Type*} [Field F] [CharP F 2]
  (a b c p q M v R T d γ:F[X])
  (pd:p^2=(a*c).derivative) (qd:q^2=(a*b).derivative) (md:M.derivative=γ^4)
  (clear:a*v^4+b*v^2*d^2+c*d^4=a*M^3*R^4+a*M^4*T^4):
  q*v*d+p*d^2=a*M*(γ*R)^2:=by
 have e:=congrArg (fun U:F[X]=> (a*U).derivative) clear
 have lhs:a*(a*v^4+b*v^2*d^2+c*d^4)=(a*v^2)^2+(a*b)*(v*d)^2+(a*c)*d^4:=by ring
 have rhs:a*(a*M^3*R^4+a*M^4*T^4)=(a^2*(M^2*M))*R^4+(a*M^2*T^2)^2:=by ring
 change (a*(a*v^4+b*v^2*d^2+c*d^4)).derivative =
  (a*(a*M^3*R^4+a*M^4*T^4)).derivative at e
 rw[lhs,rhs] at e
 simp only[derivative_add,derivative_mul (f:=a*b),derivative_mul (f:=a*c),
  derivative_mul (f:=a^2*(M^2*M)),derivative_mul (f:=a^2),derivative_mul (f:=M^2),
  uc9,ufG,zero_mul,mul_zero,zero_add,add_zero,
  md,<- pd,<- qd] at e
 have sq:(q*v*d+p*d^2)^2=(a*M*(γ*R)^2)^2:=by
  rw[add_pow_char _ _ 2]
  linear_combination e
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
open ubY ubY.ubN ucB ucP
open ueD ubl ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem u0r {D:ubN} (S:ubh D)
  (p q:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ γ:K,γ^4=Ndom.coeff 1 /\
   planeMap q*planeValue S+planeMap p=
    planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ)*R)^2:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 obtain ⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R
 obtain ⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T
 let d:=δ*Dr*Dt
 let v:=S.R*Dr*Dt
 let r:=Nr*δ*Dt
 let t:=Nt*δ*Dr
 have nz (f:K[X]) (fn:f≠0):planeMap f≠0:=
  fun h=> fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have dnδ:δ≠0:=fun h=> S.hp ((uhb _).mp h)
 have dnDr:=nonZeroDivisors.ne_zero drn
 have dnDt:=nonZeroDivisors.ne_zero dtn
 have dn:d≠0:=mul_ne_zero (mul_ne_zero dnδ dnDr) dnDt
 have dn':=nz d dn
 have δn':=nz δ dnδ
 have Drn':=nz Dr dnDr
 have Dtn':=nz Dt dnDt
 have an':=nz a D.ucc
 have hv:planeValue S=planeMap v/planeMap d:=by
  change planeMap S.R/planeMap δ=_
  simp only[d,v,map_mul]
  field_simp
 have hR:R=planeMap r/planeMap d:=by
  rw[<- hr]
  simp only[d,r,map_mul]
  field_simp
 have hT:T=planeMap t/planeMap d:=by
  rw[<- ht]
  simp only[d,t,map_mul]
  field_simp
 have normalP:a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_add,map_mul,map_pow]
  rw[(unF S).1,hv,hR,hT] at normal
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
   planeMap c)/planeMap a=_ at normal
  field_simp at normal
  linear_combination normal
 let γ:=(frobEquiv K).symm ((frobEquiv K).symm (Ndom.coeff 1))
 have gamma:γ^4=Ndom.coeff 1:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul]
  dsimp only[γ]
  rw[uAFI,uAFI]
 have md:Ndom.derivative=(C γ)^4:=by
  rw[ue4.1,<- map_pow,gamma]
 have e:=uBdo a b c p q Ndom v r t d (C γ) pd qd md normalP
 have e':=congrArg planeMap e
 simp only[map_add,map_mul,map_pow] at e'
 refine ⟨γ,gamma,?_⟩
 rw[hv,hR]
 field_simp
 linear_combination e'
theorem uCZj {D:ubN} (S:ubh D)
  (p0:S.P0=0) (gate:utS D)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative)
  (qd:q^2=(D.gj 2*D.gj 1).derivative) (rd:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ T rootK:E,T≠0/\rootK≠0/\rootK=planeMap (D.gj 2)*T^2 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2:=by
 obtain ⟨R,T,normal⟩:=uAir S gate (Or.inl p0)
 obtain ⟨γ,_,form⟩:=u0r S p q pd qd R T normal
 let δ:=S.p.comp (X^2)
 let U:=planeMap (C γ)*R
 let rootK:=planeMap (D.gj 2)*U^2
 have nz (f:K[X]) (hn:f≠0):planeMap f≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have dn:=nz δ (fun z=> S.hp ((uhb _).mp z))
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by
  have d:=(ue4.1)
  have hc:=ue4.2.1
  rw[h,derivative_zero,coeff_zero,C_0] at d
  exact hc (by rw[h,coeff_zero]))
 have pp:(planeMap p)^2=planeMap (D.gj 2*D.gj 0).derivative:=by rw[<- map_pow,pd]
 have qq:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,qd]
 have rr:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,rd]
 have centre:planeMap r=planeMap q*(planeValue S)^2:=by
  let s:=(planeMap r+planeMap q*(planeValue S)^2)/(planeMap Ndom)^2
  have e:=uAVL S (planeMap q) (planeMap r) (planeMap Ndom) s Mn qq rr rfl
  rw[p0,zero_comp,map_zero] at e
  have zs:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 dn)
   (pow_ne_zero 4 Mn)))
  have h:planeMap r+planeMap q*(planeValue S)^2=0:=
   (div_eq_zero_iff.mp zs).resolve_right (pow_ne_zero 2 Mn)
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 have det:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2:=by
  have form':planeMap q*planeValue S+planeMap p=planeMap Ndom*rootK:=by
   dsimp only[rootK,U]
   rw[<- mul_assoc]
   exact form
  calc
   _=(planeMap q*planeValue S+planeMap p)^2:=by rw[centre,add_pow_char _ _ 2,mul_pow];ring
   _=_:=by rw[form',mul_pow]
 have k4:=u4q S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
  pp qq rr det.symm
 have qn:=nz (S.Q2.comp (X^2)) (fun z=> S.ut9 ((uhb _).mp z))
 have kn:rootK≠0:=by
  intro h
  simp only[h,zero_pow (by decide:2≠0),mul_zero] at k4
  exact mul_ne_zero (pow_ne_zero 2 dn) qn k4.symm
 have Un:U≠0:=fun h=> kn (by simp[rootK,h])
 exact ⟨U,rootK,Un,kn,rfl,det⟩
end
section
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2]
theorem uD2E (a b c p q r v M f O R T lam:F)
  (an:a≠0) (Mn₀:M≠0) (prod:a*b=M*f) (qSq:q^2=lam*f+M*O^2)
  (centre:r=q*v^2) (wr:a*r^2+b*p^2+c*q^2=0)
  (norm:(q*v+p)^2=lam*M^2*a^2*R^4)
  (form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4):T^4*q^2=R^4*O^2:=by
 let hv:=a*v^4+b*v^2+c
 have hq:hv*q^2=b*(q*v+p)^2:=by
  rw[centre,mul_pow,<- pow_mul] at wr
  unfold hv
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination wr-CharTwo.two_eq_zero (R:=F)*b*p^2
 have h:hv=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp form
 have hp:b*(lam*M^2*a^2*R^4)=a*lam*f*M^3*R^4:=by
  linear_combination (lam*M^2*a*R^4)*prod
 rw[norm,hp,h] at hq
 have k:a*M^4*(T^4*q^2-R^4*O^2)=0:=by
  linear_combination hq-a*M^3*R^4*qSq-CharTwo.two_eq_zero (R:=F)*a*M^4*R^4*O^2
 exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (mul_ne_zero an (pow_ne_zero 4 Mn₀)))
theorem uBVH (a b c q v M Mn O d e R T:F)
  (an:a≠0) (qn:q≠0) (dn:d≠0) (en:e≠0) (on:O≠0)
  (qT:T^4*q^2=R^4*O^2) (ratio:q/O=(d/e)^4)
  (form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
  (source:Mn=M*e^8+d^8):
  T=R*e^2/d^2/\c=a*v^4+b*v^2+a*M^3*Mn*R^4/d^8:=by
 let hv:=a*v^4+b*v^2+c
 have h:hv=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp form
 have qE:q*e^4=O*d^4:=by
  rw[div_pow] at ratio
  field_simp at ratio
  linear_combination ratio
 have qE2:q^2*e^8=O^2*d^8:=by
  have e:=congrArg (fun z:F=> z^2) qE
  simpa only [mul_pow,<- pow_mul] using e
 have t4:(T*d^2)^4=(R*e^2)^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 qn)
  linear_combination d^8*qT-R^4*qE2
 have inj2 {u z:F} (eq:u^2=z^2):u=z:=
  (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have te:T=R*e^2/d^2:=by
  apply (eq_div_iff (pow_ne_zero 2 dn)).mpr
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at t4
  exact inj2 (inj2 t4)
 refine ⟨te,?_⟩
 have h':hv=a*M^3*Mn*R^4/d^8:=by
  rw[h,te,source]
  field_simp
  ring
 dsimp only[hv] at h'
 linear_combination h' - CharTwo.two_eq_zero (R:=F)*(a*v^4+b*v^2)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.ubN ucP uef
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L]
end
section
open Polynomial ubY ubY.ubN ucP
open udk ucB ueD ujA
open ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
theorem uABO {D:ubN} (S:ubh D)
  (zero:S.P0=0) (q r M:E) (Mn:M≠0)
  (q2:q^2=planeMap (D.gj 2*D.gj 1).derivative)
  (r2:r^2=planeMap (D.gj 1*D.gj 0).derivative):r=q*(planeValue S)^2:=by
 let δ:=S.p.comp (X^2)
 have dn:planeMap δ≠0:=by
  intro H
  have d:δ=0:=(IsFractionRing.injective K[X] E) (by simpa using H)
  exact S.hp ((uhb _).mp d)
 have e:=uAVL S q r M ((r+q*(planeValue S)^2)/M^2) Mn q2 r2 rfl
 rw[zero,zero_comp,map_zero] at e
 have divz:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left
  (mul_ne_zero (pow_ne_zero 3 dn) (pow_ne_zero 4 Mn)))
 have h:=(div_eq_zero_iff.mp divz).resolve_right (pow_ne_zero 2 Mn)
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
theorem urZ {D:ubN} (p q r liftY:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let h:=D.f1.eval liftY
  (p+q*liftY)^2=(D.gj 2*h).derivative/\(r+q*liftY^2)^2=(D.gj 1*h).derivative:=by
 dsimp only
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have form:D.f1.eval liftY=a*liftY^4+b*liftY^2+c:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 change p^2=(a*c).derivative at p2
 change q^2=(a*b).derivative at q2
 change r^2=(b*c).derivative at r2
 constructor
 ·rw[form,add_pow_char _ _ 2,mul_pow,p2,q2]
  have e:a*(a*liftY^4+b*liftY^2+c)=(a*liftY^2)^2+(a*b)*liftY^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   uc9,mul_zero,add_zero,zero_add]
  ring
 ·rw[form,add_pow_char _ _ 2,mul_pow,r2,q2]
  have e:b*(a*liftY^4+b*liftY^2+c)=(a*b)*liftY^4+(b*liftY)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   ufG,mul_zero,add_zero,add_zero,<- pow_mul liftY]
  ring
theorem uAiw {D:ubN} (S:ubh D)
  (i:I) (small:D.k i<=4) (p q r liftY:K[X]) (flat:liftY.derivative=0)
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣liftY-C (D.y i))
  (un:S.R+(S.p.comp (X^2))*liftY≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (pn:p+q*liftY≠0) (rn:r+q*liftY^2≠0):
  let x:=BinaryIRSProfile.domain i
  let ordP:=(p+q*liftY).rootMultiplicity x
  let ordR:=(r+q*liftY^2).rootMultiplicity x
  let ordV:=ord x (planeValue S+planeMap liftY)
  let a:=((D.gj 2).rootMultiplicity x:ℤ)
  let b:=((D.gj 1).rootMultiplicity x:ℤ)
  let c:=((D.f1.eval liftY).rootMultiplicity x:ℤ)
  let k:=(D.k i:ℤ)
  min (a+2*k) (c+max 0 (2*k-4))<=2*(ordP:ℤ)+ordV /\
   min (b+2*k) (c+max 0 (2*k-2))<=2*(ordR:ℤ)+ordV:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*liftY
 have dn:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 have dmap:planeMap δ≠0:=fun z=> dn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have V:planeValue S+planeMap liftY=planeMap U/planeMap δ:=by
  change planeMap S.R/planeMap δ+planeMap liftY=_
  simp only[U,map_add,map_mul]
  field_simp
 obtain ⟨hc,hb,ha⟩:=u0q S i small liftY flat lift
 obtain ⟨pSq,rSq⟩:=urZ p q r liftY p2 q2 r2
 have mixP:=uw6 x (D.gj 2) (D.f1.eval liftY) U δ (p+q*liftY)
  (2*D.k i-4) (2*D.k i) un dn pn pSq ha hc
 have mixR:=uw6 x (D.gj 1) (D.f1.eval liftY) U δ (r+q*liftY^2)
  (2*D.k i-2) (2*D.k i) un dn rn rSq hb hc
 rw[V]
 dsimp only[x,planeMap] at mixP mixR ⊢
 constructor<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucB
open ucP ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem uA9y {D:ubN} (S:ubh D) (p0:S.P0=0)
  (gate:utS D)
  (p q r:K[X])
  (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ R T rootK:E,R≠0/\rootK≠0 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) /\
   (planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+planeMap (D.gj 0)) /
    planeMap (D.gj 2)=(planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4 /\
   T^4*(planeMap q)^2=R^4*(rationalOdd (udN D))^2:=by
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c:=planeMap (D.gj 0)
 let M:=planeMap Ndom
 let f:=udN D
 let O:=rationalOdd f
 let v:=planeValue S
 let lam:=planeMap (C (Ndom.coeff 1))
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=nz _ D.ucc
 have Mn₀:M≠0:=nz _ (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 obtain ⟨R,T,form⟩:=uAir S gate (Or.inl p0)
 obtain ⟨gamma,gamma4,line⟩:=u0r S p q pd qd R T form
 let rootK:=a*(planeMap (C gamma)*R)^2
 have line':planeMap q*v+planeMap p=M*rootK:=by
  dsimp only[M,rootK,a,v]
  rw[<- mul_assoc]
  exact line
 have Qd:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,qd]
 have Pd:(planeMap p)^2=planeMap (D.gj 2*D.gj 0).derivative:=by rw[<- map_pow,pd]
 have Rd:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,rd]
 have centre:planeMap r=planeMap q*v^2:=uABO S p0 (planeMap q) (planeMap r) M Mn₀ Qd Rd
 have det:(planeMap p)^2+planeMap q*planeMap r=M^2*rootK^2:=by
  calc
   _=(planeMap q*v+planeMap p)^2:=by rw[centre,add_pow_char _ _ 2];ring
   _=_:=by rw[line',mul_pow]
 have kn:rootK≠0:=by
  have h:=u4q S (planeMap p) (planeMap q) (planeMap r) M (rootK^2) Pd Qd Rd det.symm
  have dd:planeMap (S.p.comp (X^2))≠0:=nz _ (fun z=> S.hp ((uhb _).mp z))
  have q₂:planeMap (S.Q2.comp (X^2))≠0:=nz _ (fun z=> S.ut9 ((uhb _).mp z))
  intro z
  simp only[z,zero_pow (by decide:2≠0),mul_zero] at h
  exact mul_ne_zero (pow_ne_zero 2 dd) q₂ h.symm
 have Rn:R≠0:=fun h=> kn (by simp[rootK,h])
 have pForm:a*b=M*f:=by
  have mn:planeMap Ndom≠0:=Mn₀
  unfold a b M f udN
  rw[map_mul]
  field_simp[mn]
 have qForm:(planeMap q)^2=lam*f+M*O^2:=by
  rw[Qd,<- ufU,map_mul]
  change rationalDerivative (a*b)=_
  rw[pForm,ugO,ufU]
  unfold M lam
  rw[ue4.1]
  rfl
 have wr:a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r pd qd rd)
 have norm:(planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4:=by
  have g:(planeMap (C gamma))^4=lam:=by rw[<- map_pow,<- map_pow,gamma4]
  calc
   _=M^2*a^2*(planeMap (C gamma))^4*R^4:=by rw[line'];unfold rootK;ring
   _=_:=by rw[g];ring
 have form':(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at form
  simpa only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using form
 exact ⟨R,T,rootK,Rn,kn,det,⟨gamma,gamma4,rfl⟩,form',
  uD2E a b c (planeMap p) (planeMap q) (planeMap r) v M f O R T lam
   an Mn₀ pForm qForm centre wr norm form'⟩
theorem uCZn {D:ubN} (S:ubh D) (p0:S.P0=0)
  (gate:utS D)
  (p q r d e Mn:K[X]) (qn:q≠0) (dn:d≠0) (en:e≠0)
  (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative) (source:Mn=Ndom*e^8+d^8)
  (oddNe:rationalOdd (udN D)≠0)
  (ratio:planeMap q/rationalOdd (udN D)=(planeMap d/planeMap e)^4):
  ∃ R T rootK:E,R≠0/\rootK≠0/\T=R*(planeMap e)^2/(planeMap d)^2 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) /\
   planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
    planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap Mn*R^4/(planeMap d)^8:=by
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 obtain ⟨R,T,rootK,Rn,kn,det,shape,form,companion⟩:=uA9y S p0 gate p q r pd qd rd
 have src:planeMap Mn=planeMap Ndom*(planeMap e)^8+(planeMap d)^8:=by
  simpa only [map_add,map_mul,map_pow] using congrArg planeMap source
 obtain ⟨Tf,constant⟩:=uBVH (planeMap (D.gj 2)) (planeMap (D.gj 1))
  (planeMap (D.gj 0)) (planeMap q) (planeValue S) (planeMap Ndom) (planeMap Mn)
  (rationalOdd (udN D)) (planeMap d) (planeMap e) R T
  (nz _ D.ucc) (nz _ qn) (nz _ dn) (nz _ en) oddNe companion ratio form src
 exact ⟨R,T,rootK,Rn,kn,Tf,det,shape,constant⟩
structure NativeFlatBetaData {D:ubN} (S:ubh D) (p q r:K[X]) where
 odd_ne:rationalOdd (udN D)≠0
 ratioRoot:E
 ratio_sq:ratioRoot^2=planeMap q/rationalOdd (udN D)
 ratio_flat:rationalDerivative ratioRoot=0
 d:K[X]
 e:K[X]
 source:K[X]
 d_ne:d≠0
 e_ne:e≠0
 coprime:IsCoprime d e
 ratio_form:ratioRoot=(planeMap d/planeMap e)^2
 source_form:source=Ndom*e^8+d^8
 source_derivative:source.derivative=C (Ndom.coeff 1)*e^8
 source_squarefree:Squarefree source
 degree_d:d.natDegree=262144+e.natDegree
 degree_source:8*e.natDegree+1<= source.natDegree
 wronskian_form:planeMap q=(rationalOdd (udN D)/(planeMap e)^4)*(planeMap d)^4
 coefficient_form:planeMap (C (Ndom.coeff 1))*udN D=
  (rationalOdd (udN D)/(planeMap e)^4)^2*planeMap source
 degree_wronskian:(q.natDegree:ℤ)=1048576+
  spatialDegree (rationalOdd (udN D)/(planeMap e)^4)+4*e.natDegree
 R:E
 T:E
 rootK:E
 R_ne:R≠0
 rootK_ne:rootK≠0
 T_form:T=R*(planeMap e)^2/(planeMap d)^2
 determinant:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2
 rootK_form: ∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
 centre:planeMap r=planeMap q*(planeValue S)^2
 quartic_value:planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
  planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap source*R^4/(planeMap d)^8
theorem NativeFlatBetaData.degree_rootK {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r):
  spatialDegree data.rootK=((D.gj 2).natDegree:ℤ)+2*spatialDegree data.R:=by
 obtain ⟨gamma,gc,shape⟩:=data.rootK_form
 have gn:gamma≠0:=fun h=> ue4.2.1 (by rw[<-gc,h,zero_pow (by decide)])
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have g:=nz _ (C_ne_zero.mpr gn)
 rw[shape,uc8 (nz _ D.ucc) (pow_ne_zero 2 (mul_ne_zero g data.R_ne)),
  udA (mul_ne_zero g data.R_ne),uc8 g data.R_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
theorem NativeFlatBetaData.degree_coefficient_source {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (bn:D.gj 1≠0):
  ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152=
   2*spatialDegree (rationalOdd (udN D)/(planeMap data.e)^4)+data.source.natDegree:=by
 let f₁:=rationalOdd (udN D)/(planeMap data.e)^4
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by have n:=udu;rw[h,natDegree_zero] at n;omega)
 have ln:Ndom.coeff 1≠0:=ue4.2.1
 have sn:data.source≠0:=by
  intro z
  have d:=data.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr ln) (pow_ne_zero 8 data.e_ne) d.symm
 have ab:=mul_ne_zero D.ucc bn
 have fn:udN D≠0:=div_ne_zero (nz _ ab) Mn
 have f₁n:f₁≠0:=div_ne_zero data.odd_ne (pow_ne_zero 4 (nz _ data.e_ne))
 have e:=congrArg spatialDegree data.coefficient_form
 change spatialDegree (planeMap (C (Ndom.coeff 1))*udN D)=
  spatialDegree (f₁^2*planeMap data.source) at e
 rw[uc8 (nz _ (C_ne_zero.mpr ln)) fn,uc8 (pow_ne_zero 2 f₁n) (nz _ sn),
  udA f₁n,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at e
 unfold udN at e
 rw[ufz (nz _ ab) Mn,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul D.ucc bn,
  udu] at e
 change _=2*spatialDegree f₁+data.source.natDegree
 norm_num only [Nat.cast_add,Nat.cast_ofNat] at e
 exact e
theorem uCae {D:ubN} (S:ubh D) {p q r:K[X]}
  (rootK:E) (kn:rootK≠0)
  (det:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  2*spatialDegree rootK+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=by
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by have n:=udu;rw[h,natDegree_zero] at n;omega)
 have dn:planeMap (S.p.comp (X^2))≠0:=nz _ (fun z=> S.hp ((uhb _).mp z))
 have qn:planeMap (S.Q2.comp (X^2))≠0:=nz _ (fun z=> S.ut9 ((uhb _).mp z))
 have k:=u4q S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
  (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) det.symm
 have d:=congrArg spatialDegree k
 rw[uc8 (pow_ne_zero 4 Mn) (pow_ne_zero 2 (pow_ne_zero 2 kn)),
  udA Mn,udA (pow_ne_zero 2 kn),udA kn,
  uc8 (pow_ne_zero 2 dn) qn,udA dn,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,udu,ujX S.p,
  ujX S.Q2] at d
 rw[ujX S.p]
 norm_num only [Nat.cast_ofNat,Nat.cast_mul] at d
 omega
theorem NativeFlatBetaData.uBkw {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  2*spatialDegree data.rootK+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=
 uCae S data.rootK data.rootK_ne data.determinant p2 q2 r2
theorem uCa1 {D:ubN} (S:ubh D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (highGate:utS D)
  (widthGate:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,udN D=u^2) \/
   rationalDerivative (planeMap q*rationalOdd (udN D))≠0 \/
   (∃ L:E,L^2=planeMap q/rationalOdd (udN D)/\rationalDerivative L≠0) \/
   Nonempty (NativeFlatBetaData S p q r):=by
 by_cases h:rationalDerivative (udN D)=0
 ·exact Or.inl ((uh9 _).mp h)
 have On:rationalOdd (udN D)≠0:=fun z=> h (by simp[rationalDerivative,z])
 by_cases flatProd:rationalDerivative (planeMap q*rationalOdd (udN D))=0
 ·obtain ⟨L,ratio⟩:=uAk4 (planeMap q) (rationalOdd (udN D)) On flatProd
  by_cases flat:rationalDerivative L=0
  ·obtain ⟨d,e,src,dn,en,cop,ratioForm,srcForm,srcDer,srcSF,dd,sd,qf,ff,degreeq⟩:=
    uCZo bn widthGate q qd h L ratio flat
   have ratio':planeMap q/rationalOdd (udN D)=(planeMap d/planeMap e)^4:=by
    rw[<- ratio,ratioForm,<- pow_mul]
   have qn:q≠0:=fun z=> uAGj bn widthGate (by rw[<- qd,z,zero_pow (by decide)])
   obtain ⟨R,T,rootK,Rn,Kn,TForm,det,kForm,ceq⟩:=uCZn S p0 highGate
    p q r d e src qn dn en pd qd rd srcForm On ratio'
   have Mne:planeMap Ndom≠0:=fun z=> by
    have e:=IsFractionRing.injective K[X] E (show planeMap Ndom=planeMap 0 by simpa using z)
    have h:=udu
    rw[e,natDegree_zero] at h
    omega
   have Qd:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,qd]
   have Rd:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,rd]
   have centre:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne Qd Rd
   exact Or.inr (Or.inr (Or.inr ⟨⟨On,L,ratio,flat,d,e,src,dn,en,cop,ratioForm,srcForm,
    srcDer,srcSF,dd,sd,qf,ff,degreeq,R,T,rootK,Rn,Kn,TForm,det,kForm,centre,ceq⟩⟩))
  ·exact Or.inr (Or.inr (Or.inl ⟨L,ratio,flat⟩))
 ·exact Or.inr (Or.inl flatProd)
theorem uCa2 {D:ubN} (S:ubh D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (highGate:utS D)
  (widthGate:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,udN D=u^2) \/
   (∃ L:E,L^2=planeMap q/rationalOdd (udN D)/\rationalDerivative L≠0) \/
   Nonempty (NativeFlatBetaData S p q r):=by
 by_cases flatF:rationalDerivative (udN D)=0
 ·exact Or.inl ((uh9 _).mp flatF)
 let O:=rationalOdd (udN D)
 have On:O≠0:=fun z=> flatF (by change O^2=0;rw[z,zero_pow (by decide)])
 obtain ⟨R,T,_,Rn,_,_,_,_,companion⟩:=uA9y S p0 highGate p q r pd qd rd
 change T^4*(planeMap q)^2=R^4*O^2 at companion
 have Tn:T≠0:=by
  intro z
  rw[z,zero_pow (by decide),zero_mul] at companion
  exact mul_ne_zero (pow_ne_zero 4 Rn) (pow_ne_zero 2 On) companion.symm
 let L:=R/T
 have ratio:L^2=planeMap q/O:=by
  have sq:(L^2)^2=(planeMap q/O)^2:=by
   unfold L
   rw[<-pow_mul,div_pow,div_pow]
   field_simp
   linear_combination -companion
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 by_cases flatL:rationalDerivative L=0
 ·right;right
  have qLine:=(div_eq_iff On).mp ratio.symm
  have prod:planeMap q*O=(L*O)^2:=by rw[qLine,mul_pow];ring
  have flatProd:=(uh9 _).mpr ⟨L*O,prod⟩
  rcases uCa1 S p0 bn highGate widthGate p q r pd qd rd with
   sq | bad | ⟨L',ratio',nonflat⟩ | data
  ·exact (flatF ((uh9 _).mpr sq)).elim
  ·exact (bad flatProd).elim
  ·change L'^2=planeMap q/O at ratio'
   have s:=ratio'.trans ratio.symm
   have e:=(sq_eq_sq_iff_eq_or_eq_neg.mp s).elim id (fun h=> h.trans (CharTwo.neg_eq _))
   exact (nonflat (e.symm ▸ flatL)).elim
  ·exact data
 ·exact Or.inr (Or.inl ⟨L,ratio,flatL⟩)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN
open ucB ucP ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
theorem uCa4 {D:ubN} (S:ubh D) (p0:S.P0=0)
  (gate:utS D)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (flat:rationalDerivative (udN D)=0):
  ∃ R rootK:E,R≠0/\rootK≠0 /\
   (planeMap q)^2=planeMap (C (Ndom.coeff 1))*udN D /\
   (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=(planeMap Ndom)^3*R^4 /\
   planeMap r=planeMap q*(planeValue S)^2 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2):=by
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c:=planeMap (D.gj 0)
 let M:=planeMap Ndom
 let f:=udN D
 let v:=planeValue S
 let lam:=planeMap (C (Ndom.coeff 1))
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=nz _ D.ucc
 have Mn:planeMap Ndom≠0:=nz _ (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have Qn:=nz _ qn
 obtain ⟨U,rootK,Un,kn,rootForm,det⟩:=uCZj S p0 gate p q r p2 q2 r2
 let gamma:=((frobeniusEquiv K 2).symm^[2]) (Ndom.coeff 1)
 have gamma4:gamma^4=Ndom.coeff 1:=iterate_frobeniusEquiv_symm_pow_p_pow K 2 _ 2
 have gn:gamma≠0:=fun z=> ue4.2.1 (by rw[<-gamma4,z,zero_pow (by decide)])
 have gg:=nz _ (C_ne_zero.mpr gn)
 let R:=U/planeMap (C gamma)
 have UR:U=planeMap (C gamma)*R:=by unfold R;rw[mul_comm,div_mul_cancel₀ U gg]
 have Rn:R≠0:=div_ne_zero Un gg
 have shape:rootK=a*(planeMap (C gamma)*R)^2:=by rw[<-UR];exact rootForm
 have Qd:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<-map_pow,q2]
 have Rd:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<-map_pow,r2]
 have centre:planeMap r=planeMap q*v^2:=uABO S p0 (planeMap q) (planeMap r) M Mn Qd Rd
 have line':planeMap q*v+planeMap p=M*rootK:=by
  have eq:(planeMap q*v+planeMap p)^2=(M*rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[centre] at det
   change planeMap p^2+planeMap q*(planeMap q*v^2)=M^2*rootK^2 at det
   linear_combination det
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have pForm:a*b=M*f:=by
  unfold a b M f udN
  rw[map_mul]
  field_simp[Mn]
 have qForm:(planeMap q)^2=lam*f:=by
  rw[Qd,<-ufU,map_mul]
  change rationalDerivative (a*b)=_
  rw[pForm,ugO]
  change rationalDerivative (planeMap Ndom)*f+M*rationalDerivative (udN D)=_
  rw[ufU,ue4.1,flat,mul_zero,add_zero]
 have wr:a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 q2 r2)
 have norm:(planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4:=by
  have g:(planeMap (C gamma))^4=lam:=by rw[<-map_pow,<-map_pow,gamma4]
  calc
   _=M^2*a^2*(planeMap (C gamma))^4*R^4:=by rw[line',shape];ring
   _=_:=by rw[g];ring
 have e:(a*v^4+b*v^2+c)*(planeMap q)^2=b*(planeMap q*v+planeMap p)^2:=by
  rw[centre,mul_pow,<-pow_mul] at wr
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination wr-CharTwo.two_eq_zero (R:=E)*b*(planeMap p)^2
 have eq:a*v^4+b*v^2+c=a*M^3*R^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 Qn)
  rw[e,norm,qForm]
  linear_combination (a*lam*M^2*R^4)*pForm
 refine ⟨R,rootK,Rn,kn,qForm,?_,centre,det,⟨gamma,gamma4,shape⟩⟩
 rw[(unF S).1]
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow]
 change (a*v^4+b*v^2+c)/a=M^3*R^4
 rw[eq]
 field_simp[an]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end
end
