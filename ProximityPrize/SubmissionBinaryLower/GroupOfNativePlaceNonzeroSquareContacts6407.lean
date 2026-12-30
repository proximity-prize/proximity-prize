import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart5
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaPoleForms6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial uby
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
theorem JqW (f:F→+*L) (p:F[X]) (pn:p≠0) (x:L):
  ((Px p).map f).rootMultiplicity x=(p.map f).rootMultiplicity x % 2:=by
 classical
 let g:=EuclideanDomain.gcd p p.derivative
 let a:=p.map f
 let d:=(Px p).map f
 let b:=g.map f
 have gp:g∣p:=EuclideanDomain.gcd_dvd_left _ _
 have gd:g∣p.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=fun z=>pn (by simpa [z] using gp)
 have an:a≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr pn
 have bn:b≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr gn
 have dn:d≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr (uta p pn).1
 have ba:b*d=a:=by
  have fact:g*Px p=p:=EuclideanDomain.mul_div_cancel' gn gp
  simpa only [a,b,d,Polynomial.map_mul] using congrArg (Polynomial.map f) fact
 have M5:b∣a:=⟨d,ba.symm⟩
 have bd:b∣a.derivative:=by
  simpa only [a,b,derivative_map,coe_mapRingHom] using _root_.map_dvd (Polynomial.mapRingHom f) gd
 have greatest (q:L[X]) (qa:q∣a) (qd:q∣a.derivative):q∣b:=by
  have e:=congrArg (Polynomial.map f) (EuclideanDomain.gcd_eq_gcd_ab p p.derivative)
  simp only[Polynomial.map_add,Polynomial.map_mul,<-derivative_map] at e
  change b=_ at e
  rw[e]
  exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left qd _)
 let m:=a.rootMultiplicity x
 have e:=congrArg (Polynomial.rootMultiplicity x) ba
 rw[rootMultiplicity_mul (mul_ne_zero bn dn)] at e
 have da:=pow_rootMultiplicity_dvd a x
 obtain ⟨odd,even⟩:=u4G x a an
 change (m % 2=1→a.derivative≠0/\a.derivative.rootMultiplicity x=m-1) at odd
 change (m % 2=0->(X-C x)^m∣a.derivative) at even
 change d.rootMultiplicity x=m%2
 change b.rootMultiplicity x+d.rootMultiplicity x=m at e
 by_cases he:m%2=0
 .have Ls:=(le_rootMultiplicity_iff bn).mpr (greatest _ da (even he))
  change m<=b.rootMultiplicity x at Ls
  omega
 .have ho:m%2=1:=by omega
  obtain ⟨adn,adm⟩:=odd ho
  have AZK:=(le_rootMultiplicity_iff adn).mpr ((pow_rootMultiplicity_dvd b x).trans bd)
  rw[adm] at AZK
  have Ahd:=(le_rootMultiplicity_iff bn).mpr (greatest ((X-C x)^(m-1))
   ((le_rootMultiplicity_iff an).mp (by change m-1<=m;omega))
   ((le_rootMultiplicity_iff adn).mp (by rw[adm])))
  omega
open scoped Classical in
theorem unq [IsAlgClosed L] (f:F→+*L) (p:F[X]) (pn:p≠0)
  (s:Finset L) (cover:(p.map f).roots.toFinset ⊆ s):
  (Px p).natDegree=∑ x∈s,((p.map f).rootMultiplicity x % 2):=by
 have dn:=(Polynomial.map_ne_zero_iff f.injective).mpr (uta p pn).1
 have an:=(Polynomial.map_ne_zero_iff f.injective).mpr pn
 have sub:((Px p).map f).roots.toFinset ⊆ s:=by
  intro x hx
  have hx':=(Multiset.mem_toFinset.mp hx)
  have pos:=(rootMultiplicity_pos dn).mpr ((mem_roots dn).mp hx')
  rw[JqW f p pn x] at pos
  have LL:0<(p.map f).rootMultiplicity x:=by omega
  exact cover (Multiset.mem_toFinset.mpr ((mem_roots an).mpr ((rootMultiplicity_pos an).mp LL)))
 rw[<-natDegree_map_eq_of_injective f.injective (Px p),
  <-ujo _ _ sub]
 exact Finset.sum_congr rfl (fun x _=>JqW f p pn x)
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.uAQT
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubY u1R ubY.Ra
open ueD ujA ubl ucP
set_option maxHeartbeats 1900000
set_option maxRecDepth 5600
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem SRu {D:Mt} {S:Ra D}
  (Xo:usi S) (q:K[X]) (qn:q≠0)
  (BDs:q^2=(D.gj 2*D.gj 1).derivative):
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+Xo.K1.natDegree+Xo.AlU.natDegree:=by
 have e:=SRw S q qn BDs
 have A:=congrArg natDegree Xo.Dnx
 rw[natDegree_mul S.uzu Xo.GYc] at A
 have B:=congrArg natDegree Xo.EG2
 have dn:=pow_ne_zero 2 S.uzu
 have pn:=pow_ne_zero 4 Xo.GYc
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero dn pn) Xo.Cxy) Xo.EqS,
  natDegree_mul (mul_ne_zero dn pn) Xo.Cxy,natDegree_mul dn pn,
  natDegree_pow,natDegree_pow] at B
 rw[ujX S.p] at e ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.uAQT
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ucP ucB udk
open ujA uAQT ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
private theorem Lg (i:I):
  LY≠0/\LY.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4
 have dn:LY.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:LY≠0:=fun z=>dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero LY
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (ujw i)
 exact ⟨nn,by omega⟩
private theorem K3 {F:Type*} [Field F] (x:F)
  (p q:F[X]) (m:ℕ) (hs:q^2=p.derivative)
  (hd:(X-C x)^(2*m)∣p):(X-C x)^m∣q:=by
 by_cases hq:q=0
 .simp[hq]
 have d:p.derivative≠0:=hs ▸ pow_ne_zero _ hq
 have hp:p≠0:=fun z=>d (by rw[z,derivative_zero])
 have b:=(le_rootMultiplicity_iff hp).mpr hd
 have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x d
 rw[<-hs,pow_two,rootMultiplicity_mul (mul_ne_zero hq hq)] at e
 exact (le_rootMultiplicity_iff hq).mp (by omega)
private theorem Ln {D:Mt} (i:I) (three:D.k i=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (p q r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (X-C (BinaryIRSProfile.domain i))^6∣p^2+q*r:=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let h:=D.f1.eval y
 let z:=X-C x
 have he:h=a*y^4+b*y^2+c:=by
  unfold h
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 have hd:z^5∣h:=(SUh i three).1
 have bd:z^3∣b:=M1u i three
 have as:a.rootMultiplicity x=1:=(u2c i three ADn).2.2.2
 have ad:z^1∣a:=(le_rootMultiplicity_iff D.ucc).mp as.ge
 have ab:z^(2*2)∣a*b:=by simpa only [<-pow_add] using mul_dvd_mul ad bd
 have ah:z^(2*3)∣a*h:=by simpa only [<-pow_add] using mul_dvd_mul ad hd
 have bh:z^(2*4)∣b*h:=by simpa only [<-pow_add] using mul_dvd_mul bd hd
 change p^2=(a*c).derivative at p2
 change q^2=(a*b).derivative at q2
 change r^2=(b*c).derivative at r2
 have Lw:(p+q*y)^2=(a*h).derivative:=by
  rw[he,add_pow_char _ _ 2,mul_pow,p2,q2]
  have e:a*(a*y^4+b*y^2+c)=(a*y^2)^2+(a*b)*y^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   uc9,mul_zero,add_zero,zero_add]
  ring
 have Lx:(r+q*y^2)^2=(b*h).derivative:=by
  rw[he,add_pow_char _ _ 2,mul_pow,r2,q2]
  have e:b*(a*y^4+b*y^2+c)=(a*b)*y^4+(b*y)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   ufG,mul_zero,add_zero,add_zero,<-pow_mul y]
  ring
 have dq:=K3 x (a*b) q 2 q2 ab
 have dp:=K3 x (a*h) (p+q*y) 3 Lw ah
 have dr:=K3 x (b*h) (r+q*y^2) 4 Lx bh
 rw[show p^2+q*r=(p+q*y)^2+q*(r+q*y^2) by
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination -(q^2*y^2)*CharTwo.two_eq_zero (R:=K[X])]
 refine dvd_add ?_ ?_
 .simpa only [<-pow_mul] using pow_dvd_pow_of_dvd dp 2
 .simpa only [<-pow_add] using mul_dvd_mul dq dr
theorem RjM {D:Mt} (i:I) (three:D.k i=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (bn:D.gj 1≠0) (p q r:K[X]) (AUp T:E) (Kn:AUp≠0) (Tn:T≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (det:(KT p)^2+KT q*KT r=(KT LY)^2*AUp^2)
  (shape:AUp=KT (D.gj 2)*T^2):
  let x:=BinaryIRSProfile.domain i
  ord x (KT (D.gj 2))=1/\
   2<=ord x (KT (D.gj 1)/KT LY)/\0<ord x T:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 have a1:=(u2c i three ADn).2.2.2
 obtain ⟨Mn,M1⟩:=Lg i
 have b3:=(le_rootMultiplicity_iff bn).mpr (M1u i three)
 have nz (f:K[X]) (hn:f≠0):KT f≠0:=
  fun z=>hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have CIw:KT (p^2+q*r)=(KT LY)^2*AUp^2:=by
  simpa only [map_add,map_mul,map_pow] using det
 have LC:p^2+q*r≠0:=fun z=>mul_ne_zero (pow_ne_zero 2 (nz _ Mn)) (pow_ne_zero 2 Kn)
  (by rw[<-CIw,z,map_zero])
 have dp:=(le_rootMultiplicity_iff LC).mpr (Ln i three ADn p q r p2 q2 r2)
 have CWu:=congrArg (ord x) CIw
 rw[AKm,Tp _ (pow_ne_zero 2 (nz _ Mn)) (pow_ne_zero 2 Kn),
  Vj _ (nz _ Mn),Vj _ Kn,AKm,M1] at CWu
 have AAz:=congrArg (ord x) shape
 rw[Tp _ (nz _ D.ucc) (pow_ne_zero 2 Tn),Vj _ Tn,AKm,a1] at AAz
 rw[AKm,a1,uo4 _ bn Mn,M1]
 dsimp only[x] at CWu AAz
 omega
end
section
open Polynomial ubY ubY.Mt uea ucP
open uby ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "ι" => (algebraMap K L)
end
section
open Polynomial ubY ubY.Mt ucP
open udk ucB ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5200
set_option maxHeartbeats 2300000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "F" => FractionRing L[X]
local notation "embedK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] F)
end
section
open Polynomial ubY ubY.Mt ujA
open uAYP ucB uea uby
open ubi
open ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem F9u {D:Mt} (i:I) (pos:1<=D.k i) (small:D.k i<=4):
  let x:=BinaryIRSProfile.domain i
  D.f1.map (evalRingHom x)=0↔(D.gj 2).eval x=0/\(D.gj 1).eval x=0:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 have K7:(D.f1.map (evalRingHom x)).coeff 2=(D.gj 1).eval x:=by
  rw[coeff_map,D.umE,Fin.sum_univ_three]
  norm_num[coeff_add,coeff_C_mul_X_pow]
 have K8:(D.f1.map (evalRingHom x)).coeff 4=(D.gj 2).eval x:=by
  rw[coeff_map,D.umE,Fin.sum_univ_three]
  norm_num[coeff_add,coeff_C_mul_X_pow]
 constructor
 .intro fz
  rw[fz,coeff_zero] at K7 K8
  exact ⟨K8.symm,K7.symm⟩
 .rintro ⟨az,bz⟩
  have dv:=G3M (D:=D) i small (C y)
   (by change (X-C x)^8∣C y-C y;rw[sub_self];exact dvd_zero _)
  have d:X-C x∣D.f1.eval (C y):=by
   rw[<-pow_one (X-C x)]
   exact (pow_dvd_pow _ (by omega:1<=2*D.k i-1)).trans dv
  have e:=dvd_iff_isRoot.mp d
  change (D.f1.eval (C y)).eval x=0 at e
  have form:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
   rw[D.umE,Fin.sum_univ_three]
   simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
   ring
  rw[form,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e
  change (D.gj 0).eval (BinaryIRSProfile.domain i)=0 at e
  rw[D.umE,Fin.sum_univ_three]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
   Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]
noncomputable def uui (D:Mt):Finset I:=
 Finset.univ.filter (fun i=>D.k i=1/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0)
noncomputable def ujU (D:Mt):Finset I:=
 Finset.univ.filter (fun i=>D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0)
theorem urY (D:Mt):ujU D=
  Finset.univ.filter (fun i=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):=by
 ext i
 simp only[ujU,Finset.mem_filter,Finset.mem_univ,true_and]
 constructor
 .rintro ⟨two,a⟩
  have b:=upT (D:=D) i (by omega)
  exact ⟨two,(F9u (D:=D) i (by omega) (by omega)).mpr ⟨a,b⟩⟩
 .rintro ⟨two,AQS⟩
  exact ⟨two,((F9u (D:=D) i (by omega) (by omega)).mp AQS).1⟩
end
section
open Polynomial ubY ubY.Mt ucP
open ujA ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X
local notation "J" => (algebraMap L[X] (FractionRing L[X]))
noncomputable def uh4:I ↪ L:=⟨fun i=>jK (BinaryIRSProfile.domain i),
 (jK).injective.comp BinaryIRSProfile.domain.injective⟩
theorem SSM {D:Mt} {S:Ra D}
  {p q r:K[X]} (data:A0x S p q r):
  let dom:=(Finset.univ:Finset I).map uh4
  let d:=data.d.map jK
  let source:=data.source.map jK
  let dr:=d.roots.toFinset
  let sr:=source.roots.toFinset
  sr.card=data.source.natDegree/\sr∩dom=dr∩dom/\Disjoint (sr\dom) dr/\
   (∑ x∈dr,d.rootMultiplicity x)=data.d.natDegree:=by
 dsimp only
 let dom:=(Finset.univ:Finset I).map uh4
 let d:=data.d.map jK
 let e:=data.e.map jK
 let src:=data.source.map jK
 let M:=LY.map jK
 let dr:=d.roots.toFinset
 let sr:=src.roots.toFinset
 have df:src=M*e^8+d^8:=by
  simpa only [src,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.DD1
 have derivative:src.derivative=C (jK (LY.coeff 1))*e^8:=by
  simpa only [src,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,<-derivative_map] using
   congrArg (Polynomial.map jK) data.EpV
 have D8o:jK (LY.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1
 have dn:d≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.By2
 have en:e≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.Csv
 have FIG:src.derivative≠0:=by rw[derivative];exact mul_ne_zero (C_ne_zero.mpr D8o) (pow_ne_zero 8 en)
 have LP:src≠0:=fun z=>FIG (by rw[z,derivative_zero])
 have DeU:src.Separable:=(PerfectField.separable_iff_squarefree.mpr data.LEI).map
 have c:sr.card=data.source.natDegree:=by
  unfold sr
  rw[Multiset.toFinset_card_of_nodup (nodup_roots DeU),IsAlgClosed.card_roots_eq_natDegree]
  exact natDegree_map_eq_of_injective (jK).injective _
 have roots (x:L):x∈sr↔src.eval x=0:=(Multiset.mem_toFinset.trans (mem_roots LP))
 have dRoots (x:L):x∈dr↔d.eval x=0:=(Multiset.mem_toFinset.trans (mem_roots dn))
 have inter:sr∩dom=dr∩dom:=by
  ext x
  simp only[Finset.mem_inter,roots,dRoots]
  have h (hx:x∈dom):M.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   change (LY.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map,<-map_zero jK,eval₂_at_apply,ujw]
  constructor<;>rintro ⟨p,inD⟩<;>refine ⟨?_,inD⟩
  .rw[df,eval_add,eval_mul,eval_pow,eval_pow,h inD,zero_mul,zero_add] at p
   by_contra z
   exact pow_ne_zero 8 z p
  .rw[df,eval_add,eval_mul,eval_pow,eval_pow,h inD,p,zero_mul,zero_pow (by decide:8≠0),zero_add]
 have EIp:Disjoint (sr\dom) dr:=by
  apply Finset.disjoint_left.mpr
  intro x hx hd
  obtain ⟨hs,ho⟩:=Finset.mem_sdiff.mp hx
  have out (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun z=>
   ho (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,z⟩)
  have Gas:=u0m x out
  have WU:IsCoprime d e:=data.coprime.map (mapRingHom jK)
  have K5:=(G1d M d e src (jK (LY.coeff 1)) D8o WU df derivative x).1
   ((dRoots x).mp hd)
  exact mul_ne_zero Gas (pow_ne_zero 8 K5.1) (K5.2.1.symm.trans ((roots x).mp hs))
 have deg:(∑ x∈dr,d.rootMultiplicity x)=data.d.natDegree:=by
  rw[ujo d dr Finset.Subset.rfl]
  exact natDegree_map_eq_of_injective (jK).injective _
 exact ⟨c,inter,EIp,deg⟩
end
section
open Polynomial ubY ubY.Mt
open ubY.Ra u1R uAQT
open ucB ucP udk ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
structure CcS {D:Mt} (S:Ra D) (p q r:K[X]) where
 R:E
 AUp:E
 A3X:R≠0
 B40:AUp≠0
 Hag:(KT q)^2=KT (C (LY.coeff 1))*udN D
 BIi:KT r=KT q*(iV S)^2
 det:(KT p)^2+KT q*KT r=(KT LY)^2*AUp^2
 Fle:∃ gamma:K,gamma^4=LY.coeff 1/\AUp=KT (D.gj 2)*(KT (C gamma)*R)^2
 Uu:KT (D.gj 0)=KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2+
  KT (D.gj 2)*(KT LY)^3*R^4
 Iax:KT D.APd*KT (D.gj 2)*KT (C (LY.coeff 1))=
  (KT LY)^11*AUp^10
theorem SSw {D:Mt} (S:Ra D) (p0:S.P0=0)
  (gate:utS D)
  (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (flat:Ou (udN D)=0):Nonempty (CcS S p q r):=by
 obtain ⟨R,AUp,Rn,Kn,EaY,normal,BIi,det,kform⟩:=
  SSW S p0 gate p q r qn p2 q2 r2 flat
 have an:KT (D.gj 2)≠0:=fun z=>D.ucc
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have h:=(div_eq_iff an).mp normal
 have res:=ICX S (KT p) (KT q) (KT r) (KT LY) (AUp^2)
  (by rw[<-p2,map_pow]) (by rw[<-q2,map_pow]) (by rw[<-r2,map_pow]) det
 have L9:KT D.APd*KT (D.gj 2)*KT (C (LY.coeff 1))=
   (KT LY)^11*AUp^10:=by
  obtain ⟨gamma,Civ,shape⟩:=kform
  have scalar:(KT (C gamma))^4=KT (C (LY.coeff 1)):=by rw[<-map_pow,<-map_pow,Civ]
  rw[res,h,shape,<-scalar]
  ring
 refine ⟨⟨R,AUp,Rn,Kn,EaY,BIi,det,kform,?_,L9⟩⟩
 rw[(unF S).1] at h
 simp only[Uu,eval_add,eval_mul,eval_X,eval_C,eval_pow] at h
 linear_combination h-CharTwo.two_eq_zero (R:=E)*
  (KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2)
theorem CcS.q_degree {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0):
  2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
 have nz (f:K[X]) (hn:f≠0):KT f≠0:=fun z=>hn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mn:LY≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
 have p:=congrArg Mb data.Hag
 unfold udN at p
 rw[udA (nz _ qn),uc8 (nz _ (C_ne_zero.mpr ue4.2.1))
  (div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) (nz _ mn)),
  ufz (nz _ (mul_ne_zero D.ucc bn)) (nz _ mn),AAJ,
  AAJ,AAJ,AAJ,natDegree_C,
  natDegree_mul D.ucc bn,udu] at p
 norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_add,Nat.cast_add] at p
 exact p
theorem us8 {D:Mt} (S:Ra D) (j:Fin 3):
  Ou (KT (D.gj j)*iV S)=KT ((D.Pj j).comp (X^2)):=by
 let δ:=S.p.comp (X^2)
 have dn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have non:KT δ≠0:=fun z=>dn ((IsFractionRing.injective K[X] E) (by simpa using z))
 change Ou (KT (D.gj j)*(KT S.R/KT δ))=_
 rw[<-mul_div_assoc,<-map_mul,uv7 _ _ non,ufU,
  ufU,show δ.derivative=0 from uif S.p,
  map_zero,mul_zero,add_zero,uk2 S j,map_mul]
 field_simp<;>ring
theorem uy7 {D:Mt} (S:Ra D) (i j:Fin 3):
  KT (D.gj i*D.gj j).derivative*iV S=
   KT (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)):=by
 have h (k:Fin 3):KT (D.gj k).derivative*iV S+
   KT (D.gj k)*Ou (iV S)=KT ((D.Pj k).comp (X^2)):=by
  have e:=us8 S k
  rw[ugO,ufU] at e
  exact e
 rw[derivative_mul,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
 linear_combination (KT (D.gj j))*h i+(KT (D.gj i))*h j-
  CharTwo.two_eq_zero (R:=E)*KT (D.gj i)*KT (D.gj j)*Ou (iV S)
theorem CcS.resultant_orders {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (x:L):
  let j:=algebraMap K L
  (((D.APd.map j).rootMultiplicity x):ℤ)+((D.gj 2).map j).rootMultiplicity x=
   11*((LY.map j).rootMultiplicity x:ℤ)+10*ord x (extend j data.AUp):=by
 dsimp only
 let j:=algebraMap K L
 let K9:=algebraMap L[X] (FractionRing L[X])
 have nz (P:K[X]) (Pn:P≠0):K9 (P.map j)≠0:=by
  intro z
  apply Pn
  apply Polynomial.map_injective j j.injective
  rw[Polynomial.map_zero]
  apply IsFractionRing.injective L[X] (FractionRing L[X])
  rw[map_zero]
  exact z
 have mn:LY≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
 have a:=nz _ D.ucc
 have r:=nz _ D.CLi
 have lam:=nz _ (C_ne_zero.mpr ue4.2.1)
 have Kn:=(_root_.map_ne_zero (extend j)).mpr data.B40
 have e:=congrArg (extend j) data.Iax
 simp only[map_mul,map_pow,BJl] at e
 have u:=congrArg (ord x) e
 rw[Tp _ (mul_ne_zero r a) lam,Tp _ r a,
  Tp _ (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 Kn),Vj _ (nz _ mn),Vj _ Kn] at u
 simp only[K9,AKm,Polynomial.map_C,rootMultiplicity_C,Nat.cast_ofNat,Nat.cast_zero,add_zero] at u
 exact u
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ucP ucB
open ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem K2 (a:K[X]) (an:a≠0):KT a≠0:=
 fun e=>an ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
private theorem Kj:KT LY≠0:=by
 apply K2
 intro e
 have d:=udu
 rw[e,natDegree_zero] at d
 omega
theorem MsB {D:Mt} (q:K[X])
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (flat:Ou (udN D)=0):
  C (LY.coeff 1)*(D.gj 2*D.gj 1)=LY*q^2:=by
 let M:=KT LY
 let f:=udN D
 have p:KT (D.gj 2*D.gj 1)=M*f:=by
  unfold f udN M
  calc
   _=(KT (D.gj 2*D.gj 1)/KT LY)*KT LY:=
    (div_mul_cancel₀ _ Kj).symm
   _=_:=mul_comm _ _
 have e:=congrArg Ou p
 rw[ufU,<-q2,ugO,flat,mul_zero,add_zero] at e
 change KT (q^2)=Ou (KT LY)*f at e
 rw[ufU,ue4.1] at e
 apply IsFractionRing.injective K[X] E
 change KT (C (LY.coeff 1)*(D.gj 2*D.gj 1))=KT (LY*q^2)
 rw[map_mul KT (C (LY.coeff 1)) _,map_mul KT LY _,p,e]
 change KT (C (LY.coeff 1))*(KT LY*f)=
  KT LY*(KT (C (LY.coeff 1))*f)
 ring
structure EpO {D:Mt} (S:Ra D) (p q r:K[X]) where
 R:E
 T:E
 polar:E
 oA:E
 gamma:K
 Civ:gamma^4=LY.coeff 1
 B9m:T≠0
 HUt:C (LY.coeff 1)*(D.gj 2*D.gj 1)=LY*q^2
 normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
  (KT LY)^3*R^4+(KT LY)^4*T^4
 CCq:polar=KT (D.gj 2)*(KT (C gamma)*R)^2
 line:KT q*iV S+KT p=KT LY*polar
 HC6:oA=KT q*T+polar
 LEi:(KT p)^2+KT q*KT r=(KT LY)^2*oA^2
 BIi:KT q*(iV S)^2+KT r=KT q*(KT LY)^2*T^2
private theorem Lo {F:Type*} [Field F] [CharP F 2]
  (a b c M lam p q r v R T:F) (an:a≠0)
  (middle:lam*(a*b)=M*q^2) (wr:a*r^2+b*p^2+c*q^2=0)
  (normal:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
  (line:(q*v+p)^2=lam*M^2*a^2*R^4):
  (q*v^2+r)^2=(q*M^2*T^2)^2:=by
 have form:a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4):=(div_eq_iff an).mp normal |>.trans (mul_comm _ _)
 have e:a*(q*v^2+r)^2=q^2*(a*v^4+b*v^2+c)+b*(q*v+p)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination wr-(b*p^2+c*q^2+b*q^2*v^2)*CharTwo.two_eq_zero (R:=F)
 rw[form,line] at e
 have z:b*(lam*M^2*a^2*R^4)=a*q^2*M^3*R^4:=by
  calc
   _=lam*(a*b)*(M^2*a*R^4):=by ring
   _=_:=by rw[middle];ring
 rw[z] at e
 apply mul_left_cancel₀ an
 linear_combination e+(a*q^2*M^3*R^4)*CharTwo.two_eq_zero (R:=F)
theorem SSk {D:Mt} (S:Ra D) (p0:S.P0≠0)
  (gate:utS D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (flat:Ou (udN D)=0):
  Nonempty (EpO S p q r):=by
 let a:=KT (D.gj 2)
 let b:=KT (D.gj 1)
 let c:=KT (D.gj 0)
 let M:=KT LY
 let v:=iV S
 let lam:=KT (C (LY.coeff 1))
 have an:a≠0:=K2 _ D.ucc
 have sq:u9a D:=by
  unfold u9a
  rw[<-q2]
  exact MsB q q2 flat
 obtain ⟨R,T,norm⟩:=Jpk S gate (Or.inr sq)
 obtain ⟨γ,hγ,raw⟩:=u0r S p q p2 q2 R T norm
 let J:=a*(KT (C γ)*R)^2
 have line:KT q*v+KT p=M*J:=by
  dsimp only[v,M,J,a]
  rw[<-mul_assoc]
  exact raw
 have g:(KT (C γ))^4=lam:=by rw[<-map_pow,<-C_pow,hγ]
 have l2:(KT q*v+KT p)^2=lam*M^2*a^2*R^4:=by
  rw[line]
  unfold J
  rw[mul_pow,mul_pow,<-pow_mul,mul_pow,g]
  ring
 have K6:=MsB q q2 flat
 have middle:lam*(a*b)=M*(KT q)^2:=by
  simpa only [lam,a,b,M,map_mul,map_pow] using congrArg KT K6
 have wr:a*(KT r)^2+b*(KT p)^2+c*(KT q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg KT
   (IDB (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 q2 r2)
 have form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at norm
  simpa only [Uu,eval_add,eval_mul,eval_X,eval_C,eval_pow] using norm
 have K4:KT q*v^2+KT r=KT q*M^2*T^2:=by
  have eq:=Lo a b c M lam (KT p) (KT q) (KT r) v R T
   an middle wr form l2
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have Tn:T≠0:=by
  intro h
  let e:E:=(KT r+KT q*v^2)/M^2
  have en:e=0:=by
   unfold e
   rw[add_comm,K4,h,zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_div]
  have z:=ICY S (KT q) (KT r) M e
   Kj (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) rfl
  simp only[en,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
  exact K2 _ (mt (uhb _).mp p0) z.symm
 let κ:=KT q*T+J
 have det:(KT p)^2+KT q*KT r=M^2*κ^2:=by
  have e:=congrArg (fun x:E=>x^2) line
  rw[add_pow_char _ _ 2,mul_pow,mul_pow] at e
  have cl:=congrArg (KT q*·) K4
  unfold κ
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination cl+e-((KT q)^2*v^2)*CharTwo.two_eq_zero (R:=E)
 exact ⟨⟨R,T,J,κ,γ,hγ,Tn,K6,norm,rfl,line,rfl,det,K4⟩⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private theorem LR:Ou (0:E)=0:=by
 rw[<-map_zero (algebraMap F[X] E),ufU,derivative_zero,map_zero]
private theorem L5 (a b:E):a+b+b=a:=by
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem SyS (x:F) {a q py M J V:E}
  (an:a≠0) (qn:q≠0) (jn:J≠0)
  (line:q*V+py=M*J) (flat:Ou (a*J/q)=0)
  (L6:Ou M≠0) (LI:ord x (Ou M)=0)
  (AV0:Ou (a*V)=0\/0<=ord x (Ou (a*V)))
  (higher:py=0\/ord x J<ord x py-1):
  0<=ord x a+ord x J-ord x q:=by
 let w:=a*J/q
 have wn:w≠0:=div_ne_zero (mul_ne_zero an jn) qn
 have eq:a*V=a*py/q+M*w:=by
  have rel:q*V=M*J+py:=by rw[<-line,L5]
  unfold w
  rw[<-mul_div_assoc M (a*J) q,<-add_div,eq_div_iff qn]
  linear_combination a*rel
 have ed:Ou (a*V)=Ou (a*py/q)+Ou M*w:=by
  rw[eq,ufR,ugO,show Ou w=0 from flat,
   mul_zero,add_zero]
 have L8:=mul_ne_zero L6 wn
 have zo:ord x (Ou M*w)=ord x a+ord x J-ord x q:=by
  rw[Tp x L6 wn,LI,zero_add]
  unfold w
  rw[AOi x (mul_ne_zero an jn) qn,Tp x an jn]
 by_cases h:Ou (a*py/q)=0
 .rw[ed,h,zero_add] at AV0
  simpa only [zo] using AV0.resolve_left L8
 have pn:py≠0:=fun z=>h (by rw[z,mul_zero,zero_div,LR])
 have d:=ugV x (div_ne_zero (mul_ne_zero an pn) qn) h
 rw[AOi x (mul_ne_zero an pn) qn,Tp x an pn] at d
 have p:=higher.resolve_left pn
 have order:ord x (Ou M*w)<ord x (Ou (a*py/q)):=by
  rw[zo]
  omega
 have min:=uiJ x L8 h order
 rw[ed,add_comm] at AV0
 simpa only [min.2,zo] using AV0.resolve_left min.1
theorem R9i (x:F) {q py M J V:E}
  (qn:q≠0) (mn:M≠0) (jn:J≠0) (line:q*V+py=M*J)
  (higher:py=0\/ord x M+ord x J<ord x py):
  V≠0/\ord x V=ord x M+ord x J-ord x q:=by
 have rel:q*V=M*J+py:=by rw[<-line,L5]
 have L7:=mul_ne_zero mn jn
 have main:q*V≠0/\ord x (q*V)=ord x M+ord x J:=by
  by_cases pn:py=0
  .rw[rel,pn,add_zero,Tp x mn jn]
   exact ⟨L7,rfl⟩
  have hi:=higher.resolve_left pn
  have m:=uiJ x L7 pn (by rw[Tp x mn jn];exact hi)
  rw[rel]
  exact ⟨m.1,m.2.trans (Tp x mn jn)⟩
 have vn:=right_ne_zero_of_mul main.1
 have e:=main.2
 rw[Tp x qn vn] at e
 exact ⟨vn,by omega⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ucP ucB
open uu7 ujA udk ubl
open ubi ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2700000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
theorem SyT {F:Type*} [Field F] (x:F):
  ord x (0:FractionRing F[X])=0:=by
 rw[<-map_zero (algebraMap F[X] (FractionRing F[X])),AKm,rootMultiplicity_zero,Nat.cast_zero]
theorem uh8 {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
  [PerfectRing F 2] [PerfectRing L 2] (j:F→+*L) (v:FractionRing F[X]):
  Ou (extend j v)=extend j (Ou v):=by
 obtain ⟨p,d,dn,e⟩:=IsFractionRing.div_surjective F[X] v
 have den:=nonZeroDivisors.ne_zero dn
 have mon:algebraMap F[X] (FractionRing F[X]) d≠0:=
  fun z=>den ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
 have md:algebraMap L[X] (FractionRing L[X]) (d.map j)≠0:=by
  rw[<-BJl]
  exact (_root_.map_ne_zero (extend j)).mpr mon
 rw[<-e,map_div₀,BJl,BJl,
  uv8 _ _ md,uv8 _ _ mon,
  map_div₀,map_pow,BJl,BJl,<-Polynomial.map_mul,<-derivative_map]
theorem IEd {D:Mt} (S:Ra D)
  (q:K[X]) (q2:q^2=(D.gj 2*D.gj 1).derivative) (y:K):
  let v:=iV S+KT (C y)
  (KT q)^2*v=
   KT (D.gj 2)*Ou (KT (D.gj 1)*v)+
   KT (D.gj 1)*Ou (KT (D.gj 2)*v):=by
 dsimp only
 rw[<-map_pow,q2,derivative_mul,map_add,map_mul,map_mul,
  ugO,ugO,ufU,
  ufU]
 linear_combination
  -(KT (D.gj 2)*KT (D.gj 1)*Ou (iV S+KT (C y)))*
   CharTwo.two_eq_zero (R:=E)
theorem u4x {D:Mt} (S:Ra D)
  (i:I) (small:D.k i<=3):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  let V:=iV S+KT (C y)
  (Ou (KT (D.gj 2)*V)=0 \/
   (2*D.k i-4:ℕ)<=ord x (Ou (KT (D.gj 2)*V)))/\
  (Ou (KT (D.gj 1)*V)=0 \/
   (2*D.k i-2:ℕ)<=ord x (Ou (KT (D.gj 1)*V))):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let V:=iV S+KT y
 have dn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have v:V=KT U/KT δ:=by
  unfold V U
  change KT S.R/KT δ+KT y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ dn]<;>ring
 have j:(X-C x)^8∣y-C (D.y i):=by
  unfold y
  rw[sub_self]
  exact dvd_zero _
 obtain ⟨_,db,da⟩:=u0q S i (by omega) y derivative_C j
 constructor
 .change Ou (KT (D.gj 2)*V)=0 \/
   (2*D.k i-4:ℕ)<=ord x (Ou (KT (D.gj 2)*V))
  rw[v,<-mul_div_assoc,<-map_mul]
  exact u8Q x (D.gj 2*U) δ dn (uif _) _ da
 .change Ou (KT (D.gj 1)*V)=0 \/
   (2*D.k i-2:ℕ)<=ord x (Ou (KT (D.gj 1)*V))
  rw[v,<-mul_div_assoc,<-map_mul]
  exact u8Q x (D.gj 1*U) δ dn (uif _) _ db
theorem uqS {D:Mt} (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval (C (D.y i)):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 have shift:(D.f1.eval (C y)).comp (C x+X)=(VZ x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero]
  unfold VZ
  rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e
 apply uum
 intro n hn
 rw[shift]
 exact (D.unm i).2 n 0 (by omega)
theorem G3L {D:Mt} (i:I) (hi:2<=D.k i)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  let y:=C (D.y i)
  let P:=p+q*y
  let R:=r+q*y^2
  (P=0\/1<=P.rootMultiplicity x)/\(R=0\/1<=R.rootMultiplicity x):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let P:=p+q*y
 let R:=r+q*y^2
 let c:=D.f1.eval y
 obtain ⟨pe,re⟩:=urZ p q r y p2 q2 r2
 have cost (a u:K[X]) (u2:u^2=(a*c).derivative):
   u=0\/1<=u.rootMultiplicity x:=by
  by_cases un:u=0
  .exact Or.inl un
  have dn:(a*c).derivative≠0:=fun z=>pow_ne_zero 2 un (u2.trans z)
  have Lq:a*c≠0:=fun z=>dn (by rw[z,derivative_zero])
  have d:(X-C x)^3∣a*c:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (uqS i)) _
  have t:=(le_rootMultiplicity_iff Lq).mpr d
  have lower:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (a*c) x dn
  rw[<-u2,pow_two,rootMultiplicity_mul (mul_ne_zero un un)] at lower
  exact Or.inr (by omega)
 exact ⟨cost (D.gj 2) P pe,cost (D.gj 1) R re⟩
