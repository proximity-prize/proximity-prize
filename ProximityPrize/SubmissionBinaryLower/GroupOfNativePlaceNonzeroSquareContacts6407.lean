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
lemma uAk9 (f:F →+* L)(p:F[X])(h:p≠0)(x:L):
  ((denominator p).map f).rootMultiplicity x=(p.map f).rootMultiplicity x % 2:=by
 classical
 let g:=EuclideanDomain.gcd p p.derivative;let a:=p.map f;let d:=(denominator p).map f;let b:=g.map f;have l:g∣p:=EuclideanDomain.gcd_dvd_left _ _;have t:g∣p.derivative:=EuclideanDomain.gcd_dvd_right _ _;have k:g≠0:=fun z=> h (by simpa [z] using l)
 have an:a≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr h;have c:b≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr k;have s:d≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr (uta p h).1
 have j:b*d=a:=by
  have o:g*denominator p=p:=EuclideanDomain.mul_div_cancel' k l;simpa only [a,b,d,Polynomial.map_mul] using congrArg (Polynomial.map f) o
 have y:b∣a:=⟨d,j.symm⟩
 have bd:b∣a.derivative:=by
  simpa only [a,b,derivative_map,coe_mapRingHom] using _root_.map_dvd (Polynomial.mapRingHom f) t
 have i (q:L[X]) (qa:q∣a) (qd:q∣a.derivative):q∣b:=by
  have e:=congrArg (Polynomial.map f) (EuclideanDomain.gcd_eq_gcd_ab p p.derivative);simp only[Polynomial.map_add,Polynomial.map_mul,<- derivative_map] at e;change b=_ at e;rw[e];exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left qd _)
 let m:=a.rootMultiplicity x;have e:=congrArg (Polynomial.rootMultiplicity x) j;rw[rootMultiplicity_mul (mul_ne_zero c s)] at e;have da:=pow_rootMultiplicity_dvd a x;obtain ⟨odd,even⟩:=u4G x a an;change (m % 2=1→a.derivative≠0/\a.derivative.rootMultiplicity x=m-1) at odd;change (m % 2=0->(X-C x)^m∣a.derivative) at even;change d.rootMultiplicity x=m%2;change b.rootMultiplicity x+d.rootMultiplicity x=m at e
 by_cases he:m%2=0
 .have r:=(le_rootMultiplicity_iff c).mpr (i _ da (even he))
  change m<=b.rootMultiplicity x at r;omega
 .have v:m%2=1:=by omega
  obtain ⟨adn,adm⟩:=odd v;have n:=(le_rootMultiplicity_iff adn).mpr ((pow_rootMultiplicity_dvd b x).trans bd);rw[adm] at n
  have w:=(le_rootMultiplicity_iff c).mpr (i ((X-C x)^(m-1))
   ((le_rootMultiplicity_iff an).mp (by change m-1<=m;omega))
   ((le_rootMultiplicity_iff adn).mp (by rw[adm])))
  omega
open scoped Classical in
lemma unq [IsAlgClosed L](f:F →+* L)(p:F[X])(a:p≠0)(s:Finset L)(d:(p.map f).roots.toFinset ⊆ s):
  (denominator p).natDegree = ∑ x∈s,((p.map f).rootMultiplicity x % 2):=by
 have c:=(Polynomial.map_ne_zero_iff f.injective).mpr (uta p a).1;have b:=(Polynomial.map_ne_zero_iff f.injective).mpr a
 have i:((denominator p).map f).roots.toFinset ⊆ s:=by
  intro x hx;have g:=(Multiset.mem_toFinset.mp hx);have h:=(rootMultiplicity_pos c).mpr ((mem_roots c).mp g);rw[uAk9 f p a x] at h;have e:0<(p.map f).rootMultiplicity x:=by omega
  exact d (Multiset.mem_toFinset.mpr ((mem_roots b).mpr ((rootMultiplicity_pos b).mp e)))
 rw[<- natDegree_map_eq_of_injective f.injective (denominator p),
  <- ujo _ _ i]
 exact Finset.sum_congr rfl (fun x _=> uAk9 f p a x)
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.uAQT
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubY u1R ubY.ubh
open ueD ujA ubl ucP
set_option maxHeartbeats 1900000
set_option maxRecDepth 5600
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma uCZK {D:ubN} {S:ubh D}(a:usi S)(q:K[X])(f:q≠0)(d:q^2=(D.gj 2*D.gj 1).derivative):
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+a.K1.natDegree+a.Lam1.natDegree:=by
 have e:=uCZN S q f d;have A:=congrArg natDegree a.hp_fac;rw[natDegree_mul S.uzu a.hp1_ne] at A;have B:=congrArg natDegree a.hM21_fac;have b:=pow_ne_zero 2 S.uzu;have c:=pow_ne_zero 4 a.hp1_ne
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero b c) a.hK1_ne) a.hLam1_ne,
  natDegree_mul (mul_ne_zero b c) a.hK1_ne,natDegree_mul b c,
  natDegree_pow,natDegree_pow] at B
 rw[ujX S.p] at e ⊢;omega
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
private lemma uCTr (i:I):
  Ndom≠0/\Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4;have a:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have b:Ndom≠0:=fun z=> a (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) a
 rw[line,rootMultiplicity_C] at d;have p:=(rootMultiplicity_pos b).mpr (ujw i);exact ⟨b,by omega⟩
private lemma uAmU {F:Type*} [Field F](x:F)(p q:F[X])(m:ℕ)(c:q^2=p.derivative)(f:(X-C x)^(2*m)∣p):(X-C x)^m∣q:=by
 by_cases a:q=0
 .simp[a]
 have d:p.derivative≠0:=c ▸ pow_ne_zero _ a;have g:p≠0:=fun z=> d (by rw[z,derivative_zero])
 have b:=(le_rootMultiplicity_iff g).mpr f;have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x d;rw[<- c,pow_two,rootMultiplicity_mul (mul_ne_zero a a)] at e;exact (le_rootMultiplicity_iff a).mp (by omega)
private lemma uCdE {D:ubN}(i:I)(g:D.k i=3)(n:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative):
  (X-C (BinaryIRSProfile.domain i))^6∣p^2+q*r:=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let h:=D.f1.eval y;let z:=X-C x
 have he:h=a*y^4+b*y^2+c:=by
  unfold h;rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c];ring
 have l:z^5∣h:=(uCdF i g).1;have j:z^3∣b:=uBAT i g;have as:a.rootMultiplicity x=1:=(u2c i g n).2.2.2;have ad:z^1∣a:=(le_rootMultiplicity_iff D.ucc).mp as.ge;have t:z^(2*2)∣a*b:=by simpa only [<- pow_add] using mul_dvd_mul ad j
 have v:z^(2*3)∣a*h:=by simpa only [<- pow_add] using mul_dvd_mul ad l
 have w:z^(2*4)∣b*h:=by simpa only [<- pow_add] using mul_dvd_mul j l
 change p^2=(a*c).derivative at p2;change q^2=(a*b).derivative at d;change r^2=(b*c).derivative at m
 have o:(p+q*y)^2=(a*h).derivative:=by
  rw[he,add_pow_char _ _ 2,mul_pow,p2,d];have e:a*(a*y^4+b*y^2+c)=(a*y^2)^2+(a*b)*y^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   uc9,mul_zero,add_zero,zero_add]
  ring
 have s:(r+q*y^2)^2=(b*h).derivative:=by
  rw[he,add_pow_char _ _ 2,mul_pow,m,d];have e:b*(a*y^4+b*y^2+c)=(a*b)*y^4+(b*y)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   ufG,mul_zero,add_zero,add_zero,<- pow_mul y]
  ring
 have dq:=uAmU x (a*b) q 2 d t;have dp:=uAmU x (a*h) (p+q*y) 3 o v;have dr:=uAmU x (b*h) (r+q*y^2) 4 s w
 rw[show p^2+q*r=(p+q*y)^2+q*(r+q*y^2) by
  rw[add_pow_char _ _ 2,mul_pow];linear_combination -(q^2*y^2)*CharTwo.two_eq_zero (R:=K[X])]
 refine dvd_add ?_ ?_
 .simpa only [<- pow_mul] using pow_dvd_pow_of_dvd dp 2
 .simpa only [<- pow_add] using mul_dvd_mul dq dr
lemma uBVD {D:ubN}(i:I)(c:D.k i=3)(e:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(n:D.gj 1≠0)(p q r:K[X])(a T:E)(d:a≠0)(l:T≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(v:q^2=(D.gj 2*D.gj 1).derivative)(w:r^2=(D.gj 1*D.gj 0).derivative)(t:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*a^2)(s:a=planeMap (D.gj 2)*T^2):
  let x:=BinaryIRSProfile.domain i
  ord x (planeMap (D.gj 2))=1 /\
   2<= ord x (planeMap (D.gj 1)/planeMap Ndom)/\0< ord x T:=by
 dsimp only;let x:=BinaryIRSProfile.domain i;have m:=(u2c i c e).2.2.2;obtain ⟨Mn,M1⟩:=uCTr i;have y:=(le_rootMultiplicity_iff n).mpr (uBAT i c)
 have b (f:K[X]) (hn:f≠0):planeMap f≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have h:planeMap (p^2+q*r)=(planeMap Ndom)^2*a^2:=by
  simpa only [map_add,map_mul,map_pow] using t
 have o:p^2+q*r≠0:=fun z=> mul_ne_zero (pow_ne_zero 2 (b _ Mn)) (pow_ne_zero 2 d)
  (by rw[<- h,z,map_zero])
 have dp:=(le_rootMultiplicity_iff o).mpr (uCdE i c e p q r p2 v w);have g:=congrArg (ord x) h
 rw[ord_algebraMap,ord_mul _ (pow_ne_zero 2 (b _ Mn)) (pow_ne_zero 2 d),
  ord_pow _ (b _ Mn),ord_pow _ d,ord_algebraMap,M1] at g
 have j:=congrArg (ord x) s;rw[ord_mul _ (b _ D.ucc) (pow_ne_zero 2 l),ord_pow _ l,ord_algebraMap,m] at j;rw[ord_algebraMap,m,uo4 _ n Mn,M1];dsimp only[x] at g j;omega
end
section
open Polynomial ubY ubY.ubN uea ucP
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
open Polynomial ubY ubY.ubN ucP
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
open Polynomial ubY ubY.ubN ujA
open uAYP ucB uea uby
open ubi
open ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma uAB6 {D:ubN}(i:I)(j:1<= D.k i)(c:D.k i<=4):
  let x:=BinaryIRSProfile.domain i
  D.f1.map (evalRingHom x)=0↔(D.gj 2).eval x=0/\(D.gj 1).eval x=0:=by
 dsimp only;let x:=BinaryIRSProfile.domain i;let y:=D.y i
 have a:(D.f1.map (evalRingHom x)).coeff 2=(D.gj 1).eval x:=by
  rw[coeff_map,D.umE,Fin.sum_univ_three];norm_num[coeff_add,coeff_C_mul_X_pow]
 have b:(D.f1.map (evalRingHom x)).coeff 4=(D.gj 2).eval x:=by
  rw[coeff_map,D.umE,Fin.sum_univ_three];norm_num[coeff_add,coeff_C_mul_X_pow]
 constructor
 .intro h
  rw[h,coeff_zero] at a b;exact ⟨b.symm,a.symm⟩
 .rintro ⟨az,bz⟩
  have g:=uAGh (D:=D) i c (C y)
   (by change (X-C x)^8∣C y-C y;rw[sub_self];exact dvd_zero _)
  have d:X-C x∣D.f1.eval (C y):=by
   rw[<-pow_one (X-C x)];exact (pow_dvd_pow _ (by omega:1<=2*D.k i-1)).trans g
  have e:=dvd_iff_isRoot.mp d;change (D.f1.eval (C y)).eval x=0 at e
  have f:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
   rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_C,eval_pow,eval_X];ring
  rw[f,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e;change (D.gj 0).eval (BinaryIRSProfile.domain i)=0 at e;rw[D.umE,Fin.sum_univ_three]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
   Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]
noncomputable def uui (D:ubN):Finset I:=
 Finset.univ.filter (fun i=> D.k i=1/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0)
noncomputable def ujU (D:ubN):Finset I:=
 Finset.univ.filter (fun i=> D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0)
lemma urY (D:ubN):ujU D=
  Finset.univ.filter (fun i=> D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):=by
 ext i;simp only[ujU,Finset.mem_filter,Finset.mem_univ,true_and];constructor
 .rintro ⟨two,a⟩
  have b:=upT (D:=D) i (by omega)
  exact ⟨two,(uAB6 (D:=D) i (by omega) (by omega)).mpr ⟨a,b⟩⟩
 .rintro ⟨two,fibre⟩
  exact ⟨two,((uAB6 (D:=D) i (by omega) (by omega)).mp fibre).1⟩
end
section
open Polynomial ubY ubY.ubN ucP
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
noncomputable def uh4:I ↪ L:=⟨fun i=> jK (BinaryIRSProfile.domain i),
 (jK).injective.comp BinaryIRSProfile.domain.injective⟩
lemma uCZp {D:ubN} {S:ubh D}
  {p q r:K[X]}(data:NativeFlatBetaData S p q r):
  let g:=(Finset.univ:Finset I).map uh4;let d:=data.d.map jK;let source:=data.source.map jK;let b:=d.roots.toFinset;let f:=source.roots.toFinset
  f.card=data.source.natDegree/\f∩g=b∩g/\Disjoint (f\g) b /\
   (∑ x∈b,d.rootMultiplicity x)=data.d.natDegree:=by
 dsimp only;let g:=(Finset.univ:Finset I).map uh4;let d:=data.d.map jK;let e:=data.e.map jK;let a:=data.source.map jK;let M:=Ndom.map jK;let b:=d.roots.toFinset;let f:=a.roots.toFinset
 have j:a=M*e^8+d^8:=by
  simpa only [a,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.source_form
 have derivative:a.derivative=C (jK (Ndom.coeff 1))*e^8:=by
  simpa only [a,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,<-derivative_map] using
   congrArg (Polynomial.map jK) data.source_derivative
 have m:jK (Ndom.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1;have dn:d≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.d_ne;have en:e≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.e_ne;have n:a.derivative≠0:=by rw[derivative];exact mul_ne_zero (C_ne_zero.mpr m) (pow_ne_zero 8 en)
 have w:a≠0:=fun z=> n (by rw[z,derivative_zero])
 have v:a.Separable:=(PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
 have c:f.card=data.source.natDegree:=by
  unfold f;rw[Multiset.toFinset_card_of_nodup (nodup_roots v),IsAlgClosed.card_roots_eq_natDegree];exact natDegree_map_eq_of_injective (jK).injective _
 have roots (x:L):x∈f↔a.eval x=0:=(Multiset.mem_toFinset.trans (mem_roots w));have l (x:L):x∈b↔d.eval x=0:=(Multiset.mem_toFinset.trans (mem_roots dn))
 have t:f∩g=b∩g:=by
  ext x;simp only[Finset.mem_inter,roots,l]
  have h (hx:x∈g):M.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx;change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0;rw[eval_map,<-map_zero jK,eval₂_at_apply,ujw]
  constructor<;>rintro ⟨p,inD⟩<;>refine ⟨?_,inD⟩
  .rw[j,eval_add,eval_mul,eval_pow,eval_pow,h inD,zero_mul,zero_add] at p
   by_contra z
   exact pow_ne_zero 8 z p
  .rw[j,eval_add,eval_mul,eval_pow,eval_pow,h inD,p,zero_mul,zero_pow (by decide:8≠0),zero_add]
 have s:Disjoint (f\g) b:=by
  apply Finset.disjoint_left.mpr;intro x hx hd;obtain ⟨hs,ho⟩:=Finset.mem_sdiff.mp hx
  have aa (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun z=>
   ho (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,z⟩)
  have o:=u0m x aa;have y:IsCoprime d e:=data.coprime.map (mapRingHom jK)
  have k:=(uADt M d e a (jK (Ndom.coeff 1)) m y j derivative x).1
   ((l x).mp hd)
  exact mul_ne_zero o (pow_ne_zero 8 k.1) (k.2.1.symm.trans ((roots x).mp hs))
 have deg:(∑ x∈b,d.rootMultiplicity x)=data.d.natDegree:=by
  rw[ujo d b Finset.Subset.rfl];exact natDegree_map_eq_of_injective (jK).injective _
 exact ⟨c,t,s,deg⟩
end
section
open Polynomial ubY ubY.ubN
open ubY.ubh u1R uAQT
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
structure NativePureSquareData {D:ubN}(S:ubh D)(p q r:K[X]) where
 R:E
 rootK:E
 R_ne:R≠0
 rootK_ne:rootK≠0
 q_form:(planeMap q)^2=planeMap (C (Ndom.coeff 1))*udN D
 centre:planeMap r=planeMap q*(planeValue S)^2
 det:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2
 root_form: ∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
 quartic:planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
  planeMap (D.gj 2)*(planeMap Ndom)^3*R^4
 resultant_eq:planeMap D.ResY*planeMap (D.gj 2)*planeMap (C (Ndom.coeff 1))=
  (planeMap Ndom)^11*rootK^10
lemma uCaY {D:ubN}(S:ubh D)(p0:S.P0=0)(f:utS D)(p q r:K[X])(j:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative)(e:rationalDerivative (udN D)=0):Nonempty (NativePureSquareData S p q r):=by
 obtain ⟨R,rootK,Rn,Kn,qForm,normal,centre,det,kform⟩:=
  uCa4 S p0 f p q r j p2 a b e
 have i:planeMap (D.gj 2)≠0:=fun z=> D.ucc
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have h:=(div_eq_iff i).mp normal
 have g:=uAVK S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
  (by rw[<-p2,map_pow]) (by rw[<-a,map_pow]) (by rw[<-b,map_pow]) det
 have c:planeMap D.ResY*planeMap (D.gj 2)*planeMap (C (Ndom.coeff 1))=
   (planeMap Ndom)^11*rootK^10:=by
  obtain ⟨gamma,gamma4,shape⟩:=kform;have d:(planeMap (C gamma))^4=planeMap (C (Ndom.coeff 1)):=by rw[<-map_pow,<-map_pow,gamma4]
  rw[g,h,shape,<-d];ring
 refine ⟨⟨R,rootK,Rn,Kn,qForm,centre,det,kform,?_,c⟩⟩;rw[(unF S).1] at h;simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] at h
 linear_combination h-CharTwo.two_eq_zero (R:=E)*
  (planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2)
lemma NativePureSquareData.q_degree {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(b:D.gj 1≠0)(d:q≠0):
  2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
 have a (f:K[X]) (hn:f≠0):planeMap f≠0:=fun z=> hn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have c:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have p:=congrArg spatialDegree data.q_form;unfold udN at p
 rw[udA (a _ d),uc8 (a _ (C_ne_zero.mpr ue4.2.1))
  (div_ne_zero (a _ (mul_ne_zero D.ucc b)) (a _ c)),
  ufz (a _ (mul_ne_zero D.ucc b)) (a _ c),spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,
  natDegree_mul D.ucc b,udu] at p
 norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_add,Nat.cast_add] at p;exact p
lemma us8 {D:ubN}(S:ubh D)(j:Fin 3):
  rationalDerivative (planeMap (D.gj j)*planeValue S)=planeMap ((D.Pj j).comp (X^2)):=by
 let δ:=S.p.comp (X^2);have b:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 have a:planeMap δ≠0:=fun z=> b ((IsFractionRing.injective K[X] E) (by simpa using z))
 change rationalDerivative (planeMap (D.gj j)*(planeMap S.R/planeMap δ))=_
 rw[<-mul_div_assoc,<-map_mul,uv7 _ _ a,ufU,
  ufU,show δ.derivative=0 from uif S.p,
  map_zero,mul_zero,add_zero,uk2 S j,map_mul]
 field_simp<;>ring
lemma uy7 {D:ubN}(S:ubh D)(i j:Fin 3):
  planeMap (D.gj i*D.gj j).derivative*planeValue S =
   planeMap (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)):=by
 have h (k:Fin 3):planeMap (D.gj k).derivative*planeValue S+
   planeMap (D.gj k)*rationalDerivative (planeValue S)=planeMap ((D.Pj k).comp (X^2)):=by
  have e:=us8 S k;rw[ugO,ufU] at e;exact e
 rw[derivative_mul,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
 linear_combination (planeMap (D.gj j))*h i+(planeMap (D.gj i))*h j-
  CharTwo.two_eq_zero (R:=E)*planeMap (D.gj i)*planeMap (D.gj j)*rationalDerivative (planeValue S)
lemma NativePureSquareData.resultant_orders {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(x:L):
  let j:=algebraMap K L
  (((D.ResY.map j).rootMultiplicity x):ℤ)+((D.gj 2).map j).rootMultiplicity x=
   11*((Ndom.map j).rootMultiplicity x:ℤ)+10*ord x (extend j data.rootK):=by
 dsimp only;let j:=algebraMap K L;let c:=algebraMap L[X] (FractionRing L[X])
 have b (P:K[X]) (Pn:P≠0):c (P.map j)≠0:=by
  intro z;apply Pn;apply Polynomial.map_injective j j.injective;rw[Polynomial.map_zero];apply IsFractionRing.injective L[X] (FractionRing L[X]);rw[map_zero];exact z
 have f:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have a:=b _ D.ucc;have r:=b _ D.ResY_ne_zero;have lam:=b _ (C_ne_zero.mpr ue4.2.1);have d:=(_root_.map_ne_zero (extend j)).mpr data.rootK_ne;have e:=congrArg (extend j) data.resultant_eq;simp only[map_mul,map_pow,extend_algebraMap] at e;have u:=congrArg (ord x) e
 rw[ord_mul _ (mul_ne_zero r a) lam,ord_mul _ r a,
  ord_mul _ (pow_ne_zero 11 (b _ f)) (pow_ne_zero 10 d),ord_pow _ (b _ f),ord_pow _ d] at u
 simp only[c,ord_algebraMap,Polynomial.map_C,rootMultiplicity_C,Nat.cast_ofNat,Nat.cast_zero,add_zero] at u;exact u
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
private lemma uAjt (a:K[X])(b:a≠0):planeMap a≠0:=
 fun e=> b ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
private lemma uA8m:planeMap Ndom≠0:=by
 apply uAjt;intro e;have d:=udu;rw[e,natDegree_zero] at d;omega
lemma uA9q {D:ubN}(q:K[X])(b:q^2=(D.gj 2*D.gj 1).derivative)(a:rationalDerivative (udN D)=0):
  C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*q^2:=by
 let M:=planeMap Ndom
 let f:=udN D
 have p:planeMap (D.gj 2*D.gj 1)=M*f:=by
  unfold f udN M
  calc
   _=(planeMap (D.gj 2*D.gj 1)/planeMap Ndom)*planeMap Ndom:=
    (div_mul_cancel₀ _ uA8m).symm
   _=_:=mul_comm _ _
 have e:=congrArg rationalDerivative p
 rw[ufU,<-b,ugO,a,mul_zero,add_zero] at e
 change planeMap (q^2)=rationalDerivative (planeMap Ndom)*f at e
 rw[ufU,ue4.1] at e
 apply IsFractionRing.injective K[X] E
 change planeMap (C (Ndom.coeff 1)*(D.gj 2*D.gj 1))=planeMap (Ndom*q^2)
 rw[map_mul planeMap (C (Ndom.coeff 1)) _,map_mul planeMap Ndom _,p,e]
 change planeMap (C (Ndom.coeff 1))*(planeMap Ndom*f)=
  planeMap Ndom*(planeMap (C (Ndom.coeff 1))*f)
 ring
structure NativeNonzeroSquareData {D:ubN}(S:ubh D)(p q r:K[X]) where
 R:E
 T:E
 polar:E
 determinant:E
 gamma:K
 gamma4:gamma^4=Ndom.coeff 1
 T_ne:T≠0
 q_square:C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*q^2
 normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4
 polar_eq:polar=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
 line:planeMap q*planeValue S+planeMap p=planeMap Ndom*polar
 uAc5:determinant=planeMap q*T+polar
 determinant_sq:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*determinant^2
 centre:planeMap q*(planeValue S)^2+planeMap r=planeMap q*(planeMap Ndom)^2*T^2
private lemma uDdo {F:Type*} [Field F] [CharP F 2](a b c M lam p q r v R T:F)(d:a≠0)(f:lam*(a*b)=M*q^2)(wr:a*r^2+b*p^2+c*q^2=0)(g:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)(i:(q*v+p)^2=lam*M^2*a^2*R^4):
  (q*v^2+r)^2=(q*M^2*T^2)^2:=by
 have h:a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4):=(div_eq_iff d).mp g |>.trans (mul_comm _ _)
 have e:a*(q*v^2+r)^2=q^2*(a*v^4+b*v^2+c)+b*(q*v+p)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination wr-(b*p^2+c*q^2+b*q^2*v^2)*CharTwo.two_eq_zero (R:=F)
 rw[h,i] at e
 have z:b*(lam*M^2*a^2*R^4)=a*q^2*M^3*R^4:=by
  calc
   _=lam*(a*b)*(M^2*a*R^4):=by ring
   _=_:=by rw[f];ring
 rw[z] at e
 apply mul_left_cancel₀ d
 linear_combination e+(a*q^2*M^3*R^4)*CharTwo.two_eq_zero (R:=F)
lemma uCaM {D:ubN}(S:ubh D)(p0:S.P0≠0)(n:utS D)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative)(k:rationalDerivative (udN D)=0):
  Nonempty (NativeNonzeroSquareData S p q r):=by
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c:=planeMap (D.gj 0)
 let M:=planeMap Ndom
 let v:=planeValue S
 let lam:=planeMap (C (Ndom.coeff 1))
 have an:a≠0:=uAjt _ D.ucc
 have sq:u9a D:=by
  unfold u9a
  rw[<-d]
  exact uA9q q d k
 obtain ⟨R,T,norm⟩:=uAir S n (Or.inr sq)
 obtain ⟨γ,hγ,raw⟩:=u0r S p q p2 d R T norm
 let J:=a*(planeMap (C γ)*R)^2
 have f:planeMap q*v+planeMap p=M*J:=by
  dsimp only[v,M,J,a]
  rw[<-mul_assoc]
  exact raw
 have g:(planeMap (C γ))^4=lam:=by rw[<-map_pow,<-C_pow,hγ]
 have l2:(planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4:=by
  rw[f]
  unfold J
  rw[mul_pow,mul_pow,<-pow_mul,mul_pow,g]
  ring
 have j:=uA9q q d k
 have middle:lam*(a*b)=M*(planeMap q)^2:=by
  simpa only [lam,a,b,M,map_mul,map_pow] using congrArg planeMap j
 have wr:a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 d l)
 have m:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at norm
  simpa only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using norm
 have i:planeMap q*v^2+planeMap r=planeMap q*M^2*T^2:=by
  have y:=uDdo a b c M lam (planeMap p) (planeMap q) (planeMap r) v R T
   an middle wr m l2
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp y).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have s:T≠0:=by
  intro h
  let e:E:=(planeMap r+planeMap q*v^2)/M^2
  have w:e=0:=by
   unfold e
   rw[add_comm,i,h,zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_div]
  have z:=uAVL S (planeMap q) (planeMap r) M e
   uA8m (by rw[<-map_pow,d]) (by rw[<-map_pow,l]) rfl
  simp only[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
  exact uAjt _ (mt (uhb _).mp p0) z.symm
 let κ:=planeMap q*T+J
 have o:(planeMap p)^2+planeMap q*planeMap r=M^2*κ^2:=by
  have e:=congrArg (fun x:E=> x^2) f
  rw[add_pow_char _ _ 2,mul_pow,mul_pow] at e
  have t:=congrArg (planeMap q * ·) i
  unfold κ
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination t+e-((planeMap q)^2*v^2)*CharTwo.two_eq_zero (R:=E)
 exact ⟨⟨R,T,J,κ,γ,hγ,s,j,norm,rfl,f,rfl,o,i⟩⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma uBlM:rationalDerivative (0:E)=0:=by rw[<-map_zero (algebraMap F[X] E),ufU,derivative_zero,map_zero]
private lemma uAo0 (a b:E):a+b+b=a:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma uDdm (x:F) {a q b M J V:E}(c:a≠0)(e:q≠0)(i:J≠0)(v:q*V+b=M*J)(t:rationalDerivative (a*J/q)=0)(j:rationalDerivative M≠0)(r:ord x (rationalDerivative M)=0)(f:rationalDerivative (a*V)=0\/0<= ord x (rationalDerivative (a*V)))(o:b=0\/ord x J< ord x b-1):
  0<= ord x a+ord x J-ord x q:=by
 let w:=a*J/q;have n:w≠0:=div_ne_zero (mul_ne_zero c i) e
 have eq:a*V=a*b/q+M*w:=by
  have y:q*V=M*J+b:=by rw[<-v,uAo0]
  unfold w;rw[<-mul_div_assoc M (a*J) q,<-add_div,eq_div_iff e];linear_combination a*y
 have m:rationalDerivative (a*V)=rationalDerivative (a*b/q)+rationalDerivative M*w:=by
  rw[eq,ufR,ugO,show rationalDerivative w=0 from t,
   mul_zero,add_zero]
 have l:=mul_ne_zero j n
 have zo:ord x (rationalDerivative M*w)=ord x a+ord x J-ord x q:=by
  rw[ord_mul x j n,r,zero_add];unfold w;rw[ord_div x (mul_ne_zero c i) e,ord_mul x c i]
 by_cases h:rationalDerivative (a*b/q)=0
 .rw[m,h,zero_add] at f
  simpa only [zo] using f.resolve_left l
 have g:b≠0:=fun z=> h (by rw[z,mul_zero,zero_div,uBlM])
 have d:=ugV x (div_ne_zero (mul_ne_zero c g) e) h;rw[ord_div x (mul_ne_zero c g) e,ord_mul x c g] at d;have p:=o.resolve_left g
 have s:ord x (rationalDerivative M*w)< ord x (rationalDerivative (a*b/q)):=by
  rw[zo];omega
 have k:=uiJ x l h s;rw[m,add_comm] at f;simpa only [k.2,zo] using f.resolve_left k.1
lemma uC8H (x:F) {q a M J V:E}(l:q≠0)(c:M≠0)(b:J≠0)(k:q*V+a=M*J)(j:a=0\/ord x M+ord x J< ord x a):
  V≠0/\ord x V=ord x M+ord x J-ord x q:=by
 have h:q*V=M*J+a:=by rw[<-k,uAo0]
 have g:=mul_ne_zero c b
 have f:q*V≠0/\ord x (q*V)=ord x M+ord x J:=by
  by_cases d:a=0
  .rw[h,d,add_zero,ord_mul x c b]
   exact ⟨g,rfl⟩
  have hi:=j.resolve_left d;have m:=uiJ x g d (by rw[ord_mul x c b];exact hi)
  rw[h];exact ⟨m.1,m.2.trans (ord_mul x c b)⟩
 have i:=right_ne_zero_of_mul f.1;have e:=f.2;rw[ord_mul x l i] at e;exact ⟨i,by omega⟩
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
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
lemma uDdn {F:Type*} [Field F](x:F):
  ord x (0:FractionRing F[X])=0:=by
 rw[<-map_zero (algebraMap F[X] (FractionRing F[X])),ord_algebraMap,rootMultiplicity_zero,Nat.cast_zero]
lemma uh8 {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
  [PerfectRing F 2] [PerfectRing L 2](j:F→+*L)(v:FractionRing F[X]):
  rationalDerivative (extend j v)=extend j (rationalDerivative v):=by
 obtain ⟨p,d,dn,e⟩:=IsFractionRing.div_surjective F[X] v;have b:=nonZeroDivisors.ne_zero dn
 have a:algebraMap F[X] (FractionRing F[X]) d≠0:=
  fun z=> b ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
 have c:algebraMap L[X] (FractionRing L[X]) (d.map j)≠0:=by
  rw[<-extend_algebraMap];exact (_root_.map_ne_zero (extend j)).mpr a
 rw[<-e,map_div₀,extend_algebraMap,extend_algebraMap,
  uv8 _ _ c,uv8 _ _ a,
  map_div₀,map_pow,extend_algebraMap,extend_algebraMap,<-Polynomial.map_mul,<-derivative_map]
lemma uAiy {D:ubN}(S:ubh D)(q:K[X])(a:q^2=(D.gj 2*D.gj 1).derivative)(y:K):
  let v:=planeValue S+planeMap (C y)
  (planeMap q)^2*v=
   planeMap (D.gj 2)*rationalDerivative (planeMap (D.gj 1)*v)+
   planeMap (D.gj 1)*rationalDerivative (planeMap (D.gj 2)*v):=by
 dsimp only
 rw[<-map_pow,a,derivative_mul,map_add,map_mul,map_mul,
  ugO,ugO,ufU,
  ufU]
 linear_combination
  -(planeMap (D.gj 2)*planeMap (D.gj 1)*rationalDerivative (planeValue S+planeMap (C y)))*
   CharTwo.two_eq_zero (R:=E)
lemma u4x {D:ubN}(S:ubh D)(i:I)(b:D.k i<=3):
  let x:=BinaryIRSProfile.domain i;let y:=D.y i;let V:=planeValue S+planeMap (C y)
  (rationalDerivative (planeMap (D.gj 2)*V)=0 \/
   (2*D.k i-4:ℕ)<= ord x (rationalDerivative (planeMap (D.gj 2)*V))) /\
  (rationalDerivative (planeMap (D.gj 1)*V)=0 \/
   (2*D.k i-2:ℕ)<= ord x (rationalDerivative (planeMap (D.gj 1)*V))):=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let δ:=S.p.comp (X^2);let U:=S.R+δ*y;let V:=planeValue S+planeMap y;have a:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 have v:V=planeMap U/planeMap δ:=by
  unfold V U;change planeMap S.R/planeMap δ+planeMap y=_;rw[map_add,map_mul,add_div];field_simp[nz _ a]<;>ring
 have j:(X-C x)^8∣y-C (D.y i):=by
  unfold y;rw[sub_self];exact dvd_zero _
 obtain ⟨_,db,da⟩:=u0q S i (by omega) y derivative_C j
 constructor
 .change rationalDerivative (planeMap (D.gj 2)*V)=0 \/
   (2*D.k i-4:ℕ)<= ord x (rationalDerivative (planeMap (D.gj 2)*V))
  rw[v,<-mul_div_assoc,<-map_mul];exact u8Q x (D.gj 2*U) δ a (uif _) _ da
 .change rationalDerivative (planeMap (D.gj 1)*V)=0 \/
   (2*D.k i-2:ℕ)<= ord x (rationalDerivative (planeMap (D.gj 1)*V))
  rw[v,<-mul_div_assoc,<-map_mul];exact u8Q x (D.gj 1*U) δ a (uif _) _ db
lemma uqS {D:ubN}(i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval (C (D.y i)):=by
 let x:=BinaryIRSProfile.domain i;let y:=D.y i
 have a:(D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero];unfold shiftBi;rw[eval_comp,eval_add,eval_C,eval_X,add_zero];have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm;simpa only [coe_compRingHom,C_comp] using e
 apply uum;intro n hn;rw[a];exact (D.unm i).2 n 0 (by omega)
lemma uAGg {D:ubN}(i:I)(l:2<= D.k i)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(h:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let P:=p+q*y;let R:=r+q*y^2
  (P=0\/1<= P.rootMultiplicity x)/\(R=0\/1<= R.rootMultiplicity x):=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let P:=p+q*y;let R:=r+q*y^2;let c:=D.f1.eval y;obtain ⟨pe,re⟩:=urZ p q r y p2 h j
 have b (a u:K[X]) (u2:u^2=(a*c).derivative):
   u=0\/1<= u.rootMultiplicity x:=by
  by_cases un:u=0
  .exact Or.inl un
  have e:(a*c).derivative≠0:=fun z=> pow_ne_zero 2 un (u2.trans z)
  have g:a*c≠0:=fun z=> e (by rw[z,derivative_zero])
  have d:(X-C x)^3∣a*c:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (uqS i)) _
  have t:=(le_rootMultiplicity_iff g).mpr d;have f:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (a*c) x e;rw[<-u2,pow_two,rootMultiplicity_mul (mul_ne_zero un un)] at f;exact Or.inr (by omega)
 exact ⟨b (D.gj 2) P pe,b (D.gj 1) R re⟩
