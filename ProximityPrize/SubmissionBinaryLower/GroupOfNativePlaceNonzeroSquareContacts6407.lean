import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart5
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaPoleForms6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial sY
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
lemma eiX(f:F →+* L)(p:F[X])(n:p≠0)(x:L):
  ((denominator p).map f).rootMultiplicity x=(p.map f).rootMultiplicity x % 2:=by
 classical
 let g:=EuclideanDomain.gcd p p.derivative
 let a:=p.map f
 let d:=(denominator p).map f
 let b:=g.map f
 have u:g∣p:=EuclideanDomain.gcd_dvd_left _ _
 have B:g∣p.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have t:g≠0:=fun z=>n (by simpa [z] using u)
 have o:a≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr n
 have l:b≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr t
 have A:d≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr (uta p n).1
 have r:b*d=a:=by
  have j:g*denominator p=p:=EuclideanDomain.mul_div_cancel' t u
  simpa only[a,b,d,Polynomial.map_mul] using congrArg (Polynomial.map f) j
 have w:b∣a:=⟨d,r.symm⟩
 have v:b∣a.derivative:=by
  simpa only[a,b,derivative_map,coe_mapRingHom] using _root_.map_dvd (Polynomial.mapRingHom f) B
 have c (q:L[X])(qa:q∣a)(qd:q∣a.derivative):q∣b:=by
  have e:=congrArg (Polynomial.map f) (EuclideanDomain.gcd_eq_gcd_ab p p.derivative)
  simp only[Polynomial.map_add,Polynomial.map_mul,<- derivative_map] at e
  change b=_ at e
  rw[e]
  exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left qd _)
 let m:=a.rootMultiplicity x
 have e:=congrArg (Polynomial.rootMultiplicity x) r
 rw[rootMultiplicity_mul (mul_ne_zero l A)] at e
 have y:=pow_rootMultiplicity_dvd a x
 obtain⟨odd,even⟩:=u4G x a o
 change (m % 2=1->a.derivative≠0/\a.derivative.rootMultiplicity x=m-1) at odd
 change (m % 2=0->(X-C x)^m∣a.derivative) at even
 change d.rootMultiplicity x=m%2
 change b.rootMultiplicity x+d.rootMultiplicity x=m at e
 by_cases D:m%2=0
 ·have k:=(le_rootMultiplicity_iff l).mpr (c _ y (even D))
  change m<=b.rootMultiplicity x at k
  omega
 ·have G:m%2=1:=by omega
  obtain⟨adn,adm⟩:=odd G
  have h:=(le_rootMultiplicity_iff adn).mpr ((pow_rootMultiplicity_dvd b x).trans v)
  rw[adm] at h
  have s:=(le_rootMultiplicity_iff l).mpr (c ((X-C x)^(m-1))
   ((le_rootMultiplicity_iff o).mp (by change m-1<=m;omega))
   ((le_rootMultiplicity_iff adn).mp (by rw[adm])))
  omega
open scoped Classical in
lemma unq[IsAlgClosed L](f:F →+* L)(p:F[X])(c:p≠0)
  (s:Finset L)(a:(p.map f).roots.toFinset⊆s):
  (denominator p).natDegree= ∑ x∈s,((p.map f).rootMultiplicity x % 2):=by
 have j:=(Polynomial.map_ne_zero_iff f.injective).mpr (uta p c).1
 have h:=(Polynomial.map_ne_zero_iff f.injective).mpr c
 have g:((denominator p).map f).roots.toFinset⊆s:=by
  intro x k
  have d:=(Multiset.mem_toFinset.mp k)
  have e:=(rootMultiplicity_pos j).mpr ((mem_roots j).mp d)
  rw[eiX f p c x] at e
  have b:0<(p.map f).rootMultiplicity x:=by omega
  exact a (Multiset.mem_toFinset.mpr ((mem_roots h).mpr ((rootMultiplicity_pos h).mp b)))
 rw[<- natDegree_map_eq_of_injective f.injective (denominator p),
  <- ujo _ _ g]
 exact Finset.sum_congr rfl (fun x _=>eiX f p c x)
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ecM
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open lY u1R lY.pX
open ueD ujA ubl Hv
set_option maxHeartbeats 1900000
set_option maxRecDepth 5600
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma l4Q{D:kA}{S:pX D}
  (a:usi S)(q:K[X])(f:q≠0)
  (b:q^2=(D.gj 2*D.gj 1).derivative):
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+a.K1.natDegree+a.Lam1.natDegree:=by
 have e:=l4S S q f b
 have A:=congrArg natDegree a.hp_fac
 rw[natDegree_mul S.uzu a.hp1_ne] at A
 have B:=congrArg natDegree a.hM21_fac
 have c:=pow_ne_zero 2 S.uzu
 have d:=pow_ne_zero 4 a.hp1_ne
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero c d) a.hK1_ne) a.hLam1_ne,
  natDegree_mul (mul_ne_zero c d) a.hK1_ne,natDegree_mul c d,
  natDegree_pow,natDegree_pow] at B
 rw[ujX S.p] at e ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.ecM
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY Hv Fl VE
open ujA ecM ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
private lemma l1m(i:I):
  jF≠0/\jF.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain⟨line,mu,_⟩:=ue4
 have a:jF.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have b:jF≠0:=fun z=>a (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero jF
  (BinaryIRSProfile.domain i) a
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos b).mpr (ujw i)
 exact⟨b,by omega⟩
private lemma fwb{F:Type*} [Field F](x:F)
  (p q:F[X])(m:ℕ)(c:q^2=p.derivative)
  (f:(X-C x)^(2*m)∣p):(X-C x)^m∣q:=by
 by_cases a:q=0
 ·simp[a]
 have d:p.derivative≠0:=c ▸ pow_ne_zero _ a
 have g:p≠0:=fun z=>d (by rw[z,derivative_zero])
 have b:=(le_rootMultiplicity_iff g).mpr f
 have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x d
 rw[<- c,pow_two,rootMultiplicity_mul (mul_ne_zero a a)] at e
 exact(le_rootMultiplicity_iff a).mp (by omega)
private lemma l8g{D:kA}(i:I)(g:D.k i=3)
  (d:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (p q r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (j:q^2=(D.gj 2*D.gj 1).derivative)
  (u:r^2=(D.gj 1*D.gj 0).derivative):
  (X-C (BinaryIRSProfile.domain i))^6∣p^2+q*r:=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let h:=D.f1.eval y
 let z:=X-C x
 have t:h=a*y^4+b*y^2+c:=by
  unfold h
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 have s:z^5∣h:=(l8h i g).1
 have o:z^3∣b:=hOg i g
 have as:a.rootMultiplicity x=1:=(u2c i g d).2.2.2
 have n:z^1∣a:=(le_rootMultiplicity_iff D.GV).mp as.ge
 have v:z^(2*2)∣a*b:=by simpa only[<- pow_add] using mul_dvd_mul n o
 have w:z^(2*3)∣a*h:=by simpa only[<- pow_add] using mul_dvd_mul n s
 have A:z^(2*4)∣b*h:=by simpa only[<- pow_add] using mul_dvd_mul o s
 change p^2=(a*c).derivative at p2
 change q^2=(a*b).derivative at j
 change r^2=(b*c).derivative at u
 have l:(p+q*y)^2=(a*h).derivative:=by
  rw[t,add_pow_char _ _ 2,mul_pow,p2,j]
  have e:a*(a*y^4+b*y^2+c)=(a*y^2)^2+(a*b)*y^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,RA,derivative_mul (f:=a*b),
   RA,mul_zero,add_zero,zero_add]
  ring
 have m:(r+q*y^2)^2=(b*h).derivative:=by
  rw[t,add_pow_char _ _ 2,mul_pow,u,j]
  have e:b*(a*y^4+b*y^2+c)=(a*b)*y^4+(b*y)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,RA,derivative_mul (f:=a*b),
   ufG,mul_zero,add_zero,add_zero,<- pow_mul y]
  ring
 have G:=fwb x (a*b) q 2 j v
 have B:=fwb x (a*h) (p+q*y) 3 l w
 have H:=fwb x (b*h) (r+q*y^2) 4 m A
 rw[show p^2+q*r=(p+q*y)^2+q*(r+q*y^2) by
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination -(q^2*y^2)*CharTwo.two_eq_zero (R:=K[X])]
 refine dvd_add ?_ ?_
 ·simpa only[<- pow_mul] using pow_dvd_pow_of_dvd B 2
 ·simpa only[<- pow_add] using mul_dvd_mul G H
lemma liV{D:kA}(i:I)(c:D.k i=3)
  (a:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (t:D.gj 1≠0)(p q r:K[X])(b T:E)(m:b≠0)(o:T≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(u:q^2=(D.gj 2*D.gj 1).derivative)
  (v:r^2=(D.gj 1*D.gj 0).derivative)
  (n:(ji p)^2+ji q*ji r=(ji jF)^2*b^2)
  (j:b=ji (D.gj 2)*T^2):
  let x:=BinaryIRSProfile.domain i
  ord x (ji (D.gj 2))=1 /\
   2<=ord x (ji (D.gj 1)/ji jF)/\0< ord x T:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 have s:=(u2c i c a).2.2.2
 obtain⟨Mn,M1⟩:=l1m i
 have w:=(le_rootMultiplicity_iff t).mpr (hOg i c)
 have l (f:K[X])(hn:f≠0):ji f≠0:=
  fun z=>hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have g:ji (p^2+q*r)=(ji jF)^2*b^2:=by
  simpa only[map_add,map_mul,map_pow] using n
 have e:p^2+q*r≠0:=fun z=>mul_ne_zero (pow_ne_zero 2 (l _ Mn)) (pow_ne_zero 2 m)
  (by rw[<- g,z,map_zero])
 have y:=(le_rootMultiplicity_iff e).mpr (l8g i c a p q r p2 u v)
 have d:=congrArg (ord x) g
 rw[ord_algebraMap,sC _ (pow_ne_zero 2 (l _ Mn)) (pow_ne_zero 2 m),
  tI _ (l _ Mn),tI _ m,ord_algebraMap,M1] at d
 have h:=congrArg (ord x) j
 rw[sC _ (l _ D.GV) (pow_ne_zero 2 o),tI _ o,ord_algebraMap,s] at h
 rw[ord_algebraMap,s,uo4 _ t Mn,M1]
 dsimp only[x] at d h
 omega
end
section
open Polynomial lY lY.kA uea Hv
open sY ubl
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
open Polynomial lY lY.kA Hv
open VE Fl ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5200
set_option maxHeartbeats 2300000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "F" => FractionRing L[X]
local notation "embedK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] F)
end
section
open Polynomial lY lY.kA ujA
open fl4 Fl uea sY
open ubi
open ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma co8{D:kA}(i:I)(j:1<=D.k i)(c:D.k i<=4):
  let x:=BinaryIRSProfile.domain i
  D.f1.map (evalRingHom x)=0↔(D.gj 2).eval x=0/\(D.gj 1).eval x=0:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 have a:(D.f1.map (evalRingHom x)).coeff 2=(D.gj 1).eval x:=by
  rw[coeff_map,D.umE,Fin.sum_univ_three]
  norm_num[coeff_add,coeff_C_mul_X_pow]
 have b:(D.f1.map (evalRingHom x)).coeff 4=(D.gj 2).eval x:=by
  rw[coeff_map,D.umE,Fin.sum_univ_three]
  norm_num[coeff_add,coeff_C_mul_X_pow]
 constructor
 ·intro h
  rw[h,coeff_zero] at a b
  exact⟨b.symm,a.symm⟩
 ·rintro⟨az,bz⟩
  have g:=djb (D:=D) i c (C y)
   (by change (X-C x)^8∣C y-C y;rw[sub_self];exact dvd_zero _)
  have d:X-C x∣D.f1.eval (C y):=by
   rw[<-pow_one (X-C x)]
   exact(pow_dvd_pow _ (by omega:1<=2*D.k i-1)).trans g
  have e:=dvd_iff_isRoot.mp d
  change (D.f1.eval (C y)).eval x=0 at e
  have f:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
   rw[D.umE,Fin.sum_univ_three]
   simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
   ring
  rw[f,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e
  change (D.gj 0).eval (BinaryIRSProfile.domain i)=0 at e
  rw[D.umE,Fin.sum_univ_three]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
   Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]
noncomputable def uui (D:kA):Finset I:=
 Finset.univ.filter (fun i=>D.k i=1/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0)
noncomputable def ujU (D:kA):Finset I:=
 Finset.univ.filter (fun i=>D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0)
lemma urY(D:kA):ujU D=
  Finset.univ.filter (fun i=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):=by
 ext i
 simp only[ujU,Finset.mem_filter,Finset.mem_univ,true_and]
 constructor
 ·rintro⟨two,a⟩
  have b:=upT (D:=D) i (by omega)
  exact⟨two,(co8 (D:=D) i (by omega) (by omega)).mpr ⟨a,b⟩⟩
 ·rintro⟨two,alk⟩
  exact⟨two,((co8 (D:=D) i (by omega) (by omega)).mp alk).1⟩
end
section
open Polynomial lY lY.kA Hv
open ujA ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation (priority:=high) "X" => Polynomial.X
local notation "J" => (algebraMap L[X] (FractionRing L[X]))
noncomputable def uh4:I ↪ L:=⟨fun i=>jK (BinaryIRSProfile.domain i),
 (jK).injective.comp BinaryIRSProfile.domain.injective⟩
lemma l5j{D:kA}{S:pX D}
  {p q r:K[X]}(data:alJ S p q r):
  let f:=(Finset.univ:Finset I).map uh4
  let d:=data.d.map jK
  let source:=data.source.map jK
  let j:=d.roots.toFinset
  let k:=source.roots.toFinset
  k.card=data.source.natDegree/\k∩f=j∩f/\Disjoint (k\f) j /\
   (∑ x∈j,d.rootMultiplicity x)=data.d.natDegree:=by
 dsimp only
 let f:=(Finset.univ:Finset I).map uh4
 let d:=data.d.map jK
 let e:=data.e.map jK
 let a:=data.source.map jK
 let M:=jF.map jK
 let j:=d.roots.toFinset
 let k:=a.roots.toFinset
 have y:a=M*e^8+d^8:=by
  simpa only[a,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.source_form
 have derivative:a.derivative=C (jK (jF.coeff 1))*e^8:=by
  simpa only[a,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,<-derivative_map] using
   congrArg (Polynomial.map jK) data.source_derivative
 have m:jK (jF.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1
 have G:d≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.d_ne
 have H:e≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.e_ne
 have l:a.derivative≠0:=by rw[derivative];exact mul_ne_zero (C_ne_zero.mpr m) (pow_ne_zero 8 H)
 have u:a≠0:=fun z=>l (by rw[z,derivative_zero])
 have t:a.Separable:=(PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
 have c:k.card=data.source.natDegree:=by
  unfold k
  rw[Multiset.toFinset_card_of_nodup (nodup_roots t),IsAlgClosed.card_roots_eq_natDegree]
  exact natDegree_map_eq_of_injective (jK).injective _
 have roots (x:L):x∈k↔a.eval x=0:=(Multiset.mem_toFinset.trans (mem_roots u))
 have g (x:L):x∈j↔d.eval x=0:=(Multiset.mem_toFinset.trans (mem_roots G))
 have s:k∩f=j∩f:=by
  ext x
  simp only[Finset.mem_inter,roots,g]
  have h (A:x∈f):M.eval x=0:=by
   obtain⟨i,_,rfl⟩:=Finset.mem_map.mp A
   change (jF.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map,<-map_zero jK,eval₂_at_apply,ujw]
  constructor<;>rintro⟨p,inD⟩<;>refine⟨?_,inD⟩
  ·rw[y,eval_add,eval_mul,eval_pow,eval_pow,h inD,zero_mul,zero_add] at p
   by_contra z
   exact pow_ne_zero 8 z p
  ·rw[y,eval_add,eval_mul,eval_pow,eval_pow,h inD,p,zero_mul,zero_pow (by decide:8≠0),zero_add]
 have o:Disjoint (k\f) j:=by
  apply Finset.disjoint_left.mpr
  intro x A N
  obtain⟨hs,ho⟩:=Finset.mem_sdiff.mp A
  have B (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun z=>
   ho (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,z⟩)
  have n:=u0m x B
  have v:IsCoprime d e:=data.coprime.map (mapRingHom jK)
  have b:=(dhA M d e a (jK (jF.coeff 1)) m v y derivative x).1
   ((g x).mp N)
  exact mul_ne_zero n (pow_ne_zero 8 b.1) (b.2.1.symm.trans ((roots x).mp hs))
 have w:(∑ x∈j,d.rootMultiplicity x)=data.d.natDegree:=by
  rw[ujo d j Finset.Subset.rfl]
  exact natDegree_map_eq_of_injective (jK).injective _
 exact⟨c,s,o,w⟩
end
section
open Polynomial lY lY.kA
open lY.pX u1R ecM
open Fl Hv VE ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
structure aWz {D:kA}(S:pX D)(p q r:K[X]) where
 R:E
 rootK:E
 am0:R≠0
 rootK_ne:rootK≠0
 q_form:(ji q)^2=ji (C (jF.coeff 1))*St D
 centre:ji r=ji q*(Ec S)^2
 det:(ji p)^2+ji q*ji r=(ji jF)^2*rootK^2
 root_form: ∃ gamma:K,gamma^4=jF.coeff 1/\rootK=ji (D.gj 2)*(ji (C gamma)*R)^2
 quartic:ji (D.gj 0)=ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2+
  ji (D.gj 2)*(ji jF)^3*R^4
 resultant_eq:ji D.ResY*ji (D.gj 2)*ji (C (jF.coeff 1))=
  (ji jF)^11*rootK^10
lemma l50{D:kA}(S:pX D)(p0:S.P0=0)
  (d:utS D)
  (p q r:K[X])(k:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (f:q^2=(D.gj 2*D.gj 1).derivative)(g:r^2=(D.gj 1*D.gj 0).derivative)
  (c:rationalDerivative (St D)=0):Nonempty (aWz S p q r):=by
 obtain⟨R,rootK,Rn,Kn,qForm,normal,centre,det,kform⟩:=
  l5y S p0 d p q r k p2 f g c
 have j:ji (D.gj 2)≠0:=fun z=>D.GV
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have h:=(div_eq_iff j).mp normal
 have e:=egH S (ji p) (ji q) (ji r) (ji jF) (rootK^2)
  (by rw[<-p2,map_pow]) (by rw[<-f,map_pow]) (by rw[<-g,map_pow]) det
 have a:ji D.ResY*ji (D.gj 2)*ji (C (jF.coeff 1))=
   (ji jF)^11*rootK^10:=by
  obtain⟨gamma,gamma4,shape⟩:=kform
  have b:(ji (C gamma))^4=ji (C (jF.coeff 1)):=by rw[<-map_pow,<-map_pow,gamma4]
  rw[e,h,shape,<-b]
  ring
 refine⟨⟨R,rootK,Rn,Kn,qForm,centre,det,kform,?_,a⟩⟩
 rw[(unF S).1] at h
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] at h
 linear_combination h-CharTwo.two_eq_zero (R:=E)*
  (ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2)
lemma aWz.fTJ{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(b:D.gj 1≠0)(d:q≠0):
  2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
 have a (f:K[X])(hn:f≠0):ji f≠0:=fun z=>hn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have c:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
 have p:=congrArg jO data.q_form
 unfold St at p
 rw[El (a _ d),EU (a _ (C_ne_zero.mpr ue4.2.1))
  (div_ne_zero (a _ (mul_ne_zero D.GV b)) (a _ c)),
  ufz (a _ (mul_ne_zero D.GV b)) (a _ c),spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,
  natDegree_mul D.GV b,UZ] at p
 norm_num only[Nat.cast_ofNat,Nat.cast_zero,zero_add,Nat.cast_add] at p
 exact p
lemma us8{D:kA}(S:pX D)(j:Fin 3):
  rationalDerivative (ji (D.gj j)*Ec S)=ji ((D.Pj j).comp (X^2)):=by
 let δ:=S.p.comp (X^2)
 have b:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have a:ji δ≠0:=fun z=>b ((IsFractionRing.injective K[X] E) (by simpa using z))
 change rationalDerivative (ji (D.gj j)*(ji S.R/ji δ))=_
 rw[<-mul_div_assoc,<-map_mul,uv7 _ _ a,ufU,
  ufU,show δ.derivative=0 from uif S.p,
  map_zero,mul_zero,add_zero,uk2 S j,map_mul]
 field_simp<;>ring
lemma uy7{D:kA}(S:pX D)(i j:Fin 3):
  ji (D.gj i*D.gj j).derivative*Ec S=
   ji (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)):=by
 have h (k:Fin 3):ji (D.gj k).derivative*Ec S+
   ji (D.gj k)*rationalDerivative (Ec S)=ji ((D.Pj k).comp (X^2)):=by
  have e:=us8 S k
  rw[TA,ufU] at e
  exact e
 rw[derivative_mul,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
 linear_combination (ji (D.gj j))*h i+(ji (D.gj i))*h j-
  CharTwo.two_eq_zero (R:=E)*ji (D.gj i)*ji (D.gj j)*rationalDerivative (Ec S)
lemma aWz.icI{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(x:L):
  let j:=algebraMap K L
  (((D.ResY.map j).rootMultiplicity x):ℤ)+((D.gj 2).map j).rootMultiplicity x=
   11*((jF.map j).rootMultiplicity x:ℤ)+10*ord x (extend j data.rootK):=by
 dsimp only
 let j:=algebraMap K L
 let b:=algebraMap L[X] (FractionRing L[X])
 have c (P:K[X])(Pn:P≠0):b (P.map j)≠0:=by
  intro z
  apply Pn
  apply Polynomial.map_injective j j.injective
  rw[Polynomial.map_zero]
  apply IsFractionRing.injective L[X] (FractionRing L[X])
  rw[map_zero]
  exact z
 have g:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
 have a:=c _ D.GV
 have r:=c _ D.aQX
 have d:=c _ (C_ne_zero.mpr ue4.2.1)
 have f:=(_root_.map_ne_zero (extend j)).mpr data.rootK_ne
 have e:=congrArg (extend j) data.resultant_eq
 simp only[map_mul,map_pow,extend_algebraMap] at e
 have u:=congrArg (ord x) e
 rw[sC _ (mul_ne_zero r a) d,sC _ r a,
  sC _ (pow_ne_zero 11 (c _ g)) (pow_ne_zero 10 f),tI _ (c _ g),tI _ f] at u
 simp only[b,ord_algebraMap,Polynomial.map_C,rootMultiplicity_C,Nat.cast_ofNat,Nat.cast_zero,add_zero] at u
 exact u
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY Hv Fl
open ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private lemma fuC(a:K[X])(b:a≠0):ji a≠0:=
 fun e=>b ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
private lemma hBd:ji jF≠0:=by
 apply fuC
 intro e
 have d:=UZ
 rw[e,natDegree_zero] at d
 omega
lemma hB7{D:kA}(q:K[X])
  (b:q^2=(D.gj 2*D.gj 1).derivative)
  (a:rationalDerivative (St D)=0):
  C (jF.coeff 1)*(D.gj 2*D.gj 1)=jF*q^2:=by
 let M:=ji jF
 let f:=St D
 have p:ji (D.gj 2*D.gj 1)=M*f:=by
  unfold f St M
  calc
   _=(ji (D.gj 2*D.gj 1)/ji jF)*ji jF:=
    (div_mul_cancel₀ _ hBd).symm
   _=_:=mul_comm _ _
 have e:=congrArg rationalDerivative p
 rw[ufU,<-b,TA,a,mul_zero,add_zero] at e
 change ji (q^2)=rationalDerivative (ji jF)*f at e
 rw[ufU,ue4.1] at e
 apply IsFractionRing.injective K[X] E
 change ji (C (jF.coeff 1)*(D.gj 2*D.gj 1))=ji (jF*q^2)
 rw[map_mul ji (C (jF.coeff 1)) _,map_mul ji jF _,p,e]
 change ji (C (jF.coeff 1))*(ji jF*f)=
  ji jF*(ji (C (jF.coeff 1))*f)
 ring
structure bW4 {D:kA}(S:pX D)(p q r:K[X]) where
 R:E
 T:E
 polar:E
 determinant:E
 gamma:K
 gamma4:gamma^4=jF.coeff 1
 T_ne:T≠0
 q_square:C (jF.coeff 1)*(D.gj 2*D.gj 1)=jF*q^2
 normal:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
  (ji jF)^3*R^4+(ji jF)^4*T^4
 polar_eq:polar=ji (D.gj 2)*(ji (C gamma)*R)^2
 line:ji q*Ec S+ji p=ji jF*polar
 dsd:determinant=ji q*T+polar
 determinant_sq:(ji p)^2+ji q*ji r=(ji jF)^2*determinant^2
 centre:ji q*(Ec S)^2+ji r=ji q*(ji jF)^2*T^2
private lemma mHp{F:Type*} [Field F] [CharP F 2]
  (a b c M lam p q r v R T:F)(j:a≠0)
  (d:lam*(a*b)=M*q^2)(k:a*r^2+b*p^2+c*q^2=0)
  (f:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
  (h:(q*v+p)^2=lam*M^2*a^2*R^4):
  (q*v^2+r)^2=(q*M^2*T^2)^2:=by
 have g:a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4):=(div_eq_iff j).mp f |>.trans (mul_comm _ _)
 have e:a*(q*v^2+r)^2=q^2*(a*v^4+b*v^2+c)+b*(q*v+p)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination k-(b*p^2+c*q^2+b*q^2*v^2)*CharTwo.two_eq_zero (R:=F)
 rw[g,h] at e
 have z:b*(lam*M^2*a^2*R^4)=a*q^2*M^3*R^4:=by
  calc
   _=lam*(a*b)*(M^2*a*R^4):=by ring
   _=_:=by rw[d];ring
 rw[z] at e
 apply mul_left_cancel₀ j
 linear_combination e+(a*q^2*M^3*R^4)*CharTwo.two_eq_zero (R:=F)
lemma l5P{D:kA}(S:pX D)(p0:S.P0≠0)
  (s:utS D)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (n:q^2=(D.gj 2*D.gj 1).derivative)(u:r^2=(D.gj 1*D.gj 0).derivative)
  (l:rationalDerivative (St D)=0):
  Nonempty (bW4 S p q r):=by
 let a:=ji (D.gj 2)
 let b:=ji (D.gj 1)
 let c:=ji (D.gj 0)
 let M:=ji jF
 let v:=Ec S
 let f:=ji (C (jF.coeff 1))
 have y:a≠0:=fuC _ D.GV
 have N:u9a D:=by
  unfold u9a
  rw[<-n]
  exact hB7 q n l
 obtain⟨R,T,norm⟩:=ft8 S s (Or.inr N)
 obtain⟨γ,hγ,raw⟩:=u0r S p q p2 n R T norm
 let J:=a*(ji (C γ)*R)^2
 have j:ji q*v+ji p=M*J:=by
  dsimp only[v,M,J,a]
  rw[<-mul_assoc]
  exact raw
 have g:(ji (C γ))^4=f:=by rw[<-map_pow,<-C_pow,hγ]
 have H:(ji q*v+ji p)^2=f*M^2*a^2*R^4:=by
  rw[j]
  unfold J
  rw[mul_pow,mul_pow,<-pow_mul,mul_pow,g]
  ring
 have d:=hB7 q n l
 have k:f*(a*b)=M*(ji q)^2:=by
  simpa only[f,a,b,M,map_mul,map_pow] using congrArg ji d
 have O:a*(ji r)^2+b*(ji p)^2+c*(ji q)^2=0:=by
  simpa only[a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg ji
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 n u)
 have o:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at norm
  simpa only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using norm
 have m:ji q*v^2+ji r=ji q*M^2*T^2:=by
  have G:=mHp a b c M f (ji p) (ji q) (ji r) v R T
   y k O o H
  exact(sq_eq_sq_iff_eq_or_eq_neg.mp G).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have w:T≠0:=by
  intro h
  let e:E:=(ji r+ji q*v^2)/M^2
  have B:e=0:=by
   unfold e
   rw[add_comm,m,h,zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_div]
  have z:=egI S (ji q) (ji r) M e
   hBd (by rw[<-map_pow,n]) (by rw[<-map_pow,u]) rfl
  simp only[B,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
  exact fuC _ (mt (uhb _).mp p0) z.symm
 let κ:=ji q*T+J
 have t:(ji p)^2+ji q*ji r=M^2*κ^2:=by
  have e:=congrArg (fun x:E=>x^2) j
  rw[add_pow_char _ _ 2,mul_pow,mul_pow] at e
  have A:=congrArg (ji q * ·) m
  unfold κ
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination A+e-((ji q)^2*v^2)*CharTwo.two_eq_zero (R:=E)
 exact⟨⟨R,T,J,κ,γ,hγ,w,d,norm,rfl,j,rfl,t,m⟩⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma lvn:rationalDerivative (0:E)=0:=by
 rw[<-map_zero (algebraMap F[X] E),ufU,derivative_zero,map_zero]
private lemma hDS(a b:E):a+b+b=a:=by
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma mHn(x:F){a q f M J V:E}
  (j:a≠0)(o:q≠0)(t:J≠0)
  (l:q*V+f=M*J)(k:rationalDerivative (a*J/q)=0)
  (m:rationalDerivative M≠0)(e:ord x (rationalDerivative M)=0)
  (b:rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)))
  (c:f=0\/ord x J< ord x f-1):
  0<=ord x a+ord x J-ord x q:=by
 let w:=a*J/q
 have A:w≠0:=div_ne_zero (mul_ne_zero j t) o
 have B:a*V=a*f/q+M*w:=by
  have u:q*V=M*J+f:=by rw[<-l,hDS]
  unfold w
  rw[<-mul_div_assoc M (a*J) q,<-add_div,eq_div_iff o]
  linear_combination a*u
 have y:rationalDerivative (a*V)=rationalDerivative (a*f/q)+rationalDerivative M*w:=by
  rw[B,ufR,TA,show rationalDerivative w=0 from k,
   mul_zero,add_zero]
 have r:=mul_ne_zero m A
 have v:ord x (rationalDerivative M*w)=ord x a+ord x J-ord x q:=by
  rw[sC x m A,e,zero_add]
  unfold w
  rw[Xq x (mul_ne_zero j t) o,sC x j t]
 by_cases h:rationalDerivative (a*f/q)=0
 ·rw[y,h,zero_add] at b
  simpa only[v] using b.resolve_left r
 have s:f≠0:=fun z=>h (by rw[z,mul_zero,zero_div,lvn])
 have d:=ugV x (div_ne_zero (mul_ne_zero j s) o) h
 rw[Xq x (mul_ne_zero j s) o,sC x j s] at d
 have p:=c.resolve_left s
 have g:ord x (rationalDerivative M*w)< ord x (rationalDerivative (a*f/q)):=by
  rw[v]
  omega
 have n:=uiJ x r h g
 rw[y,add_comm] at b
 simpa only[n.2,v] using b.resolve_left n.1
lemma hVa(x:F){q f M J V:E}
  (o:q≠0)(j:M≠0)(h:J≠0)(c:q*V+f=M*J)
  (a:f=0\/ord x M+ord x J< ord x f):
  V≠0/\ord x V=ord x M+ord x J-ord x q:=by
 have g:q*V=M*J+f:=by rw[<-c,hDS]
 have d:=mul_ne_zero j h
 have b:q*V≠0/\ord x (q*V)=ord x M+ord x J:=by
  by_cases k:f=0
  ·rw[g,k,add_zero,sC x j h]
   exact⟨d,rfl⟩
  have n:=a.resolve_left k
  have m:=uiJ x d k (by rw[sC x j h];exact n)
  rw[g]
  exact⟨m.1,m.2.trans (sC x j h)⟩
 have l:=right_ne_zero_of_mul b.1
 have e:=b.2
 rw[sC x o l] at e
 exact⟨l,by omega⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY Hv Fl
open uu7 ujA VE ubl
open ubi NQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2700000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
lemma mHo{F:Type*} [Field F](x:F):
  ord x (0:FractionRing F[X])=0:=by
 rw[<-map_zero (algebraMap F[X] (FractionRing F[X])),ord_algebraMap,rootMultiplicity_zero,Nat.cast_zero]
lemma uh8{F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
  [PerfectRing F 2] [PerfectRing L 2](j:F→+*L)(v:FractionRing F[X]):
  rationalDerivative (extend j v)=extend j (rationalDerivative v):=by
 obtain⟨p,d,dn,e⟩:=IsFractionRing.div_surjective F[X] v
 have b:=nonZeroDivisors.ne_zero dn
 have a:algebraMap F[X] (FractionRing F[X]) d≠0:=
  fun z=>b ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
 have c:algebraMap L[X] (FractionRing L[X]) (d.map j)≠0:=by
  rw[<-extend_algebraMap]
  exact(_root_.map_ne_zero (extend j)).mpr a
 rw[<-e,map_div₀,extend_algebraMap,extend_algebraMap,
  uv8 _ _ c,uv8 _ _ a,
  map_div₀,map_pow,extend_algebraMap,extend_algebraMap,<-Polynomial.map_mul,<-derivative_map]
lemma eiR{D:kA}(S:pX D)
  (q:K[X])(a:q^2=(D.gj 2*D.gj 1).derivative)(y:K):
  let v:=Ec S+ji (C y)
  (ji q)^2*v=
   ji (D.gj 2)*rationalDerivative (ji (D.gj 1)*v)+
   ji (D.gj 1)*rationalDerivative (ji (D.gj 2)*v):=by
 dsimp only
 rw[<-map_pow,a,derivative_mul,map_add,map_mul,map_mul,
  TA,TA,ufU,
  ufU]
 linear_combination
  -(ji (D.gj 2)*ji (D.gj 1)*rationalDerivative (Ec S+ji (C y)))*
   CharTwo.two_eq_zero (R:=E)
lemma u4x{D:kA}(S:pX D)
  (i:I)(b:D.k i<=3):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  let V:=Ec S+ji (C y)
  (rationalDerivative (ji (D.gj 2)*V)=0 \/
   (2*D.k i-4:ℕ)<=ord x (rationalDerivative (ji (D.gj 2)*V))) /\
  (rationalDerivative (ji (D.gj 1)*V)=0 \/
   (2*D.k i-2:ℕ)<=ord x (rationalDerivative (ji (D.gj 1)*V))):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let V:=Ec S+ji y
 have a:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have v:V=ji U/ji δ:=by
  unfold V U
  change ji S.R/ji δ+ji y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ a]<;>ring
 have j:(X-C x)^8∣y-C (D.y i):=by
  unfold y
  rw[sub_self]
  exact dvd_zero _
 obtain⟨_,db,da⟩:=u0q S i (by omega) y derivative_C j
 constructor
 ·change rationalDerivative (ji (D.gj 2)*V)=0 \/
   (2*D.k i-4:ℕ)<=ord x (rationalDerivative (ji (D.gj 2)*V))
  rw[v,<-mul_div_assoc,<-map_mul]
  exact u8Q x (D.gj 2*U) δ a (uif _) _ da
 ·change rationalDerivative (ji (D.gj 1)*V)=0 \/
   (2*D.k i-2:ℕ)<=ord x (rationalDerivative (ji (D.gj 1)*V))
  rw[v,<-mul_div_assoc,<-map_mul]
  exact u8Q x (D.gj 1*U) δ a (uif _) _ db
lemma uqS{D:kA}(i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval (C (D.y i)):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 have a:(D.f1.eval (C y)).comp (C x+X)=(tU x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero]
  unfold tU
  rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
  simpa only[coe_compRingHom,C_comp] using e
 apply uum
 intro n b
 rw[a]
 exact(D.unm i).2 n 0 (by omega)
lemma dja{D:kA}(i:I)(m:2<=D.k i)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (j:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative):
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
 obtain⟨pe,re⟩:=urZ p q r y p2 j l
 have b (a u:K[X])(u2:u^2=(a*c).derivative):
   u=0\/1<=u.rootMultiplicity x:=by
  by_cases f:u=0
  ·exact Or.inl f
  have h:(a*c).derivative≠0:=fun z=>pow_ne_zero 2 f (u2.trans z)
  have g:a*c≠0:=fun z=>h (by rw[z,derivative_zero])
  have d:(X-C x)^3∣a*c:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (uqS i)) _
  have t:=(le_rootMultiplicity_iff g).mpr d
  have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (a*c) x h
  rw[<-u2,pow_two,rootMultiplicity_mul (mul_ne_zero f f)] at e
  exact Or.inr (by omega)
 exact⟨b (D.gj 2) P pe,b (D.gj 1) R re⟩
