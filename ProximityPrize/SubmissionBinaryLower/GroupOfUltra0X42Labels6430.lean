import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq lY
open ucZ ucK ucz umH Fa
open ubx (A linePow ufs)
open ukA (uep)
open ukB (usp u06)
open udD (G_val u8Y uxs
 uqg uvk)
open ueK (exceptional leading leading_ne usK ura uqz)
open uwP (pivot ehg ehf)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
lemma mGM{u v:I->K}{q:ℕ}(f:Model u v q)
  (lo:5242874<=f.WF)(t:f.WF<=5872020)(B:wYZ q f.F<=1902)
  (height:mixed q f.F<=126*q)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (pd: ∀ z∈S,(P z).natDegree<=wY)
  (H: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (V: ∀ z∈S,A<=(Az z).card)
  (s: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u i+z^q*v i):
  S.card<=19020+2097152*(126*q)\/
   234963+2*(Finset.univ.filter fun i=>f.k i=3).card<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1:=by
 classical
 let g:=f.F.coeff 0
 let b:=f.F.coeff 1
 have U:b≠0:=by
  change f.F.coeff 1≠0
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain⟨_,_,rel⟩:=u06 f.F f.lifted f.slope (by rw[f.quartic];decide)
 rw[f.quartic] at rel
 let R:=resultant g b 5 4
 have W:R≠0:=u8Y (f.degree 0) f.quartic U rel
 have L: ∀ j a,((g.coeff j).coeff a).natDegree<=1902:=fun j a=>unG B 0 j a
 have T: ∀ j a,((b.coeff j).coeff a).natDegree<=1902:=fun j a=>unG B 1 j a
 let l:=S.filter fun z=>(uep b z).natDegree≠4
 let m:=S.filter fun z=>R.map (evalRingHom z)=0
 have N:l.card<=1902:=by
  simpa only[l,show b.natDegree=4 from f.quartic] using uxs b U T S
 have O:m.card<=9*1902:=uqg R W
  (uvk g b 5 4 1902 L T) S
 let c:=Finset.univ.filter fun i=>f.k i=3
 let n:=c.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 have Q:n.card<=2097152*(126*q):=by
  have h:c.card<=2097152:=by
   have L:=Finset.card_le_univ c
   rw[BinaryIRSProfile.card_index] at L
   exact L
  exact(ueK.hSd f height c
   (fun i t=>uqz f i (Finset.mem_filter.mp t).2) S).trans
    (Nat.mul_le_mul_right _ h)
 by_cases o:S⊆l∪m∪n
 ·have card:=(Finset.card_le_card o).trans (Finset.card_union_le _ _)
  have wa:=Finset.card_union_le l m
  left
  omega
 right
 obtain⟨z,mem,cqn⟩:=Finset.not_subset.mp o
 simp only[Finset.mem_union,not_or] at cqn
 have x:z∉l:=cqn.1.1
 have y:z∉m:=cqn.1.2
 have p:z∉n:=cqn.2
 simp only[n,Finset.mem_biUnion,Finset.mem_filter] at p
 have w (i:I)(t:i∈c):i∈Az z:=by
  have G:(leading f i).eval z≠0:=fun h=>p ⟨i,t,mem,h⟩
  exact(s z mem i).mpr (ura f i (Finset.mem_filter.mp t).2 z G (P z) (H z mem))
 have E:(uep b z).natDegree=4:=by
  by_contra h
  exact x (Finset.mem_filter.mpr ⟨mem,h⟩)
 have C:R.map (evalRingHom z)≠0:=fun e=>y (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (uep g z) (uep b z) 5 4≠0:=by
  have e:=resultant_map_map g b 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant g b 5 4).map (evalRingHom z)≠0 at C
  rw[<-Polynomial.coe_mapRingHom,<-e] at C
  simpa only[uep] using C
 let M: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u i+z^q*v i:=
  fun i t=>(s z mem i).mp t
 let d:=ujV.djK f lo t z (P z) (Az z)
  (pd z mem) (V z mem) M (H z mem) E r
 let D:=d.val
 have wt:D.W_F=f.WF:=d.property.1
 have J:D.n0=ucg.count f.k 0/\D.n1=ucg.count f.k 1:=by
  unfold kA.n0 kA.n1 ucg.count
  rw[show D.k=f.k from d.property.2.1]
  exact⟨rfl,rfl⟩
 have a3:c.card<=D.a3:=by
  unfold kA.a3
  rw[show D.k=f.k from d.property.2.1,show D.Az=Az z from d.property.2.2.2.2]
  exact Finset.card_le_card (fun i t=>Finset.mem_filter.mpr
   ⟨w i t,le_of_eq (Finset.mem_filter.mp t).2.symm⟩)
 change 234963+2*c.card<=_
 have z0:=D.u9z
 have z1:=D.cxh
 have z2:=D.fmT
 have z3:1476421<=D.Az.card:=by rw[show D.Az=Az z from d.property.2.2.2.2];exact V z mem
 change D.a1+3*D.a2+5*D.a3<=D.W_F-1048575+1 at z2
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.usg
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz Sf lK
open KW LG
open BE (jS)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth(k:ℕ):ℕ:=
 if k=0 then 1678 else if k=1 then 1464 else if k=2 then 1250 else 1468
def acP(t v a:ℕ):ℕ:=3750836181+791*v-214*t-214*min 8300 (3*(a-541200)/10)
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
lemma uoZ(t v a:ℕ)(b:t<=629145):
  (acP t v a:ℤ)=3750836181-214*((min 8300 (3*(a-541200)/10):ℕ):ℤ)-214*(t:ℤ)+791*(v:ℤ):=by
 unfold acP
 omega
private lemma uj1(w s n:ℕ):
  ae3 w s n =
   (oN w s n n 0,oN w s n n 1,
    oN w s n n 3,oN w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   azb w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d b
  have g:d<n:=Finset.mem_range.mp b
  have c:jS n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt g)
  have e:sL s n d=aM2 s d:=by
   simp[sL,aM2,c]
  have f:uqr w s n d=a5g w s d:=by
   simp[uqr,usn,a5g,c,e,aM2,
    Nat.mul_comm]
  simp[azb,ukP,e,f]
 have h:(ae3 w s n).1=oN w s n n 0:=by
  unfold ae3 oN
  change (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have j:(ae3 w s n).2.1=oN w s n n 1:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))
   (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have k:(ae3 w s n).2.2.1=oN w s n n 3:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have l:(ae3 w s n).2.2.2=oN w s n n 4:=by
  unfold ae3 oN
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 ext<;>assumption
private lemma uut:
  rankKerD 1678 518=1258408978/\tH 1678 518=1636390727935:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuu:
  rankKerD 1464 518=938430935/\tH 1464 518=1087812400115:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuv:
  rankKerD 1250 518=665943344/\tH 1250 518=678286115751:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuw:
  rankKerD 1468 518=943976293/\tH 1468 518=1096727641035:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuH:
  rankKerD 1678 517=1256326917/\tH 1678 517=1633217016699:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuI:
  rankKerD 1463 517=935529287/\tH 1463 517=1083479824504:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuJ:
  rankKerD 1248 517=662574532/\tH 1248 517=673730884559:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuK:
  rankKerD 1465 517=938292996/\tH 1465 517=1087916715030:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private def LU(q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 518:ℤ)*((T:ℤ)+1)-q*tH (depth k) 518 -
  ((rankKerD (depth k-k) 517:ℤ)*((T:ℤ)-H+1) -
   q*tH (depth k-k) 517)
private def aJF(q T H:ℕ)(n₀ n₁ v:ℤ):ℤ:=
 let c:=LU q T H 2
 2097152*c+n₀*(LU q T H 0-c)+n₁*(LU q T H 1-c) +
  v*(LU q T H 3-c)
private lemma u2F(q T H:ℕ)(k:I->ℕ)(cap: ∀ i,k i<=3):
  (∑ i,LU q T H (k i)) =
   aJF q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=LU q T H 2
 have a (i:I):
   LU q T H (k i) =
   c+(if k i=0 then LU q T H 0-c else 0) +
    (if k i=1 then LU q T H 1-c else 0) +
    (if k i=3 then LU q T H 3-c else 0):=by
  have b:=cap i
  interval_cases k i<;>simp[c]
 simp only[a,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,aJF,c]
 rfl
namespace biK
private lemma u3A:
  oN 1048575 518 3446 519 =
   ![134940,46599280,0,48862816726360,18995420002372450,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ctS:
  oN 1048575 518 3446 3445 =
   ![1652071,3052795088,0,3201084193541948,7400108092360413605,0,0,0]:=by
 apply Iq 1048575 518 3446 519 1463 0 518 0 519 0 0 (by decide) _ _ u3A
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u3B:
  oN 1048575 518 3446 3446 =
   ![1652589,3054579598,0,3202955385981295,7406554350313964020,0,0,0]:=by
 rw[show (3446:ℕ)=3445+1 by decide,Xp,ctS]
 decide+kernel
private lemma Vi:
  ae3 1048575 518 3446 =
   (1652589,3054579598,3202955385981295,7406554350313964020):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  oN 1048575 517 3441 518 =
   ![134421,46330438,0,48580915860631,18849395353924828,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cMM:
  oN 1048575 517 3441 3440 =
   ![1646556,3038090266,0,3185665086996502,7353728030771930533,0,0,0]:=by
 apply Iq 1048575 517 3441 518 1461 0 517 0 518 0 0 (by decide) _ _ u1n
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u1o:
  oN 1048575 517 3441 3441 =
   ![1647073,3039868746,0,3187529956529116,7360143181964122693,0,0,0]:=by
 rw[show (3441:ℕ)=3440+1 by decide,Xp,cMM]
 decide+kernel
private lemma VA:
  ae3 1048575 517 3441 =
   (1647073,3039868746,3187529956529116,7360143181964122693):=by
 rw[uj1,u1o];rfl
private def aHb(q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1652589-q*3054579598) -
  (((T:ℤ)+1)*3202955385981295-q*7406554350313964020)
private def aG8(q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1647073-q*3039868746) -
  (((T:ℤ)-H+1)*3187529956529116-q*7360143181964122693)
private def ay2(q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2964683*q
 aHb q T W-aG8 q T H W WF-2*aJF q T H n₀ n₁ v
private lemma uuN(q:ℕ)(m:q=1\/q=2)(b:Bool)
  (t n₀ n₁ v:ℕ)(f:v<=60000)(g:0<=t)(j:541200+0*v<=t+4*n₀+2*n₁):
  0 < ay2 q ((if b then 42 else 0)*q)
   ((3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+791*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have l:(0:ℤ)<=(t:ℤ):=by exact_mod_cast g
 have k:541200+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast j
 have d:0<=(n₀:ℤ):=by positivity
 have e:0<=(n₁:ℤ):=by positivity
 have n:0<=(v:ℤ):=by positivity
 have h:(v:ℤ)<=60000:=by exact_mod_cast f
 have c:5*(3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))>=
   5*3750836181-321*((t:ℤ)+4*n₀+2*n₁-541200):=by omega
 have a:(3749059981:ℤ)<=3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ):=by omega
 generalize (3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))=W at c a ⊢
 rcases m with rfl | rfl<;>cases b<;>
  norm_num[ay2,aHb,aG8,aJF,LU,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[l,k,d,e,n,h,c,a]
private lemma u2O(q H:ℕ)(g:q=1\/q=2)(height:H<=42*q)
  (t n₀ n₁ v:ℕ)(j:t<=629145)(a:v<=60000)(b:0<=t)(c:541200+0*v<=t+4*n₀+2*n₁):
  0 < ay2 q H (acP t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=>ay2 q H (acP t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have k:0<M 0:=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) j,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q g false t n₀ n₁ v a b c
 have l:0<M (42*q):=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) j,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q g true t n₀ n₁ v a b c
 have m:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M ay2 aHb aG8 aJF LU
  push_cast
  ring
 have d:0<=42*(q:ℤ)-H:=by omega
 have e:0<=(H:ℤ):=by positivity
 have o:0<42*(q:ℤ):=by omega
 have n:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg d k.le) (mul_pos h l)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h k) (mul_nonneg e l.le)
 have f:0<(42*(q:ℤ))*M H:=by rw[m];exact n
 exact pos_of_mul_pos_right f o.le
private lemma upv(W q T:ℕ)(a:1048575*3445<=W)(r:q*3445<=T+1):
  (aay 1048575 W 518 q T 3445 1:ℤ)=aHb q T W:=by
 have h:=ulF 1048575 W 518 q T 3445 1 (by decide) (by decide) a r
 dsimp only at h
 rw[Vi] at h
 dsimp only at h
 zify at h
 unfold aHb
 linear_combination h
private lemma upn(W WF q T H:ℕ)(a:WF<=W)(b:H<=T)
  (c:1048575*3440<=W-WF)(r:q*3440<=T-H+1):
  (aay 1048575 (W-WF) 517 q (T-H) 3440 2:ℤ) =
   aG8 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3440 2
  (by decide) (by decide) c r
 dsimp only at h
 rw[VA] at h
 dsimp only at h
 zify [a,b] at h
 unfold aG8
 linear_combination h
lemma u24(q H WF:ℕ)(g:q=1\/q=2)(height:H<=42*q)
  (u:5242874<=WF)(z:5242874<=WF)(y:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (c:orderCount k 3<=60000)
  (l:541200+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=2964683*q
  (∑ i,Fintype.card (FC (depth (k i)) 518 q T)) +
    Fintype.card (Tg wY (W-WF) 517 q (T-H) 3440) <
   Fintype.card (Tg wY W 518 q T 3445) +
    ∑ i,Fintype.card (FC (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only
 let W:=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=2964683*q
 change (∑ i,Fintype.card (FC (depth (k i)) 518 q T)) +
   Fintype.card (Tg wY (W-WF) 517 q (T-H) 3440) <
  Fintype.card (Tg wY W 518 q T 3445) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 517 q (T-H))
 have s:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have h:1048575*3445<=W:=by dsimp[W,acP];omega
 have d:1048575*3440<=W-WF:=by dsimp[W,acP];omega
 have m:WF<=W:=by omega
 have r:q*3445<=T+1:=by unfold T;rcases g with rfl | rfl<;>decide
 have n:q*3440<=T-H+1:=by unfold T;rcases g with rfl | rfl<;>omega
 have f (i:I):
   LU q T H (k i) =
    (Fintype.card (FC (depth (k i)) 518 q T):ℤ) -
     Fintype.card (FC (depth (k i)-k i) 517 q (T-H)):=by
  have x:depth (k i)<=1678:=by unfold depth;split_ifs<;>decide
  have w:=Nat.sub_le (depth (k i)) (k i)
  have p:q*(518+2*depth (k i))<=T+1:=by
   unfold T;rcases g with rfl | rfl<;>omega
  have o:q*(517+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases g with rfl | rfl<;>omega
  have a:=TB _ _ _ _ p
  have b:=TB _ _ _ _ o
  unfold LU
  zify [s] at a b
  linarith only[a,b]
 have v:=(uki 1048575 W 518 q T 3445 (by decide) h).1
 have t:=(uki 1048575 (W-WF) 517 q (T-H) 3440 (by decide) d).2
 have j:=u2O q H g height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) c (by omega) l
 rw[Nat.sub_add_cancel u] at j
 change 0 < ay2 q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at j
 have e:(aay 1048575 (W-WF) 517 q (T-H) 3440 2:ℤ) +
   2*(∑ i,LU q T H (k i))<(aay 1048575 W 518 q T 3445 1:ℤ):=by
  rw[upv W q T h r,upn W WF q T H m s d n,
   u2F q T H k cap]
  unfold ay2 at j
  dsimp only[T]
  linarith only[j]
 simp only[f,Finset.sum_sub_distrib,<- Nat.cast_sum] at e
 change (∑ i,Fintype.card (FC (depth (k i)) 518 q T)) +
   Fintype.card (Tg 1048575 (W-WF) 517 q (T-H) 3440) <
  Fintype.card (Tg 1048575 W 518 q T 3445) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 517 q (T-H))
 omega
end biK
namespace f7h
private lemma u3A:
  oN 1048575 518 3476 519 =
   ![134940,46599280,0,48862816726360,18995420002372450,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ctS:
  oN 1048575 518 3476 3475 =
   ![1667626,3106607618,0,3257510663161838,7595316713151602300,0,0,0]:=by
 apply Iq 1048575 518 3476 519 1478 0 518 0 519 0 0 (by decide) _ _ u3A
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u3B:
  oN 1048575 518 3476 3476 =
   ![1668144,3108407668,0,3259398150456685,7601875731501195625,0,0,0]:=by
 rw[show (3476:ℕ)=3475+1 by decide,Xp,ctS]
 decide+kernel
private lemma Vi:
  ae3 1048575 518 3476 =
   (1668144,3108407668,3259398150456685,7601875731501195625):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  oN 1048575 517 3471 518 =
   ![134421,46330438,0,48580915860631,18849395353924828,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cMM:
  oN 1048575 517 3471 3470 =
   ![1662081,3091721386,0,3241901334641167,7547997395005611148,0,0,0]:=by
 apply Iq 1048575 517 3471 518 1476 0 517 0 518 0 0 (by decide) _ _ u1n
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u1o:
  oN 1048575 517 3471 3471 =
   ![1662598,3093515376,0,3243782467572031,7554524926275709228,0,0,0]:=by
 rw[show (3471:ℕ)=3470+1 by decide,Xp,cMM]
 decide+kernel
private lemma VA:
  ae3 1048575 517 3471 =
   (1662598,3093515376,3243782467572031,7554524926275709228):=by
 rw[uj1,u1o];rfl
private def aHb(q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1668144-q*3108407668) -
  (((T:ℤ)+1)*3259398150456685-q*7601875731501195625)
private def aG8(q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1662598-q*3093515376) -
  (((T:ℤ)-H+1)*3243782467572031-q*7554524926275709228)
private def ay2(q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2964683*q
 aHb q T W-aG8 q T H W WF-2*aJF q T H n₀ n₁ v
private lemma uuN(q:ℕ)(m:q=1\/q=2)(b:Bool)
  (t n₀ n₁ v:ℕ)(f:v<=99880)(g:0<=t)(j:541200+0*v<=t+4*n₀+2*n₁):
  0 < ay2 q ((if b then 42 else 0)*q)
   ((3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+791*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have l:(0:ℤ)<=(t:ℤ):=by exact_mod_cast g
 have k:541200+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast j
 have d:0<=(n₀:ℤ):=by positivity
 have e:0<=(n₁:ℤ):=by positivity
 have n:0<=(v:ℤ):=by positivity
 have h:(v:ℤ)<=99880:=by exact_mod_cast f
 have c:5*(3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))>=
   5*3750836181-321*((t:ℤ)+4*n₀+2*n₁-541200):=by omega
 have a:(3749059981:ℤ)<=3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ):=by omega
 generalize (3750836181-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))=W at c a ⊢
 rcases m with rfl | rfl<;>cases b<;>
  norm_num[ay2,aHb,aG8,aJF,LU,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[l,k,d,e,n,h,c,a]
private lemma u2O(q H:ℕ)(g:q=1\/q=2)(height:H<=42*q)
  (t n₀ n₁ v:ℕ)(j:t<=629145)(a:v<=99880)(b:0<=t)(c:541200+0*v<=t+4*n₀+2*n₁):
  0 < ay2 q H (acP t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=>ay2 q H (acP t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have k:0<M 0:=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) j,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q g false t n₀ n₁ v a b c
 have l:0<M (42*q):=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) j,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q g true t n₀ n₁ v a b c
 have m:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M ay2 aHb aG8 aJF LU
  push_cast
  ring
 have d:0<=42*(q:ℤ)-H:=by omega
 have e:0<=(H:ℤ):=by positivity
 have o:0<42*(q:ℤ):=by omega
 have n:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg d k.le) (mul_pos h l)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h k) (mul_nonneg e l.le)
 have f:0<(42*(q:ℤ))*M H:=by rw[m];exact n
 exact pos_of_mul_pos_right f o.le
private lemma upv(W q T:ℕ)(a:1048575*3475<=W)(r:q*3475<=T+1):
  (aay 1048575 W 518 q T 3475 1:ℤ)=aHb q T W:=by
 have h:=ulF 1048575 W 518 q T 3475 1 (by decide) (by decide) a r
 dsimp only at h
 rw[Vi] at h
 dsimp only at h
 zify at h
 unfold aHb
 linear_combination h
private lemma upn(W WF q T H:ℕ)(a:WF<=W)(b:H<=T)
  (c:1048575*3470<=W-WF)(r:q*3470<=T-H+1):
  (aay 1048575 (W-WF) 517 q (T-H) 3470 2:ℤ) =
   aG8 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3470 2
  (by decide) (by decide) c r
 dsimp only at h
 rw[VA] at h
 dsimp only at h
 zify [a,b] at h
 unfold aG8
 linear_combination h
lemma u24(q H WF:ℕ)(g:q=1\/q=2)(height:H<=42*q)
  (v:5242874<=WF)(A:5242874<=WF)(z:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (c:orderCount k 3<=99880)(s:60000<orderCount k 3)
  (l:541200+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=2964683*q
  (∑ i,Fintype.card (FC (depth (k i)) 518 q T)) +
    Fintype.card (Tg wY (W-WF) 517 q (T-H) 3470) <
   Fintype.card (Tg wY W 518 q T 3475) +
    ∑ i,Fintype.card (FC (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only
 let W:=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=2964683*q
 change (∑ i,Fintype.card (FC (depth (k i)) 518 q T)) +
   Fintype.card (Tg wY (W-WF) 517 q (T-H) 3470) <
  Fintype.card (Tg wY W 518 q T 3475) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 517 q (T-H))
 have t:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have h:1048575*3475<=W:=by dsimp[W,acP];omega
 have d:1048575*3470<=W-WF:=by dsimp[W,acP];omega
 have m:WF<=W:=by omega
 have r:q*3475<=T+1:=by unfold T;rcases g with rfl | rfl<;>decide
 have n:q*3470<=T-H+1:=by unfold T;rcases g with rfl | rfl<;>omega
 have f (i:I):
   LU q T H (k i) =
    (Fintype.card (FC (depth (k i)) 518 q T):ℤ) -
     Fintype.card (FC (depth (k i)-k i) 517 q (T-H)):=by
  have y:depth (k i)<=1678:=by unfold depth;split_ifs<;>decide
  have x:=Nat.sub_le (depth (k i)) (k i)
  have p:q*(518+2*depth (k i))<=T+1:=by
   unfold T;rcases g with rfl | rfl<;>omega
  have o:q*(517+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases g with rfl | rfl<;>omega
  have a:=TB _ _ _ _ p
  have b:=TB _ _ _ _ o
  unfold LU
  zify [t] at a b
  linarith only[a,b]
 have w:=(uki 1048575 W 518 q T 3475 (by decide) h).1
 have u:=(uki 1048575 (W-WF) 517 q (T-H) 3470 (by decide) d).2
 have j:=u2O q H g height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) c (by omega) l
 rw[Nat.sub_add_cancel v] at j
 change 0 < ay2 q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at j
 have e:(aay 1048575 (W-WF) 517 q (T-H) 3470 2:ℤ) +
   2*(∑ i,LU q T H (k i))<(aay 1048575 W 518 q T 3475 1:ℤ):=by
  rw[upv W q T h r,upn W WF q T H m t d n,
   u2F q T H k cap]
  unfold ay2 at j
  dsimp only[T]
  linarith only[j]
 simp only[f,Finset.sum_sub_distrib,<- Nat.cast_sum] at e
 change (∑ i,Fintype.card (FC (depth (k i)) 518 q T)) +
   Fintype.card (Tg 1048575 (W-WF) 517 q (T-H) 3470) <
  Fintype.card (Tg 1048575 W 518 q T 3475) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 517 q (T-H))
 omega
end f7h
end ProximityPrize.SubmissionBinaryLower.usg
end
namespace ProximityPrize.SubmissionBinaryLower.usg
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open MX (UL)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private lemma uqT(k:I->ℕ)(Az:Finset I)(j:ℕ)(c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=>k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private lemma urF(k:I->ℕ)(Az:Finset I)(a: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=>k i=3)=Finset.univ.filter (fun i=>k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact⟨And.right,fun h=>⟨a i h,h⟩⟩
lemma upq(WF:ℕ)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have a:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have b (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
lemma a5z(WF:ℕ)(j:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(e:1476421<=Az.card)(a: ∀ i,k i=3->i∈Az)
  (c:((44400-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-541200)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476421:ℕ):ℤ)):
  acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   3142-214*charge (k i)+(if k i=3 then 864 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   3142*(Az.card:ℤ)-214*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at c
 omega
private lemma eBH(WF:ℕ)(b:WF<5872020)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az<=5872020-1048574+2097152:=by
 have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=>show -1<=charge (k i) by
  unfold charge;omega)
 simp only[Finset.sum_const,nsmul_eq_mul] at h
 have a:=Finset.card_le_card (Finset.subset_univ Az)
 rw[Finset.card_univ,BinaryIRSProfile.card_index] at a
 rw[upq]
 omega
lemma bOH(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(a: ∀ i,k i=3->i∈Az)(b:I->ℕ)
  (c: ∀ i,UL (depth (k i)) (k i) 518<=b i):
  3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ):=by
 have d (i:I):3142+304*charge (k i)+(if k i=3 then 864 else 0) <=
   (b i:ℤ):=by
  have h:(UL (depth (k i)) (k i) 518:ℤ)<=(b i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,UL] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az a] at h
 rw[orderCount,mul_comm 3142 (Az.card:ℤ),mul_comm 864]
 exact h
lemma bOw(WF v W:ℕ){a:ℕ}(c:WF<5872020)(d:v<=99880)
  (b:W<=acP (WF-5242874) v a+518*(WF-(wY-1))):
  W<=6193748741:=by
 change W<=acP (WF-5242874) v a+518*(WF-1048574) at b
 unfold acP at b
 omega
lemma arE(WF W:ℕ)(g:5242874<=WF)(f:WF<5872020)
  (k:I->ℕ)(Az:Finset I)(a:I->ℕ)
  (c:W<=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+518*(WF-(wY-1)))
  (b:3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(a i:ℤ))+2*(1571:ℤ)*((Az.card:ℤ)-1476421) <=
   2113363391:=by
 have e:=eBH WF f k Az
 rw[upq] at e
 have d:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W<=_+518*(WF-1048574) at c
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck LA
open udD (G_val)
open ubx (linePow)
open KW MX
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma uo3{a b:I->K}{q:ℕ}(f:Model a b q)(i:I):
  f.k i<=3:=
 bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure bPa {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=5547
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=2986439*q
 aBS:tG Q wY <=
  acP (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+518*(f.WF-(wY-1))
 order: ∀ i,UL (depth (f.k i)) (f.k i) 518 <=
  Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K)(P:K[X])(Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476421<=Az.card->(∀ i,f.k i=3->i∈Az) ->
  ((44400-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476421:ℕ):ℤ)->triEval Q z P=0
lemma capture{d e:I->K}{q:ℕ}(S:q=1\/q=2)
  (f:Model d e q)(M:5242874<=f.WF)(hi:f.WF<5872020)(R:5242874<=f.WF)(x:f.WF<5872020)
  (height:mixed q f.F<=42*q)(B:orderCount f.k 3<=99880)
  (c:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,bPa f Q:=by
 let H:=mixed q f.F
 let T:=2964683*q
 let W:=acP (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=>depth (f.k i)
 let JB:=W/(wY-1)
 have U:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have n: ∃ L:ℕ,L<=3475 /\
    (∑ i,Fintype.card (FC (m i) 518 q T)) +
     Fintype.card (Tg wY (W-f.WF) 517 q (T-H) (L-5)) <
    Fintype.card (Tg wY W 518 q T L) +
     ∑ i,Fintype.card (FC (m i-f.k i) 517 q (T-H)):=by
  by_cases g:orderCount f.k 3<=60000
  ·exact⟨3445,by decide,biK.u24 q H f.WF S height M R x f.k (uo3 f) g c⟩
  ·exact⟨3475,by decide,f7h.u24 q H f.WF S height M R x f.k (uo3 f) B (lt_of_not_ge g) c⟩
 obtain⟨L,hL,SK⟩ := n
 have p:Fintype.card (akd Empty 518 JB T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have o:
   Fintype.card (alu Empty 518 JB T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have l:
   (∑ i,Fintype.card (FC (m i) 518 q T)) +
    (∑ r:Empty,Fintype.card (DG.acV (m (r.elim:I))
     518 (r.elim:ℕ) L (T+518*H))) +
    Fintype.card (akd Empty 518 JB T H Empty.elim) +
    Fintype.card (Tg wY (W-wdeg wY f.F) 517 q (T-mixed q f.F) (L-5)) <
   Fintype.card (Tg wY W 518 q T L) +
    (∑ i,Fintype.card (FC (m i-f.k i) 517 q (T-H))) +
    Fintype.card (alu Empty 518 JB T H Empty.elim Empty.elim):=by
  rw[p,o,f.fw]
  simpa only[Finset.sum_empty,Finset.univ_eq_empty,add_zero] using SK
 obtain⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=518) (q:=q) (T:=T) (H:=H) (J:=L) (JB:=JB)
   (by decide) (by decide) U (le_refl JB)
   BinaryIRSProfile.domain (linePow d e q) (ubx.ugF d e q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) l
 have b:=udj.uq4 f.F (source q T u) 518 L
  (f.degree 0) f.quartic.le total
 obtain⟨Q,E,nonzero,degree,ecard,seed,aBS,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=518) (q:=q) (T:=T) (H:=H)
   (J:=L) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow d e q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=>0) Empty.elim Empty.elim Empty.elim
   (fun _ h=>(Finset.notMem_empty _ h).elim) (fun _ h=>(h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=>r.elim) (fun r=>r.elim) u v proper b primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 have V:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only[Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have A:T+518*H<=2986439*q:=by
  calc
   T+518*H<=T+518*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 518 height) _
   _=_:=by unfold T;ring
 refine⟨Q, ?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by omega)
 ·exact fun j a=>(seed j a).trans A
 ·simpa only[Nat.mul_zero,zero_mul,Nat.add_zero] using aBS
 ·intro i
  simpa only[Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P O pd N y D t G
  have C:=a5z f.WF M hi f.k (uo3 f) O D t G
  apply root z (by simp[V]) P O pd N y
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact C
end
section
open Og (aax)
def agV(q:ℕ):aax:=⟨true,6486,2142677203,185,40,427806,66717535707,(if q=1 then 68858115758 else 104358524052),0,0⟩
lemma u1f(q:ℕ)(a:q=1\/q=2):
  uhe.ail 1571 5547 6193748741 2113363391 q
   (2986439*q) (200000000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma KT{b c:I->K}{q:ℕ}(v:q=1\/q=2)
  (f:Model b c q)(B:5242874<=f.WF)(u:f.WF<5872020)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (m: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (r: ∀ z∈S,ufs b c (Az z))
  (C:5242874<=f.WF)(E:f.WF<5872020)
  (l:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (t: ∀ z∈S,((44400-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476421:ℕ):ℤ)):
  S.card<=200000000000000000*q:=by
 by_cases a:S.Nonempty
 ·obtain⟨z₀,hz₀⟩:=a
  let d (z:K)(hz:z∈S):Hz f z (P z) (Az z):=Classical.choice (m z hz)
  have p (z:K)(hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have w (z:K)(hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).aed]
   unfold lY.kA.F
   exact(d z hz).D.hFvan
  have o (z:K)(hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have j (z:K)(hz:z∈S)(i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=b i+z^q*c i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have e (z:K)(hz:z∈S)(i:I)(h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact(d z hz).forcedFits i ((d z hz).orders ▸ h)
  have y:orderCount f.k 3<=99880:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<299640 at charge
   omega
  have s:=uo3 f
  obtain⟨Q,cert⟩:=capture v f B u C E height y l
  have x (z:K)(hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (p z hz) (w z hz)
    (fun i=>by rw[udz];exact j z hz i) (o z hz) (e z hz) (t z hz)
  have g (z:K)(hz:z∈S):
    (tG Q wY:ℤ) -
     (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
     2*(1571:ℤ)*((Az z).card-(A:ℤ))<=2113363391:=
   arE f.WF _ B u f.k (Az z) _ cert.aBS (bOH f.k s (Az z) (e z hz) _ cert.order)
  have n:adN b c q S P Az (200000000000000000*q):=
   .lineOrder Q 1571 5547 (2986439*q) 6193748741 2113363391 (agV q)
    (u1f q v) cert.nonzero cert.degree cert.seed
    (bOw f.WF _ _ u y cert.aBS) x g
  exact n.card_le v p o j r
 ·rw[Finset.not_nonempty_iff_eq_empty.mp a,Finset.card_empty]
  exact Nat.zero_le _
