import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 380000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (u:K[X]) (h:u≠0):planeMap u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem NativeAlphaData.TerminalData.uAB7 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r) (x:L):
  let H:=ext ((D.f1.map planeMap).eval (planeValue s))
  let a:=ext (planeMap (D.gj 2))
  let M:=ext (planeMap Ndom)
  let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
  H≠0/\ord x H=ord x a+3*ord x M+z+
   4*(ord x (ext R)-ord x (ext (planeMap (A.secondG B)))):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have Mn:Ndom≠0:=fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega
 let source:=alphaY (C A.eta) B.num B.den
 let a:=ext (planeMap (D.gj 2))
 let M:=ext (planeMap Ndom)
 let g:=ext (planeMap (C A.gamma))
 let Y₀:=ext (planeMap source)
 let U:=ext data.direction
 have gn:=en _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have an:=en _ (nz _ D.ucc)
 have mn:=en _ (nz _ Mn)
 have sn:Y₀≠0:=en _ (nz source (uic B.coprime).ne_zero)
 have un:=en _ data.direction_ne
 have rg:=en _ (nz _ data.secondG_ne)
 have eq:ext ((D.f1.map planeMap).eval (planeValue s))=g^4*a*M^3*Y₀*U^4:=by
  simpa only [source,Y₀,a,M,g,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have h:=congrArg (ord x) eq
 rw[ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn)) sn)
   (pow_ne_zero 4 un),ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn)) sn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn),
  ord_mul x (pow_ne_zero 4 gn) an,ord_pow x gn,ord_pow x mn,ord_pow x un] at h
 have g0:ord x g=0:=uiZ x _
 rw[g0] at h
 simp only[Nat.cast_ofNat,mul_zero,zero_add] at h
 have rh:=congrArg (ord x ∘ ext) data.R_eq
 simp only[Function.comp_apply,map_mul,ord_mul x rg un] at rh
 refine ⟨eq.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an)
  (pow_ne_zero 3 mn)) sn) (pow_ne_zero 4 un),?_⟩
 change ord x (ext ((D.f1.map planeMap).eval (planeValue s)))=ord x a+3*ord x M+ord x Y₀+
  4*(ord x (ext R)-ord x (ext (planeMap (A.secondG B))))
 linarith only[h,rh]
theorem uDiJ
  {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2] (x:F)
  {a b c V H:FractionRing F[X]} (an:a≠0) (bn:b≠0) (vn:V≠0) (hn:H≠0)
  (eq:H=a*V^4+b*V^2+c) (d:ℤ) (lower:c=0\/d<= ord x c):
  min d (min (ord x b+2*ord x V) (ord x H))<= ord x a+4*ord x V:=by
 have aN:a*V^4≠0:=mul_ne_zero an (pow_ne_zero 4 vn)
 have bN:b*V^2≠0:=mul_ne_zero bn (pow_ne_zero 2 vn)
 have rel:a*V^4=(b*V^2+H)+c:=by
  rw[eq]
  linear_combination -((b*V^2)+c)*CharTwo.two_eq_zero (R:=FractionRing F[X])
 have low:min d (min (ord x (b*V^2)) (ord x H))<= ord x (a*V^4):=by
  by_cases z:b*V^2+H=0
  ·rw[rel,z,zero_add] at aN ⊢
   exact (min_le_left _ _).trans (lower.resolve_left aN)
  have first:=ulG x bN hn z
  have bound:=uhn x (rel ▸ aN) (Or.inr first) lower
  rw[<-rel,min_comm] at bound
  exact bound
 simpa only [ord_mul x an (pow_ne_zero 4 vn),ord_mul x bn (pow_ne_zero 2 vn),ord_pow x vn,
  Nat.cast_ofNat] using low
theorem uDiE
  {F:Type*} [Field F] (x:F) {R T M:FractionRing F[X]}
  (Rn:R≠0) (Tn:T≠0) (Mn:M≠0) (me:ord x M=1)
  (n:ℤ) (lower:n<= ord x (R^4+M*T^4)):
  n<=4*ord x R:=by
 have lhs:=ord_pow x Rn (n:=4)
 have rhs:=ord_mul x Mn (pow_ne_zero 4 Tn)
 rw[ord_pow x Tn,me] at rhs
 have le:ord x (R^4)≠ord x (M*T^4):=by
  rw[lhs,rhs]
  push_cast
  omega
 rcases lt_or_gt_of_ne le with lo|hi
 ·have e:=(uiJ x (pow_ne_zero 4 Rn) (mul_ne_zero Mn (pow_ne_zero 4 Tn)) lo).2
  rw[e,lhs] at lower
  exact lower
 ·have e:=(uiJ x (mul_ne_zero Mn (pow_ne_zero 4 Tn)) (pow_ne_zero 4 Rn) hi).2
  rw[add_comm] at e
  rw[e] at lower
  rw[lhs] at hi
  exact lower.trans hi.le
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.upB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 1215 else if k=1 then 1041 else if k=2 then 867 else 1131
def sourceWeight (t v profile:ℕ):ℕ:=2611398119+813*v-174*t-174*min 16800 ((profile-428600)/5)
noncomputable def orderCount (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem uoZ (t v profile:ℕ) (ht:t<=629145):
  (sourceWeight t v profile:ℤ)=2611398119-174*((min 16800 ((profile-428600)/5):ℕ):ℤ)-174*(t:ℤ)+813*(v:ℤ):=by
 unfold sourceWeight
 omega
private theorem uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 ext<;>assumption
private theorem uut:
  rankKerD 1215 407=512414236/\localMoment 1215 407=488503206990:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
  rankKerD 1041 407=366828523/\localMoment 1041 407=307694245718:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
  rankKerD 867 407=245917750/\localMoment 867 407=178258509526:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
  rankKerD 1131 407=439050778/\localMoment 1131 407=394259901638:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuH:
  rankKerD 1215 406=511348680/\localMoment 1215 406=487295817210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuI:
  rankKerD 1040 406=365321155/\localMoment 1040 406=306050325335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuJ:
  rankKerD 865 406=244191755/\localMoment 865 406=176592933460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuK:
  rankKerD 1128 406=435639975/\localMoment 1128 406=390171948327:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAHg:
  rankKerD 915 407=276807886/\localMoment 915 407=209326617590:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAHf:
  rankKerD 913 406=274937795/\localMoment 913 406=207445865572:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def costAt (q T H d k:ℕ):ℤ:=
 (rankKerD d 407:ℤ)*((T:ℤ)+1)-q*localMoment d 407 -
  ((rankKerD (d-k) 406:ℤ)*((T:ℤ)-H+1)-q*localMoment (d-k) 406)
private def localCost (q T H k:ℕ):ℤ:=costAt q T H (depth k) k
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (cap: ∀ i,k i<=3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private theorem u3A:
  affineMoments 1048575 407 2520 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u3B:
  affineMoments 1048575 407 2520 2520 =
   ![944076,1282186136,0,0x4c6c961f9858c,0x1f9485611da96352,0,0,0]:=by
 apply udB 1048575 407 2520 408 1056 0 407 0 408 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:
  moments 1048575 407 2520 =
   (944076,1282186136,0x4c6c961f9858c,0x1f9485611da96352):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  affineMoments 1048575 406 2515 407 =
   ![83028,22472912,0,23564522463944,7181288220886934,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u1o:
  affineMoments 1048575 406 2515 2515 =
   ![939930,1273978810,0,0x4bef5a4aa2726,0x1f50c681e7525068,0,0,0]:=by
 apply udB 1048575 406 2515 407 1054 0 406 0 407 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:
  moments 1048575 406 2515 =
   (939930,1273978810,0x4bef5a4aa2726,0x1f50c681e7525068):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*944076-q*1282186136) -
  (((T:ℤ)+1)*0x4c6c961f9858c-q*0x1f9485611da96352)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*939930-q*1273978810) -
  (((T:ℤ)-H+1)*0x4bef5a4aa2726-q*0x1f50c681e7525068)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=12447225*q
 sourceDimension q T (W+144480000)-cofactorDimension q T H (W+144480000) WF -
  2*(groupedCost q T H n₀ n₁ v+1505000*
   (costAt q T H 915 2-localCost q T H 2+54912*((T:ℤ)+407*H+1)))
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (lower:0<=t) (gap:428600+0*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((2611398119-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))-174*(t:ℤ)+813*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:428600+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hn₁:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have band: 5*(2611398119-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))>=
   5*2611398119-174*((t:ℤ)+4*n₀+2*n₁-428600):=by omega
 generalize (2611398119-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))=W at band ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,costAt,depth,
   uAHg.1,uAHg.2,uAHf.1,uAHf.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,band]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ n₁ v:ℕ) (ht:t<=629145) (lower:0<=t) (gap:428600+0*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost costAt
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have h₁:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem upv (W q T:ℕ) (hW:1048575*2519<=W) (r:q*2519<=T+1):
  (linearDimension 1048575 W 407 q T 2519 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 407 q T 2519 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
  (hW:1048575*2514<=W-WF) (r:q*2514<=T-H+1):
  (linearDimension 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 406 q (T-H) 2514 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
private theorem uDcp (t v p:ℕ) (ht:t<=629145):
  2642469521<=sourceWeight t v p+144480000:=by
 unfold sourceWeight
 omega
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5872020) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (gap:428600+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1)
  (R:Finset I) (size:R.card=1505000) (reg:∀ i∈R,k i=2):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+144480000
  let T:=12447225*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
  (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
    1505000*(54912*(T+407*H+1)) +
    Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2514) <
   Fintype.card (TotalSlots wY W 407 q T 2519) +
    ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+144480000
 let T:=12447225*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
   1505000*(54912*(T+407*H+1)) +
   Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2514) <
  Fintype.card (TotalSlots wY W 407 q T 2519) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have width:2642469521<=W:=uDcp (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 have hsW:1048575*2519<=W:=by omega
 have hcW:1048575*2514<=W-WF:=by omega
 have hWF:WF<=W:=by omega
 have hsT:q*2519<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*2514<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   costAt q T H (m i) (k i) =
    (Fintype.card (Seeds (m i) 407 q T):ℤ) -
     Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
  have hd:m i<=1263:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have hrs:q*(407+2*m i)<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(406+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold costAt
  zify [hT] at a b
  linarith only[a,b]
 have shift (i:I):costAt q T H (m i) (k i)=localCost q T H (k i)+
    (if i∈R then costAt q T H 915 2-localCost q T H 2 else 0):=by
  by_cases hi:i∈R
  ·unfold m
   rw[if_pos hi,if_pos hi,reg i hi,add_comm (localCost _ _ _ _),sub_add_cancel]
   rfl
  ·simp only[m,if_neg hi,add_zero,localCost]
 have grouped:(∑ i,costAt q T H (m i) (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1505000*(costAt q T H 915 2-localCost q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,u2F q T H k cap]
 have low:=(uki 1048575 W 407 q T 2519 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 406 q (T-H) 2514 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 have hlin:(linearDimension 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ) +
   2*((∑ i,costAt q T H (m i) (k i))+((1505000*(54912*(T+407*H+1)):ℕ):ℤ)) <
   (linearDimension 1048575 W 407 q T 2519 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,grouped]
  unfold margin at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
   1505000*(54912*(T+407*H+1)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 406 q (T-H) 2514) <
  Fintype.card (TotalSlots 1048575 W 407 q T 2519) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.upB
end
namespace ProximityPrize.SubmissionBinaryLower.upB
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (forced: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem fit_load (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476820<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:((54600-(orderCount k 3:ℤ)/40-((min 16800 (((WF-5242874+4*orderCount k 0+2*orderCount k 1)-428600)/5):ℕ):ℤ))-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476820:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   2256-174*charge (k i)+(if k i=3 then 876 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   2256*(Az.card:ℤ)-174*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at gap
 omega
private theorem gap_le (WF:ℕ) (hi:WF<5872020) (k:I->ℕ) (Az:Finset I)
  (many:1476820<=Az.card) (low:orderCount k 0+orderCount k 1<=304000):
  G_val WF k Az<=1712505:=by
 have term (i:I): (3:ℤ)-(if k i=0 then 4 else 0)-(if k i=1 then 2 else 0)<=charge (k i):=by
  unfold charge
  split_ifs <;> omega
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,uqT] at h
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<=orderCount k j:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq]
 omega
theorem fit_order (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (forced: ∀ i,k i=3->i∈Az) (ord:I->ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 407<=ord i):
  2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):2256+233*charge (k i)+(if k i=3 then 876 else 0) <=
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 407:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az forced] at h
 rw[orderCount,mul_comm 2256 (Az.card:ℤ),mul_comm 876]
 exact h
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v<=94168)
  (hW:W<=sourceWeight (WF-5242874) v profile+407*(WF-(wY-1))):
  W<=4541627588:=by
 change W<=sourceWeight (WF-5242874) v profile+407*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+407*(WF-(wY-1)))
  (many:1476820<=Az.card) (low:orderCount k 0+orderCount k 1<=304000)
  (hord:2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1128:ℤ)*((Az.card:ℤ)-1476820) <=
   408514064:=by
 have hg:=gap_le WF hi k Az many low
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W<=_+407*(WF-1048574) at hW
 omega
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,1556,2061336809,141,88,428157,16026408017,(if q=1 then 18085647674 else 28159148578),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 1128 4147 4541627588 408514064 q
   (12464319*q) (0x2c62ffdaa99c000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
section
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (G_val)
open ubx (linePow)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
theorem uArm {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (charge:uc1.charge f<282504)
  (low:orderCount f.k 0+orderCount f.k 1<=304000+2*orderCount f.k 3):
  ∃ R:Finset I,R⊆udj.regular f /\ R.card=1505000:=by
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k (uo3 f) (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,mul_one] at sumk
 change 2097152=orderCount f.k 0+orderCount f.k 1+orderCount f.k 2+orderCount f.k 3 at sumk
 change (uc1.exceptions f).card+3*orderCount f.k 3<282504 at charge
 have cover:(Finset.univ.filter fun i:I=>f.k i=2)⊆
    udj.regular f ∪ uc1.exceptions f:=by
  intro i hi
  have ki:=(Finset.mem_filter.mp hi).2
  by_cases h:ueK.exceptional f i
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
 have pair:orderCount f.k 2<=(udj.regular f).card+(uc1.exceptions f).card:=
  (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
 exact Finset.exists_subset_card_eq (show 1505000<=(udj.regular f).card by omega)
theorem uBEg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (R:Finset I) (sub:R⊆udj.regular f) (size:R.card=1505000)
  (d:ℕ->ℕ) (s b J T W₀:ℕ) (hs:1<=s) (hT:mixed q f.F<=T) (hJ:2*(d 2+b)<=J+s)
  (excess:
   let H:=mixed q f.F
   let W:=W₀+2*b*1505000
   let m:=fun i:I=>d (f.k i)+(if i∈R then b else 0)
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    1505000*(feeRows (d 2+b) s b J*(T+s*H+1)) +
    Fintype.card (TotalSlots wY (W-f.WF) (s-1) q (T-H) (J-5)) <
   Fintype.card (TotalSlots wY W s q T J) +
    ∑ i,Fintype.card (Seeds (m i-f.k i) (s-1) q (T-H))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=1505000*mixed q f.F /\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*mixed q f.F) /\
   ubm Q wY<=W₀+s*(f.WF-(wY-1)) /\
   (∀ i,resultantOrder (d (f.k i)) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) /\
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0->
    (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
    W₀<(∑ i∈Az,2*d (f.k i))->triEval Q z P=0:=by
 let H:=mixed q f.F
 let W:=W₀+2*b*1505000
 let mark:=fun i:I=>if i∈R then b else 0
 let m:=fun i:I=>d (f.k i)+mark i
 let JB:=W/(wY-1)
 have kreg (r:R):f.k r.val=2:=(Finset.mem_filter.mp (sub r.property)).2.1
 have regF (r:R):evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain r.val)≠0:=
  (Finset.mem_filter.mp (sub r.property)).2.2
 have regDepth (r:R):m r.val=d 2+b:=by simp only[m,mark,kreg,if_pos r.property]
 have hcard:Fintype.card ↥R=1505000:=(Fintype.card_coe R).trans size
 have testSum:(∑ r:R,Fintype.card (ubo.Tests (m r.val) s b J (T+s*H))) =
    1505000*(feeRows (d 2+b) s b J*(T+s*H+1)):=by
  simp only[regDepth,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,hcard,
   ubo.card_tests (d 2+b) s b J (T+s*H) hJ (by omega),feeRows]
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (m r.val) s b J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
   Fintype.card (TotalSlots wY W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw,testSum,add_zero,add_zero]
  exact excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=s) (q:=q) (T:=T) (H:=H) (J:=J) (JB:=JB)
   (by decide) hs hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (fun r:R=>r.val) (Empty.elim:Empty->I) (fun _=>b) Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) surplus
 have resultDegree:=udj.uq4 f.F (source q T u) s J
  (f.degree 0) f.quartic.le total
 have marks (i:I) (hi:mark i≠0):∃ r:R,r.val=i/\b=mark i:=by
  have h:i∈R:=by by_contra hn;exact hi (if_neg hn)
  exact ⟨⟨i,h⟩,rfl,by simp only[mark,if_pos h]⟩
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H)
   (J:=J) (by decide) hs
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (fun r:R=>r.val) (Empty.elim:Empty->I)
   R b f.k m mark (fun _=>b) Empty.elim Empty.elim
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩) (fun i hi=>Or.inl (marks i hi))
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   kreg regF u v proper resultDegree primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 rw[hcard] at ecard
 refine ⟨Q,E,nonzero,degree,ecard,seed,?_,?_,?_⟩
 ·rw[size] at spatial
  unfold W at spatial
  omega
 ·intro i
  have h:=order i
  by_cases hi:i∈R
  ·have ki:=kreg ⟨i,hi⟩
   change f.k i=2 at ki
   simp only[m,mark,if_pos hi,ki,resultantOrder,show (2:ℕ)≠0 by decide,ite_false] at h ⊢
   omega
  ·simpa only[m,mark,if_neg hi,add_zero] using h
 ·intro z hz P Az pd van agree load
  apply root z hz P Az pd van agree
  have term (i:I):(if i∈Az then 2*m i else 2*mark i) =
     (if i∈Az then 2*d (f.k i) else 0)+(if i∈R then 2*b else 0):=by
   unfold m mark
   split_ifs<;>omega
  simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,smul_eq_mul,size]
  unfold W
  omega
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=4147
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=12464319*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+407*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 407 <=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476820<=Az.card->(∀ i,f.k i=3->i∈Az) ->
  ((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428600)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476820:ℕ):ℤ)->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<282504)
  (low:orderCount f.k 0+orderCount f.k 1<=304000)
  (profile:428600+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=12447225*q
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 obtain ⟨R,sub,size⟩:=upB.uArm f charge (by omega)
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have excess:=Low35.u24 q H f.WF hq height lo hl band f.k (uo3 f) profile R size reg
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  upB.uBEg f R sub size depth 407 48 2519 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)) (by decide) hT (by decide) excess
 have hseed:T+407*H<=12464319*q:=by
  calc
   T+407*H<=T+407*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 407 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 ·omega
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans hseed
 ·exact spatial
 ·exact order
 ·intro z hz P Az pd van agree many forced gap
  exact root z hz P Az pd van agree (fit_load f.WF lo hi f.k (uo3 f) Az many forced gap)
end
section
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<282504)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hl:5242874<=f.WF) (hu:f.WF<5872020)
  (low:orderCount f.k 0+orderCount f.k 1<=304000)
  (profile:428600+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428600)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476820:ℕ):ℤ)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=94168:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<282504 at charge
   omega
  have cap:=uo3 f
  obtain ⟨Q,E,cert⟩:=capture hq f lo hi hl hu height charge low profile
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1128:ℤ)*((Az z).card-(A:ℤ))<=408514064:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (many z hz) low (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q (S\E) P Az (0x2c62ffdaa99c000*q):=
   .lineOrder Q 1128 4147 (12464319*q) 4541627588 408514064 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van (fun z hz=>defBound z (back z hz))
  have good:=ticket.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>bad z (back z hz))
  have total:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have exc:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end
end
end ProximityPrize.SubmissionBinaryLower.upB
end
section
section ProofsRootBudget67
section UnitQSquare60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr
open Polynomial ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1550000
local notation "K" => BinaryIRSProfile.Field
attribute [local irreducible] Ndom
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace udK
variable (s:f.udK)
theorem pay60 (z:K) (D:K[X]) (du:∀i,s.D∣D*(f.H*s.U i)):
 s.D∣D*f.H^2*s.wz z:=by
 have w (i:Fin 2):s.D∣D*f.H^2*s.W i:=by
  obtain ⟨u,ue⟩:=du i
  rw[s.ui] at ue
  refine ⟨u*s.u i+D*f.H^2*s.v i-D*f.H*(f.recv i)^2*s.u i,?_⟩
  rw[W]
  linear_combination s.u i*ue
 unfold wz part
 rw[mul_add,mul_left_comm _ (zc47 q z^2)]
 exact dvd_add (w 0) (dvd_mul_of_dvd_right (w 1) _)
theorem cut60 {H l G e B m d:K[X]} (sq:Squarefree H) (hl:H*l=Ndom)
 (h:d∣B*m^4*H^2) (g:d∣G^4*m^4):
 d∣B*m^4*(G^4+Ndom*e^4)^2:=by
 let c:=gcd H (G^4)
 have hc:c∣H:=gcd_dvd_left _ _
 have cs:=Squarefree.squarefree_of_dvd hc sq
 have cg:c∣G:=(cs.dvd_pow_iff_dvd (by decide:4≠0)).mp (gcd_dvd_right _ _)
 have cy:c∣G^4+Ndom*e^4:=
  dvd_add (cg.trans (dvd_pow_self _ (by decide:4≠0)))
   (dvd_mul_of_dvd_left (hc.trans ⟨l,hl.symm⟩) _)
 have g':d∣B*m^4*G^4:=g.trans ⟨B,by ring⟩
 have b:d∣B*m^4*gcd (H^2) (G^4):=(dvd_gcd h g').trans (gcd_mul_left' _ _ _).dvd
 exact b.trans (mul_dvd_mul_left _
   (gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd cy 2)))
end udK
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr
end UnitQSquare60
section UnitRootBudget67
namespace ProximityPrize.SubmissionBinaryLower.uAok
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {F : Type*} [Field F]
private theorem ord_pow (x:F) {p:F[X]} (hp:p≠0) (n:ℕ) :
    rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,Nat.succ_mul]
private theorem ord_mul (x:F) {p q:F[X]} (hp:p≠0) (hq:q≠0) :
    rootMultiplicity x (p*q)=rootMultiplicity x p+rootMultiplicity x q:=
 rootMultiplicity_mul (mul_ne_zero hp hq)
private theorem uDJy {T H D u v a b W:F[X]}
 (wu:W=H*u^2+T^2*v)
 (loc:T^2∣a*v+b*u)
 (line:T^2∣D*H^3*u) :
 T^2∣D*H^2*W /\ T^4∣D^2*H^6*a*W:=by
 have cut:T^2∣D*H^3*a*v:=by
  have hh:=dvd_mul_of_dvd_right loc (D*H^3)
  have hv:=dvd_mul_of_dvd_left line b
  convert dvd_sub hh hv using 1
  ring
 constructor
 ·rw[wu,mul_add]
  apply dvd_add
  ·convert dvd_mul_of_dvd_left line u using 1
   ring
  ·exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 ·rw[wu,mul_add]
  apply dvd_add
  ·have h:=dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd line 2) (a*H)
   rw[<-pow_mul] at h
   convert h using 1 <;> ring
  ·have h:=dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (T^2)) cut) (D*H^3)
   rw[<-pow_add] at h
   convert h using 1 <;> ring
private theorem simple_row (x:F) {T H u v a b W:F[X]} (tn:T≠0) (hn:H≠0) (wn:W≠0)
 (an:a≠0) (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u)
 (h:rootMultiplicity x H=1) (n:ℕ)
 (ht:rootMultiplicity x T=2*n) (hw:rootMultiplicity x W<=4*n) :
 2*n<=rootMultiplicity x a \/ rootMultiplicity x W<4*n:=by
 by_cases low:rootMultiplicity x W<4*n
 ·exact Or.inr low
 left
 have tq:(Polynomial.X-Polynomial.C x)^(4*n)∣T^2:=by
  apply (le_rootMultiplicity_iff (pow_ne_zero 2 tn)).mp
  rw[ord_pow x tn,ht];omega
 have q:(Polynomial.X-Polynomial.C x)^(4*n)∣H*u^2:=by
  have k:(Polynomial.X-Polynomial.C x)^(4*n)∣W:=(le_rootMultiplicity_iff wn).mp (by omega)
  rw[wu] at k
  exact (dvd_add_left (dvd_mul_of_dvd_left tq v)).mp k
 have up:(Polynomial.X-Polynomial.C x)^(2*n)∣u:=by
  by_cases un:u=0
  ·simp[un]
  have z:=(le_rootMultiplicity_iff (mul_ne_zero hn (pow_ne_zero 2 un))).mpr q
  rw[ord_mul x hn (pow_ne_zero 2 un),h,ord_pow x un] at z
  exact (le_rootMultiplicity_iff un).mp (by omega)
 have vx:¬ (Polynomial.X-Polynomial.C x)∣v:=by
  intro d
  have hd:(Polynomial.X-Polynomial.C x)^(4*n+1)∣W:=by
   rw[wu,pow_succ]
   apply dvd_add
   ·have hu:=pow_dvd_pow_of_dvd up 2
    rw[<-pow_mul,show 2*n*2=4*n by omega] at hu
    have hd:(Polynomial.X-Polynomial.C x)∣H:=by
     simpa only[pow_one] using (le_rootMultiplicity_iff hn (a:=x) (n:=1)).mp h.ge
    rw[mul_comm H]
    exact mul_dvd_mul hu hd
   ·exact mul_dvd_mul tq d
  have:=(le_rootMultiplicity_iff wn).mpr hd
  omega
 have av:(Polynomial.X-Polynomial.C x)^(2*n)∣a*v:=by
  have div:=(pow_dvd_pow (Polynomial.X-Polynomial.C x) (show 2*n<=4*n by omega)).trans (tq.trans loc)
  exact (dvd_add_left (dvd_mul_of_dvd_right up b)).mp div
 by_cases vz:v=0
 ·exact False.elim (vx (by rw[vz];exact dvd_zero _))
 have low:=(le_rootMultiplicity_iff (mul_ne_zero an vz)).mpr av
 rw[ord_mul x an vz] at low
 have h0:¬1<=rootMultiplicity x v:=by
  intro h1
  exact vx (by simpa only[pow_one] using (le_rootMultiplicity_iff vz).mp h1)
 omega
private theorem uCTb (x:F) {T H D u v a b W M y0 G l e N B:F[X]}
 (tn:T≠0) (hn:H≠0) (dn:D≠0) (an:a≠0) (wn:W≠0)
 (mn:M≠0) (yn:y0≠0) (gn:G≠0) (ln:l≠0)
 (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u) (line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4) (nd:H*l=N) (ye:y0=G^4+N*e^4) (gd:T∣(G*M)^2)
 (low:rootMultiplicity x H+rootMultiplicity x l<=1)
 (aa:rootMultiplicity x a<=rootMultiplicity x B+1):
 4*rootMultiplicity x T<=2*rootMultiplicity x D+6*rootMultiplicity x M+
    2*rootMultiplicity x B+8*rootMultiplicity x y0:=by
 have eq0:=congrArg (rootMultiplicity x) eq
 rw[ord_mul x ln wn,ord_mul x yn (pow_ne_zero 4 mn),ord_pow x mn] at eq0
 obtain ⟨large,full⟩:=uDJy wu loc line
 have bd:=rootMultiplicity_le_rootMultiplicity_of_dvd
   (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an) wn) full x
 rw[ord_pow x tn,ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an) wn,
    ord_mul x (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an,
    ord_mul x (pow_ne_zero 2 dn) (pow_ne_zero 6 hn),ord_pow x dn,ord_pow x hn] at bd
 by_cases hit:rootMultiplicity x y0=0
 ·by_cases ht:rootMultiplicity x H=0
  ·have f0:=rootMultiplicity_le_rootMultiplicity_of_dvd
     (mul_ne_zero (mul_ne_zero dn (pow_ne_zero 2 hn)) wn) large x
   rw[ord_pow x tn,ord_mul x (mul_ne_zero dn (pow_ne_zero 2 hn)) wn,
     ord_mul x dn (pow_ne_zero 2 hn),ord_pow x hn] at f0
   omega
  have hh:rootMultiplicity x H=1:=by omega
  have zero:rootMultiplicity x G=0:=by
   by_contra gp
   have hx:(Polynomial.X-Polynomial.C x)∣H:=by
    simpa only[pow_one] using (le_rootMultiplicity_iff hn (a:=x) (n:=1)).mp hh.ge
   have gx:(Polynomial.X-Polynomial.C x)∣G:=by
    simpa only[pow_one] using (le_rootMultiplicity_iff gn (a:=x) (n:=1)).mp (by omega)
   have dy:(Polynomial.X-Polynomial.C x)^1∣y0:=by
    rw[pow_one,ye,<-nd]
    exact dvd_add (gx.trans (dvd_pow_self _ (by decide:4≠0)))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _)
   have:=(le_rootMultiplicity_iff yn).mpr dy
   omega
  have tg:=rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero 2 (mul_ne_zero gn mn)) gd x
  rw[ord_pow x (mul_ne_zero gn mn),ord_mul x gn mn,zero] at tg
  by_cases big:4<=rootMultiplicity x M
  ·omega
  by_cases top:rootMultiplicity x T=2*rootMultiplicity x M
  ·have adv:=simple_row x tn hn wn an wu loc hh _ top (by omega)
   omega
  omega
 omega
private theorem uCWj (x:F) {T H D u v a b W M y0 G l e N B:F[X]}
 (tn:T≠0) (hn:H≠0) (dn:D≠0) (an:a≠0) (wn:W≠0)
 (mn:M≠0) (yn:y0≠0) (gn:G≠0) (ln:l≠0) (bn:B≠0)
 (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u) (line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4) (nd:H*l=N) (ye:y0=G^4+N*e^4) (gd:T∣(G*M)^2)
 (unit:IsUnit N.derivative) (comb:∃ R S:F[X],B=a*R+a.derivative*S):
 rootMultiplicity x (T^4)<=rootMultiplicity x (D^2*M^6*B^2*y0^8):=by
 have low:rootMultiplicity x H+rootMultiplicity x l<=1:=by
  rw[<-ord_mul x hn ln,nd]
  by_contra ng
  have nn:N≠0:=by rw[<-nd];exact mul_ne_zero hn ln
  have h:(Polynomial.X-Polynomial.C x)^2∣N:=(le_rootMultiplicity_iff nn).mp (by omega)
  have dp:(Polynomial.X-Polynomial.C x)∣N.derivative:=by
   simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  exact (prime_X_sub_C x).not_unit (isUnit_of_dvd_unit dp unit)
 have aa:rootMultiplicity x a<=rootMultiplicity x B+1:=by
  have pa:=pow_rootMultiplicity_dvd a x
  have pb:(Polynomial.X-Polynomial.C x)^(rootMultiplicity x a-1)∣B:=by
   obtain ⟨R,S,ab⟩:=comb
   rw[ab]
   exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans pa) _)
      (dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd pa) _)
  have:=(le_rootMultiplicity_iff bn).mpr pb
  omega
 have h0:=uCTb x tn hn dn an wn mn yn gn ln wu loc line eq nd ye gd low aa
 rw[ord_pow x tn,ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn))
    (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn),ord_mul x (mul_ne_zero (pow_ne_zero 2 dn)
    (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn),ord_mul x (pow_ne_zero 2 dn) (pow_ne_zero 6 mn),
    ord_pow x dn,ord_pow x mn,ord_pow x bn,ord_pow x yn]
 exact h0
theorem degree {T H D u v a b W M y0 G l e N:F[X]}
 (tn:T≠0) (hn:H≠0) (dn:D≠0) (an:a≠0)
 (mn:M≠0) (yn:y0≠0) (gn:G≠0) (ln:l≠0)
 (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u) (line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4) (nd:H*l=N) (ye:y0=G^4+N*e^4) (gd:T∣(G*M)^2)
 (unit:IsUnit N.derivative):
 4*T.natDegree<=2*D.natDegree+6*M.natDegree+
   2*(EuclideanDomain.gcd a a.derivative).natDegree+8*y0.natDegree:=by
 let B:=EuclideanDomain.gcd a a.derivative
 have bn:B≠0:=ne_zero_of_dvd_ne_zero an (EuclideanDomain.gcd_dvd_left _ _)
 have wn:W≠0:=by
  intro h
  rw[h,mul_zero] at eq
  exact mul_ne_zero yn (pow_ne_zero 4 mn) eq.symm
 let ι:=algebraMap F (AlgebraicClosure F)
 have d:T^4∣D^2*M^6*B^2*y0^8:=by
  apply (Polynomial.map_dvd_map' ι).mp
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero (f:=ι) (pow_ne_zero 4 tn))
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots]
  simp only[Polynomial.map_mul,Polynomial.map_pow]
  apply uCWj x (map_ne_zero (f:=ι) tn) (map_ne_zero (f:=ι) hn) (map_ne_zero (f:=ι) dn)
    (map_ne_zero (f:=ι) an) (map_ne_zero (f:=ι) wn) (map_ne_zero (f:=ι) mn) (map_ne_zero (f:=ι) yn)
    (map_ne_zero (f:=ι) gn) (map_ne_zero (f:=ι) ln) (map_ne_zero (f:=ι) bn)
    (u:=u.map ι) (v:=v.map ι) (b:=b.map ι) (N:=N.map ι) (e:=e.map ι)
  ·simp only[wu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  ·simpa only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr loc
  ·simpa only[Polynomial.map_mul,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr line
  ·rw[<-Polynomial.map_mul,eq,Polynomial.map_mul,Polynomial.map_pow]
  ·rw[<-Polynomial.map_mul,nd]
  ·simp only[ye,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  ·simpa only[Polynomial.map_mul,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr gd
  ·rw[derivative_map]
   exact unit.map (mapRingHom ι)
  ·refine ⟨(EuclideanDomain.gcdA a a.derivative).map ι,(EuclideanDomain.gcdB a a.derivative).map ι,?_⟩
   unfold B
   rw[EuclideanDomain.gcd_eq_gcd_ab,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,derivative_map]
 have bnd:=natDegree_le_of_dvd d (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn)
  (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn))
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn))
     (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn),
    natDegree_mul (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn),
    natDegree_mul (pow_ne_zero 2 dn) (pow_ne_zero 6 mn)] at bnd
 simpa only[natDegree_pow] using bnd
end
end ProximityPrize.SubmissionBinaryLower.uAok
end UnitRootBudget67
end ProofsRootBudget67
section ProofsGroupOfFourthShiftRatio47
section UnitGroupOfFourthVDeg47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
section
noncomputable def χ:K[X]:=det (V47.sq a.p) a.d
noncomputable def Δ:K[X]:=a.g^3*a.χ
noncomputable def T:K[X]:=a.g^2*a.χ
noncomputable def F:Vec:=fun j => det (V47.sq a.p) (col a.M j)
theorem χn:a.χ≠0:=a.nz
theorem tn:a.T≠0:=mul_ne_zero (pow_ne_zero _ a.gn) a.χn
theorem χd:a.χ.natDegree<=2*ht a.p+ht a.d:=by
 have d:=det_deg (V47.sq a.p) a.d
 rw[ht_sq] at d
 exact d
theorem xjet (j:Bool) :
  ∃ r:K[X],a.F j=a.e*a.p j*a.B^2+f.H*a.g*a.χ*(msg47 f j)^2+f.H^3*r:=by
 obtain ⟨l,h⟩:=a.jet false j
 obtain ⟨r,k⟩:=a.jet true j
 refine ⟨a.p true^2*l+a.p false^2*r,?_⟩
 unfold F B χ det col V47.sq M
 rw[add_pow_char _ _ 2]
 linear_combination a.p true^2*h+a.p false^2*k -
  (a.p true^2*(a.e*a.p j*(msg47 f false)^4+f.H*(a.g*a.d false)*(msg47 f j)^2)
  +a.p false^2*(a.e*a.p j*(msg47 f true)^4+f.H*(a.g*a.d true)*(msg47 f j)^2))*CharTwo.two_eq_zero (R:=K[X])
structure Project (l:a.Link) where
 A:Vec
 zz:Vec
 high:∀j,f.H*A j=a.g^2*a.F j+a.e*a.p j*l.L^2
 low:∀j,A j=a.Δ*(msg47 f j)^2+f.H^2*zz j
 z:∀j,∃ v:K[X],zz j=a.g^2*v+f.H*a.e*a.p j*l.err^2
namespace Link
variable {a} (l:a.Link)
theorem project:Nonempty (a.Project l):=by
 choose v hv using a.xjet
 let zz:Vec:=fun j => a.g^2*v j+f.H*a.e*a.p j*l.err^2
 let A:Vec:=fun j => a.Δ*(msg47 f j)^2+f.H^2*zz j
 refine ⟨A,zz,?_,fun _ => rfl,fun j => ⟨v j,rfl⟩⟩
 intro j
 unfold A zz Δ
 rw[hv j,l.low,add_pow_char _ _ 2]
 linear_combination -a.g^2*a.e*a.p j*a.B^2*CharTwo.two_eq_zero (R:=K[X])
end Link
end
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
section
theorem crossed:det a.p b.A=a.T*l.L:=by
 apply mul_left_cancel₀ f.hn
 have x:=b.high false
 have y:=b.high true
 have h:=l.rel false
 have k:=l.rel true
 unfold F col det V47.sq at x y
 unfold O det at h k
 unfold det T χ det V47.sq
 linear_combination a.p true*x+a.p false*y+a.g^2*a.p true^2*h+a.g^2*a.p false^2*k
  + a.e*a.p false*a.p true*l.L^2*CharTwo.two_eq_zero (R:=K[X])
noncomputable def err:Mat:=fun i j =>
  a.Δ^2*a.M i j+a.e*a.p j*(b.A i)^2+f.H*a.g*a.d i*a.Δ*b.A j
theorem row_zero (i:Bool):det a.p (b.err i)=0:=by
 have h:=l.rel i
 have k:=b.crossed
 unfold det T at k
 unfold O det at h
 unfold det err Δ
 linear_combination (a.g^3*a.χ)^2*h+f.H*a.g*a.d i*(a.g^3*a.χ)*k +
  (a.p true*a.e*a.p false*b.A i^2+f.H*a.d i*l.L*(a.g^3*a.χ)^2)*CharTwo.two_eq_zero (R:=K[X])
theorem col_zero (j:Bool):det (V47.sq a.p) (col b.err j)=0:=by
 have s:=congrArg (fun x:K[X] => x^2) b.crossed
 have h:=b.high j
 unfold det T at s
 rw[add_pow_char _ _ 2] at s
 unfold F det V47.sq col at h
 change _=_
 unfold det V47.sq col err Δ
 have t:a.p true^2*a.d false+a.p false^2*a.d true=a.χ:=rfl
 linear_combination-(a.g^2*a.χ)^2*h+a.e*a.p j*s+ f.H*a.g^4*a.χ*b.A j*t+
  f.H*(a.g^2*a.χ)^2*b.A j*CharTwo.two_eq_zero (R:=K[X])
theorem extend (i j:Bool) :
  ∃v:K[X],b.err i j=f.H^3*(a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j):=by
 obtain ⟨v,h⟩:=a.jet i j
 refine ⟨v,?_⟩
 unfold err M
 rw[b.low,b.low,add_pow_char _ _ 2]
 linear_combination a.Δ^2*h
end
section
theorem weave:∃ w:K[X],∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w:=by
 have single (i:Bool):∃r:K[X],∀j,b.err i j=f.H^3*a.p j*r:=by
  obtain ⟨k,hk⟩:=a.pp.factor (b.row_zero i)
  have div:f.H^3∣k:=by
   apply a.pp.remove
   intro j
   rw[<-hk]
   obtain ⟨z,r⟩:=b.extend i j
   rw[r]
   exact dvd_mul_right _ _
  obtain ⟨r,hr⟩:=div
  exact ⟨r,fun j => by rw[hk,hr];ring⟩
 choose v h using single
 obtain ⟨j,hj,_⟩:=a.pp.live
 have con:det (V47.sq a.p) v=0:=by
  have r:=b.col_zero j
  unfold det col at r
  rw[h,h] at r
  unfold det
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 f.hn) hj)
  linear_combination r
 obtain ⟨w,hw⟩:=a.pp.squared.factor con
 refine ⟨w,fun i j => ?_⟩
 rw[h,hw];unfold V47.sq;ring
theorem entry {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (i j:Bool) :
  ∃v:K[X],a.p j*(a.p i)^2*w=a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j:=by
 obtain ⟨v,h⟩:=b.extend i j
 refine ⟨v,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 3 f.hn)
 rw[<-h,e];ring
theorem nonzero (hs:100000000<= S.card) {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2):w≠0:=by
 intro z
 choose n hn using s
 apply a.root_out hs n a.T a.tn
 intro i j
 rw[show (n i)^4=((n i)^2)^2 by ring,<- hn,<- hn]
 have h:=e i j
 rw[z,mul_zero] at h
 unfold err Δ at h
 unfold T
 linear_combination (a.g*a.χ)^2*h
end
section
theorem costL {c:ℕ} (cc:∀ i j,(a.M i j).natDegree <= c) :
  l.L.natDegree+f.H.natDegree+ht a.d<= c+ht a.p\/l.L.natDegree=0:=by
 by_cases n:l.L=0
 ·exact Or.inr (by rw[n,natDegree_zero])
 obtain ⟨i,ni,hi⟩:=a.dd.live
 have u:(a.O i).natDegree<= ht a.p+c :=
  (det_deg _ _).trans (Nat.add_le_add_left (le_ht (cc i)) _)
 rw[l.rel,natDegree_mul (mul_ne_zero f.hn ni) n,natDegree_mul f.hn ni,hi] at u
 left;omega
theorem costA {c:ℕ} (cc:∀ i j,(a.M i j).natDegree <= c) :
  ht b.A+f.H.natDegree<= max (2*a.g.natDegree+2*ht a.p+c)
   (a.e.natDegree+ht a.p+2*l.L.natDegree)\/ht b.A=0:=by
 obtain ⟨j,hj⟩:=ach b.A
 by_cases n:b.A j=0
 ·exact Or.inr (by rw[<-hj,n,natDegree_zero])
 left
 rw[<-hj,add_comm,<-natDegree_mul f.hn n,b.high]
 apply (natDegree_add_le _ _).trans
 apply max_le_max
 ·have u:=det_deg (V47.sq a.p) (col a.M j)
  rw[ht_sq] at u
  have hc:ht (col a.M j)<= c:=le_ht (fun i => cc i j)
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  unfold F
  omega
 ·apply natDegree_mul_le.trans
  rw[natDegree_pow]
  exact Nat.add_le_add_right (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _
theorem costW {c:ℕ} (cc:∀ i j,(a.M i j).natDegree <= c)
  {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn:w≠0) :
  w.natDegree+3*f.H.natDegree+3*ht a.p <=
  max (max (6*a.g.natDegree+2*a.χ.natDegree+c) (a.e.natDegree+ht a.p+2*ht b.A))
   (f.H.natDegree+4*a.g.natDegree+ht a.d+a.χ.natDegree+ht b.A):=by
 obtain ⟨i,ni,hi⟩:=a.pp.live
 have x:w.natDegree+3*f.H.natDegree+3*ht a.p=(b.err i i).natDegree:=by
  have nf:=pow_ne_zero 3 f.hn
  have np:=mul_ne_zero nf ni
  rw[e,natDegree_mul (mul_ne_zero np (pow_ne_zero 2 ni)) wn,natDegree_mul np
   (pow_ne_zero _ ni),natDegree_mul nf ni,natDegree_pow,natDegree_pow,hi]
  omega
 have h:a.Δ.natDegree<=3*a.g.natDegree+a.χ.natDegree:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
 rw[x,err]
 apply (natDegree_add_le _ _).trans
 apply max_le_max
 ·apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have:=cc i i
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have u:=natDegree_mul_le (p:=a.e) (q:=a.p i)
   have:=at_le b.A i
   omega
 ·have u:=(natDegree_mul_le (p:=f.H*a.g*a.d i*a.Δ) (q:=b.A i))
  have v:=natDegree_mul_le (p:=f.H*a.g*a.d i) (q:=a.Δ)
  have t:=natDegree_mul_le (p:=f.H*a.g) (q:=a.d i)
  have r:=natDegree_mul_le (p:=f.H) (q:=a.g)
  have:=at_le b.A i
  have:=at_le a.d i
  omega
end
section
theorem sqA (sm:3*(a.g.natDegree+ht a.d)+4*ht a.p+2468255<=2*f.H.natDegree)
  (joint:a.e.natDegree+5*ht a.p+5307617<=3*f.H.natDegree) (i:Bool) :
  ∃n:K[X],a.g*a.χ*b.A i=n^2:=by
 apply (uiP _).mp
 have dv:f.H^2∣(a.g*a.χ*b.A i).derivative:=by
  have e:a.g*a.χ*b.A i=(a.T*msg47 f i)^2+f.H^2*(a.g*a.χ*b.zz i):=by
   rw[b.low];unfold T Δ;ring
  rw[e,derivative_add,uc9,zero_add,derivative_mul,uc9,
   zero_mul,zero_add]
  exact dvd_mul_right _ _
 by_contra n
 have e:=natDegree_le_of_dvd dv n
 have v:=natDegree_derivative_le (a.g*a.χ*b.A i)
 have g:=natDegree_mul_le (p:=a.g*a.χ) (q:=b.A i)
 have m:=natDegree_mul_le (p:=a.g) (q:=a.χ)
 rw[natDegree_pow] at e
 have:=a.χd
 have:=a.dg
 have:=a.pe
 have:=at_le b.A i
 have:=b.costA a.cf
 have:=l.ld
 have:=f.hd
 lia
end
section
private theorem uDHN {p:Vec} (cp:prim p)
  (fl:∀i,(p i).derivative=0) (R U:K[X])
  (dv:∀i,∃m:K[X],R∣(p i)^2*U+m^4) :
  ∃y:K[X],R∣U+y^4:=by
 obtain ⟨s,t,e⟩:=cp
 obtain ⟨x,hx⟩:=(uiP _).mp (fl false)
 obtain ⟨z,hz⟩:=(uiP _).mp (fl true)
 obtain ⟨m,dm⟩:=dv false
 obtain ⟨n,dn⟩:=dv true
 have ep:(s*x)^4*(p false)^2+(t*z)^4*(p true)^2=1:=by
  have e4:=congrArg (fun v:K[X] => v^4) e
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow,hx,hz] at e4
  rw[hx,hz]
  linear_combination e4
 refine ⟨s*x*m+t*z*n,?_⟩
 have k:=dvd_add (dvd_mul_of_dvd_right dm ((s*x)^4)) (dvd_mul_of_dvd_right dn ((t*z)^4))
 convert k using 1
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 linear_combination -U*ep
theorem fourth_div (fl:∀ i,(a.p i).derivative=0)
  {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (u:K[X]) (hl:f.H*u=Ndom) :
  ∃y:K[X],a.g^6*a.e^3*u^4*a.χ^3*f.H^3*EuclideanDomain.gcd a.g f.H∣Ndom^3*((a.g*a.χ)^2*a.e^3*u*w)+y^4:=by
 apply uDHN a.pp fl
 intro i
 have sqz:(a.g*a.χ*b.zz i).derivative=0:=by
  obtain ⟨n,qn⟩:=s i
  rw[b.low,mul_add,show a.g*a.χ*(a.Δ*msg47 f i^2)=(a.T*msg47 f i)^2 by unfold Δ T;ring,
   show a.g*a.χ*(f.H^2*b.zz i)=f.H^2*(a.g*a.χ*b.zz i) by ring] at qn
  have m:=congrArg derivative qn
  rw[derivative_add,uc9,derivative_mul,uc9,uc9,zero_mul,
    zero_add,zero_add] at m
  exact (mul_eq_zero.mp m).resolve_left (pow_ne_zero 2 f.hn)
 obtain ⟨n,dn⟩:=(uiP _).mp sqz
 refine ⟨f.H*a.e*u*n,?_⟩
 apply a.pp.remove
 intro j
 obtain ⟨v,t⟩:=b.entry e i j
 unfold Δ at t
 have dg:=EuclideanDomain.gcd_dvd_left a.g f.H
 have dh:=EuclideanDomain.gcd_dvd_right a.g f.H
 have dg2:=dvd_pow dg (by decide: (2:ℕ)≠0)
 have dz:EuclideanDomain.gcd a.g f.H ∣ b.zz j:=by
  obtain ⟨v',hv'⟩:=b.z j
  rw[hv']
  exact dvd_add (dvd_mul_of_dvd_left dg2 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dh _) _) _)
 have de:=dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dg2 a.χ) v) (dvd_mul_of_dvd_right dz (a.d i))
 obtain ⟨r,hr⟩:=de
 refine ⟨r,?_⟩
 rw[mul_assoc _ (EuclideanDomain.gcd _ _) r,<-hr]
 rw[<-hl,show (f.H*a.e*u*n)^4=(f.H*a.e*u)^4*(n^2)^2 by ring,<-dn]
 linear_combination (a.g*a.χ)^2*a.e^3*u^4*f.H^3*t+
  a.p j*(f.H*a.e*u)^4*(a.g*a.χ*b.zz i)^2*CharTwo.two_eq_zero (R:=K[X])
end
end Project
end Duo47
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
private theorem alive (x:L₀) :
  ∃i,a.p i≠0/\v4 ι₀ x (a.p i)=0:=by
 have some:∃i,((a.p i).map ι₀).eval x≠0:=by
  by_contra! h
  obtain ⟨u,v,e⟩:=a.pp
  have d:=congrArg (fun t:K[X] => (t.map ι₀).eval x) e
  simp[h] at d
 obtain ⟨i,h⟩:=some
 refine ⟨i,?_,vunit ι₀ x h⟩
 intro hi
 simp[hi] at h
namespace Project
variable {a} {l:a.Link} (b:a.Project l) {w:K[X]}
private theorem paid_entry (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀) (m:ℤ) (sm:m<=1)
  (gg:At4 ι₀ x a.g 1) (hh:At4 ι₀ x f.H m) (zz:∀i,At4 ι₀ x (b.zz i) 1) :
  m+2<=v4 ι₀ x w:=by
 obtain ⟨i,pn,pu⟩:=a.alive x
 obtain ⟨v,hv⟩:=b.entry e i i
 have d:At4 ι₀ x a.Δ 3 :=
  ((gg.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) (m+2):=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact (((hh.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
    ((zz i).pow 2)).weaken (by omega)
  ·exact (((gg.mul (a40 ι₀ x (a.d i))).mul d).mul (zz i)).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simpa using o
theorem uAW0 (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀)
  (ge:0<v4 ι₀ x a.g) (he:0<v4 ι₀ x f.H) (ee:0<v4 ι₀ x a.e):
  6<=v4 ι₀ x w:=by
 have gg:At4 ι₀ x a.g 1:=fun _=>ge
 have hh:At4 ι₀ x f.H 1:=fun _=>he
 have ev:At4 ι₀ x a.e 1:=fun _=>ee
 have zz (i:Bool):At4 ι₀ x (b.zz i) 2:=by
  obtain ⟨v,hv⟩:=b.z i
  rw[hv]
  refine At4.add ?_ ?_
  ·exact ((gg.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact (((hh.mul ev).mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x (l.err^2))).weaken (by omega)
 obtain ⟨i,pn,pu⟩:=a.alive x
 obtain ⟨v,hv⟩:=b.entry e i i
 have d:At4 ι₀ x a.Δ 3 :=
  ((gg.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) 6:=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact (((hh.mul ev).mul (a40 ι₀ x (a.p i))).mul
    ((zz i).pow 2)).weaken (by omega)
  ·exact (((gg.mul (a40 ι₀ x (a.d i))).mul d).mul (zz i)).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simpa using o
theorem shared (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀) (gg:0< rootMultiplicity x (a.g.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)) :
  3<= rootMultiplicity x (w.map ι₀):=by
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x f.H 1:=by intro nz;unfold v4 mult;omega
 have z (i:Bool):At4 ι₀ x (b.zz i) 1:=by
  obtain ⟨v,hv⟩:=b.z i
  rw[hv]
  refine At4.add ?_ ?_
  ·exact ((g.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact (((h.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
    (a40 ι₀ x (l.err^2))).weaken (by omega)
 have pay:=b.paid_entry e wn x 1 (by decide) g h z
 unfold v4 mult at pay
 omega
theorem sharedC (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀) (gg:0< rootMultiplicity x (a.χ.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)\/0< rootMultiplicity x (a.e.map ι₀)) :
  1<= rootMultiplicity x (w.map ι₀):=by
 obtain ⟨i,pn,pu⟩:=a.alive x
 obtain ⟨v,hv⟩:=b.entry e i i
 have g:At4 ι₀ x a.χ 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x (f.H*a.e) 1:=by
  intro nz
  rw[vmul ι₀ x f.hn a.en]
  unfold v4 mult
  omega
 have d:At4 ι₀ x a.Δ 1:=((a40 ι₀ x (a.g^3)).mul g).weaken (by omega)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) 1:=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact ((h.mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x ((b.zz i)^2))).weaken (by omega)
  ·exact (((a40 ι₀ x (a.g*a.d i)).mul d).mul (a40 ι₀ x (b.zz i))).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simp only[zero_mul,add_zero,zero_add,mul_zero] at o
 unfold v4 mult at o
 omega
theorem uDK6 (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀) (gg:0< rootMultiplicity x (a.g.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)\/0< rootMultiplicity x (a.e.map ι₀)) :
  1<= rootMultiplicity x (w.map ι₀):=by
 obtain ⟨i,pn,pu⟩:=a.alive x
 obtain ⟨v,hv⟩:=b.entry e i i
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x (f.H*a.e) 1:=by
  intro nz
  rw[vmul ι₀ x f.hn a.en]
  unfold v4 mult
  omega
 have d:At4 ι₀ x a.Δ 1:=((g.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) 1:=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact ((h.mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x ((b.zz i)^2))).weaken (by omega)
  ·exact (((a40 ι₀ x (a.g*a.d i)).mul d).mul (a40 ι₀ x (b.zz i))).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simp only[zero_mul,add_zero,zero_add,mul_zero] at o
 unfold v4 mult at o
 omega
theorem odd (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2) (wn:w≠0)
  (x:L₀) (gg:rootMultiplicity x (a.g.map ι₀)%2=1)
  (cc:rootMultiplicity x (a.χ.map ι₀)=0) :
  2<= rootMultiplicity x (w.map ι₀):=by
 by_cases hh:0< rootMultiplicity x (f.H.map ι₀)
 ·exact le_trans (by decide:2<=3) (b.shared e wn x (by omega) hh)
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have d:At4 ι₀ x a.Δ 3 :=
  ((g.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have hv:v4 ι₀ x f.H=0:=by unfold v4 mult;omega
 have z (i:Bool):At4 ι₀ x (b.zz i) 1:=by
  have aa:At4 ι₀ x (b.A i) 1:=by
   intro an
   obtain ⟨n,en⟩:=s i
   have nn:n≠0:=by
    intro h
    exact (mul_ne_zero (mul_ne_zero a.gn a.χn) an) (en.trans (by simp[h]))
   have va:=congrArg (v4 ι₀ x) en
   rw[vmul ι₀ x (mul_ne_zero a.gn a.χn) an,vmul ι₀ x a.gn a.χn,vpow ι₀ x nn] at va
   unfold v4 mult at va ⊢
   omega
  have bzz:At4 ι₀ x (f.H^2*b.zz i) 1:=by
   have showz:f.H^2*b.zz i=b.A i+a.Δ*(msg47 f i)^2:=by
    rw[b.low]
    linear_combination -(a.Δ*(msg47 f i)^2)*CharTwo.two_eq_zero (R:=K[X])
   rw[showz]
   exact aa.add ((d.mul (a40 ι₀ x ((msg47 f i)^2))).weaken (by omega))
  intro zn
  have order:=bzz (mul_ne_zero (pow_ne_zero 2 f.hn) zn)
  rw[vmul ι₀ x (pow_ne_zero _ f.hn) zn,vpow ι₀ x f.hn,hv] at order
  simpa using order
 have pay:=b.paid_entry e wn x 0 (by decide) g (a40 ι₀ x f.H) z
 unfold v4 mult at pay
 omega
end Project
end Duo47
end ubr
end
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
theorem uAcp (κ M P:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative) :
  M*L κ (M^3*P)+M.derivative*(M^3*P).derivative=M^4*L κ P:=by
 rw[show M^3=M^2*M by ring]
 unfold L
 simp only[unR,ulk,mh,derivative_mul,uc9,zero_mul,zero_add]
 linear_combination (M^2*M.derivative^2*P+M^3*M.derivative*P.derivative +
   κ*M^3*M.derivative*P)*CharTwo.two_eq_zero (R:=K[X])
theorem cubic_flat (κ M P t V e n:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative)
  (h:M^3*P=n^4+t^2*e^4*V) :
  M^4*L κ P=M*L κ (t^2*e^4*V)+M.derivative*(t^2*e^4*V).derivative:=by
 rw[<-uAcp κ M P mh,h,L,map_add,uku,derivative_add,ufG,
   zero_add,zero_add]
 rfl
theorem delta_row (κ M e h t v:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative) :
  L κ (M*h^4+t^2*(e*v))=t.derivative^2*e*v+t^2*L κ (e*v):=by
 unfold L
 simp only[map_add,unR,ulk,uku,mh,derivative_mul,
  ufG,uc9,mul_zero,zero_mul,add_zero,zero_add]
 linear_combination κ*M.derivative*h^4*CharTwo.two_eq_zero (R:=K[X])
end udK
end
end ubr
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Rank3
section
variable {F:Type*} [Field F] [CharP F 2]
theorem L_four (κ P Q:F[X]):L κ (P^4*Q)=P^4*L κ Q:=by
 rw[L,L,unR,uku,derivative_mul,ufG]
 ring
theorem L_map (i:K→+*F) (κ P:K[X]) :
  (L κ P).map i=L (κ.map i) (P.map i):=by
 rw[L,L,Polynomial.map_add,Polynomial.map_mul,hasseDeriv_map,derivative_map]
theorem L_third (κ:F[X]) (x:F) (R:F[X])
  (zero:L κ ((X-C x)^3*R)=0):(X-C x)∣R:=by
 let z:=X-C x
 have zn:z≠0:=X_sub_C_ne_zero x
 have zd:z.derivative=1:=by unfold z;simp
 have eq:z*R+z^2*L κ (z*R)=0:=by
  change L κ (z^3*R)=0 at zero
  rw[show z^3*R=z^2*(z*R) by ring,L,unR,ulk,derivative_mul (f:=z^2),
   uc9,zd] at zero
  unfold L
  linear_combination zero
 have div:z^2∣z*R :=
  ⟨-L κ (z*R),by rw[mul_neg];exact eq_neg_of_add_eq_zero_left eq⟩
 rw[pow_two,mul_dvd_mul_iff_left zn] at div
 exact div
theorem L_residue (κ P:F[X]) (x:F) (pn:P≠0) (zero:L κ P=0) :
  rootMultiplicity x P%4≠3:=by
 intro o
 let r:=rootMultiplicity x P/4
 let z:=X-C x
 have m:rootMultiplicity x P=4*r+3:=by unfold r;omega
 obtain ⟨R,e⟩:=pow_rootMultiplicity_dvd P x
 rw[m,pow_add,mul_comm 4 r,pow_mul,mul_assoc] at e
 have zn:=X_sub_C_ne_zero x
 rw[e,L_four] at zero
 have q:=(mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (pow_ne_zero _ zn))
 obtain ⟨T,eq⟩:=L_third κ x R q
 have d:4*r+4<= rootMultiplicity x P:=by
  apply (le_rootMultiplicity_iff pn).mpr
  refine ⟨T,?_⟩
  rw[e,eq,pow_add,mul_comm 4 r,pow_mul]
  ring
 omega
theorem uBT5 (i:K→+*F) (x:F) {κ P:K[X]} {n:ℤ}
  (h:At4 i x P n) (hn:0<= n) (hd:n%4=0) :
  At4 i x (L κ P) n/\At4 i x P.derivative n:=by
 by_cases zero:P=0
 ·subst P;simp[L,At4]
 let m:=n.toNat/4
 have m0:n=((m*4:ℕ):ℤ):=by unfold m;omega
 have a:m*4<= rootMultiplicity x (P.map i):=by
  have d:=h zero
  unfold v4 mult at d
  omega
 obtain ⟨Q,e⟩:=(le_rootMultiplicity_iff (mapN i zero)).mp a
 rw[pow_mul] at e
 constructor
 ·intro ln
  rw[m0,v4,mult,Int.ofNat_le]
  apply (le_rootMultiplicity_iff (mapN i ln)).mpr
  rw[L_map,e,L_four,pow_mul]
  exact dvd_mul_right _ _
 ·intro dn
  rw[m0,v4,mult,Int.ofNat_le]
  apply (le_rootMultiplicity_iff (mapN i dn)).mpr
  rw[<-derivative_map,e,derivative_mul,ufG,zero_mul,zero_add,pow_mul]
  exact dvd_mul_right _ _
end
section
open ubr.udK
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
theorem atL (κ P:K[X]) {d:ℤ} (h:At4 i x P d):At4 i x (L κ P) (d-2):=by
 apply At4.add
 ·exact (h.hasse 2).weaken (by omega)
 ·exact ((a40 i x κ).mul h.deriv).weaken (by omega)
theorem delta4 {κ E y:K[X]} (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (n:L κ E≠0) {k:ℤ} (h:At4 i x (Ndom^3*E+y^4) k) :
  k-2<=4*v4 i x Ndom+v4 i x (L κ E) /\
  (0<= k -> k%4=0 -> k<=4*v4 i x Ndom+v4 i x (L κ E)):=by
 let R:=Ndom^3*E+y^4
 have eq:Ndom^4*L κ E=Ndom*L κ R+Ndom.derivative*R.derivative:=by
  rw[<-uAcp κ Ndom E mh]
  unfold R L
  rw[map_add,uku,derivative_add,ufG,add_zero,add_zero]
 have lift (b:ℤ) (j:At4 i x (L κ R) b) (p:At4 i x R.derivative b) :
   b<=4*v4 i x Ndom+v4 i x (L κ E):=by
  have e:At4 i x (Ndom^4*L κ E) b:=by
   rw[eq]
   exact (((a40 i x Ndom).mul j).weaken (by omega)).add
    (((a40 i x Ndom.derivative).mul p).weaken (by omega))
  have v:=e (mul_ne_zero (pow_ne_zero _ ndomN) n)
  rw[vmul i x (pow_ne_zero _ ndomN) n,vpow i x ndomN] at v
  exact v
 refine ⟨lift _ (atL i x κ _ h) (h.deriv.weaken (by omega)),?_⟩
 intro hn hd
 obtain ⟨l,r⟩:=uBT5 i x (κ:=κ) h hn hd
 exact lift _ l r
private theorem uBkz (h l g e w c n b:ℤ)
  (h0:0<= h) (h1:h<=1) (g0:0<= g) (l0:0<= l) (e0:0<= e) (w0:0<= w) (c0:0<= c) (b0:0<= b)
  (node:n=h+l)
  (sharedC:0< c -> 0< h -> 1<= w)
  (shared:0< g -> 0< h -> 3<= w) (odd:g%2=1 -> c=0 -> 2<= w)
  (base:3*e-2<= b) (lo:6*g+3*e+4*l+3*c+3*h-2<=4*n+b)
  (strong:(6*g+3*e+4*l+3*c+3*h)%4=0 -> 6*g+3*e+4*l+3*c+3*h<=4*n+b) :
  6*g+e+c<= b+w:=by
 by_cases z:g=0
 ·by_cases cpos:0< c
  ·by_cases hs:0< h
   ·have:=sharedC cpos hs
    omega
   omega
  omega
 by_cases hs:0< h
 ·have:=shared (by omega) hs
  omega
 by_cases ec:0< e+c\/2<=w
 ·omega
 have gn:g%2=0:=by
  by_contra ng
  have:=odd (by omega) (by omega)
  omega
 have ez:e=0:=by omega
 have mod:(6*g+3*e+4*l+3*c+3*h)%4=0:=by
  rw[show 6*g+3*e+4*l+3*c+3*h=4*(3*(g/2)+l) by omega]
  simp
 have:=strong mod
 omega
def u59 (H g e:K[X]) (A:Finset F):Prop:=
 ∀ y∈A,0<v4 i y H /\ 0<v4 i y g /\ 0<v4 i y e
def Low74 (l g:K[X]) (U:Finset F):Prop:=
 ∀ y∈U,0<v4 i y l /\ 0<v4 i y g
def uARN (H g e:K[X]) (B:Finset F):Prop:=
 ∀ y∈B,0<v4 i y H /\ 0<v4 i y g /\ v4 i y e=0
theorem u0D (A S:Finset F) (sub:A⊆S):
 (∑ y∈S,if y∈A then (1:ℤ) else 0)=(A.card:ℤ):=by
 rw[<-Finset.sum_filter,show S.filter (·∈A)=A from by
    ext y
    simp only[Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp
theorem uAsX (A S:Finset F) (sub:A⊆S):
 (∑ y∈S,if y∈A then (5:ℤ) else 0)=5*(A.card:ℤ):=by
 rw[<-Finset.sum_filter,show S.filter (·∈A)=A from by
    ext y
    simp only[Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp [mul_comm]
theorem sum6x75 (A S:Finset F) (sub:A⊆S):
 (∑ y∈S,if y∈A then (6:ℤ) else 0)=6*(A.card:ℤ):=by
 rw[<-Finset.sum_filter,show S.filter (·∈A)=A from by
    ext y
    simp only[Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp [mul_comm]
theorem uBk0 {H l g e w c y κ:K[X]} {A:Finset F} (marks:u59 i H g e A) (hl:H*l=Ndom)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (n:L κ ((g*c)^2*e^3*l*w)≠0)
  (sharedC:0< v4 i x c -> 0< v4 i x H -> 1<= v4 i x w)
  (marked:0<v4 i x g -> 0<v4 i x H -> 0<v4 i x e -> 6<=v4 i x w)
  (shared:0< v4 i x g -> 0< v4 i x H -> 3<= v4 i x w)
  (odd:v4 i x g%2=1 -> v4 i x c=0 -> 2<= v4 i x w) :
  6*v4 i x g+v4 i x e+v4 i x c+(if x∈A then 6 else 0)<= v4 i x (L κ ((g*c)^2*e^3*l*w))+v4 i x w:=by
 have hn:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have ln:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have node:v4 i x Ndom=v4 i x H+v4 i x l:=by rw[<-hl,vmul i x hn ln]
 have cg:At4 i x (EuclideanDomain.gcd g H) (if x∈A then 1 else 0):=by
  split
  next hit =>
   obtain ⟨hh,gg,_⟩:=marks x hit
   rw[EuclideanDomain.gcd_eq_gcd_ab]
   exact At4.add ((show At4 i x g 1 from fun _=>gg).mul (a40 i x _ ) |>.weaken (by omega))
     ((show At4 i x H 1 from fun _=>hh).mul (a40 i x _) |>.weaken (by omega))
  next => exact a40 _ _ _
 have d:At4 i x (Ndom^3*((g*c)^2*e^3*l*w)+y^4) (6*v4 i x g+3*v4 i x e+4*v4 i x l+3*v4 i x c+3*v4 i x H+(if x∈A then 1 else 0)):=by
  obtain ⟨r,re⟩:=dv
  rw[re]
  exact ((((((((a4 i x g).pow 6).mul ((a4 i x e).pow 3)).mul ((a4 i x l).pow 4)).mul ((a4 i x c).pow 3)).mul ((a4 i x H).pow 3)).mul cg).mul
   (a40 i x r)).weaken (by omega)
 obtain ⟨lo,more⟩:=delta4 i x mh n d
 have a:At4 i x ((g*c)^2*e^3*l*w) (3*v4 i x e):=by
  exact ((((a40 i x ((g*c)^2)).mul ((a4 i x e).pow 3)).mul (a40 i x l)).mul
   (a40 i x w)).weaken (by omega)
 have c0:=vnn i x c
 have g0:=vnn i x g
 have e0:=vnn i x e
 have l0:=vnn i x l
 have h1:=vnode i x
 have hh:=vnn i x H
 by_cases hit:x∈A
 ·obtain ⟨h₁,g₁,e₁⟩:=marks x hit
  have w₁:=marked g₁ h₁ e₁
  rw[if_pos hit] at lo ⊢
  omega
 rw[if_neg hit,add_zero] at lo more ⊢
 exact uBkz _ _ _ _ _ _ _ _ (vnn i x H) (by omega) g0 l0 e0 (vnn i x w)
  (vnn i x c) (vnn i x _) node sharedC shared odd (atL i x κ _ a n) lo (more (by omega))
end
end Rank3
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1000000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Rank3
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F)
theorem uAs8 (x:F) (e:K[X]) (en:e≠0):v4 i x (denominator e)<=1:=by
 by_contra! h
 obtain ⟨a,b⟩:=(vtwo i x (uta e en).1).mp h
 obtain ⟨u,v,c⟩:=ueT e en
 have t:=congrArg (fun p:K[X] => (p.map i).eval x) c
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
  a,b,mul_zero,add_zero,eval_one] at t
 exact zero_ne_one t
private theorem denom_dvd {A:Type*} [Field A] [CharP A 2] (e:A[X]) (en:e≠0) :
  denominator e∣e:=by
 let r:=EuclideanDomain.gcd e e.derivative
 have re:r∣e:=EuclideanDomain.gcd_dvd_left _ _
 have rn:=ne_zero_of_dvd_ne_zero en re
 exact ⟨r,by rw[mul_comm];exact (EuclideanDomain.mul_div_cancel' rn re).symm⟩
theorem denom_cost (x:F) {H l g e w c κ:K[X]} {A:Finset F} (marks:u59 i H g e A)
  (marked:0<v4 i x g -> 0<v4 i x H -> 0<v4 i x e -> 6<=v4 i x w)
  (shared:0<v4 i x g -> 0<v4 i x H -> 3<=v4 i x w)
  (ln:l≠0) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
  (zero:L κ ((g*c)^2*e^3*l*w)=0)
  (same:0<v4 i x c->0<v4 i x e->1<=v4 i x w)
  (odd:v4 i x g%2=1 -> v4 i x c=0 -> 2<= v4 i x w) :
  2*v4 i x (denominator e)+(if x∈A then 5 else 0)<=v4 i x e+v4 i x l+v4 i x w:=by
 have d0:=vnn i x (denominator e)
 have d1:=uAs8 i x e en
 have de:=vdvd i x en (denom_dvd e en)
 have c0:=vnn i x c
 have l0:=vnn i x l
 have w0:=vnn i x w
 by_cases hit:x∈A
 ·obtain ⟨h₁,g₁,e₁⟩:=marks x hit
  have w₁:=marked g₁ h₁ e₁
  rw[if_pos hit]
  omega
 rw[if_neg hit,add_zero]
 by_contra! bad
 have cn0:v4 i x c=0:=by by_contra neq;have:=same (by omega) (by omega);omega
 have ne:v4 i x g%2=0:=by
  by_contra h
  have:=odd (by omega) (by omega)
  omega
 have ec:v4 i x e=1:=by omega
 have ln0:v4 i x l=0:=by omega
 have wn0:v4 i x w=0:=by omega
 have p:=mul_ne_zero (pow_ne_zero 2 (mul_ne_zero gn cn)) (pow_ne_zero 3 en)
 have pl:=mul_ne_zero p ln
 have plw:=mul_ne_zero pl wn
 have z:=congrArg (Polynomial.map i) zero
 rw[L_map,Polynomial.map_zero] at z
 have o:=L_residue _ _ x (mapN i plw) z
 have m:v4 i x ((g*c)^2*e^3*l*w)=2*v4 i x g+3:=by
  rw[vmul i x pl wn,vmul i x p ln,vmul i x (pow_ne_zero _ (mul_ne_zero gn cn))
   (pow_ne_zero _ en),vpow i x (mul_ne_zero gn cn),vpow i x en,vmul i x gn cn]
  omega
 unfold v4 mult at m ne
 omega
theorem uCEL [IsAlgClosed F] {H l g e w c y κ:K[X]} {A:Finset F}
  (marks:u59 i H g e A)
  (hl:H*l=Ndom) (kd:κ.natDegree<=0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 ->
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+6*A.card)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:F,0< v4 i x c -> 0< v4 i x H -> 1<= v4 i x w)
  (marked:∀x:F,0<v4 i x g -> 0<v4 i x H -> 0<v4 i x e -> 6<=v4 i x w)
  (shared:∀x:F,0< v4 i x g -> 0< v4 i x H -> 3<= v4 i x w)
  (odd:∀x:F,v4 i x g%2=1 -> v4 i x c=0 -> 2<= v4 i x w) :
  L κ ((g*c)^2*e^3*l*w)=0:=by
 by_contra ne
 let E:=(g*c)^2*e^3*l*w
 let S:=(g.map i).roots.toFinset ∪ (e.map i).roots.toFinset ∪ (c.map i).roots.toFinset ∪ A
 have b:=Finset.sum_le_sum (s:=S) (fun x _ => uBk0 i x marks hl mh dv ne (sharedC x) (marked x) (shared x) (odd x))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,sum6x75 A S Finset.subset_union_right,
   vFull i g S ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left),
   vFull i e S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left),
   vFull i c S (Finset.subset_union_right.trans Finset.subset_union_left)] at b
 have kl:=vSum i (L κ E) S
 have kw:=vSum i w S
 have:=cap ne
 unfold E at kl
 omega
theorem uDCR [IsAlgClosed F] {H l g e w c y κ:K[X]} {A:Finset F}
  (marks:u59 i H g e A) {B:Finset F} (secondary:uARN i H g e B)
  {U:Finset F} (low:Low74 i l g U)
  (joint:∀x:F,0<v4 i x g -> 0<v4 i x e -> 1<=v4 i x w)
  (hl:H*l=Ndom) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
  (kd:κ.natDegree<=0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 ->
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+6*A.card)
  (wide:e.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree+5*A.card+3*B.card+U.card)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:F,0< v4 i x c -> (0< v4 i x H\/0< v4 i x e) -> 1<= v4 i x w)
  (marked:∀x:F,0<v4 i x g -> 0<v4 i x H -> 0<v4 i x e -> 6<=v4 i x w)
  (shared:∀x:F,0< v4 i x g -> 0< v4 i x H -> 3<= v4 i x w)
  (odd:∀x:F,v4 i x g%2=1 -> v4 i x c=0 -> 2<= v4 i x w):False:=by
 have ln:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have z:=uCEL i marks hl kd mh cap dv (fun x u v=>sharedC x u (.inl v)) marked shared odd
 let S:=(((denominator e).map i).roots.toFinset ∪ A) ∪ (B ∪ U)
 have charge (x:F) :
   2*v4 i x (denominator e)+(if x∈A then 5 else 0)+3*(if x∈B then 1 else 0)+(if x∈U then 1 else 0)<=
   v4 i x e+v4 i x l+v4 i x w:=by
  by_cases hu:x∈U
  ·obtain ⟨lu,gu⟩:=low x hu
   have hn:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
   have vh:=vnode i x
   rw[<-hl,vmul i x hn ln] at vh
   have na:x∉A:=by intro h;have:=(marks x h).1;omega
   have nb:x∉B:=by intro h;have:=(secondary x h).1;omega
   have dv0:=vdvd i x en (denom_dvd e en)
   have d1:=uAs8 i x e en
   have wn0:=vnn i x w
   have pay:=joint x gu
   rw[if_neg na,if_neg nb,if_pos hu]
   omega
  rw[if_neg hu,add_zero]
  by_cases hb:x∈B
  ·obtain ⟨h₁,g₁,e₁⟩:=secondary x hb
   have ha:x∉A:=by intro he;exact (ne_of_gt (marks x he).2.2) e₁
   have w₁:=shared x g₁ h₁
   have le:=vdvd i x en (denom_dvd e en)
   have ll:=vnn i x l
   rw[if_pos hb,if_neg ha]
   omega
  rw[if_neg hb,mul_zero,add_zero]
  exact denom_cost i x marks (marked x) (shared x) ln gn en wn cn z
    (fun u v=>sharedC x u (.inr v)) (odd x)
 have d:=Finset.sum_le_sum (s:=S) (fun x _=>charge x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at d
 rw[uAsX A S (Finset.subset_union_right.trans Finset.subset_union_left),
   u0D B S (Finset.subset_union_left.trans Finset.subset_union_right),
   u0D U S (Finset.subset_union_right.trans Finset.subset_union_right),
   vFull i (denominator e) S (Finset.subset_union_left.trans Finset.subset_union_left)] at d
 have he:=vSum i e S
 have hl:=vSum i l S
 have hw:=vSum i w S
 omega
end Rank3
theorem uDCS (H l g e w c y κ:K[X]) {A:Finset L₀}
  (marks:Rank3.u59 ι₀ H g e A) {B:Finset L₀} (secondary:Rank3.uARN ι₀ H g e B)
  {U:Finset L₀} (low:Rank3.Low74 ι₀ l g U)
  (joint:∀x:L₀,0<rootMultiplicity x (g.map ι₀) ->
    (0<rootMultiplicity x (H.map ι₀)\/0<rootMultiplicity x (e.map ι₀)) ->
    1<=rootMultiplicity x (w.map ι₀))
  (hl:H*l=Ndom) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
  (kd:κ.natDegree<=0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 ->
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+6*A.card)
  (wide:e.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree+5*A.card+3*B.card+U.card)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:L₀,0< rootMultiplicity x (c.map ι₀) -> (0< rootMultiplicity x (H.map ι₀)\/0< rootMultiplicity x (e.map ι₀)) ->
   1<= rootMultiplicity x (w.map ι₀))
  (marked:∀x:L₀,0<v4 ι₀ x g -> 0<v4 ι₀ x H -> 0<v4 ι₀ x e -> 6<=v4 ι₀ x w)
  (shared:∀x:L₀,0< rootMultiplicity x (g.map ι₀) -> 0< rootMultiplicity x (H.map ι₀) ->
   3<= rootMultiplicity x (w.map ι₀))
  (odd:∀x:L₀,rootMultiplicity x (g.map ι₀)%2=1 -> rootMultiplicity x (c.map ι₀)=0 ->
   2<= rootMultiplicity x (w.map ι₀)):False:=by
 refine Rank3.uDCR ι₀ marks secondary low ?_ hl gn en wn cn kd mh cap wide dv ?_ marked ?_ ?_
 ·intro x gx ex
  have:=joint x
  unfold v4 mult at *
  omega
 ·intro x
  have:=sharedC x
  unfold v4 mult
  omega
 ·intro x
  have:=shared x
  unfold v4 mult
  omega
 ·intro x
  have:=odd x
  unfold v4 mult
  omega
end
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
section
structure Tangent (l:a.Link) where
 s:K[X]
 n:Vec
 sn:s≠0
 deriv:(a.p false*a.p true).derivative=s^2
 nd:∀ i,(a.g*a.p i*l.L).derivative=n i^2
namespace Link
variable {a} (l:a.Link)
theorem tangent (nz:(a.p false*a.p true).derivative≠0):Nonempty (a.Tangent l):=by
 obtain ⟨s,hs⟩:=(uiP _).mp (ukK (a.p false*a.p true))
 have sn:s≠0:=by intro z;rw[hs,z,zero_pow (by decide:(2:ℕ)≠0)] at nz;exact nz rfl
 have sqd (i:Bool):∃n:K[X],(a.g*a.p i*l.L).derivative=n^2 :=
  (uiP _).mp (ukK _)
 choose n hn using sqd
 exact ⟨s,n,sn,hs,hn⟩
end Link
namespace Tangent
variable {a} {l:a.Link} (b:a.Tangent l)
noncomputable def T:=a.g*b.s
theorem tn:b.T≠0:=mul_ne_zero a.gn b.sn
theorem sd:b.s.natDegree<=ht a.p:=by
 have u:=(natDegree_derivative_le (a.p false*a.p true)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 rw[b.deriv,natDegree_pow] at u
 have:=at_le a.p false
 have:=at_le a.p true
 omega
theorem td:b.T.natDegree<=a.g.natDegree+ht a.p :=
 natDegree_mul_le.trans (Nat.add_le_add_left b.sd _)
theorem ns (i:Bool) :
  2*(b.n i).natDegree<=a.g.natDegree+ht a.p+l.L.natDegree:=by
 have u:=(natDegree_derivative_le (a.g*a.p i*l.L)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 rw[b.nd,natDegree_pow] at u
 exact u.trans (Nat.add_le_add_right
  (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _)
theorem sumD (p:Vec) (z:K[X]) :
  det p (fun i => (p i*z).derivative)=(p false*p true).derivative*z:=by
 unfold det
 simp only[derivative_mul]
 linear_combination p false*p true*z.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem nsum:det a.p (V47.sq b.n)=a.g*b.s^2*l.L:=by
 have e:V47.sq b.n=(fun i => (a.p i*(a.g*l.L)).derivative):=by
  funext i
  change b.n i^2=_
  rw[<-b.nd,mul_right_comm,mul_comm (a.g*l.L)]
 rw[e,sumD,b.deriv]
 ring
noncomputable def R (l:a.Link):Vec:=fun i => (a.g*a.p i*l.err).derivative
theorem rsum:det a.p (R l)=b.T*b.s*l.err:=by
 have e:R l=(fun i => (a.p i*(a.g*l.err)).derivative):=by
  funext i
  rw[R,mul_right_comm,mul_comm (a.g*l.err)]
 rw[e,sumD,b.deriv,T]
 ring
theorem prodB (i:Bool):a.p i*a.B=
  (a.p false*a.p true)*(msg47 f i)^2+(a.p i*msg47 f (!i))^2:=by
 unfold B det V47.sq
 cases i<;>simp only[Bool.not_true,Bool.not_false]<;>ring
theorem shift (i:Bool) :
  b.n i^2=b.T^2*(msg47 f i)^2+f.H^2*R l i:=by
 have e:a.g*a.p i*l.L=a.g^2*(a.p i*a.B)+(a.g*a.p i*l.err)*f.H^2:=by
  rw[l.low];ring
 rw[<-b.nd,e,prodB,map_add,derivative_mul,uc9,zero_mul,zero_add,
  map_add,uc9,add_zero,derivative_mul,uc9,mul_zero,
  add_zero,b.deriv,derivative_mul,uc9,mul_zero,add_zero]
 unfold T R
 ring
end Tangent
end
namespace Tangent
variable {a} {l:a.Link} (b:a.Tangent l)
section
noncomputable def A:Mat:=fun i j =>
  b.T^4*a.M i j+a.e*a.p j*(b.n i)^4+f.H*(a.g*a.d i)*b.T^2*(b.n j)^2
theorem row_zero (i:Bool):det a.p (b.A i)=0:=by
 have h:det a.p (a.M i)=f.H*a.d i*l.L:=l.rel i
 have k:=b.nsum
 unfold det V47.sq at k
 unfold det at h
 unfold det A
 unfold T
 linear_combination
  (a.g*b.s)^4*h+f.H*(a.g*a.d i)*(a.g*b.s)^2*k +
  (a.p true*a.e*a.p false*b.n i^4+f.H*a.d i*l.L*(a.g*b.s)^4)*CharTwo.two_eq_zero (R:=K[X])
theorem shift4 (i:Bool) :
  b.n i^4=b.T^4*(msg47 f i)^4+f.H^4*(R l i)^2:=by
 rw[show b.n i^4=(b.n i^2)^2 by ring,b.shift,add_pow_char _ _ 2];ring
theorem project (i j:Bool):∃ z:K[X],
  b.A i j=f.H^3*(b.T^4*z+f.H*a.e*a.p j*(R l i)^2+a.g*a.d i*b.T^2*R l j):=by
 obtain ⟨z,eq⟩:=a.jet i j
 refine ⟨z,?_⟩
 unfold A M
 rw[b.shift4,b.shift]
 linear_combination b.T^4*eq
theorem extract:∃ W:Vec,∀i j,b.A i j=f.H^3*a.p j*W i:=by
 have single (i:Bool):∃r:K[X],∀j,b.A i j=f.H^3*a.p j*r:=by
  obtain ⟨k,hk⟩:=a.pp.factor (b.row_zero i)
  have div:f.H^3∣k:=by
   apply a.pp.remove
   intro j
   rw[<-hk]
   obtain ⟨z,w⟩:=b.project i j
   rw[w]
   exact dvd_mul_right _ _
  obtain ⟨r,hr⟩:=div
  exact ⟨r,fun j => by rw[hk,hr];ring⟩
 choose W h using single
 exact ⟨W,h⟩
theorem reduceW {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
  (i j:Bool):b.T^2∣a.p j*W i-f.H*a.e*a.p j*(R l i)^2:=by
 obtain ⟨z,h⟩:=b.project i j
 rw[e,mul_assoc] at h
 have k:=mul_left_cancel₀ (pow_ne_zero _ f.hn) h
 refine ⟨b.T^2*z+a.g*a.d i*R l j,?_⟩
 linear_combination k
theorem divW {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i) :
  b.T^2∣det (V47.sq a.p) W:=by
 apply a.pp.remove
 intro j
 obtain ⟨u,h⟩:=b.reduceW e false j
 obtain ⟨v,k⟩:=b.reduceW e true j
 have rr:=congrArg (fun x:K[X] => x^2) b.rsum
 unfold det at rr
 rw[add_pow_char _ _ 2] at rr
 refine ⟨(a.p true)^2*u+(a.p false)^2*v+f.H*a.e*a.p j*(b.s*l.err)^2,?_⟩
 unfold det V47.sq
 linear_combination a.p true^2*h+a.p false^2*k+f.H*a.e*a.p j*rr
end
section
theorem contracted {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
  {U:K[X]} (hu:det (V47.sq a.p) W=b.T^2*U) (j:Bool) :
  f.H^3*a.p j*U =
   b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
   f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 b.tn)
 have h:=e false j
 have k:=e true j
 have nd:=congrArg (fun x:K[X] => x^2) b.nsum
 unfold det V47.sq at hu nd ⊢
 rw[add_pow_char _ _ 2] at nd
 unfold A at h k
 unfold col
 unfold T at h k hu ⊢
 linear_combination -(a.p true)^2*h-(a.p false)^2*k-f.H^3*a.p j*hu+a.e*a.p j*nd
private theorem three_lt {x y z:K[X]} {n:ℕ}
  (a:x.natDegree< n) (b:y.natDegree< n) (c:z.natDegree< n) :
  (x+y+z).natDegree< n :=
 (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt a b)) c)
private theorem mult4 (x y z w:K[X]) :
  (x*y*z*w).natDegree<= x.natDegree+y.natDegree+z.natDegree+w.natDegree :=
 natDegree_mul_le.trans (Nat.add_le_add_right
  (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)) _)
set_option maxHeartbeats 2600000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
private theorem uBOr (hard:f.Hard) (hq:q=1\/q=2) (hs:100000000<=S.card)
   (bn:∀ z∈S,f.b z≠0) (P:K[X])
   (tiny:∀ x:L₀, v4 ι₀ x f.H=1 -> 2<=v4 ι₀ x a.g -> 1<=v4 ι₀ x a.e -> 2<=v4 ι₀ x P):
   2*(a.e.natDegree+ht a.p+1770952)<=2*(f.H.natDegree+ht a.d)+P.natDegree /\
   2420*a.g.natDegree+976*(2097152-f.H.natDegree)<=797550000+1210*P.natDegree /\ 2420*a.g.natDegree+556*(2097152-f.H.natDegree)<=789404000+1210*P.natDegree /\
   ht a.p+1770952<=f.H.natDegree:=by
 obtain ⟨_,_,r,costs⟩:=hard
 have card:=a.t.card
 obtain ⟨J,sub,sz,cp⟩:=udK.uAUG f.hn a.pp hq a.t.I₀
 have gd:=a.dg
 have hu:=f.hu
 have js:4<=J.card:=by omega
 have paired (z:K) (hz':z∈J):
    2*(a.e.natDegree+(atx a.p (zc47 q z)).natDegree+1770952)<=2*(f.H.natDegree+ht a.d)+P.natDegree /\
    2420*(a.g.natDegree+(atx a.d ((zc47 q z)^2)).natDegree)+976*(2097152-f.H.natDegree)<=797550000+1210*P.natDegree+2420*ht a.d /\ 2420*(a.g.natDegree+(atx a.d ((zc47 q z)^2)).natDegree)+556*(2097152-f.H.natDegree)<=789404000+1210*P.natDegree+2420*ht a.d /\
    (atx a.p (zc47 q z)).natDegree+1770952<=f.H.natDegree:=by
  have hz:=sub hz'
  have mem:=a.t.sub hz
  obtain ⟨u,ha,hb,_⟩:=a.factored z hz
  obtain ⟨_,D,s,fa,fb,_,hh,cap,_⟩:=costs z mem
  have az:=f.an z mem
  have bz:=bn z mem
  have be:D.gj 1≠0:=by rw[<-fb];exact mul_ne_zero f.hn bz
  rw[ha] at az
  rw[hb] at bz
  have un:=left_ne_zero_of_mul (left_ne_zero_of_mul az)
  let R:=atx a.d ((zc47 q z)^2)
  have rn:R≠0:=right_ne_zero_of_mul bz
  let F:=loc (Frame.ueZ D)
  let J:=(F.map ι₀).roots.toFinset
  have hd:F∣f.H:=by
   rw[hh]
   apply Finset.prod_dvd_prod_of_subset
   intro j hj
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2<=3) (Finset.mem_filter.mp hj).2⟩
  have point (x:L₀) (_hx:x∈J):
     2*v4 ι₀ x F<=2*v4 ι₀ x u+2*v4 ι₀ x R+v4 ι₀ x P /\
     v4 ι₀ x F<=v4 ι₀ x u+v4 ι₀ x a.e:=by
   have pv:=vnn ι₀ x P
   have rv:=vnn ι₀ x R
   have ev:=vnn ι₀ x a.e
   have uv:=vnn ι₀ x u
   by_cases hit:0<v4 ι₀ x F
   case neg => constructor <;> omega
   have tv:=Frame.ukH ι₀ x hit
   change v4 ι₀ x Ndom=1/\v4 ι₀ x F=1 at tv
   have hpos:=hit.trans_le (vdvd ι₀ x f.hn hd)
   have hlim:=vdvd ι₀ x ndomN (show f.H∣Ndom by rw[<-r.hl];exact dvd_mul_right _ _)
   have h1:v4 ι₀ x f.H=1:=by omega
   obtain ⟨j,hj,hj'⟩:=vloc (A:=Frame.ueZ D) ι₀ x hit
   obtain ⟨_,_,b1,a1⟩:=Frame.u5U (S:=s) ι₀ x be j hj' (Finset.mem_filter.mp hj).2
   have bx:D.gj 1=f.H*(u*a.g*R):=by rw[<-fb,hb]
   rw[bx,vmul ι₀ x f.hn bz,vmul ι₀ x (mul_ne_zero un a.gn) rn,vmul ι₀ x un a.gn] at b1
   have gh:=(vroot ι₀ x f.hn).mp hpos
   have pu:((atx a.p (zc47 q z)).map ι₀).eval x≠0:=by
    intro h
    obtain ⟨α,β,eq⟩:=(show IsCoprime f.H (atx a.p (zc47 q z)) from cp z hz')
    have l:=congrArg (fun t:K[X] => (t.map ι₀).eval x) eq
    simp[gh,h] at l
   have pn:=right_ne_zero_of_mul az
   rw[<-fa,ha,vmul ι₀ x (mul_ne_zero un a.en) pn,vmul ι₀ x un a.en,vunit ι₀ x pu] at a1
   refine ⟨?_,by omega⟩
   by_cases hg:2<=v4 ι₀ x a.g
   ·by_cases ud:0<v4 ι₀ x u
    ·omega
    have:=tiny x h1 hg (by omega)
    omega
   omega
  have bound:=Finset.sum_le_sum (s:=J) (fun x hx=>(point x hx).1)
  have rootCount73:=Finset.sum_le_sum (s:=J) (fun x hx=>(point x hx).2)
  rw[Finset.sum_add_distrib,vFull ι₀ F J Finset.Subset.rfl] at rootCount73
  have ed:=vSum ι₀ a.e J
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum,vFull ι₀ F J Finset.Subset.rfl] at bound
  have upd:=vSum ι₀ u J
  have rd:=vSum ι₀ R J
  have pd:=vSum ι₀ P J
  have fd:F.natDegree=D.n3:=Frame.urk
  have dx:R.natDegree<=ht a.d:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,upZ])
  have low:=congrArg natDegree hh
  rw[loc_deg,uk0] at low
  have size:=D.n_sum_eq_N
  norm_num[N] at size
  have price:=cap.2.2.2.1
  have cost:=(degABC D).1
  rw[<-fa,ha,natDegree_mul (mul_ne_zero un a.en) (right_ne_zero_of_mul az),natDegree_mul un a.en] at cost
  have span76:=cap.2.1.1
  have upper:=cap.1
  have deg:=(degABC D).2.1
  rw[<-fb,hb,natDegree_mul f.hn bz,natDegree_mul (mul_ne_zero un a.gn) rn,natDegree_mul un a.gn] at deg
  unfold R at dx rd bound deg
  norm_num[wY] at deg
  clear * - span76 upper price bound upd rd pd fd dx low size cost deg rootCount73 ed
  refine ⟨?_,?_,?_,?_⟩ <;> omega
 refine ⟨?_,?_,?_,?_⟩
 ·obtain ⟨z,hz,px⟩:=ht_point a.p hq js false
  change ht a.p<=(atx a.p (zc47 q z)).natDegree at px
  have px2:= (paired z hz).1
  exact le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add_left px _) _)) px2
 ·obtain ⟨z,hz,dx⟩:=ht_point a.d hq js true
  change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at dx
  have dx2:= (paired z hz).2.1
  have dx3:=Nat.mul_le_mul_left 2420 (Nat.add_le_add_left dx a.g.natDegree)
  omega
 ·obtain ⟨z,hz,dx⟩:=ht_point a.d hq js true
  change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at dx
  have dx2:= (paired z hz).2.2.1
  have dx3:=Nat.mul_le_mul_left 2420 (Nat.add_le_add_left dx a.g.natDegree)
  omega
 ·obtain ⟨z,hz,px⟩:=ht_point a.p hq js false
  change ht a.p<=(atx a.p (zc47 q z)).natDegree at px
  have pc:=(paired z hz).2.2.2
  omega
private theorem uBAS (x:L₀) (hh:v4 ι₀ x f.H=1) (hg:2<=v4 ι₀ x a.g) (i:Bool):
    At4 ι₀ x (b.n i^2) 2:=by
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 rw[b.shift]
 exact (((tv.pow 2).mul (a40 _ _ _)).weaken (by decide)).add
    (((hv.pow 2).mul (a40 _ _ _)).weaken (by decide))
private theorem uCc2 {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
  {U:K[X]} (hu:det (V47.sq a.p) W=b.T^2*U) (un:U≠0)
  (x:L₀) (hh:v4 ι₀ x f.H=1) (hg:2<=v4 ι₀ x a.g) (he:1<=v4 ι₀ x a.e):2<=v4 ι₀ x U:=by
 obtain ⟨j,pn,p0⟩:=a.alive x
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have ev:At4 ι₀ x a.e 1:=fun _=>he
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 have lv:At4 ι₀ x l.L 2:=by
  rw[l.low]
  exact (gv.mul (a40 _ _ _)).add (((hv.pow 2).mul (a40 _ _ _)).weaken (by decide))
 have mv (i:Bool):At4 ι₀ x (a.M i j) 1:=by
  obtain ⟨zM,ze⟩:=a.jet i j
  have eq:a.M i j=f.H^3*zM+a.e*a.p j*(msg47 f i)^4+f.H*(a.g*a.d i)*(msg47 f j)^2:=by
   unfold M
   rw[<-ze]
   linear_combination -(a.e*a.p j*(msg47 f i)^4+f.H*(a.g*a.d i)*(msg47 f j)^2)*CharTwo.two_eq_zero (R:=K[X])
  rw[eq]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((hv.pow 3).mul (a40 _ _ _)).weaken (by decide)
  ·exact ((ev.mul (a40 _ _ _)).mul (a40 _ _ _)).weaken (by decide)
  ·exact ((hv.mul (a40 _ _ _)).mul (a40 _ _ _)).weaken (by decide)
 have cv:At4 ι₀ x (det (V47.sq a.p) (col a.M j)) 1:=by
  unfold det col
  exact At4.add (((a40 _ _ _).mul (mv false)).weaken (by decide))
    (((a40 _ _ _).mul (mv true)).weaken (by decide))
 have high:At4 ι₀ x (f.H^3*a.p j*U) 5:=by
  rw[b.contracted e hu j]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((tv.pow 2).mul cv).weaken (by decide)
  ·exact (((ev.mul (a40 _ _ _)).mul (a40 _ _ _)).mul (lv.pow 2)).weaken (by decide)
  ·exact ((((hv.mul gv).mul (a40 _ _ _)).mul (b.uBAS x hh hg j))).weaken (by decide)
 have vt:=high (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.hn) pn) un)
 rw[vmul ι₀ x (mul_ne_zero (pow_ne_zero 3 f.hn) pn) un,vmul ι₀ x (pow_ne_zero 3 f.hn) pn,
   vpow ι₀ x f.hn,hh,p0] at vt
 norm_num at vt
 omega
include b in
private theorem uCc3 {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
   {w:K[X]} (ew:∀i,W i=(V47.sq a.p) i*w) (wn:w≠0)
   (x:L₀) (hh:v4 ι₀ x f.H=1) (hg:2<=v4 ι₀ x a.g) (he:1<=v4 ι₀ x a.e):2<=v4 ι₀ x w:=by
 obtain ⟨j,pn,p0⟩:=a.alive x
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have ev:At4 ι₀ x a.e 1:=fun _=>he
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 have nv:=b.uBAS x hh hg j
 have high:At4 ι₀ x (b.A j j) 5:=by
  unfold A
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((tv.pow 4).mul (a40 _ _ _)).weaken (by decide)
  ·rw[show b.n j^4=(b.n j^2)^2 by ring]
   exact ((ev.mul (a40 _ _ _)).mul (nv.pow 2)).weaken (by decide)
  ·exact (((a40 _ _ _).mul (tv.pow 2)).mul nv).weaken (by decide)
 rw[e,ew] at high
 unfold V47.sq at high
 have hp:=mul_ne_zero (pow_ne_zero 3 f.hn) pn
 have sq:=pow_ne_zero 2 pn
 have vt:=high (mul_ne_zero hp (mul_ne_zero sq wn))
 rw[vmul ι₀ x hp (mul_ne_zero sq wn),vmul ι₀ x (pow_ne_zero 3 f.hn) pn,
    vmul ι₀ x sq wn,vpow ι₀ x f.hn,vpow ι₀ x pn,hh,p0] at vt
 norm_num at vt
 omega
theorem low_cross (j:Bool) (fg:a.g.natDegree+ht a.d+1706533<=f.H.natDegree) (fence:a.e.natDegree+ht a.p+1726045<=f.H.natDegree)
  {m:ℕ} (charge:2*(a.e.natDegree+ht a.p+1770952)<=2*(f.H.natDegree+ht a.d)+m /\ 2420*a.g.natDegree+976*(2097152-f.H.natDegree)<=797550000+1210*m /\ 2420*a.g.natDegree+556*(2097152-f.H.natDegree)<=789404000+1210*m /\ ht a.p+1770952<=f.H.natDegree) :
  (b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
   f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2).natDegree <
   3*f.H.natDegree+ht a.p+m:=by
 have h:=f.hd
 have e:=a.pe
 have g:=a.dg
 have td:=b.td
 have sd:=b.sd
 have ld:=l.ld
 have pj:=at_le a.p j
 apply three_lt
 ·have c:ht (col a.M j)<=2468255+f.H.natDegree:=le_ht (fun i => a.cf i j)
  have u:=det_deg (V47.sq a.p) (col a.M j)
  rw[ht_sq] at u
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow]
  omega
 ·apply (mult4 _ _ _ _).trans_lt
  rw[natDegree_pow,natDegree_pow]
  omega
 ·have u:=det_deg (V47.sq a.p) a.d
  rw[ht_sq] at u
  have:=b.ns j
  apply (mult4 _ _ _ _).trans_lt
  rw[natDegree_pow]
  omega
private theorem uD1I (hard:f.Hard) (hq:q=1\/q=2) (hs:100000000<= S.card) (bn:∀z∈S,f.b z≠0):
  3*(a.g.natDegree+ht a.d)+2*(2097152-f.H.natDegree)<=1115650:=by
 obtain ⟨_,_,_,costs⟩:=hard
 have card:=a.t.card
 obtain ⟨z,hz,dx⟩:=ht_point a.d hq (by omega:4<=a.t.I₀.card) true
 change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at dx
 have mem:=a.t.sub hz
 obtain ⟨u,_,hb,_⟩:=a.factored z hz
 obtain ⟨_,D,_,_,fb,_,hh,cap,_⟩:=costs z mem
 have bz:=bn z mem
 have deg:=(degABC D).2.1
 rw[<-fb,natDegree_mul f.hn bz] at deg
 rw[hb] at bz deg
 rw[natDegree_mul (left_ne_zero_of_mul bz) (right_ne_zero_of_mul bz),
    natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul bz)) a.gn] at deg
 have low:=congrArg natDegree hh
 rw[loc_deg,uk0] at low
 have size:=D.n_sum_eq_N
 have da:=Twin.unP _ D.ucc
 have dc:=(degABC D).1
 have fund:=cap.2.2.1.1
 norm_num[N,wY] at size deg
 clear * - deg low size da dc fund dx
 omega
theorem low_A (i j:Bool) (fg:a.g.natDegree+ht a.d+1706533<=f.H.natDegree) (fence:a.e.natDegree+ht a.p+1726045<=f.H.natDegree)
  (middle:3*(a.g.natDegree+ht a.d)+2*(2097152-f.H.natDegree)<=1115650)
  {m:ℕ} (charge:2*(a.e.natDegree+ht a.p+1770952)<=2*(f.H.natDegree+ht a.d)+m /\ 2420*a.g.natDegree+976*(2097152-f.H.natDegree)<=797550000+1210*m /\ 2420*a.g.natDegree+556*(2097152-f.H.natDegree)<=789404000+1210*m /\ ht a.p+1770952<=f.H.natDegree) :
  (b.A i j).natDegree<3*f.H.natDegree+3*ht a.p+m:=by
 have h:=f.hd
 have hu:=f.hu
 have e:=a.pe
 have g:=a.dg
 have td:=b.td
 have ld:=l.ld
 have pj:=at_le a.p j
 have di:=at_le a.d i
 have ni:=b.ns i
 have nj:=b.ns j
 unfold A
 apply three_lt
 ·have c:=a.cf i j
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow]
  omega
 ·apply (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt
  rw[natDegree_pow]
  omega
 ·have dg:(a.g*a.d i).natDegree<=a.g.natDegree+(a.d i).natDegree:=natDegree_mul_le
  apply (mult4 _ _ _ _).trans_lt
  rw[natDegree_pow,natDegree_pow]
  omega
include b in
theorem impossible (hq:q=1\/q=2) (hs:100000000<= S.card) (hard:f.Hard) (bn:∀z∈S,f.b z≠0) (fg:a.g.natDegree+ht a.d+1706533<=f.H.natDegree):False:=by
 have fence:a.e.natDegree+ht a.p+1726045<=f.H.natDegree:=by
  have:=a.t.card
  have ge (z:K) (hz:z∈a.t.I₀):
    a.e.natDegree+(atx a.p (zc47 q z)).natDegree+1726045<=f.H.natDegree:=by
   obtain ⟨m,ha,_⟩:=a.factored z hz
   have an:=f.an z (a.t.sub hz)
   have d:=f.support z (a.t.sub hz)
   rw[ha] at an d
   have hn:=left_ne_zero_of_mul an
   rw[natDegree_mul hn (right_ne_zero_of_mul an),natDegree_mul (left_ne_zero_of_mul hn) a.en] at d
   omega
  have sl:4<=a.t.I₀.card:=by omega
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0<a.t.I₀.card)
  have:=ge z hz
  have le:ht a.p<=f.H.natDegree-1726045-a.e.natDegree:=by
   apply linearDeg _ hq sl
   intro y hy
   have:=ge y hy
   omega
  omega
 obtain ⟨W,e⟩:=b.extract
 obtain ⟨U,u⟩:=b.divW e
 obtain ⟨j,pn,pd⟩:=a.pp.live
 have hn:=pow_ne_zero 3 f.hn
 have uz:U=0:=by
  by_contra un
  have c:=b.low_cross j fg fence (uBOr (a:=a) hard hq hs bn U (b.uCc2 e u un))
  rw[<-b.contracted e u,natDegree_mul (mul_ne_zero hn pn) un,natDegree_mul hn pn,
   natDegree_pow,pd] at c
  omega
 rw[uz,mul_zero] at u
 obtain ⟨w,ew⟩:=a.pp.squared.factor u
 have wz:w=0:=by
  by_contra wn
  have c:=b.low_A j j fg fence (uD1I (a:=a) hard hq hs bn) (uBOr (a:=a) hard hq hs bn w (b.uCc3 e ew wn))
  rw[e,ew] at c
  unfold V47.sq at c
  rw[natDegree_mul (mul_ne_zero hn pn) (mul_ne_zero (pow_ne_zero _ pn) wn),
   natDegree_mul hn pn,natDegree_mul (pow_ne_zero _ pn) wn,natDegree_pow,natDegree_pow,pd] at c
  omega
 apply a.root_out hs b.n b.T b.tn
 intro i k
 change b.A i k=0
 rw[e,ew,wz,mul_zero,mul_zero]
end
end Tangent
end Duo47
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthVDeg47
section UnitGroupOfFourthShiftRatio47
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 4200000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
private theorem co75 {F:Type*} [Field F] [CharP F 2] {p:F[X]} (pn:p≠0):
 Twin.core47 p≠0/\Twin.core47 p*denominator p=p:=by
 have gd:Twin.core47 p∣p:=EuclideanDomain.gcd_dvd_left _ _
 have gn0:=ne_zero_of_dvd_ne_zero pn gd
 exact ⟨gn0,EuclideanDomain.mul_div_cancel' gn0 gd⟩
private theorem den75 {F:Type*} [Field F] [CharP F 2] {h e q:F[X]} (hn:h≠0) (en:e≠0) (qn:q≠0) (flat:q.derivative=0):
 (denominator (h*e*q)).natDegree+(Twin.core47 h).natDegree<=h.natDegree+(denominator e).natDegree:=by
 have dv:Twin.core47 h*Twin.core47 e*q∣Twin.core47 (h*e*q):=by
  apply EuclideanDomain.dvd_gcd
  ·exact mul_dvd_mul (mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)) (dvd_refl _)
  rw[derivative_mul,flat,mul_zero,add_zero,derivative_mul]
  exact mul_dvd_mul (dvd_add
   (mul_dvd_mul (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
   (mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))) (dvd_refl _)
 have gn (x:F[X]) (n:x≠0):Twin.core47 x≠0:=ne_zero_of_dvd_ne_zero n (EuclideanDomain.gcd_dvd_left _ _)
 have ne:=mul_ne_zero (mul_ne_zero hn en) qn
 have b:=natDegree_le_of_dvd dv (gn _ ne)
 rw[natDegree_mul (mul_ne_zero (gn _ hn) (gn _ en)) qn,natDegree_mul (gn _ hn) (gn _ en)] at b
 have d:=Twin.unP _ ne
 rw[natDegree_mul (mul_ne_zero hn en) qn,natDegree_mul hn en] at d
 have:=Twin.unP _ en
 omega
private theorem uCWo {D:ubN} (s:ubh D)
    {H u g e r p:K[X]} (en:e≠0) (gn:g≠0) (pn:p≠0) (rn:r≠0)
    (hl:H*u=Ndom) (hh:H=loc (ugY D))
    {q:K[X]} (qn:q≠0) (cp:IsCoprime g q) (cr:IsCoprime H r) (ha:D.gj 2=e*(p*q)) (hb:D.gj 1=H*(p*g)*r)
    (bn:D.gj 1≠0) (ord:ubr.u9c D):
    ∃ A B U:Finset L₀,Rank3.u59 ι₀ H g e A/\Rank3.uARN ι₀ H g e B/\
      Rank3.Low74 ι₀ u g U /\ D.n3<=A.card+p.natDegree/\
       8*cost D+10*(D.n0+D.n1)<=2097154+2*(denominator (D.gj 2)).natDegree+
         5*A.card+3*B.card+2*p.natDegree+(Twin.core47 p).natDegree+r.natDegree+U.card:=by
 let F:=loc (Frame.ueZ D)
 let T:=(F.map ι₀).roots.toFinset ∪ (u.map ι₀).roots.toFinset
 let A:=T.filter (fun x=>0<v4 ι₀ x H/\0<v4 ι₀ x g/\0<v4 ι₀ x e)
 let B:=T.filter (fun x=>0<v4 ι₀ x H/\0<v4 ι₀ x g/\v4 ι₀ x e=0)
 let U:=T.filter (fun x=>0<v4 ι₀ x u/\0<v4 ι₀ x g)
 refine ⟨A,B,U,fun x h=>(Finset.mem_filter.mp h).2,fun x h=>(Finset.mem_filter.mp h).2,
    fun x h=>(Finset.mem_filter.mp h).2,?_⟩
 have bd:B⊆T:=Finset.filter_subset _ _
 have ad:A⊆T:=Finset.filter_subset _ _
 have hn:H≠0:=left_ne_zero_of_mul (show H*u≠0 by rw[hl];exact ndomN)
 have hd:F∣H:=by
  rw[hh]
  apply Finset.prod_dvd_prod_of_subset
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2<=3) (Finset.mem_filter.mp hj).2⟩
 have point (x:L₀) (hx:x∈T):
    v4 ι₀ x F<=(if x∈A then (1:ℤ) else 0)+v4 ι₀ x p /\
    2*v4 ι₀ x F<=2*(if x∈A then (1:ℤ) else 0)+(if x∈B then 1 else 0)+v4 ι₀ x p:=by
  have pv:=vnn ι₀ x p
  by_cases hit:0<v4 ι₀ x F
  case neg => split_ifs <;> omega
  have tv:=Frame.ukH ι₀ x hit
  change v4 ι₀ x Ndom=1/\v4 ι₀ x F=1 at tv
  have hpos:=hit.trans_le (vdvd ι₀ x hn hd)
  by_cases good:x∈A
  ·rw[if_pos good];split <;>omega
  rw[if_neg good]
  obtain ⟨j,hj,hj'⟩:=vloc (A:=Frame.ueZ D) ι₀ x hit
  obtain ⟨_,_,b,a⟩:=Frame.u5U (S:=s) ι₀ x bn j hj' (Finset.mem_filter.mp hj).2
  have hlim:=vdvd ι₀ x ndomN (show H∣Ndom by rw[<-hl];exact dvd_mul_right _ _)
  have ru:(r.map ι₀).eval x≠0:=by
   intro eq
   obtain ⟨α,β,id⟩:=cr
   have hh₀:=(vroot ι₀ x hn).mp hpos
   have id':=congrArg (fun t:K[X] => (t.map ι₀).eval x) id
   simp[hh₀,eq] at id'
  rw[hb,vmul ι₀ x (mul_ne_zero hn (mul_ne_zero pn gn)) rn,vmul ι₀ x hn (mul_ne_zero pn gn),
    vmul ι₀ x pn gn,vunit ι₀ x ru] at b
  by_cases gpos:0<v4 ι₀ x g
  case neg => split <;>omega
  have pu:(q.map ι₀).eval x≠0:=by
   intro z
   obtain ⟨α,β,eq⟩:=cp
   have gh:=(vroot ι₀ x gn).mp gpos
   have l:=congrArg (fun t:K[X] => (t.map ι₀).eval x) eq
   simp[gh,z] at l
  rw[ha,vmul ι₀ x en (mul_ne_zero pn qn),vmul ι₀ x pn qn,vunit ι₀ x pu] at a
  have ev:v4 ι₀ x e=0:=by
   have nn:=vnn ι₀ x e
   by_contra! ne
   exact good (Finset.mem_filter.mpr ⟨hx,hpos,gpos,by omega⟩)
  have hitB:x∈B:=Finset.mem_filter.mpr ⟨hx,hpos,gpos,ev⟩
  rw[if_pos hitB];omega
 have h1:=Finset.sum_le_sum (s:=T) (fun x hx=>(point x hx).1)
 have h2:=Finset.sum_le_sum (s:=T) (fun x hx=>(point x hx).2)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h1 h2
 rw[Rank3.u0D A T ad,vFull ι₀ F T Finset.subset_union_left] at h1
 rw[Rank3.u0D A T ad,Rank3.u0D B T bd,vFull ι₀ F T Finset.subset_union_left] at h2
 have pd:=vSum ι₀ p T
 have fd:F.natDegree=D.n3:=Frame.urk
 have extra (x:L₀) (hx:x∈T):v4 ι₀ x F<=(if x∈A then (1:ℤ) else 0)+(if x∈B then 1 else 0)+v4 ι₀ x (Twin.core47 p):=by
  have fdv:=point x hx
  have oc:=vnn ι₀ x (Twin.core47 p)
  have dn:=(uta _ pn).1
  obtain ⟨gn0,eq⟩:=co75 pn
  have v:=congrArg (v4 ι₀ x) eq
  rw[vmul ι₀ x gn0 dn] at v
  have one:=Rank3.uAs8 ι₀ x p pn
  by_cases hit:0<v4 ι₀ x F
  ·have val:=(Frame.ukH ι₀ x hit).2
   split_ifs at * <;>omega
  split_ifs <;>omega
 have hx:=Finset.sum_le_sum (s:=T) extra
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Rank3.u0D A T ad,Rank3.u0D B T bd,vFull ι₀ F T Finset.subset_union_left] at hx
 have hc:=vSum ι₀ (Twin.core47 p) T
 refine ⟨by omega,?_⟩
 rcases ord with base|⟨E,n,en0,nn,ne,cap⟩
 ·omega
 have un:=right_ne_zero_of_mul (show H*u≠0 by rw[hl];exact ndomN)
 have lowdeg:u.natDegree=D.n0+D.n1:=by
  have eq:=congrArg natDegree hl
  rw[natDegree_mul hn un,udu,hh,loc_deg,uk0] at eq
  have:=D.n_sum_eq_N
  norm_num[N] at this
  omega
 have both (x:L₀) (hx:x∈T):
   2*v4 ι₀ x F+v4 ι₀ x u<=2*(if x∈A then (1:ℤ) else 0)+(if x∈B then 1 else 0)+
    v4 ι₀ x p+v4 ι₀ x E+v4 ι₀ x r+(if x∈U then 1 else 0):=by
  have ee:=vnn ι₀ x E
  have rr:=vnn ι₀ x r
  have pp:=vnn ι₀ x p
  have vg:=vnn ι₀ x g
  have vh:=vnn ι₀ x H
  have vf:=vdvd ι₀ x hn hd
  have ord:=vnode ι₀ x
  have hv:=congrArg (v4 ι₀ x) hl
  rw[vmul ι₀ x hn un] at hv
  have basic:=(point x hx).2
  by_cases h:0<v4 ι₀ x u
  case neg=> split_ifs at basic ⊢ <;>omega
  by_cases gg:0<v4 ι₀ x g
  ·rw[if_pos (show x∈U from Finset.mem_filter.mpr ⟨hx,h,gg⟩)];omega
  have mv:=congrArg (v4 ι₀ x) ne
  rw[vmul ι₀ x ndomN (pow_ne_zero _ nn),vpow ι₀ x nn,
    vmul ι₀ x (mul_ne_zero bn (pow_ne_zero 2 (udS _))) en0,
    vmul ι₀ x bn (pow_ne_zero 2 (udS _)),vpow ι₀ x (udS _),
    hb,vmul ι₀ x (mul_ne_zero hn (mul_ne_zero pn gn)) rn,vmul ι₀ x hn (mul_ne_zero pn gn),
    vmul ι₀ x pn gn] at mv
  have debt:1<=v4 ι₀ x p+v4 ι₀ x E+v4 ι₀ x r:=by omega
  clear * - debt vf vh hv ord h
  split_ifs <;>omega
 have joint:=Finset.sum_le_sum (s:=T) both
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at joint
 rw[Rank3.u0D A T ad,Rank3.u0D B T bd,Rank3.u0D U T (Finset.filter_subset _ _),
    vFull ι₀ F T Finset.subset_union_left,vFull ι₀ u T Finset.subset_union_right] at joint
 have re:=vSum ι₀ r T
 have ed:=vSum ι₀ E T
 clear * - joint cap pd re ed fd lowdeg h2 hx hc
 omega
theorem uBfp (c l t h den u k paid loose young r:ℕ)
 (order:8*c+10*l<=2097154+2*den+5*paid+3*loose+2*h+r+young)
 (degree:den<=h+t)
 (lower:u+h<=c+l) (upper:u<=k):
 u<=min k (c+l) /\ 4*min k (c+l)+4*u+2*l<2097156+2*t+5*paid+3*loose+young+r:=by
 have first:u<=min k (c+l):=by omega
 have second:min k (c+l)<=c+l:=min_le_right _ _
 exact ⟨first,by linarith only[second,lower,order,degree,Nat.zero_le paid,Nat.zero_le loose]⟩
theorem uBUr (k j den mid e g p d c l h r x w a t paid loose young:ℕ)
  (pick:(4*k+l<=1048577+den\/16*k+l<=3436485+7*den)/\4*k+l<=1115650+den/\k+l<=390619)
  (dues:1210*max (g+d) (e+p+l)+278*l<=316745000+210*k+1210*paid /\
    j<=k /\ max (g+d) (e+p+l)<=j /\ 4*j+4*max (g+d) (e+p+l)+2*l<2097156+2*t+5*paid+3*loose+young+d)
  (hl:h+l=2097152) (ad:e+p+l<= k) (bd:g+d<= k) (cd:c+l<=4194300+j)
  (ps:den+p+l<= k) (wide:den+e+p+l<= k+t) (wide2:den+g+d<= k+t)
  (ub:t<= e) (md:mid+e+p+l<= k+g+d) (rd:r+h+d<= c+p\/r=0)
  (xd:x<=2*p+d) (aa:a+h<= max (2*g+2*p+c) (e+p+2*r)\/a=0)
  (ww:w+3*h+3*p<= max (max (6*g+2*x+c) (e+p+2*a)) (h+4*g+d+x+a)):
  2*e+l+2*x+w+max (2*g+x+c) (h+d+a)<3*h+3*p+6*paid/\e+l+w<2*t+5*paid+3*loose+young:=by
 let u:=max (g+d) (e+p+l)
 have ua:=show g+d<=u from le_max_left _ _
 have ub':=show e+p+l<=u from le_max_right _ _
 have uc:u<=k:=max_le bd ad
 have ud:den+u<=k+t:=by clear * - wide wide2;unfold u;omega
 have uq:1210*u+278*l<=316745000+210*k+1210*paid:=dues.1
 have jk:j<=k:=dues.2.1
 have uj:u<=j:=dues.2.2.1
 have together:4*j+4*u+2*l<2097156+2*t+5*paid+3*loose+young+d:=dues.2.2.2
 have ar:a+2*d<=u+2*j+2*p+2097148:=by
  clear * - ua ub' uj aa rd cd hl;omega
 have wr:w+4*d+2097156<=3*u+4*j+p+2*l:=by
  clear * - ua ub' uj ar ww xd cd hl;omega
 have mx:max (2*g+x+c) (h+d+a)+d+l<=u+2*j+2*p+4194300:=by
  clear * - ua uj ar xd cd hl;omega
 have last:2*e+5*l+4*p+6*j+4*u<4194312+3*d+6*paid /\
     e+3*l+4*j+3*u+p<2097156+4*d+2*t+5*paid+3*loose+young:=by
  constructor
  ·linarith only[pick.2.1,ub',uc,ud,uq,ub,jk,Nat.zero_le p,Nat.zero_le d,Nat.zero_le l]
  ·linarith only[together,ub',Nat.zero_le d]
 clear * - last wr mx hl xd
 omega
end
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
private theorem compression (κ p E W₀ R:K[X])
  (pn:p≠0) (dp:p.derivative=0)
  (kd:κ.natDegree<=0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (eq:p*(Ndom^3*(p^2*E)+W₀^4)=R)
  (nz:L κ E≠0):
  3*2097152+3*p.natDegree+(L κ E).natDegree<= R.natDegree:=by
 let V:=Ndom^3*(p^2*E)+W₀^4
 have sm:L κ (p^2*E)=p^2*L κ E:=by
  unfold L
  rw[unR,ulk,dp,derivative_mul,uc9]
  ring
 have ident:Ndom^4*(p^2*L κ E)=Ndom*L κ V+Ndom.derivative*V.derivative:=by
  rw[<-sm,<-udK.uAcp κ Ndom _ mh]
  unfold L V
  rw[map_add,uku,derivative_add,ufG,add_zero,add_zero]
 have vn:V≠0:=by
  intro e
  have lhs:=mul_ne_zero (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz)
  apply lhs
  rw[ident,e]
  simp[L]
 have vl:(L κ V).natDegree<= V.natDegree:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (Polynomial.natDegree_hasseDeriv_le V 2).trans (Nat.sub_le _ _)
  ·have h:=natDegree_mul_le (p:=κ) (q:=V.derivative)
   have:=natDegree_derivative_le V
   omega
 have a:=(natDegree_add_le (Ndom*L κ V) (Ndom.derivative*V.derivative)).trans
  (max_le_max (natDegree_mul_le.trans (Nat.add_le_add (Nat.le_refl _) vl))
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le Ndom)
    (natDegree_derivative_le V))))
 rw[<-ident,natDegree_mul (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz),
  natDegree_mul (pow_ne_zero 2 pn) nz,natDegree_pow,natDegree_pow,udu] at a
 change p*V=R at eq
 rw[<-eq,natDegree_mul pn vn]
 omega
theorem uBgr {w:K[X]} (fl: ∀ i,(a.p i).derivative=0)
  (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (u:K[X]) (hl:f.H*u=Ndom)
  (κ:K[X]) (kd:κ.natDegree<=0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (c:ℕ) (cc: ∀i j,(a.M i j).natDegree<= c)
  (nz:L κ ((a.g*a.χ)^2*a.e^3*u*w)≠0):
  3*2097152+3*ht a.p+(L κ ((a.g*a.χ)^2*a.e^3*u*w)).natDegree <=
  6*a.g.natDegree+3*a.e.natDegree+4*u.natDegree+3*a.χ.natDegree+
   max (2*a.g.natDegree+a.χ.natDegree+c) (f.H.natDegree+ht a.d+ht b.A):=by
 obtain ⟨i,ni,hi⟩:=a.pp.live
 obtain ⟨n,dn⟩:=s i
 have eq:a.p i*(Ndom^3*((a.p i)^2*((a.g*a.χ)^2*a.e^3*u*w))+(a.e*u*n)^4)=
   a.g^6*a.e^3*u^4*a.χ^3*(a.g^2*a.χ*a.M i i+f.H*a.d i*b.A i):=by
  have t:=e i i
  unfold err Δ at t
  rw[<-hl,show (a.e*u*n)^4=(a.e*u)^4*(n^2)^2 by ring,<-dn]
  linear_combination -(a.g*a.χ)^2*a.e^3*u^4*t+
   a.p i*(a.e*u)^4*(a.g*a.χ*b.A i)^2*CharTwo.two_eq_zero (R:=K[X])
 rw[<-hi]
 apply (compression _ _ _ _ _ ni (fl i) kd mh eq nz).trans
 apply natDegree_mul_le.trans
 apply Nat.add_le_add
 ·have h:=natDegree_mul_le (p:=a.g^6*a.e^3*u^4) (q:=a.χ^3)
  have h':=natDegree_mul_le (p:=a.g^6*a.e^3) (q:=u^4)
  have h'':=natDegree_mul_le (p:=a.g^6) (q:=a.e^3)
  simp only[natDegree_pow] at h h' h''
  omega
 ·apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add _ (cc i i)
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
  ·exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add_left (at_le _ _) _)) (at_le _ _))
end Project
end Duo47
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
variable {k den mid:ℕ} (p:f.Bands k den mid)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem dues69 (flat:∀i,(a.p i).derivative=0) (hq:q=1\/q=2) (hard:f.Hard) (bn:∀z∈S,f.b z≠0) (hs:100000000<=S.card):
   ∃ A B U:Finset L₀,Rank3.u59 ι₀ f.H a.g a.e A /\ Rank3.uARN ι₀ f.H a.g a.e B /\ Rank3.Low74 ι₀ p.r.l a.g U /\
    1210*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+278*p.r.l.natDegree<=
       316745000+210*k+1210*A.card /\
    ∃ j:ℕ,(∀i m,(a.M i m).natDegree<=4194300+j-p.r.l.natDegree) /\ j<=k /\
     max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)<=j /\
     4*j+4*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+2*p.r.l.natDegree<2097156+2*(denominator a.e).natDegree+5*A.card+3*B.card+U.card+ht a.d:=by
 obtain ⟨_,_,_,costs⟩:=hard
 have card:=a.t.card
 obtain ⟨J₀,sub₀,sz₀,cp₀⟩:=udK.uAUG a.gn a.pp hq a.t.I₀
 obtain ⟨J,sub₁,sz₁,cd₁⟩:=udK.uCMK f.hn a.dd hq J₀
 have sub:=sub₁.trans sub₀
 have cp (z:K) (hz:z∈J):=cp₀ z (sub₁ hz)
 have hdeg:f.H.natDegree<=2097152:=by
  have hn0:=congrArg natDegree p.r.hl
  have ln:=right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
  rw[natDegree_mul f.hn ln,udu] at hn0
  omega
 have gd:=a.dg
 let Bad:=J.filter (fun z=>(atx a.d ((zc47 q z)^2)).natDegree<ht a.d)
 have few:Bad.card<4:=by
  by_contra! m
  obtain ⟨z,hz,h⟩:=ht_point a.d hq m true
  exact (not_le.mpr (Finset.mem_filter.mp hz).2) h
 have js:4<=(J\Bad).card:=by have u:=Finset.le_card_sdiff (t:=J) (s:=Bad);omega
 obtain ⟨z,hz',hp⟩:=ht_point a.p hq js false
 obtain ⟨jz,bz'⟩:=Finset.mem_sdiff.mp hz'
 have dx:ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree:=by
  by_contra! n
  exact bz' (Finset.mem_filter.mpr ⟨jz,n⟩)
 have hz:=sub jz
 change ht a.p<=(atx a.p (zc47 q z)).natDegree at hp
 have mem:=a.t.sub hz
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 obtain ⟨_,D,s,fa,fb,_,hh,cap,_,_,_,_,_,cross⟩:=costs z mem
 have az:=f.an z mem
 have bz:=bn z mem
 rw[ha] at az
 rw[hb] at bz
 have pn:=right_ne_zero_of_mul az
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul az)
 have rn:=right_ne_zero_of_mul bz
 have be:D.gj 1≠0:=by rw[<-fb,hb];exact mul_ne_zero f.hn bz
 obtain ⟨A,B,U,good,other,young,pay,pay2⟩:=uCWo s a.en a.gn hn rn p.r.hl hh pn (cp z jz) (cd₁ z jz)
   (by rw[<-fa,ha];ring) (by rw[<-fb,hb,mul_assoc f.H]) be cap.2.2.2.2.2.1
 refine ⟨A,B,U,good,other,young,?_⟩
 have low:=congrArg natDegree hh
 rw[loc_deg,uk0] at low
 have size:=D.n_sum_eq_N
 norm_num[N] at size
 have hn0:=congrArg natDegree p.r.hl
 have ln:=right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn ln,udu] at hn0
 have price:=cap.2.2.2.1
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),flat,flat]
  ring
 have denlow:=den75 hn a.en pn dp
 rw[<-ha,fa] at denlow
 have deg:=p.ad z mem
 have mid:=p.bd z mem
 have cost:=(degABC D).1
 have costB:=(degABC D).2.1
 rw[<-fa] at cost
 rw[<-fb,natDegree_mul f.hn (bn z mem)] at costB
 norm_num[wY] at costB
 rw[ha,natDegree_mul (mul_ne_zero hn a.en) pn,natDegree_mul hn a.en] at deg cost
 rw[hb,natDegree_mul (mul_ne_zero hn a.gn) rn,natDegree_mul hn a.gn] at mid costB
 have rd:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,upZ])
 let j:=min k (ub2.cost D+p.r.l.natDegree)
 have width:D.n0+D.n1=p.r.l.natDegree:=by clear * - low size hn0;omega
 rw[width] at pay2
 have um:max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+h.natDegree<=ub2.cost D+p.r.l.natDegree:=by
  clear * - cost costB hp dx hn0 width;omega
 have uk:max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)<=k:=by
  clear * - deg mid hp dx;omega
 constructor
 ·clear * - deg cost mid costB low size hn0 price hp dx rd pay
  omega
 refine ⟨j,?_,min_le_left _ _,uBfp (ub2.cost D) p.r.l.natDegree _ h.natDegree _ _ k A.card B.card U.card
    (ht a.d) (by clear * - pay2 rd denlow;omega) (le_refl _) um uk⟩
 have c (y:K) (hy:y∈a.t.I₀) :
   (ugz (zc47 q y) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃).natDegree<=4194300+j-p.r.l.natDegree:=by
  obtain ⟨u,ha',_,hc'⟩:=a.factored y hy
  have any:=f.an y (a.t.sub hy)
  have cd:(f.c y).natDegree+p.r.l.natDegree<=4194300+j:=by
   have h₀:=p.cd y (a.t.sub hy)
   have h₁:=cross y (a.t.sub hy)
   clear * - h₀ h₁
   unfold j;omega
  rw[ha'] at any
  rw[hc'] at cd
  by_cases zero:ugz (zc47 q y) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃=0
  ·rw[zero,natDegree_zero];omega
  rw[natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul any)) zero] at cd
  clear * - cd;omega
 obtain ⟨r₀,r₁,r₂,r₃⟩:=uwj hq (by omega:4<= a.t.I₀.card) c
 rintro (_|_) (_|_)
 ·exact r₀
 ·exact r₁
 ·exact r₂
 ·exact r₃
theorem price_end (hq:q=1\/q=2) (hs:100000000<= S.card)
  (bn: ∀z∈S,f.b z≠0) (pick:(4*k+p.r.l.natDegree<=1048577+den\/16*k+p.r.l.natDegree<=3436485+7*den)/\
    4*k+p.r.l.natDegree<=1115650+den/\k+p.r.l.natDegree<=390619)
  (paid loose young:ℕ) (dues:1210*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+278*p.r.l.natDegree<=
       316745000+210*k+1210*paid /\
    ∃ j:ℕ,(∀i m,(a.M i m).natDegree<=4194300+j-p.r.l.natDegree) /\ j<=k /\
     max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)<=j /\
     4*j+4*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+2*p.r.l.natDegree<2097156+2*(denominator a.e).natDegree+5*paid+3*loose+young+ht a.d)
  (flat: ∀ i,(a.p i).derivative=0)
  {w:K[X]} (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn:w≠0)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (κ:K[X]) (kd:κ.natDegree<=0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative):
  (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)≠0 ->
   (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)).natDegree+w.natDegree <
    6*a.g.natDegree+a.e.natDegree+a.χ.natDegree+6*paid) /\
  a.e.natDegree+p.r.l.natDegree+w.natDegree<2*(denominator a.e).natDegree+5*paid+3*loose+young:=by
 obtain ⟨price,j,hc,jk,uj,owed⟩:=dues
 obtain ⟨ad,ps,wide,md⟩:=a.pp_cost p flat hq hs
 obtain ⟨bd,wide2⟩:=a.dd_cost p flat hq hs bn
 have hl:=congrArg natDegree p.r.hl
 have l0:p.r.l≠0:=right_ne_zero_of_mul
  (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn l0,udu] at hl
 have ht:=p.r.ld
 have low:=p.ld
 obtain ⟨eq,le⟩:=uBUr k j den mid _ _ _ _ _ _ _ _ _ _ _ _ paid loose young pick ⟨price,jk,uj,owed⟩ hl
  ad bd (by omega) ps wide wide2 a.den_le md (costL (l:=l) hc) a.χd
  (b.costA hc) (b.costW hc e wn)
 refine ⟨?_,le⟩
 intro nz
 have:=b.uBgr flat e s p.r.l p.r.hl κ kd mh _ hc nz
 omega
end Project
variable {k den mid:ℕ} (p:f.Bands k den mid)
include a p in
theorem impossible (hq:q=1\/q=2) (hs:100000000<= S.card) (wide:f.Wider)
  (bn: ∀z∈S,f.b z≠0) (hard:f.Hard) (pick:(4*k+p.r.l.natDegree<=1048577+den\/16*k+p.r.l.natDegree<=3436485+7*den)/\
    4*k+p.r.l.natDegree<=1115650+den/\k+p.r.l.natDegree<=390619):False:=by
 obtain ⟨l⟩:=a.link
 by_cases flat:(a.p false*a.p true).derivative=0
 ·have fl:=a.flat_of flat
  obtain ⟨b⟩:=l.project
  obtain ⟨w,e⟩:=b.weave
  have small:=a.psmall fl wide hq hs p.ad p.wd pick.2.1
  obtain ⟨bound,denom,_,_⟩:=a.pp_cost p fl hq hs
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),udu] at h
  have joint:a.e.natDegree+5*ht a.p+5307617<=3*f.H.natDegree:=by
   have wi:179091+ht a.p+p.r.l.natDegree<=k:=(a.pp_cost (show f.Bands k 179091 mid from ⟨p.r,p.ad,p.bd,p.cd,wide,p.md,p.ld⟩) fl hq hs).2.1
   clear * - small bound denom pick h wi
   omega
  have triple:3*(a.g.natDegree+ht a.d)+4*ht a.p+2468255<=2*f.H.natDegree:=by
   have boundg:=(a.dd_cost p fl hq hs bn).1
   clear * - small boundg pick h denom
   omega
  have s:=b.sqA triple joint
  have wn:=b.nonzero hs e s
  obtain ⟨κ,kd,mh⟩:=u7l
  obtain ⟨A,B,U,marks,other,young,dues⟩:=Project.dues69 (a:=a) p fl hq hard bn hs
  obtain ⟨cap,wd⟩:=b.price_end p hq hs bn pick A.card B.card U.card dues fl e wn s κ kd mh
  obtain ⟨y,dv⟩:=b.fourth_div fl e s p.r.l p.r.hl
  exact uDCS f.H p.r.l a.g a.e w a.χ y κ marks other young (b.uDK6 e wn) p.r.hl a.gn a.en wn a.χn
    kd mh cap wd dv (b.sharedC e wn) (b.uAW0 e wn) (b.shared e wn) (b.odd e s wn)
 ·obtain ⟨b⟩:=l.tangent flat
  apply b.impossible hq hs hard bn
  have:=a.t.card
  obtain ⟨z,hz,hh⟩:=ht_point a.d hq (by omega:4<=a.t.I₀.card) true
  change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at hh
  obtain ⟨m,_,he,_⟩:=a.factored z hz
  have n:=bn z (a.t.sub hz)
  have d:=p.bd z (a.t.sub hz)
  have an:=f.an z (a.t.sub hz)
  have ad:=p.ad z (a.t.sub hz)
  have wd:=p.wd z (a.t.sub hz)
  have adeg:(denominator (f.a z)).natDegree<=(f.a z).natDegree:=by
   simpa using (denom_add an (one_ne_zero:(1:K[X])≠0)
    (one_ne_zero:(1:K[X])≠0) derivative_one).1
  rw[he] at n d
  have hn:=left_ne_zero_of_mul n
  rw[natDegree_mul hn (right_ne_zero_of_mul n),natDegree_mul (left_ne_zero_of_mul hn) a.gn] at d
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),udu] at h
  omega
end Duo47
end ubr
end
section
set_option maxHeartbeats 960000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} (f:ubr S q)
private theorem nontrivial {R T U V:K[X]} (hq:q=1\/q=2) (hs:4<= S.card)
  (nz:U≠0\/V≠0\/R≠0\/T≠0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  R≠0\/T≠0:=by
 by_contra! h
 have j (z:K) (hz:z∈S):
   0∣ugz (zc47 q z) U 0 V 0:=by
  have e:=rel z hz
  rw[ax47,h.1,h.2,mul_zero,add_zero,mul_zero] at e
  simpa [ugz,bx47] using (mul_eq_zero.mp e).resolve_left (f.an z hz)
 obtain ⟨a,_,b,_⟩:=u4A hq hs j
 simp at a b
 simp[a,b,h.1,h.2] at nz
private theorem lin_slope {R T U V:K[X]} (hq:q=1\/q=2) (hs:4<= S.card)
  (nz:U≠0\/V≠0\/R≠0\/T≠0) (e:rs47 R T U 0 V=0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  ∃A B D:K[X],D≠0/\∀z∈S,ax47 (zc47 q z) R T≠0 ->
    f.a z*(A+zc47 q z*B)=f.b z*D:=by
 have hn:=f.nontrivial hq hs nz rel
 unfold rs47 at e
 rw[mul_zero,sub_zero] at e
 by_cases n:T=0
 ·have nr:=hn.resolve_right (not_not.mpr n)
  have v:V=0:=by
   rw[n,zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
   exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nr)
  exact ⟨U,0,R,nr,fun z hz _=> by simpa [v,n,bx47,ax47] using rel z hz⟩
 refine ⟨R*V,T*V,T^2,pow_ne_zero _ n,?_⟩
 intro z hz h
 have t:=rel z hz
 apply mul_left_cancel₀ h
 have d:R^2*V=T^2*U:=by
  linear_combination e-T^2*U*CharTwo.two_eq_zero (R:=K[X])
 unfold ax47 bx47 at *
 linear_combination T^2*t+f.a z*d+f.a z*R*zc47 q z*T*V*CharTwo.two_eq_zero (R:=K[X])
private theorem ax_lost {R T:K[X]} (hq:q=1\/q=2) (n:R≠0\/T≠0):
  (S.filter fun z=> ax47 (zc47 q z) R T=0).card<=1:=by
 apply Finset.card_le_one.mpr
 intro x hx y hy
 by_contra ne
 have d:(zc47 q x-zc47 q y)*T=0:=by
  have e:=(Finset.mem_filter.mp hx).2
  have h:=(Finset.mem_filter.mp hy).2
  unfold ax47 at e h
  linear_combination e-h
 have tz:=(mul_eq_zero.mp d).resolve_left (uoh hq ne).ne_zero
 have r:=(Finset.mem_filter.mp hx).2
 rw[ax47,tz,mul_zero,add_zero] at r
 simp[tz,r] at n
theorem to_linear (hq:q=1\/q=2) (hs:100000001<= S.card) (dep:f.Dependent):
  Nonempty (f.Duo47)\/∃ U:Finset K,∃sub:U⊆S,100000000<= U.card/\(f.restrict sub).Linear:=by
 obtain ⟨U,V,R,T,nz,rel⟩:=dep
 have r (z:K) (hz:z∈S):
   f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T:=by
  unfold bx47 ax47 zc47
  rw[mul_zero,add_zero,<- pow_mul]
  exact rel z hz
 have n:=f.nontrivial hq (by omega) nz r
 by_cases e:rs47 R T U 0 V=0
 ·right
  obtain ⟨u,v,d,dn,s⟩:=f.lin_slope hq (by omega) nz e r
  let J:=S.filter fun z=> ¬ax47 (zc47 q z) R T=0
  have sub:J⊆S:=Finset.filter_subset _ _
  have c:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> ax47 (zc47 q z) R T=0)
  have small:=ax_lost (S:=S) hq n
  refine ⟨J,sub,?_,u,v,d,dn,?_⟩
  ·unfold J;omega
  intro z hz
  exact s z (sub hz) (Finset.mem_filter.mp hz).2
 left
 have ac (z:K) (hz:z∈S):ax47 (zc47 q z) R T≠0:=by
  intro eq
  have h:=r z hz
  rw[eq,mul_zero] at h
  have t:=(mul_eq_zero.mp h).resolve_left (f.an z hz)
  exact e (by rw[uBFN (zc47 q z),t,eq,mul_zero,zero_mul,add_zero])
 have pair:Pair47 f False R T U 0 V:=⟨ac,r,False.elim,fun _=>⟨rfl,e⟩⟩
 obtain ⟨t⟩:=pair.pack hq (by omega)
 exact t.duo hq (by omega)
end ubr
end
namespace Twin
variable {S:ubh D} (f:Twin S)
section
theorem uAXW {a b:K[X]} (h:a^2=b^2):a=b:=by
 have z:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h,CharTwo.add_self_eq_zero]
 exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _)
structure Cool (f:Twin S) where
 α:K[X]
 β:K[X]
 c:K[X]
 n:K[X]
 an:α≠0
 bn:β≠0
 cn:c≠0
 nn:n≠0
 hh:f.H=α^2
 jj:f.J=β^2
 cc:f.C0=c^2
 m2:n^2=f.m*f.E
 qh:f.Q*f.E=n*α^2
 gj:f.g*f.E=n*β^2
theorem cool (flat:f.C0.derivative=0):Nonempty (Cool f):=by
 obtain ⟨α,ha⟩:=(uiP _).mp f.Hflat
 obtain ⟨β,hb⟩:=(uiP _).mp f.jd
 obtain ⟨c,hc⟩:=(uiP _).mp flat
 obtain ⟨n,hn⟩:=(uiP _).mp (f.mflat flat)
 have a:α≠0:=by intro z;apply f.Hn;rw[ha,z,zero_pow (by decide:2≠0)]
 have b:β≠0:=by intro z;apply f.Jn;rw[hb,z,zero_pow (by decide:2≠0)]
 have d:c≠0:=by intro z;apply f.cn;rw[hc,z,zero_pow (by decide:2≠0)]
 have n0:n≠0:=by intro z;apply mul_ne_zero f.m0 f.en;rw[hn,z,zero_pow (by decide:2≠0)]
 refine ⟨⟨α,β,c,n,a,b,d,n0,ha,hb,hc,hn.symm,?_,?_⟩⟩
 ·rw[<-ha]
  apply uAXW
  rw[mul_pow,mul_pow,<-hn]
  linear_combination -f.E*f.mH flat
 ·rw[<-hb]
  apply uAXW
  rw[mul_pow,mul_pow,<-hn]
  linear_combination -f.E*f.mJ flat
theorem uCc0 (flat:f.C0.derivative=0)
 (bonus:1000000*(cost D:ℤ)+2434298*D.n0+1217079*D.n1-
  1122903*D.n3-74742*(denominator (D.gj 2)).natDegree<294648000000):
 ubr.u9c D:=by
 have raw:=f.cap.raw
 have sy:=f.cap.syz
 have hi:=f.cap.high
 have ee:=f.even67
 have len:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have h:2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1):=by omega
 have upper:f.E.natDegree+2097166+8*D.n3<=7*cost D+8*(D.n0+D.n1):=by omega
 by_cases ok:8*cost D+10*(D.n0+D.n1)<=2097154+2*(denominator (D.gj 2)).natDegree+5*D.n3
 ·exact Or.inl ok
 obtain ⟨p⟩:=f.cool flat
 refine Or.inr ⟨f.E,p.n,f.en,p.nn,?_,?_⟩
 ·rw[f.mm,p.m2,mul_assoc]
 ·push Not at ok
  clear * - ee bonus ok upper h
  linarith only[ee,bonus,ok,upper,h,Nat.zero_le D.n0,Nat.zero_le D.n3]
namespace Cool
variable {f:Twin S} (p:Cool f)
include p
end Cool
end
end Twin
namespace Twin.Cool
variable {S:ubh D} {f:Twin S} (p:Cool f)
section
structure Link (p:Cool f) where
 w:K[X]
 r:K[X]
 wn:w≠0
 ws:w^2=p.n*f.E*f.Y
 wa:p.α*w=f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c)
 rs:f.r*loc (low D)*f.E=p.n*r^2
 mw:Ndom*w=p.n*loc (low D)*loc (off S)*(p.α*S.R+delta S*r)
namespace Link
variable {p:Cool f} (v:Link p)
noncomputable def G:=p.n*loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*v.w
end Link
end
end Twin.Cool
namespace Twin.Cool.Link
variable {S:ubh D} {f:Twin S} {p:Cool f} (v:Link p)
section
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
structure Bridge (v:Link p) where
 W:K[X]
 H:K[X]
 U:K[X]
 HH:H^2=(D.gj 2*(p.n*loc (low D))).derivative
 UU:U^2=(loc (off S)*W).derivative
 gw:v.G*v.w=delta S*(W+p.n*loc (low D)*f.E^2*loc (low D)*loc (off S)^2*f.Δ*p.c)
namespace Bridge
variable {v:Link p} (b:Bridge v)
end Bridge
end
end Twin.Cool.Link
section
theorem utX {F:Type*} [Field F] [IsAlgClosed F] (i:K →+* F)
  {A B:K[X]} (an:A≠0) (v: ∀ x:F,At4 i x B (v4 i x A)):A∣B:=by
 by_cases z:B=0
 ·rw[z];exact dvd_zero _
 apply (Polynomial.map_dvd_map' i).mp
 apply ((IsAlgClosed.splits _).dvd_iff_roots_le_roots (mapN i an) (mapN i z)).mpr
 rw[Multiset.le_iff_count]
 intro y
 rw[count_roots,count_roots]
 have h:=v y z
 unfold v4 mult at h
 omega
namespace Twin.Cool
variable {S:ubh D} {f:Twin S} (p:Cool f)
noncomputable def Uden:=
  C f.γ*D.gj 2*f.E*loc (low D)*loc (off S)*f.Δ*f.Z0+
  p.n*p.β^2*loc (low D)*loc (off S)^2*delta S*f.Δ*f.B
end Twin.Cool
end
namespace Twin.Cool.Link
variable {S:ubh D} {f:Twin S} {p:Cool f} (v:Link p)
namespace Bridge
variable {v:Link p} (b:Bridge v)
noncomputable def Fdual (θ:K[X]):=
  θ*f.E*b.H*v.w+p.n*p.β*delta S*b.U
end Bridge
end Twin.Cool.Link
namespace Twin
theorem uAEU {F:Type*} [Field F] [CharP F 2] (a:F[X]):
  (core47 a).derivative=0:=by
 let g:=core47 a
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have gd:g∣a.derivative:=EuclideanDomain.gcd_dvd_right a a.derivative
 have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
 simp only[derivative_add,derivative_mul,ukK,zero_mul,zero_add] at eg
 have dg:g∣g.derivative:=by
  change g∣(EuclideanDomain.gcd a a.derivative).derivative
  rw[eg]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
   (dvd_mul_of_dvd_left gd _)
 by_cases h:g.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra nz
 exact ((Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz))
theorem uASs {F:Type*} [Field F] {a:F[X]} (an:a≠0):core47 a≠0:=by
 have d:core47 a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 intro h;rw[h] at d;exact an (zero_dvd_iff.mp d)
theorem uBhu {F:Type*} [Field F] [CharP F 2] {a b c g:F[X]}
  (gs:g^2=core47 a) (dv:c^2∣a*b^2):c∣g*b:=by
 obtain ⟨r,h⟩:=dv
 have e:=congrArg derivative h
 rw[derivative_mul,uc9,mul_zero,add_zero,derivative_mul,
  uc9,zero_mul,zero_add] at e
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,gs,core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,
   mul_right_comm a _ (b^2),mul_right_comm a.derivative _ (b^2),h,e]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
   (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
namespace Cool.Link.Bridge
variable {S:ubh D} {f:Twin S} {p:Cool f} {v:Link p} (b:Bridge v)
end Cool.Link.Bridge
end Twin
namespace Twin.Cool.Link.Bridge
variable {S:ubh D} {f:Twin S} {p:Cool f} {v:Link p}
variable (b:Bridge v)
structure Fuse (b:Bridge v) where
 θ:K
 g:K[X]
 h:K[X]
 D0:K[X]
 ht:(C θ)^2=C f.γ
 gs:g^2=core47 (D.gj 2)
 gn:g≠0
 lh:g*b.Fdual (C θ)=p.n*f.E*p.α*h
 norm:p.Uden=p.n*p.α^2*D0
namespace Fuse
variable {b:Bridge v} (z:Fuse b)
end Fuse
end Twin.Cool.Link.Bridge
namespace Twin.Cool
variable {S:ubh D} {f:Twin S} (p:Cool f)
theorem a4:p.α^4=C f.μ*D.gj 2*f.E+Ndom*p.β^4:=by
 have h:=f.Hsq
 rw[p.hh,p.jj,<-pow_mul,<-pow_mul] at h
 norm_num at h
 linear_combination -h-Ndom*p.β^4*CharTwo.two_eq_zero (R:=K[X])
theorem meb:Ndom*f.E*D.gj 1*loc (low D)^2=(Ndom*p.n)^2:=by
 rw[mul_pow,p.m2]
 linear_combination Ndom*f.E*f.mm
namespace Link
variable {p:Cool f} (v:Link p)
structure Root (v:Link p) where
 ρ:K[X]
 V:K[X]
 vn:V≠0
 pf:ph S=loc (ueL S)^3*ρ
 vw:v.w=p.n*V
 dv:(f.E*loc (low D)*loc (off S)*ρ).derivative=V^4
end Link
end Twin.Cool
namespace Twin.Cool.Link.Root
variable {S:ubh D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v) (b:Bridge v)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
noncomputable def lp (p:Cool f):=loc (low D)^2*f.E^3*loc (off S)^2*f.Δ*p.c
end
section
noncomputable def g1:=loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V
structure Small (s:Root v) (b:Bridge v) where
 C1:K[X]
 Z1:K[X]
 cw:f.E*b.W=p.n*C1
 cq:s.V*f.E*v.G=delta S*(C1+lp p)
 gz:f.E*s.g1=f.Δ*Z1
 zd:Z1^2=(D.gj 2*f.E*loc (low D)*loc (off S)*C1).derivative
namespace Small
variable {s:Root v} {b:Bridge v} (h:Small s b)
end Small
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root
variable {S:ubh D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v)
section
noncomputable def F:=C f.μ*(f.E*loc (low D)*loc (off S)*s.ρ)
structure Jet (s:Root v) where
 ZZ:K[X]
 Rr:K[X]
 J:K[X]
 θ:K
 ht:(C θ)^2=C f.γ
 zs:ZZ^2=s.F+Ndom*s.V^4
 zd:ZZ.derivative=C f.μ*J^2
 zr:ZZ=Rr^2+Ndom*J^2
namespace Jet
variable {s:Root v} (j:Jet s)
end Jet
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root.Jet
variable {S:ubh D} {f:Twin S} {p:Cool f} {v:Link p}
variable {s:Root v} (j:Jet s)
structure Low (j:Jet s) where
 m:K[X]
 m0:K[X]
 u:K[X]
 t:K[X]
 y:K[X]
 mm:Ndom=m0+m^4
 md:m.derivative.natDegree<=0
 m0d:m0.natDegree<4
 al:p.α=u+m*p.β
 rt:j.Rr=t+m*s.V+m^2*j.J
 qy:p.α*j.J+p.β*s.V=f.Δ*y
namespace Low
variable {j:Jet s} (r:Low j)
end Low
end Twin.Cool.Link.Root.Jet
namespace Twin.Cool.Link.Root
variable {S:ubh D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
end
end Twin.Cool.Link.Root
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthShiftRatio47
end ProofsGroupOfFourthShiftRatio47
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAQU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcW:affineMoments 1048575 2858 21079 2859 = ![4088370,7789707640,0,8168088793759180,0xf30139c6aa929d0d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDcD:affineMoments 1048575 2858 21079 21079 = ![56170240,631131573290,0,0x92f255394cd1582,0x1faed468157cd4abf33,0,0,0]:=by
 apply udB 1048575 2858 21079 2859 9110 0 2858 0 2859 0 0 (by decide) _ _ uDcW
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDcE:affineMoments 1048575 2858 21079 21080 = ![56173098,631191817072,0,0x92f5ec785578a5f,0x1faffc12acae5c7404e,0,0,0]:=by
 rw[show (21080:ℕ)=21079+1 by decide,momentsNext,uDcD]
 decide +kernel
theorem ufc:affineMoments 1048575 2858 21079 23938 = ![60257180,721172991900,3892810350,0xa7e936d04faed34,0x26bcb93f62bc0d414bc,0x4fb0ae44024de040b,87620348049520,5563798681870]:=by
 apply udB 1048575 2858 21079 21080 1429 1 2858 2 2856 2 (-2) (by decide) _ _ uDcE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfI:affineMoments 1048575 2857 21075 2858 = ![4085511,7781536618,0,8159520868451041,0xf2aa3adc4db9597f,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBey:affineMoments 1048575 2857 21075 21076 = ![56143446,630732820350,0,0x92da90be5a6e368,0x1fa888b3f8f6458136a,0,0,0]:=by
 apply udB 1048575 2857 21075 2858 9109 0 2857 0 2858 0 0 (by decide) _ _ uBfI
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe7:affineMoments 1048575 2857 21075 23932 = ![60224670,720633342418,3888726268,0xa7c90c6cd158d64,0x26b34cd8005a4de0f3c,0x4f97340bbc532271e,87510923243352,5556017145252]:=by
 apply udB 1048575 2857 21075 21076 1428 1 2856 2 2856 2 (-2) (by decide) _ _ uBey
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2857 21075 23933 = ![60224670,720633342418,3888726268,0xa7c90c6cd158d64,0x26b34cd8005a4de0f3c,0x4f97340bbc532271e,87510923243352,5556017145252]:=by
 rw[show (23933:ℕ)=23932+1 by decide,momentsNext,uBe7]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,891,11041244441,201,148,428097,9147214614,(if q=1 then 20186361903 else 35800231214),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7144 32511 34676467605 232920406 q (648846633*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA7Q:rankKerD 7144 2858=120612808705/\localMoment 7144 2858=697625524789970:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7P:rankKerD 7144 2857=120578099724/\localMoment 7144 2857=697378546730202:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7R:rankKerD 7145 2858=120649571159/\localMoment 7145 2858=697917346737441:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7O:rankKerD 7143 2857=120541354417/\localMoment 7143 2857=697086908529269:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA79:rankKerD 8483 2858=174958971758/\localMoment 8483 2858=0x4249502b00b2f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA78:rankKerD 8481 2857=174818374078/\localMoment 8481 2857=0x42375e1c683b7:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8L:rankKerD 9135 2858=205132488884/\localMoment 9135 2858=0x52bc5f673c43b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8K:rankKerD 9132 2857=204926702230/\localMoment 9132 2857=0x52a01b7e57a4a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQU
namespace ProximityPrize.SubmissionBinaryLower.uAQX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uAmE:affineMoments 1048575 2664 10097 2665 = ![3552445,6309142320,0,6615605753622840,0xb7759342ff54ef5e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2664 10097 10097 = ![23355009,132659403780,0,0x1ee31b7fd356b64,0x33b9448e3e37a71676,0,0,0]:=by
 apply udB 1048575 2664 10097 2665 3716 0 2664 0 2665 0 0 (by decide) _ _ uAmE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2664 10097 10098 = ![23357673,132686302188,0,0x1ee4b5ef9e4db90,0x33bd3851727b2e4de2,0,0,0]:=by
 rw[show (10098:ℕ)=10097+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2664 10097 12762 = ![26906121,171667777248,3152795604,0x27f82f61e0930e0,0x4c29272c16487409f4,0x20c5d4a6b503ce3c2,36034088713128,4200311499540]:=by
 apply udB 1048575 2664 10097 10098 1332 1 2664 2 2662 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAa0:affineMoments 1048575 2663 10093 2664 = ![3549780,6302042760,0,6608161336045620,0xb72f1e3a564e5dbe,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2663 10093 10094 = ![23339585,132531315810,0,0x1edb7908c884f87,0x33a8846e73d7edd1f8,0,0,0]:=by
 apply udB 1048575 2663 10093 2664 3715 0 2663 0 2664 0 0 (by decide) _ _ uAa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2663 10093 12756 = ![26885369,171468160878,3149247156,0x27ec497b541e9cb,0x4c0ad47bc52f8f9b96,0x20b916a10ba1abeaa,35979361002288,4194009456780]:=by
 apply udB 1048575 2663 10093 10094 1331 1 2662 2 2662 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2663 10093 12757 = ![26885369,171468160878,3149247156,0x27ec497b541e9cb,0x4c0ad47bc52f8f9b96,0x20b916a10ba1abeaa,35979361002288,4194009456780]:=by
 rw[show (12757:ℕ)=12756+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,830,11125375104,129,148,428097,8529051875,(if q=1 then 19652329827 else 35041225063),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3397 20753 22424592773 217148206 q (695920397*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4H:rankKerD 3397 2664=21848758207/\localMoment 3397 2664=71741415929618:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4G:rankKerD 3397 2663=21842717693/\localMoment 3397 2663=71712126040162:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4I:rankKerD 3398 2664=21863316369/\localMoment 3398 2664=71802932158372:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4F:rankKerD 3396 2663=21828168990/\localMoment 3396 2663=71650669091722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4v:rankKerD 4541 2664=41987374419/\localMoment 4541 2664=0x9933777dba42:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4u:rankKerD 4539 2663=41934019050/\localMoment 4539 2663=0x98f110f13f7a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4V:rankKerD 3856 2664=29091091084/\localMoment 3856 2664=0x5e8bd76be2d6:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4U:rankKerD 3853 2663=29031978353/\localMoment 3853 2663=0x5e4aec408892:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQX
namespace ProximityPrize.SubmissionBinaryLower.uAQb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcb:affineMoments 1048575 3400 15505 3401 = ![5785101,13112895600,0,0x30d969f29da358,0x1e6a1dbb12ae07766,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbn:affineMoments 1048575 3400 15505 15505 = ![46944753,402174509156,0,0x5da371091fa9264,0xef834da117a26282fe,0,0,0]:=by
 apply udB 1048575 3400 15505 3401 6052 0 3400 0 3401 0 0 (by decide) _ _ uDcb
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbo:affineMoments 1048575 3400 15505 15506 = ![46948153,402227226156,0,0x5da6956eafe0120,0xef8f3297ccdb484b7a,0,0,0]:=by
 rw[show (15506:ℕ)=15505+1 by decide,momentsNext,uDbn]
 decide +kernel
theorem ufc:affineMoments 1048575 3400 15505 18906 = ![52728153,498399682256,6553556100,0x740ae7104044af0,0x14abb209f304fa78d84,0x668cec5bdce82b33a,0x668cf3b7d888,0xa225baa09c4]:=by
 apply udB 1048575 3400 15505 15506 1700 1 3400 2 3398 2 (-2) (by decide) _ _ uDbo
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfN:affineMoments 1048575 3399 15501 3400 = ![5781700,13101332200,0,0x30ce62db264da4,0x1e60f658181f638c6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeV:affineMoments 1048575 3399 15501 15502 = ![46922449,401901983650,0,0x5d9332a19955a37,0xef4dbf018b99103d30,0,0,0]:=by
 apply udB 1048575 3399 15501 3400 6051 0 3399 0 3400 0 0 (by decide) _ _ uBfN
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBel:affineMoments 1048575 3399 15501 18900 = ![52699049,497992836350,6547776100,0x73f2a7183a92ceb,0x14a5fcb7b2fc744b216,0x666ee8a721be737c2,0x666ef000f3f0,0xa1f4ec392dc]:=by
 apply udB 1048575 3399 15501 15502 1699 1 3398 2 3398 2 (-2) (by decide) _ _ uBeV
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3399 15501 18901 = ![52699049,497992836350,6547776100,0x73f2a7183a92ceb,0x14a5fcb7b2fc744b216,0x666ee8a721be737c2,0x666ef000f3f0,0xa1f4ec392dc]:=by
 rw[show (18901:ℕ)=18900+1 by decide,momentsNext,uBel]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1059,11070181806,181,126,428119,10873544492,(if q=1 then 21941629146 else 38447594337),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5200 29105 31307872603 276985006 q (545835246*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5R:rankKerD 5200 3400=68453028700/\localMoment 5200 3400=324353179903550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5Q:rankKerD 5200 3399=68437885200/\localMoment 5200 3399=324252878672550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5S:rankKerD 5201 3400=68482619001/\localMoment 5201 3400=324537120090450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5P:rankKerD 5199 3399=68408308700/\localMoment 5199 3399=324069063289050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA61:rankKerD 6760 3400=122884050280/\localMoment 6760 3400=705915924011030:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA60:rankKerD 6758 3399=122775192539/\localMoment 6758 3399=705082188603032:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6l:rankKerD 6500 3400=112662844350/\localMoment 6500 3400=628177232166450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6k:rankKerD 6497 3399=112521684347/\localMoment 6497 3399=627126188951858:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQb
namespace ProximityPrize.SubmissionBinaryLower.uAQY
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcd:affineMoments 1048575 3600 16487 3601 = ![6485401,15564962400,0,0x39fbe236624870,0x2639b14ce222c8f5c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbr:affineMoments 1048575 3600 16487 16487 = ![52881444,481543623492,0,0x701e343d513c48c,0x130e9a881a23a5e712c,0,0,0]:=by
 apply udB 1048575 3600 16487 3601 6443 0 3600 0 3601 0 0 (by decide) _ _ uDcd
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbs:affineMoments 1048575 3600 16487 16488 = ![52885044,481602976692,0,0x7021bde582742a4,0x130f7e5e891d6bc2cd4,0,0,0]:=by
 rw[show (16488:ℕ)=16487+1 by decide,momentsNext,uDbr]
 decide +kernel
theorem ufc:affineMoments 1048575 3600 16487 20088 = ![59365044,596217976092,7779239400,0x8ad1521a01876e4,0x1a4782b91d6f4e93648,0x8162a8d36df1103b4,0x8162b21b3b40,0xcbcb1b69ae8]:=by
 apply udB 1048575 3600 16487 16488 1800 1 3600 2 3598 2 (-2) (by decide) _ _ uDbs
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfP:affineMoments 1048575 3599 16483 3600 = ![6481800,15551998800,0,0x39ef85468aff08,0x262ed39e15eb448dc,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeY:affineMoments 1048575 3599 16483 16484 = ![52857758,481236184278,0,0x700be1184733798,0x130a971e3dd5881c726,0,0,0]:=by
 apply udB 1048575 3599 16483 3600 6442 0 3599 0 3600 0 0 (by decide) _ _ uBfP
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeo:affineMoments 1048575 3599 16483 20082 = ![59334158,595759444878,7772759400,0x8ab5fd7a7a1f880,0x1a40acec8df663190c2,0x813eecc96c2612fe4,0x813ef60ea6d0,0xcb912bdef98]:=by
 apply udB 1048575 3599 16483 16484 1799 1 3598 2 3598 2 (-2) (by decide) _ _ uBeY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3599 16483 20083 = ![59334158,595759444878,7772759400,0x8ab5fd7a7a1f880,0x1a40acec8df663190c2,0x813eecc96c2612fe4,0x813ef60ea6d0,0xcb912bdef98]:=by
 rw[show (20083:ℕ)=20082+1 by decide,momentsNext,uBeo]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1120,11029030469,194,122,428123,11510645315,(if q=1 then 22537578632 else 39320946948),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5600 30887 33431933203 293245006 q (515615458*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5k:rankKerD 5600 3600=84409762200/\localMoment 5600 3600=428567734765100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5j:rankKerD 5600 3599=84392078400/\localMoment 5600 3599=428442867754300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5l:rankKerD 5601 3600=84443613201/\localMoment 5601 3600=428793604932500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5i:rankKerD 5599 3599=84358242200/\localMoment 5599 3599=428217140950500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7Z:rankKerD 7220 3600=148691703210/\localMoment 7220 3600=910447663608560:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7Y:rankKerD 7218 3599=148568091429/\localMoment 7218 3599=909438606967962:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7J:rankKerD 7000 3600=138853102900/\localMoment 7000 3600=830354200591300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7I:rankKerD 6997 3599=138691094897/\localMoment 6997 3599=829059920252908:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQY
namespace ProximityPrize.SubmissionBinaryLower.uAQZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem u8s:affineMoments 1048575 2800 12959 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbf:affineMoments 1048575 2800 12959 12959 = ![32371680,231477088520,0,0x35e51810baa1128,0x732d17c67498f5fb3c,0,0,0]:=by
 apply udB 1048575 2800 12959 2801 5079 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbg:affineMoments 1048575 2800 12959 12960 = ![32374480,231513373720,0,0x35e741bba449b10,0x7333ef7aa139e0f254,0,0,0]:=by
 rw[show (12960:ℕ)=12959+1 by decide,momentsNext,uDbf]
 decide +kernel
theorem ufc:affineMoments 1048575 2800 12959 15760 = ![36294480,285973279920,3660626200,0x4295510e18ebb50,0x9e4ec873ee2568e6a0,0x2fce75f5d0a316c8c,52563846272000,5125791346200]:=by
 apply udB 1048575 2800 12959 12960 1400 1 2800 2 2798 2 (-2) (by decide) _ _ uDbg
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u6V:affineMoments 1048575 2799 12955 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeO:affineMoments 1048575 2799 12955 12956 = ![32353122,231288224994,0,0x35d9d63d6f131b0,0x730e2058cc045d02a2,0,0,0]:=by
 apply udB 1048575 2799 12955 2800 5078 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeW:affineMoments 1048575 2799 12955 15754 = ![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=by
 apply udB 1048575 2799 12955 12956 1399 1 2798 2 2798 2 (-2) (by decide) _ _ uBeO
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2799 12955 15755 = ![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=by
 rw[show (15755:ℕ)=15754+1 by decide,momentsNext,uBeW]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,873,11301948887,148,144,428101,8962300746,(if q=1 then 20262152481 else 36044253014),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4400 24159 26135980203 228205006 q (662264311*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4k:rankKerD 4400 2800=40634508400/\localMoment 4400 2800=0x92fced5173a4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4j:rankKerD 4400 2799=40623545400/\localMoment 4400 2799=0x92eed9d606f4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4l:rankKerD 4401 2800=40655237001/\localMoment 4401 2800=0x93162e459dcc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4i:rankKerD 4399 2799=40602828400/\localMoment 4399 2799=0x92d59e20adbc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5t:rankKerD 5660 2800=71195090830/\localMoment 5660 2800=341108654595680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5s:rankKerD 5658 2799=71119441089/\localMoment 5658 2799=340625487270682:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5d:rankKerD 5500 2800=66821493950/\localMoment 5500 2800=313202919438400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5c:rankKerD 5497 2799=66722108947/\localMoment 5497 2799=312580488727708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQZ
namespace ProximityPrize.SubmissionBinaryLower.uAQa
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcY:affineMoments 1048575 3000 14235 3001 = ![4504501,9009002000,0,9446609767649000,0x12700dd5c4ae796ca,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbj:affineMoments 1048575 3000 14235 14235 = ![38212118,299484394306,0,0x45baa40a7c80176,0xa3978c113345cc5672,0,0,0]:=by
 apply udB 1048575 3000 14235 3001 5617 0 3000 0 3001 0 0 (by decide) _ _ uDcY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbk:affineMoments 1048575 3000 14235 14236 = ![38215118,299527099306,0,0x45bd2faab77bcca,0xa3a064b09e4271ce4e,0,0,0]:=by
 rw[show (14236:ℕ)=14235+1 by decide,momentsNext,uDbj]
 decide +kernel
theorem ufc:affineMoments 1048575 3000 14235 17236 = ![42715118,368086848806,4502249500,0x55b3a94b44bdf5a,0xdf2134c451b56e0bbc,0x406ea418a871e603e,70844020882000,6754499249500]:=by
 apply udB 1048575 3000 14235 14236 1500 1 3000 2 2998 2 (-2) (by decide) _ _ uDbk
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfK:affineMoments 1048575 2999 14231 3000 = ![4501500,8999999000,0,9437169451425500,0x1269c3f9b95b28a2a,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeT:affineMoments 1048575 2999 14231 14232 = ![38191884,299259505160,0,0x45ad3c8245fa1fc,0xa36f293bd4616a97fa,0,0,0]:=by
 apply udB 1048575 2999 14231 3000 5616 0 2999 0 3000 0 0 (by decide) _ _ uBfK
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBed:affineMoments 1048575 2999 14231 17230 = ![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=by
 apply udB 1048575 2999 14231 14232 1499 1 2998 2 2998 2 (-2) (by decide) _ _ uBeT
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2999 14231 17231 = ![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=by
 rw[show (17231:ℕ)=17230+1 by decide,momentsNext,uBed]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,935,10830145009,167,138,428107,9599401378,(if q=1 then 20427449235 else 36056300259),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4800 26235 28260040803 244465006 q (618302030*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA43:rankKerD 4800 3000=52038721900/\localMoment 4800 3000=0xcc494de04a62:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA42:rankKerD 4800 2999=52025578600/\localMoment 4800 2999=0xcc371688b61a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA45:rankKerD 4801 3000=52063031201/\localMoment 4801 3000=0xcc6980fb111e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4z:rankKerD 4799 2999=52001281900/\localMoment 4799 2999=0xcc16e99c0316:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6J:rankKerD 6180 3000=91295568790/\localMoment 6180 3000=475537296877190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6I:rankKerD 6178 2999=91206267069/\localMoment 6178 2999=474917337023392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA57:rankKerD 6000 3000=85527002500/\localMoment 6000 3000=435471746623250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA55:rankKerD 5997 2999=85410029497/\localMoment 5997 2999=434675651528758:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQa
namespace ProximityPrize.SubmissionBinaryLower.uACy
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcI:affineMoments 1048575 2600 17917 2601 = ![3383901,5865428400,0,6150338651815800,0xa675ba3d75d3b3ee,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbw:affineMoments 1048575 2600 17917 17917 = ![43213159,414453875422,0,0x607f596f213dbca,0x11b2ada93ef93b945d2,0,0,0]:=by
 apply udB 1048575 2600 17917 2601 7658 0 2600 0 2601 0 0 (by decide) _ _ uDcI
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbx:affineMoments 1048575 2600 17917 17918 = ![43215759,414500459622,0,0x608220407997c36,0x11b36ffe28add05ec8e,0,0,0]:=by
 rw[show (17918:ℕ)=17917+1 by decide,momentsNext,uDbw]
 decide +kernel
theorem ufc:affineMoments 1048575 2600 17917 20518 = ![46595759,477990942522,2931022900,0x6f4a7320f516f06,0x15f144c2265e07382e0,0x333a73948ce308ec2,56326199402200,3811062102900]:=by
 apply udB 1048575 2600 17917 17918 1300 1 2600 2 2598 2 (-2) (by decide) _ _ uDbx
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe3:affineMoments 1048575 2599 17913 2600 = ![3381300,5858665800,0,6143247561902100,0xa6343a0995d9244e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBee:affineMoments 1048575 2599 17913 17914 = ![43190043,414157042208,0,0x606da81fadf59e3,0x11aea9eb18ba4c15c9a,0,0,0]:=by
 apply udB 1048575 2599 17913 2600 7657 0 2599 0 2600 0 0 (by decide) _ _ uBe3
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBep:affineMoments 1048575 2599 17913 20512 = ![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=by
 apply udB 1048575 2599 17913 17914 1299 1 2598 2 2598 2 (-2) (by decide) _ _ uBee
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2599 17913 20513 = ![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=by
 rw[show (20513:ℕ)=20512+1 by decide,momentsNext,uBep]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1556,10824641225,181,93,428152,16050912464,(if q=1 then 26873456537 else 45722563808),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6200 28317 30613512699 409132100 q (369756602*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6M:rankKerD 6200 2600=81944616000/\localMoment 6200 2600=415104864363150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6L:rankKerD 6200 2599=81918911100/\localMoment 6200 2599=414943036959750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6K:rankKerD 6199 2599=81890056000/\localMoment 6199 2599=414743216254850:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6r:rankKerD 6550 2600=92366802425/\localMoment 6550 2600=489104791669700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6q:rankKerD 6548 2599=92276200374/\localMoment 6548 2599=488468537024202:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7b:rankKerD 7300 2600=116845471550/\localMoment 7300 2600=676353078219450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7a:rankKerD 7298 2599=116738632749/\localMoment 7298 2599=675536824246452:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7p:rankKerD 7750 2600=132936943025/\localMoment 7750 2600=808923538149300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7o:rankKerD 7747 2599=132782919022/\localMoment 7747 2599=807673826773658:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uACy
namespace ProximityPrize.SubmissionBinaryLower.uAQU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1))=2859:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*(i:ℤ)+23937+5*i+1))=68438742:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ExceptionalRows (Fin n) 2858 23937 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2858 23937 T H (fun _=> 1) (fun _=> 2)) <=
   n*(5718*((T:ℤ)+1)+68438742*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2858 23937 T H i.val).card:ℤ)-(auxBox 2858 23937 T H 2 i.val).card)) <=
    5718*((T:ℤ)+1)+68438742*H:=by
  have hsum:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23937+5*(i:ℤ)+1)*H)) =
    5718*((T:ℤ)+1)+68438742*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23937+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*(i:ℤ)+23937+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=23937+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2858:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2858 23937 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2858 23937 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2858 23937 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2858 23937 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(7144*A+1339*(regular f).card+1991*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 7144+(if i∈regular f then 1339 else 0)+(if i∈three f then 1991 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1339 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (26716977215:ℤ)-2678*(n₀+n₁)+1304*n₃-2676*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2858:ℤ)*(T+1)-q*(localMoment m 2858) -
  ((rankKerD (m-k) 2857:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2857))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=648726597*q
 (W+1)*((T+1)*60257180-q*721172991900-h*3892810350) -
  (T+1)*0xa7e936d04faed34+q*0x26bcb93f62bc0d414bc+h*0x4fb0ae44024de040b -
  tau*((T+1)*3892810350-q*87620348049520-h*5563798681870)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=648726597*q
 (W-WF+2)*((T-H+1)*60224670-q*720633342418-h*3888726268) -
  (T-H+1)*0xa7c90c6cd158d64+q*0x26b34cd8005a4de0f3c+h*0x4f97340bbc532271e -
  tau*((T-H+1)*3888726268-q*87510923243352-h*5556017145252)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=648726597*q
 n₀*localCost q T H 7144 0 +
 n₁*localCost q T H 7144 1 +
 nₑ*localCost q T H 7145 2 +
 nᵣ*localCost q T H 8483 2 +
 n₃*localCost q T H 9135 3 +
 nᵣ*(feeRows 8483 2858 1339 21079)*((T:ℤ)+2858*H+1) +
 nₑ*(5718*((T:ℤ)+1)+68438742*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(21079+2858)+2858*tau<=affineWeight n₀ n₁ n₃ E /\
 1048575*(21079+2858-5)+2857*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=527181) (ec:E+3*n₃<=282503)
  (tight42:1000*t+1317*(n₀+n₁)<=321267000+1145*n₃) (upper:t<=424556) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:298123*1000000<=1000000*t+2436490*n₀+1218181*n₁-1087331*n₃-67688*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA7Q.1,uA7Q.2,
    uA7P.1,uA7P.2,
    uA7R.1,uA7R.2,
    uA7O.1,uA7O.2,
    uA79.1,uA79.2,
    uA78.1,uA78.2,
    uA8L.1,uA8L.2,
    uA8K.1,uA8K.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(7144*1476820+1339*nr+1991*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(7144*1476820+1339*nr+1991*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*7144 else 0) +
    (if i∈regular f then 2*1339 else 0) +
    (if i∈three f then 2*1991 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476820:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476820<=a)=>
  (by omega:2*(7144*1476820+1339*r+1991*t+1*e)-1 <
   a*(2*7144)+r*(2*1339)+t*(2*1991)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (7144+r+t+e) k 2858<=l+2*r):
  (2*7144:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2858*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5667430) (h2:ne+3*nt<=282503)
  (h3:w+2*1339*nr<=2*(7144*1476820+1339*nr+1991*nt+1*ne)-1+2858*(wf-1048574)):
  w<=34676467605:=by
 omega
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5667430) (charge:(excTwo f).card+3*(three f).card<=282503)
  (wt:ubm Q wY+2*1339*(regular f).card<=weight f+2858*(f.WF-(wY-1))):
  ubm Q wY<=34676467605:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476820:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=282503)
  (wt:ubm Q wY+2*1339*(regular f).card<=weight f+2858*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2858<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2678 else 0))
  (gapHi:G_val f.WF f.k Az<81301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7144:ℤ)*((Az.card:ℤ)-(A:ℤ))<=232920406:=by
 classical
 have site (i:I):
   (14288:ℤ)+(if i∈three f then (3982:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2858*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1339 else 0) (if i∈three f then 1991 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2678*((regular f).card:ℤ) <=
   2*(7144*1476820+1339*((regular f).card:ℤ)+1991*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2858*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(7144*1476820+1339*(regular f).card+1991*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(7144*1476820+1339*r+1991*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(7144*1476820+1339*((regular f).card:ℤ)+1991*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476820:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=81300:=by omega
 have hEC:((excTwo f).card:ℤ)<=282503:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(7144:ℤ)*((Az.card:ℤ)-(1476820:ℕ))<=(232920406:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 7144 0 +
   (count f.k 1:ℤ)*localCost q T H 7144 1 +
   (exceptionalCount f:ℤ)*localCost q T H 7145 2 +
   ((regular f).card:ℤ)*localCost q T H 8483 2 +
   (count f.k 3:ℤ)*localCost q T H 9135 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 7144 0 else 0) +
   (if i∈s1 then localCost q T H 7144 1 else 0) +
   (if i∈s2e then localCost q T H 7145 2 else 0) +
   (if i∈s2r then localCost q T H 8483 2 else 0) +
   (if i∈s3 then localCost q T H 9135 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=8483/\missDepth f i=1339:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=10475:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 /\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=648726597*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5667430):
  wf<=2*(7144*1476820+1339*r+1991*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(21079+2858)+h*2858<=648726597*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(21079+2858-5)+h*2857<=648726597*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10475):
  q*(2858+2*pd)<=648726597*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10475):
  q*(2857+2*(pd-k))<=648726597*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=648726597*q+2858*H):d<=648846633*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5667430) (n3:(three f).card<=94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=648726597*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=282503:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476820:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(21079+2858)+2858*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476820:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(21079+2858-5)+2857*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(21079+2858)+h*2858<=T+1:=ugw hq height hseed
 have cr:q*(21079+2858-5)+h*2857<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2858 q T 21079 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (weight f) 2858 q T 21079 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2858 q T 21079 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2858 q T 21079 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2858 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2857 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2858+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2857+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2858 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2857 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 8483 2858 1339 21079)*((T:ℤ)+2858*H+1) +
    (exceptionalCount f:ℤ)*(5718*((T:ℤ)+1)+68438742*H)) <
   rectangleDimension 1048575 (weight f) 2858 q T 21079 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 8483 2858 1339 21079 (T+2858*H)):ℤ) =
   (feeRows 8483 2858 1339 21079:ℤ)*((T:ℤ)+2858*H+1):=by
  rw[ubo.card_tests 8483 2858 1339 21079 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2858 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 8483 2858 1339 21079 (T+2858*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2858 q T 21079 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2857 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2858 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2858 1339 21079 (T+2858*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2857 q (T-mixed q f.F) 21075 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2858 q T 21079 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2857 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2858 1339 21079 (T+2858*H))) =
    (regular f).card*Fintype.card (ubo.Tests 8483 2858 1339 21079 (T+2858*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2857 q (T-mixed q f.F) 21075 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1339:ℕ)=1339:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1339=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=21079) (JB:=23937) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1339 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1339) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=648846633*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=282503:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=34676467605:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7144:ℤ)*((Az z).card-(A:ℤ))<=232920406:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 7144 32511 (648846633*q) 34676467605 232920406
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uAQU
end
end
