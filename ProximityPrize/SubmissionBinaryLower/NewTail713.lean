import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP ujA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (x:K[X]) (h:x≠0):planeMap x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem NativeAlphaData.TerminalData.resultant_order {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L):
  ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+
   ord x (ext (planeMap (D.gj 2)))+ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))+
   4*ord x (ext data.S):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 let gamma:=ext (planeMap (C A.gamma))
 let a:=ext (planeMap (D.gj 2))
 let M:=ext (planeMap Ndom)
 let source:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let S:=ext data.S
 have gamman:=en _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have an:=en _ (nz _ D.ucc)
 have mn:=en _ (nz Ndom (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega))
 have yn:source≠0:=en _ (nz _ (uic B.coprime).ne_zero)
 have sn:=en _ data.S_ne
 have ga:ord x gamma=0:=uiZ x _
 have res:ext (planeMap D.ResY)=gamma^4*M^11*a*source*S^4:=by
  simpa only [gamma,a,M,source,S,map_mul,map_pow] using congrArg ext (data.resultant p2 q2 r2)
 have v:=congrArg (ord x) res
 rw[ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn)
   (pow_ne_zero 4 sn),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an,
  ord_mul x (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn),ord_pow x gamman,ord_pow x mn,
  ord_pow x sn,ga] at v
 simpa only [Nat.cast_ofNat,mul_zero,zero_add] using v
theorem uAPz {D:ubN} (i:I) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  ((ubN.u05 (D.k i):ℕ):ℤ)<= ord x (ext (planeMap D.ResY)):=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.uAkS i)
theorem uDiB {D:ubN} (i:I) (three:D.k i=3)
  (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  ord x (ext (planeMap (D.gj 2)))=1:=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (u2c i three primitive).2.2.2
theorem uDiD {D:ubN} (i:I) (three:D.k i=3)
  (bn:D.gj 1≠0) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  2<= ord x (ext (planeMap (D.gj 1)))-1:=by
 have h:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 rw[three] at h
 have e:3<= ord x (ext (planeMap (D.gj 1))):=by
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast h
 linarith only[e]
theorem uBO9 {D:ubN} (i:I) (two:D.k i=2) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  if terminalExceptional D i then 1<= ord x (ext (planeMap (D.gj 2)))
  else ord x (ext (planeMap (D.gj 2)))=0:=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 unfold terminalExceptional
 rw[two]
 by_cases h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0
 ·rw[if_pos ⟨rfl,h⟩]
  exact_mod_cast (rootMultiplicity_pos D.ucc).mpr h
 ·rw[if_neg (fun e=> h e.2),rootMultiplicity_eq_zero h,Nat.cast_zero]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAY1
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
section
private theorem uAPf:affineMoments 1048575 1938 14143 1939 = ![1880830,2430032360,0,0x90d74c53cf924,0x336829db0effcc2f,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1938 14143 14143 = ![25538284,192647794298,0,0x2cdab0e6e78e5ba,0x67d488ca288b07ac4d,0,0,0]:=by
 apply udB 1048575 1938 14143 1939 6102 0 1938 0 1939 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 1938 14143 14144 = ![25540222,192675203432,0,0x2cdc5321b9a06f3,0x67da2ce32244521854,0,0,0]:=by
 rw[show (14144:ℕ)=14143+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 1938 14143 16082 = ![27418144,220448730528,1214076250,0x3353c11570d9be0,0x7f392a822f923646a0,0x10afd6857d7739cf9,18347423574080,1176743170330]:=by
 apply udB 1048575 1938 14143 14144 969 1 1938 2 1936 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 1937 14139 1938 = ![1878891,2426274578,0,0x909df5832fb65,0x334d08a7995cdc41,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1937 14139 14140 = ![25520266,192467470566,0,0x2ccff1621b7231c,0x67b5ef5bf854a7a5f0,0,0,0]:=by
 apply udB 1048575 1937 14139 1938 6101 0 1937 0 1938 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 1937 14139 16076 = ![27396250,220204206670,1212198328,0x33452df32956654,0x7f0b3f3b32fc564634,0x10a7f5d4404041a5c,18313589055344,1174316895752]:=by
 apply udB 1048575 1937 14139 14140 968 1 1936 2 1936 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1937 14139 16077 = ![27396250,220204206670,1212198328,0x33452df32956654,0x7f0b3f3b32fc564634,0x10a7f5d4404041a5c,18313589055344,1174316895752]:=by
 rw[show (16077:ℕ)=16076+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1524,10944133135,137,89,428156,15690817604,(if q=1 then 26632853587 else 45421391632),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4819 21895 23427321661 399946974 q (378503609*q)
   (0x526f1e70055b1800*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 4819 1938=37185425390/\localMoment 4819 1938=0x84141933ec3d:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 4819 1937=37169660079/\localMoment 4819 1937=0x84027186c667:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 4818 1937=37152863407/\localMoment 4818 1937=0x83ed7ed0208c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 5248 1938=44752096073/\localMoment 5248 1938=0xaa6dade6d104:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 5246 1937=44695928773/\localMoment 5246 1937=0xaa2547e4f55c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 5642 1938=52330021198/\localMoment 5642 1938=0xd3a2ffe08ee4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 5640 1937=52267272916/\localMoment 5640 1937=0xd34d6b0c6714:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 6048 1938=60768370873/\localMoment 6048 1938=286495708734340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 6045 1937=60676965076/\localMoment 6045 1937=285921984513425:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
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
private theorem ufr:(∑ i∈Finset.range 429,((1938:ℤ)+2*i+1))=1015443:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 429,((1938:ℤ)+2*i+1)*(2*(i:ℤ)+16081+5*i+1))=17943599960:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 1938 16081 T H (fun _=> 429)):ℤ) -
   Fintype.card (ud7 (Fin n) 1938 16081 T H (fun _=> 429) (fun _=> 2)) <=
   n*(2030886*((T:ℤ)+1)+17943599960*H):=by
 have single:
   (∑ i:Fin 429,(((ugH 1938 16081 T H i.val).card:ℤ)-(ugN 1938 16081 T H 2 i.val).card)) <=
    2030886*((T:ℤ)+1)+17943599960*H:=by
  have hsum:(∑ i∈Finset.range 429,((1938:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16081+5*(i:ℤ)+1)*H)) =
    2030886*((T:ℤ)+1)+17943599960*H:=by
   have hsplit:(∑ i∈Finset.range 429,((1938:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16081+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 429,((1938:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 429,((1938:ℤ)+2*i+1)*(2*(i:ℤ)+16081+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=16081+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1938:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1938 16081 T H (fun _=> 429)):ℤ) =
   (n:ℤ)*(∑ i:Fin 429,((ugH 1938 16081 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1938 16081 T H (fun _=> 429) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 429,((ugN 1938 16081 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4819*A+823*(regular f).card+1229*(three f).card+429*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4819+(if i∈regular f then 823 else 0)+(if i∈three f then 1229 else 0)+(if i∈excTwo f then 429 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 823 else 0)+(if i∈excTwo f then 429 else 0)
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (17685503351:ℤ)-1646*(n₀+n₁)+812*n₃-788*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1938:ℤ)*(T+1)-q*(localMoment m 1938) -
  ((rankKerD (m-k) 1937:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1937))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=378422213*q
 (W+1)*((T+1)*27418144-q*220448730528-h*1214076250) -
  (T+1)*0x3353c11570d9be0+q*0x7f392a822f923646a0+h*0x10afd6857d7739cf9 -
  tau*((T+1)*1214076250-q*18347423574080-h*1176743170330)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=378422213*q
 (W-WF+2)*((T-H+1)*27396250-q*220204206670-h*1212198328) -
  (T-H+1)*0x33452df32956654+q*0x7f0b3f3b32fc564634+h*0x10a7f5d4404041a5c -
  tau*((T-H+1)*1212198328-q*18313589055344-h*1174316895752)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=378422213*q
 n₀*localCost q T H 4819 0 +
 n₁*localCost q T H 4819 1 +
 nₑ*localCost q T H 5248 2 +
 nᵣ*localCost q T H 5642 2 +
 n₃*localCost q T H 6048 3 +
 nᵣ*(feeRows 5642 1938 823 14143)*((T:ℤ)+1938*H+1) +
 nₑ*(2030886*((T:ℤ)+1)+17943599960*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14143+1938)+1938*tau<=affineWeight n₀ n₁ n₃ E /\
 1048575*(14143+1938-5)+1937*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=527181) (ec:E+3*n₃<=282503)
  (tight42:1000*t+1317*(n₀+n₁)<=321267000+1145*n₃) (upper:t<=424556) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:297676541879<=1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    u0W.1,u0W.2,
    u0V.1,u0V.2,
    u0U.1,u0U.2,
    u0Y.1,u0Y.2,
    u0X.1,u0X.2,
    u0a.1,u0a.2,
    u0Z.1,u0Z.2,
    u0c.1,u0c.2,
    u0b.1,u0b.2] <;>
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
  ((2*(4819*1476820+823*nr+1229*n₃+429*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(4819*1476820+823*nr+1229*n₃+429*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4819 else 0) +
    (if i∈regular f then 2*823 else 0) +
    (if i∈three f then 2*1229 else 0) +
    (if i∈excTwo f then 2*429 else 0):=by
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
  (by omega:2*(4819*1476820+823*r+1229*t+429*e)-1 <
   a*(2*4819)+r*(2*823)+t*(2*1229)+e*(2*429)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (4819+r+t+e) k 1938<=l+2*r):
  (2*4819:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1938*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5667430) (h2:ne+3*nt<=282503)
  (h3:w+2*823*nr<=2*(4819*1476820+823*nr+1229*nt+429*ne)-1+1938*(wf-1048574)):
  w<=23427321661:=by
 have h4:=Nat.sub_le_sub_right h1 1048574
 have h5:1<=2*(4819*1476820+823*nr+1229*nt+429*ne):=by apply Nat.succ_le_of_lt; positivity
 have h6:nt<=94167:=by omega
 have h7:=Nat.sub_add_cancel h5
 linarith only[h2,h3,h4,h6,h7]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5667430) (charge:(excTwo f).card+3*(three f).card<=282503)
  (wt:ubm Q wY+2*823*(regular f).card<=weight f+1938*(f.WF-(wY-1))):
  ubm Q wY<=23427321661:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476820:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=282503)
  (wt:ubm Q wY+2*823*(regular f).card<=weight f+1938*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1938<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1646 else 0))
  (gapHi:G_val f.WF f.k Az<81301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4819:ℤ)*((Az.card:ℤ)-(A:ℤ))<=399946974:=by
 classical
 have site (i:I):
   (9638:ℤ)+(if i∈three f then (2458:ℤ) else 0)+(if i∈excTwo f then (858:ℤ) else 0)+1938*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 823 else 0) (if i∈three f then 1229 else 0)
   (if i∈excTwo f then 429 else 0)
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
 have wI:(ubm Q wY:ℤ)+1646*((regular f).card:ℤ) <=
   2*(4819*1476820+823*((regular f).card:ℤ)+1229*((three f).card:ℤ)+429*((excTwo f).card:ℤ))-1+1938*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(4819*1476820+823*(regular f).card+1229*(three f).card+429*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(4819*1476820+823*r+1229*t+429*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4819*1476820+823*((regular f).card:ℤ)+1229*((three f).card:ℤ)+429*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476820:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=81300:=by omega
 have hEC:((excTwo f).card:ℤ)<=282503:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4819:ℤ)*((Az.card:ℤ)-(1476820:ℕ))<=(399946974:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4819 0 +
   (count f.k 1:ℤ)*localCost q T H 4819 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5248 2 +
   ((regular f).card:ℤ)*localCost q T H 5642 2 +
   (count f.k 3:ℤ)*localCost q T H 6048 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4819 0 else 0) +
   (if i∈s1 then localCost q T H 4819 1 else 0) +
   (if i∈s2e then localCost q T H 5248 2 else 0) +
   (if i∈s2r then localCost q T H 5642 2 else 0) +
   (if i∈s3 then localCost q T H 6048 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=5642/\missDepth f i=823:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=429:=by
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
  primaryDepth f i<=7300:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=378422213*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5667430):
  wf<=2*(4819*1476820+823*r+1229*t+429*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14143+1938)+h*1938<=378422213*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14143+1938-5)+h*1937<=378422213*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=7300):
  q*(1938+2*pd)<=378422213*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=7300):
  q*(1937+2*(pd-k))<=378422213*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=378422213*q+1938*H):d<=378503609*q:=by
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
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=378422213*q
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
 have roomS:1048575*(14143+1938)+1938*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476820:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(14143+1938-5)+1937*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14143+1938)+h*1938<=T+1:=ugw hq height hseed
 have cr:q*(14143+1938-5)+h*1937<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1938 q T 14143 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (weight f) 1938 q T 14143 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1938 q T 14143 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1937 q (T-H) 14139 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (weight f-f.WF) 1937 q (T-H) 14139 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1937 q (T-H) 14139 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1938 q T 14143 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1937 q (T-H) 14139 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 1938 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 1937 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(1938+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(1937+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 1938 q T r1
  have b:=udb (primaryDepth f i-f.k i) 1937 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1937 q (T-H) 14139 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 5642 1938 823 14143)*((T:ℤ)+1938*H+1) +
    (exceptionalCount f:ℤ)*(2030886*((T:ℤ)+1)+17943599960*H)) <
   rectangleDimension 1048575 (weight f) 1938 q T 14143 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 5642 1938 823 14143 (T+1938*H)):ℤ) =
   (feeRows 5642 1938 823 14143:ℤ)*((T:ℤ)+1938*H+1):=by
  rw[ubo.card_tests 5642 1938 823 14143 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1938 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 5642 1938 823 14143 (T+1938*H)) +
    Fintype.card (ud2 (Fin (excTwo f).card) 1938 16081 T H (fun _=> 429)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1937 q (T-H) 14139 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1938 q T 14143 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1937 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 1938 16081 T H (fun _=> 429) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1938 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1938 823 14143 (T+1938*H))) +
    Fintype.card (ud2 (Fin (excTwo f).card) 1938 16081 T H (fun _=> 429)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1937 q (T-mixed q f.F) 14139 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1938 q T 14143 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1937 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 1938 16081 T H (fun _=> 429) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1938 823 14143 (T+1938*H))) =
    (regular f).card*Fintype.card (ubo.Tests 5642 1938 823 14143 (T+1938*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1937 q (T-mixed q f.F) 14139 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1937 q (T-H) 14139 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(823:ℕ)=823:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\823=missDepth f i)\/(∃ j,e j=i/\429=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=14143) (JB:=16081) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 823 f.k (primaryDepth f) (missDepth f)
  (fun _=> 823) (fun _=> 429) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=378503609*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=282503:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=23427321661:=ufw hi hcharge wt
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
    2*(4819:ℤ)*((Az z).card-(A:ℤ))<=399946974:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x526f1e70055b1800*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4819 21895 (378503609*q) 23427321661 399946974
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.uAY1
end
