import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.Slope77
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
private theorem uAmD:affineMoments 1048575 1056 14165 1057 = ![559153, 393643712, 0, 412764758488544, 327012879912548984, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1056 14165 14165 = ![14407755, 105788432510, 0, 110927098113750050, 1049316748161246779060, 0, 0, 0]:=udB_m uAmD (by decide +kernel)
private theorem uAmA:affineMoments 1048575 1056 14165 14166 = ![14408811, 105803390750, 0, 110942782949701010, 1049538923862492127460, 0, 0, 0]:=udB_s uAl9 (by decide +kernel)
theorem ufc:affineMoments 1048575 1056 14165 15222 = ![14966379, 113897884014, 196542544, 119430465831471762, 1172795077640830327596, 3028125758055498056, 2887848664800, 103823529040]:=udB_t uAmA (by decide +kernel)
private theorem uAay:affineMoments 1048575 1055 14161 1056 = ![558096, 392527520, 0, 411594348020240, 325776926458019960, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAav:affineMoments 1048575 1055 14161 14162 = ![14391479, 105643825352, 0, 110775466678556815, 1047657831715159149440, 0, 0, 0]:=udB_m uAay (by decide +kernel)
private theorem uAaw:affineMoments 1048575 1055 14161 15216 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=udB_t uAav (by decide +kernel)
theorem ufa:affineMoments 1048575 1055 14161 15217 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=udB_s uAaw (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4809, 1056, 526, 1742, 574, 14165, 18389, 19415026711, 414992991, 356768665, 356827465, 5936200000000000000, false, 0, 2,
   ⟨true,1539,9632202880,129,88,428077,15803310313,25182536834,0,0⟩, ⟨true,1539,9632202880,129,88,428077,15803310313,42589943722,0,0⟩,
   14966379, 113897884014, 196542544, 119430465831471762, 1172795077640830327596, 3028125758055498056, 2887848664800, 103823529040,
   14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520,
   21950587981, 78387001725144, 21931977955, 78312657445240, 21922383196, 78263847038608, 27811592060, 109917697667512, 27766126561, 109691213356800, 27294798740, 107004867652760, 27249999721, 106783312085408, 41887430452, 198071712255256, 41811059086, 197612421173588⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15960360075 1056 15955117200 1055 16409489223 (-1052) 2432 96 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1753347912845068869338) 5332861013133291 13690826057720556 6844705036438422 (-4667879009560350) 724389748075778 (-198914697071024) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1753353719971870141880) 5332860460057624 13690846439437844 6844726128167876 (-4667402764222928) 723404245295788 (-198921948515136) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1753378203723236127528) 5332853208613512 13690868142214676 6844747830944708 (-4667452936421840) 723402264814252 (-198907424996896) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3506695820776705514560) 10665722011318591 27381652077066298 13689410053691548 (-9335758006036626) 1448779494120744 (-397829393584480) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3506707435030308059644) 10665720905167257 27381692840500874 13689452237150456 (-9334805515361782) 1446808488560764 (-397843896472704) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3506756402533040030940) 10665706402279033 27381736246054538 13689495642704120 (-9334905859759606) 1446804527597692 (-397814849436224) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<= t)
  (row:328790000000<=1000000*t+1283490*(n₀+n₁)-875310*n₃-37302*tau+135650*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Slope77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice77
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
private theorem uAmD:affineMoments 1048575 1844 13647 1845 = ![1702935, 2093474760, 0, 2195164249729620, 3036460948438496865, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1844 13647 13647 = ![23471724, 170703632910, 0, 178995540766483134, 1637393689310776258455, 0, 0, 0]:=udB_m uAmD (by decide +kernel)
private theorem uAmA:affineMoments 1048575 1844 13647 13648 = ![23473568, 170728797978, 0, 179021928225961988, 1637753798970284178993, 0, 0, 0]:=udB_s uAl9 (by decide +kernel)
theorem ufc:affineMoments 1048575 1844 13647 15492 = ![25173736, 194976877048, 1045886374, 204447855646713736, 2000719384032409109728, 15977953551125825779, 15237779841648, 964568495670]:=udB_t uAmA (by decide +kernel)
private theorem uAay:affineMoments 1048575 1843 13643 1844 = ![1701090, 2090072580, 0, 2191596810537210, 3029882590567692825, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAav:affineMoments 1048575 1843 13643 13644 = ![23454390, 170536754080, 0, 178820555824170610, 1635427893937566455125, 0, 0, 0]:=udB_m uAay (by decide +kernel)
private theorem uAaw:affineMoments 1048575 1843 13643 15486 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=udB_t uAav (by decide +kernel)
theorem ufa:affineMoments 1048575 1843 13643 15487 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=udB_s uAaw (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4557, 1844, 884, 1343, 449, 13647, 21023, 22236716451, 408225431, 356750017, 356827465, 5936200000000000000, false, 0, 2,
   ⟨true,1539,11032124996,129,88,428077,15803321077,26329142903,0,0⟩, ⟨true,1539,11032124996,129,88,428077,15803321077,45009819265,0,0⟩,
   25173736, 194976877048, 1045886374, 204447855646713736, 2000719384032409109728, 15977953551125825779, 15237779841648, 964568495670,
   25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090,
   31604920827, 116854551475243, 31590853883, 116790411873667, 31575751470, 116713861816017, 38761849719, 154752096331315, 38710804430, 154482687790225, 46404906729, 198562712270075, 46346911010, 198236046977815, 55226532840, 253038978720845, 55140746193, 252516162417267⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16243475325 1844 16238232450 1843 17166773095 (-1768) 918 (-870) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2687624988447870248986) 8973036295310664 21548402506008666 10772983537961228 (-9479272160326042) 429886791764828 (-606510716523954) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2687791542194582380860) 8973035364660246 21548511668979312 10773093818510436 (-9478405962363588) 428997233776080 (-606549351413576) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2687930679577779641298) 8972996729770624 21548622887169200 10773205036700324 (-9478463710269876) 429051962184000 (-606472018728116) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-5375249969363808166118) 17946072565468614 43096804951615054 21545967045725004 (-18958544294080048) 859773582324540 (-1213021431347740) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-5375583076857232429866) 17946070704167778 43097023277556346 21546187606823420 (-18956811898155140) 857994466347044 (-1213098701126984) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-5375861351623626950742) 17945993434388534 43097245713936122 21546410043203196 (-18956927393967716) 858103923162884 (-1212944035756064) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<= t)
  (row:299558000000<=1000000*t+1200595*(n₀+n₁)-1056418*n₃-67597*tau+47809*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.JetPrice77
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
private theorem uB70 (t a b v e τ:ℤ)
  (an:0<=a) (bn:0<=b) (vn:0<=v) (d:τ<=t)
  (cash:1000000*t+1241726*(a+b)+71386*(e+v)<=308108154310+1098115*v+54409*τ)
  (up:2097163+11*v<=7*t+8*(a+b))
  (tg:¬ (962698*t+1283490*(a+b)+135650*(e+v)<=328790000000+1010960*v /\
    932403*t+1200595*(a+b)+47809*(e+v)<=299558000000+1104227*v /\
    945591*t+1241726*(a+b)+71386*(e+v)<=308108154310+1098115*v)):
  328790000000<=1000000*t+1283490*(a+b)-875310*v-37302*τ+135650*e \/
  299558000000<=1000000*t+1200595*(a+b)-1056418*v-67597*τ+47809*e:=by
 by_contra! bad
 apply tg
 refine ⟨?_,?_,?_⟩ <;> linarith only[an,bn,vn,d,cash,bad.1,bad.2]
theorem uB72 (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529289)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=321973000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (cap: ∀ i,f.k i<=3)
  (up:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=328790000000+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)<=299558000000+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308108154310+1098115*count f.k 3))):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases cash:1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308108154310+1098115*count f.k 3+54409*den.natDegree
 case neg=>exact uBPl hq window plane tight42 native gap cap up den red cash
 have row:=uB70 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 .have pass:=Slope77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Slope77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=JetPrice77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailBridge47
section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
open ubQ.ub2 ucP ubY.ubh ucn
theorem uDhk {u₀ u₁:I-> K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i<=3):
  (tags47 d.D).card<= exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ uc1.exceptions f ∪ uc1.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  .refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card<=(uc1.exceptions f).card+count f.k 3 at this
 omega
def uAYD {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,¬ ujH D /\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
 1000*cost D+1300*(2*D.n0+D.n1)<=318338000+1197*D.n3/\D.gj 1≠0 /\
 1000*cost D+1278*(2*D.n0+D.n1)<=317310000+1210*D.n3
theorem uCiC (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529289)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=321973000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:ubh d.D) (ab:uAYD s):
  FamilyPayment u₀ u₁ q S P Az (uhT q)\/ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=uDhk d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:uAZU d.D
 .by_cases ip:962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=328790000000+1010960*count f.k 3
  case neg=>exact Or.inl (uB72 hq window plane tight42 native gap cap (by omega) (fun h=>ip h.1))
  have hs:962698*cost d.D+1283490*(d.D.n0+d.D.n1)+135650*(tags47 d.D).card<=328790000000+1010960*d.D.n3:=by
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2]
   norm_num[wY]
   omega
  have strong:986882*cost d.D+1351504*(d.D.n0+d.D.n1)+514859*(tags47 d.D).card<=441274651848+324780*d.D.n3:=by
   have r:=sm.2.2.2.2.2.2.2
   rw[d.weight,stable] at r
   rw[cost,d.weight]
   norm_num[wY]
   clear * - r w wl
   omega
  exact Or.inr ⟨t,t.deriv_zero (by rw[counts.2.2.2];omega) hs strong,ng,up,sh,mid,sm⟩
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 .exact paid
 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)<=529289:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285944:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)<=321973000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874<=426595:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card<=95315:=by clear * - cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)<=uhT q:=by
  unfold uhT escapeReserve denominatorReserve
  clear * - hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ)<295388000000
 case neg=>
  have row:295388000000<=1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=le_of_not_gt small0
  have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   u51.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<301328810065
 case neg=>
  have row:301328810065<=1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ):=le_of_not_gt small1
  have pass:=uAY0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAY0.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ)<301189647058
 case neg=>
  have row:301189647058<=1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ):=le_of_not_gt hotRow75
  have pass:=HotPrice75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   HotPrice75.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ)<294562521895
 case neg=>
  have row:294562521895<=1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ):=le_of_not_gt direct76
  have pass:=Direct76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Direct76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<441274651848
 case neg=>
  have row:441274651848<=1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ):=le_of_not_gt tagRow76
  have pass:=Tag76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1148640*(count f.k 1:ℤ)-
   1098530*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<286963*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=317310000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=uAQ0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uzP)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAQ0.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 by_cases uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
   1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<287443*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=317310000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=MuAb75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uz75)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   MuAb75.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 have small2:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<298294546782):=by
  intro fin
  apply sm
  have hit:(↑(tags47 d.D).card:ℤ)<=(↑(exceptionalCount f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact ⟨by linarith only [hit,small0],by linarith only [hit,small1],by linarith only [hit,fin],uzP,uz75,by linarith only [hit,hotRow75],by linarith only [hit,tagRow76],by linarith only [hit,direct76]⟩
 have row:298294546782<=1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ):=le_of_not_gt small2
 have pass:=uAY1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAY1.ugZ hq f window cap upper cf den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65
