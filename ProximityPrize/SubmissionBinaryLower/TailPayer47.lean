import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u51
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
private theorem uAPf:affineMoments 1048575 2276 15267 2277 = ![2593503,3935208552,0,4126359339809124,7044726982889126949,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPd:affineMoments 1048575 2276 15267 15267 = ![32165238,263323685352,0,276114597755126004,2828816565541249153059,0,0,0]:=udB_m uAPf (by decide +kernel)
private theorem uAPe:affineMoments 1048575 2276 15267 15268 = ![32167514,263358433044,0,276151033313675954,2829372827213631239709,0,0,0]:=udB_s uAPd (by decide +kernel)
theorem ufc:affineMoments 1048575 2276 15267 17544 = ![34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950]:=udB_t uAPe (by decide +kernel)
private theorem uAEG:affineMoments 1048575 2275 15263 2276 = ![2591226,3930026100,0,4120925152794450,7032358773243728925,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEE:affineMoments 1048575 2275 15263 15264 = ![32145420,263105533630,0,275885849350555450,2825909054209055467375,0,0,0]:=udB_m uAEG (by decide +kernel)
private theorem uAEF:affineMoments 1048575 2275 15263 17538 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=udB_t uAEE (by decide +kernel)
theorem ufa:affineMoments 1048575 2275 15263 17539 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1574,10633762830,157,90,428075,16229441174,(if q=1 then 26861106852 else 45608591448),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5187 24371 26085981253 433076434 q (349573908*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 5187 2276=49785293922/\localMoment 5187 2276=212930144684803:=
 ubt.ubs' (by decide +kernel)
theorem u0V:rankKerD 5187 2275=49767600428/\localMoment 5187 2275=212835133075747:=
 ubt.ubs' (by decide +kernel)
theorem u0U:rankKerD 5186 2275=49746583341/\localMoment 5186 2275=212712709578915:=
 ubt.ubs' (by decide +kernel)
theorem u0Y:rankKerD 5626 2276=59455078877/\localMoment 5626 2276=271387825542651:=
 ubt.ubs' (by decide +kernel)
theorem u0X:rankKerD 5624 2275=59387611800/\localMoment 5624 2275=270979136534625:=
 ubt.ubs' (by decide +kernel)
theorem u0a:rankKerD 6160 2276=72400242530/\localMoment 6160 2276=355879899684925:=
 ubt.ubs' (by decide +kernel)
theorem u0Z:rankKerD 6158 2275=72322836111/\localMoment 6158 2275=355376819412543:=
 ubt.ubs' (by decide +kernel)
theorem u0c:rankKerD 6530 2276=82131181665/\localMoment 6530 2276=423720832574675:=
 ubt.ubs' (by decide +kernel)
theorem u0b:rankKerD 6527 2275=82019433978/\localMoment 6527 2275=422951308692627:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5187,2276,975,1343,439,15267,24371,26092872939,437986711,361739954,361835546,5939999900000000000,false,0,2,⟨true,1574,10636541222,157,90,428075,16413246091,27047690161,0,0⟩,⟨true,1574,10636541222,157,90,428075,16413246091,45889855620,0,0⟩,34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950,34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850,49785293922,212930144684803,49767600428,212835133075747,49746583341,212712709578915,59455078877,271387825542651,59387611800,270979136534625,72451166697,356225549696003,72373721980,355722093314105,82131181665,423720832574675,82019433978,422951308692627⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18395151225 2276 18389908350 2275 19409147159 (-1950) 736 (-1072) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3706329021833015573170) 12564093039992208 30407381986547666 15202186832490030 (-13959542646055832) 412875459782310 (-936896807384450) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3706573575658020993602) 12564091754862624 30407565974653314 15202372375860116 (-13958293435570260) 411786024998212 (-936969464950672) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3706823174366128220896) 12564019097296402 30407752849502514 15202559250709316 (-13958363968846676) 411888758248644 (-936824053984972) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-7412658033422673920942) 25128186045251184 60814763889036086 30404373622954988 (-27919085253520344) 825750918423220 (-1873793612178812) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-7413147141072684761806) 25128183474992016 60815131865247382 30404744709695160 (-27916586832549200) 823572048855024 (-1873938927311256) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-7413646338488899216394) 25128038159859572 60815505614945782 30405118459393560 (-27916727899102032) 823777515355888 (-1873648105379856) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:295388*1000000<=1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.u51
