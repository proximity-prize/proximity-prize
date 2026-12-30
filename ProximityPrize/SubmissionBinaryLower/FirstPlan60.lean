import ProximityPrize.SubmissionBinaryLower.TailPayer47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAYl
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
private lemma uDcH:affineMoments 1048575 2576 16679 2577 = ![3321753,5704557152,0,5981653163379824,0xa066709fb588205c,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbp:affineMoments 1048575 2576 16679 16679 = ![39655556,355508249060,0,0x52c5eb7c97701ec,0xe2497e8abcbe3178ec,0,0,0]:=udB_m uDcH (by decide +kernel)
private lemma uDbq:affineMoments 1048575 2576 16679 16680 = ![39658132,355551214164,0,0x52c87b14db4ce04,0xe253ec2353946da894,0,0,0]:=udB_s uDbp (by decide +kernel)
lemma ufc:affineMoments 1048575 2576 16679 19256 = ![42976020,413740886460,2850618344,0x6054da164358244,0x11c68851ebffd9e9f08,0x2e950de224dd140b4,51217772026176,3672308666600]:=udB_t uDbq (by decide +kernel)
private lemma uBe2:affineMoments 1048575 2575 16675 2576 = ![3319176,5697918800,0,5974692356750600,0xa026bc709e6d19dc,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeX:affineMoments 1048575 2575 16675 16676 = ![39633726,355243623350,0,0x52b6259f91ee458,0xe213cd47346cdb1946,0,0,0]:=udB_m uBe2 (by decide +kernel)
private lemma uBem:affineMoments 1048575 2575 16675 19250 = ![42949038,413373751406,2847300456,0x603ef80e8916740,0x11c1582858cddd697e2,0x2e8430f39a116b0e4,51145345851600,3666610747800]:=udB_t uBeX (by decide +kernel)
lemma ufa:affineMoments 1048575 2575 16675 19251 = ![42949038,413373751406,2847300456,0x603ef80e8916740,0x11c1582858cddd697e2,0x2e8430f39a116b0e4,51145345851600,3666610747800]:=udB_s uBem (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,823,10949929643,168,154,427931,8454414191,(if q=1 then 19402246682 else 34578389668),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5605 26983 28743734139 215159624 q (702041830*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA5o:rankKerD 5605 2576=65202807615/\localMoment 5605 2576=304310361095900:=
 ubt.ubs' (by decide +kernel)
lemma uA5n:rankKerD 5605 2575=65182507865/\localMoment 5605 2575=304190109804940:=
 ubt.ubs' (by decide +kernel)
lemma uA5m:rankKerD 5604 2575=65156953110/\localMoment 5604 2575=304028311414920:=
 ubt.ubs' (by decide +kernel)
lemma uA5p:rankKerD 5606 2576=65228376157/\localMoment 5606 2576=304472280074466:=
 ubt.ubs' (by decide +kernel)
lemma uA63:rankKerD 6820 2576=100068949410/\localMoment 6820 2576=546724820074400:=
 ubt.ubs' (by decide +kernel)
lemma uA62:rankKerD 6818 2575=99973060621/\localMoment 6818 2575=546031443620138:=
 ubt.ubs' (by decide +kernel)
lemma uA7N:rankKerD 7065 2576=108021184645/\localMoment 7065 2576=607581586572900:=
 ubt.ubs' (by decide +kernel)
lemma uA7M:rankKerD 7062 2575=107886936003/\localMoment 7062 2575=606572619752022:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨5605,2576,1215,1460,1,16679,26983,28743734139,215159624,701933638,702041830,0x52619e72dbac8000,false,0,3,⟨true,823,10949929643,168,154,427931,8454414191,19402246682,0,0⟩,⟨true,823,10949929643,168,154,427931,8454414191,34578389668,0,0⟩,42976020,413740886460,2850618344,0x6054da164358244,0x11c68851ebffd9e9f08,0x2e950de224dd140b4,51217772026176,3672308666600,42949038,413373751406,2847300456,0x603ef80e8916740,0x11c1582858cddd697e2,0x2e8430f39a116b0e4,51145345851600,3666610747800,65202807615,304310361095900,65182507865,304190109804940,65156953110,304028311414920,65228376157,304472280074466,65156953110,304028311414920,100068949410,546724820074400,99973060621,546031443620138,108021184645,607581586572900,107886936003,606572619752022⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA5o,uA5n,uA5m,uA5p,uA5m,uA63,uA62,uA7N,uA7M⟩
private lemma _aw : _cfg.checkAW 20190311625 2576 20185068750 2575 21649437959 (-2430) 490 (-2428) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1e10c3daff248bec328) 0x6b1a8052446e6e 0xfee25aa8f2874e 0x7f6e15f3b63aca (-0x74f599b8979392) 4489796353770 (-0x8461a65fe9418) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1e112d4bfac93b5652e) 0x6b1a7ff38c7848 0xfee29f4e9479e2 0x7f6e5b0a0f56bc (-0x74f3fc76efb632) 4786030183928 (-0x84632ed59ca20) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1e1186246da59be35e6) 0x6b1a676c314240 0xfee2e4c351d4e2 0x7f6ea07eccb1bc (-0x74f40a785a5f32) 5084095970296 (-0x84601d7522b90) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x3c2187b546593d360ba) 0xd63500a1f9832e 0x1fdc4b54bcd79ce 0xfedc2be460bf4c (-0xe9eb336e637daa) 8979592701760 (-4657758012606384) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x3c225a973da29c0a4c6) 0xd634ffe48996e2 0x1fdc53e97115ef6 0xfedcb61112f730 (-0xe9e7f8eb13c2ea) 9572060362076 (-4657968712840128) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x3c230c48235b5d24636) 0xd634ced5d32ad2 0x1fdc5c9808c14f6 0xfedd40fa8dad30 (-0xe9e814ede914ea) 0x93f7777e15c (-4657547066848928) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:294641*1000000<=1000000*t+2377302*n₀+1188543*n₁-1089606*n₃-77161*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
