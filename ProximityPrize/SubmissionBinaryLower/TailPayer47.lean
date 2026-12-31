import ProximityPrize.SubmissionBinaryLower.ThinTotal69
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPd:affineMoments 1048575 2276 15267 15267 = ![32165238,263323685352,0,276114597755126004,2828816565541249153059,0,0,0]:=by
 apply udB 1048575 2276 15267 2277 6495 0 2276 0 2277 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAPe:affineMoments 1048575 2276 15267 15268 = ![32167514,263358433044,0,276151033313675954,2829372827213631239709,0,0,0]:=by
 rw[show (15268:ℕ)=15267+1 by decide,momentsNext,uAPd]
 decide+kernel
theorem ufc:affineMoments 1048575 2276 15267 17544 = ![34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950]:=by
 apply udB 1048575 2276 15267 15268 1138 1 2276 2 2274 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAEG:affineMoments 1048575 2275 15263 2276 = ![2591226,3930026100,0,4120925152794450,7032358773243728925,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEE:affineMoments 1048575 2275 15263 15264 = ![32145420,263105533630,0,275885849350555450,2825909054209055467375,0,0,0]:=by
 apply udB 1048575 2275 15263 2276 6494 0 2275 0 2276 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAEF:affineMoments 1048575 2275 15263 17538 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=by
 apply udB 1048575 2275 15263 15264 1137 1 2274 2 2274 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2275 15263 17539 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=by
 rw[show (17539:ℕ)=17538+1 by decide,momentsNext,uAEF]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1397,11210783449,149,97,427829,14359238704,(if q=1 then 25567925001 else 43957329007),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 5183 24371 26100086213 453485680 q (413599613*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem u0W:rankKerD 5187 2276=49785293922/\localMoment 5187 2276=212930144684803:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0V:rankKerD 5187 2275=49767600428/\localMoment 5187 2275=212835133075747:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0U:rankKerD 5186 2275=49746583341/\localMoment 5186 2275=212712709578915:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Y:rankKerD 5626 2276=59455078877/\localMoment 5626 2276=271387825542651:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0X:rankKerD 5624 2275=59387611800/\localMoment 5624 2275=270979136534625:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0a:rankKerD 6160 2276=72400242530/\localMoment 6160 2276=355879899684925:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Z:rankKerD 6158 2275=72322836111/\localMoment 6158 2275=355376819412543:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0c:rankKerD 6530 2276=82131181665/\localMoment 6530 2276=423720832574675:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0b:rankKerD 6527 2275=82019433978/\localMoment 6527 2275=422951308692627:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨5183,2276,983,1335,435,15267,24371,26100086213,453485680,413504021,413599613,5939999900000000000,true,129375780515,2,
  ⟨true,1397,11210783449,149,97,427829,14359238704,25567925001,0,0⟩,⟨true,1397,11210783449,149,97,427829,14359238704,43957329007,0,0⟩,
  34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950,
  34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850,
  49701220500,212440518795987,49683559386,212345722269843,49662560503,212223487530287,59271014745,270236555487907,59203692236,269829190805785,72553069667,356917523125071,72475548330,356413314009885,81805803795,421395351940207,81694349220,420628986828195⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 18395151225 2276 18389908350 2275 19428410197 (-1966) 704 (-1096)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-4260740441296005761496) 14362026388366752 34728265049635718 17362264573088808 (-15933159172090310) 474600215265824 (-1070970296152346)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-4260993544273698805832) 14362025103237168 34728450575601078 17362451652971510 (-15931911148583386) 473528635294374 (-1071042953718568)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-4261244989021458024854) 14361952445670946 34728638983782374 17362640061152806 (-15931978615195610) 473633668542950 (-1070897542752868)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-8521480872288890809366) 28724052742000272 69456530015285006 34724529104188952 (-31866318305648028) 949200429383248 (-2141940589714604)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-8521987078244276898038) 28724050171741104 69456901067215726 34724903263954356 (-31863822258634180) 947057269440348 (-2142085904847048)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-8522489967739795336082) 28723904856608660 69457277883578318 34725280080316948 (-31863957191858628) 947267335937500 (-2141795082915648)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:296909*1000000<=1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.u51
