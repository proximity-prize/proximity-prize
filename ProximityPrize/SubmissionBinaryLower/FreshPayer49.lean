import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAC0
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
private theorem u8s:affineMoments 1048575 2800 18735 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uDb6:affineMoments 1048575 2800 18735 18735 = ![48547368,487805129856,0,511500197914887600,6430989556672205652300,0,0,0]:=by
 apply udB 1048575 2800 18735 2801 7967 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uDb7:affineMoments 1048575 2800 18735 18736 = ![48550168,487857587856,0,511555204058319000,6432020096769392931300,0,0,0]:=by
 rw[show (18736:ℕ)=18735+1 by decide,momentsNext,uDb6]
 decide+kernel
theorem ufc:affineMoments 1048575 2800 18735 21536 = ![52470168,564959414056,3660626200,592402244148650200,8023977356175185716400,77287963313437753100,73707623203200,5125791346200]:=by
 apply udB 1048575 2800 18735 18736 1400 1 2800 2 2798 2 (-2) (by decide) _ _ uDb7
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem u6V:affineMoments 1048575 2799 18731 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uBek:affineMoments 1048575 2799 18731 18732 = ![48523034,487476227210,0,511155318879221184,6425608524766471526010,0,0,0]:=by
 apply udB 1048575 2799 18731 2800 7966 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBeu:affineMoments 1048575 2799 18731 21530 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 apply udB 1048575 2799 18731 18732 1399 1 2798 2 2798 2 (-2) (by decide) _ _ uBek
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2799 18731 21531 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 rw[show (21531:ℕ)=21530+1 by decide,momentsNext,uBeu]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1646,10949542934,188,90,427836,16927556631,(if q=1 then 27875002413 else 47287336434),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 6400 29935 32164445727 534693888 q (350600234*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uA6b:rankKerD 6400 2800=93288109400/\localMoment 6400 2800=492007170018100:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA6Y:rankKerD 6399 2799=93229229400/\localMoment 6399 2799=491599431563100:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA6a:rankKerD 6400 2799=93261144400/\localMoment 6400 2799=491828734688100:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨6400,2800,1193,1568,496,18735,29935,32164445727,534693888,350482634,350600234,5936200000000000000,true,235134873043,2,
  ⟨true,1646,10949542934,188,90,427836,16927556631,27875002413,0,0⟩,⟨true,1646,10949542934,188,90,427836,16927556631,47287336434,0,0⟩,
  52470168,564959414056,3660626200,592402244148650200,8023977356175185716400,77287963313437753100,73707623203200,5125791346200,
  52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800,
  93288109400,492007170018100,93261144400,491828734688100,93229229400,491599431563100,109813266256,614846532897380,109711716135,614091861269670,135363784221,819894678872988,135246281164,818953716741740,150236277096,947069442059988,150069106005,945662475890580⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uA6b,uA6a,uA6Y,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 22581062625 2800 22575819750 2799 23903017471 (-2386) 750 (-1394)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-5455398539600334840588) 18378826624128810 44737821158714864 22366973492064864 (-20639625108625236) 572176089292352 (-1373814827373800)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-5455829748110776169926) 18378824683840152 44738162834060612 22367317529120612 (-20637402477206770) 570399714997022 (-1373950125503200)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-5456305301146274666126) 18378689385710752 44738508899500612 22367663594560612 (-20637511257206770) 570601900757022 (-1373679384204400)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-10910797063637200247538) 36757653195817386 89475642189780926 44733946920310926 (-41279250158360116) 1144352176950880 (-2747629650827600)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-10911659480658082906214) 36757649315240070 89476325540472422 44734634994422422 (-41274804895523184) 1140799428360220 (-2747900247086400)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-10912610586729079898614) 36757378718981270 89477017671352422 44735327125302422 (-41275022455523184) 1141203799880220 (-2747358764488800)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:296892*1000000<=1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAC0
