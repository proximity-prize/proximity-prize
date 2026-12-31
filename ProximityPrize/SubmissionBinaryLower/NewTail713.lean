import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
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
private theorem uAPf:affineMoments 1048575 1938 14143 1939 = ![1880830,2430032360,0,2548069966870820,3704256714338454575,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPd:affineMoments 1048575 1938 14143 14143 = ![25538284,192647794298,0,202005636772849082,1915329352400437226573,0,0,0]:=by
 apply udB 1048575 1938 14143 1939 6102 0 1938 0 1939 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAPe:affineMoments 1048575 1938 14143 14144 = ![25540222,192675203432,0,202034377303656179,1915735829727641999444,0,0,0]:=by
 rw[show (14144:ℕ)=14143+1 by decide,momentsNext,uAPd]
 decide+kernel
theorem ufc:affineMoments 1048575 1938 14143 16082 = ![27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330]:=by
 apply udB 1048575 1938 14143 14144 969 1 1938 2 1936 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAEG:affineMoments 1048575 1937 14139 1938 = ![1878891,2426274578,0,2544129652489061,3696620385066605633,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEE:affineMoments 1048575 1937 14139 14140 = ![25520266,192467470566,0,201816553844843292,1913124437754512909808,0,0,0]:=by
 apply udB 1048575 1937 14139 1938 6101 0 1937 0 1938 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAEF:affineMoments 1048575 1937 14139 16076 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 apply udB 1048575 1937 14139 14140 968 1 1936 2 1936 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 1937 14139 16077 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 rw[show (16077:ℕ)=16076+1 by decide,momentsNext,uAEF]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1295,10713690464,140,102,427824,13308789546,(if q=1 then 24020382858 else 41387464219),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 4814 21895 23436436975 420269984 q (446256429*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem u0W:rankKerD 4819 1938=37185425390/\localMoment 4819 1938=145221857045565:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0V:rankKerD 4819 1937=37169660079/\localMoment 4819 1937=145146029459047:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0U:rankKerD 4818 1937=37152863407/\localMoment 4818 1937=145056058056844:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Y:rankKerD 5248 1938=44752096073/\localMoment 5248 1938=187388045742340:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0X:rankKerD 5246 1937=44695928773/\localMoment 5246 1937=187077096699228:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0a:rankKerD 5642 1938=52330021198/\localMoment 5642 1938=232697031069412:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Z:rankKerD 5640 1937=52267272916/\localMoment 5640 1937=232329461917460:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0c:rankKerD 6048 1938=60768370873/\localMoment 6048 1938=286495708734340:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0b:rankKerD 6045 1937=60676965076/\localMoment 6045 1937=285921984513425:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨4814,1938,832,1277,428,14143,21895,23436436975,420269984,446175033,446256429,5939999900000000000,true,89158296864,2,
  ⟨true,1295,10713690464,140,102,427824,13308789546,24020382858,0,0⟩,⟨true,1295,10713690464,140,102,427824,13308789546,41387464219,0,0⟩,
  27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330,
  27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752,
  37101442300,144772141355620,37085715469,144696545765532,37068938172,144606760983329,44641348598,186748096205412,44585279116,186437964986260,52410040540,233191041846372,52347223854,232822867982772,61699514330,292637253388277,61607169972,292054294448404⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 16862134575 1938 16856891700 1937 17705412555 (-1664) 890 (-808)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-3664205607763489622124) 12223302434034580 29938645107845062 14967602726376242 (-13481622951775682) 493611940157352 (-837854138672252)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-3664337220853627221034) 12223301420373330 29938758418030416 14967717278081574 (-13480735338391050) 492714096168528 (-837898990010388)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-3664489910929130194121) 12223256569035194 29938874037932112 14967832897983270 (-13480797178362510) 492770238524640 (-837809217851002)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-7328411207315110244318) 24446604840672910 59877290148588686 29935205419205640 (-26963245873335024) 987223879207896 (-1675708275466582)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-7328674433495385442138) 24446602813350410 59877516768959394 29935434522616304 (-26961470646565760) 985428191230248 (-1675797978142854)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-7328979813646391388312) 24446513110674138 59877748008762786 29935665762419696 (-26961594326508680) 985540475942472 (-1675618433824082)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:299859947934<=1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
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
end ProximityPrize.SubmissionBinaryLower.uAY1
