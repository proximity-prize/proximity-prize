import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftQ80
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
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufc0:affineMoments 1048575 5440 27743 5441 = ![14804961,53692658560,0,56300752603222720,229721145809299503280,0,0,0]:=uel' (by decide+kernel)
private theorem ufc1:affineMoments 1048575 5440 27743 27743 = ![136138992,2066806239472,0,2167200995709789520,40526095747865795686960,0,0,0]:=udB_m ufc0 (by decide+kernel)
private theorem ufc2:affineMoments 1048575 5440 27743 27744 = ![136144432,2066957161392,0,2167359248647259440,40530486159110023677520,0,0,0]:=udB_s ufc1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 5440 27743 33184 = ![150941232,2504303711952,26838928160,2625949854237649200,54110481164354167565280,857315834349960776080,817600976419840,73008592476960]:=udB_t ufc2 (by decide+kernel)
private theorem ufa0:affineMoments 1048575 5439 27739 5440 = ![14799520,53663059520,0,56269715804654240,229552305625086972080,0,0,0]:=uel' (by decide+kernel)
private theorem ufa1:affineMoments 1048575 5439 27739 27740 = ![136100370,2065983516170,0,2166338308789088840,40505520836924697588230,0,0,0]:=udB_m ufa0 (by decide+kernel)
private theorem ufa2:affineMoments 1048575 5439 27739 33178 = ![150891730,2503105182570,26824131360,2624693106500997480,54076541178858821810870,856716608203490457680,817029509212480,72954929417440]:=udB_t ufa1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 5439 27739 33179 = ![150891730,2503105182570,26824131360,2624693106500997480,54076541178858821810870,856716608203490457680,817029509212480,72954929417440]:=udB_s ufa2 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨9344,5440,0,1747,0,27743,49503,53108657483,467840000,400592535,400821015,5939900000000000000,false,0,2,⟨true,1440,14162277172,240,106,427820,14813672694,28973852714,0,0⟩,⟨true,1440,14162277172,240,106,427820,14813672694,50542018953,0,0⟩,150941232,2504303711952,26838928160,2625949854237649200,54110481164354167565280,857315834349960776080,817600976419840,73008592476960,150891730,2503105182570,26824131360,2624693106500997480,54076541178858821810870,856716608203490457680,817029509212480,72954929417440,363607533920,2995623074084080,363556251520,2995052321336880,363469392224,2994102559050832,363607533920,2995623074084080,363382543807,2993153000049778,363607533920,2995623074084080,363382543807,2993153000049778,531987827806,4984983151331000,531592785304,4980033091170592⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-17394429038047778172114) 60443596922486060 139168226167209002 69579755240744746 (-66955229018587806) 0 (-5927050290134240)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-17393914297516676277860) 60443591339492050 139168213312838240 69579748813961888 (-66948169595387644) 0 (-5928042782994560)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-17392053022160566337220) 60442598846631730 139168213312838240 69579748813961888 (-66950082496098044) 0 (-5926057249792320)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-34788858032678360673822) 120887193694080390 278336451987002578 139159510307792658 (-133910457870030822) 0 (-11854100565471680)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-34787828551616156885314) 120887182528092370 278336426278261054 139159497454226942 (-133896339023630498) 0 (-11856085551192320)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-34784106000903937004034) 120885197542371730 278336426278261054 139159497454226942 (-133900164825051298) 0 (-11852114484787840)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (row:uARE80q t n₀ n₁ n₃ E tau):
  udx q t n₀ n₁ n₃ E tau:=by
 obtain⟨upper,row⟩:=row
 refine⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,upper]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,upper]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,upper]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,upper]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,upper]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,upper]
theorem pay{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98754)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (row:uARE80q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have pass:=cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 53108657483 467840000 5939900000000000000 ⟨true,1440,14162277172,240,106,427820,14813672694,(if q=1 then 28973852714 else 50542018953),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((9344:ℤ)*1476501+1747*(count f.k 3:ℤ)+0*(exceptionalCount f:ℤ))-1+5440*((f.WF:ℤ)-1048574)<=(53108657483:ℤ)
   change count f.k 3<=98754 at n3
   omega
 . right;change 2*(0:ℤ)*(exceptionalCount f:ℤ)+5440*86000<=(467840000:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.ut2.LiftQ80
