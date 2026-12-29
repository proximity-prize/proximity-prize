import ProximityPrize.SubmissionBinaryLower.TailCapture49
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1938 14143 14143 = ![25538284,192647794298,0,202005636772849082,1915329352400437226573,0,0,0]:=by
 apply udB 1048575 1938 14143 1939 6102 0 1938 0 1939 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 1938 14143 14144 = ![25540222,192675203432,0,202034377303656179,1915735829727641999444,0,0,0]:=by
 rw[show (14144:ℕ)=14143+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 1938 14143 16082 = ![27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330]:=by
 apply udB 1048575 1938 14143 14144 969 1 1938 2 1936 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 1937 14139 1938 = ![1878891,2426274578,0,2544129652489061,3696620385066605633,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1937 14139 14140 = ![25520266,192467470566,0,201816553844843292,1913124437754512909808,0,0,0]:=by
 apply udB 1048575 1937 14139 1938 6101 0 1937 0 1938 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 1937 14139 16076 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 apply udB 1048575 1937 14139 14140 968 1 1936 2 1936 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1937 14139 16077 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 rw[show (16077:ℕ)=16076+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1524,10944133135,137,89,428156,15690817604,(if q=1 then 26632853587 else 45421391632),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4819 21895 23427321661 399946974 q (378503609*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 4819 1938=37185425390∧localMoment 4819 1938=145221857045565:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 4819 1937=37169660079∧localMoment 4819 1937=145146029459047:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 4818 1937=37152863407∧localMoment 4818 1937=145056058056844:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 5248 1938=44752096073∧localMoment 5248 1938=187388045742340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 5246 1937=44695928773∧localMoment 5246 1937=187077096699228:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 5642 1938=52330021198∧localMoment 5642 1938=232697031069412:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 5640 1937=52267272916∧localMoment 5640 1937=232329461917460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 6048 1938=60768370873∧localMoment 6048 1938=286495708734340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 6045 1937=60676965076∧localMoment 6045 1937=285921984513425:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4819, 1938, 823, 1229, 429, 14143, 21895, 23427321661, 399946974, 378422213, 378503609, 5939999900000000000, false, 0, 2,
   ⟨true,1524,10944133135,137,89,428156,15690817604,26632853587,0,0⟩, ⟨true,1524,10944133135,137,89,428156,15690817604,45421391632,0,0⟩,
   27418144, 220448730528, 1214076250, 231157001052068832, 2346855745311124899488, 19238647909682748665, 18347423574080, 1176743170330,
   27396250, 220204206670, 1212198328, 230900599482574420, 2343546928909230949940, 19203169882837621340, 18313589055344, 1174316895752,
   37185425390, 145221857045565, 37169660079, 145146029459047, 37152863407, 145056058056844, 44752096073, 187388045742340, 44695928773, 187077096699228, 52330021198, 232697031069412, 52267272916, 232329461917460, 60768370873, 286495708734340, 60676965076, 285921984513425⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 16862134575 1938 16856891700 1937 17685503351 (-1646) 812 (-788) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3082976081187415759028) 10367129239109580 25421836597797802 12709549096425312 (-11460784888775118) 415555830641414 (-710619627432212) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3083100005433541363226) 10367128225448330 25421948652517360 12709662394098598 (-11459920795272838) 414652836433076 (-710664478770348) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3083251312155553155057) 10367083374110194 25422063021723004 12709776763304242 (-11459977215561406) 414707589126908 (-710574706610962) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6165952154229615133814) 20734258450822910 50843673128416666 25419098159265030 (-22921569747263654) 831111660184588 (-1421239252986502) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6166200002721866342210) 20734256423500410 50843897237855782 25419324754611602 (-22919841560259094) 829305671767912 (-1421328955662774) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6166502616165889925872) 20734166720824138 50844125976267070 25419553493022890 (-22919954400836230) 829415177155576 (-1421149411344002) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:297676541879≤1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAY1
