import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.FreshPayer49
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 34000
open Residual6477
namespace JetFinish6477
namespace RowI
private theorem ufc0:affineMoments 1048575 1670 15335 1671=![1396956,1555277680,0,1630824515667160,0x1c5a3fb15f079402,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1670 15335 15335=![24222668,195630897376,0,0x2d8c7f7637232a8,0x7218cd7cf9aaee3512,0,0,0]:=by
 apply udB 1048575 1670 15335 1671 6832 0 1670 0 1671 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 1670 15335 15336=![24224338,195656506826,0,0x2d8e063b07629ef,0x721e847c73137fb323,0,0,0]:=by
 rw[show (15336:ℕ)=15335+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 1670 15335 17006=![25618788,217817338356,776940780,0x32b6e956da99fbc,0x86269a3f693fe1f1fc,0xb6d1fd7996ccb3de,12563326473280,648939611980]:=by
 apply udB 1048575 1670 15335 15336 835 1 1670 2 1668 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1669 15331 1670=![1395285,1552487110,0,1627898395124695,0x1c48e3562ff0477c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1669 15331 15332=![24203994,195437921380,0,0x2d80fee28cea822,0x71f6331b0ebadea6f5,0,0,0]:=by
 apply udB 1048575 1669 15331 1670 6831 0 1669 0 1670 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1669 15331 17000=![25596774,217566177890,775546330,0x32a7f0f055db6fc,0x85f559353860f9b170,0xb670fd311ad4a12d,12537287910100,647387124870]:=by
 apply udB 1048575 1669 15331 15332 834 1 1668 2 1668 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1669 15331 17001=![25596774,217566177890,775546330,0x32a7f0f055db6fc,0x85f559353860f9b170,0xb670fd311ad4a12d,12537287910100,647387124870]:=by
 rw[show (17001:ℕ)=17000+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 5184 1670=38444522435/\localMoment 5184 1670=155480356350915:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5184 1669=38424907060/\localMoment 5184 1669=155386696800815:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5183 1669=38408991299/\localMoment 5183 1669=155296980911392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5736 1670=47744753951/\localMoment 5736 1670=210507461363635:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5734 1669=47684517585/\localMoment 5734 1669=210161217143115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5944 1670=51513261655/\localMoment 5944 1670=234211193195155:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5942 1669=51449553977/\localMoment 5942 1669=233834538175723:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6813 1670=68821094681/\localMoment 6813 1670=352517813228988:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6810 1669=68720600035/\localMoment 6810 1669=351841442884115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨5184,1670,760,1629,552,15335,330058236,23354727319,458245999,5936200000000000000,85134639500,2453088,23420226100⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1749,9341868442,160,83,428082,17978357919,(if q=1 then 27318129209 else 45648172579),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (ec:E+3*n₃<=285962) (ht:tau<=t)
 (sh:1000*t+1278*(n₀+n₁)<=317345000+1210*n₃)
 (row:325577000000+1164833*n₃<=1000000*t+1314982*(n₀+n₁)+74678*(E+n₃)):
 plan.Pass q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  clear * - hn0 hn1 hv he ht ec sh row
  constructor <;> norm_num <;> omega
 all_goals have pop:n₀+n₁+n₃+E<=2097152:=by clear * - sh hz ht ec he hv;omega
 all_goals clear * - hq row hn0 hn1 hv he hz ht pop
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;> omega
end RowI
namespace RowII
private theorem ufc0:affineMoments 1048575 1798 13918 1799=![1619100,1940761200,0,2035032704909400,0x26174fe9296c6fa2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1798 13918 13919=![23416920,173238932700,0,0x2855d582e5d11bc,0x5bd5fcfd23afff7a86,0,0,0]:=by
 apply udB 1048575 1798 13918 1799 6060 0 1798 0 1799 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 1798 13918 15717=![25033322,196705588135,969572399,0x2dcc8de30d80028,0x6f37d3aead519e2eb7,0xd10ef1ceca306089,14366397235683,871888586401]:=by
 apply udB 1048575 1798 13918 13919 899 1 1797 2 1797 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1797 13914 1798=![1617301,1937526598,0,2031640983734551,0x2601a586a1a5dd1c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1797 13914 13914=![23395811,173018614932,0,0x2848b3bb8c6802f,0x5baf9c31adb224de40,0,0,0]:=by
 apply udB 1048575 1797 13914 1798 6058 0 1797 0 1798 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1797 13914 13915=![23397608,173043618390,0,0x284a31413505ae3,0x5bb4ac36d69abdb988,0,0,0]:=by
 rw[show (13915:ℕ)=13914+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 1797 13914 15711=![25012212,196477172646,967954200,0x2dbef08c045af6b,0x6f0e07eb21a5d2aa17,0xd0a563ca7d0088bf,14338062567596,869947828796]:=by
 apply udB 1048575 1797 13914 13915 898 1 1797 2 1795 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1797 13914 15712=![25012213,196477188357,967955997,0x2dbef0c96356b07,0x6f0e08d688297d74fb,0xd0a57eb738d076cb,14338090800263,869951058005]:=by
 rw[show (15712:ℕ)=15711+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 4655 1798=32420340624/\localMoment 4655 1798=121384802014686:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4655 1797=32405421131/\localMoment 4655 1797=121316580292720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4654 1797=32390301909/\localMoment 4654 1797=121238695267067:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5119 1798=39827189560/\localMoment 5119 1798=161276028638030:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5117 1797=39774997730/\localMoment 5117 1797=160997288678346:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5476 1798=46053128545/\localMoment 5476 1798=197327406216827:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5474 1797=45995228999/\localMoment 5474 1797=197001430258627:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6061 1798=57246396865/\localMoment 6061 1798=267408360687692:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6058 1797=57158426667/\localMoment 6058 1797=266862942320339:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨4655,1798,821,1406,464,13918,361197512,22336880799,418701999,5936200000000000000,83901019490,2099136,18313431560⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1599,8934706381,160,89,428076,16428791873,(if q=1 then 25361401102 else 42509497447),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (ec:E+3*n₃<=285962) (ht:tau<=t)
 (sh:1000*t+1278*(n₀+n₁)<=317345000+1210*n₃)
 (earlier:1000000*t+1314982*(n₀+n₁)+74678*(E+n₃)<=325577000000+1164833*n₃)
 (row:322107000000+1179217*n₃<=1000000*t+1292194*(n₀+n₁)+56127*(E+n₃)):
 plan.Pass q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  clear * - hn0 hn1 hv he ht ec sh row earlier
  constructor <;> norm_num <;> omega
 all_goals have pop:n₀+n₁+n₃+E<=2097152:=by clear * - sh hz ht ec he hv;omega
 all_goals clear * - hq row hn0 hn1 hv he hz ht pop
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;> omega
end RowII
namespace RowIII
private theorem ufc0:affineMoments 1048575 1127 15231 1128=![636756,478416008,0,501654826380596,0x5e2e168ed90eb3e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1127 15231 15232=![16539016,130550955204,0,0x1e656f742ac482c,0x4b7c18691c4791cd12,0,0,0]:=by
 apply udB 1048575 1127 15231 1128 7052 0 1127 0 1128 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 1127 15231 16358=![17174080,140462504896,238889908,0x20b4358c7356280,0x5447cc6d5a37d6c540,0x36e84651972f8c82,3773206295000,134674106252]:=by
 apply udB 1048575 1127 15231 15232 563 1 1126 2 1126 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 1127 15231 16359=![17174080,140462504896,238889908,0x20b4358c7356280,0x5447cc6d5a37d6c540,0x36e84651972f8c82,3773206295000,134674106252]:=by
 rw[show (16359:ℕ)=16358+1 by decide,momentsNext,ufc2]
 decide +kernel
private theorem ufa0:affineMoments 1048575 1126 15227 1127=![635628,477144752,0,500321819756024,0x5dd8b13cf28f21a,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1126 15227 15227=![16519278,130349812502,0,0x1e5972434ec4d2a,0x4b57f3d4d972d71e60,0,0,0]:=by
 apply udB 1048575 1126 15227 1127 7050 0 1126 0 1127 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1126 15227 15228=![16520404,130366958104,0,0x1e5a77e23fd0409,0x4b5bc06a282a046085,0,0,0]:=by
 rw[show (15228:ℕ)=15227+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa:affineMoments 1048575 1126 15227 16354=![17154342,140258186874,238254844,0x20a807e802f8bce,0x542236ac6e14b15742,0x36bee9d9f91b5416,3762103471088,134196961500]:=by
 apply udB 1048575 1126 15227 15228 563 1 1126 2 1124 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem loc0:rankKerD 5175 1127=27150186976/\localMoment 5175 1127=104243667637650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5175 1126=27128598900/\localMoment 5175 1126=104151030714750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5174 1126=27117574126/\localMoment 5174 1126=104090704991399:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5802 1127=34512462985/\localMoment 5802 1127=146881737421916:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5800 1126=34459825775/\localMoment 5800 1126=146599648292875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5693 1127=33168916777/\localMoment 5693 1127=138761892745394:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5691 1126=33117900942/\localMoment 5691 1126=138492650146746:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 7063 1127=52003525392/\localMoment 7063 1127=264917272895954:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 7060 1126=51915129305/\localMoment 7060 1126=264345092633875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨5175,1127,518,1888,627,15231,332392287,20859834099,455065999,5936200000000000000,48306133771,2199516,20688084032⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1737,8343938663,160,84,428081,17853760834,(if q=1 then 26195602345 else 43465412635),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (ec:E+3*n₃<=285962) (ht:tau<=t)
 (sh:1000*t+1278*(n₀+n₁)<=317345000+1210*n₃)
 (earlier:1000000*t+1314982*(n₀+n₁)+74678*(E+n₃)<=325577000000+1164833*n₃)
 (row:341761000000+1049620*n₃<=1000000*t+1334532*(n₀+n₁)+141921*(E+n₃)):
 plan.Pass q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  clear * - hn0 hn1 hv he ht ec sh row earlier
  constructor <;> norm_num <;> omega
 all_goals have pop:n₀+n₁+n₃+E<=2097152:=by clear * - sh hz ht ec he hv;omega
 all_goals clear * - hq row hn0 hn1 hv he hz ht pop
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;> omega
end RowIII
namespace save1
private theorem ufc0:affineMoments 1048575 1400 14651 1401=![982101,916627600,0,961152327356200,0xe0249a335392dda,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1400 14651 14651=![19538726,149842824850,0,0x22e351ae48340e6,0x536d3389da80bf6002,0,0,0]:=by
 apply udB 1048575 1400 14651 1401 6625 0 1400 0 1401 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 1400 14651 14652=![19540126,149863336250,0,0x22e48aa8dbb54da,0x53719308a3fd1d4d3e,0,0,0]:=by
 rw[show (14652:ℕ)=14651+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 1400 14651 16052=![20520126,164679139350,457823100,0x2657a1a51df686a,0x602e9335d1569a895c,0x6645e5bf1cd1a9ee,7028156741200,320590503100]:=by
 apply udB 1048575 1400 14651 14652 700 1 1400 2 1398 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1399 14647 1400=![980700,914666200,0,959095653331900,0xdf80ee3c6bb373a,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1399 14647 14648=![19521276,149674981048,0,0x22d9509722c1ffc,0x5350d9cbd5daea7ada,0,0,0]:=by
 apply udB 1048575 1399 14647 1400 6624 0 1399 0 1400 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1399 14647 16046=![20499876,164465378348,456843100,0x264ae3ea171c278,0x6007533fb3b35cd204,0x660631ea2f4ed286,7011056722600,319675836900]:=by
 apply udB 1048575 1399 14647 14648 699 1 1398 2 1398 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1399 14647 16047=![20499876,164465378348,456843100,0x264ae3ea171c278,0x6007533fb3b35cd204,0x660631ea2f4ed286,7011056722600,319675836900]:=by
 rw[show (16047:ℕ)=16046+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 4996 1400=30521255206/\localMoment 4996 1400=116593190184630:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4996 1399=30502305294/\localMoment 4996 1399=116509593346470:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4995 1399=30489300790/\localMoment 4995 1399=116439743266190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5545 1400=38088325885/\localMoment 5545 1400=159348204857310:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5543 1399=38035277504/\localMoment 5543 1399=159062017513462:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5610 1400=39040138955/\localMoment 5610 1400=165012102834580:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5608 1399=38986092564/\localMoment 5608 1399=164717813006082:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6643 1400=55755139846/\localMoment 6643 1400=273872531542638:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6640 1399=55666489680/\localMoment 6640 1399=273306240673530:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨4996,1400,614,1647,549,14651,352384542,21539392355,429206275,5936200000000000000,58564899515,2140002,19420964670⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1639,7658426277,180,90,428075,16840513257,(if q=1 then 24496842382 else 40574517795),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999974775281*t+2537169062614*n₀+1268448645695*n₁-1008999836267*n₃-47805456307*tau+86150361786*E<=313471635085233951
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals clear * - hq h hn hn0 hn1 hv he hz
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;> omega
end save1
namespace save3
private theorem ufc0:affineMoments 1048575 1670 15347 1671=![1396956,1555277680,0,1630824515667160,0x1c5a3fb15f079402,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1670 15347 15347=![24242714,195938413042,0,0x2d9ed3c613e8cbe,0x725d7351f9c96613ec,0,0,0]:=by
 apply udB 1048575 1670 15347 1671 6838 0 1670 0 1671 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 1670 15347 15348=![24244384,195964042532,0,0x2da05ad92c235bd,0x72632c9bd5215242f9,0,0,0]:=by
 rw[show (15348:ℕ)=15347+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 1670 15347 17018=![25638834,218141607462,776940780,0x32ca3d49c7656b2,0x86730072f8f6fc9b56,0xb6f4b8d91c1698ce,12572649762640,648939611980]:=by
 apply udB 1048575 1670 15347 15348 835 1 1670 2 1668 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1669 15343 1670=![1395285,1552487110,0,1627898395124695,0x1c48e3562ff0477c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1669 15343 15344=![24224028,195745192858,0,0x2d934f788df0a56,0x723ac78c85255dc985,0,0,0]:=by
 apply udB 1048575 1669 15343 1670 6837 0 1669 0 1670 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1669 15343 17012=![25616808,217890162728,775546330,0x32bb408cd6f12a0,0x8641a8d10cad5c6f90,0xb693a89b539ddaf5,12546594466060,647387124870]:=by
 apply udB 1048575 1669 15343 15344 834 1 1668 2 1668 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1669 15343 17013=![25616808,217890162728,775546330,0x32bb408cd6f12a0,0x8641a8d10cad5c6f90,0xb693a89b539ddaf5,12546594466060,647387124870]:=by
 rw[show (17013:ℕ)=17012+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 5184 1670=38444522435/\localMoment 5184 1670=155480356350915:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5184 1669=38424907060/\localMoment 5184 1669=155386696800815:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5183 1669=38408991299/\localMoment 5183 1669=155296980911392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5736 1670=47744753951/\localMoment 5736 1670=210507461363635:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5734 1669=47684517585/\localMoment 5734 1669=210161217143115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5944 1670=51513261655/\localMoment 5944 1670=234211193195155:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5942 1669=51449553977/\localMoment 5942 1669=233834538175723:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6813 1670=68821094681/\localMoment 6813 1670=352517813228988:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6810 1669=68720600035/\localMoment 6810 1669=351841442884115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨5184,1670,760,1629,552,15347,333771319,23344113367,453143047,5936200000000000000,85335475580,2453088,23434944628⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1730,8300061583,180,86,428079,17778489630,(if q=1 then 26076454061 else 43264756408),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999971035793*t+2484905026352*n₀+1242323047290*n₁-1028274848393*n₃-54435725617*tau+71051850150*E<=307912310396178388
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals clear * - hq h hn hn0 hn1 hv he hz
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;> omega
end save3
def Band (t p s v:ℕ):Prop:=
 1000000*t+1314982*p+74678*s<=325577000000+1164833*v/\
 1000000*t+1292194*p+56127*s<=322107000000+1179217*v/\
 1000000*t+1334532*p+141921*s<=341761000000+1049620*v
theorem save_or_pass (q:ℕ) (hq:q=1\/q=2) (wf n m v e z:ℕ)
 (ht:z+4*1048575+(1048575-1)<=wf) (ch:e+3*v<=285962)
 (sh:1000*(wf-5242874)+1278*(2*n+m)<=317345000+1210*v):
 Band (wf-5242874) (n+m) (e+v) v\/
 RowI.plan.Pass q ((wf:ℤ)-5242874) n m v e z\/
 RowII.plan.Pass q ((wf:ℤ)-5242874) n m v e z\/
 RowIII.plan.Pass q ((wf:ℤ)-5242874) n m v e z:=by
 have base:1000*((wf:ℤ)-5242874)+1278*((n:ℤ)+m)<=317345000+1210*(v:ℤ):=by
  clear * - sh ht;omega
 have ch':(e:ℤ)+3*v<=285962:=by exact_mod_cast ch
 have ht':(z:ℤ)<=(wf:ℤ)-5242874:=by clear * - ht;omega
 have nn:=Int.natCast_nonneg n
 have nm:=Int.natCast_nonneg m
 have nv:=Int.natCast_nonneg v
 have ne:=Int.natCast_nonneg e
 have nz:=Int.natCast_nonneg z
 by_cases i:1000000*((wf:ℤ)-5242874)+1314982*((n:ℤ)+m)+74678*((e:ℤ)+v)<=325577000000+1164833*(v:ℤ)
 case neg=>exact .inr (.inl (RowI.cross_pass q hq _ _ _ _ _ _ nn nm nv ne nz ch' ht' base (le_of_not_ge i)))
 by_cases j:1000000*((wf:ℤ)-5242874)+1292194*((n:ℤ)+m)+56127*((e:ℤ)+v)<=322107000000+1179217*(v:ℤ)
 case neg=>exact .inr (.inr (.inl (RowII.cross_pass q hq _ _ _ _ _ _ nn nm nv ne nz ch' ht' base i (le_of_not_ge j))))
 by_cases k:1000000*((wf:ℤ)-5242874)+1334532*((n:ℤ)+m)+141921*((e:ℤ)+v)<=341761000000+1049620*(v:ℤ)
 case neg=>exact .inr (.inr (.inr (RowIII.cross_pass q hq _ _ _ _ _ _ nn nm nv ne nz ch' ht' base i (le_of_not_ge k))))
 exact .inl ⟨by clear * - ht i;omega,by clear * - ht j;omega,by clear * - ht k;omega⟩
theorem save1OrPass (q:ℕ) (hq:q=1\/q=2) (t n m v e z:ℤ)
 (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=e) (hz:0<=z) (ht:z<=t)
 (ch:e+3*v<=285962) (guard:2097163+11*v<=7*t+8*(n+m))
 (fresh:1000000*t+2434298*n+1217079*m-1122903*v-74742*z+31034*e<295248000000):
 save1.plan.Pass q t n m v e z\/
 save1.rawFail t n m v e z/\952193*t+1268492*(n+m)+86174*e<=313524000000+1009007*v:=by
 apply or_iff_not_imp_left.mpr
 intro bad
 have width:save1.plan.Width t n m v e z:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [save1.plan]
  clear * - fresh ch ht hn hm hv
  constructor <;> norm_num <;> omega
 have fail:=save1.failure q hq _ _ _ _ _ _ hn hm hv he hz ht width bad
 refine ⟨fail,?_⟩
 unfold save1.rawFail at fail
 clear * - fail hn ht guard hv ch
 omega
theorem save3 (q:ℕ) (hq:q=1\/q=2) (t n m v e z:ℤ)
 (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=e) (hz:0<=z) (ht:z<=t)
 (proj:952193*t+1268492*(n+m)+86174*e<=313524000000+1009007*v)
 (tag:1000000*t+2703115*n+1351504*m+190079*v-13118*z+514859*e<441195186362)
 (bad:¬save3.plan.Pass q t n m v e z):save3.rawFail t n m v e z:=by
 apply save3.failure q hq _ _ _ _ _ _ hn hm hv he hz ht _ bad
 unfold Plan.Width Plan.affineWeight
 dsimp only [save3.plan]
 clear * - tag ht hn proj hv hm
 constructor <;> norm_num <;> omega
theorem nzOrPass (q:ℕ) (hq:q=1\/q=2) (t n m v e z:ℤ)
 (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=e) (hz:0<=z) (ht:z<=t)
 (fail:save1.rawFail t n m v e z)
 (proj:952193*t+1268492*(n+m)+86174*e<=313524000000+1009007*v)
 (tag:1000000*t+2703115*n+1351504*m+190079*v-13118*z+514859*e<441195186362):
 6*t+8*(n+m)+e-5*v<2097166\/tagAlt21.plan.Pass q t n m v e z\/save3.plan.Pass q t n m v e z:=by
 by_cases face:6*t+8*(n+m)+e-5*v<2097166
 ·exact .inl face
 right
 apply or_iff_not_imp_left.mpr
 intro bad
 by_contra bad3
 have a:=tagAlt21.nzFailure q hq _ _ _ _ _ _ hn hm hv he hz ht proj (le_of_not_gt face) bad
 have b:=save3 q hq _ _ _ _ _ _ hn hm hv he hz ht proj tag bad3
 exact face (Tag76.nzPrice t n m v e z hn hm ht a b fail)
end JetFinish6477
end ProximityPrize.SubmissionBinaryLower
section UnitFreshSplit64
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
open JetFinish6477
theorem finishTicket {c:ℕ} (p:FamilyPayment u₀ u₁ q S P Az (c*q+2097152*(42*q)))
 (hc:c<=5939999900000000000):FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=p
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 apply (Nat.add_le_add_right (Nat.mul_le_mul_right q hc) _).trans
 unfold uhT escapeReserve wcl
 clear * - q
 omega
theorem FuG (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (cap: ∀ i,f.k i<=3)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
 FamilyPayment u₀ u₁ q S P Az (uhT q)\/
 1000000*((f.WF:ℤ)-5242874)+2434298*(count f.k 0:ℤ)+1217079*(count f.k 1:ℤ)-
  1122903*(count f.k 3:ℤ)-74742*(den.natDegree:ℤ)+31034*(exceptionalCount f:ℤ)<295248*1000000:=by
 apply or_iff_not_imp_left.mpr
 intro unpaid
 by_contra! row
 apply unpaid
 have ev:=uqZ window
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have pass:=uAC0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
  (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega) row
 exact finishTicket (uAC0.ugZ hq f window cap upper (by clear * - ev;omega)
  den red S P Az native gap pass) (by decide)
theorem uBPl (hq:q=1\/q=2) (window:ResidualWindow f)
 (short41b:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317345000+1210*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (cap: ∀ i,f.k i<=3)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
 Band (f.WF-5242874) (count f.k 0+count f.k 1) (exceptionalCount f+count f.k 3) (count f.k 3)\/
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ch:exceptionalCount f+3*count f.k 3<=285962:=uqZ window
 have v:(three f).card<=95320:=by
  change count f.k 3<=95320
  clear * - ch;omega
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 rcases save_or_pass q hq _ _ _ _ _ _ w ch short41b with saved|a|b|c
 ·exact .inl saved
 ·exact .inr (finishTicket (RowI.plan.pay RowI.valid RowI.priceWitness hq (RowI.priced q hq)
   f window cap window.weightCap v den red S P Az native gap a) (by decide))
 ·exact .inr (finishTicket (RowII.plan.pay RowII.valid RowII.priceWitness hq (RowII.priced q hq)
   f window cap window.weightCap v den red S P Az native gap b) (by decide))
 ·exact .inr (finishTicket (RowIII.plan.pay RowIII.valid RowIII.priceWitness hq (RowIII.priced q hq)
   f window cap window.weightCap v den red S P Az native gap c) (by decide))
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitFreshSplit64
