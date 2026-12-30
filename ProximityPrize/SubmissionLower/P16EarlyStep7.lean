import ProximityPrize.SubmissionLower.P16QuinticRelation
import ProximityPrize.SubmissionLower.P16EarlyStep8
import ProximityPrize.SubmissionLower.P16EarlyStep9
import ProximityPrize.SubmissionLower.P16Slateord9_5
import ProximityPrize.SubmissionLower.P16BridgeStep6
import ProximityPrize.SubmissionLower.P16Arc037
import ProximityPrize.SubmissionLower.P16EarlyStep0
import ProximityPrize.SubmissionLower.P16EarlyStep1
import ProximityPrize.SubmissionLower.P16EarlyStep3
import ProximityPrize.SubmissionLower.P16EarlyStep4
import ProximityPrize.SubmissionLower.P16EarlyStep5
import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16BevelBank
import ProximityPrize.SubmissionLower.P16TaxRank

set_option linter.all false
set_option Elab.async false

section UnitEarlyStep7
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def clamp11 : Trial := ⟨1661,19,11,16,[5]⟩
namespace Passclamp11
def home : List (List Window) := [
  [⟨6,22,200,840,536675317,4,1⟩,⟨23,256,880,10200,1864820336,1,1⟩],
  [⟨2,52,99,2040,1378004337,4,1⟩,⟨53,256,2080,10200,4691561509,1,1⟩],
  [⟨2,169,165,6720,3223791606,4,1⟩,⟨170,256,6760,10200,6043892267,1,1⟩],
  [⟨2,256,231,10200,4913140964,4,4⟩],
  [⟨3,244,297,9720,5722667181,4,5⟩,⟨245,256,9760,10200,8816052450,1,1⟩],
  [⟨3,232,363,9240,6508210858,4,5⟩,⟨233,256,9280,10200,10248823122,1,1⟩],
  [⟨3,256,429,10200,13818269454,4,4⟩],
  [⟨4,256,495,10200,15604784968,1,4⟩],
  [⟨4,256,561,10200,17448604723,1,4⟩],
  [⟨4,256,627,10200,19354968391,1,4⟩],
  [⟨5,256,693,10200,21328728836,1,4⟩],
  [⟨5,256,759,10200,23374363090,4,5⟩],
  [⟨5,256,825,10200,25495984567,4,5⟩],
  [⟨6,256,891,10200,27697357351,4,5⟩],
  [⟨6,256,957,10200,29981912537,4,5⟩],
  [⟨6,256,1023,10200,32352766245,4,5⟩],
  [⟨7,256,1089,10200,34812738809,4,6⟩],
  [⟨7,256,1155,10200,37364374605,4,6⟩],
  [⟨7,256,1221,10200,40009962070,4,6⟩],
  [⟨8,256,1287,10200,42751553478,4,6⟩],
  [⟨8,256,1353,10200,45590984177,4,6⟩],
  [⟨8,256,1419,10200,48529891036,4,7⟩],
  [⟨9,256,1485,10200,51569729925,4,7⟩],
  [⟨9,256,1551,10200,54711792117,4,7⟩],
  [⟨9,256,1617,10200,57957219564,4,7⟩],
  [⟨10,256,1683,10200,61307019009,4,7⟩],
  [⟨10,256,1749,10200,64762074960,4,7⟩],
  [⟨10,256,1815,10200,68323161545,4,7⟩],
  [⟨11,256,1881,10200,71990953317,4,7⟩],
  [⟨11,256,1947,10200,75766035049,4,7⟩],
  [⟨11,256,2013,10200,79648910600,5,8⟩],
  [⟨12,256,2079,10200,83640010918,5,8⟩],
  [⟨12,256,2145,10200,87739701247,5,8⟩],
  [⟨12,256,2211,10200,91948287607,5,8⟩],
  [⟨13,256,2277,10200,96266022620,5,8⟩],
  [⟨13,252,2343,10040,99365212316,5,7⟩,⟨253,256,10080,10200,85405121131,6,6⟩],
  [⟨13,248,2409,9880,115164805880,5,5⟩,⟨249,256,9920,10200,89252942044,6,6⟩],
  [⟨14,248,2475,9880,120104017073,5,5⟩,⟨249,256,9920,10200,93193752949,6,7⟩],
  [⟨14,248,2541,9880,125157141258,5,5⟩,⟨249,256,9920,10200,97227626902,6,7⟩],
  [⟨14,248,2607,9880,130324322879,5,5⟩,⟨249,256,9920,10200,101354609684,6,7⟩],
  [⟨15,248,2673,9880,135605669328,5,5⟩,⟨249,256,9920,10200,105574722359,6,7⟩],
  [⟨15,248,2739,9880,141001254144,5,5⟩,⟨249,256,9920,10200,109887963573,6,7⟩],
  [⟨15,248,2805,9880,146511119914,5,5⟩,⟨249,256,9920,10200,114294311606,6,7⟩],
  [⟨16,248,2871,9880,152135280898,5,5⟩,⟨249,256,9920,10200,118793726222,6,7⟩],
  [⟨16,245,2937,9760,156203998651,5,5⟩,⟨246,256,9800,10200,123386150316,6,7⟩],
  [⟨16,240,3003,9560,159080781887,5,1⟩,⟨241,256,9600,10200,128071511407,6,7⟩],
  [⟨17,242,3069,9640,166061608748,5,5⟩,⟨243,256,9680,10200,132849722960,6,7⟩],
  [⟨17,238,3135,9480,169469617346,5,1⟩,⟨239,256,9520,10200,137720685595,6,8⟩],
  [⟨17,242,3201,9640,183342507214,5,1⟩,⟨243,256,9680,10200,142684288154,6,8⟩],
  [⟨18,245,3267,9760,191740784338,5,1⟩,⟨246,256,9800,10200,147740408675,7,8⟩],
  [⟨18,242,3333,9640,196059873899,5,1⟩,⟨243,256,9680,10200,152888915265,6,8⟩],
  [⟨18,240,3399,9560,201079773431,6,1⟩,⟨241,256,9600,10200,158129666880,6,8⟩],
  [⟨19,245,3465,9760,211575611313,6,1⟩,⟨246,256,9800,10200,163462514038,7,8⟩],
  [⟨19,244,3531,9720,217604229733,6,1⟩,⟨245,256,9760,10200,168887299460,7,8⟩],
  [⟨19,243,3597,9680,223687626982,6,1⟩,⟨244,256,9720,10200,174403858641,7,8⟩],
  [⟨20,256,8880,8880,394335908790,1005,1⟩],
  [⟨20,256,8880,8880,399860410453,1005,1⟩],
  [⟨20,256,3795,10200,316057624698,505,1⟩],
  [⟨21,256,3861,10200,232717203907,7,8⟩],
  [⟨21,256,3927,10200,239759099260,8,8⟩],
  [⟨21,256,3993,10200,246907884540,8,8⟩],
  [⟨22,256,4059,10200,254163320520,8,8⟩],
  [⟨22,256,4125,10200,261525163030,8,8⟩],
  [⟨22,256,4191,10200,268993163243,8,8⟩],
  [⟨23,256,4257,10200,276567067927,8,8⟩],
  [⟨23,256,4323,10200,284246619684,9,8⟩],
  [⟨23,256,4389,10200,292031557154,9,8⟩],
  [⟨24,256,4455,10200,299921615221,9,8⟩],
  [⟨24,256,4521,10200,307916525180,10,9⟩],
  [⟨24,256,4587,10200,316016014906,10,9⟩],
  [⟨25,256,4653,10200,324219808996,10,9⟩],
  [⟨25,256,4719,10200,332527628910,11,9⟩],
  [⟨25,256,4785,10200,340939193090,11,9⟩],
  [⟨26,256,4851,10200,349454217077,11,9⟩],
  [⟨26,256,4917,10200,442325729268,506,1⟩],
  [⟨26,256,4983,10200,450379860977,506,1⟩],
  [⟨27,256,5049,10200,458504768876,506,1⟩],
  [⟨27,256,5115,10200,466700570504,506,1⟩],
  [⟨27,256,5181,10200,474967371781,506,1⟩],
  [⟨28,256,5247,10200,483305267303,506,1⟩],
  [⟨28,256,5313,10200,491714340626,506,1⟩],
  [⟨28,256,5379,10200,500194664543,507,1⟩],
  [⟨29,256,5445,10200,508746301356,507,1⟩],
  [⟨29,256,5511,10200,517369303137,507,1⟩],
  [⟨29,256,5577,10200,526063711989,507,1⟩],
  [⟨30,256,5643,10200,534829560294,507,1⟩],
  [⟨30,256,5709,10200,543666870954,507,1⟩],
  [⟨30,256,5775,10200,552575657636,507,1⟩],
  [⟨31,256,5841,10200,561555924995,507,1⟩],
  [⟨31,256,5907,10200,570607668902,507,1⟩],
  [⟨31,256,5973,10200,579730876663,507,1⟩],
  [⟨32,256,6039,10200,588925527228,508,1⟩],
  [⟨32,256,6105,10200,598191591400,508,1⟩],
  [⟨32,256,6171,10200,607529032035,508,1⟩],
  [⟨33,256,6237,10200,616937804232,508,1⟩],
  [⟨33,256,6303,10200,626417855528,508,1⟩],
  [⟨33,256,6369,10200,635969126078,508,1⟩],
  [⟨34,256,6435,10200,645591548832,509,1⟩],
  [⟨34,256,6501,10200,655285049707,509,1⟩],
  [⟨34,256,6567,10200,665049547759,509,1⟩],
  [⟨35,256,6633,10200,674884955338,509,1⟩],
  [⟨35,256,6699,10200,684791178251,509,1⟩],
  [⟨35,256,6765,10200,694768115910,510,1⟩],
  [⟨36,256,6831,10200,704815661486,510,1⟩],
  [⟨36,256,6897,10200,714933702043,510,1⟩],
  [⟨36,256,6963,10200,725122118684,511,1⟩],
  [⟨37,256,7029,10200,735380786682,511,1⟩]]
def far : List (List Window) := [
  [⟨1,128,0,0,1,0,0⟩],
  [⟨2,128,0,0,1,0,0⟩],
  [⟨2,128,0,0,1,0,0⟩],
  [⟨2,128,0,0,1,0,0⟩],
  [⟨3,128,0,0,1,0,0⟩],
  [⟨3,128,0,0,1,0,0⟩],
  [⟨3,128,0,0,1,0,0⟩],
  [⟨4,128,0,0,1,0,0⟩],
  [⟨4,128,0,0,1,0,0⟩],
  [⟨4,128,0,0,1,0,0⟩],
  [⟨5,128,0,0,1,0,0⟩],
  [⟨5,128,0,0,1,0,0⟩],
  [⟨5,128,0,0,1,0,0⟩],
  [⟨6,128,0,0,1,0,0⟩],
  [⟨6,128,0,0,1,0,0⟩],
  [⟨6,128,0,0,1,0,0⟩],
  [⟨7,128,0,0,1,0,0⟩],
  [⟨7,128,0,0,1,0,0⟩],
  [⟨7,128,0,0,1,0,0⟩],
  [⟨8,128,0,0,1,0,0⟩],
  [⟨8,128,0,0,1,0,0⟩],
  [⟨8,128,0,0,1,0,0⟩],
  [⟨9,128,0,0,1,0,0⟩],
  [⟨9,128,0,0,1,0,0⟩],
  [⟨9,128,0,0,1,0,0⟩],
  [⟨10,128,0,0,1,0,0⟩],
  [⟨10,128,0,0,1,0,0⟩],
  [⟨10,128,1815,5080,31732032588,4,1⟩],
  [⟨11,128,1881,5080,33196255460,4,1⟩],
  [⟨11,128,1947,5080,34692946116,4,1⟩],
  [⟨11,128,2013,5080,36222375105,4,1⟩],
  [⟨12,128,2079,5080,37784779635,4,1⟩],
  [⟨12,128,2145,5080,39380365509,4,1⟩],
  [⟨12,128,2211,5080,41009308960,4,1⟩],
  [⟨13,128,2277,5080,42671758403,4,1⟩],
  [⟨13,128,2343,5080,44367836096,4,1⟩],
  [⟨13,128,2409,5080,46097639698,4,1⟩],
  [⟨14,128,2475,5080,47861243751,4,1⟩],
  [⟨14,128,2541,5080,49658701063,4,1⟩],
  [⟨14,128,2607,5080,51490044011,4,1⟩],
  [⟨15,128,2673,5080,53355285765,4,1⟩],
  [⟨15,128,2739,5080,55254421424,4,1⟩],
  [⟨15,128,2805,5080,57187429086,4,1⟩],
  [⟨16,128,2871,5080,59154270842,4,1⟩],
  [⟨16,128,2937,5080,61154893703,4,1⟩],
  [⟨16,128,3003,5080,63189230463,4,1⟩],
  [⟨17,128,3069,5080,65257200505,4,1⟩],
  [⟨17,128,3135,5080,67358710545,4,1⟩],
  [⟨17,128,3201,5080,69493655325,4,1⟩],
  [⟨18,128,3267,5080,71661918258,4,1⟩],
  [⟨18,128,3333,5080,73863372026,4,1⟩],
  [⟨18,128,3399,5080,76097879131,4,1⟩]]
theorem valid : Trimmed clamp11 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp11
def clamp12 : Trial := ⟨1648,15,12,61,[7]⟩
namespace Passclamp12
def home : List (List Window) := [
  [⟨8,31,280,1200,638134168,4,1⟩,⟨32,260,1240,10360,1872064988,1,1⟩],
  [⟨2,37,99,1440,1154918688,4,1⟩,⟨38,260,1480,10360,2626927056,1,1⟩],
  [⟨2,147,165,5840,2991198792,4,1⟩,⟨148,260,5880,10360,6068154271,1,1⟩],
  [⟨2,257,231,10240,4904734663,4,4⟩,⟨258,260,10280,10360,7447121778,1,1⟩],
  [⟨3,245,297,9760,5714133823,4,5⟩,⟨246,260,9800,10360,8853924336,1,1⟩],
  [⟨3,233,363,9280,6500083849,4,5⟩,⟨234,260,9320,10360,10294754951,1,1⟩],
  [⟨3,223,429,8880,7294973642,4,5⟩,⟨224,260,8920,10360,11775284159,1,1⟩],
  [⟨4,216,495,8600,8134489899,4,5⟩,⟨217,260,8640,10360,13300771536,1,1⟩],
  [⟨4,210,561,8360,8995863089,4,5⟩,⟨211,260,8400,10360,14876107404,1,1⟩],
  [⟨4,206,627,8200,9916264388,4,5⟩,⟨207,260,8240,10360,16505831009,1,1⟩],
  [⟨5,203,693,8080,10884829954,4,5⟩,⟨204,260,8120,10360,18194141457,1,1⟩],
  [⟨5,200,759,7960,11876477987,4,5⟩,⟨201,260,8000,10360,19944907619,1,1⟩],
  [⟨5,260,825,10360,25657140336,4,5⟩],
  [⟨6,260,891,10360,27880769233,4,5⟩],
  [⟨6,259,957,10320,30115971203,4,5⟩,⟨260,260,10360,10360,25605922192,1,1⟩],
  [⟨6,258,1023,10280,32424457328,4,6⟩,⟨259,260,10320,10360,27639023177,1,1⟩],
  [⟨7,258,1089,10280,34896775692,4,6⟩,⟨259,260,10320,10360,29749422471,1,1⟩],
  [⟨7,258,1155,10280,37461868795,4,6⟩,⟨259,260,10320,10360,31939299560,1,1⟩],
  [⟨7,259,1221,10320,40228294243,4,6⟩,⟨260,260,10360,10360,34210611723,1,1⟩],
  [⟨8,260,1287,10360,43110469057,4,7⟩],
  [⟨8,260,1353,10360,45986361425,4,7⟩],
  [⟨8,260,1419,10360,48963820945,4,7⟩],
  [⟨9,260,1485,10360,52044306927,4,8⟩],
  [⟨9,260,1551,10360,55229111773,4,8⟩],
  [⟨9,260,1617,10360,58519376726,4,8⟩],
  [⟨10,260,1683,10360,61916106395,4,8⟩],
  [⟨10,260,1749,10360,65420182062,4,8⟩],
  [⟨10,260,1815,10360,69032373823,5,9⟩],
  [⟨11,260,1881,10360,72753351621,5,9⟩],
  [⟨11,260,1947,10360,76583695237,5,9⟩],
  [⟨11,256,2013,10200,79521358560,5,8⟩,⟨257,260,10240,10360,68298155313,6,6⟩],
  [⟨12,253,2079,10080,82712898170,5,7⟩,⟨254,260,10120,10360,71733676183,6,6⟩],
  [⟨12,248,2145,9880,96380185467,5,5⟩,⟨249,260,9920,10360,75263047295,6,7⟩],
  [⟨12,248,2211,9880,100864069718,5,5⟩,⟨249,260,9920,10360,78886523722,6,7⟩],
  [⟨13,248,2277,9880,105460930404,5,5⟩,⟨249,260,9920,10360,82604315350,6,7⟩],
  [⟨13,248,2343,9880,110171094251,5,5⟩,⟨249,260,9920,10360,86416591337,6,7⟩],
  [⟨13,248,2409,9880,114994834735,5,5⟩,⟨249,260,9920,10360,90323484125,6,7⟩],
  [⟨14,248,2475,9880,119932376815,5,5⟩,⟨249,260,9920,10360,94325093013,6,7⟩],
  [⟨14,240,2541,9560,121595673861,5,5⟩,⟨241,260,9600,10360,98421487363,6,8⟩],
  [⟨14,233,2607,9280,123482200858,5,1⟩,⟨234,260,9320,10360,102612709467,6,8⟩],
  [⟨15,233,2673,9280,128441766708,5,1⟩,⟨234,260,9320,10360,106898777110,6,8⟩],
  [⟨15,227,2739,9040,130578778727,5,1⟩,⟨228,260,9080,10360,111279685868,6,8⟩],
  [⟨15,221,2805,8800,132551748443,5,1⟩,⟨222,260,8840,10360,115755411161,5,9⟩],
  [⟨16,222,2871,8840,138088436864,5,1⟩,⟨223,260,8880,10360,120325910092,5,9⟩],
  [⟨16,217,2937,8640,140427918672,5,1⟩,⟨218,260,8680,10360,124991123099,5,9⟩],
  [⟨16,213,3003,8480,143208303619,5,1⟩,⟨214,260,8520,10360,129750975430,5,9⟩],
  [⟨17,214,3069,8520,148919995987,5,1⟩,⟨215,260,8560,10360,134605378473,5,9⟩],
  [⟨17,210,3135,8360,151621189245,5,1⟩,⟨211,260,8400,10360,139554230940,5,9⟩],
  [⟨17,214,3201,8520,164323371022,5,1⟩,⟨215,260,8560,10360,144597419944,6,9⟩],
  [⟨18,216,3267,8600,171273165108,5,1⟩,⟨217,260,8640,10360,149734821955,6,9⟩],
  [⟨18,213,3333,8480,174796589453,5,1⟩,⟨214,260,8520,10360,154966303663,6,9⟩],
  [⟨18,211,3399,8400,179005618774,6,1⟩,⟨212,260,8440,10360,160291722764,6,9⟩],
  [⟨19,215,3465,8560,187895085124,6,1⟩,⟨216,260,8600,10360,165710928654,6,9⟩],
  [⟨19,214,3531,8520,193052239965,6,1⟩,⟨215,260,8560,10360,171223763064,6,9⟩],
  [⟨19,212,3597,8440,197406274722,6,1⟩,⟨213,260,8480,10360,176830060632,6,9⟩],
  [⟨20,260,8880,8880,395702768082,1006,1⟩],
  [⟨20,260,8880,8880,401233293000,1006,1⟩],
  [⟨20,260,3795,10360,318337632996,505,1⟩],
  [⟨21,260,3861,10360,325296326453,505,1⟩],
  [⟨21,260,3927,10360,332323312979,505,1⟩],
  [⟨21,260,3993,10360,339418965477,505,1⟩],
  [⟨22,260,4059,10360,346583638901,505,1⟩],
  [⟨22,260,4125,10360,353817670672,505,1⟩],
  [⟨22,260,4191,10360,361121381085,506,1⟩],
  [⟨23,260,4257,10360,368495073715,506,1⟩],
  [⟨23,260,4323,10360,375939035814,506,1⟩],
  [⟨23,260,4389,10360,383453538700,506,1⟩],
  [⟨24,260,4455,10360,391038838149,506,1⟩],
  [⟨24,260,4521,10360,398695174772,506,1⟩],
  [⟨24,260,4587,10360,406422774385,506,1⟩],
  [⟨25,260,4653,10360,414221848380,506,1⟩],
  [⟨25,260,4719,10360,422092594081,506,1⟩],
  [⟨25,260,4785,10360,430035195099,506,1⟩],
  [⟨26,260,4851,10360,438049821671,506,1⟩],
  [⟨26,260,4917,10360,446136631005,506,1⟩],
  [⟨26,260,4983,10360,454295767605,507,1⟩],
  [⟨27,260,5049,10360,462527363597,507,1⟩],
  [⟨27,260,5115,10360,470831539039,507,1⟩],
  [⟨27,260,5181,10360,479208402238,507,1⟩],
  [⟨28,260,5247,10360,487658050043,507,1⟩],
  [⟨28,260,5313,10360,496180568139,507,1⟩],
  [⟨28,260,5379,10360,504776031339,507,1⟩],
  [⟨29,260,5445,10360,513444503854,507,1⟩],
  [⟨29,260,5511,10360,522186039571,507,1⟩],
  [⟨29,260,5577,10360,531000682317,508,1⟩],
  [⟨30,260,5643,10360,539888466112,508,1⟩],
  [⟨30,260,5709,10360,548849415423,508,1⟩],
  [⟨30,260,5775,10360,557883545406,508,1⟩],
  [⟨31,260,5841,10360,566990862146,508,1⟩],
  [⟨31,260,5907,10360,576171362882,508,1⟩],
  [⟨31,260,5973,10360,585425036234,509,1⟩],
  [⟨32,260,6039,10360,594751862421,509,1⟩],
  [⟨32,260,6105,10360,604151813470,509,1⟩],
  [⟨32,260,6171,10360,613624853422,509,1⟩],
  [⟨33,260,6237,10360,623170938529,509,1⟩],
  [⟨33,260,6303,10360,632790017451,510,1⟩],
  [⟨33,260,6369,10360,642482031440,510,1⟩],
  [⟨34,260,6435,10360,652246914521,510,1⟩],
  [⟨34,260,6501,10360,662084593671,511,1⟩],
  [⟨34,260,6567,10360,671994988987,511,1⟩],
  [⟨35,260,6633,10360,681978013854,511,1⟩],
  [⟨35,260,6699,10360,692033575104,512,1⟩],
  [⟨35,260,6765,10360,702161573169,512,1⟩],
  [⟨36,260,6831,10360,712361902236,513,1⟩],
  [⟨36,260,6897,10360,722634450391,513,1⟩],
  [⟨36,260,6963,10360,732979099758,514,1⟩]]
def far : List (List Window) := [
  [⟨1,130,0,0,1,0,0⟩],
  [⟨2,130,0,0,1,0,0⟩],
  [⟨2,130,0,0,1,0,0⟩],
  [⟨2,130,0,0,1,0,0⟩],
  [⟨3,130,0,0,1,0,0⟩],
  [⟨3,130,0,0,1,0,0⟩],
  [⟨3,130,0,0,1,0,0⟩],
  [⟨4,130,0,0,1,0,0⟩],
  [⟨4,130,0,0,1,0,0⟩],
  [⟨4,130,0,0,1,0,0⟩],
  [⟨5,130,0,0,1,0,0⟩],
  [⟨5,130,0,0,1,0,0⟩],
  [⟨5,130,0,0,1,0,0⟩],
  [⟨6,130,0,0,1,0,0⟩],
  [⟨6,130,0,0,1,0,0⟩],
  [⟨6,130,0,0,1,0,0⟩],
  [⟨7,130,0,0,1,0,0⟩],
  [⟨7,130,0,0,1,0,0⟩],
  [⟨7,130,0,0,1,0,0⟩],
  [⟨8,130,0,0,1,0,0⟩],
  [⟨8,130,0,0,1,0,0⟩],
  [⟨8,130,0,0,1,0,0⟩],
  [⟨9,130,0,0,1,0,0⟩],
  [⟨9,130,0,0,1,0,0⟩],
  [⟨9,130,0,0,1,0,0⟩],
  [⟨10,130,0,0,1,0,0⟩],
  [⟨10,130,0,0,1,0,0⟩],
  [⟨10,130,1815,5160,31982558333,4,1⟩],
  [⟨11,130,1881,5160,33464737467,4,1⟩],
  [⟨11,130,1947,5160,34980143810,4,1⟩],
  [⟨11,130,2013,5160,36529051520,4,1⟩],
  [⟨12,130,2079,5160,38111700879,4,1⟩],
  [⟨12,130,2145,5160,39728300291,4,1⟩],
  [⟨12,130,2211,5160,41379028183,4,1⟩],
  [⟨13,130,2277,5160,43064034814,4,1⟩],
  [⟨13,130,2343,5160,44783443981,4,1⟩],
  [⟨13,130,2409,5160,46537354632,4,1⟩],
  [⟨14,130,2475,5160,48325842381,4,1⟩],
  [⟨14,130,2541,5160,50148960934,4,1⟩],
  [⟨14,130,2607,5160,52006743421,4,1⟩],
  [⟨15,130,2673,5160,53899203650,4,1⟩],
  [⟨15,130,2739,5160,55826337268,4,1⟩],
  [⟨15,130,2805,5160,57788122857,4,1⟩],
  [⟨16,130,2871,5160,59784522946,4,1⟩],
  [⟨16,130,2937,5160,61815484954,4,1⟩],
  [⟨16,130,3003,5160,63880942073,4,1⟩],
  [⟨17,130,3069,5160,65980814083,4,1⟩],
  [⟨17,130,3135,5160,68115008112,4,1⟩],
  [⟨17,130,3201,5160,70283419339,5,1⟩],
  [⟨18,130,3267,5160,72485931643,5,1⟩],
  [⟨18,130,3333,5160,74722418217,5,1⟩],
  [⟨18,130,3399,5160,76992742119,5,1⟩]]
theorem valid : Trimmed clamp12 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp12
end Pine71.Tests
end
end UnitEarlyStep7

section UnitArc053
set_option autoImplicit false

section Arc053
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 18000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def nextTry (b u : ℕ) :=
  if u=3 then afterThree else if b≤9 then afterShort else if b≤12 then afterMiddle else afterFour
def lastTry (b u e v : ℕ) :=
  if u+v=6 then late6 else if u+v=7 then late7 else
  if u+v=8 ∧ b+e≤19 then late80 else if u+v=8 ∧ b+e≤24 then late81 else
  if u+v=8 then late82 else if u+v=9 then late9 else if u+v=10 then late10 else late11
def endTry (V : Trial) (g j : ℕ) :=
  if V.t+j=9 then clamp9 else if V.t+j=10 then clamp10 else
  if V.t+j=11 ∧ V.r+g<23 then clamp11 else if V.t+j=11 then clamp110 else
  if V.t+j=12 ∧ V.r+g<23 then clamp12 else if V.t+j=12 then clamp120 else
  if V.t+j=13 then clamp13 else clamp14
def pairDue (V : Trial) : ℕ :=
  (if V.t=6 then 21326 else if V.t=7 then 61830 else
   if V.t=8 then (if V.r=10 then 51169 else if V.r=20 then 68224 else 102334) else
   if V.t=9 then 61592 else if V.t=10 then 63677 else 74102)*1000000000000

def modest (b u : ℕ) : ℕ :=
  if (u=3 ∧ b≤14) ∨ (u=4 ∧ b≤17) then firstDue b u else primary.price u

theorem early {b u : ℕ} (hu : 3≤u) (hv : u≤4) (hb : b≤45 ∧ (u=4 → b≤42)) :
    graphI b u (modest b u) true ∨ Contact.GridCertificate 132102 b u (modest b u) := by
  interval_cases u
  · have hx := hb.1
    by_cases he : b ≤ 14
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box3_15
    · exact box3_16
    · exact box3_17
    · exact box3_18
    · exact box3_19
    · exact box3_20
    · exact box3_21
    · exact box3_22
    · exact box3_23
    · exact box3_24
    · exact box3_25
    · exact box3_26
    · exact box3_27
    · exact box3_28
    · exact box3_29
    · exact box3_30
    · exact box3_31
    · exact box3_32
    · exact box3_33
    · exact box3_34
    · exact box3_35
    · exact box3_36
    · exact box3_37
    · exact box3_38
    · exact box3_39
    · exact box3_40
    · exact box3_41
    · exact box3_42
    · exact box3_43
    · exact box3_44
    · exact box3_45
  · have hx := hb.2 rfl
    by_cases he : b ≤ 17
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box4_18
    · exact box4_19
    · exact box4_20
    · exact box4_21
    · exact box4_22
    · exact box4_23
    · exact box4_24
    · exact box4_25
    · exact box4_26
    · exact box4_27
    · exact box4_28
    · exact box4_29
    · exact box4_30
    · exact box4_31
    · exact box4_32
    · exact box4_33
    · exact box4_34
    · exact box4_35
    · exact box4_36
    · exact box4_37
    · exact box4_38
    · exact box4_39
    · exact box4_40
    · exact box4_41
    · exact box4_42
theorem next_checked (b u : ℕ) : Trimmed (nextTry b u) 253 108 := by
  unfold nextTry
  split_ifs
  · exact PassafterThree.valid
  · exact PassafterShort.valid
  · exact PassafterMiddle.valid
  · exact PassafterFour.valid
theorem last_checked (b u e v : ℕ) : (lastTry b u e v).Checked := by
  unfold lastTry
  split_ifs
  · exact Passlate6.valid.checked
  · exact Passlate7.valid.checked
  · exact Passlate80.valid.checked
  · exact Passlate81.valid.checked
  · exact Passlate82.valid.checked
  · exact Passlate9.valid.checked
  · exact Passlate10.valid.checked
  · exact Passlate11.valid.checked
theorem end_checked (V : Trial) (g j : ℕ) : (endTry V g j).Checked := by
  unfold endTry
  split_ifs
  · exact Passclamp9.valid.checked
  · exact Passclamp10.valid.checked
  · exact Passclamp11.valid.checked
  · exact Passclamp110.valid.checked
  · exact Passclamp12.valid.checked
  · exact Passclamp120.valid.checked
  · exact Passclamp13.valid.checked
  · exact Passclamp14.valid.checked
theorem end_stop (V : Trial) (g j : ℕ) {b t : ℕ} (h : possible (endTry V g j) b t) :
    graphI b t ((endTry V g j).price t) true := by
  have hh : limits (endTry V g j) (fun a v => decide (graphI a v ((endTry V g j).price v) true)) = true := by
    unfold endTry
    split_ifs <;> decide +kernel
  exact of_decide_eq_true (limits_sound hh h)

def thirdI (V : Trial) :=
  limits V (fun g j =>
    let U := endTry V g j
    decide (graphI g j (V.price j) true ∨
      (Below g j (275+g) (120+j) (V.price j) ∧ g≤42 ∧ j≤12 ∧ g≤broad.limit j ∧
        (modest g j ≤ V.price j ∨
          (U.r≤V.r+g ∧ U.t≤V.t+j ∧ V.z≤U.z ∧ Ahead g j (V.price j) U.z ∧
            pairDue V + modest g j + 275 + U.price (112-V.t-j) < target)))))

theorem third_ok (b u e v : ℕ) : thirdI (lastTry b u e v) = true := by
  unfold lastTry
  split_ifs <;> decide +kernel

def retryI (b u : ℕ) :=
  let W := nextTry b u
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (openingPrice b u) W.z ∧
    firstDue b u + 275 + W.price 108 < target) &&
  limits W (fun e v =>
    let V := lastTry b u e v
    decide (graphI e v (W.price v) true ∨ modest e v ≤ W.price v ∨
      (V.r≤b+e ∧ V.t≤u+v ∧
       Ahead b u (openingPrice b u) V.z ∧ Ahead e v (W.price v) V.z ∧
       firstDue b u + modest e v + 275 + V.price (108-v) < target ∧
       firstDue b u + modest e v ≤ pairDue V)))

theorem short_safe (b u : ℕ) :
    limits (nextTry b u) (fun e v => decide (Below e v (275+e) (120+v) ((nextTry b u).price v))) = true := by
  unfold nextTry
  split_ifs <;> decide +kernel

theorem short_double {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) :
    Contact.TwinPlan b u (openingPrice b u) 253 108 := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 9≤b := by omega
    have hb : b≤14 := by omega
    interval_cases b
    · exact reduced_3_9
    · exact reduced_3_10
    · exact reduced_3_11
    · exact reduced_3_12
    · exact reduced_3_13
    · exact reduced_3_14
  · have ha : 5≤b := by omega
    have hb : b≤17 := by omega
    interval_cases b
    · exact reduced_4_5
    · exact reduced_4_6
    · exact reduced_4_7
    · exact reduced_4_8
    · exact reduced_4_9
    · exact reduced_4_10
    · exact reduced_4_11
    · exact reduced_4_12
    · exact reduced_4_13
    · exact reduced_4_14
    · exact reduced_4_15
    · exact reduced_4_16
    · exact reduced_4_17

theorem retry_ok {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) : retryI b u = true := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 9 ≤ b := by omega
    have hb : b ≤ 14 := by omega
    interval_cases b <;> decide +kernel
  · have ha : 5 ≤ b := by omega
    have hb : b ≤ 17 := by omega
    interval_cases b <;> decide +kernel
end Pine71.Tests
end
end Arc053

section Arc064
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def boostPrice (b u : ℕ) := openingPrice b u

def wideGarden (b u : ℕ) := garden b u ∧ 5 ≤ u

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    wideGarden b u ∨ Contact.GridCertificate 132102 b u (boostPrice b u) :=
  .inl ⟨hg,hu⟩

end Pine71.Tests
end
end Arc064
end UnitArc053

section UnitBevelRetries
-- EarlyRoute
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem grid_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem grid_reject (g : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132102) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Pine71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Pine71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Pine71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

theorem modest_fortyfive (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree≤45 ∧ (Raw.index H=4 → H.totalDegree≤42)) :
    (hits fam jets H).card ≤ modest H.totalDegree (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  rcases early h.full.low hu hb with he|hc
  · exact h.graph q src.seed (graph_sound he) (fun _ => rfl)
  exact le_of_not_gt (fun hm => grid_reject src ⟨h.toAtom,h.full,hm⟩ hc le_rfl src.small)


theorem modest_early (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 42) :
    (hits fam jets H).card ≤ modest H.totalDegree (Raw.index H) :=
  modest_fortyfive src h hu (by omega)

theorem early_bound_wide (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 42) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  apply (modest_early src h hu hb).trans
  have hh := h.full.low
  generalize Raw.index H = i at hu hh ⊢
  generalize H.totalDegree = b at hb ⊢
  interval_cases i <;> interval_cases b <;> decide +kernel

theorem early_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  exact early_bound_wide src h hu (hb.trans (by decide))

theorem initial_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n) (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ firstDue H.totalDegree (Raw.index H) := by
  apply (modest_early src h hu (hb.trans (by decide))).trans
  have hh := h.full.low
  generalize Raw.index H = i at hu hh ⊢
  generalize H.totalDegree = b at hb ⊢
  interval_cases i <;> interval_cases b <;> decide +kernel

theorem more_ahead {b u n i j : ℕ} (h : Ahead b u n i) (hij : i ≤ j) :
    Ahead b u n j := by
  unfold Ahead at *
  have hl : Tests.fee b u b u ≤ 720*n := by
    by_contra! hlt
    have := Nat.mul_le_mul_left (i+1) hlt.le
    rw [←Nat.mul_assoc] at this
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [show i+a+1=i+1+a by omega,Nat.add_mul (i+1) a,Nat.add_mul (i+1) a,Nat.add_mul (_*720) (a*720)]
  have := Nat.mul_le_mul_left a hl
  rw [←Nat.mul_assoc] at this
  omega

theorem short_next (b u : ℕ) : limits (nextTry b u) (fun e v => decide ((e≤45 ∧ (v=4 → e≤42)) ∧ v≤12 ∧ e≤broad.limit v)) = true := by
  unfold nextTry
  split_ifs <;> decide +kernel

theorem beyond_four (src : Inlet ρ fam R E) (src₁ : Source ρ fam R E)
    (h : Rich fam jets R H (openingPrice H.totalDegree (Raw.index H))) (pick : ShortPick fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  obtain ⟨q⟩ := src.table
  by_contra! hsmall
  have hu : Raw.index H ≤ 4 := by omega
  have hb : H.totalDegree ≤ 30 := by unfold garden at hg;omega
  have hn := initial_bound src h hu hb
  have htest := retry_ok hg hu
  rw [retryI,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := htest
  have hs : Compact H.totalDegree (Raw.index H) (openingPrice H.totalDegree (Raw.index H)) 253 108 :=
    ⟨by decide,by decide,short_double hg hu⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg',_,hk',hd⟩ := compactSecond src₁ src.small h hn hs (next_checked _ _) h₁ h₂ h₃ h₄
    (fun _ _ hp => of_decide_eq_true (limits_sound (short_safe _ _) hp))
  have ht := of_decide_eq_true (limits_sound h₅ (h'.possible src.seed hk))
  have hw := of_decide_eq_true (limits_sound (short_next _ _) (h'.possible src.seed hk))
  have hm : (hits fam jets G).card ≤ modest G.totalDegree (Raw.index G) := by
    by_cases hq : Raw.index G ≤ 4
    · exact modest_fortyfive src h' hq hw.1
    rw [modest,ite_eq_right (by omega)]
    exact pick.1 G h'.toAtom hw.2 (by unfold priority;split <;> split <;> omega)
  rcases ht with he|he|⟨hd₁,hd₂,hf₁,hf₂,fee,hpair⟩
  · exact h'.reject q src.seed (graph_sound he)
  · exact h'.large.not_ge (hm.trans he)
  let V := lastTry H.totalDegree (Raw.index H) G.totalDegree (Raw.index G)
  have hrH : Rich fam jets R₀ H (openingPrice H.totalDegree (Raw.index H)) :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G ((nextTry H.totalDegree (Raw.index H)).price (Raw.index G)) :=
    ⟨hg'.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg'.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ 108-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+275+V.price (108-Raw.index G)<target := by
    unfold hits
    rw [locus_mul]
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add hn hm)) _) _) fee
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg'.joint hu' hc
  obtain ⟨hq,hq'⟩ := hQ.focus q hr (last_checked _ _ _ _) hp
  have ht := third_ok H.totalDegree (Raw.index H) G.totalDegree (Raw.index G)
  have he := of_decide_eq_true (limits_sound ht (hq.possible hr hq'))
  rcases he with he | ⟨below,hbq,hjq,hgq,hsq⟩
  · exact hq.reject q hr (graph_sound he)
  have ret := hQ.return_to src.seed hG.joint q.toSetup hq below
  have back : Rich fam jets R Q (V.price (Raw.index Q)) :=
    ⟨ret.toAtom,hq.full,hq.large⟩
  have hqsmall : (hits fam jets Q).card ≤ modest Q.totalDegree (Raw.index Q) := by
    by_cases hj : Raw.index Q ≤ 4
    · exact modest_early src back hj hbq
    rw [modest,ite_eq_right (by omega)]
    exact pick.1 Q back.toAtom ⟨hjq,hgq⟩ (by unfold priority;split <;> split <;> omega)
  rcases hsq with hstop | ⟨hb₃,hu₃,hz,hoff,htot⟩
  · exact hq.large.not_ge (hqsmall.trans hstop)
  let U := endTry V Q.totalDegree (Raw.index Q)
  have ha₁ : Offset H.totalDegree (Raw.index H) (openingPrice H.totalDegree (Raw.index H)) U.z :=
    (more_ahead hf₁ hz).sound
  have ha₂ : Offset G.totalDegree (Raw.index G)
      ((nextTry H.totalDegree (Raw.index H)).price (Raw.index G)) U.z :=
    (more_ahead hf₂ hz).sound
  have hreserve : Reserve fam jets R₀ (H*G*Q) U := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul]
    have h12 := (h.prior q.toSetup ha₁).two (h'.prior q.toSetup ha₂) hG.coprime
    rw [← map_mul] at h12
    exact (h12.two (hq.prior q.toSetup hoff.sound) hQ.coprime).narrow le_rfl le_rfl
      (hb₃.trans (Nat.add_le_add_right hd₁ _)) (hu₃.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  have hused : (hits fam jets (H*G*Q)).card ≤ pairDue V + modest Q.totalDegree (Raw.index Q) := by
    unfold hits
    rw [locus_mul,locus_mul]
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans ((Nat.add_le_add hn hm).trans hpair)) hqsmall)
  have hleft : Raw.index R₀ ≤ 112 - V.t - Raw.index Q + Raw.index (H*G*Q) := by
    rw [index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
      index_mul h.prime.ne_zero h'.prime.ne_zero]
    change V.t ≤ Raw.index H + Raw.index G at hd₂
    omega
  obtain ⟨P₁,hZ⟩ := hr.retry_cap (W:=U) q.toSetup hQ.joint hleft
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hused 275) _) htot)
  obtain ⟨hz',hx⟩ := hZ.focus q hr (end_checked _ _ _) hreserve
  exact hz'.reject q hr (graph_sound (end_stop _ _ _ (hz'.possible hr hx)))

end Inlet
end Pine71.Contact
end
end
end UnitBevelRetries

section UnitTaxWide
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
instance coreDec (e v : ℕ) : Decidable (core e v) := by unfold core narrow;infer_instance
instance gardenDec (e v : ℕ) : Decidable (garden e v) := by unfold garden;infer_instance

def yield15 (b u : ℕ) :=
  if b=18 ∧ u=5 then 118966000000000000 else income b u

theorem yield15_ge (b u : ℕ) : income b u ≤ yield15 b u := by
  unfold yield15
  split
  · rename_i h;rw [h.1,h.2];decide +kernel
  exact le_rfl

def finalCost (b u n e v p : ℕ) :=
  decide (graphI e v p true ∨ (v≤4 ∧ e≤42 ∧ modest e v ≤ p) ∨
    (rankCost b u n < rankCost e v (p+1) ∧ openingPrice e v ≤ p) ∨
    (e=b ∧ v=u ∧ n≤p) ∨
    (yield15 e v ≤ p ∧ core e v ∧ Below e v (275+e) (120+v) (income e v) ∧
      (v=5 → graphI e v (yield15 e v) false)) ∨
    (e=20 ∧ v=5 ∧ 145000000000000000≤p) ∨
    (¬garden e v ∧ openingPrice e v ≤ p ∧ (special15 e v → 65000000000000000≤p)))

structure Relay where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  direct : Bool
  done : direct = true → limits plan (fun e v => decide (graphI e v (plan.price v) true)) = true
  credit : ℕ
  follow : ℕ → ℕ → Third

def Third.relay (C : Third) : Relay :=
  ⟨C.plan,C.degree,C.width,C.ready,true,fun _ => C.done,0,fun _ _ => C⟩

def Relay.contribution (C : Relay) (burden : ℕ) :=
  if C.direct then target-burden-1 else C.credit

def fourthOK (V : Trial) (M : Third) (A U : ℕ) (b u n m i j : ℕ) :=
  let Z₁ := M.plan
  let burden := n+m+275+Z₁.price (U-j)
  decide (graphI i j (V.price j) true) ||
    (decide (j≤12 ∧ i≤broad.limit j ∧ Below i j (275+i) (120+j) (V.price j)) &&
      (finalCost b u n i j (V.price j) ||
        (decide (Z₁.r≤V.r+i ∧ Z₁.t≤V.t+j ∧ V.z≤Z₁.z ∧ Ahead i j (V.price j) Z₁.z ∧
          0<M.degree ∧ 0<M.width ∧ A≤M.degree+i ∧ U≤M.width+j ∧ burden<target) &&
          finalCost b u n i j (target-burden-1))))

def moreOK (W : Trial) (C : Relay) (A U : ℕ) (b u n floor e v : ℕ) (xs : List (Voucher b u floor)) :=
  let V := C.plan
  let burden := n+275+V.price (U-v)
  let m := C.contribution burden
  (finalCost b u n e v (W.price v) || listed xs e v (W.price v)) ||
    (decide (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden+m < target) &&
     (finalCost b u n e v m || listed xs e v m) &&
     (C.direct || limits V (fun i j => fourthOK V (C.follow i j) (A-e) (U-v) b u n m i j)))

def spendOK (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Relay)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+275+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ Below e v (275+e) (120+v) (W.price v)) &&
        moreOK W (next e v) A U b u n floor e v xs)

structure TaxBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Relay),
    (0<A ∧ 0<U ∧ (Contact.TwinPlan b u floor A U ∨ Contact.JointSeed b u floor A U)) ∧ Taxed W A U ∧ 
      spendOK W A U next b u n floor xs=true

end Pine71.Tests
end
end

noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

theorem recoverTax (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : 0<A ∧ 0<U ∧ ∃ F, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U) (hw : Taxed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+275+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (275+e) (120+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  obtain ⟨q⟩ := src.table
  obtain ⟨hA,hU,plan⟩ := hs
  obtain ⟨F,hF,hbF,huF⟩ := plan
  have hnF := right_ne_zero_of_mul hF.ne
  have hx : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right hbF _
  have hy : Raw.index (H*F) ≤ U+Raw.index H := by
    rw [index_mul h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right huF _
  have h' : Rich fam jets (H*F) H floor :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h'.divides hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 275) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_tax q hF hw hA hU
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk))
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩

variable {D : Polynomial k} {S : Banner.Axis k}

theorem finalCost_sound {floor m : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : Ranked fam jets R H)
    (halt : ¬∃ G, PrimeCase fam jets R G)
    (hn : (hits fam jets H).card ≤ n) (hg : Rich fam jets R G m)
    (hu : Raw.index G ≤ 12) (hb : G.totalDegree ≤ broad.limit (Raw.index G))
    (ok : finalCost H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p=true) :
    (hits fam jets G).card ≤ p := by
  obtain ⟨q⟩ := src.table
  unfold finalCost at ok
  rcases of_decide_eq_true ok with he | ⟨hl,hu',he⟩ | ⟨ha,hb'⟩ | ⟨ha,hb',hc⟩ |
      ⟨hh,hcore,high,hfive⟩ | ⟨he,hv,hp⟩ | ⟨hno,hp,hsp⟩
  · exact hg.graph q src.seed (graph_sound he) (fun _ => rfl)
  · have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
    exact (g.modest_early hg hl hu').trans he
  · by_contra! hbig
    have hu' := pick.1 G hg.toAtom ⟨hu,hb⟩ (lt_of_le_of_lt hb' hbig)
    exact ha.not_ge ((rankCost_mono hbig).trans (hu'.trans (rankCost_mono hn)))
  · exact (pick.2 G hg.toAtom ha hb').trans (hn.trans hc)
  · refine le_trans (le_of_not_gt fun hbig => ?_) hh
    refine halt ⟨G,⟨hg.toAtom,hg.full,lt_of_le_of_lt (yield15_ge _ _) hbig⟩,hcore,?_,high.sound⟩
    intro hv
    by_contra hbad
    exact hbig.not_ge (hg.graph q src.seed (graph_sound (hfive hv)) (fun he => (hbad he).elim))
  · refine le_trans (le_of_not_gt fun hbig => ?_) hp
    have hc : Solo G.totalDegree (Raw.index G) 145000000000000000 := by
      rw [he,hv]
      exact degreeTwenty
    exact hc.reject src ⟨hg.toAtom,hg.full,hbig⟩ fit τ
  by_contra! hhuge
  have hbig := lt_of_le_of_lt hp hhuge
  have hh : Rich fam jets R G (openingPrice G.totalDegree (Raw.index G)) := ⟨hg.toAtom,hg.full,hbig⟩
  rcases routes (hh.possible src.seed hb) hu with hi|hr|hr|hr
  · exact hno hi
  · exact hh.reject q src.seed (graph_sound hr)
  · exact hr.reject src fit hh
  exact grid_reject src ⟨hg.toAtom,hg.full,lt_of_le_of_lt (hsp hr.1) hhuge⟩ hr.2.grid le_rfl fit

theorem advanceTax {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : Ranked fam jets R H)
    (halt : ¬∃ G, PrimeCase fam jets R G)
    (bill : TaxBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  rw [spendOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := recoverTax src fit h hn
    ⟨hs.1,hs.2.1,hs.2.2.elim (fun t => t.seed src h fit) (fun t => t.seed src h fit τ)⟩ hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hu,hb,_⟩,ht⟩ := ht
  rw [moreOK,Bool.or_eq_true,Bool.or_eq_true] at ht
  rcases ht with (he|hx)|ht
  · exact h'.large.not_ge (finalCost_sound src fit τ h pick halt hn h' hu hb he)
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee⟩,choice⟩,last⟩ := ht
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  let m := C.contribution (n+275+V.price (U-Raw.index G))
  have hm : (hits fam jets G).card ≤ m := by
    rw [Bool.or_eq_true] at choice
    rcases choice with he|hz
    · exact finalCost_sound src fit τ h pick halt hn h' hu hb he
    exact le_of_not_gt fun hbig =>
      Swell.voucher_reject τ src h ⟨h'.toAtom,h'.full,hbig⟩ hG.coprime hz
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+275+V.price (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+275+V.price (U-Raw.index G)+m<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' hc
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  rw [Bool.or_eq_true] at last
  rcases last with last|last
  · exact hq.reject q hr
      (graph_sound (of_decide_eq_true (limits_sound (C.done last) (hq.possible hr hq'))))
  have ht := limits_sound last (hq.possible hr hq')
  rw [fourthOK,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with he|ht
  · exact hq.reject q hr (graph_sound he)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hju,hjb,below⟩,ht⟩ := ht
  have ret := hQ.return_to src.seed hG.joint q.toSetup hq below
  have back : Rich fam jets R Q (V.price (Raw.index Q)) := ⟨ret.toAtom,hq.full,hq.large⟩
  rcases ht with he|ht
  · exact hq.large.not_ge (finalCost_sound src fit τ h pick halt hn back hju hjb he)
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hb₃,hu₃,hz,hoff,pa',pv',ca',cv',fee'⟩,stop⟩ := ht
  let M := C.follow Q.totalDegree (Raw.index Q)
  let Z₁ := M.plan
  have ha₁ : Offset H.totalDegree (Raw.index H) floor Z₁.z :=
    (Inlet.more_ahead hf₁ hz).sound
  have ha₂ : Offset G.totalDegree (Raw.index G) (W.price (Raw.index G)) Z₁.z :=
    (Inlet.more_ahead hf₂ hz).sound
  have hreserve : Reserve fam jets R₀ (H*G*Q) Z₁ := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul]
    have h12 := (h.prior q.toSetup ha₁).two (h'.prior q.toSetup ha₂) hG.coprime
    rw [← map_mul] at h12
    exact (h12.two (hq.prior q.toSetup hoff.sound) hQ.coprime).narrow le_rfl le_rfl
      (hb₃.trans (Nat.add_le_add_right hd₁ _)) (hu₃.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  let w := U - Raw.index G - Raw.index Q
  have hleft : Raw.index R₀ ≤ w + Raw.index (H*G*Q) := by
    rw [index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero]
    unfold w
    omega
  have htot : (hits fam jets (H*G*Q)).card+275+Z₁.price w < target := by
    have hc := finalCost_sound src fit τ h pick halt hn back hju hjb stop
    change (hits fam jets Q).card ≤ target-(n+m+275+Z₁.price w)-1 at hc
    change n+m+275+Z₁.price w < target at fee'
    rw [hits,locus_mul,locus_mul]
    have ht := (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)) hc)
    unfold hits at ht
    omega
  obtain ⟨P₁,hZ⟩ := hr.retry_cap (W:=Z₁) q.toSetup hQ.joint hleft htot
  change 0<M.degree at pa'
  change 0<M.width at pv'
  change A-G.totalDegree ≤ M.degree + Q.totalDegree at ca'
  change U-Raw.index G ≤ M.width + Raw.index Q at cv'
  obtain ⟨hz',hx⟩ := hZ.focus_tax q hr M.ready pa' pv'
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa'),
          totalDegree_mul_of_isDomain (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
          totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv'),
          index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
          index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hreserve
  exact hz'.reject q hr (graph_sound (of_decide_eq_true (limits_sound M.done (hz'.possible hr hx))))

end Pine71.Contact
end
end UnitTaxWide

section UnitLarchBill
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
def simpleMore (W : Trial) (C : Relay) (A U : ℕ) (b u n floor e v : ℕ) (xs : List (Voucher b u floor)) :=
  let V := C.plan
  let burden := n+275+V.price (U-v)
  let m := C.contribution burden
  (decide (graphI e v (W.price v) true) || listed xs e v (W.price v)) ||
    (decide (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden+m < target) &&
     listed xs e v m &&
     C.direct)

def simpleSpend (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Relay)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+275+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ Below e v (275+e) (120+v) (W.price v)) &&
        simpleMore W (next e v) A U b u n floor e v xs)

structure OpenBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Relay),
    (0<A ∧ 0<U ∧ (Contact.TwinPlan b u floor A U ∨ Contact.JointSeed b u floor A U)) ∧ Taxed W A U ∧ 
      simpleSpend W A U next b u n floor xs=true

end Pine71.Tests
end
end

noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

theorem raiseCount {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor)
    (bill : OpenBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  rw [simpleSpend,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := recoverTax src fit h hn
    ⟨hs.1,hs.2.1,hs.2.2.elim (fun t => t.seed src h fit) (fun t => t.seed src h fit τ)⟩ hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hu,hb,_⟩,ht⟩ := ht
  rw [simpleMore,Bool.or_eq_true,Bool.or_eq_true] at ht
  rcases ht with (he|hx)|ht
  · exact h'.reject q src.seed (graph_sound (of_decide_eq_true he))
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee⟩,choice⟩,last⟩ := ht
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  let m := C.contribution (n+275+V.price (U-Raw.index G))
  have hm : (hits fam jets G).card ≤ m := by
    exact le_of_not_gt fun hbig =>
      Swell.voucher_reject τ src h ⟨h'.toAtom,h'.full,hbig⟩ hG.coprime choice
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+275+V.price (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+275+V.price (U-Raw.index G)+m<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' hc
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  exact hq.reject q hr
      (graph_sound (of_decide_eq_true (limits_sound (C.done last) (hq.possible hr hq'))))
end Pine71.Contact
end
end UnitLarchBill

section UnitRoseBills0
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def roseEnd17 : Trial := ⟨218,33,11,92,[2, 0, 0]⟩
namespace PassroseEnd17
def home : List (List Window) := [
  [⟨3,50,80,1960,296762303,4,1⟩,⟨51,101,2000,4000,424341718,1,1⟩],
  [⟨2,101,99,4000,708754697,4,5⟩],
  [⟨2,90,230,3560,740629491,1,5⟩,⟨91,101,3600,4000,1393391174,1,1⟩],
  [⟨2,82,231,3240,1037536428,1,5⟩,⟨83,101,3280,4000,1728352875,1,1⟩],
  [⟨3,78,414,3080,1037552737,1,5⟩,⟨79,101,3120,4000,2081070080,1,1⟩],
  [⟨3,75,506,2960,1204019390,1,5⟩,⟨76,101,3000,4000,2454641601,1,4⟩],
  [⟨3,73,598,2880,1384345956,1,5⟩,⟨74,101,2920,4000,2851739324,1,5⟩],
  [⟨4,72,690,2840,1584569300,4,6⟩,⟨73,101,2880,4000,3274646941,1,5⟩],
  [⟨4,71,561,2800,2116534917,4,6⟩,⟨72,99,2840,3920,3677974459,1,6⟩,⟨100,101,3960,4000,3725294134,5,5⟩],
  [⟨4,71,627,2800,2400276116,4,6⟩,⟨72,98,2840,3880,4122336246,1,6⟩,⟨99,101,3920,4000,4205292196,5,6⟩],
  [⟨5,72,693,2840,2730581788,4,7⟩,⟨73,97,2880,3840,4587805033,4,6⟩,⟨98,101,3880,4000,4715970801,6,7⟩],
  [⟨5,72,759,2840,3057837873,4,8⟩,⟨73,97,2880,3840,5111159506,4,7⟩,⟨98,100,3880,3960,5221664830,6,7⟩,⟨101,101,4000,4000,5258414325,8,8⟩],
  [⟨5,73,825,2880,3441670278,4,9⟩,⟨74,101,2920,4000,6230244032,4,7⟩],
  [⟨6,73,891,2880,3815429080,4,9⟩,⟨74,101,2920,4000,6869984119,4,8⟩],
  [⟨6,101,957,4000,8895099939,4,9⟩],
  [⟨6,101,1023,4000,9732108274,4,9⟩],
  [⟨7,101,1089,4000,10611203457,4,9⟩],
  [⟨7,101,1155,4000,11532700692,4,9⟩],
  [⟨7,101,1221,4000,12496819189,5,9⟩],
  [⟨8,101,1287,4000,13503697267,5,9⟩],
  [⟨8,101,1353,4000,14553405002,5,9⟩],
  [⟨8,101,1419,4000,15645954779,5,9⟩],
  [⟨9,101,1485,4000,16781310080,5,9⟩],
  [⟨9,101,1551,4000,17959392780,5,9⟩],
  [⟨9,101,1617,4000,19180089213,6,9⟩],
  [⟨10,101,1683,4000,20443255208,6,8⟩],
  [⟨10,101,1749,4000,21748720273,6,8⟩],
  [⟨10,101,1815,4000,24430614355,6,7⟩],
  [⟨11,101,1881,4000,25886254975,6,7⟩],
  [⟨11,101,1947,4000,27385329992,6,7⟩],
  [⟨11,101,2013,4000,28927594844,7,7⟩],
  [⟨12,101,2079,4000,30512789137,7,7⟩],
  [⟨12,101,2145,4000,32140638283,7,7⟩],
  [⟨12,101,2211,4000,33810854876,8,7⟩],
  [⟨13,101,2277,4000,35523139860,8,7⟩],
  [⟨13,101,2343,4000,37277183511,9,7⟩],
  [⟨13,101,2409,4000,39072666271,9,7⟩],
  [⟨14,101,2475,4000,40909259452,10,8⟩],
  [⟨14,101,3542,4000,36290436708,7,8⟩],
  [⟨14,101,3634,4000,37917056994,8,8⟩]]
def far : List (List Window) := [
  [⟨1,50,0,0,1,0,0⟩],
  [⟨2,50,0,0,1,0,0⟩],
  [⟨2,50,0,0,1,0,0⟩],
  [⟨2,50,0,0,1,0,0⟩],
  [⟨3,50,0,0,1,0,0⟩],
  [⟨3,50,0,0,1,0,0⟩],
  [⟨3,50,0,0,1,0,0⟩],
  [⟨4,50,0,0,1,0,0⟩],
  [⟨4,50,0,0,1,0,0⟩],
  [⟨4,50,0,0,1,0,0⟩],
  [⟨5,50,0,0,1,0,0⟩],
  [⟨5,50,0,0,1,0,0⟩],
  [⟨5,50,0,0,1,0,0⟩],
  [⟨6,50,0,0,1,0,0⟩],
  [⟨6,50,0,0,1,0,0⟩],
  [⟨6,50,0,0,1,0,0⟩],
  [⟨7,50,1089,1960,4551698767,4,1⟩],
  [⟨7,50,1155,1960,4891170039,4,1⟩],
  [⟨7,50,1221,1960,5242246169,4,1⟩]]
theorem valid : Taxed roseEnd17 101 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd17
def pickroseEnd17 : Third :=
  ⟨roseEnd17,101,42,PassroseEnd17.valid,by decide +kernel⟩
def roseEnd11 : Trial := ⟨212,26,13,101,[2, 0, 0]⟩
namespace PassroseEnd11
def home : List (List Window) := [
  [⟨3,60,80,2360,321163795,4,1⟩,⟨61,108,2400,4280,776986238,1,1⟩],
  [⟨2,108,99,4280,724099058,4,5⟩],
  [⟨2,96,165,3800,892309184,1,5⟩,⟨97,108,3840,4280,1424064609,1,1⟩],
  [⟨2,89,231,3520,1072380447,1,5⟩,⟨90,108,3560,4280,1768958666,1,1⟩],
  [⟨3,84,297,3320,1261596844,1,5⟩,⟨85,108,3360,4280,2133647333,1,1⟩],
  [⟨3,81,363,3200,1469891907,4,5⟩,⟨82,108,3240,4280,2521526677,1,4⟩],
  [⟨3,79,429,3120,1696352634,4,5⟩,⟨80,108,3160,4280,2935502601,1,5⟩],
  [⟨4,78,495,3080,1948113045,4,6⟩,⟨79,108,3120,4280,3378036096,1,6⟩],
  [⟨4,78,561,3080,2233834321,4,6⟩,⟨79,106,3120,4200,3804721576,4,6⟩,⟨107,108,4240,4280,3851185828,5,5⟩],
  [⟨4,79,627,3120,2563881656,4,7⟩,⟨80,106,3160,4200,4302234858,4,6⟩,⟨107,108,4240,4280,4356652752,6,6⟩],
  [⟨5,79,693,3120,2896881298,4,8⟩,⟨80,105,3160,4160,4801000219,4,7⟩,⟨106,108,4200,4280,4895825477,6,7⟩],
  [⟨5,80,1058,3160,2785294293,4,9⟩,⟨81,105,3200,4160,5360627046,4,7⟩,⟨106,108,4200,4280,5469824168,7,8⟩],
  [⟨5,80,825,3160,3667751167,4,9⟩,⟨81,108,3200,4280,6486397259,4,7⟩],
  [⟨6,81,891,3200,4116221434,5,11⟩,⟨82,108,3240,4280,7165164822,4,7⟩],
  [⟨6,108,957,4280,9292925896,4,8⟩],
  [⟨6,108,1023,4280,10183530367,4,8⟩],
  [⟨7,108,1089,4280,11120004009,5,8⟩],
  [⟨7,108,1155,4280,12102651765,5,8⟩],
  [⟨7,108,1221,4280,13131681294,5,8⟩],
  [⟨8,108,1287,4280,14207219054,5,8⟩],
  [⟨8,108,1886,4280,13001909780,5,8⟩],
  [⟨8,108,1978,4280,13993146064,5,8⟩],
  [⟨9,108,2070,4280,15023841305,5,8⟩],
  [⟨9,108,2162,4280,16093922078,5,8⟩],
  [⟨9,108,2254,4280,17203285889,5,8⟩],
  [⟨10,108,2346,4280,18351805455,5,8⟩],
  [⟨10,108,2438,4280,19539332237,6,7⟩],
  [⟨10,108,2530,4280,21946158989,5,7⟩],
  [⟨11,108,2622,4280,23271019962,6,7⟩],
  [⟨11,108,2714,4280,24635995520,6,7⟩],
  [⟨11,108,2806,4280,26040877610,6,7⟩],
  [⟨12,108,2898,4280,27485445631,6,7⟩],
  [⟨12,108,2990,4280,28969467779,6,7⟩],
  [⟨12,108,3082,4280,30492702170,7,7⟩],
  [⟨13,108,3174,4280,32054897791,7,7⟩],
  [⟨13,108,3266,4280,33655795294,7,7⟩],
  [⟨13,108,3358,4280,35295127673,8,7⟩],
  [⟨14,108,3450,4280,36972620829,8,7⟩]]
def far : List (List Window) := [
  [⟨1,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,1023,2120,4408602170,4,1⟩],
  [⟨7,54,1089,2120,4758160808,4,1⟩],
  [⟨7,54,1155,2120,5120775354,4,1⟩]]
theorem valid : Taxed roseEnd11 108 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd11
def pickroseEnd11 : Third :=
  ⟨roseEnd11,108,40,PassroseEnd11.valid,by decide +kernel⟩
def roseEnd21 : Trial := ⟨225,21,14,125,[2, 0, 0]⟩
namespace PassroseEnd21
def home : List (List Window) := [
  [⟨3,53,80,2080,310563959,4,1⟩,⟨54,113,2120,4480,456332702,1,1⟩],
  [⟨2,113,99,4480,762939932,4,5⟩],
  [⟨2,101,230,4000,799593267,1,5⟩,⟨102,113,4040,4480,1500301204,1,1⟩],
  [⟨2,93,231,3680,1128477161,1,5⟩,⟨94,113,3720,4480,1863200273,1,1⟩],
  [⟨3,88,414,3480,1127330919,1,5⟩,⟨89,113,3520,4480,2246702977,1,4⟩],
  [⟨3,85,506,3360,1314433176,1,5⟩,⟨86,113,3400,4480,2654366215,1,4⟩],
  [⟨3,82,429,3240,1775880068,4,5⟩,⟨83,113,3280,4480,3089240415,1,5⟩],
  [⟨4,81,495,3200,2039070938,4,6⟩,⟨82,112,3240,4440,3534221131,1,5⟩,⟨113,113,4480,4480,3553915665,5,5⟩],
  [⟨4,81,561,3200,2337019707,4,6⟩,⟨82,110,3240,4360,3980610733,4,6⟩,⟨111,113,4400,4480,4050564894,5,5⟩],
  [⟨4,82,874,3240,2273226683,4,7⟩,⟨83,109,3280,4320,4471730799,4,6⟩,⟨110,113,4360,4480,4580989241,6,6⟩],
  [⟨5,82,693,3240,3026987171,4,8⟩,⟨83,109,3280,4320,5019887254,4,7⟩,⟨110,113,4360,4480,5146664436,6,7⟩],
  [⟨5,82,759,3240,3397637979,4,8⟩,⟨83,109,3280,4320,5602849486,4,7⟩,⟨110,112,4360,4440,5712354144,7,8⟩,⟨113,113,4480,4480,5748785896,8,8⟩],
  [⟨5,83,825,3280,3828251753,5,10⟩,⟨84,113,3320,4480,6816623577,4,7⟩],
  [⟨6,83,1242,3280,3606969392,4,10⟩,⟨84,113,3320,4480,7528588794,4,8⟩],
  [⟨6,113,957,4480,9762709054,4,9⟩],
  [⟨6,113,1023,4480,10696834550,5,9⟩],
  [⟨7,113,1089,4480,11679091317,5,9⟩],
  [⟨7,113,1610,4480,10780121895,4,9⟩],
  [⟨7,113,1702,4480,11695680682,5,9⟩],
  [⟨8,113,1794,4480,12652691846,5,8⟩],
  [⟨8,113,1886,4480,13651226752,5,8⟩],
  [⟨8,113,1978,4480,14691305820,5,8⟩],
  [⟨9,113,2070,4480,15772906641,5,8⟩],
  [⟨9,113,2162,4480,16895970652,5,8⟩],
  [⟨9,113,2254,4480,18060408654,5,8⟩],
  [⟨10,113,2346,4480,19266105355,6,8⟩],
  [⟨10,113,2438,4480,20512923118,6,8⟩],
  [⟨10,113,2530,4480,23041474615,6,7⟩],
  [⟨11,113,2622,4480,24432882414,6,7⟩],
  [⟨11,113,2714,4480,25866636620,6,7⟩],
  [⟨11,113,2806,4480,27342538415,6,7⟩],
  [⟨12,113,2898,4480,28860375944,7,7⟩],
  [⟨12,113,2990,4480,30419925752,7,7⟩],
  [⟨12,113,3082,4480,32020953989,7,7⟩],
  [⟨13,113,3174,4480,33663217428,8,8⟩],
  [⟨13,113,3266,4480,35346464324,8,8⟩],
  [⟨13,113,3358,4480,37070435134,9,8⟩]]
def far : List (List Window) := [
  [⟨1,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,1023,2200,4609270185,4,1⟩],
  [⟨7,56,1089,2200,4973828894,4,1⟩]]
theorem valid : Taxed roseEnd21 113 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd21
def pickroseEnd21 : Third :=
  ⟨roseEnd21,113,39,PassroseEnd21.valid,by decide +kernel⟩
def roseEnd14 : Trial := ⟨213,29,13,135,[2, 0, 0]⟩
namespace PassroseEnd14
def home : List (List Window) := [
  [⟨3,57,80,2240,313616287,4,1⟩,⟨58,105,2280,4160,767783302,1,1⟩],
  [⟨2,105,99,4160,715168334,4,5⟩],
  [⟨2,94,230,3720,749949203,1,5⟩,⟨95,105,3760,4160,1406326534,1,1⟩],
  [⟨2,86,231,3400,1054291395,1,5⟩,⟨87,105,3440,4160,1746026435,1,1⟩],
  [⟨3,81,297,3200,1237793152,1,5⟩,⟨82,105,3240,4160,2104694008,1,1⟩],
  [⟨3,78,363,3080,1439595441,1,5⟩,⟨79,105,3120,4160,2485602478,1,4⟩],
  [⟨3,76,429,3000,1658673286,4,5⟩,⟨77,105,3040,4160,2891560102,1,5⟩],
  [⟨4,76,690,3000,1627287726,4,6⟩,⟨77,105,3040,4160,3324952751,1,6⟩],
  [⟨4,75,561,2960,2178634696,4,6⟩,⟨76,103,3000,4080,3741032251,4,6⟩,⟨104,105,4120,4160,3787783179,5,5⟩],
  [⟨4,76,874,3000,2119139858,4,7⟩,⟨77,102,3040,4040,4199602191,4,6⟩,⟨103,105,4080,4160,4281712112,6,6⟩],
  [⟨5,76,693,3000,2820037357,4,8⟩,⟨77,102,3040,4040,4712865484,4,7⟩,⟨103,105,4080,4160,4808100260,6,7⟩],
  [⟨5,77,1058,3040,2709546024,4,9⟩,⟨78,102,3080,4040,5258461733,4,7⟩,⟨103,105,4080,4160,5368049270,7,8⟩],
  [⟨5,77,825,3040,3564745699,4,9⟩,⟨78,105,3080,4160,6363738526,4,7⟩],
  [⟨6,78,1242,3080,3391388043,4,11⟩,⟨79,105,3120,4160,7025271047,4,8⟩],
  [⟨6,105,957,4160,9106091559,4,8⟩],
  [⟨6,105,1023,4160,9973215762,4,8⟩],
  [⟨7,105,1089,4160,10884627013,4,8⟩],
  [⟨7,105,1155,4160,11840631011,5,8⟩],
  [⟨7,105,1221,4160,12841436998,5,8⟩],
  [⟨8,105,1287,4160,13887173436,5,8⟩],
  [⟨8,105,1353,4160,14977901038,5,8⟩],
  [⟨8,105,1978,4160,13667131361,5,8⟩],
  [⟨9,105,2070,4160,14668545776,5,8⟩],
  [⟨9,105,2162,4160,15708014005,5,8⟩],
  [⟨9,105,2254,4160,16785434641,5,8⟩],
  [⟨10,105,2346,4160,17900681194,5,8⟩],
  [⟨10,105,2438,4160,19053605616,5,8⟩],
  [⟨10,105,2530,4160,21401337996,5,7⟩],
  [⟨11,105,2622,4160,22687313782,6,7⟩],
  [⟨11,105,2714,4160,24012011729,6,7⟩],
  [⟨11,105,2806,4160,25375223218,6,7⟩],
  [⟨12,105,2898,4160,26776726802,6,7⟩],
  [⟨12,105,2990,4160,28216289564,6,7⟩],
  [⟨12,105,3082,4160,29693668251,7,7⟩],
  [⟨13,105,3174,4160,31208610232,7,7⟩],
  [⟨13,105,3266,4160,32760854301,7,7⟩],
  [⟨13,105,3358,4160,34350131363,7,7⟩],
  [⟨14,105,3450,4160,35976165006,8,7⟩]]
def far : List (List Window) := [
  [⟨1,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨7,52,1089,2040,4641423848,4,1⟩],
  [⟨7,52,1155,2040,4991943541,4,1⟩]]
theorem valid : Taxed roseEnd14 105 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd14
def pickroseEnd14 : Third :=
  ⟨roseEnd14,105,40,PassroseEnd14.valid,by decide +kernel⟩
def roseEnd18 : Trial := ⟨220,25,13,93,[2, 0, 0]⟩
namespace PassroseEnd18
def home : List (List Window) := [
  [⟨3,59,80,2320,324353354,4,1⟩,⟨60,109,2360,4320,795145299,1,1⟩],
  [⟨2,109,99,4320,740686613,4,4⟩],
  [⟨2,99,165,3920,922950229,1,5⟩,⟨100,109,3960,4320,1456494029,1,1⟩],
  [⟨2,91,231,3600,1103789833,1,5⟩,⟨92,109,3640,4320,1808430061,1,1⟩],
  [⟨3,87,414,3440,1109289574,1,5⟩,⟨88,109,3480,4320,2180112791,1,1⟩],
  [⟨3,83,363,3280,1513953777,4,5⟩,⟨84,109,3320,4320,2574954269,1,4⟩],
  [⟨3,82,598,3240,1493547776,1,6⟩,⟨83,109,3280,4320,2995882583,1,4⟩],
  [⟨4,81,690,3200,1715827822,4,6⟩,⟨82,109,3240,4320,3445385981,1,5⟩],
  [⟨4,80,561,3160,2300352226,4,6⟩,⟨81,109,3200,4320,3925553756,1,6⟩],
  [⟨4,81,627,3200,2638984311,4,7⟩,⟨82,108,3240,4280,4410807315,4,6⟩,⟨109,109,4320,4320,4438119128,5,5⟩],
  [⟨5,81,693,3200,2981097724,4,8⟩,⟨82,108,3240,4280,4952812643,4,7⟩,⟨109,109,4320,4320,4984503126,6,6⟩],
  [⟨5,82,1058,3240,2864988512,4,9⟩,⟨83,108,3280,4280,5529378156,4,7⟩,⟨109,109,4320,4320,5565857359,7,7⟩],
  [⟨5,82,825,3240,3772031972,4,9⟩,⟨83,109,3280,4320,6598739459,4,6⟩],
  [⟨6,83,891,3280,4231490838,5,11⟩,⟨84,109,3320,4320,7285791196,4,7⟩],
  [⟨6,109,957,4320,9445173197,4,7⟩],
  [⟨6,109,1023,4320,10346095113,4,7⟩],
  [⟨7,109,1089,4320,11293200970,5,7⟩],
  [⟨7,109,1155,4320,12286818499,5,7⟩],
  [⟨7,109,1221,4320,13327175643,5,7⟩],
  [⟨8,109,1287,4320,14414416866,5,7⟩],
  [⟨8,109,1886,4320,13187908115,5,7⟩],
  [⟨8,109,1978,4320,14189747540,5,7⟩],
  [⟨9,109,2070,4320,15231400797,5,7⟩],
  [⟨9,109,2162,4320,16312803850,5,7⟩],
  [⟨9,109,2254,4320,17433862543,5,7⟩],
  [⟨10,109,2346,4320,18594457013,5,7⟩],
  [⟨10,109,2438,4320,19794445345,5,7⟩],
  [⟨10,109,2530,4320,22234172374,5,6⟩],
  [⟨11,109,2622,4320,23572992295,6,6⟩],
  [⟨11,109,2714,4320,24952342244,6,6⟩],
  [⟨11,109,2806,4320,26372019225,6,6⟩],
  [⟨12,109,2898,4320,27831807254,6,7⟩],
  [⟨12,109,2990,4320,29331478761,6,7⟩],
  [⟨12,109,3082,4320,30870795769,7,7⟩],
  [⟨13,109,3174,4320,32449510886,7,7⟩],
  [⟨13,109,3266,4320,34067368142,7,7⟩],
  [⟨13,109,3358,4320,35724103694,7,7⟩],
  [⟨14,109,3450,4320,37419446431,8,7⟩]]
def far : List (List Window) := [
  [⟨1,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,1023,2120,4463022324,4,1⟩],
  [⟨7,54,1089,2120,4814655189,4,1⟩],
  [⟨7,54,1155,2120,5179249079,4,1⟩]]
theorem valid : Taxed roseEnd18 109 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd18
def pickroseEnd18 : Third :=
  ⟨roseEnd18,109,40,PassroseEnd18.valid,by decide +kernel⟩
def roseEnd25 : Trial := ⟨267,21,13,123,[2, 0, 0]⟩
namespace PassroseEnd25
def home : List (List Window) := [
  [⟨3,19,80,720,199439576,4,1⟩,⟨20,113,760,4480,496790601,1,1⟩],
  [⟨2,113,138,4480,702899300,4,4⟩],
  [⟨2,106,230,4200,888773508,1,5⟩,⟨107,113,4240,4480,1628500906,1,1⟩],
  [⟨2,97,322,3840,1057833291,1,5⟩,⟨98,113,3880,4480,2017268229,1,1⟩],
  [⟨3,91,414,3600,1236561400,1,5⟩,⟨92,113,3640,4480,2425176739,1,1⟩],
  [⟨3,87,506,3440,1428746355,1,5⟩,⟨88,113,3480,4480,2855658437,1,4⟩],
  [⟨3,84,429,3320,1925194407,4,5⟩,⟨85,113,3360,4480,3311702128,1,4⟩],
  [⟨4,82,495,3240,2186546781,4,5⟩,⟨83,113,3280,4480,3795892572,1,5⟩],
  [⟨4,82,782,3240,2117563897,4,6⟩,⟨83,113,3280,4480,4310442674,1,5⟩],
  [⟨4,81,627,3200,2804721381,4,6⟩,⟨82,112,3240,4440,4829157506,4,6⟩,⟨113,113,4480,4480,4857226888,5,5⟩],
  [⟨5,82,693,3240,3182416477,4,7⟩,⟨83,111,3280,4400,5372901941,4,6⟩,⟨112,113,4440,4480,5437816437,6,6⟩],
  [⟨5,82,759,3240,3559617732,4,8⟩,⟨83,111,3280,4400,5979063773,4,7⟩,⟨112,113,4440,4480,6053514943,6,6⟩],
  [⟨5,82,825,3240,3960400385,5,8⟩,⟨83,113,3280,4480,7167442826,4,6⟩],
  [⟨6,83,1242,3280,3754246237,4,10⟩,⟨84,113,3320,4480,7892380174,4,7⟩],
  [⟨6,113,957,4480,10205610413,4,7⟩],
  [⟨6,113,1023,4480,11152545829,4,8⟩],
  [⟨7,113,1089,4480,12146550828,5,8⟩],
  [⟨7,113,1155,4480,13188078220,5,8⟩],
  [⟨7,113,1702,4480,12109755555,4,8⟩],
  [⟨8,113,1794,4480,13074551472,5,8⟩],
  [⟨8,113,1886,4480,14080292350,5,8⟩],
  [⟨8,113,1978,4480,15127060269,5,8⟩],
  [⟨9,113,2070,4480,16214887896,5,8⟩],
  [⟨9,113,2162,4480,17343765761,5,8⟩],
  [⟨9,113,2254,4480,18513648345,5,8⟩],
  [⟨10,113,2346,4480,19724459190,5,8⟩],
  [⟨10,113,2438,4480,20976095177,6,9⟩],
  [⟨10,113,2530,4480,23570105413,5,7⟩],
  [⟨11,113,2622,4480,24966681927,6,7⟩],
  [⟨11,113,2714,4480,26405348666,6,7⟩],
  [⟨11,113,2806,4480,27885931943,6,7⟩],
  [⟨12,113,2898,4480,29408242396,6,7⟩],
  [⟨12,113,2990,4480,30972076723,7,8⟩],
  [⟨12,113,3082,4480,32577219154,7,8⟩],
  [⟨13,113,3174,4480,34223442697,7,8⟩],
  [⟨13,113,3266,4480,35910510202,8,8⟩],
  [⟨13,113,3358,4480,37638175272,8,8⟩],
  [⟨14,113,3450,4480,39406183033,9,9⟩]]
def far : List (List Window) := [
  [⟨1,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨7,56,0,0,1,0,0⟩],
  [⟨7,56,1155,2200,5649658811,4,1⟩]]
theorem valid : Taxed roseEnd25 113 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd25
def pickroseEnd25 : Third :=
  ⟨roseEnd25,113,40,PassroseEnd25.valid,by decide +kernel⟩
def roseEnd15 : Trial := ⟨217,23,14,128,[2, 0, 0]⟩
namespace PassroseEnd15
def home : List (List Window) := [
  [⟨3,59,80,2320,322143684,4,1⟩,⟨60,111,2360,4400,797028634,1,1⟩],
  [⟨2,111,99,4400,742806927,4,5⟩],
  [⟨2,99,165,3920,917084932,1,5⟩,⟨100,111,3960,4400,1460852040,1,1⟩],
  [⟨2,91,231,3600,1097070808,1,5⟩,⟨92,111,3640,4400,1814758148,1,1⟩],
  [⟨3,86,297,3400,1291599695,1,5⟩,⟨87,111,3440,4400,2189054746,1,4⟩],
  [⟨3,83,363,3280,1505659424,4,5⟩,⟨84,111,3320,4400,2587242818,1,4⟩],
  [⟨3,81,429,3200,1738381741,4,5⟩,⟨82,111,3240,4400,3012318396,1,5⟩],
  [⟨4,81,690,3200,1707581835,4,6⟩,⟨82,111,3240,4400,3466819038,1,6⟩],
  [⟨4,80,561,3160,2290030430,4,6⟩,⟨81,109,3200,4320,3906434437,4,6⟩,⟨110,111,4360,4400,3952867756,5,5⟩],
  [⟨4,81,627,3200,2628050502,4,7⟩,⟨82,108,3240,4280,4390577631,4,6⟩,⟨109,111,4320,4400,4472219079,6,6⟩],
  [⟨5,81,693,3200,2969652630,4,8⟩,⟨82,108,3240,4280,4931519628,4,7⟩,⟨109,111,4320,4400,5026305920,6,7⟩],
  [⟨5,82,759,3240,3365901013,4,9⟩,⟨83,108,3280,4280,5507120882,4,7⟩,⟨109,111,4320,4400,5616284924,7,8⟩],
  [⟨5,82,825,3240,3759688042,5,9⟩,⟨83,111,3280,4400,6660473229,4,7⟩],
  [⟨6,83,891,3280,4218752333,5,11⟩,⟨84,111,3320,4400,7358312256,4,7⟩],
  [⟨6,111,957,4400,9544521273,4,8⟩],
  [⟨6,111,1023,4400,10460409670,5,8⟩],
  [⟨7,111,1089,4400,11423596325,5,8⟩],
  [⟨7,111,1155,4400,12434401847,5,8⟩],
  [⟨7,111,1702,4400,11444430675,4,8⟩],
  [⟨8,111,1794,4400,12383037649,5,8⟩],
  [⟨8,111,1886,4400,13362395773,5,8⟩],
  [⟨8,111,1978,4400,14382513654,5,8⟩],
  [⟨9,111,2070,4400,15443358448,5,8⟩],
  [⟨9,111,2162,4400,16544862355,5,8⟩],
  [⟨9,111,2254,4400,17686927951,5,8⟩],
  [⟨10,111,2346,4400,18869432591,6,8⟩],
  [⟨10,111,2438,4400,20092232023,6,8⟩],
  [⟨10,111,2530,4400,22567670289,6,7⟩],
  [⟨11,111,2622,4400,23932135761,6,7⟩],
  [⟨11,111,2714,4400,25338071687,6,7⟩],
  [⟨11,111,2806,4400,26785273958,6,7⟩],
  [⟨12,111,2898,4400,28273525806,6,7⟩],
  [⟨12,111,2990,4400,29802599180,7,7⟩],
  [⟨12,111,3082,4400,31372255903,7,7⟩],
  [⟨13,111,3174,4400,32982248646,7,7⟩],
  [⟨13,111,3266,4400,34632321747,8,7⟩],
  [⟨13,111,3358,4400,36322211898,8,7⟩]]
def far : List (List Window) := [
  [⟨1,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨6,55,0,0,1,0,0⟩],
  [⟨6,55,0,0,1,0,0⟩],
  [⟨6,55,1023,2160,4498755124,4,1⟩],
  [⟨7,55,1089,2160,4855429241,4,1⟩]]
theorem valid : Taxed roseEnd15 111 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd15
def pickroseEnd15 : Third :=
  ⟨roseEnd15,111,39,PassroseEnd15.valid,by decide +kernel⟩
def roseEnd3 : Trial := ⟨367,31,11,118,[2, 0, 0]⟩
namespace PassroseEnd3
def home : List (List Window) := [
  [⟨3,6,80,200,124785061,1,1⟩,⟨7,96,240,3800,535804536,4,1⟩,⟨97,103,3840,4080,997157832,1,1⟩],
  [⟨2,103,138,4080,782480215,4,1⟩],
  [⟨2,103,165,4080,1199681486,4,4⟩],
  [⟨2,103,231,4080,1490026308,1,4⟩],
  [⟨3,101,414,4000,1507462959,1,5⟩,⟨102,103,4040,4080,2668810356,1,1⟩],
  [⟨3,96,363,3800,2038476696,1,5⟩,⟨97,103,3840,4080,3122481859,1,1⟩],
  [⟨3,93,598,3680,1971623581,1,5⟩,⟨94,103,3720,4080,3595969369,1,1⟩],
  [⟨4,91,690,3600,2233009034,1,5⟩,⟨92,103,3640,4080,4091495308,1,1⟩],
  [⟨4,89,561,3520,2950371908,4,5⟩,⟨90,103,3560,4080,4611033298,1,1⟩],
  [⟨4,88,627,3480,3301301765,4,6⟩,⟨89,103,3520,4080,5156323169,1,1⟩],
  [⟨5,88,693,3480,3696113851,4,6⟩,⟨89,103,3520,4080,5728886374,1,1⟩],
  [⟨5,89,1058,3520,3517484265,4,7⟩,⟨90,103,3560,4080,6330042497,1,1⟩],
  [⟨5,89,825,3520,4594508234,4,7⟩,⟨90,103,3560,4080,7470162731,1,1⟩],
  [⟨6,89,891,3520,5067118771,4,8⟩,⟨90,103,3560,4080,8169522059,1,1⟩],
  [⟨6,103,957,4080,10494470250,4,4⟩],
  [⟨6,103,1023,4080,11395924874,4,4⟩],
  [⟨7,103,1089,4080,12337017513,4,4⟩],
  [⟨7,103,1155,4080,13318361969,4,4⟩],
  [⟨7,103,1221,4080,14340458730,4,5⟩],
  [⟨8,103,1287,4080,15403708342,4,5⟩],
  [⟨8,103,1353,4080,16508423386,4,5⟩],
  [⟨8,103,1419,4080,17654839122,4,5⟩],
  [⟨9,103,1485,4080,18843122875,4,5⟩],
  [⟨9,103,1551,4080,20073382288,5,5⟩],
  [⟨9,103,1617,4080,21345672531,5,5⟩],
  [⟨10,103,1683,4080,22660002581,5,5⟩],
  [⟨10,103,1749,4080,24016340697,5,5⟩],
  [⟨10,103,1815,4080,27010439294,5,5⟩],
  [⟨11,103,1881,4080,28522056198,5,5⟩],
  [⟨11,103,1947,4080,30077028271,5,5⟩],
  [⟨11,103,2013,4080,31675217017,5,5⟩],
  [⟨12,103,2079,4080,33316458563,5,5⟩],
  [⟨12,103,2145,4080,35000566205,6,5⟩],
  [⟨12,103,2211,4080,36727332635,6,5⟩],
  [⟨13,103,2277,4080,38496531877,6,5⟩],
  [⟨13,103,2343,4080,40307920968,6,5⟩],
  [⟨13,103,2409,4080,42161241432,6,5⟩],
  [⟨14,103,2475,4080,44056220552,7,5⟩],
  [⟨14,103,2541,4080,45992572490,7,5⟩],
  [⟨14,103,2607,4080,47969999255,7,5⟩]]
def far : List (List Window) := [
  [⟨1,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨7,51,0,0,1,0,0⟩],
  [⟨7,51,0,0,1,0,0⟩],
  [⟨7,51,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd3 103 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd3
def pickroseEnd3 : Third :=
  ⟨roseEnd3,103,42,PassroseEnd3.valid,by decide +kernel⟩
def roseEnd2 : Trial := ⟨276,30,12,153,[2, 0, 0]⟩
namespace PassroseEnd2
def home : List (List Window) := [
  [⟨3,14,80,520,172629095,4,1⟩,⟨15,104,560,4120,484229561,1,1⟩],
  [⟨2,104,138,4120,684280395,4,4⟩],
  [⟨2,101,165,4000,1037265367,4,5⟩,⟨102,104,4040,4120,1584806612,1,1⟩],
  [⟨2,92,231,3640,1229784384,1,5⟩,⟨93,104,3680,4120,1960243440,1,1⟩],
  [⟨3,87,414,3440,1222867655,1,5⟩,⟨88,104,3480,4120,2352406406,1,1⟩],
  [⟨3,83,506,3280,1408981761,1,5⟩,⟨84,104,3320,4120,2764347375,1,1⟩],
  [⟨3,80,429,3160,1893448853,4,5⟩,⟨81,104,3200,4120,3198743373,1,4⟩],
  [⟨4,78,495,3080,2145103396,4,5⟩,⟨79,104,3120,4120,3657931048,1,4⟩],
  [⟨4,78,782,3080,2073388084,4,6⟩,⟨79,104,3120,4120,4143931884,1,5⟩],
  [⟨4,77,627,3040,2740141451,4,6⟩,⟨78,104,3080,4120,4658477396,1,5⟩],
  [⟨5,77,693,3040,3076629837,4,6⟩,⟨78,104,3080,4120,5203035839,1,6⟩],
  [⟨5,78,759,3080,3466152516,4,8⟩,⟨79,104,3120,4120,5778839787,4,6⟩],
  [⟨5,78,825,3080,3849951270,4,8⟩,⟨79,104,3120,4120,6835254284,4,5⟩],
  [⟨6,78,891,3080,4256107395,4,8⟩,⟨79,104,3120,4120,7510819410,4,6⟩],
  [⟨6,104,957,4120,9692693749,4,6⟩],
  [⟨6,104,1023,4120,10571718018,4,6⟩],
  [⟨7,104,1089,4120,11492952217,4,6⟩],
  [⟨7,104,1155,4120,12456852759,4,6⟩],
  [⟨7,104,1221,4120,13463768309,5,6⟩],
  [⟨8,104,1287,4120,14513955038,5,7⟩],
  [⟨8,104,1353,4120,15607589756,5,7⟩],
  [⟨8,104,1419,4120,16744781144,5,7⟩],
  [⟨9,104,1485,4120,17925579340,5,7⟩],
  [⟨9,104,1551,4120,19149984076,5,7⟩],
  [⟨9,104,2254,4120,17317943758,5,7⟩],
  [⟨10,104,2346,4120,18430278534,5,7⟩],
  [⟨10,104,2438,4120,19579396189,5,7⟩],
  [⟨10,104,2530,4120,22004647683,5,6⟩],
  [⟨11,104,2622,4120,23285966466,5,6⟩],
  [⟨11,104,2714,4120,24605150725,5,6⟩],
  [⟨11,104,2806,4120,25962029304,5,6⟩],
  [⟨12,104,2898,4120,27356414323,6,6⟩],
  [⟨12,104,2990,4120,28788102936,6,6⟩],
  [⟨12,104,3082,4120,30256878840,6,7⟩],
  [⟨13,104,3174,4120,31762513562,6,7⟩],
  [⟨13,104,3266,4120,33304767558,6,7⟩],
  [⟨13,104,3358,4120,34883391159,7,7⟩],
  [⟨14,104,3450,4120,36498125379,7,7⟩],
  [⟨14,104,3542,4120,38148702609,7,7⟩]]
def far : List (List Window) := [
  [⟨1,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd2 104 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd2
def pickroseEnd2 : Third :=
  ⟨roseEnd2,104,41,PassroseEnd2.valid,by decide +kernel⟩
def roseEnd6 : Trial := ⟨333,29,10,41,[2, 0, 0]⟩
namespace PassroseEnd6
def home : List (List Window) := [
  [⟨3,5,80,160,106782592,1,1⟩,⟨6,74,200,2920,447385543,4,1⟩,⟨75,105,2960,4160,959243807,1,1⟩],
  [⟨2,105,138,4160,753554645,4,1⟩],
  [⟨2,105,165,4160,1157085301,4,4⟩],
  [⟨2,103,322,4080,1208593145,1,5⟩,⟨104,105,4120,4160,2153061732,1,1⟩],
  [⟨3,96,297,3800,1654827087,1,5⟩,⟨97,105,3840,4160,2577484522,1,1⟩],
  [⟨3,92,363,3640,1908567155,1,5⟩,⟨93,105,3680,4160,3020462134,1,1⟩],
  [⟨3,89,429,3520,2176772201,4,5⟩,⟨90,105,3560,4160,3484606505,1,1⟩],
  [⟨4,87,495,3440,2466314585,4,5⟩,⟨88,105,3480,4160,3972231412,1,1⟩],
  [⟨4,86,782,3400,2362518340,4,6⟩,⟨87,105,3440,4160,4485372836,1,1⟩],
  [⟨4,85,627,3360,3119602430,4,6⟩,⟨86,105,3400,4160,5025807414,1,1⟩],
  [⟨5,105,693,4160,6596620757,4,4⟩],
  [⟨5,105,759,4160,7303330779,4,5⟩],
  [⟨5,105,825,4160,8626351381,4,4⟩],
  [⟨6,105,891,4160,9451401867,4,5⟩],
  [⟨6,105,957,4160,10316302757,4,5⟩],
  [⟨6,105,1023,4160,11221900575,4,5⟩],
  [⟨7,105,1089,4160,12168893659,4,5⟩],
  [⟨7,105,1155,4160,13157850261,4,5⟩],
  [⟨7,105,1221,4160,14189224838,4,5⟩],
  [⟨8,105,1287,4160,15263372555,4,5⟩],
  [⟨8,105,1353,4160,16380562067,4,5⟩],
  [⟨8,105,1419,4160,17540986714,4,5⟩],
  [⟨9,105,1485,4160,18744774268,5,5⟩],
  [⟨9,105,1551,4160,19991995374,5,5⟩],
  [⟨9,105,1617,4160,21282670853,5,5⟩],
  [⟨10,105,1683,4160,22616777981,5,5⟩],
  [⟨10,105,1749,4160,23994255902,5,6⟩],
  [⟨10,105,1815,4160,26978113620,5,5⟩],
  [⟨11,105,1881,4160,28513793114,5,5⟩],
  [⟨11,105,1947,4160,30094206629,5,5⟩],
  [⟨11,105,2013,4160,31719193284,5,5⟩],
  [⟨12,105,2079,4160,33388568849,6,5⟩],
  [⟨12,105,2145,4160,35102128166,6,5⟩],
  [⟨12,105,2211,4160,36859647238,6,5⟩],
  [⟨13,105,2277,4160,38660885041,6,6⟩],
  [⟨13,105,2343,4160,40505585088,6,6⟩],
  [⟨13,105,2409,4160,42393476780,7,6⟩],
  [⟨14,105,2475,4160,44324276583,7,6⟩],
  [⟨14,105,2541,4160,46297689037,7,6⟩],
  [⟨14,105,2607,4160,48313407641,8,6⟩],
  [⟨15,105,2673,4160,50371115614,8,6⟩]]
def far : List (List Window) := [
  [⟨1,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd6 105 43 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd6
def pickroseEnd6 : Third :=
  ⟨roseEnd6,105,43,PassroseEnd6.valid,by decide +kernel⟩
def roseEnd0 : Trial := ⟨471,31,10,78,[3, 0, 0]⟩
namespace PassroseEnd0
def home : List (List Window) := [
  [⟨4,8,120,280,166420046,1,1⟩,⟨9,103,320,4080,628703454,4,1⟩],
  [⟨2,103,138,4080,884422324,4,1⟩],
  [⟨2,103,165,4080,1352234883,4,1⟩],
  [⟨2,103,231,4080,1673478172,1,4⟩],
  [⟨3,103,297,4080,2009558334,1,4⟩],
  [⟨3,103,363,4080,2363158474,1,4⟩],
  [⟨3,103,429,4080,2736624455,1,5⟩],
  [⟨4,102,495,4040,3113627343,1,5⟩,⟨103,103,4080,4080,4555906995,1,1⟩],
  [⟨4,100,561,3960,3486304598,4,5⟩,⟨101,103,4000,4080,5115539430,1,1⟩],
  [⟨4,99,627,3920,3894868237,4,6⟩,⟨100,103,3960,4080,5698816996,1,1⟩],
  [⟨5,98,693,3880,4321122768,4,6⟩,⟨99,103,3920,4080,6307271687,1,1⟩],
  [⟨5,98,759,3880,4798311034,4,6⟩,⟨99,103,3920,4080,6942262938,1,1⟩],
  [⟨5,99,1150,3920,4529075988,4,7⟩,⟨100,103,3960,4080,8178547870,1,1⟩],
  [⟨6,103,891,4080,10506992461,4,1⟩],
  [⟨6,103,957,4080,11407147626,4,1⟩],
  [⟨6,103,1023,4080,12344017276,4,1⟩],
  [⟨7,103,1089,4080,13318462774,4,1⟩],
  [⟨7,103,1155,4080,14331220770,4,1⟩],
  [⟨7,103,1221,4080,15382915075,4,1⟩],
  [⟨8,103,1287,4080,16474067782,4,1⟩],
  [⟨8,103,1353,4080,17605109562,4,1⟩],
  [⟨8,103,1419,4080,18776389110,4,1⟩],
  [⟨9,103,1485,4080,19988181732,4,1⟩],
  [⟨9,103,1551,4080,21240697100,4,1⟩],
  [⟨9,103,1617,4080,22534086222,4,1⟩],
  [⟨10,103,1683,4080,23868447663,4,1⟩],
  [⟨10,103,1749,4080,25243833098,4,1⟩],
  [⟨10,103,1815,4080,28409615879,4,1⟩],
  [⟨11,103,1881,4080,29941643087,4,1⟩],
  [⟨11,103,1947,4080,31516137476,5,1⟩],
  [⟨11,103,2013,4080,33133028144,5,1⟩],
  [⟨12,103,2079,4080,34792213844,5,1⟩],
  [⟨12,103,2145,4080,36493565840,5,1⟩],
  [⟨12,103,2211,4080,38236930426,5,1⟩],
  [⟨13,103,2277,4080,40022131166,5,1⟩],
  [⟨13,103,2343,4080,41848970864,5,4⟩],
  [⟨13,103,2409,4080,43717233320,5,4⟩],
  [⟨14,103,2475,4080,45626684869,5,4⟩],
  [⟨14,103,2541,4080,47577075749,6,5⟩],
  [⟨14,103,2607,4080,49568141311,6,5⟩],
  [⟨15,103,2673,4080,51599603080,6,5⟩]]
def far : List (List Window) := [
  [⟨1,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨7,51,0,0,1,0,0⟩],
  [⟨7,51,0,0,1,0,0⟩],
  [⟨7,51,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd0 103 43 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd0
def pickroseEnd0 : Third :=
  ⟨roseEnd0,103,43,PassroseEnd0.valid,by decide +kernel⟩
def roseEnd10 : Trial := ⟨591,28,10,34,[3, 0, 0]⟩
namespace PassroseEnd10
def home : List (List Window) := [
  [⟨4,20,120,760,304686212,4,1⟩,⟨21,106,800,4200,714293458,1,1⟩],
  [⟨2,106,138,4200,1003645788,4,1⟩],
  [⟨2,106,165,4200,1531764156,4,1⟩],
  [⟨2,106,231,4200,1891212405,1,1⟩],
  [⟨3,106,297,4200,2264657988,1,1⟩],
  [⟨3,106,363,4200,2654732299,1,4⟩],
  [⟨3,106,429,4200,3063767495,1,4⟩],
  [⟨4,106,495,4200,3493826447,1,4⟩],
  [⟨4,106,561,4200,3946721186,1,4⟩],
  [⟨4,106,627,4200,7511429680,1,1⟩],
  [⟨5,106,693,4200,8291323738,1,1⟩],
  [⟨5,106,759,4200,9101476816,1,1⟩],
  [⟨5,106,825,4200,10709235229,1,1⟩],
  [⟨6,106,891,4200,11639194006,1,1⟩],
  [⟨6,106,957,4200,12604032947,1,1⟩],
  [⟨6,106,1023,4200,13604857640,4,1⟩],
  [⟨7,106,1089,4200,14642642010,4,1⟩],
  [⟨7,106,1155,4200,15718238266,4,1⟩],
  [⟨7,106,1221,4200,16832386653,4,1⟩],
  [⟨8,106,1287,4200,17985724832,4,1⟩],
  [⟨8,106,1353,4200,19178796816,4,1⟩],
  [⟨8,106,1419,4200,20412061364,4,1⟩],
  [⟨9,106,1485,4200,21685899797,4,1⟩],
  [⟨9,106,1551,4200,23000623228,4,1⟩],
  [⟨9,106,1617,4200,24356479190,4,1⟩],
  [⟨10,106,1683,4200,25753657687,4,1⟩],
  [⟨10,106,1749,4200,27192296694,4,1⟩],
  [⟨10,106,1815,4200,30619284852,4,1⟩],
  [⟨11,106,1881,4200,32221178863,4,1⟩],
  [⟨11,106,1947,4200,33866148335,4,1⟩],
  [⟨11,106,2013,4200,35554195246,4,1⟩],
  [⟨12,106,2079,4200,37285286821,4,1⟩],
  [⟨12,106,2145,4200,39059358593,4,1⟩],
  [⟨12,106,2211,4200,40876317151,5,1⟩],
  [⟨13,106,2277,4200,42736042607,5,1⟩],
  [⟨13,106,2343,4200,44638390805,5,1⟩],
  [⟨13,106,2409,4200,46583195305,5,1⟩],
  [⟨14,106,2475,4200,48570269150,5,1⟩],
  [⟨14,106,2541,4200,50599406456,5,1⟩],
  [⟨14,106,2607,4200,52670383830,5,1⟩],
  [⟨15,106,2673,4200,54782961633,5,1⟩]]
def far : List (List Window) := [
  [⟨1,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨7,53,0,0,1,0,0⟩],
  [⟨7,53,0,0,1,0,0⟩],
  [⟨7,53,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd10 106 43 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd10
def pickroseEnd10 : Third :=
  ⟨roseEnd10,106,43,PassroseEnd10.valid,by decide +kernel⟩
def roseEnd9 : Trial := ⟨609,24,11,44,[3, 0, 0]⟩
namespace PassroseEnd9
def home : List (List Window) := [
  [⟨4,25,120,960,347287987,4,1⟩,⟨26,110,1000,4360,738755901,1,1⟩],
  [⟨2,110,138,4360,1038011574,4,1⟩],
  [⟨2,110,165,4360,1584258023,4,1⟩],
  [⟨2,110,231,4360,1956133810,1,1⟩],
  [⟨3,110,297,4360,2342585337,1,1⟩],
  [⟨3,110,363,4360,2746356889,1,4⟩],
  [⟨3,110,429,4360,3169881449,1,4⟩],
  [⟨4,110,495,4360,3615311520,1,4⟩],
  [⟨4,110,561,4360,4084538212,1,4⟩],
  [⟨4,110,627,4360,4579208935,4,4⟩],
  [⟨5,110,693,4360,8579492408,1,1⟩],
  [⟨5,110,759,4360,9418840884,1,1⟩],
  [⟨5,110,825,4360,11083189498,1,1⟩],
  [⟨6,110,891,4360,12047004718,1,1⟩],
  [⟨6,110,957,4360,13047207703,4,1⟩],
  [⟨6,110,1023,4360,14084958725,4,1⟩],
  [⟨7,110,1089,4360,15161281096,4,1⟩],
  [⟨7,110,1155,4360,16277071575,4,1⟩],
  [⟨7,110,1221,4360,17433110560,4,1⟩],
  [⟨8,110,1287,4360,18630071899,4,1⟩],
  [⟨8,110,1353,4360,19868532230,4,1⟩],
  [⟨8,110,1419,4360,21148979751,4,1⟩],
  [⟨9,110,1485,4360,22471822389,4,1⟩],
  [⟨9,110,1551,4360,23837395347,4,1⟩],
  [⟨9,110,1617,4360,25245968027,4,1⟩],
  [⟨10,110,1683,4360,26697750342,4,1⟩],
  [⟨10,110,1749,4360,28192898454,4,1⟩],
  [⟨10,110,1815,4360,31745844098,4,1⟩],
  [⟨11,110,1881,4360,33411060584,4,1⟩],
  [⟨11,110,1947,4360,35121376669,4,1⟩],
  [⟨11,110,2013,4360,36876809256,4,1⟩],
  [⟨12,110,2079,4360,38677339513,4,1⟩],
  [⟨12,110,2145,4360,40522916062,5,1⟩],
  [⟨12,110,2211,4360,42413457835,5,1⟩],
  [⟨13,110,2277,4360,44348856650,5,1⟩],
  [⟨13,110,2343,4360,46328979511,5,1⟩],
  [⟨13,110,2409,4360,48353670668,5,1⟩],
  [⟨14,110,2475,4360,50422753462,5,1⟩],
  [⟨14,110,2541,4360,52536031979,5,1⟩],
  [⟨14,110,2607,4360,54693292523,5,1⟩]]
def far : List (List Window) := [
  [⟨1,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨6,55,0,0,1,0,0⟩],
  [⟨6,55,0,0,1,0,0⟩],
  [⟨6,55,0,0,1,0,0⟩],
  [⟨7,55,0,0,1,0,0⟩],
  [⟨7,55,0,0,1,0,0⟩],
  [⟨7,55,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd9 110 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd9
def pickroseEnd9 : Third :=
  ⟨roseEnd9,110,42,PassroseEnd9.valid,by decide +kernel⟩
def roseEnd8 : Trial := ⟨456,38,11,127,[3, 0, 0]⟩
namespace PassroseEnd8
def home : List (List Window) := [
  [⟨4,81,120,3200,547804471,4,1⟩,⟨82,96,3240,3800,1072428045,1,1⟩],
  [⟨2,96,99,3800,990020703,4,1⟩],
  [⟨2,96,165,3800,1283472934,1,1⟩],
  [⟨2,96,231,3800,1587677501,1,1⟩],
  [⟨3,96,297,3800,1905469376,1,4⟩],
  [⟨3,96,363,3800,2239310465,1,4⟩],
  [⟨3,96,429,3800,2591355926,1,4⟩],
  [⟨4,96,495,3800,2963482739,1,4⟩],
  [⟨4,96,561,3800,3357310737,1,5⟩],
  [⟨4,96,627,3800,3774223522,4,5⟩],
  [⟨5,96,693,3800,4215390525,4,5⟩],
  [⟨5,96,759,3800,4681789659,4,5⟩],
  [⟨5,96,825,3800,5174229702,4,5⟩],
  [⟨6,96,891,3800,5693371600,4,6⟩],
  [⟨6,96,957,3800,10770970180,1,1⟩],
  [⟨6,96,1023,3800,11648705624,4,1⟩],
  [⟨7,96,1089,3800,12560872058,4,1⟩],
  [⟨7,96,1155,3800,13508144263,4,1⟩],
  [⟨7,96,1221,3800,14491092284,4,1⟩],
  [⟨8,96,1287,3800,15510191434,4,1⟩],
  [⟨8,96,1353,3800,16565831593,4,1⟩],
  [⟨8,96,1419,3800,17658325762,4,1⟩],
  [⟨9,96,1485,3800,18787917878,4,1⟩],
  [⟨9,96,1551,3800,19954789887,4,1⟩],
  [⟨9,96,1617,3800,21159068131,4,1⟩],
  [⟨10,96,1683,3800,22400829066,4,1⟩],
  [⟨10,96,1749,3800,23680104376,4,1⟩],
  [⟨10,96,1815,3800,26651452582,4,1⟩],
  [⟨11,96,1881,3800,28075597143,4,1⟩],
  [⟨11,96,1947,3800,29538501407,4,1⟩],
  [⟨11,96,2013,3800,31040077648,4,1⟩],
  [⟨12,96,2079,3800,32580208724,4,1⟩],
  [⟨12,96,2145,3800,34158750734,4,1⟩],
  [⟨12,96,2211,3800,35775535375,5,1⟩],
  [⟨13,96,2277,3800,37430372038,5,1⟩],
  [⟨13,96,2343,3800,39123049657,5,1⟩],
  [⟨13,96,2409,3800,40853338355,5,1⟩],
  [⟨14,96,2475,3800,42620990890,5,4⟩],
  [⟨14,96,2541,3800,44425743946,5,4⟩],
  [⟨14,96,2607,3800,46267319267,5,4⟩]]
def far : List (List Window) := [
  [⟨1,48,0,0,1,0,0⟩],
  [⟨2,48,0,0,1,0,0⟩],
  [⟨2,48,0,0,1,0,0⟩],
  [⟨2,48,0,0,1,0,0⟩],
  [⟨3,48,0,0,1,0,0⟩],
  [⟨3,48,0,0,1,0,0⟩],
  [⟨3,48,0,0,1,0,0⟩],
  [⟨4,48,0,0,1,0,0⟩],
  [⟨4,48,0,0,1,0,0⟩],
  [⟨4,48,0,0,1,0,0⟩],
  [⟨5,48,0,0,1,0,0⟩],
  [⟨5,48,0,0,1,0,0⟩],
  [⟨5,48,0,0,1,0,0⟩],
  [⟨6,48,0,0,1,0,0⟩],
  [⟨6,48,0,0,1,0,0⟩],
  [⟨6,48,0,0,1,0,0⟩],
  [⟨7,48,0,0,1,0,0⟩],
  [⟨7,48,0,0,1,0,0⟩],
  [⟨7,48,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd8 96 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd8
def pickroseEnd8 : Third :=
  ⟨roseEnd8,96,42,PassroseEnd8.valid,by decide +kernel⟩
end Pine71.Tests
end
end UnitRoseBills0

section UnitRoseBills1
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def roseEnd20 : Trial := ⟨225,32,11,86,[2, 0, 0]⟩
namespace PassroseEnd20
def home : List (List Window) := [
  [⟨3,47,80,1840,292101826,4,1⟩,⟨48,102,1880,4040,433212854,1,1⟩],
  [⟨2,102,99,4040,723359666,4,4⟩],
  [⟨2,92,230,3640,760547459,1,5⟩,⟨93,102,3680,4040,1421964481,1,1⟩],
  [⟨2,84,231,3320,1066503662,1,5⟩,⟨85,102,3360,4040,1763222049,1,1⟩],
  [⟨3,79,297,3120,1249097783,1,5⟩,⟨80,102,3160,4040,2122247875,1,1⟩],
  [⟨3,76,363,3000,1449372743,1,5⟩,⟨77,102,3040,4040,2502159934,1,4⟩],
  [⟨3,74,429,2920,1666165885,4,5⟩,⟨75,102,2960,4040,2905652411,1,5⟩],
  [⟨4,73,495,2880,1906633473,4,6⟩,⟨74,102,2920,4040,3335033934,1,5⟩],
  [⟨4,73,782,2880,1848526877,4,6⟩,⟨74,101,2920,4000,3768518586,1,6⟩,⟨102,102,4040,4040,3792260811,5,5⟩],
  [⟨4,73,874,2880,2096269840,4,7⟩,⟨74,100,2920,3960,4223502755,1,6⟩,⟨101,102,4000,4040,4278971597,5,6⟩],
  [⟨5,73,693,2880,2783590553,4,7⟩,⟨74,99,2920,3920,4700153640,4,6⟩,⟨100,102,3960,4040,4796522950,6,6⟩],
  [⟨5,73,759,2880,3116178501,4,7⟩,⟨74,99,2920,3920,5235343528,4,7⟩,⟨100,102,3960,4040,5346025228,6,7⟩],
  [⟨5,74,825,2920,3505658876,4,9⟩,⟨75,102,2960,4040,6332931896,4,7⟩],
  [⟨6,102,891,4040,8230267807,4,8⟩],
  [⟨6,102,957,4040,9035365151,4,8⟩],
  [⟨6,102,1023,4040,9882441461,4,8⟩],
  [⟨7,102,1089,4040,10771947102,4,8⟩],
  [⟨7,102,1155,4040,11704216383,4,8⟩],
  [⟨7,102,1221,4040,12679485624,5,8⟩],
  [⟨8,102,1287,4040,13697908426,5,8⟩],
  [⟨8,102,1353,4040,14759568487,5,8⟩],
  [⟨8,102,1419,4040,15864490335,5,8⟩],
  [⟨9,102,1485,4040,17012648275,5,8⟩],
  [⟨9,102,1551,4040,18203973845,5,8⟩],
  [⟨9,102,1617,4040,19438362023,6,8⟩],
  [⟨10,102,1683,4040,20715676393,6,8⟩],
  [⟨10,102,1749,4040,22035753443,6,8⟩],
  [⟨10,102,1815,4040,24754485524,6,7⟩],
  [⟨11,102,1881,4040,26226499918,6,7⟩],
  [⟨11,102,1947,4040,27742445672,6,7⟩],
  [⟨11,102,2013,4040,29302083705,7,7⟩],
  [⟨12,102,2079,4040,30905158677,7,7⟩],
  [⟨12,102,2145,4040,32551400680,7,7⟩],
  [⟨12,102,2211,4040,34240526675,8,7⟩],
  [⟨13,102,2277,4040,35972241692,8,7⟩],
  [⟨13,102,2343,4040,37746239865,9,7⟩],
  [⟨13,102,2409,4040,39562205289,9,7⟩],
  [⟨14,102,2475,4040,41419812761,10,7⟩],
  [⟨14,102,3542,4040,36741751443,7,7⟩],
  [⟨14,102,3634,4040,38387105703,8,8⟩]]
def far : List (List Window) := [
  [⟨1,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨2,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨3,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨4,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨5,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨6,51,0,0,1,0,0⟩],
  [⟨7,51,1089,2000,4662393531,4,1⟩],
  [⟨7,51,1155,2000,5009767502,4,1⟩],
  [⟨7,51,1221,2000,5369033870,4,1⟩]]
theorem valid : Taxed roseEnd20 102 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd20
def pickroseEnd20 : Third :=
  ⟨roseEnd20,102,42,PassroseEnd20.valid,by decide +kernel⟩
def roseEnd1 : Trial := ⟨261,21,12,75,[2, 0, 0]⟩
namespace PassroseEnd1
def home : List (List Window) := [
  [⟨3,5,80,160,94538676,1,1⟩,⟨6,68,200,2680,379607900,4,1⟩,⟨69,113,2720,4480,881697160,1,1⟩],
  [⟨2,113,138,4480,695202842,4,4⟩],
  [⟨2,104,230,4120,870464378,1,5⟩,⟨105,113,4160,4480,1610811459,1,1⟩],
  [⟨2,95,231,3760,1220377604,4,5⟩,⟨96,113,3800,4480,1995986755,1,1⟩],
  [⟨3,89,297,3520,1425486957,4,5⟩,⟨90,113,3560,4480,2400493032,1,1⟩],
  [⟨3,85,363,3360,1646031053,4,5⟩,⟨86,113,3400,4480,2827779812,1,4⟩],
  [⟨3,83,598,3280,1606632502,4,5⟩,⟨84,113,3320,4480,3280845541,1,4⟩],
  [⟨4,81,495,3200,2151440180,4,6⟩,⟨82,113,3240,4480,3762277408,1,5⟩],
  [⟨4,80,561,3160,2437039311,4,6⟩,⟨81,112,3200,4440,4250303639,1,6⟩,⟨113,113,4480,4480,4274284773,5,5⟩],
  [⟨4,80,627,3160,2760572392,4,6⟩,⟨81,110,3200,4360,4734741519,1,6⟩,⟨111,113,4400,4480,4818733987,5,5⟩],
  [⟨5,80,693,3160,3105936178,4,7⟩,⟨81,109,3200,4320,5267641193,4,6⟩,⟨110,113,4360,4480,5397184986,6,6⟩],
  [⟨5,81,1058,3200,2973151584,4,8⟩,⟨82,109,3240,4320,5862306097,4,7⟩,⟨110,113,4360,4480,6010928123,6,7⟩],
  [⟨5,81,1150,3200,3308467311,4,8⟩,⟨82,113,3240,4480,7118384417,4,7⟩],
  [⟨6,113,891,4480,9245105145,4,8⟩],
  [⟨6,113,957,4480,10143522856,4,8⟩],
  [⟨6,113,1023,4480,11088590920,5,9⟩],
  [⟨7,113,1089,4480,12080878374,5,9⟩],
  [⟨7,113,1155,4480,13120823438,5,9⟩],
  [⟨7,113,1702,4480,12051473083,4,9⟩],
  [⟨8,113,1794,4480,13015123007,5,9⟩],
  [⟨8,113,1886,4480,14019801241,5,9⟩],
  [⟨8,113,1978,4480,15065581308,5,9⟩],
  [⟨9,113,2070,4480,16152488180,5,9⟩],
  [⟨9,113,2162,4480,17280505486,5,10⟩],
  [⟨9,113,2254,4480,18449581532,5,10⟩],
  [⟨10,113,2346,4480,19659634343,5,10⟩],
  [⟨10,113,2438,4480,20910555872,6,10⟩],
  [⟨10,113,2530,4480,23495314936,6,8⟩],
  [⟨11,113,2622,4480,24891125732,6,8⟩],
  [⟨11,113,2714,4480,26329064655,6,8⟩],
  [⟨11,113,2806,4480,27808954388,6,8⟩],
  [⟨12,113,2898,4480,29330602313,6,8⟩],
  [⟨12,113,2990,4480,30893802203,7,8⟩],
  [⟨12,113,3082,4480,32498335653,7,8⟩],
  [⟨13,113,3174,4480,34143973297,7,9⟩],
  [⟨13,113,3266,4480,35830475851,8,9⟩],
  [⟨13,113,3358,4480,37557594986,8,9⟩],
  [⟨14,113,3450,4480,39325074084,9,9⟩],
  [⟨14,113,3542,4480,41132648875,9,10⟩]]
def far : List (List Window) := [
  [⟨1,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨7,56,0,0,1,0,0⟩],
  [⟨7,56,1155,2200,5608104136,4,1⟩]]
theorem valid : Taxed roseEnd1 113 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd1
def pickroseEnd1 : Third :=
  ⟨roseEnd1,113,41,PassroseEnd1.valid,by decide +kernel⟩
def roseEnd12 : Trial := ⟨212,27,13,112,[2, 0, 0]⟩
namespace PassroseEnd12
def home : List (List Window) := [
  [⟨3,60,80,2360,321163795,4,1⟩,⟨61,107,2400,4240,773336821,1,1⟩],
  [⟨2,107,99,4240,720596724,4,5⟩],
  [⟨2,95,165,3760,887295721,1,5⟩,⟨96,107,3800,4240,1417127748,1,1⟩],
  [⟨2,88,231,3480,1065640957,1,5⟩,⟨89,107,3520,4240,1760083596,1,1⟩],
  [⟨3,83,297,3280,1252869560,1,5⟩,⟨84,107,3320,4240,2122570040,1,1⟩],
  [⟨3,80,363,3160,1458919592,1,5⟩,⟨81,107,3200,4240,2507943185,1,4⟩],
  [⟨3,78,429,3080,1682842702,4,5⟩,⟨79,107,3120,4240,2919076869,1,5⟩],
  [⟨4,77,495,3040,1931764857,4,6⟩,⟨78,107,3080,4240,3358407076,1,6⟩],
  [⟨4,77,561,3040,2214337010,4,6⟩,⟨78,105,3080,4160,3781429295,4,6⟩,⟨106,107,4200,4240,3827973510,5,5⟩],
  [⟨4,78,627,3080,2540911033,4,7⟩,⟨79,104,3120,4120,4247659410,4,6⟩,⟨105,107,4160,4240,4329463127,6,6⟩],
  [⟨5,78,693,3080,2870037406,4,8⟩,⟨79,104,3120,4120,4769315480,4,7⟩,⟨105,107,4160,4240,4864254473,6,7⟩],
  [⟨5,79,1058,3120,2758952020,4,9⟩,⟨80,104,3160,4120,5324155444,4,7⟩,⟨105,107,4160,4240,5433460678,7,8⟩],
  [⟨5,79,825,3120,3632078518,4,9⟩,⟨80,107,3160,4240,6442702830,4,7⟩],
  [⟨6,80,891,3160,4075583297,5,11⟩,⟨81,107,3200,4240,7115620677,4,7⟩],
  [⟨6,107,957,4240,9227100359,4,8⟩],
  [⟨6,107,1023,4240,10109774296,4,8⟩],
  [⟨7,107,1089,4240,11037798439,5,8⟩],
  [⟨7,107,1155,4240,12011477131,5,8⟩],
  [⟨7,107,1221,4240,13031017779,5,8⟩],
  [⟨8,107,1287,4240,14096546807,5,8⟩],
  [⟨8,107,1886,4240,12899110643,5,8⟩],
  [⟨8,107,1978,4240,13880976191,5,8⟩],
  [⟨9,107,2070,4240,14901860053,5,8⟩],
  [⟨9,107,2162,4240,15961688881,5,8⟩],
  [⟨9,107,2254,4240,17060360210,5,8⟩],
  [⟨10,107,2346,4240,18197746727,5,8⟩],
  [⟨10,107,2438,4240,19373699801,5,8⟩],
  [⟨10,107,2530,4240,21760300617,5,7⟩],
  [⟨11,107,2622,4240,23072157427,6,7⟩],
  [⟨11,107,2714,4240,24423666869,6,7⟩],
  [⟨11,107,2806,4240,25814620521,6,7⟩],
  [⟨12,107,2898,4240,27244797343,6,7⟩],
  [⟨12,107,2990,4240,28713965017,6,7⟩],
  [⟨12,107,3082,4240,30221881083,7,7⟩],
  [⟨13,107,3174,4240,31768293881,7,7⟩],
  [⟨13,107,3266,4240,33352943351,7,7⟩],
  [⟨13,107,3358,4240,34975561710,8,7⟩],
  [⟨14,107,3450,4240,36635874019,8,7⟩]]
def far : List (List Window) := [
  [⟨1,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨6,53,1023,2080,4352596775,4,1⟩],
  [⟨7,53,1089,2080,4696337859,4,1⟩],
  [⟨7,53,1155,2080,5052776170,4,1⟩]]
theorem valid : Taxed roseEnd12 107 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd12
def pickroseEnd12 : Third :=
  ⟨roseEnd12,107,40,PassroseEnd12.valid,by decide +kernel⟩
def roseEnd13 : Trial := ⟨212,24,14,132,[2, 0, 0]⟩
namespace PassroseEnd13
def home : List (List Window) := [
  [⟨3,61,80,2400,323878043,4,1⟩,⟨62,110,2440,4360,784235036,1,1⟩],
  [⟨2,110,138,4360,620065226,1,5⟩],
  [⟨2,98,230,3880,765283571,1,5⟩,⟨99,110,3920,4360,1437854998,1,1⟩],
  [⟨2,90,231,3560,1079093311,1,5⟩,⟨91,110,3600,4360,1786612781,1,1⟩],
  [⟨3,85,297,3360,1270292639,1,5⟩,⟨86,110,3400,4360,2155696243,1,4⟩],
  [⟨3,82,363,3240,1480829462,4,5⟩,⟨83,110,3280,4360,2548581383,1,4⟩],
  [⟨3,80,429,3160,1709825933,4,5⟩,⟨81,110,3200,4360,2968238072,1,5⟩],
  [⟨4,80,690,3160,1679974833,4,6⟩,⟨81,109,3200,4320,3397625851,1,6⟩,⟨110,110,4360,4360,3417177017,5,5⟩],
  [⟨4,79,561,3120,2253296103,4,6⟩,⟨80,107,3160,4240,3827973510,4,6⟩,⟨108,110,4280,4360,3897494446,5,6⟩],
  [⟨4,80,627,3160,2586819588,4,7⟩,⟨81,107,3200,4240,4329463127,4,6⟩,⟨108,110,4280,4360,4410918925,6,6⟩],
  [⟨5,80,693,3160,2923694826,4,8⟩,⟨81,106,3200,4200,4832646299,4,7⟩,⟨107,110,4240,4360,4958858811,6,7⟩],
  [⟨5,81,759,3200,3314908090,4,9⟩,⟨82,107,3240,4240,5433460678,4,8⟩,⟨108,109,4280,4320,5506153047,7,8⟩,⟨110,110,4360,4360,5542447995,8,8⟩],
  [⟨5,81,825,3200,3703399518,5,9⟩,⟨82,110,3240,4360,6573673497,4,7⟩],
  [⟨6,82,891,3240,4156838660,5,11⟩,⟨83,110,3280,4360,7264147713,4,8⟩],
  [⟨6,110,957,4360,9424461799,4,8⟩],
  [⟨6,110,1023,4360,10330936774,5,8⟩],
  [⟨7,110,1089,4360,11284318995,5,8⟩],
  [⟨7,110,1155,4360,12284914454,5,8⟩],
  [⟨7,110,1702,4360,11308624730,4,8⟩],
  [⟨8,110,1794,4360,12237852268,5,8⟩],
  [⟨8,110,1886,4360,13207457920,5,8⟩],
  [⟨8,110,1978,4360,14217442839,5,8⟩],
  [⟨9,110,2070,4360,15267767600,5,8⟩],
  [⟨9,110,2162,4360,16358358577,5,8⟩],
  [⟨9,110,2254,4360,17489113174,5,8⟩],
  [⟨10,110,2346,4360,18659904126,5,8⟩],
  [⟨10,110,2438,4360,19870583044,6,8⟩],
  [⟨10,110,2530,4360,22317860212,6,7⟩],
  [⟨11,110,2622,4360,23668734041,6,7⟩],
  [⟨11,110,2714,4360,25060645642,6,7⟩],
  [⟨11,110,2806,4360,26493387661,6,7⟩],
  [⟨12,110,2898,4360,27966740330,6,7⟩],
  [⟨12,110,2990,4360,29480472816,7,7⟩],
  [⟨12,110,3082,4360,31034344343,7,7⟩],
  [⟨13,110,3174,4360,32628105136,7,7⟩],
  [⟨13,110,3266,4360,34261497216,8,7⟩],
  [⟨13,110,3358,4360,35934255071,8,7⟩]]
def far : List (List Window) := [
  [⟨1,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨2,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨3,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨4,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨5,55,0,0,1,0,0⟩],
  [⟨6,55,0,0,1,0,0⟩],
  [⟨6,55,0,0,1,0,0⟩],
  [⟨6,55,1023,2160,4464486811,4,1⟩],
  [⟨7,55,1089,2160,4819869861,4,1⟩]]
theorem valid : Taxed roseEnd13 110 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd13
def pickroseEnd13 : Third :=
  ⟨roseEnd13,110,39,PassroseEnd13.valid,by decide +kernel⟩
def roseEnd19 : Trial := ⟨220,30,13,146,[2, 0, 0]⟩
namespace PassroseEnd19
def home : List (List Window) := [
  [⟨3,56,80,2200,315845930,4,1⟩,⟨57,104,2240,4120,432652220,1,1⟩],
  [⟨2,104,99,4120,722805475,4,4⟩],
  [⟨2,94,165,3720,897610966,1,5⟩,⟨95,104,3760,4120,1421098530,1,1⟩],
  [⟨2,87,322,3440,913081294,1,5⟩,⟨88,104,3480,4120,1763231995,1,1⟩],
  [⟨3,82,297,3240,1263878149,1,5⟩,⟨83,104,3280,4120,2123816577,1,1⟩],
  [⟨3,79,506,3120,1246561289,1,5⟩,⟨80,104,3160,4120,2506064721,1,4⟩],
  [⟨3,77,429,3040,1692975105,4,5⟩,⟨78,104,3080,4120,2912742901,1,5⟩],
  [⟨4,76,495,3000,1940850214,4,6⟩,⟨77,104,3040,4120,3346212029,1,5⟩],
  [⟨4,75,561,2960,2202306545,4,6⟩,⟨76,103,3000,4080,3784918616,1,6⟩,⟨104,104,4120,4120,3808463698,5,5⟩],
  [⟨4,76,627,3000,2523599742,4,7⟩,⟨77,102,3040,4040,4246081314,4,6⟩,⟨103,104,4080,4120,4301158055,5,6⟩],
  [⟨5,76,693,3000,2846372750,4,7⟩,⟨77,102,3040,4040,4761844287,4,7⟩,⟨103,104,4080,4120,4825662817,6,6⟩],
  [⟨5,77,1058,3040,2732880371,4,8⟩,⟨78,102,3080,4040,5309715931,4,7⟩,⟨103,104,4080,4120,5383091673,7,7⟩],
  [⟨5,77,825,3040,3593233500,4,9⟩,⟨78,104,3080,4120,6379221748,4,7⟩],
  [⟨6,78,1242,3080,3416358923,4,10⟩,⟨79,104,3120,4120,7037075449,4,7⟩],
  [⟨6,104,957,4120,9114937295,4,7⟩],
  [⟨6,104,1023,4120,9976275002,4,7⟩],
  [⟨7,104,1089,4120,10881203930,4,8⟩],
  [⟨7,104,1155,4120,11830047659,5,8⟩],
  [⟨7,104,1221,4120,12823031997,5,8⟩],
  [⟨8,104,1287,4120,13860300549,5,8⟩],
  [⟨8,104,1353,4120,14941927728,5,8⟩],
  [⟨8,104,1419,4120,16067929578,5,8⟩],
  [⟨9,104,2070,4120,14621027824,5,7⟩],
  [⟨9,104,2162,4120,15651225933,5,7⟩],
  [⟨9,104,2254,4120,16718875182,5,7⟩],
  [⟨10,104,2346,4120,17823855470,5,7⟩],
  [⟨10,104,2438,4120,18966024343,5,7⟩],
  [⟨10,104,2530,4120,21304588126,5,6⟩],
  [⟨11,104,2622,4120,22578439994,5,6⟩],
  [⟨11,104,2714,4120,23890509956,6,6⟩],
  [⟨11,104,2806,4120,25240593124,6,7⟩],
  [⟨12,104,2079,4120,31395115081,8,7⟩],
  [⟨12,104,2990,4120,28053914241,6,7⟩],
  [⟨12,104,3082,4120,29516681119,6,7⟩],
  [⟨13,104,3174,4120,31016521237,7,7⟩],
  [⟨13,104,3266,4120,32553175018,7,7⟩],
  [⟨13,104,3358,4120,34126374682,7,7⟩],
  [⟨14,104,3450,4120,35735844853,7,7⟩]]
def far : List (List Window) := [
  [⟨1,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨7,52,1089,2040,4690320780,4,1⟩],
  [⟨7,52,1155,2040,5042589639,4,1⟩]]
theorem valid : Taxed roseEnd19 104 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd19
def pickroseEnd19 : Third :=
  ⟨roseEnd19,104,40,PassroseEnd19.valid,by decide +kernel⟩
def roseEnd22 : Trial := ⟨236,22,13,90,[2, 0, 0]⟩
namespace PassroseEnd22
def home : List (List Window) := [
  [⟨3,48,80,1880,302365577,4,1⟩,⟨49,112,1920,4440,465164422,1,1⟩],
  [⟨2,112,99,4440,777104101,4,4⟩],
  [⟨2,103,230,4080,826201360,1,5⟩,⟨104,112,4120,4440,1527786464,1,1⟩],
  [⟨2,94,231,3720,1159635246,1,5⟩,⟨95,112,3760,4440,1895661607,1,1⟩],
  [⟨3,89,297,3520,1365232727,1,5⟩,⟨90,112,3560,4440,2283467103,1,1⟩],
  [⟨3,86,506,3400,1349346054,1,5⟩,⟨87,112,3440,4440,2694686847,1,4⟩],
  [⟨3,83,429,3280,1822086527,4,5⟩,⟨84,112,3320,4440,3132324321,1,4⟩],
  [⟨4,82,495,3240,2090581102,4,6⟩,⟨83,112,3280,4440,3598945610,1,5⟩],
  [⟨4,82,561,3240,2394028018,4,6⟩,⟨83,112,3280,4440,4096718204,1,6⟩],
  [⟨4,82,627,3240,2719728979,4,7⟩,⟨83,111,3280,4400,4599942128,4,6⟩,⟨112,112,4440,4440,4627451762,5,5⟩],
  [⟨5,83,966,3280,2625491257,4,8⟩,⟨84,110,3320,4360,5128831289,4,6⟩,⟨111,112,4400,4440,5192640224,6,6⟩],
  [⟨5,83,759,3280,3472045750,4,9⟩,⟨84,111,3320,4400,5756834573,4,8⟩,⟨112,112,4440,4440,5793503328,7,7⟩],
  [⟨5,83,825,3280,3873047428,5,9⟩,⟨84,112,3320,4440,6866232976,4,6⟩],
  [⟨6,84,1242,3320,3680725710,4,10⟩,⟨85,112,3360,4440,7575712080,4,7⟩],
  [⟨6,112,957,4440,9814473298,4,7⟩],
  [⟨6,112,1023,4440,10743974136,5,7⟩],
  [⟨7,112,1089,4440,11720807270,5,8⟩],
  [⟨7,112,1155,4440,12745345925,5,8⟩],
  [⟨7,112,1702,4440,11719926594,4,8⟩],
  [⟨8,112,1794,4440,12670444870,5,8⟩],
  [⟨8,112,1886,4440,13661895886,5,8⟩],
  [⟨8,112,1978,4440,14694316684,5,8⟩],
  [⟨9,112,2070,4440,15767699649,5,8⟩],
  [⟨9,112,2162,4440,16881999342,5,8⟩],
  [⟨9,112,2254,4440,18037138164,5,8⟩],
  [⟨10,112,2346,4440,19233011052,5,8⟩],
  [⟨10,112,2438,4440,20469489374,6,8⟩],
  [⟨10,112,2530,4440,22995103349,6,7⟩],
  [⟨11,112,2622,4440,24374833607,6,7⟩],
  [⟨11,112,2714,4440,25796383998,6,7⟩],
  [⟨11,112,2806,4440,27259561942,6,7⟩],
  [⟨12,112,2898,4440,28764161055,6,7⟩],
  [⟨12,112,2990,4440,30309962670,7,7⟩],
  [⟨12,112,3082,4440,31896737115,7,7⟩],
  [⟨13,112,3174,4440,33524244793,7,7⟩],
  [⟨13,112,3266,4440,35192237098,7,7⟩],
  [⟨13,112,3358,4440,36900457188,8,7⟩],
  [⟨14,112,3450,4440,38648640642,8,8⟩]]
def far : List (List Window) := [
  [⟨1,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨2,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨3,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨4,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨5,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨6,56,0,0,1,0,0⟩],
  [⟨7,56,1089,2200,5050660283,4,1⟩],
  [⟨7,56,1155,2200,5431538691,4,1⟩]]
theorem valid : Taxed roseEnd22 112 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd22
def pickroseEnd22 : Third :=
  ⟨roseEnd22,112,40,PassroseEnd22.valid,by decide +kernel⟩
def roseEnd16 : Trial := ⟨217,25,14,136,[2, 0, 0]⟩
namespace PassroseEnd16
def home : List (List Window) := [
  [⟨3,63,80,2480,333082543,4,1⟩,⟨64,109,2520,4320,789729212,1,1⟩],
  [⟨2,109,99,4320,735801537,4,4⟩],
  [⟨2,99,230,3920,777846162,1,5⟩,⟨100,109,3960,4320,1446976600,1,1⟩],
  [⟨2,91,231,3600,1097070808,1,5⟩,⟨92,109,3640,4320,1797005553,1,1⟩],
  [⟨3,86,297,3400,1291599695,1,5⟩,⟨87,109,3440,4320,2166896815,1,1⟩],
  [⟨3,83,363,3280,1505659424,4,5⟩,⟨84,109,3320,4320,2560071430,1,4⟩],
  [⟨3,81,429,3200,1738381741,4,5⟩,⟨82,109,3240,4320,2979461283,1,5⟩],
  [⟨4,80,495,3160,1996940028,4,6⟩,⟨81,109,3200,4320,3427553921,1,5⟩],
  [⟨4,80,561,3160,2290030430,4,6⟩,⟨81,108,3200,4280,3883159475,4,6⟩,⟨109,109,4320,4320,3906434437,5,5⟩],
  [⟨4,81,627,3200,2628050502,4,7⟩,⟨82,108,3240,4280,4390577631,4,6⟩,⟨109,109,4320,4320,4417829379,6,6⟩],
  [⟨5,81,693,3200,2969652630,4,8⟩,⟨82,108,3240,4280,4931519628,4,7⟩,⟨109,109,4320,4320,4963151563,6,6⟩],
  [⟨5,82,1058,3240,2854864466,4,9⟩,⟨83,108,3280,4280,5507120882,4,8⟩,⟨109,109,4320,4320,5543543596,7,7⟩],
  [⟨5,82,825,3240,3759688042,5,9⟩,⟨83,109,3280,4320,6573066483,4,6⟩],
  [⟨6,83,891,3280,4218752333,5,11⟩,⟨84,109,3320,4320,7259203743,4,7⟩],
  [⟨6,109,957,4320,9412843605,4,7⟩],
  [⟨6,109,1023,4320,10312868242,4,7⟩],
  [⟨7,109,1089,4320,11259153327,5,7⟩],
  [⟨7,109,1155,4320,12252018322,5,7⟩],
  [⟨7,109,1221,4320,13291683694,5,7⟩],
  [⟨8,109,1794,4320,12195266890,5,7⟩],
  [⟨8,109,1886,4320,13156763781,5,7⟩],
  [⟨8,109,1978,4320,14158139300,5,7⟩],
  [⟨9,109,2070,4320,15199360876,5,7⟩],
  [⟨9,109,2162,4320,16280360923,5,7⟩],
  [⟨9,109,2254,4320,17401042142,5,7⟩],
  [⟨10,109,2346,4320,18561281894,5,7⟩],
  [⟨10,109,2438,4320,19760935807,6,7⟩],
  [⟨10,109,2530,4320,22195917390,5,6⟩],
  [⟨11,109,2622,4320,23534377679,6,6⟩],
  [⟨11,109,2714,4320,24913385458,6,6⟩],
  [⟨11,109,2806,4320,26332735965,6,6⟩],
  [⟨12,109,2898,4320,27792211638,6,6⟩],
  [⟨12,109,2990,4320,29291583502,6,7⟩],
  [⟨12,109,3082,4320,30830612317,7,7⟩],
  [⟨13,109,3174,4320,32409049565,7,7⟩],
  [⟨13,109,3266,4320,34026638264,7,7⟩],
  [⟨13,109,3358,4320,35683113665,8,7⟩]]
def far : List (List Window) := [
  [⟨1,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,1023,2120,4442692885,4,1⟩],
  [⟨7,54,1089,2120,4793547822,4,1⟩]]
theorem valid : Taxed roseEnd16 109 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd16
def pickroseEnd16 : Third :=
  ⟨roseEnd16,109,39,PassroseEnd16.valid,by decide +kernel⟩
def roseEnd26 : Trial := ⟨305,30,11,103,[2, 0, 0]⟩
namespace PassroseEnd26
def home : List (List Window) := [
  [⟨3,14,80,520,181465448,4,1⟩,⟨15,104,560,4120,508888888,1,1⟩],
  [⟨2,104,138,4120,718391131,4,1⟩],
  [⟨2,104,165,4120,1104339218,4,4⟩],
  [⟨2,98,322,3880,1129987978,1,5⟩,⟨99,104,3920,4120,2054857026,1,1⟩],
  [⟨3,92,414,3640,1318462945,1,5⟩,⟨93,104,3680,4120,2462457551,1,1⟩],
  [⟨3,88,506,3480,1520210693,1,5⟩,⟨89,104,3520,4120,2889040077,1,1⟩],
  [⟨3,85,598,3360,1733643088,1,5⟩,⟨86,104,3400,4120,3337231702,1,1⟩],
  [⟨4,83,495,3280,2316122974,4,5⟩,⟨84,104,3320,4120,3809345061,1,1⟩],
  [⟨4,82,561,3240,2616895914,4,6⟩,⟨83,104,3280,4120,4307400396,1,4⟩],
  [⟨4,81,627,3200,2931879872,4,6⟩,⟨82,104,3240,4120,4833146588,1,4⟩],
  [⟨5,81,693,3200,3288865920,4,6⟩,⟨82,104,3240,4120,5388083476,1,5⟩],
  [⟨5,82,759,3240,3700065657,4,7⟩,⟨83,104,3280,4120,5973485292,1,5⟩],
  [⟨5,82,825,3240,4106385778,4,8⟩,⟨83,104,3280,4120,7059846167,1,5⟩],
  [⟨6,82,891,3240,4536160927,4,8⟩,⟨83,104,3280,4120,7744770357,1,5⟩],
  [⟨6,104,957,4120,9978750776,4,5⟩],
  [⟨6,104,1023,4120,10867257533,4,5⟩],
  [⟨7,104,1089,4120,11797289668,4,5⟩],
  [⟨7,104,1155,4120,12769361738,4,5⟩],
  [⟨7,104,1221,4120,13783877430,4,5⟩],
  [⟨8,104,1287,4120,14841144374,4,6⟩],
  [⟨8,104,1353,4120,15941387065,5,6⟩],
  [⟨8,104,1419,4120,17084758065,5,6⟩],
  [⟨9,104,1485,4120,18271347669,5,6⟩],
  [⟨9,104,1551,4120,19501192201,5,6⟩],
  [⟨9,104,1617,4120,20774281131,5,6⟩],
  [⟨10,104,1683,4120,22090563149,5,6⟩],
  [⟨10,104,1749,4120,23449951365,5,6⟩],
  [⟨10,104,1815,4120,26360872588,5,5⟩],
  [⟨11,104,1881,4120,27876459492,5,6⟩],
  [⟨11,104,1947,4120,29436460654,6,6⟩],
  [⟨11,104,2013,4120,31040694924,6,6⟩],
  [⟨12,104,2079,4120,32688959511,6,6⟩],
  [⟨12,104,2145,4120,34381032242,6,6⟩],
  [⟨12,104,2211,4120,36116673502,7,6⟩],
  [⟨13,104,2277,4120,37895627906,7,6⟩],
  [⟨13,104,2343,4120,39717625738,7,6⟩],
  [⟨13,104,2409,4120,41582384190,8,6⟩],
  [⟨14,104,2475,4120,43489608428,8,6⟩],
  [⟨14,104,2541,4120,45438992514,8,6⟩],
  [⟨14,104,2607,4120,47430220201,9,6⟩]]
def far : List (List Window) := [
  [⟨1,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨2,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨3,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨4,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨5,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨6,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩],
  [⟨7,52,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd26 104 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd26
def pickroseEnd26 : Third :=
  ⟨roseEnd26,104,42,PassroseEnd26.valid,by decide +kernel⟩
def roseEnd23 : Trial := ⟨236,20,14,117,[2, 0, 0]⟩
namespace PassroseEnd23
def home : List (List Window) := [
  [⟨3,53,80,2080,318037442,4,1⟩,⟨54,114,2120,4520,469361489,1,1⟩],
  [⟨2,114,99,4520,784290606,4,4⟩],
  [⟨2,105,230,4160,834781024,1,5⟩,⟨106,114,4200,4520,1542011123,1,1⟩],
  [⟨2,96,231,3800,1173290435,1,5⟩,⟨97,114,3840,4520,1913819044,1,1⟩],
  [⟨3,91,297,3600,1382865163,1,5⟩,⟨92,114,3640,4520,2306073851,1,1⟩],
  [⟨3,87,363,3440,1601964703,4,5⟩,⟨88,114,3480,4520,2722339315,1,4⟩],
  [⟨3,85,429,3360,1849355805,4,5⟩,⟨86,114,3400,4520,3165683709,1,5⟩],
  [⟨4,84,495,3320,2123528503,4,6⟩,⟨85,114,3360,4520,3638724252,1,5⟩],
  [⟨4,84,561,3320,2433273925,4,6⟩,⟨85,114,3360,4520,4143667744,4,6⟩],
  [⟨4,84,627,3320,2765986120,4,7⟩,⟨85,113,3360,4480,4654921918,4,6⟩,⟨114,114,4520,4520,4682353292,5,5⟩],
  [⟨5,85,966,3360,2671235227,4,8⟩,⟨86,113,3400,4480,5224487040,4,7⟩,⟨114,114,4520,4520,5256296353,6,6⟩],
  [⟨5,85,759,3360,3534454552,4,9⟩,⟨86,113,3400,4480,5830135571,4,7⟩,⟨114,114,4520,4520,5866731986,7,7⟩],
  [⟨5,85,825,3360,3944672758,5,9⟩,⟨86,114,3400,4520,6954180760,4,6⟩],
  [⟨6,86,1242,3400,3749885454,4,10⟩,⟨87,114,3440,4520,7675341253,4,7⟩],
  [⟨6,114,957,4520,9946738243,4,7⟩],
  [⟨6,114,1023,4520,10892074477,5,7⟩],
  [⟨7,114,1089,4520,11885779642,5,7⟩],
  [⟨7,114,1610,4520,10965367130,4,7⟩],
  [⟨7,114,1702,4520,11891114859,4,7⟩],
  [⟨8,114,1794,4520,12858586837,5,7⟩],
  [⟨8,114,1886,4520,13867872935,5,7⟩],
  [⟨8,114,1978,4520,14919009988,5,7⟩],
  [⟨9,114,2070,4520,16011990128,5,7⟩],
  [⟨9,114,2162,4520,17146767685,5,7⟩],
  [⟨9,114,2254,4520,18323264894,5,7⟩],
  [⟨10,114,2346,4520,19541376619,6,7⟩],
  [⟨10,114,2438,4520,20800974265,6,8⟩],
  [⟨10,114,2530,4520,23367071173,6,7⟩],
  [⟨11,114,2622,4520,24772776751,6,7⟩],
  [⟨11,114,2714,4520,26221224974,6,7⟩],
  [⟨11,114,2806,4520,27712223796,6,7⟩],
  [⟨12,114,2898,4520,29245567498,6,7⟩],
  [⟨12,114,2990,4520,30821038206,7,7⟩],
  [⟨12,114,3082,4520,32438407168,7,7⟩],
  [⟨13,114,3174,4520,34097435833,7,7⟩],
  [⟨13,114,3266,4520,35797876765,8,7⟩],
  [⟨13,114,3358,4520,37539474409,8,7⟩]]
def far : List (List Window) := [
  [⟨1,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨7,57,1089,2240,5112955179,4,1⟩]]
theorem valid : Taxed roseEnd23 114 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd23
def pickroseEnd23 : Third :=
  ⟨roseEnd23,114,39,PassroseEnd23.valid,by decide +kernel⟩
def roseEnd24 : Trial := ⟨250,20,13,79,[2, 0, 0]⟩
namespace PassroseEnd24
def home : List (List Window) := [
  [⟨3,44,80,1720,297656308,4,1⟩,⟨45,114,1760,4520,482978855,1,1⟩],
  [⟨2,114,138,4520,683988445,4,4⟩],
  [⟨2,107,230,4240,866207970,1,5⟩,⟨108,114,4280,4520,1585146341,1,1⟩],
  [⟨2,98,231,3880,1217754753,4,5⟩,⟨99,114,3920,4520,1965643548,1,1⟩],
  [⟨3,93,414,3680,1217196128,1,5⟩,⟨94,114,3720,4520,2366087829,1,1⟩],
  [⟨3,89,363,3520,1662153995,4,5⟩,⟨90,114,3560,4520,2790001032,1,4⟩],
  [⟨3,87,598,3440,1626752942,4,5⟩,⟨88,114,3480,4520,3240431331,1,4⟩],
  [⟨4,85,495,3360,2184373106,4,6⟩,⟨86,114,3400,4520,3719995161,1,5⟩],
  [⟨4,85,782,3360,2120644960,4,6⟩,⟨86,114,3400,4520,4230913976,1,5⟩],
  [⟨4,85,627,3360,2839148891,4,7⟩,⟨86,114,3400,4520,4775052807,4,6⟩],
  [⟨5,85,693,3360,3201884125,4,7⟩,⟨86,114,3400,4520,5353960438,4,6⟩],
  [⟨5,86,1058,3400,3070728602,4,9⟩,⟨87,114,3440,4520,5968909408,4,7⟩],
  [⟨5,86,825,3400,4037159481,5,9⟩,⟨87,114,3440,4520,7071790948,4,6⟩],
  [⟨6,114,891,4520,9193008148,4,6⟩],
  [⟨6,114,957,4520,10095113469,4,7⟩],
  [⟨6,114,1023,4520,11044691124,5,7⟩],
  [⟨7,114,1089,4520,12042282259,5,7⟩],
  [⟨7,114,1155,4520,13088298605,5,7⟩],
  [⟨7,114,1702,4520,12029665990,4,7⟩],
  [⟨8,114,1794,4520,12999706245,5,7⟩],
  [⟨8,114,1886,4520,14011367942,5,7⟩],
  [⟨8,114,1978,4520,15064708651,5,7⟩],
  [⟨9,114,2070,4520,16159738997,5,7⟩],
  [⟨9,114,2162,4520,17296429761,5,7⟩],
  [⟨9,114,2254,4520,18474717793,5,7⟩],
  [⟨10,114,2346,4520,19694510934,5,7⟩],
  [⟨10,114,2438,4520,20955692105,6,7⟩],
  [⟨10,114,2530,4520,23543658653,5,6⟩],
  [⟨11,114,2622,4520,24951062886,6,7⟩],
  [⟨11,114,2714,4520,26401125120,6,7⟩],
  [⟨11,114,2806,4520,27893661668,6,7⟩],
  [⟨12,114,2898,4520,29428474283,6,7⟩],
  [⟨12,114,2990,4520,31005351783,6,7⟩],
  [⟨12,114,3082,4520,32624071409,7,7⟩],
  [⟨13,114,3174,4520,34284399992,7,7⟩],
  [⟨13,114,3266,4520,35986094926,7,7⟩],
  [⟨13,114,3358,4520,37728905007,8,7⟩],
  [⟨14,114,3450,4520,39512571138,8,7⟩]]
def far : List (List Window) := [
  [⟨1,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨7,57,1089,2240,5209556098,4,1⟩],
  [⟨7,57,1155,2240,5600035158,4,1⟩]]
theorem valid : Taxed roseEnd24 114 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd24
def pickroseEnd24 : Third :=
  ⟨roseEnd24,114,40,PassroseEnd24.valid,by decide +kernel⟩
def roseEnd5 : Trial := ⟨418,27,12,100,[2, 0, 0]⟩
namespace PassroseEnd5
def home : List (List Window) := [
  [⟨3,34,80,1320,337139660,4,1⟩,⟨35,107,1360,4240,603936277,1,1⟩],
  [⟨2,107,99,4240,1002697281,4,1⟩],
  [⟨2,107,165,4240,1302443164,1,1⟩],
  [⟨2,107,231,4240,1615339161,1,4⟩],
  [⟨3,107,297,4240,1944745317,1,4⟩],
  [⟨3,107,363,4240,2293558933,1,4⟩],
  [⟨3,107,429,4240,2664282615,1,5⟩],
  [⟨4,104,495,4120,3005941924,4,5⟩,⟨105,107,4160,4240,4420511479,1,1⟩],
  [⟨4,103,561,4080,3396194298,4,6⟩,⟨104,107,4120,4240,4974756742,1,1⟩],
  [⟨4,102,627,4040,3805793352,4,6⟩,⟨103,107,4080,4240,5554995794,1,1⟩],
  [⟨5,102,693,4040,4263269076,4,6⟩,⟨103,107,4080,4240,6162830385,1,1⟩],
  [⟨5,102,759,4040,4748635387,4,7⟩,⟨103,107,4080,4240,6799663845,1,1⟩],
  [⟨5,103,1150,4080,4495107058,4,8⟩,⟨104,107,4120,4240,8019211796,1,1⟩],
  [⟨6,103,891,4080,5848084834,4,8⟩,⟨104,107,4120,4240,8758181419,1,1⟩],
  [⟨6,107,957,4240,11235957828,4,1⟩],
  [⟨6,107,1023,4240,12185718140,4,1⟩],
  [⟨7,107,1089,4240,13176060154,4,4⟩],
  [⟨7,107,1155,4240,14207686197,4,4⟩],
  [⟨7,107,1221,4240,15281180391,4,4⟩],
  [⟨8,107,1287,4240,16397021767,4,4⟩],
  [⟨8,107,1353,4240,17555596156,4,4⟩],
  [⟨8,107,1419,4240,18757206887,4,4⟩],
  [⟨9,107,1485,4240,20002084328,4,4⟩],
  [⟨9,107,1551,4240,21290394366,4,4⟩],
  [⟨9,107,1617,4240,22622245886,5,4⟩],
  [⟨10,107,1683,4240,23997697355,5,4⟩],
  [⟨10,107,1749,4240,25416762605,5,4⟩],
  [⟨10,107,1815,4240,28592998932,5,4⟩],
  [⟨11,107,1881,4240,30174639561,5,4⟩],
  [⟨11,107,1947,4240,31801393049,5,4⟩],
  [⟨11,107,2013,4240,33473157788,5,4⟩],
  [⟨12,107,2079,4240,35189804133,5,4⟩],
  [⟨12,107,2145,4240,36951177204,5,4⟩],
  [⟨12,107,2211,4240,38757099337,5,4⟩],
  [⟨13,107,2277,4240,40607372234,6,4⟩],
  [⟨13,107,2343,4240,42501778844,6,5⟩],
  [⟨13,107,2409,4240,44440085010,6,5⟩],
  [⟨14,107,2475,4240,46422040920,6,5⟩],
  [⟨14,107,2541,4240,48447382371,6,5⟩]]
def far : List (List Window) := [
  [⟨1,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨2,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨3,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨4,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨5,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨6,53,0,0,1,0,0⟩],
  [⟨7,53,0,0,1,0,0⟩],
  [⟨7,53,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd5 107 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd5
def pickroseEnd5 : Third :=
  ⟨roseEnd5,107,41,PassroseEnd5.valid,by decide +kernel⟩
def roseEnd7 : Trial := ⟨372,19,12,48,[2, 0, 0]⟩
namespace PassroseEnd7
def home : List (List Window) := [
  [⟨3,17,80,640,222044158,4,1⟩,⟨18,115,680,4560,591061091,1,1⟩],
  [⟨2,115,138,4560,833540788,4,1⟩],
  [⟨2,115,165,4560,1279481891,4,4⟩],
  [⟨2,115,231,4560,1591657398,4,4⟩],
  [⟨3,112,297,4440,1894635321,4,5⟩,⟨113,115,4480,4560,2849161122,1,1⟩],
  [⟨3,107,363,4240,2183024440,4,5⟩,⟨108,115,4280,4560,3337844070,1,1⟩],
  [⟨3,104,598,4120,2119573542,1,5⟩,⟨105,115,4160,4560,3849590578,1,1⟩],
  [⟨4,101,495,4000,2822719522,4,5⟩,⟨102,115,4040,4560,4386955178,1,1⟩],
  [⟨4,100,561,3960,3194243988,4,6⟩,⟨101,115,4000,4560,4952193866,1,1⟩],
  [⟨4,99,627,3920,3584917983,4,6⟩,⟨100,115,3960,4560,5547283177,1,1⟩],
  [⟨5,99,693,3920,4022815647,4,6⟩,⟨100,115,3960,4560,6173940399,1,1⟩],
  [⟨5,115,759,4560,8056905534,4,4⟩],
  [⟨5,115,825,4560,9515456014,4,4⟩],
  [⟨6,115,891,4560,10423389721,4,4⟩],
  [⟨6,115,957,4560,11375134837,4,4⟩],
  [⟨6,115,1023,4560,12371666860,4,4⟩],
  [⟨7,115,1089,4560,13413798906,4,4⟩],
  [⟨7,115,1155,4560,14502201289,4,5⟩],
  [⟨7,115,1221,4560,15637419223,4,5⟩],
  [⟨8,115,1287,4560,16819888631,4,5⟩],
  [⟨8,115,1353,4560,18049950130,5,5⟩],
  [⟨8,115,1419,4560,19327861318,5,5⟩],
  [⟨9,115,1485,4560,20653807500,5,5⟩],
  [⟨9,115,2162,4560,18683466958,4,5⟩],
  [⟨9,115,2254,4560,19889846567,5,5⟩],
  [⟨10,115,2346,4560,21137145594,5,5⟩],
  [⟨10,115,2438,4560,22425344999,5,5⟩],
  [⟨10,115,2530,4560,25217088435,5,5⟩],
  [⟨11,115,2622,4560,26654017694,5,5⟩],
  [⟨11,115,2714,4560,28133250872,5,5⟩],
  [⟨11,115,2806,4560,29654678272,5,5⟩],
  [⟨12,115,2898,4560,31218168673,5,5⟩],
  [⟨12,115,2990,4560,32823571633,5,5⟩],
  [⟨12,115,3082,4560,34470719482,5,5⟩],
  [⟨13,115,3174,4560,36159429051,6,5⟩],
  [⟨13,115,3266,4560,37889503173,6,5⟩],
  [⟨13,115,3358,4560,39660731978,6,5⟩],
  [⟨14,115,3450,4560,41472894022,6,6⟩],
  [⟨14,115,3542,4560,43325757268,6,6⟩]]
def far : List (List Window) := [
  [⟨1,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨2,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨3,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨4,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨5,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨6,57,0,0,1,0,0⟩],
  [⟨7,57,0,0,1,0,0⟩],
  [⟨7,57,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd7 115 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd7
def pickroseEnd7 : Third :=
  ⟨roseEnd7,115,41,PassroseEnd7.valid,by decide +kernel⟩
def roseEnd4 : Trial := ⟨525,26,11,68,[3, 0, 0]⟩
namespace PassroseEnd4
def home : List (List Window) := [
  [⟨4,23,120,880,308833544,4,1⟩,⟨24,108,920,4280,679742124,1,1⟩],
  [⟨2,108,138,4280,955808474,4,1⟩],
  [⟨2,108,165,4280,1460474057,4,1⟩],
  [⟨2,108,231,4280,1806006638,1,1⟩],
  [⟨3,108,297,4280,2166695096,1,4⟩],
  [⟨3,108,363,4280,2545322251,1,4⟩],
  [⟨3,108,429,4280,2944334163,1,4⟩],
  [⟨4,108,495,4280,3365871112,1,4⟩],
  [⟨4,108,561,4280,3811789809,4,5⟩],
  [⟨4,108,627,4280,4283685471,4,5⟩],
  [⟨5,108,693,4280,4782915302,4,5⟩],
  [⟨5,108,759,4280,5310622885,4,6⟩],
  [⟨5,108,825,4280,5867762475,4,6⟩],
  [⟨6,108,891,4280,11266851793,4,1⟩],
  [⟨6,108,957,4280,12222628723,4,1⟩],
  [⟨6,108,1023,4280,13216493527,4,1⟩],
  [⟨7,108,1089,4280,14249394750,4,1⟩],
  [⟨7,108,1155,4280,15322151941,4,1⟩],
  [⟨7,108,1221,4280,16435467316,4,1⟩],
  [⟨8,108,1287,4280,17589936792,4,1⟩],
  [⟨8,108,1353,4280,18786060291,4,1⟩],
  [⟨8,108,1419,4280,20024251265,4,1⟩],
  [⟨9,108,1485,4280,21304845435,4,1⟩],
  [⟨9,108,1551,4280,22628108732,4,1⟩],
  [⟨9,108,1617,4280,23994244487,4,1⟩],
  [⟨10,108,1683,4280,25403399897,4,1⟩],
  [⟨10,108,1749,4280,26855671821,4,1⟩],
  [⟨10,108,1815,4280,30229302861,4,1⟩],
  [⟨11,108,1881,4280,31847202180,4,1⟩],
  [⟨11,108,1947,4280,33509836313,5,1⟩],
  [⟨11,108,2013,4280,35217171923,5,1⟩],
  [⟨12,108,2079,4280,36969142933,5,1⟩],
  [⟨12,108,2145,4280,38765653586,5,1⟩],
  [⟨12,108,2211,4280,40606581165,5,1⟩],
  [⟨13,108,2277,4280,42491778408,5,1⟩],
  [⟨13,108,2343,4280,44421075665,5,1⟩],
  [⟨13,108,2409,4280,46394282799,5,1⟩],
  [⟨14,108,2475,4280,48411190885,5,1⟩],
  [⟨14,108,2541,4280,50471573710,6,1⟩],
  [⟨14,108,2607,4280,52575189116,6,1⟩]]
def far : List (List Window) := [
  [⟨1,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨2,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨3,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨4,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨5,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨6,54,0,0,1,0,0⟩],
  [⟨7,54,0,0,1,0,0⟩],
  [⟨7,54,0,0,1,0,0⟩],
  [⟨7,54,0,0,1,0,0⟩]]
theorem valid : Taxed roseEnd4 108 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd4
def pickroseEnd4 : Third :=
  ⟨roseEnd4,108,42,PassroseEnd4.valid,by decide +kernel⟩
end Pine71.Tests
end
end UnitRoseBills1

section UnitRoseStart
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def start6_17_214000 : Trial := ⟨624,17,6,2,[27, 24, 22, 18, 13, 8]⟩
namespace Passstart6_17_214000
def home : List (List Window) := [
  [⟨28,39,1080,1520,441802738,5,1⟩,⟨40,117,1560,4640,1385881433,1,1⟩],
  [⟨25,29,960,1120,532976308,4,1⟩,⟨30,117,1160,4640,1942808034,1,1⟩],
  [⟨23,64,880,2520,1029521487,5,1⟩,⟨65,117,2560,4640,2506090851,1,1⟩],
  [⟨19,39,720,1520,981412038,5,1⟩,⟨40,117,1560,4640,3079869970,1,1⟩],
  [⟨14,22,520,840,870556525,4,1⟩,⟨23,117,880,4640,3667384316,1,1⟩],
  [⟨9,24,363,920,1244676210,4,1⟩,⟨25,117,960,4640,4271466581,1,4⟩],
  [⟨3,17,520,640,1082682029,4,1⟩,⟨18,117,680,4640,4894681186,1,4⟩],
  [⟨4,117,690,4640,5539371274,4,4⟩],
  [⟨4,117,561,4640,7318886710,4,4⟩],
  [⟨4,117,627,4640,8136966810,4,4⟩],
  [⟨5,117,693,4640,8987272440,4,5⟩],
  [⟨5,117,759,4640,9871680236,4,5⟩],
  [⟨5,117,825,4640,11618766466,4,5⟩],
  [⟨6,117,891,4640,12635710320,4,5⟩],
  [⟨6,117,957,4640,13691975187,4,5⟩],
  [⟨6,117,1023,4640,14788808203,4,5⟩],
  [⟨7,117,1089,4640,15927308700,4,5⟩],
  [⟨7,117,1155,4640,17108439830,4,5⟩],
  [⟨7,117,1221,4640,18333039890,4,6⟩],
  [⟨8,117,1287,4640,19601833202,5,6⟩],
  [⟨8,117,1353,4640,20915440410,5,6⟩],
  [⟨8,117,1978,4640,18892522062,4,6⟩],
  [⟨9,117,2070,4640,20083975118,4,6⟩],
  [⟨9,117,2162,4640,21314568545,4,7⟩],
  [⟨9,117,2254,4640,22584552858,5,7⟩],
  [⟨10,117,2346,4640,23894125583,5,7⟩],
  [⟨10,117,2438,4640,25243436509,5,7⟩],
  [⟨10,117,2530,4640,28422511908,5,6⟩],
  [⟨11,117,2622,4640,29925990645,5,6⟩],
  [⟨11,117,2714,4640,31470842910,5,7⟩],
  [⟨11,117,2806,4640,33057096721,5,7⟩],
  [⟨12,117,2898,4640,34684748741,5,7⟩],
  [⟨12,117,2990,4640,36353767164,5,7⟩],
  [⟨12,117,3082,4640,38064094302,5,8⟩],
  [⟨13,117,3174,4640,39815648894,6,8⟩],
  [⟨13,117,3266,4640,41608328177,6,8⟩],
  [⟨13,117,3358,4640,43442009738,6,9⟩],
  [⟨14,117,3450,4640,45316553164,6,9⟩],
  [⟨14,117,3542,4640,47231801519,7,10⟩],
  [⟨14,117,3634,4640,49187582663,7,11⟩],
  [⟨15,117,3726,4640,51183710428,7,12⟩],
  [⟨15,117,3818,4640,53219985666,8,13⟩],
  [⟨15,117,3910,4640,55296197191,8,15⟩],
  [⟨16,117,4002,4640,57412122613,9,19⟩],
  [⟨16,115,4094,4560,58629351615,9,17⟩,⟨116,117,4600,4640,85379631649,501,1⟩]]
def far : List (List Window) := [
  [⟨1,58,0,0,1,0,0⟩],
  [⟨2,58,0,0,1,0,0⟩],
  [⟨2,58,0,0,1,0,0⟩],
  [⟨2,58,0,0,1,0,0⟩],
  [⟨3,58,0,0,1,0,0⟩],
  [⟨3,58,0,0,1,0,0⟩],
  [⟨3,58,0,0,1,0,0⟩],
  [⟨4,58,0,0,1,0,0⟩],
  [⟨4,58,0,0,1,0,0⟩],
  [⟨4,58,0,0,1,0,0⟩],
  [⟨5,58,0,0,1,0,0⟩],
  [⟨5,58,0,0,1,0,0⟩],
  [⟨5,58,0,0,1,0,0⟩],
  [⟨6,58,0,0,1,0,0⟩],
  [⟨6,58,0,0,1,0,0⟩],
  [⟨6,58,0,0,1,0,0⟩],
  [⟨7,58,0,0,1,0,0⟩],
  [⟨7,58,0,0,1,0,0⟩],
  [⟨7,58,0,0,1,0,0⟩],
  [⟨8,58,0,0,1,0,0⟩],
  [⟨8,58,0,0,1,0,0⟩]]
theorem valid : Taxed start6_17_214000 117 47 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end Passstart6_17_214000
theorem launchstart6_17_214000 : Contact.JointSeed 17 6 214000000000000000 117 47 :=
  Contact.bridged (j:=4101453) (Contact.bandOf [
  ⟨2709893,69000,30567,213900,59288,554,126,3,1000000,22345480864504436,896258359902246321959824,213947068839,⟨8315228,12513212,17665545,22910805,28156241,33403242⟩⟩,
  ⟨2941820,69000,30567,213900,59507,524,133,3,1000000,21703622231371076,944022998990397425417984,213947068839,⟨8315228,12535247,17775647,23020784,28266152,33513110⟩⟩,
  ⟨3173746,69000,30567,213900,59973,512,137,3,1000000,21420419333881060,980101061127129864087200,213947068839,⟨8315228,12583014,17823299,23068384,28313722,33560662⟩⟩,
  ⟨3405673,69000,30567,213900,60408,500,141,3,1000000,21170443067986528,1016425239408653816123296,213947068839,⟨8315228,12633072,17873238,23118268,28363576,33610497⟩⟩,
  ⟨3637599,69000,30567,213900,60749,485,145,3,1000000,21083457960777728,1053976877692917029220928,213947068839,⟨8315228,12699125,17939134,23184093,28429361,33676257⟩⟩,
  ⟨3695581,69000,30567,213900,70563,945,120,3,1000000,0,903787220721059966000000,213947068839,⟨8315228,12513212,17205132,22125925,27361865,32609194⟩⟩,
  ⟨3753563,69000,30567,213900,70274,917,120,3,1000000,0,913144108499669225000000,213947068839,⟨8315228,12513212,17205132,22150296,27396235,32643549⟩⟩,
  ⟨3811545,69000,30567,213900,70615,919,120,3,1000000,0,922533916856401907000000,213947068839,⟨8315228,12513212,17205132,22147770,27393710,32641025⟩⟩,
  ⟨3869526,69000,30567,213900,70981,922,120,3,1000000,0,932097199330785600000000,213947068839,⟨8315228,12513212,17205132,22144001,27389944,32637261⟩⟩,
  ⟨3985489,69000,30567,213900,71038,898,120,3,1000000,0,950870325742896757000000,213947068839,⟨8315228,12513212,17205132,22174856,27420777,32668081⟩⟩,
  ⟨4101452,69000,30567,213900,71762,904,120,3,1000000,0,970013556438913841000000,213947068839,⟨8315228,12513212,17205132,22166989,27412915,32660222⟩⟩] (by decide +kernel)) (by decide +kernel)
end Pine71.Tests
end
end UnitRoseStart
