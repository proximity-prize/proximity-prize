import ProximityPrize.SubmissionLower.TicketCost18
import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Scalar033
import ProximityPrize.SubmissionLower.HarvestStep18
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Paired7101
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.SmoothSeven107
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.Cover14N0
import ProximityPrize.SubmissionLower.Cover14N1
import ProximityPrize.SubmissionLower.Cover14N10
import ProximityPrize.SubmissionLower.Cover14N11
import ProximityPrize.SubmissionLower.Cover14N12
import ProximityPrize.SubmissionLower.Cover14N13
import ProximityPrize.SubmissionLower.Cover14N14
import ProximityPrize.SubmissionLower.Cover14N15
import ProximityPrize.SubmissionLower.Cover14N16
import ProximityPrize.SubmissionLower.Cover14N17
import ProximityPrize.SubmissionLower.Cover14N18
import ProximityPrize.SubmissionLower.Cover14N19
import ProximityPrize.SubmissionLower.Cover14N2
import ProximityPrize.SubmissionLower.Cover14N20
import ProximityPrize.SubmissionLower.Cover14N21
import ProximityPrize.SubmissionLower.Cover14N22
import ProximityPrize.SubmissionLower.Cover14N23
import ProximityPrize.SubmissionLower.Cover14N24
import ProximityPrize.SubmissionLower.Cover14N25
import ProximityPrize.SubmissionLower.Cover14N26
import ProximityPrize.SubmissionLower.Cover14N27
import ProximityPrize.SubmissionLower.Cover14N28
import ProximityPrize.SubmissionLower.Cover14N29
import ProximityPrize.SubmissionLower.Cover14N3
import ProximityPrize.SubmissionLower.Cover14N30
import ProximityPrize.SubmissionLower.Cover14N31
import ProximityPrize.SubmissionLower.Cover14N32
import ProximityPrize.SubmissionLower.Cover14N33
import ProximityPrize.SubmissionLower.Cover14N34
import ProximityPrize.SubmissionLower.Cover14N35
import ProximityPrize.SubmissionLower.Cover14N36
import ProximityPrize.SubmissionLower.Cover14N37
import ProximityPrize.SubmissionLower.Cover14N38
import ProximityPrize.SubmissionLower.Cover14N39
import ProximityPrize.SubmissionLower.Cover14N4
import ProximityPrize.SubmissionLower.Cover14N40
import ProximityPrize.SubmissionLower.Cover14N41
import ProximityPrize.SubmissionLower.Cover14N42
import ProximityPrize.SubmissionLower.Cover14N43
import ProximityPrize.SubmissionLower.Cover14N44
import ProximityPrize.SubmissionLower.Cover14N45
import ProximityPrize.SubmissionLower.Cover14N46
import ProximityPrize.SubmissionLower.Cover14N47
import ProximityPrize.SubmissionLower.Cover14N48
import ProximityPrize.SubmissionLower.Cover14N49
import ProximityPrize.SubmissionLower.Cover14N5
import ProximityPrize.SubmissionLower.Cover14N50
import ProximityPrize.SubmissionLower.Cover14N51
import ProximityPrize.SubmissionLower.Cover14N6
import ProximityPrize.SubmissionLower.Cover14N7
import ProximityPrize.SubmissionLower.Cover14N8
import ProximityPrize.SubmissionLower.Cover14N9
import ProximityPrize.SubmissionLower.Linear107
import ProximityPrize.SubmissionLower.Reserve107
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.Odd107
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.CoverPack
import ProximityPrize.SubmissionLower.Price107
import ProximityPrize.SubmissionLower.LinearMotion107
import ProximityPrize.SubmissionLower.WidePay18
import ProximityPrize.SubmissionLower.TiltCost7113
import ProximityPrize.SubmissionLower.Vault107
import ProximityPrize.SubmissionLower.FourthMotion107
import ProximityPrize.SubmissionLower.FastTilt107
import ProximityPrize.SubmissionLower.BevelRate
import ProximityPrize.SubmissionLower.HaltTwelveCore
import ProximityPrize.SubmissionLower.FlexibleHalt
import ProximityPrize.SubmissionLower.PeakLightBase7114
import ProximityPrize.SubmissionLower.PeakLow7114
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.FrontEight
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71
noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
theorem projection_checked:trials.all checkProjection=true :=Kq
def primary0:List (List Window):=[
 [⟨17,25,640,960,399907394,1,1⟩,⟨26,95,1000,3760,790033431,1,1⟩,⟨96,96,3800,3800,794230148,1,1⟩],
 [⟨14,37,520,1440,687272309,1,1⟩,⟨38,96,1480,3800,1117348705,1,1⟩],
 [⟨9,29,320,1120,783681394,1,1⟩,⟨30,96,1160,3800,1448911179,1,1⟩],
 [⟨2,12,231,440,734234561,1,1⟩,⟨13,96,480,3800,1792854196,1,1⟩],
 [⟨3,36,297,1400,1529087478,1,1⟩,⟨37,96,1440,3800,2152419218,1,1⟩],
 [⟨3,44,363,1720,1976869435,1,1⟩,⟨45,96,1760,3800,2530421142,1,1⟩],
 [⟨3,47,429,1840,2346998193,1,1⟩,⟨48,96,1880,3800,2929323088,1,1⟩],
 [⟨4,53,495,2080,2839572674,1,1⟩,⟨54,96,2120,3800,3351268949,1,1⟩],
 [⟨4,51,561,2000,3118147099,1,1⟩,⟨52,96,2040,3800,3798107669,1,1⟩],
 [⟨4,49,627,1920,3390477641,1,1⟩,⟨50,96,1960,3800,4271417541,1,1⟩],
 [⟨5,51,693,2000,3835256420,1,1⟩,⟨52,96,2040,3800,4772531822,1,1⟩],
 [⟨5,48,759,1880,4063348417,1,1⟩,⟨49,96,1920,3800,5302564997,1,1⟩],
 [⟨5,45,825,1760,4268070522,1,1⟩,⟨46,96,1800,3800,5862438648,1,1⟩],
 [⟨6,45,891,1760,4639414834,1,1⟩,⟨46,96,1800,3800,6452906024,1,1⟩],
 [⟨6,42,957,1640,4809528739,1,1⟩,⟨43,96,1680,3800,7074574685,1,1⟩],
 [⟨6,40,1023,1560,5026304048,1,1⟩,⟨41,96,1600,3800,7727926907,1,1⟩],
 [⟨7,40,1089,1560,5398409583,1,1⟩,⟨41,96,1600,3800,8413337702,1,1⟩],
 [⟨7,40,1155,1560,5781608551,1,1⟩,⟨41,96,1600,3800,9263574684,1,1⟩],
 [⟨7,42,1221,1640,6383931215,1,1⟩,⟨43,96,1680,3800,10058801264,1,1⟩],
 [⟨8,48,1287,1880,7481546070,1,1⟩,⟨49,96,1920,3800,10664377754,1,1⟩],
 [⟨8,49,1353,1920,8096826444,1,1⟩,⟨50,96,1960,3800,11480133561,1,1⟩],
 [⟨8,51,1419,2000,8878829163,1,1⟩,⟨52,96,2040,3800,12328692396,1,1⟩],
 [⟨9,56,1485,2200,10144647054,1,1⟩,⟨57,96,2240,3800,13210047022,1,1⟩],
 [⟨9,57,1551,2240,10926479692,1,1⟩,⟨58,96,2280,3800,14124154750,1,1⟩],
 [⟨9,57,1617,2240,11585573634,1,1⟩,⟨58,96,2280,3800,15154895730,1,1⟩],
 [⟨10,61,1683,2400,12973333603,1,1⟩,⟨62,96,2440,3800,16050310243,1,1⟩],
 [⟨10,61,1749,2400,13721942029,1,1⟩,⟨62,96,2440,3800,17248778468,1,1⟩],
 [⟨10,72,1815,2840,19615803122,1,1⟩,⟨73,96,2880,3800,21038469106,1,1⟩],
 [⟨11,77,1881,3040,21915892202,1,1⟩,⟨78,96,3080,3800,22255002799,1,1⟩],
 [⟨11,76,1947,3000,22837418414,1,1⟩,⟨77,96,3040,3800,23507087662,1,1⟩],
 [⟨11,75,2013,2960,23756274328,1,1⟩,⟨76,96,3000,3800,24794544844,1,1⟩],
 [⟨12,79,2079,3120,26151469151,1,1⟩,⟨80,96,3160,3800,26117178259,1,1⟩],
 [⟨12,77,2145,3040,26835247723,1,1⟩,⟨78,96,3080,3800,27474776301,1,1⟩],
 [⟨12,74,2211,2920,27142688247,1,1⟩,⟨75,96,2960,3800,29790433979,1,1⟩],
 [⟨13,75,2277,2960,28773751407,1,1⟩,⟨76,96,3000,3800,31513871599,1,1⟩],
 [⟨13,71,2343,2800,28611378356,1,1⟩,⟨72,96,2840,3800,34440113728,1,1⟩],
 [⟨13,67,2409,2640,28313205832,1,1⟩,⟨68,96,2680,3800,37641690696,1,1⟩],
 [⟨14,65,2475,2560,28699227058,1,1⟩,⟨66,96,2600,3800,40517427728,1,1⟩]]
def primary1:List (List Window):=[
 [⟨1,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨7,48,0,0,0,0,0⟩],
 [⟨7,48,0,0,0,0,0⟩]]
theorem scan_primary:scans primary primary0 primary1=true :=Kq
def backup0:List (List Window):=[
 [⟨1,10,33,360,128722551,4,1⟩,⟨11,94,400,3720,617115660,1,1⟩],
 [⟨2,69,99,2720,887533383,4,1⟩,⟨70,94,2760,3720,871361268,1,1⟩],
 [⟨2,94,165,3720,1356780634,4,1⟩],
 [⟨2,94,231,3720,1691031560,4,1⟩],
 [⟨3,94,297,3720,2047477311,4,1⟩],
 [⟨3,94,363,3720,2429715966,4,1⟩],
 [⟨3,94,429,3720,2840759018,4,1⟩],
 [⟨4,94,495,3720,3283092901,4,1⟩],
 [⟨4,94,561,3720,3758740444,4,1⟩],
 [⟨4,94,627,3720,4269323500,4,1⟩],
 [⟨5,94,693,3720,4816123675,4,1⟩],
 [⟨5,94,759,3720,5400138294,4,1⟩],
 [⟨5,94,825,3720,6022129906,4,1⟩],
 [⟨6,94,891,3720,6682668740,5,1⟩],
 [⟨6,94,957,3720,7382168295,5,1⟩],
 [⟨6,89,1023,3520,7767790497,5,1⟩,⟨90,94,3560,3720,6801112996,1,1⟩],
 [⟨7,89,1089,3520,8504665983,5,1⟩,⟨90,94,3560,3720,7452820589,1,1⟩],
 [⟨7,83,1155,3280,8751955789,5,1⟩,⟨84,94,3320,3720,8137632045,1,1⟩],
 [⟨7,79,1221,3120,9118866771,5,1⟩,⟨80,94,3160,3720,8855572308,1,1⟩],
 [⟨8,80,1287,3160,9976130274,5,1⟩,⟨81,94,3200,3720,9606619244,1,1⟩],
 [⟨8,77,1353,3040,10417163939,5,1⟩,⟨78,94,3080,3720,10390711970,1,1⟩],
 [⟨8,75,1419,2960,10953782446,6,1⟩,⟨76,94,3000,3720,11207757518,1,1⟩],
 [⟨9,78,1485,3080,12171864655,6,1⟩,⟨79,94,3120,3720,12057636169,1,1⟩],
 [⟨9,78,1551,3080,13037086205,6,1⟩,⟨79,94,3120,3720,12940205726,1,1⟩],
 [⟨9,78,1617,3080,13933017162,7,1⟩,⟨79,94,3120,3720,13855304950,1,1⟩],
 [⟨10,86,1683,3400,16267433386,7,1⟩,⟨87,94,3440,3720,14802756316,1,1⟩],
 [⟨10,82,1749,3240,16573351172,8,1⟩,⟨83,94,3280,3720,15782368245,1,1⟩],
 [⟨10,94,1815,3720,23068786774,7,1⟩],
 [⟨11,94,1881,3720,24472370169,7,1⟩],
 [⟨11,94,1947,3720,25918010289,8,1⟩],
 [⟨11,94,2013,3720,27405417458,8,1⟩],
 [⟨12,94,2079,3720,28934288846,9,1⟩],
 [⟨12,94,2145,3720,30504309668,10,1⟩],
 [⟨12,90,2211,3560,30782962338,10,1⟩,⟨91,94,3600,3720,26895836385,1,1⟩],
 [⟨13,90,2277,3560,32356308113,11,1⟩,⟨91,94,3600,3720,28278796121,1,1⟩]]
def backup1:List (List Window):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨6,47,0,0,0,0,0⟩],
 [⟨6,47,957,1840,3385362552,4,1⟩],
 [⟨6,47,1023,1840,3673019752,1,1⟩]]
theorem scan_backup:scans backup backup0 backup1=true :=Kq
def corner0:List (List Window):=[
 [⟨1,13,33,480,203824827,4,1⟩,⟨14,88,520,3480,458116958,1,1⟩],
 [⟨2,88,99,3480,776884474,4,1⟩],
 [⟨2,88,165,3480,1021871214,1,4⟩],
 [⟨2,88,231,3480,1287403848,1,4⟩],
 [⟨3,88,297,3480,1577815906,1,1⟩],
 [⟨3,88,363,3480,1896555970,4,1⟩],
 [⟨3,88,429,3480,2246314467,4,1⟩],
 [⟨4,88,495,3480,2629145548,4,1⟩],
 [⟨4,88,561,3480,3046585121,4,1⟩],
 [⟨4,88,627,3480,3499757459,4,1⟩],
 [⟨5,88,693,3480,3989465757,4,1⟩],
 [⟨5,88,759,3480,4516265658,4,5⟩],
 [⟨5,88,825,3480,5080523131,5,6⟩],
 [⟨6,88,891,3480,5682459106,5,6⟩],
 [⟨6,88,957,3480,6322183435,5,6⟩],
 [⟨6,88,1023,3480,6999720553,5,6⟩],
 [⟨7,88,1089,3480,7715028785,5,6⟩],
 [⟨7,87,1155,3440,8381135565,6,6⟩,⟨88,88,3480,3480,7091802861,6,6⟩],
 [⟨7,85,1221,3360,8969777392,6,1⟩,⟨86,88,3400,3480,7753856846,1,6⟩],
 [⟨8,88,1287,3480,10086452496,6,7⟩],
 [⟨8,88,1353,3480,10951545261,6,7⟩],
 [⟨8,88,1419,3480,11853609320,7,7⟩],
 [⟨9,88,1485,3480,12792413074,7,7⟩],
 [⟨9,88,1551,3480,13767709967,8,7⟩],
 [⟨9,88,1617,3480,14779240638,8,8⟩],
 [⟨10,88,1683,3480,15826734587,9,8⟩],
 [⟨10,88,1749,3480,16909911474,9,8⟩],
 [⟨10,88,1815,3480,20583227055,8,1⟩],
 [⟨11,88,1881,3480,21880935642,8,1⟩],
 [⟨11,88,1947,3480,23217633983,9,1⟩],
 [⟨11,88,2013,3480,24592982471,10,1⟩],
 [⟨12,88,2079,3480,26006632789,10,1⟩],
 [⟨12,88,2145,3480,27458228440,12,1⟩],
 [⟨12,88,2211,3480,28947405164,13,7⟩],
 [⟨13,88,2277,3480,30473791276,15,7⟩]]
def corner1:List (List Window):=[
 [⟨1,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨5,44,0,0,0,0,0⟩],
 [⟨5,44,759,1720,2063582888,1,1⟩],
 [⟨5,44,825,1720,2282340676,1,1⟩],
 [⟨6,44,891,1720,2512402290,1,1⟩],
 [⟨6,44,957,1720,2753824127,1,1⟩],
 [⟨6,44,1023,1720,3006610119,1,1⟩]]
theorem scan_corner:scans corner corner0 corner1=true :=Kq
def sixth0:List (List Window):=[
 [⟨1,24,33,920,162751950,4,1⟩,⟨25,91,960,3600,483324206,1,1⟩],
 [⟨2,91,99,3600,819104890,4,1⟩],
 [⟨2,91,165,3600,1076426630,1,1⟩],
 [⟨2,91,231,3600,1354651759,1,1⟩],
 [⟨3,91,297,3600,1658249353,1,1⟩],
 [⟨3,91,363,3600,1990799902,4,1⟩],
 [⟨3,91,429,3600,2355118940,4,1⟩],
 [⟨4,91,495,3600,2753375127,4,1⟩],
 [⟨4,91,561,3600,3187205848,4,1⟩],
 [⟨4,91,627,3600,3657823016,4,1⟩],
 [⟨5,91,693,3600,4166104082,4,1⟩],
 [⟨5,91,759,3600,4712666784,4,1⟩],
 [⟨5,91,825,3600,5297928603,5,1⟩],
 [⟨6,91,891,3600,5922153035,5,1⟩],
 [⟨6,91,957,3600,6585485088,5,1⟩],
 [⟨6,85,1023,3360,6869572855,5,1⟩,⟨86,91,3400,3600,6103544481,1,1⟩],
 [⟨7,86,1089,3400,7639198137,5,1⟩,⟨87,91,3440,3600,6724651432,1,1⟩],
 [⟨7,82,1155,3240,8027718503,5,1⟩,⟨83,91,3280,3600,7378479388,1,1⟩],
 [⟨7,80,1221,3160,8570468092,6,1⟩,⟨81,91,3200,3600,8064930562,1,1⟩],
 [⟨8,86,1287,3400,9957602945,6,1⟩,⟨87,91,3440,3600,8783877933,1,1⟩],
 [⟨8,86,1353,3400,10802846691,6,1⟩,⟨87,91,3440,3600,9535170925,1,1⟩],
 [⟨8,90,1419,3560,12193633491,7,1⟩,⟨91,91,3600,3600,10318639732,1,1⟩],
 [⟨9,91,1485,3600,13294745309,7,1⟩],
 [⟨9,91,1551,3600,14306409812,8,1⟩],
 [⟨9,91,1617,3600,15355783377,8,1⟩],
 [⟨10,91,1683,3600,16442603025,9,1⟩],
 [⟨10,91,1749,3600,17566595486,10,6⟩],
 [⟨10,91,1815,3600,21391788047,8,1⟩],
 [⟨11,91,1881,3600,22738855908,9,1⟩],
 [⟨11,91,1947,3600,24126598092,9,1⟩],
 [⟨11,91,2013,3600,25554683055,10,1⟩],
 [⟨12,91,2079,3600,27022770359,11,1⟩],
 [⟨12,91,2145,3600,28530511267,13,1⟩],
 [⟨12,82,2211,3240,27074711571,14,1⟩,⟨83,91,3280,3600,25189380622,1,1⟩]]
def sixth1:List (List Window):=[
 [⟨1,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨5,45,0,0,0,0,0⟩],
 [⟨5,45,759,1760,2146254833,1,1⟩],
 [⟨5,45,825,1760,2371894896,4,1⟩],
 [⟨6,45,891,1760,2609056080,1,1⟩],
 [⟨6,45,957,1760,2857814261,1,1⟩],
 [⟨6,45,1023,1760,3118191423,1,1⟩]]
theorem scan_sixth:scans sixth sixth0 sixth1=true :=Kq
def medium0:List (List Window):=[
 [⟨1,13,33,480,218408606,4,1⟩,⟨14,92,520,3640,501874907,1,1⟩],
 [⟨2,92,99,3640,849878451,4,1⟩],
 [⟨2,92,165,3640,1115584412,1,1⟩],
 [⟨2,92,231,3640,1401948760,1,1⟩],
 [⟨3,92,297,3640,1713457888,1,1⟩],
 [⟨3,92,363,3640,2053734554,4,1⟩],
 [⟨3,92,429,3640,2425654207,4,1⟩],
 [⟨4,92,495,3640,2831454428,4,1⟩],
 [⟨4,92,561,3640,3272843332,4,1⟩],
 [⟨4,92,627,3640,3751100416,4,1⟩],
 [⟨5,92,693,3640,4267164737,4,1⟩],
 [⟨5,92,759,3640,4821708423,4,1⟩],
 [⟨5,92,825,3640,5415195954,5,1⟩],
 [⟨6,92,891,3640,6047930854,5,1⟩],
 [⟨6,90,957,3560,6596195229,5,1⟩,⟨91,92,3600,3640,5627950342,1,1⟩],
 [⟨6,84,1023,3320,6873122092,5,1⟩,⟨85,92,3360,3640,6223959868,1,1⟩],
 [⟨7,85,1089,3360,7635786101,5,1⟩,⟨86,92,3400,3640,6853062000,1,1⟩],
 [⟨7,81,1155,3200,8016269644,5,1⟩,⟨82,92,3240,3640,7515212335,1,1⟩],
 [⟨7,78,1221,3080,8454197792,5,1⟩,⟨79,92,3120,3640,8210327127,1,1⟩],
 [⟨8,83,1287,3280,9716839284,6,1⟩,⟨84,92,3320,3640,8938291202,1,1⟩],
 [⟨8,82,1353,3240,10415326972,6,1⟩,⟨83,92,3280,3640,9698964015,1,1⟩],
 [⟨8,84,1419,3320,11508769265,7,1⟩,⟨85,92,3360,3640,10492184317,1,1⟩],
 [⟨9,92,1485,3640,13514063793,7,1⟩],
 [⟨9,92,1551,3640,14538284850,8,1⟩],
 [⟨9,89,1617,3520,15111537269,8,1⟩,⟨90,92,3560,3640,13065276937,1,1⟩],
 [⟨10,92,1683,3640,16700997284,9,1⟩],
 [⟨10,90,1749,3560,17460330957,10,1⟩,⟨91,92,3600,3640,14939795657,1,1⟩],
 [⟨10,92,1815,3640,21736183543,8,1⟩],
 [⟨11,92,1881,3640,23100247095,9,1⟩],
 [⟨11,92,1947,3640,24505524401,9,1⟩],
 [⟨11,92,2013,3640,25951689126,10,1⟩],
 [⟨12,92,2079,3640,27438405649,11,1⟩],
 [⟨12,92,2145,3640,28965329723,13,1⟩],
 [⟨12,80,2211,3160,26529313811,13,1⟩,⟨81,92,3200,3640,25570065888,1,1⟩]]
def medium1:List (List Window):=[
 [⟨1,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨5,46,0,0,0,0,0⟩],
 [⟨5,46,759,1800,2225492097,1,1⟩],
 [⟨5,46,825,1800,2457867975,4,1⟩],
 [⟨6,46,891,1800,2701991701,1,1⟩],
 [⟨6,46,957,1800,2957957167,1,1⟩],
 [⟨6,46,1023,1800,3225803070,1,1⟩]]
theorem scan_medium:scans medium medium0 medium1=true :=Kq
def fifth0:List (List Window):=[
 [⟨1,24,33,920,164988511,4,1⟩,⟨25,94,960,3720,498084397,1,1⟩],
 [⟨2,94,99,3720,844146704,4,1⟩],
 [⟨2,94,165,3720,1109433940,1,1⟩],
 [⟨2,94,231,3720,1396373368,1,1⟩],
 [⟨3,94,297,3720,1709596161,1,1⟩],
 [⟨3,94,363,3720,2052812650,4,1⟩],
 [⟨3,94,429,3720,2428940397,4,1⟩],
 [⟨4,94,495,3720,2840226915,4,1⟩],
 [⟨4,94,561,3720,3288369846,4,1⟩],
 [⟨4,94,627,3720,3774626886,4,1⟩],
 [⟨5,94,693,3720,4299910252,4,1⟩],
 [⟨5,94,759,3720,4864864182,5,1⟩],
 [⟨5,94,825,3720,5469926521,5,1⟩],
 [⟨6,92,891,3640,6006355366,5,1⟩,⟨93,94,3680,3720,3505796741,7,7⟩],
 [⟨6,85,957,3360,6244191089,5,1⟩,⟨86,94,3400,3720,3929486604,6,7⟩],
 [⟨6,79,1023,3120,6481066036,5,1⟩,⟨80,94,3160,3720,4379155607,5,7⟩],
 [⟨7,80,1089,3160,7201317884,5,1⟩,⟨81,94,3200,3720,4854695608,6,7⟩],
 [⟨7,76,1155,3000,7536921433,5,1⟩,⟨77,94,3040,3720,5355982077,5,7⟩],
 [⟨7,73,1221,2880,7927529103,6,1⟩,⟨74,94,2920,3720,5882877907,5,8⟩],
 [⟨8,78,1287,3080,9140333847,6,1⟩,⟨79,94,3120,3720,6435236108,6,8⟩],
 [⟨8,77,1353,3040,9786526322,6,1⟩,⟨78,94,3080,3720,7012901741,6,8⟩],
 [⟨8,79,1419,3120,10825150080,7,1⟩,⟨80,94,3160,3720,7615713308,6,8⟩],
 [⟨9,87,1485,3440,12773085002,7,1⟩,⟨88,94,3480,3720,8243503761,7,8⟩],
 [⟨9,83,1551,3280,13134852454,8,1⟩,⟨84,94,3320,3720,8896101240,7,8⟩],
 [⟨9,81,1617,3200,13759344888,9,1⟩,⟨82,94,3240,3720,9573329618,7,8⟩],
 [⟨10,85,1683,3360,15421291261,9,1⟩,⟨86,94,3400,3720,10275008897,8,9⟩],
 [⟨10,78,1749,3080,15139797851,10,1⟩,⟨79,94,3120,3720,11000955508,7,9⟩],
 [⟨10,23,2342,2342,5729740309,22,8⟩,⟨24,43,1961,1961,6641784696,23,8⟩,⟨44,94,1815,3720,14031339657,16,9⟩],
 [⟨11,32,2559,2559,6880272458,26,8⟩,⟨33,48,1957,1957,7491688382,28,10⟩,⟨49,94,1920,3720,14802770363,17,10⟩],
 [⟨11,26,2824,2824,7318027977,29,10⟩,⟨27,51,2337,2337,8476186188,31,9⟩,⟨52,94,2040,3720,15541002918,19,10⟩],
 [⟨11,21,3141,3141,8131386828,24,13⟩,⟨22,35,2738,2738,8311261154,35,12⟩,⟨36,55,2356,2356,9410757344,37,11⟩,⟨56,94,2200,3720,16154606221,20,11⟩],
 [⟨12,28,3514,3514,9982874590,31,13⟩,⟨29,45,2828,2828,9703609535,42,13⟩,⟨46,64,2391,2520,11158411613,45,12⟩,⟨65,94,2560,3720,16127878906,15,12⟩],
 [⟨12,20,4269,4269,11896902312,23,23⟩,⟨21,38,3540,3540,11333085102,41,14⟩,⟨39,51,2853,2853,10870449269,49,16⟩,⟨52,63,2532,2532,11580496655,51,18⟩,⟨64,94,2520,3720,17467068147,25,13⟩]]
def fifth1:List (List Window):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,759,1840,2231294783,4,1⟩],
 [⟨5,47,825,1840,2466937298,4,1⟩],
 [⟨6,47,891,1840,2714778561,1,1⟩],
 [⟨6,47,957,1840,2974909749,1,1⟩]]
theorem scan_fifth:scans fifth fifth0 fifth1=true :=Kq
def thirdBand0:List (List Window):=[
 [⟨1,16,33,600,232773295,4,1⟩,⟨17,85,640,3360,460364222,1,1⟩],
 [⟨2,85,99,3360,779817943,4,1⟩],
 [⟨2,85,165,3360,1023970770,1,1⟩],
 [⟨2,85,231,3360,1287293380,1,1⟩],
 [⟨3,85,297,3360,1573913058,1,1⟩],
 [⟨3,85,363,3360,1887149989,1,1⟩],
 [⟨3,85,429,3360,2229627816,1,1⟩],
 [⟨4,85,495,3360,2603377603,4,1⟩],
 [⟨4,85,561,3360,3009940124,4,1⟩],
 [⟨4,85,627,3360,3450460421,4,1⟩],
 [⟨5,85,693,3360,3925770001,4,1⟩],
 [⟨5,85,759,3360,4436455053,4,1⟩],
 [⟨5,85,825,3360,4982911218,4,1⟩],
 [⟨6,85,891,3360,5565386594,4,1⟩],
 [⟨6,85,957,3360,6184014999,4,1⟩],
 [⟨6,85,1023,3360,6838841463,5,1⟩],
 [⟨7,85,1089,3360,7529841671,5,1⟩],
 [⟨7,85,1155,3360,8256936762,5,1⟩],
 [⟨7,85,1221,3360,9020004581,5,1⟩],
 [⟨8,85,1287,3360,9818888273,5,1⟩],
 [⟨8,85,1353,3360,10653402838,5,1⟩],
 [⟨8,85,1419,3360,11523340167,6,1⟩],
 [⟨9,85,1485,3360,12428472915,6,1⟩],
 [⟨9,85,1551,3360,13368557495,6,1⟩],
 [⟨9,85,1617,3360,14343336405,6,1⟩],
 [⟨10,85,1683,3360,15352540030,7,1⟩],
 [⟨10,85,1749,3360,16395888065,7,1⟩],
 [⟨10,85,1815,3360,19974565405,6,1⟩],
 [⟨11,85,1881,3360,21224370330,6,1⟩],
 [⟨11,85,1947,3360,22511423197,7,1⟩],
 [⟨11,85,2013,3360,23835382637,7,1⟩],
 [⟨12,85,2079,3360,25195897888,7,1⟩],
 [⟨12,85,2145,3360,26592609379,8,1⟩],
 [⟨12,85,2211,3360,28025149192,8,1⟩],
 [⟨13,85,2277,3360,29493141435,9,1⟩]]
def thirdBand1:List (List Window):=[
 [⟨1,42,0,0,0,0,0⟩],
 [⟨2,42,0,0,0,0,0⟩],
 [⟨2,42,0,0,0,0,0⟩],
 [⟨2,42,0,0,0,0,0⟩],
 [⟨3,42,0,0,0,0,0⟩],
 [⟨3,42,0,0,0,0,0⟩],
 [⟨3,42,0,0,0,0,0⟩],
 [⟨4,42,0,0,0,0,0⟩],
 [⟨4,42,0,0,0,0,0⟩],
 [⟨4,42,0,0,0,0,0⟩],
 [⟨5,42,0,0,0,0,0⟩],
 [⟨5,42,759,1640,2028257425,1,1⟩],
 [⟨5,42,825,1640,2239370061,1,1⟩],
 [⟨6,42,891,1640,2460958638,1,1⟩],
 [⟨6,42,957,1640,2693077826,1,1⟩],
 [⟨6,42,1023,1640,2935731051,1,1⟩]]
theorem scan_thirdBand:scans thirdBand thirdBand0 thirdBand1=true :=Kq
def upperFourth0:List (List Window):=[
 [⟨1,29,33,1120,179511334,4,1⟩,⟨30,87,1160,3440,472398745,1,1⟩],
 [⟨2,87,99,3440,800122215,4,1⟩],
 [⟨2,87,165,3440,1050506586,1,1⟩],
 [⟨2,87,231,3440,1320479826,1,1⟩],
 [⟨3,87,297,3440,1614271381,1,1⟩],
 [⟨3,87,363,3440,1935287898,1,1⟩],
 [⟨3,87,429,3440,2286225321,1,1⟩],
 [⟨4,87,495,3440,2669174292,4,1⟩],
 [⟨4,87,561,3440,3085724067,4,1⟩],
 [⟨4,87,627,3440,3537058806,4,1⟩],
 [⟨5,87,693,3440,4024041418,4,1⟩],
 [⟨5,87,759,3440,4547283273,4,1⟩],
 [⟨5,87,825,3440,5107200244,4,1⟩],
 [⟨6,87,891,3440,5704056766,4,1⟩],
 [⟨6,87,957,3440,6337999956,4,1⟩],
 [⟨6,87,1023,3440,7009085780,5,1⟩],
 [⟨7,87,1089,3440,7717299033,5,1⟩],
 [⟨7,87,1155,3440,8462568552,5,1⟩],
 [⟨7,87,1221,3440,9244778800,5,1⟩],
 [⟨8,87,1287,3440,10063778707,5,1⟩],
 [⟨8,87,1353,3440,10919388429,6,1⟩],
 [⟨8,87,1419,3440,11811404537,6,1⟩],
 [⟨9,87,1485,3440,12739604013,6,1⟩],
 [⟨9,87,1551,3440,13703747343,6,1⟩],
 [⟨9,87,1617,3440,14703580913,7,1⟩],
 [⟨10,87,1683,3440,15738838884,7,1⟩],
 [⟨10,87,1749,3440,16809244652,7,1⟩],
 [⟨10,87,1815,3440,20479341658,6,1⟩],
 [⟨11,87,1881,3440,21761825992,7,1⟩],
 [⟨11,30,2025,2025,6807173156,21,7⟩,⟨31,87,1947,3440,14675379819,12,9⟩],
 [⟨11,20,2175,2175,6672231221,23,9⟩,⟨21,87,2013,3440,15574899076,24,9⟩],
 [⟨12,33,2329,2329,8353612753,27,8⟩,⟨34,87,2079,3440,16499574582,15,9⟩],
 [⟨12,29,2510,2510,8788234765,30,9⟩,⟨30,87,2145,3440,17449157078,25,10⟩],
 [⟨12,37,2720,2720,10313504489,35,8⟩,⟨38,87,2211,3440,18423393493,20,10⟩]]
def upperFourth1:List (List Window):=[
 [⟨1,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨5,43,0,0,0,0,0⟩],
 [⟨5,43,759,1680,2080406287,1,1⟩],
 [⟨5,43,825,1680,2296973444,1,1⟩],
 [⟨6,43,891,1680,2524326727,1,1⟩],
 [⟨6,43,957,1680,2762531518,1,1⟩],
 [⟨6,43,1023,1680,3011600964,1,1⟩]]
theorem scan_upperFourth:scans upperFourth upperFourth0 upperFourth1=true :=Kq
theorem complete:Complete:=by
 intro W hw
 have hi:=hw
 simp[trials] at hi
 rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact verify_trial projection_checked hw scan_primary
 · exact verify_trial projection_checked hw scan_backup
 · exact verify_trial projection_checked hw scan_corner
 · exact verify_trial projection_checked hw scan_sixth
 · exact verify_trial projection_checked hw scan_medium
 · exact verify_trial projection_checked hw scan_fifth
 · exact verify_trial projection_checked hw scan_thirdBand
 · exact verify_trial projection_checked hw scan_upperFourth
end Scalar7109.Tests
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Prism
open Finset MvPolynomial Aster71 Aster71.Contact Aster71.Bevel Koala73.Geometry.Halyard71
open Scalar7109.Discs
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z:ℕ}
variable{P:Biv k}{H:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
abbrev Col:=ℕ×ℕ×ℕ
def cols:Finset Col:={(0,0,0),(1,0,0),(2,0,0),(3,0,0),(4,0,0),
  (0,1,0),(1,1,0),(2,1,0),(0,0,1),(1,0,1),(0,2,0)}
def col(x:Shape):Col:=(x 1,x 2,x 3)
def g(j:Col):=j.1+j.2.1+j.2.2
def r(j:Col):=j.2.1+2*j.2.2
def cap(j:Col):=if g j≤2 then 10 else 8
variable{j:Col}{x:Shape}
theorem inside(hw:ord x≤4):col x∈cols:=by
 rw[ord_eq] at hw
 simp only[cols,col,mem_insert,mem_singleton,Prod.mk.injEq]
 omega
theorem stats(hj:j∈cols):r j≤4∧g j+r j≤4:=by
 have h₁:∀j∈cols,r j≤4∧g j+r j≤4:=by decide+kernel
 exact h₁ j hj
structure Box(H:Form k):Prop where
 tag:∀x∈H.support,col x∈cols
 len:∀x∈H.support,x.degree≤cap (col x)
theorem mk_box(hb:H.totalDegree≤10)(hu:Raw.index H=4)(hs:topSlope H≤12)
  (hh:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2):
  Box H:=by
 constructor
 · intro x hx
   have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   exact inside (hw.trans_eq hu)
 intro x hx
 have ht:x.degree ≤10:=(le_totalDegree hx).trans hb
 have he:Finsupp.weight slope x≤topSlope H:=Finset.le_sup (f:=Finsupp.weight slope) hx
 rw[slope_eq] at he
 specialize hh x hx
 unfold cap g col
 split<;>simp only at *<;>omega
def part(H:Form k)(j:Col):Biv k:=
 ∑x∈H.support with col x=j,Polynomial.monomial (x 0) (H.coeff x)
def tagVec(i:ℕ)(j:Col):=vec i j.1 j.2.1 j.2.2
theorem reconstruct(x:Shape):tagVec (x 0) (col x)=x:=by
 ext i
 fin_cases i<;>rfl
theorem part_coeff(i:ℕ)(H:Form k)(j:Col):
  (part H j).coeff i=H.coeff (tagVec i j):=by
 rw[part,Polynomial.finsetSum_coeff,sum_eq_single (tagVec i j)]
 · rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_pos (show tagVec i j 0=i from rfl)]
 · intro x hx hn
   rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg]
   intro hh
   apply hn
   conv=>lhs;rw[←reconstruct x]
   rw[hh,(mem_filter.mp hx).2]
 · intro hn
   have he:tagVec i j∉H.support:=fun h=>hn (mem_filter.mpr ⟨h,rfl⟩)
   rw[notMem_support_iff.mp he,map_zero,Polynomial.coeff_zero]
theorem tag_deg(i:ℕ)(j:Col):(tagVec i j).degree=i+g j:=by
 rw[deg_eq]
 change i+j.1+j.2.1+j.2.2=i+g j
 unfold g;omega
theorem part_size(hb:Box H)(j:Col):(part H j).natDegree≤cap j-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[part_coeff]
 by_contra hn
 have he:=hb.len _ (mem_support_iff.mpr hn)
 rw[tag_deg] at he
 change i+g j≤cap j at he
 omega
variable{B:ℕ}
theorem part_limit(hb:H.totalDegree=B)(j:Col):
  (part H j).natDegree≤B-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[part_coeff]
 by_contra hn
 have he:(tagVec i j).degree≤B:=(le_totalDegree (mem_support_iff.mpr hn)).trans_eq hb
 rw[tag_deg] at he
 omega
theorem part_top(ht:Raw.altitude 131071 H=131071*B+m)(j:Col):
  top (part H j) (131071*(B-g j)+m):=by
 intro i hi
 rw[part_coeff] at hi ⊢
 have h:=(Raw.altitude_iff.mp ht.le) _ (mem_support_iff.mpr hi)
 rw[tag_deg] at h
 clear * - h; omega
def base(j:Col):Shape:=vec j.1 j.2.1 j.2.2 0
def fac(k:Type)[Field k](j:Col):Polynomial k:=
 (-2:Polynomial k)^j.2.1*6^j.2.2
theorem at_part(x:Shape)(p:Polynomial k)(α β:k):
  tube α β (monomial x p) =
   Polynomial.aeval (cc (Polynomial.C β)+lead α) (Polynomial.monomial (x 0) p) *
   cc (fac k (col x))*monomial (base (col x)) 1:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,tube_C,map_prod]
 simp_rw [map_pow,tube_X]
 rw[Polynomial.aeval_monomial,algebraMap_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp only[Fin.prod_univ_succ,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_succ,
  fac,col,map_mul,map_pow,map_neg,map_ofNat,map_one]
 change cc p*((cc (Polynomial.C β)+lead α)^x 0*(xx 0^x 1 *
   ((-2*xx 1)^x 2*((6*xx 2)^x 3*1)))) =
  cc p*(cc (Polynomial.C β)+lead α)^x 0*((-2)^x 2*6^x 3) *
   (1*(xx 0^x 1*(xx 1^x 2*(xx 2^x 3*(xx 3^0*1)))))
 simp only[mul_pow,pow_zero];ring
def shifted(H:Form k)(β:k)(j:Col):=
 Polynomial.taylor (Polynomial.C β) (part H j)
theorem tube_sum(hb:Box H)(α β:k):
  tube α β H= ∑j∈cols,
   Polynomial.aeval (lead α) (shifted H β j)*cc (fac k j)*monomial (base j) 1:=by
 conv=>lhs;rw[H.as_sum,map_sum,←sum_fiberwise_of_maps_to hb.tag]
 refine sum_congr rfl fun j hj=> ?_
 rw[shifted,Polynomial.taylor_apply,Polynomial.aeval_comp,map_add,Polynomial.aeval_X,
  Polynomial.aeval_C,algebraMap_eq,add_comm,part,map_sum,sum_mul,sum_mul]
 refine sum_congr rfl fun x hx=> ?_
 rw[at_part,(mem_filter.mp hx).2]
set_option maxHeartbeats 260000
def shear(α:k):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Fin 4=>lineX α^i.val*xx i
theorem shear_X(α:k)(i:Fin 4):shear α (xx i)=lineX α^i.val*xx i:=aeval_X _ _
theorem shear_mono(α:k)(x:Shape)(p:Polynomial k):
  shear α (monomial x p)=monomial x (localX α^(ord x)*p):=by
 have he: ∑i:Fin 4,i.val*x i=ord x:=by rw[ord_eq];simp[Fin.sum_univ_succ];ring
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (shear α),shear_X,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,lineX,map_pow]
 ring
theorem shear_coeff(α:k)(F:Form k)(x:Shape):
  (shear α F).coeff x=localX α^(ord x)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [shear_mono,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
def wind(k:Type)[Field k]:Form k:=MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3
def face(k:Type)[Field k](j:Col)(i:ℕ):Form k:=
 monomial (base j) 1*wind k^i
theorem at_wind(α:k):lead α=lineX α*shear α (wind k):=by
 simp only[wind,lead,map_add,shear_X,Fin.val_zero,Fin.val_one,Fin.val_ofNat]
 change _=lineX α*(lineX α^0*xx 0+lineX α^1*xx 1+lineX α^2*xx 2+lineX α^3*xx 3)
 ring
theorem at_base(j:Col)(α:k):
  shear α (monomial (base j) 1)=lineX α^(r j)*monomial (base j) 1:=by
 have he:ord (base j)=r j:=by
  rw[ord_eq]
  change j.2.1+2*j.2.2+3*0=r j
  unfold r;omega
 rw[shear_mono,he,lineX,←map_pow,C_mul_monomial]
def input(H:Form k)(α β:k)(j:Col)(i:ℕ):Polynomial k:=
 (localX α)^(4+i-r j)*fac k j*(shifted H β j).coeff i
def tape(H:Form k)(α β:k)(j:Col):Form k:=
 ∑i∈range ((shifted H β j).natDegree+1),cc (input H α β j i)*face k j i
theorem rotate{a b c d e f g h:Form k}(he:a*d=g*h):
  a*b*c*(d*e*f)=g*(c*(h*f)*b*e):=by
 calc
  _=a*d*(b*c*e*f):=by ring
  _=_:=by rw[he];ring
theorem at_tape(hj:j∈cols)(H:Form k)(α β:k):
  shear α (tape H α β j)=lineX α^4 *
   (Polynomial.aeval (lead α) (shifted H β j)*cc (fac k j)*monomial (base j) 1):=by
 rw[tape,map_sum,Polynomial.aeval_eq_sum_range,sum_mul,sum_mul,mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[input,face,map_mul,algHom_C,algebraMap_eq,map_mul (shear α),at_base,map_pow (shear α),
  map_mul,map_mul,map_pow,Algebra.smul_def,algebraMap_eq,at_wind,mul_pow (lineX α) (shear α (wind k))]
 have hh:=(stats hj).1
 have he:lineX α^(4+i-r j)*lineX α^r j=lineX α^4*lineX α^i:=by
  rw[←pow_add,←pow_add,Nat.sub_add_cancel (by omega)]
 change lineX α^(4+i-r j)*cc (fac k j)*cc ((shifted H β j).coeff i) *
   (lineX α^r j*monomial (base j) 1*(shear α (wind k))^i)=_
 exact rotate he
theorem face_degree(k:Type)[Field k](j:Col)(i:ℕ):
  (face k j i).IsHomogeneous (g j+i):=by
 have h₀:(wind k).IsHomogeneous 1:=
  (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)
 have h₁:(monomial (base j) 1:Form k).IsHomogeneous (g j):=by
  apply isHomogeneous_monomial
  rw[deg_eq]
  change j.1+j.2.1+j.2.2+0=g j
  rfl
 exact h₁.mul (by simpa using h₀.pow i)
def sig(H:Form k)(α β:k)(n:ℕ)(j:Col):=
 if g j≤n then input H α β j (n-g j) else 0
theorem at_coeff(H:Form k)(α β:k)(j:Col)(hn:x.degree=n):
  (tape H α β j).coeff x=sig H α β n j*(face k j (n-g j)).coeff x:=by
 rw[tape,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_C_mul]
 by_cases he:g j≤n
 · rw[sig,if_pos he,sum_eq_single (n-g j)]
   · intro i hi hne
     rw[(face_degree k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]
   intro hi
   rw[mem_range] at hi
   rw[input,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:(shifted H β j).natDegree<n-g j),mul_zero,zero_mul]
 rw[sig,if_neg he,zero_mul]
 refine sum_eq_zero fun i hi=> ?_
 rw[(face_degree k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]
theorem read_row(hb:Box H)(hp:lineX α^m∣tube α β H)
  (hn:x.degree=n)(hw:q+ord x≤4+m):
  localX α^q∣ ∑j∈cols,sig H α β n j*(face k j (n-g j)).coeff x:=by
 have ht:shear α (∑j∈cols,tape H α β j)=lineX α^4*tube α β H:=by
  rw[tube_sum hb,map_sum,mul_sum]
  exact sum_congr rfl fun j hj=>at_tape hj H α β
 obtain⟨F,hF⟩:=hp
 rw[hF,←mul_assoc,←pow_add,lineX,←map_pow] at ht
 have he:=congrArg (fun G:Form k=>G.coeff x) ht
 simp only[shear_coeff,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,at_coeff H α β _ hn] at he
 have hh:=dvd_mul_of_dvd_left (pow_dvd_pow (localX α) hw) (F.coeff x)
 rw[←he,add_comm q,pow_add] at hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh
def ways(j:Col):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,a,b,c,d=>if j=(a,b,c)∧d=0 then 1 else 0
 | i+1,a,b,c,d=>
  (if a=0 then 0 else ways j i (a-1) b c d) +
  (if b=0 then 0 else ways j i a (b-1) c d) +
  (if c=0 then 0 else ways j i a b (c-1) d) +
  (if d=0 then 0 else ways j i a b c (d-1))
theorem way(k:Type)[Field k](j:Col)(i a b c d:ℕ):
  (face k j i).coeff (vec a b c d)=(ways j i a b c d:Polynomial k):=by
 induction i generalizing a b c d with
 | zero=>
  have hh:base j=vec a b c d↔j=(a,b,c)∧d=0:=by
   constructor
   · intro he
     have h₀:j.1=a:=congrArg (fun x:Shape=>x 0) he
     have h₁:j.2.1=b:=congrArg (fun x:Shape=>x 1) he
     have h₂:j.2.2=c:=congrArg (fun x:Shape=>x 2) he
     have h₃:0=d:=congrArg (fun x:Shape=>x 3) he
     rw[←h₀,←h₁,←h₂,←h₃]
     exact⟨rfl,rfl⟩
   rintro ⟨rfl,rfl⟩
   rfl
  simp only[face,pow_zero,mul_one,MvPolynomial.coeff_monomial,hh,ways]
  split<;>simp
 | succ i ih=>
  have ha:vec a b c d-Finsupp.single 0 1=vec (a-1) b c d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hb:vec a b c d-Finsupp.single 1 1=vec a (b-1) c d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hc:vec a b c d-Finsupp.single 2 1=vec a b (c-1) d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hd:vec a b c d-Finsupp.single 3 1=vec a b c (d-1):=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hh:face k j (i+1)=face k j i*(MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3):=by
   rw[face,face,pow_succ,←mul_assoc];rfl
  rw[hh,ways]
  simp only[mul_add,MvPolynomial.coeff_add,MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff,ha,hb,hc,hd,
   show vec a b c d 0=a from rfl,show vec a b c d 1=b from rfl,show vec a b c d 2=c from rfl,
   show vec a b c d 3=d from rfl,ih,ite_not,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero]
def num(n:ℕ)(x j:Col):=
 ways j (n-g j) (n-g x) x.1 x.2.1 x.2.2
abbrev Paper:=List (ℤ×Col)
def total(n:ℕ)(j:Col):Paper→ℤ
 | []=>0
 | (p,x)::L=>p*(num n x j:ℤ)+total n j L
def good(n m e:ℕ)(x:Col):=
 g x≤n∧n+e+g x+r x≤4+m
instance (n m e:ℕ) (x:Col):Decidable (good n m e x):=by unfold good;infer_instance
theorem one_line{x:Col}{e:ℕ}(hb:Box H)(hp:lineX α^m∣tube α β H)(hx:good n m e x):
  localX α^(n+e)∣ ∑j∈cols,(num n x j:Polynomial k)*sig H α β n j:=by
 have h₀:(tagVec (n-g x) x).degree=n:=by rw[tag_deg,Nat.sub_add_cancel hx.1]
 have h₁:n+e+ord (tagVec (n-g x) x)≤4+m:=by
  rw[ord_eq]
  change n+e+(x.1+2*x.2.1+3*x.2.2)≤4+m
  have hh:=hx.2
  unfold g r at hh
  omega
 have hh:=read_row hb hp h₀ h₁
 simp only[tagVec,way] at hh
 simp only[num,mul_comm _ (sig H α β n _)]
 exact hh
theorem many_lines{L:Paper}{e:ℕ}(hb:Box H)(hp:lineX α^m∣tube α β H)
  (hx:∀p∈L,good n m e p.2):
  localX α^(n+e)∣ ∑j∈cols,(total n j L:Polynomial k)*sig H α β n j:=by
 induction L with
 | nil=>simp[total]
 | cons p L ih=>
  rcases p with ⟨p,x⟩
  have h₀:good n m e x:=hx (p,x) (by simp)
  specialize ih (fun i hi=>hx i (List.mem_cons_of_mem _ hi))
  have h₁:=dvd_add (dvd_mul_of_dvd_right (one_line hb hp h₀) (p:Polynomial k)) ih
  simpa only[total,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,
   sum_add_distrib,←mul_sum] using h₁
variable{e:ℕ}{A:Finset Col}{L:Paper}
def live(A:Finset Col)(n e:ℕ)(j:Col):=
 g j≤n∧n≤cap j∧j∉A∧4<g j+r j+e
instance (A:Finset Col) (n e:ℕ) (j:Col):Decidable (live A n e j):=
 by unfold live;infer_instance
def ticket(A:Finset Col)(j:Col)(n m e u:ℕ)(L:Paper):=
 j∈cols∧g j≤n∧g j+r j=4∧(u=1∨u=2) ∧
  (∀p∈L,good n m e p.2)∧(∀x∈cols,live A n e x →
   total n x L=if x=j then (u:ℤ) else 0)
instance (A:Finset Col) (j:Col) (n m e u:ℕ) (L:Paper):Decidable (ticket A j n m e u L):=
 by unfold ticket;infer_instance
theorem skipped(hb:Box H)(ha:∀x∈A,part H x=0)
  (hc:j∈cols)(hj:¬live A n e j)(α β:k):localX α^(n+e)∣sig H α β n j:=by
 unfold sig
 split
 case isFalse=>exact dvd_zero _
 case isTrue h=>
  unfold input
  by_cases h₁:j∈A
  · rw[shifted,ha _ h₁,map_zero,Polynomial.coeff_zero,mul_zero]
    exact dvd_zero _
  by_cases h₂:cap j<n
  · have he:(shifted H β j).natDegree<n-g j:=by
     have hh:g j≤cap j:=by have:=(stats hc).2;unfold cap;split<;>omega
     rw[shifted,Polynomial.natDegree_taylor];have:=part_size hb j;omega
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
    exact dvd_zero _
  have hl:g j+r j+e≤4:=le_of_not_gt fun h₃=>hj ⟨h,by omega,h₁,h₃⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
theorem isolate(hb:Box H)(ha:∀x∈A,part H x=0)
  (hp:lineX α^m∣tube α β H)(ht:ticket A j n m e u L):
  localX α^(n+e)∣(u:Polynomial k)*sig H α β n j:=by
 obtain⟨hj,_,_,_,hx,hy⟩:=ht
 have hh:=many_lines hb hp hx
 have he:localX α^(n+e)∣ ∑x∈cols,
   (((total n x L:Polynomial k)-(if x=j then (u:Polynomial k) else 0))*sig H α β n x):=by
  refine Finset.dvd_sum fun x hx'=> ?_
  by_cases h:live A n e x
  · rw[hy x hx' h]
    split<;>simp
  exact dvd_mul_of_dvd_right (skipped hb ha hx' h _ _) _
 simp only[sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',if_pos hj] at he
 simpa only[sub_sub_cancel] using dvd_sub hh he
variable[CharP k 2130706433]
theorem small_unit(k:Type)[Field k][CharP k 2130706433](u:ℕ)(hu:0<u)(hs:u<2130706433):
  IsUnit (u:Polynomial k):=by
 have he:(u:k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 u).not.mpr (Nat.not_dvd_of_pos_of_lt hu hs)
 simpa only[map_natCast] using (isUnit_iff_ne_zero.mpr he).map (Polynomial.C:k →+* Polynomial k)
theorem extract(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  (ht:ticket A j n m e u L):
  localX α^e∣(shifted H β j).coeff (n-g j):=by
 have hh:=isolate hb ha hp ht
 obtain⟨hj,hg,hr,hu,_⟩:=ht
 have hv:IsUnit ((u:Polynomial k)*fac k j):=by
  refine(small_unit k u (by omega) (by omega)).mul ?_
  have h₀:IsUnit (2:Polynomial k):=by simpa using small_unit k 2 Dp Dp
  have h₁:IsUnit (6:Polynomial k):=by simpa using small_unit k 6 Dp Dp
  exact(h₀.neg.pow _).mul (h₁.pow _)
 rw[sig,if_pos hg,input,show 4+(n-g j)-r j=n by omega,pow_add,
  show ∀a b c d:Polynomial k,a*(b*c*d)=a*c*(b*d) by intros;ring] at hh
 have hm:=(hv.dvd_mul_left).mp hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hm
set_option maxHeartbeats 10000000
def tier(a b i m t:ℕ):=m≤2*t+i+a∧m≤t+i+b
theorem ticket_out(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  {b:ℕ}(ht:ticket A j n b e u L)
  (hn:(shifted H β j).coeff (n-g j)≠0):
  b≤m→e≤Polynomial.rootMultiplicity α ((shifted H β j).coeff (n-g j)):=
 fun hh=>(Polynomial.le_rootMultiplicity_iff hn).mpr (extract hb ha ((pow_dvd_pow _ hh).trans hp) ht)
theorem ticket_tail(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  {b:ℕ}(ht:ticket A j n b e u L)(he:5≤e)
  (hn:(shifted H β j).coeff (n-g j)≠0):
  b≤m→e+(m-b)≤Polynomial.rootMultiplicity α ((shifted H β j).coeff (n-g j)):=by
 intro hm
 have ht':ticket A j n m (e+(m-b)) u L:=by
  obtain⟨hc,hh,hr,hu,hg,ht⟩:=ht
  refine⟨hc,hh,hr,hu,?_,?_⟩
  · intro p hp'
    specialize hg p hp'
    unfold good at hg ⊢
    omega
  intro x hx hl
  apply ht x hx
  unfold live at hl ⊢
  exact⟨hl.1,hl.2.1,hl.2.2.1,by omega⟩
 exact ticket_out hb ha hp ht' hn le_rfl
theorem nv6K(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 0≠0):
  tier 0 2 0 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_tail (j:=(1,0,1)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(1,(0,1,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h1 h3 h5 h6 h7; omega
theorem nv6L(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 1≠0):
  tier 0 2 1 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(2,0,0)),(2,(0,1,0)),(-1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(2,(0,1,0)),(-2,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_tail (j:=(1,0,1)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h2 h4 h6 h7 h8; omega
theorem nv6M(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 2≠0):
  tier 0 2 2 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(3,(0,1,0)),(2,(2,0,0)),(-2,(0,0,1)),(-1,(3,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_tail (j:=(1,0,1)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h3 h5 h7 h8 h9; omega
theorem nv6N(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 3≠0):
  tier 0 2 3 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,0,0)),(4,(0,1,0)),(-2,(0,0,1)),(3,(2,0,0)),(-1,(3,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_tail (j:=(1,0,1)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h4 h6 h8 h9 h10; omega
theorem nv6O(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 4≠0):
  tier 0 2 4 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(4,(0,0,0)),(5,(0,1,0)),(-2,(0,0,1)),(4,(2,0,0)),(-1,(3,0,0)),(-6,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_tail (j:=(1,0,1)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h5 h7 h9 h10 h11; omega
theorem nv6P(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 5≠0):
  tier 0 2 5 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(10,(0,0,0)),(6,(0,1,0)),(-2,(0,0,1)),(5,(2,0,0)),(-1,(3,0,0)),(-10,(1,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_tail (j:=(1,0,1)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h6 h8 h10 h11 h12; omega
theorem nv6Q(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 6≠0):
  tier 0 2 6 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(20,(0,0,0)),(7,(0,1,0)),(-2,(0,0,1)),(6,(2,0,0)),(-1,(3,0,0)),(-15,(1,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_tail (j:=(1,0,1)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h7 h9 h11 h12 h13; omega
theorem nv6R(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 7≠0):
  tier 0 2 7 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(7,(1,0,0)),(8,(0,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(-35,(0,0,0)),(8,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(-28,(0,0,0)),(8,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_tail (j:=(1,0,1)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(8,(0,1,0)),(-8,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h8 h10 h12 h13 h14; omega
theorem nv6S(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 8≠0):
  tier 0 2 8 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(8,(1,0,0)),(9,(0,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(-44,(0,0,0)),(9,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(-36,(0,0,0)),(9,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_tail (j:=(1,0,1)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(9,(0,1,0)),(-9,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h9 h11 h13 h14 h15; omega
theorem all101(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (1,0,1)).coeff i≠0):
  tier 0 2 i m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff i)):=by
 have he:i≤8:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (1,0,1)).natDegree≤8 from part_size hb (1,0,1))
 interval_cases i
 · exact nv6K hb ha hp hn
 · exact nv6L hb ha hp hn
 · exact nv6M hb ha hp hn
 · exact nv6N hb ha hp hn
 · exact nv6O hb ha hp hn
 · exact nv6P hb ha hp hn
 · exact nv6Q hb ha hp hn
 · exact nv6R hb ha hp hn
 · exact nv6S hb ha hp hn
theorem nv6B(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 0≠0):
  tier 0 2 0 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_tail (j:=(0,2,0)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h1 h3 h5 h6 h7; omega
theorem nv6C(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 1≠0):
  tier 0 2 1 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_tail (j:=(0,2,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h2 h4 h6 h7 h8; omega
theorem nv6D(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 2≠0):
  tier 0 2 2 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_tail (j:=(0,2,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h3 h5 h7 h8 h9; omega
theorem nv6E(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 3≠0):
  tier 0 2 3 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-2,(1,0,0)),(2,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(3,(1,0,0)),(-2,(2,0,0)),(-2,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_tail (j:=(0,2,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h4 h6 h8 h9 h10; omega
theorem nv6F(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 4≠0):
  tier 0 2 4 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(5,(0,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-7,(0,0,0)),(6,(1,0,0)),(-1,(0,0,1)),(-3,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_tail (j:=(0,2,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h5 h7 h9 h10 h11; omega
theorem nv6G(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 5≠0):
  tier 0 2 5 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(9,(0,0,0)),(-4,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-16,(0,0,0)),(10,(1,0,0)),(-1,(0,0,1)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_tail (j:=(0,2,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h6 h8 h10 h11 h12; omega
theorem nv6H(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 6≠0):
  tier 0 2 6 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(14,(0,0,0)),(-5,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-30,(0,0,0)),(15,(1,0,0)),(-1,(0,0,1)),(-5,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_tail (j:=(0,2,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h7 h9 h11 h12 h13; omega
theorem nv6I(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 7≠0):
  tier 0 2 7 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-7,(1,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_tail (j:=(0,2,0)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h8 h10 h12 h13 h14; omega
theorem nv6J(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 8≠0):
  tier 0 2 8 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-8,(1,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_tail (j:=(0,2,0)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h9 h11 h13 h14 h15; omega
theorem all020(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (0,2,0)).coeff i≠0):
  tier 0 2 i m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff i)):=by
 have he:i≤8:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (0,2,0)).natDegree≤8 from part_size hb (0,2,0))
 interval_cases i
 · exact nv6B hb ha hp hn
 · exact nv6C hb ha hp hn
 · exact nv6D hb ha hp hn
 · exact nv6E hb ha hp hn
 · exact nv6F hb ha hp hn
 · exact nv6G hb ha hp hn
 · exact nv6H hb ha hp hn
 · exact nv6I hb ha hp hn
 · exact nv6J hb ha hp hn
theorem nv6T(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 0≠0):
  tier 1 3 0 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(1,(1,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(3,0,0)),(-2,(0,1,0)),(1,(1,0,0)),(1,(0,0,1)),(1,(1,1,0)),(-2,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_tail (j:=(2,1,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(1,(1,0,0)),(-1,(0,1,0)),(-2,(2,0,0)),(1,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h2 h4 h6 h7 h8; omega
theorem nv6U(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 1≠0):
  tier 1 3 1 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(2,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-6,(0,1,0)),(3,(1,0,0)),(3,(0,0,1)),(2,(1,1,0)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_tail (j:=(2,1,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h3 h5 h7 h8 h9; omega
theorem nv6V(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 2≠0):
  tier 1 3 2 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-1,(0,0,0)),(3,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-1,(0,0,0)),(6,(1,0,0)),(-8,(0,1,0)),(-5,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_tail (j:=(2,1,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h4 h6 h8 h9 h10; omega
theorem nv6W(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 3≠0):
  tier 1 3 3 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-3,(0,0,0)),(4,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-4,(0,0,0)),(10,(1,0,0)),(-10,(0,1,0)),(-6,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_tail (j:=(2,1,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h5 h7 h9 h10 h11; omega
theorem nv6X(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 4≠0):
  tier 1 3 4 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-6,(0,0,0)),(5,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-10,(0,0,0)),(15,(1,0,0)),(-12,(0,1,0)),(-7,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_tail (j:=(2,1,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h6 h8 h10 h11 h12; omega
theorem nv6Y(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 5≠0):
  tier 1 3 5 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-10,(0,0,0)),(6,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-20,(0,0,0)),(21,(1,0,0)),(-14,(0,1,0)),(-8,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_tail (j:=(2,1,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h7 h9 h11 h12 h13; omega
theorem all210(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (2,1,0)).coeff i≠0):
  tier 1 3 i m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff i)):=by
 have he:i≤5:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (2,1,0)).natDegree≤5 from part_size hb (2,1,0))
 interval_cases i
 · exact nv6T hb ha hp hn
 · exact nv6U hb ha hp hn
 · exact nv6V hb ha hp hn
 · exact nv6W hb ha hp hn
 · exact nv6X hb ha hp hn
 · exact nv6Y hb ha hp hn
theorem nv6Z(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 0≠0):
  tier 1 4 0 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=4) (e:=2) (u:=2) (L:=[(-2,(1,0,0)),(2,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=6) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(1,(0,0,0)),(-3,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(1,(0,0,0)),(-3,(1,0,0)),(3,(0,1,0)),(3,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_tail (j:=(4,0,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(1,(0,0,0)),(-1,(1,0,0)),(1,(2,0,0)),(-1,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h2 h4 h6 h8 h9; omega
theorem nv60(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 1≠0):
  tier 1 4 1 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=5) (e:=2) (u:=2) (L:=[(-3,(1,0,0)),(5,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=7) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(3,(0,0,0)),(-4,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(4,(0,0,0)),(-6,(1,0,0)),(4,(0,1,0)),(4,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_tail (j:=(4,0,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(5,(0,0,0)),(-4,(1,0,0)),(3,(2,0,0)),(-2,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h3 h5 h7 h9 h10; omega
theorem nv61(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 2≠0):
  tier 1 4 2 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=6) (e:=2) (u:=2) (L:=[(-4,(1,0,0)),(9,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(6,(0,0,0)),(-5,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(10,(0,0,0)),(-10,(1,0,0)),(5,(0,1,0)),(5,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_tail (j:=(4,0,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(15,(0,0,0)),(-10,(1,0,0)),(6,(2,0,0)),(-3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h4 h6 h8 h10 h11; omega
theorem nv62(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 3≠0):
  tier 1 4 3 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=7) (e:=2) (u:=2) (L:=[(-5,(1,0,0)),(14,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=9) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(10,(0,0,0)),(-6,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(20,(0,0,0)),(-15,(1,0,0)),(6,(0,1,0)),(6,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_tail (j:=(4,0,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(35,(0,0,0)),(-20,(1,0,0)),(10,(2,0,0)),(-4,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h5 h7 h9 h11 h12; omega
theorem nv63(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 4≠0):
  tier 1 4 4 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=8) (e:=2) (u:=2) (L:=[(-6,(1,0,0)),(20,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=10) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(15,(0,0,0)),(-7,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(35,(0,0,0)),(-21,(1,0,0)),(7,(0,1,0)),(7,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_tail (j:=(4,0,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(70,(0,0,0)),(-35,(1,0,0)),(15,(2,0,0)),(-5,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 clear * - h6 h8 h10 h12 h13; omega
theorem all400(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (4,0,0)).coeff i≠0):
  tier 1 4 i m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff i)):=by
 have he:i≤4:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (4,0,0)).natDegree≤4 from part_size hb (4,0,0))
 interval_cases i
 · exact nv6Z hb ha hp hn
 · exact nv60 hb ha hp hn
 · exact nv61 hb ha hp hn
 · exact nv62 hb ha hp hn
 · exact nv63 hb ha hp hn
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Aster71.Family}{ρ:K →+* k}
theorem notes_of(ρ:K →+* k)(hd:Scalar7109.Contact.Fits fam 131071)
  (F:Biv k)(hf:F≠0)(hb:0<F.natDegree)(hu:F.natDegree≤8):
  Notes (Scalar7109.Contact.grid ρ) (Scalar7109.Contact.word ρ fam) F:=by
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp fam.many
 have hex:∃z∈fam.labels,tr F ((fam.g z).map ρ)≠0:=by
  by_contra! hh
  have h:=(hh x hx).trans (hh y hy).symm
  unfold tr at h
  have ht:F.natDegree<2130706433:=by omega
  have h₀:=(small_unit k F.natDegree hb ht).ne_zero
  have h₁:=mul_ne_zero h₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)
  exact hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective
   (mul_left_cancel₀ h₁ (add_left_cancel h))))
 obtain⟨z,hz,hn⟩:=hex
 refine⟨(fam.g z).map ρ,(Polynomial.natDegree_map_le ..).trans (hd z hz),hn,?_⟩
 obtain⟨s,hs,hh⟩:=Scalar7109.Contact.chosen ρ fam hz
 rw[←hs]
 calc
  _= ∑i∈s,(1:ℕ):=by simp
  _≤ ∑i∈s,if ((fam.g z).map ρ).eval (Scalar7109.Contact.grid ρ i) =
    Scalar7109.Contact.word ρ fam i then 1 else 0:=by
     exact sum_le_sum fun i hi=>by rw[if_pos (hh i hi)]
  _≤_:=sum_le_sum_of_subset (subset_univ _)
theorem land{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hp:P≠0)(hc:Fintype.card ι=262144)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    tier a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*(∑i,μ i)≤(∑i,effort (pin i) (msg i) P)+262144*(81*a+79*b):=by
 have hl (t:ι):160*μ t≤effort (pin t) (msg t) P+(81*a+79*b):=by
  obtain⟨i,hi,he⟩:=attained hp (pin t) (msg t) 2
  obtain⟨j,hj,hf⟩:=attained hp (pin t) (msg t) 1
  have h₁:=(ht t i hi).1
  have h₂:=(ht t j hj).2
  unfold effort
  clear * - he hf h₁ h₂; omega
 have h:=sum_le_sum (s:=univ) fun i _=>hl i
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h
 omega
theorem any_part(hu:Raw.index H=4)(hb:Box H):
  part H (1,0,1)≠0∨part H (0,2,0)≠0∨part H (2,1,0)≠0∨part H (4,0,0)≠0:=by
 have hn:H≠0:=by intro he;rw[he,Raw.index,weightedTotalDegree] at hu;simp at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
 have hw:ord x=4:=he.symm.trans hu
 have hv:part H (col x)≠0:=by
  intro hz
  have hh:=part_coeff (x 0) H (col x)
  rw[hz,Polynomial.coeff_zero,reconstruct] at hh
  exact mem_support_iff.mp hx hh.symm
 have hc:col x=(1,0,1)∨col x=(0,2,0)∨col x=(2,1,0)∨col x=(4,0,0):=by
  have h₀:=hb.tag x hx
  rw[ord_eq] at hw
  simp only[cols,col,mem_insert,mem_singleton,Prod.mk.injEq] at h₀ ⊢
  clear * - hw; omega
 rcases hc with h|h|h|h
 · exact Or.inl (h ▸ hv)
 · exact Or.inr (Or.inl (h ▸ hv))
 · exact Or.inr (Or.inr (Or.inl (h ▸ hv)))
 · exact Or.inr (Or.inr (Or.inr (h ▸ hv)))
variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP E 2130706433]
include E in
theorem from_part{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤d)(hd:d≤8)(hw:top P (w+m))
  (hs:262144*(81*a+79*b)+2799089*d+241*w≤Four.need B)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→Notes pin msg F)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    tier a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*(∑i,μ i)≤Four.need B+241*m:=by
 have hl:=land hp hc ht
 have hx:=effort_bound E hi hc hp (hu.trans hd) hn
 have hw':=Discs.weight_le.mpr hw
 clear * - hu hs hl hx hw'; omega
include E in
theorem allowance(ρ:K →+* k)(hd:Scalar7109.Contact.Fits fam 131071)
  (hb:Box H)(hu:Raw.index H=4)(hB:H.totalDegree=B)(hr:B≤10)
  (ht:Raw.altitude 131071 H=131071*B+m)
  (μ:I→ℕ)(hp:∀i,Aster71.Contact.Precision (Scalar7109.Contact.grid ρ i)
    (Scalar7109.Contact.word ρ fam i) H (μ i)):
  160*(∑i,μ i)≤Four.need B+241*m:=by
 have hi:=Scalar7109.Contact.grid_inj ρ
 have hc:=IRSProfile.card_index
 have he:∀x∈(∅ : Finset Col),part H x=0:=by simp
 by_cases h0:part H (1,0,1)≠0
 · exact from_part E (a:=0) (b:=2) (B:=B) (m:=m) (d:=B-2) (w:=131071*(B-2)) (μ:=μ)
    hi hc h0 (part_limit hB (1,0,1)) (by omega) (part_top ht (1,0,1))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all101 hb he (hp i).divides)
 by_cases h1:part H (0,2,0)≠0
 · exact from_part E (a:=0) (b:=2) (B:=B) (m:=m) (d:=B-2) (w:=131071*(B-2)) (μ:=μ)
    hi hc h1 (part_limit hB (0,2,0)) (by omega) (part_top ht (0,2,0))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all020 hb he (hp i).divides)
 by_cases h2:part H (2,1,0)≠0
 · have ha2:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0:=by
    simp only[mem_insert,mem_singleton]
    rintro x (rfl|rfl)
    · exact not_not.mp h0
    · exact not_not.mp h1
   exact from_part E (a:=1) (b:=3) (B:=B) (m:=m) (d:=min (B-3) 5) (w:=131071*(B-3)) (μ:=μ)
    hi hc h2 (le_min (part_limit hB (2,1,0)) (part_size hb (2,1,0))) (by omega) (part_top ht (2,1,0))
    (by unfold Four.need;clear * -; omega) (notes_of ρ hd) (fun i=>all210 hb ha2 (hp i).divides)
 have h3:part H (4,0,0)≠0:=(((any_part hu hb).resolve_left h0).resolve_left h1).resolve_left h2
 have ha3:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
  · exact not_not.mp h2
 exact from_part E (a:=1) (b:=4) (B:=B) (m:=m) (d:=min (B-4) 4) (w:=131071*(B-4)) (μ:=μ)
  hi hc h3 (le_min (part_limit hB (4,0,0)) (part_size hb (4,0,0))) (by omega) (part_top ht (4,0,0))
  (by unfold Four.need;clear * -; omega) (notes_of ρ hd) (fun i=>all400 hb ha3 (hp i).divides)
end Scalar7109.Prism
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71
noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
section
def OnLine(p q a b c:ℕ):=(p+q)*b=p*a+q*c
def BelowLine(p q a b c:ℕ):=(p+q)*b≤p*a+q*c
theorem weights(hl:a≤b)(hh:b≤c):∃p q,0<p+q∧OnLine p q a b c:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hl
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hh
 by_cases hz:0<t+s
 · exact⟨t,s,hz,by unfold OnLine;ring⟩
 exact⟨1,0,by decide,by unfold OnLine;simp;omega⟩
theorem OnLine.below(h:OnLine p q a b c):BelowLine p q a b c:=h.le
theorem OnLine.fixed(p q u:ℕ):OnLine p q u u u:=Nat.add_mul _ _ _
theorem OnLine.add(h:OnLine p q a b c)(k:OnLine p q i j l):
  OnLine p q (a+i) (b+j) (c+l):=by
 unfold OnLine at *
 rw[Nat.mul_add,h,k]
 ring
theorem OnLine.scale(h:OnLine p q a b c)(v:ℕ):
  OnLine p q (v*a) (v*b) (v*c):=by
 unfold OnLine at *
 rw[mul_left_comm,h]
 ring
theorem OnLine.sub(h:OnLine p q a b c)(k:OnLine p q i j l)
  (ha:i≤a)(hb:j≤b)(hc:l≤c):
  OnLine p q (a-i) (b-j) (c-l):=by
 unfold OnLine at *
 have hp:=Nat.mul_le_mul_left p ha
 have hq:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 clear * - hp hq; omega
theorem OnLine.cut(h:OnLine p q a b c)(k:OnLine p q i j l):
  BelowLine p q (a-i) (b-j) (c-l):=by
 unfold BelowLine
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega
theorem BelowLine.add(h:BelowLine p q a b c)(k:BelowLine p q i j l):
  BelowLine p q (a+i) (b+j) (c+l):=by
 unfold BelowLine at *
 rw[Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
 omega
theorem BelowLine.strict(h:BelowLine p q a b c)(k:OnLine p q i j l)
  (hp:0<p+q)(ha:a< i)(hc:c<l):b<j:=by
 have h₁:=Nat.mul_le_mul_left p ha
 have h₂:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_succ] at h₁ h₂
 refine Nat.lt_of_mul_lt_mul_left (show(p+q)*b<(p+q)*j from ?_)
 unfold OnLine at k
 unfold BelowLine at h
 omega
end
section
variable{L D P Q:ℕ}
theorem OnLine.right(h:OnLine p q a b c)(d:ℕ):
  OnLine p q (a*d) (b*d) (c*d):=by simpa only[mul_comm d] using h.scale d
theorem OnLine.columns(h:OnLine p q i j l)(a w d:ℕ):
  BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
   (Contact.columns a w w d l):=by
 simp only[Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>h.cut (OnLine.fixed p q (d*x.degree))
def allowed(d L m e:ℕ):=
 d≤178295∧e*(L+178295-d)+L≤m*178295
theorem allowed.mono(h:allowed d L m e)(hi:i≤L):allowed d i m e:=by
 exact⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
  (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩
theorem allowed.fee(h:allowed d L m e):e*(L+178295-d)≤m*178295:=
 (Nat.le_add_right _ _).trans h.2
theorem allowed.limit(h:allowed d L m e):L≤Contact.limitAt d L m e:=by
 have:=h.2
 unfold Contact.limitAt
 omega
theorem OnLine.limits(h:OnLine p q i j l)(g:OnLine p q a b c)
  (hi:allowed a i m e)(hj:allowed b j m e)(hl:allowed c l m e):
  OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e):=by
 have he:=(h.add (OnLine.fixed p q 178295)).sub g (hi.1.trans (Nat.le_add_left _ _))
  (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
 exact(OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee
def relaxed(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w<n*sizeBox a w
theorem relaxed.sound{δ:ℕ}(h:relaxed d L b u a w m e δ):
  Contact.Gain d L b u a w m e δ:=
 Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))
theorem interpolate{δ:ℕ}(h₁:relaxed d i b u a w m e δ)
  (h₂:relaxed d l b u a w m e δ)(h₃:allowed d l m e)(hi:i≤j)(hl:j≤l):
  Contact.Gain d j b u a w m e δ:=by
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hr:=(((OnLine.fixed p q (262144*δ)).below.add
  (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
 exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)
end
section
variable{δ L:ℕ}
def endTest(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧d*(w-u)≤n-L ∧
  262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w<n*massFast a w)
theorem end_sound(h:endTest d L b u a w m e δ=true):relaxed d L b u a w m e δ:=by
 simp only[endTest,decide_eq_true_eq] at h
 obtain⟨hd,ha,ht,hw,he⟩:=h
 unfold relaxed
 dsimp only
 rw[columns_fast hd ht hw,deg_fast ha,mass_fast ha]
 exact he
structure Step where
 total:ℕ
 width:ℕ
 depth:ℕ
 step:ℕ
 high:ℕ
 toll:ℕ
def Step.passes(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178295∧e*(j+178295-d)+j≤ m*178295∧Tests.Below b u (a+b) (w+u) n) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ
def usable(d b u n L:ℕ):=
 ∃a w m e δ,Contact.Meter b u a w m e δ∧Contact.Gain d L b u a w m e δ ∧
  Tests.Below b u (a+b) (w+u) n
theorem Step.sound{x:Step}(h:x.passes d b u n i=true)(hi:i≤L)(hl:L≤x.high):
  usable d b u n L:=by
 simp only[passes,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩:=h
 exact⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩
def schedule(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178295< i)
 | i,x::xs=>x.passes d b u n i && schedule d b u n (x.high+1) xs
theorem schedule_sound{xs:List Step}(h:schedule d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178295):usable d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[schedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)
def gridTest(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (96+b) (40+u) n) && schedule d b u n (d*b) xs
theorem grid_sound{xs:List Step}(h:gridTest d b u n xs=true):
  Contact.GridCertificate d b u n:=by
 rw[gridTest,Bool.and_eq_true] at h
 exact⟨of_decide_eq_true h.1,fun _ hi hl=>schedule_sound h.2 hi hl⟩
end
end Scalar7109.Biv
end
namespace Scalar7109.Biv
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB48{j:ℕ}(hi:1490001≤j)(hl:j≤2674425):
  usable 131071 11 4 6500000000000000 j:=
 schedule_sound (xs:=[
  ⟨8243,3815,7913,213,1507401,100192766986848⟩,
  ⟨9403,4433,9094,246,1533502,178324271284357⟩,
  ⟨9872,4723,9622,261,1572653,226356687312788⟩,
  ⟨8756,4335,8528,222,1631379,154023654222230⟩,
  ⟨9253,4681,9172,239,1719468,207614318856902⟩,
  ⟨7401,4231,7605,203,1851601,115791447586862⟩,
  ⟨6058,3779,6374,163,2049800,67060901049905⟩,
  ⟨6632,4505,7150,169,2347098,127205845317196⟩,
  ⟨6687,4860,7472,167,2674425,167897874087121⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal5:Contact.GridCertificate 131071 5 5 6500000000000000:=
 grid_sound (xs:=[
  ⟨8324,3017,7041,186,835354,56877307577588⟩,
  ⟨6593,2413,5610,145,899425,23233018141240⟩,
  ⟨8012,2993,6878,175,971504,53886706044826⟩,
  ⟨11131,4124,9617,242,1017116,201114129137903⟩,
  ⟨10304,3888,8917,219,1055600,154788531757282⟩,
  ⟨11883,4273,10277,242,1098894,253288332555437⟩,
  ⟨10602,4304,9381,239,1147599,205940127592135⟩,
  ⟨6416,2543,5701,142,1202391,26854377685143⟩,
  ⟨10169,3924,8993,211,1248621,163314186735542⟩,
  ⟨10457,4459,9446,235,1300629,225940144443025⟩,
  ⟨10908,4526,9901,241,1359138,258544871538531⟩,
  ⟨10292,4316,9428,230,1408504,212887862275735⟩,
  ⟨9377,3830,8536,196,1464040,141409556665268⟩,
  ⟨9990,4113,9186,211,1526518,188773190680081⟩,
  ⟨8167,3624,7672,183,1596805,100273477143543⟩,
  ⟨9084,4340,8624,204,1675877,182581084458791⟩,
  ⟨9025,4491,8734,210,1756181,198529414856631⟩,
  ⟨7962,4970,6537,66,1782950,192007472169878⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal6:Contact.GridCertificate 131071 6 5 6500000000000000:=
 grid_sound (xs:=[
  ⟨7752,2892,6682,173,966425,47266536058813⟩,
  ⟨9799,3649,8514,214,1051854,123468911379653⟩,
  ⟨7274,2767,6353,155,1123934,39895375066167⟩,
  ⟨8847,3471,7832,194,1184751,94692318690939⟩,
  ⟨7237,2853,6455,159,1236064,43562159976699⟩,
  ⟨5669,2222,5051,119,1293790,16484858088933⟩,
  ⟨8199,3483,7463,184,1358731,86435270940089⟩,
  ⟨9251,3822,8458,204,1413524,135145970667607⟩,
  ⟨9646,3792,8746,196,1475165,147211295048197⟩,
  ⟨9229,3885,8533,198,1544510,144624812931049⟩,
  ⟨7510,3256,6970,157,1622522,68825886203247⟩,
  ⟨8268,3462,7731,170,1710285,96751826709970⟩,
  ⟨7321,3478,6980,156,1809018,79266003378819⟩,
  ⟨5316,2924,5286,125,1957117,31128353714000⟩,
  ⟨5520,3726,4549,43,1961245,55382910241027⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB5a:Contact.GridCertificate 131071 12 4 6500000000000000:=
 grid_sound (xs:=[
  ⟨8769,4300,8620,222,1707851,155574359326734⟩,
  ⟨7709,4197,7922,207,1910351,124827083641355⟩,
  ⟨6906,4357,7257,175,2214101,120705418955066⟩,
  ⟨6184,4303,6764,149,2669726,109421426035578⟩,
  ⟨5037,3745,5548,113,2852720,59560514959270⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal7:Contact.GridCertificate 131071 7 5 6500000000000000:=
 grid_sound (xs:=[
  ⟨7145,2701,6261,157,1097496,36592703754748⟩,
  ⟨5787,2214,5101,124,1182925,16495116278269⟩,
  ⟨6410,2503,5714,140,1236985,26348963079705⟩,
  ⟨5992,2331,5337,125,1297802,20312868191891⟩,
  ⟨7737,3056,6975,164,1366220,59515128539100⟩,
  ⟨7898,3249,7222,173,1423947,71448469431301⟩,
  ⟨7942,3304,7270,168,1488889,76112082351557⟩,
  ⟨7348,3135,6821,159,1561948,60047274532593⟩,
  ⟨7541,3280,7022,158,1644139,70934975509211⟩,
  ⟨7117,3312,6782,157,1736603,66499800354874⟩,
  ⟨6873,3322,6595,148,1840625,64446230582005⟩,
  ⟨6197,3230,6117,141,1957649,51627500440684⟩,
  ⟨5809,3550,5913,137,2133185,58254786326676⟩,
  ⟨4691,3257,3897,36,2139540,32517315124271⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal2:Contact.GridCertificate 131071 2 5 6500000000000000:=
 grid_sound (xs:=[
  ⟨8249,2849,6654,191,502141,44511890146847⟩,
  ⟨7821,2706,6349,172,587570,37010043623521⟩,
  ⟨8946,3223,7377,205,659650,70011052269566⟩,
  ⟨7887,2801,6520,171,720467,42099307306818⟩,
  ⟨12561,4568,10499,279,771780,288450320006589⟩,
  ⟨13396,4661,11216,286,815074,349752577481481⟩,
  ⟨13534,4792,11418,294,851602,381342885119821⟩,
  ⟨11370,4202,9639,246,892696,208315282242700⟩,
  ⟨12670,4691,10802,275,927368,326453268322545⟩,
  ⟨11624,4426,10002,259,966374,247049824553834⟩,
  ⟨12070,4686,10457,274,991056,300886595063315⟩,
  ⟨7317,2762,6339,162,1018823,38899423071452⟩,
  ⟨9835,3781,8521,212,1050060,132774045186971⟩,
  ⟨11585,4460,10088,250,1085201,259369858872556⟩,
  ⟨11728,4890,10373,271,1114850,320831360060864⟩,
  ⟨8363,3433,7416,191,1148204,81419842979511⟩,
  ⟨10566,4022,9322,227,1185727,181661091171617⟩,
  ⟨9703,3889,8528,199,1217386,144179588795702⟩,
  ⟨10325,4443,8424,114,1248065,214078510986185⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal3:Contact.GridCertificate 131071 3 5 6500000000000000:=
 grid_sound (xs:=[
  ⟨7428,2608,6109,170,633212,31638615709480⟩,
  ⟨8096,2860,6725,182,718641,46409737847103⟩,
  ⟨12830,4489,10707,275,790721,294583293428363⟩,
  ⟨10304,3852,8728,235,836333,140816947989808⟩,
  ⟨11204,4105,9524,251,874817,192458215937587⟩,
  ⟨12025,4438,10232,260,918111,262401007258311⟩,
  ⟨11580,4355,9947,255,966816,237749949043849⟩,
  ⟨9739,3706,8431,217,1007910,123439734835542⟩,
  ⟨10464,3995,9111,234,1042582,167673169973869⟩,
  ⟨10202,4039,8909,225,1081588,164323002951148⟩,
  ⟨8451,3528,7471,195,1114498,86670384981176⟩,
  ⟨8851,3679,7865,204,1151521,104783897981037⟩,
  ⟨6962,2686,6157,151,1193171,35217343409573⟩,
  ⟨6628,2525,5834,136,1228313,28545311701265⟩,
  ⟨10918,4117,9654,223,1267847,208709400875229⟩,
  ⟨10993,4859,9994,255,1301203,296291232382369⟩,
  ⟨11546,4961,10530,263,1351237,346663610984809⟩,
  ⟨9524,4126,8755,219,1393453,165573691201069⟩,
  ⟨7754,3632,6359,79,1426360,85655568740951⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal4:Contact.GridCertificate 131071 4 5 6500000000000000:=
 grid_sound (xs:=[
  ⟨8127,2935,6821,186,764283,50051034481082⟩,
  ⟨8871,3207,7496,196,849712,73050493912901⟩,
  ⟨6119,2201,5176,129,903772,16673064411906⟩,
  ⟨8587,3155,7349,185,964589,68726120027387⟩,
  ⟨9603,3638,8317,213,1015902,116041218483698⟩,
  ⟨10551,4024,9171,232,1048372,173355743378917⟩,
  ⟨11715,4393,10166,247,1084900,258043587465988⟩,
  ⟨9423,3751,8289,209,1125994,122775730908341⟩,
  ⟨10142,4112,9007,229,1172224,173458225844669⟩,
  ⟨5061,1961,4489,110,1211230,9981722636601⟩,
  ⟨5686,2342,5074,124,1255111,18149234827660⟩,
  ⟨9967,4314,9030,227,1304476,192200118395729⟩,
  ⟨11740,4666,10575,251,1346127,317429161881975⟩,
  ⟨10706,4621,9832,245,1392984,262497987637146⟩,
  ⟨11027,4924,10144,246,1445697,321237781497197⟩,
  ⟨9881,4183,9097,213,1504998,189692592642865⟩,
  ⟨6254,2746,5843,139,1571711,33436654581880⟩,
  ⟨7723,4141,6295,66,1604655,117458993017501⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB49:Contact.GridCertificate 131071 11 3 6500000000000000:=
 grid_sound (xs:=[
  ⟨26132,14805,26477,838,1498732,14001635467985055⟩,
  ⟨14694,8622,15195,480,1584160,1569468709093179⟩,
  ⟨23933,14942,24928,743,1712302,13323244220997404⟩,
  ⟨16583,10991,18017,532,1904515,3795360161423173⟩,
  ⟨30704,21669,33833,896,2192834,56688632035006455⟩,
  ⟨14347,10773,16373,408,2496130,3435004910289257⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB5b:Contact.GridCertificate 131071 12 3 6500000000000000:=
 grid_sound (xs:=[
  ⟨8258,5131,8743,256,1812851,195380552460206⟩,
  ⟨7231,5005,8071,221,2172851,167471533780279⟩,
  ⟨4968,3726,5760,141,2674425,51483647285338⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB5d:Contact.GridCertificate 131071 13 3 6500000000000000:=
 grid_sound (xs:=[
  ⟨7004,4458,7585,218,1943922,112829039695236⟩,
  ⟨23017,16091,25601,658,2303922,18364317070217102⟩,
  ⟨15238,11659,17873,411,2843922,5116089487942571⟩,
  ⟨6290,4706,5216,36,2852720,138722602183088⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB5e:Contact.GridCertificate 131071 14 3 6500000000000000:=
 grid_sound (xs:=[
  ⟨6057,3908,6549,176,2074993,68173377212774⟩,
  ⟨7299,5107,8084,195,2434993,194266165523103⟩,
  ⟨18126,13834,21112,459,2974993,10560898580282387⟩,
  ⟨12008,8984,10250,82,3031015,1941383971079279⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB5f:Contact.GridCertificate 131071 15 3 6500000000000000:=
 grid_sound (xs:=[
  ⟨11693,7640,12629,319,2206064,1019401300399638⟩,
  ⟨16887,11924,19028,451,2566064,5954976578898604⟩,
  ⟨8230,6274,9523,196,3106064,463891146349194⟩,
  ⟨20601,15427,19115,217,3209310,17742294447505133⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB5g:Contact.GridCertificate 131071 16 3 6500000000000000:=
 grid_sound (xs:=[
  ⟨11185,7392,12062,287,2337135,915241263994162⟩,
  ⟨17123,12045,19210,430,2697135,6489569585689161⟩,
  ⟨8405,6405,9851,199,3237135,524942703653532⟩,
  ⟨17775,13386,20106,365,3387605,10501090485294713⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB5c:Contact.GridCertificate 131071 13 4 6500000000000000:=
 grid_sound (xs:=[
  ⟨6691,3580,6908,178,1943922,69570223257419⟩,
  ⟨6044,3817,6426,153,2303922,73267894427696⟩,
  ⟨5809,4087,6507,141,2843922,92259075149083⟩,
  ⟨5395,3991,5959,115,3031015,81407935630229⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal8:Contact.GridCertificate 131071 8 5 6500000000000000:=
 grid_sound (xs:=[
  ⟨6059,2340,5386,131,1228567,20536363366260⟩,
  ⟨6439,2570,5768,137,1313996,28647049774921⟩,
  ⟨6078,2454,5528,131,1410103,24012287891761⟩,
  ⟨6953,2870,6356,146,1491193,44028953300372⟩,
  ⟨5844,2486,5434,126,1582419,24028345202681⟩,
  ⟨6333,2730,5919,132,1685048,35060611755036⟩,
  ⟨6397,2879,6113,138,1800505,41329319636743⟩,
  ⟨6061,2922,5885,131,1930393,39836492666822⟩,
  ⟨6239,3029,6107,130,2076517,47294028958091⟩,
  ⟨5228,3155,5332,116,2295703,38988324284551⟩,
  ⟨4710,3310,3987,39,2317835,35896884109073⟩]) Kq
end Scalar7109.Biv
noncomputable section
namespace Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable{a b d e i j l m n p q u w y L δ r x:ℕ}
theorem OnLine.volume_hi(h:OnLine p q i j l)(a w r d:ℕ):
  BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (OnLine.fixed p q (d*t.degree))
theorem OnLine.volume_eq(h:OnLine p q i j l)(r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,OnLine,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (tile.mp ht).1
 exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
def entryFee(d L b u a w y r m e δ:ℕ):=
 volumeTest b u a w y r d (Contact.limitAt d L m e) L δ
def interval(b u d r n i l a w y m e δ:ℕ):=
 decide ((d≤178295∧e*(l+178295-d)+l≤m*178295)∧d*a≤Contact.limitAt d l m e∧Tests.Below b u (a+b) (w+u) n) &&
 meter b u a w y r m e δ &&
 entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ
def canCut(b u d r n j:ℕ):= ∃a w y m e δ,meter b u a w y r m e δ=true ∧
  advantage b u a w y r d (Contact.limitAt d j m e) j δ∧Tests.Below b u (a+b) (w+u) n
theorem interval_sound(h:interval b u d r n i l a w y m e δ=true)
  (hi:i≤j)(hl:j≤l):canCut b u d r n j:=by
 simp only[interval,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed d l m e at h₃
 refine⟨_,_,_,_,_,_,hm,?_,hb⟩
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):d*a≤Contact.limitAt d k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hr:=(OnLine.fixed p q (262144*δ)).below.add
  (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
 exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (volume_sound h₁) (volume_sound h₂)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nB1j(hr:11≤r)(hr':r≤15)(hi:1441781≤j)(hl:j≤1490000):
  canCut 11 4 131071 r 6500000000000000 j:=by
 interval_cases r
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7461) (w:=3551) (y:=1187)
    (m:=7175) (e:=196) (δ:=70771183323062) Kq hi hl
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7710) (w:=3658) (y:=1292)
    (m:=7410) (e:=202) (δ:=80199526198544) Kq hi hl
 · by_cases hsplit0:j≤1462122
   · exact interval_sound (i:=1441781) (l:=1462122) (a:=7303) (w:=3411) (y:=1287)
      (m:=6969) (e:=189) (δ:=61849880748939) Kq (by omega) (by omega)
   exact interval_sound (i:=1462123) (l:=1490000) (a:=8156) (w:=3857) (y:=1420)
    (m:=7833) (e:=213) (δ:=99795605791547) Kq (by omega) (by omega)
 · by_cases hsplit0:j≤1457036
   · exact interval_sound (i:=1441781) (l:=1457036) (a:=8306) (w:=3880) (y:=1798)
      (m:=7912) (e:=214) (δ:=103310326742115) Kq (by omega) (by omega)
   by_cases hsplit1:j≤1479920
   · exact interval_sound (i:=1457037) (l:=1479920) (a:=7470) (w:=3491) (y:=1519)
      (m:=7145) (e:=193) (δ:=68249012556871) Kq (by omega) (by omega)
   exact interval_sound (i:=1479921) (l:=1490000) (a:=7801) (w:=3727) (y:=1612)
    (m:=7494) (e:=204) (δ:=85311356644718) Kq (by omega) (by omega)
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7863) (w:=3670) (y:=1833)
    (m:=7524) (e:=202) (δ:=83954732673243) Kq hi hl
variable{zCap P G U f:ℕ}
theorem OnLine.pairHi(h:OnLine p q i j l)(a w zCap P r d:ℕ):
  BelowLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (OnLine.fixed p q (d*t.degree))
theorem OnLine.pairEq(h:OnLine p q i j l)(zCap P r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  OnLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,OnLine,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (tile.mp ht).1
 exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
variable{B:ℕ}
variable{rare:Bool}
def pairTest(B:ℕ)(rare:Bool)(G r i l a w zCap P y m e δ f U:ℕ):=
 decide ((131071≤178295∧e*(l+178295-131071)+l≤m*178295) ∧
  131071*a≤Contact.limitAt 131071 l m e∧131071*B≤ i∧Tests.Below B 4 (a+B) (w+4) 6500000000000000) &&
 Four.ticket B rare a w zCap P y G r m e U f l δ &&
 Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 i m e) i (Four.tariff B rare f i δ) &&
 Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 l m e) l (Four.tariff B rare f l δ)
def canPair(B:ℕ)(rare:Bool)(G r j:ℕ):= ∃a w zCap P y m e U f δ,
  Four.ticket B rare a w zCap P y G r m e U f j δ=true ∧
  Four.advantage B a w zCap P y G r (Contact.limitAt 131071 j m e) j (Four.tariff B rare f j δ) ∧
  Tests.Below B 4 (a+B) (w+4) 6500000000000000
theorem pair_sound(h:pairTest B rare G r i l a w zCap P y m e δ f U=true)
  (hi:i≤j)(hl:j≤l):canPair B rare G r j:=by
 simp only[pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,h₀,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed 131071 l m e at h₃
 refine⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
 · exact hm
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q 131071) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):131071*a≤Contact.limitAt 131071 k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hs:=hg.sub (OnLine.fixed p q (131071*B)) h₀ (h₀.trans hi) (h₀.trans (hi.trans hl))
 have hr:=((OnLine.fixed p q δ).add (hs.scale (Four.rate B rare*f))).below.add
  (he.pairHi (a-B) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
 exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (Four.volume_sound h₁) (Four.volume_sound h₂)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5B(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 5 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23535) (w:=10689) (zCap:=2941) (P:=5001)
   (y:=3922) (m:=18370) (e:=117) (δ:=1196269778920213155328) (f:=2203519569163) (U:=6457654905479248)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5C(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 5 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24069) (w:=10576) (zCap:=3063) (P:=4266)
   (y:=3938) (m:=18599) (e:=94) (δ:=1225483304393256802816) (f:=2226828727673) (U:=6589133297387395)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5D(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 6 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23535) (w:=10689) (zCap:=2941) (P:=5001)
   (y:=3922) (m:=18370) (e:=117) (δ:=1197455772746243005952) (f:=2201060854995) (U:=6460065487893848)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5E(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 6 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24069) (w:=10576) (zCap:=3063) (P:=4266)
   (y:=3938) (m:=18599) (e:=94) (δ:=1226591715967653571072) (f:=2224824920001) (U:=6591638985768835)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5F(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 7 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23535) (w:=10689) (zCap:=2941) (P:=5001)
   (y:=3922) (m:=18370) (e:=117) (δ:=1198642180566203552256) (f:=2198600258917) (U:=6462476031792648)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5G(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 7 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24069) (w:=10576) (zCap:=3063) (P:=4266)
   (y:=3938) (m:=18599) (e:=94) (δ:=1227701139173314661888) (f:=2222819584843) (U:=6594147220119323)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5H(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 8 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23535) (w:=10689) (zCap:=2941) (P:=5001)
   (y:=3922) (m:=18370) (e:=117) (δ:=1199887636548254842368) (f:=2196137779971) (U:=6465110207953059)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5I(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 8 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24069) (w:=10576) (zCap:=3063) (P:=4266)
   (y:=3938) (m:=18599) (e:=94) (δ:=1228810907647596246528) (f:=2220812721423) (U:=6596655457800018)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5J(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 9 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23535) (w:=10689) (zCap:=2941) (P:=5001)
   (y:=3922) (m:=18370) (e:=117) (δ:=1201139970964494727168) (f:=2193673417196) (U:=6467769003830584)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5K(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 9 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24069) (w:=10576) (zCap:=3063) (P:=4266)
   (y:=3938) (m:=18599) (e:=94) (δ:=1229921688611986882048) (f:=2218804328963) (U:=6599166243390103)
   Kq hi hl
theorem no6S(hs:5≤G∧G≤9)(hr:r=1∨r=2)
  (hi:655355≤j)(hl:j≤1460000):canPair 5 true G r j:=by
 have hg:G=5∨G=6∨G=7∨G=8∨G=9:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt5B hi hl
 · exact nt5C hi hl
 · exact nt5D hi hl
 · exact nt5E hi hl
 · exact nt5F hi hl
 · exact nt5G hi hl
 · exact nt5H hi hl
 · exact nt5I hi hl
 · exact nt5J hi hl
 · exact nt5K hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder5(hi:1460001≤j)(hl:j≤1604655):
  usable 131071 5 4 6500000000000000 j:=
 schedule_sound (xs:=[
  ⟨9770,5913,9793,299,1525000,343701831730122⟩,
  ⟨5444,3326,5387,152,1604655,34719128329263⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5N(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 6 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19169) (w:=8706) (zCap:=2396) (P:=4073)
   (y:=3194) (m:=14962) (e:=95) (δ:=561106669544397741056) (f:=962936330852) (U:=2995991856604138)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5O(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 6 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19642) (w:=8630) (zCap:=2500) (P:=3482)
   (y:=3214) (m:=15178) (e:=77) (δ:=578269565154706496256) (f:=981245312005) (U:=3077730083037634)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5P(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 7 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19169) (w:=8706) (zCap:=2396) (P:=4073)
   (y:=3194) (m:=14962) (e:=95) (δ:=561619709892224113920) (f:=961856226819) (U:=2996989310481288)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5Q(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 7 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19642) (w:=8630) (zCap:=2500) (P:=3482)
   (y:=3214) (m:=15178) (e:=77) (δ:=578730741084796966656) (f:=980351130569) (U:=3078694876461182)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5R(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 8 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19169) (w:=8706) (zCap:=2396) (P:=4073)
   (y:=3194) (m:=14962) (e:=95) (δ:=562132965860511374336) (f:=960775107492) (U:=2997986684827238)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5S(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 8 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19642) (w:=8630) (zCap:=2500) (P:=3482)
   (y:=3214) (m:=15178) (e:=77) (δ:=579192438435013406976) (f:=979456113839) (U:=3079660916811227)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5T(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 9 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19169) (w:=8706) (zCap:=2396) (P:=4073)
   (y:=3194) (m:=14962) (e:=95) (δ:=562646793154681665024) (f:=959692972234) (U:=2998985335984534)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5U(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 9 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19642) (w:=8630) (zCap:=2500) (P:=3482)
   (y:=3214) (m:=15178) (e:=77) (δ:=579654295010592247808) (f:=978560261296) (U:=3080626821963279)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5L(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 10 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19169) (w:=8706) (zCap:=2396) (P:=4073)
   (y:=3194) (m:=14962) (e:=95) (δ:=563160835670488925696) (f:=958609820410) (U:=2999983904959104)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5M(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 10 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19642) (w:=8630) (zCap:=2500) (P:=3482)
   (y:=3214) (m:=15178) (e:=77) (δ:=580129625237451095040) (f:=977663572420) (U:=3081643381959475)
   Kq hi hl
theorem no6T(hs:6≤G∧G≤10)(hr:r=1∨r=2)
  (hi:786426≤j)(hl:j≤1460000):canPair 6 true G r j:=by
 have hg:G=6∨G=7∨G=8∨G=9∨G=10:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt5N hi hl
 · exact nt5O hi hl
 · exact nt5P hi hl
 · exact nt5Q hi hl
 · exact nt5R hi hl
 · exact nt5S hi hl
 · exact nt5T hi hl
 · exact nt5U hi hl
 · exact nt5L hi hl
 · exact nt5M hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder6(hi:1460001≤j)(hl:j≤1782950):
  usable 131071 6 4 6500000000000000 j:=
 schedule_sound (xs:=[
  ⟨13595,7536,13408,394,1508750,1072216167113900⟩,
  ⟨14384,8413,14499,433,1581875,1545412674914998⟩,
  ⟨8195,4998,8284,235,1691562,184287966890778⟩,
  ⟨9912,6512,10382,301,1782950,482300555781902⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5Z(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 7 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16169) (w:=7343) (zCap:=2021) (P:=3436)
   (y:=2694) (m:=12621) (e:=80) (δ:=301345592196573157376) (f:=483791520222) (U:=1593320766400928)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt50(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 7 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16591) (w:=7290) (zCap:=2111) (P:=2941)
   (y:=2714) (m:=12820) (e:=65) (δ:=312036965830126884864) (f:=496686887934) (U:=1645933950298284)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt51(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 8 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16169) (w:=7343) (zCap:=2021) (P:=3436)
   (y:=2694) (m:=12621) (e:=80) (δ:=301586624063926801408) (f:=483244814321) (U:=1593738740527289)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt52(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 8 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16591) (w:=7290) (zCap:=2111) (P:=2941)
   (y:=2714) (m:=12820) (e:=65) (δ:=312267956940359116800) (f:=496231423170) (U:=1646397316829340)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt53(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 9 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16169) (w:=7343) (zCap:=2021) (P:=3436)
   (y:=2694) (m:=12621) (e:=80) (δ:=301827764389981166592) (f:=482697499051) (U:=1594156569420860)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt54(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 9 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16591) (w:=7290) (zCap:=2111) (P:=2941)
   (y:=2714) (m:=12820) (e:=65) (δ:=312499258176929611776) (f:=495775454480) (U:=1646861404150714)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5V(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 10 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16169) (w:=7343) (zCap:=2021) (P:=3436)
   (y:=2694) (m:=12621) (e:=80) (δ:=302069226816048068608) (f:=482149573958) (U:=1594575067642118)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5W(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 10 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16591) (w:=7290) (zCap:=2111) (P:=2941)
   (y:=2714) (m:=12820) (e:=65) (δ:=312730651496291874816) (f:=495318981494) (U:=1647325380152887)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5X(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 11 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16169) (w:=7343) (zCap:=2021) (P:=3436)
   (y:=2694) (m:=12621) (e:=80) (δ:=302310797861939915776) (f:=481601038591) (U:=1594993420415076)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5Y(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 11 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16591) (w:=7290) (zCap:=2111) (P:=2941)
   (y:=2714) (m:=12820) (e:=65) (δ:=312962355318978009088) (f:=494862003838) (U:=1647790077700998)
   Kq hi hl
theorem no6U(hs:7≤G∧G≤11)(hr:r=1∨r=2)
  (hi:917497≤j)(hl:j≤1460000):canPair 7 true G r j:=by
 have hg:G=7∨G=8∨G=9∨G=10∨G=11:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt5Z hi hl
 · exact nt50 hi hl
 · exact nt51 hi hl
 · exact nt52 hi hl
 · exact nt53 hi hl
 · exact nt54 hi hl
 · exact nt5V hi hl
 · exact nt5W hi hl
 · exact nt5X hi hl
 · exact nt5Y hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder7(hi:1460001≤j)(hl:j≤1961245):
  usable 131071 7 4 6500000000000000 j:=
 schedule_sound (xs:=[
  ⟨13645,7030,13316,379,1508750,936412382163425⟩,
  ⟨12772,6822,12655,364,1563593,791591167639775⟩,
  ⟨8360,5000,8341,234,1645857,188934592273997⟩,
  ⟨11969,7449,12305,348,1769253,904732434089308⟩,
  ⟨11827,7793,12403,335,1954347,1036648691602655⟩,
  ⟨10065,7200,8205,71,1961245,646601117875319⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6b(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 8 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14685) (w:=6666) (zCap:=1757) (P:=3096)
   (y:=2089) (m:=10798) (e:=0) (δ:=206778388585814508800) (f:=390886858973) (U:=1158621347445446)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6c(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 8 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14130) (w:=6423) (zCap:=1681) (P:=2569)
   (y:=1979) (m:=10390) (e:=0) (δ:=176913759745265626112) (f:=328374563212) (U:=985552933066097)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6d(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 9 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14568) (w:=6611) (zCap:=1826) (P:=3076)
   (y:=2037) (m:=10712) (e:=0) (δ:=201148792689712507136) (f:=380079216801) (U:=1126920857913071)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6e(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 9 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14115) (w:=6406) (zCap:=1726) (P:=2562)
   (y:=1904) (m:=10379) (e:=0) (δ:=176207050595187475968) (f:=326754986262) (U:=981324743596446)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt55(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 10 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14383) (w:=6505) (zCap:=1840) (P:=3024)
   (y:=1864) (m:=10576) (e:=0) (δ:=190275238162247086336) (f:=358742269353) (U:=1065254307317050)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt56(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 10 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14685) (w:=6641) (zCap:=1791) (P:=2656)
   (y:=1838) (m:=10798) (e:=0) (δ:=205116726164318776832) (f:=379480460798) (U:=1141490830127999)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt57(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 11 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14719) (w:=6657) (zCap:=1869) (P:=3099)
   (y:=1913) (m:=10823) (e:=0) (δ:=208683101034883567104) (f:=393286851550) (U:=1168157920699941)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt58(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 11 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14753) (w:=6650) (zCap:=1690) (P:=2660)
   (y:=1749) (m:=10848) (e:=0) (δ:=206404575236120130304) (f:=380633706203) (U:=1147494688633597)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt59(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 12 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14719) (w:=6658) (zCap:=1822) (P:=3101)
   (y:=1932) (m:=10823) (e:=0) (δ:=208408741120968511488) (f:=392648484304) (U:=1166507351086560)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6a(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 12 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14821) (w:=6656) (zCap:=1741) (P:=2662)
   (y:=1477) (m:=10898) (e:=0) (δ:=209437377602633851904) (f:=385620663236) (U:=1163782152420488)
   Kq hi hl
theorem no6V(hs:8≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1048568≤j)(hl:j≤1500000):canPair 8 true G r j:=by
 have hg:G=8∨G=9∨G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt6b hi hl
 · exact nt6c hi hl
 · exact nt6d hi hl
 · exact nt6e hi hl
 · exact nt55 hi hl
 · exact nt56 hi hl
 · exact nt57 hi hl
 · exact nt58 hi hl
 · exact nt59 hi hl
 · exact nt6a hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder8(hi:1500001≤j)(hl:j≤2139540):
  usable 131071 8 4 6500000000000000 j:=
 schedule_sound (xs:=[
  ⟨11564,6105,11392,325,1548750,516825685672432⟩,
  ⟨11809,6424,11583,316,1603593,610147670297267⟩,
  ⟨11832,6887,11890,328,1685857,734860726368319⟩,
  ⟨9575,5911,9881,276,1809253,370652129505707⟩,
  ⟨7102,4647,7463,199,1994347,134823800143876⟩,
  ⟨6790,4720,7279,186,2139540,136249678419461⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6f(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 12 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12002) (w:=5763) (zCap:=1686) (P:=2762)
   (y:=1797) (m:=11513) (e:=318) (δ:=123379250668550488064) (f:=4703042664262) (U:=475357532824443)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6g(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 12 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=11936) (w:=5532) (zCap:=1617) (P:=2273)
   (y:=1916) (m:=11363) (e:=306) (δ:=111448258409567879168) (f:=3871145385755) (U:=429012511999402)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6h(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 13 1 j:=by
 by_cases h0:j≤1319819
 · exact pair_sound (i:=1179639) (l:=1319819) (a:=12238) (w:=5599) (zCap:=1631) (P:=2629)
    (y:=2596) (m:=11496) (e:=315) (δ:=115995520324260593664) (f:=5291840576395) (U:=447779634782101)
    Kq (by omega) (by omega)
 by_cases h1:j≤1389910
 · exact pair_sound (i:=1319820) (l:=1389910) (a:=12316) (w:=5839) (zCap:=1676) (P:=2865)
    (y:=2110) (m:=11786) (e:=323) (δ:=132887155747131490304) (f:=6483000511270) (U:=513407270176536)
    Kq (by omega) (by omega)
 by_cases h2:j≤1424955
 · exact pair_sound (i:=1389911) (l:=1424955) (a:=12320) (w:=5837) (zCap:=1676) (P:=2863)
    (y:=2109) (m:=11789) (e:=323) (δ:=132880344488113864704) (f:=6476080573825) (U:=513374367347941)
    Kq (by omega) (by omega)
 by_cases h3:j≤1442478
 · exact pair_sound (i:=1424956) (l:=1442478) (a:=10806) (w:=4986) (zCap:=1401) (P:=2309)
    (y:=1799) (m:=10285) (e:=280) (δ:=73791932743384301568) (f:=2566163222852) (U:=284060047284224)
    Kq (by omega) (by omega)
 by_cases h4:j≤1451239
 · exact pair_sound (i:=1442479) (l:=1451239) (a:=11119) (w:=5309) (zCap:=1708) (P:=2454)
    (y:=2054) (m:=10638) (e:=293) (δ:=90366349176906186752) (f:=0) (U:=344720265109658)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1451240) (l:=1460000) (a:=11023) (w:=5251) (zCap:=1626) (P:=2442)
   (y:=1635) (m:=10565) (e:=291) (δ:=87206222338541223936) (f:=0) (U:=332665337900319)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6i(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 13 2 j:=by
 by_cases h0:j≤1319819
 · exact pair_sound (i:=1179639) (l:=1319819) (a:=12554) (w:=5813) (zCap:=1575) (P:=2505)
    (y:=2223) (m:=11961) (e:=323) (δ:=135579604682682138624) (f:=6339364490831) (U:=523534511748377)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1319820) (l:=1460000) (a:=9407) (w:=4361) (zCap:=1339) (P:=1769)
   (y:=1511) (m:=8946) (e:=240) (δ:=43083890810157531136) (f:=1445488111052) (U:=165797488577046)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6p(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 9 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12907) (w:=5883) (zCap:=1661) (P:=2732)
   (y:=1932) (m:=9490) (e:=0) (δ:=132649263459356140834) (f:=237055637182) (U:=739662879441487)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6q(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 9 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12824) (w:=5841) (zCap:=1552) (P:=2336)
   (y:=1872) (m:=9429) (e:=0) (δ:=127792607633528866581) (f:=224193985179) (U:=708459543204771)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6j(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 10 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12888) (w:=5874) (zCap:=1663) (P:=2730)
   (y:=1926) (m:=9476) (e:=0) (δ:=131951949131801788850) (f:=235678531886) (U:=735645537812948)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6k(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 10 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12858) (w:=5861) (zCap:=1633) (P:=2344)
   (y:=1877) (m:=9454) (e:=0) (δ:=129944719654652930320) (f:=228035393008) (U:=720455356407724)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6l(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 11 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12888) (w:=5872) (zCap:=1634) (P:=2732)
   (y:=1922) (m:=9476) (e:=0) (δ:=131773984901983028134) (f:=235202464762) (U:=734497438239502)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6m(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 11 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12922) (w:=5881) (zCap:=1559) (P:=2352)
   (y:=1866) (m:=9501) (e:=0) (δ:=131618979626049342548) (f:=230612073068) (U:=729381771348941)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6n(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 12 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12922) (w:=5887) (zCap:=1689) (P:=2740)
   (y:=1914) (m:=9501) (e:=0) (δ:=133497124831586581944) (f:=238131523272) (U:=743957625660297)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt6o(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 12 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12435) (w:=5656) (zCap:=1562) (P:=2262)
   (y:=1758) (m:=9143) (e:=0) (δ:=113204605903135627588) (f:=198267629180) (U:=627257272294567)
   Kq hi hl
theorem no6W(hs:9≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1179639≤j)(hl:j≤1460000):canPair 9 true G r j:=by
 have hg:G=9∨G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt6p hi hl
 · exact nt6q hi hl
 · exact nt6j hi hl
 · exact nt6k hi hl
 · exact nt6l hi hl
 · exact nt6m hi hl
 · exact nt6n hi hl
 · exact nt6o hi hl
theorem nen1(hs:12≤G∧G≤13)(hr:r=1∨r=2)
  (hi:1179639≤j)(hl:j≤1460000):canPair 9 false G r j:=by
 have hg:G=12∨G=13:=by omega
 rcases hg with rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt6f hi hl
 · exact nt6g hi hl
 · exact nt6h hi hl
 · exact nt6i hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder9(hi:1460001≤j)(hl:j≤2317835):
  usable 131071 9 4 6500000000000000 j:=
 schedule_sound (xs:=[
  ⟨11858,5727,11416,315,1487000,464346977014020⟩,
  ⟨11812,5737,11460,316,1527500,469552238188448⟩,
  ⟨11332,5624,11115,308,1573062,423437604862788⟩,
  ⟨6361,3474,6259,169,1641405,52471886322641⟩,
  ⟨11075,6054,11117,299,1743919,502392511806967⟩,
  ⟨6891,4248,7041,184,1897690,101981399142898⟩,
  ⟨6015,3977,6311,158,2128346,74042685666801⟩,
  ⟨7971,5625,8612,207,2317835,283619400248633⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5m(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 false 12 1 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11042) (w:=5264) (zCap:=1585) (P:=2472)
   (y:=1901) (m:=10570) (e:=291) (δ:=87400926593923014912) (f:=1146376351872) (U:=334554443296644)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5n(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 false 12 2 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=9856) (w:=4559) (zCap:=1268) (P:=1921)
   (y:=1608) (m:=9378) (e:=253) (δ:=51770209762223055930) (f:=622773924381) (U:=198110446793778)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5o(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 false 13 1 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11219) (w:=5269) (zCap:=1644) (P:=2455)
   (y:=1855) (m:=10717) (e:=293) (δ:=90401002665406502244) (f:=1096397687474) (U:=345948847000108)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5p(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 false 13 2 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11238) (w:=5205) (zCap:=1695) (P:=2098)
   (y:=1549) (m:=10672) (e:=286) (δ:=87959914738667830580) (f:=1014221545114) (U:=336554660045422)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5q(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 false 14 1 j:=by
 by_cases h0:j≤1382855
 · exact pair_sound (i:=1310710) (l:=1382855) (a:=11038) (w:=5177) (zCap:=1542) (P:=2453)
    (y:=2450) (m:=10525) (e:=286) (δ:=84366735494564102118) (f:=1323445297139) (U:=323156990400874)
    Kq (by omega) (by omega)
 by_cases h1:j≤1418928
 · exact pair_sound (i:=1382856) (l:=1418928) (a:=11038) (w:=5177) (zCap:=1542) (P:=2453)
    (y:=2450) (m:=10525) (e:=286) (δ:=84366735494564102118) (f:=1323445297139) (U:=323156990400874)
    Kq (by omega) (by omega)
 by_cases h2:j≤1436964
 · exact pair_sound (i:=1418929) (l:=1436964) (a:=11038) (w:=5177) (zCap:=1542) (P:=2453)
    (y:=2450) (m:=10525) (e:=286) (δ:=84366735494564102118) (f:=1323445297139) (U:=323156990400874)
    Kq (by omega) (by omega)
 by_cases h3:j≤1445982
 · exact pair_sound (i:=1436965) (l:=1445982) (a:=11143) (w:=5142) (zCap:=1414) (P:=2398)
    (y:=2266) (m:=10596) (e:=287) (δ:=84022030108150307050) (f:=836448210037) (U:=321355050334266)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1445983) (l:=1455000) (a:=11038) (w:=5177) (zCap:=1542) (P:=2453)
   (y:=2450) (m:=10525) (e:=286) (δ:=84713666091646713856) (f:=0) (U:=323156990400874)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5r(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 false 14 2 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=10324) (w:=4781) (zCap:=1547) (P:=1929)
   (y:=1761) (m:=9798) (e:=262) (δ:=62657483197058926312) (f:=664915026804) (U:=239684239776670)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5s(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 true 10 1 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11492) (w:=5257) (zCap:=1485) (P:=2443)
   (y:=1804) (m:=8449) (e:=0) (δ:=88748904258137612224) (f:=150286803488) (U:=492611917276213)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5t(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 true 10 2 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11505) (w:=5263) (zCap:=1451) (P:=2105)
   (y:=1794) (m:=8467) (e:=1) (δ:=88462603295887111264) (f:=146782890704) (U:=487927841539192)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5u(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 true 11 1 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11492) (w:=5264) (zCap:=1494) (P:=2447)
   (y:=1831) (m:=8449) (e:=0) (δ:=89059735198860756808) (f:=150825730076) (U:=494350106588641)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5v(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 true 11 2 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11471) (w:=5256) (zCap:=1452) (P:=2102)
   (y:=1820) (m:=8442) (e:=1) (δ:=87760542678895326402) (f:=145657785103) (U:=484096326763935)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5w(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 true 12 1 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11492) (w:=5264) (zCap:=1512) (P:=2448)
   (y:=1845) (m:=8449) (e:=0) (δ:=89174720468754169858) (f:=150898178927) (U:=494863009208125)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nt5x(hi:1310710≤j)(hl:j≤1455000):
  canPair 10 true 12 2 j:=by
 exact pair_sound (i:=1310710) (l:=1455000) (a:=11490) (w:=5261) (zCap:=1429) (P:=2104)
   (y:=1812) (m:=8456) (e:=1) (δ:=88136446619942414914) (f:=146149696591) (U:=486034553845150)
   Kq hi hl
theorem no6R(hs:10≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1310710≤j)(hl:j≤1455000):canPair 10 true G r j:=by
 have hg:G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt5s hi hl
 · exact nt5t hi hl
 · exact nt5u hi hl
 · exact nt5v hi hl
 · exact nt5w hi hl
 · exact nt5x hi hl
theorem nen0(hs:12≤G∧G≤14)(hr:r=1∨r=2)
  (hi:1310710≤j)(hl:j≤1455000):canPair 10 false G r j:=by
 have hg:G=12∨G=13∨G=14:=by omega
 rcases hg with rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nt5m hi hl
 · exact nt5n hi hl
 · exact nt5o hi hl
 · exact nt5p hi hl
 · exact nt5q hi hl
 · exact nt5r hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nxb6(hi:1455001≤j)(hl:j≤2496130):
  usable 131071 10 4 6500000000000000 j:=
 schedule_sound (xs:=[
  ⟨9501,4452,9073,247,1463542,178429860582940⟩,
  ⟨8600,3970,8214,222,1476355,116628724770716⟩,
  ⟨8583,4101,8259,226,1495574,125188596368540⟩,
  ⟨8394,4025,8120,222,1524402,116595398386830⟩,
  ⟨7886,3912,7717,213,1567644,99083504515047⟩,
  ⟨7912,4056,7721,204,1632507,109842970778027⟩,
  ⟨5496,3072,5498,148,1729801,31745459586063⟩,
  ⟨6440,3840,6518,168,1875742,72073940643223⟩,
  ⟨6664,4267,7065,183,2094653,104016229320949⟩,
  ⟨5788,4005,6261,148,2423019,76919857380287⟩,
  ⟨6386,4641,5871,82,2496130,130844196726055⟩]) Kq hi hl
def pairBound(B:ℕ):ℕ:=if B=5 then 1460000 else if B=6 then 1460000 else if B=7 then 1460000 else if B=8 then 1500000 else if B=9 then 1460000 else 1455000
theorem weightedCases(hb:5≤B∧B≤10)(hs:B≤G∧G≤B+4)(ht:G≤12)
  (hr:r=1∨r=2)(hi:131071*B≤j)(hl:j≤pairBound B):
  canPair B true G r j:=by
 obtain⟨hb₀,hb₁⟩:=hb
 interval_cases B
 · exact no6S (by omega) hr hi hl
 · exact no6T (by omega) hr hi hl
 · exact no6U (by omega) hr hi hl
 · exact no6V (by omega) hr hi hl
 · exact no6W (by omega) hr hi hl
 · exact no6R (by omega) hr hi hl
end Scalar7109.Biv
end
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Aster71.Bevel Aster71.Bevel.Flat
theorem slope_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:Fits fam d)(hm:meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
  (hg:advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
    (limitAt d (altitude d H) m e) (altitude d H) δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have ht:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 obtain⟨F,hF,hn,he⟩:=Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
 change F∈physical k a w w d (limitAt d (altitude d H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
theorem nB1k(g:Source ρ fam R E)(h:Rich fam jets R H 6500000000000000)
  (hb:H.totalDegree=11)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=11) (u:=4) (a:=96+11) (w:=40+4)
    (n:=6500000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1490000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   have hx:Biv.canCut H.totalDegree (Raw.index H) 131071 (topSlope H) 6500000000000000
     (altitude 131071 H):=by
    rw[hb,hu]
    exact Biv.nB1j (by omega) (by omega) (by omega) hsmall
   obtain⟨a,w,y,m,e,δ,hm,hg,hc⟩:=hx
   exact hc.sound.not_ge (slope_cost h g hd hm hg).le
 have hx:=Biv.nB48 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 6500000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
set_option maxHeartbeats 3500000 in
theorem pair_reject{B:ℕ}(h:Rich fam jets R H 6500000000000000)(g:Source ρ fam R E)
  (hd:Fits fam 131071)(hb:H.totalDegree=B)(hu:Raw.index H=4)
  (hB:5≤B∧B≤10)(hs:B≤topSlope H∧topSlope H≤B+4)
  (hi:131071*B≤altitude 131071 H)
  (hl:altitude 131071 H≤Biv.pairBound B):False:=by
 have hd':pderiv 3 H≠0:=by
  intro hzero
  apply h.full.derivative
  rw[pderiv_map,hzero,map_zero]
 have ht:Aster71.Clipped.endWeight H=1:=by
  have he:=Four.cap_four hu
  have hh:Aster71.Clipped.endWeight H≠0:=by
   rw[Aster71.Clipped.endWeight_eq]
   exact fun hh=>hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
  omega
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have hprec:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 have ready:∃rare:Bool,
   Biv.canPair B rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ∧
   Four.credit B rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ≤
    ∑i,Four.coupon B rare (μ i):=by
  have hr:=Four.topPair_cases hu ht
  by_cases hh:13≤topSlope H
  · have hcases:B=9∨B=10:=by omega
    rcases hcases with rfl | rfl
    · exact⟨false,Biv.nen1 (by omega) hr hi hl,
       Four.nine_peak (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _ _⟩
    exact⟨false,Biv.nen0 (by omega) hr hi hl,
     Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _ _⟩
  by_cases bad:∃x∈H.support,x.degree=9∧3≤x 1+x 2+x 3
  · obtain⟨x,hx,hdeg,hg⟩:=bad
    have hx':Finsupp.weight Aster71.Bevel.slope x≤topSlope H:=
     Finset.le_sup (f:=Finsupp.weight Aster71.Bevel.slope) hx
    rw[Aster71.Bevel.slope_eq,hdeg] at hx'
    have he:Finsupp.weight Aster71.Bevel.slope x=topSlope H:=by
     rw[Aster71.Bevel.slope_eq,hdeg]
     omega
    have hw:x 0≤6:=by rw[Aster71.Contact.deg_eq] at hdeg;omega
    have htotal:x.degree≤H.totalDegree:=le_totalDegree hx
    have hcases:B=9∨B=10:=by omega
    rcases hcases with rfl | rfl
    · exact⟨false,Biv.nen1 (by omega) hr hi hl,
       Four.nine_credit (grid_inj ρ) IRSProfile.card_index hprec hx he hdeg (by omega) _ _⟩
    exact⟨false,Biv.nen0 (by omega) hr hi hl,
     Four.crest_credit (grid_inj ρ) IRSProfile.card_index hprec hx he (.inl ⟨hdeg,hw⟩) _ _⟩
  have hbox:=Scalar7109.Prism.mk_box (hb.le.trans hB.2) hu (by omega) (by
   intro x hx hdeg
   by_contra! h3
   exact bad ⟨x,hx,hdeg,by omega⟩)
  refine⟨true,Biv.weightedCases hB hs (by omega) hr hi hl,?_⟩
  exact Four.level_credit (B:=B) (j:=altitude 131071 H) IRSProfile.card_index
   (Scalar7109.Prism.allowance E ρ hd hbox hu hb hB.2
    (m:=altitude 131071 H-131071*B) (by omega) μ hprec) _ _
 obtain⟨rare,ready,hcredit⟩:=ready
 obtain⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩:=ready
 refine hc.sound.not_ge (le_of_lt ?_)
 change (6500000000000000:ℚ)<Layers.slice B 4 (a+B) (w+4)
 rw[←hu,←hb]
 obtain⟨F,hF,hn,he⟩:=Four.separate ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl hcredit hm hg
 change F∈physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
theorem slope5_reject(g:Source ρ fam R E)(h:Rich fam jets R H 6500000000000000)
  (hb:H.totalDegree=5)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=5) (u:=4) (a:=96+5) (w:=40+4)
    (n:=6500000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder5 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 6500000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope6_reject(g:Source ρ fam R E)(h:Rich fam jets R H 6500000000000000)
  (hb:H.totalDegree=6)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=6) (u:=4) (a:=96+6) (w:=40+4)
    (n:=6500000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder6 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 6500000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope7_reject(g:Source ρ fam R E)(h:Rich fam jets R H 6500000000000000)
  (hb:H.totalDegree=7)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=7) (u:=4) (a:=96+7) (w:=40+4)
    (n:=6500000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder7 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 6500000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope8_reject(g:Source ρ fam R E)(h:Rich fam jets R H 6500000000000000)
  (hb:H.totalDegree=8)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=8) (u:=4) (a:=96+8) (w:=40+4)
    (n:=6500000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1500000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder8 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 6500000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope9_reject(g:Source ρ fam R E)(h:Rich fam jets R H 6500000000000000)
  (hb:H.totalDegree=9)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=9) (u:=4) (a:=96+9) (w:=40+4)
    (n:=6500000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder9 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 6500000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope_reject(g:Source ρ fam R E)(h:Rich fam jets R H 6500000000000000)
  (hb:H.totalDegree=10)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=10) (u:=4) (a:=96+10) (w:=40+4)
    (n:=6500000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1455000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.nxb6 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 6500000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
end Scalar7109.Contact
end
noncomputable section
namespace Scalar7109
open Koala73.Protocol
open Scalar7109.Layers Scalar7109.Contact
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem scalar_false(fam:Family)(hcount:10000000000000000=fam.labels.card)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071):False:=by
 let k:=AlgebraicClosure K
 let ρ:=algebraMap K k
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom ρ.injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 obtain⟨F,hF,ha⟩:=Contact.new_seed (E:=E) ρ fam hcount hdeg
 obtain⟨g⟩:=Contact.realized (E:=E) Biv.sources ρ fam hdeg
 refine Raw.scalar_exclusion hF g Tests.complete ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · intro H h hb hu
   exact Contact.slope_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.nB1k (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal5
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal6
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB5a
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal7
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal2
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal3
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal4
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB49
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB5b
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB5d
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB5e
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB5f
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB5g
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nB5c
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal8
 · intro H h hb hu
   exact Contact.slope6_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope7_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope8_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope9_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope5_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
end Scalar7109
end
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator
noncomputable section
private theorem small_deg{f:Polynomial K}(hf:f.degree<(P1.k:WithBot ℕ)):
  f.natDegree≤131071:=by
 by_cases hz:f=0
 · simp[hz]
 have a:f.natDegree<131072:=(natDegree_lt_iff_degree_lt hz).mpr hf
 omega
theorem separating_point(s:Finset (Polynomial K))
  (hs:s.card≤countBudget+1)
  (hd:∀f∈s,f.degree<(P1.k:WithBot ℕ)):
  ∃z:K,(∀i:I,P1.node i≠z)∧Set.InjOn (fun f=>eval z f) (s:Set (Polynomial K)):=by
 classical
 let bad (p:Polynomial K×Polynomial K):=(p.1-p.2).roots.toFinset
 let collision:=(s ×ˢ s).biUnion bad
 let nodes:Finset K:=Finset.univ.image P1.node
 have hcol:collision.card≤ s.card*s.card*131071:=by
  rw[←Finset.card_product]
  refine Finset.card_biUnion_le_card_mul _ _ _ ?_
  intro p hp
  obtain⟨hu,hv⟩:=Finset.mem_product.mp hp
  exact(Multiset.toFinset_card_le _).trans ((card_roots' _).trans
   ((natDegree_sub_le _ _).trans (max_le (small_deg (hd _ hu)) (small_deg (hd _ hv)))))
 have hnodes:nodes.card≤262144:=
  Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
 have hsmall:(collision ∪ nodes).card<(Finset.univ:Finset K).card:=by
  rw[Finset.card_univ,Sol1.C64.native_field_card]
  exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
   (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
   Kq
 obtain⟨z,_,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card hsmall
 refine⟨z,fun i hi=>hz (Finset.mem_union.mpr (Or.inr
  (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))), ?_⟩
 intro f hf g hg hfg
 by_contra hne
 apply hz
 refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
  ⟨(f,g),Finset.mem_product.mpr ⟨hf,hg⟩, ?_⟩))
 change z∈(f-g).roots.toFinset
 rw[Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr hne),IsRoot.def,eval_sub]
 exact sub_eq_zero.mpr hfg
end
end Koala7101.Protocol
noncomputable section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala73.Slices.Orbit
open scoped Classical
abbrev mereScalarCap:ℕ:=9999999999999999
theorem scalar_list:CJ0.ScalarList A mereScalarCap:=by
 intro w
 have hfin:(CJ0.close A w).Finite:=
  (ReedSolomon.closePolynomialSet_finite_and_ncard_mul_choose_le CJ0.node w
   (show CJ0.k≤A by decide)).1
 refine⟨hfin, ?_⟩
 by_contra! h
 obtain⟨s,ss,hs⟩:=Finset.exists_subset_card_eq
  (show mereScalarCap+1≤hfin.toFinset.card by
   rw[←Set.ncard_eq_toFinset_card _ hfin];exact h)
 have hs':∀f∈s,f∈CJ0.close A w:=fun f hf=>hfin.mem_toFinset.mp (ss hf)
 obtain⟨z,_,hi⟩:=separating_point s (by rw[hs];decide) (fun f hf=>(hs' _ hf).1)
 let t:=s.image (eval z)
 have ht:t.card=mereScalarCap+1:=(Finset.card_image_of_injOn hi).trans hs
 have hu:∀x∈t, ∃f∈s,eval z f=x:=fun _ hx=>Finset.mem_image.mp hx
 choose! g hg he using hu
 have hn:Set.InjOn g (t:Set K):=by
  intro x hx y hy heq
  rw[←he x hx,←he y hy,heq]
 have hd:∀x∈t,(g x).natDegree≤131071:=by
  intro x hx
  by_cases hz:g x=0
  · simp[hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (hs' _ (hg _ hx)).1:
   (g x).natDegree<131072)
 have hm:∀x∈t,178295≤(marks w (g x)).card:=
  fun x hx=>(hs' _ (hg x hx)).2
 let fam:Aster71.Family:=⟨w,g,t,by rw[ht];decide,hm,
  fun {x} hx=>(hd x hx).trans Dp,hn⟩
 exact Scalar7109.scalar_false fam ht.symm (fun {x} hx=>hd x hx)
end Koala7101.Protocol
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell
open Finset
variable{a b c d e i l q u w x:ℕ}{xs:List Node}
/-- A nonzero mixed derivative assures multiplicity two for the linear case. -/
def NarrowOffer(b u a w l e q t r:ℕ):=
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧Offer b u a w l e k y) ∨
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧OfferF b u a w l e k y)
theorem narrow_mix{t:ℕ}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chainMix b u a w l e i x xs=true):
  NarrowOffer b u a w l e q t (bdr 5 q i x xs t):=by
 have hm:q*t/12≤u*w/(6*radius u):=by
  have hmul:=Nat.mul_le_mul hq ht
  unfold radius
  split<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he hm h
 have hx:q*t<12*(s+1):=by omega
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
/-- Use the measured width and multiplicity two when bounding sample costs. -/
structure NarrowFour(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,5≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),Banner.increment a w b u q t*r t)≤c ∧
   ∀t≤w,NarrowOffer b u a w l e q t (r t)
def narrowFourCheck(a w b u q i x c:ℕ)(xs:List Node):=
 match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w 5 q 0 i x xs with
 | none=>false
 | some v=>decide (v≤c)
theorem narrowFourCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 5 ≤ q → q ≤ u → narrowFourCheck a w b u q i x c xs=true) :
    NarrowFour b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr 5 q i x xs,?_,fun t ht =>
    narrow_mix ha.positive hk ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowFourCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.quickList_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (paidRows_clear ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<q) hv).trans hh
def LinearBand(b u j:ℕ):=
 ∃a w l d c,NarrowFour b u a w l d c ∧
  Bevel.Coverage b u a w w w u u l d c (131071*b) j 0 u
end Aster71.Swell
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem selectRegularFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectFacetFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem rejectNarrowFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:NarrowOffer b u₁ a w l e (Banner.width H) n r)
  (hd:d≤952)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47224*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectRegularFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectFacetFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end Aster71.Swell
end
end
set_option linter.all false
set_option Elab.async false
section SeventhHalt
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
theorem Trace.haltFlexibleNarrowFour(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (h₇:Raw.index H=6∨Raw.index H=7)
  (htop:Clipped.endWeight (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (h1007:D.natDegree≤952)
  (hp:LinearBand H.totalDegree (Raw.index H) j)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 have hm:=altitude_degree d hh.prime.ne_zero
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hm
   ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (Plane.mixed_width hmix) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact rejectNarrowFour hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans Dp) he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end SeventhHalt
end
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def nq79:List Node:=unpackNodes 1 0 10 19 64 1 9505725 0x79a17913c94548ac0624e790a96aef76f5912f7dfba05f3d874ebc3522f4e56914b7cc8e572a25d1e55cd22c3fb956d6b9a9d3bf8d244dcd8322003050036817c8bac59e44547c273bf2255773a7548b43b45d0283ee3a626a3912ff23c8a4b13873945c4e8d9956911a1352b888544e8a4d1d22ce1e2910f0aa9d07557ce838e2c739bc553a0d7999d067f94e732790741856f3a0ba8e1ce59e60e82b01474146b739c9be79d049c50e8229a273904923a0795f1d037e9ce719c56740bb5f3a053cd9ce2541ce80b6c6740000039c00001d000000e80000073800003a0d7969d069918e6 (unpackNodes 115 101021 11 21 42 20941 22048017 0x95fded0295dfed0195dfa50195df5d0195df0d0195deb50195de550195ddf50195fb4d0295dd150195dc9d0195dc150195db7d0195dae50195da350195d9750195f665029387150191f28d0191b15d019169c501911ae50190c3b50190630d018ff78d018f9c0d028ef8dd018e616d018db63d018cf3c5018c15d5018b171d013f113248323629d30000000025a6d16031bd61d318a900e90c61d0763133f1d330cd11d2 ([]))
private theorem nin7:NarrowFour 17 6 153000 69806 681254 1879 7231987110655727262381:=by
 have hp:pageMix 17 6 153000 69806 681254 1879 0 9505260 nq79=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6x:Coverage 17 6 153000 69806 69806 69806 6 6 681254 1879 7231987110655727262381 2228207 2390000 0 6:=
 agreeS (xs:=[⟨148756,2654,2389999,17803618675711892019,0⟩]) Kq
theorem npG1:LinearBand 17 6 2390000:=
 ⟨_,_,_,_,_,nin7,nl6x⟩
private def nq8i:List Node:=unpackNodes 1 0 10 19 64 1 11228320 0x6d02d89d59889b70391d4bd630513d4cd96e0a9e00dda3a1627cf65f13948351b68f243739414a2777bd4a527aa43730f89c4f803e62600588005e66689ee373c4e91080db6c1eca5d80ca89e24d2370440c46ea601113d033989c7be90d8f6da1ba93fc113aa9c8524df9e9bb0ba16277dd07131816c370bb4b1b85ae04dc2c05a6e1531536ca46a1b84f310dc260ea6e1229f36c8b991b8428c0dc1f7ae6d8011d000773a1b63879cdc1a8146e0c5fa3705bdc9b82a240db135846e08c013703e8d1b81b668db09ea26e0000037000001b800000db000006e00000370cb919b863dfcda (unpackNodes 110 92846 11 21 42 19870 21949309 0x8e9a2cbf8e99a4bf8e9924bf8e7adcbe8e97fcbf8e975cbf8e96acbf8e7834be8e9524bf8e944cbf8e75a4be8e925cbf8e914cbf8e901cbf8a0414be89d954bf89920cbf8927c4be88efecbf88936cbf882e0cbf87a244be8743fcbf86bc4cbf8609ccbe857eb4bf84c404bf83f2d4bf82ec4cbe81fe7cbf80d19cbf7f7b0cbf397602282db7f9ba000000002215714c2d1919ba1657f0dd0b14e06f2c65f9ba2c03c9ba ([]))
private theorem nio6:NarrowFour 9 7 153000 56774 951963 1979 4492406493805763959561:=by
 have hp:pageMix 9 7 153000 56774 951963 1979 0 11227855 nq8i=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6I:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4492406493805763959561 1179639 1762938 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0x972f18f521e957f01c46b99e65a447a41d66a80d8919a9df695ebf458cbbb5c372466955d2551f58af3d4c74a0911a0cf194015465fc791d2c24465efb24a1327b05e56bf908e18d29290f42e38319cf1ec2326079de3e95ce92a1db1aa0ae9788b98d3f69a09e9fa2bb2b459e14a2c49329ebbaa078cce957b45) Kq
private theorem nl6J:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4492406493805763959561 1762938 1930000 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 9 0x273aa14f4d3008794761d730f9c45f94626b072321d874aa366e834ab5605b6b40749ce20a9afcb3c0795d0f821d272662269651025a52578c0739c510599b6dc846ea6e4541ce70220e644d7e9502bf6160729bc00098719f376cb5cf5a1ca6dddfa5f40c9083e3488c8711b2efb) Kq
theorem npH0:LinearBand 9 7 1930000:=
 ⟨_,_,_,_,_,nio6,(nl6I.join nl6J)⟩
private def nq8a:List Node:=unpackNodes 111 0 9 19 64 1 9956103 0xe463dbae36a3bbe1edbbb59b066e86a60dedea1dbbb05154b2c7c001da717bad8b9fbb2b27c00ab4bd4cd3ffdbb7dcaedd539006fce7ffbbcb0cdbac8159bbc4793bb4d4d86e7342adebc53fbb934f54c246da00b2723baad627bb220d800857f34ca13bdbb5d630dd3d0566f930a5bb8adc5ba356386f33fb26f324f26e310dc6f2f5106e2df7c6f2c2a66e2ab926f28db86e275246f2564a6e23c3e6f21c746e200f86f1e04c6e1c36e6f1a3cc6f181fc6e163306f140c06e120cc6f0fdda6e09a2a6f000006e000006f000006e000006f000006e333c46f3235e6d (unpackNodes 110 95134 11 21 40 21045 22330433 0x8eeae4c48eccd4c38ecc74c38ecc14c38ee96cc48ecb44c38ecac4c38eca44c38ee77cc48ec924c38ec884c38ec7d4c38ee4d4c48ec64cc38ec564c38ea194c38aee64c48a9374c38a4fd4c38a05c4c389d144c4895b04c388f84cc3888af4c3881184c387a664c486f274c386483cc385882cc384ca54c483b6bcc3829b5cc33b158a2b2f0609bc000000002328814e2e80c9bc171428de0b868070 ([]))
private theorem nin8:NarrowFour 10 7 153000 56968 921777 1871 4382280176906445199275:=by
 have hp:pageMix 10 7 153000 56968 921777 1871 0 9955638 nq8a=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6y:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4382280176906445199275 1310710 1815750 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0x9a026a4c49c0ab242aa6ed31664f688a3a3a0b3fcaa9b5d5e98795607e05f61fd2a46c17de5e16ceb02ba21ee4ca1a983596c1cb6a1c7af116326690b5a56d971466110b144c899cdc394742798d32175a231e64ff6e4c7b08898ef0659cc698a87c91eb470c63ce20cc3a260730a387615e4f8560728f8966c5a) Kq
private theorem nl6z:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4382280176906445199275 1815750 1950000 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 6 0x9ea67cb8582289502387704be779d2735bd60c3a8af1d69c89d1d50e3da9315eb2b6744986715a0b6297b0eda0ad9cbafa9b8eda0e7339f3992b2718e4e6b24679f0e1c16f4ac9c0c2c) Kq
theorem npG2:LinearBand 10 7 1950000:=
 ⟨_,_,_,_,_,nin8,(nl6y.join nl6z)⟩
private def nq8b:List Node:=unpackNodes 113 0 9 19 64 1 11179244 0xe4bffc5e323bc5e1d17c65980c7186152e3dda05c5afe0b542ba7a00d9ac3c6d6e2dc52a99400a9b6b54d18d3c57c77ce3527b872cb661c5c7fa3c5c4a45c6c0557c54ba047170734e3b77f1c58f54354238ce01ad42bc5a7909c520bc40080b6b549b27bc6596d2e23a6bc728c54dc584501c532b247231138712fdb4722e2e8712ce1a722b2747129c5e7227fe071268847224b38712329c722148e711fab8721dbf6711c0f6721a19071185747216584711485c72127f671109dc720e91e7109d1072000007100000720000071000007200000713447872334b670 (unpackNodes 113 95988 11 21 40 21517 23286922 0x9245acdf922744de92269cde9225e4de922514de92244cde922364de92226cde922164de92204cde921f14de921dccde921c64de921ad4de921934de92175cde92155cde92132cde9210c4de920e1cde91062cde8b86ccde8b0f6cde8a8b64de89f8f4de8971fcdf889fccde87d3b4de86ee14de85ea8cde84c414de837454de3b443a362f4059c600000000232259542e8989c5171e18e30b788072 ([]))
private theorem nin9:NarrowFour 11 7 153000 58245 925562 1665 4996145208453680067081:=by
 have hp:pageMix 11 7 153000 58245 925562 1665 0 11178780 nq8b=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6A:Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 4996145208453680067081 1441781 1990000 0 7:=
 agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xa73fc7be0143365e4207975be987a7049428b473d081de457a502e8ad82ecee7249e75acfe8e56514133963ee1269cd548a27b40a79165c0bc496718296855e4d42ba2d8e81249be776a02280f197eb49d148e6d98ca7cae86ff0a95848d451afae29d59b65d1abed6aa51068ef026a0c9affcff48ed55f990693) Kq
theorem npG3:LinearBand 11 7 1990000:=
 ⟨_,_,_,_,_,nin9,nl6A⟩
private def nq8c:List Node:=unpackNodes 115 0 9 19 64 1 11710952 0xe6163cbe4c81cce2919cb5a3fe738662ce5def55ccb0665582bf7600da639ccd77d3cb2adac00aa4e959d1e6bcb7c536e5527b473cbd77ccc7ecfcbc471fccc0005cb4bb7a7370352e6b6df3cb8e9af582333200acaa7cca6891cb20a0e007ff1559999d1cb58ee0e639ce8738ae0bcb82cc1cb3208273309f8732f2ec732db5c732c044722aad073291bc73278287325b8272243a4732289e7320d22731ef14721d4ee731b8207319aea7317d527315de4721412c731228a7310398730e372720a540730000073000007300000720000073000007334ed27333f3a71 (unpackNodes 115 97021 11 21 40 21828 23800345 0x9459e4f0945934f0943ac4ef9457bcf09456ecf094384cef945514f094541cf0943544ef9451dcf0945094f0943174ef944dbcf0942e64ef944a54f0944874f0942894ef944404f0944174f08f204cef8da87cf08d341cf08c979cef8c2634f08b6d04ef8ada6cf08a175cf089214cef88476cf0873224f085dce4ef84923cf03bba0a3e2f8f31cc00000000234c69582ee919cc172378e50b78f873 ([]))
private theorem nio0:NarrowFour 12 7 153000 59085 925158 1781 5414532964857322156591:=by
 have hp:pageMix 12 7 153000 59085 925158 1781 0 11710488 nq8c=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6B:Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5414532964857322156591 1572852 2050000 0 7:=
 agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xae62aabd32b5a44f36e7d1f3eb434330d51cf0af4db9ebf17abb6aa6de372f8bf36078d97ea8d93fcf745af9d4d89d9ae0a950fa574fe44c7d3e474f652a05fdf88bd653984f91cc12ea6de3611cbc039a13dc71132295a9017166d024e0f71baf81a40407a01ba541b94626c68ea814c2708a5d5248d1899a367) Kq
private theorem nl6C:Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5414532964857322156591 2050000 2120000 0 7:=
 agreeS (xs:=ticketRows 152988 1781 64 0 0 2 0xb1152689f24de3803748164febeefad362e97b6f4dd1fd087) Kq
theorem npG4:LinearBand 12 7 2120000:=
 ⟨_,_,_,_,_,nio0,(nl6B.join nl6C)⟩
private def nq8d:List Node:=unpackNodes 1 0 10 19 64 1 12037529 0x7393191b951bc8cb6298e888334aef093991ac95dba25914474dc747236cee2918ac178e758201d2d41d9233ebc45714ddb9d39b0da46c987f22802be00317d448d83836464bde473b8b1257ae1afc8d1f68dd1238a03a56d9091a9f0548c414487380c44e94d4e5919647aab874804e98ba8d23419fd914c96f9d261720e82f45e7416e553a0b11e1d05578ce82955a7493c643a097a81d0487f8e8228e274106ab3a07cda1d23a994e81b7f4740cd5b3a05f471d02be48e81422274891093a040c99d01c7e4e80a90274000003a000001d200000e80000074000003a0d6611d069b20e7 (unpackNodes 116 97590 11 21 41 21569 23747217 0x96b635049697b5039696dd039695f5039694fd039693fd039692e5039691bd0396ae2d04968f1503968d9d03968c0503968a450396886d0396865d0396841d03969f5d04967efd03967bfd039678bd03953d95038f2d6d038ea86d038e1575038d7295038cd94d048bf335038b10f5038a129d0388f3ad0387ae8d03863ca5033c9bd2483026a9d30000000023e9c95f2f7b41d31791d8ea0ba210752eba21d3 ([]))
private theorem nio1:NarrowFour 13 7 153000 59963 922174 1721 5822425789726045969135:=by
 have hp:pageMix 13 7 153000 59963 922174 1721 0 12037064 nq8d=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6D:Coverage 13 7 153000 59963 59963 59963 7 7 922174 1721 5822425789726045969135 1703923 2160000 0 7:=
 agreeS (xs:=ticketRows 152987 1721 64 0 0 9 0x2dfda71fc07d40100e5a0f57fb6dd9a90ef9369a639682207ed722b6ac9e19d57106201abfb34d9eac1b7a89cd4107ca406c6eaae8bc5239b55041e8d9ab0371434b2e5fe4149277c8ceb91552b1139a4ab5249d352cac53c9b992fb946e48871e092a59eccab95d552a5329b5437) Kq
theorem npG5:LinearBand 13 7 2160000:=
 ⟨_,_,_,_,_,nio1,nl6D⟩
private def nq8e:List Node:=unpackNodes 1 0 10 19 64 1 13233263 0x73e2c95396bdca8b5260ec88838b3708e5952c6c83b65912477dbeed2a6c8ad950aa380eb5646dddd2d132a3e3735914bbb1df96aee53c76c329802a60030e3aca97d862534add276b7b8d59ad3a54a719cf5dc22e163bd4ff99528e43ca63fc74767d680eecb2b995159a0ac870a80ee872e72a3f5f094cc1af9dc5e020ee2d5ee76960bb3b8aa5c9dc51c98ed278387712f753b890b41da45658ee20e7e768faeb3b876a31dc37a28ed1a300770c3533b85a229da29a4cee12fe477088a63b43d2f9dc1abd4ed0b8ae77004003b800001da00000ee0000077000003b4db8f1dc6be04ec (unpackNodes 118 97607 11 21 42 21479 24295430 0x9a6a25229a693d229a683d229a6725229a6605229a64cd229a637d229a6215229a608d229a5eed229a5d2d229a5b3d229a592d229a56e5229a5475229a51cd229a4ed5229a4b952297571d2292c8b52292491d2291bd0d229122ed229078d5228fbca5228eebad228e02f5228cfef5228bdb55228a932d2289207522877bf5223d336257309559df00000000244d29692fba69de179db8ef0be2d87a2efb21df2e52c9dd ([]))
private theorem nio2:NarrowFour 14 7 153000 61371 988884 1896 6617136426784392305608:=by
 have hp:pageMix 14 7 153000 61371 988884 1896 0 13232799 nq8e=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6E:Coverage 14 7 153000 61371 61371 61371 7 7 988884 1896 6617136426784392305608 1834994 2280000 0 7:=
 agreeS (xs:=ticketRows 152986 1896 64 0 0 7 0x31790501416936f64a4a2ca3fc33797639e5edeba29287509f0234a6da2431c7989ea0de0fbf8d91bd7ff79d4a30681f16af4f8f3786a39080cc19fa8aabaeee52a93ea60392f67b53e6dd6568f15ce8d60cda9d847d) Kq
theorem npG6:LinearBand 14 7 2280000:=
 ⟨_,_,_,_,_,nio2,nl6E⟩
private def nq8f:List Node:=unpackNodes 1 0 10 19 64 1 13034893 0x2e7be3c22ef72d7cc0665bb68baf196b0a1e3852b4b9bcf725c2bc743bd7da47935fb3cb70049d6a54b8678e89a897333d7cb600ac000c91dd2e6229896d355d1e2e510d6abac3d2e4899e788906a8f35ef4e5ca8fc32d908941e206493c7372e65c598aeb49d46e3ca30964b9070c65b323d2789864e3c4bd3a9e25b97cf12c41a789541a3c000b1800522c8f12775a7892e6d3c48fe51e044d50f120ade788f7543c474839e236a20f1197b8788bd033c456a71e0002c00013da27888ef13c0400e9e21c220f10bbb478800003c400001e200000f10000078800003c4de679e26d424ef (unpackNodes 121 100794 11 21 43 21167 23939271 0x9c5b8d339c5ab5339c3c15329c58d5339c3a15329c56ad339c37c5329c543d339c351d329c5155339c320d329c4e05339c2e65329c4a15339c2a25329c456d339c2505329c3fcd3398d815329505cd33946e6d329403a5339352cd3292cab53391f8ed32914ad53390698d338f5245328e5315338cf98d328bac653389f8c5323e37ca5d316d51e40000000024c3f16b30b0b1e4180040f10bfbb87a2fc351e32f68f1e42eedd9e4 ([]))
private theorem nio3:NarrowFour 15 7 153000 62208 947067 1921 6946752714853422401255:=by
 have hp:pageMix 15 7 153000 62208 947067 1921 0 13034429 nq8f=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6F:Coverage 15 7 153000 62208 62208 62208 7 7 947067 1921 6946752714853422401255 1966065 2320000 0 7:=
 agreeS (xs:=ticketRows 152985 1921 64 0 0 3 0x334d74eabaab56da89f23667fc9729293585f3ae627c8869df1b157d853be6b3f4bea12296) Kq
theorem npG7:LinearBand 15 7 2320000:=
 ⟨_,_,_,_,_,nio3,nl6F⟩
private def nq8g:List Node:=unpackNodes 1 0 10 19 64 1 13275231 0x2fc163da3fbb2ebd967e6bbb906f79780d1f39f8bcd9c94fe6b2d01a3d5a7b37c779614d70780973577687c6bbd59b34b3dcd400acc00cf37f36652979ad3e559eeec5c974c088d364abdc7b894a78f969f526cae53735910861ee16fcbe14123a6c5c488b91e2c43e242d54d90faea6b340487c192883dcc32f1ee5e7d0f72dd7c7c15ef23d800b280054cc4f728b9c7b9396a3e095231ee470c8f721bcc7b900633e0784d1ee386c0f71a5247b8c3483dc59e81ee002c4001483e7b894563dc42351ee1d330f80bc787b800003dc00001ee00000f8000007b800003dce3ed1ee7070cf6 (unpackNodes 1 807 11 21 44 21720 24510467 0xacf825d1acd96dd0acf625d1acd755d0acf3e5d1acd4edd0acf14dd1acd21dd0acee55d1acceedd0acead5d1accb2dd0ace6c5d1acc6bdd0ace1fdd1acc17dd0acdc3dd1acbb3dd0acd54dd1acb395d0aafc55d1a46d55d0a3f2f5d1a33085d0a2945dd1a1abd5d0a0e365d19fc8a5d09ec57dd19d676dd09c1505d19a5b45d04c9af2e93f604a6c0c6e607a327b91f13e86ba6b252ea17218f038f93dafaa6b3d3a1a6b000000003cd6126c ([]))
private theorem nio4:NarrowFour 16 7 153000 63836 836970 1841 7659014566456375322872:=by
 have hp:pageMix 16 7 153000 63836 836970 1841 0 13274767 nq8g=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6G:Coverage 16 7 153000 63836 63836 63836 7 7 836970 1841 7659014566456375322872 2097136 2380000 0 7:=
 agreeS (xs:=ticketRows 152984 1841 64 0 0 2 0xdb3d0656ac7c192d37291437f60ad0e22ea229b40dca356df) Kq
theorem npG8:LinearBand 16 7 2380000:=
 ⟨_,_,_,_,_,nio4,nl6G⟩
private def nq8h:List Node:=unpackNodes 1 0 10 19 64 1 14213604 0x2ff1d3ee3f70af7db30678bb9fcfc1773c1fba020cf1c9f36782cd683e5a43a7eb79064f106a357a573d67eeb23e9df485bcee00a8400cdef93c646bb9dd3abc1f6eac457cbe5753bca20b7e4926f0fd656b678abe653b90ba61f60f16bf53bb7a785a92ebc9da033f6374acf109d9a7732e127e9897d3f0beac1f85c3dcfc2c8bc7e156353ec00aa800529f8fc27a787e12fc13f091099f8450bcfc20a2e7d801020007be91f83a570fc1b56c7e0cbe73f05e769f82b730fc13d0a7e08f1d3f03fc99f81bfb4fc0c0587e007fe3f000001f800000fc000007e000003f0e8461f872a50fb (unpackNodes 1 795 11 21 44 22141 25356310 0xb04a7deeb02b45edb04765eeb027f5edb0261dedb041e5eeb02215edb01fd5edb03b1deeb01acdedb017fdedb032a5eeb0119dedb00e0dedb027d5eeb005d5edb00135edb019bdeeaff66dedaff02dedb006fdeeafe195edafd90dedafed15eeaf2455eda3bfb5eda2df35eea1aa5deda06efded9f2705ee9d7b85ed9bb58ded4d2ae2f73fd88a780c95987d32c4c1fa3eee8a77257d697a190058fd3e1e52783d6d0a76000000003d179a78 ([]))
private theorem nio5:NarrowFour 17 7 153000 65072 831650 1645 8510739476081784182226:=by
 have hp:pageMix 17 7 153000 65072 831650 1645 0 14213140 nq8h=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nl6H:Coverage 17 7 153000 65072 65072 65072 7 7 831650 1645 8510739476081784182226 2228207 2480000 0 7:=
 agreeS (xs:=[⟨145079,2300,2479999,16797784708529466687,0⟩]) Kq
theorem npG9:LinearBand 17 7 2480000:=
 ⟨_,_,_,_,_,nio5,nl6H⟩
end Aster71.Bevel
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
theorem Trace.haltSlope{v:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hp:FlexibleCoverage H.totalDegree (Raw.index H) (131071*H.totalDegree) j v v)
  (hv:topSlope H-H.totalDegree=v)
  (ht:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 have hm:=altitude_degree d hh.prime.ne_zero
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short hm
   ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) ht hv.ge hv.le
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (full_width hh hu) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
open Aster71.Swell Aster71.Bevel
def excludedSlope(_b _u _g:ℕ):Prop:=False
theorem slope_bound{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H)(hi:Inside H D.natDegree):
  ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree):=by
 exact fun he=>he
def newFloor(b u:ℕ):ℕ:=widthFloor b u
theorem width_union{b u h:ℕ}(_hp:Pending b u h):
  newFloor b u=widthFloor b u∨RegionPlan b u (newFloor b u) (131071*b) (altEnd b u):=
 .inl rfl
def linearCase(b u:ℕ):Prop:=
 (u=6∧b=17)∨(u=7∧9≤b∧b≤17)
theorem linear_plan{b u:ℕ}(h:linearCase b u):
  LinearBand b u (altEnd b u):=by
 rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩
 · exact npG1
 interval_cases b
 · exact npH0
 · exact npG2
 · exact npG3
 · exact npG4
 · exact npG5
 · exact npG6
 · exact npG7
 · exact npG8
 · exact npG9
open MvPolynomial in
def linearMixed(H:Form baseK):Prop:=
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 Clipped.endWeight P≤1∧pderiv 2 (pderiv 3 P)≠0
/-- Restrict the unresolved case by the certified slopes and widths.
When the multiplicity estimate applies, rule out linear mixed forms too. -/
def Restricted(H:Form baseK)(h:ℕ):Prop:=
 Inside H h ∧
 ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) ∧
 newFloor H.totalDegree (Raw.index H)< measuredWidth H ∧
 (linearCase H.totalDegree (Raw.index H)→ ¬ linearMixed H)
def Residual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   Restricted H D.natDegree→False
theorem restricted_of_trace{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H):Restricted H D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(Swell.bounds hh.band).2.2.2.1
 have hi:=inside_of_trace τ g hh
 refine⟨hi,slope_bound τ g hh hi,?_,?_⟩
 · rcases width_union hi.1 with he | hp
   · rw[he]
     exact hi.2.2.2
   by_contra! hw
   have hm:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
   exact τ.haltRegion g hh hu hp hw ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm)
    hi.2.2.1
 · intro hc hm
   have h₇:Raw.index H=6∨Raw.index H=7:=hc.imp And.left And.left
   exact τ.haltFlexibleNarrowFour g hh hu h₇ hm.1 hm.2 τ.short (linear_plan hc) hi.2.2.1
theorem interior_of_residual(done:Residual):Interior:=by
 intro f D S R H τ g hh _
 exact done τ g hh (restricted_of_trace τ g hh)
end Peak7114Low
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Peak7114Low
open Aster71.Step14 Aster71.Swell
def nad9(b u r t:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→Ready14 b u r t g (altStart b u) (altEnd b u)
def na0z(b u:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→ PlainReady14 b u g (altStart b u) (altEnd b u)
theorem nz7d:nad9 2 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk6n
 · exact .fixed nk6o
 · exact .fixed nk6p
 · exact .fixed nk6q
 · exact .fixed nk6r
 · exact .fixed nk6s
 · exact .fixed nk6t
theorem nz7I:nad9 2 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlg9
 · exact .fixed nlh0
 · exact .fixed nlh1
 · exact .fixed nlh2
 · exact .fixed nlh3
 · exact .fixed nlh4
 · exact .fixed nlh5
theorem nz7e:nad9 3 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk6u
 · exact .fixed nk6v
 · exact .fixed nk6w
 · exact .fixed nk6x
 · exact .fixed nk6y
 · exact .fixed nk6z
 · exact .fixed nk6A
theorem nz7J:nad9 3 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlh6
 · exact .fixed nlh7
 · exact .fixed nlh8
 · exact .fixed nlh9
 · exact .fixed nli0
 · exact .fixed nli1
 · exact .fixed nli2
theorem nz7f:nad9 3 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk6B
 · exact .fixed nk6C
 · exact .fixed nk6D
 · exact .fixed nk6E
 · exact .fixed nk6F
 · exact .fixed nk6G
 · exact .fixed nk6H
theorem nz7K:nad9 3 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nli3
 · exact .fixed nli4
 · exact .fixed nli5
 · exact .fixed nli6
 · exact .fixed nli7
 · exact .fixed nli8
 · exact .fixed nli9
theorem nz7g:nad9 4 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk6I
 · exact .fixed nk6J
 · exact .fixed nk6K
 · exact .fixed nk6L
 · exact .fixed nk6M
 · exact .fixed nk6N
 · exact .fixed nk6O
theorem nz7L:nad9 4 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlj0
 · exact .fixed nlj1
 · exact .fixed nlj2
 · exact .fixed nlj3
 · exact .fixed nlj4
 · exact .fixed nlj5
 · exact .fixed nlj6
theorem nz7h:nad9 4 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk6P
 · exact .fixed nk6Q
 · exact .fixed nk6R
 · exact .fixed nk6S
 · exact .fixed nk6T
 · exact .fixed nk6U
 · exact .fixed nk6V
theorem nz7M:nad9 4 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlj7
 · exact .fixed nlj8
 · exact .fixed nlj9
 · exact .fixed nlk0
 · exact .fixed nlk1
 · exact .fixed nlk2
 · exact .fixed nlk3
theorem nz7i:nad9 5 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk6W
 · exact .fixed nk6X
 · exact .fixed nk6Y
 · exact .fixed nk6Z
 · exact .fixed nk60
 · exact .fixed nk61
 · exact .fixed nk62
theorem nz7N:nad9 5 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlk4
 · exact .fixed nlk5
 · exact .fixed nlk6
 · exact .fixed nlk7
 · exact .fixed nlk8
 · exact .fixed nlk9
 · exact .fixed nll0
theorem nz7j:nad9 5 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk63
 · exact .fixed nk64
 · exact .fixed nk65
 · exact .fixed nk66
 · exact .fixed nk67
 · exact .fixed nk68
 · exact .fixed nk69
theorem nz7O:nad9 5 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nll1
 · exact .fixed nll2
 · exact .fixed nll3
 · exact .fixed nll4
 · exact .fixed nll5
 · exact .fixed nll6
 · exact .fixed nll7
theorem nz7k:nad9 6 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk7a
 · exact .fixed nk7b
 · exact .fixed nk7c
 · exact .fixed nk7d
 · exact .both rfl Dp nk7g nk7h nk7j nk7k
 · exact .pair nk7f nk7i
 · exact .fixed nk7e
theorem nz7P:nad9 6 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlm1 nlm5
 · exact .pair nlm2 nlm6
 · exact .pair nlm3 nlm7
 · exact .pair nlm4 nlm8
 · exact .fixed nll8
 · exact .fixed nll9
 · exact .fixed nlm0
theorem nz7l:nad9 6 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk7l
 · exact .fixed nk7m
 · exact .fixed nk7n
 · exact .fixed nk7o
 · exact .fixed nk7p
 · exact .fixed nk7q
 · exact .fixed nk7r
theorem nz7Q:nad9 6 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlm9
 · exact .fixed nln0
 · exact .fixed nln1
 · exact .fixed nln2
 · exact .fixed nln3
 · exact .fixed nln4
 · exact .fixed nln5
theorem nz7m:nad9 7 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk7s
 · exact .fixed nk7t
 · exact .fixed nk7u
 · exact .both rfl Dp nk7v nk7z nk7D nk7H
 · exact .both rfl Dp nk7w nk7A nk7E nk7I
 · exact .both rfl Dp nk7x nk7B nk7F nk7J
 · exact .both rfl Dp nk7y nk7C nk7G nk7K
theorem nz7R:nad9 7 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nln6
 · exact .fixed nln7
 · exact .pair nlo1 nlo3
 · exact .pair nlo2 nlo4
 · exact .fixed nln8
 · exact .fixed nln9
 · exact .fixed nlo0
theorem nz7n:nad9 7 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk7L
 · exact .fixed nk7M
 · exact .fixed nk7N
 · exact .fixed nk7O
 · exact .fixed nk7P
 · exact .fixed nk7Q
 · exact .fixed nk7R
theorem nz7S:nad9 7 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlo5
 · exact .fixed nlo6
 · exact .pair nlp0 nlp2
 · exact .pair nlp1 nlp3
 · exact .fixed nlo7
 · exact .fixed nlo8
 · exact .fixed nlo9
theorem nz7o:nad9 8 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk7S nk7Z nk76 nk8d
 · exact .both rfl Dp nk7T nk70 nk77 nk8e
 · exact .both rfl Dp nk7U nk71 nk78 nk8f
 · exact .both rfl Dp nk7V nk72 nk79 nk8g
 · exact .both rfl Dp nk7W nk73 nk8a nk8h
 · exact .both rfl Dp nk7X nk74 nk8b nk8i
 · exact .both rfl Dp nk7Y nk75 nk8c nk8j
theorem nz7T:nad9 8 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlp4
 · exact .fixed nlp5
 · exact .fixed nlp6
 · exact .fixed nlp7
 · exact .fixed nlp8
 · exact .fixed nlp9
 · exact .fixed nlq0
theorem nz7p:nad9 8 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk8k
 · exact .fixed nk8l
 · exact .fixed nk8m
 · exact .fixed nk8n
 · exact .fixed nk8o
 · exact .fixed nk8p
 · exact .fixed nk8q
theorem nz7U:nad9 8 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlq1
 · exact .fixed nlq2
 · exact .fixed nlq3
 · exact .fixed nlq4
 · exact .fixed nlq5
 · exact .fixed nlq6
 · exact .fixed nlq7
theorem nz7q:nad9 9 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk8r nk8y nk8F nk8M
 · exact .both rfl Dp nk8s nk8z nk8G nk8N
 · exact .both rfl Dp nk8t nk8A nk8H nk8O
 · exact .both rfl Dp nk8u nk8B nk8I nk8P
 · exact .both rfl Dp nk8v nk8C nk8J nk8Q
 · exact .both rfl Dp nk8w nk8D nk8K nk8R
 · exact .both rfl Dp nk8x nk8E nk8L nk8S
theorem nz7V:nad9 9 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlq8
 · exact .fixed nlq9
 · exact .fixed nlr0
 · exact .fixed nlr1
 · exact .fixed nlr2
 · exact .fixed nlr3
 · exact .fixed nlr4
theorem nz7r:nad9 9 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk8T
 · exact .fixed nk8U
 · exact .fixed nk8V
 · exact .fixed nk8W
 · exact .fixed nk8X
 · exact .both rfl Dp nk8Z nk80 nk81 nk82
 · exact .fixed nk8Y
theorem nz7W:nad9 9 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlr5
 · exact .fixed nlr6
 · exact .fixed nlr7
 · exact .fixed nlr8
 · exact .fixed nlr9
 · exact .fixed nls0
 · exact .fixed nls1
theorem nz8d:nad9 9 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlP8
 · exact .fixed nlP9
 · exact .fixed nlQ0
 · exact .fixed nlQ1
 · exact .fixed nlQ2
 · exact .fixed nlQ3
 · exact .fixed nlQ4
 · exact .fixed nlQ5
theorem nz8e:nad9 9 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlQ6 nlR4
 · exact .pair nlQ7 nlR5
 · exact .pair nlQ8 nlR6
 · exact .pair nlQ9 nlR7
 · exact .pair nlR0 nlR8
 · exact .pair nlR1 nlR9
 · exact .pair nlR2 nlS0
 · exact .pair nlR3 nlS1
theorem nz6Z:nad9 10 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk1Y nk15 nk2c nk2j
 · exact .both rfl Dp nk1Z nk16 nk2d nk2k
 · exact .both rfl Dp nk10 nk17 nk2e nk2l
 · exact .both rfl Dp nk11 nk18 nk2f nk2m
 · exact .both rfl Dp nk12 nk19 nk2g nk2n
 · exact .both rfl Dp nk13 nk2a nk2h nk2o
 · exact .both rfl Dp nk14 nk2b nk2i nk2p
theorem nz7s:nad9 10 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk83
 · exact .fixed nk84
 · exact .fixed nk85
 · exact .fixed nk86
 · exact .fixed nk87
 · exact .fixed nk88
 · exact .fixed nk89
theorem nz60:nad9 10 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk2q nk2x nk2E nk2L
 · exact .both rfl Dp nk2r nk2y nk2F nk2M
 · exact .both rfl Dp nk2s nk2z nk2G nk2N
 · exact .both rfl Dp nk2t nk2A nk2H nk2O
 · exact .both rfl Dp nk2u nk2B nk2I nk2P
 · exact .both rfl Dp nk2v nk2C nk2J nk2Q
 · exact .both rfl Dp nk2w nk2D nk2K nk2R
theorem nz7t:nad9 10 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk9a
 · exact .fixed nk9b
 · exact .fixed nk9c
 · exact .fixed nk9d
 · exact .fixed nk9e
 · exact .fixed nk9f
 · exact .fixed nk9g
theorem nz7X:nad9 10 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nls2
 · exact .fixed nls3
 · exact .fixed nls4
 · exact .fixed nls5
 · exact .fixed nls6
 · exact .fixed nls7
 · exact .fixed nls8
 · exact .fixed nls9
theorem nz7Y:nad9 10 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlt0 nlt8
 · exact .pair nlt1 nlt9
 · exact .pair nlt2 nlu0
 · exact .pair nlt3 nlu1
 · exact .pair nlt4 nlu2
 · exact .pair nlt5 nlu3
 · exact .pair nlt6 nlu4
 · exact .pair nlt7 nlu5
theorem nz61:nad9 11 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk2S nk2Z nk26 nk3d
 · exact .both rfl Dp nk2T nk20 nk27 nk3e
 · exact .both rfl Dp nk2U nk21 nk28 nk3f
 · exact .both rfl Dp nk2V nk22 nk29 nk3g
 · exact .both rfl Dp nk2W nk23 nk3a nk3h
 · exact .both rfl Dp nk2X nk24 nk3b nk3i
 · exact .both rfl Dp nk2Y nk25 nk3c nk3j
theorem nz7u:nad9 11 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nk9k nk9o
 · exact .pair nk9l nk9p
 · exact .pair nk9m nk9q
 · exact .pair nk9n nk9r
 · exact .fixed nk9h
 · exact .fixed nk9i
 · exact .fixed nk9j
theorem nz62:nad9 11 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk3k nk3r nk3y nk3F
 · exact .both rfl Dp nk3l nk3s nk3z nk3G
 · exact .both rfl Dp nk3m nk3t nk3A nk3H
 · exact .both rfl Dp nk3n nk3u nk3B nk3I
 · exact .both rfl Dp nk3o nk3v nk3C nk3J
 · exact .both rfl Dp nk3p nk3w nk3D nk3K
 · exact .both rfl Dp nk3q nk3x nk3E nk3L
theorem nz7v:nad9 11 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk9s
 · exact .fixed nk9t
 · exact .fixed nk9u
 · exact .pair nk9y nk9z
 · exact .fixed nk9v
 · exact .fixed nk9w
 · exact .fixed nk9x
theorem nz7Z:nad9 11 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlu6
 · exact .fixed nlu7
 · exact .fixed nlu8
 · exact .fixed nlu9
 · exact .fixed nlv0
 · exact .fixed nlv1
 · exact .fixed nlv2
 · exact .fixed nlv3
theorem nz70:nad9 11 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlv4 nlw2
 · exact .pair nlv5 nlw3
 · exact .pair nlv6 nlw4
 · exact .pair nlv7 nlw5
 · exact .pair nlv8 nlw6
 · exact .pair nlv9 nlw7
 · exact .pair nlw0 nlw8
 · exact .pair nlw1 nlw9
theorem nz63:nad9 12 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk3M nk3T nk30 nk37
 · exact .both rfl Dp nk3N nk3U nk31 nk38
 · exact .both rfl Dp nk3O nk3V nk32 nk39
 · exact .both rfl Dp nk3P nk3W nk33 nk4a
 · exact .both rfl Dp nk3Q nk3X nk34 nk4b
 · exact .both rfl Dp nk3R nk3Y nk35 nk4c
 · exact .both rfl Dp nk3S nk3Z nk36 nk4d
theorem nz7w:nad9 12 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nk9D nk9H
 · exact .pair nk9E nk9I
 · exact .pair nk9F nk9J
 · exact .pair nk9G nk9K
 · exact .fixed nk9A
 · exact .fixed nk9B
 · exact .fixed nk9C
theorem nz64:nad9 12 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk4e nk4l nk4s nk4z
 · exact .both rfl Dp nk4f nk4m nk4t nk4A
 · exact .both rfl Dp nk4g nk4n nk4u nk4B
 · exact .both rfl Dp nk4h nk4o nk4v nk4C
 · exact .both rfl Dp nk4i nk4p nk4w nk4D
 · exact .both rfl Dp nk4j nk4q nk4x nk4E
 · exact .both rfl Dp nk4k nk4r nk4y nk4F
theorem nz7x:nad9 12 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk9L
 · exact .fixed nk9M
 · exact .fixed nk9N
 · exact .fixed nk9O
 · exact .fixed nk9P
 · exact .fixed nk9Q
 · exact .fixed nk9R
theorem nz71:nad9 12 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlx0
 · exact .fixed nlx1
 · exact .fixed nlx2
 · exact .pair nlx7 nlx8
 · exact .fixed nlx3
 · exact .fixed nlx4
 · exact .fixed nlx5
 · exact .fixed nlx6
theorem nz72:nad9 12 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlx9 nly7
 · exact .pair nly0 nly8
 · exact .pair nly1 nly9
 · exact .pair nly2 nlz0
 · exact .pair nly3 nlz1
 · exact .pair nly4 nlz2
 · exact .pair nly5 nlz3
 · exact .pair nly6 nlz4
theorem nz65:nad9 13 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk4G nk4N nk4U nk41
 · exact .both rfl Dp nk4H nk4O nk4V nk42
 · exact .both rfl Dp nk4I nk4P nk4W nk43
 · exact .both rfl Dp nk4J nk4Q nk4X nk44
 · exact .both rfl Dp nk4K nk4R nk4Y nk45
 · exact .both rfl Dp nk4L nk4S nk4Z nk46
 · exact .both rfl Dp nk4M nk4T nk40 nk47
theorem nz7y:nad9 13 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk9S
 · exact .pair nk9W nk9Z
 · exact .pair nk9X nk90
 · exact .pair nk9Y nk91
 · exact .fixed nk9T
 · exact .fixed nk9U
 · exact .fixed nk9V
theorem nz66:nad9 13 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp nk48 nk5f nk5m nk5t
 · exact .both rfl Dp nk49 nk5g nk5n nk5u
 · exact .both rfl Dp nk5a nk5h nk5o nk5v
 · exact .both rfl Dp nk5b nk5i nk5p nk5w
 · exact .both rfl Dp nk5c nk5j nk5q nk5x
 · exact .both rfl Dp nk5d nk5k nk5r nk5y
 · exact .both rfl Dp nk5e nk5l nk5s nk5z
theorem nz7z:nad9 13 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk92
 · exact .fixed nk93
 · exact .fixed nk94
 · exact .pair nk98 nk99
 · exact .fixed nk95
 · exact .fixed nk96
 · exact .fixed nk97
theorem nz73:nad9 13 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlz5 nlA3
 · exact .pair nlz6 nlA4
 · exact .pair nlz7 nlA5
 · exact .pair nlz8 nlA6
 · exact .pair nlz9 nlA7
 · exact .pair nlA0 nlA8
 · exact .pair nlA1 nlA9
 · exact .pair nlA2 nlB0
theorem nz74:nad9 13 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlB1 nlB9
 · exact .pair nlB2 nlC0
 · exact .pair nlB3 nlC1
 · exact .pair nlB4 nlC2
 · exact .pair nlB5 nlC3
 · exact .pair nlB6 nlC4
 · exact .pair nlB7 nlC5
 · exact .pair nlB8 nlC6
theorem nz67:nad9 14 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk5A
 · exact .fixed nk5B
 · exact .fixed nk5C
 · exact .pair nk5E nk5H
 · exact .pair nk5F nk5I
 · exact .pair nk5G nk5J
 · exact .fixed nk5D
theorem nz7A:nad9 14 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nla0
 · exact .fixed nla1
 · exact .fixed nla2
 · exact .fixed nla3
 · exact .fixed nla4
 · exact .fixed nla5
 · exact .fixed nla6
theorem nz68:nad9 14 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk5K
 · exact .fixed nk5L
 · exact .pair nk5N nk5R
 · exact .pair nk5O nk5S
 · exact .pair nk5P nk5T
 · exact .pair nk5Q nk5U
 · exact .fixed nk5M
theorem nz7B:nad9 14 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nla7
 · exact .fixed nla8
 · exact .pair nlb0 nlb4
 · exact .pair nlb1 nlb5
 · exact .pair nlb2 nlb6
 · exact .pair nlb3 nlb7
 · exact .fixed nla9
theorem nz75:nad9 14 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlC7
 · exact .fixed nlC8
 · exact .fixed nlC9
 · exact .pair nlD2 nlD5
 · exact .pair nlD3 nlD6
 · exact .pair nlD4 nlD7
 · exact .fixed nlD0
 · exact .fixed nlD1
theorem nz8f:na0z 14 7:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlS2 nlT0
 · exact .pair nlS3 nlT1
 · exact .pair nlS4 nlT2
 · exact .pair nlS5 nlT3
 · exact .pair nlS6 nlT4
 · exact .pair nlS7 nlT5
 · exact .pair nlS8 nlT6
 · exact .pair nlS9 nlT7
theorem nz76:nad9 14 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlD8 nlE6
 · exact .pair nlD9 nlE7
 · exact .pair nlE0 nlE8
 · exact .pair nlE1 nlE9
 · exact .pair nlE2 nlF0
 · exact .pair nlE3 nlF1
 · exact .pair nlE4 nlF2
 · exact .pair nlE5 nlF3
theorem nz6Y:na0z 15 5:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk1Q
 · exact .fixed nk1R
 · exact .fixed nk1S
 · exact .pair nk1W nk1X
 · refine .crest ?_
   intro d hd hb
   have hmin:14≤d:=by omega
   interval_cases d
   · exact nk1T
   · exact nk1U
 · refine .crest ?_
   intro d hd hb
   have hmin:15≤d:=by omega
   interval_cases d<;>first | exact nk1V
theorem nz69:nad9 15 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk5V
 · exact .fixed nk5W
 · exact .fixed nk5X
 · exact .fixed nk5Y
 · exact .fixed nk5Z
 · exact .fixed nk50
 · exact .fixed nk51
theorem nz7C:nad9 15 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlb8
 · exact .fixed nlb9
 · exact .fixed nlc0
 · exact .fixed nlc1
 · exact .fixed nlc2
 · exact .fixed nlc3
 · exact .fixed nlc4
theorem nz7a:nad9 15 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk52
 · exact .fixed nk53
 · exact .fixed nk54
 · exact .fixed nk55
 · exact .fixed nk56
 · exact .fixed nk57
 · exact .fixed nk58
theorem nz7D:nad9 15 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlc5
 · exact .fixed nlc6
 · exact .pair nlc9 nld2
 · exact .pair nld0 nld3
 · exact .pair nld1 nld4
 · exact .fixed nlc7
 · exact .fixed nlc8
theorem nz77:nad9 15 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlF4
 · exact .fixed nlF5
 · exact .fixed nlF6
 · exact .fixed nlF7
 · exact .fixed nlF8
 · exact .fixed nlF9
 · exact .fixed nlG0
 · exact .fixed nlG1
theorem nz8g:na0z 15 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlT8
 · exact .fixed nlT9
 · exact .fixed nlU0
 · exact .fixed nlU1
 · exact .fixed nlU2
 · exact .fixed nlU3
 · exact .fixed nlU4
 · exact .fixed nlU5
theorem nz78:nad9 15 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlG2 nlH0
 · exact .pair nlG3 nlH1
 · exact .pair nlG4 nlH2
 · exact .pair nlG5 nlH3
 · exact .pair nlG6 nlH4
 · exact .pair nlG7 nlH5
 · exact .pair nlG8 nlH6
 · exact .pair nlG9 nlH7
theorem nz7b:nad9 16 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk59
 · exact .fixed nk6a
 · exact .fixed nk6b
 · exact .fixed nk6c
 · exact .fixed nk6d
 · exact .fixed nk6e
 · exact .fixed nk6f
theorem nz7E:nad9 16 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nld5
 · exact .fixed nld6
 · exact .fixed nld7
 · exact .fixed nld8
 · exact .pair nle1 nle2
 · exact .fixed nld9
 · exact .fixed nle0
theorem nz7c:nad9 16 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nk6g
 · exact .fixed nk6h
 · exact .fixed nk6i
 · exact .fixed nk6j
 · exact .fixed nk6k
 · exact .fixed nk6l
 · exact .fixed nk6m
theorem nz7F:nad9 16 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nle3
 · exact .pair nle5 nlf0
 · exact .pair nle6 nlf1
 · exact .pair nle7 nlf2
 · exact .pair nle8 nlf3
 · exact .pair nle9 nlf4
 · exact .fixed nle4
theorem nz79:nad9 16 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlH8
 · exact .fixed nlH9
 · exact .fixed nlI0
 · exact .fixed nlI1
 · exact .fixed nlI2
 · exact .fixed nlI3
 · exact .fixed nlI4
 · exact .fixed nlI5
theorem nz8h:na0z 16 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlU6
 · exact .fixed nlU7
 · exact .fixed nlU8
 · exact .fixed nlU9
 · exact .fixed nlV0
 · exact .fixed nlV1
 · exact .fixed nlV2
 · exact .fixed nlV3
theorem nz8a:nad9 16 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlI6 nlJ4
 · exact .pair nlI7 nlJ5
 · exact .pair nlI8 nlJ6
 · exact .pair nlI9 nlJ7
 · exact .pair nlJ0 nlJ8
 · exact .pair nlJ1 nlJ9
 · exact .pair nlJ2 nlK0
 · exact .pair nlJ3 nlK1
theorem nz7G:nad9 17 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlf5
 · exact .fixed nlf6
 · exact .fixed nlf7
 · exact .fixed nlf8
 · exact .fixed nlf9
 · exact .fixed nlg0
 · exact .fixed nlg1
theorem nz7H:nad9 17 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlg2
 · exact .fixed nlg3
 · exact .fixed nlg4
 · exact .fixed nlg5
 · exact .fixed nlg6
 · exact .fixed nlg7
 · exact .fixed nlg8
theorem nz8b:nad9 17 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlK2
 · exact .fixed nlK3
 · exact .fixed nlK4
 · exact .fixed nlK5
 · exact .fixed nlK6
 · exact .fixed nlK7
 · exact .fixed nlK8
 · exact .fixed nlK9
theorem nz8i:na0z 17 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nlV4
 · exact .fixed nlV5
 · exact .fixed nlV6
 · exact .fixed nlV7
 · exact .fixed nlV8
 · exact .fixed nlV9
 · exact .fixed nlW0
 · exact .fixed nlW1
theorem nz8c:nad9 17 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nlL0 nlL8
 · exact .pair nlL1 nlL9
 · exact .pair nlL2 nlM0
 · exact .pair nlL3 nlM1
 · exact .pair nlL4 nlM2
 · exact .pair nlL5 nlM3
 · exact .pair nlL6 nlM4
 · exact .pair nlL7 nlM5
theorem plan_lin6{b r:ℕ}(hl:2≤b)(hr:b≤16)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  nad9 b 6 r 1:=by
 interval_cases r
 · interval_cases b
   · exact nz7d
   · exact nz7e
   · exact nz7g
   · exact nz7i
   · exact nz7k
   · exact nz7m
   · exact nz7o
   · exact nz7q
   · exact nz6Z
   · exact nz61
   · exact nz63
   · exact nz65
   · exact nz67
   · exact nz69
   · exact nz7b
 · interval_cases b
   · exact nz7f
   · exact nz7h
   · exact nz7j
   · exact nz7l
   · exact nz7n
   · exact nz7p
   · exact nz7r
   · exact nz60
   · exact nz62
   · exact nz64
   · exact nz66
   · exact nz68
   · exact nz7a
   · exact nz7c
theorem plan_quad6{b r:ℕ}(hl:2≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  nad9 b 6 r 2:=by
 interval_cases r
 · interval_cases b
   · exact nz7I
   · exact nz7J
   · exact nz7L
   · exact nz7N
   · exact nz7P
   · exact nz7R
   · exact nz7T
   · exact nz7V
   · exact nz7s
   · exact nz7u
   · exact nz7w
   · exact nz7y
   · exact nz7A
   · exact nz7C
   · exact nz7E
   · exact nz7G
 · interval_cases b
   · exact nz7K
   · exact nz7M
   · exact nz7O
   · exact nz7Q
   · exact nz7S
   · exact nz7U
   · exact nz7W
   · exact nz7t
   · exact nz7v
   · exact nz7x
   · exact nz7z
   · exact nz7B
   · exact nz7D
   · exact nz7F
   · exact nz7H
theorem plan_quad7{b r:ℕ}(hl:9≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  nad9 b 7 r 2:=by
 interval_cases r
 · interval_cases b
   · exact nz8d
   · exact nz7X
   · exact nz7Z
   · exact nz71
   · exact nz73
   · exact nz75
   · exact nz77
   · exact nz79
   · exact nz8b
 · interval_cases b
   · exact nz8e
   · exact nz7Y
   · exact nz70
   · exact nz72
   · exact nz74
   · exact nz76
   · exact nz78
   · exact nz8a
   · exact nz8c
theorem plan_seven{b:ℕ}(hl:14≤b)(hr:b≤17):na0z b 7:=by
 interval_cases b
 · exact nz8f
 · exact nz8g
 · exact nz8h
 · exact nz8i
end Peak7114Low
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census
theorem priceSeventeen:
  568500000000000*firstCost 16 4+discard 17 6≤(income 17 6:ℚ):=by
 have h:568500000000000*180*(6*16*4^2)+fee 17 6 17 6 ≤
   720*income 17 6+568500000000000*180*(3*4^3):=by decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num at hh ⊢
 exact hh
end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{y:K→ Coord→E}{R H:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem PrimeCase.close_seventeen(hh:PrimeCase fam y R H)
  (table:Concrete k fam y)(seed:Seed fam y R)
  (hi:Raw.index H=6)(hb:H.totalDegree=17)
  (ht:Clipped.endWeight (toE H)≤1)
  (hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain hf:=hh.full.graph_countC table (hh.toAtom.short seed)
  (show Raw.index H=4+2 from hi) (show 16≤17 by decide)
  (by decide) (by decide) ht hd (by omega) (by decide)
  (show firstCost 16 4≤firstCost 16 4 from le_rfl)
 rw[hi,hb] at hf
 apply hh.large.not_ge
 rw[hb,hi]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using priceSeventeen))
end Aster71.Contact
end
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
section
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
open Aster71.Swell Aster71.Bevel
theorem short_lifted:PrimeBelow 600:=short_closed
theorem height_gt_short{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H):600<D.natDegree:=
 Nat.lt_of_not_ge (fun hd=>short_lifted hd τ g hh)
def MiddleResidual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   600<D.natDegree→Restricted H D.natDegree→False
theorem residual_of_middle(done:MiddleResidual):Residual:=by
 intro f D S R H τ g hh ht
 exact done τ g hh (height_gt_short τ g hh) ht
/-- The quadratic case has only two pair weights. In the linear case,
the index and total degree determine whether the mixed derivative vanishes. -/
def FormCases(H:Form baseK):Prop:=
 (Clipped.endWeight H=2∧6≤Raw.index H ∧
  (DoubleCut.topPair H=2∨DoubleCut.topPair H=3)) ∨
 (Clipped.endWeight H≤1∧(Raw.index H=6→H.totalDegree≤16) ∧
  (Raw.mixedLead extK H↔Raw.index H=5∨(Raw.index H=6∧H.totalDegree≤16)))
theorem form_cases{f:Family}{D:Polynomial baseK}
  {R H:Form baseK}(g:Inlet embedK f R extK)(hh:PrimeCase f (sitesK f) R H)
  (hi:Restricted H D.natDegree):FormCases H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hp:=hi.1.1.2.2
 have hu:Raw.index H≤7:=by omega
 have ht:3*Clipped.endWeight H≤Raw.index H:=by
  have he:Clipped.endWeight H≤Raw.index H/3:=by
   refine Finset.sup_le fun x hx=> ?_
   have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
   rw[Clipped.tag_eq]
   rw[Contact.ord_eq] at hx'
   omega
  omega
 by_cases h:Clipped.endWeight H=2
 · have hl:2≤DoubleCut.topPair H:=by
    refine h.ge.trans ?_
    refine Finset.sup_le fun x hx=> ?_
    have hx':Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair H:=
     Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw[Clipped.tag_eq]
    rw[DoubleCut.tag_eq] at hx'
    omega
   have hr:DoubleCut.topPair H≤3:=by
    refine Finset.sup_le fun x hx=> ?_
    have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw[DoubleCut.tag_eq]
    rw[Contact.ord_eq] at hx'
    omega
   exact .inl ⟨h,by omega,by omega⟩
 have h₀:Clipped.endWeight H≤1:=by omega
 have ht':Clipped.endWeight (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)≤1:=by
  rw[Clipped.base_top]
  exact h₀
 refine .inr ⟨h₀,?_,?_,?_⟩
 · intro h₆
   by_contra! hb
   have he:H.totalDegree=17:=by clear * - hp h h₀ h₆ hb; omega
   obtain⟨table⟩:=g.table
   refine hh.close_seventeen table g.seed h₆ he ht' ?_
   by_contra hm
   exact hi.2.2.2 (.inl ⟨h₆,he⟩) ⟨ht',hm⟩
 · intro hm
   have hlin:¬linearCase H.totalDegree (Raw.index H):=
    fun he=>hi.2.2.2 he ⟨ht',hm⟩
   unfold linearCase at hlin
   clear * - hp hu h h₀ hlin; omega
 · rintro (h₅ | ⟨h₆,hb⟩)
   · exact hh.mixed h₅
   intro he
   obtain⟨table⟩:=g.table
   exact hh.close_sixteen table g.seed h₆ (by omega) hb ht' he
def SplitResidual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   600<D.natDegree→Restricted H D.natDegree→FormCases H→False
theorem middle_of_split(done:SplitResidual):MiddleResidual:=by
 intro f D S R H τ g hh ht hi
 exact done τ g hh ht hi (form_cases g hh hi)
end
section
open Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
theorem nju7:SplitResidual:=by
 intro f D S R H τ g hh hd hi hc
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 obtain⟨⟨hp,hl,hr,_⟩,hs,hwidth,_⟩:=hi
 have hcases:=hp.2.2
 have hu:Raw.index H≤7:=by clear * - hcases;omega
 have hgate:=nv4H hcases
 let v:=topSlope H-H.totalDegree
 have hdg:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
 have hv:v≤Raw.index H:=by have:=(slope_range H).2;omega
 have hdegree:=ns3N H
 have hmax:=nc6c hu
 rcases hc with ⟨ht,hu',hp'⟩|⟨ht,hb,hm⟩
 · have hmin:2≤Bevel.topPair H:=by
    change 2≤DoubleCut.topPair H
    omega
   have card:nad9 H.totalDegree (Raw.index H) (Bevel.topPair H) 2:=by
    rcases hcases with ⟨he,_⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
    · omega
    · rw[he]
      exact plan_quad6 h₁ h₂ hmin hmax hdegree
    rw[he]
    exact plan_quad7 h₁ h₂ hmin hmax hdegree
   exact τ.nfg1 g hh hd hgate hu ht hdg hl hr (card v hv hs)
 change newFloor H.totalDegree (Raw.index H)<Banner.width P at hwidth
 have hw:Banner.width P≤Raw.index H:=(Banner.width_bound P).trans hh.full.index.le
 rcases hcases with ⟨he,hb'⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
 · have low:5≤Banner.width P:=Plane.mixed_width (hh.mixed he)
   have card:na0z H.totalDegree (Raw.index H):=by rw[he,hb'];exact nz6Y
   exact τ.nfg0 g hh hd hgate (Or.inl ⟨he,hb'⟩) ht
    ⟨le_trans (by decide:3≤5) low,le_trans hw (by omega:Raw.index H≤6)⟩ hdg hl hr (card v hv hs)
 · have hi₆:=hb he
   have hmix:pderiv 2 (pderiv 3 P)≠0:=hm.mpr (Or.inr ⟨he,hi₆⟩)
   have hmin:=(nes9 hmix).2
   change 2≤Bevel.topPair (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) at hmin
   rw[SlopeTrim.base_pair] at hmin
   have card:nad9 H.totalDegree (Raw.index H) (Bevel.topPair H) 1:=by
    rw[he]
    exact plan_lin6 h₁ hi₆ hmin hmax hdegree
   exact τ.nz6X g hh hd hgate he ht hmix hdg hl hr (card v hv hs)
 have hnomix:pderiv 2 (pderiv 3 P)=0:=by
  by_contra hn
  have:=hm.mp hn
  omega
 by_cases hh₁:H.totalDegree≤13
 · exact nB1l g hh he h₁ hh₁ ht hnomix
 have h₃:14≤H.totalDegree:=by omega
 have top:Clipped.endWeight P≤1:=(Clipped.base_top _).le.trans ht
 have w₆:Banner.width P≤6:=nq6p (hh.full.index.trans he) top hnomix
 have card:na0z H.totalDegree (Raw.index H):=by rw[he];exact plan_seven h₃ h₂
 have hw':3≤Banner.width P:=Plane.partial_width hh.full.derivative
 exact τ.nfg0 g hh hd hgate (Or.inr ⟨he,h₃,h₂⟩) ht ⟨hw',w₆⟩ hdg hl hr (card v hv hs)
end
end Peak7114Low
end
namespace ProximityPrize.Benchmark
open Aster71
theorem nB6x:Peak7114Low.Transfer:=by
 let k:=AlgebraicClosure Koala73.Protocol.K
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom (algebraMap Koala73.Protocol.K k).injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 intro f R H D S τ src fit rich band bound
 exact Aster71.Contact.relayTransfer (ρ:=algebraMap Koala73.Protocol.K k) (E:=E) Aster71.Contact.relayCards τ src fit rich band bound
theorem nqz3:GoalPacket7101.ExcludeAt 264940000000000000 1 952:=by
 apply Peak7114Low.lower nB6x
 apply Peak7114Low.finish
 apply Peak7114Low.remaining_of_interior
 apply Peak7114Low.interior_of_residual
 apply Peak7114Low.residual_of_middle
 exact Peak7114Low.middle_of_split Peak7114Low.nju7
-- verified separately low_complete18
end ProximityPrize.Benchmark
end
