import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE256Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85FreshE12864
import ProximityPrize.SubmissionBinaryLower.Rates85H16PassF167
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x92h256
import ProximityPrize.SubmissionBinaryLower.Rates85LLPrice69
import ProximityPrize.SubmissionBinaryLower.Rates85LocalA64At2048x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At2048x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG12863x201
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85Pay69PriceProofF12863N1
import ProximityPrize.SubmissionBinaryLower.Rates85Pay69PriceProofG25663N4
import ProximityPrize.SubmissionBinaryLower.Rates85Pay69PriceProofP6463N0
import ProximityPrize.SubmissionBinaryLower.Rates85PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseF32x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseP32x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableA6463
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.Rates85UnitTickets72x9
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower
open W75
open Lean (RArray)
noncomputable section
namespace uga.Frame
open FQ RationalRows
open ube.ubf
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _l0 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem VX7 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):jCW z:=
 let d:Line53:=⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBR3⟩)
theorem uAxi (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F731 z:=
 let d:Line53:=⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNl⟩)
theorem uCLQ (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):F732 z:=
 let d:Line53:=⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrO (P:=2048) (by decide))⟩⟩)
theorem uCLR (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F733 z:=le_refl (0:ℚ)
theorem uAxj (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F734 z:=
 let d:Line53:=⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩
 _lC 2 d 3834217 (by decide +kernel) (pay d 3834217 ⟨by decide,by decide,by decide,uBX0⟩)
theorem uAxk (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F735 z:=
 let d:Line53:=⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBXs⟩)
theorem uAf4 (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):VM4 z:=
 let d:Line53:=⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=2048) (by decide))⟩⟩)
theorem uAxl (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):VM4 z:=
 let d:Line53:=⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=512) (by decide))⟩⟩)
theorem uAf5 (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):XkY z:=
 let d:Line53:=⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH5 (P:=128) (by decide))⟩)
theorem VHU (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):jZB z:=
 let d:Line53:=⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH5 (P:=256) (by decide))⟩)
theorem jMf (z:wb9) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):qCP z:=
 let d:Line53:=⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH5 (P:=512) (by decide))⟩)
theorem uAf6 (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F740 z:=
 let d:Line53:=⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH5 (P:=1024) (by decide))⟩)
theorem uAf7 (z:wb9) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):F741 z:=
 let d:Line53:=⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH5 (P:=2048) (by decide))⟩)
theorem uAxm (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F742 z:=
 let d:Line53:=⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCGm (P:=128) (by decide))⟩⟩)
theorem uCLS (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F743 z:=
 let d:Line53:=⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH6 (P:=128) (by decide))⟩)
theorem uAxn (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F744 z:=
 let d:Line53:=⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH6 (P:=256) (by decide))⟩)
theorem uCLT (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F745 z:=
 let d:Line53:=⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH6 (P:=512) (by decide))⟩)
theorem uCLU (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):Fs1 z:=
 let d:Line53:=⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH6 (P:=1024) (by decide))⟩)
theorem uCLV (z:wb9) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0<=T0 2048 z d):F747 z:=
 let d:Line53:=⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH6 (P:=2048) (by decide))⟩)
theorem uCLW (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F748 z:=le_refl (0:ℚ)
theorem uAxo (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F749 z:=
 let d:Line53:=⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCRI⟩)
theorem xQN (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):qkD z:=
 let d:Line53:=⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNh⟩)
theorem uCLX (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F751 z:=
 let d:Line53:=⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNn⟩)
theorem uAxp (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):VMn z:=
 let d:Line53:=⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNW⟩)
theorem uAxq (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F753 z:=
 let d:Line53:=⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDNS (P:=1024) (by decide))⟩)
theorem uCLY (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):VW8 z:=
 let d:Line53:=⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDNd (P:=256) (by decide))⟩)
theorem uAxr (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F755 z:=
 let d:Line53:=⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDNT (P:=2048) (by decide))⟩)
theorem VJE (z:wb9) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):F756 z:=
 let d:Line53:=⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChW⟩)
theorem VRA (z:wb9) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):F757 z:=
 let d:Line53:=⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChX⟩)
theorem VXo (z:wb9) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):VL6 z:=
 let d:Line53:=⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChY⟩)
theorem uAxt (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F759 z:=
 let d:Line53:=⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBX6⟩)
theorem uCLZ (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F760 z:=
 let d:Line53:=⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBX7⟩)
theorem uAxu (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F761 z:=
 let d:Line53:=⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩
 _lC 1 d 4207041 (by decide +kernel) (pay d 4207041 ⟨by decide,by decide,by decide,uBXz⟩)
theorem uAf8 (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F762 z:=
 let d:Line53:=⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBXx⟩)
theorem uAxv (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):Vyr z:=
 let d:Line53:=⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrQ⟩⟩)
theorem qfm (z:wb9) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):zCN z:=
 let d:Line53:=⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBR8⟩)
theorem uAxw (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):VF4 z:=
 let d:Line53:=⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrP (P:=256) (by decide))⟩⟩)
theorem uAxx (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F766 z:=
 let d:Line53:=⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrN⟩⟩)
theorem qDP (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):qDC z:=
 let d:Line53:=⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDd5 (P:=128) (by decide))⟩)
theorem uAf9 (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F768 z:=
 let d:Line53:=⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBXv⟩⟩)
theorem uAxy (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):VJJ z:=
 let d:Line53:=⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩
 _lC 2 d 15990174 (by decide +kernel) (pay d 15990174 ⟨by decide,by decide,by decide,uCBN⟩)
theorem uAxz (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F770 z:=
 let d:Line53:=⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNe⟩)
theorem uAx0 (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F771 z:=
 let d:Line53:=⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBWn⟩⟩)
theorem uAx1 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=T0 128 z d+C*z.mix):VAb z:=
 let d:Line53:=⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩
 _lC 2 d 46951184 (by decide +kernel) (pay d 46951184 ⟨by decide,by decide,by decide,uBXy⟩)
theorem uAx2 (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F773 z:=
 let d:Line53:=⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBWl (P:=2048) (by decide))⟩)
theorem uCLa (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):F774 z:=
 let d:Line53:=⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩
 _lC 2 d 47722381 (by decide +kernel) (pay d 47722381 ⟨by decide,by decide,by decide,uBX3⟩)
theorem uAx3 (z:wb9) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0<=T0 2048 z d):F775 z:=
 let d:Line53:=⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBWw (P:=2048) (by decide))⟩)
theorem uAx4 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C -> 0<=T0 2048 z d+C*z.mix):F776 z:=
 let d:Line53:=⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBWr⟩)
theorem uAgA (z:wb9) (pay:∀ (d:Line53),ub6 .g 64 d -> 0<=T0 64 z d):ju4 z:=
 let d:Line53:=⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNi⟩)
theorem uyt (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):qQM z:=
 let d:Line53:=⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNg⟩)
theorem uAx5 (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F779 z:=
 let d:Line53:=⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChC⟩)
theorem XkT (z:wb9) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):Fr4 z:=
 let d:Line53:=⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uChD (P:=2048) (by decide))⟩)
theorem uCLc (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F781 z:=
 let d:Line53:=⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH4 (P:=128) (by decide))⟩)
theorem uAx6 (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):F782 z:=
 let d:Line53:=⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH4 (P:=256) (by decide))⟩)
theorem uCLd (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F783 z:=
 let d:Line53:=⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH4 (P:=512) (by decide))⟩)
end uga.Frame
section
namespace ube.ubf
theorem qgH:JRulesB72 .e .psi 256 ⟨25602023,22845439,-29040113,5241700,18083122,-23324683,-4101391,0,1364175,49610725,513593,3712004,-9878983,0,919895,0,525317⟩ 43472 302705:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.hL
  have G:=h.q.he.2
  have I:=h.bi
  have J:=h.q.hr
  have M:=h.limit
  have O:=h.pay.pos
  have P:=h.q.hv.2
  have Q:=h.q.hi
  have R:=h.q.he.1
  have YA:=h.pay.pole.1
  have YC:=h.so
  have YF:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,d,U,kz,YH,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,F,YM,x⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  ·have j:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,f,n,YB⟩|⟨YD,f,n,YB,YL⟩:=uqn (mix) D (by decide)
   ·obtain N|⟨N,s,YE,YG,YS,YR⟩:=h.vCases
    ·obtain ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩:=h.ucJ
     ·obtain V|V:=ubS h.modT (by decide) (0)
      ·exact Zkx 16 YB O j F x B I U d G C uk A Q V K
      ·exact Zkx 20 re YH D U ue I YB O j F x B V un A N
     ·obtain V|V:=ubS h.q.hp (by decide) (0)
      ·obtain l|l:=step53 i (0)
       ·exact Zkx 12 J D U re YB O j F x B o K A I YF N
       ·obtain YJ|YJ:=step53 k (-1)
        ·exact Zkx 15 YB O j F x B YC YD YA g C A J uk YJ l
        ·exact Zkx 14 YB O j F x B d g C I YA D J A YJ l
      ·exact Zkx 13 YB YC I O j F x B U o K V G A Q N
     ·exact Zht 9 m S D U YB O j F x B I o K A G Q N
     ·exact Zht 9 m S D U YB O j F x B I o K A G Q N
     ·exact Zht 9 m S D U YB O j F x B I o K A G Q N
     ·exact Zht 10 m W S D U YB j F x B I g C o K G A
     ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·exact Zht 11 m W S D U I g G YB j F x B o K A C
      ·exact ZoP 5 YC W D S YB j x B F o K YF A g G V ya C
    ·exact Zkx 17 YB O j F x B I YA D A d un g kz Q N
   ·exact Zkx 10 YC D U d ue YL O j F x B I YA Q un A
  ·have j:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,f⟩|⟨YD,f,n⟩:=uhz (mix) D (by decide)
   ·obtain N|⟨N,s⟩|N:=h.noGPay
    ·exact Zae 9 R D N az YC hz.hw YF P C
    ·exact Zht 12 U s h.pay.floor av I d D g hz.hw f j E F B C J A
    ·obtain ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩:=h.ucJ
     ·exact Zht 16 U S N av d I D g hz.hw f j F E B J C A
     ·exact Zht 1 D N S f j F B E I M d g Q G o un A
     ·exact Zht 27 f W j E F B D U R M J I o K P A C
     ·exact Zcb 0 f W I D M U Q j E F B d G o C A un
     ·exact Zcb 14 W I D m U g re f j E F B o K J A C
     ·obtain V|⟨V,YI,YQ,YP,YO,YN⟩:=h.vCases
      ·obtain l|l|l|⟨l,YK⟩|l|l|l:=h.zero67
       ·exact yk 8 K l
       ·exact gk 0 S l
       ·exact Zht 25 f l j E F B M D U J I o K P A R C
       ·exact Zht 4 g l YK I M U D f F j E B V o K A J
       ·exact Zht 7 g W l I D U hz.hw f j F B E o K V J A
       ·exact Zht 6 g l I M U hz.hw D f j F B E o K V J A
       ·exact Zht 20 l f j F B E M D U R I P o K C J A
      ·exact Zcb 9 N W D f j F B E I YA A Q d R YI V un
     ·obtain V|V|V|⟨V,YI⟩|V|V|V:=h.zero67
      ·exact yk 8 K V
      ·exact gk 0 S V
      ·exact Zht 25 f V j E F B M D U J I o K P A R C
      ·exact Zht 24 f YI j E F B D U g I M P o K C A J
      ·exact Zcb 17 W V f j F B E D U R I o K P A C J
      ·exact Zht 26 f V D U g j F B E I M P C o K J A
      ·exact Zht 20 V f j F B E M D U R I P o K C J A
   ·obtain N|⟨N,s⟩|N:=h.noGPay
    ·exact Zae 9 R D N az YC hz.hw YF P C
    ·exact Zht 13 U s h.pay.floor av I d D g hz.hw n j E F B C J A
    ·obtain ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩:=h.ucJ
     ·exact Zht 17 U S N av d I D g hz.hw n j F E B J C A
     ·exact Zht 2 D N S n j F B E I M d g Q G o un A
     ·exact Zcb 3 n W j E F B D U R M J I o K P A C
     ·exact Zcb 4 n W I D M U Q j E F B d G o C A un
     ·exact Zcb 15 W I D m U g re n j E F B o K J A C
     ·obtain V|V|V|⟨V,YI⟩|V|V|V:=h.zero67
      ·exact yk 8 K V
      ·exact gk 0 S V
      ·exact Zcb 1 n V j E F B M D U J I o K P A R C
      ·exact Zht 5 g V YI I M U D n j F E R B o K J A
      ·exact Zcb 13 W V n j F B E I D U hz.hw P C o K J A
      ·exact Zcb 2 n V D U g j F B E I M P C o K J A
      ·exact Zht 21 V n j F B E M D U R I P o K C J A
     ·exact Zcb 11 N W D n F j E B M d g G I o Q A un
  ·have j:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,f⟩:=ugc (mix) D (by decide)
   obtain N|⟨N,s⟩|N:=h.noGPay
   ·exact Zae 14 R D N az YC hz.hw YF P C
   ·exact Zht 14 U s h.pay.floor av I d D g hz.hw f j E F B C J A
   ·obtain ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩:=h.ucJ
    ·exact Zht 18 U S N av d I D g hz.hw f j F E B J C A
    ·exact Zht 3 D N S f j F B E I M d g Q G o un A
    ·exact Zht 22 f W j E F B D U R M J I o K P A C
    ·exact Zht 23 f W I D M U Q j E F B d G o C A un
    ·exact Zcb 16 W I D m U g re f j E F B o K J A C
    ·exact Zcb 10 N W D f j F B E M d g G I Q o A un
    ·exact Zcb 12 N W D f F j E B M d g G I o Q A un
  ·have j:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,f⟩:=ugT (mix) D (by decide)
   obtain N|⟨N,s⟩|N:=h.noGPay
   ·exact Zaq 15 R D N az YC hz.hw YF P C
   ·exact Zht 15 U s h.pay.floor av I d D g hz.hw f j E F B C J A
   ·exact Zht 19 U N o av az I D hz.hw g f j F B E C J A
  ·have j:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,f,n⟩|⟨YD,f,n⟩|⟨YD,f⟩:=uqo (mix) D (by decide)
   ·obtain ⟨N,s⟩|⟨N,s⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩:=h.ucJ
    ·obtain K|⟨K,S,m⟩:=h.fix
     ·exact yk 6 N K
     ·exact Zht 8 s av F D uk YH n O j E B I g N A G S
    ·obtain K|K:=ubS h.q.hp (by decide) (31)
     ·exact Zai 0 C D YH g K
     ·exact Zkx 9 YD F YH kz g K n O j E B I o N A Q
    ·exact Zcb 5 D h.pay.floor F YE s YC n j E B g Q YF o N A G
    ·exact Zcb 8 D YG F YE s YC n j E B YF o N A g G Q
    ·exact Zcb 5 D h.pay.floor F YE s YC n j E B g Q YF o N A G
    ·exact Zcb 6 D YG F YE s YC n j B E o N g I A G YF
    ·exact Zcb 7 D YG F YE s YC n j B E g Q YF o N A G
   ·obtain N|⟨N,s⟩:=h.neg hz
    ·exact Zkx 19 h.q.hK F D o uk YC g n j O B E YF A G N
    ·exact Zkx 18 n O j E o uv g G F B I D A YH N Q
   ·exact Zkx 11 uv f F o YD uk YH kz g j O B E I A Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S W hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,d,V,x,f,uk,ur,ue,o,s,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hi
  have I:=h.q.hL
  have N:=h.pay.pole.1
  have Q:=h.b0
  have j:=h.so
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,E⟩|⟨B,E⟩|⟨B,E,P⟩|⟨B,E,P⟩|⟨B,E⟩:=cost
  obtain ⟨O,K⟩|⟨O,K,M⟩:=ulh (ucN mix hp) B (by decide);obtain J|J:=hf;exact ZtK 15 lf K h.pay.floor E f R I W h.q.hv.2 U V uk h.q.hK J h.bi Q A S;exact ZqK 16 B K E j J R C I U f g F Q N o s A S D;obtain J|J:=hf;exact Zig 18 O E j M R Q C I U V W D d A J F S;exact ZqK 15 B E j J M R C I f V N U F Q A o s S D
  obtain ⟨O,K,M⟩:=uet (ucN mix hp) B (by decide);obtain J|J:=hf;exact Zig 16 B j M R Q C E I U V x W J F A D S;obtain n|n:=h.far1 S more B;obtain m|m:=ubS h.q.hp (by decide) (140);exact ZqK 2 B j W J m M R C E I U V f Q A g o s S;exact ZtC 26 B U j J M R C f V E I Q N W m A F D;exact ZqK 1 B j J M R C E I U f g F Q N o s A n D;obtain ⟨O,K,M⟩|⟨O,K⟩:=umh (ucN mix hp) B (by decide);obtain J|J:=hf;exact Zig 19 B P j M R Q C U K V W D d A J F S;exact Zkz 2 B P ef J M C R f W K Q U V F A S D l
  exact ZtK 20 K h.pay.floor f R I P W x U h.bi V d O hw gr S A F
  obtain ⟨O,K⟩:=uqh (ucN mix hp) B (by decide);exact ZtK 19 K h.pay.floor f R I P U V x W D h.bi B hw gr S A F
  obtain ⟨O,K⟩:=uqi (ucN mix hp) B (by decide);exact ZtK 18 K h.pay.floor f R I E U V x W D h.bi B hw gr S A F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev W S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,g,f,o,j,uk,s,ue,m,n,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have K:=h.q.hc
  have N:=h.so
  have O:=h.bi
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step W
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;obtain Q|Q:=ubS h.q.hp (by decide) (134);exact ZoT 23 S N hk hs I Q wx3 B P hL wx1 K E j wx0 A V m n W;exact ZqK 13 wx3 N O P B hL f j I wx0 wx1 K hs J A S Q C F
  exact ZtK 21 wx3 N O P B hs wx1 K hL f o S I F wx0 A C W;obtain I|I:=nu;exact ZoT 25 I N hs wx7 O P B wx3 K wx1 j V wx0 F E m n A W C;exact ZtK 27 wx7 N O P B hs wx3 K wx1 f o S I F wx0 A C W;obtain I|I:=nu;exact ZoT 26 I N hs wx7 O P B wx3 K wx1 j V wx0 F E m n A W C;exact Zkz 0 wx7 N O P B hs wx3 K wx1 f o S I F wx0 A C W;obtain I|I:=nu;exact ZqK 19 wx5 N O P B wx2 K lmu I hs J j rv s F E x A C;obtain Q|⟨Q,l⟩:=uca nuq;exact Zkz 4 wx5 N O P B hs wx2 K wx0 f o S I F Q J A C
  exact Zig 20 wx5 N O P B hs wx2 K wx0 E S C J A s F x
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have P:=rest3 (by omega);norm_num[urn,eSpec] at P;obtain U|U:=nu;exact ZoT 24 U N hs w71 y71 lmu hL O P B d j V F E m n A J C;obtain I|⟨I,YA⟩:=uca nuq;exact ZtK 14 w71 N O P B hs y71 d lmu U I J f S C g A F;exact ZtK 13 w71 N O P B hs y71 d I U J E S C A s F x
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hc
  have J:=h.pay.pos
  have K:=h.q.hL
  have M:=h.q.hi
  have O:=h.pay.pole.1
  have S:=high.w2
  have W:=h.bi
  have n:=h.so
  have d:=h.b0
  have YF:=h.q.hv.2
  have YG:=h.q.he.2
  have YM:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,V,YK⟩|⟨D,P,V⟩|⟨D,P,V⟩|⟨D,P⟩|⟨D,P,V,YK⟩|⟨D,P,V⟩|⟨D,P,V,_⟩|⟨D,P⟩:=one
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s,m,YL⟩:=wcn (extra) D (by decide)
    exact Zaa 9 C YM D B n YF hw d hg
   ·have j:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s,m⟩:=wco (extra) D (by decide)
    exact Zaa 16 C YM D B n YF hw d hg
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s,m⟩:=uqj (extra) D (by decide)
    exact ZqK 8 B g n D hw m j J V F P O av yn ya A d hg C
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s⟩:=uqk (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (115)
    ·obtain N|N:=step53 i (0)
     ·obtain Q|Q:=step53 e (0)
      ·exact Zan 3 C n D d B YM N hg U Q
      ·exact ZtC 27 D la B s j av C J P N F K l O A d hg Q
     ·exact ZqK 3 D n B s J P j K F l av d yn ya A hg g C N
    ·exact ZtK 0 D l av B n s j K J P F d I A g U E M
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s,m,YL⟩:=uql (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (102)
    ·exact ZqK 4 D n g B U YL J j P YK F O d av A C yn ya hg
    ·exact ZtK 1 D l av B n YL j J P YK F d I A g U E M
   ·have j:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s,m⟩:=uqm (extra) D (by decide)
    obtain U|⟨U,YB⟩:=h.cash67
    ·obtain N|N:=ubS h.q.hp (by decide) (89)
     ·exact ZqK 5 D n g B N m J j K V F l U d A C yn ya hg
     ·obtain ⟨Q,YC⟩|Q|⟨Q,YC,YI,YH⟩|⟨Q,YC,YI,YH⟩:=h.ueM high
      ·exact yk 8 U Q
      ·obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zkz 1 m J j K V F D W l U A B Q g N E I M
       ·exact Zac 4 ya o Q
      ·exact ZtK 2 D n B m j J V F K g l U d A M hg YC E
      ·exact ZtK 4 B h.pay.floor YI D n m j K V F l U YF A d YG C hg
    ·obtain N|N:=ubS h.q.hp (by decide) (89)
     ·obtain Q|Q:=ubS h.modT (by decide) (0)
      ·exact Zue 2 YG D n d B N YF av hg Q U C
      ·exact ZqK 6 D n g B N m j J V F K Q av d A C yn ya hg
     ·obtain Q|⟨Q,YC,YI,YH,YT⟩:=h.uCases
      ·obtain o|o:=ubS h.modT (by decide) (0)
       ·exact Zac 2 U o Q
       ·exact Zig 17 D n m j d J V F K o I Q A g N E M
      ·exact ZtK 3 D n B m j J V F K M d U A uv C hg YI E
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s,m,_⟩:=uiO (extra) D (by decide)
    obtain U|⟨U,YB,Ym,Yj,YV,YU⟩:=h.vCases
    ·obtain ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩:=h.ubv high
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·exact ZtK 12 lm R h.pay.floor W av D B S g Q m j V P F A I C
      ·exact ZtK 22 m R h.pay.floor j V F P W av D B lm Q A g U E I
     ·obtain ⟨Q,YC⟩|Q|⟨Q,YC,YI,YH⟩|⟨Q,YC,YI,YH⟩:=h.ueM high
      ·exact yk 8 N Q
      ·obtain o|o:=ubS h.q.hp (by decide) (85)
       ·obtain YO|YO:=step53 i (0)
        ·exact ZtK 8 B f D x o m j P V F W l N A C YM hg YO
        ·obtain YN|YN:=ubS h.q.hp (by decide) (84)
         ·exact Zaj 7 YG lm YN YF C YM hg
         ·exact ZtK 25 m f j P V F W D l N A B Q YN g C I YO
       ·exact ZtK 26 m f j P V F W D l N A M B U Q I o E
      ·obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zac 13 ay o YC
       ·exact ZqK 10 B YH D R m j V F P W l N A E M o ya I U
      ·exact Zkz 8 x YH D R B m j P V F W l N A YC M I U
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·obtain o|o:=step53 i (0)
       ·exact ZqK 11 lm f D B Q m hg j P V F W l N A yn ya o U
       ·exact gk 8 YG R U o
      ·obtain ⟨o,YS⟩|o|⟨o,YS,YR,YP⟩|⟨o,YS,YR,YP⟩:=h.ueM high
       ·exact yk 8 N o
       ·exact ZaC 15 M R x B Q I U o
       ·exact ZtK 7 B YP D YR m j V F P W l N A Q R M I U
       ·exact ZtK 24 m YP V j P F W B D l N high.w5 A Q R M I U
     ·exact Zkz 5 R f D B lm m j P V F W l N A g C E I
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·exact Zak 24 C B R lm Q g YF hg
      ·exact ZtK 23 m j V f F P W D B lm g U l N Q A E I
    ·obtain ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩:=h.ubv high
     ·exact yk 8 YV N
     ·exact ZtK 9 B f D S m j V F P W YB O A I YU g M U
     ·exact Zag 9 YG x S M YB U
     ·exact Zad 0 g S R YB U
     ·exact Zad 0 g S R YB U
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,s⟩:=ued (extra) D (by decide)
    obtain ⟨U,YB⟩|U:=se I D
    ·simp only at YB
     obtain ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩:=h.ubv high
     ·exact Zkz 9 S R h.pay.floor av D B lm s j YB K F W g C A E I
     ·exact ZtK 16 R f B D S s j W M YB F K l N A C I E
     ·obtain Q|⟨Q,YC,YI,YH,YT,Yf⟩:=h.vCases
      ·exact ZqK 12 s j f K YB F D B lm yn ya W l N A R M I Q
      ·exact Zag 9 YG x S M YC Q
     ·exact Zkz 6 R f D B lm s j K YB F W l N A g C E I
     ·exact Zkz 6 R f D B lm s j K YB F W l N A g C E I
    ·obtain ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩:=h.ubv high
     ·exact Zkz 10 S R h.pay.floor av U B lm s j P K F W g C A E I
     ·exact ZtK 17 R f B U S s j W M P F K l N A C I E
     ·exact Zkz 3 high.w5 R f lm U S g s j P F K W l N A M I
     ·exact Zkz 7 R f U B lm s j K P F W l N A g C E I
     ·exact Zkz 7 R f U B lm s j K P F W l N A g C E I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   obtain YA|⟨YA,YQ⟩|YA:=hb2 I
   ·exact ZqK 17 YA n B y2 j J y K YE av C M d O yn ya A I E
   ·exact ZqK 7 YA n B y2 j J y YE YQ av C M d O yn ya A I E
   ·exact ZtK 10 lm h.pay.floor l av YA B S y2 j y K YE W g I A E C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   obtain YA|⟨YA,YQ,Yo⟩|YA:=hb3 I
   ·exact ZqK 18 YA n B y2 j J y K cm av C M d O yn ya A I E
   ·exact ZtK 5 B n S lm av y2 W J y j YQ cm I O M un A E
   ·exact ZtK 11 lm h.pay.floor l av YA B S y2 j y K cm W g I A E C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   obtain YA|YA:=ubV hb0 (by decide) (26)
   ·obtain YD|⟨YD,s,m,YL,Yn,YW⟩:=h.vCases
    ·exact ZqK 14 y2 n W S lm I J j K y YE O av yn ya YD A M E
    ·exact ZtK 6 B n S y2 W I J j K y YE O s A YW g M YD
   ·exact ZqK 9 B YA n cm lm S av y2 J j K W y yn ya O A M E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zWu (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jlp z:=by
 have h:=pay ⟨25602023,22845439,-29040113,5241700,18083122,-23324683,-4101391,0,1364175,49610725,513593,3712004,-9878983,0,919895,0,525317⟩ (43472) (302705) ⟨by decide,by decide,by decide,qgH⟩
 dsimp only [jlp,holds,coords,qQB,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (1210820:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zO8:JRulesB72 .e .psi 128 ⟨97895237,97895237,-97774177,20968909,56224189,-77192957,-14675946,0,5894563,141308725,1409826,20774090,-31273183,769264,2987233,0,1663387⟩ 0 1088471:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.limit
  have J:=h.q.he.1
  have K:=h.cz
  have N:=h.q.hr
  have Q:=h.q.he.2
  have S:=h.pay.pos
  have x:=h.q.hv.2
  have YG:=h.so
  have YH:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,f,O,kz,YE,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,G,YJ,s⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩:=cost
  ·have V:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,m,YF,YI⟩|⟨g,m,YF,YI,YO⟩:=uqn (mix) D (by decide)
   ·obtain ⟨R,n⟩|⟨R,n⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩:=h.ucJ
    ·exact ZeC 27 YH YG D O f ue K S s V G B d R A E
    ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zdn 0 N D O f K S s V G B j A E C d
     ·obtain M|M:=ubS h.q.hp (by decide) (0)
      ·exact Zqi 8 I P ya D O f re K S s V G B j d A E
      ·exact Zdn 2 J D O f M K S s V G B j d A E
    ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·exact Zjx 6 D R j n YB O K S s V G B l Q A E
     ·exact Zqi 4 YG R j D n K S s V G B l YH A E P ya Q
    ·exact Zjx 6 D R j n YB O K S s V G B l Q A E
    ·exact Zjx 6 D R j n YB O K S s V G B l Q A E
    ·exact Zen 2 R YB j YD n D O K C s V G B Q E A
    ·exact Zen 3 R YB j YD n D O K s V G B E C Q A
   ·exact ZeC 26 YE D O f ue YI S s V G B d h.pay.pole.1 A E
  ·have V:-256<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,m⟩|⟨g,m,YF⟩:=uhz (mix) D (by decide)
   ·obtain R|⟨R,n⟩|R:=h.noGPay
    ·exact Zae 8 J D R az YG hz.hw YH x C
    ·exact Zjx 10 l n h.pay.floor av f D O hz.hw K G V F B N A C
    ·obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩:=h.ucJ
     ·exact Zjx 13 x l W R az f D O hz.hw re K V G F B A
     ·exact Zjx 7 D R W K G V F B I f l Q j A E d
     ·exact Zen 9 P j K U G V F B D O J I E N A C
     ·obtain M|M|M|⟨M,YA⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·exact Zen 7 P j K M G V F B I D O E N A J C
      ·exact Zjx 20 K YA G V F B I D O E f J j A C d
      ·exact Zen 1 U M K G V F B D O f J E j A C d
      ·exact Zjx 17 M K G V F B I D O E f J j A C d
      ·exact Zen 5 P j M D O J K G V F I B E C N A
     ·exact Zqi 6 yn P ya U D o O re j K G V F B E C A
     ·obtain M|M|M|⟨M,YA⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·exact Zen 7 P j K M G V F B I D O E N A J C
      ·exact Zjx 19 K YA D O C G V F B I ue E j d N A
      ·exact Zen 12 P U M j K G V F O C B D hz.hw E N A
      ·exact Zjx 16 M K D O C G V F ue j d B I E N A
      ·exact Zen 5 P j M D O J K G V F I B E C N A
     ·obtain M|M|M|⟨M,YA⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·exact Zen 7 P j K M G V F B I D O E N A J C
      ·obtain YC|YC:=step53 a (0)
       ·exact Zjx 22 K U G V F B D O ue re j A N av YC d
       ·exact Zjx 19 K YA D O C G V F B I ue E j d N A
      ·exact Zen 13 P U M j K G V F B D O J E C A N
      ·obtain YC|YC:=step53 p (598)
       ·exact Zen 4 P M j I D O YC K V G F J B C A N
       ·exact Zdn 1 N D O f ue K G V YC F B j A E d
      ·exact Zen 5 P j M D O J K G V F I B E C N A
   ·obtain R|⟨R,n⟩|R:=h.noGPay
    ·exact Zae 8 J D R az YG hz.hw YH x C
    ·exact Zjx 11 l n h.pay.floor av f D O hz.hw m G V F B N A C
    ·obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩:=h.ucJ
     ·exact Zjx 14 x l W R az f D O hz.hw re m V G F B A
     ·exact Zjx 8 D R W m G V F B I f l Q j A E d
     ·exact Zen 11 P j m U G V F B D O J I E N A C
     ·exact Zjx 25 m U G V F B D I O f Q E C j A d
     ·exact Zqi 7 yn P ya U D o O re j m G V F B E C A
     ·obtain M|⟨M,YA,YN,YM,YL,YK⟩:=h.vCases
      ·exact Zjx 27 R U D m V G F B I ue l j A Q d M
      ·exact Zjx 26 R U D m V G F B h.pay.pole.1 A f J E YA M d
     ·obtain M|M|M|⟨M,YA⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·exact Zen 10 P j m M G V F B I D O E N A J C
      ·exact Zjx 24 m YA D O C G V F B I ue E j d N A
      ·exact Zen 14 P U M j m G V F B D O J E C A N
      ·exact Zjx 18 M m D O C G V F ue j d B I E N A
      ·exact Zen 6 P j M D O J m G V F I B E C N A
  ·have V:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,m⟩:=ugc (mix) D (by decide)
   obtain R|⟨R,n⟩|R:=h.noGPay
   ·exact Zae 13 J D R az YG hz.hw YH x C
   ·exact Zjx 12 l n h.pay.floor av f D O hz.hw K G V F B N A C
   ·obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩:=h.ucJ
    ·exact Zjx 15 x l W R az f D O hz.hw re K V G F B A
    ·exact Zjx 9 D R W K G V F B I f l Q j A E d
    ·exact Zen 8 P j K U G V F B D O J I E N A C
    ·exact Zjx 23 K U G V F B D I O f Q E C j A d
    ·exact Zqi 5 yn ya U D o O ue f K G V F B C j d A
    ·exact Zen 0 R U D K V G F I f l Q B j A E d
    ·exact Zjx 21 K U G V F B D O I f l Q j A E d
  ·have V:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,m⟩:=ugT (mix) D (by decide)
   exact Zdn 3 J rb D O f K j um G V F B A x C
  ·have V:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,m,YF⟩|⟨g,m,YF⟩|⟨g,m⟩:=uqo (mix) D (by decide)
   ·obtain R|R:=ubS h.q.hp (by decide) (15)
    ·exact Zai 1 C D YE l R
    ·exact ZeC 25 uv g j G YG kz l R K V S F YH B A E
   ·exact ZeC 23 YG uk j G D YE m V S F B YH A l Q E
   ·exact ZeC 24 YG uk j G g YE K V S F B YH A l Q E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m W hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,l,j,uk,ur,ue,o,s,ay,f,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.q.hi
  have E:=h.pay.pole.1
  have F:=h.q.hL
  have J:=h.q.he.1
  have M:=h.cz
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-512<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,I⟩|⟨C,I⟩|⟨C,I,V⟩|⟨C,I,V⟩|⟨C,I⟩:=cost
  obtain ⟨Q,S⟩|⟨Q,S,g⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZrN 22 I h.pay.floor B M j U E R F f W h.q.he.2 A h.q.hK K D m;exact ZnB 24 j C U I O K M B R F f W P A D o s m J;obtain K|K:=hf;exact ZtF 5 um Q I O U M R B F f W J P A K D m;exact ZnB 24 j C U I O K M B R F f W P A D o s m J
  obtain ⟨Q,S,g⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZtF 1 l C O U M R B I F f W J P A K D m;obtain d|d:=h.far1 m more C;obtain x|x:=ubS h.q.hp (by decide) (70);obtain N|N:=step53 e (0);exact Zam 13 h.q.hv.1 C O W P K h.q.ha m x N;exact ZnB 12 C O K M R B I F j h.q.hv.1 f A D P E o s m N;obtain N|⟨N,n⟩|⟨N,n⟩|⟨N,n⟩:=h.bucket m;exact ZrN 26 j C K O U M R B I F h.q.hc P A N W x J D;exact ZnB 13 C O K M B I R F n j U E P o s A D N J;exact ZnB 14 C O K M B I R F f j U E P o s A D N J
  exact ZnB 21 j C U O K M B I R F n W P A D o s N J;exact ZnB 22 j C U O K M B I R F f W P A D o s d J;obtain ⟨Q,S,g⟩|⟨Q,S⟩:=umh (ucN mix hp) C (by decide);exact ZtF 2 l C V O U M R B S f W J P A gr m D;exact ZtL 11 M h.pay.floor j V R F U E f Q gr hw her W h.q.hv.2 A D
  obtain ⟨Q,S⟩:=uqh (ucN mix hp) C (by decide);exact ZtL 10 M h.pay.floor j V R F U E f C gr hw her W h.q.hv.2 A D
  obtain ⟨Q,S⟩:=uqi (ucN mix hp) C (by decide);exact ZtL 9 M h.pay.floor j I R F U E f C gr hw her W h.q.hv.2 A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev j U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,g,W,s,m,l,d,ue,o,n,ay,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.pay.pole.1
  have K:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  have f:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step j
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain J|J:=nu;exact Zqj 15 J O hs N Q B wx1 hL K m f wx0 P A E F o n j C;obtain S|S:=ubS h.q.hp (by decide) (95);exact ZtL 20 g W N O hs Q B wx1 hL K P A U J S h.q.he.2 wx0 j;exact ZtF 3 s W N O hs Q B wx1 hL K P A I U S C E
  obtain J|J:=nu;exact Zqj 16 J O hs N Q B wx3 wx1 K m f wx0 P A E F o n j C;exact ZtL 7 s W N O hs Q B wx3 wx1 K P U C A J wx0 E j;obtain J|J:=nu;exact Zqj 17 J O hs N Q B wx3 wx1 K m f wx0 P A E F o n j C;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (64);exact ZtL 8 s W N O hs Q B wx3 wx1 K P U C A J wx0 E j;exact ZnB 25 g W N h.pay.floor O hs Q h.limit U E wx3 wx1 K P A C S n I;obtain J|J:=nu;exact ZnB 19 O lmu J m l h.q.hs hs rv P N Q B wx2 K I A F C E;obtain S|S:=step53 k (2)
  exact ZtF 4 l hk O W N Q B wx2 wx0 K U C P A I h.q.hr E;exact ZtL 19 rb h.pay.floor m W ue hk rv U N Q wx2 wx0 K A I S E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain V|V:=nu;exact Zqj 14 y71 lmu O V hs d N B Q m f x P F o n A E I C;obtain J|⟨J,YA⟩:=uca nuq;exact ZtL 6 s W N O hs Q B y71 lmu P x V J I U C A E;exact ZtL 12 N O hs Q B y71 V J P x I U C F A d E un
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have F:=h.q.hv.1
  have I:=h.q.hc
  have J:=h.q.hi
  have K:=h.pay.pos
  have M:=h.cz
  have N:=h.q.hL
  have Q:=high.w2
  have R:=h.pay.pole.1
  have j:=h.b0
  have YA:=h.so
  have YB:=h.q.hv.2
  have YJ:=h.q.he.2
  have YN:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,g⟩|⟨E,g⟩|⟨E,g⟩:=h.bucket hg
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   specialize jm E
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,U,YK⟩|⟨D,P,U⟩|⟨D,P,U⟩|⟨D,P⟩|⟨D,P,U,YK⟩|⟨D,P,U⟩|⟨D,P,U,_⟩|⟨D,P⟩:=one
   ·have V:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d,YG,YF⟩:=wcn (extra) D (by decide)
    exact Zaa 8 F YN D B YA YB hw j hg
   ·have V:0<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d,YG⟩:=wco (extra) D (by decide)
    exact Zaa 15 F YN D B YA YB hw j hg
   ·have V:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d,YG⟩:=uqj (extra) D (by decide)
    exact ZrN 24 YA av D x la B hw l M V K U P I A hg j F
   ·have V:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d⟩:=uqk (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (57)
    ·exact ZnB 15 D la l B S M V K P N I R av yn ya A j F hg
    ·obtain ⟨O,f⟩|O|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩:=h.ueM high
     ·exact ZrN 18 D av B YA M K P V N E I j l O A S C J
     ·obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact ZtL 5 av x M K P V N I D A B O l S C E J
      ·exact Zac 4 ya W O
     ·exact ZrN 19 D O x YA B M K P V N I l j A J hg f C
     ·exact Zay 6 YJ D YA YC B hw YB j hg F
   ·have V:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d,YG,YF⟩:=uql (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (51)
    ·obtain O|O:=step53 e (0)
     ·exact Zam 16 F D YA l j B YN hg S O
     ·obtain W|W:=ubS h.q.hp (by decide) (50)
      ·exact Zah 19 YJ D YA j B W YB YN F hg
      ·exact ZtL 4 av la D B M V K YK W P I J x A j un hg O
    ·obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZnB 23 av x M K YK V P I D A B O ay l S C E J
     ·exact ZrN 27 av D B YA x M V K YK P I j A E l S C J
   ·have V:0<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d,YG⟩:=uqm (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (44)
    ·exact ZrN 25 l YA D S B M K U V N I R A j av F hg un
    ·obtain O|O:=step53 k (83)
     ·exact ZtL 1 av D B x YA l S M K U V N I E A j F O
     ·obtain W|W:=step53 e (0)
      ·exact ZtL 3 av B x M K U V N D I S l F E A O J
      ·exact ZtL 0 av D B YA x M V K U N I j A E YB S J W
   ·have V:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d,YG,_⟩:=uiO (extra) D (by decide)
    obtain ⟨S,m⟩|⟨S,m,YI,YE⟩|⟨S,m,YI,YE⟩|⟨S,m,YI,YE,Ym⟩|⟨S,m,YI,YE,Ym⟩:=h.ubv high
    ·exact ZtL 22 Q m h.pay.floor av D B lm M V U P I A l J C E
    ·obtain O|O:=ubS h.q.hp (by decide) (43)
     ·obtain W|W:=ubS h.q.hp (by decide) (42)
      ·exact ZnB 20 l S x YE D Q B W M U V P I yn ya E A F
      ·obtain YD|YD:=step53 p (399)
       ·obtain YH|⟨YH,YO,Yf,YW,YV,YS⟩:=h.vCases
        ·exact Zhy 3 S m YE x D B l W M U V P I YD A YH E
        ·exact Zam 2 YB YE YD D Q B YO E YH
       ·obtain YH|⟨YH,YO,Yf,YW,YV,YS⟩:=h.vCases
        ·exact ZrN 20 B S x D m M U V YD P I A E W C J YH
        ·exact ZtL 13 M YE U V P I B n Q YB O YJ R YO A YS YH
     ·obtain ⟨W,YU⟩|W|⟨W,YU,Yj,YR⟩|⟨W,YU,Yj,YR⟩:=h.ueM high
      ·exact yk 8 S W
      ·exact Zhy 5 S x M YE U V P I D A B W l O C J E
      ·exact Zhy 1 S m YI x YR D B O l M U V P I A E J
      ·exact Zhy 2 S m YI x YR D B O l M U V P I A E J
    ·obtain O|⟨O,f,YC,s,YL,Yo⟩:=h.vCases
     ·obtain W|W:=ubS h.q.hp (by decide) (42)
      ·exact Zal 13 YJ lm m O W YN hg
      ·obtain ⟨YD,YQ⟩|YD|⟨YD,YQ,YT,YP⟩|⟨YD,YQ,YT,YP⟩:=h.ueM high
       ·exact yk 8 S YD
       ·exact ZaC 9 J m YI B W E O YD
       ·exact ZrN 21 B S x YP D YT M V U P I A YQ m J E O
       ·exact Zhy 4 S x M YP U V P I D B lm W m A J E O
     ·exact Zag 9 YJ YI Q J f O
    ·exact Zhy 6 S m x YE D B lm M l F U V P I A C E
    ·exact Zhy 6 S m x YE D B lm M l F U V P I A C E
   ·have V:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨n,d⟩:=ued (extra) D (by decide)
    obtain ⟨S,m⟩|S:=se E D
    ·simp only at m
     obtain ⟨O,f⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s,YL⟩|⟨O,f,YC,s,YL⟩:=h.ubv high
     ·exact ZtL 23 Q f h.pay.floor av D B lm M V m N I A l J C E
     ·exact ZtL 26 O f x s D B Q M m V N I J A C F E
     ·exact ZtL 16 high.w5 O f x s lm D Q l M m V N I A J E
     ·exact Zhy 7 O f x s D B lm M l F m V N I A C E
     ·exact Zhy 7 O f x s D B lm M l F m V N I A C E
    ·obtain ⟨O,f⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s,YL⟩|⟨O,f,YC,s,YL⟩:=h.ubv high
     ·exact ZtL 24 Q f h.pay.floor av S B lm M V P N I A l J C E
     ·exact ZtL 27 O f x s S B Q M P V N I J A C F E
     ·exact ZtL 17 high.w5 O f x s lm S Q l M P V N I A J E
     ·exact Zhy 8 O f x s S B lm M l F P V N I A C E
     ·exact Zhy 8 O f x s S B lm M l F P V N I A C E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   obtain o|⟨o,YM⟩|o:=hb2 E
   ·exact ZtL 14 o la B M K y V N av F x g J R A j E C
   ·obtain n|n:=ubS h.q.hp (by decide) (89)
    ·exact ZnB 16 o la l B n M V K y YM g R av yn ya A j F E
    ·exact ZtL 2 av o B YA x M V K y YM g j A E l n C J
   ·obtain ⟨n,d⟩|⟨n,d,YG,YF⟩|⟨n,d,YG,YF⟩|⟨n,d,YG,YF,Yn⟩|⟨n,d,YG,YF,Yn⟩:=h.ubv high
    ·exact ZtL 25 Q d h.pay.floor av o B lm M V y N g A l J C E
    ·exact Zhy 0 n d x YF o B Q M y V N g J A C F E
    ·exact ZtL 18 high.w5 n d x YF lm o Q l M y V N g A J E
    ·exact Zhy 9 n d x YF o B lm M l F y V N g A C E
    ·exact Zhy 9 n d x YF o B lm M l F y V N g A C E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   obtain o|⟨o,YM,Ys⟩|o:=hb3 E
   ·exact ZtL 15 o la B M K y V N av F x cm J R A j E C
   ·exact ZrN 23 YA o la av Q lm M K y V cm E YM j R A J C
   ·exact ZtL 21 Q h.pay.floor o B lm av l M V y N x cm R A E C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   obtain o|o:=ubV hb0 (by decide) (26)
   ·exact ZnB 18 YA av Q B lm E M V K y N j yn ya g R A J C
   ·exact ZnB 17 B o YA cm lm Q av M V K y N yn ya j R A J C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xa9 (z:wb9) (J:ℚ) (b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jI2 z:=by
 have h:=pay ⟨97895237,97895237,-97774177,20968909,56224189,-77192957,-14675946,0,5894563,141308725,1409826,20774090,-31273183,769264,2987233,0,1663387⟩ (0) (1088471) ⟨by decide,by decide,by decide,zO8⟩
 dsimp only [jI2,holds,coords,xJj,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (4353884:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zXi:JRulesB72 .d .psi 512 ⟨2389158661,2389158661,-2400269689,493932749,1372868887,-1866801496,-306606716,0,4000000010,4000000010,40026972,533131054,-811327312,4000000002,77356603,0,21964771⟩ 50703012 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hL
  have G:=h.q.hi
  have I:=h.q.he.2
  have J:=h.q.he.1
  have K:=h.cz
  have N:=h.limit
  have O:=h.pay.pos
  have S:=h.pay.pole.1
  have j:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,U,Q,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,F,YK,d⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩:=cost
  obtain ⟨x,M,YC,YB⟩|⟨x,M,YC,YB,YJ⟩:=uqn (mix) C (by decide);obtain V|⟨V,YF,YO,YN,YM,YL⟩:=h.vCases;obtain R|R:=ubS h.q.hp (by decide) (0);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩:=h.ucJ;exact ZsI 5 h.q.hK U C Q re d O YB F D P A G B K;exact ZsI 2 YG P m C Q re d O YB F A V G B K;exact Zab 21 I n R C W;exact Zab 21 I n R C W;exact Zab 21 I n R C W;exact Zab 21 I n R C W;exact Zab 21 I n R C W
  exact ZfW 8 N f ya U C Q re d O YB F D S A G B K;exact ZsI 1 U m d O h.so Q YB F h.b0 R I A G V B K;exact ZsI 3 d O YB F S C A U un ez kz V B G K;exact ZsI 8 h.q.hs C Q U ue d O YJ F S un A G B YB;obtain ⟨x,M⟩|⟨x,M,YC⟩:=uhz (mix) C (by decide);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (255);obtain R|⟨R,s⟩|R:=h.noGPay;exact ZbE 0 J ay V R az C hz.hw h.q.hv.2 D;exact Zpe 12 s h.pay.floor F M E av U C Q j ez A J B D K
  obtain ⟨f,g⟩|⟨f,g⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩:=h.ucJ;exact Zpe 13 g R F E M C Q U av h.q.ha A ez J B D K;exact Zpe 9 C R g F N U ez I M E m A G un B K;obtain P|⟨P,W,n,YD,YI,YH⟩:=h.vCases;exact Zlx 0 f m F o M E C Q J N G j A D B K;exact Zpe 19 F o M E S C A YA U J B G K W un P;exact Zpe 20 F o M E C Q N U I D m A G un B K;exact Zpe 22 hz.hw o C YA Q ue re F M E m un D A B K;obtain P|P|P|⟨P,W⟩|P|P|P:=h.zero67;exact yk 8 f P;exact gk 0 g P
  exact Zpe 27 f m F P M E N C Q G j A J D B K;exact Zpe 17 W C Q D F ue m un M E N G A j B K;exact Zlx 1 f o P m F E M C Q J G D j A B K;exact Zpe 24 f m P C Q J D F M E N G A j B K;exact Zpe 25 f m P F N M E C Q J G D A j B K;obtain P|⟨P,W,n,YD,YI,YH⟩:=h.vCases;exact Zpe 15 Q o C F M E m N ue ez A I un P B K;exact Zpe 14 YA o C F M E S A U J G W B K un P;exact ZfW 7 uv m F h.pay.floor C Q N ez J M E V ya A D B K;exact ZsI 7 rb F YC E m C Q U um A ez J B D M
  obtain ⟨x,M⟩:=ugc (mix) C (by decide);obtain V|⟨V,YF⟩|V:=h.noGPay;exact Zae 15 J C V az h.so hz.hw h.b0 h.q.hv.2 D;exact Zpe 11 YF h.pay.floor F M E av U C Q j ez A J B D K;obtain ⟨R,s⟩|⟨R,s⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩:=h.ucJ;exact ZfW 6 s V F E M C Q U av yn ya A ez J B D K;exact Zpe 10 C V s F N U ez I M E m A G un B K;exact Zpe 26 R m F l M E C Q J N G j A D B K;exact Zpe 18 F l M E C Q N U I D m A G un B K;exact Zpe 23 hz.hw l C YE Q ue re F M E m un D A B K
  exact Zpe 21 V l C F N U ez I M E m A G un B K;exact Zpe 16 Q l C N U ez I F M E m A G un B K
  obtain ⟨x,M⟩:=ugT (mix) C (by decide);exact ZsI 6 rb F M E m C Q U um A ez J B D K;obtain ⟨x,M,YC⟩|⟨x,M,YC⟩|⟨x,M⟩:=uqo (mix) C (by decide);exact ZsI 9 uk m F O YC E C A YG kz ez I G B K;exact ZsI 10 uk m F O YC E C A YG kz ez I G B M;obtain V|⟨V,YF⟩:=h.neg hz;exact ZsI 4 F O M E x kz uk m G S A V I B K;exact ZsI 11 um m F O M E x YF ez A V I B G K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,s,W,n,V,x,d,l,f,j,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  have M:=h.q.he.1
  have P:=h.cz
  have m:=h.b0
  have o:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩:=cost
  obtain ⟨N,J⟩|⟨N,J,O⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Ztc 18 D J h.pay.floor E V I U h.q.he.2 x h.q.hK B A K F P S R;exact Zjg 1 C D J h.so K E I V o m B f j A F M P S R;obtain K|K:=hf;exact ZlU 26 n N D h.so W E I O m A U M K F P S R;exact Zjg 2 C D h.so K E O I V o m B f j A F M P S R
  obtain ⟨N,J,O⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zpr 1 s C h.so W D E I O m A U M K F P S R;exact ZnI 19 C h.so K D E O I V o m B f j A F M P S R;obtain ⟨N,J,O⟩|⟨N,J⟩:=umh (ucN mix hp) C (by decide);exact ZlU 27 n C Q ef W E O J m A U M gr F P S R;exact Ztc 26 Q h.pay.floor V W B J I U her N A hw gr F P S R
  obtain ⟨N,J⟩:=uqh (ucN mix hp) C (by decide);exact Ztc 24 Q h.pay.floor V W B J I U her C A hw gr F P S R
  obtain ⟨N,J⟩:=uqi (ucN mix hp) C (by decide);exact Ztc 23 D h.pay.floor V W B J I U her C A hw gr F P S R
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,o,m,U,x,f,d,j,s,V,W,ay,n,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have J:=h.pay.pole.1
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step Q
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;exact Zqe 21 f E N hs U wx1 B wx3 hL wx0 O P V W Q A D C I K;exact Ztc 27 m U N hs wx1 B hL wx3 O E wx0 A P C D Q I K;obtain E|E:=nu;exact Zqe 22 f E N hs U wx3 B wx7 wx1 wx0 O P V W Q A D C I K
  exact Zly 0 m U N hs wx3 B wx1 wx7 O E wx0 A P C D Q I K;obtain E|E:=nu;exact Zqe 23 f E N hs U wx3 B wx7 wx1 wx0 O P V W Q A D C I K;exact Zly 1 m U N hs wx3 B wx1 wx7 O E wx0 A P C D Q I K;obtain E|E:=nu;exact Zqe 25 wx2 B lmu wx5 E N hs O V W F J j o A P C D I K;exact Zpr 0 h.q.hs hs wx2 B wx0 wx5 P s j h.q.hr J A F I D K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67;obtain S|S:=nu;exact Zqe 24 S N hs y71 w71 lmu B hL f h.q.hv.1 O J V W A D C K n F;exact Ztc 19 N hs y71 B lmu w71 O S j rv J P A C D K n F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hv.1
  have K:=h.cz
  have N:=h.q.hi
  have O:=h.q.hL
  have Q:=h.pay.pos
  have R:=high.w2
  have S:=h.pay.pole.1
  have d:=h.b0
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YC⟩|⟨F,YC⟩|⟨F,YC⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,M,U,YE⟩|⟨C,M,U⟩|⟨C,M,U⟩|⟨C,M⟩|⟨C,M,U,YE⟩|⟨C,M,U⟩|⟨C,M,U,_⟩|⟨C,M⟩:=one
  obtain ⟨YB,m,f,YH⟩:=wcn (extra) C (by decide);exact Zaa 10 I h.q.ha C B g h.q.hv.2 hw d hg
  obtain ⟨YB,m,f⟩:=wco (extra) C (by decide);exact Zaa 17 I h.q.ha C B g h.q.hv.2 hw d hg
  obtain ⟨YB,m,f⟩:=uqj (extra) C (by decide);exact ZnI 20 B s g C hw U Q M f av S A yn ya d hg D K I
  have ineq:=ex rfl rfl F C
  obtain ⟨YB,m⟩:=uqk (extra) C (by decide);obtain W|W:=ubS h.q.hp (by decide) (230);exact ZnI 22 s g C B W M Q O ineq av S A d I yn ya D K hg;exact Ztc 20 av C B g x M Q O ineq d A s F W E D N K
  obtain ⟨YB,m,f,YH⟩:=uql (extra) C (by decide);obtain W|W:=ubS h.q.hp (by decide) (204);exact ZnI 23 s g C B W YE Q M YH av S A d I yn ya D K hg;exact Ztc 21 av C B g x YE Q M YH d A s F W E D N K
  obtain ⟨YB,m,f⟩:=uqm (extra) C (by decide);obtain W|W:=ubS h.q.hp (by decide) (179);obtain J|J:=step53 e (0);exact Zam 18 I C g s d B h.q.ha hg W J;exact Ztc 22 I C B la av U Q f O x N S hg A d J D K;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnI 25 av x U Q f O C A B J ay D s W E K F N;obtain n|n:=step53 k (333);exact Zpr 2 um C x g W s U Q f O A F D d K n I;obtain l|⟨l,YJ,YQ,YP,YO,YN⟩:=h.vCases;exact ZnI 24 av C x B U Q f O hg J ya A E n D N K l;exact Zac 3 ya J YJ
  obtain ⟨YB,m,f,_⟩:=uiO (extra) C (by decide);obtain W|⟨W,o,YW,YV,YM,YL⟩:=h.vCases;obtain ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩:=h.ubv high;exact Zly 2 R P h.pay.floor av C B lm U M f s W A E F D K;obtain n|n:=ubS h.q.hp (by decide) (170);exact ZnI 21 B J x V C R n U M f h.q.hv.2 F yn ya A D I K;obtain l|l:=step53 p (1679);obtain ⟨YF,YD⟩|YF|⟨YF,YD,YI,YG⟩|⟨YF,YD,YI,YG⟩:=h.ueM high;exact Zar 16 h.q.he.2 P l YD C B n un J F;exact Zly 14 J V x C s B n U f M A D K l YF I F
  exact Zly 12 J YG x s C P B U f M l YD A W D K F;exact Zly 13 J YG x C j P B U f M l A YD D K F W;exact Ztc 17 B J x C P U f l M A F n D E N K W;exact Zjg 4 J x U V f M C B lm yn ya P A N F W D K;exact Zly 8 J P x V C B lm U M f s I A F D E K;exact Zly 8 J P x V C B lm U M f s I A F D E K;obtain ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩:=h.ubv high;exact yk 8 YM J;exact Ztc 16 B V C R U M f o S A YL s N F D K W;exact Zag 9 h.q.he.2 j R N o W;exact Zad 0 s R P o W;exact Zad 0 s R P o W
  obtain ⟨YB,m⟩:=ued (extra) C (by decide);obtain ⟨W,o⟩|W:=se F C;simp only at o;obtain ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩:=h.ubv high;exact Zly 3 R P h.pay.floor av C B lm o O m s N A E F D K;exact Zly 5 J P x V C B R o O m N A I E F D K;obtain n|⟨n,YK,YU,YT,YS,YR⟩:=h.vCases;exact Zjg 3 J x o V m O C B lm yn ya P A N F n D K;exact Zag 9 h.q.he.2 j R N YK n;exact Zly 9 J P x V C B lm o O m s I A F D E K;obtain n|n:=ubS h.q.hp (by decide) (171)
  exact Zly 10 J P x V C B lm n s o m O A F D K I;exact Zly 7 J x o m V O B C A high.w5 s N n D E K F;obtain ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩:=h.ubv high;exact Zly 4 R P h.pay.floor av W B lm M O m s N A E F D K;exact Zly 6 J P x V W B R M O m N A I E F D K;exact Ztc 25 high.w5 J P x V lm W R s M O m A N F D K;exact Zly 11 J P x V W B lm M O m s I A F D E K;exact Zly 11 J P x V W B lm M O m s I A F D E K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZnI 27 y Q O y2 g av R B lm yn ya d S A N E K YC F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zjg 0 y Q O y2 g av R B lm yn ya d S A N E K cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZnI 26 y Q g av R B lm F O y2 yn ya d S A N E K YC
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xfD (z:wb9) (J:ℚ) (b:J+1024<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jdC z:=by
 have h:=pay ⟨2389158661,2389158661,-2400269689,493932749,1372868887,-1866801496,-306606716,0,4000000010,4000000010,40026972,533131054,-811327312,4000000002,77356603,0,21964771⟩ (50703012) (0) ⟨by decide,by decide,by decide,zXi⟩
 dsimp only [jdC,holds,coords,xvI,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zXu:MixRules62 .psi 16 ⟨520159427,260079964,-293363388,90165348,113775573,-203940781,-55395959,0,6661712,74477382,0,29189776,-60824157,38344580,9206004,1260166,0⟩ 3604997:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,m,uv,av,uk,ur,l,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.q.hL
  have F:=h.q.hv.1
  have G:=h.bi
  have I:=h.q.hX
  have K:=h.cz
  have R:=h.q.he.2
  have S:=h.q.he.1
  have V:=h.pay.pole.1
  have d:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,P,N,kz,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨A,O,U,YB⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩:=cost
  obtain ⟨j,J,o,f⟩|⟨j,J,o,f,YA⟩:=uqn (mix) A (by decide);obtain ⟨D,M⟩|⟨D,M⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩:=h.ucJ;exact Zgk 6 x A N P U f B O D K n G C F;exact Zgk 14 kz A N P U f B O m K G C F n;exact ZbV 14 A D m M Q N U s f B O R K G C;exact ZbV 14 A D m M Q N U s f B O R K G C;exact ZbV 14 A D m M Q N U s f B O R K G C;exact ZbV 14 A D m M Q N U s f B O R K G C;obtain g|g:=ubS h.q.hp (by decide) (0);exact Zab 21 R Q g A M;exact Zgk 15 kz A N P g U m n f B O K G C
  exact Zgk 7 x A N P U YA B O V n f G C F;obtain ⟨j,J⟩|⟨j,J,o⟩:=uhz (mix) A (by decide);obtain ⟨D,M⟩|⟨D,M⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩:=h.ucJ;exact Zgk 9 S A N P l I n J B E D G C K;exact ZbV 15 A M I J B E h.limit P s S m K n G C;exact Zgk 8 d A N P I J B E m K G C F n;exact Zgk 8 d A N P I J B E m K G C F n;exact Zgk 8 d A N P I J B E m K G C F n;exact Zgk 8 d A N P I J B E m K G C F n;exact Zgk 8 d A N P I J B E m K G C F n;exact Zgk 10 S A N P l I n o B E V G C J
  obtain ⟨j,J⟩:=ugc (mix) A (by decide);exact Zgk 11 S A N P l I n J B E V G C K
  obtain ⟨j,J⟩:=ugT (mix) A (by decide);obtain D|⟨D,M⟩|D:=h.noGPay;exact ZbV 16 um az m D A N I J B E K G s S F;exact Zgk 13 S A N P l I n J B E D G C K;exact Zgk 12 S A N P l I n J B E V G C K;obtain ⟨j,J,o⟩|⟨j,J,o⟩|⟨j,J⟩:=uqo (mix) A (by decide);obtain D|D:=ubS h.q.hp (by decide) (1);exact Zai 4 F A x s D;exact Zgk 18 uk A m h.so kz s D J o B E K G C;exact Zgk 17 uk m I A x kz s o B E G C J R;obtain D|D:=ubS h.q.hp (by decide) (3);exact Zai 5 F j x s D;exact Zgk 16 uk m I J B E h.so kz s D R K G C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 V l hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,s,Q,S,m,j,n,x,W,f,ay,N,g⟩:=h.basics
  have B:=h.q.he.2
  have C:=h.q.hv.2
  have E:=h.q.hi
  have F:=h.q.hX
  have J:=h.q.hL
  have O:=h.cz
  have P:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨A,K⟩|⟨A,K⟩|⟨A,K,U⟩|⟨A,K,U⟩|⟨A,K⟩:=cost
  obtain ⟨I,D⟩|⟨I,D,M⟩:=ulh (ucN mix hp) A (by decide);obtain R|R:=hf;exact ZpY 8 F D N J h.so j Q h.pay.pole.1 O B C R P E V;exact Zsh 13 A D h.so R F m h.q.hv.1 N J h.pay.pole.1 O W f B P E V;exact ZpY 6 S A Q h.so F M J N O gr her B C P E
  obtain ⟨I,D,M⟩:=uet (ucN mix hp) A (by decide);exact ZpY 0 S A Q h.so F M J N O gr her B C P E;obtain ⟨I,D,M⟩|⟨I,D⟩:=umh (ucN mix hp) A (by decide);exact ZpY 1 S I Q h.so F M N D O gr her B C P E;exact ZpY 3 S Q F D N I gr hw her J O B P C E
  obtain ⟨I,D⟩:=uqh (ucN mix hp) A (by decide);exact ZpY 4 S Q F D N A gr hw her J O B P C E
  obtain ⟨I,D⟩:=uqi (ucN mix hp) A (by decide);exact ZpY 5 S Q F D N A gr hw her J O B P C E
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev S ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,g,U,m,W,uk,ur,n,f,j,ay,o,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have O:=h.q.hv.2
  have P:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step S
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;exact Zpl 22 D hs I hX wx3 E W P hL wx0 B J f j S A K C;exact ZlJ 7 m U hX I hs wx3 E hL J D wx0 A O K C S;obtain D|D:=nu;exact Zpl 23 D hs I wx2 wx7 E W P wx0 wx1 B J f j S A K C
  exact ZlJ 8 m U wx2 I hs wx7 E wx1 J D wx0 A O K C S;obtain D|D:=nu;exact Zpl 24 D hs I wx2 wx7 E W P wx0 wx1 B J f j S A K C;obtain N|N:=ubS h.q.hp (by decide) (3);obtain Q|Q:=step53 k (1);exact ZbE 6 P wx0 D hk I O h.b0 S Q;exact ZlJ 10 g U wx2 wx7 E wx1 J hk K Q O D wx0 N A S;exact ZpY 2 m U wx2 I hs wx7 E wx1 N A J F O K C;obtain D|D:=nu;exact Zsh 14 xmu lmu D I hs W rv wx5 E B S J n A K C d;obtain N|⟨N,YE,YD,YC,YB,s⟩:=h.vCases;obtain Q|⟨Q,YA⟩:=uca nuq
  exact ZlJ 11 g U wx1 I hs wx5 E wx0 J D K C Q F A N;exact ZpY 7 n U wx1 I hs wx5 E wx0 l A J F K C N;exact ZmJ 27 hk I wx1 wx5 E wx0 J B F s A K C rv N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-48+3*U67<=yT:=Zaf 19 y um67
  have w71:-32+2*U67<=yW:=Zaf 20 y2 ur67;obtain V|V:=nu;exact Zpl 21 V hs I w71 lmu hL hX W P o B J f j A K C F;obtain D|⟨D,x⟩:=uca nuq;exact Zle 20 hk I xmu w71 o lmu V D F J B m d K C A;exact ZlJ 1 I hs rv n U xmu w71 o D x F J B A K C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.pay.pole.1
  have M:=h.cz
  have N:=h.bi
  have V:=high.w2
  have j:=h.so
  have YA:=h.q.hv.2
  have YB:=h.q.he.1
  have YJ:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,s⟩|⟨E,s⟩|⟨E,s⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,P,o,YR⟩|⟨C,P,o⟩|⟨C,P,o⟩|⟨C,P⟩|⟨C,P,o,YR⟩|⟨C,P,o⟩|⟨C,P,o,_⟩|⟨C,P⟩:=one
  obtain ⟨n,U,S,YI⟩:=wcn (extra) C (by decide);exact Zaa 5 YJ h.q.ha C B j YA hw h.b0 hg
  obtain ⟨n,U,S⟩:=wco (extra) C (by decide);exact Zaa 12 YJ h.q.ha C B j YA hw h.b0 hg
  obtain ⟨n,U,S⟩:=uqj (extra) C (by decide);exact Zle 26 j av m la C B hw I S F P A YA M hg YJ
  obtain ⟨n,U⟩:=uqk (extra) C (by decide);obtain Q|⟨Q,d,YQ,YH,YP,YG⟩:=h.vCases;exact ZlJ 4 av C B la j m I U F J Q A M hg N D;obtain O|O:=ubS h.q.hp (by decide) (7);exact Zai 21 A C YH B O d hg;exact ZaC 2 D hw B d ie O E Q
  obtain ⟨n,U,S,YI⟩:=uql (extra) C (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (6);obtain O|⟨O,f,l,YE,YL,YO⟩:=h.vCases;exact ZlJ 5 av C m la B o O YI F P Q M A hg N D;exact Zai 24 A C YE B Q f hg;exact ZmJ 24 C j o YI F P Q A M K uv un E N D
  obtain ⟨n,U,S⟩:=uqm (extra) C (by decide);obtain Q|⟨Q,d,YQ,YH,YP,YG⟩:=h.vCases;obtain O|O:=ubS h.q.hp (by decide) (5);exact Zsh 10 h.b0 av m la P S F J M C B yn ya O A YJ hg;obtain ⟨R,x⟩|R|⟨R,x,YD,YF⟩|⟨R,x,YD,YF⟩:=h.ueM high;exact ZmJ 25 C j P S F J O A M R um E N D Q;exact ZlJ 6 av m P S F J M C B R O YB N D E Q;obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YC x;exact ZmJ 26 C R m j P S F J O A M E N D Q;exact ZmJ 26 C R m j P S F J O A M E N D Q
  obtain O|O:=ubS h.q.hp (by decide) (5);exact Zal 0 A C YH B O d hg;exact ZlJ 9 P S F J K C M YG B O ie YA N d E D
  obtain ⟨n,U,S,_⟩:=uiO (extra) C (by decide);obtain Q|⟨Q,d,YQ,YH,YP,YG⟩:=h.vCases;obtain ⟨O,f⟩|⟨O,f,l,YE⟩|⟨O,f,l,YE⟩|⟨O,f,l,YE,YL⟩|⟨O,f,l,YE,YL⟩:=h.ubv high;exact Zsh 12 I S F av C B g yn ya P M O A N D E Q;exact Zsh 7 g O m C l B I S F P M yn ya N D E Q;obtain R|R:=ubS h.q.hp (by decide) (5);obtain YC|YC:=ubS h.q.hp (by decide) (4);exact Zaj 24 A YA f g YC h.q.ha hg;obtain YN|YN:=step53 e (0);exact Zak 27 D g l V f hg R YN;obtain YK|YK:=step53 k (13);exact ZbE 12 A C B g f Q E YK
  exact ZpY 12 O m I S F P n M E YC A N D YK Q;exact ZpY 11 O m I F S C high.w5 R f P M N D E Q;exact ZlJ 12 O f m C B g I N ie S F P YB M E Q;exact ZlJ 12 O f m C B g I N ie S F P YB M E Q;exact Zle 21 B C V I S F P M K d YG A N D E Q
  obtain ⟨n,U⟩:=ued (extra) C (by decide);obtain ⟨Q,d⟩|Q:=se E C;simp only at d;obtain O|⟨O,f,l,YE,YL,YO⟩:=h.vCases;obtain ⟨R,x⟩|⟨R,x,YD,YF⟩|⟨R,x,YD,YF⟩|⟨R,x,YD,YF,YS⟩|⟨R,x,YD,YF,YS⟩:=h.ubv high;exact Zsh 11 I U F J av C B g yn ya M R A N D E O;exact Zsh 8 g R m C YD B I U F J M yn ya N D E O;exact Zsh 15 R m I U F J M C B g yn ya A N D E O;exact ZlJ 13 R x m C B g I N ie U F J YB M E O;exact ZlJ 13 R x m C B g I N ie U F J YB M E O;exact Zle 22 B C V I U F J M K f YO A N D E O
  exact ZpY 9 high.w5 Q V I uv m K U F J M A N D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain W|⟨W,YM⟩|W:=hb2 E;exact ZlJ 2 j W la B av I s y2 J m K M A E N D;exact Zle 24 j W la B av I s y2 m YM K M A E N D;obtain n|⟨n,U,S,YI,YV,YT⟩:=h.vCases;exact Zsh 9 av m I y2 J s M W B g yn ya A N D E n;exact Zle 23 B W V I y2 J s M K U YT A N D E n
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain W|⟨W,YM,YU⟩|W:=hb3 E;exact ZlJ 3 j W la B av I cm y2 J m K M A E N D;exact ZlJ 0 j av V la W B m YU y2 cm YM M A E N D;exact ZpY 10 high.w5 W V I uv m K y2 J cm M A N D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain W|W:=ubV hb0 (by decide) (26);exact Zle 25 j av la V B g m I E y2 J s M A N D;exact Zle 27 j av W la V B g cm m I y2 J M A N D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem ze2 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):zqr z:=by
 have h:=pay ⟨520159427,260079964,-293363388,90165348,113775573,-203940781,-55395959,0,6661712,74477382,0,29189776,-60824157,38344580,9206004,1260166,0⟩ (3604997) ⟨by decide,by decide,by decide,zXu⟩
 dsimp only [zqr,holds,coords,zpP,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zC8:JRulesB72 .z .psi 64 ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,m,uv,av,uk,ur,o,l,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.hv.1
  have O:=h.q.hi
  have Q:=h.q.he.1
  have R:=h.cz
  have f:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,P,K,s,j,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,U,S⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain ⟨N,G,V,g⟩|⟨N,G,V,g,YF⟩:=uqn (mix) B (by decide);obtain M|⟨M,d,YE,YD,YC,YB⟩:=h.vCases;obtain x|⟨x,YA⟩:=h.cash67;exact ZoO 2 h.q.hs B K o U S R E O m C n A D M;exact Zkr 24 n uk B K o U S R E C O x A D M;exact Zkr 25 U S R E B C h.pay.pole.1 P W s A D n O M;exact Zkr 26 s B K P o U S g E C m A D O n;obtain ⟨N,G⟩|⟨N,G,V⟩:=uhz (mix) B (by decide);obtain M|⟨M,d⟩|M:=h.noGPay;exact ZeE 19 az M B K I C R E F m A D um Q h.q.hv.2 J;exact ZjC 14 I C d R h.pay.floor B K o l ya F P Q f A D J
  exact ZeE 18 o M B K I C R P f F h.pay.pole.1 av n A D J;exact ZjC 17 I rb h.pay.floor l ya C G B P K f F W Q A D J
  obtain ⟨N,G⟩:=ugc (mix) B (by decide);exact ZjC 16 I rb h.pay.floor l ya C R B P K f F W Q A D J
  obtain ⟨N,G⟩:=ugT (mix) B (by decide);exact ZjC 15 I rb h.pay.floor l ya C R B P K f F W Q A D J;obtain ⟨N,G,V⟩|⟨N,G,V⟩|⟨N,G⟩:=uqo (mix) B (by decide);exact Zkr 27 s C m B j uk uv W G R E F A D O;exact ZoO 0 s C m B j uk uv W I G E F A D O;exact ZoO 1 s C m N j uk uv W I R E F A D O
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,g,m,U,W,x,d,l,o,s,ay,Q,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pole.1
  have E:=h.q.hX
  have F:=h.q.hi
  have J:=h.pay.pos
  have M:=h.q.hL
  have P:=h.cz
  have R:=h.q.hv.2
  have S:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,N⟩|⟨B,D,N⟩|⟨B,D⟩:=cost
  obtain ⟨I,K⟩|⟨I,K,j⟩:=ulh (ucN mix hp) B (by decide);obtain O|O:=hf;exact ZjD 11 C x lf h.pay.floor D W U R h.q.hK O E P M S A Q V;exact Zmf 12 B D h.so O E P J M S C W o s h.b0 A F n Q V;exact ZoR 8 V I D h.so m Q gr U f her E P J M h.b0 A F
  obtain ⟨I,K,j⟩:=uet (ucN mix hp) B (by decide);exact ZoR 7 V B h.so m Q gr U f her E D P J M h.b0 A F;obtain ⟨I,K,j⟩|⟨I,K⟩:=umh (ucN mix hp) B (by decide);obtain O|O:=hf;exact ZoR 9 B N h.so E P J O F S h.b0 C K A U n Q V;exact Zqp 22 I N h.so W O E P J her S K C h.b0 A F n Q V;exact ZjD 14 E N P h.pay.floor W M C Q gr I hw her f U R A F
  obtain ⟨I,K⟩:=uqh (ucN mix hp) B (by decide);exact ZjD 13 E N P h.pay.floor W M m Q gr B hw her f A U R F
  obtain ⟨I,K⟩:=uqi (ucN mix hp) B (by decide);exact ZjD 12 E D P h.pay.floor W M m Q gr B hw her f A U R F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev P ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,f,d,S,W,j,x,n,m,U,V,ay,o,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step P
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl E).1 hL;obtain F|F:=nu;exact ZoT 14 hs K F hX wx1 N B C O I j U V wx0 lh A J D f P;exact ZjD 1 K hk hX wx1 N B C O S lh A J W s F wx0 D P;obtain F|F:=nu;exact ZoT 15 hs K F wx2 wx3 N B C O I j U V wx0 wx1 A J D f P;exact ZjD 2 K hk wx2 wx3 N B C O S wx1 A J W s F wx0 D P;obtain F|F:=nu;exact ZoT 16 hs K F wx2 wx3 N B C O I j U V wx0 wx1 A J D f P;exact ZjD 3 K hk wx2 wx3 N B C O S wx1 A J W s F wx0 D P
  have lz:=(logs rfl E).2 wx0;exact ZoR 6 K hk x S m n rv wx1 wx2 N B O lz A J D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-192+3*U67<=yT:=Zaf 13 y um67
  have w71:-128+2*U67<=yW:=Zaf 15 y2 ur67;obtain Q|Q:=nu;exact ZoT 17 xmu y71 N B lmu K Q hs m C j U V O I D A f o E;exact ZjD 7 K n hk xmu y71 S m lmu Q W rv N B O A D o E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have E:=h.pay.pole.1
  have F:=h.q.hc
  have I:=h.q.hX
  have J:=h.q.he.1
  have N:=h.q.hi
  have O:=h.cz
  have P:=h.pay.pos
  have Q:=h.q.hL
  have R:=high.w2
  have S:=h.q.hv.1
  have x:=h.b0
  have l:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,d⟩|⟨D,d⟩|⟨D,d⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,M,K,YB⟩|⟨C,M,K⟩|⟨C,M,K⟩|⟨C,M⟩|⟨C,M,K,YB⟩|⟨C,M,K⟩|⟨C,M,K,_⟩|⟨C,M⟩:=one
  have lz:=(logs rfl D).1 M
  obtain ⟨o,n,YA,YE⟩:=wcn (extra) C (by decide);exact Zaa 7 S h.q.ha C B l h.q.hv.2 hw x hg
  obtain ⟨o,n,YA⟩:=wco (extra) C (by decide);exact Zaa 14 S h.q.ha C B l h.q.hv.2 hw x hg
  have lz:=(logs rfl D).1 M
  obtain ⟨o,n,YA⟩:=uqj (extra) C (by decide);exact ZjD 8 ie la l C g B hw I K O P E lz A F S hg x
  obtain ⟨o,n⟩:=uqk (extra) C (by decide);exact Zqp 27 l C la B g I J M O P Q E N A F x un hg
  have lz:=(logs rfl D).1 M
  obtain ⟨o,n,YA,YE⟩:=uql (extra) C (by decide);exact ZjD 0 l C la B g K J YB O P E lz N A F x un hg
  obtain ⟨o,n,YA⟩:=uqm (extra) C (by decide);obtain f|f:=ubS h.q.hp (by decide) (22);exact ZjD 10 N la C f B M K O P Q g S E un A F x hg;exact Zqp 23 C l B g ut uv ie f M K O P Q x A F D N
  have lz:=(logs rfl D).1 M
  obtain ⟨o,n,YA,_⟩:=uiO (extra) C (by decide);obtain f|⟨f,m,YH,YG,YF,YD⟩:=h.vCases;obtain ⟨U,W⟩|⟨U,W,j,V⟩|⟨U,W,j,V⟩|⟨U,W,j,V,YC⟩|⟨U,W,j,V,YC⟩:=h.ubv high;exact ZjD 17 R W h.pay.floor C g B s I K ie J O lz f A F D;exact Zmf 10 B V s C R I K O N yn ya lz f ut U A F D;exact Zmf 11 I K V O C B s N h.q.he.2 lz yn ya ut U A F D f;exact ZjD 15 W V C B s I K O lz ie S J ut U A F D;exact ZjD 15 W V C B s I K O lz ie S J ut U A F D;exact Zqp 24 B h.pay.floor C R I K O h.q.he.2 N E lz m A F D f YD
  obtain ⟨o,n⟩:=ued (extra) C (by decide);obtain ⟨f,m⟩|f:=se D C;simp only at m;obtain ⟨U,W⟩|⟨U,W,j,V⟩|⟨U,W,j,V⟩|⟨U,W,j,V,YC⟩|⟨U,W,j,V,YC⟩:=h.ubv high;exact ZjD 18 R W h.pay.floor C B s g uv ie I m N O Q A F D;exact Zqp 26 B j V s C R g I m O ut U Q N A F D;exact ZjD 9 g V C R B s I m O Q N ut U A F h.q.he.2 D;exact ZjD 16 W V C B s I m O Q ie S J ut U A F D;exact ZjD 16 W V C B s I m O Q ie S J ut U A F D;exact Zqp 25 B h.pay.floor f R s ie h.q.hv.2 g I M O ut E Q A F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZjD 4 l la g R B s I y O P J Q E A N x d D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZjD 5 l la g R B s I y O P J Q E A N x cm D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZjD 6 l la g R B s I y O P J Q E D A N x d
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xox (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):qtx z:=by
 have h:=pay ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ (0) (0) ⟨by decide,by decide,by decide,zC8⟩
 dsimp only [qtx,holds,coords,qwV,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem xUT (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):qtx z:=by
 have h:=pay ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ (0) (0) ⟨by decide,by decide,by decide,zC8⟩
 dsimp only [qtx,holds,coords,qwV,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQH:weh .p 512 ⟨3193887816,2771411937,-3999999980,1137881814,862118301,-1999999975,-518667240,0,282445049,4000000010,0,1156608825,-744849075,3738551,109979273,44050234,28796900⟩ 1860401642:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,U,um,f,uv,av,uk,ur,n,yn,ya,ay,cm,rb⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hc
  have E:=h.pay.pole.1
  have I:=h.q.he.2
  have K:=h.bi
  have M:=h.cz
  have Q:=h.q.hL
  have S:=h.q.he.1
  have W:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,V,N,o,m,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,B,F,J⟩|⟨A,B,F,J,d⟩|⟨A,B⟩|⟨A,B,F⟩|⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩:=cost
  obtain G|⟨G,g,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨R,O⟩|⟨R,O⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩:=h.ucJ;exact Zos 2 h.q.hs U n N A M J F B D K C G R;obtain x|x:=ubS h.q.hp (by decide) (0);exact Zos 1 h.q.hs A N l M J F B D K G C f U;exact Zgk 19 A h.so M J F h.b0 B D x I C f U G;exact ZdC 26 A O P N M J F B D I K G C f U;exact ZdC 26 A O P N M J F B D I K G C f U;exact ZdC 26 A O P N M J F B D I K G C f U;exact ZdC 26 A O P N M J F B D I K G C f U;exact ZdC 26 A O P N M J F B D I K G C f U
  exact Zgk 25 M J F B D K A V U E s o G C;exact Zgk 20 n V o N A J d F B D K U C E;obtain G|⟨G,g⟩|G:=h.noGPay;exact Zae 10 S A G az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zgk 24 S h.q.hr V N A M B W Q D K U C G;exact Zgk 21 S n V N A M B W Q D K U C E;exact Zgk 22 S n V N A B F W Q D K U C E;exact Zgk 23 S n V N A M B W Q D K U C E;exact Zgk 26 M F B Q f A D K m E o s I C;exact Zgk 27 B F W Q f A D K m E o s I C;obtain G|G:=ubS h.q.hp (by decide) (127);exact Zai 10 h.q.hv.1 A m s G
  exact Zos 0 A B h.so o G s M W Q K f D E C
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 N I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,U,F,Q,n,V,R,W,O,P,m,J,j⟩:=h.basics
  have C:=h.pay.pole.1
  have E:=h.q.he.2
  have K:=h.q.hi
  have M:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩:=ucN cost hp
  exact ZsD 26 B A h.so sB h.cz M F C h.q.hL J gr h.b0 her I E K;exact ZsD 27 A h.so sB h.cz M D F C h.q.hL J gr h.b0 her I E K;exact ZsD 23 B h.so sB h.cz M D F C A J gr h.b0 her I E K;exact ZsD 25 h.cz A M sB F C h.q.hL h.bi J gr B hw her I E K
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,U,x,V,o,W,d,s,j,m,n,ay,f,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.he.2
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have R:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,F⟩|⟨B,F,K,P⟩|⟨B,F,K,P⟩|⟨B,F,K⟩:=eqn;obtain D|D:=nu;exact ZfY 23 D sB hk N O W Q E F hX hL I B R A C U S;exact Zpr 25 N hk sB O hX F V A hL I R D B Q E C S;obtain D|D:=nu;exact ZfY 24 D sB hk N O W Q E P K F I B R A C U S;exact Zpr 26 N hk sB O K P V A F I R D B Q E C S;obtain D|D:=nu;exact ZfY 25 D sB hk N O W Q E P K F I B R A C U S;exact Zpr 27 N hk sB O K P V A F I R D B Q E C S;exact Zsg 3 h.q.hs hk N j Q O K F h.bi B I U J A sn C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact ZfY 27 sB y xmu lmu B hk N O f R W Q h.q.he.1 C A U J sn;exact Zpr 20 hk N O y xmu R lmu V B f rv J A Q h.q.he.1 C sn
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.pay.pole.1
  have I:=h.q.hX
  have J:=h.q.hL
  have M:=h.cz
  have P:=high.w2
  have S:=h.bi
  have U:=h.q.he.1
  have V:=h.so
  have W:=h.b0
  have n:=h.q.hv.1
  have YE:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,g⟩|⟨K,g⟩|⟨K,g⟩:=h.bucket l
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,D,N,YB⟩|⟨F,D,N⟩|⟨F,D,N⟩|⟨F,D⟩|⟨F,D,N,YB⟩|⟨F,D,N⟩|⟨F,D,N,_⟩|⟨F,D⟩:=one;exact Zaa 10 n h.q.ha F A V h.q.hv.2 hw W l;exact Zaa 17 n h.q.ha F A V h.q.hv.2 hw W l;exact Zlz 0 hw j sB V F A M I N D B E W av n s l;exact Zpr 17 F V sB A M av j YE D I J B W E C s l;obtain Q|Q:=ubS h.q.hp (by decide) (204);exact Zlz 1 M N YB D B sB V F A Q YE av n E W s l;exact Zpr 18 F V sB A M av j YE YB N D B W E C s l;obtain Q|⟨Q,m,o,YD,YF,YG⟩:=h.vCases
  obtain O|O:=ubS h.q.hp (by decide) (179);obtain YA|YA:=step53 e (0);exact Zam 18 n F V j W A h.q.ha l O YA;exact ZfY 21 V sB la F A M N x E D J B yn ya W l Q YA;obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZsD 24 F V sB M D N x E J B W K O U C Q;exact ZfY 18 F V sB A M N x E D J B U C W YA ya l Q;exact Zpr 19 F V sB A M N D J B j h.q.hv.2 W E m l YG C;obtain ⟨Q,m⟩|⟨Q,m,o,YD⟩|⟨Q,m,o,YD⟩|⟨Q,m,o,YD,YF⟩|⟨Q,m,o,YD,YF⟩:=h.ubv high;exact Zlz 6 P F A lm av uv j M N I D B S K sn Q C
  obtain O|O:=ubS h.q.hp (by decide) (170);exact ZfY 26 o S F sB P A O M I N x s D B n yn ya l;exact Zpr 21 A F o sB O j M N I D sn B S x s K C;obtain O|⟨O,R,f,d,YC,YH⟩:=h.vCases;exact ZfY 22 M I N x sB s D B F S A lm yn ya m K C O;exact Zag 9 YE o P C R O;obtain O|O:=ubS h.q.hp (by decide) (171);exact Zlz 5 m o S F sB j lm A O M N I x s D B l;exact Zsg 2 o F sB high.w5 O j M I N x s D B S K C;exact Zlz 2 m o F sB A lm j M N I x s D B S K C;obtain ⟨Q,m⟩|Q:=se K F;simp only at m
  obtain ⟨O,R⟩|⟨O,R,f,d⟩|⟨O,R,f,d⟩|⟨O,R,f,d,YC⟩|⟨O,R,f,d,YC⟩:=h.ubv high;exact Zlz 7 P F A lm av uv j M D I J B S K sn O C;exact Zpr 22 A F R P M D I J B S j U x s K sn C;exact Zsg 0 high.w5 R F P j M D I J B S x s K sn C;exact Zlz 3 R f F sB A lm j M D I J x s B S K C;exact Zlz 3 R f F sB A lm j M D I J x s B S K C;obtain ⟨O,R⟩|⟨O,R,f,d⟩|⟨O,R,f,d⟩|⟨O,R,f,d,YC⟩|⟨O,R,f,d,YC⟩:=h.ubv high;exact Zlz 8 P Q A lm av uv j M D I J B S K sn O C;exact Zpr 23 A Q R P M D I J B S j U x s K sn C
  exact Zsg 1 high.w5 R Q P j M D I J B S x s K sn C;exact Zlz 4 R f Q sB A lm j M D I J x s B S K C;exact Zlz 4 R f Q sB A lm j M D I J x s B S K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZfY 19 A P V M y I J av W yn ya g K j U C E sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZfY 20 A P V M y I J av W yn ya cm K j U C E sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zpr 24 A P V M y I J cm W g av j s U C E sn
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSW (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .p 512 d E -> 0<=T0 512 z d+E*z.x23):xwn z:=by
 have h:=pay ⟨3193887816,2771411937,-3999999980,1137881814,862118301,-1999999975,-518667240,0,282445049,4000000010,0,1156608825,-744849075,3738551,109979273,44050234,28796900⟩ (1860401642) (by decide) (by decide) (by decide) zQH
 dsimp only [xwn,holds,coords,xy2,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zOu:weh .p 256 ⟨4000000500,4000000500,-2921484481,873760826,586981539,-1277044635,-678830266,0,258946509,4000000010,0,523808060,-216376589,4988458,0,0,36062784⟩ 1139464920:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,um,W,uv,av,uk,ur,s,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hc
  have F:=h.so
  have G:=h.b0
  have M:=h.cz
  have R:=h.q.he.1
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,d,K,x,V,f,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,E,O,I⟩|⟨A,E,O,I,j⟩|⟨A,E⟩|⟨A,E,O⟩|⟨A,E⟩|⟨A,E,O⟩|⟨A,E,O⟩|⟨A,E⟩:=cost
  obtain J|⟨J,n,YB,YA,l,g⟩:=h.vCases;obtain ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩:=h.ucJ;exact ZnY 25 h.q.hs K A F J M I G P D Q C;exact ZnY 26 h.q.hs K A F J M I G D W P C;exact Zau 19 f J N K F A M I G D W P C;exact Zau 19 f J N K F A M I G D W P C;exact Zau 19 f J N K F A M I G D W P C;exact Zau 19 f J N K F A M I G D W P C;exact Zau 19 f J N K F A M I G D W P C;exact ZnY 24 M I A F G P D B m x J C;exact ZnY 19 h.q.hr s K F A I j G P D B C;obtain J|⟨J,n⟩|J:=h.noGPay
  exact Zae 9 R A J f F hz.hw G h.q.hv.2 h.q.hv.1;exact ZnY 22 R hz.hw K F A M E G P D J C;exact ZnY 21 R hz.hw K F A M E G P D B C;exact ZnY 23 R hz.hw K F A E O G P D B C;exact ZnY 20 R h.q.hv.1 K F A M E G P D B C;exact ZnY 16 F A V M O P D m o G B C;exact ZnY 17 F A V E O P D m o G B C;exact ZnY 18 F E A V M P D m o G B C
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 D I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,P,Q,F,E,f,R,O,S,M,N,W,J,V⟩:=h.basics
  have K:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  exact ZkV 18 E B F sB A h.so h.cz J h.b0 I her gr D K;exact ZkV 19 E A F sB h.so h.cz C J h.b0 I her gr D K;exact ZkV 16 E B F sB ef h.cz C J I her gr D h.b0 K;exact ZkV 17 E F sB h.cz J D A B hw her I h.q.he.2 K
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev U S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,R,s,W,V,j,x,o,d,m,n,ay,f,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.1
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step U
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,J⟩|⟨B,J,Q,K⟩|⟨B,J,Q,K⟩|⟨B,J,Q⟩:=eqn;obtain F|F:=nu;exact Znh 19 F N sB hs O J I B P A j S D R U C;exact Zjy 19 V W sB O J I N P hs F B S h.q.hv.2 U C;obtain F|F:=nu;exact Znh 20 F N sB hs O K I B P A j S D R U C;exact Zjy 20 V W sB O K I N P hs F B S h.q.hv.2 U C;exact ZkV 20 h.q.hs N hs rv O K R I E P A sn D C;exact ZkV 20 h.q.hs N hs rv O Q R I E P A sn D C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact ZbS 21 sB y B hs N O R f P A m n S E D sn C;exact Zjy 22 O y R N hs B f h.q.hr P A E S D sn C
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,s,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.cz
  have P:=h.q.he.1
  have R:=h.b0
  have U:=h.so
  have W:=high.w2
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have j:=high.hi
  have S:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,V⟩|⟨I,V⟩|⟨I,V⟩:=h.bucket j
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,M,F,o⟩|⟨C,M,F⟩|⟨C,M,F⟩|⟨C,M⟩|⟨C,M,F,o⟩|⟨C,M,F⟩|⟨C,M,F,_⟩|⟨C,M⟩:=one;exact Zaa 9 n h.q.ha C A U h.q.hv.2 hw R j;exact Zaa 16 n h.q.ha C A U h.q.hv.2 hw R j;exact Zjy 21 la sB d S U C A hw J F E B R j n;exact Zjy 11 C U sB A J M E B d S P R f j D;exact Zjy 12 C U sB A J o E B d S P R f j D;obtain K|⟨K,N,Q,m,g,YA⟩:=h.vCases;obtain O|O:=ubS h.q.hp (by decide) (89);exact Znh 18 d C s sB la S A O J F E yn ya n R j
  exact Zjy 18 d C A U sB s J F I E R D O P K;exact Zjy 13 C U sB A J F E S K B R N YA j D;obtain ⟨K,N⟩|⟨K,N,Q,m⟩|⟨K,N,Q,m⟩|⟨K,N,Q,m,g⟩|⟨K,N,Q,m,g⟩:=h.ubv high;exact Zjy 23 high.w5 sB C A x S J f F E K I sn D;obtain O|O:=ubS h.q.hp (by decide) (85);exact Zjy 17 A W C sB Q x d O J F E s j f;exact Zjy 26 K N Q s sB C A O S J F E I D;obtain O|⟨O,l,YE,YD,YC,YB⟩:=h.vCases;exact Znh 21 K s sB J F C E A x yn ya I N D O;exact Zag 9 h.q.he.2 Q W D l O;exact Zjy 27 K N Q s sB C A x S J F E I D
  exact Zjy 27 K N Q s sB C A x S J F E I D;obtain ⟨K,N⟩|K:=se I C;simp only at N;exact Zjy 24 high.w5 sB C A x S J f M E B I sn D;exact Zjy 25 high.w5 sB K A x S J f M E B I sn D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjy 14 A la U W J y f S V I R B sn P D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjy 15 A la U W J y f S cm I R B sn P D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjy 16 A la U W J y f S cm V R B sn P D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWR (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .p 256 d E -> 0<=T0 256 z d+E*z.x23):xvb z:=by
 have h:=pay ⟨4000000500,4000000500,-2921484481,873760826,586981539,-1277044635,-678830266,0,258946509,4000000010,0,523808060,-216376589,4988458,0,0,36062784⟩ (1139464920) (by decide) (by decide) (by decide) zOu
 dsimp only [xvb,holds,coords,xxI,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem quJ:Rules53 .a 1024 ⟨500,500,20,45,70,25,-2,0,10,-30489893,0,0,29895,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,f,O,W,V,l,P,M,j,S,U,g,x,n⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,R,K,o,I,d,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,D,G,N⟩|⟨A,D,G,N,Q⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩:=cost
  exact ZaL 13 h.q.hs I F B C M J E;exact ZaL 13 h.q.hs I F B C M J E;exact ZaL 1 F A M K J C B E;exact ZaL 1 F A M K J C B E;exact ZaL 11 F A M K J C B E;exact ZaL 3 F C B A I P O E;exact ZaL 3 F C B A I P O E;exact ZaL 8 F C B A I P O E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 E f hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,I,Q,P,n,M,R,U,N,O,m,j,W⟩:=h.basics
  have C:=h.q.hv.1
  have D:=h.q.he.2
  have J:=h.q.hi
  have K:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩:=ucN cost hp
  exact ZbG 12 h.so h.b0 K C M I her J E D;exact ZbG 13 A h.so K h.b0 C I her J E D;exact ZbG 11 A ef K h.b0 C I her J E D;exact ZbG 15 K A C hw I her J E D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain C|C:=h.step K
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩:=eqn;exact ZbG 14 P hk hs J I A D K B;exact ZbG 14 P hk hs J I A D K B;exact ZbG 14 P hk hs J I A D K B;exact ZbG 14 P hk hs J I A D K B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZbG 16 Q hk hs J I A D C B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,n,m,P,d,o,g,Q,R,ay,j,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have D:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.b0
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩:=h.bucket O
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩:=one;exact Zaa 11 A h.q.ha C B f h.q.hv.2 hw N O;exact Zaa 18 A h.q.ha C B f h.q.hv.2 hw N O;exact ZsP 7 f P la C B hw J N A O D;exact ZsP 4 f C la B P J N A E O D;exact ZsP 5 f C la B P J N A E O D;exact ZsP 6 f C la B P J N A E O D;exact Zrk 21 J C P B S Q R A E O D;obtain ⟨U,W⟩|U:=se F C;simp only at W;exact Zrk 22 J C P B S Q R A E O D;exact Zrk 23 J U P B S Q R A E O D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 18 Q R la B S P M N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 20 Q R la B S P j N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 19 Q R la B S P M N A E F D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zL4 (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):qcU z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-30489893,0,0,29895,0,0,0,0⟩ ⟨by decide,by decide,by decide,quJ⟩
 dsimp only [qcU,holds,coords,qbH,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zVD:Rules53 .f 256 ⟨36076396,24023229,-30702244,4911320,19887755,-24798935,-422684,0,9140261,10,624695,4484321,-14494153,0,986072,0,352434⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.bi
  have F:=h.pay.pos
  have G:=h.q.hL
  have M:=h.q.hi
  have P:=h.q.hr
  have Q:=h.limit
  have U:=h.q.hv.2
  have W:=h.q.he.1
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,R,K,kz,d,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,C,YD,O⟩|⟨D,C⟩|⟨tn71,C⟩:=cost
  obtain N|⟨N,YA⟩:=h.cash67;obtain J|⟨J,YC⟩|J:=h.noGPay;obtain ⟨V,S⟩|⟨V,S⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩:=h.ucJ;exact yk 8 N V;obtain I|I:=step53 i (0);exact ZcA 1 h.q.hK D K R O F C m A B E h.b0 l;exact ZcP 26 D h.so F O s B C m N A E P I;exact Zbl 12 D S j K R s O F C m N A E M;exact Zbl 12 D S j K R s O F C m N A E M;exact Zbl 12 D S j K R s O F C m N A E M;exact Zbl 16 j f S D K O C s o E M m N A;exact Zbl 17 j f S D K O C E s B o m N A;exact yk 8 N J
  obtain V|V:=step53 k (2);obtain ⟨I,n⟩|⟨I,n⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩:=h.ucJ;exact yk 8 N I;obtain YB|YB:=step53 i (0);exact ZcA 2 h.q.hs D K R O F C m A B E h.b0 l;exact ZcP 26 D h.so F O s B C m N A E P YB;exact Zbl 12 D n x K R s O F C m N A E M;exact Zbl 12 D n x K R s O F C m N A E M;exact Zbl 12 D n x K R s O F C m N A E M;exact Zbl 16 x g n D K O C s o E M m N A;exact Zbl 17 x g n D K O C E s B o m N A;exact ZeT 18 J D R s o O C m l yn ya A E M V
  exact ZcP 27 h.so D K R re O F l C N A E M;obtain N|⟨N,YA⟩|N:=h.noGPay;exact Zaq 5 W D N az h.so hz.hw h.b0 U B;exact Zbl 14 YA h.pay.floor C G av D R K P A E s W B;obtain J|⟨J,YC⟩:=h.cash67;obtain ⟨V,S⟩|⟨V,S⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩:=h.ucJ;exact yk 8 J V;exact Zbl 21 D N C S E Q s R o G m A B l;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZeT 16 K C f D E hz.hw j R G I ay m A B l;exact Zbl 13 R C f D Q K hz.hw G E U m l A B
  exact Zbl 25 N C f D G Q E M R o m A B l;exact Zbl 24 C f G D j E K s B re P m J A;obtain I|I|I|⟨I,n⟩|I|I|I:=h.zero67;exact yk 8 J I;exact gk 0 S I;exact Zbl 18 K C I D Q hz.hw R s E G m l A W;exact Zbl 23 C n G D Q E K s R W m J A P;exact Zbl 26 f I C D E K U R G W m J A P;exact Zbl 19 I C G D Q E K U R B m J A P;exact Zbl 20 I C Q D K s E U B G m J A P;obtain I|I|I|⟨I,n⟩|I|I|I:=h.zero67;exact yk 8 J I;exact gk 0 S I;exact Zbl 18 K C I D Q hz.hw R s E G m l A W;exact Zbl 22 C n G D K R m J Q E U B A P
  exact Zbl 27 hz.hw f I C D K U E W G m J A P;exact Zbl 19 I C G D Q E K U R B m J A P;exact Zbl 20 I C Q D K s E U B G m J A P;exact ZeT 17 C YC ur D K P G J yn ya E M A W B
  have tf:4*(k-r+w)<= -256:=(by omega);obtain N|⟨N,YA⟩|N:=h.noGPay;obtain J|J:=ubS h.q.hp (by decide) (31);exact Zai 0 B tf d s J;exact ZcA 0 kz C d uk m uv J s G F A E M;obtain J|J:=ubS h.q.hp (by decide) (31);exact Zai 0 B tf d s J;exact Zbl 15 YA C av d uk kz J s F N G A E M;obtain J|J:=ubS h.q.hp (by decide) (31);exact Zai 0 B tf d s J;exact ZcA 0 kz C d uk m uv J s G F A E M
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K S hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,R,f,V,O,U,j,W,m,P,Q,s,M,o⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.he.2
  have I:=h.q.hi
  have J:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨D,A⟩|⟨D,A⟩:=cost
  obtain N|N:=hf;obtain E|E:=more (by omega);exact ZiY 15 h.so A E U P Q J C h.bi B N I R M F K;exact Zki 16 D A E h.so C J O S h.bi I B M F K;obtain E|E:=more (by omega);exact ZiY 16 h.so A D E U R C J h.bi B P Q I M F K;exact Zki 16 D A E h.so C J O S h.bi I B M F K;exact Zki 15 D h.so C A J V M gr her F h.bi O h.q.hv.2 I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,U,um,g,j,f,uk,ur,m,s,x,ay,d,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have E:=h.q.hc
  have J:=h.q.hi
  have K:=h.so
  have N:=h.bi
  have Q:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step V
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,O⟩|⟨F,O,P,S⟩|⟨F,O,P,S⟩|⟨F,O,P⟩:=eqn;obtain D|D:=nu;exact ZpS 1 D hk K f U O B hL F N A s x E J V C;exact ZnS 17 hk K B O N D Q hL A j U E F C V;obtain D|D:=nu;exact ZpS 2 D hk K f U S B O F N A s x E J V C;exact ZnS 18 hk K B S N D Q O A j U E F C V;obtain D|D:=nu;exact ZpS 3 D hk K f U S B O F N A s x E J V C;exact ZnS 19 hk K B S N D Q O A j U E F C V;obtain D|D:=nu;exact ZiY 14 hk lmu D K f rv m g P B A I E N J C
  obtain R|⟨R,YD⟩:=uca nuq;exact ZnS 20 hk K B P N D Q F A j U E R I C;obtain n|⟨n,YB⟩:=h.cash67;obtain W|⟨W,YH,YG,YF,YE,YA⟩:=h.vCases;exact Zki 14 hk K B P N m l F C g E U I W;exact Zki 13 hk K B P F A E N J rv I W YA C;exact ZlY 1 YB f K hk B P F m l C n N E J I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZpS 0 y B lmu K F hs f s x m N J A U d I C;obtain D|⟨D,o⟩:=uca nuq;exact ZnS 16 hk K B y lmu j Q N F J A d D I C;obtain R|⟨R,YD,YK,YJ,YI,YC⟩:=h.vCases;exact ZnS 15 hk K B y D o g m l C N J d I R;exact ZnS 14 hk K B y D o A N d I J rv R YC C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have C:=h.q.hv.2
  have E:=h.q.hv.1
  have F:=h.q.hc
  have K:=h.pay.pole.1
  have M:=h.pay.pos
  have O:=h.q.hL
  have R:=high.w2
  have S:=h.bi
  have V:=h.q.hi
  have d:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,n⟩|⟨I,n⟩|⟨I,n⟩:=h.bucket x
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P⟩|⟨D,N⟩|⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P,_⟩|⟨D,N⟩:=one;exact Zaa 9 E d D A h.so C hw h.b0 x;exact Zaa 16 E d D A h.so C hw h.b0 x;exact ZnS 22 hw la D A P M N g s K h.b0 F B E x;obtain Q|Q:=ubS h.q.hp (by decide) (114);exact Zah 15 B D h.so h.b0 A Q C d E x;exact ZnS 13 D la g A S Q M N O s F un x B V;exact ZiY 17 h.b0 la D A g yn ya un YA M N K F V x B;obtain Q|Q:=ubS h.q.hp (by decide) (89);obtain J|J:=step53 i (0)
  exact Zar 7 B D la A Q d h.b0 E x J;exact ZiY 18 h.b0 la D A P O M s g C yn ya F x J B;obtain J|⟨J,W,l,f,YC,YE⟩:=h.vCases;exact Zki 12 D h.so M P O Q B s F S um V I J;exact ZnS 24 P O M D K A Q ie W F S C I YE V;obtain ⟨Q,U⟩|⟨Q,U,o,m⟩|⟨Q,U,o,m⟩|⟨Q,U,o,m,YF⟩|⟨Q,U,o,m,YF⟩:=h.ubv high;exact ZiY 19 R U h.pay.floor g D C S j A P N yn ya F B I;obtain J|J:=ubS h.q.hp (by decide) (84);exact Zaj 7 B j J C E d x;exact ZlY 2 o m D A R C S P N J B F s Q I;obtain J|J:=ubS h.q.hp (by decide) (84)
  exact Zaj 26 B C U j J d x;obtain YB|⟨YB,YD,YJ,YI,YH,YG⟩:=h.vCases;exact ZlY 3 m P N D A j S U s Q F J B I YB;exact Zag 9 B o R V YD YB;exact ZnS 27 U m D A j P N s Q F S ie C E I;obtain J|J:=ubS h.q.hp (by decide) (85);exact Zak 24 E A U j J ie C x;exact ZnS 26 high.w5 o m D S ie j A J P N s Q F I;obtain ⟨Q,U⟩|Q:=se I D;simp only at U;obtain ⟨J,W⟩|⟨J,W,l,f⟩|⟨J,W,l,f⟩|⟨J,W,l,f,YC⟩|⟨J,W,l,f,YC⟩:=h.ubv high;exact ZlY 4 R W h.pay.floor D g A j U O F B S C E I;exact ZnS 23 W f A D R U O S C s J F B E I
  exact ZnS 25 high.w5 j f D A R C S U O s J F B I;exact ZlY 0 W f D A j U O s J F S ie C E I;exact ZlY 0 W f D A j U O s J F S ie C E I;exact ZnS 21 A h.pay.floor Q g R j N O K F S C E I B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlY 5 R la A j g y O M un K S n V I B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlY 6 R la A j g y O M un K S cm V I B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlY 7 R la A j g y O M un I K S n V B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zSR (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):qis z:=by
 have h:=pay ⟨36076396,24023229,-30702244,4911320,19887755,-24798935,-422684,0,9140261,10,624695,4484321,-14494153,0,986072,0,352434⟩ ⟨by decide,by decide,by decide,zVD⟩
 dsimp only [qis,holds,coords,qnQ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qaj:Rules53 .p 256 ⟨8560055,500,-17119089,2343310,6216360,-8559530,-2258076,0,4000000010,21077335,189739,1533782,-2866614,822076,95450,225302,301505⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.2
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have G:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  have Q:=h.q.he.1
  have R:=h.q.hr
  have V:=h.pay.pole.1
  have W:=h.limit
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,j,P,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,M,S⟩|⟨C,D,M,S,YE⟩|⟨C,D⟩|⟨C,D,M⟩|⟨C,D⟩|⟨C,D,M⟩|⟨C,D,M⟩|⟨C,D⟩:=cost
  obtain O|⟨O,YB⟩:=h.cash67;obtain N|⟨N,d,YA,n,YJ,YI⟩:=h.vCases;obtain ⟨m,f⟩|⟨m,f⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩:=h.ucJ;exact yk 8 O m;obtain U|U:=step53 i (0);exact ZnG 27 h.q.hK C P re D E M S o O K N J U A;obtain YD|YD:=step53 k (-1);exact ZnG 25 D E M S K V uk g C s B R YD F A;exact ZnG 26 D E M S o O K C R YD s B J U A;exact ZiR 1 g x f C P s J D E M S o O K N A;exact ZiR 1 g x f C P s J D E M S o O K N A;exact ZiR 1 g x f C P s J D E M S o O K N A
  exact ZiR 1 g x f C P s J D E M S o O K N A;exact ZiR 2 x l C f g J s E D M S F o O K A;exact ZnG 20 h.q.hi C j s kz J D E M S K V un N A;exact Zsq 0 re C g P j s J D E M S K O un A;exact Zsq 1 re C g P j s J D E M YE S V un A;obtain O|⟨O,YB⟩|O:=h.noGPay;exact Zae 9 Q C O az g hz.hw h.b0 B F;exact ZiR 3 P YB h.pay.floor av j C s B J hz.hw G I D K R A;obtain ⟨N,d⟩|⟨N,d⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩:=h.ucJ;exact ZiR 5 P d O av j C s B J hz.hw R G I D K A
  exact ZiR 0 C O d G I W j J s B F D K o un A;exact ZiR 10 G n I W C P R D o N K Q J B F A;exact ZiR 11 G n I D K o C W P j s J B F un A;exact ZiR 9 G n I D o N C YA P R K s J B F A;obtain m|⟨m,f,x,l,YH,YG⟩:=h.vCases;obtain U|U|U|⟨U,YF⟩|U|U|U:=h.zero67;exact yk 8 N U;exact gk 0 d U;exact ZiR 8 G U I W C P R D o N K Q J B F A;exact ZiR 7 G U I D o N C W P re R K J B m A;exact ZiR 15 n U G I D o N K C P R Q J B F A;exact ZiR 12 U G I D W o N C P Q K R J B F A;exact ZiR 13 U G I W D o N K C P Q R J B F A
  exact ZiR 14 O n C G I D K V J B f j Q un m A;exact ZiR 16 n C P W j s J B F G I D K o un A;exact ZnG 24 Q rb C P j o G I M D um J B F A;obtain O|⟨O,YB⟩|O:=h.noGPay;exact Zaq 10 Q C O az g hz.hw h.b0 B F;exact ZiR 4 P YB h.pay.floor av j C s B J hz.hw G I D K R A;exact ZiR 6 P O C hz.hw j av s B J G I D o K V A;exact ZnG 21 h.q.hi uv o uk C YC kz s J G E D M K A;exact ZnG 22 h.q.hi uv o uk C YC kz s J G I E M D A;exact ZnG 23 h.q.hi uv o uk D C YC kz s J G I E K A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,s,U,S,f,j,n,x,V,W,l,P,g⟩:=h.basics
  have B:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.hX
  have I:=h.q.he.1
  have J:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨C,A⟩|⟨C,A,M⟩|⟨C,A,M⟩|⟨C,A⟩:=ucN cost hp
  obtain K|⟨K,m⟩:=h.cash67;obtain F|F:=hf;exact Zqn 2 J E B A h.so O S U K Q h.q.hK R F D P N;exact Zpx 1 C A h.so F J B E Q U K R O D V W I P N;obtain F|F:=hf;exact Zqn 3 J E B A Q h.so j S R F O D K I P N;exact Zpx 0 C A h.so F f R O D J B E Q K V W I P N;exact Zqn 4 A h.so J E B M Q U S O I gr R D P N;exact ZrZ 26 C ef A E B M Q U S O I R D gr P N;exact ZsS 21 J E h.pay.floor f C hw her O S U h.pay.pole.1 A Q R D P N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,m,j,V,g,n,l,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have F:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have S:=h.q.hv.1
  have o:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,I⟩|⟨E,I,K,Q⟩|⟨E,I,K,Q⟩|⟨E,I,K⟩:=eqn;obtain D|D:=nu;exact Zpy 5 D N hs hL A hX I O E V P R S B W f C U F;exact ZsS 26 hL A hX I N hs m j D P R o O C E U F;obtain D|D:=nu;exact Zpy 6 D N hs I A K Q O E V P R S B W f C U F;exact ZsS 27 I A K Q N hs m j D P R o O C E U F;obtain D|D:=nu;exact Zpy 7 D N hs I A K Q O E V P R S B W f C U F;exact ZeY 0 I A K Q N hs m j D P R o O C E U F;obtain D|D:=nu
  exact Zpx 4 lmu xmu D V n A J K N O hs P R rv h.q.hr B C F;exact Zqn 5 E A I K N hs n P R rv h.q.hr O B J C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zpy 8 E N hs lmu y xmu hX A O V P R S B W f C s J;exact ZeY 4 lmu A xmu y N hs O E R C n P o B x s J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.he.1
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.q.hv.1
  have M:=h.pay.pos
  have N:=h.cz
  have P:=h.bi
  have R:=h.pay.pole.1
  have W:=high.w2
  have j:=h.q.hi
  have o:=h.so
  have YD:=h.q.hv.2
  have YE:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,D,Q,g⟩|⟨E,D,Q⟩|⟨E,D,Q⟩|⟨E,D⟩|⟨E,D,Q,g⟩|⟨E,D,Q⟩|⟨E,D,Q,_⟩|⟨E,D⟩:=one;exact Zaa 9 J h.q.ha E A o YD hw h.b0 hg;exact Zaa 16 J h.q.ha E A o YD hw h.b0 hg;exact ZsS 18 o A av la E hw m D F M Q N h.b0 R hg J B;exact ZsS 17 o E A la av P m un I M F D N R hg C B;obtain f|f:=ubS h.q.hp (by decide) (102);exact ZsS 24 h.b0 la E A f m D M Q g N R av un J hg B;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZsR 27 D M s av Q g E N A O ay m f C P h.b0 K B;obtain U|⟨U,d⟩:=h.cash67;exact ZrZ 27 E o D M Q g s U N K f m C P j B;exact ZsS 4 E av A o D M K Q g N U P m j f C B;obtain f|f:=ubS h.q.hp (by decide) (89);exact ZsS 25 h.b0 la E A f m I M D Q N R av un J hg B;obtain ⟨O,S⟩|O|⟨O,S,n,V⟩|⟨O,S,n,V⟩:=h.ueM high;obtain U|⟨U,d,YH,YM,YL⟩:=h.uCases;exact Zqn 0 E o I M D Q N O K f U m C P j B;exact ZsS 5 E o A I M D Q N O P uv m J YH hg C B;obtain U|⟨U,d⟩:=h.cash67
  obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsS 20 I M D Q s U N E A O f m C P K j B;exact Zac 4 ya YA O;exact ZsS 19 I M D Q N E av U A O m f C P j K B;obtain U|U:=ubS h.q.hp (by decide) (90);exact ZsS 6 E o P m A U I M D Q s O N J S hg B;exact Zqn 1 E o I M D Q s O N K U m C P j B;exact ZsS 8 A h.pay.floor n E o I D Q s O N YD h.b0 YE J hg B;obtain f|⟨f,YI,YQ,YP,YO,YN⟩:=h.vCases;obtain ⟨O,S⟩|⟨O,S,n,V⟩|⟨O,S,n,V⟩|⟨O,S,n,V,YC⟩|⟨O,S,n,V,YC⟩:=h.ubv high
  obtain U|⟨U,d⟩:=h.cash67;exact yk 6 O U;exact ZeY 8 W d av E A l D F Q N O P m f C K B;obtain U|U:=ubS h.q.hp (by decide) (85);exact ZsS 14 A V E S W U P m D F Q s O N K J B;exact ZsS 23 S V E A D F Q s O N P m U C K f B;exact Zpx 2 V E A l yn ya D F Q s O N P S YE K f B;exact ZeY 1 S V E A l D F Q s O N P m C J K B;exact ZeY 1 S V E A l D F Q s O N P m C J K B;exact ZsS 7 A h.pay.floor E W D F Q P m j N YI R K YN f B;obtain ⟨f,YI⟩|f:=se K E;simp only at YI
  obtain ⟨O,S⟩|⟨O,S,n,V⟩|⟨O,S,n,V⟩|⟨O,S,n,V,YC⟩|⟨O,S,n,V,YC⟩:=h.ubv high;exact ZeY 5 W S h.pay.floor av E A l I F D N P m C J K B;obtain U|⟨U,d,YH,YM,YL,YK⟩:=h.vCases;obtain YA|YA:=ubS h.q.hp (by decide) (85);obtain x|x:=step53 i (0);exact ZsR 26 A V E n YA I F D s O N J P yn ya hg x B;exact ZsR 25 A V E S I F D s O N yn ya m YD P K x B;obtain ⟨x,YG⟩|x|⟨x,YG,YJ,YF⟩|⟨x,YG,YJ,YF⟩:=h.ueM high;exact yk 8 O x;exact ZsS 22 I V F D s O N E P m A x U YA C K B
  exact ZsS 13 A YF E S I F D s O N P m C YG K U B;exact ZsS 12 A YJ YF E S YA I F D s O N P j K U B;exact ZsS 15 A V E W I F D N R d P m j YK K U B;obtain U|⟨U,d,YH,YM,YL,YK⟩:=h.vCases;exact Zpx 3 V E A l yn ya I F D s O N P S YE K U B;exact Zag 9 YE n W j d U;exact ZeY 2 S V E A l I F D s O N P m C J K B;exact ZeY 2 S V E A l I F D s O N P m C J K B;obtain ⟨O,S⟩|⟨O,S,n,V⟩|⟨O,S,n,V⟩|⟨O,S,n,V,YC⟩|⟨O,S,n,V,YC⟩:=h.ubv high;exact ZeY 6 W S h.pay.floor av f A l I F D N P m C J K B
  exact ZsS 16 A V f S W I F D s O N P m C J K B;exact ZeY 7 W S V l f high.w5 m I F D s O P j N K B;exact ZeY 3 S V f A l I F D s O N P m C J K B;exact ZeY 3 S V f A l I F D s O N P m C J K B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsS 9 A o W l av m P I F M y N R un C YB K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsS 10 A o W l av m P I F M y N R un C cm K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsS 11 A o W l av m P I cm F M y N R un C YB
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTs (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):xuN z:=by
 have h:=pay ⟨8560055,500,-17119089,2343310,6216360,-8559530,-2258076,0,4000000010,21077335,189739,1533782,-2866614,822076,95450,225302,301505⟩ ⟨by decide,by decide,by decide,qaj⟩
 dsimp only [xuN,holds,coords,xDh,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qi0:JRulesB72 .z .psi 2048 ⟨26917105,26917105,-32908974,7078363,19580912,-26659135,2461998,0,13566502,39024680,647341,3827228,-18727878,259877,2780098,331697,116924⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have D:=h.pay.pos
  have F:=h.q.hi
  have G:=h.q.hv.1
  have I:=h.q.hL
  have J:=h.q.hv.2
  have K:=h.q.he.2
  have M:=h.cz
  have R:=h.q.hX
  have S:=h.pay.pole.1
  have f:=h.q.he.1
  have g:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,j,P,kz,s,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,E,O,N⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩:=cost
  obtain ⟨n,U,YA,YB⟩|⟨n,U,YA,YB,YH⟩:=uqn (mix) B (by omega);obtain Q|⟨Q,d⟩|Q:=h.noGPay;obtain o|⟨o,YG,YF,YE,YD,YC⟩:=h.vCases;obtain ⟨V,W⟩|⟨V,W⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩:=h.ucJ;exact Zhx 27 h.q.hs s B P ue N F M O D E V A C o;exact Zhx 25 h.b0 h.so B P ue N F M O D l E un A C o;exact ZgU 27 m W B P N M O D E l V A C K F o;exact ZgU 27 m W B P N M O D E l V A C K F o;exact ZgU 27 m W B P N M O D E l V A C K F o;exact ZjV 0 m x W B P N M O ez G E l V A C F
  exact ZjV 1 m x W B P N M O ez E o l V A C K;exact Zhx 26 N M O D S B E j ez kz A C F un o;exact Zhx 24 h.b0 h.so B P j ue N M O D E Q A C F un;exact Zhx 23 h.b0 h.so B P j ue N M O D S E A C F un;exact ZjV 2 h.b0 h.so B P j ue N YB lev O D S E A C F un;obtain ⟨n,U⟩|⟨n,U,YA⟩:=uhz (mix) B (by omega);obtain Q|⟨Q,d⟩|Q:=h.noGPay;exact Zan 27 lev f Q az B h.so hz.hw h.b0 J G;exact ZoP 20 E d R M h.pay.floor I B lev av j P f C J g A G;exact ZoP 21 E R Q I B lev M P j g S av un J A C G
  exact ZoP 23 rb h.pay.floor E R U I B lev av j P g f A C J G
  obtain ⟨n,U⟩:=ugc (mix) B (by omega);obtain Q|⟨Q,d⟩|Q:=h.noGPay;exact Zan 26 lev f Q az B h.so hz.hw h.b0 J G;exact ZoP 18 E d R M h.pay.floor av I B lev j P f C J g A G;exact ZoP 19 E R M Q B P j g I lev S av un J A C G
  obtain ⟨n,U⟩:=ugT (mix) B (by omega);exact ZoP 22 rb h.pay.floor av B j P g E R M I f lev A C J G;obtain ⟨n,U,YA⟩|⟨n,U,YA⟩|⟨n,U⟩:=uqo (mix) B (by omega);exact ZjV 4 E M U D I B lev l s uk uv ez K A C F;obtain Q|⟨Q,d⟩|Q:=h.noGPay;exact ZjV 5 E U R D I B lev l s uk uv ez K A C F;exact ZoP 17 uv E d av B uk s kz ez U R D I lev A C F;exact ZjV 5 E U R D I B lev l s uk uv ez K A C F;exact ZjV 3 E M R D I l n s uk uv ez K lev A C F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 f O hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨g,x,W,R,Q,U,o,s,d,m,n,ay,j,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hc
  have E:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hL
  have N:=h.pay.pos
  have P:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩:=cost
  obtain ⟨F,K⟩|⟨F,K,V⟩:=ulh (ucN mix hp) B (by omega);obtain S|S:=hf;exact ZjW 9 R C lf h.pay.floor E J S f lev P U o O Q W A D h.q.he.2;exact Zpv 16 B C h.so S E P N U O J f lev h.pay.pole.1 I h.b0 m n A D h.q.he.1;exact Zmz 13 F C h.so E J gr her lev P N h.b0 R O Q W A D I
  obtain ⟨F,K,V⟩:=uet (ucN mix hp) B (by omega);exact Zmz 12 B h.so C E P N J gr her lev h.b0 R Q O h.q.he.1 A D I;obtain ⟨F,K,V⟩|⟨F,K⟩:=umh (ucN mix hp) B (by omega);exact Zmz 15 B M h.so E P N h.b0 K R gr her O Q W lev A D I;exact ZjW 14 M P E h.pay.floor U J R F Q O her hw gr j D lev A I
  obtain ⟨F,K⟩:=uqh (ucN mix hp) B (by omega);exact ZjW 8 M P E h.pay.floor U J R B Q O her hw gr j D A lev I
  obtain ⟨F,K⟩:=uqi (ucN mix hp) B (by omega);exact ZjW 7 C P E h.pay.floor U J R B Q O her hw gr j D A I lev
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev O N hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨g,n,x,f,j,U,s,m,d,V,W,ay,o,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.q.hc
  have K:=h.cz
  have Q:=h.so
  have S:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step O
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by omega)
  have lh:=(logs rfl I).1 hL;obtain F|F:=nu;exact ZtX 8 hs Q F wx1 K xmu B U N lh S D wx0 O lev E V W A J C;exact ZjW 5 C Q hk f j N wx1 K xmu B S lh F E wx0 O lev A J;obtain F|F:=nu;exact ZtX 9 hs Q F wx3 K xmu B U N wx1 S D wx0 O lev E V W A J C;exact ZjW 6 C Q hk f j N wx3 K xmu B S wx1 F E wx0 O lev A J;obtain F|F:=nu;exact ZtX 10 hs Q F wx3 K xmu B U N lmu wx0 S D O lev E V W A J C;exact ZjW 4 C hk hs f j N wx3 wx2 lmu F wx0 O lev K B E A J
  have lz:=(logs rfl I).2 wx0;obtain F|F:=nu;exact Zpv 17 h.q.hs Q xmu hk lmu F rv U wx2 K B S D O lev A J C E n;exact Zmz 14 lev wx2 wx1 lz I K B hk hs m rv N D C A J E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67;obtain P|P:=nu;exact ZtX 7 y71 K xmu B lmu P hs Q s S D U V W A C E n o I lev;exact ZjW 3 y71 xmu lmu P o I lev K B hk hs f m rv N C A E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
  have N:=h.pay.pole.1
  have O:=high.w2
  have P:=h.cz
  have S:=h.pay.pos
  have W:=h.q.hi
  have d:=h.so
  have g:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,M,V,YA⟩|⟨C,M,V⟩|⟨C,M,V⟩|⟨C,M⟩|⟨C,M,V,YA⟩|⟨C,M,V⟩|⟨C,M,V,_⟩|⟨C,M⟩:=one
  have lz:=(logs rfl F).1 M
  obtain ⟨m,j,l,YC⟩:=wcn (extra) C (by omega);exact Zay 1 lev h.q.ha C B hg d hw g h.q.hv.2 D
  obtain ⟨m,j,l⟩:=wco (extra) C (by omega);exact Zay 2 lev h.q.ha B hg C d hw g h.q.hv.2 D
  have lz:=(logs rfl F).1 M
  obtain ⟨m,j,l⟩:=uqj (extra) C (by omega);exact Zpv 15 hw x d C B V I P S lz N av yn ya hg lev A J g D
  obtain ⟨m,j⟩:=uqk (extra) C (by omega);exact Zpv 10 C d B M I P S av x K hg lev N W g yn ya A J E
  have lz:=(logs rfl F).1 M
  obtain ⟨m,j,l,YC⟩:=uql (extra) C (by omega);exact Zpv 11 C d B YA P V S av un N lz W g yn ya A J E hg lev
  obtain ⟨m,j,l⟩:=uqm (extra) C (by omega);exact Zpv 12 C lev d B K hg V P M S av x N W g yn ya A J E
  have lz:=(logs rfl F).1 M
  obtain ⟨m,j,l,_⟩:=uiO (extra) C (by omega);exact ZjW 2 B h.pay.floor ut av lm C O V I P lz x E F lev A J D
  obtain ⟨m,j⟩:=ued (extra) C (by omega);obtain ⟨s,o⟩|s:=se F C;simp only at o;obtain ⟨R,Q⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U,YB⟩|⟨R,Q,f,U,YB⟩:=h.ubv high;exact ZjW 15 O Q h.pay.floor C av B lm o P I K x E F lev A J D;exact Zpv 13 B U C O o P I yn ya x K F lev ut R A J E D;exact ZjW 10 high.w5 lm U C B O Q o I P K W ut F lev R A J;exact ZjW 12 Q U C B lm o I P K ut R F lev A J x E D;exact ZjW 12 Q U C B lm o I P K ut R F lev A J x E D;obtain ⟨R,Q⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U,YB⟩|⟨R,Q,f,U,YB⟩:=h.ubv high
  exact ZjW 16 O Q h.pay.floor s av B lm M P I K x E F lev A J D;exact Zpv 14 B U s O M P I yn ya x K ut R F lev A J E D;exact ZjW 11 high.w5 lm U s B O Q M I P K W F lev ut R A J;exact ZjW 13 Q U s B lm M I P K ut R F lev A J x E D;exact ZjW 13 Q U s B lm M I P K ut R F lev A J x E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpv 18 O d B y I P S K g N av yn ya D A E W n F lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpv 19 O d B y I P S K g N av yn ya D A E W cm F lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpv 20 O d B y I P S K F g N av yn ya D A E W n lev
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qof (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jJC z:=by
 have h:=pay ⟨26917105,26917105,-32908974,7078363,19580912,-26659135,2461998,0,13566502,39024680,647341,3827228,-18727878,259877,2780098,331697,116924⟩ (0) (0) ⟨by decide,by decide,by decide,qi0⟩
 dsimp only [jJC,holds,coords,qqW,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qdk:JRulesB72 .e .psi 64 ⟨38698964,6250500,-99999980,23358232,26641883,-49999975,-14399492,0,1700998,93750010,0,10502562,-14224567,295655,1353597,0,823016⟩ 40672 289778:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hv.1
  have F:=h.pay.pole.1
  have G:=h.bi
  have I:=h.q.hv.2
  have J:=h.cz
  have N:=h.q.hL
  have W:=h.so
  have o:=h.q.hr
  have YD:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,s,V,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨C,D,YF,K⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  ·have U:0<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨d,S,YA,R⟩|⟨d,S,YA,R,g⟩:=uqn (mix) C (by decide)
   ·obtain O|⟨O,YE,YK,YJ,YI,YH⟩:=h.vCases
    ·obtain ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩:=h.ucJ
     ·exact ZlY 19 C W V G j s R J U D K B Q E f
     ·obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain l|l:=step53 i (0)
       ·obtain x|⟨x,YG⟩:=h.neg hz
        ·exact Zci 4 h.q.hK O V C R J U K B D n f x G l
        ·exact ZlY 22 YB C re R J U K B D G h.b0 n f x O
       ·obtain x|x:=step53 k (-1)
        ·exact Zci 0 R J U K B D F uk W j I d o E x
        ·exact ZlY 27 R J U K B D C o n f G j I x l
      ·obtain l|l:=step53 i (0)
       ·exact ZpS 5 h.limit YC ya C V re R J U K B D n f G O l
       ·obtain x|x:=step53 k (-1)
        ·exact Zci 0 R J U K B D F uk W j I d o E x
        ·exact ZlY 27 R J U K B D C o n f G j I x l
     ·exact Zcy 24 W C M P V G j R J U K B D O n f
     ·exact Zcy 24 W C M P V G j R J U K B D O n f
     ·exact Zcy 24 W C M P V G j R J U K B D O n f
     ·exact Zcy 24 W C M P V G j R J U K B D O n f
     ·exact Zcy 24 W C M P V G j R J U K B D O n f
    ·exact ZlY 26 R J U K B D C s G j kz YD F f O
   ·obtain O|O:=step53 i (0)
    ·exact ZlY 24 E W s V C g R U K B D F f G O
    ·obtain ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩:=h.ucJ
     ·exact ZlY 21 C W g R U K B D G s j O Q E f
     ·exact ZlY 20 C W g j E R U K B D n f o G O
     ·exact Zcy 25 P C M W g j E R U K B D n f G O
     ·exact Zcy 25 P C M W g j E R U K B D n f G O
     ·exact Zcy 25 P C M W g j E R U K B D n f G O
     ·exact Zcy 25 P C M W g j E R U K B D n f G O
     ·exact Zcy 25 P C M W g j E R U K B D n f G O
  ·have U:-128<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨d,S⟩|⟨d,S,YA⟩:=uhz (mix) C (by decide)
   ·obtain O|⟨O,YE⟩|O:=h.noGPay
    ·exact Zcy 27 az O C V hz.hw S J U D B N n F G I E
    ·exact Zci 5 hz.hw C V s j I G S J U D B N f O
    ·obtain ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩:=h.ucJ
     ·exact Zci 5 hz.hw C V s j I G S J U D B N f Q
     ·exact Zcy 23 C M S J U D B N h.limit s G j YD n uv f
     ·exact Zci 7 hz.hw C V s S J U D B N n G I E f
     ·exact Zci 1 S J U D B N C V j G I E o n f
     ·exact Zci 1 S J U D B N C V j G I E o n f
     ·exact Zci 7 hz.hw C V s S J U D B N n G I E f
     ·obtain YC|YC:=step53 a (0)
      ·exact Zcy 26 S J U D B N G ue C n P re o av YC f
      ·exact Zci 7 hz.hw C V s S J U D B N n G I E f
   ·exact Zci 6 hz.hw C V s j I G YA S U D B N F f
  ·have U:-256<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨d,S⟩:=ugc (mix) C (by decide)
   exact Zci 8 hz.hw C V re j I G S J U D B N n F
  ·have U:-256<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨d,S⟩:=ugT (mix) C (by decide)
   exact ZlY 25 o C V s S J U D B N F f G I E
  ·have U:-256<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨d,S,YA⟩|⟨d,S,YA⟩|⟨d,S⟩:=uqo (mix) C (by decide)
   ·exact Zci 2 YA D C j W YB uk J U B N G YD n F
   ·exact Zci 3 YA D C j W YB uk S U B N G YD n F
   ·obtain O|O:=ubS h.q.hp (by decide) (15)
    ·exact Zai 7 E d YB j O
    ·exact ZlY 23 YB S D W O j kz J U B N G YD n F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 U R hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,W,d,n,x,g,ue,j,m,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hL
  have J:=h.q.hv.2
  have N:=h.cz
  have O:=h.bi
  have V:=h.q.hi
  have f:=h.so
  have o:=h.q.hv.1
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have Q:-256<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,P⟩|⟨C,D,P⟩|⟨C,D⟩:=cost
  obtain ⟨K,F⟩|⟨K,F,M⟩:=ulh (ucN mix hp) C (by decide);obtain I|I:=hf;exact Zsx 17 F N Q D E S f x h.q.hK B I O U R J V;exact ZrM 27 C F D f I N Q E n O R o S B j m s U;obtain I|I:=hf;exact Zsx 18 K D f M N Q E S R J O I V W B U;exact ZrM 26 C D f I M N Q E n O R o S B j m s U
  obtain ⟨K,F,M⟩:=uet (ucN mix hp) C (by decide);obtain I|I:=hf;exact Zsx 12 C f M N Q D E S R J O I V W B U;exact ZrM 19 C f I M N Q D E n O R o S B j m s U;obtain ⟨K,F,M⟩|⟨K,F⟩:=umh (ucN mix hp) C (by decide);exact Zsx 20 C P f M N Q S F W B R her gr U O h.b0;exact Zsx 22 ef P S K gr hw F N Q E W B R J O h.b0
  obtain ⟨K,F⟩:=uqh (ucN mix hp) C (by decide);exact Zsx 23 ef S C gr hw F N Q P E W B O R J V
  obtain ⟨K,F⟩:=uqi (ucN mix hp) C (by decide);exact Zsx 24 ef S C gr hw F N Q D E W B O R J V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev W Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,U,l,n,d,s,ue,j,m,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hc
  have I:=h.q.he.1
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have S:=h.q.hi
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain C|C:=h.step W
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 C;simp only[ubq,psiSpec] at eqn2;specialize eqn3 C;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain F|F:=nu;obtain P|P:=ubS h.q.hp (by decide) (33);exact ZpF 11 hk J F N P Q wx3 K O wx1 E hL U B wx0 h.q.hv.1 j m W;exact Zsx 16 hk J wx3 K O wx1 E hL U B C P Q I N S;exact ZlZ 20 hk J wx3 K O wx1 E hL Q V F N S U B wx0 W
  obtain F|F:=nu;exact ZpF 14 F hk J wx7 K O wx3 N Q n wx1 E U B wx0 I j m W;exact ZlZ 21 hk J wx7 K O wx3 E wx1 Q V F N S U B wx0 W;obtain F|F:=nu;exact ZpF 15 F hk J wx7 K O wx3 N Q n wx1 E U B wx0 I j m W;exact ZlZ 22 hk J wx7 K O wx3 E wx1 Q V F N S U B wx0 W;obtain F|F:=nu;exact ZpF 12 hk lmu F J wx5 K O wx2 E Q I s N S C j m B x;obtain P|⟨P,g⟩:=uca nuq;exact ZlZ 23 hk J wx5 K O wx2 E wx0 Q V F N S U B P C;exact Zsx 21 h.q.hs hk J N Q rv wx5 K O wx2 E wx0 U B C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-192+3*U67<=yT:=Zaf 13 y um67
  have w71:-128+2*U67<=yW:=Zaf 15 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain f|f:=nu;exact ZpF 13 hs f J w71 y71 lmu hL K O o n N Q I h.q.hv.1 B j m C;exact ZnP 3 hs w71 y71 lmu f J d rv N Q K O o U C I B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=high.eq
  have E:=h.q.he.1
  have I:=h.q.hc
  have J:=h.q.hv.1
  have K:=h.cz
  have O:=h.q.hL
  have P:=h.bi
  have S:=h.q.hi
  have f:=h.so
  have o:=high.w2
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,M,N,YA⟩|⟨D,M,N⟩|⟨D,M,N⟩|⟨D,M⟩|⟨D,M,N,YA⟩|⟨D,M,N⟩|⟨D,M,N,_⟩|⟨D,M⟩:=one
   ·have R:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j,U,YG⟩:=wcn (extra) D (by decide)
    exact Zaa 7 J h.q.ha D C f YC hw h.b0 hg
   ·have R:0<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j,U⟩:=wco (extra) D (by decide)
    exact Zaa 14 J h.q.ha D C f YC hw h.b0 hg
   ·have R:-128<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j,U⟩:=uqj (extra) D (by decide)
    exact ZrM 23 C la f D hw m U K R M N I av B yn ya hg J
   ·have R:-128<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j⟩:=uqk (extra) D (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (28)
    ·exact ZnP 1 la f D C Q j K R O M I B av YC hg J un
    ·obtain W|W:=step53 k (35)
     ·exact Zsx 14 D f Q m j K R M I O h.b0 d un F W J
     ·exact Zsx 13 D f Q m j K R M O I d B W P F S
   ·have R:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j,U,YG⟩:=uql (extra) D (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (25)
    ·exact ZlZ 27 f la D C Q m YG K R YA I M B av un J hg
    ·exact Zsx 15 D f YG K R YA I M d B F Q m E P S
   ·have R:0<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j,U⟩:=uqm (extra) D (by decide)
    obtain Q|⟨Q,g,YL,YI,YK,YF⟩:=h.vCases
    ·obtain W|W:=ubS h.q.hp (by decide) (22)
     ·obtain V|V:=step53 i (0)
      ·exact ZrM 21 D la C W U K R N I O d B J h.b0 yn ya hg V
      ·exact ZlZ 17 D C la f h.b0 U K R N O I d B hg m J V
     ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact ZrM 25 U K R N I O P S d B D C V ay W E F Q
      ·exact ZrM 20 D f C U K R N O P m Q I d B E V ya hg
    ·obtain W|W:=ubS h.q.hp (by decide) (22)
     ·exact Zal 2 h.q.he.2 D YI C W g hg
     ·exact ZnP 2 U K R N I O D B YF P C W m Q g F S
   ·have R:-128<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j,U,_⟩:=uiO (extra) D (by decide)
    obtain Q|⟨Q,g,YL,YI,YK,YF⟩:=h.vCases
    ·obtain ⟨W,s⟩|⟨W,s,YB,YE⟩|⟨W,s,YB,YE⟩|⟨W,s,YB,YE,YJ⟩|⟨W,s,YB,YE,YJ⟩:=h.ubv high
     ·exact ZnP 7 o av D C lm U K R N I M W P m E F Q
     ·obtain V|V:=ubS h.q.hp (by decide) (21)
      ·obtain YD|YD:=step53 i (0)
       ·exact ZrM 22 C D YB V U K R N I M d un J P yn ya hg YD
       ·exact ZlZ 25 C D s o U K R N I M d un m J P F YD
      ·exact ZlZ 24 C D s U K R N I M P S d un V E F Q
     ·obtain V|V:=ubS h.q.hp (by decide) (20)
      ·exact Zaj 25 h.q.he.2 YC s lm V h.q.ha hg
      ·exact ZrM 24 U K R N I D C lm P s S M yn ya d un F Q
     ·obtain V|V:=ubS h.q.hp (by decide) (22)
      ·exact ZnP 6 s D C lm U K R N I M d un P m E F Q
      ·exact Zsx 19 U K R N M I D d un high.w5 V P m E F Q
     ·exact ZnP 6 s D C lm U K R N I M d un P m E F Q
    ·exact ZlZ 26 C D o U K R N I M B g YF P m S F Q
   ·have R:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨l,j⟩:=ued (extra) D (by decide)
    obtain ⟨Q,g⟩|Q:=se F D
    ·simp only at g
     exact ZnP 8 o D C lm j K R g I O m E d B P S F
    ·exact ZnP 9 o Q C lm j K R M I O m E d B P S F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,eSpec] at R
   obtain n|⟨n,YH⟩|n:=hb2 F
   ·exact ZnP 4 n av C la f y2 K R y O P m J x B E F
   ·exact ZlZ 18 n av C la f y2 K R y YH P m J x B E F
   ·exact ZnP 10 o n C lm y2 K R y O m E x d B P S F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,eSpec] at R
   obtain n|⟨n,YH,YM⟩|n:=hb3 F
   ·exact ZnP 5 n av C la f y2 K R y O P m J cm B E F
   ·exact ZlZ 19 n av C la f y2 K R y YH P m J cm B E F
   ·exact ZnP 11 o n C lm y2 K R y O m E cm d B P S F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,eSpec] at R
   exact ZnP 0 f la C av lm y2 cm K R O y x m E B P S
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTe (z:wb9) (J:ℚ) (b:J+256<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jaI z:=by
 have h:=pay ⟨38698964,6250500,-99999980,23358232,26641883,-49999975,-14399492,0,1700998,93750010,0,10502562,-14224567,295655,1353597,0,823016⟩ (40672) (289778) ⟨by decide,by decide,by decide,qdk⟩
 dsimp only [jaI,holds,coords,xF6,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (1159112:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zXV:JRulesB72 .e .psi 256 ⟨4000000500,4000000500,-3805034174,790037622,2337363345,-3127400828,-576438634,0,118674062,-41420296,57952305,880462325,-1275056433,3961585,124270097,0,71734148⟩ 0 33165021:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.limit
  have K:=h.q.hr
  have M:=h.cz
  have O:=h.q.he.2
  have P:=h.pay.pos
  have Q:=h.q.he.1
  have o:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,N,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨E,G,YH,f⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  ·have S:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,j,YF,YG⟩|⟨YD,j,YF,YG,YI⟩:=uqn (mix) E (by decide)
   ·obtain U|U:=ubS h.q.hp (by decide) (1)
    ·obtain R|⟨R,n⟩|R:=h.noGPay
     ·obtain ⟨J,V⟩|⟨J,V⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩:=h.ucJ
      ·exact ZgW 27 YB E N m ue M S P C G f d J A D
      ·exact Znh 1 YB E N m M S P C G f W A D B d
      ·exact ZbS 9 J s W V E N M S P C G f ez O A D
      ·exact ZbS 9 J s W V E N M S P C G f ez O A D
      ·exact ZbS 9 J s W V E N M S P C G f ez O A D
      ·exact ZbS 10 J s W l V E N M S C B G f O D A
      ·exact ZbS 11 J s W l V E N M S C G f O D B A
     ·exact ZgW 27 YB E N m ue M S P C G f d R A D
     ·obtain ⟨J,V⟩|⟨J,V⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩:=h.ucJ
      ·exact ZgW 27 YB E N m ue M S P C G f d J A D
      ·exact Znh 1 YB E N m M S P C G f W A D B d
      ·exact ZbS 9 J s W V E N M S P C G f ez O A D
      ·exact ZbS 9 J s W V E N M S P C G f ez O A D
      ·exact ZbS 9 J s W V E N M S P C G f ez O A D
      ·exact ZbS 10 J s W l V E N M S C B G f O D A
      ·exact ZbS 11 J s W l V E N M S C G f O D B A
    ·exact ZgW 26 uv E h.so W M S P f C G h.b0 U ez o A D
   ·exact Znh 0 YB E N m ue YG S P C G f d h.pay.pole.1 A D
  ·have S:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,j⟩|⟨YD,j,YF⟩:=uhz (mix) E (by decide)
   ·obtain ⟨U,g⟩|⟨U,g⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩:=h.ucJ
    ·exact Zce 21 M g h.pay.floor S C G F av m E N o K A Q B
    ·exact Zce 18 E rb g M S C F I m ez uv W d G D A
    ·exact ZbS 14 U W M S YC C F E N Q G I D K A B
    ·obtain R|R:=step53 p (1752)
     ·obtain J|J|J|⟨J,V⟩|J|J|J:=h.zero67
      ·exact yk 8 U J
      ·exact gk 0 g J
      ·exact ZbS 13 U W M S J C F G I E N D K A Q B
      ·exact Zce 25 M S V C F E N B G I ue D W d K A
      ·exact Zuh 6 U YC W J E N M S C F G yn ya D B K A
      ·exact Zce 26 M J S C F E N B G I ue W d D K A
      ·exact Zce 27 M J E N ue W d S C F I G D B A K
     ·exact Znh 2 K E N m M S R C F G W A D B d
    ·exact Zuh 5 yn U ya YC E YE N re W M S C F G D B A
    ·obtain R|R:=step53 p (1258)
     ·obtain J|J|J|⟨J,V⟩|J|J|J:=h.zero67
      ·exact yk 8 U J
      ·exact gk 0 g J
      ·exact ZbS 13 U W M S J C F G I E N D K A Q B
      ·exact Zce 25 M S V C F E N B G I ue D W d K A
      ·exact ZbS 17 U YC J W M S G C F E N hz.hw B D A K
      ·exact Zce 26 M J S C F E N B G I ue W d D K A
      ·exact Zce 27 M J E N ue W d S C F I G D B A K
     ·exact Znh 4 hz.hw E N m M S R C F G W A D B d
    ·obtain R|R|R|⟨R,n⟩|R|R|R:=h.zero67
     ·exact yk 8 U R
     ·exact gk 0 g R
     ·exact ZbS 13 U W M S R C F G I E N D K A Q B
     ·exact Zce 25 M S n C F E N B G I ue D W d K A
     ·exact ZbS 19 U YC R W M S C F G E N Q D B A K
     ·exact Zce 26 M R S C F E N B G I ue W d D K A
     ·exact Zce 27 M R E N ue W d S C F I G D B A K
   ·obtain U|⟨U,g⟩|U:=h.noGPay
    ·exact Zae 9 Q E U az h.so hz.hw h.b0 o B
    ·exact ZbS 0 j g h.pay.floor S C G F av m E N o K A Q B
    ·obtain ⟨R,n⟩|⟨R,n⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩:=h.ucJ
     ·exact ZbS 1 j n U S G C F av m E N K o A Q B
     ·exact Zce 17 E U n j S C F G I m ez O W A D d
     ·exact ZbS 16 R W j S x C F E N Q G I D K A B
     ·exact ZbS 3 j S x C F G E I N m O W A D B d
     ·exact ZbS 7 hz.hw x E YA N ue m j S C F G B W d A
     ·obtain J|J|J|⟨J,V⟩|J|J|J:=h.zero67
      ·exact yk 8 R J
      ·exact gk 0 n J
      ·exact ZbS 15 R W j S J C F G I E N D K A Q B
      ·exact ZbS 2 j S V C F E N B G I ue D W d K A
      ·exact ZbS 18 R x J W j S G C F E N hz.hw B D A K
      ·exact ZbS 4 j J S C F E N B G I ue W d D K A
      ·exact ZbS 5 j J E N ue W d S C F I G D B A K
     ·obtain J|J|J|⟨J,V⟩|J|J|J:=h.zero67
      ·exact yk 8 R J
      ·exact gk 0 n J
      ·exact ZbS 15 R W j S J C F G I E N D K A Q B
      ·exact ZbS 2 j S V C F E N B G I ue D W d K A
      ·exact ZbS 20 R x J W j S C F G E N Q D B A K
      ·exact ZbS 4 j J S C F E N B G I ue W d D K A
      ·exact ZbS 5 j J E N ue W d S C F I G D B A K
  ·have S:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugc (mix) E (by decide)
   obtain U|⟨U,g⟩|U:=h.noGPay
   ·exact Zae 14 Q E U az h.so hz.hw h.b0 o B
   ·exact Zce 20 M g h.pay.floor S C G F av m E N o K A Q B
   ·obtain ⟨R,n⟩|⟨R,n⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩:=h.ucJ
    ·exact Zce 22 M n U S G C F av m E N K o A Q B
    ·exact Zce 19 E U n M S C F G I m ez O W A D d
    ·exact ZbS 12 R W M S x C F E N Q G I D K A B
    ·exact Zce 24 M S x C F G E I N m O W A D B d
    ·exact ZbS 8 hz.hw x E YA N ue m M S C F G B W d A
    ·exact ZbS 6 U x E M S G C F I m ez O W A D d
    ·exact Zce 23 M S x C F G E N I m ez O W A D d
  ·have S:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugT (mix) E (by decide)
   exact Znh 3 Q rb E N m M W h.pay.pole.1 S C F G A o B
  ·have S:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,j,YF⟩|⟨YD,j,YF⟩|⟨YD,j⟩:=uqo (mix) E (by decide)
   ·exact ZgW 23 h.so uk W G E YB M S P C F h.b0 A ez O D
   ·exact ZgW 24 h.so uk W G E YB j S P C F h.b0 A ez O D
   ·exact ZgW 25 h.so uk W G YD YB M S P C F h.b0 A ez O D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,U,x,W,uk,d,ue,o,s,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.pay.pos
  have J:=h.q.hL
  have K:=h.q.hv.2
  have N:=h.cz
  have f:=h.so
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,Q⟩|⟨C,E,Q⟩|⟨C,E⟩:=cost
  obtain ⟨O,P⟩|⟨O,P,n⟩:=ulh (ucN mix hp) C (by decide);obtain M|M:=hf;exact ZtM 7 lf h.pay.floor E N R W J S U x A M K h.q.hK F V B;exact Zna 1 C E f M N R I J S W h.q.hv.1 j D o s A F V B;obtain M|M:=hf;exact ZsL 16 x O E f U N R I J S j A K M F B V;exact Zna 0 C E f M N R I J W S U D A F j o s V B
  obtain ⟨O,P,n⟩:=uet (ucN mix hp) C (by decide);obtain M|M:=hf;exact ZsL 15 x C f U N R I E J S j A K M F B V;obtain m|m:=h.far1 V more C;exact ZsK 23 C f M N R I E J W S U D A F j o s V B;exact ZsK 24 C f M N R I E J W S U D A F j o s m B;obtain ⟨O,P,n⟩|⟨O,P⟩:=umh (ucN mix hp) C (by decide);exact ZsL 17 x C Q f U N R I S P j gr her A B K F;exact ZtM 14 N R h.pay.floor W J U D S Q O hw gr her A B K F
  obtain ⟨O,P⟩:=uqh (ucN mix hp) C (by decide);exact ZtM 13 N R h.pay.floor W J U D S Q C hw gr her A B K F
  obtain ⟨O,P⟩:=uqi (ucN mix hp) C (by decide);exact ZtM 12 N R h.pay.floor W J U D S E C hw gr her A B K F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev f ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,l,n,x,uk,ur,ue,d,g,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.he.2
  have F:=h.q.hi
  have K:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  have Q:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step f
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain J|J:=nu;exact ZtU 17 hs O J N S C K hL wx1 x Q P wx0 B d g A F f E;exact ZtM 18 N S C O hs wx1 K hL n o J F P B wx0 A E f;obtain J|J:=nu;exact ZtU 18 hs O J N S C K wx1 wx3 x Q P wx0 B d g A F f E
  exact ZtM 19 N S C O hs wx3 K wx1 n o J F P B wx0 A E f;obtain J|J:=nu;exact ZtU 19 hs O J N S C K wx1 wx3 x Q P wx0 B d g A F f E;exact ZtM 20 N S C O hs wx3 K wx1 n o J F P B wx0 A E f;obtain J|J:=nu;exact ZsK 27 N S C K lmu wx2 J O hs P x rv I B ue o A F E;obtain W|⟨W,YC⟩:=uca nuq;exact ZtM 21 N S C O hs wx2 K wx0 n o J F P B W I A E;obtain V|⟨V,YG,YF,YE,YD,YA⟩:=h.vCases;obtain U|U:=step53 k (0);exact ZsL 19 uk l N S O hk re E C wx2 K wx0 P I A Q U
  exact ZsL 14 hk ue N S C K wx0 wx2 B A E I U F V;obtain U|U:=ubS h.q.hp (by decide) (0);exact gk 12 E U rv V;exact ZsL 18 N S C O hs wx2 K wx0 P U E B I A h.q.hv.2 YA F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have S:=rest3 (by omega);norm_num[urn,eSpec] at S;obtain m|m:=nu;exact ZtU 16 hs O m N y71 lmu hL S C s x Q P B d g A F I E;obtain J|⟨J,j⟩:=uca nuq;exact ZtM 10 n l N S C O hs y71 s lmu m J I P A ie F E;obtain W|⟨W,YC,YJ,YI,YH,YB⟩:=h.vCases;obtain V|V:=step53 k (0);exact ZtM 26 uk l N S O hk re E C y71 s J j I P A Q V;exact ZtM 3 hk ue N S C s y71 J j I B A E V F W;exact ZtM 15 N S C O hs y71 s J j I P B A F rv W YB E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have C:=high.eq
  have E:=h.pay.pole.1
  have F:=h.q.hv.1
  have I:=h.q.hv.2
  have K:=h.q.hc
  have M:=h.pay.pos
  have N:=h.q.hL
  have O:=h.cz
  have Q:=h.q.hi
  have R:=high.w2
  have f:=h.b0
  have YD:=h.q.ha
  have YE:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,l⟩|⟨J,l⟩|⟨J,l⟩:=h.bucket hg
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V⟩|⟨D,P⟩|⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V,_⟩|⟨D,P⟩:=one
   ·have W:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB,YG,YN⟩:=wcn (extra) D (by decide)
    exact Zaa 9 F YD D C YE I hw f hg
   ·have W:0<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB,YG⟩:=wco (extra) D (by decide)
    exact Zaa 16 F YD D C YE I hw f hg
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB,YG⟩:=uqj (extra) D (by decide)
    exact ZtM 11 hw la D C O W M K P V av s F E A f hg B
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB⟩:=uqk (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (114)
    ·exact Zah 15 B D YE f C U I YD F hg
    ·obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain j|⟨j,YK,YU,YT,YS,YJ⟩:=h.vCases
      ·exact ZtM 8 av D la C s O W M P K N hg U B Q f j A
      ·exact Zlt 27 D YE C O W M P K N I A Q f E hg YK B YJ
     ·exact ZsK 25 D YE C O W M uv s E P K N A Q f S ya hg B
   ·have W:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB,YG,YN⟩:=uql (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (102)
    ·exact ZtM 0 D C la O W M YH K P Q av F s E A hg B f
    ·exact ZsL 13 D YE O W M YH K P uv I f U B E J A Q
   ·have W:0<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB,YG⟩:=uqm (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (89)
    ·obtain S|S:=step53 i (0)
     ·exact Zar 7 B D la C U YD f F hg S
     ·obtain j|j:=ubS h.q.hp (by decide) (88)
      ·exact Zah 24 B D YE f C j I YD F hg
      ·obtain g|g:=step53 k (165)
       ·exact Zak 13 F D YE j ie I f g
       ·exact ZtM 17 O W M V K N av C J x j E A B g I S
    ·obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·obtain j|⟨j,YK,YU,YT,YS,YJ⟩:=h.vCases
      ·exact ZtM 9 av D C YE s O M W K V N f U B A J Q j
      ·exact ZtM 16 O W M K N V D E A C U ie YK YJ I J Q
     ·exact ZsK 26 D YE C O W M uv s E V K N A Q f S ya hg B
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB,YG,_⟩:=uiO (extra) D (by decide)
    obtain ⟨U,m⟩|⟨U,m,YF,YC⟩|⟨U,m,YF,YC⟩|⟨U,m,YF,YC,YV⟩|⟨U,m,YF,YC,YV⟩:=h.ubv high
    ·exact Zit 0 R m h.pay.floor D C lm av uv I O W V K P A B J
    ·obtain S|S:=step53 p (834)
     ·obtain j|j:=ubS h.q.hp (by decide) (84)
      ·exact Zaj 7 B lm j I F YD hg
      ·exact Zit 4 R YC YF av D C O W V K P j B s A un J
     ·exact Zit 3 R YC D YF C av O W S V K P B s A J un
    ·obtain S|S:=ubS h.q.hp (by decide) (84)
     ·exact Zaj 26 B I m lm S YD hg
     ·obtain j|j:=step53 k (213)
      ·obtain g|⟨g,YI,YR,YQ,YP,YO⟩:=h.vCases
       ·exact ZbE 14 B D C lm m g J j
       ·exact Zak 5 I D R C YI J j g
      ·obtain g|⟨g,YI,YR,YQ,YP,YO⟩:=h.vCases
       ·exact Zit 5 U s O W YC K P V C D J S A B Q j g
       ·exact Zag 9 B YF R Q YI g
    ·exact Zit 6 U m s YC D C lm O W V K P ie I F A J
    ·exact Zit 7 U m s YC D C lm O W V K P ie F A B J
   ·have W:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨x,YB⟩:=ued (extra) D (by decide)
    obtain ⟨U,m⟩|U:=se J D
    ·simp only at m
     obtain ⟨S,o⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n,YL⟩|⟨S,o,YA,n,YL⟩:=h.ubv high
     ·exact Zit 1 R o h.pay.floor D C lm av uv I O W m K N A B J
     ·exact Zna 2 R S n D YA C s O W m K N yn ya B F A J
     ·exact ZtM 24 high.w5 n C D R O W m K N uv s un Q A J B
     ·exact Zit 8 S o s n D C lm O W m K N ie I F A J
     ·exact Zit 8 S o s n D C lm O W m K N ie I F A J
    ·obtain ⟨S,o⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n,YL⟩|⟨S,o,YA,n,YL⟩:=h.ubv high
     ·exact Zit 2 R o h.pay.floor U C lm av uv I O W P K N A B J
     ·exact Zna 3 R S n U YA C s O W P K N yn ya B F A J
     ·exact ZtM 25 high.w5 n C U R O W P K N uv s un Q A J B
     ·exact Zit 9 S o s n U C lm O W P K N ie I F A J
     ·exact Zit 9 S o s n U C lm O W P K N ie I F A J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain d|⟨d,YM⟩|d:=hb2 J
   ·exact ZtM 22 d C la O W M y N l Q av F s E A J B f
   ·exact ZtM 1 d C la O W M y l YM Q av F s E A J B f
   ·obtain x|⟨x,YB,YG,YN,Yf,YW⟩:=h.vCases
    ·exact ZtM 27 R h.pay.floor d av C lm O W y N l I E x A B J
    ·exact ZtM 4 C h.pay.floor d R O W y N l YB Q E A J YW B x
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain d|⟨d,YM,Yj⟩|d:=hb3 J
   ·exact ZtM 23 d C la O W M y N cm Q av F s E A J B f
   ·exact ZtM 2 d C la O W M y cm YM Q av F s E A J B f
   ·exact ZtM 6 lm h.pay.floor d R C O W y N cm av s E F A B J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   exact ZtM 5 C la R lm av O J W M y N s l f E A Q B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qy2 (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jDg z:=by
 have h:=pay ⟨4000000500,4000000500,-3805034174,790037622,2337363345,-3127400828,-576438634,0,118674062,-41420296,57952305,880462325,-1275056433,3961585,124270097,0,71734148⟩ (0) (33165021) ⟨by decide,by decide,by decide,zXV⟩
 dsimp only [jDg,holds,coords,qO5,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (132660084:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qmM:Rules53 .a 512 ⟨10912484,10912484,-10558065,1615330,7157314,-8772504,1273496,0,4000000010,20621150,332202,3360907,-6708846,4000000002,297347,0,367971⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have F:=h.q.hL
  have G:=h.cz
  have I:=h.q.hv.2
  have J:=h.q.hi
  have O:=h.q.he.1
  have Q:=h.q.hr
  have U:=h.limit
  have l:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,N,R,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,f,M⟩|⟨B,C,f,M,YC⟩|⟨B,C⟩|⟨B,C,f⟩|⟨B,C⟩|⟨B,C,f⟩|⟨B,C,f⟩|⟨B,C⟩:=cost
  obtain ⟨K,V⟩|⟨K,V⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩:=h.ucJ;exact Zey 25 h.b0 h.so B R N re D C M s K J A G;obtain S|S:=ubS h.q.hp (by decide) (0);obtain P|⟨P,YB⟩|P:=h.noGPay;obtain x|x:=step53 e (0);exact Zey 23 B h.q.hK D C M N Q W x J s A G;exact Zey 26 D B R C M W K re j x J A G;exact yk 8 K P;obtain x|x:=step53 e (0);exact Zey 23 B h.q.hK D C M N Q W x J s A G;exact Zey 26 D B R C M W K re j x J A G;exact Zey 24 h.so j B N S h.b0 D C M W J s A G
  exact ZdF 0 o V B R N j D C M W s J A G;exact ZdF 0 o V B R N j D C M W s J A G;exact ZdF 0 o V B R N j D C M W s J A G;exact ZdF 1 o d V B R C M j l W K J A G;exact ZdF 2 o d V B R C M W K j l E A G;exact Zts 4 h.q.hs B R N D C YC h.pay.pole.1 E J s A M;obtain K|⟨K,V⟩|K:=h.noGPay;exact Zae 10 O B K az h.so hz.hw h.b0 I E;exact Zer 26 V h.pay.floor F C az B hz.hw N j I s E A G;obtain ⟨S,n⟩|⟨S,n⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩:=h.ucJ;exact Zer 27 n K F C av N B R Q O I E A G
  exact Zer 25 B K n F C U N j I W E s A G;exact ZdF 11 m F C W S U B R I Q O E A G;exact ZdF 8 K m B U j F C N l E W s A G;exact ZdF 10 m F C W S B g R j E re Q A G;obtain P|P|P|⟨P,YB⟩|P|P|P:=h.zero67;exact yk 8 S P;exact gk 0 n P;exact ZdF 4 P F C W S U B R Q j E O A G;exact ZdF 3 YB U B R I N W s F C O Q A G;exact ZdF 9 m P B R I E F C W S O Q A G;exact ZdF 5 P F U B hz.hw I N Q C O W s A G;exact ZdF 6 P F U B hz.hw I N Q C O W s A G;exact ZdF 7 K m B U j N l F C E W s A G
  exact Zts 2 rb F f W B hz.hw N j I E um A C;exact Zts 3 rb F C W B hz.hw N j I E um A G;exact Zts 0 kz j uv W uk B YA F D f J A G;exact Zey 27 kz j uv W uk B YA F D f J A C;exact Zts 1 kz j uv W uk B YA F D C J A G
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,V,W,N,U,P,f,j,m,R,S,s,M,o⟩:=h.basics
  have C:=h.q.he.1
  have D:=h.pay.pos
  have J:=h.q.hi
  have K:=h.q.hL
  have Q:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zoe 19 h.pay.floor D P N f h.q.hK E O h.q.hv.1 K A C Q M I;exact ZrO 7 B h.so E K D A P V h.b0 R S J h.pay.pole.1 C Q M I;obtain E|E:=hf;exact Zrq 27 h.so B h.b0 K D F N U O C E J Q M I;exact ZrO 8 A h.so E K D F P V h.b0 R S J h.pay.pole.1 C Q M I;exact Zmt 0 ef B h.b0 D A F N U O C gr J Q M I;exact Zoe 24 K h.pay.floor P A N W O C B hw gr J Q M I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S V hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,o,U,d,W,l,s,g,j,m,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩:=eqn;obtain E|E:=nu;obtain f|f:=ubS h.q.hp (by decide) (308);exact Zrd 27 E hk N A hL K W n F P j m D C S B I O;exact Zrq 25 N hk P A hL K U d V J f B D I O;exact Zoe 20 N hk P A hL K V B U o E F S D I O;obtain E|E:=nu;exact ZsX 0 E hk N A K Q W n F P j m D C S B I O;exact Zoe 21 N hk P A K Q V B U o E F S D I O;obtain E|E:=nu;exact ZsX 1 E hk N A K Q W n F P j m D C S B I O
  exact Zoe 22 N hk P A K Q V B U o E F S D I O;obtain E|E:=nu;exact Zrd 26 N lmu E hk A R P g W j m C J V B D I O;exact Zrq 26 N hk P A F R rv s U C D J B I O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZrO 6 A lmu y N F hs W V P h.q.hr C n D B O x J;exact Zoe 23 N hk P A lmu y F rv s U C D B O x J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have C:=h.q.hc
  have D:=h.q.hv.1
  have J:=h.q.hL
  have K:=h.cz
  have N:=h.pay.pos
  have O:=h.q.hi
  have Q:=high.w2
  have R:=h.pay.pole.1
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩:=h.bucket l
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,I,P,YC⟩|⟨E,I,P⟩|⟨E,I,P⟩|⟨E,I⟩|⟨E,I,P,YC⟩|⟨E,I,P⟩|⟨E,I,P,_⟩|⟨E,I⟩:=one;exact Zaa 10 D h.q.ha E A h.so h.q.hv.2 hw f l;exact Zaa 17 D h.q.ha E A h.so h.q.hv.2 hw f l;exact ZrO 3 A j h.so E hw N I P R g yn ya f l D C K;exact ZrO 0 E la A g yn ya J N I un O f R l B C K;exact ZrO 1 E la A g yn ya N I YC un O f R l B C K;obtain S|S:=ubS h.q.hp (by decide) (179);obtain M|M:=step53 e (0);exact Zam 18 D E h.so j f A h.q.ha l S M
  exact ZrO 2 E la A g yn ya J N P un O f R l M C K;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZrO 5 J N E A s g P M ay j S B F O C K;obtain m|⟨m,YJ⟩:=h.cash67;exact Zrq 24 h.so E f J N P s m j S B F O C K;obtain YD|⟨YD,YI,YE,YH,YG⟩:=h.uCases;exact Zrq 23 h.so E f J N P m j S B F YD O C K;exact Zoe 16 E h.so A J N P f O uv D l m YE B C K;obtain ⟨S,W⟩|⟨S,W,YB,o⟩|⟨S,W,YB,o⟩|⟨S,W,YB,o,YF⟩|⟨S,W,YB,o,YF⟩:=h.ubv high;exact ZiH 4 Q W h.pay.floor g E A x I P j B D F C K
  obtain M|M:=ubS h.q.hp (by decide) (170);exact ZrO 4 A o E Q j M I P s S yn ya F D C K;obtain m|m:=step53 p (1679);exact Zoe 18 A o E W M j I P m O s S F C K;exact Zoe 17 A W E I P m s S F j M B O C K;obtain M|⟨M,U,n,V,YA,YK⟩:=h.vCases;exact ZrO 9 o I P E A x yn ya s S W O F M C K;exact Zag 9 h.q.he.2 YB Q O U M;exact ZiH 1 W o E A x I P s S j B D F C K;exact ZiH 1 W o E A x I P s S j B D F C K;obtain ⟨S,W⟩|S:=se F E;simp only at W
  obtain ⟨M,U⟩|⟨M,U,n,V⟩|⟨M,U,n,V⟩|⟨M,U,n,V,YA⟩|⟨M,U,n,V,YA⟩:=h.ubv high;exact ZiH 5 Q U h.pay.floor g E A x J I j B D F C K;exact Zoe 25 U V A E Q J I j s M B F D C K;exact Zoe 27 high.w5 U V x E Q j J I s M O F C K;exact ZiH 2 U V E A x J I s M j B D F C K;exact ZiH 2 U V E A x J I s M j B D F C K;obtain ⟨M,U⟩|⟨M,U,n,V⟩|⟨M,U,n,V⟩|⟨M,U,n,V,YA⟩|⟨M,U,n,V,YA⟩:=h.ubv high;exact ZiH 6 Q U h.pay.floor g S A x J I j B D F C K;exact Zoe 26 U V A S Q J I j s M B F D C K;exact ZiH 0 high.w5 U V x S Q j J I s M O F C K
  exact ZiH 3 U V S A x J I s M j B D F C K;exact ZiH 3 U V S A x J I s M j B D F C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiH 7 Q la A x g J N y f un R O B K d F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiH 8 Q la A x g J N y f un R O B K cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiH 9 Q la A x g J N y F f un R O B K d
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vd3 (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):jxo z:=by
 have h:=pay ⟨10912484,10912484,-10558065,1615330,7157314,-8772504,1273496,0,4000000010,20621150,332202,3360907,-6708846,4000000002,297347,0,367971⟩ ⟨by decide,by decide,by decide,qmM⟩
 dsimp only [jxo,holds,coords,jte,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zXs:Rules53 .p 128 ⟨25980537,24959011,-32998681,6234527,19293041,-25527428,-6693677,0,2219801,42682821,637940,2092729,-8718660,1372095,257110,692588,935429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hL
  have D:=h.q.hX
  have E:=h.q.he.1
  have I:=h.q.hv.2
  have J:=h.cz
  have K:=h.bi
  have M:=h.limit
  have N:=h.q.hr
  have P:=h.pay.pos
  have S:=h.q.hi
  have x:=h.pay.pole.1
  have YA:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,d,R,kz,YB,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨G,F,f,o⟩|⟨G,F,f,o,YG⟩|⟨G,F⟩|⟨G,F,f⟩|⟨G,F⟩|⟨G,F,f⟩|⟨G,F,f⟩|⟨G,F⟩:=cost
  obtain n|⟨n,YD,YP,YO,YN,YM⟩:=h.vCases;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩:=h.ucJ;obtain Q|Q:=ubS h.modT (by decide) (0);exact Zlm 2 F K P f o J A R d YA B uk S Q O;exact Zra 27 YB K G R ue d F P f o J Q A un n;obtain Q|Q:=step53 i (0);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zlm 5 h.q.hK G R re F P f o J A m n O K h.b0;exact ZfZ 1 M V ya G R re F P f o J A m n O K h.b0;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  obtain j|j:=step53 k (-1);exact Zky 26 F h.so P f o J x A l I U V ay uk j N Q;exact Zlm 1 F K P f o J A l I m G O N j Q;obtain j|j:=step53 k (-1);exact Zlm 0 F P f o J x A h.so h.b0 uk l B N Q j;exact Zlm 1 F K P f o J A l I m G O N j Q;exact Zfh 12 s U G R F K P f o J A m n O YA S;exact Zfh 12 s U G R F K P f o J A m n O YA S;exact Zfh 12 s U G R F K P f o J A m n O YA S;exact Zfh 13 s W U G R K l P F f J o A m O B;exact Zfh 14 s W h.so U G R l P F f o A J m O B;exact Zlm 3 F K P f o J x A G d un l kz S n
  exact Zra 26 YB G R d ue F K P f YG x o A S un;obtain n|⟨n,YD⟩|n:=h.noGPay;exact Zae 8 E G n az h.so hz.hw h.b0 I B;obtain O|⟨O,U⟩:=h.cash67;exact yk 6 n O;exact Zky 27 U h.pay.floor C D K J G R ur d av yn ya F A E B;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩:=h.ucJ;obtain Q|⟨Q,YC⟩:=h.cash67;exact yk 6 O Q;exact ZfZ 0 YC n G R az K I C D av yn ya J F A E B;exact Zfh 9 G n U C D K M d l S J F A m uv un;obtain Q|Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.ucM;exact yk 8 O Q;exact gk 0 U Q
  exact Zfh 27 C W K R E D F J A G s m O B Q N;obtain V|V:=ubS h.q.hp (by decide) (10);exact Zfh 20 C Q M G R V D K F J A m O I E B;exact ZfG 2 Q h.pay.floor C D K J F A G m O R V E I B;exact Zfh 19 C Q D K F J m A G R M I d B N un;exact Zfh 16 C Q D K F G s R N J A m O E I B;exact ZfG 4 Q C D K J F A M G R E m O I N B;exact ZfG 9 Q C D K J M F A G m O R E I N B;obtain Q|Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.ucM;exact yk 8 O Q;exact gk 0 U Q;exact ZfG 0 C W D K F J m A G R S d B N Q un
  exact ZdO 0 W Q M G R C D K J F A m O l E B;exact Zfh 17 C YC D K F J A G R E M N m O I B;exact ZfG 27 W Q C D K F J A G R E I m O B N;exact ZfG 4 Q C D K J F A M G R E m O I N B;exact ZfG 8 Q C D K J M F A G m O R N l E B;exact Zfh 25 C W D K F G s R N J l A m O I B;obtain Q|⟨Q,YC⟩:=h.neg hz;obtain V|⟨V,YE,YK,YJ,YI,YH⟩:=h.vCases;obtain j|j|j|⟨j,YF⟩|j|j|j:=h.zero67;exact yk 8 O j;exact gk 0 U j;obtain g|g|g|g|⟨g,YL⟩|g|g|g:=h.ucM;exact yk 8 O g;exact gk 0 U g
  exact ZfG 22 W j K G R C D J F A E B m O g N;exact ZfG 20 W g M G R C D K J F A m O I E B;exact Zfh 18 C g D K F J A G R M re N I m O V;exact ZfG 19 W g C D K J F A G m O R E I N B;exact ZfG 4 g C D K J F A M G R E m O I N B;exact ZfG 9 g C D K J M F A G m O R E I N B;exact Zfh 21 C YF D K F J A G R E M N m O I B;exact ZfG 21 W j C D K J F A G m O R E I N B;exact ZfG 6 j C D K J F A M G R E m O I N B;exact ZfG 11 j C D K J M F A G m O R E I N B;exact Zfh 23 C W D K F J x A G Q S d E YE un V
  obtain V|⟨V,YE,YK,YJ,YI,YH⟩:=h.vCases;obtain j|j|j|⟨j,YF⟩|j|j|j:=h.zero67;exact yk 8 O j;exact gk 0 U j;exact Zfh 22 C j D K F J A M m G O re S N Q V;exact ZfG 3 YF K M ue m O C D F J A re G N Q V;exact Zky 25 C j D K F ue S J m un A G N yn ya Q V;exact ZfG 7 j K M ue m O C D J F A G re N Q V;exact ZfG 12 j C D K J M F A m ue un re G N Q V;exact ZfG 15 n W G C D K J F A x S d E YE un V;obtain Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q;exact gk 0 U Q;obtain V|V|V|V|⟨V,YE⟩|V|V|V:=h.ucM;exact yk 8 O V
  exact gk 0 U V;exact ZfG 26 W Q K G R C D F A B J E m O V N;exact ZfG 24 W V M G R C D K J F A m O I E B;exact Zfh 15 R YE K M G hz.hw d l C D F J m A un E;exact ZfG 23 W V C D K F J A G R N m O l E B;exact ZfG 5 V C D K J F A M G m O R N l E B;exact ZfG 8 V C D K J M F A G m O R N l E B;exact Zfh 21 C YC D K F J A G R E M N m O I B;exact ZfG 25 W Q C D K F J A G R N m O E I B;exact ZfG 6 Q C D K J F A M G R E m O I N B;exact ZfG 10 Q C D K J M F A G m O R N l E B
  exact ZfG 18 rb C D h.pay.floor az G R d um K F f A l E B;obtain n|⟨n,YD⟩|n:=h.noGPay;exact Zaq 9 E G n az h.so hz.hw h.b0 I B;exact Zfh 10 YD C D h.pay.floor K J av F A d G R N l E B;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩:=h.ucJ;exact Zfh 11 av U n az d G R C D K F A J l E B;exact ZfG 13 G n U C D K M d l S J F A m uv un;exact ZfG 17 n W M G R C D K F A J m O E I B;exact ZfG 1 C W K G R M l d YA D F J m A B un;exact Zfh 24 C W D K F G s R N J l A m O I B
  exact ZfG 16 n W G C D K J F A m M d l uv un S;exact Zfh 26 C W G R D K F J m A M d l uv S un;exact Zra 25 C K P F f m G uk YB kz l YA J A S;exact Zra 24 C D K P f m G uk YB kz l YA F A S;obtain n|⟨n,YD⟩:=h.neg hz;obtain O|O:=ubS h.q.hp (by decide) (31);exact Zai 8 B G YB l O;exact Zlm 4 G F m uk kz O l C D P K J A n S;obtain O|⟨O,U⟩:=h.cash67;exact Zra 23 C D K P F J A G m l YD O YB n S;exact ZfG 14 U P C av un D K F J A G l YD YB S n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M Q hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,j,o,U,R,S,m,n,s,W,f,g,N,d⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.he.1
  have F:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.q.hX
  have O:=h.q.hL
  have P:=h.cz
  have V:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨D,A⟩|⟨D,A,K⟩|⟨D,A,K⟩|⟨D,A⟩:=ucN cost hp
  obtain C|C:=hf;exact Zrb 21 O A U h.so m R Q E J B V P N C I M;exact Zps 5 D A h.so C O J B P I S h.q.hv.1 F N V W f E M;obtain C|C:=hf;exact Zrb 23 A h.so O J B P K U N R Q C I V E M;exact Zps 6 A h.so C O J B P K I S h.q.hv.1 F N V W f E M;obtain C|C:=hf;exact Zrb 18 D h.so A J B P K U N R Q C I V E M;exact Zig 26 D ef C A J B K P F N S Q V I j M E;exact ZtN 18 O h.pay.floor S N D gr hw her R Q h.q.hv.2 J h.bi A P F I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U W hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,j,s,m,x,o,g,f,V,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.cz
  have P:=h.so
  have R:=h.b0
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,J⟩|⟨E,J,N,Q⟩|⟨E,J,N,Q⟩|⟨E,J,N⟩:=eqn;obtain F|F:=nu;exact Zpu 12 F P hs hL A hX O J I D m S R C E f V U B;exact ZtN 24 hL A hX O P hs J I R j s W F D B E U;obtain F|F:=nu;exact Zpu 13 F P hs J A N O Q I D m S R C E f V U B;exact ZtN 26 J A N O P hs Q I R j s W F D B E U;obtain F|F:=nu;exact Zpu 14 F P hs J A N O Q I D m S R C E f V U B;exact ZtN 27 J A N O P hs Q I R j s W F D B E U;obtain F|F:=nu
  exact Zpu 10 o lmu xmu P h.q.hs F hs m rv A f V O K N I C D B;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrb 24 E A J h.bi O h.q.hs hs W g o N I C h.q.hr K D;exact Zps 4 hs P W E A x J N R O j I o h.limit n V K D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zpu 11 E P hs y xmu hX hL A O D m S R C d f V B K;exact Zgf 6 lmu P A xmu y O j hs x o d E rv W K B D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hc
  have E:=h.pay.pos
  have J:=h.q.hX
  have M:=h.cz
  have N:=h.q.hL
  have Q:=h.bi
  have V:=h.q.hi
  have W:=high.w2
  have f:=h.b0
  have m:=h.so
  have s:=h.pay.pole.1
  have g:=h.q.he.2
  have YH:=h.q.hv.2
  have YO:=h.q.ha
  have YS:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,K,R,l⟩|⟨I,K,R⟩|⟨I,K,R⟩|⟨I,K⟩|⟨I,K,R,l⟩|⟨I,K,R⟩|⟨I,K,R,_⟩|⟨I,K⟩:=one;exact Zaa 8 B YO I A m YH hw f hg;exact Zaa 15 B YO I A m YH hw f hg;exact ZtN 13 m la d av I A hw o K J E M R D hg f B;exact ZtN 11 m I la A d av N J E K D M o B f hg C;obtain P|P:=ubS h.q.hp (by decide) (51);obtain O|O:=step53 i (0);obtain U|U:=step53 e (0);exact Zan 10 B la I A YO f hg P O U;obtain S|⟨S,YE,YK,YI,Yn,YV⟩:=h.vCases
  exact ZtN 12 m I la A d av K B E R l D M O f hg U;exact Zai 25 g I YI A P YE hg;obtain U|U:=ubS h.q.hp (by decide) (50);exact Zah 19 g I m f A U YH YO B hg;obtain S|⟨S,YE⟩:=h.cash67;obtain ⟨n,YJ⟩|n|⟨n,YJ,YP,YU⟩|⟨n,YJ,YP,YU⟩:=h.ueM high;exact yk 8 S n;exact ZtN 25 K Q E R l M I D d S A n U o B F O;exact Zrb 19 I m K E R M l D f d S F U o B O;exact Zay 14 g I P m YP A f B hg;exact ZtN 0 I av A m F K E R M l D S f U o B O;obtain O|⟨O,j⟩:=h.cash67
  obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zps 3 K Q E R l M I D d O A U ay o P C V F;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain n|n:=step53 k (77);exact ZaH 4 B m I o A P f S ay F n;obtain YT|⟨YT,Yj,Yg,Yd,Yx,Ys⟩:=h.vCases;exact Zps 0 I A K Q E R l M D hg d U ya O C V n YT;exact Zac 3 ya U Yj;exact Zps 1 I m A K E R M l D o V f d O S ya hg C;obtain U|⟨U,YM,YL,Yf,YW⟩:=h.uCases;exact Zrb 20 I m K E R M l D O f F o P C U V
  obtain S|S:=ubS h.q.hp (by decide) (52);exact Zig 27 I m o S A K E R l M O D f uv B hg YL;exact ZtN 1 I j A m E K R M l D V uv f F S C B;obtain P|P:=ubS h.q.hp (by decide) (44);exact ZtN 2 I la o P A N E K R M s D av un B f hg;obtain O|O:=step53 k (83);exact ZtN 3 I d av A m P o N E K M R D F f O B;obtain U|U:=step53 i (0);obtain S|⟨S,YE⟩:=h.cash67;obtain n|⟨n,YJ,YP,YU,Yl,Ym⟩:=h.vCases;exact Zrb 22 N E K R M I D d S F P O C Q f n;exact ZtN 19 N E K R M s I D A YJ Ym P o n F Q f
  exact ZtN 16 m YE av A I P o E N K R D M F Q f O;exact ZtN 20 N E K Q M R D d av A I F P o YH O U;obtain ⟨P,x⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC,YR⟩|⟨P,x,YG,YC,YR⟩:=h.ubv high;exact Zgf 8 W x h.pay.floor av I A lm K J Q R D o B M C F;obtain O|O:=ubS h.q.hp (by decide) (42);exact Zps 2 K YC J Q R M D yn ya d I P W o F O g B;exact ZtN 8 A YG YC I x o O K J Q R M D d P V F;exact Zgf 12 W YC A I YS o uv K J Q R M D d P V F;exact Zgf 1 x YC I A lm K J Q M R D d P o C B F
  exact Zgf 1 x YC I A lm K J Q M R D d P o C B F;obtain ⟨P,x⟩|P:=se F I;simp only at x;obtain ⟨O,j⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB,YQ⟩|⟨O,j,YF,YB,YQ⟩:=h.ubv high;obtain U|⟨U,YM,YL,Yf,YW⟩:=h.uCases;obtain S|⟨S,YE⟩:=h.cash67;exact yk 6 O S;exact Zgf 11 W YE h.pay.floor I A lm N J Q M K D o V U C F;obtain S|⟨S,YE⟩:=h.cash67;exact yk 6 YM S;exact Zgf 5 YE h.pay.floor Q I A lm o N J M K D YL C uv F U;obtain U|U:=ubS h.q.hp (by decide) (42);obtain S|S:=step53 p (1013)
  exact ZbP 10 g YB U I j A S YH B F;exact Zps 7 YF Q I W A U N J S M K D d O yn ya hg B;obtain S|⟨S,YE,YK,YI,Yn,YV⟩:=h.vCases;obtain n|n:=step53 p (1039);exact ZtN 10 A YB I j Q o U N J K M n D d O S F;exact ZtN 7 A I j N J Q K n M D d O U C V F S;exact ZtN 21 N YB J Q K M s D I YV A YE F U o S V;obtain U|⟨U,YM,YL,Yf,YW,Yq⟩:=h.vCases;obtain ⟨S,YE⟩|S|⟨S,YE,YK,YI⟩|⟨S,YE,YK,YI⟩:=h.ueM high;exact yk 8 O S;obtain n|n:=ubS h.q.hp (by decide) (42);exact Zal 13 g lm j U n YO hg;exact ZaC 9 V j YF A n F U S
  exact ZtN 9 A YI I YK N J Q M K D d O j V YE F U;exact Zgf 0 YS YI I A lm N Q j g J K M D d O F U;exact Zag 9 g YF W V YM U;exact Zgf 2 j YB I A lm N J Q M K D d O o C B F;exact Zgf 2 j YB I A lm N J Q M K D d O o C B F;obtain ⟨O,j⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB,YQ⟩|⟨O,j,YF,YB,YQ⟩:=h.ubv high;exact Zgf 9 W j h.pay.floor av P A lm N J Q K D o B M C F;exact ZtN 22 j YB P A W Q o N J K M D d O C B F;exact Zgf 13 W YB A P YS N o uv J Q K M D d O V F;exact Zgf 3 j YB P A lm N J Q M K D d O o C B F
  exact Zgf 3 j YB P A lm N J Q M K D d O o C B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YD|⟨YD,YN⟩|YD:=hb2 F;exact ZtN 14 m YD la A d av N J E y M YA o B f F C;obtain P|P:=ubS h.q.hp (by decide) (89);exact ZtN 4 YD la o P A YN J E y M s YA av un B f F;exact ZtN 5 YD d av A m YN J E YA F M y f o P C V;obtain ⟨P,x⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC,YR⟩|⟨P,x,YG,YC,YR⟩:=h.ubv high;exact Zgf 10 W x h.pay.floor Q YD A lm av o N J un y M YA C F;exact ZtN 23 x YC YD A W Q o N J y M YA d P C B F
  exact Zgf 14 W YC A YD YS N o uv J Q y M YA d P V F;exact Zgf 4 x YC YD A lm N J Q M y YA d P o C B F;exact Zgf 4 x YC YD A lm N J Q M y YA d P o C B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YD|⟨YD,YN,Yo⟩|YD:=hb3 F;exact ZtN 15 m YD la A d av N J E y M cm o B f F C;exact ZtN 6 A m YD W lm av YN E Yo M d s y cm F V C;exact Zgf 7 W h.pay.floor YD av A lm N J Q y o B M s cm C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZtN 17 la m d av A W N J E cm M y YA f V C B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDh (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):qKt z:=by
 have h:=pay ⟨25980537,24959011,-32998681,6234527,19293041,-25527428,-6693677,0,2219801,42682821,637940,2092729,-8718660,1372095,257110,692588,935429⟩ ⟨by decide,by decide,by decide,zXs⟩
 dsimp only [qKt,holds,coords,qPt,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qcR:MixRules62 .aux 512 ⟨70242012,70242012,-71404929,14043463,43700967,-57744290,1269004,0,4000000010,130921719,1277442,22484955,-35933758,10417243,2250064,0,196717⟩ 1677543:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.pay.pos
  have I:=h.cz
  have K:=h.limit
  have N:=h.q.he.1
  have S:=h.pay.pole.1
  have V:=h.q.he.2
  have f:=h.q.hr
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,O,P,kz,YA,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,D,YE,U⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩:=cost
  obtain ⟨s,J,x,n⟩|⟨s,J,x,n,YD⟩:=uqn (mix) B (by decide);obtain ⟨R,Q⟩|⟨R,Q⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩:=h.ucJ;exact Zln 2 kz B P O U G n D I R E C o A;obtain M|M:=ubS h.q.hp (by decide) (0);obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain g|g:=step53 i (0);exact ZmC 25 f B P O re U G n D I m h.bi h.b0 o A;exact Zln 1 U G n D O d C I B hz.hw f S g A;obtain g|g:=step53 i (0);exact ZhJ 26 K YC ya B P O re U G n D I m h.bi h.b0 o A
  exact Zln 1 U G n D O d C I B hz.hw f S g A;exact ZmC 24 d B kz O M U G n D I m o E A;exact Zdw 24 j Q B P O d U G m o n D I E A;exact Zdw 24 j Q B P O d U G m o n D I E A;exact Zdw 24 j Q B P O d U G m o n D I E A;exact ZcR 5 R j m W Q B P U n D d V I E A;exact ZcR 6 R j m W Q B P U n D d V I E A;exact Zln 3 kz B P O re U o G YD D n S E A;obtain ⟨s,J⟩|⟨s,J,x⟩:=uhz (mix) B (by decide);obtain ⟨R,Q⟩|⟨R,Q⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩:=h.ucJ
  exact Zdw 23 Q h.pay.floor D F J I av O B P l f N C A;exact Zdw 22 B rb Q D K O d C J F V I m o A;exact ZcR 7 R m D W J F B P re K E f I C A;exact Zdw 25 P W B D J F K O V I E C m o A;exact ZhJ 25 yn ya W B j P ue O D J F C I m o A;obtain M|M|M|⟨M,YB⟩|M|M|M:=h.zero67;exact yk 8 R M;exact gk 0 Q M;exact ZcR 2 D M J F K B P E I m O N C o A;exact ZcR 1 D YB J F K B P E I O N m C o A;exact ZcR 3 W M D F B P O N J I m o E f A;exact Zdw 26 M D B P O C J F K E I f m o A;exact ZcR 0 M D B P O C J F K E I m o f A
  obtain M|M|M|⟨M,YB⟩|M|M|M:=h.zero67;exact yk 8 R M;exact gk 0 Q M;exact ZcR 2 D M J F K B P E I m O N C o A;exact ZcR 1 D YB J F K B P E I O N m C o A;exact ZcR 4 W M D B P O N J F E I m o f A;exact Zdw 27 M D J F K B P E I O N m C o A;exact ZcR 0 M D B P O C J F K E I m o f A;exact ZmC 26 N rb B P O D x F m S J l C A
  obtain ⟨s,J⟩:=ugc (mix) B (by decide);exact ZmC 27 N rb B P O D J F m S I l C A
  obtain ⟨s,J⟩:=ugT (mix) B (by decide);obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (767);exact Zln 0 N rb B P O D J F m S I l C A;exact ZhJ 24 uv m D h.pay.floor J F B P K d C V I R ya A;obtain ⟨s,J,x⟩|⟨s,J,x⟩|⟨s,J⟩:=uqo (mix) B (by decide);exact Zln 6 uk m D G x F B YA kz d V I E A;exact Zln 5 uk m D G x F B YA kz d V J E A;exact Zln 4 uk m D G J F s YA kz d V I E A
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 Q U hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,s,W,S,n,V,m,o,x,f,j,l,R,g⟩:=h.basics
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.pay.pos
  have J:=h.q.hL
  have P:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨A,D⟩|⟨A,D⟩|⟨A,D,N⟩|⟨A,D,N⟩|⟨A,D⟩:=cost
  obtain ⟨K,I⟩|⟨K,I,O⟩:=ulh (ucN mix hp) A (by decide);obtain M|M:=hf;exact ZpJ 27 D h.pay.floor F V I J U B P m S C M E R Q;exact ZpD 24 h.q.hv.1 D V h.so A M F I J h.b0 P f j E C B R Q;obtain M|M:=hf;exact ZpC 18 W K D h.so S F O J h.b0 P U B M E R Q;exact ZpD 25 h.q.hv.1 D V h.so A M F O J h.b0 P f j E C B R Q
  obtain ⟨K,I,O⟩:=uet (ucN mix hp) A (by decide);exact ZpC 17 W A h.so S D F O J h.b0 P U B gr E R Q;obtain ⟨K,I,O⟩|⟨K,I⟩:=umh (ucN mix hp) A (by decide);exact ZpC 19 W A N h.so S F O I h.b0 P U B gr E R Q;exact ZjA 13 N h.pay.floor V S C I J U B K P hw gr E R Q
  obtain ⟨K,I⟩:=uqh (ucN mix hp) A (by decide);exact ZjA 10 N h.pay.floor V S C I J U B A P hw gr E R Q
  obtain ⟨K,I⟩:=uqi (ucN mix hp) A (by decide);exact ZjA 9 D h.pay.floor V S C I J U B A P hw gr E R Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev V S hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,d,U,n,W,s,o,l,m,j,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.hi
  have J:=h.cz
  have O:=h.q.hv.1
  have P:=h.so
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step V
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;obtain K|K:=ubS h.q.hp (by decide) (268);exact ZpF 27 S P hs F K wx1 A hL wx3 Q J W wx0 C O m j V D;obtain N|N:=step53 k (179);exact ZpD 16 P wx0 F W U hk K S wx1 A hL wx3 J I Q N O D
  exact ZqE 1 wx1 F wx0 A W U C wx3 hL J N I K S B E D;exact ZjA 1 P n hk U wx1 A wx3 hL Q J S B F wx0 E V D;obtain F|F:=nu;exact ZqD 0 O hs P F W wx3 A wx7 wx1 Q wx0 J m j E C V B D;exact ZjA 2 P n hk U wx3 A wx7 wx1 Q J S B F wx0 E V D;obtain F|F:=nu;exact ZqD 1 O hs P F W wx3 A wx7 wx1 Q wx0 J m j E C V B D;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (256);obtain N|N:=step53 k (85);exact ZjA 3 P d U hk F S wx3 A wx7 wx1 J Q wx0 N O V D;exact ZjA 8 n U wx3 S B A hk wx7 wx1 J N F wx0 V E D
  exact ZpD 23 n hk h.pay.floor P U wx3 wx7 wx1 h.limit S E Q J K j B I D;obtain F|F:=nu;exact ZqE 3 wx2 A wx5 lmu F hs W rv o U h.q.hK J C I E B D;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZpC 16 wx2 S B A hk wx5 wx0 J s o h.q.hr C I E D;exact ZpD 15 P s hk U wx2 A wx0 wx5 Q J S B h.limit K j I E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-2048+2*U67<=yW:=Zaf 2 y2 ur67;obtain f|f:=nu;exact ZpF 26 y71 A w71 lmu P Q f hs J o W S C m j E B x I;exact ZpJ 26 y71 S B A hk w71 lmu f o h.q.hr h.q.hK J C E x I
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hv.1
  have E:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hi
  have K:=h.cz
  have N:=h.pay.pos
  have Q:=h.pay.pole.1
  have m:=h.b0
  have o:=high.w2
  have YC:=h.so
  have YE:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,auxSpec] at extra;obtain ⟨B,M,P,YD⟩|⟨B,M,P⟩|⟨B,M,P⟩|⟨B,M⟩|⟨B,M,P,YD⟩|⟨B,M,P⟩|⟨B,M,P,_⟩|⟨B,M⟩:=one
  obtain ⟨l,U,S,YH⟩:=wcn (extra) B (by decide);exact Zaa 10 D YE B A YC h.q.hv.2 hw m hg
  obtain ⟨l,U,S⟩:=wco (extra) B (by decide);exact Zaa 17 D YE B A YC h.q.hv.2 hw m hg
  obtain ⟨l,U,S⟩:=uqj (extra) B (by decide);exact ZjA 0 YC B av la A hw n P N M S K Q m hg D E
  obtain ⟨l,U⟩:=uqk (extra) B (by decide);exact ZpD 26 D av la B A M yn ya N U I J K m Q hg C E
  obtain ⟨l,U,S,YH⟩:=uql (extra) B (by decide);exact ZpD 27 D av la B A YD yn ya N YH M J K m Q hg C E
  obtain ⟨l,U,S⟩:=uqm (extra) B (by decide);obtain R|R:=ubS h.q.hp (by decide) (179);obtain O|O:=step53 i (0);obtain f|f:=step53 e (0);exact Zan 5 D YC B m A YE O hg R f;exact ZqE 0 D av la B A P yn ya N S I h.bi K Q hg m f E;obtain f|f:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 B YC m A f h.q.hv.2 YE D hg;exact ZjA 7 av B A YC x P N S I m K F f n D O E;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZpD 22 av x P N I S B K A f ay n R C F J E;obtain YF|YF:=step53 k (333);exact ZaH 8 D YC B n A R m O ay F YF;exact ZpD 21 av x P N A f ya I S K YF R n C F J E;exact ZqE 4 um B x YC A P N S I K m hg n J O ya C E
  obtain ⟨l,U,S,_⟩:=uiO (extra) B (by decide);obtain ⟨R,W⟩|⟨R,W,YB,s⟩|⟨R,W,YB,s⟩|⟨R,W,YB,s,YI⟩|⟨R,W,YB,s,YI⟩:=h.ubv high;exact ZpD 19 W h.pay.floor P S M av B A d yn ya K n C J F E;obtain O|O:=ubS h.q.hp (by decide) (170);exact ZpD 20 n R x s B o A O P S M F K yn ya D E;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqE 5 R x P s S M K B A f ay n O C J F E;exact ZpD 14 A R YB x s B W n P M S K f ya F J E;obtain O|O:=ubS h.q.hp (by decide) (170);exact ZaB 17 h.q.he.2 A o W d O YE hg
  exact ZjA 4 n high.w5 R s d B o W x P M S K J F E;exact ZjA 14 R W x s B A d P M S K n D F C E;exact ZjA 14 R W x s B A d P M S K n D F C E
  obtain ⟨l,U⟩:=ued (extra) B (by decide);obtain ⟨R,W⟩|R:=se F B;simp only at W;obtain ⟨O,V⟩|⟨O,V,g,j⟩|⟨O,V,g,j⟩|⟨O,V,g,j,YG⟩|⟨O,V,g,j,YG⟩:=h.ubv high;exact ZpD 18 V h.pay.floor W U I av B A d yn ya K n C J F E;exact ZpD 12 A O x j B o yn ya W I U K J C D F E;exact ZjA 5 n high.w5 O j d B o V x W I U K J F E;exact ZjA 15 O V x j B A d W I U K n D F C E;exact ZjA 15 O V x j B A d W I U K n D F C E;obtain ⟨O,V⟩|⟨O,V,g,j⟩|⟨O,V,g,j⟩|⟨O,V,g,j,YG⟩|⟨O,V,g,j,YG⟩:=h.ubv high
  exact ZpD 17 V h.pay.floor M U I av R A d yn ya K n C J F E;exact ZpD 13 A O x j R o yn ya M I U K J C D F E;exact ZjA 6 n high.w5 O j d R o V x M I U K J F E;exact ZjA 16 O V x j R A d M I U K n D F C E;exact ZjA 16 O V x j R A d M I U K n D F C E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZjA 11 y N y2 I la A d m K av un Q n C J YA F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZjA 12 y N y2 I la A d m K av un Q n C J cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZqE 2 y N I y2 la A d av yn ya F K m Q n C J YA
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vr7 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):jIm z:=by
 have h:=pay ⟨70242012,70242012,-71404929,14043463,43700967,-57744290,1269004,0,4000000010,130921719,1277442,22484955,-35933758,10417243,2250064,0,196717⟩ (1677543) ⟨by decide,by decide,by decide,qcR⟩
 dsimp only [jIm,holds,coords,jr3,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYZ:Rules53 .p 1024 ⟨25343176,25343176,-31950963,6215197,19611438,-25826495,-6405876,0,4000000010,85287065,643378,1378999,-9135456,68922,325001,658081,976888⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.q.hX
  have G:=h.q.he.1
  have I:=h.cz
  have J:=h.q.hv.2
  have K:=h.limit
  have M:=h.pay.pos
  have P:=h.q.hi
  have W:=h.q.hr
  have YA:=h.q.he.2
  have YB:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,U,Q,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,R,j⟩|⟨C,D,R,j,YF⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D,R⟩|⟨C,D⟩:=cost
  obtain N|⟨N,YD,YO,YN,YM,YL⟩:=h.vCases;obtain ⟨O,S⟩|⟨O,S⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩:=h.ucJ;exact Zra 11 h.q.hs C Q U I D M R j O P un B A;exact Zra 12 h.q.hs C Q re I D M R j n N O P A;exact ZkF 14 m S C Q I D M R j n N O YA P A;exact ZkF 14 m S C Q I D M R j n N O YA P A;exact ZkF 14 m S C Q I D M R j n N O YA P A;exact ZkF 15 m f S C Q x M I D R j n O B A;exact ZkF 16 m f S C Q x I M D R j n O B A;exact Zra 10 I D M R j YB C U un x kz P N A
  exact Zra 9 h.b0 h.so C Q U j D M R YF YB P un B A;obtain N|⟨N,YD⟩:=h.cash67;obtain O|⟨O,S⟩|O:=h.noGPay;exact Zae 11 G C O az h.so hz.hw h.b0 J B;exact yk 8 N O;obtain ⟨l,d⟩|⟨l,d⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩:=h.ucJ;exact yk 8 N l;exact ZkF 11 C O d I E F K U x uv P n D un A;obtain V|V|V|V|⟨V,YE⟩|V|V|V:=h.ucM;exact yk 8 N V;exact gk 0 d V;exact ZkF 27 I E s Q G F D C g n N B V W A;exact ZkF 23 I E V K C Q W F D n N J G B A;exact ZkF 18 Q V C hz.hw K U I E F D n J B un A
  exact ZkF 17 Q V C g hz.hw U J I E F G D n N A;exact ZbA 2 I V E F D K C n N Q W x G B A;exact ZkF 21 V I E F K D C n N Q W x G B A;exact ZbA 0 I E s F C Q K x U YA D n B un A;exact ZkF 26 I E s F D C g Q W n N x G B A;obtain V|⟨V,YE,YK,YJ,YI,YH⟩:=h.vCases;obtain o|o|o|⟨o,YG⟩|o|o|o:=h.zero67;exact yk 8 N o;exact gk 0 d o;exact ZkF 25 I E o K C Q W F D n N J G B A;exact ZkF 24 I E YG F D C Q G K W n N J B A;exact ZbA 10 s o I E F D C n N Q G J W B A;exact ZbA 3 I o E F D K C Q G n N J W B A
  exact ZkF 22 o I E F K D C n N Q G J W B A;exact ZbA 5 O s C I E F YB D P U G YE un V A;exact ZbA 7 O s C I E F K U x uv D n un P A;exact ZkF 19 Q YD h.pay.floor av U C hz.hw re x I E F D B A;exact ZbA 9 rb D E F h.pay.floor av R C hz.hw U x J B un A;obtain N|⟨N,YD⟩|N:=h.noGPay;exact Zaq 12 G C N az h.so hz.hw h.b0 J B;obtain O|⟨O,S⟩:=h.cash67;exact yk 6 N O;exact ZoU 19 I S h.pay.floor U C Q W E F D yn ya J G B A;obtain ⟨O,S⟩|⟨O,S⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩:=h.ucJ
  exact ZkF 13 av S N az U C Q I E F D G J B A;exact ZbA 4 C N S I E F K U x uv P n D un A;exact ZkF 12 U f K C Q hz.hw I E F D n O J B A;exact ZbA 1 I E f F C Q K x U YA D n B un A;exact ZkF 20 Q f C m hz.hw U x I E F D n O B A;exact ZbA 6 N f C I E F K U x uv n D un P A;exact ZbA 8 N f C I E F K U x uv D n un P A;exact Zra 7 uv n C uk YC kz x I E M D R P A;exact Zra 8 uv n C uk YC kz x D E F M R P A;obtain N|N:=ubS h.q.hp (by decide) (255);exact Zai 11 B C YC x N;exact Zra 6 uv D C n uk kz x N I E F M P A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M Q hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,o,S,R,m,U,j,n,s,W,f,g,N,d⟩:=h.basics
  have B:=h.q.he.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have K:=h.pay.pole.1
  have O:=h.q.hL
  have P:=h.cz
  have V:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩:=ucN cost hp
  obtain D|D:=hf;exact Zrb 8 P O I C A R h.so V j S D Q F B N M;exact ZtC 5 E A h.so D P O I C K F U h.q.hv.1 W f V B N M;obtain D|D:=hf;exact Zrb 10 A h.so P O I C R J V Q D F S B N M;exact ZtC 6 A h.so D P O I C K J F U h.q.hv.1 W f V B N M;obtain D|D:=hf;exact Zrb 6 E h.so P A I C R J V Q D F S B N M;exact ZkH 2 E U ef D P A I C J K V Q gr F B N M;exact ZkH 19 P O I h.pay.floor U A R E S hw gr Q B F N M
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U V hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,n,m,l,W,d,o,g,f,j,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.cz
  have P:=h.so
  have Q:=h.b0
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,N,R⟩|⟨F,J,N,R⟩|⟨F,J,N⟩:=eqn;obtain E|E:=nu;exact ZoX 20 E P hs O hL A hX B J D W S Q F f j U C I;exact ZkH 22 O hL A hX m P hs J Q E V D n F C U I;obtain E|E:=nu;exact ZoX 21 E P hs O J A N B R D W S Q F f j U C I;exact ZkH 23 O J A N m P hs R Q E V D n F C U I;obtain E|E:=nu;exact ZoX 22 E P hs O J A N B R D W S Q F f j U C I;exact ZkH 24 O J A N m P hs R Q E V D n F C U I;obtain E|E:=nu
  exact ZtC 4 o lmu xmu E W d h.q.hs hs rv O A B K N D C I;exact Zrb 9 O F A J B P hs N Q g x V D K C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZoX 23 F P hs O lmu y xmu hX A B D W S Q f j C s K;exact ZkH 25 O lmu A xmu B P hs y F o rv V D Q C s K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have C:=h.q.hc
  have D:=h.q.hv.1
  have I:=h.q.hX
  have K:=h.pay.pos
  have M:=h.q.hL
  have N:=h.cz
  have O:=h.q.hi
  have S:=high.w2
  have U:=h.pay.pole.1
  have m:=h.b0
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain P|⟨P,YA⟩|⟨P,YA⟩|⟨P,YA⟩:=h.bucket hg
  specialize one P;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,E,R,s⟩|⟨F,E,R⟩|⟨F,E,R⟩|⟨F,E⟩|⟨F,E,R,s⟩|⟨F,E,R⟩|⟨F,E,R,_⟩|⟨F,E⟩:=one;exact Zaa 11 D h.q.ha F A o h.q.hv.2 hw m hg;exact Zaa 18 D h.q.ha F A o h.q.hv.2 hw m hg;exact ZkH 16 la av n o A F hw N E I K U R m hg D C;exact ZkH 15 o F la A av N M I K U E n D hg m B C;obtain f|f:=ubS h.q.hp (by decide) (409);exact ZkH 5 F la n A f N E K R s U m av un hg D C;obtain J|⟨J,Q⟩:=h.cash67;obtain ⟨W,d⟩|W|⟨W,d,YD,YG⟩|⟨W,d,YD,YG⟩:=h.ueM high
  exact yk 8 J W;exact ZkH 21 N E K R s F x J A W n f B O P C;exact ZkH 3 F o A N E K R n s O x J m hg d B C;exact ZkH 8 A h.pay.floor YD F o N E R s x J n h.q.he.2 m D hg C;obtain W|⟨W,d,YD,YG,YJ⟩:=h.uCases;exact Zrb 7 F o N E K R s J m P n f W O B C;exact ZkH 4 F o A N E K R s J O uv D m hg YD B C;obtain f|f:=ubS h.q.hp (by decide) (358);exact ZkH 7 F la n A f N M K E R U m av un hg D C;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtC 1 N M K E x R F av A J ay n P f B O C
  obtain W|⟨W,d⟩:=h.cash67;exact Zmh 26 F o A N M K E n R O x W m J ya hg B C;obtain g|⟨g,YC,YF,YE,YQ⟩:=h.uCases;exact Zmh 27 F o A N M K E n R W O m J ya hg g B C;exact ZkH 6 F o A N M K E R W O uv D m hg YF B C;obtain f|⟨f,YB,YT,YS,YL,YK⟩:=h.vCases;obtain ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩:=h.ubv high;exact ZoE 1 S Q h.pay.floor av F A lm N E I R n D P B C;exact ZkH 17 Q V F A S N n E I R x J D P B C;exact ZtC 2 N V F A lm yn ya E I R x J Q O P f C
  exact ZkH 26 Q V F A lm N E I R x J n D B P C;exact ZkH 26 Q V F A lm N E I R x J n D B P C;obtain ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩:=h.ubv high;exact yk 8 YL J;exact ZkH 11 A V F S N E I U R YB YK P n O f C;exact Zag 9 h.q.he.2 j S O YB f;exact Zad 0 n S Q YB f;exact Zad 0 n S Q YB f;obtain ⟨f,YB⟩|f:=se P F;simp only at YB;obtain ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩:=h.ubv high;obtain W|⟨W,d⟩:=h.cash67;exact yk 6 J W;exact ZoE 3 S d h.pay.floor av F A lm N M I E n O P B C
  obtain W|W:=ubS h.q.hp (by decide) (341);exact ZtC 0 A V F S n W N M I E hg x yn ya J D C;obtain ⟨g,YC⟩|g|⟨g,YC,YF,YE⟩|⟨g,YC,YF,YE⟩:=h.ueM high;exact yk 8 J g;exact ZkH 20 N M V I E x F J n A g O P W B C;obtain YH|⟨YH,YI,YP,YO,YN,YM⟩:=h.vCases;exact ZkH 10 A YE F Q N M I E x J O YC B P YH C;exact yk 5 YC YI;exact ZkH 9 A YF YE F Q W n N M I E x J P O C;obtain W|⟨W,d,YD,YG,YJ,YR⟩:=h.vCases;exact ZtC 3 N V F A lm yn ya M I E x J Q O P W C;exact Zag 9 h.q.he.2 j S O d W
  exact ZkH 27 Q V F A lm N M I E x J n D B P C;exact ZkH 27 Q V F A lm N M I E x J n D B P C;obtain ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩:=h.ubv high;exact ZtC 7 S Q h.pay.floor av f n lm A N M I yn ya E P B C;exact ZkH 18 Q V f A S N n M I E x J D P B C;exact ZoE 2 S Q V A f high.w5 n N M I E x J O P C;exact ZoE 0 Q V f A lm N M I E x J n D B P C;exact ZoE 0 Q V f A lm N M I E x J n D B P C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZkH 12 lm o av A S N M I K U y m O D B YA P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZkH 13 lm o av A S N M I K U y m O D B cm P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZkH 14 lm o av A S N M I K cm U y m O D B YA
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTa (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):xD8 z:=by
 have h:=pay ⟨25343176,25343176,-31950963,6215197,19611438,-25826495,-6405876,0,4000000010,85287065,643378,1378999,-9135456,68922,325001,658081,976888⟩ ⟨by decide,by decide,by decide,zYZ⟩
 dsimp only [xD8,holds,coords,xBy,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zRd:MixRules62 .psi 512 ⟨172973992,155528756,-245700226,53919168,68931069,-122850098,-33307062,0,4698454,245700256,0,17811973,-36674432,239586,3641162,17992,2450658⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,um,f,uv,av,uk,ur,g,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have D:=h.q.he.1
  have F:=h.q.hL
  have G:=h.q.hX
  have I:=h.cz
  have J:=h.bi
  have P:=h.q.hr
  have m:=h.pay.pole.1
  have o:=h.q.he.2
  have YA:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,O,N,kz,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,E,U,S⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩:=cost
  obtain ⟨n,j,d,YB⟩|⟨n,j,d,YB,YG⟩:=uqn (mix) C (by decide);obtain Q|⟨Q,l,YF,YE,YD,YC⟩:=h.vCases;obtain ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩:=h.ucJ;exact Zcx 13 O x Q N C U I E S B J K W A;obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcx 27 h.q.hs C N g U I S B E J f A W Q;exact ZbD 18 YA s ya C N g U I E S B J A f W Q;exact ZbY 16 C K f M R N U I E S B J o A Q;exact ZbY 16 C K f M R N U I E S B J o A Q;exact ZbY 16 C K f M R N U I E S B J o A Q
  exact ZbY 16 C K f M R N U I E S B J o A Q;exact ZbY 16 C K f M R N U I E S B J o A Q;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcx 26 U I E S B J m C O W ez kz Q A;exact Zac 3 ya K l;exact Zcx 17 g O kz N C U YB E S B J m W A;obtain ⟨n,j⟩|⟨n,j,d⟩:=uhz (mix) C (by decide);obtain Q|⟨Q,l⟩|Q:=h.noGPay;exact Zae 10 D C Q az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zcx 20 D P C N O G I F E B J Q W A;obtain ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩:=h.ucJ
  exact Zcx 20 D P C N O G I F E B J K W A;exact ZbY 17 C M G I F E B J f YA O ez uv A W;obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcx 21 D P C N O G I F E B J f A W;exact ZbD 17 D YA s ya C N O G I F E B J f A W;exact Zcx 21 D P C N O G I F E B J f A W;exact Zcx 21 D P C N O G I F E B J f A W;exact Zcx 18 D g C N O G I F E B J f A W;exact Zcx 18 D g C N O G I F E B J f A W;exact Zcx 22 D P C N O G j F E B J m W A
  obtain ⟨n,j⟩:=ugc (mix) C (by decide);obtain Q|⟨Q,l⟩|Q:=h.noGPay;exact Zae 15 D C Q az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zcx 23 D P C N O G I F E B J Q W A;obtain ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩:=h.ucJ;exact Zcx 23 D P C N O G I F E B J K W A;exact ZbY 18 C M G I F E B J f YA O ez uv A W;exact Zcx 24 D P C N O G I F E B J f A W;exact Zcx 24 D P C N O G I F E B J f A W;exact Zcx 24 D P C N O G I F E B J f A W;exact Zcx 19 D g C N O G I F E B J f A W
  exact Zcx 19 D g C N O G I F E B J f A W
  obtain ⟨n,j⟩:=ugT (mix) C (by decide);exact Zcx 25 D P C N O G I F E B J m W A;obtain ⟨n,j,d⟩|⟨n,j,d⟩|⟨n,j⟩:=uqo (mix) C (by decide);exact Zcx 14 h.so uk f E C x kz ez j I F B h.b0 A;exact Zcx 15 h.so uk f E C x kz ez G j F B h.b0 A;exact Zcx 16 h.so uk f E n x kz ez G I F B h.b0 A
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,o,W,U,j,s,g,l,x,d,ay,Q,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have M:=h.q.hv.2
  have N:=h.cz
  have S:=h.so
  have m:=h.b0
  have n:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩:=cost
  obtain ⟨J,K⟩|⟨J,K,V⟩:=ulh (ucN mix hp) B (by decide);obtain I|I:=hf;exact Ztj 10 E N F C S Q h.bi A s f I R P M D;exact ZlX 22 B C S I E N F Q m A j R P n D f;obtain I|I:=hf;exact Ztj 8 U J C S W E N F P M Q m I R D;exact ZlX 22 B C S I E N F Q m A j R P n D f
  obtain ⟨J,K,V⟩:=uet (ucN mix hp) B (by decide);obtain I|I:=hf;exact Ztj 5 B S E N F P U W A C Q m I R D;exact ZlX 14 B S I E N C F Q m A j R P n D f;obtain ⟨J,K,V⟩|⟨J,K⟩:=umh (ucN mix hp) B (by decide);exact Ztj 15 o B O S W E N K Q P her m gr R D;exact Ztj 9 U W E N F O Q gr J hw her h.bi P M D
  obtain ⟨J,K⟩:=uqh (ucN mix hp) B (by decide);exact Ztj 11 E N F Q B gr hw her O h.bi A U P M D
  obtain ⟨J,K⟩:=uqi (ucN mix hp) B (by decide);exact Ztj 12 E N F Q B gr hw her C h.bi A U P M D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev O N hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,m,x,U,j,P,d,s,n,f,W,ay,o,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.he.1
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step O
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;obtain Q|Q:=ubS h.q.hp (by decide) (268);exact Zpl 5 N I hs C Q hX J hL wx1 D K P A wx0 h.q.hv.1 f W O;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Ztk 26 wx0 C P U hX J I hs hL wx1 D K Q N F E B;exact Zpl 6 P hs U C I hX J hL wx1 D K wx0 N F V W O B;exact ZlX 19 hX J I hs N j U A hL wx1 D K C wx0 O B;obtain C|C:=nu;exact Zpl 7 C hs I wx2 J wx3 D wx1 K P wx0 A f W O N F B;exact ZlX 20 wx2 J I hs N j U A wx1 wx3 D K C wx0 O B;obtain C|C:=nu;exact Zpl 8 C hs I wx2 J wx3 D wx1 K P wx0 A f W O N F B;exact ZlX 21 wx2 J I hs N j U A wx1 wx3 D K C wx0 O B;obtain C|C:=nu;exact Ztk 18 hk xmu lmu C I J wx2 D P m E K N F A h.q.hr B
  exact Ztj 13 wx1 J I hs wx0 wx2 D N n K s A h.q.hr E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67;obtain S|S:=nu;exact Ztk 24 S hk I hX J y71 lmu hL o K A P N E F B m;exact ZlX 23 h.q.hs xmu I hs y71 lmu S n N J K m o A E B
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=high.eq
  have D:=h.q.hc
  have F:=h.q.hX
  have J:=h.q.hi
  have M:=h.cz
  have N:=h.q.hv.1
  have O:=h.q.he.1
  have P:=h.pay.pole.1
  have Q:=h.q.hL
  have S:=high.w2
  have U:=h.so
  have V:=h.b0
  have j:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,s⟩|⟨E,s⟩|⟨E,s⟩:=h.bucket g
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,psiSpec] at extra;obtain ⟨A,C,I,YC⟩|⟨A,C,I⟩|⟨A,C,I⟩|⟨A,C⟩|⟨A,C,I,YC⟩|⟨A,C,I⟩|⟨A,C,I,_⟩|⟨A,C⟩:=one
  obtain ⟨o,n,YB,YI⟩:=wcn (extra) A (by decide);exact Zaa 10 N h.q.ha A B U h.q.hv.2 hw V g
  obtain ⟨o,n,YB⟩:=wco (extra) A (by decide);exact Zaa 17 N h.q.ha A B U h.q.hv.2 hw V g
  obtain ⟨o,n,YB⟩:=uqj (extra) A (by decide);exact Ztk 21 B f U A hw F M C I D l P yn ya V g N
  obtain ⟨o,n⟩:=uqk (extra) A (by decide);obtain K|K:=ubS h.q.hp (by decide) (382);exact Ztk 16 A U B F M C D Q l V P yn ya g f O J;exact Ztj 6 uv A x U f K hw F M Q C D E V N
  obtain ⟨o,n,YB,YI⟩:=uql (extra) A (by decide);exact Ztk 17 A U B I M YC D C l V P yn ya g f O J
  obtain ⟨o,n,YB⟩:=uqm (extra) A (by decide);obtain K|K:=ubS h.q.hp (by decide) (179);obtain R|R:=step53 e (0);exact Zam 18 N A U f V B h.q.ha g K R;obtain d|⟨d,YG,YP,YF,YO,YN⟩:=h.vCases;obtain YA|YA:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 A U V B YA h.q.hv.2 h.q.ha N g;exact ZlX 16 U l x la A B C M Q I D K g V d R;exact Zal 3 h.q.he.2 A YF B K YG g;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztk 23 l x C M I D Q j A B f K O R ay E J;obtain d|d:=step53 k (333)
  exact Ztj 7 uv A x U K f C M Q I D E V d N;obtain YA|⟨YA,YE,YM,YL,YK,YJ⟩:=h.vCases;exact Ztk 22 l B x A C M E I D Q j R ya O J d YA;exact Zac 3 ya R YE
  obtain ⟨o,n,YB,_⟩:=uiO (extra) A (by decide);obtain ⟨K,W⟩|⟨K,W,m,YD⟩|⟨K,W,m,YD⟩|⟨K,W,m,YD,YH⟩|⟨K,W,m,YD,YH⟩:=h.ubv high;exact ZlX 24 S A B lm l uv f F M C I D j K E J;obtain R|R:=ubS h.q.hp (by decide) (170);exact Ztk 25 K m x j A S B R F M I D C g yn ya N;exact ZlX 25 K W m x A B R f F M C I D j E J;exact Ztj 14 high.w5 K W x A S f F M C I D j E J;obtain R|R:=ubS h.q.hp (by decide) (171);exact ZlX 26 K W x A j B lm R f F M C I D g N;exact Ztj 16 K m x A high.w5 R f F M C I D j E J
  exact ZlX 27 K W m x A B lm f F M C I D j E J
  obtain ⟨o,n⟩:=ued (extra) A (by decide);obtain ⟨K,W⟩|K:=se E A;simp only at W;exact ZlX 17 l lm x A B S F M W D Q j f O E J;exact ZlX 18 l lm x K B S F M C D Q j f O E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Ztk 19 B U S F M Q y l yn ya s E V P f O J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Ztk 20 B U S F M Q y l yn ya cm E V P f O J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZlX 15 B U S F M E Q y s V P l un f O J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Voq (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):jqP z:=by
 have h:=pay ⟨172973992,155528756,-245700226,53919168,68931069,-122850098,-33307062,0,4698454,245700256,0,17811973,-36674432,239586,3641162,17992,2450658⟩ (0) ⟨by decide,by decide,by decide,zRd⟩
 dsimp only [jqP,holds,coords,jx5,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zYs:JRulesB72 .e .psi 1024 ⟨4000000500,4000000500,-3999999980,821227626,2634830219,-3456057705,-605980863,0,228221134,-152799993,68892215,1014424647,-1449374779,1177359,138458502,0,78857056⟩ 0 46494150:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hL
  have G:=h.q.hi
  have I:=h.limit
  have J:=h.cz
  have M:=h.q.he.1
  have P:=h.q.hr
  have R:=h.q.he.2
  have S:=h.pay.pos
  have j:=h.q.hv.2
  have YE:=h.so
  have YF:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,f,N,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,F,YI,s⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  ·have W:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,o,YD,YG⟩|⟨g,o,YD,YG,YJ⟩:=uqn (mix) D (by decide)
   ·obtain V|V:=ubS h.q.hp (by decide) (3)
    ·obtain ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩:=h.ucJ
     ·exact ZpG 10 YF YE D N f ue J W S s C F x O A G
     ·obtain K|⟨K,YA⟩:=h.neg hz
      ·exact ZpG 13 h.q.hs D N f J W S s C F n A G B x
      ·exact ZpG 11 M D f J W S s C F n A K G B x
     ·exact ZcO 13 O m n Q D N J W S s C F l R A G
     ·exact ZcO 13 O m n Q D N J W S s C F l R A G
     ·exact ZcO 13 O m n Q D N J W S s C F l R A G
     ·exact ZcO 14 O m n U Q D N J W s C B F G A R
     ·exact ZcO 15 O m n U Q D N J W G s C F R B A
    ·exact ZpG 8 uv D YE n J W S s C F YF V l A j G
   ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
    ·exact ZpG 9 YC f D N re YG W S s C F B h.pay.pole.1 A G
    ·exact ZgS 11 f n YG W S s C F D N l R I V ya A G
  ·have W:-2048<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,o⟩|⟨g,o,YD⟩:=uhz (mix) D (by decide)
   ·obtain V|⟨V,YB⟩|V:=h.noGPay
    ·exact Zae 11 M D V az YE hz.hw YF j B
    ·exact Zpc 17 j N YB h.pay.floor az f l D hz.hw re J F W E C A
    ·obtain ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩:=h.ucJ
     ·exact Zpc 20 j N Q V az f D l hz.hw re J W F C E A
     ·exact Zpc 14 D V Q J F W E C I f l R G n A x
     ·exact ZcO 3 J W U I D N G F C E f M n A x B
     ·obtain K|K|K|⟨K,YA⟩|K|K|K:=h.zero67
      ·exact yk 8 O K
      ·exact gk 0 Q K
      ·exact ZcO 16 O n J W K I D N G F C E P A M B
      ·exact ZcO 2 J W YA I D N G F C E f M n A B x
      ·exact Zpc 23 N U K D f hz.hw J W F C E G B n A x
      ·exact ZcO 5 J K F W E I D N G C f M n A x B
      ·exact ZcO 6 J K F W E I D N G C f M n A x B
     ·exact Zpc 24 P U m D N ue f J W F C E n A x B
     ·obtain K|K:=step53 p (6676)
      ·obtain d|d|d|⟨d,YH⟩|d|d|d:=h.zero67
       ·exact yk 8 O d
       ·exact gk 0 Q d
       ·exact ZcO 16 O n J W d I D N G F C E P A M B
       ·exact ZcO 1 J W YH I D N ue n x F C E B re P A
       ·exact ZcO 22 O U d n J W F E D N hz.hw G C B P A
       ·exact ZcO 4 J d F W E I D N ue re n x C B P A
       ·exact ZcO 18 O n J d D N hz.hw F W E I G C B P A
      ·exact ZpG 14 hz.hw D N f J W F K C E n A G B x
     ·obtain K|K|K|⟨K,YA⟩|K|K|K:=h.zero67
      ·exact yk 8 O K
      ·exact gk 0 Q K
      ·exact ZcO 16 O n J W K I D N G F C E P A M B
      ·exact ZcO 1 J W YA I D N ue n x F C E B re P A
      ·exact ZcO 24 O U K n J W D N hz.hw G F C E B A P
      ·exact ZcO 4 J K F W E I D N ue re n x C B P A
      ·exact ZcO 17 O n J K D N M F W E I G C B P A
   ·obtain V|⟨V,YB⟩|V:=h.noGPay
    ·exact Zae 11 M D V az YE hz.hw YF j B
    ·exact Zpc 18 j N YB h.pay.floor az f l D hz.hw re o F W E C A
    ·obtain ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩:=h.ucJ
     ·exact Zpc 21 j N Q V az f D l hz.hw re o W F C E A
     ·exact Zpc 15 D V Q o F W E C I f l R G n A x
     ·exact ZcO 9 o W U I D N G F C E f M n A x B
     ·exact ZcO 10 o W U F C E I D N f R G n A B x
     ·exact Zpc 25 P U m D N ue f o W F C E n A x B
     ·obtain K|K|K|⟨K,YA⟩|K|K|K:=h.zero67
      ·exact yk 8 O K
      ·exact gk 0 Q K
      ·exact ZcO 19 O n o W K I D N G F C E P A M B
      ·exact ZcO 8 o W YA I D N ue n x F C E B re P A
      ·exact ZcO 23 O U K n o W F E D N hz.hw G C B P A
      ·exact ZcO 11 o K F W E I D N ue re n x C B P A
      ·exact ZcO 21 O n o K D N hz.hw F W E I G C B P A
     ·obtain K|K|K|⟨K,YA⟩|K|K|K:=h.zero67
      ·exact yk 8 O K
      ·exact gk 0 Q K
      ·exact ZcO 19 O n o W K I D N G F C E P A M B
      ·exact ZcO 8 o W YA I D N ue n x F C E B re P A
      ·exact ZcO 25 O U K n o W D N hz.hw G F C E B A P
      ·exact ZcO 11 o K F W E I D N ue re n x C B P A
      ·exact ZcO 20 O n o K D N M F W E I G C B P A
  ·have W:-4096<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,o⟩:=ugc (mix) D (by decide)
   obtain V|⟨V,YB⟩|V:=h.noGPay
   ·exact Zae 16 M D V az YE hz.hw YF j B
   ·exact Zpc 19 j N YB h.pay.floor az f l D hz.hw re J F W E C A
   ·obtain ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩:=h.ucJ
    ·exact Zpc 22 j N Q V az f D l hz.hw re J W F C E A
    ·exact Zpc 16 D V Q J F W E C I f l R G n A x
    ·exact Zpc 27 J W U I D N G F C E f M n A x B
    ·exact ZcO 0 J W U F C E I D N f R G n A B x
    ·exact Zpc 26 P U m D N ue f J W F C E n A x B
    ·exact ZcO 12 V U D J F W E C I f l R n A G x
    ·exact ZcO 7 J U D N W F C E I f l R n A G x
  ·have W:-4096<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,o⟩:=ugT (mix) D (by decide)
   exact ZpG 12 M rb D N f J n um F W E C A j B
  ·have W:-4096<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨g,o,YD⟩|⟨g,o,YD⟩|⟨g,o⟩:=uqo (mix) D (by decide)
   ·obtain V|V:=ubS h.q.hp (by decide) (127)
    ·exact Zad 26 B D YC l V
    ·exact ZpG 5 YE uv n F g kz l V J S W E YF C A G
   ·obtain V|V:=ubS h.q.hp (by decide) (127)
    ·exact Zad 26 B D YC l V
    ·exact ZpG 6 YE uv n F g kz l V o S W E YF C A G
   ·exact ZpG 7 YE uk n F g YC J S W E C YF l R A G
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,n,uk,ur,ue,d,g,ay,j,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have D:=h.pay.pos
  have E:=h.q.hi
  have F:=h.pay.pole.1
  have I:=h.q.hL
  have K:=h.q.hv.2
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-4096<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,J⟩|⟨C,J⟩|⟨C,J,V⟩|⟨C,J,V⟩|⟨C,J⟩:=cost
  obtain ⟨Q,U⟩|⟨Q,U,l⟩:=ulh (ucN mix hp) C (by decide);obtain M|M:=hf;exact Zjz 16 lf h.pay.floor J N n R I j f uv A M K h.q.hK E m B;exact Zof 14 C J O M N D R I j E n h.q.hv.1 P F d g A m B;obtain M|M:=hf;exact Zlz 17 uv Q J O f N R D I j P A K B M E m;obtain W|W:=ubS h.q.hp (by decide) (613);exact Zar 25 B C O P M W K h.q.ha h.q.hv.1 m;exact Zjz 24 Q J O n M N D R I j m P F un W A E B
  obtain ⟨Q,U,l⟩:=uet (ucN mix hp) C (by decide);obtain M|M:=hf;exact Zlz 16 uv C O f N R D J I j P A K B M E m;obtain W|W:=h.far1 m more C;obtain x|x:=ubS h.q.hp (by decide) (562);exact Zah 5 B C O P M x K h.q.ha h.q.hv.1 m;obtain o|⟨o,YB,YE,YD,YC,YA⟩:=h.vCases;obtain S|⟨S,s⟩|⟨S,s⟩|⟨S,s⟩:=h.bucket m;exact Zjz 17 n C M O f N R D J h.q.hc I P A x B S E o;exact Zof 9 n C f O M N D R I J o s E P A d g S B;exact Zof 11 n C f O M N D R I J o j E P A d g S B
  exact Zof 10 n C f O M N D R I J o s E P A d g S B;exact Zjz 7 C O M N R K D J I j E P F YB A m YA B;exact Zof 7 C O M N R D n J I f F j E P d g A W B;obtain ⟨Q,U,l⟩|⟨Q,U⟩:=umh (ucN mix hp) C (by decide);exact Zlz 18 uv C V O f N R D j U P A K gr her B E;exact Zjj 4 N R h.pay.floor n f F V I j Q gr hw her A B K E
  obtain ⟨Q,U⟩:=uqh (ucN mix hp) C (by decide);exact Zjj 3 N R h.pay.floor n f F V I j C gr hw her A B K E
  obtain ⟨Q,U⟩:=uqi (ucN mix hp) C (by decide);exact Zjj 2 N R h.pay.floor n f F J I j C gr hw her A B K E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev m ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,ut,s,av,uk,ur,d,yn,l,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.he.2
  have I:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  have V:=h.q.hv.1
  have f:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step m
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;specialize eqn3 F;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain K|K:=nu;obtain W|W:=ubS h.q.hp (by decide) (537);exact ZpP 7 N C wx1 Q hL J O P av hs K wx0 B A V yn l W E m;exact Zlz 19 s ut N O hs Q C wx1 J hL P A W E f F I;exact Zjz 26 N O hs Q K I C s x wx1 J hL P B A wx0 E m
  obtain K|K:=nu;exact ZpP 8 hs O K N C Q wx1 wx3 J P wx0 I av V B yn l A m E;exact Zjz 27 N O hs Q K I C s x wx3 J wx1 P B A wx0 E m;obtain K|K:=nu;exact ZpP 9 hs O K N C Q wx1 wx3 J P wx0 I av V B yn l A m E;exact Zjj 0 N O hs Q K I C s x wx3 J wx1 P B A wx0 E m;obtain K|K:=nu;exact Zof 13 N Q C wx2 J lmu K O hs P av d rv F B re A I E;obtain W|⟨W,YD⟩:=uca nuq;exact Zjj 1 N O hs Q K I C s x wx2 J wx0 P B A W F E;obtain U|⟨U,YH,YG,YF,YE,YB⟩:=h.vCases;obtain S|S:=step53 k (0)
  obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain n|n:=step53 i (0);exact Zlz 21 N Q C wx2 J wx0 B d hk A O P x F V S n;exact Zlz 22 uk hk O ut N C wx2 Q wx0 J P re E A f F n;exact Zof 15 uk hk ut O h.limit N C Q wx0 wx2 J U P S A YA l F E;exact Zlz 15 hk d N Q C wx2 J wx0 B A E I F S U;obtain S|S:=ubS h.q.hp (by decide) (0);exact gk 12 E S rv U;exact Zlz 20 N O hs Q C wx2 J wx0 P B A S E f F YB I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-2048+2*U67<=yW:=Zaf 3 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain j|j:=nu;exact ZpP 6 N y71 lmu O j hs d C Q g av V P I B yn l A F E;obtain K|⟨K,o⟩:=uca nuq;exact Zjz 22 s ut N O hs Q C y71 g lmu P j K F A ie I E;obtain W|⟨W,YD,YK,YJ,YI,YC⟩:=h.vCases;obtain U|U:=step53 k (0);obtain S|S:=step53 i (0);exact Zjj 6 N Q C y71 g j K F B A d hk O P x V U S;exact Zjj 10 uk hk O ut N C y71 Q K g o F P re E A f S;exact Zjz 11 hk d N Q C y71 g K o F B A E I U W;obtain U|U:=ubS h.q.hp (by decide) (0)
  exact gk 12 E U rv W;exact Zjz 25 N O hs Q C y71 g K o P F B A U E f YC I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have C:=high.eq
  have E:=h.q.hv.1
  have F:=h.pay.pole.1
  have J:=h.q.hc
  have K:=h.q.hv.2
  have M:=h.pay.pos
  have N:=h.cz
  have O:=h.q.hL
  have Q:=h.q.hi
  have R:=high.w2
  have o:=h.b0
  have YM:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,W,YG⟩|⟨D,P,W⟩|⟨D,P,W⟩|⟨D,P⟩|⟨D,P,W,YG⟩|⟨D,P,W⟩|⟨D,P,W,_⟩|⟨D,P⟩:=one
   ·have f:-4096<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE,YL,YR⟩:=wcn (extra) D (by decide)
    exact Zaa 11 E YM D C h.so K hw o hg
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE,YL⟩:=wco (extra) D (by decide)
    exact Zaa 18 E YM D C h.so K hw o hg
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE,YL⟩:=uqj (extra) D (by decide)
    exact Zjz 23 hw la D C N f M W J av d P E F A o hg B
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE⟩:=uqk (extra) D (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (460)
    ·exact Zjj 7 N f M P la D C V J O av d E F A o hg B
    ·obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zof 12 N M P f O J av la D Q C S ay hg F V A B o
     ·exact Zof 8 D h.so C N uv d F f M P O J Q o S ya hg A B
   ·have f:-4096<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE,YL,YR⟩:=uql (extra) D (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (409)
    ·obtain S|S:=step53 i (0)
     ·exact Zar 4 B D la C V YM o E hg S
     ·obtain U|U:=ubS h.q.hp (by decide) (408)
      ·exact Zah 21 B D h.so o C U K YM E hg
      ·exact Zjz 18 av D C h.so d N f M YG J P o A U B I K S
    ·obtain S|⟨S,j,g,x,YJ,YI⟩:=h.vCases
     ·exact Zjz 19 av D C h.so d N f M YG J P o A V B I Q S
     ·exact Zjj 5 N f M YG J D P F A C V ie j YI K Q I
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE,YL⟩:=uqm (extra) D (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (358)
    ·exact Zjz 8 D C la N f Q M W O J av d E F hg A B o
    ·exact Zlz 14 D h.so N f uv K M W J O o F A V B I Q
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE,YL,_⟩:=uiO (extra) D (by decide)
    obtain ⟨V,n⟩|⟨V,n,YK,YD⟩|⟨V,n,YK,YD⟩|⟨V,n,YK,YD,YQ⟩|⟨V,n,YK,YD,YQ⟩:=h.ubv high
    ·exact Zjj 11 R n h.pay.floor D C lm av uv K N W f P J A B I
    ·obtain S|⟨S,j,g,x,YJ,YI⟩:=h.vCases
     ·exact Zof 18 V YK d YD D R C N f yn ya W J P A B E I
     ·exact Zjz 14 C YD D R N f W J P Q j F A YI B I S
    ·obtain ⟨S,j⟩|S|⟨S,j,g,x⟩|⟨S,j,g,x⟩:=h.ueM high
     ·exact yk 8 V S
     ·obtain U|U:=ubS h.q.hp (by decide) (340)
      ·exact Zaj 27 B K n lm U YM hg
      ·obtain YC|⟨YC,YW,YV,YU,YT,YS⟩:=h.vCases
       ·obtain YN|YN:=step53 k (853)
        ·exact ZbE 15 B D C lm n YC I YN
        ·exact Zjj 15 V d N f YD W J P C D I U A Q YN B YC
       ·exact Zag 10 B YK R Q S YC
     ·obtain U|U:=ubS h.q.hp (by decide) (341)
      ·exact Zch 15 B n g C U hg j
      ·exact Zjz 13 C x D g N f W J P d A U ie Q uv un I
     ·obtain U|⟨U,m,l,s,YH,YP⟩:=h.vCases
      ·obtain YC|YC:=ubS h.q.hp (by decide) (341)
       ·exact Zal 10 B lm n U YC j hg
       ·exact Zjj 14 V d N f x C D high.w5 Q W P J YC A B I U
      ·exact yk 5 j m
    ·exact Zjj 16 V n d YD D C lm N W f P J ie K E A I
    ·exact Zjj 16 V n d YD D C lm N W f P J ie K E A I
   ·have f:-4096<=yJ:=by clear*-jm D;omega
    obtain ⟨YF,YE⟩:=ued (extra) D (by decide)
    obtain ⟨V,n⟩|V:=se I D
    ·simp only at n
     obtain ⟨S,j⟩|⟨S,j,g,x⟩|⟨S,j,g,x⟩|⟨S,j,g,x,YJ⟩|⟨S,j,g,x,YJ⟩:=h.ubv high
     ·exact Zjj 13 R j h.pay.floor D C lm av uv K N n f O J A B I
     ·exact Zof 19 S g d x D R C N f yn ya n J O A B E I
     ·obtain U|⟨U,m,l,s,YH,YP⟩:=h.vCases
      ·exact Zof 17 S d N f x n D C lm j J O yn ya A B I U
      ·exact Zag 9 B g R Q m U
     ·exact Zjj 17 S j d x D C lm N n f O J ie K E A I
     ·exact Zjj 17 S j d x D C lm N n f O J ie K E A I
    ·obtain S|⟨S,j,g,x,YJ,YI⟩:=h.vCases
     ·obtain ⟨U,m⟩|⟨U,m,l,s⟩|⟨U,m,l,s⟩|⟨U,m,l,s,YH⟩|⟨U,m,l,s,YH⟩:=h.ubv high
      ·exact Zjj 12 R m h.pay.floor av V C lm N f P K S J O A B I
      ·exact Zof 20 U l d s V R C N f yn ya P J O A B E I
      ·exact Zof 16 U d N f s P V C lm m J O yn ya A B I S
      ·exact Zjj 18 U m d s V C lm N P f O J ie K E A I
      ·exact Zjj 18 U m d s V C lm N P f O J ie K E A I
     ·obtain ⟨U,m⟩|⟨U,m,l,s⟩|⟨U,m,l,s⟩|⟨U,m,l,s,YH⟩|⟨U,m,l,s,YH⟩:=h.ubv high
      ·exact yk 8 YJ U
      ·exact Zjz 15 C s V R N f P J O Q j F A YI B I S
      ·exact Zag 9 B l R Q j S
      ·exact Zad 0 ie R m j S
      ·exact Zad 0 ie R m j S
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   obtain YA|⟨YA,YO⟩|YA:=hb2 I
   ·exact Zjj 8 YA C la N f Q M y O av d YB E F A B o I
   ·exact Zjz 9 YA C la N f Q M y YO av d YB E F A B o I
   ·exact Zjz 20 av lm d h.pay.floor YA C R N y f O K YB A I B E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   obtain YA|⟨YA,YO,Yf⟩|YA:=hb3 I
   ·exact Zjj 9 YA C la N f Q M y O av d cm E F A B o I
   ·exact Zjz 10 YA C la N f Q M y YO av d cm E F A B o I
   ·exact Zjz 21 av lm d h.pay.floor YA C R N y f O K cm A I B E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact Zjz 12 C la R lm av N I f M y O d YB Q o F A B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Voh (z:wb9) (J:ℚ) (b:J+4096<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E -> 0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jd0 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,821227626,2634830219,-3456057705,-605980863,0,228221134,-152799993,68892215,1014424647,-1449374779,1177359,138458502,0,78857056⟩ (0) (46494150) ⟨by decide,by decide,by decide,zYs⟩
 dsimp only [jd0,holds,coords,jeW,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (185976600:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qbc:Rules53 .a 32 ⟨117375484,77637615,-119317222,31899737,27758999,-59658596,-9676800,919313,15128329,121155874,0,15187118,-25883157,5042775,2542694,1035192,840461⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,m,uv,av,uk,ur,ue,o,ya,g,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have E:=h.q.hL
  have F:=h.bi
  have G:=h.cz
  have J:=h.q.he.1
  have K:=h.pay.pole.1
  have M:=h.q.hX
  have N:=h.q.he.2
  have O:=h.q.hr
  have YB:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,W,S,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,I,V⟩|⟨C,D,I,V,YH⟩|⟨C,D⟩|⟨C,D,I⟩|⟨C,D⟩|⟨C,D,I⟩|⟨C,D,I⟩|⟨C,D⟩:=cost
  obtain R|⟨R,YG,YP,YO,YN,YM⟩:=h.vCases;obtain ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩:=h.ucJ;exact ZcS 6 uk W ue C S o I V D G A F B R Q;obtain P|P:=ubS h.q.hp (by decide) (0);obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YA|⟨YA,YL⟩:=h.neg hz;exact ZcS 5 h.q.hs o C S re I V D G A m f F B R;exact Zdr 21 YC o C re I V D G A m f F YA B R;exact ZcS 7 h.limit ya j C S re I V D G A m f F B R;exact Zdr 12 C U YB g I V D G A m f P N F B R
  exact Zdr 11 C U n S g I V D G A m f N F B R;exact Zdr 11 C U n S g I V D G A m f N F B R;exact Zdr 11 C U n S g I V D G A m f N F B R;exact Zdr 11 C U n S g I V D G A m f N F B R;exact Zdr 11 C U n S g I V D G A m f N F B R;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdr 25 o I V D G A C W f K F ez kz R B;exact Zac 3 ya Q YG;exact Zdr 18 W kz YC S C o I YH D V A f K F B;obtain R|⟨R,YG⟩|R:=h.noGPay;exact Zdr 17 R C F S M o h.q.ha D E W J h.q.hv.1 O G A K
  exact ZcS 1 J O C S W o M D E G A f R F B;obtain ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩:=h.ucJ;exact ZcS 1 J O C S W o M D E G A f Q F B;exact Zdr 16 C U M g D E G A m h.limit W F ez uv B f;exact ZcS 2 J O C S W o M D E G A m F B f;exact ZcS 2 J O C S W o M D E G A m F B f;exact ZcS 2 J O C S W o M D E G A m F B f;obtain P|P|P|⟨P,YF⟩|P|P|P:=h.zero67;exact yk 8 Q P;exact gk 0 U P;exact ZcS 2 J O C S W o M D E G A m F B f;exact ZcS 2 J O C S W o M D E G A m F B f
  exact ZcS 2 J O C S W o M D E G A m F B f;exact ZcS 2 J O C S W o M D E G A m F B f;obtain j|j:=step53 p (121);exact ZmF 16 P h.limit C F S g D M j E W O G A J m f;exact ZcS 2 J O C S W o M D E G A m F B f;exact ZcS 2 J O C S W o M D E G A m F B f;exact ZcS 0 J O C S W o M I E D A f K F B;exact ZcS 3 J O C S W o M D E G A f K F B;obtain R|R:=ubS h.q.hp (by decide) (3);exact Zad 9 h.q.hv.1 C YC ez R;obtain Q|⟨Q,U⟩:=h.neg hz;obtain P|⟨P,YF,YK,YJ,YI,YE⟩:=h.vCases
  obtain ⟨j,s⟩|⟨j,s⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩:=h.ucJ;exact Zdr 14 C az YB uk g D I E G A j R N F B P;obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain l|l:=step53 e (0);exact Zdr 23 o D I E C G A m f R h.q.hK F B l P;exact Zdr 15 C s D I E G A m f F YA g ez R B l;obtain l|l:=step53 k (0);exact Zdr 26 h.b0 YA YB ez C R D I E G A m f h.q.hv.1 l;exact ZcS 4 YA D I E G C A m f Q N F l B P;exact Zdr 13 C x s YB g D I E G A m f F N B P
  exact Zdr 13 C x s YB g D I E G A m f F N B P;exact Zdr 13 C x s YB g D I E G A m f F N B P;exact Zdr 13 C x s YB g D I E G A m f F N B P;exact Zdr 13 C x s YB g D I E G A m f F N B P;exact Zdr 24 o D I E G C A K Q YE F ez kz P B;obtain P|⟨P,YF,YK,YJ,YI,YE⟩:=h.vCases;exact Zdr 22 YC o C R D I E G m K A F Q B P;obtain j|j:=ubS h.q.hp (by decide) (4);exact Zad 3 B C U ez j P;exact Zdr 27 J o C j D I E G A K YE F Q h.q.hv.2 B;exact Zdr 19 YB o C YC kz ez M I E m K D A F B
  exact Zdr 20 YB o C YC kz ez M D E G m K A F B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,V,m,S,P,U,W,j,n,K,f,x,O,s⟩:=h.basics
  have A:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩:=ucN cost hp
  obtain D|D:=hf;exact Zma 27 K I h.so M P W B J Q h.q.hK O R A D N F;exact Zmb 6 C h.so D I K B J Q U h.q.ha R A O M h.q.he.1 N F;obtain D|D:=hf;exact Zma 26 C K h.so I E J M P Q S A O R D F N;exact Zmb 7 B h.so D I K E J Q U h.q.ha R A O M h.q.he.1 N F;exact Zma 9 C K h.so I E M her B Q S A O gr N R F;exact Zmb 0 K I B J Q C O gr hw her A M P V R F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,f,s,j,uk,x,o,Q,l,ay,n,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have E:=h.q.hc
  have F:=h.q.he.1
  have K:=h.so
  have N:=h.cz
  have O:=h.bi
  have W:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step V
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,P,S⟩|⟨D,J,P,S⟩|⟨D,J,P⟩:=eqn;obtain C|C:=nu;exact ZnX 25 C hk K Q hX J hL N D V E O A j U F m B;exact ZnX 16 hk Q K hX J U W hL N f A E C D O V B;obtain C|C:=nu;exact ZnX 26 C hk K Q P S J N D V E O A j U F m B;exact ZnX 17 hk Q K P S U W J N f A E C D O V B;obtain C|C:=nu;exact ZnX 27 C hk K Q P S J N D V E O A j U F m B;obtain R|R:=ubS h.q.hp (by decide) (7);exact ZnX 18 hk Q K P S J N f A E O W C R h.q.he.2 D V
  exact Zma 16 hk Q K P S J N f A E R U F O I B;obtain C|C:=nu;exact ZnX 22 hk xmu lmu C K Q P V N rv E O A j U m F B;obtain R|⟨R,d⟩:=uca nuq;exact ZnX 19 hk Q K J P U W D N f A E C R O I B;exact Zma 17 hk Q K J P U o D N x E h.q.hr A O I B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZnX 24 D hk K y lmu xmu hX Q N j h.q.ha O A n U F I B;obtain C|⟨C,g⟩:=uca nuq;exact ZnX 20 hk Q K xmu y U s lmu N f A D C n I O B;exact ZnX 21 hk Q K xmu y D C N o h.q.hr n I U F A O B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,s,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.q.hX
  have K:=h.q.he.1
  have M:=h.cz
  have P:=high.w2
  have Q:=h.q.hv.1
  have R:=h.bi
  have V:=h.q.hL
  have f:=h.q.ha
  have j:=h.so
  have YC:=h.b0
  have YE:=h.q.hv.2
  have YF:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,E,N,YB⟩|⟨C,E,N⟩|⟨C,E,N⟩|⟨C,E⟩|⟨C,E,N,YB⟩|⟨C,E,N⟩|⟨C,E,N,_⟩|⟨C,E⟩:=one;exact Zaa 6 Q f C B j YE hw YC hg;exact Zaa 13 Q f C B j YE hw YC hg;exact Zma 19 B d j C hw I s N E M av D f YC A hg Q;obtain O|O:=ubS h.q.hp (by decide) (14);exact Zma 24 la j C B O I s E V YC M av D Q A f hg;obtain S|⟨S,W,n,m,YD,YI⟩:=h.vCases;exact Zma 10 C B j I ay E V M x A D R J O F S K;exact Zmb 2 I s E V M C D A YI R B O d S W J F
  obtain O|⟨O,l,YM,YL,YJ,YG⟩:=h.vCases;obtain S|S:=ubS h.q.hp (by decide) (12);exact Zma 25 la j C B S s N YB E YC M x A D Q f hg;exact Zma 12 C s j N YB E M x A D R J S F O K;exact Zma 11 C j B s N YB E M hg D R A d O l YG F;obtain O|O:=ubS h.q.hp (by decide) (11);obtain S|⟨S,W,n,m,YD,YI⟩:=h.vCases;obtain U|U:=ubS h.q.hp (by decide) (10);exact Zah 22 YF C j YC B U YE f Q hg;obtain g|g:=step53 e (0);exact Zam 17 Q C j d YC B f hg O g;exact Zma 14 C s la B E N YC V O M D x un hg F S g
  exact Zal 1 YF C m B O W hg;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmb 1 E N V M x A C D B d O K R S ay J F;obtain U|U:=step53 k (21);exact Zma 13 C B j O d ay E N V M D x un J YC U Q;obtain g|⟨g,YK,YR,YQ,YP,YO⟩:=h.vCases;exact Zmb 5 S E N V C M x A D J O R U K F g;exact Zac 3 ya S YK;obtain O|⟨O,l,YM,YL,YJ,YG⟩:=h.vCases;obtain ⟨S,W⟩|⟨S,W,n,m⟩|⟨S,W,n,m⟩|⟨S,W,n,m,YD⟩|⟨S,W,n,m,YD⟩:=h.ubv high;exact Zmb 14 P s av C B lm I N E M D R F S J K O
  obtain U|U:=ubS h.q.hp (by decide) (10);exact Zmb 10 n C R P lm U I s N E M D x un hg Q f;obtain g|g:=step53 p (79);exact ZnX 23 W m C B U d R I ay N E M g D x un O J;exact Zma 20 B s C W I N E M D x un R U K F J O;obtain U|U:=ubS h.q.hp (by decide) (10);exact Zal 12 YF lm W O U f hg;exact Zmb 4 I ay N E M C D x un B lm U W R J F O;obtain U|U:=ubS h.q.hp (by decide) (11);exact Zmb 9 W C R B lm U d I ay N E M D x un hg Q;exact Zmb 3 I ay B N E M C high.w5 D x un R F U K J O
  obtain U|U:=ubS h.q.hp (by decide) (11);exact Zmb 9 W C R B lm U d I ay N E M D x un hg Q;exact Zmb 3 I ay B N E M C high.w5 D x un R F U K J O;obtain ⟨S,W⟩|⟨S,W,n,m⟩|⟨S,W,n,m⟩|⟨S,W,n,m,YD⟩|⟨S,W,n,m,YD⟩:=h.ubv high;exact yk 8 YJ S;obtain U|U:=step53 p (99);exact Zam 1 YE m U C P B l J O;exact Zma 18 B C P I s N E M l D A YG R d J F O;exact Zag 9 YF n P F l O;exact Zad 0 d P W l O;exact Zad 0 d P W l O;obtain ⟨O,l⟩|O:=se J C;simp only at l;exact Zma 21 lm s C B P I E V M x A D d K R J F
  exact Zma 22 lm s O B P I E V M x A D d K R J F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YH⟩|YA:=hb2 J;exact Zmb 8 YA j B I s y V M av f R A o d K J F;exact Zma 15 YA j B I s y YH M R A av d o K un J F;exact Zma 23 lm s YA B P I y V M x A o d K J R F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zmb 11 P j B I s y V M av f A cm d J K R F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YH,YU,YT,YS,YN⟩:=h.vCases;exact Zmb 13 P j B I s J y V M x A f o R F YA K;exact Zmb 12 P j B I s J y V M A o YH YN R d YA F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fro (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):jbv z:=by
 have h:=pay ⟨117375484,77637615,-119317222,31899737,27758999,-59658596,-9676800,919313,15128329,121155874,0,15187118,-25883157,5042775,2542694,1035192,840461⟩ ⟨by decide,by decide,by decide,qbc⟩
 dsimp only [jbv,holds,coords,jyX,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
