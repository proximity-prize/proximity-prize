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
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uATt (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤T0 128 z d+C*z.mix):F730 z:=by
 have h:=pay ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ (0) ⟨by decide,by decide,by decide,uBR3⟩
 dsimp only [F730,holds,coords,R730,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxi (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F731 z:=by
 have h:=pay ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩ ⟨by decide,by decide,by decide,uDNl⟩
 dsimp only [F731,holds,coords,R731,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F732 z:=by
 have h:=pay ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrO (P:=2048) (by decide))⟩⟩
 dsimp only [F732,holds,coords,R732,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLR (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F733 z:=by
 exact (le_refl (0:ℚ))
theorem uAxj (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F734 z:=by
 have h:=pay ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ (3834217) ⟨by decide,by decide,by decide,uBX0⟩
 dsimp only [F734,holds,coords,R734,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAxk (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F735 z:=by
 have h:=pay ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,uBXs⟩
 dsimp only [F735,holds,coords,R735,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAf4 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F736 z:=by
 have h:=pay ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=2048) (by decide))⟩⟩
 dsimp only [F736,holds,coords,R736,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxl (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F736 z:=by
 have h:=pay ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=512) (by decide))⟩⟩
 dsimp only [F736,holds,coords,R736,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf5 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F737 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=128) (by decide))⟩
 dsimp only [F737,holds,coords,R737,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATu (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F738 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=256) (by decide))⟩
 dsimp only [F738,holds,coords,R738,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAq (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤T0 512 z d):F739 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=512) (by decide))⟩
 dsimp only [F739,holds,coords,R739,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf6 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F740 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=1024) (by decide))⟩
 dsimp only [F740,holds,coords,R740,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf7 (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤T0 2048 z d):F741 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=2048) (by decide))⟩
 dsimp only [F741,holds,coords,R741,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxm (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F742 z:=by
 have h:=pay ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCGm (P:=128) (by decide))⟩⟩
 dsimp only [F742,holds,coords,R742,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLS (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F743 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=128) (by decide))⟩
 dsimp only [F743,holds,coords,R743,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxn (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F744 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=256) (by decide))⟩
 dsimp only [F744,holds,coords,R744,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLT (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F745 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=512) (by decide))⟩
 dsimp only [F745,holds,coords,R745,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLU (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F746 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=1024) (by decide))⟩
 dsimp only [F746,holds,coords,R746,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLV (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤T0 2048 z d):F747 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=2048) (by decide))⟩
 dsimp only [F747,holds,coords,R747,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLW (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F748 z:=by
 exact (le_refl (0:ℚ))
theorem uAxo (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F749 z:=by
 have h:=pay ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,uCRI⟩
 dsimp only [F749,holds,coords,R749,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAr (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F750 z:=by
 have h:=pay ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,uDNh⟩
 dsimp only [F750,holds,coords,R750,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLX (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F751 z:=by
 have h:=pay ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩ ⟨by decide,by decide,by decide,uDNn⟩
 dsimp only [F751,holds,coords,R751,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxp (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F752 z:=by
 have h:=pay ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,uDNW⟩
 dsimp only [F752,holds,coords,R752,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxq (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F753 z:=by
 have h:=pay ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,(uDNS (P:=1024) (by decide))⟩
 dsimp only [F753,holds,coords,R753,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLY (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F754 z:=by
 have h:=pay ⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩ ⟨by decide,by decide,by decide,(uDNd (P:=256) (by decide))⟩
 dsimp only [F754,holds,coords,R754,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxr (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F755 z:=by
 have h:=pay ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,(uDNT (P:=2048) (by decide))⟩
 dsimp only [F755,holds,coords,R755,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATv (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤T0 16 z d):F756 z:=by
 have h:=pay ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩ ⟨by decide,by decide,by decide,uChW⟩
 dsimp only [F756,holds,coords,R756,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATw (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤T0 16 z d):F757 z:=by
 have h:=pay ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩ ⟨by decide,by decide,by decide,uChX⟩
 dsimp only [F757,holds,coords,R757,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxs (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤T0 16 z d):F758 z:=by
 have h:=pay ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,uChY⟩
 dsimp only [F758,holds,coords,R758,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxt (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F759 z:=by
 have h:=pay ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,uBX6⟩
 dsimp only [F759,holds,coords,R759,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLZ (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F760 z:=by
 have h:=pay ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,uBX7⟩
 dsimp only [F760,holds,coords,R760,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F761 z:=by
 have h:=pay ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ (4207041) ⟨by decide,by decide,by decide,uBXz⟩
 dsimp only [F761,holds,coords,R761,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf8 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F762 z:=by
 have h:=pay ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,uBXx⟩
 dsimp only [F762,holds,coords,R762,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxv (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F763 z:=by
 have h:=pay ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrQ⟩⟩
 dsimp only [F763,holds,coords,R763,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAFg (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤T0 512 z d):F764 z:=by
 have h:=pay ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩ ⟨by decide,by decide,by decide,uBR8⟩
 dsimp only [F764,holds,coords,R764,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uAxw (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F765 z:=by
 have h:=pay ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrP (P:=256) (by decide))⟩⟩
 dsimp only [F765,holds,coords,R765,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxx (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F766 z:=by
 have h:=pay ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrN⟩⟩
 dsimp only [F766,holds,coords,R766,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATx (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F767 z:=by
 have h:=pay ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,(uDd5 (P:=128) (by decide))⟩
 dsimp only [F767,holds,coords,R767,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf9 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F768 z:=by
 have h:=pay ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBXv⟩⟩
 dsimp only [F768,holds,coords,R768,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxy (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F769 z:=by
 have h:=pay ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ (15990174) ⟨by decide,by decide,by decide,uCBN⟩
 dsimp only [F769,holds,coords,R769,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAxz (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F770 z:=by
 have h:=pay ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩ ⟨by decide,by decide,by decide,uDNe⟩
 dsimp only [F770,holds,coords,R770,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx0 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F771 z:=by
 have h:=pay ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBWn⟩⟩
 dsimp only [F771,holds,coords,R771,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤T0 128 z d+C*z.mix):F772 z:=by
 have h:=pay ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ (46951184) ⟨by decide,by decide,by decide,uBXy⟩
 dsimp only [F772,holds,coords,R772,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx2 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F773 z:=by
 have h:=pay ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩ ⟨by decide,by decide,by decide,(uBWl (P:=2048) (by decide))⟩
 dsimp only [F773,holds,coords,R773,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F774 z:=by
 have h:=pay ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ (47722381) ⟨by decide,by decide,by decide,uBX3⟩
 dsimp only [F774,holds,coords,R774,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx3 (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤T0 2048 z d):F775 z:=by
 have h:=pay ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,(uBWw (P:=2048) (by decide))⟩
 dsimp only [F775,holds,coords,R775,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤T0 2048 z d+C*z.mix):F776 z:=by
 have h:=pay ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ (0) ⟨by decide,by decide,by decide,uBWr⟩
 dsimp only [F776,holds,coords,R776,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgA (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤T0 64 z d):F777 z:=by
 have h:=pay ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,uDNi⟩
 dsimp only [F777,holds,coords,R777,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uyt (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F778 z:=by
 have h:=pay ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,uDNg⟩
 dsimp only [F778,holds,coords,R778,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx5 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F779 z:=by
 have h:=pay ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩ ⟨by decide,by decide,by decide,uChC⟩
 dsimp only [F779,holds,coords,R779,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLb (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤T0 2048 z d):F780 z:=by
 have h:=pay ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩ ⟨by decide,by decide,by decide,(uChD (P:=2048) (by decide))⟩
 dsimp only [F780,holds,coords,R780,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLc (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F781 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=128) (by decide))⟩
 dsimp only [F781,holds,coords,R781,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F782 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=256) (by decide))⟩
 dsimp only [F782,holds,coords,R782,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLd (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F783 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=512) (by decide))⟩
 dsimp only [F783,holds,coords,R783,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ek298k4:JRulesB72 .e .psi 256 ⟨25602023,22845439,-29040113,5241700,18083122,-23324683,-4101391,0,1364175,49610725,513593,3712004,-9878983,0,919895,0,525317⟩ 43472 302705:=by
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
  rcases cost with ⟨D,F,YM,x⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·have j:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YD,f,n,YB⟩|⟨YD,f,n,YB,YL⟩
   ·rcases h.vCases with N|⟨N,s,YE,YG,YS,YR⟩
    ·rcases h.ucJ with ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩
     ·rcases ubS h.modT (by decide) (0) with V|V
      ·linarith only[A,B,G,Q,C,I,O,uk,d,U,F,x,YB,j,K,V]
      ·linarith only[A,B,I,O,re,un,ue,U,YH,D,F,x,YB,j,N,V]
     ·rcases ubS h.q.hp (by decide) (0) with V|V
      ·rcases step53 i (0) with l|l
       ·linarith only[A,B,J,YF,I,O,re,o,U,D,F,x,YB,j,N,K]
       ·rcases step53 k (-1) with YJ|YJ
        ·linarith only[A,B,C,J,YC,O,YA,uk,g,F,x,YD,YB,j,l,YJ]
        ·linarith only[A,B,C,J,I,O,YA,g,d,D,F,x,YB,j,l,YJ]
      ·linarith only[A,B,G,Q,I,YC,O,o,U,F,x,YB,j,N,K,V]
     ·linarith only[A,B,G,Q,I,O,o,U,D,F,x,YB,j,N,K,S,m]
     ·linarith only[A,B,G,Q,I,O,o,U,D,F,x,YB,j,N,K,S,m]
     ·linarith only[A,B,G,Q,I,O,o,U,D,F,x,YB,j,N,K,S,m]
     ·linarith only[A,B,G,C,I,o,g,U,D,F,x,YB,j,K,S,m,W]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with V|V
      ·linarith only[A,B,G,C,I,o,g,U,D,F,x,YB,j,K,S,m,W]
      ·linarith only[A,B,G,C,YF,YC,o,ya,g,D,F,x,YB,j,K,S,W,V]
    ·linarith only[A,B,Q,I,O,YA,un,g,d,kz,D,F,x,YB,j,N]
   ·linarith only[A,B,Q,I,YC,O,YA,un,ue,d,U,D,F,x,YL,j]
  ·have j:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YD,f⟩|⟨YD,f,n⟩
   ·rcases h.noGPay with N|⟨N,s⟩|N
    ·linarith only[A,R,C,P,YF,YC,az,hz.hw,D,N]
    ·linarith only[A,B,E,C,J,I,h.pay.floor,av,g,d,U,hz.hw,D,F,f,j,s]
    ·rcases h.ucJ with ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩
     ·linarith only[A,B,E,C,J,I,av,g,d,U,hz.hw,D,F,f,j,N,S]
     ·linarith only[A,B,E,G,Q,I,M,un,o,g,d,D,F,f,j,N,S]
     ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,f,j,K,W]
     ·linarith only[A,B,E,G,Q,C,I,M,un,o,d,U,D,F,f,j,W]
     ·linarith only[A,B,E,C,J,I,re,o,g,U,D,F,f,j,K,m,W]
     ·rcases h.vCases with V|⟨V,YI,YQ,YP,YO,YN⟩
      ·rcases h.zero67 with l|l|l|⟨l,YK⟩|l|l|l
       ·linarith only[A,K,l]
       ·linarith only[A,S,l]
       ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,f,j,K,l]
       ·linarith only[A,B,E,J,I,M,o,g,U,D,F,f,j,K,V,l,YK]
       ·linarith only[A,B,E,J,I,o,g,U,hz.hw,D,F,f,j,K,W,V,l]
       ·linarith only[A,B,E,J,I,M,o,g,U,hz.hw,D,F,f,j,K,V,l]
       ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,f,j,K,l]
      ·linarith only[A,B,E,R,Q,I,YA,un,d,D,F,f,j,N,W,V,YI]
     ·rcases h.zero67 with V|V|V|⟨V,YI⟩|V|V|V
      ·linarith only[A,K,V]
      ·linarith only[A,S,V]
      ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,f,j,K,V]
      ·linarith only[A,B,E,C,P,J,I,M,o,g,U,D,F,f,j,K,YI]
      ·linarith only[A,B,E,R,C,P,J,I,o,U,D,F,f,j,K,W,V]
      ·linarith only[A,B,E,C,P,J,I,M,o,g,U,D,F,f,j,K,V]
      ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,f,j,K,V]
   ·rcases h.noGPay with N|⟨N,s⟩|N
    ·linarith only[A,R,C,P,YF,YC,az,hz.hw,D,N]
    ·linarith only[A,B,E,C,J,I,h.pay.floor,av,g,d,U,hz.hw,D,F,n,j,s]
    ·rcases h.ucJ with ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩
     ·linarith only[A,B,E,C,J,I,av,g,d,U,hz.hw,D,F,n,j,N,S]
     ·linarith only[A,B,E,G,Q,I,M,un,o,g,d,D,F,n,j,N,S]
     ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,n,j,K,W]
     ·linarith only[A,B,E,G,Q,C,I,M,un,o,d,U,D,F,n,j,W]
     ·linarith only[A,B,E,C,J,I,re,o,g,U,D,F,n,j,K,m,W]
     ·rcases h.zero67 with V|V|V|⟨V,YI⟩|V|V|V
      ·linarith only[A,K,V]
      ·linarith only[A,S,V]
      ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,n,j,K,V]
      ·linarith only[A,B,E,R,J,I,M,o,g,U,D,F,n,j,K,V,YI]
      ·linarith only[A,B,E,C,P,J,I,o,U,hz.hw,D,F,n,j,K,W,V]
      ·linarith only[A,B,E,C,P,J,I,M,o,g,U,D,F,n,j,K,V]
      ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,n,j,K,V]
     ·linarith only[A,B,E,G,Q,I,M,un,o,g,d,D,F,n,j,N,W]
  ·have j:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,f⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with N|⟨N,s⟩|N
   ·linarith only[A,R,C,P,YF,YC,az,hz.hw,D,N]
   ·linarith only[A,B,E,C,J,I,h.pay.floor,av,g,d,U,hz.hw,D,F,f,j,s]
   ·rcases h.ucJ with ⟨K,S⟩|⟨K,S⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩|⟨K,S,m,W⟩
    ·linarith only[A,B,E,C,J,I,av,g,d,U,hz.hw,D,F,f,j,N,S]
    ·linarith only[A,B,E,G,Q,I,M,un,o,g,d,D,F,f,j,N,S]
    ·linarith only[A,B,E,R,C,P,J,I,M,o,U,D,F,f,j,K,W]
    ·linarith only[A,B,E,G,Q,C,I,M,un,o,d,U,D,F,f,j,W]
    ·linarith only[A,B,E,C,J,I,re,o,g,U,D,F,f,j,K,m,W]
    ·linarith only[A,B,E,G,Q,I,M,un,o,g,d,D,F,f,j,N,W]
    ·linarith only[A,B,E,G,Q,I,M,un,o,g,d,D,F,f,j,N,W]
  ·have j:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,f⟩:=ugT (mix) D (by decide)
   rcases h.noGPay with N|⟨N,s⟩|N
   ·linarith only[A,R,C,P,YF,YC,az,hz.hw,D,N]
   ·linarith only[A,B,E,C,J,I,h.pay.floor,av,g,d,U,hz.hw,D,F,f,j,s]
   ·linarith only[A,B,E,C,J,I,o,av,g,U,az,hz.hw,D,F,f,j,N]
  ·have j:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YD,f,n⟩|⟨YD,f,n⟩|⟨YD,f⟩
   ·rcases h.ucJ with ⟨N,s⟩|⟨N,s⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩|⟨N,s,YE,YG⟩
    ·rcases h.fix with K|⟨K,S,m⟩
     ·linarith only[A,N,K]
     ·linarith only[A,B,E,G,I,O,av,uk,g,YH,D,F,n,j,N,s,S]
    ·rcases ubS h.q.hp (by decide) (31) with K|K
     ·linarith only[A,C,g,YH,D,K]
     ·linarith only[A,B,E,Q,I,O,o,g,kz,YH,F,YD,n,j,N,K]
    ·linarith only[A,B,E,G,Q,YF,YC,h.pay.floor,o,g,D,F,n,j,N,s,YE]
    ·linarith only[A,B,E,G,Q,YF,YC,o,g,D,F,n,j,N,s,YE,YG]
    ·linarith only[A,B,E,G,Q,YF,YC,h.pay.floor,o,g,D,F,n,j,N,s,YE]
    ·linarith only[A,B,E,G,YF,I,YC,o,g,D,F,n,j,N,s,YE,YG]
    ·linarith only[A,B,E,G,Q,YF,YC,o,g,D,F,n,j,N,s,YE,YG]
   ·rcases h.neg hz with N|⟨N,s⟩
    ·linarith only[A,B,E,G,h.q.hK,YF,YC,O,o,uk,g,D,F,n,j,N]
    ·linarith only[A,B,E,G,Q,I,O,o,uv,g,YH,D,F,n,j,N]
   ·linarith only[A,B,E,Q,I,O,o,uv,uk,g,kz,YH,F,YD,f,j]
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
  have R:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,E⟩|⟨B,E⟩|⟨B,E,P⟩|⟨B,E,P⟩|⟨B,E⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨O,K⟩|⟨O,K,M⟩
   ·rcases hf with J|J
    ·linarith only[A,I,h.q.hv.2,h.q.hK,Q,h.bi,h.pay.floor,V,f,uk,U,S,W,lf,E,K,R,J]
    ·linarith only[A,I,D,F,g,Q,j,C,N,f,o,s,U,S,B,E,K,R,J]
   ·rcases hf with J|J
    ·linarith only[A,I,D,F,Q,j,C,d,V,U,S,W,E,O,M,R,J]
    ·linarith only[A,I,D,F,Q,j,C,N,V,f,o,s,U,S,B,E,M,R,J]
  ·obtain ⟨O,K,M⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with J|J
   ·linarith only[A,I,D,F,Q,j,C,V,x,U,S,W,B,E,M,R,J]
   ·rcases h.far1 S more B with n|n
    ·rcases ubS h.q.hp (by decide) (140) with m|m
     ·linarith only[A,I,g,Q,j,C,V,f,o,s,U,S,W,B,E,M,R,J,m]
     ·linarith only[A,I,D,F,Q,j,C,N,V,f,U,W,B,E,M,R,J,m]
    ·linarith only[A,I,D,F,g,Q,j,C,N,f,o,s,U,B,E,M,R,J,n]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨O,K,M⟩|⟨O,K⟩
   ·rcases hf with J|J
    ·linarith only[A,D,F,Q,j,C,d,V,U,S,W,B,P,K,M,R,J]
    ·linarith only[A,D,F,Q,C,l,V,f,U,S,W,ef,B,P,K,M,R,J]
   ·linarith only[A,I,F,h.bi,h.pay.floor,d,V,x,f,U,S,W,hw,gr,P,O,K,R]
  ·obtain ⟨O,K⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,I,D,F,h.bi,h.pay.floor,V,x,f,U,S,W,hw,gr,B,P,K,R]
  ·obtain ⟨O,K⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,I,D,F,h.bi,h.pay.floor,V,x,f,U,S,W,hw,gr,B,E,K,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step W with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩
   ·rcases nu with I|I
    ·rcases ubS h.q.hp (by decide) (134) with Q|Q
     ·linarith only[A,K,V,N,B,E,j,m,n,W,S,hk,hs,hL,wx0,wx1,wx3,P,I,Q]
     ·linarith only[A,K,C,F,O,N,B,f,j,S,hs,hL,J,wx0,wx1,wx3,P,I,Q]
    ·linarith only[A,K,C,F,O,N,B,f,o,W,S,hs,hL,wx0,wx1,wx3,P,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,F,V,O,N,B,E,j,m,n,W,hs,wx0,wx1,wx3,wx7,P,I]
    ·linarith only[A,K,C,F,O,N,B,f,o,W,S,hs,wx0,wx1,wx3,wx7,P,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,F,V,O,N,B,E,j,m,n,W,hs,wx0,wx1,wx3,wx7,P,I]
    ·linarith only[A,K,C,F,O,N,B,f,o,W,S,hs,wx0,wx1,wx3,wx7,P,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,F,O,N,B,E,x,j,s,hs,rv,lmu,J,wx2,wx5,P,I]
    ·rcases uca nuq with Q|⟨Q,l⟩
     ·linarith only[A,K,C,F,O,N,B,f,o,S,hs,J,wx0,wx2,wx5,P,I,Q]
     ·linarith only[A,K,C,F,O,N,B,E,x,s,S,hs,J,wx0,wx2,wx5,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have P:=rest3 (by omega)
   norm_num[urn,eSpec] at P
   rcases nu with U|U
   ·linarith only[A,C,F,V,O,N,B,E,j,m,n,d,hs,hL,lmu,J,y71,w71,P,U]
   ·rcases uca nuq with I|⟨I,YA⟩
    ·linarith only[A,C,F,O,N,B,g,f,d,S,hs,lmu,J,y71,w71,P,U,I]
    ·linarith only[A,C,F,O,N,B,E,x,s,d,S,hs,J,y71,w71,P,U,I]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,V,YK⟩|⟨D,P,V⟩|⟨D,P,V⟩|⟨D,P⟩|⟨D,P,V,YK⟩|⟨D,P,V⟩|⟨D,P,V,_⟩|⟨D,P⟩
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s,m,YL⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,C,YF,YM,d,n,hg,hw,B,D]
   ·have j:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s,m⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,C,YF,YM,d,n,hg,hw,B,D]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s,m⟩:=uqj (extra) D (by decide)
    linarith only[A,F,C,d,n,J,O,av,yn,ya,hg,g,hw,B,D,P,V,m,j]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (115) with U|U
    ·rcases step53 i (0) with N|N
     ·rcases step53 e (0) with Q|Q
      ·linarith only[A,C,YM,d,n,hg,B,D,U,N,Q]
      ·linarith only[A,F,K,C,d,J,O,l,av,hg,B,la,D,P,s,j,N,Q]
     ·linarith only[A,F,K,C,d,n,J,l,av,yn,ya,hg,g,B,D,P,s,j,N]
    ·linarith only[A,F,K,E,M,d,n,J,l,av,g,B,I,D,P,s,j,U]
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s,m,YL⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with U|U
    ·linarith only[A,F,C,d,n,J,O,av,yn,ya,hg,g,B,D,P,YK,YL,j,U]
    ·linarith only[A,F,E,M,d,n,J,l,av,g,B,I,D,P,YK,YL,j,U]
   ·have j:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s,m⟩:=uqm (extra) D (by decide)
    rcases h.cash67 with U|⟨U,YB⟩
    ·rcases ubS h.q.hp (by decide) (89) with N|N
     ·linarith only[A,F,K,C,d,n,J,l,yn,ya,hg,g,B,D,V,m,j,U,N]
     ·rcases h.ueM high with ⟨Q,YC⟩|Q|⟨Q,YC,YI,YH⟩|⟨Q,YC,YI,YH⟩
      ·linarith only[A,U,Q]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
       ·linarith only[A,F,K,E,M,W,J,l,g,B,I,D,V,m,j,U,N,Q]
       ·linarith only[A,ya,Q,o]
      ·linarith only[A,F,K,E,M,d,n,J,l,hg,g,B,D,V,m,j,U,YC]
      ·linarith only[A,F,K,YG,C,YF,d,n,h.pay.floor,l,hg,B,D,V,m,j,U,YI]
    ·rcases ubS h.q.hp (by decide) (89) with N|N
     ·rcases ubS h.modT (by decide) (0) with Q|Q
      ·linarith only[A,YG,C,YF,d,n,av,hg,B,D,U,N,Q]
      ·linarith only[A,F,K,C,d,n,J,av,yn,ya,hg,g,B,D,V,m,j,N,Q]
     ·rcases h.uCases with Q|⟨Q,YC,YI,YH,YT⟩
      ·rcases ubS h.modT (by decide) (0) with o|o
       ·linarith only[A,U,Q,o]
       ·linarith only[A,F,K,E,M,d,n,J,g,I,D,V,m,j,N,Q,o]
      ·linarith only[A,F,K,E,M,C,d,n,J,uv,hg,B,D,V,m,j,U,YI]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s,m,_⟩:=uiO (extra) D (by decide)
    rcases h.vCases with U|⟨U,YB,Ym,Yj,YV,YU⟩
    ·rcases h.ubv high with ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[A,F,C,W,h.pay.floor,av,g,B,S,lm,I,D,P,V,m,j,R,Q]
      ·linarith only[A,F,E,W,h.pay.floor,av,g,B,lm,I,D,P,V,m,j,U,R,Q]
     ·rcases h.ueM high with ⟨Q,YC⟩|Q|⟨Q,YC,YI,YH⟩|⟨Q,YC,YI,YH⟩
      ·linarith only[A,N,Q]
      ·rcases ubS h.q.hp (by decide) (85) with o|o
       ·rcases step53 i (0) with YO|YO
        ·linarith only[A,F,C,YM,W,l,hg,B,D,P,V,m,j,N,x,f,o,YO]
        ·rcases ubS h.q.hp (by decide) (84) with YN|YN
         ·linarith only[A,YG,C,YF,YM,hg,lm,YN]
         ·linarith only[A,F,C,W,l,g,B,I,D,P,V,m,j,N,f,Q,YO,YN]
       ·linarith only[A,F,E,M,W,l,B,I,D,P,V,m,j,U,N,f,Q,o]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
       ·linarith only[A,ay,YC,o]
       ·linarith only[A,F,E,M,W,l,ya,B,I,D,P,V,m,j,U,N,R,YH,o]
      ·linarith only[A,F,M,W,l,B,I,D,P,V,m,j,U,N,R,x,YC,YH]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·rcases step53 i (0) with o|o
       ·linarith only[A,F,W,l,yn,ya,hg,B,lm,D,P,V,m,j,U,N,f,Q,o]
       ·linarith only[A,YG,U,R,o]
      ·rcases h.ueM high with ⟨o,YS⟩|o|⟨o,YS,YR,YP⟩|⟨o,YS,YR,YP⟩
       ·linarith only[A,N,o]
       ·linarith only[A,M,B,I,U,R,x,Q,o]
       ·linarith only[A,F,M,W,l,B,I,D,P,V,m,j,U,N,R,Q,YR,YP]
       ·linarith only[A,F,M,W,l,B,high.w5,I,D,P,V,m,j,U,N,R,Q,YP]
     ·linarith only[A,F,E,C,W,l,g,B,lm,I,D,P,V,m,j,N,R,f]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[A,C,YF,hg,g,B,lm,R,Q]
      ·linarith only[A,F,E,W,l,g,B,lm,I,D,P,V,m,j,U,N,f,Q]
    ·rcases h.ubv high with ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩
     ·linarith only[A,YV,N]
     ·linarith only[A,F,M,W,O,g,B,S,I,D,P,V,m,j,U,YB,YU,f]
     ·linarith only[A,YG,M,S,U,YB,x]
     ·linarith only[A,g,S,U,YB,R]
     ·linarith only[A,g,S,U,YB,R]
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,s⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨U,YB⟩|U
    ·simp only at YB
     rcases h.ubv high with ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩
     ·linarith only[A,F,K,E,C,W,h.pay.floor,av,g,B,S,lm,I,D,s,YB,j,R]
     ·linarith only[A,F,K,E,M,C,W,l,B,S,I,D,s,YB,j,N,R,f]
     ·rcases h.vCases with Q|⟨Q,YC,YI,YH,YT,Yf⟩
      ·linarith only[A,F,K,M,W,l,yn,ya,B,lm,I,D,s,YB,j,N,R,f,Q]
      ·linarith only[A,YG,M,S,x,Q,YC]
     ·linarith only[A,F,K,E,C,W,l,g,B,lm,I,D,s,YB,j,N,R,f]
     ·linarith only[A,F,K,E,C,W,l,g,B,lm,I,D,s,YB,j,N,R,f]
    ·rcases h.ubv high with ⟨N,R⟩|⟨N,R,x,f⟩|⟨N,R,x,f⟩|⟨N,R,x,f,YJ⟩|⟨N,R,x,f,YJ⟩
     ·linarith only[A,F,K,E,C,W,h.pay.floor,av,g,B,S,lm,I,P,s,U,j,R]
     ·linarith only[A,F,K,E,M,C,W,l,B,S,I,P,s,U,j,N,R,f]
     ·linarith only[A,F,K,M,W,l,g,S,high.w5,lm,I,P,s,U,j,N,R,f]
     ·linarith only[A,F,K,E,C,W,l,g,B,lm,I,P,s,U,j,N,R,f]
     ·linarith only[A,F,K,E,C,W,l,g,B,lm,I,P,s,U,j,N,R,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   rcases hb2 I with YA|⟨YA,YQ⟩|YA
   ·linarith only[A,K,E,M,C,d,n,J,O,av,yn,ya,B,I,YE,y,y2,j,YA]
   ·linarith only[A,E,M,C,d,n,J,O,av,yn,ya,B,I,YE,y,y2,j,YA,YQ]
   ·linarith only[A,K,E,C,W,h.pay.floor,l,av,g,B,S,lm,I,YE,y,y2,j,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   rcases hb3 I with YA|⟨YA,YQ,Yo⟩|YA
   ·linarith only[A,K,E,M,C,d,n,J,O,av,yn,ya,cm,B,I,y,y2,j,YA]
   ·linarith only[A,E,M,W,n,J,O,un,av,cm,B,S,lm,I,y,y2,j,YQ]
   ·linarith only[A,K,E,C,W,h.pay.floor,l,av,cm,g,B,S,lm,I,y,y2,j,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   rcases ubV hb0 (by decide) (26) with YA|YA
   ·rcases h.vCases with YD|⟨YD,s,m,YL,Yn,YW⟩
    ·linarith only[A,K,E,M,W,n,J,O,av,yn,ya,S,lm,I,YE,y,y2,j,YD]
    ·linarith only[A,K,M,W,n,J,O,g,B,S,I,YE,y,y2,j,YD,s,YW]
   ·linarith only[A,K,E,M,W,n,J,O,av,yn,ya,cm,B,S,lm,y,y2,j,YA]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5199j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5199 z:=by
 have h:=pay ⟨25602023,22845439,-29040113,5241700,18083122,-23324683,-4101391,0,1364175,49610725,513593,3712004,-9878983,0,919895,0,525317⟩ (43472) (302705) ⟨by decide,by decide,by decide,jet75ek298k4⟩
 dsimp only [F5199,holds,coords,R5199,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (1210820:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ek208k134:JRulesB72 .e .psi 128 ⟨97895237,97895237,-97774177,20968909,56224189,-77192957,-14675946,0,5894563,141308725,1409826,20774090,-31273183,769264,2987233,0,1663387⟩ 0 1088471:=by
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
  rcases cost with ⟨D,G,YJ,s⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩
  ·have V:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨g,m,YF,YI⟩|⟨g,m,YF,YI,YO⟩
   ·rcases h.ucJ with ⟨R,n⟩|⟨R,n⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩|⟨R,n,YB,YD⟩
    ·linarith only[A,B,E,YH,YG,K,S,d,ue,f,O,D,G,s,V,R]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[A,B,E,C,N,K,S,d,j,f,O,D,G,s,V]
     ·rcases ubS h.q.hp (by decide) (0) with M|M
      ·linarith only[A,B,E,K,S,I,re,d,j,ya,f,O,D,G,s,V,P]
      ·linarith only[A,B,J,E,K,S,d,j,f,O,D,G,s,V,M]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with P|P
     ·linarith only[A,B,Q,E,K,S,j,l,O,D,G,s,V,R,n,YB]
     ·linarith only[A,B,Q,E,YH,YG,K,S,j,ya,l,D,G,s,V,R,n,P]
    ·linarith only[A,B,Q,E,K,S,j,l,O,D,G,s,V,R,n,YB]
    ·linarith only[A,B,Q,E,K,S,j,l,O,D,G,s,V,R,n,YB]
    ·linarith only[A,B,Q,E,C,K,j,O,D,G,s,V,R,n,YB,YD]
    ·linarith only[A,B,Q,E,C,K,j,O,D,G,s,V,R,n,YB,YD]
   ·linarith only[A,B,E,S,h.pay.pole.1,d,ue,f,O,YE,D,G,s,YI,V]
  ·have V:-256≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨g,m⟩|⟨g,m,YF⟩
   ·rcases h.noGPay with R|⟨R,n⟩|R
    ·linarith only[A,J,C,x,YH,YG,az,hz.hw,D,R]
    ·linarith only[A,B,F,C,N,K,h.pay.floor,av,l,f,O,hz.hw,D,G,V,n]
    ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩
     ·linarith only[A,B,F,x,K,re,l,f,O,az,hz.hw,D,G,V,R,W]
     ·linarith only[A,B,F,Q,E,K,I,d,j,l,f,D,G,V,R,W]
     ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,U]
     ·rcases h.zero67 with M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,M]
      ·linarith only[A,B,F,J,E,C,K,I,d,j,f,O,D,G,V,YA]
      ·linarith only[A,B,F,J,E,C,K,d,j,f,O,D,G,V,U,M]
      ·linarith only[A,B,F,J,E,C,K,I,d,j,f,O,D,G,V,M]
      ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,M]
     ·linarith only[A,B,F,E,C,K,re,j,yn,ya,O,D,G,V,P,o,U]
     ·rcases h.zero67 with M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,M]
      ·linarith only[A,B,F,E,C,N,K,I,d,j,ue,O,D,G,V,YA]
      ·linarith only[A,B,F,E,C,N,K,j,O,hz.hw,D,G,V,P,U,M]
      ·linarith only[A,B,F,E,C,N,K,I,d,j,ue,O,D,G,V,M]
      ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,M]
     ·rcases h.zero67 with M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,M]
      ·rcases step53 a (0) with YC|YC
       ·linarith only[A,B,F,N,K,re,d,j,av,ue,O,D,G,V,U,YC]
       ·linarith only[A,B,F,E,C,N,K,I,d,j,ue,O,D,G,V,YA]
      ·linarith only[A,B,F,J,E,C,N,K,j,O,D,G,V,P,U,M]
      ·rcases step53 p (598) with YC|YC
       ·linarith only[A,B,F,J,C,N,K,I,j,O,D,G,V,P,M,YC]
       ·linarith only[A,B,F,E,N,K,d,j,ue,f,O,D,G,V,YC]
      ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,M]
   ·rcases h.noGPay with R|⟨R,n⟩|R
    ·linarith only[A,J,C,x,YH,YG,az,hz.hw,D,R]
    ·linarith only[A,B,F,C,N,h.pay.floor,av,l,f,O,hz.hw,D,G,m,V,n]
    ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩
     ·linarith only[A,B,F,x,re,l,f,O,az,hz.hw,D,G,m,V,R,W]
     ·linarith only[A,B,F,Q,E,I,d,j,l,f,D,G,m,V,R,W]
     ·linarith only[A,B,F,J,E,C,N,I,j,O,D,G,m,V,P,U]
     ·linarith only[A,B,F,Q,E,C,I,d,j,f,O,D,G,m,V,U]
     ·linarith only[A,B,F,E,C,re,j,yn,ya,O,D,G,m,V,P,o,U]
     ·rcases h.vCases with M|⟨M,YA,YN,YM,YL,YK⟩
      ·linarith only[A,B,F,Q,I,d,j,ue,l,D,G,m,V,R,U,M]
      ·linarith only[A,B,F,J,E,h.pay.pole.1,d,f,D,G,m,V,R,U,M,YA]
     ·rcases h.zero67 with M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·linarith only[A,B,F,J,E,C,N,I,j,O,D,G,m,V,P,M]
      ·linarith only[A,B,F,E,C,N,I,d,j,ue,O,D,G,m,V,YA]
      ·linarith only[A,B,F,J,E,C,N,j,O,D,G,m,V,P,U,M]
      ·linarith only[A,B,F,E,C,N,I,d,j,ue,O,D,G,m,V,M]
      ·linarith only[A,B,F,J,E,C,N,I,j,O,D,G,m,V,P,M]
  ·have V:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨g,m⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with R|⟨R,n⟩|R
   ·linarith only[A,J,C,x,YH,YG,az,hz.hw,D,R]
   ·linarith only[A,B,F,C,N,K,h.pay.floor,av,l,f,O,hz.hw,D,G,V,n]
   ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩|⟨P,W,o,U⟩
    ·linarith only[A,B,F,x,K,re,l,f,O,az,hz.hw,D,G,V,R,W]
    ·linarith only[A,B,F,Q,E,K,I,d,j,l,f,D,G,V,R,W]
    ·linarith only[A,B,F,J,E,C,N,K,I,j,O,D,G,V,P,U]
    ·linarith only[A,B,F,Q,E,C,K,I,d,j,f,O,D,G,V,U]
    ·linarith only[A,B,F,C,K,d,j,ue,yn,ya,f,O,D,G,V,o,U]
    ·linarith only[A,B,F,Q,E,K,I,d,j,l,f,D,G,V,R,U]
    ·linarith only[A,B,F,Q,E,K,I,d,j,l,f,O,D,G,V,U]
  ·have V:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨g,m⟩:=ugT (mix) D (by decide)
   linarith only[A,B,F,J,C,x,K,um,j,rb,f,O,D,G,V]
  ·have V:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨g,m,YF⟩|⟨g,m,YF⟩|⟨g,m⟩
   ·rcases ubS h.q.hp (by decide) (15) with R|R
    ·linarith only[A,C,l,YE,D,R]
    ·linarith only[A,B,F,E,YH,YG,K,S,j,uv,l,kz,G,g,V,R]
   ·linarith only[A,B,F,Q,E,YH,YG,S,j,uk,l,YE,D,G,m,V]
   ·linarith only[A,B,F,Q,E,YH,YG,K,S,j,uk,l,YE,G,g,V]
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
  have R:-512≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,I⟩|⟨C,I⟩|⟨C,I,V⟩|⟨C,I,V⟩|⟨C,I⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨Q,S⟩|⟨Q,S,g⟩
   ·rcases hf with K|K
    ·linarith only[A,F,h.q.he.2,D,h.q.hK,M,B,E,h.pay.floor,U,j,f,m,W,I,R,K]
    ·linarith only[A,F,J,D,P,O,M,B,U,j,o,s,f,m,W,C,I,R,K]
   ·rcases hf with K|K
    ·linarith only[A,F,J,D,P,O,M,B,um,U,f,m,W,I,Q,R,K]
    ·linarith only[A,F,J,D,P,O,M,B,U,j,o,s,f,m,W,C,I,R,K]
  ·obtain ⟨Q,S,g⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,F,J,D,P,O,M,B,U,l,f,m,W,C,I,R,K]
   ·rcases h.far1 m more C with d|d
    ·rcases ubS h.q.hp (by decide) (70) with x|x
     ·rcases step53 e (0) with N|N
      ·linarith only[A,h.q.hv.1,h.q.ha,P,O,m,W,C,K,x,N]
      ·linarith only[A,F,D,h.q.hv.1,P,O,M,B,E,j,o,s,f,m,C,I,R,K,N]
     ·rcases h.bucket m with N|⟨N,n⟩|⟨N,n⟩|⟨N,n⟩
      ·linarith only[A,h.q.hc,F,J,D,P,O,M,B,U,j,W,C,I,R,K,x,N]
      ·linarith only[A,F,J,D,P,O,M,B,E,U,j,o,s,C,I,R,K,N,n]
      ·linarith only[A,F,J,D,P,O,M,B,E,U,j,o,s,f,C,I,R,K,N]
      ·linarith only[A,F,J,D,P,O,M,B,U,j,o,s,W,C,I,R,K,N,n]
    ·linarith only[A,F,J,D,P,O,M,B,U,j,o,s,f,W,C,I,R,K,d]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨Q,S,g⟩|⟨Q,S⟩
   ·linarith only[A,J,D,P,O,M,B,U,l,f,m,W,gr,C,V,S,R]
   ·linarith only[A,F,D,h.q.hv.2,M,E,h.pay.floor,U,j,f,W,hw,gr,her,V,Q,R]
  ·obtain ⟨Q,S⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,F,D,h.q.hv.2,M,E,h.pay.floor,U,j,f,W,hw,gr,her,C,V,R]
  ·obtain ⟨Q,S⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,F,D,h.q.hv.2,M,E,h.pay.floor,U,j,f,W,hw,gr,her,C,I,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step j with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with J|J
    ·linarith only[A,K,C,E,f,P,O,N,B,F,m,o,n,j,hs,hL,wx0,wx1,Q,J]
    ·rcases ubS h.q.hp (by decide) (95) with S|S
     ·linarith only[A,K,h.q.he.2,P,O,N,B,g,W,j,U,hs,hL,wx0,wx1,Q,J,S]
     ·linarith only[A,K,C,E,P,O,N,B,W,s,U,hs,hL,I,wx1,Q,S]
   ·rcases nu with J|J
    ·linarith only[A,K,C,E,f,P,O,N,B,F,m,o,n,j,hs,wx0,wx1,wx3,Q,J]
    ·linarith only[A,K,C,E,P,O,N,B,W,s,j,U,hs,wx0,wx1,wx3,Q,J]
   ·rcases nu with J|J
    ·linarith only[A,K,C,E,f,P,O,N,B,F,m,o,n,j,hs,wx0,wx1,wx3,Q,J]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (64) with S|S
     ·linarith only[A,K,C,E,P,O,N,B,W,s,j,U,hs,wx0,wx1,wx3,Q,J]
     ·linarith only[A,K,C,E,P,O,N,h.pay.floor,h.limit,g,W,n,U,hs,I,wx1,wx3,Q,S]
   ·rcases nu with J|J
    ·linarith only[A,K,C,E,h.q.hs,P,O,N,B,F,m,l,hs,rv,lmu,I,wx2,Q,J]
    ·rcases step53 k (2) with S|S
     ·linarith only[A,K,C,E,h.q.hr,P,O,N,B,W,l,U,hk,I,wx0,wx2,Q]
     ·linarith only[A,K,E,N,h.pay.floor,W,m,ue,rb,U,hk,rv,I,wx0,wx2,Q,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with V|V
   ·linarith only[A,C,E,f,P,O,N,B,F,m,d,o,n,x,hs,lmu,I,y71,Q,V]
   ·rcases uca nuq with J|⟨J,YA⟩
    ·linarith only[A,C,E,P,O,N,B,W,s,x,U,hs,lmu,I,y71,Q,V,J]
    ·linarith only[A,C,E,P,O,N,B,F,un,d,x,U,hs,I,y71,Q,V,J]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,g⟩|⟨E,g⟩|⟨E,g⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   specialize jm E
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,U,YK⟩|⟨D,P,U⟩|⟨D,P,U⟩|⟨D,P⟩|⟨D,P,U,YK⟩|⟨D,P,U⟩|⟨D,P,U,_⟩|⟨D,P⟩
   ·have V:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d,YG,YF⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,YB,YN,j,YA,hg,hw,B,D]
   ·have V:0≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d,YG⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,YB,YN,j,YA,hg,hw,B,D]
   ·have V:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d,YG⟩:=uqj (extra) D (by decide)
    linarith only[A,I,F,j,YA,M,K,x,av,hg,l,hw,B,la,D,P,U,V]
   ·have V:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (57) with S|S
    ·linarith only[A,I,N,F,j,M,K,R,av,yn,ya,hg,l,B,la,D,P,V,S]
    ·rcases h.ueM high with ⟨O,f⟩|O|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩
     ·linarith only[A,I,N,C,J,j,YA,M,K,av,l,B,E,D,P,V,S,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
      ·linarith only[A,I,N,C,J,M,K,x,av,l,B,E,D,P,V,S,O]
      ·linarith only[A,ya,O,W]
     ·linarith only[A,I,N,C,J,j,YA,M,K,x,hg,l,B,D,P,V,O,f]
     ·linarith only[A,YJ,F,YB,j,YA,hg,hw,B,D,YC]
   ·have V:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d,YG,YF⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (51) with S|S
    ·rcases step53 e (0) with O|O
     ·linarith only[A,F,YN,j,YA,hg,l,B,D,S,O]
     ·rcases ubS h.q.hp (by decide) (50) with W|W
      ·linarith only[A,YJ,F,YB,YN,j,YA,hg,B,D,W]
      ·linarith only[A,I,J,j,M,K,un,x,av,hg,B,la,D,P,YK,V,O,W]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[A,I,C,J,M,K,x,av,ay,l,B,E,D,P,YK,V,S,O]
     ·linarith only[A,I,C,J,j,YA,M,K,x,av,l,B,E,D,P,YK,V,S]
   ·have V:0≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d,YG⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (44) with S|S
    ·linarith only[A,I,N,F,j,YA,M,K,R,un,av,hg,l,B,D,U,V,S]
    ·rcases step53 k (83) with O|O
     ·linarith only[A,I,N,F,j,YA,M,K,x,av,l,B,E,D,U,V,S,O]
     ·rcases step53 e (0) with W|W
      ·linarith only[A,I,N,J,F,M,K,x,av,l,B,E,D,U,V,S,O]
      ·linarith only[A,I,N,J,YB,j,YA,M,K,x,av,B,E,D,U,V,S,W]
   ·have V:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d,YG,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨S,m⟩|⟨S,m,YI,YE⟩|⟨S,m,YI,YE⟩|⟨S,m,YI,YE,Ym⟩|⟨S,m,YI,YE,Ym⟩
    ·linarith only[A,I,C,J,M,h.pay.floor,av,l,B,Q,lm,E,D,P,U,V,m]
    ·rcases ubS h.q.hp (by decide) (43) with O|O
     ·rcases ubS h.q.hp (by decide) (42) with W|W
      ·linarith only[A,I,F,M,x,yn,ya,l,B,Q,E,D,P,U,V,S,YE,W]
      ·rcases step53 p (399) with YD|YD
       ·rcases h.vCases with YH|⟨YH,YO,Yf,YW,YV,YS⟩
        ·linarith only[A,I,M,x,l,B,E,D,P,U,V,S,m,YE,W,YD,YH]
        ·linarith only[A,YB,B,Q,E,D,YE,YD,YH,YO]
       ·rcases h.vCases with YH|⟨YH,YO,Yf,YW,YV,YS⟩
        ·linarith only[A,I,C,J,M,x,B,E,D,P,U,V,S,m,W,YD,YH]
        ·linarith only[A,I,YJ,YB,M,R,B,Q,P,U,n,V,YE,O,YH,YO,YS]
     ·rcases h.ueM high with ⟨W,YU⟩|W|⟨W,YU,Yj,YR⟩|⟨W,YU,Yj,YR⟩
      ·linarith only[A,S,W]
      ·linarith only[A,I,C,J,M,x,l,B,E,D,P,U,V,S,YE,O,W]
      ·linarith only[A,I,J,M,x,l,B,E,D,P,U,V,S,m,YI,O,YR]
      ·linarith only[A,I,J,M,x,l,B,E,D,P,U,V,S,m,YI,O,YR]
    ·rcases h.vCases with O|⟨O,f,YC,s,YL,Yo⟩
     ·rcases ubS h.q.hp (by decide) (42) with W|W
      ·linarith only[A,YJ,YN,hg,lm,m,O,W]
      ·rcases h.ueM high with ⟨YD,YQ⟩|YD|⟨YD,YQ,YT,YP⟩|⟨YD,YQ,YT,YP⟩
       ·linarith only[A,S,YD]
       ·linarith only[A,J,B,E,m,YI,O,W,YD]
       ·linarith only[A,I,J,M,x,B,E,D,P,U,V,S,m,O,YQ,YT,YP]
       ·linarith only[A,I,J,M,x,B,lm,E,D,P,U,V,S,m,O,W,YP]
     ·linarith only[A,YJ,J,Q,YI,O,f]
    ·linarith only[A,I,C,F,M,x,l,B,lm,E,D,P,U,V,S,m,YE]
    ·linarith only[A,I,C,F,M,x,l,B,lm,E,D,P,U,V,S,m,YE]
   ·have V:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨n,d⟩:=ued (extra) D (by decide)
    rcases se E D with ⟨S,m⟩|S
    ·simp only at m
     rcases h.ubv high with ⟨O,f⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s,YL⟩|⟨O,f,YC,s,YL⟩
     ·linarith only[A,I,N,C,J,M,h.pay.floor,av,l,B,Q,lm,E,D,m,V,f]
     ·linarith only[A,I,N,C,J,F,M,x,B,Q,E,D,m,V,O,f,s]
     ·linarith only[A,I,N,J,M,x,l,Q,high.w5,lm,E,D,m,V,O,f,s]
     ·linarith only[A,I,N,C,F,M,x,l,B,lm,E,D,m,V,O,f,s]
     ·linarith only[A,I,N,C,F,M,x,l,B,lm,E,D,m,V,O,f,s]
    ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s,YL⟩|⟨O,f,YC,s,YL⟩
     ·linarith only[A,I,N,C,J,M,h.pay.floor,av,l,B,Q,lm,E,P,S,V,f]
     ·linarith only[A,I,N,C,J,F,M,x,B,Q,E,P,S,V,O,f,s]
     ·linarith only[A,I,N,J,M,x,l,Q,high.w5,lm,E,P,S,V,O,f,s]
     ·linarith only[A,I,N,C,F,M,x,l,B,lm,E,P,S,V,O,f,s]
     ·linarith only[A,I,N,C,F,M,x,l,B,lm,E,P,S,V,O,f,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   rcases hb2 E with o|⟨o,YM⟩|o
   ·linarith only[A,N,C,J,F,j,M,K,R,x,av,B,la,E,g,y,V,o]
   ·rcases ubS h.q.hp (by decide) (89) with n|n
    ·linarith only[A,F,j,M,K,R,av,yn,ya,l,B,la,E,g,y,V,o,YM,n]
    ·linarith only[A,C,J,j,YA,M,K,x,av,l,B,E,g,y,V,o,YM,n]
   ·rcases h.ubv high with ⟨n,d⟩|⟨n,d,YG,YF⟩|⟨n,d,YG,YF⟩|⟨n,d,YG,YF,Yn⟩|⟨n,d,YG,YF,Yn⟩
    ·linarith only[A,N,C,J,M,h.pay.floor,av,l,B,Q,lm,E,g,y,V,o,d]
    ·linarith only[A,N,C,J,F,M,x,B,Q,E,g,y,V,o,n,d,YF]
    ·linarith only[A,N,J,M,x,l,Q,high.w5,lm,E,g,y,V,o,n,d,YF]
    ·linarith only[A,N,C,F,M,x,l,B,lm,E,g,y,V,o,n,d,YF]
    ·linarith only[A,N,C,F,M,x,l,B,lm,E,g,y,V,o,n,d,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   rcases hb3 E with o|⟨o,YM,Ys⟩|o
   ·linarith only[A,N,C,J,F,j,M,K,R,x,av,cm,B,la,E,y,V,o]
   ·linarith only[A,C,J,j,YA,M,K,R,av,cm,Q,lm,la,E,y,V,o,YM]
   ·linarith only[A,N,C,M,R,h.pay.floor,x,av,cm,l,B,Q,lm,E,y,V,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   rcases ubV hb0 (by decide) (26) with o|o
   ·linarith only[A,N,C,J,j,YA,M,K,R,av,yn,ya,B,Q,lm,E,g,y,V]
   ·linarith only[A,N,C,J,j,YA,M,K,R,av,yn,ya,cm,B,Q,lm,y,V,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5179j (z:Site74) (J:ℚ) (b:J+512≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5179 z:=by
 have h:=pay ⟨97895237,97895237,-97774177,20968909,56224189,-77192957,-14675946,0,5894563,141308725,1409826,20774090,-31273183,769264,2987233,0,1663387⟩ (0) (1088471) ⟨by decide,by decide,by decide,jet75ek208k134⟩
 dsimp only [F5179,holds,coords,R5179,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (4353884:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75di355k20:JRulesB72 .d .psi 512 ⟨2389158661,2389158661,-2400269689,493932749,1372868887,-1866801496,-306606716,0,4000000010,4000000010,40026972,533131054,-811327312,4000000002,77356603,0,21964771⟩ 50703012 0:=by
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
  rcases cost with ⟨C,F,YK,d⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩
  ·rcases uqn (mix) C (by decide) with ⟨x,M,YC,YB⟩|⟨x,M,YC,YB,YJ⟩
   ·rcases h.vCases with V|⟨V,YF,YO,YN,YM,YL⟩
    ·rcases ubS h.q.hp (by decide) (0) with R|R
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
      ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩|⟨P,W,n,YD⟩
       ·linarith only[A,B,G,D,h.q.hK,K,O,re,U,Q,C,F,d,YB,P]
       ·linarith only[A,B,G,K,O,re,m,Q,YG,C,F,d,YB,V,P]
       ·linarith only[A,I,C,R,W,n]
       ·linarith only[A,I,C,R,W,n]
       ·linarith only[A,I,C,R,W,n]
       ·linarith only[A,I,C,R,W,n]
       ·linarith only[A,I,C,R,W,n]
      ·linarith only[A,B,G,D,K,O,S,N,re,ya,U,Q,C,F,d,YB,f]
     ·linarith only[A,B,I,G,h.b0,h.so,K,O,m,U,Q,F,d,YB,V,R]
    ·linarith only[A,B,G,K,O,S,un,ez,U,kz,C,F,d,YB,V]
   ·linarith only[A,B,G,h.q.hs,O,S,un,ue,U,Q,C,F,d,YB,YJ]
  ·rcases uhz (mix) C (by decide) with ⟨x,M⟩|⟨x,M,YC⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (255) with V|V
    ·rcases h.noGPay with R|⟨R,s⟩|R
     ·linarith only[A,J,D,h.q.hv.2,ay,az,hz.hw,C,V,R]
     ·linarith only[A,B,E,J,D,j,K,h.pay.floor,av,ez,U,Q,C,F,M,s]
     ·rcases h.ucJ with ⟨f,g⟩|⟨f,g⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩|⟨f,g,YA,o⟩
      ·linarith only[A,B,E,J,D,h.q.ha,K,av,ez,U,Q,C,F,M,R,g]
      ·linarith only[A,B,E,I,G,K,N,un,m,ez,U,C,F,M,R,g]
      ·rcases h.vCases with P|⟨P,W,n,YD,YI,YH⟩
       ·linarith only[A,B,E,J,G,D,j,K,N,m,Q,C,F,M,f,o]
       ·linarith only[A,B,E,J,G,K,S,un,U,C,F,M,YA,o,P,W]
      ·linarith only[A,B,E,I,G,D,K,N,un,m,U,Q,C,F,M,o]
      ·linarith only[A,B,E,D,K,re,un,m,ue,Q,hz.hw,C,F,M,YA,o]
      ·rcases h.zero67 with P|P|P|⟨P,W⟩|P|P|P
       ·linarith only[A,f,P]
       ·linarith only[A,g,P]
       ·linarith only[A,B,E,J,G,D,j,K,N,m,Q,C,F,M,f,P]
       ·linarith only[A,B,E,G,D,j,K,N,un,m,ue,Q,C,F,M,W]
       ·linarith only[A,B,E,J,G,D,j,K,m,Q,C,F,M,f,o,P]
       ·linarith only[A,B,E,J,G,D,j,K,N,m,Q,C,F,M,f,P]
       ·linarith only[A,B,E,J,G,D,j,K,N,m,Q,C,F,M,f,P]
      ·rcases h.vCases with P|⟨P,W,n,YD,YI,YH⟩
       ·linarith only[A,B,E,I,K,N,un,m,ue,ez,Q,C,F,M,o,P]
       ·linarith only[A,B,E,J,G,K,S,un,U,C,F,M,YA,o,P,W]
    ·linarith only[A,B,E,J,D,K,h.pay.floor,N,m,uv,ya,ez,Q,C,F,M,V]
   ·linarith only[A,B,E,J,D,um,m,rb,ez,U,Q,C,F,M,YC]
  ·obtain ⟨x,M⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with V|⟨V,YF⟩|V
   ·linarith only[A,J,D,h.q.hv.2,h.b0,h.so,az,hz.hw,C,V]
   ·linarith only[A,B,E,J,D,j,K,h.pay.floor,av,ez,U,Q,C,F,M,YF]
   ·rcases h.ucJ with ⟨R,s⟩|⟨R,s⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩|⟨R,s,YE,l⟩
    ·linarith only[A,B,E,J,D,K,av,yn,ya,ez,U,Q,C,F,M,V,s]
    ·linarith only[A,B,E,I,G,K,N,un,m,ez,U,C,F,M,V,s]
    ·linarith only[A,B,E,J,G,D,j,K,N,m,Q,C,F,M,R,l]
    ·linarith only[A,B,E,I,G,D,K,N,un,m,U,Q,C,F,M,l]
    ·linarith only[A,B,E,D,K,re,un,m,ue,Q,hz.hw,C,F,M,YE,l]
    ·linarith only[A,B,E,I,G,K,N,un,m,ez,U,C,F,M,V,l]
    ·linarith only[A,B,E,I,G,K,N,un,m,ez,U,Q,C,F,M,l]
  ·obtain ⟨x,M⟩:=ugT (mix) C (by decide)
   linarith only[A,B,E,J,D,K,um,m,rb,ez,U,Q,C,F,M]
  ·rcases uqo (mix) C (by decide) with ⟨x,M,YC⟩|⟨x,M,YC⟩|⟨x,M⟩
   ·linarith only[A,B,E,I,G,K,O,m,uk,ez,kz,YG,C,F,YC]
   ·linarith only[A,B,E,I,G,O,m,uk,ez,kz,YG,C,F,M,YC]
   ·rcases h.neg hz with V|⟨V,YF⟩
    ·linarith only[A,B,E,I,G,K,O,S,m,uk,kz,F,x,M,V]
    ·linarith only[A,B,E,I,G,K,O,um,m,ez,F,x,M,V,YF]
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
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨N,J⟩|⟨N,J,O⟩
   ·rcases hf with K|K
    ·linarith only[A,I,h.q.he.2,F,h.q.hK,P,E,B,h.pay.floor,V,x,S,R,U,D,J,K]
    ·linarith only[A,I,M,F,o,m,h.so,P,E,B,V,f,j,S,R,C,D,J,K]
   ·rcases hf with K|K
    ·linarith only[A,I,M,F,m,h.so,P,E,W,n,S,R,U,D,N,O,K]
    ·linarith only[A,I,M,F,o,m,h.so,P,E,B,V,f,j,S,R,C,D,O,K]
  ·obtain ⟨N,J,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,I,M,F,m,h.so,P,E,s,W,S,R,U,C,D,O,K]
   ·linarith only[A,I,M,F,o,m,h.so,P,E,B,V,f,j,S,R,C,D,O,K]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨N,J,O⟩|⟨N,J⟩
   ·linarith only[A,M,F,m,P,E,W,n,S,R,U,ef,gr,C,Q,J,O]
   ·linarith only[A,I,F,P,B,h.pay.floor,W,V,S,R,U,hw,gr,her,Q,N,J]
  ·obtain ⟨N,J⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,F,P,B,h.pay.floor,W,V,S,R,U,hw,gr,her,C,Q,J]
  ·obtain ⟨N,J⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,F,P,B,h.pay.floor,W,V,S,R,U,hw,gr,her,C,D,J]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[A,I,C,D,O,N,K,B,U,f,V,W,Q,P,hs,hL,wx0,wx1,wx3,E]
    ·linarith only[A,I,C,D,O,N,K,B,m,U,Q,P,hs,hL,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[A,I,C,D,O,N,K,B,U,f,V,W,Q,P,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[A,I,C,D,O,N,K,B,m,U,Q,P,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[A,I,C,D,O,N,K,B,U,f,V,W,Q,P,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[A,I,C,D,O,N,K,B,m,U,Q,P,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[A,I,C,D,O,N,K,B,J,o,j,V,W,P,hs,lmu,F,wx2,wx5,E]
    ·linarith only[A,I,D,h.q.hr,h.q.hs,K,B,J,j,s,P,hs,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[A,C,D,h.q.hv.1,O,N,K,B,J,f,V,W,n,hs,hL,lmu,F,y71,w71,S]
   ·linarith only[A,C,D,O,N,K,B,J,j,n,P,hs,rv,lmu,F,y71,w71,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YC⟩|⟨F,YC⟩|⟨F,YC⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,M,U,YE⟩|⟨C,M,U⟩|⟨C,M,U⟩|⟨C,M⟩|⟨C,M,U,YE⟩|⟨C,M,U⟩|⟨C,M,U,_⟩|⟨C,M⟩
   ·obtain ⟨YB,m,f,YH⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,d,g,hg,hw,B,C]
   ·obtain ⟨YB,m,f⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,d,g,hg,hw,B,C]
   ·obtain ⟨YB,m,f⟩:=uqj (extra) C (by decide)
    linarith only[A,D,I,d,g,K,Q,S,av,yn,ya,hg,s,hw,B,C,M,U,f]
   ·have ineq:=ex rfl rfl F C
    obtain ⟨YB,m⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (230) with W|W
    ·linarith only[A,D,O,I,d,g,K,Q,S,av,yn,ya,hg,s,B,C,M,ineq,W]
    ·linarith only[A,D,O,E,N,d,g,K,Q,x,av,s,B,F,C,M,ineq,W]
   ·obtain ⟨YB,m,f,YH⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (204) with W|W
    ·linarith only[A,D,I,d,g,K,Q,S,av,yn,ya,hg,s,B,C,M,YE,YH,W]
    ·linarith only[A,D,E,N,d,g,K,Q,x,av,s,B,F,C,M,YE,YH,W]
   ·obtain ⟨YB,m,f⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (179) with W|W
    ·rcases step53 e (0) with J|J
     ·linarith only[A,I,h.q.ha,d,g,hg,s,B,C,W,J]
     ·linarith only[A,D,O,N,I,d,K,Q,S,x,av,hg,B,la,C,U,f,J]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·linarith only[A,D,O,E,N,K,Q,x,av,ay,s,B,F,C,U,f,W,J]
     ·rcases step53 k (333) with n|n
      ·linarith only[A,D,O,I,d,g,K,Q,um,x,s,F,C,U,f,W,n]
      ·rcases h.vCases with l|⟨l,YJ,YQ,YP,YO,YN⟩
       ·linarith only[A,D,O,E,N,K,Q,x,av,ya,hg,B,C,U,f,J,n,l]
       ·linarith only[A,ya,J,YJ]
   ·obtain ⟨YB,m,f,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with W|⟨W,o,YW,YV,YM,YL⟩
    ·rcases h.ubv high with ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩
     ·linarith only[A,D,E,K,h.pay.floor,av,s,B,R,lm,F,C,M,U,f,W,P]
     ·rcases ubS h.q.hp (by decide) (170) with n|n
      ·linarith only[A,D,I,h.q.hv.2,K,x,yn,ya,B,R,F,C,M,U,f,J,V,n]
      ·rcases step53 p (1679) with l|l
       ·rcases h.ueM high with ⟨YF,YD⟩|YF|⟨YF,YD,YI,YG⟩|⟨YF,YD,YI,YG⟩
        ·linarith only[A,h.q.he.2,un,B,F,C,J,P,n,l,YD]
        ·linarith only[A,D,I,K,x,s,B,F,C,M,U,f,J,V,n,l,YF]
        ·linarith only[A,D,K,x,s,B,F,C,M,U,f,W,J,P,l,YD,YG]
        ·linarith only[A,D,K,x,B,F,C,M,U,f,W,J,P,j,l,YD,YG]
       ·linarith only[A,D,E,N,K,x,B,F,C,M,U,f,W,J,P,n,l]
     ·linarith only[A,D,N,K,x,yn,ya,B,lm,F,C,M,U,f,W,J,P,V]
     ·linarith only[A,D,E,I,K,x,s,B,lm,F,C,M,U,f,J,P,V]
     ·linarith only[A,D,E,I,K,x,s,B,lm,F,C,M,U,f,J,P,V]
    ·rcases h.ubv high with ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩
     ·linarith only[A,YM,J]
     ·linarith only[A,D,N,K,S,s,B,R,F,C,M,U,f,W,o,YL,V]
     ·linarith only[A,h.q.he.2,N,R,W,o,j]
     ·linarith only[A,s,R,W,o,P]
     ·linarith only[A,s,R,W,o,P]
   ·obtain ⟨YB,m⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨W,o⟩|W
    ·simp only at o
     rcases h.ubv high with ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩
     ·linarith only[A,D,O,E,N,K,h.pay.floor,av,s,B,R,lm,F,C,m,o,P]
     ·linarith only[A,D,O,E,N,I,K,x,B,R,F,C,m,o,J,P,V]
     ·rcases h.vCases with n|⟨n,YK,YU,YT,YS,YR⟩
      ·linarith only[A,D,O,N,K,x,yn,ya,B,lm,F,C,m,o,J,P,V,n]
      ·linarith only[A,h.q.he.2,N,R,j,n,YK]
     ·linarith only[A,D,O,E,I,K,x,s,B,lm,F,C,m,o,J,P,V]
     ·rcases ubS h.q.hp (by decide) (171) with n|n
      ·linarith only[A,D,O,I,K,x,s,B,lm,F,C,m,o,J,P,V,n]
      ·linarith only[A,D,O,E,N,K,x,s,B,high.w5,F,C,m,o,J,V,n]
    ·rcases h.ubv high with ⟨J,P⟩|⟨J,P,j,V⟩|⟨J,P,j,V⟩|⟨J,P,j,V,YA⟩|⟨J,P,j,V,YA⟩
     ·linarith only[A,D,O,E,N,K,h.pay.floor,av,s,B,R,lm,F,M,m,W,P]
     ·linarith only[A,D,O,E,N,I,K,x,B,R,F,M,m,W,J,P,V]
     ·linarith only[A,D,O,N,K,x,s,R,high.w5,lm,F,M,m,W,J,P,V]
     ·linarith only[A,D,O,E,I,K,x,s,B,lm,F,M,m,W,J,P,V]
     ·linarith only[A,D,O,E,I,K,x,s,B,lm,F,M,m,W,J,P,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,O,E,N,d,g,K,Q,S,av,yn,ya,B,R,lm,F,YC,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,O,E,N,d,g,K,Q,S,av,yn,ya,cm,B,R,lm,F,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,O,E,N,d,g,K,Q,S,av,yn,ya,B,R,lm,F,YC,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5066j (z:Site74) (J:ℚ) (b:J+1024≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5066 z:=by
 have h:=pay ⟨2389158661,2389158661,-2400269689,493932749,1372868887,-1866801496,-306606716,0,4000000010,4000000010,40026972,533131054,-811327312,4000000002,77356603,0,21964771⟩ (50703012) (0) ⟨by decide,by decide,by decide,jet75di355k20⟩
 dsimp only [F5066,holds,coords,R5066,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp959k0:MixRules62 .psi 16 ⟨520159427,260079964,-293363388,90165348,113775573,-203940781,-55395959,0,6661712,74477382,0,29189776,-60824157,38344580,9206004,1260166,0⟩ 3604997:=by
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
  rcases cost with ⟨A,O,U,YB⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩
  ·rcases uqn (mix) A (by decide) with ⟨j,J,o,f⟩|⟨j,J,o,f,YA⟩
   ·rcases h.ucJ with ⟨D,M⟩|⟨D,M⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩
    ·linarith only[B,C,F,G,K,n,P,N,x,A,O,U,f,D]
    ·linarith only[B,C,F,G,K,n,m,P,N,kz,A,O,U,f]
    ·linarith only[B,R,C,G,K,m,s,N,A,O,U,f,D,M,Q]
    ·linarith only[B,R,C,G,K,m,s,N,A,O,U,f,D,M,Q]
    ·linarith only[B,R,C,G,K,m,s,N,A,O,U,f,D,M,Q]
    ·linarith only[B,R,C,G,K,m,s,N,A,O,U,f,D,M,Q]
    ·rcases ubS h.q.hp (by decide) (0) with g|g
     ·linarith only[R,A,M,Q,g]
     ·linarith only[B,C,G,K,n,m,P,N,kz,A,O,U,f,g]
   ·linarith only[B,C,F,G,V,n,P,N,x,A,O,U,f,YA]
  ·rcases uhz (mix) A (by decide) with ⟨j,J⟩|⟨j,J,o⟩
   ·rcases h.ucJ with ⟨D,M⟩|⟨D,M⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩|⟨D,M,Q,W⟩
    ·linarith only[B,E,I,S,C,G,K,n,l,P,N,A,J,D]
    ·linarith only[B,E,I,S,C,G,K,h.limit,n,m,s,P,A,J,M]
    ·linarith only[B,E,I,C,F,d,G,K,n,m,P,N,A,J]
    ·linarith only[B,E,I,C,F,d,G,K,n,m,P,N,A,J]
    ·linarith only[B,E,I,C,F,d,G,K,n,m,P,N,A,J]
    ·linarith only[B,E,I,C,F,d,G,K,n,m,P,N,A,J]
    ·linarith only[B,E,I,C,F,d,G,K,n,m,P,N,A,J]
   ·linarith only[B,E,I,S,C,G,V,n,l,P,N,A,J,o]
  ·obtain ⟨j,J⟩:=ugc (mix) A (by decide)
   linarith only[B,E,I,S,C,G,K,V,n,l,P,N,A,J]
  ·obtain ⟨j,J⟩:=ugT (mix) A (by decide)
   rcases h.noGPay with D|⟨D,M⟩|D
   ·linarith only[B,E,I,S,F,G,K,um,m,s,N,az,A,J,D]
   ·linarith only[B,E,I,S,C,G,K,n,l,P,N,A,J,D]
   ·linarith only[B,E,I,S,C,G,K,V,n,l,P,N,A,J]
  ·rcases uqo (mix) A (by decide) with ⟨j,J,o⟩|⟨j,J,o⟩|⟨j,J⟩
   ·rcases ubS h.q.hp (by decide) (1) with D|D
    ·linarith only[F,s,x,A,D]
    ·linarith only[B,E,C,G,h.so,K,m,uk,s,kz,A,J,o,D]
   ·linarith only[B,E,I,R,C,G,m,uk,s,kz,x,A,J,o]
   ·rcases ubS h.q.hp (by decide) (3) with D|D
    ·linarith only[F,s,x,j,D]
    ·linarith only[B,E,I,R,C,G,h.so,K,m,uk,s,kz,J,D]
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
  rcases cost with ⟨A,K⟩|⟨A,K⟩|⟨A,K,U⟩|⟨A,K,U⟩|⟨A,K⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨I,D⟩|⟨I,D,M⟩
   ·rcases hf with R|R
    ·linarith only[J,F,B,E,C,P,h.so,O,h.pay.pole.1,Q,j,N,V,D,R]
    ·linarith only[J,F,B,E,h.q.hv.1,P,h.so,O,h.pay.pole.1,m,W,f,N,V,A,D,R]
   ·linarith only[J,F,B,E,C,P,h.so,O,Q,S,N,gr,her,A,M]
  ·obtain ⟨I,D,M⟩:=uet (ucN mix hp) A (by decide)
   linarith only[J,F,B,E,C,P,h.so,O,Q,S,N,gr,her,A,M]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨I,D,M⟩|⟨I,D⟩
   ·linarith only[F,B,E,C,P,h.so,O,Q,S,N,gr,her,I,D,M]
   ·linarith only[J,F,B,E,C,P,O,Q,S,N,hw,gr,her,I,D]
  ·obtain ⟨I,D⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[J,F,B,E,C,P,O,Q,S,N,hw,gr,her,A,D]
  ·obtain ⟨I,D⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[J,F,B,E,C,P,O,Q,S,N,hw,gr,her,A,D]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step S with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·linarith only[E,A,C,P,K,I,J,B,W,f,j,S,hs,hL,hX,wx0,wx3,D]
    ·linarith only[E,A,C,O,K,I,J,U,m,S,hs,hL,hX,wx0,wx3,D]
   ·rcases nu with D|D
    ·linarith only[E,A,C,P,K,I,J,B,W,f,j,S,hs,wx0,wx1,wx2,wx7,D]
    ·linarith only[E,A,C,O,K,I,J,U,m,S,hs,wx0,wx1,wx2,wx7,D]
   ·rcases nu with D|D
    ·linarith only[E,A,C,P,K,I,J,B,W,f,j,S,hs,wx0,wx1,wx2,wx7,D]
    ·rcases ubS h.q.hp (by decide) (3) with N|N
     ·rcases step53 k (1) with Q|Q
      ·linarith only[P,O,h.b0,I,S,hk,wx0,D,Q]
      ·linarith only[E,A,O,K,J,g,U,S,hk,wx0,wx1,wx2,wx7,D,N,Q]
     ·linarith only[E,A,C,O,K,I,J,U,m,hs,F,wx1,wx2,wx7,N]
   ·rcases nu with D|D
    ·linarith only[E,A,C,K,I,J,B,d,W,n,S,hs,rv,lmu,xmu,wx5,D]
    ·rcases h.vCases with N|⟨N,YE,YD,YC,YB,s⟩
     ·rcases uca nuq with Q|⟨Q,YA⟩
      ·linarith only[E,A,C,K,I,J,g,U,hs,F,wx0,wx1,wx5,D,N,Q]
      ·linarith only[E,A,C,K,I,J,l,U,n,hs,F,wx0,wx1,wx5,N]
     ·linarith only[E,A,C,K,I,J,B,hk,rv,F,wx0,wx1,wx5,N,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-48+3*U67≤yT:=by linarith only[y,um67]
   have w71:-32+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with V|V
   ·linarith only[A,C,P,K,I,J,B,W,f,j,o,hs,hL,hX,lmu,F,w71,V]
   ·rcases uca nuq with D|⟨D,x⟩
    ·linarith only[A,C,K,I,J,B,d,m,o,hk,lmu,xmu,F,w71,V,D]
    ·linarith only[A,C,K,I,J,B,U,n,o,hs,rv,xmu,F,w71,D,x]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,s⟩|⟨E,s⟩|⟨E,s⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,P,o,YR⟩|⟨C,P,o⟩|⟨C,P,o⟩|⟨C,P⟩|⟨C,P,o,YR⟩|⟨C,P,o⟩|⟨C,P,o,_⟩|⟨C,P⟩
   ·obtain ⟨n,U,S,YI⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[YJ,YA,h.q.ha,h.b0,j,hg,hw,B,C]
   ·obtain ⟨n,U,S⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[YJ,YA,h.q.ha,h.b0,j,hg,hw,B,C]
   ·obtain ⟨n,U,S⟩:=uqj (extra) C (by decide)
    linarith only[F,I,A,YJ,YA,j,M,m,av,hg,hw,B,la,C,P,S]
   ·obtain ⟨n,U⟩:=uqk (extra) C (by decide)
    rcases h.vCases with Q|⟨Q,d,YQ,YH,YP,YG⟩
    ·linarith only[F,J,I,A,D,N,j,M,m,av,hg,B,la,C,U,Q]
    ·rcases ubS h.q.hp (by decide) (7) with O|O
     ·linarith only[A,hg,B,C,d,YH,O]
     ·linarith only[D,ie,hw,B,E,Q,d,O]
   ·obtain ⟨n,U,S,YI⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (6) with Q|Q
    ·rcases h.vCases with O|⟨O,f,l,YE,YL,YO⟩
     ·linarith only[F,A,D,N,M,m,av,hg,B,la,C,P,o,YI,Q,O]
     ·linarith only[A,hg,B,C,Q,f,YE]
    ·linarith only[F,A,D,N,j,M,K,un,uv,E,C,P,o,YI,Q]
   ·obtain ⟨n,U,S⟩:=uqm (extra) C (by decide)
    rcases h.vCases with Q|⟨Q,d,YQ,YH,YP,YG⟩
    ·rcases ubS h.q.hp (by decide) (5) with O|O
     ·linarith only[F,J,A,YJ,h.b0,M,m,av,yn,ya,hg,B,la,C,P,S,O]
     ·rcases h.ueM high with ⟨R,x⟩|R|⟨R,x,YD,YF⟩|⟨R,x,YD,YF⟩
      ·linarith only[F,J,A,D,N,j,M,um,E,C,P,S,Q,O,R]
      ·linarith only[F,J,YB,D,N,M,m,av,B,E,C,P,S,Q,O,R]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
       ·linarith only[ay,x,YC]
       ·linarith only[F,J,A,D,N,j,M,m,E,C,P,S,Q,O,R]
      ·linarith only[F,J,A,D,N,j,M,m,E,C,P,S,Q,O,R]
    ·rcases ubS h.q.hp (by decide) (5) with O|O
     ·linarith only[A,hg,B,C,d,YH,O]
     ·linarith only[F,J,D,YA,N,M,K,ie,B,E,C,P,S,d,YG,O]
   ·obtain ⟨n,U,S,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with Q|⟨Q,d,YQ,YH,YP,YG⟩
    ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,l,YE⟩|⟨O,f,l,YE⟩|⟨O,f,l,YE,YL⟩|⟨O,f,l,YE,YL⟩
     ·linarith only[F,I,A,D,N,M,av,yn,ya,B,g,E,C,P,S,Q,O]
     ·linarith only[F,I,D,N,M,m,yn,ya,B,g,E,C,P,S,Q,O,l]
     ·rcases ubS h.q.hp (by decide) (5) with R|R
      ·rcases ubS h.q.hp (by decide) (4) with YC|YC
       ·linarith only[A,YA,h.q.ha,hg,g,f,YC]
       ·rcases step53 e (0) with YN|YN
        ·linarith only[D,hg,V,g,f,l,R,YN]
        ·rcases step53 k (13) with YK|YK
         ·linarith only[A,B,g,E,C,Q,f,YK]
         ·linarith only[F,I,A,D,N,M,m,E,P,n,S,Q,O,YC,YK]
      ·linarith only[F,I,D,N,M,m,high.w5,E,C,P,S,Q,O,f,R]
     ·linarith only[F,I,YB,N,M,m,ie,B,g,E,C,P,S,Q,O,f]
     ·linarith only[F,I,YB,N,M,m,ie,B,g,E,C,P,S,Q,O,f]
    ·linarith only[F,I,A,D,N,M,K,B,V,E,C,P,S,Q,d,YG]
   ·obtain ⟨n,U⟩:=ued (extra) C (by decide)
    rcases se E C with ⟨Q,d⟩|Q
    ·simp only at d
     rcases h.vCases with O|⟨O,f,l,YE,YL,YO⟩
     ·rcases h.ubv high with ⟨R,x⟩|⟨R,x,YD,YF⟩|⟨R,x,YD,YF⟩|⟨R,x,YD,YF,YS⟩|⟨R,x,YD,YF,YS⟩
      ·linarith only[F,J,I,A,D,N,M,av,yn,ya,B,g,E,C,U,O,R]
      ·linarith only[F,J,I,D,N,M,m,yn,ya,B,g,E,C,U,O,R,YD]
      ·linarith only[F,J,I,A,D,N,M,m,yn,ya,B,g,E,C,U,O,R]
      ·linarith only[F,J,I,YB,N,M,m,ie,B,g,E,C,U,O,R,x]
      ·linarith only[F,J,I,YB,N,M,m,ie,B,g,E,C,U,O,R,x]
     ·linarith only[F,J,I,A,D,N,M,K,B,V,E,C,U,O,f,YO]
    ·linarith only[F,J,I,A,D,N,M,K,m,uv,V,high.w5,E,U,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 E with W|⟨W,YM⟩|W
   ·linarith only[J,I,A,D,N,j,M,K,m,av,B,la,E,s,y2,W]
   ·linarith only[I,A,D,N,j,M,K,m,av,B,la,E,s,y2,W,YM]
   ·rcases h.vCases with n|⟨n,U,S,YI,YV,YT⟩
    ·linarith only[J,I,A,D,N,M,m,av,yn,ya,B,g,E,s,y2,W,n]
    ·linarith only[J,I,A,D,N,M,K,B,V,E,s,y2,W,n,U,YT]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 E with W|⟨W,YM,YU⟩|W
   ·linarith only[J,I,A,D,N,j,M,K,m,av,cm,B,la,E,y2,W]
   ·linarith only[A,D,N,j,M,m,av,cm,B,V,la,E,y2,W,YM,YU]
   ·linarith only[J,I,A,D,N,M,K,m,uv,cm,V,high.w5,E,y2,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases ubV hb0 (by decide) (26) with W|W
   ·linarith only[J,I,A,D,N,j,M,m,av,B,V,g,la,E,s,y2]
   ·linarith only[J,I,A,D,N,j,M,m,av,cm,B,V,g,la,y2,W]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5139 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F5139 z:=by
 have h:=pay ⟨520159427,260079964,-293363388,90165348,113775573,-203940781,-55395959,0,6661712,74477382,0,29189776,-60824157,38344580,9206004,1260166,0⟩ (3604997) ⟨by decide,by decide,by decide,cast75xp959k0⟩
 dsimp only [F5139,holds,coords,R5139,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75zk388k0:JRulesB72 .z .psi 64 ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ 0 0:=by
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
  rcases cost with ⟨B,C,U,S⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases uqn (mix) B (by decide) with ⟨N,G,V,g⟩|⟨N,G,V,g,YF⟩
   ·rcases h.vCases with M|⟨M,d,YE,YD,YC,YB⟩
    ·rcases h.cash67 with x|⟨x,YA⟩
     ·linarith only[A,D,O,h.q.hs,R,E,n,m,o,K,B,C,U,S,M]
     ·linarith only[A,D,O,R,E,n,uk,o,K,B,C,U,S,M,x]
    ·linarith only[A,D,O,R,E,h.pay.pole.1,n,W,P,s,B,C,U,S,M]
   ·linarith only[A,D,O,E,n,m,o,P,K,s,B,C,U,S,g]
  ·rcases uhz (mix) B (by decide) with ⟨N,G⟩|⟨N,G,V⟩
   ·rcases h.noGPay with M|⟨M,d⟩|M
    ·linarith only[A,D,F,I,Q,J,h.q.hv.2,R,E,um,m,K,az,B,C,M]
    ·linarith only[A,D,F,I,Q,J,f,R,h.pay.floor,o,l,ya,P,K,B,C,d]
    ·linarith only[A,D,F,I,J,f,R,h.pay.pole.1,n,av,o,P,K,B,C,M]
   ·linarith only[A,D,F,I,Q,J,f,h.pay.floor,l,ya,rb,W,P,K,B,C,G]
  ·obtain ⟨N,G⟩:=ugc (mix) B (by decide)
   linarith only[A,D,F,I,Q,J,f,R,h.pay.floor,l,ya,rb,W,P,K,B,C]
  ·obtain ⟨N,G⟩:=ugT (mix) B (by decide)
   linarith only[A,D,F,I,Q,J,f,R,h.pay.floor,l,ya,rb,W,P,K,B,C]
  ·rcases uqo (mix) B (by decide) with ⟨N,G,V⟩|⟨N,G,V⟩|⟨N,G⟩
   ·linarith only[A,D,F,O,R,E,m,uv,uk,W,s,j,B,C,G]
   ·linarith only[A,D,F,I,O,E,m,uv,uk,W,s,j,B,C,G]
   ·linarith only[A,D,F,I,O,R,E,m,uv,uk,W,s,j,C,N]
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
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,N⟩|⟨B,D,N⟩|⟨B,D⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨I,K⟩|⟨I,K,j⟩
   ·rcases hf with O|O
    ·linarith only[A,M,E,S,R,h.q.hK,P,C,h.pay.floor,U,W,x,Q,V,lf,D,O]
    ·linarith only[A,M,E,S,F,h.b0,h.so,P,J,C,n,W,o,s,Q,V,B,D,O]
   ·linarith only[A,M,E,F,h.b0,h.so,P,J,m,U,Q,V,f,gr,her,D,I]
  ·obtain ⟨I,K,j⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,M,E,F,h.b0,h.so,P,J,m,U,Q,V,f,gr,her,B,D]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨I,K,j⟩|⟨I,K⟩
   ·rcases hf with O|O
    ·linarith only[A,E,S,F,h.b0,h.so,P,J,C,n,U,Q,V,B,N,K,O]
    ·linarith only[A,E,S,F,h.b0,h.so,P,J,C,n,W,Q,V,her,N,I,K,O]
   ·linarith only[A,M,E,F,R,P,C,h.pay.floor,U,W,Q,f,hw,gr,her,N,I]
  ·obtain ⟨I,K⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,M,E,F,R,P,h.pay.floor,m,U,W,Q,f,hw,gr,her,B,N]
  ·obtain ⟨I,K⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,M,E,F,R,P,h.pay.floor,m,U,W,Q,f,hw,gr,her,B,D]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl E).1 hL
    rcases nu with F|F
    ·linarith only[A,J,C,D,O,K,N,B,I,f,j,U,V,P,hs,hX,wx0,wx1,lh,F]
    ·linarith only[A,J,C,D,s,O,K,N,B,S,W,P,hk,hX,wx0,wx1,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,J,C,D,O,K,N,B,I,f,j,U,V,P,hs,wx0,wx1,wx2,wx3,F]
    ·linarith only[A,J,C,D,s,O,K,N,B,S,W,P,hk,wx0,wx1,wx2,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,J,C,D,O,K,N,B,I,f,j,U,V,P,hs,wx0,wx1,wx2,wx3,F]
    ·linarith only[A,J,C,D,s,O,K,N,B,S,W,P,hk,wx0,wx1,wx2,wx3,F]
   ·have lz:=(logs rfl E).2 wx0
    linarith only[A,J,D,O,K,N,B,S,x,n,m,hk,rv,E,wx1,wx2,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[A,C,D,O,K,N,B,I,f,j,m,U,V,o,hs,lmu,xmu,E,y71,Q]
   ·linarith only[A,D,O,K,N,B,S,W,n,m,o,hk,rv,lmu,xmu,E,y71,Q]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,d⟩|⟨D,d⟩|⟨D,d⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,M,K,YB⟩|⟨C,M,K⟩|⟨C,M,K⟩|⟨C,M⟩|⟨C,M,K,YB⟩|⟨C,M,K⟩|⟨C,M,K,_⟩|⟨C,M⟩
   ·have lz:=(logs rfl D).1 M
    obtain ⟨o,n,YA,YE⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,S,h.q.hv.2,h.q.ha,x,l,hg,hw,B,C]
   ·obtain ⟨o,n,YA⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,S,h.q.hv.2,h.q.ha,x,l,hg,hw,B,C]
   ·have lz:=(logs rfl D).1 M
    obtain ⟨o,n,YA⟩:=uqj (extra) C (by decide)
    linarith only[A,F,I,S,x,l,O,P,E,g,hg,ie,hw,B,la,C,K,lz]
   ·obtain ⟨o,n⟩:=uqk (extra) C (by decide)
    linarith only[A,F,Q,I,J,N,x,l,O,P,E,un,g,hg,B,la,C,M]
   ·have lz:=(logs rfl D).1 M
    obtain ⟨o,n,YA,YE⟩:=uql (extra) C (by decide)
    linarith only[A,F,J,N,x,l,O,P,E,un,g,hg,B,la,C,K,YB,lz]
   ·obtain ⟨o,n,YA⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (22) with f|f
    ·linarith only[A,F,Q,N,S,x,O,P,E,un,g,hg,B,la,C,M,K,f]
    ·linarith only[A,F,Q,N,x,l,O,P,ut,uv,g,ie,B,D,C,M,K,f]
   ·have lz:=(logs rfl D).1 M
    obtain ⟨o,n,YA,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with f|⟨f,m,YH,YG,YF,YD⟩
    ·rcases h.ubv high with ⟨U,W⟩|⟨U,W,j,V⟩|⟨U,W,j,V⟩|⟨U,W,j,V,YC⟩|⟨U,W,j,V,YC⟩
     ·linarith only[A,F,I,J,O,h.pay.floor,g,ie,B,R,s,D,C,K,lz,f,W]
     ·linarith only[A,F,I,N,O,ut,yn,ya,B,R,s,D,C,K,lz,f,U,V]
     ·linarith only[A,F,I,h.q.he.2,N,O,ut,yn,ya,B,s,D,C,K,lz,f,U,V]
     ·linarith only[A,F,I,J,S,O,ut,ie,B,s,D,C,K,lz,U,W,V]
     ·linarith only[A,F,I,J,S,O,ut,ie,B,s,D,C,K,lz,U,W,V]
    ·linarith only[A,F,I,h.q.he.2,N,O,E,h.pay.floor,B,R,D,C,K,lz,f,m,YD]
   ·obtain ⟨o,n⟩:=ued (extra) C (by decide)
    rcases se D C with ⟨f,m⟩|f
    ·simp only at m
     rcases h.ubv high with ⟨U,W⟩|⟨U,W,j,V⟩|⟨U,W,j,V⟩|⟨U,W,j,V,YC⟩|⟨U,W,j,V,YC⟩
     ·linarith only[A,F,Q,I,N,O,h.pay.floor,uv,g,ie,B,R,s,D,C,m,W]
     ·linarith only[A,F,Q,I,N,O,ut,g,B,R,s,D,C,m,U,j,V]
     ·linarith only[A,F,Q,I,h.q.he.2,N,O,ut,g,B,R,s,D,C,m,U,V]
     ·linarith only[A,F,Q,I,J,S,O,ut,ie,B,s,D,C,m,U,W,V]
     ·linarith only[A,F,Q,I,J,S,O,ut,ie,B,s,D,C,m,U,W,V]
    ·linarith only[A,F,Q,I,h.q.hv.2,O,E,h.pay.floor,ut,g,ie,B,R,s,D,M,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,I,J,N,x,l,O,P,E,g,B,R,s,la,D,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,I,J,N,x,l,O,P,E,g,cm,B,R,s,la,D,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,I,J,N,x,l,O,P,E,g,B,R,s,la,D,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5074j (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5074 z:=by
 have h:=pay ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ (0) (0) ⟨by decide,by decide,by decide,jet75zk388k0⟩
 dsimp only [F5074,holds,coords,R5074,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem LF5074 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5074 z:=by
 have h:=pay ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ (0) (0) ⟨by decide,by decide,by decide,jet75zk388k0⟩
 dsimp only [F5074,holds,coords,R5074,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs1389k0:RulesSp73 .p 512 ⟨3193887816,2771411937,-3999999980,1137881814,862118301,-1999999975,-518667240,0,282445049,4000000010,0,1156608825,-744849075,3738551,109979273,44050234,28796900⟩ 1860401642:=by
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
  rcases cost with ⟨A,B,F,J⟩|⟨A,B,F,J,d⟩|⟨A,B⟩|⟨A,B,F⟩|⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩
  ·rcases h.vCases with G|⟨G,g,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨R,O⟩|⟨R,O⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩|⟨R,O,P,j⟩
    ·linarith only[D,C,h.q.hs,K,M,U,n,N,A,B,F,J,G,R]
    ·rcases ubS h.q.hp (by decide) (0) with x|x
     ·linarith only[D,C,h.q.hs,K,M,l,U,f,N,A,B,F,J,G]
     ·linarith only[D,I,C,h.b0,h.so,M,U,f,A,B,F,J,G,x]
    ·linarith only[D,I,C,K,M,U,f,N,A,B,F,J,G,O,P]
    ·linarith only[D,I,C,K,M,U,f,N,A,B,F,J,G,O,P]
    ·linarith only[D,I,C,K,M,U,f,N,A,B,F,J,G,O,P]
    ·linarith only[D,I,C,K,M,U,f,N,A,B,F,J,G,O,P]
    ·linarith only[D,I,C,K,M,U,f,N,A,B,F,J,G,O,P]
   ·linarith only[D,C,K,M,E,U,s,V,o,A,B,F,J,G]
  ·linarith only[D,C,K,E,U,n,V,N,o,A,B,F,J,d]
  ·rcases h.noGPay with G|⟨G,g⟩|G
   ·linarith only[S,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,A,G]
   ·linarith only[D,Q,W,S,C,h.q.hr,K,M,U,V,N,A,B,G]
   ·linarith only[D,Q,W,S,C,K,M,E,U,n,V,N,A,B]
  ·linarith only[D,Q,W,S,C,K,E,U,n,V,N,A,B,F]
  ·linarith only[D,Q,W,S,C,K,M,E,U,n,V,N,A,B]
  ·linarith only[D,Q,I,C,K,M,E,f,s,o,m,A,B,F]
  ·linarith only[D,Q,W,I,C,K,E,f,s,o,m,A,B,F]
  ·rcases ubS h.q.hp (by decide) (127) with G|G
   ·linarith only[h.q.hv.1,s,m,A,G]
   ·linarith only[D,Q,W,C,K,h.so,M,E,f,s,o,A,B,G]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩
  ·linarith only[h.q.hL,M,E,K,h.b0,h.so,h.cz,C,F,J,I,gr,her,B,A,sB]
  ·linarith only[h.q.hL,M,E,K,h.b0,h.so,h.cz,C,F,J,I,gr,her,A,D,sB]
  ·linarith only[M,E,K,h.b0,h.so,h.cz,C,F,J,I,gr,her,B,A,D,sB]
  ·linarith only[h.q.hL,M,E,K,h.bi,h.cz,C,F,J,I,hw,gr,her,B,A,sB]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,F⟩|⟨B,F,K,P⟩|⟨B,F,K,P⟩|⟨B,F,K⟩
   ·rcases nu with D|D
    ·linarith only[I,E,C,R,N,O,A,U,W,S,Q,hk,hL,hX,B,F,sB,D]
    ·linarith only[I,E,C,R,N,O,A,V,S,Q,hk,hL,hX,B,F,sB,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,R,N,O,A,U,W,S,Q,hk,B,F,K,P,sB,D]
    ·linarith only[I,E,C,R,N,O,A,V,S,Q,hk,B,F,K,P,sB,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,R,N,O,A,U,W,S,Q,hk,B,F,K,P,sB,D]
    ·linarith only[I,E,C,R,N,O,A,V,S,Q,hk,B,F,K,P,sB,D]
   ·linarith only[I,C,h.q.hs,h.bi,N,O,A,U,j,Q,hk,J,B,F,K,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[h.q.he.1,C,R,N,O,A,U,W,f,Q,hk,lmu,xmu,J,y,sn,sB,B]
   ·linarith only[h.q.he.1,C,R,N,O,A,V,f,Q,hk,rv,lmu,xmu,J,y,sn,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with K|⟨K,g⟩|⟨K,g⟩|⟨K,g⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,D,N,YB⟩|⟨F,D,N⟩|⟨F,D,N⟩|⟨F,D⟩|⟨F,D,N,YB⟩|⟨F,D,N⟩|⟨F,D,N,_⟩|⟨F,D⟩
   ·linarith only[n,h.q.hv.2,h.q.ha,W,V,l,hw,A,F]
   ·linarith only[n,h.q.hv.2,h.q.ha,W,V,l,hw,A,F]
   ·linarith only[B,I,n,W,V,M,E,s,av,l,j,hw,A,F,D,N,sB]
   ·linarith only[B,J,I,YE,C,W,V,M,E,s,av,l,j,A,F,D,sB]
   ·rcases ubS h.q.hp (by decide) (204) with Q|Q
    ·linarith only[B,YE,n,W,V,M,E,s,av,l,A,F,D,N,YB,sB,Q]
    ·linarith only[B,YE,C,W,V,M,E,s,av,l,j,A,F,D,N,YB,sB]
   ·rcases h.vCases with Q|⟨Q,m,o,YD,YF,YG⟩
    ·rcases ubS h.q.hp (by decide) (179) with O|O
     ·rcases step53 e (0) with YA|YA
      ·linarith only[n,h.q.ha,W,V,l,j,A,F,O,YA]
      ·linarith only[B,J,W,V,M,E,x,yn,ya,l,A,la,F,D,N,sB,Q,YA]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YA|YA
      ·linarith only[B,J,U,C,W,V,M,E,x,K,F,D,N,sB,Q,O]
      ·linarith only[B,J,U,C,W,V,M,E,x,ya,l,A,F,D,N,sB,Q,YA]
    ·linarith only[B,J,C,h.q.hv.2,W,V,M,E,l,j,A,F,D,N,sB,m,YG]
   ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,o,YD⟩|⟨Q,m,o,YD⟩|⟨Q,m,o,YD,YF⟩|⟨Q,m,o,YD,YF⟩
    ·linarith only[B,I,C,S,M,uv,av,j,A,P,lm,K,F,D,N,sn,Q]
    ·rcases ubS h.q.hp (by decide) (170) with O|O
     ·linarith only[B,I,n,S,M,s,x,yn,ya,l,A,P,F,D,N,sB,o,O]
     ·linarith only[B,I,C,S,M,s,x,j,A,K,F,D,N,sn,sB,o,O]
    ·rcases h.vCases with O|⟨O,R,f,d,YC,YH⟩
     ·linarith only[B,I,C,S,M,s,x,yn,ya,A,lm,K,F,D,N,sB,m,O]
     ·linarith only[YE,C,P,o,O,R]
    ·rcases ubS h.q.hp (by decide) (171) with O|O
     ·linarith only[B,I,S,M,s,x,l,j,A,lm,F,D,N,sB,m,o,O]
     ·linarith only[B,I,C,S,M,s,x,j,high.w5,K,F,D,N,sB,o,O]
    ·linarith only[B,I,C,S,M,s,x,j,A,lm,K,F,D,N,sB,m,o]
   ·rcases se K F with ⟨Q,m⟩|Q
    ·simp only at m
     rcases h.ubv high with ⟨O,R⟩|⟨O,R,f,d⟩|⟨O,R,f,d⟩|⟨O,R,f,d,YC⟩|⟨O,R,f,d,YC⟩
     ·linarith only[B,J,I,C,S,M,uv,av,j,A,P,lm,K,F,D,sn,O]
     ·linarith only[B,J,I,U,C,S,M,s,x,j,A,P,K,F,D,sn,R]
     ·linarith only[B,J,I,C,S,M,s,x,j,P,high.w5,K,F,D,sn,R]
     ·linarith only[B,J,I,C,S,M,s,x,j,A,lm,K,F,D,sB,R,f]
     ·linarith only[B,J,I,C,S,M,s,x,j,A,lm,K,F,D,sB,R,f]
    ·rcases h.ubv high with ⟨O,R⟩|⟨O,R,f,d⟩|⟨O,R,f,d⟩|⟨O,R,f,d,YC⟩|⟨O,R,f,d,YC⟩
     ·linarith only[B,J,I,C,S,M,uv,av,j,A,P,lm,K,D,Q,sn,O]
     ·linarith only[B,J,I,U,C,S,M,s,x,j,A,P,K,D,Q,sn,R]
     ·linarith only[B,J,I,C,S,M,s,x,j,P,high.w5,K,D,Q,sn,R]
     ·linarith only[B,J,I,C,S,M,s,x,j,A,lm,K,D,Q,sB,R,f]
     ·linarith only[B,J,I,C,S,M,s,x,j,A,lm,K,D,Q,sB,R,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,U,C,W,V,M,E,av,yn,ya,j,A,P,K,g,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,U,C,W,V,M,E,av,yn,ya,cm,j,A,P,K,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,U,C,W,V,M,E,s,av,cm,j,A,P,g,y,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5231 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 512 d E → 0≤T0 512 z d+E*z.x23):F5231 z:=by
 have h:=pay ⟨3193887816,2771411937,-3999999980,1137881814,862118301,-1999999975,-518667240,0,282445049,4000000010,0,1156608825,-744849075,3738551,109979273,44050234,28796900⟩ (1860401642) (by decide) (by decide) (by decide) cast75xs1389k0
 dsimp only [F5231,holds,coords,R5231,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xt1345k3:RulesSp73 .p 256 ⟨4000000500,4000000500,-2921484481,873760826,586981539,-1277044635,-678830266,0,258946509,4000000010,0,523808060,-216376589,4988458,0,0,36062784⟩ 1139464920:=by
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
  rcases cost with ⟨A,E,O,I⟩|⟨A,E,O,I,j⟩|⟨A,E⟩|⟨A,E,O⟩|⟨A,E⟩|⟨A,E,O⟩|⟨A,E,O⟩|⟨A,E⟩
  ·rcases h.vCases with J|⟨J,n,YB,YA,l,g⟩
   ·rcases h.ucJ with ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩|⟨Q,N,U,S⟩
    ·linarith only[D,C,h.q.hs,G,F,M,P,K,A,I,J,Q]
    ·linarith only[D,C,h.q.hs,G,F,M,P,W,K,A,I,J]
    ·linarith only[D,C,G,F,M,P,W,K,f,A,I,J,N]
    ·linarith only[D,C,G,F,M,P,W,K,f,A,I,J,N]
    ·linarith only[D,C,G,F,M,P,W,K,f,A,I,J,N]
    ·linarith only[D,C,G,F,M,P,W,K,f,A,I,J,N]
    ·linarith only[D,C,G,F,M,P,W,K,f,A,I,J,N]
   ·linarith only[D,C,G,F,M,B,P,m,x,A,I,J]
  ·linarith only[D,C,h.q.hr,G,F,B,P,s,K,A,I,j]
  ·rcases h.noGPay with J|⟨J,n⟩|J
   ·linarith only[R,h.q.hv.1,h.q.hv.2,G,F,f,hz.hw,A,J]
   ·linarith only[D,R,C,G,F,M,P,K,hz.hw,A,E,J]
   ·linarith only[D,R,C,G,F,M,B,P,K,hz.hw,A,E]
  ·linarith only[D,R,C,G,F,B,P,K,hz.hw,A,E,O]
  ·linarith only[D,R,C,h.q.hv.1,G,F,M,B,P,K,A,E]
  ·linarith only[D,o,C,G,F,M,B,P,m,V,A,O]
  ·linarith only[D,o,C,G,F,B,P,m,V,A,E,O]
  ·linarith only[D,o,C,G,F,M,B,P,m,V,A,E]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 D I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,P,Q,F,E,f,R,O,S,M,N,W,J,V⟩:=h.basics
  have K:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·linarith only[K,h.b0,h.so,h.cz,F,E,J,D,I,gr,her,B,A,sB]
  ·linarith only[K,h.b0,h.so,h.cz,F,E,J,D,I,gr,her,A,C,sB]
  ·linarith only[K,h.b0,h.cz,F,E,J,D,I,ef,gr,her,B,C,sB]
  ·linarith only[h.q.he.2,K,h.cz,F,E,J,D,I,hw,her,B,A,sB]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,J⟩|⟨B,J,Q,K⟩|⟨B,J,Q,K⟩|⟨B,J,Q⟩
   ·rcases nu with F|F
    ·linarith only[I,D,C,P,N,O,A,R,j,U,S,hs,B,J,sB,F]
    ·linarith only[I,C,h.q.hv.2,P,N,O,W,V,U,S,hs,B,J,sB,F]
   ·rcases nu with F|F
    ·linarith only[I,D,C,P,N,O,A,R,j,U,S,hs,B,K,sB,F]
    ·linarith only[I,C,h.q.hv.2,P,N,O,W,V,U,S,hs,B,K,sB,F]
   ·linarith only[I,D,C,h.q.hs,P,N,O,A,R,hs,rv,E,K,sn]
   ·linarith only[I,D,C,h.q.hs,P,N,O,A,R,hs,rv,E,Q,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[D,C,P,N,O,A,R,m,n,f,S,hs,E,y,sn,sB,B]
   ·linarith only[D,C,h.q.hr,P,N,O,A,R,f,S,hs,E,y,sn,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket j with I|⟨I,V⟩|⟨I,V⟩|⟨I,V⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,M,F,o⟩|⟨C,M,F⟩|⟨C,M,F⟩|⟨C,M⟩|⟨C,M,F,o⟩|⟨C,M,F⟩|⟨C,M,F,_⟩|⟨C,M⟩
   ·linarith only[n,h.q.hv.2,h.q.ha,R,U,j,hw,A,C]
   ·linarith only[n,h.q.hv.2,h.q.ha,R,U,j,hw,A,C]
   ·linarith only[E,n,R,U,J,B,d,j,S,hw,A,la,C,F,sB]
   ·linarith only[E,P,D,R,U,J,B,f,d,j,S,A,C,M,sB]
   ·linarith only[E,P,D,R,U,J,B,f,d,j,S,A,C,o,sB]
   ·rcases h.vCases with K|⟨K,N,Q,m,g,YA⟩
    ·rcases ubS h.q.hp (by decide) (89) with O|O
     ·linarith only[E,n,R,J,s,d,yn,ya,j,S,A,la,C,F,sB,O]
     ·linarith only[E,P,D,R,U,J,s,d,A,I,C,F,sB,K,O]
    ·linarith only[E,D,R,U,J,B,j,S,A,C,F,sB,K,N,YA]
   ·rcases h.ubv high with ⟨K,N⟩|⟨K,N,Q,m⟩|⟨K,N,Q,m⟩|⟨K,N,Q,m,g⟩|⟨K,N,Q,m,g⟩
    ·linarith only[E,D,J,f,S,A,high.w5,x,I,C,F,sn,sB,K]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·linarith only[E,J,f,s,d,j,A,W,x,C,F,sB,Q,O]
     ·linarith only[E,D,J,s,S,A,I,C,F,sB,K,N,Q,O]
    ·rcases h.vCases with O|⟨O,l,YE,YD,YC,YB⟩
     ·linarith only[E,D,J,s,yn,ya,A,x,I,C,F,sB,K,N,O]
     ·linarith only[h.q.he.2,D,W,Q,O,l]
    ·linarith only[E,D,J,s,S,A,x,I,C,F,sB,K,N,Q]
    ·linarith only[E,D,J,s,S,A,x,I,C,F,sB,K,N,Q]
   ·rcases se I C with ⟨K,N⟩|K
    ·simp only at N
     linarith only[E,D,J,B,f,S,A,high.w5,x,I,C,M,sn,sB]
    ·linarith only[E,D,J,B,f,S,A,high.w5,x,I,M,K,sn,sB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,D,R,U,J,B,f,S,A,W,la,I,V,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,D,R,U,J,B,f,cm,S,A,W,la,I,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,D,R,U,J,B,f,cm,S,A,W,la,V,y,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5229 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 256 d E → 0≤T0 256 z d+E*z.x23):F5229 z:=by
 have h:=pay ⟨4000000500,4000000500,-2921484481,873760826,586981539,-1277044635,-678830266,0,258946509,4000000010,0,523808060,-216376589,4988458,0,0,36062784⟩ (1139464920) (by decide) (by decide) (by decide) cast75xt1345k3
 dsimp only [F5229,holds,coords,R5229,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh3k0:Rules53 .a 1024 ⟨500,500,20,45,70,25,-2,0,10,-30489893,0,0,29895,0,0,0,0⟩:=by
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
  rcases cost with ⟨A,D,G,N⟩|⟨A,D,G,N,Q⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩
  ·linarith only[F,C,E,B,J,h.q.hs,M,I]
  ·linarith only[F,C,E,B,J,h.q.hs,M,I]
  ·linarith only[F,C,E,B,J,M,K,A]
  ·linarith only[F,C,E,B,J,M,K,A]
  ·linarith only[F,C,E,B,J,M,K,A]
  ·linarith only[F,C,E,B,O,P,I,A]
  ·linarith only[F,C,E,B,O,P,I,A]
  ·linarith only[F,C,E,B,O,P,I,A]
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
  rcases ucN cost hp with ⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩
  ·linarith only[K,D,J,C,h.b0,h.so,I,M,E,her]
  ·linarith only[K,D,J,C,h.b0,h.so,I,E,her,A]
  ·linarith only[K,D,J,C,h.b0,I,E,ef,her,A]
  ·linarith only[K,D,J,C,I,E,hw,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step K with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[B,D,A,I,J,Q,hk,hs,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket O with F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[J,D,A,N,f,P,O,hw,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,P,Q,R,O,B,S,C]
   ·rcases se F C with ⟨U,W⟩|U
    ·simp only at W
     linarith only[J,D,E,A,P,Q,R,O,B,S,C]
    ·linarith only[J,D,E,A,P,Q,R,O,B,S,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,j,B,S,la,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5155 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F5155 z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-30489893,0,0,29895,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast75xh3k0⟩
 dsimp only [F5155,holds,coords,R5155,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa138k2:Rules53 .f 256 ⟨36076396,24023229,-30702244,4911320,19887755,-24798935,-422684,0,9140261,10,624695,4484321,-14494153,0,986072,0,352434⟩:=by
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
  rcases cost with ⟨D,C,YD,O⟩|⟨D,C⟩|⟨tn71,C⟩
  ·rcases h.cash67 with N|⟨N,YA⟩
   ·rcases h.noGPay with J|⟨J,YC⟩|J
    ·rcases h.ucJ with ⟨V,S⟩|⟨V,S⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩
     ·linarith only[N,V]
     ·rcases step53 i (0) with I|I
      ·linarith only[A,B,h.q.hK,h.b0,E,F,l,m,R,K,D,C,O]
      ·linarith only[A,B,P,E,h.so,F,m,s,D,C,O,N,I]
     ·linarith only[A,M,E,F,m,s,R,K,D,C,O,N,S,j]
     ·linarith only[A,M,E,F,m,s,R,K,D,C,O,N,S,j]
     ·linarith only[A,M,E,F,m,s,R,K,D,C,O,N,S,j]
     ·linarith only[A,o,M,E,m,s,K,D,C,O,N,S,j,f]
     ·linarith only[A,o,B,E,m,s,K,D,C,O,N,S,j,f]
    ·linarith only[N,J]
    ·rcases step53 k (2) with V|V
     ·rcases h.ucJ with ⟨I,n⟩|⟨I,n⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩|⟨I,n,x,g⟩
      ·linarith only[N,I]
      ·rcases step53 i (0) with YB|YB
       ·linarith only[A,B,h.q.hs,h.b0,E,F,l,m,R,K,D,C,O]
       ·linarith only[A,B,P,E,h.so,F,m,s,D,C,O,N,YB]
      ·linarith only[A,M,E,F,m,s,R,K,D,C,O,N,n,x]
      ·linarith only[A,M,E,F,m,s,R,K,D,C,O,N,n,x]
      ·linarith only[A,M,E,F,m,s,R,K,D,C,O,N,n,x]
      ·linarith only[A,o,M,E,m,s,K,D,C,O,N,n,x,g]
      ·linarith only[A,o,B,E,m,s,K,D,C,O,N,n,x,g]
     ·linarith only[A,o,M,E,l,m,yn,ya,s,R,D,C,O,J,V]
   ·linarith only[A,M,E,h.so,F,re,l,R,K,D,C,O,N]
  ·rcases h.noGPay with N|⟨N,YA⟩|N
   ·linarith only[W,B,U,h.b0,h.so,az,hz.hw,D,N]
   ·linarith only[A,G,W,B,P,E,h.pay.floor,av,s,R,K,D,C,YA]
   ·rcases h.cash67 with J|⟨J,YC⟩
    ·rcases h.ucJ with ⟨V,S⟩|⟨V,S⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩|⟨V,S,j,f⟩
     ·linarith only[J,V]
     ·linarith only[A,G,o,B,E,Q,l,m,s,R,D,C,N,S]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
      ·linarith only[A,G,B,E,l,m,ay,R,K,hz.hw,D,C,j,f,I]
      ·linarith only[A,G,B,U,E,Q,l,m,R,K,hz.hw,D,C,f]
     ·linarith only[A,G,o,M,B,E,Q,l,m,R,D,C,N,f]
     ·linarith only[A,G,B,P,E,re,m,s,K,D,C,J,j,f]
     ·rcases h.zero67 with I|I|I|⟨I,n⟩|I|I|I
      ·linarith only[J,I]
      ·linarith only[S,I]
      ·linarith only[A,G,W,E,Q,l,m,s,R,K,hz.hw,D,C,I]
      ·linarith only[A,G,W,P,E,Q,m,s,R,K,D,C,J,n]
      ·linarith only[A,G,W,U,P,E,m,R,K,D,C,J,f,I]
      ·linarith only[A,G,B,U,P,E,Q,m,R,K,D,C,J,I]
      ·linarith only[A,G,B,U,P,E,Q,m,s,K,D,C,J,I]
     ·rcases h.zero67 with I|I|I|⟨I,n⟩|I|I|I
      ·linarith only[J,I]
      ·linarith only[S,I]
      ·linarith only[A,G,W,E,Q,l,m,s,R,K,hz.hw,D,C,I]
      ·linarith only[A,G,B,U,P,E,Q,m,R,K,D,C,J,n]
      ·linarith only[A,G,W,U,P,E,m,K,hz.hw,D,C,J,f,I]
      ·linarith only[A,G,B,U,P,E,Q,m,R,K,D,C,J,I]
      ·linarith only[A,G,B,U,P,E,Q,m,s,K,D,C,J,I]
    ·linarith only[A,G,W,M,B,P,E,ur,yn,ya,K,D,C,J,YC]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.noGPay with N|⟨N,YA⟩|N
   ·rcases ubS h.q.hp (by decide) (31) with J|J
    ·linarith only[B,s,d,tf,J]
    ·linarith only[A,G,M,E,F,m,uv,uk,s,kz,d,C,J]
   ·rcases ubS h.q.hp (by decide) (31) with J|J
    ·linarith only[B,s,d,tf,J]
    ·linarith only[A,G,M,E,F,av,uk,s,kz,d,C,N,YA,J]
   ·rcases ubS h.q.hp (by decide) (31) with J|J
    ·linarith only[B,s,d,tf,J]
    ·linarith only[A,G,M,E,F,m,uv,uk,s,kz,d,C,J]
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
  rcases cost with ⟨D,A⟩|⟨D,A⟩
  ·rcases hf with N|N
   ·rcases more (by omega) with E|E
    ·linarith only[J,F,I,h.bi,h.so,C,B,R,U,P,Q,M,K,A,N,E]
    ·linarith only[J,F,I,h.bi,h.so,C,B,O,M,K,S,D,A,E]
   ·rcases more (by omega) with E|E
    ·linarith only[J,F,I,h.bi,h.so,C,B,R,U,P,Q,M,K,D,A,E]
    ·linarith only[J,F,I,h.bi,h.so,C,B,O,M,K,S,D,A,E]
  ·linarith only[J,F,I,h.q.hv.2,h.bi,h.so,C,V,O,M,gr,her,D,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,P,S⟩|⟨F,O,P,S⟩|⟨F,O,P⟩
   ·rcases nu with D|D
    ·linarith only[E,C,J,N,K,B,A,U,f,s,x,V,hk,hL,F,O,D]
    ·linarith only[E,C,Q,N,K,B,A,U,j,V,hk,hL,F,O,D]
   ·rcases nu with D|D
    ·linarith only[E,C,J,N,K,B,A,U,f,s,x,V,hk,F,O,S,D]
    ·linarith only[E,C,Q,N,K,B,A,U,j,V,hk,F,O,S,D]
   ·rcases nu with D|D
    ·linarith only[E,C,J,N,K,B,A,U,f,s,x,V,hk,F,O,S,D]
    ·linarith only[E,C,Q,N,K,B,A,U,j,V,hk,F,O,S,D]
   ·rcases nu with D|D
    ·linarith only[E,C,J,N,K,B,A,g,f,m,hk,rv,lmu,I,P,D]
    ·rcases uca nuq with R|⟨R,YD⟩
     ·linarith only[E,C,Q,N,K,B,A,U,j,hk,I,F,P,D,R]
     ·rcases h.cash67 with n|⟨n,YB⟩
      ·rcases h.vCases with W|⟨W,YH,YG,YF,YE,YA⟩
       ·linarith only[E,C,N,K,B,l,U,g,m,hk,I,F,P,W]
       ·linarith only[E,C,J,N,K,B,A,hk,rv,I,F,P,W,YA]
      ·linarith only[E,C,J,N,K,B,l,f,m,hk,I,F,P,n,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,J,N,K,B,A,U,f,m,s,x,d,hs,lmu,I,y,F]
   ·rcases uca nuq with D|⟨D,o⟩
    ·linarith only[C,J,Q,N,K,B,A,j,d,hk,lmu,I,y,F,D]
    ·rcases h.vCases with R|⟨R,YD,YK,YJ,YI,YC⟩
     ·linarith only[C,J,N,K,B,l,g,m,d,hk,I,y,D,o,R]
     ·linarith only[C,J,N,K,B,A,d,hk,rv,I,y,D,o,R,YC]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with I|⟨I,n⟩|⟨I,n⟩|⟨I,n⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P⟩|⟨D,N⟩|⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P,_⟩|⟨D,N⟩
   ·linarith only[E,C,d,h.b0,h.so,x,hw,A,D]
   ·linarith only[E,C,d,h.b0,h.so,x,hw,A,D]
   ·linarith only[F,B,E,h.b0,M,K,s,g,x,hw,A,la,D,N,P]
   ·rcases ubS h.q.hp (by decide) (114) with Q|Q
    ·linarith only[B,E,C,d,h.b0,h.so,x,A,D,Q]
    ·linarith only[F,O,B,V,S,M,un,s,g,x,A,la,D,N,Q]
   ·linarith only[F,B,V,h.b0,M,K,un,g,yn,ya,x,A,la,D,N,YA]
   ·rcases ubS h.q.hp (by decide) (89) with Q|Q
    ·rcases step53 i (0) with J|J
     ·linarith only[B,E,d,h.b0,x,A,la,D,Q,J]
     ·linarith only[F,O,B,C,h.b0,M,s,g,yn,ya,x,A,la,D,P,J]
    ·rcases h.vCases with J|⟨J,W,l,f,YC,YE⟩
     ·linarith only[F,O,B,V,S,h.so,M,um,s,I,D,P,Q,J]
     ·linarith only[F,O,V,C,S,M,K,ie,A,I,D,P,Q,W,YE]
   ·rcases h.ubv high with ⟨Q,U⟩|⟨Q,U,o,m⟩|⟨Q,U,o,m⟩|⟨Q,U,o,m,YF⟩|⟨Q,U,o,m,YF⟩
    ·linarith only[F,B,C,S,h.pay.floor,g,yn,ya,A,R,j,I,D,N,P,U]
    ·rcases ubS h.q.hp (by decide) (84) with J|J
     ·linarith only[B,E,C,d,x,j,J]
     ·linarith only[F,B,C,S,s,A,R,I,D,N,P,Q,o,m,J]
    ·rcases ubS h.q.hp (by decide) (84) with J|J
     ·linarith only[B,C,d,x,j,U,J]
     ·rcases h.vCases with YB|⟨YB,YD,YJ,YI,YH,YG⟩
      ·linarith only[F,B,S,s,A,j,I,D,N,P,Q,U,m,J,YB]
      ·linarith only[B,V,R,o,YB,YD]
    ·linarith only[F,E,C,S,s,ie,A,j,I,D,N,P,Q,U,m]
    ·rcases ubS h.q.hp (by decide) (85) with J|J
     ·linarith only[E,C,x,ie,A,j,U,J]
     ·linarith only[F,S,s,ie,A,high.w5,j,I,D,N,P,Q,o,m,J]
   ·rcases se I D with ⟨Q,U⟩|Q
    ·simp only at U
     rcases h.ubv high with ⟨J,W⟩|⟨J,W,l,f⟩|⟨J,W,l,f⟩|⟨J,W,l,f,YC⟩|⟨J,W,l,f,YC⟩
     ·linarith only[F,O,B,E,C,S,h.pay.floor,g,A,R,j,I,D,U,W]
     ·linarith only[F,O,B,E,C,S,s,A,R,I,D,U,J,W,f]
     ·linarith only[F,O,B,C,S,s,A,R,high.w5,j,I,D,U,J,f]
     ·linarith only[F,O,E,C,S,s,ie,A,j,I,D,U,J,W,f]
     ·linarith only[F,O,E,C,S,s,ie,A,j,I,D,U,J,W,f]
    ·linarith only[F,O,B,E,C,S,K,h.pay.floor,g,A,R,j,I,N,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,B,V,S,M,K,un,g,A,R,j,la,I,n,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,B,V,S,M,K,un,g,cm,A,R,j,la,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,B,V,S,M,K,un,g,A,R,j,la,I,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6041 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6041 z:=by
 have h:=pay ⟨36076396,24023229,-30702244,4911320,19887755,-24798935,-422684,0,9140261,10,624695,4484321,-14494153,0,986072,0,352434⟩ ⟨by decide,by decide,by decide,cast76xa138k2⟩
 dsimp only [F6041,holds,coords,R6041,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb467k6:Rules53 .p 256 ⟨8560055,500,-17119089,2343310,6216360,-8559530,-2258076,0,4000000010,21077335,189739,1533782,-2866614,822076,95450,225302,301505⟩:=by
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
  rcases cost with ⟨C,D,M,S⟩|⟨C,D,M,S,YE⟩|⟨C,D⟩|⟨C,D,M⟩|⟨C,D⟩|⟨C,D,M⟩|⟨C,D,M⟩|⟨C,D⟩
  ·rcases h.cash67 with O|⟨O,YB⟩
   ·rcases h.vCases with N|⟨N,d,YA,n,YJ,YI⟩
    ·rcases h.ucJ with ⟨m,f⟩|⟨m,f⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩|⟨m,f,x,l⟩
     ·linarith only[O,m]
     ·rcases step53 i (0) with U|U
      ·linarith only[A,h.q.hK,J,K,E,re,o,P,C,D,M,S,O,N,U]
      ·rcases step53 k (-1) with YD|YD
       ·linarith only[A,F,B,R,g,K,E,V,uk,s,C,D,M,S,YD]
       ·linarith only[A,B,R,J,K,E,o,s,C,D,M,S,O,U,YD]
     ·linarith only[A,J,g,K,E,o,s,P,C,D,M,S,O,N,f,x]
     ·linarith only[A,J,g,K,E,o,s,P,C,D,M,S,O,N,f,x]
     ·linarith only[A,J,g,K,E,o,s,P,C,D,M,S,O,N,f,x]
     ·linarith only[A,J,g,K,E,o,s,P,C,D,M,S,O,N,f,x]
     ·linarith only[A,F,J,g,K,E,o,s,C,D,M,S,O,f,x,l]
    ·linarith only[A,h.q.hi,J,K,E,V,un,s,j,kz,C,D,M,S,N]
   ·linarith only[A,J,g,K,E,re,un,s,j,P,C,D,M,S,O]
  ·linarith only[A,J,g,E,V,re,un,s,j,P,C,D,M,S,YE]
  ·rcases h.noGPay with O|⟨O,YB⟩|O
   ·linarith only[Q,F,B,h.b0,g,az,hz.hw,C,O]
   ·linarith only[A,G,I,B,R,J,K,h.pay.floor,av,s,j,P,hz.hw,C,D,YB]
   ·rcases h.ucJ with ⟨N,d⟩|⟨N,d⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩|⟨N,d,YA,n⟩
    ·linarith only[A,G,I,B,R,J,K,av,s,j,P,hz.hw,C,D,O,d]
    ·linarith only[A,G,I,F,B,J,K,W,un,o,s,j,C,D,O,d]
    ·linarith only[A,G,I,Q,F,B,R,J,K,W,o,P,C,D,N,n]
    ·linarith only[A,G,I,F,B,J,K,W,un,o,s,j,P,C,D,n]
    ·linarith only[A,G,I,F,B,R,J,K,o,s,P,C,D,N,YA,n]
    ·rcases h.vCases with m|⟨m,f,x,l,YH,YG⟩
     ·rcases h.zero67 with U|U|U|⟨U,YF⟩|U|U|U
      ·linarith only[N,U]
      ·linarith only[d,U]
      ·linarith only[A,G,I,Q,F,B,R,J,K,W,o,P,C,D,N,U]
      ·linarith only[A,G,I,B,R,J,K,W,re,o,P,C,D,N,m,U]
      ·linarith only[A,G,I,Q,F,B,R,J,K,o,P,C,D,N,n,U]
      ·linarith only[A,G,I,Q,F,B,R,J,K,W,o,P,C,D,N,U]
      ·linarith only[A,G,I,Q,F,B,R,J,K,W,o,P,C,D,N,U]
     ·linarith only[A,G,I,Q,B,J,K,V,un,j,C,D,O,n,m,f]
    ·linarith only[A,G,I,F,B,J,K,W,un,o,s,j,P,C,D,n]
  ·linarith only[A,G,I,Q,F,B,J,um,o,rb,j,P,C,D,M]
  ·rcases h.noGPay with O|⟨O,YB⟩|O
   ·linarith only[Q,F,B,h.b0,g,az,hz.hw,C,O]
   ·linarith only[A,G,I,B,R,J,K,h.pay.floor,av,s,j,P,hz.hw,C,D,YB]
   ·linarith only[A,G,I,B,J,K,V,o,av,s,j,P,hz.hw,C,D,O]
  ·linarith only[A,G,h.q.hi,J,K,E,o,uv,uk,s,kz,YC,C,D,M]
  ·linarith only[A,G,I,h.q.hi,J,E,o,uv,uk,s,kz,YC,C,D,M]
  ·linarith only[A,G,I,h.q.hi,J,K,E,o,uv,uk,s,kz,YC,C,D]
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
  rcases ucN cost hp with ⟨C,A⟩|⟨C,A,M⟩|⟨C,A,M⟩|⟨C,A⟩
  ·rcases h.cash67 with K|⟨K,m⟩
   ·rcases hf with F|F
    ·linarith only[J,E,D,h.q.hK,R,h.so,Q,B,U,S,P,N,O,A,K,F]
    ·linarith only[J,E,I,D,R,h.so,Q,B,U,V,W,P,N,O,C,A,K,F]
   ·rcases hf with F|F
    ·linarith only[J,E,I,D,R,h.so,Q,B,S,j,P,N,O,A,K,F]
    ·linarith only[J,E,I,D,R,h.so,Q,B,f,V,W,P,N,O,C,A,K,F]
  ·linarith only[J,E,I,D,R,h.so,Q,B,U,S,P,N,O,gr,A,M]
  ·linarith only[E,I,D,R,Q,B,U,S,P,N,O,ef,gr,C,A,M]
  ·linarith only[J,E,D,R,Q,h.pay.pole.1,h.pay.floor,U,S,f,P,N,O,hw,her,C,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,I⟩|⟨E,I,K,Q⟩|⟨E,I,K,Q⟩|⟨E,I,K⟩
   ·rcases nu with D|D
    ·linarith only[F,C,S,P,N,O,A,B,V,W,f,U,R,hs,hL,hX,E,I,D]
    ·linarith only[F,C,o,P,N,O,A,m,j,U,R,hs,hL,hX,E,I,D]
   ·rcases nu with D|D
    ·linarith only[F,C,S,P,N,O,A,B,V,W,f,U,R,hs,E,I,K,Q,D]
    ·linarith only[F,C,o,P,N,O,A,m,j,U,R,hs,E,I,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[F,C,S,P,N,O,A,B,V,W,f,U,R,hs,E,I,K,Q,D]
    ·linarith only[F,C,o,P,N,O,A,m,j,U,R,hs,E,I,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[F,C,h.q.hr,P,N,O,A,B,V,n,R,hs,rv,lmu,xmu,J,K,D]
    ·linarith only[F,C,h.q.hr,P,N,O,A,B,n,R,hs,rv,J,E,I,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[C,S,P,N,O,A,B,V,W,f,s,R,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[C,o,P,N,O,A,B,x,n,s,R,hs,lmu,xmu,J,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,D,Q,g⟩|⟨E,D,Q⟩|⟨E,D,Q⟩|⟨E,D⟩|⟨E,D,Q,g⟩|⟨E,D,Q⟩|⟨E,D,Q,_⟩|⟨E,D⟩
   ·linarith only[J,YD,h.q.ha,h.b0,o,hg,hw,A,E]
   ·linarith only[J,YD,h.q.ha,h.b0,o,hg,hw,A,E]
   ·linarith only[B,F,J,h.b0,o,N,M,R,av,hg,m,hw,A,la,E,D,Q]
   ·linarith only[B,I,F,C,P,o,N,M,R,un,av,hg,m,A,la,E,D]
   ·rcases ubS h.q.hp (by decide) (102) with f|f
    ·linarith only[B,J,h.b0,N,M,R,un,av,hg,m,A,la,E,D,Q,g,f]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[B,C,h.b0,P,N,M,s,av,ay,m,A,K,E,D,Q,g,f,O]
     ·rcases h.cash67 with U|⟨U,d⟩
      ·linarith only[B,C,j,P,o,N,M,s,m,K,E,D,Q,g,f,U]
      ·linarith only[B,C,j,P,o,N,M,av,m,A,K,E,D,Q,g,f,U]
   ·rcases ubS h.q.hp (by decide) (89) with f|f
    ·linarith only[B,I,J,h.b0,N,M,R,un,av,hg,m,A,la,E,D,Q,f]
    ·rcases h.ueM high with ⟨O,S⟩|O|⟨O,S,n,V⟩|⟨O,S,n,V⟩
     ·rcases h.uCases with U|⟨U,d,YH,YM,YL⟩
      ·linarith only[B,I,C,j,P,o,N,M,m,K,E,D,Q,f,O,U]
      ·linarith only[B,I,C,J,P,o,N,M,uv,hg,m,A,E,D,Q,O,YH]
     ·rcases h.cash67 with U|⟨U,d⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
       ·linarith only[B,I,C,j,P,N,M,s,m,A,K,E,D,Q,f,O,U]
       ·linarith only[ya,O,YA]
      ·linarith only[B,I,C,j,P,N,M,av,m,A,K,E,D,Q,f,O,U]
     ·rcases ubS h.q.hp (by decide) (90) with U|U
      ·linarith only[B,I,J,P,o,N,M,s,hg,m,A,E,D,Q,O,S,U]
      ·linarith only[B,I,C,j,P,o,N,M,s,m,K,E,D,Q,O,U]
     ·linarith only[B,I,YE,J,YD,h.b0,o,N,h.pay.floor,s,hg,A,E,D,Q,O,n]
   ·rcases h.vCases with f|⟨f,YI,YQ,YP,YO,YN⟩
    ·rcases h.ubv high with ⟨O,S⟩|⟨O,S,n,V⟩|⟨O,S,n,V⟩|⟨O,S,n,V,YC⟩|⟨O,S,n,V,YC⟩
     ·rcases h.cash67 with U|⟨U,d⟩
      ·linarith only[O,U]
      ·linarith only[B,F,C,P,N,av,m,A,W,l,K,E,D,Q,f,O,d]
     ·rcases ubS h.q.hp (by decide) (85) with U|U
      ·linarith only[B,F,J,P,N,s,m,A,W,K,E,D,Q,O,S,V,U]
      ·linarith only[B,F,C,P,N,s,m,A,K,E,D,Q,f,O,S,V,U]
     ·linarith only[B,F,YE,P,N,s,yn,ya,A,l,K,E,D,Q,f,O,S,V]
     ·linarith only[B,F,C,J,P,N,s,m,A,l,K,E,D,Q,O,S,V]
     ·linarith only[B,F,C,J,P,N,s,m,A,l,K,E,D,Q,O,S,V]
    ·linarith only[B,F,j,P,N,R,h.pay.floor,m,A,W,K,E,D,Q,f,YI,YN]
   ·rcases se K E with ⟨f,YI⟩|f
    ·simp only at YI
     rcases h.ubv high with ⟨O,S⟩|⟨O,S,n,V⟩|⟨O,S,n,V⟩|⟨O,S,n,V,YC⟩|⟨O,S,n,V,YC⟩
     ·linarith only[B,I,F,C,J,P,N,h.pay.floor,av,m,A,W,l,K,E,D,S]
     ·rcases h.vCases with U|⟨U,d,YH,YM,YL,YK⟩
      ·rcases ubS h.q.hp (by decide) (85) with YA|YA
       ·rcases step53 i (0) with x|x
        ·linarith only[B,I,F,J,P,N,s,yn,ya,hg,A,E,D,O,n,V,YA,x]
        ·linarith only[B,I,F,YD,P,N,s,yn,ya,m,A,K,E,D,O,S,V,x]
       ·rcases h.ueM high with ⟨x,YG⟩|x|⟨x,YG,YJ,YF⟩|⟨x,YG,YJ,YF⟩
        ·linarith only[O,x]
        ·linarith only[B,I,F,C,P,N,s,m,A,K,E,D,O,V,U,YA,x]
        ·linarith only[B,I,F,C,P,N,s,m,A,K,E,D,O,S,U,YG,YF]
        ·linarith only[B,I,F,j,P,N,s,A,K,E,D,O,S,U,YA,YJ,YF]
      ·linarith only[B,I,F,j,P,N,R,m,A,W,K,E,D,V,U,d,YK]
     ·rcases h.vCases with U|⟨U,d,YH,YM,YL,YK⟩
      ·linarith only[B,I,F,YE,P,N,s,yn,ya,A,l,K,E,D,O,S,V,U]
      ·linarith only[YE,j,W,n,U,d]
     ·linarith only[B,I,F,C,J,P,N,s,m,A,l,K,E,D,O,S,V]
     ·linarith only[B,I,F,C,J,P,N,s,m,A,l,K,E,D,O,S,V]
    ·rcases h.ubv high with ⟨O,S⟩|⟨O,S,n,V⟩|⟨O,S,n,V⟩|⟨O,S,n,V,YC⟩|⟨O,S,n,V,YC⟩
     ·linarith only[B,I,F,C,J,P,N,h.pay.floor,av,m,A,W,l,K,D,f,S]
     ·linarith only[B,I,F,C,J,P,N,s,m,A,W,K,D,f,O,S,V]
     ·linarith only[B,I,F,j,P,N,s,m,W,high.w5,l,K,D,f,O,S,V]
     ·linarith only[B,I,F,C,J,P,N,s,m,A,l,K,D,f,O,S,V]
     ·linarith only[B,I,F,C,J,P,N,s,m,A,l,K,D,f,O,S,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,F,C,P,o,N,M,R,un,av,m,A,W,l,K,YB,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,F,C,P,o,N,M,R,un,av,cm,m,A,W,l,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,F,C,P,o,N,M,R,un,av,cm,m,A,W,l,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6049 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F6049 z:=by
 have h:=pay ⟨8560055,500,-17119089,2343310,6216360,-8559530,-2258076,0,4000000010,21077335,189739,1533782,-2866614,822076,95450,225302,301505⟩ ⟨by decide,by decide,by decide,cast76xb467k6⟩
 dsimp only [F6049,holds,coords,R6049,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb270k2:JRulesB72 .z .psi 2048 ⟨26917105,26917105,-32908974,7078363,19580912,-26659135,2461998,0,13566502,39024680,647341,3827228,-18727878,259877,2780098,331697,116924⟩ 0 0:=by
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
  rcases cost with ⟨B,E,O,N⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩
  ·rcases uqn (mix) B (by omega) with ⟨n,U,YA,YB⟩|⟨n,U,YA,YB,YH⟩
   ·rcases h.noGPay with Q|⟨Q,d⟩|Q
    ·rcases h.vCases with o|⟨o,YG,YF,YE,YD,YC⟩
     ·rcases h.ucJ with ⟨V,W⟩|⟨V,W⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩|⟨V,W,m,x⟩
      ·linarith only[lev,A,C,F,h.q.hs,M,D,ue,P,s,B,E,O,N,o,V]
      ·linarith only[lev,A,C,F,h.b0,h.so,M,D,un,l,ue,P,B,E,O,N,o]
      ·linarith only[lev,A,C,K,F,M,D,l,P,B,E,O,N,o,V,W,m]
      ·linarith only[lev,A,C,K,F,M,D,l,P,B,E,O,N,o,V,W,m]
      ·linarith only[lev,A,C,K,F,M,D,l,P,B,E,O,N,o,V,W,m]
      ·linarith only[lev,A,C,F,G,M,l,ez,P,B,E,O,N,V,W,m,x]
      ·linarith only[lev,A,C,K,M,l,ez,P,B,E,O,N,o,V,W,m,x]
     ·linarith only[lev,A,C,F,M,D,S,un,ez,j,kz,B,E,O,N,o]
    ·linarith only[lev,A,C,F,h.b0,h.so,M,D,un,ue,j,P,B,E,O,N,Q]
    ·linarith only[lev,A,C,F,h.b0,h.so,M,D,S,un,ue,j,P,B,E,O,N]
   ·linarith only[lev,A,C,F,h.b0,h.so,D,S,un,ue,j,P,B,E,O,N,YB,lev]
  ·rcases uhz (mix) B (by omega) with ⟨n,U⟩|⟨n,U,YA⟩
   ·rcases h.noGPay with Q|⟨Q,d⟩|Q
    ·linarith only[lev,A,f,G,J,h.b0,h.so,az,hz.hw,B,lev,Q]
    ·linarith only[lev,A,C,I,R,f,G,J,g,M,h.pay.floor,av,j,P,B,E,lev,d]
    ·linarith only[lev,A,C,I,R,G,J,g,M,S,un,av,j,P,B,E,lev,Q]
   ·linarith only[lev,A,C,I,R,f,G,J,g,h.pay.floor,av,rb,j,P,B,E,U,lev]
  ·obtain ⟨n,U⟩:=ugc (mix) B (by omega)
   rcases h.noGPay with Q|⟨Q,d⟩|Q
   ·linarith only[lev,A,f,G,J,h.b0,h.so,az,hz.hw,B,lev,Q]
   ·linarith only[lev,A,C,I,R,f,G,J,g,M,h.pay.floor,av,j,P,B,E,lev,d]
   ·linarith only[lev,A,C,I,R,G,J,g,M,S,un,av,j,P,B,E,lev,Q]
  ·obtain ⟨n,U⟩:=ugT (mix) B (by omega)
   linarith only[lev,A,C,I,R,f,G,J,g,M,h.pay.floor,av,rb,j,P,B,E,lev]
  ·rcases uqo (mix) B (by omega) with ⟨n,U,YA⟩|⟨n,U,YA⟩|⟨n,U⟩
   ·linarith only[lev,A,C,I,K,F,M,D,l,uv,uk,ez,s,B,E,U,lev]
   ·rcases h.noGPay with Q|⟨Q,d⟩|Q
    ·linarith only[lev,A,C,I,R,K,F,D,l,uv,uk,ez,s,B,E,U,lev]
    ·linarith only[lev,A,C,I,R,F,D,uv,av,uk,ez,kz,s,B,E,U,lev,d]
    ·linarith only[lev,A,C,I,R,K,F,D,l,uv,uk,ez,s,B,E,U,lev]
   ·linarith only[lev,A,C,I,R,K,F,M,D,l,uv,uk,ez,s,E,n,lev]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by omega) with ⟨F,K⟩|⟨F,K,V⟩
   ·rcases hf with S|S
    ·linarith only[lev,A,D,J,E,h.q.he.2,P,h.pay.floor,W,R,Q,U,o,f,O,lf,C,lev,S]
    ·linarith only[lev,A,D,J,E,h.q.he.1,I,h.b0,h.so,P,N,h.pay.pole.1,U,m,n,f,O,B,C,lev,S]
   ·linarith only[lev,A,D,J,E,I,h.b0,h.so,P,N,W,R,Q,O,gr,her,C,F,lev]
  ·obtain ⟨F,K,V⟩:=uet (ucN mix hp) B (by omega)
   linarith only[lev,A,D,J,E,h.q.he.1,I,h.b0,h.so,P,N,R,Q,O,gr,her,B,C,lev]
  ·rcases umh (ucN mix hp) B (by omega) with ⟨F,K,V⟩|⟨F,K⟩
   ·linarith only[lev,A,D,E,I,h.b0,h.so,P,N,W,R,Q,O,gr,her,B,M,K,lev]
   ·linarith only[lev,A,D,J,E,I,P,h.pay.floor,R,Q,U,j,O,hw,gr,her,M,F,lev]
  ·obtain ⟨F,K⟩:=uqh (ucN mix hp) B (by omega)
   linarith only[lev,A,D,J,E,I,P,h.pay.floor,R,Q,U,j,O,hw,gr,her,B,M,lev]
  ·obtain ⟨F,K⟩:=uqi (ucN mix hp) B (by omega)
   linarith only[lev,A,D,J,E,I,P,h.pay.floor,R,Q,U,j,O,hw,gr,her,B,C,lev]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step O with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl I).1 hL
    rcases nu with F|F
    ·linarith only[lev,A,J,C,E,S,Q,K,B,D,U,V,W,O,N,hs,xmu,wx0,wx1,lev,lh,F]
    ·linarith only[lev,A,J,C,E,S,Q,K,B,f,j,O,N,hk,xmu,wx0,wx1,lev,lh,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,C,E,S,Q,K,B,D,U,V,W,O,N,hs,xmu,wx0,wx1,wx3,lev,F]
    ·linarith only[lev,A,J,C,E,S,Q,K,B,f,j,O,N,hk,xmu,wx0,wx1,wx3,lev,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,C,E,S,Q,K,B,D,U,V,W,O,N,hs,lmu,xmu,wx0,wx3,lev,F]
    ·linarith only[lev,A,J,C,E,K,B,f,j,O,N,hk,hs,lmu,wx0,wx2,wx3,lev,F]
   ·have lz:=(logs rfl I).2 wx0
    rcases nu with F|F
    ·linarith only[lev,A,J,C,E,h.q.hs,S,Q,K,B,D,n,U,O,hk,rv,lmu,xmu,wx2,lev,F]
    ·linarith only[lev,A,J,C,E,K,B,D,m,N,hk,hs,rv,I,wx1,wx2,lev,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   rcases nu with P|P
   ·linarith only[lev,A,C,E,S,Q,K,B,D,n,U,s,V,W,o,hs,lmu,xmu,I,y71,lev,P]
   ·linarith only[lev,A,C,E,K,B,f,m,o,N,hk,hs,rv,lmu,xmu,I,y71,lev,P]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,M,V,YA⟩|⟨C,M,V⟩|⟨C,M,V⟩|⟨C,M⟩|⟨C,M,V,YA⟩|⟨C,M,V⟩|⟨C,M,V,_⟩|⟨C,M⟩
   ·have lz:=(logs rfl F).1 M
    obtain ⟨m,j,l,YC⟩:=compatibleMain67x0 (extra) C (by omega)
    linarith only[lev,A,D,h.q.hv.2,h.q.ha,g,d,hg,hw,B,C,lev]
   ·obtain ⟨m,j,l⟩:=compatibleMain67x1 (extra) C (by omega)
    linarith only[lev,A,D,h.q.hv.2,h.q.ha,g,d,hg,hw,B,C,lev]
   ·have lz:=(logs rfl F).1 M
    obtain ⟨m,j,l⟩:=uqj (extra) C (by omega)
    linarith only[lev,A,J,I,D,g,d,P,S,N,av,yn,ya,hg,x,hw,B,C,V,lev,lz]
   ·obtain ⟨m,j⟩:=uqk (extra) C (by omega)
    linarith only[lev,A,J,K,I,E,W,g,d,P,S,N,av,yn,ya,hg,x,B,C,M,lev]
   ·have lz:=(logs rfl F).1 M
    obtain ⟨m,j,l,YC⟩:=uql (extra) C (by omega)
    linarith only[lev,A,J,E,W,g,d,P,S,N,un,av,yn,ya,hg,B,C,V,YA,lev,lz]
   ·obtain ⟨m,j,l⟩:=uqm (extra) C (by omega)
    linarith only[lev,A,J,K,E,W,g,d,P,S,N,av,yn,ya,hg,x,B,C,M,V,lev]
   ·have lz:=(logs rfl F).1 M
    obtain ⟨m,j,l,_⟩:=uiO (extra) C (by omega)
    linarith only[lev,A,J,I,E,D,P,h.pay.floor,ut,av,x,B,O,lm,F,C,V,lev,lz]
   ·obtain ⟨m,j⟩:=ued (extra) C (by omega)
    rcases se F C with ⟨s,o⟩|s
    ·simp only at o
     rcases h.ubv high with ⟨R,Q⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U,YB⟩|⟨R,Q,f,U,YB⟩
     ·linarith only[lev,A,J,K,I,E,D,P,h.pay.floor,av,x,B,O,lm,F,C,o,lev,Q]
     ·linarith only[lev,A,J,K,I,E,D,P,ut,yn,ya,x,B,O,F,C,o,lev,R,U]
     ·linarith only[lev,A,J,K,I,W,P,ut,B,O,high.w5,lm,F,C,o,lev,R,Q,U]
     ·linarith only[lev,A,J,K,I,E,D,P,ut,x,B,lm,F,C,o,lev,R,Q,U]
     ·linarith only[lev,A,J,K,I,E,D,P,ut,x,B,lm,F,C,o,lev,R,Q,U]
    ·rcases h.ubv high with ⟨R,Q⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U⟩|⟨R,Q,f,U,YB⟩|⟨R,Q,f,U,YB⟩
     ·linarith only[lev,A,J,K,I,E,D,P,h.pay.floor,av,x,B,O,lm,F,M,s,lev,Q]
     ·linarith only[lev,A,J,K,I,E,D,P,ut,yn,ya,x,B,O,F,M,s,lev,R,U]
     ·linarith only[lev,A,J,K,I,W,P,ut,B,O,high.w5,lm,F,M,s,lev,R,Q,U]
     ·linarith only[lev,A,J,K,I,E,D,P,ut,x,B,lm,F,M,s,lev,R,Q,U]
     ·linarith only[lev,A,J,K,I,E,D,P,ut,x,B,lm,F,M,s,lev,R,Q,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,I,E,W,D,g,d,P,S,N,av,yn,ya,B,O,F,n,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,I,E,W,D,g,d,P,S,N,av,yn,ya,cm,B,O,F,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,I,E,W,D,g,d,P,S,N,av,yn,ya,B,O,F,n,y,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6060 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6060 z:=by
 have h:=pay ⟨26917105,26917105,-32908974,7078363,19580912,-26659135,2461998,0,13566502,39024680,647341,3827228,-18727878,259877,2780098,331697,116924⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb270k2⟩
 dsimp only [F6060,holds,coords,R6060,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb1230k0:JRulesB72 .e .psi 64 ⟨38698964,6250500,-99999980,23358232,26641883,-49999975,-14399492,0,1700998,93750010,0,10502562,-14224567,295655,1353597,0,823016⟩ 40672 289778:=by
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
  rcases cost with ⟨C,D,YF,K⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·have U:0≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by decide) with ⟨d,S,YA,R⟩|⟨d,S,YA,R,g⟩
   ·rcases h.vCases with O|⟨O,YE,YK,YJ,YI,YH⟩
    ·rcases h.ucJ with ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩
     ·linarith only[A,B,E,G,W,J,f,j,s,V,C,D,K,R,U,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
      ·rcases step53 i (0) with l|l
       ·rcases h.neg hz with x|⟨x,YG⟩
        ·linarith only[A,B,h.q.hK,G,J,f,n,V,C,D,K,R,U,O,l,x]
        ·linarith only[A,B,h.b0,G,J,re,f,n,YB,C,D,K,R,U,O,x]
       ·rcases step53 k (-1) with x|x
        ·linarith only[A,B,E,I,o,W,J,F,uk,j,D,K,d,R,U,x]
        ·linarith only[A,B,I,o,G,J,f,n,j,C,D,K,R,U,l,x]
      ·rcases step53 i (0) with l|l
       ·linarith only[A,B,G,J,h.limit,re,f,n,ya,V,C,D,K,R,U,O,YC,l]
       ·rcases step53 k (-1) with x|x
        ·linarith only[A,B,E,I,o,W,J,F,uk,j,D,K,d,R,U,x]
        ·linarith only[A,B,I,o,G,J,f,n,j,C,D,K,R,U,l,x]
     ·linarith only[A,B,G,W,J,f,n,j,V,C,D,K,R,U,O,M,P]
     ·linarith only[A,B,G,W,J,f,n,j,V,C,D,K,R,U,O,M,P]
     ·linarith only[A,B,G,W,J,f,n,j,V,C,D,K,R,U,O,M,P]
     ·linarith only[A,B,G,W,J,f,n,j,V,C,D,K,R,U,O,M,P]
     ·linarith only[A,B,G,W,J,f,n,j,V,C,D,K,R,U,O,M,P]
    ·linarith only[A,B,YD,G,J,F,f,j,s,kz,C,D,K,R,U,O]
   ·rcases step53 i (0) with O|O
    ·linarith only[A,B,E,G,W,F,f,s,V,C,D,K,R,g,U,O]
    ·rcases h.ucJ with ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩
     ·linarith only[A,B,E,G,W,f,j,s,C,D,K,R,g,U,O,Q]
     ·linarith only[A,B,E,o,G,W,f,n,j,C,D,K,R,g,U,O]
     ·linarith only[A,B,E,G,W,f,n,j,C,D,K,R,g,U,O,M,P]
     ·linarith only[A,B,E,G,W,f,n,j,C,D,K,R,g,U,O,M,P]
     ·linarith only[A,B,E,G,W,f,n,j,C,D,K,R,g,U,O,M,P]
     ·linarith only[A,B,E,G,W,f,n,j,C,D,K,R,g,U,O,M,P]
     ·linarith only[A,B,E,G,W,f,n,j,C,D,K,R,g,U,O,M,P]
  ·have U:-128≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by decide) with ⟨d,S⟩|⟨d,S,YA⟩
   ·rcases h.noGPay with O|⟨O,YE⟩|O
    ·linarith only[A,B,N,E,I,G,J,F,n,V,az,hz.hw,C,D,S,U,O]
    ·linarith only[A,B,N,I,G,J,f,j,s,V,hz.hw,C,D,S,U,O]
    ·rcases h.ucJ with ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩|⟨Q,M,P,m⟩
     ·linarith only[A,B,N,I,G,J,f,j,s,V,hz.hw,C,D,S,U,Q]
     ·linarith only[A,B,N,YD,G,J,h.limit,f,n,uv,j,s,C,D,S,U,M]
     ·linarith only[A,B,N,E,I,G,J,f,n,s,V,hz.hw,C,D,S,U]
     ·linarith only[A,B,N,E,I,o,G,J,f,n,j,V,C,D,S,U]
     ·linarith only[A,B,N,E,I,o,G,J,f,n,j,V,C,D,S,U]
     ·linarith only[A,B,N,E,I,G,J,f,n,s,V,hz.hw,C,D,S,U]
     ·rcases step53 a (0) with YC|YC
      ·linarith only[A,B,N,o,G,J,re,f,n,av,ue,C,D,S,U,P,YC]
      ·linarith only[A,B,N,E,I,G,J,f,n,s,V,hz.hw,C,D,S,U]
   ·linarith only[A,B,N,I,G,F,f,j,s,V,hz.hw,C,D,S,YA,U]
  ·have U:-256≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨d,S⟩:=ugc (mix) C (by decide)
   linarith only[A,B,N,I,G,J,F,re,n,j,V,hz.hw,C,D,S,U]
  ·have U:-256≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨d,S⟩:=ugT (mix) C (by decide)
   linarith only[A,B,N,E,I,o,G,J,F,f,s,V,C,D,S,U]
  ·have U:-256≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by decide) with ⟨d,S,YA⟩|⟨d,S,YA⟩|⟨d,S⟩
   ·linarith only[A,B,N,YD,G,W,J,F,n,uk,j,YB,C,D,YA,U]
   ·linarith only[A,B,N,YD,G,W,F,n,uk,j,YB,C,D,S,YA,U]
   ·rcases ubS h.q.hp (by decide) (15) with O|O
    ·linarith only[A,E,j,YB,d,O]
    ·linarith only[A,B,N,YD,G,W,J,F,n,j,kz,YB,D,S,U,O]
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
  have Q:-256≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,P⟩|⟨C,D,P⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨K,F⟩|⟨K,F,M⟩
   ·rcases hf with I|I
    ·linarith only[A,E,V,J,h.q.hK,O,f,N,B,x,S,U,R,D,F,Q,I]
    ·linarith only[A,E,s,o,O,f,N,B,n,j,m,S,U,R,C,D,F,Q,I]
   ·rcases hf with I|I
    ·linarith only[A,E,V,J,O,f,N,B,W,S,U,R,D,K,M,Q,I]
    ·linarith only[A,E,s,o,O,f,N,B,n,j,m,S,U,R,C,D,M,Q,I]
  ·obtain ⟨K,F,M⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with I|I
   ·linarith only[A,E,V,J,O,f,N,B,W,S,U,R,C,D,M,Q,I]
   ·linarith only[A,E,s,o,O,f,N,B,n,j,m,S,U,R,C,D,M,Q,I]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨K,F,M⟩|⟨K,F⟩
   ·linarith only[A,h.b0,O,f,N,B,W,S,U,R,gr,her,C,P,F,M,Q]
   ·linarith only[A,E,J,h.b0,O,N,B,W,S,R,hw,ef,gr,P,K,F,Q]
  ·obtain ⟨K,F⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,E,V,J,O,N,B,W,S,R,hw,ef,gr,C,P,F,Q]
  ·obtain ⟨K,F⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,E,V,J,O,N,B,W,S,R,hw,ef,gr,C,D,F,Q]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step W with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 C
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 C
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (33) with P|P
     ·linarith only[A,E,h.q.hv.1,N,J,K,B,U,j,m,W,Q,hk,hL,wx0,wx1,wx3,O,F,P]
     ·linarith only[A,E,I,S,N,J,K,B,U,Q,hk,hL,C,wx1,wx3,O,P]
    ·linarith only[A,E,S,V,N,J,K,B,U,W,Q,hk,hL,wx0,wx1,wx3,O,F]
   ·rcases nu with F|F
    ·linarith only[A,E,I,N,J,K,B,U,n,j,m,W,Q,hk,wx0,wx1,wx3,wx7,O,F]
    ·linarith only[A,E,S,V,N,J,K,B,U,W,Q,hk,wx0,wx1,wx3,wx7,O,F]
   ·rcases nu with F|F
    ·linarith only[A,E,I,N,J,K,B,U,n,j,m,W,Q,hk,wx0,wx1,wx3,wx7,O,F]
    ·linarith only[A,E,S,V,N,J,K,B,U,W,Q,hk,wx0,wx1,wx3,wx7,O,F]
   ·rcases nu with F|F
    ·linarith only[A,E,I,S,N,J,K,B,x,s,j,m,Q,hk,lmu,C,wx2,wx5,O,F]
    ·rcases uca nuq with P|⟨P,g⟩
     ·linarith only[A,E,S,V,N,J,K,B,U,Q,hk,C,wx0,wx2,wx5,O,F,P]
     ·linarith only[A,E,I,h.q.hs,N,J,K,B,U,Q,hk,rv,C,wx0,wx2,wx5,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with f|f
   ·linarith only[A,I,h.q.hv.1,N,J,K,B,n,j,m,o,Q,hs,hL,lmu,C,y71,w71,O,f]
   ·linarith only[A,I,N,J,K,B,U,d,o,Q,hs,rv,lmu,C,y71,w71,O,f]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,M,N,YA⟩|⟨D,M,N⟩|⟨D,M,N⟩|⟨D,M⟩|⟨D,M,N,YA⟩|⟨D,M,N⟩|⟨D,M,N,_⟩|⟨D,M⟩
   ·have R:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j,U,YG⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,J,YC,h.q.ha,h.b0,f,hg,hw,C,D]
   ·have R:0≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j,U⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,J,YC,h.q.ha,h.b0,f,hg,hw,C,D]
   ·have R:-128≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j,U⟩:=uqj (extra) D (by decide)
    linarith only[A,I,J,f,K,B,av,yn,ya,hg,m,hw,C,la,D,M,N,U,R]
   ·have R:-128≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (28) with Q|Q
    ·linarith only[A,I,O,J,YC,f,K,B,un,av,hg,C,la,D,M,j,R,Q]
    ·rcases step53 k (35) with W|W
     ·linarith only[A,I,O,J,h.b0,f,K,un,d,m,F,D,M,j,R,Q,W]
     ·linarith only[A,I,O,S,P,f,K,B,d,m,F,D,M,j,R,Q,W]
   ·have R:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j,U,YG⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (25) with Q|Q
    ·linarith only[A,I,J,f,K,B,un,av,hg,m,C,la,D,M,YA,YG,R,Q]
    ·linarith only[A,I,E,S,P,f,K,B,d,m,F,D,M,YA,YG,R,Q]
   ·have R:0≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j,U⟩:=uqm (extra) D (by decide)
    rcases h.vCases with Q|⟨Q,g,YL,YI,YK,YF⟩
    ·rcases ubS h.q.hp (by decide) (22) with W|W
     ·rcases step53 i (0) with V|V
      ·linarith only[A,I,O,J,h.b0,K,B,d,yn,ya,hg,C,la,D,N,U,R,W,V]
      ·linarith only[A,I,O,J,h.b0,f,K,B,d,hg,m,C,la,D,N,U,R,V]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[A,I,O,E,S,P,K,B,d,ay,C,F,D,N,U,R,Q,W,V]
      ·linarith only[A,I,O,E,P,f,K,B,d,ya,hg,m,C,D,N,U,R,Q,V]
    ·rcases ubS h.q.hp (by decide) (22) with W|W
     ·linarith only[A,h.q.he.2,hg,C,D,g,YI,W]
     ·linarith only[A,I,O,S,P,K,B,m,C,F,D,N,U,R,Q,g,YF,W]
   ·have R:-128≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j,U,_⟩:=uiO (extra) D (by decide)
    rcases h.vCases with Q|⟨Q,g,YL,YI,YK,YF⟩
    ·rcases h.ubv high with ⟨W,s⟩|⟨W,s,YB,YE⟩|⟨W,s,YB,YE⟩|⟨W,s,YB,YE,YJ⟩|⟨W,s,YB,YE,YJ⟩
     ·linarith only[A,I,E,P,K,av,m,C,o,lm,F,D,M,N,U,R,Q,W]
     ·rcases ubS h.q.hp (by decide) (21) with V|V
      ·rcases step53 i (0) with YD|YD
       ·linarith only[A,I,J,P,K,un,d,yn,ya,hg,C,D,M,N,U,R,YB,V,YD]
       ·linarith only[A,I,J,P,K,un,d,m,C,o,F,D,M,N,U,R,s,YD]
      ·linarith only[A,I,E,S,P,K,un,d,C,F,D,M,N,U,R,Q,s,V]
     ·rcases ubS h.q.hp (by decide) (20) with V|V
      ·linarith only[A,h.q.he.2,YC,h.q.ha,hg,lm,s,V]
      ·linarith only[A,I,S,P,K,un,d,yn,ya,C,lm,F,D,M,N,U,R,Q,s]
     ·rcases ubS h.q.hp (by decide) (22) with V|V
      ·linarith only[A,I,E,P,K,un,d,m,C,lm,F,D,M,N,U,R,Q,s]
      ·linarith only[A,I,E,P,K,un,d,m,high.w5,F,D,M,N,U,R,Q,V]
     ·linarith only[A,I,E,P,K,un,d,m,C,lm,F,D,M,N,U,R,Q,s]
    ·linarith only[A,I,S,P,K,B,m,C,o,F,D,M,N,U,R,Q,g,YF]
   ·have R:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨l,j⟩:=ued (extra) D (by decide)
    rcases se F D with ⟨Q,g⟩|Q
    ·simp only at g
     linarith only[A,I,O,E,S,P,K,B,d,m,C,o,lm,F,D,j,g,R]
    ·linarith only[A,I,O,E,S,P,K,B,d,m,C,o,lm,F,M,j,Q,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,eSpec] at R
   rcases hb2 F with n|⟨n,YH⟩|n
   ·linarith only[A,O,E,J,P,f,K,B,av,m,C,la,F,x,y,y2,R,n]
   ·linarith only[A,E,J,P,f,K,B,av,m,C,la,F,x,y,y2,R,n,YH]
   ·linarith only[A,O,E,S,P,K,B,d,m,C,o,lm,F,x,y,y2,R,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,eSpec] at R
   rcases hb3 F with n|⟨n,YH,YM⟩|n
   ·linarith only[A,O,E,J,P,f,K,B,av,cm,m,C,la,F,y,y2,R,n]
   ·linarith only[A,E,J,P,f,K,B,av,cm,m,C,la,F,y,y2,R,n,YH]
   ·linarith only[A,O,E,S,P,K,B,d,cm,m,C,o,lm,F,y,y2,R,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,eSpec] at R
   linarith only[A,O,E,S,P,f,K,B,av,cm,m,C,lm,la,x,y,y2,R]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6071 (z:Site74) (J:ℚ) (b:J+256≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6071 z:=by
 have h:=pay ⟨38698964,6250500,-99999980,23358232,26641883,-49999975,-14399492,0,1700998,93750010,0,10502562,-14224567,295655,1353597,0,823016⟩ (40672) (289778) ⟨by decide,by decide,by decide,jet76eb1230k0⟩
 dsimp only [F6071,holds,coords,R6071,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (1159112:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb295k58:JRulesB72 .e .psi 256 ⟨4000000500,4000000500,-3805034174,790037622,2337363345,-3127400828,-576438634,0,118674062,-41420296,57952305,880462325,-1275056433,3961585,124270097,0,71734148⟩ 0 33165021:=by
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
  rcases cost with ⟨E,G,YH,f⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·have S:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YD,j,YF,YG⟩|⟨YD,j,YF,YG,YI⟩
   ·rcases ubS h.q.hp (by decide) (1) with U|U
    ·rcases h.noGPay with R|⟨R,n⟩|R
     ·rcases h.ucJ with ⟨J,V⟩|⟨J,V⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩
      ·linarith only[A,C,D,M,P,d,ue,m,N,YB,E,G,f,S,J]
      ·linarith only[A,C,D,B,M,P,d,W,m,N,YB,E,G,f,S]
      ·linarith only[A,C,O,D,M,P,W,ez,N,E,G,f,S,J,V,s]
      ·linarith only[A,C,O,D,M,P,W,ez,N,E,G,f,S,J,V,s]
      ·linarith only[A,C,O,D,M,P,W,ez,N,E,G,f,S,J,V,s]
      ·linarith only[A,C,O,D,B,M,W,N,E,G,f,S,J,V,s,l]
      ·linarith only[A,C,O,D,B,M,W,N,E,G,f,S,J,V,s,l]
     ·linarith only[A,C,D,M,P,d,ue,m,N,YB,E,G,f,S,R]
     ·rcases h.ucJ with ⟨J,V⟩|⟨J,V⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩|⟨J,V,s,l⟩
      ·linarith only[A,C,D,M,P,d,ue,m,N,YB,E,G,f,S,J]
      ·linarith only[A,C,D,B,M,P,d,W,m,N,YB,E,G,f,S]
      ·linarith only[A,C,O,D,M,P,W,ez,N,E,G,f,S,J,V,s]
      ·linarith only[A,C,O,D,M,P,W,ez,N,E,G,f,S,J,V,s]
      ·linarith only[A,C,O,D,M,P,W,ez,N,E,G,f,S,J,V,s]
      ·linarith only[A,C,O,D,B,M,W,N,E,G,f,S,J,V,s,l]
      ·linarith only[A,C,O,D,B,M,W,N,E,G,f,S,J,V,s,l]
    ·linarith only[A,C,D,o,h.b0,h.so,M,P,W,uv,ez,E,G,f,S,U]
   ·linarith only[A,C,D,P,h.pay.pole.1,d,ue,m,N,YB,E,G,f,YG,S]
  ·have S:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YD,j⟩|⟨YD,j,YF⟩
   ·rcases h.ucJ with ⟨U,g⟩|⟨U,g⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩|⟨U,g,YE,YC⟩
    ·linarith only[A,C,F,Q,B,o,K,M,h.pay.floor,av,m,N,E,G,S,g]
    ·linarith only[A,C,F,D,M,I,d,W,uv,rb,ez,m,E,G,S,g]
    ·linarith only[A,C,F,Q,D,B,K,M,I,W,N,E,G,S,U,YC]
    ·rcases step53 p (1752) with R|R
     ·rcases h.zero67 with J|J|J|⟨J,V⟩|J|J|J
      ·linarith only[A,U,J]
      ·linarith only[A,g,J]
      ·linarith only[A,C,F,Q,D,B,K,M,I,W,N,E,G,S,U,J]
      ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,V]
      ·linarith only[A,C,F,D,B,K,M,W,yn,ya,N,E,G,S,U,YC,J]
      ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,J]
      ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,J]
     ·linarith only[A,C,F,D,B,K,M,d,W,m,N,E,G,S,R]
    ·linarith only[A,C,F,D,B,M,re,W,yn,ya,N,E,G,S,U,YE,YC]
    ·rcases step53 p (1258) with R|R
     ·rcases h.zero67 with J|J|J|⟨J,V⟩|J|J|J
      ·linarith only[A,U,J]
      ·linarith only[A,g,J]
      ·linarith only[A,C,F,Q,D,B,K,M,I,W,N,E,G,S,U,J]
      ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,V]
      ·linarith only[A,C,F,D,B,K,M,W,N,hz.hw,E,G,S,U,YC,J]
      ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,J]
      ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,J]
     ·linarith only[A,C,F,D,B,M,d,W,m,N,hz.hw,E,G,S,R]
    ·rcases h.zero67 with R|R|R|⟨R,n⟩|R|R|R
     ·linarith only[A,U,R]
     ·linarith only[A,g,R]
     ·linarith only[A,C,F,Q,D,B,K,M,I,W,N,E,G,S,U,R]
     ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,n]
     ·linarith only[A,C,F,Q,D,B,K,M,W,N,E,G,S,U,YC,R]
     ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,R]
     ·linarith only[A,C,F,D,B,K,M,I,d,W,ue,N,E,G,S,R]
   ·rcases h.noGPay with U|⟨U,g⟩|U
    ·linarith only[A,Q,B,o,h.b0,h.so,az,hz.hw,E,U]
    ·linarith only[A,C,F,Q,B,o,K,h.pay.floor,av,m,N,E,G,j,S,g]
    ·rcases h.ucJ with ⟨R,n⟩|⟨R,n⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩
     ·linarith only[A,C,F,Q,B,o,K,av,m,N,E,G,j,S,U,n]
     ·linarith only[A,C,F,O,D,I,d,W,ez,m,E,G,j,S,U,n]
     ·linarith only[A,C,F,Q,D,B,K,I,W,N,E,G,j,S,R,x]
     ·linarith only[A,C,F,O,D,B,I,d,W,m,N,E,G,j,S,x]
     ·linarith only[A,C,F,B,d,W,ue,m,N,hz.hw,E,G,j,S,YA,x]
     ·rcases h.zero67 with J|J|J|⟨J,V⟩|J|J|J
      ·linarith only[A,R,J]
      ·linarith only[A,n,J]
      ·linarith only[A,C,F,Q,D,B,K,I,W,N,E,G,j,S,R,J]
      ·linarith only[A,C,F,D,B,K,I,d,W,ue,N,E,G,j,S,V]
      ·linarith only[A,C,F,D,B,K,W,N,hz.hw,E,G,j,S,R,x,J]
      ·linarith only[A,C,F,D,B,K,I,d,W,ue,N,E,G,j,S,J]
      ·linarith only[A,C,F,D,B,K,I,d,W,ue,N,E,G,j,S,J]
     ·rcases h.zero67 with J|J|J|⟨J,V⟩|J|J|J
      ·linarith only[A,R,J]
      ·linarith only[A,n,J]
      ·linarith only[A,C,F,Q,D,B,K,I,W,N,E,G,j,S,R,J]
      ·linarith only[A,C,F,D,B,K,I,d,W,ue,N,E,G,j,S,V]
      ·linarith only[A,C,F,Q,D,B,K,W,N,E,G,j,S,R,x,J]
      ·linarith only[A,C,F,D,B,K,I,d,W,ue,N,E,G,j,S,J]
      ·linarith only[A,C,F,D,B,K,I,d,W,ue,N,E,G,j,S,J]
  ·have S:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with U|⟨U,g⟩|U
   ·linarith only[A,Q,B,o,h.b0,h.so,az,hz.hw,E,U]
   ·linarith only[A,C,F,Q,B,o,K,M,h.pay.floor,av,m,N,E,G,S,g]
   ·rcases h.ucJ with ⟨R,n⟩|⟨R,n⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩|⟨R,n,YA,x⟩
    ·linarith only[A,C,F,Q,B,o,K,M,av,m,N,E,G,S,U,n]
    ·linarith only[A,C,F,O,D,M,I,d,W,ez,m,E,G,S,U,n]
    ·linarith only[A,C,F,Q,D,B,K,M,I,W,N,E,G,S,R,x]
    ·linarith only[A,C,F,O,D,B,M,I,d,W,m,N,E,G,S,x]
    ·linarith only[A,C,F,B,M,d,W,ue,m,N,hz.hw,E,G,S,YA,x]
    ·linarith only[A,C,F,O,D,M,I,d,W,ez,m,E,G,S,U,x]
    ·linarith only[A,C,F,O,D,M,I,d,W,ez,m,N,E,G,S,x]
  ·have S:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugT (mix) E (by decide)
   linarith only[A,C,F,Q,B,o,M,h.pay.pole.1,W,rb,m,N,E,G,S]
  ·have S:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YD,j,YF⟩|⟨YD,j,YF⟩|⟨YD,j⟩
   ·linarith only[A,C,F,O,D,h.b0,h.so,M,P,W,uk,ez,YB,E,G,S]
   ·linarith only[A,C,F,O,D,h.b0,h.so,P,W,uk,ez,YB,E,G,j,S]
   ·linarith only[A,C,F,O,D,h.b0,h.so,M,P,W,uk,ez,YB,G,YD,S]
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
  have R:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,Q⟩|⟨C,E,Q⟩|⟨C,E⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨O,P⟩|⟨O,P,n⟩
   ·rcases hf with M|M
    ·linarith only[A,J,B,F,K,h.q.hK,N,h.pay.floor,U,x,W,S,V,lf,E,R,M]
    ·linarith only[A,J,B,F,h.q.hv.1,j,f,N,I,D,W,o,s,S,V,C,E,R,M]
   ·rcases hf with M|M
    ·linarith only[A,J,B,F,K,j,f,N,I,U,x,S,V,E,O,R,M]
    ·linarith only[A,J,B,F,j,f,N,I,D,U,W,o,s,S,V,C,E,R,M]
  ·obtain ⟨O,P,n⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with M|M
   ·linarith only[A,J,B,F,K,j,f,N,I,U,x,S,V,C,E,R,M]
   ·rcases h.far1 V more C with m|m
    ·linarith only[A,J,B,F,j,f,N,I,D,U,W,o,s,S,V,C,E,R,M]
    ·linarith only[A,J,B,F,j,f,N,I,D,U,W,o,s,S,C,E,R,M,m]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨O,P,n⟩|⟨O,P⟩
   ·linarith only[A,B,F,K,j,f,N,I,U,x,S,gr,her,C,Q,P,R]
   ·linarith only[A,J,B,F,K,N,D,h.pay.floor,U,W,S,hw,gr,her,Q,O,R]
  ·obtain ⟨O,P⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,J,B,F,K,N,D,h.pay.floor,U,W,S,hw,gr,her,C,Q,R]
  ·obtain ⟨O,P⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,J,B,F,K,N,D,h.pay.floor,U,W,S,hw,gr,her,C,E,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step f with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,Q,P,O,N,C,B,x,d,g,f,hs,hL,wx0,wx1,S,J]
    ·linarith only[A,K,E,F,P,O,N,C,B,o,n,f,hs,hL,wx0,wx1,S,J]
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,Q,P,O,N,C,B,x,d,g,f,hs,wx0,wx1,wx3,S,J]
    ·linarith only[A,K,E,F,P,O,N,C,B,o,n,f,hs,wx0,wx1,wx3,S,J]
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,Q,P,O,N,C,B,x,d,g,f,hs,wx0,wx1,wx3,S,J]
    ·linarith only[A,K,E,F,P,O,N,C,B,o,n,f,hs,wx0,wx1,wx3,S,J]
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,P,O,N,C,B,o,x,ue,hs,rv,lmu,I,wx2,S,J]
    ·rcases uca nuq with W|⟨W,YC⟩
     ·linarith only[A,K,E,F,P,O,N,C,B,o,n,hs,I,wx0,wx2,S,J,W]
     ·rcases h.vCases with V|⟨V,YG,YF,YE,YD,YA⟩
      ·rcases step53 k (0) with U|U
       ·linarith only[A,K,E,Q,P,O,N,C,re,l,uk,hk,I,wx0,wx2,S,U]
       ·linarith only[A,K,E,F,N,C,B,ue,hk,I,wx0,wx2,S,V,U]
      ·rcases ubS h.q.hp (by decide) (0) with U|U
       ·linarith only[A,E,rv,V,U]
       ·linarith only[A,K,E,F,h.q.hv.2,P,O,N,C,B,hs,I,wx0,wx2,S,YA,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have S:=rest3 (by omega)
   norm_num[urn,eSpec] at S
   rcases nu with m|m
   ·linarith only[A,E,F,Q,P,O,N,C,B,x,d,g,s,hs,hL,lmu,I,y71,S,m]
   ·rcases uca nuq with J|⟨J,j⟩
    ·linarith only[A,E,F,P,O,N,C,l,n,s,ie,hs,lmu,I,y71,S,m,J]
    ·rcases h.vCases with W|⟨W,YC,YJ,YI,YH,YB⟩
     ·rcases step53 k (0) with V|V
      ·linarith only[A,E,Q,P,O,N,C,re,l,uk,s,hk,I,y71,S,J,j,V]
      ·linarith only[A,E,F,N,C,B,ue,s,hk,I,y71,S,J,j,W,V]
     ·linarith only[A,E,F,P,O,N,C,B,s,hs,rv,I,y71,S,J,j,W,YB]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,l⟩|⟨J,l⟩|⟨J,l⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V⟩|⟨D,P⟩|⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V,_⟩|⟨D,P⟩
   ·have W:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB,YG,YN⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,I,YD,f,YE,hg,hw,C,D]
   ·have W:0≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB,YG⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,I,YD,f,YE,hg,hw,C,D]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB,YG⟩:=uqj (extra) D (by decide)
    linarith only[A,K,B,F,f,O,M,E,s,av,hg,hw,C,la,D,P,V,W]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (114) with U|U
    ·linarith only[A,B,F,I,YD,f,YE,hg,C,D,U]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·rcases h.vCases with j|⟨j,YK,YU,YT,YS,YJ⟩
      ·linarith only[A,K,N,B,Q,f,O,M,s,av,hg,C,la,D,P,W,U,j]
      ·linarith only[A,K,N,B,Q,I,f,YE,O,M,E,hg,C,D,P,W,YK,YJ]
     ·linarith only[A,K,N,B,Q,f,YE,O,M,E,s,uv,ya,hg,C,D,P,W,S]
   ·have W:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB,YG,YN⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with U|U
    ·linarith only[A,K,B,Q,F,f,O,M,E,s,av,hg,C,la,D,P,YH,W]
    ·linarith only[A,K,B,Q,I,f,YE,O,M,E,uv,J,D,P,YH,W,U]
   ·have W:0≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB,YG⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with U|U
    ·rcases step53 i (0) with S|S
     ·linarith only[A,B,F,YD,f,hg,C,la,D,U,S]
     ·rcases ubS h.q.hp (by decide) (88) with j|j
      ·linarith only[A,B,F,I,YD,f,YE,hg,C,D,j]
      ·rcases step53 k (165) with g|g
       ·linarith only[A,F,I,f,YE,ie,D,j,g]
       ·linarith only[A,K,N,B,I,O,M,E,av,C,J,V,x,W,S,j,g]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with S|S
     ·rcases h.vCases with j|⟨j,YK,YU,YT,YS,YJ⟩
      ·linarith only[A,K,N,B,Q,f,YE,O,M,s,av,C,J,D,V,W,U,j]
      ·linarith only[A,K,N,Q,I,O,M,E,ie,C,J,D,V,W,U,YK,YJ]
     ·linarith only[A,K,N,B,Q,f,YE,O,M,E,s,uv,ya,hg,C,D,V,W,S]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB,YG,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨U,m⟩|⟨U,m,YF,YC⟩|⟨U,m,YF,YC⟩|⟨U,m,YF,YC,YV⟩|⟨U,m,YF,YC,YV⟩
    ·linarith only[A,K,B,I,O,h.pay.floor,uv,av,C,R,lm,J,D,P,V,W,m]
    ·rcases step53 p (834) with S|S
     ·rcases ubS h.q.hp (by decide) (84) with j|j
      ·linarith only[A,B,F,I,YD,hg,lm,j]
      ·linarith only[A,K,B,O,un,s,av,C,R,J,D,P,V,W,YF,YC,j]
     ·linarith only[A,K,B,O,un,s,av,C,R,J,D,P,V,W,YF,YC,S]
    ·rcases ubS h.q.hp (by decide) (84) with S|S
     ·linarith only[A,B,I,YD,hg,lm,m,S]
     ·rcases step53 k (213) with j|j
      ·rcases h.vCases with g|⟨g,YI,YR,YQ,YP,YO⟩
       ·linarith only[A,B,C,lm,J,D,m,j,g]
       ·linarith only[A,I,C,R,J,D,j,g,YI]
      ·rcases h.vCases with g|⟨g,YI,YR,YQ,YP,YO⟩
       ·linarith only[A,K,B,Q,O,s,C,J,D,P,V,W,U,YC,S,j,g]
       ·linarith only[A,B,Q,R,YF,g,YI]
    ·linarith only[A,K,F,I,O,s,ie,C,lm,J,D,P,V,W,U,m,YC]
    ·linarith only[A,K,B,F,O,s,ie,C,lm,J,D,P,V,W,U,m,YC]
   ·have W:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨x,YB⟩:=ued (extra) D (by decide)
    rcases se J D with ⟨U,m⟩|U
    ·simp only at m
     rcases h.ubv high with ⟨S,o⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n,YL⟩|⟨S,o,YA,n,YL⟩
     ·linarith only[A,K,N,B,I,O,h.pay.floor,uv,av,C,R,lm,J,D,m,W,o]
     ·linarith only[A,K,N,B,F,O,s,yn,ya,C,R,J,D,m,W,S,YA,n]
     ·linarith only[A,K,N,B,Q,O,un,s,uv,C,R,high.w5,J,D,m,W,n]
     ·linarith only[A,K,N,F,I,O,s,ie,C,lm,J,D,m,W,S,o,n]
     ·linarith only[A,K,N,F,I,O,s,ie,C,lm,J,D,m,W,S,o,n]
    ·rcases h.ubv high with ⟨S,o⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n⟩|⟨S,o,YA,n,YL⟩|⟨S,o,YA,n,YL⟩
     ·linarith only[A,K,N,B,I,O,h.pay.floor,uv,av,C,R,lm,J,P,U,W,o]
     ·linarith only[A,K,N,B,F,O,s,yn,ya,C,R,J,P,U,W,S,YA,n]
     ·linarith only[A,K,N,B,Q,O,un,s,uv,C,R,high.w5,J,P,U,W,n]
     ·linarith only[A,K,N,F,I,O,s,ie,C,lm,J,P,U,W,S,o,n]
     ·linarith only[A,K,N,F,I,O,s,ie,C,lm,J,P,U,W,S,o,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb2 J with d|⟨d,YM⟩|d
   ·linarith only[A,N,B,Q,F,f,O,M,E,s,av,C,la,J,l,y,W,d]
   ·linarith only[A,B,Q,F,f,O,M,E,s,av,C,la,J,l,y,W,d,YM]
   ·rcases h.vCases with x|⟨x,YB,YG,YN,Yf,YW⟩
    ·linarith only[A,N,B,I,O,E,h.pay.floor,av,C,R,lm,J,l,y,W,d,x]
    ·linarith only[A,N,B,Q,O,E,h.pay.floor,C,R,J,l,y,W,d,x,YB,YW]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb3 J with d|⟨d,YM,Yj⟩|d
   ·linarith only[A,N,B,Q,F,f,O,M,E,s,av,cm,C,la,J,y,W,d]
   ·linarith only[A,B,Q,F,f,O,M,E,s,av,cm,C,la,J,y,W,d,YM]
   ·linarith only[A,N,B,F,O,E,h.pay.floor,s,av,cm,C,R,lm,J,y,W,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   linarith only[A,N,B,Q,f,O,M,E,s,av,C,R,lm,la,J,l,y,W]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6091 (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6091 z:=by
 have h:=pay ⟨4000000500,4000000500,-3805034174,790037622,2337363345,-3127400828,-576438634,0,118674062,-41420296,57952305,880462325,-1275056433,3961585,124270097,0,71734148⟩ (0) (33165021) ⟨by decide,by decide,by decide,jet76eb295k58⟩
 dsimp only [F6091,holds,coords,R6091,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (132660084:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa28k0:Rules53 .a 512 ⟨10912484,10912484,-10558065,1615330,7157314,-8772504,1273496,0,4000000010,20621150,332202,3360907,-6708846,4000000002,297347,0,367971⟩:=by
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
  rcases cost with ⟨B,C,f,M⟩|⟨B,C,f,M,YC⟩|⟨B,C⟩|⟨B,C,f⟩|⟨B,C⟩|⟨B,C,f⟩|⟨B,C,f⟩|⟨B,C⟩
  ·rcases h.ucJ with ⟨K,V⟩|⟨K,V⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩|⟨K,V,o,d⟩
   ·linarith only[A,J,h.b0,h.so,G,D,re,s,N,R,B,C,M,K]
   ·rcases ubS h.q.hp (by decide) (0) with S|S
    ·rcases h.noGPay with P|⟨P,YB⟩|P
     ·rcases step53 e (0) with x|x
      ·linarith only[A,J,Q,h.q.hK,G,D,s,W,N,B,C,M,x]
      ·linarith only[A,J,G,D,re,W,j,R,B,C,M,K,x]
     ·linarith only[K,P]
     ·rcases step53 e (0) with x|x
      ·linarith only[A,J,Q,h.q.hK,G,D,s,W,N,B,C,M,x]
      ·linarith only[A,J,G,D,re,W,j,R,B,C,M,K,x]
    ·linarith only[A,J,h.b0,h.so,G,D,s,W,j,N,B,C,M,S]
   ·linarith only[A,J,G,D,s,W,j,N,R,B,C,M,V,o]
   ·linarith only[A,J,G,D,s,W,j,N,R,B,C,M,V,o]
   ·linarith only[A,J,G,D,s,W,j,N,R,B,C,M,V,o]
   ·linarith only[A,l,J,G,W,j,R,B,C,M,K,V,o,d]
   ·linarith only[A,l,E,G,W,j,R,B,C,M,K,V,o,d]
  ·linarith only[A,J,E,h.q.hs,D,h.pay.pole.1,s,N,R,B,C,M,YC]
  ·rcases h.noGPay with K|⟨K,V⟩|K
   ·linarith only[O,E,I,h.b0,h.so,az,hz.hw,B,K]
   ·linarith only[A,F,E,I,G,h.pay.floor,s,j,N,az,hz.hw,B,C,V]
   ·rcases h.ucJ with ⟨S,n⟩|⟨S,n⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩|⟨S,n,g,m⟩
    ·linarith only[A,F,O,E,I,Q,G,av,N,R,B,C,K,n]
    ·linarith only[A,F,E,I,G,U,s,W,j,N,B,C,K,n]
    ·linarith only[A,F,O,E,I,Q,G,U,W,R,B,C,S,m]
    ·linarith only[A,F,l,E,G,U,s,W,j,N,B,C,K,m]
    ·linarith only[A,F,E,Q,G,re,W,j,R,B,C,S,g,m]
    ·rcases h.zero67 with P|P|P|⟨P,YB⟩|P|P|P
     ·linarith only[S,P]
     ·linarith only[n,P]
     ·linarith only[A,F,O,E,Q,G,U,W,j,R,B,C,S,P]
     ·linarith only[A,F,O,I,Q,G,U,s,W,N,R,B,C,YB]
     ·linarith only[A,F,O,E,I,Q,G,W,R,B,C,S,m,P]
     ·linarith only[A,F,O,I,Q,G,U,s,W,N,hz.hw,B,C,P]
     ·linarith only[A,F,O,I,Q,G,U,s,W,N,hz.hw,B,C,P]
    ·linarith only[A,F,l,E,G,U,s,W,j,N,B,C,K,m]
  ·linarith only[A,F,E,I,um,W,rb,j,N,hz.hw,B,C,f]
  ·linarith only[A,F,E,I,G,um,W,rb,j,N,hz.hw,B,C]
  ·linarith only[A,F,J,G,D,W,uv,uk,j,kz,YA,B,f]
  ·linarith only[A,F,J,D,W,uv,uk,j,kz,YA,B,C,f]
  ·linarith only[A,F,J,G,D,W,uv,uk,j,kz,YA,B,C]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[K,C,h.q.hv.1,h.q.hK,Q,D,h.pay.floor,N,P,f,M,I,O,A,E]
   ·linarith only[K,C,J,h.b0,h.so,Q,D,h.pay.pole.1,V,P,R,S,M,I,B,A,E]
  ·rcases hf with E|E
   ·linarith only[K,C,J,h.b0,h.so,Q,D,N,U,M,I,O,B,F,E]
   ·linarith only[K,C,J,h.b0,h.so,Q,D,h.pay.pole.1,V,P,R,S,M,I,A,F,E]
  ·linarith only[C,J,h.b0,Q,D,N,U,M,I,O,ef,gr,B,A,F]
  ·linarith only[K,C,J,Q,h.pay.floor,W,N,P,M,I,O,hw,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (308) with f|f
     ·linarith only[I,B,D,P,N,O,A,C,n,W,j,m,S,hk,hL,F,K,E]
     ·linarith only[I,B,D,P,N,O,A,U,d,V,hk,hL,J,K,f]
    ·linarith only[I,B,D,P,N,O,A,o,U,S,V,hk,hL,F,K,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,P,N,O,A,C,n,W,j,m,S,hk,F,K,Q,E]
    ·linarith only[I,B,D,P,N,O,A,o,U,S,V,hk,F,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,P,N,O,A,C,n,W,j,m,S,hk,F,K,Q,E]
    ·linarith only[I,B,D,P,N,O,A,o,U,S,V,hk,F,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,P,N,O,A,C,W,g,j,m,V,hk,lmu,J,R,E]
    ·linarith only[I,B,D,P,N,O,A,C,U,s,hk,rv,J,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,D,h.q.hr,P,N,O,A,C,n,W,x,V,hs,lmu,J,y,F]
   ·linarith only[B,D,P,N,O,A,C,U,s,x,hk,rv,lmu,J,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,I,P,YC⟩|⟨E,I,P⟩|⟨E,I,P⟩|⟨E,I⟩|⟨E,I,P,YC⟩|⟨E,I,P⟩|⟨E,I,P,_⟩|⟨E,I⟩
   ·linarith only[D,h.q.hv.2,h.q.ha,f,h.so,l,hw,A,E]
   ·linarith only[D,h.q.hv.2,h.q.ha,f,h.so,l,hw,A,E]
   ·linarith only[C,D,f,h.so,K,N,R,g,yn,ya,l,j,hw,A,E,I,P]
   ·linarith only[C,J,B,O,f,K,N,R,un,g,yn,ya,l,A,la,E,I]
   ·linarith only[C,B,O,f,K,N,R,un,g,yn,ya,l,A,la,E,I,YC]
   ·rcases ubS h.q.hp (by decide) (179) with S|S
    ·rcases step53 e (0) with M|M
     ·linarith only[D,h.q.ha,f,h.so,l,j,A,E,S,M]
     ·linarith only[C,J,O,f,K,N,R,un,g,yn,ya,l,A,la,E,P,M]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·linarith only[C,J,B,O,K,N,s,g,ay,j,A,F,E,P,S,M]
     ·rcases h.cash67 with m|⟨m,YJ⟩
      ·linarith only[C,J,B,O,f,h.so,K,N,s,j,F,E,P,S,m]
      ·rcases h.uCases with YD|⟨YD,YI,YE,YH,YG⟩
       ·linarith only[C,J,B,O,f,h.so,K,N,j,F,E,P,S,m,YD]
       ·linarith only[C,J,B,O,D,f,h.so,K,N,uv,l,A,E,P,m,YE]
   ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,YB,o⟩|⟨S,W,YB,o⟩|⟨S,W,YB,o,YF⟩|⟨S,W,YB,o,YF⟩
    ·linarith only[C,B,D,K,h.pay.floor,g,j,A,Q,x,F,E,I,P,W]
    ·rcases ubS h.q.hp (by decide) (170) with M|M
     ·linarith only[C,D,K,s,yn,ya,j,A,Q,F,E,I,P,S,o,M]
     ·rcases step53 p (1679) with m|m
      ·linarith only[C,O,K,s,j,A,F,E,I,P,S,W,o,M,m]
      ·linarith only[C,B,O,K,s,j,A,F,E,I,P,S,W,M,m]
    ·rcases h.vCases with M|⟨M,U,n,V,YA,YK⟩
     ·linarith only[C,O,K,s,yn,ya,A,x,F,E,I,P,S,W,o,M]
     ·linarith only[h.q.he.2,O,Q,YB,M,U]
    ·linarith only[C,B,D,K,s,j,A,x,F,E,I,P,S,W,o]
    ·linarith only[C,B,D,K,s,j,A,x,F,E,I,P,S,W,o]
   ·rcases se F E with ⟨S,W⟩|S
    ·simp only at W
     rcases h.ubv high with ⟨M,U⟩|⟨M,U,n,V⟩|⟨M,U,n,V⟩|⟨M,U,n,V,YA⟩|⟨M,U,n,V,YA⟩
     ·linarith only[C,J,B,D,K,h.pay.floor,g,j,A,Q,x,F,E,I,U]
     ·linarith only[C,J,B,D,K,s,j,A,Q,F,E,I,M,U,V]
     ·linarith only[C,J,O,K,s,j,Q,high.w5,x,F,E,I,M,U,V]
     ·linarith only[C,J,B,D,K,s,j,A,x,F,E,I,M,U,V]
     ·linarith only[C,J,B,D,K,s,j,A,x,F,E,I,M,U,V]
    ·rcases h.ubv high with ⟨M,U⟩|⟨M,U,n,V⟩|⟨M,U,n,V⟩|⟨M,U,n,V,YA⟩|⟨M,U,n,V,YA⟩
     ·linarith only[C,J,B,D,K,h.pay.floor,g,j,A,Q,x,F,I,S,U]
     ·linarith only[C,J,B,D,K,s,j,A,Q,F,I,S,M,U,V]
     ·linarith only[C,J,O,K,s,j,Q,high.w5,x,F,I,S,M,U,V]
     ·linarith only[C,J,B,D,K,s,j,A,x,F,I,S,M,U,V]
     ·linarith only[C,J,B,D,K,s,j,A,x,F,I,S,M,U,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,B,O,f,K,N,R,un,g,A,Q,x,la,F,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,B,O,f,K,N,R,un,g,cm,A,Q,x,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,B,O,f,K,N,R,un,g,A,Q,x,la,F,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6107 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F6107 z:=by
 have h:=pay ⟨10912484,10912484,-10558065,1615330,7157314,-8772504,1273496,0,4000000010,20621150,332202,3360907,-6708846,4000000002,297347,0,367971⟩ ⟨by decide,by decide,by decide,cast76xa28k0⟩
 dsimp only [F6107,holds,coords,R6107,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa414k0:Rules53 .p 128 ⟨25980537,24959011,-32998681,6234527,19293041,-25527428,-6693677,0,2219801,42682821,637940,2092729,-8718660,1372095,257110,692588,935429⟩:=by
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
  rcases cost with ⟨G,F,f,o⟩|⟨G,F,f,o,YG⟩|⟨G,F⟩|⟨G,F,f⟩|⟨G,F⟩|⟨G,F,f⟩|⟨G,F,f⟩|⟨G,F⟩
  ·rcases h.vCases with n|⟨n,YD,YP,YO,YN,YM⟩
   ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩
    ·rcases ubS h.modT (by decide) (0) with Q|Q
     ·linarith only[A,YA,S,B,K,J,P,uk,d,R,F,f,o,O,Q]
     ·linarith only[A,K,J,P,un,ue,d,R,YB,G,F,f,o,n,Q]
    ·rcases step53 i (0) with Q|Q
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[A,h.q.hK,h.b0,K,J,P,re,m,R,G,F,f,o,n,O]
      ·linarith only[A,h.b0,K,J,P,M,re,m,ya,R,G,F,f,o,n,O,V]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·rcases step53 k (-1) with j|j
       ·linarith only[A,I,N,h.so,J,P,x,uk,ay,l,F,f,o,U,Q,V,j]
       ·linarith only[A,I,N,K,J,P,m,l,G,F,f,o,O,Q,j]
      ·rcases step53 k (-1) with j|j
       ·linarith only[A,B,N,h.b0,h.so,J,P,x,uk,l,F,f,o,Q,j]
       ·linarith only[A,I,N,K,J,P,m,l,G,F,f,o,O,Q,j]
    ·linarith only[A,YA,S,K,J,P,m,R,G,F,f,o,n,O,U,s]
    ·linarith only[A,YA,S,K,J,P,m,R,G,F,f,o,n,O,U,s]
    ·linarith only[A,YA,S,K,J,P,m,R,G,F,f,o,n,O,U,s]
    ·linarith only[A,B,K,J,P,m,l,R,G,F,f,o,O,U,s,W]
    ·linarith only[A,B,h.so,J,P,m,l,R,G,F,f,o,O,U,s,W]
   ·linarith only[A,S,K,J,P,x,un,l,d,kz,G,F,f,o,n]
  ·linarith only[A,S,K,P,x,un,ue,d,R,YB,G,F,f,o,YG]
  ·rcases h.noGPay with n|⟨n,YD⟩|n
   ·linarith only[E,B,I,h.b0,h.so,az,hz.hw,G,n]
   ·rcases h.cash67 with O|⟨O,U⟩
    ·linarith only[n,O]
    ·linarith only[A,C,D,E,B,K,J,h.pay.floor,av,ur,yn,ya,d,R,G,F,U]
   ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩
    ·rcases h.cash67 with Q|⟨Q,YC⟩
     ·linarith only[O,Q]
     ·linarith only[A,C,D,E,B,I,K,J,av,yn,ya,R,az,G,F,n,YC]
    ·linarith only[A,C,D,S,K,J,M,un,m,uv,l,d,G,F,n,U]
    ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
     ·linarith only[O,Q]
     ·linarith only[U,Q]
     ·linarith only[A,C,D,E,B,N,K,J,m,R,G,F,O,s,W,Q]
     ·rcases ubS h.q.hp (by decide) (10) with V|V
      ·linarith only[A,C,D,E,B,I,K,J,M,m,R,G,F,O,Q,V]
      ·linarith only[A,C,D,E,B,I,K,J,h.pay.floor,m,R,G,F,O,Q,V]
     ·linarith only[A,C,D,B,I,N,K,J,M,un,m,d,R,G,F,Q]
     ·linarith only[A,C,D,E,B,I,N,K,J,m,R,G,F,O,s,Q]
     ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,Q]
     ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,Q]
    ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
     ·linarith only[O,Q]
     ·linarith only[U,Q]
     ·linarith only[A,C,D,S,B,N,K,J,un,m,d,R,G,F,W,Q]
     ·linarith only[A,C,D,E,B,K,J,M,m,l,R,G,F,O,W,Q]
     ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,YC]
     ·linarith only[A,C,D,E,B,I,N,K,J,m,R,G,F,O,W,Q]
     ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,Q]
     ·linarith only[A,C,D,E,B,N,K,J,M,m,l,R,G,F,O,Q]
    ·linarith only[A,C,D,B,I,N,K,J,m,l,R,G,F,O,s,W]
    ·rcases h.neg hz with Q|⟨Q,YC⟩
     ·rcases h.vCases with V|⟨V,YE,YK,YJ,YI,YH⟩
      ·rcases h.zero67 with j|j|j|⟨j,YF⟩|j|j|j
       ·linarith only[O,j]
       ·linarith only[U,j]
       ·rcases h.ucM with g|g|g|g|⟨g,YL⟩|g|g|g
        ·linarith only[O,g]
        ·linarith only[U,g]
        ·linarith only[A,C,D,E,B,N,K,J,m,R,G,F,O,W,j,g]
        ·linarith only[A,C,D,E,B,I,K,J,M,m,R,G,F,O,W,g]
        ·linarith only[A,C,D,I,N,K,J,M,re,m,R,G,F,O,V,g]
        ·linarith only[A,C,D,E,B,I,N,K,J,m,R,G,F,O,W,g]
        ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,g]
        ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,g]
       ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,YF]
       ·linarith only[A,C,D,E,B,I,N,K,J,m,R,G,F,O,W,j]
       ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,j]
       ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,j]
      ·linarith only[A,C,D,E,S,K,J,x,un,d,G,F,W,Q,V,YE]
     ·rcases h.vCases with V|⟨V,YE,YK,YJ,YI,YH⟩
      ·rcases h.zero67 with j|j|j|⟨j,YF⟩|j|j|j
       ·linarith only[O,j]
       ·linarith only[U,j]
       ·linarith only[A,C,D,S,N,K,J,M,re,m,G,F,O,Q,V,j]
       ·linarith only[A,C,D,N,K,J,M,re,m,ue,G,F,O,Q,V,YF]
       ·linarith only[A,C,D,S,N,K,J,un,m,ue,yn,ya,G,F,Q,V,j]
       ·linarith only[A,C,D,N,K,J,M,re,m,ue,G,F,O,Q,V,j]
       ·linarith only[A,C,D,N,K,J,M,re,un,m,ue,G,F,Q,V,j]
      ·linarith only[A,C,D,E,S,K,J,x,un,d,G,F,n,W,V,YE]
    ·rcases h.zero67 with Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
     ·linarith only[O,Q]
     ·linarith only[U,Q]
     ·rcases h.ucM with V|V|V|V|⟨V,YE⟩|V|V|V
      ·linarith only[O,V]
      ·linarith only[U,V]
      ·linarith only[A,C,D,E,B,N,K,J,m,R,G,F,O,W,Q,V]
      ·linarith only[A,C,D,E,B,I,K,J,M,m,R,G,F,O,W,V]
      ·linarith only[A,C,D,E,K,J,M,un,m,l,d,R,hz.hw,G,F,YE]
      ·linarith only[A,C,D,E,B,N,K,J,m,l,R,G,F,O,W,V]
      ·linarith only[A,C,D,E,B,N,K,J,M,m,l,R,G,F,O,V]
      ·linarith only[A,C,D,E,B,N,K,J,M,m,l,R,G,F,O,V]
     ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,YC]
     ·linarith only[A,C,D,E,B,I,N,K,J,m,R,G,F,O,W,Q]
     ·linarith only[A,C,D,E,B,I,N,K,J,M,m,R,G,F,O,Q]
     ·linarith only[A,C,D,E,B,N,K,J,M,m,l,R,G,F,O,Q]
  ·linarith only[A,C,D,E,B,K,h.pay.floor,um,rb,l,d,R,az,G,F,f]
  ·rcases h.noGPay with n|⟨n,YD⟩|n
   ·linarith only[E,B,I,h.b0,h.so,az,hz.hw,G,n]
   ·linarith only[A,C,D,E,B,N,K,J,h.pay.floor,av,l,d,R,G,F,YD]
   ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩
    ·linarith only[A,C,D,E,B,K,J,av,l,d,R,az,G,F,n,U]
    ·linarith only[A,C,D,S,K,J,M,un,m,uv,l,d,G,F,n,U]
    ·linarith only[A,C,D,E,B,I,K,J,M,m,R,G,F,n,O,W]
    ·linarith only[A,C,D,YA,B,K,J,M,un,m,l,d,R,G,F,W]
    ·linarith only[A,C,D,B,I,N,K,J,m,l,R,G,F,O,s,W]
    ·linarith only[A,C,D,S,K,J,M,un,m,uv,l,d,G,F,n,W]
    ·linarith only[A,C,D,S,K,J,M,un,m,uv,l,d,R,G,F,W]
  ·linarith only[A,C,YA,S,K,J,P,m,uk,l,kz,YB,G,F,f]
  ·linarith only[A,C,D,YA,S,K,P,m,uk,l,kz,YB,G,F,f]
  ·rcases h.neg hz with n|⟨n,YD⟩
   ·rcases ubS h.q.hp (by decide) (31) with O|O
    ·linarith only[B,l,YB,G,O]
    ·linarith only[A,C,D,S,K,J,P,m,uk,l,kz,G,F,n,O]
   ·rcases h.cash67 with O|⟨O,U⟩
    ·linarith only[A,C,D,S,K,J,P,m,l,YB,G,F,n,YD,O]
    ·linarith only[A,C,D,S,K,J,P,un,av,l,YB,G,F,n,YD,U]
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
  rcases ucN cost hp with ⟨D,A⟩|⟨D,A,K⟩|⟨D,A,K⟩|⟨D,A⟩
  ·rcases hf with C|C
   ·linarith only[O,J,E,I,V,h.so,P,B,U,R,m,N,M,Q,A,C]
   ·linarith only[O,J,E,I,h.q.hv.1,V,h.so,P,B,F,S,W,f,N,M,D,A,C]
  ·rcases hf with C|C
   ·linarith only[O,J,E,I,V,h.so,P,B,U,R,N,M,Q,A,K,C]
   ·linarith only[O,J,E,I,h.q.hv.1,V,h.so,P,B,F,S,W,f,N,M,A,K,C]
  ·rcases hf with C|C
   ·linarith only[J,E,I,V,h.so,P,B,U,R,N,M,Q,D,A,K,C]
   ·linarith only[J,E,I,V,P,B,F,j,S,N,M,Q,ef,D,A,K,C]
  ·linarith only[O,J,I,h.q.hv.2,h.bi,P,F,h.pay.floor,R,S,N,Q,hw,gr,her,D,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,J⟩|⟨E,J,N,Q⟩|⟨E,J,N,Q⟩|⟨E,J,N⟩
   ·rcases nu with F|F
    ·linarith only[I,B,D,S,R,P,O,A,C,m,f,V,U,hs,hL,hX,E,J,F]
    ·linarith only[I,B,D,R,P,O,A,j,s,U,W,hs,hL,hX,E,J,F]
   ·rcases nu with F|F
    ·linarith only[I,B,D,S,R,P,O,A,C,m,f,V,U,hs,E,J,N,Q,F]
    ·linarith only[I,B,D,R,P,O,A,j,s,U,W,hs,E,J,N,Q,F]
   ·rcases nu with F|F
    ·linarith only[I,B,D,S,R,P,O,A,C,m,f,V,U,hs,E,J,N,Q,F]
    ·linarith only[I,B,D,R,P,O,A,j,s,U,W,hs,E,J,N,Q,F]
   ·rcases nu with F|F
    ·linarith only[I,B,D,h.q.hs,P,O,A,C,m,o,f,V,hs,rv,lmu,xmu,K,N,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
     ·linarith only[I,D,h.q.hr,h.q.hs,h.bi,O,A,C,o,g,W,hs,K,E,J,N]
     ·linarith only[I,D,R,P,O,A,h.limit,j,x,o,V,W,hs,K,E,J,N,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,D,S,R,P,O,A,C,m,f,V,d,hs,hL,hX,xmu,K,y,E]
   ·linarith only[B,D,P,O,A,j,x,o,d,W,hs,rv,lmu,xmu,K,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,K,R,l⟩|⟨I,K,R⟩|⟨I,K,R⟩|⟨I,K⟩|⟨I,K,R,l⟩|⟨I,K,R⟩|⟨I,K,R,_⟩|⟨I,K⟩
   ·linarith only[B,YH,YO,f,m,hg,hw,A,I]
   ·linarith only[B,YH,YO,f,m,hg,hw,A,I]
   ·linarith only[D,J,B,f,m,M,E,d,av,hg,o,hw,A,la,I,K,R]
   ·linarith only[D,N,J,C,B,f,m,M,E,d,av,hg,o,A,la,I,K]
   ·rcases ubS h.q.hp (by decide) (51) with P|P
    ·rcases step53 i (0) with O|O
     ·rcases step53 e (0) with U|U
      ·linarith only[B,YO,f,hg,A,la,I,P,O,U]
      ·rcases h.vCases with S|⟨S,YE,YK,YI,Yn,YV⟩
       ·linarith only[D,B,f,m,M,E,d,av,hg,A,la,I,K,R,l,O,U]
       ·linarith only[g,hg,A,I,P,YE,YI]
     ·rcases ubS h.q.hp (by decide) (50) with U|U
      ·linarith only[g,B,YH,YO,f,m,hg,A,I,U]
      ·rcases h.cash67 with S|⟨S,YE⟩
       ·rcases h.ueM high with ⟨n,YJ⟩|n|⟨n,YJ,YP,YU⟩|⟨n,YJ,YP,YU⟩
        ·linarith only[S,n]
        ·linarith only[D,B,Q,M,E,d,o,A,F,I,K,R,l,O,U,S,n]
        ·linarith only[D,B,f,m,M,E,d,o,F,I,K,R,l,O,U,S]
        ·linarith only[g,B,f,m,hg,A,I,P,YP]
       ·linarith only[D,B,f,m,M,E,av,o,A,F,I,K,R,l,O,U,S]
    ·rcases h.cash67 with O|⟨O,j⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·linarith only[D,C,V,Q,M,E,d,ay,o,A,F,I,K,R,l,P,O,U]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with S|S
       ·rcases step53 k (77) with n|n
        ·linarith only[B,f,m,ay,o,A,F,I,P,S,n]
        ·rcases h.vCases with YT|⟨YT,Yj,Yg,Yd,Yx,Ys⟩
         ·linarith only[D,C,V,Q,M,E,d,ya,hg,A,I,K,R,l,O,U,n,YT]
         ·linarith only[ya,U,Yj]
       ·linarith only[D,C,V,f,m,M,E,d,ya,hg,o,A,I,K,R,l,O,S]
     ·rcases h.uCases with U|⟨U,YM,YL,Yf,YW⟩
      ·linarith only[D,C,V,f,m,M,E,o,F,I,K,R,l,P,O,U]
      ·rcases ubS h.q.hp (by decide) (52) with S|S
       ·linarith only[D,B,f,m,M,E,uv,hg,o,A,I,K,R,l,O,YL,S]
       ·linarith only[D,C,V,B,f,m,M,E,uv,A,F,I,K,R,l,j,S]
   ·rcases ubS h.q.hp (by decide) (44) with P|P
    ·linarith only[D,N,B,f,M,E,s,un,av,hg,o,A,la,I,K,R,P]
    ·rcases step53 k (83) with O|O
     ·linarith only[D,N,B,f,m,M,E,d,av,o,A,F,I,K,R,P,O]
     ·rcases step53 i (0) with U|U
      ·rcases h.cash67 with S|⟨S,YE⟩
       ·rcases h.vCases with n|⟨n,YJ,YP,YU,Yl,Ym⟩
        ·linarith only[D,N,C,f,Q,M,E,d,F,I,K,R,P,O,S,n]
        ·linarith only[D,N,f,Q,M,E,s,o,A,F,I,K,R,P,n,YJ,Ym]
       ·linarith only[D,N,f,Q,m,M,E,av,o,A,F,I,K,R,P,O,YE]
      ·linarith only[D,N,YH,Q,M,E,d,av,o,A,F,I,K,R,P,O,U]
   ·rcases h.ubv high with ⟨P,x⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC,YR⟩|⟨P,x,YG,YC,YR⟩
    ·linarith only[D,J,C,B,Q,M,h.pay.floor,av,o,A,W,lm,F,I,K,R,x]
    ·rcases ubS h.q.hp (by decide) (42) with O|O
     ·linarith only[D,J,g,B,Q,M,d,yn,ya,o,W,F,I,K,R,P,YC,O]
     ·linarith only[D,J,V,Q,M,d,o,A,F,I,K,R,P,x,YG,YC,O]
    ·linarith only[D,J,V,Q,M,d,uv,o,A,W,YS,F,I,K,R,P,YC]
    ·linarith only[D,J,C,B,Q,M,d,o,A,lm,F,I,K,R,P,x,YC]
    ·linarith only[D,J,C,B,Q,M,d,o,A,lm,F,I,K,R,P,x,YC]
   ·rcases se F I with ⟨P,x⟩|P
    ·simp only at x
     rcases h.ubv high with ⟨O,j⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB,YQ⟩|⟨O,j,YF,YB,YQ⟩
     ·rcases h.uCases with U|⟨U,YM,YL,Yf,YW⟩
      ·rcases h.cash67 with S|⟨S,YE⟩
       ·linarith only[O,S]
       ·linarith only[D,N,J,C,V,Q,M,h.pay.floor,o,A,W,lm,F,I,K,U,YE]
      ·rcases h.cash67 with S|⟨S,YE⟩
       ·linarith only[YM,S]
       ·linarith only[D,N,J,C,Q,M,h.pay.floor,uv,o,A,lm,F,I,K,U,YL,YE]
     ·rcases ubS h.q.hp (by decide) (42) with U|U
      ·rcases step53 p (1013) with S|S
       ·linarith only[g,B,YH,A,F,I,j,YB,U,S]
       ·linarith only[D,N,J,B,Q,M,d,yn,ya,hg,A,W,I,K,O,YF,U,S]
      ·rcases h.vCases with S|⟨S,YE,YK,YI,Yn,YV⟩
       ·rcases step53 p (1039) with n|n
        ·linarith only[D,N,J,Q,M,d,o,A,F,I,K,O,j,YB,U,S,n]
        ·linarith only[D,N,J,C,V,Q,M,d,A,F,I,K,O,j,U,S,n]
       ·linarith only[D,N,J,V,Q,M,s,o,A,F,I,K,YB,U,S,YE,YV]
     ·rcases h.vCases with U|⟨U,YM,YL,Yf,YW,Yq⟩
      ·rcases h.ueM high with ⟨S,YE⟩|S|⟨S,YE,YK,YI⟩|⟨S,YE,YK,YI⟩
       ·linarith only[O,S]
       ·rcases ubS h.q.hp (by decide) (42) with n|n
        ·linarith only[g,YO,hg,lm,j,U,n]
        ·linarith only[V,A,F,j,YF,U,S,n]
       ·linarith only[D,N,J,V,Q,M,d,A,F,I,K,O,j,U,YE,YK,YI]
       ·linarith only[D,N,J,g,Q,M,d,A,YS,lm,F,I,K,O,j,U,YI]
      ·linarith only[g,V,W,YF,U,YM]
     ·linarith only[D,N,J,C,B,Q,M,d,o,A,lm,F,I,K,O,j,YB]
     ·linarith only[D,N,J,C,B,Q,M,d,o,A,lm,F,I,K,O,j,YB]
    ·rcases h.ubv high with ⟨O,j⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB⟩|⟨O,j,YF,YB,YQ⟩|⟨O,j,YF,YB,YQ⟩
     ·linarith only[D,N,J,C,B,Q,M,h.pay.floor,av,o,A,W,lm,F,K,P,j]
     ·linarith only[D,N,J,C,B,Q,M,d,o,A,W,F,K,P,O,j,YB]
     ·linarith only[D,N,J,V,Q,M,d,uv,o,A,W,YS,F,K,P,O,YB]
     ·linarith only[D,N,J,C,B,Q,M,d,o,A,lm,F,K,P,O,j,YB]
     ·linarith only[D,N,J,C,B,Q,M,d,o,A,lm,F,K,P,O,j,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with YD|⟨YD,YN⟩|YD
   ·linarith only[N,J,C,B,f,m,M,E,d,av,o,A,la,F,YA,y,YD]
   ·rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[J,B,f,M,E,s,un,av,o,A,la,F,YA,y,YD,YN,P]
    ·linarith only[J,C,V,f,m,M,E,d,av,o,A,F,YA,y,YD,YN,P]
   ·rcases h.ubv high with ⟨P,x⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC⟩|⟨P,x,YG,YC,YR⟩|⟨P,x,YG,YC,YR⟩
    ·linarith only[N,J,C,Q,M,h.pay.floor,un,av,o,A,W,lm,F,YA,y,YD,x]
    ·linarith only[N,J,C,B,Q,M,d,o,A,W,F,YA,y,YD,P,x,YC]
    ·linarith only[N,J,V,Q,M,d,uv,o,A,W,YS,F,YA,y,YD,P,YC]
    ·linarith only[N,J,C,B,Q,M,d,o,A,lm,F,YA,y,YD,P,x,YC]
    ·linarith only[N,J,C,B,Q,M,d,o,A,lm,F,YA,y,YD,P,x,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with YD|⟨YD,YN,Yo⟩|YD
   ·linarith only[N,J,C,B,f,m,M,E,d,av,cm,o,A,la,F,y,YD]
   ·linarith only[C,V,m,M,E,s,d,av,cm,A,W,lm,F,y,YD,YN,Yo]
   ·linarith only[N,J,C,B,Q,M,s,h.pay.floor,av,cm,o,A,W,lm,F,y,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,J,C,V,B,f,m,M,E,d,av,cm,A,W,la,YA,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6119 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F6119 z:=by
 have h:=pay ⟨25980537,24959011,-32998681,6234527,19293041,-25527428,-6693677,0,2219801,42682821,637940,2092729,-8718660,1372095,257110,692588,935429⟩ ⟨by decide,by decide,by decide,cast76xa414k0⟩
 dsimp only [F6119,holds,coords,R6119,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa345k1:MixRules62 .aux 512 ⟨70242012,70242012,-71404929,14043463,43700967,-57744290,1269004,0,4000000010,130921719,1277442,22484955,-35933758,10417243,2250064,0,196717⟩ 1677543:=by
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
  rcases cost with ⟨B,D,YE,U⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩
  ·rcases uqn (mix) B (by decide) with ⟨s,J,x,n⟩|⟨s,J,x,n,YD⟩
   ·rcases h.ucJ with ⟨R,Q⟩|⟨R,Q⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩
    ·linarith only[A,E,C,I,G,o,O,P,kz,B,D,U,n,R]
    ·rcases ubS h.q.hp (by decide) (0) with M|M
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
      ·rcases step53 i (0) with g|g
       ·linarith only[A,f,h.b0,h.bi,I,G,re,o,m,O,P,B,D,U,n]
       ·linarith only[A,C,f,I,G,S,d,O,hz.hw,B,D,U,n,g]
      ·rcases step53 i (0) with g|g
       ·linarith only[A,h.b0,h.bi,I,G,K,re,o,m,ya,O,P,B,D,U,n,YC]
       ·linarith only[A,C,f,I,G,S,d,O,hz.hw,B,D,U,n,g]
     ·linarith only[A,E,I,G,o,m,d,O,kz,B,D,U,n,M]
    ·linarith only[A,E,I,G,o,m,d,O,P,B,D,U,n,Q,j]
    ·linarith only[A,E,I,G,o,m,d,O,P,B,D,U,n,Q,j]
    ·linarith only[A,E,I,G,o,m,d,O,P,B,D,U,n,Q,j]
    ·linarith only[A,V,E,I,m,d,P,B,D,U,n,R,Q,j,W]
    ·linarith only[A,V,E,I,m,d,P,B,D,U,n,R,Q,j,W]
   ·linarith only[A,E,G,S,re,o,O,P,kz,B,D,U,n,YD]
  ·rcases uhz (mix) B (by decide) with ⟨s,J⟩|⟨s,J,x⟩
   ·rcases h.ucJ with ⟨R,Q⟩|⟨R,Q⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩|⟨R,Q,j,W⟩
    ·linarith only[A,F,N,C,l,f,I,h.pay.floor,av,O,P,B,D,J,Q]
    ·linarith only[A,F,V,C,I,K,o,m,rb,d,O,B,D,J,Q]
    ·linarith only[A,F,E,C,f,I,K,re,m,P,B,D,J,R,W]
    ·linarith only[A,F,V,E,C,I,K,o,m,O,P,B,D,J,W]
    ·linarith only[A,F,C,I,o,m,ue,yn,ya,O,P,B,D,J,j,W]
    ·rcases h.zero67 with M|M|M|⟨M,YB⟩|M|M|M
     ·linarith only[R,M]
     ·linarith only[Q,M]
     ·linarith only[A,F,N,E,C,I,K,o,m,O,P,B,D,J,M]
     ·linarith only[A,F,N,E,C,I,K,o,m,O,P,B,D,J,YB]
     ·linarith only[A,F,N,E,f,I,o,m,O,P,B,D,J,W,M]
     ·linarith only[A,F,E,C,f,I,K,o,m,O,P,B,D,J,M]
     ·linarith only[A,F,E,C,f,I,K,o,m,O,P,B,D,J,M]
    ·rcases h.zero67 with M|M|M|⟨M,YB⟩|M|M|M
     ·linarith only[R,M]
     ·linarith only[Q,M]
     ·linarith only[A,F,N,E,C,I,K,o,m,O,P,B,D,J,M]
     ·linarith only[A,F,N,E,C,I,K,o,m,O,P,B,D,J,YB]
     ·linarith only[A,F,N,E,f,I,o,m,O,P,B,D,J,W,M]
     ·linarith only[A,F,N,E,C,I,K,o,m,O,P,B,D,J,M]
     ·linarith only[A,F,E,C,f,I,K,o,m,O,P,B,D,J,M]
   ·linarith only[A,F,N,C,l,S,m,rb,O,P,B,D,J,x]
  ·obtain ⟨s,J⟩:=ugc (mix) B (by decide)
   linarith only[A,F,N,C,l,I,S,m,rb,O,P,B,D,J]
  ·obtain ⟨s,J⟩:=ugT (mix) B (by decide)
   rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (767) with R|R
   ·linarith only[A,F,N,C,l,I,S,m,rb,O,P,B,D,J]
   ·linarith only[A,F,V,C,I,h.pay.floor,K,m,uv,ya,d,P,B,D,J,R]
  ·rcases uqo (mix) B (by decide) with ⟨s,J,x⟩|⟨s,J,x⟩|⟨s,J⟩
   ·linarith only[A,F,V,E,I,G,m,uk,d,kz,YA,B,D,x]
   ·linarith only[A,F,V,E,G,m,uk,d,kz,YA,B,D,J,x]
   ·linarith only[A,F,V,E,I,G,m,uk,d,kz,YA,D,s,J]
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
  rcases cost with ⟨A,D⟩|⟨A,D⟩|⟨A,D,N⟩|⟨A,D,N⟩|⟨A,D⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨K,I⟩|⟨K,I,O⟩
   ·rcases hf with M|M
    ·linarith only[J,B,E,P,F,C,h.pay.floor,S,V,m,R,Q,U,D,I,M]
    ·linarith only[J,B,E,h.q.hv.1,h.b0,h.so,P,F,C,V,f,j,R,Q,A,D,I,M]
   ·rcases hf with M|M
    ·linarith only[J,B,E,h.b0,h.so,P,F,W,S,R,Q,U,D,K,O,M]
    ·linarith only[J,B,E,h.q.hv.1,h.b0,h.so,P,F,C,V,f,j,R,Q,A,D,O,M]
  ·obtain ⟨K,I,O⟩:=uet (ucN mix hp) A (by decide)
   linarith only[J,B,E,h.b0,h.so,P,F,W,S,R,Q,U,gr,A,D,O]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨K,I,O⟩|⟨K,I⟩
   ·linarith only[B,E,h.b0,h.so,P,F,W,S,R,Q,U,gr,A,N,I,O]
   ·linarith only[J,B,E,P,C,h.pay.floor,S,V,R,Q,U,hw,gr,N,K,I]
  ·obtain ⟨K,I⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[J,B,E,P,C,h.pay.floor,S,V,R,Q,U,hw,gr,A,N,I]
  ·obtain ⟨K,I⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[J,B,E,P,C,h.pay.floor,S,V,R,Q,U,hw,gr,A,D,I]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step V with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (268) with K|K
     ·linarith only[D,O,Q,P,J,A,C,W,m,j,V,S,hs,hL,wx0,wx1,wx3,F,K]
     ·rcases step53 k (179) with N|N
      ·linarith only[D,O,Q,P,J,A,U,W,S,hk,hL,I,wx0,wx1,wx3,F,K,N]
      ·linarith only[D,B,E,J,A,C,U,W,S,hL,I,wx0,wx1,wx3,F,K,N]
    ·linarith only[D,B,E,Q,P,J,A,U,n,V,S,hk,hL,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[D,B,E,O,Q,P,J,A,C,W,m,j,V,hs,wx0,wx1,wx3,wx7,F]
    ·linarith only[D,B,E,Q,P,J,A,U,n,V,S,hk,wx0,wx1,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[D,B,E,O,Q,P,J,A,C,W,m,j,V,hs,wx0,wx1,wx3,wx7,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (256) with K|K
     ·rcases step53 k (85) with N|N
      ·linarith only[D,O,Q,P,J,A,d,U,V,S,hk,wx0,wx1,wx3,wx7,F,N]
      ·linarith only[D,B,E,J,A,U,n,V,S,hk,wx0,wx1,wx3,wx7,F,N]
     ·linarith only[D,B,E,Q,P,J,h.pay.floor,h.limit,U,n,j,S,hk,I,wx1,wx3,wx7,K]
   ·rcases nu with F|F
    ·linarith only[D,B,E,h.q.hK,J,A,C,U,W,o,hs,rv,lmu,I,wx2,wx5,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·linarith only[D,B,E,h.q.hr,J,A,C,s,o,S,hk,I,wx0,wx2,wx5]
     ·linarith only[D,B,E,Q,P,J,A,h.limit,U,s,j,S,hk,I,wx0,wx2,wx5,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with f|f
   ·linarith only[B,E,Q,P,J,A,C,W,o,m,j,x,S,hs,lmu,I,y71,w71,f]
   ·linarith only[B,E,h.q.hr,h.q.hK,J,A,C,o,x,S,hk,lmu,I,y71,w71,f]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨B,M,P,YD⟩|⟨B,M,P⟩|⟨B,M,P⟩|⟨B,M⟩|⟨B,M,P,YD⟩|⟨B,M,P⟩|⟨B,M,P,_⟩|⟨B,M⟩
   ·obtain ⟨l,U,S,YH⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[D,h.q.hv.2,YE,m,YC,hg,hw,A,B]
   ·obtain ⟨l,U,S⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[D,h.q.hv.2,YE,m,YC,hg,hw,A,B]
   ·obtain ⟨l,U,S⟩:=uqj (extra) B (by decide)
    linarith only[E,D,m,YC,K,N,Q,av,hg,n,hw,A,la,B,M,P,S]
   ·obtain ⟨l,U⟩:=uqk (extra) B (by decide)
    linarith only[E,I,C,J,D,m,K,N,Q,av,yn,ya,hg,A,la,B,M,U]
   ·obtain ⟨l,U,S,YH⟩:=uql (extra) B (by decide)
    linarith only[E,C,J,D,m,K,N,Q,av,yn,ya,hg,A,la,B,M,YD,YH]
   ·obtain ⟨l,U,S⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (179) with R|R
    ·rcases step53 i (0) with O|O
     ·rcases step53 e (0) with f|f
      ·linarith only[D,YE,m,YC,hg,A,B,R,O,f]
      ·linarith only[E,I,D,m,h.bi,K,N,Q,av,yn,ya,hg,A,la,B,P,S,f]
     ·rcases ubS h.q.hp (by decide) (178) with f|f
      ·linarith only[h.q.he.2,D,h.q.hv.2,YE,m,YC,hg,A,B,f]
      ·linarith only[E,I,D,m,YC,K,N,x,av,n,A,F,B,P,S,O,f]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
      ·linarith only[E,I,C,J,K,N,x,av,ay,n,A,F,B,P,S,R,f]
      ·rcases step53 k (333) with YF|YF
       ·linarith only[D,m,YC,ay,n,A,F,B,R,O,YF]
       ·linarith only[E,I,C,J,K,N,x,av,ya,n,A,F,P,S,R,f,YF]
     ·linarith only[E,I,C,J,m,YC,K,N,um,x,ya,hg,n,A,B,P,S,O]
   ·obtain ⟨l,U,S,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨R,W⟩|⟨R,W,YB,s⟩|⟨R,W,YB,s⟩|⟨R,W,YB,s,YI⟩|⟨R,W,YB,s,YI⟩
    ·linarith only[E,C,J,K,h.pay.floor,av,yn,ya,n,A,d,F,B,M,P,S,W]
    ·rcases ubS h.q.hp (by decide) (170) with O|O
     ·linarith only[E,D,K,x,yn,ya,n,A,o,F,B,M,P,S,R,s,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
      ·linarith only[E,C,J,K,x,ay,n,A,F,B,M,P,S,R,s,O,f]
      ·linarith only[E,J,K,x,ya,n,A,F,B,M,P,S,R,W,YB,s,f]
    ·rcases ubS h.q.hp (by decide) (170) with O|O
     ·linarith only[h.q.he.2,YE,hg,A,o,d,W,O]
     ·linarith only[E,J,K,x,n,o,high.w5,d,F,B,M,P,S,R,W,s]
    ·linarith only[E,C,D,K,x,n,A,d,F,B,M,P,S,R,W,s]
    ·linarith only[E,C,D,K,x,n,A,d,F,B,M,P,S,R,W,s]
   ·obtain ⟨l,U⟩:=ued (extra) B (by decide)
    rcases se F B with ⟨R,W⟩|R
    ·simp only at W
     rcases h.ubv high with ⟨O,V⟩|⟨O,V,g,j⟩|⟨O,V,g,j⟩|⟨O,V,g,j,YG⟩|⟨O,V,g,j,YG⟩
     ·linarith only[E,I,C,J,K,h.pay.floor,av,yn,ya,n,A,d,F,B,U,W,V]
     ·linarith only[E,I,C,J,D,K,x,yn,ya,A,o,F,B,U,W,O,j]
     ·linarith only[E,I,J,K,x,n,o,high.w5,d,F,B,U,W,O,V,j]
     ·linarith only[E,I,C,D,K,x,n,A,d,F,B,U,W,O,V,j]
     ·linarith only[E,I,C,D,K,x,n,A,d,F,B,U,W,O,V,j]
    ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,g,j⟩|⟨O,V,g,j⟩|⟨O,V,g,j,YG⟩|⟨O,V,g,j,YG⟩
     ·linarith only[E,I,C,J,K,h.pay.floor,av,yn,ya,n,A,d,F,M,U,R,V]
     ·linarith only[E,I,C,J,D,K,x,yn,ya,A,o,F,M,U,R,O,j]
     ·linarith only[E,I,J,K,x,n,o,high.w5,d,F,M,U,R,O,V,j]
     ·linarith only[E,I,C,D,K,x,n,A,d,F,M,U,R,O,V,j]
     ·linarith only[E,I,C,D,K,x,n,A,d,F,M,U,R,O,V,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[I,C,J,m,K,N,Q,un,av,n,A,d,la,F,YA,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[I,C,J,m,K,N,Q,un,av,cm,n,A,d,la,F,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[I,C,J,m,K,N,Q,av,yn,ya,n,A,d,la,F,YA,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6162 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F6162 z:=by
 have h:=pay ⟨70242012,70242012,-71404929,14043463,43700967,-57744290,1269004,0,4000000010,130921719,1277442,22484955,-35933758,10417243,2250064,0,196717⟩ (1677543) ⟨by decide,by decide,by decide,cast76xa345k1⟩
 dsimp only [F6162,holds,coords,R6162,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa404k0:Rules53 .p 1024 ⟨25343176,25343176,-31950963,6215197,19611438,-25826495,-6405876,0,4000000010,85287065,643378,1378999,-9135456,68922,325001,658081,976888⟩:=by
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
  rcases cost with ⟨C,D,R,j⟩|⟨C,D,R,j,YF⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D,R⟩|⟨C,D⟩
  ·rcases h.vCases with N|⟨N,YD,YO,YN,YM,YL⟩
   ·rcases h.ucJ with ⟨O,S⟩|⟨O,S⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩
    ·linarith only[A,P,B,h.q.hs,I,M,un,U,Q,C,D,R,j,O]
    ·linarith only[A,P,h.q.hs,I,M,re,n,Q,C,D,R,j,N,O]
    ·linarith only[A,YA,P,I,M,n,Q,C,D,R,j,N,O,S,m]
    ·linarith only[A,YA,P,I,M,n,Q,C,D,R,j,N,O,S,m]
    ·linarith only[A,YA,P,I,M,n,Q,C,D,R,j,N,O,S,m]
    ·linarith only[A,B,I,M,n,x,Q,C,D,R,j,O,S,m,f]
    ·linarith only[A,B,I,M,n,x,Q,C,D,R,j,O,S,m,f]
   ·linarith only[A,P,I,M,YB,un,x,U,kz,C,D,R,j,N]
  ·linarith only[A,P,B,h.b0,h.so,M,YB,un,U,Q,C,D,R,j,YF]
  ·rcases h.cash67 with N|⟨N,YD⟩
   ·rcases h.noGPay with O|⟨O,S⟩|O
    ·linarith only[G,B,J,h.b0,h.so,az,hz.hw,C,O]
    ·linarith only[N,O]
    ·rcases h.ucJ with ⟨l,d⟩|⟨l,d⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩|⟨l,d,g,s⟩
     ·linarith only[N,l]
     ·linarith only[A,E,F,P,I,K,un,n,uv,x,U,C,D,O,d]
     ·rcases h.ucM with V|V|V|V|⟨V,YE⟩|V|V|V
      ·linarith only[N,V]
      ·linarith only[d,V]
      ·linarith only[A,E,F,G,B,W,I,n,Q,C,D,N,g,s,V]
      ·linarith only[A,E,F,G,B,J,W,I,K,n,Q,C,D,N,V]
      ·linarith only[A,E,F,B,J,I,K,un,n,U,Q,hz.hw,C,D,V]
      ·linarith only[A,E,F,G,J,I,n,U,Q,hz.hw,C,D,N,g,V]
      ·linarith only[A,E,F,G,B,W,I,K,n,x,Q,C,D,N,V]
      ·linarith only[A,E,F,G,B,W,I,K,n,x,Q,C,D,N,V]
     ·linarith only[A,E,F,YA,B,I,K,un,n,x,U,Q,C,D,s]
     ·linarith only[A,E,F,G,B,W,I,n,x,Q,C,D,N,g,s]
     ·rcases h.vCases with V|⟨V,YE,YK,YJ,YI,YH⟩
      ·rcases h.zero67 with o|o|o|⟨o,YG⟩|o|o|o
       ·linarith only[N,o]
       ·linarith only[d,o]
       ·linarith only[A,E,F,G,B,J,W,I,K,n,Q,C,D,N,o]
       ·linarith only[A,E,F,G,B,J,W,I,K,n,Q,C,D,N,YG]
       ·linarith only[A,E,F,G,B,J,W,I,n,Q,C,D,N,s,o]
       ·linarith only[A,E,F,G,B,J,W,I,K,n,Q,C,D,N,o]
       ·linarith only[A,E,F,G,B,J,W,I,K,n,Q,C,D,N,o]
      ·linarith only[A,E,F,G,P,I,YB,un,U,C,D,O,s,V,YE]
     ·linarith only[A,E,F,P,I,K,un,n,uv,x,U,C,D,O,s]
   ·linarith only[A,E,F,B,I,h.pay.floor,re,av,x,U,Q,hz.hw,C,D,YD]
  ·linarith only[A,E,F,B,J,h.pay.floor,un,av,rb,x,U,hz.hw,C,D,R]
  ·rcases h.noGPay with N|⟨N,YD⟩|N
   ·linarith only[G,B,J,h.b0,h.so,az,hz.hw,C,N]
   ·rcases h.cash67 with O|⟨O,S⟩
    ·linarith only[N,O]
    ·linarith only[A,E,F,G,B,J,W,I,h.pay.floor,yn,ya,U,Q,C,D,S]
   ·rcases h.ucJ with ⟨O,S⟩|⟨O,S⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩|⟨O,S,m,f⟩
    ·linarith only[A,E,F,G,B,J,I,av,U,Q,az,C,D,N,S]
    ·linarith only[A,E,F,P,I,K,un,n,uv,x,U,C,D,N,S]
    ·linarith only[A,E,F,B,J,I,K,n,U,Q,hz.hw,C,D,O,f]
    ·linarith only[A,E,F,YA,B,I,K,un,n,x,U,Q,C,D,f]
    ·linarith only[A,E,F,B,I,n,x,U,Q,hz.hw,C,D,O,m,f]
    ·linarith only[A,E,F,P,I,K,un,n,uv,x,U,C,D,N,f]
    ·linarith only[A,E,F,P,I,K,un,n,uv,x,U,C,D,N,f]
  ·linarith only[A,E,P,I,M,n,uv,uk,x,kz,YC,C,D,R]
  ·linarith only[A,E,F,P,M,n,uv,uk,x,kz,YC,C,D,R]
  ·rcases ubS h.q.hp (by decide) (255) with N|N
   ·linarith only[B,x,YC,C,N]
   ·linarith only[A,E,F,P,I,M,n,uv,uk,x,kz,C,D,N]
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
  rcases ucN cost hp with ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩
  ·rcases hf with D|D
   ·linarith only[O,I,B,F,V,h.so,P,C,S,R,j,N,M,Q,A,D]
   ·linarith only[O,I,B,F,h.q.hv.1,V,h.so,P,C,K,U,W,f,N,M,E,A,D]
  ·rcases hf with D|D
   ·linarith only[O,I,B,F,V,h.so,P,C,S,R,N,M,Q,A,J,D]
   ·linarith only[O,I,B,F,h.q.hv.1,V,h.so,P,C,K,U,W,f,N,M,A,J,D]
  ·rcases hf with D|D
   ·linarith only[I,B,F,V,h.so,P,C,S,R,N,M,Q,E,A,J,D]
   ·linarith only[I,B,F,V,P,C,K,U,N,M,Q,ef,gr,E,A,J,D]
  ·linarith only[O,I,B,F,P,h.pay.floor,S,R,U,N,M,Q,hw,gr,E,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,N,R⟩|⟨F,J,N,R⟩|⟨F,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,Q,P,O,A,B,W,f,j,U,hs,hL,hX,F,J,E]
    ·linarith only[I,C,D,Q,P,O,A,n,m,U,V,hs,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,Q,P,O,A,B,W,f,j,U,hs,F,J,N,R,E]
    ·linarith only[I,C,D,Q,P,O,A,n,m,U,V,hs,F,J,N,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,Q,P,O,A,B,W,f,j,U,hs,F,J,N,R,E]
    ·linarith only[I,C,D,Q,P,O,A,n,m,U,V,hs,F,J,N,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,h.q.hs,O,A,B,W,d,o,hs,rv,lmu,xmu,K,N,E]
    ·linarith only[I,C,D,Q,P,O,A,B,x,g,V,hs,K,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,S,Q,P,O,A,B,W,f,j,s,hs,hX,lmu,xmu,K,y,F]
   ·linarith only[C,D,Q,P,O,A,B,o,s,V,hs,rv,lmu,xmu,K,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with P|⟨P,YA⟩|⟨P,YA⟩|⟨P,YA⟩
  ·specialize one P
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,E,R,s⟩|⟨F,E,R⟩|⟨F,E,R⟩|⟨F,E⟩|⟨F,E,R,s⟩|⟨F,E,R⟩|⟨F,E,R,_⟩|⟨F,E⟩
   ·linarith only[D,h.q.hv.2,h.q.ha,m,o,hg,hw,A,F]
   ·linarith only[D,h.q.hv.2,h.q.ha,m,o,hg,hw,A,F]
   ·linarith only[C,I,D,m,o,N,K,U,av,hg,n,hw,A,la,F,E,R]
   ·linarith only[C,M,I,B,D,m,o,N,K,U,av,hg,n,A,la,F,E]
   ·rcases ubS h.q.hp (by decide) (409) with f|f
    ·linarith only[C,D,m,N,K,U,un,av,hg,n,A,la,F,E,R,s,f]
    ·rcases h.cash67 with J|⟨J,Q⟩
     ·rcases h.ueM high with ⟨W,d⟩|W|⟨W,d,YD,YG⟩|⟨W,d,YD,YG⟩
      ·linarith only[J,W]
      ·linarith only[C,B,O,N,K,x,n,A,P,F,E,R,s,f,J,W]
      ·linarith only[C,B,O,m,o,N,K,x,hg,n,A,F,E,R,s,J,d]
      ·linarith only[C,h.q.he.2,D,m,o,N,h.pay.floor,x,hg,n,A,F,E,R,s,J,YD]
     ·rcases h.uCases with W|⟨W,d,YD,YG,YJ⟩
      ·linarith only[C,B,O,m,o,N,K,n,P,F,E,R,s,f,J,W]
      ·linarith only[C,B,O,D,m,o,N,K,uv,hg,A,F,E,R,s,J,YD]
   ·rcases ubS h.q.hp (by decide) (358) with f|f
    ·linarith only[C,M,D,m,N,K,U,un,av,hg,n,A,la,F,E,R,f]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·linarith only[C,M,B,O,N,K,x,av,ay,n,A,P,F,E,R,f,J]
     ·rcases h.cash67 with W|⟨W,d⟩
      ·linarith only[C,M,B,O,m,o,N,K,x,ya,hg,n,A,F,E,R,J,W]
      ·rcases h.uCases with g|⟨g,YC,YF,YE,YQ⟩
       ·linarith only[C,M,B,O,m,o,N,K,ya,hg,n,A,F,E,R,J,W,g]
       ·linarith only[C,M,B,O,D,m,o,N,K,uv,hg,A,F,E,R,W,YF]
   ·rcases h.vCases with f|⟨f,YB,YT,YS,YL,YK⟩
    ·rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩
     ·linarith only[C,I,B,D,N,h.pay.floor,av,n,A,S,lm,P,F,E,R,Q]
     ·linarith only[C,I,B,D,N,x,n,A,S,P,F,E,R,J,Q,V]
     ·linarith only[C,I,O,N,x,yn,ya,A,lm,P,F,E,R,f,J,Q,V]
     ·linarith only[C,I,B,D,N,x,n,A,lm,P,F,E,R,J,Q,V]
     ·linarith only[C,I,B,D,N,x,n,A,lm,P,F,E,R,J,Q,V]
    ·rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩
     ·linarith only[YL,J]
     ·linarith only[C,I,O,N,U,n,A,S,P,F,E,R,f,YB,YK,V]
     ·linarith only[h.q.he.2,O,S,f,YB,j]
     ·linarith only[n,S,f,YB,Q]
     ·linarith only[n,S,f,YB,Q]
   ·rcases se P F with ⟨f,YB⟩|f
    ·simp only at YB
     rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩
     ·rcases h.cash67 with W|⟨W,d⟩
      ·linarith only[J,W]
      ·linarith only[C,M,I,B,O,N,h.pay.floor,av,n,A,S,lm,P,F,E,d]
     ·rcases ubS h.q.hp (by decide) (341) with W|W
      ·linarith only[C,M,I,D,N,x,yn,ya,hg,n,A,S,F,E,J,V,W]
      ·rcases h.ueM high with ⟨g,YC⟩|g|⟨g,YC,YF,YE⟩|⟨g,YC,YF,YE⟩
       ·linarith only[J,g]
       ·linarith only[C,M,I,B,O,N,x,n,A,P,F,E,J,V,W,g]
       ·rcases h.vCases with YH|⟨YH,YI,YP,YO,YN,YM⟩
        ·linarith only[C,M,I,B,O,N,x,A,P,F,E,J,Q,YC,YE,YH]
        ·linarith only[YC,YI]
       ·linarith only[C,M,I,O,N,x,n,A,P,F,E,J,Q,W,YF,YE]
     ·rcases h.vCases with W|⟨W,d,YD,YG,YJ,YR⟩
      ·linarith only[C,M,I,O,N,x,yn,ya,A,lm,P,F,E,J,Q,V,W]
      ·linarith only[h.q.he.2,O,S,j,W,d]
     ·linarith only[C,M,I,B,D,N,x,n,A,lm,P,F,E,J,Q,V]
     ·linarith only[C,M,I,B,D,N,x,n,A,lm,P,F,E,J,Q,V]
    ·rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V⟩|⟨J,Q,j,V,l⟩|⟨J,Q,j,V,l⟩
     ·linarith only[C,M,I,B,N,h.pay.floor,av,yn,ya,n,A,S,lm,P,E,f,Q]
     ·linarith only[C,M,I,B,D,N,x,n,A,S,P,E,f,J,Q,V]
     ·linarith only[C,M,I,O,N,x,n,A,S,high.w5,P,E,f,J,Q,V]
     ·linarith only[C,M,I,B,D,N,x,n,A,lm,P,E,f,J,Q,V]
     ·linarith only[C,M,I,B,D,N,x,n,A,lm,P,E,f,J,Q,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,B,O,D,m,o,N,K,U,av,A,S,lm,P,YA,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,B,O,D,m,o,N,K,U,av,cm,A,S,lm,P,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,B,O,D,m,o,N,K,U,av,cm,A,S,lm,YA,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6178 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F6178 z:=by
 have h:=pay ⟨25343176,25343176,-31950963,6215197,19611438,-25826495,-6405876,0,4000000010,85287065,643378,1378999,-9135456,68922,325001,658081,976888⟩ ⟨by decide,by decide,by decide,cast76xa404k0⟩
 dsimp only [F6178,holds,coords,R6178,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1167k1:MixRules62 .psi 512 ⟨172973992,155528756,-245700226,53919168,68931069,-122850098,-33307062,0,4698454,245700256,0,17811973,-36674432,239586,3641162,17992,2450658⟩ 0:=by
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
  rcases cost with ⟨C,E,U,S⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩
  ·rcases uqn (mix) C (by decide) with ⟨n,j,d,YB⟩|⟨n,j,d,YB,YG⟩
   ·rcases h.vCases with Q|⟨Q,l,YF,YE,YD,YC⟩
    ·rcases h.ucJ with ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩
     ·linarith only[B,A,J,I,W,O,N,x,C,E,U,S,Q,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
      ·linarith only[B,A,h.q.hs,J,I,W,f,g,N,C,E,U,S,Q]
      ·linarith only[B,A,J,I,YA,W,f,g,ya,N,C,E,U,S,Q,s]
     ·linarith only[B,o,A,J,I,f,N,C,E,U,S,Q,K,M,R]
     ·linarith only[B,o,A,J,I,f,N,C,E,U,S,Q,K,M,R]
     ·linarith only[B,o,A,J,I,f,N,C,E,U,S,Q,K,M,R]
     ·linarith only[B,o,A,J,I,f,N,C,E,U,S,Q,K,M,R]
     ·linarith only[B,o,A,J,I,f,N,C,E,U,S,Q,K,M,R]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·linarith only[B,A,J,I,m,W,ez,O,kz,C,E,U,S,Q]
     ·linarith only[ya,l,K]
   ·linarith only[B,A,J,m,W,g,O,N,kz,C,E,U,S,YB]
  ·rcases uhz (mix) C (by decide) with ⟨n,j⟩|⟨n,j,d⟩
   ·rcases h.noGPay with Q|⟨Q,l⟩|Q
    ·linarith only[D,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,C,Q]
    ·linarith only[B,F,G,D,A,P,J,I,W,O,N,C,E,Q]
    ·rcases h.ucJ with ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩
     ·linarith only[B,F,G,D,A,P,J,I,W,O,N,C,E,K]
     ·linarith only[B,F,G,A,J,I,YA,W,f,uv,ez,O,C,E,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
      ·linarith only[B,F,G,D,A,P,J,I,W,f,O,N,C,E]
      ·linarith only[B,F,G,D,A,J,I,YA,W,f,ya,O,N,C,E,s]
     ·linarith only[B,F,G,D,A,P,J,I,W,f,O,N,C,E]
     ·linarith only[B,F,G,D,A,P,J,I,W,f,O,N,C,E]
     ·linarith only[B,F,G,D,A,J,I,W,f,g,O,N,C,E]
     ·linarith only[B,F,G,D,A,J,I,W,f,g,O,N,C,E]
   ·linarith only[B,F,G,D,A,P,J,m,W,O,N,C,E,j]
  ·obtain ⟨n,j⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with Q|⟨Q,l⟩|Q
   ·linarith only[D,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,C,Q]
   ·linarith only[B,F,G,D,A,P,J,I,W,O,N,C,E,Q]
   ·rcases h.ucJ with ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩
    ·linarith only[B,F,G,D,A,P,J,I,W,O,N,C,E,K]
    ·linarith only[B,F,G,A,J,I,YA,W,f,uv,ez,O,C,E,M]
    ·linarith only[B,F,G,D,A,P,J,I,W,f,O,N,C,E]
    ·linarith only[B,F,G,D,A,P,J,I,W,f,O,N,C,E]
    ·linarith only[B,F,G,D,A,P,J,I,W,f,O,N,C,E]
    ·linarith only[B,F,G,D,A,J,I,W,f,g,O,N,C,E]
    ·linarith only[B,F,G,D,A,J,I,W,f,g,O,N,C,E]
  ·obtain ⟨n,j⟩:=ugT (mix) C (by decide)
   linarith only[B,F,G,D,A,P,J,I,m,W,O,N,C,E]
  ·rcases uqo (mix) C (by decide) with ⟨n,j,d⟩|⟨n,j,d⟩|⟨n,j⟩
   ·linarith only[B,F,A,h.b0,h.so,I,f,uk,ez,kz,x,C,E,j]
   ·linarith only[B,F,G,A,h.b0,h.so,f,uk,ez,kz,x,C,E,j]
   ·linarith only[B,F,G,A,h.b0,h.so,I,f,uk,ez,kz,x,E,n]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨J,K⟩|⟨J,K,V⟩
   ·rcases hf with I|I
    ·linarith only[F,E,D,M,h.bi,S,N,A,f,s,Q,R,P,C,I]
    ·linarith only[F,E,n,D,m,S,N,A,f,j,Q,R,P,B,C,I]
   ·rcases hf with I|I
    ·linarith only[F,E,D,M,m,S,N,W,U,Q,R,P,C,J,I]
    ·linarith only[F,E,n,D,m,S,N,A,f,j,Q,R,P,B,C,I]
  ·obtain ⟨J,K,V⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with I|I
   ·linarith only[F,E,D,m,S,N,A,W,U,Q,R,P,B,C,I]
   ·linarith only[F,E,n,D,m,S,N,A,f,j,Q,R,P,B,C,I]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨J,K,V⟩|⟨J,K⟩
   ·linarith only[E,D,m,S,N,o,W,Q,R,P,gr,her,B,O,K]
   ·linarith only[F,E,D,M,h.bi,N,W,U,Q,P,hw,gr,her,O,J]
  ·obtain ⟨J,K⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[F,E,D,M,h.bi,N,A,U,Q,P,hw,gr,her,B,O]
  ·obtain ⟨J,K⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[F,E,D,M,h.bi,N,A,U,Q,P,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step O with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·rcases ubS h.q.hp (by decide) (268) with Q|Q
     ·linarith only[D,h.q.hv.1,K,I,J,A,P,f,W,O,N,hs,hL,hX,wx0,wx1,C,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[D,F,B,K,I,J,U,P,N,hs,hL,hX,E,wx0,wx1,C,Q]
      ·linarith only[D,F,B,K,I,J,U,P,W,O,N,hs,hL,hX,wx0,wx1,C,V]
    ·linarith only[D,B,K,I,J,A,U,j,O,N,hs,hL,hX,wx0,wx1,C]
   ·rcases nu with C|C
    ·linarith only[D,F,B,K,I,J,A,P,f,W,O,N,hs,wx0,wx1,wx2,wx3,C]
    ·linarith only[D,B,K,I,J,A,U,j,O,N,hs,wx0,wx1,wx2,wx3,C]
   ·rcases nu with C|C
    ·linarith only[D,F,B,K,I,J,A,P,f,W,O,N,hs,wx0,wx1,wx2,wx3,C]
    ·linarith only[D,B,K,I,J,A,U,j,O,N,hs,wx0,wx1,wx2,wx3,C]
   ·rcases nu with C|C
    ·linarith only[D,F,B,h.q.hr,K,I,J,A,m,P,N,hk,lmu,xmu,E,wx2,C]
    ·linarith only[D,B,h.q.hr,K,I,J,A,s,n,N,hs,E,wx0,wx1,wx2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[F,B,K,I,J,A,m,P,o,N,hk,hL,hX,lmu,E,y71,S]
   ·linarith only[B,h.q.hs,K,I,J,A,m,n,o,N,hs,lmu,xmu,E,y71,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with E|⟨E,s⟩|⟨E,s⟩|⟨E,s⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨A,C,I,YC⟩|⟨A,C,I⟩|⟨A,C,I⟩|⟨A,C⟩|⟨A,C,I,YC⟩|⟨A,C,I⟩|⟨A,C,I,_⟩|⟨A,C⟩
   ·obtain ⟨o,n,YB,YI⟩:=compatibleMain67x0 (extra) A (by decide)
    linarith only[N,h.q.hv.2,h.q.ha,V,U,g,hw,B,A]
   ·obtain ⟨o,n,YB⟩:=compatibleMain67x1 (extra) A (by decide)
    linarith only[N,h.q.hv.2,h.q.ha,V,U,g,hw,B,A]
   ·obtain ⟨o,n,YB⟩:=uqj (extra) A (by decide)
    linarith only[D,F,N,V,U,M,P,l,yn,ya,g,f,hw,B,A,C,I]
   ·obtain ⟨o,n⟩:=uqk (extra) A (by decide)
    rcases ubS h.q.hp (by decide) (382) with K|K
    ·linarith only[D,Q,F,O,J,V,U,M,P,l,yn,ya,g,f,B,A,C]
    ·linarith only[D,Q,F,N,V,U,M,x,uv,f,hw,E,A,C,K]
   ·obtain ⟨o,n,YB,YI⟩:=uql (extra) A (by decide)
    linarith only[D,O,J,V,U,M,P,l,yn,ya,g,f,B,A,C,I,YC]
   ·obtain ⟨o,n,YB⟩:=uqm (extra) A (by decide)
    rcases ubS h.q.hp (by decide) (179) with K|K
    ·rcases step53 e (0) with R|R
     ·linarith only[N,h.q.ha,V,U,g,f,B,A,K,R]
     ·rcases h.vCases with d|⟨d,YG,YP,YF,YO,YN⟩
      ·rcases ubS h.q.hp (by decide) (178) with YA|YA
       ·linarith only[h.q.he.2,N,h.q.hv.2,h.q.ha,V,U,g,B,A,YA]
       ·linarith only[D,Q,V,U,M,x,l,g,B,la,A,C,I,K,R,d]
      ·linarith only[h.q.he.2,g,B,A,K,YG,YF]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[D,Q,O,J,j,M,x,l,ay,f,B,E,A,C,I,K,R]
     ·rcases step53 k (333) with d|d
      ·linarith only[D,Q,N,V,U,M,x,uv,f,E,A,C,I,K,d]
      ·rcases h.vCases with YA|⟨YA,YE,YM,YL,YK,YJ⟩
       ·linarith only[D,Q,O,J,j,M,x,l,ya,B,E,A,C,I,R,d,YA]
       ·linarith only[ya,R,YE]
   ·obtain ⟨o,n,YB,_⟩:=uiO (extra) A (by decide)
    rcases h.ubv high with ⟨K,W⟩|⟨K,W,m,YD⟩|⟨K,W,m,YD⟩|⟨K,W,m,YD,YH⟩|⟨K,W,m,YD,YH⟩
    ·linarith only[D,F,J,j,M,uv,l,f,B,S,lm,E,A,C,I,K]
    ·rcases ubS h.q.hp (by decide) (170) with R|R
     ·linarith only[D,F,N,j,M,x,yn,ya,g,B,S,A,C,I,K,m,R]
     ·linarith only[D,F,J,j,M,x,f,B,E,A,C,I,K,W,m,R]
    ·linarith only[D,F,J,j,M,x,f,S,high.w5,E,A,C,I,K,W]
    ·rcases ubS h.q.hp (by decide) (171) with R|R
     ·linarith only[D,F,N,j,M,x,g,f,B,lm,A,C,I,K,W,R]
     ·linarith only[D,F,J,j,M,x,f,high.w5,E,A,C,I,K,m,R]
    ·linarith only[D,F,J,j,M,x,f,B,lm,E,A,C,I,K,W,m]
   ·obtain ⟨o,n⟩:=ued (extra) A (by decide)
    rcases se E A with ⟨K,W⟩|K
    ·simp only at W
     linarith only[D,Q,F,O,J,j,M,x,l,f,B,S,lm,E,A,W]
    ·linarith only[D,Q,F,O,J,j,M,x,l,f,B,S,lm,E,C,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[Q,F,O,J,V,U,M,P,l,yn,ya,f,B,S,E,s,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[Q,F,O,J,V,U,M,P,l,yn,ya,cm,f,B,S,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[Q,F,O,J,V,U,M,P,un,l,f,B,S,E,s,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6199 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F6199 z:=by
 have h:=pay ⟨172973992,155528756,-245700226,53919168,68931069,-122850098,-33307062,0,4698454,245700256,0,17811973,-36674432,239586,3641162,17992,2450658⟩ (0) ⟨by decide,by decide,by decide,cast76xt1167k1⟩
 dsimp only [F6199,holds,coords,R6199,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb183k28:JRulesB72 .e .psi 1024 ⟨4000000500,4000000500,-3999999980,821227626,2634830219,-3456057705,-605980863,0,228221134,-152799993,68892215,1014424647,-1449374779,1177359,138458502,0,78857056⟩ 0 46494150:=by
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
  rcases cost with ⟨D,F,YI,s⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·have W:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨g,o,YD,YG⟩|⟨g,o,YD,YG,YJ⟩
   ·rcases ubS h.q.hp (by decide) (3) with V|V
    ·rcases h.ucJ with ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩
     ·linarith only[A,C,G,YF,YE,J,S,x,ue,f,N,D,F,s,W,O]
     ·rcases h.neg hz with K|⟨K,YA⟩
      ·linarith only[A,C,G,B,h.q.hs,J,S,x,n,f,N,D,F,s,W]
      ·linarith only[A,C,M,G,B,J,S,x,n,f,D,F,s,W,K]
     ·linarith only[A,C,R,G,J,S,n,l,N,D,F,s,W,O,Q,m]
     ·linarith only[A,C,R,G,J,S,n,l,N,D,F,s,W,O,Q,m]
     ·linarith only[A,C,R,G,J,S,n,l,N,D,F,s,W,O,Q,m]
     ·linarith only[A,C,R,G,B,J,n,N,D,F,s,W,O,Q,m,U]
     ·linarith only[A,C,R,G,B,J,n,N,D,F,s,W,O,Q,m,U]
    ·linarith only[A,C,G,j,YF,YE,J,S,n,uv,l,D,F,s,W,V]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with V|V
    ·linarith only[A,C,G,B,S,h.pay.pole.1,re,f,N,YC,D,F,s,YG,W]
    ·linarith only[A,C,R,G,S,I,n,ya,l,f,N,D,F,s,YG,W,V]
  ·have W:-2048≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨g,o⟩|⟨g,o,YD⟩
   ·rcases h.noGPay with V|⟨V,YB⟩|V
    ·linarith only[A,M,B,j,YF,YE,az,hz.hw,D,V]
    ·linarith only[A,C,E,j,J,h.pay.floor,re,l,f,N,az,hz.hw,D,F,W,YB]
    ·rcases h.ucJ with ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩
     ·linarith only[A,C,E,j,J,re,l,f,N,az,hz.hw,D,F,W,V,Q]
     ·linarith only[A,C,E,R,G,J,I,x,n,l,f,D,F,W,V,Q]
     ·linarith only[A,C,E,M,G,B,J,I,x,n,f,N,D,F,W,U]
     ·rcases h.zero67 with K|K|K|⟨K,YA⟩|K|K|K
      ·linarith only[A,O,K]
      ·linarith only[A,Q,K]
      ·linarith only[A,C,E,M,G,B,P,J,I,n,N,D,F,W,O,K]
      ·linarith only[A,C,E,M,G,B,J,I,x,n,f,N,D,F,W,YA]
      ·linarith only[A,C,E,G,B,J,x,n,f,N,hz.hw,D,F,W,U,K]
      ·linarith only[A,C,E,M,G,B,J,I,x,n,f,N,D,F,W,K]
      ·linarith only[A,C,E,M,G,B,J,I,x,n,f,N,D,F,W,K]
     ·linarith only[A,C,E,B,P,J,x,n,ue,f,N,D,F,W,m,U]
     ·rcases step53 p (6676) with K|K
      ·rcases h.zero67 with d|d|d|⟨d,YH⟩|d|d|d
       ·linarith only[A,O,d]
       ·linarith only[A,Q,d]
       ·linarith only[A,C,E,M,G,B,P,J,I,n,N,D,F,W,O,d]
       ·linarith only[A,C,E,B,P,J,I,re,x,n,ue,N,D,F,W,YH]
       ·linarith only[A,C,E,G,B,P,J,n,N,hz.hw,D,F,W,O,U,d]
       ·linarith only[A,C,E,B,P,J,I,re,x,n,ue,N,D,F,W,d]
       ·linarith only[A,C,E,G,B,P,J,I,n,N,hz.hw,D,F,W,O,d]
      ·linarith only[A,C,E,G,B,J,x,n,f,N,hz.hw,D,F,W,K]
     ·rcases h.zero67 with K|K|K|⟨K,YA⟩|K|K|K
      ·linarith only[A,O,K]
      ·linarith only[A,Q,K]
      ·linarith only[A,C,E,M,G,B,P,J,I,n,N,D,F,W,O,K]
      ·linarith only[A,C,E,B,P,J,I,re,x,n,ue,N,D,F,W,YA]
      ·linarith only[A,C,E,G,B,P,J,n,N,hz.hw,D,F,W,O,U,K]
      ·linarith only[A,C,E,B,P,J,I,re,x,n,ue,N,D,F,W,K]
      ·linarith only[A,C,E,M,G,B,P,J,I,n,N,D,F,W,O,K]
   ·rcases h.noGPay with V|⟨V,YB⟩|V
    ·linarith only[A,M,B,j,YF,YE,az,hz.hw,D,V]
    ·linarith only[A,C,E,j,h.pay.floor,re,l,f,N,az,hz.hw,D,F,o,W,YB]
    ·rcases h.ucJ with ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩
     ·linarith only[A,C,E,j,re,l,f,N,az,hz.hw,D,F,o,W,V,Q]
     ·linarith only[A,C,E,R,G,I,x,n,l,f,D,F,o,W,V,Q]
     ·linarith only[A,C,E,M,G,B,I,x,n,f,N,D,F,o,W,U]
     ·linarith only[A,C,E,R,G,B,I,x,n,f,N,D,F,o,W,U]
     ·linarith only[A,C,E,B,P,x,n,ue,f,N,D,F,o,W,m,U]
     ·rcases h.zero67 with K|K|K|⟨K,YA⟩|K|K|K
      ·linarith only[A,O,K]
      ·linarith only[A,Q,K]
      ·linarith only[A,C,E,M,G,B,P,I,n,N,D,F,o,W,O,K]
      ·linarith only[A,C,E,B,P,I,re,x,n,ue,N,D,F,o,W,YA]
      ·linarith only[A,C,E,G,B,P,n,N,hz.hw,D,F,o,W,O,U,K]
      ·linarith only[A,C,E,B,P,I,re,x,n,ue,N,D,F,o,W,K]
      ·linarith only[A,C,E,G,B,P,I,n,N,hz.hw,D,F,o,W,O,K]
     ·rcases h.zero67 with K|K|K|⟨K,YA⟩|K|K|K
      ·linarith only[A,O,K]
      ·linarith only[A,Q,K]
      ·linarith only[A,C,E,M,G,B,P,I,n,N,D,F,o,W,O,K]
      ·linarith only[A,C,E,B,P,I,re,x,n,ue,N,D,F,o,W,YA]
      ·linarith only[A,C,E,G,B,P,n,N,hz.hw,D,F,o,W,O,U,K]
      ·linarith only[A,C,E,B,P,I,re,x,n,ue,N,D,F,o,W,K]
      ·linarith only[A,C,E,M,G,B,P,I,n,N,D,F,o,W,O,K]
  ·have W:-4096≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨g,o⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with V|⟨V,YB⟩|V
   ·linarith only[A,M,B,j,YF,YE,az,hz.hw,D,V]
   ·linarith only[A,C,E,j,J,h.pay.floor,re,l,f,N,az,hz.hw,D,F,W,YB]
   ·rcases h.ucJ with ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩|⟨O,Q,m,U⟩
    ·linarith only[A,C,E,j,J,re,l,f,N,az,hz.hw,D,F,W,V,Q]
    ·linarith only[A,C,E,R,G,J,I,x,n,l,f,D,F,W,V,Q]
    ·linarith only[A,C,E,M,G,B,J,I,x,n,f,N,D,F,W,U]
    ·linarith only[A,C,E,R,G,B,J,I,x,n,f,N,D,F,W,U]
    ·linarith only[A,C,E,B,P,J,x,n,ue,f,N,D,F,W,m,U]
    ·linarith only[A,C,E,R,G,J,I,x,n,l,f,D,F,W,V,U]
    ·linarith only[A,C,E,R,G,J,I,x,n,l,f,N,D,F,W,U]
  ·have W:-4096≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨g,o⟩:=ugT (mix) D (by decide)
   linarith only[A,C,E,M,B,j,J,um,n,rb,f,N,D,F,W]
  ·have W:-4096≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨g,o,YD⟩|⟨g,o,YD⟩|⟨g,o⟩
   ·rcases ubS h.q.hp (by decide) (127) with V|V
    ·linarith only[A,B,l,YC,D,V]
    ·linarith only[A,C,E,G,YF,YE,J,S,n,uv,l,kz,F,g,W,V]
   ·rcases ubS h.q.hp (by decide) (127) with V|V
    ·linarith only[A,B,l,YC,D,V]
    ·linarith only[A,C,E,G,YF,YE,S,n,uv,l,kz,F,g,o,W,V]
   ·linarith only[A,C,E,R,G,YF,YE,J,S,n,uk,l,YC,F,g,W]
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
  have R:-4096≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,J⟩|⟨C,J⟩|⟨C,J,V⟩|⟨C,J,V⟩|⟨C,J⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨Q,U⟩|⟨Q,U,l⟩
   ·rcases hf with M|M
    ·linarith only[A,I,B,E,K,h.q.hK,N,h.pay.floor,f,uv,n,j,m,lf,J,R,M]
    ·linarith only[A,I,B,E,h.q.hv.1,P,O,N,D,F,n,d,g,j,m,C,J,R,M]
   ·rcases hf with M|M
    ·linarith only[A,I,B,E,K,P,O,N,D,f,uv,j,m,J,Q,R,M]
    ·rcases ubS h.q.hp (by decide) (613) with W|W
     ·linarith only[A,B,h.q.hv.1,K,h.q.ha,P,O,m,C,M,W]
     ·linarith only[A,I,B,E,P,O,N,D,F,un,n,j,m,J,Q,R,M,W]
  ·obtain ⟨Q,U,l⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with M|M
   ·linarith only[A,I,B,E,K,P,O,N,D,f,uv,j,m,C,J,R,M]
   ·rcases h.far1 m more C with W|W
    ·rcases ubS h.q.hp (by decide) (562) with x|x
     ·linarith only[A,B,h.q.hv.1,K,h.q.ha,P,O,m,C,M,x]
     ·rcases h.vCases with o|⟨o,YB,YE,YD,YC,YA⟩
      ·rcases h.bucket m with S|⟨S,s⟩|⟨S,s⟩|⟨S,s⟩
       ·linarith only[A,h.q.hc,I,B,E,P,O,N,D,f,n,C,J,R,M,x,o,S]
       ·linarith only[A,I,B,E,P,O,N,D,f,n,d,g,C,J,R,M,o,S,s]
       ·linarith only[A,I,B,E,P,O,N,D,f,n,d,g,j,C,J,R,M,o,S]
       ·linarith only[A,I,B,E,P,O,N,D,f,n,d,g,C,J,R,M,o,S,s]
      ·linarith only[A,I,B,E,K,P,O,N,D,F,j,m,C,J,R,M,YB,YA]
    ·linarith only[A,I,B,E,P,O,N,D,F,f,n,d,g,j,C,J,R,M,W]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨Q,U,l⟩|⟨Q,U⟩
   ·linarith only[A,B,E,K,P,O,N,D,f,uv,j,gr,her,C,V,U,R]
   ·linarith only[A,I,B,E,K,N,F,h.pay.floor,f,n,j,hw,gr,her,V,Q,R]
  ·obtain ⟨Q,U⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,B,E,K,N,F,h.pay.floor,f,n,j,hw,gr,her,C,V,R]
  ·obtain ⟨Q,U⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,B,E,K,N,F,h.pay.floor,f,n,j,hw,gr,her,C,J,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step m with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 F
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with K|K
    ·rcases ubS h.q.hp (by decide) (537) with W|W
     ·linarith only[A,J,E,V,P,O,N,C,B,av,yn,l,m,hs,hL,wx0,wx1,Q,K,W]
     ·linarith only[A,J,E,I,f,P,O,N,C,ut,s,hs,hL,F,wx1,Q,W]
    ·linarith only[A,J,E,I,P,O,N,C,B,x,s,m,hs,hL,wx0,wx1,Q,K]
   ·rcases nu with K|K
    ·linarith only[A,J,E,I,V,P,O,N,C,B,av,yn,l,m,hs,wx0,wx1,wx3,Q,K]
    ·linarith only[A,J,E,I,P,O,N,C,B,x,s,m,hs,wx0,wx1,wx3,Q,K]
   ·rcases nu with K|K
    ·linarith only[A,J,E,I,V,P,O,N,C,B,av,yn,l,m,hs,wx0,wx1,wx3,Q,K]
    ·linarith only[A,J,E,I,P,O,N,C,B,x,s,m,hs,wx0,wx1,wx3,Q,K]
   ·rcases nu with K|K
    ·linarith only[A,J,E,I,P,O,N,C,B,re,av,d,hs,rv,lmu,F,wx2,Q,K]
    ·rcases uca nuq with W|⟨W,YD⟩
     ·linarith only[A,J,E,I,P,O,N,C,B,x,s,hs,F,wx0,wx2,Q,K,W]
     ·rcases h.vCases with U|⟨U,YH,YG,YF,YE,YB⟩
      ·rcases step53 k (0) with S|S
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YA|YA
        ·rcases step53 i (0) with n|n
         ·linarith only[A,J,V,P,O,N,C,B,x,d,hk,F,wx0,wx2,Q,S,n]
         ·linarith only[A,J,E,f,P,O,N,C,re,ut,uk,hk,F,wx0,wx2,Q,n]
        ·linarith only[A,J,E,P,O,N,C,h.limit,ut,uk,l,hk,F,wx0,wx2,Q,U,S,YA]
       ·linarith only[A,J,E,I,N,C,B,d,hk,F,wx0,wx2,Q,U,S]
      ·rcases ubS h.q.hp (by decide) (0) with S|S
       ·linarith only[A,E,rv,U,S]
       ·linarith only[A,J,E,I,f,P,O,N,C,B,hs,F,wx0,wx2,Q,YB,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with j|j
   ·linarith only[A,E,I,V,P,O,N,C,B,av,d,yn,l,g,hs,lmu,F,y71,Q,j]
   ·rcases uca nuq with K|⟨K,o⟩
    ·linarith only[A,E,I,P,O,N,C,ut,s,g,ie,hs,lmu,F,y71,Q,j,K]
    ·rcases h.vCases with W|⟨W,YD,YK,YJ,YI,YC⟩
     ·rcases step53 k (0) with U|U
      ·rcases step53 i (0) with S|S
       ·linarith only[A,V,P,O,N,C,B,x,d,g,hk,F,y71,Q,j,K,U,S]
       ·linarith only[A,E,f,P,O,N,C,re,ut,uk,g,hk,F,y71,Q,K,o,S]
      ·linarith only[A,E,I,N,C,B,d,g,hk,F,y71,Q,K,o,W,U]
     ·rcases ubS h.q.hp (by decide) (0) with U|U
      ·linarith only[A,E,rv,W,U]
      ·linarith only[A,E,I,f,P,O,N,C,B,g,hs,F,y71,Q,K,o,YC,U]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,W,YG⟩|⟨D,P,W⟩|⟨D,P,W⟩|⟨D,P⟩|⟨D,P,W,YG⟩|⟨D,P,W⟩|⟨D,P,W,_⟩|⟨D,P⟩
   ·have f:-4096≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE,YL,YR⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,E,K,YM,o,h.so,hg,hw,C,D]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE,YL⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,E,K,YM,o,h.so,hg,hw,C,D]
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE,YL⟩:=uqj (extra) D (by decide)
    linarith only[A,J,B,E,o,N,M,F,d,av,hg,hw,C,la,D,P,W,f]
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (460) with V|V
    ·linarith only[A,J,O,B,E,o,N,M,F,d,av,hg,C,la,D,P,f,V]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[A,J,O,B,Q,o,N,M,F,av,ay,hg,C,la,D,P,f,V,S]
     ·linarith only[A,J,O,B,Q,o,h.so,N,M,F,d,uv,ya,hg,C,D,P,f,S]
   ·have f:-4096≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE,YL,YR⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (409) with V|V
    ·rcases step53 i (0) with S|S
     ·linarith only[A,B,E,YM,o,hg,C,la,D,V,S]
     ·rcases ubS h.q.hp (by decide) (408) with U|U
      ·linarith only[A,B,E,K,YM,o,h.so,hg,C,D,U]
      ·linarith only[A,J,B,K,o,h.so,N,M,d,av,C,I,D,P,YG,f,S,U]
    ·rcases h.vCases with S|⟨S,j,g,x,YJ,YI⟩
     ·linarith only[A,J,B,Q,o,h.so,N,M,d,av,C,I,D,P,YG,f,V,S]
     ·linarith only[A,J,Q,K,N,M,F,ie,C,I,D,P,YG,f,V,j,YI]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE,YL⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (358) with V|V
    ·linarith only[A,J,O,B,Q,E,o,N,M,F,d,av,hg,C,la,D,W,f]
    ·linarith only[A,J,O,B,Q,K,o,h.so,N,M,F,uv,I,D,W,f,V]
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE,YL,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨V,n⟩|⟨V,n,YK,YD⟩|⟨V,n,YK,YD⟩|⟨V,n,YK,YD,YQ⟩|⟨V,n,YK,YD,YQ⟩
    ·linarith only[A,J,B,K,N,h.pay.floor,uv,av,C,R,lm,I,D,P,W,f,n]
    ·rcases h.vCases with S|⟨S,j,g,x,YJ,YI⟩
     ·linarith only[A,J,B,E,N,d,yn,ya,C,R,I,D,P,W,f,V,YK,YD]
     ·linarith only[A,J,B,Q,N,F,C,R,I,D,P,W,f,YD,S,j,YI]
    ·rcases h.ueM high with ⟨S,j⟩|S|⟨S,j,g,x⟩|⟨S,j,g,x⟩
     ·linarith only[A,V,S]
     ·rcases ubS h.q.hp (by decide) (340) with U|U
      ·linarith only[A,B,K,YM,hg,lm,n,U]
      ·rcases h.vCases with YC|⟨YC,YW,YV,YU,YT,YS⟩
       ·rcases step53 k (853) with YN|YN
        ·linarith only[A,B,C,lm,I,D,n,YC,YN]
        ·linarith only[A,J,B,Q,N,d,C,I,D,P,W,f,V,YD,U,YC,YN]
       ·linarith only[A,B,Q,R,YK,S,YC]
     ·rcases ubS h.q.hp (by decide) (341) with U|U
      ·linarith only[A,B,hg,C,n,j,g,U]
      ·linarith only[A,J,Q,N,un,d,uv,ie,C,I,D,P,W,f,g,x,U]
     ·rcases h.vCases with U|⟨U,m,l,s,YH,YP⟩
      ·rcases ubS h.q.hp (by decide) (341) with YC|YC
       ·linarith only[A,B,hg,lm,n,j,U,YC]
       ·linarith only[A,J,B,Q,N,d,C,high.w5,I,D,P,W,f,V,x,U,YC]
      ·linarith only[A,j,m]
    ·linarith only[A,J,E,K,N,d,ie,C,lm,I,D,P,W,f,V,n,YD]
    ·linarith only[A,J,E,K,N,d,ie,C,lm,I,D,P,W,f,V,n,YD]
   ·have f:-4096≤yJ:=by clear * - jm D;omega
    obtain ⟨YF,YE⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨V,n⟩|V
    ·simp only at n
     rcases h.ubv high with ⟨S,j⟩|⟨S,j,g,x⟩|⟨S,j,g,x⟩|⟨S,j,g,x,YJ⟩|⟨S,j,g,x,YJ⟩
     ·linarith only[A,J,O,B,K,N,h.pay.floor,uv,av,C,R,lm,I,D,n,f,j]
     ·linarith only[A,J,O,B,E,N,d,yn,ya,C,R,I,D,n,f,S,g,x]
     ·rcases h.vCases with U|⟨U,m,l,s,YH,YP⟩
      ·linarith only[A,J,O,B,N,d,yn,ya,C,lm,I,D,n,f,S,j,x,U]
      ·linarith only[A,B,Q,R,g,U,m]
     ·linarith only[A,J,O,E,K,N,d,ie,C,lm,I,D,n,f,S,j,x]
     ·linarith only[A,J,O,E,K,N,d,ie,C,lm,I,D,n,f,S,j,x]
    ·rcases h.vCases with S|⟨S,j,g,x,YJ,YI⟩
     ·rcases h.ubv high with ⟨U,m⟩|⟨U,m,l,s⟩|⟨U,m,l,s⟩|⟨U,m,l,s,YH⟩|⟨U,m,l,s,YH⟩
      ·linarith only[A,J,O,B,K,N,h.pay.floor,av,C,R,lm,I,P,V,f,S,m]
      ·linarith only[A,J,O,B,E,N,d,yn,ya,C,R,I,P,V,f,U,l,s]
      ·linarith only[A,J,O,B,N,d,yn,ya,C,lm,I,P,V,f,S,U,m,s]
      ·linarith only[A,J,O,E,K,N,d,ie,C,lm,I,P,V,f,U,m,s]
      ·linarith only[A,J,O,E,K,N,d,ie,C,lm,I,P,V,f,U,m,s]
     ·rcases h.ubv high with ⟨U,m⟩|⟨U,m,l,s⟩|⟨U,m,l,s⟩|⟨U,m,l,s,YH⟩|⟨U,m,l,s,YH⟩
      ·linarith only[A,YJ,U]
      ·linarith only[A,J,O,B,Q,N,F,C,R,I,P,V,f,S,j,YI,s]
      ·linarith only[A,B,Q,R,S,j,l]
      ·linarith only[A,ie,R,S,j,m]
      ·linarith only[A,ie,R,S,j,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   rcases hb2 I with YA|⟨YA,YO⟩|YA
   ·linarith only[A,O,B,Q,E,o,N,M,F,d,av,C,la,I,YB,y,f,YA]
   ·linarith only[A,B,Q,E,o,N,M,F,d,av,C,la,I,YB,y,f,YA,YO]
   ·linarith only[A,O,B,E,K,N,h.pay.floor,d,av,C,R,lm,I,YB,y,f,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   rcases hb3 I with YA|⟨YA,YO,Yf⟩|YA
   ·linarith only[A,O,B,Q,E,o,N,M,F,d,av,cm,C,la,I,y,f,YA]
   ·linarith only[A,B,Q,E,o,N,M,F,d,av,cm,C,la,I,y,f,YA,YO]
   ·linarith only[A,O,B,E,K,N,h.pay.floor,d,av,cm,C,R,lm,I,y,f,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,O,B,Q,o,N,M,F,d,av,C,R,lm,la,I,YB,y,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6222 (z:Site74) (J:ℚ) (b:J+4096≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6222 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,821227626,2634830219,-3456057705,-605980863,0,228221134,-152799993,68892215,1014424647,-1449374779,1177359,138458502,0,78857056⟩ (0) (46494150) ⟨by decide,by decide,by decide,jet76eb183k28⟩
 dsimp only [F6222,holds,coords,R6222,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (185976600:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt554k1:Rules53 .a 32 ⟨117375484,77637615,-119317222,31899737,27758999,-59658596,-9676800,919313,15128329,121155874,0,15187118,-25883157,5042775,2542694,1035192,840461⟩:=by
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
  rcases cost with ⟨C,D,I,V⟩|⟨C,D,I,V,YH⟩|⟨C,D⟩|⟨C,D,I⟩|⟨C,D⟩|⟨C,D,I⟩|⟨C,D,I⟩|⟨C,D⟩
  ·rcases h.vCases with R|⟨R,YG,YP,YO,YN,YM⟩
   ·rcases h.ucJ with ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩
    ·linarith only[A,B,F,G,uk,ue,o,W,S,C,D,I,V,R,Q]
    ·rcases ubS h.q.hp (by decide) (0) with P|P
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·rcases h.neg hz with YA|⟨YA,YL⟩
       ·linarith only[A,B,h.q.hs,F,G,re,f,m,o,S,C,D,I,V,R]
       ·linarith only[A,B,F,G,re,f,m,o,YC,C,D,I,V,R,YA]
      ·linarith only[A,B,F,G,h.limit,re,f,m,ya,S,C,D,I,V,R,j]
     ·linarith only[A,N,B,F,YB,G,f,m,g,C,D,I,V,R,U,P]
    ·linarith only[A,N,B,F,G,f,m,g,S,C,D,I,V,R,U,n]
    ·linarith only[A,N,B,F,G,f,m,g,S,C,D,I,V,R,U,n]
    ·linarith only[A,N,B,F,G,f,m,g,S,C,D,I,V,R,U,n]
    ·linarith only[A,N,B,F,G,f,m,g,S,C,D,I,V,R,U,n]
    ·linarith only[A,N,B,F,G,f,m,g,S,C,D,I,V,R,U,n]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
    ·linarith only[A,B,F,G,K,f,o,ez,W,kz,C,D,I,V,R]
    ·linarith only[ya,YG,Q]
  ·linarith only[A,B,F,K,f,o,W,S,kz,YC,C,D,I,V,YH]
  ·rcases h.noGPay with R|⟨R,YG⟩|R
   ·linarith only[A,E,M,J,h.q.hv.1,O,h.q.ha,F,G,K,o,W,S,C,D,R]
   ·linarith only[A,E,M,J,B,O,F,G,f,o,W,S,C,D,R]
   ·rcases h.ucJ with ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩|⟨Q,U,n,d⟩
    ·linarith only[A,E,M,J,B,O,F,G,f,o,W,S,C,D,Q]
    ·linarith only[A,E,M,B,F,G,h.limit,f,m,uv,g,ez,W,C,D,U]
    ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
    ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
    ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
    ·rcases h.zero67 with P|P|P|⟨P,YF⟩|P|P|P
     ·linarith only[Q,P]
     ·linarith only[U,P]
     ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
     ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
     ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
     ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
     ·rcases step53 p (121) with j|j
      ·linarith only[A,E,M,J,O,F,G,h.limit,f,m,g,W,S,C,D,P,j]
      ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
    ·linarith only[A,E,M,J,B,O,F,G,f,m,o,W,S,C,D]
  ·linarith only[A,E,M,J,B,O,F,K,f,o,W,S,C,D,I]
  ·linarith only[A,E,M,J,B,O,F,G,K,f,o,W,S,C,D]
  ·rcases ubS h.q.hp (by decide) (3) with R|R
   ·linarith only[h.q.hv.1,ez,YC,C,R]
   ·rcases h.neg hz with Q|⟨Q,U⟩
    ·rcases h.vCases with P|⟨P,YF,YK,YJ,YI,YE⟩
     ·rcases h.ucJ with ⟨j,s⟩|⟨j,s⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩|⟨j,s,x,YD⟩
      ·linarith only[A,E,N,B,F,YB,G,uk,g,az,C,D,I,R,P,j]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
       ·rcases step53 e (0) with l|l
        ·linarith only[A,E,B,h.q.hK,F,G,f,m,o,C,D,I,R,P,l]
        ·linarith only[A,E,B,F,G,f,m,g,ez,C,D,I,R,s,YA,l]
       ·rcases step53 k (0) with l|l
        ·linarith only[A,E,h.q.hv.1,h.b0,YB,G,f,m,ez,C,D,I,R,YA,l]
        ·linarith only[A,E,N,B,F,G,f,m,C,D,I,Q,P,YA,l]
      ·linarith only[A,E,N,B,F,YB,G,f,m,g,C,D,I,P,s,x]
      ·linarith only[A,E,N,B,F,YB,G,f,m,g,C,D,I,P,s,x]
      ·linarith only[A,E,N,B,F,YB,G,f,m,g,C,D,I,P,s,x]
      ·linarith only[A,E,N,B,F,YB,G,f,m,g,C,D,I,P,s,x]
      ·linarith only[A,E,N,B,F,YB,G,f,m,g,C,D,I,P,s,x]
     ·linarith only[A,E,B,F,G,K,o,ez,kz,C,D,I,Q,P,YE]
    ·rcases h.vCases with P|⟨P,YF,YK,YJ,YI,YE⟩
     ·linarith only[A,E,B,F,G,K,m,o,YC,C,D,I,R,Q,P]
     ·rcases ubS h.q.hp (by decide) (4) with j|j
      ·linarith only[B,ez,C,U,P,j]
      ·linarith only[A,E,J,B,h.q.hv.2,F,G,K,o,C,D,I,Q,YE,j]
  ·linarith only[A,E,M,B,F,YB,K,m,o,ez,kz,YC,C,D,I]
  ·linarith only[A,E,M,B,F,YB,G,K,m,o,ez,kz,YC,C,D]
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
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩
  ·rcases hf with D|D
   ·linarith only[J,I,F,h.q.hK,R,h.so,Q,A,P,W,K,O,N,M,B,D]
   ·linarith only[J,I,h.q.he.1,F,h.q.ha,R,h.so,Q,A,U,K,O,N,M,C,B,D]
  ·rcases hf with D|D
   ·linarith only[J,I,F,R,h.so,Q,A,S,P,K,O,N,M,C,E,D]
   ·linarith only[J,I,h.q.he.1,F,h.q.ha,R,h.so,Q,A,U,K,O,N,M,B,E,D]
  ·linarith only[I,F,R,h.so,Q,A,S,K,O,N,M,gr,her,C,B,E]
  ·linarith only[J,I,F,R,Q,A,V,P,K,O,M,hw,gr,her,C,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,P,S⟩|⟨D,J,P,S⟩|⟨D,J,P⟩
   ·rcases nu with C|C
    ·linarith only[E,F,B,O,K,N,A,m,j,Q,V,U,hk,hL,hX,D,J,C]
    ·linarith only[E,B,W,O,K,N,A,f,Q,V,U,hk,hL,hX,D,J,C]
   ·rcases nu with C|C
    ·linarith only[E,F,B,O,K,N,A,m,j,Q,V,U,hk,D,J,P,S,C]
    ·linarith only[E,B,W,O,K,N,A,f,Q,V,U,hk,D,J,P,S,C]
   ·rcases nu with C|C
    ·linarith only[E,F,B,O,K,N,A,m,j,Q,V,U,hk,D,J,P,S,C]
    ·rcases ubS h.q.hp (by decide) (7) with R|R
     ·linarith only[E,h.q.he.2,W,O,K,N,A,f,Q,V,hk,D,J,P,S,C,R]
     ·linarith only[E,F,B,O,K,N,A,f,Q,U,hk,I,J,P,S,R]
   ·rcases nu with C|C
    ·linarith only[E,F,B,O,K,N,A,m,j,Q,V,U,hk,rv,lmu,xmu,P,C]
    ·rcases uca nuq with R|⟨R,d⟩
     ·linarith only[E,B,W,O,K,N,A,f,Q,U,hk,I,D,J,P,C,R]
     ·linarith only[E,B,h.q.hr,O,K,N,A,x,o,Q,U,hk,I,D,J,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[F,B,h.q.ha,O,K,N,A,j,Q,n,U,hk,hX,lmu,xmu,I,y,D]
   ·rcases uca nuq with C|⟨C,g⟩
    ·linarith only[B,O,K,N,A,f,s,Q,n,U,hk,lmu,xmu,I,y,D,C]
    ·linarith only[F,B,h.q.hr,O,K,N,A,o,Q,n,U,hk,xmu,I,y,D,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,E,N,YB⟩|⟨C,E,N⟩|⟨C,E,N⟩|⟨C,E⟩|⟨C,E,N,YB⟩|⟨C,E,N⟩|⟨C,E,N,_⟩|⟨C,E⟩
   ·linarith only[Q,YE,f,YC,j,hg,hw,B,C]
   ·linarith only[Q,YE,f,YC,j,hg,hw,B,C]
   ·linarith only[D,I,Q,f,YC,j,M,A,av,s,hg,d,hw,B,C,E,N]
   ·rcases ubS h.q.hp (by decide) (14) with O|O
    ·linarith only[D,V,I,Q,f,YC,j,M,A,av,s,hg,B,la,C,E,O]
    ·rcases h.vCases with S|⟨S,W,n,m,YD,YI⟩
     ·linarith only[D,V,I,K,F,R,j,M,A,x,ay,B,J,C,E,O,S]
     ·linarith only[D,V,I,F,R,M,A,s,d,B,J,C,E,O,S,W,YI]
   ·rcases h.vCases with O|⟨O,l,YM,YL,YJ,YG⟩
    ·rcases ubS h.q.hp (by decide) (12) with S|S
     ·linarith only[D,Q,f,YC,j,M,A,x,s,hg,B,la,C,E,N,YB,S]
     ·linarith only[D,K,F,R,j,M,A,x,s,J,C,E,N,YB,O,S]
    ·linarith only[D,F,R,j,M,A,s,hg,d,B,C,E,N,YB,O,l,YG]
   ·rcases ubS h.q.hp (by decide) (11) with O|O
    ·rcases h.vCases with S|⟨S,W,n,m,YD,YI⟩
     ·rcases ubS h.q.hp (by decide) (10) with U|U
      ·linarith only[YF,Q,YE,f,YC,j,hg,B,C,U]
      ·rcases step53 e (0) with g|g
       ·linarith only[Q,f,YC,j,hg,d,B,C,O,g]
       ·linarith only[D,V,F,YC,M,un,x,s,hg,B,la,C,E,N,O,S,g]
     ·linarith only[YF,hg,B,C,O,W,m]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[D,V,K,F,R,M,A,x,ay,d,B,J,C,E,N,O,S]
     ·rcases step53 k (21) with U|U
      ·linarith only[D,V,Q,YC,j,M,un,x,ay,d,B,J,C,E,N,O,U]
      ·rcases h.vCases with g|⟨g,YK,YR,YQ,YP,YO⟩
       ·linarith only[D,V,K,F,R,M,A,x,J,C,E,N,O,S,U,g]
       ·linarith only[ya,S,YK]
   ·rcases h.vCases with O|⟨O,l,YM,YL,YJ,YG⟩
    ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,n,m⟩|⟨S,W,n,m⟩|⟨S,W,n,m,YD⟩|⟨S,W,n,m,YD⟩
     ·linarith only[D,I,K,F,R,M,av,s,B,P,lm,J,C,E,N,O,S]
     ·rcases ubS h.q.hp (by decide) (10) with U|U
      ·linarith only[D,I,Q,f,R,M,un,x,s,hg,P,lm,C,E,N,n,U]
      ·rcases step53 p (79) with g|g
       ·linarith only[D,I,R,M,un,x,ay,d,B,J,C,E,N,O,W,m,U,g]
       ·linarith only[D,I,K,F,R,M,un,x,s,B,J,C,E,N,O,W,U]
     ·rcases ubS h.q.hp (by decide) (10) with U|U
      ·linarith only[YF,f,hg,lm,O,W,U]
      ·linarith only[D,I,F,R,M,un,x,ay,B,lm,J,C,E,N,O,W,U]
     ·rcases ubS h.q.hp (by decide) (11) with U|U
      ·linarith only[D,I,Q,R,M,un,x,ay,hg,d,B,lm,C,E,N,W,U]
      ·linarith only[D,I,K,F,R,M,un,x,ay,B,high.w5,J,C,E,N,O,U]
     ·rcases ubS h.q.hp (by decide) (11) with U|U
      ·linarith only[D,I,Q,R,M,un,x,ay,hg,d,B,lm,C,E,N,W,U]
      ·linarith only[D,I,K,F,R,M,un,x,ay,B,high.w5,J,C,E,N,O,U]
    ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,n,m⟩|⟨S,W,n,m⟩|⟨S,W,n,m,YD⟩|⟨S,W,n,m,YD⟩
     ·linarith only[YJ,S]
     ·rcases step53 p (99) with U|U
      ·linarith only[YE,B,P,J,C,O,l,m,U]
      ·linarith only[D,I,F,R,M,A,s,d,B,P,J,C,E,N,O,l,YG]
     ·linarith only[YF,F,P,O,l,n]
     ·linarith only[d,P,O,l,W]
     ·linarith only[d,P,O,l,W]
   ·rcases se J C with ⟨O,l⟩|O
    ·simp only at l
     linarith only[D,V,I,K,F,R,M,A,x,s,d,B,P,lm,J,C,E]
    ·linarith only[D,V,I,K,F,R,M,A,x,s,d,B,P,lm,J,E,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 J with YA|⟨YA,YH⟩|YA
   ·linarith only[V,I,K,F,f,R,j,M,A,av,s,d,B,J,o,y,YA]
   ·linarith only[I,K,F,R,j,M,A,un,av,s,d,B,J,o,y,YA,YH]
   ·linarith only[V,I,K,F,R,M,A,x,s,d,B,P,lm,J,o,y,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,I,K,F,f,R,j,M,A,av,s,cm,d,B,P,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with YA|⟨YA,YH,YU,YT,YS,YN⟩
   ·linarith only[V,I,K,F,f,R,j,M,A,x,s,B,P,J,o,y,YA]
   ·linarith only[V,I,F,R,j,M,A,s,d,B,P,J,o,y,YA,YH,YN]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6262 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F6262 z:=by
 have h:=pay ⟨117375484,77637615,-119317222,31899737,27758999,-59658596,-9676800,919313,15128329,121155874,0,15187118,-25883157,5042775,2542694,1035192,840461⟩ ⟨by decide,by decide,by decide,cast76xt554k1⟩
 dsimp only [F6262,holds,coords,R6262,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
