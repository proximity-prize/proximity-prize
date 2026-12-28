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
theorem uATt (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F730 z:=by
 have h:=pay ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ (0) ⟨by decide,by decide,by decide,uBR3⟩
 change 86136593580032+((-17771506)*z.cr+(527807232*z.db+(582045696*z.dt+(291022848*z.du+((-194779904)*z.joint+((-4123494)*z.sr+((-65975904)*z.x10+((-104832576)*z.x14+(131951808*z.x15+((-159071040)*z.x17+(82146257*z.x18+((-505120913)*z.x19+((-236784384)*z.x4+((-36377856)*z.x5+(582045696*z.x6+((-7464150)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxi (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F731 z:=by
 have h:=pay ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩ ⟨by decide,by decide,by decide,uDNl⟩
 change 86814570682816+((-3177542)*z.cr+(531460010*z.db+((-19321022370)*z.dt+(302609410*z.du+((-7867302)*z.sr+((-71572176)*z.x10+((-85706248)*z.x14+(143144272*z.x15+((-159465058)*z.x17+(80844331*z.x18+((-526597933)*z.x19+((-302609770)*z.x4+((-239918552)*z.x5+(605218618*z.x6+((-2727632)*z.xr)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F732 z:=by
 have h:=pay ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrO (P:=2048) (by decide))⟩⟩
 change 87509736357888+((-41635942)*z.cr+(626069764*z.db+((-19457315324)*z.dt+(292188610*z.du+((-212085398)*z.joint+((-83484739)*z.x10+((-166911676)*z.x14+(146534294*z.x15+((-125219132)*z.x17+(83455788*z.x18+((-501743508)*z.x19+(15738126*z.x27+((-418396952)*z.x4+((-269493570)*z.x5+(499859522*z.x6+((-15738126)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLR (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F733 z:=by
 exact (le_refl (0:ℚ))
theorem uAxj (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F734 z:=by
 have h:=pay ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ (3834217) ⟨by decide,by decide,by decide,uBX0⟩
 change 89174145019648+((-5835646)*z.back+((-37665050)*z.cr+(418340644*z.db+(700389854*z.dt+(286871864*z.du+((-5000)*z.joint+((-3834217)*z.mix+((-1446332)*z.sr+((-57056400)*z.x10+((-17355980)*z.x14+(114096800*z.x15+((-172759064)*z.x17+(73537542*z.x18+((-474490206)*z.x19+((-358362232)*z.x4+((-250819430)*z.x5+(349537901*z.x6+((-11847343)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAxk (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F735 z:=by
 have h:=pay ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,uBXs⟩
 change 90979112929024+((-5903619)*z.back+((-87258919)*z.cr+(394074207*z.db+(733288889*z.dt+(290610391*z.du+((-354089061)*z.joint+((-7235551)*z.sr+((-51731908)*z.x10+(103447816*z.x15+((-187146575)*z.x17+(65056340*z.x18+((-459098547)*z.x19+((-343962956)*z.x4+((-255621738)*z.x5+(354081061*z.x6+((-6370938)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAf4 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F736 z:=by
 have h:=pay ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=2048) (by decide))⟩⟩
 change 91358741135360+((-4844332)*z.back+((-55043546)*z.cr+(596050744*z.db+(524706596*z.dt+(293463780*z.du+((-440870868)*z.joint+((-64166961)*z.x10+((-174253042)*z.x14+(123486962*z.x15+((-165129858)*z.x17+(87126485*z.x18+((-499230267)*z.x19+(3350502*z.x27+((-461023584)*z.x4+((-377412778)*z.x5+(355883836*z.x6+((-3350502)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxl (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F736 z:=by
 have h:=pay ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=512) (by decide))⟩⟩
 change 91358741135360+((-4844332)*z.back+((-55043546)*z.cr+(596050744*z.db+(524706596*z.dt+(293463780*z.du+((-440870868)*z.joint+((-64166961)*z.x10+((-174253042)*z.x14+(123486962*z.x15+((-165129858)*z.x17+(87126485*z.x18+((-499230267)*z.x19+(3350502*z.x27+((-461023584)*z.x4+((-377412778)*z.x5+(355883836*z.x6+((-3350502)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf5 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F737 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=128) (by decide))⟩
 change 93059219274240+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATu (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F738 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=256) (by decide))⟩
 change 93060366758912+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAq (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F739 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=512) (by decide))⟩
 change 93062661728256+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf6 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F740 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=1024) (by decide))⟩
 change 93067251666944+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf7 (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F741 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=2048) (by decide))⟩
 change 93076431544320+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxm (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F742 z:=by
 have h:=pay ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCGm (P:=128) (by decide))⟩⟩
 change 98226011111424+((-4969618)*z.back+((-55833914)*z.cr+(651325240*z.db+(585345532*z.dt+(319643426*z.du+((-100)*z.joint+((-71949313)*z.x10+((-187783188)*z.x14+(142725286*z.x15+((-175744800)*z.x17+(93675624*z.x18+((-554870996)*z.x19+(5726508*z.x27+((-483115766)*z.x4+((-410578548)*z.x5+(388128750*z.x6+((-5726508)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLS (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F743 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=128) (by decide))⟩
 change 102697137547520+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxn (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F744 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=256) (by decide))⟩
 change 102697368703488+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLT (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F745 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=512) (by decide))⟩
 change 102697831015424+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLU (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F746 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=1024) (by decide))⟩
 change 102698755639296+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLV (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F747 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=2048) (by decide))⟩
 change 102700604887040+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLW (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F748 z:=by
 exact (le_refl (0:ℚ))
theorem uAxo (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F749 z:=by
 have h:=pay ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,uCRI⟩
 change 104907134770176+((-14884354)*z.cr+(647705310*z.db+(710283274*z.dt+(355145636*z.du+((-10000)*z.joint+((-9182144)*z.sr+((-88521965)*z.x10+((-115515744)*z.x14+((-89861170)*z.x15+((-178101706)*z.x17+(100046353*z.x18+((-98425719)*z.x19+((-454551454)*z.x4+((-6000)*z.x5+(429681500*z.x6+((-5600672)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAr (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F750 z:=by
 have h:=pay ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,uDNh⟩
 change 109802905785984+((-892332)*z.cr+(645249454*z.db+((-19122998998)*z.dt+(380565014*z.du+((-7457888)*z.sr+((-83831344)*z.x10+((-97021752)*z.x14+(167661408*z.x15+((-212902326)*z.x17+(104715543*z.x18+((-652940685)*z.x19+((-529371002)*z.x4+((-331368938)*z.x5+(730048498*z.x6+((-338472)*z.xr)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLX (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F751 z:=by
 have h:=pay ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩ ⟨by decide,by decide,by decide,uDNn⟩
 change 121499042430336+((-20202650)*z.cr+(734836776*z.db+((-19168145148)*z.dt+(367418408*z.du+((-6586586)*z.sr+((-82544294)*z.x10+((-153820782)*z.x14+(55944176*z.x15+((-250838818)*z.x17+(115870343*z.x18+((-478597513)*z.x19+((-48508998)*z.x27+((-637819062)*z.x4+((-409760252)*z.x5+(643986098*z.x6+(48508998*z.x8+((-9452718)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxp (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F752 z:=by
 have h:=pay ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,uDNW⟩
 change 122481662536320+((-121836730)*z.cr+(660603726*z.db+((-18999148502)*z.dt+(415363806*z.du+((-9735088)*z.sr+((-98924652)*z.x10+((-47390616)*z.x14+(109088400*z.x15+((-217514502)*z.x17+(87601715*z.x18+((-523293017)*z.x19+((-413666598)*z.x4+((-219635758)*z.x5+(830727414*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxq (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F753 z:=by
 have h:=pay ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,(uDNS (P:=1024) (by decide))⟩
 change 122966172786688+((-124147200)*z.cr+(662095408*z.db+((-19000640184)*z.dt+(415363806*z.du+((-20799642)*z.joint+((-10037986)*z.sr+((-101417763)*z.x10+((-43896076)*z.x14+((-21792762)*z.x15+((-212528280)*z.x17+(87145600*z.x18+((-256088356)*z.x19+((-329391420)*z.x4+((-219635758)*z.x5+(830727414*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLY (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F754 z:=by
 have h:=pay ⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩ ⟨by decide,by decide,by decide,(uDNd (P:=256) (by decide))⟩
 change 122975520723456+((-70779220)*z.cr+(676242664*z.db+((-19014787440)*z.dt+(415363806*z.du+((-55007318)*z.joint+((-3992380)*z.sr+((-93639859)*z.x10+((-73599140)*z.x14+((-34374560)*z.x15+((-228084088)*z.x17+(117275996*z.x18+((-276610964)*z.x19+((-445105120)*z.x4+((-219635758)*z.x5+(830727414*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxr (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F755 z:=by
 have h:=pay ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,(uDNT (P:=2048) (by decide))⟩
 change 130401217032192+((-107282972)*z.cr+(727533706*z.db+((-18947439002)*z.dt+(445026076*z.du+((-9031356)*z.sr+((-112044175)*z.x10+((-58419280)*z.x14+(224087070*z.x15+((-220937726)*z.x17+(97243705*z.x18+((-766355571)*z.x19+((-363508960)*z.x4+((-282510392)*z.x5+(890048352*z.x6+((-4264414)*z.xr)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATv (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F756 z:=by
 have h:=pay ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩ ⟨by decide,by decide,by decide,uChW⟩
 change 139018644283808+((-79611182)*z.cr+(731394146*z.db+(627405486*z.dt+(439699908*z.du+((-478622132)*z.joint+((-4422838)*z.sr+((-100000200)*z.x10+((-91693838)*z.x14+(125446298*z.x15+((-239699508)*z.x17+(132578335*z.x18+((-623170439)*z.x19+((-892969060)*z.x4+((-326223524)*z.x5+(819713822*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATw (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F757 z:=by
 have h:=pay ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩ ⟨by decide,by decide,by decide,uChX⟩
 change 139576881518560+((-61718122)*z.cr+(761979066*z.db+(738759742*z.dt+(475184702*z.du+((-100)*z.joint+((-3428778)*z.sr+((-100000200)*z.x10+((-86793964)*z.x14+(199999200*z.x15+((-275184302)*z.x17+(133110575*z.x18+((-808293277)*z.x19+((-1225024324)*z.x4+((-612512502)*z.x5+(579395484*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxs (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F758 z:=by
 have h:=pay ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,uChY⟩
 change 145458328064320+((-61781820)*z.cr+(764675622*z.db+(957041078*z.dt+(466642056*z.du+((-100)*z.joint+((-3432318)*z.sr+((-100000200)*z.x10+((-98033166)*z.x14+((-121790232)*z.x15+((-266641656)*z.x17+(121095187*z.x18+((-144156379)*z.x19+((-675447524)*z.x4+((-611493320)*z.x5+(576417474*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxt (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F759 z:=by
 have h:=pay ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,uBX6⟩
 change 176499044446464+((-11479068)*z.back+((-44445700)*z.cr+(880581260*z.db+(1338059880*z.dt+(563171430*z.du+((-686244056)*z.joint+((-18960928)*z.sr+((-82596599)*z.x10+((-152216632)*z.x14+(165161198*z.x15+((-397978232)*z.x17+(151311725*z.x18+((-879612353)*z.x19+((-757444632)*z.x4+((-488058262)*z.x5+(686228056*z.x6+((-15064802)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLZ (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F760 z:=by
 have h:=pay ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,uBX7⟩
 change 178254876725248+((-11586922)*z.back+((-43056102)*z.cr+(882059348*z.db+(1359944256*z.dt+(569103336*z.du+((-825212662)*z.joint+((-19416070)*z.sr+((-81532786)*z.x10+((-149890440)*z.x14+(163033572*z.x15+((-406037764)*z.x17+(150822929*z.x18+((-882927837)*z.x19+((-734597356)*z.x4+((-495678066)*z.x5+(693436672*z.x6+((-15523616)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F761 z:=by
 have h:=pay ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ (4207041) ⟨by decide,by decide,by decide,uBXz⟩
 change 179541127197184+((-11675226)*z.back+((-86250140)*z.cr+(835276744*z.db+(1402683912*z.dt+(573960116*z.du+((-699354762)*z.joint+((-8414082)*z.mix+((-2818228)*z.sr+((-113748945)*z.x10+((-33818738)*z.x14+(227465888*z.x15+((-346462226)*z.x17+(145978537*z.x18+((-947372539)*z.x19+((-715891032)*z.x4+((-501916818)*z.x5+(699338762*z.x6+((-20942424)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf8 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F762 z:=by
 have h:=pay ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,uBXx⟩
 change 186673448491008+((-12038022)*z.back+((-143918408)*z.cr+(761348508*z.db+(1578276820*z.dt+(593913854*z.du+((-1187773710)*z.joint+((-7995468)*z.sr+((-71718665)*z.x10+((-23997324)*z.x14+(143405330*z.x15+((-450476524)*z.x17+(107938167*z.x18+((-845225351)*z.x19+((-639037390)*z.x4+((-527548304)*z.x5+(723587090*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxv (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F763 z:=by
 have h:=pay ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrQ⟩⟩
 change 200899944251392+((-73822408)*z.cr+(1473552910*z.db+((-18689442374)*z.dt+(696027634*z.du+((-100)*z.joint+((-193693297)*z.x10+((-390138682)*z.x14+(387385396*z.x15+((-308641040)*z.x17+(191593117*z.x18+((-1275004949)*z.x19+(40749170*z.x27+((-1000000900)*z.x4+((-782617370)*z.x5+(999999800*z.x6+((-40749170)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAFg (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F764 z:=by
 have h:=pay ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩ ⟨by decide,by decide,by decide,uBR8⟩
 change 218633449868032+((-14468279)*z.cr+(1254106880*z.db+(1676748032*z.dt+(732713728*z.du+((-936272384)*z.joint+((-14914782)*z.sr+((-161371259)*z.x10+((-198650634)*z.x14+(322742518*z.x15+((-409971210)*z.x17+(208494839*z.x18+((-1263951085)*z.x19+((-521393152)*z.x4+((-521393152)*z.x5+(1465427456*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uAxw (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F765 z:=by
 have h:=pay ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrP (P:=256) (by decide))⟩⟩
 change 219892266565632+((-102943120)*z.cr+(1575738028*z.db+((-18629680836)*z.dt+(736514298*z.du+((-100)*z.joint+((-209798571)*z.x10+((-419626588)*z.x14+(269285828*z.x15+((-316917156)*z.x17+(209705607*z.x18+((-1065194419)*z.x19+(13777538*z.x27+((-1000000900)*z.x4+((-811668954)*z.x5+(999999800*z.x6+((-13777538)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxx (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F766 z:=by
 have h:=pay ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrN⟩⟩
 change 219942908592128+((-99969900)*z.cr+(1580018210*z.db+((-18623093634)*z.dt+(739231144*z.du+((-100)*z.joint+((-210455547)*z.x10+((-419875972)*z.x14+(264909220*z.x15+((-318320050)*z.x17+(209753903*z.x18+((-1057892393)*z.x19+(11778142*z.x27+((-840787566)*z.x4+((-858026812)*z.x5+(999999800*z.x6+((-11778142)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATx (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F767 z:=by
 have h:=pay ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,(uDd5 (P:=128) (by decide))⟩
 change 276363771632128+((-14539466)*z.cr+(1594539656*z.db+(1540496648*z.dt+(933759576*z.du+((-100)*z.joint+((-18768906)*z.sr+((-206027533)*z.x10+((-248725014)*z.x14+(412053866*z.x15+((-521704510)*z.x17+(263557732*z.x18+((-1609369974)*z.x19+((-2007230068)*z.x4+((-803615374)*z.x5+(1128913796*z.x6+((-456354)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf9 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F768 z:=by
 have h:=pay ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBXv⟩⟩
 change 287043564339200+((-20418184)*z.back+((-187961480)*z.cr+(1839877052*z.db+(1747946604*z.dt+(907078820*z.du+((-1846191422)*z.joint+((-192647041)*z.x10+((-547504150)*z.x14+(352986264*z.x15+((-521784738)*z.x17+(273746075*z.x18+((-1501503341)*z.x19+(4798752*z.x27+((-1705596980)*z.x4+((-41879320)*z.x5+(1814087638*z.x6+((-4798752)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxy (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F769 z:=by
 have h:=pay ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ (15990174) ⟨by decide,by decide,by decide,uCBN⟩
 change 402086256316032+((-29056903)*z.back+((-152005347)*z.cr+(1888828262*z.db+(3175810508*z.dt+(1298683599*z.du+((-5000)*z.joint+((-15990174)*z.mix+((-6300521)*z.sr+((-257269204)*z.x10+((-75606255)*z.x14+(514522408*z.x15+((-784145191)*z.x17+(335482022*z.x18+((-2148672029)*z.x19+((-1597285302)*z.x4+((-994486403)*z.x5+(1592110262*z.x6+((-57940522)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAxz (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F770 z:=by
 have h:=pay ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩ ⟨by decide,by decide,by decide,uDNe⟩
 change 412477245679296+((-65757662)*z.cr+(2248633492*z.db+((-17061409276)*z.dt+(1153633570*z.du+((-3653204)*z.sr+((-139702363)*z.x10+((-529250228)*z.x14+((-674240828)*z.x15+((-1160573812)*z.x17+(341342396*z.x18+((-153434552)*z.x19+((-286344968)*z.x27+((-2116789612)*z.x4+((-1381345252)*z.x5+(1729492008*z.x6+(286344968*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx0 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F771 z:=by
 have h:=pay ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBWn⟩⟩
 change 416460984811520+((-23367056)*z.back+((-268812681)*z.cr+(2764266957*z.db+(2209909557*z.dt+(1319882919*z.du+((-1788309899)*z.joint+((-325019874)*z.x10+((-794344290)*z.x14+(418550345*z.x15+((-669843171)*z.x17+(397168145*z.x18+((-1904112006)*z.x19+(4380964*z.x27+((-1832886221)*z.x4+((-1700111931)*z.x5+(1597977550*z.x6+((-4380964)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F772 z:=by
 have h:=pay ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ (46951184) ⟨by decide,by decide,by decide,uBXy⟩
 change 420940696874240+((-27849232)*z.back+((-23862469)*z.cr+(1980520397*z.db+(3419419223*z.dt+(1370281928*z.du+((-5000)*z.joint+((-46951184)*z.mix+((-5249180)*z.sr+((-179721786)*z.x10+((-250794897)*z.x14+(359427572*z.x15+((-1010838356)*z.x17+(401433472*z.x18+((-2131126972)*z.x19+((-1652568929)*z.x4+((-1202857080)*z.x5+(1729251902*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx2 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F773 z:=by
 have h:=pay ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩ ⟨by decide,by decide,by decide,(uBWl (P:=2048) (by decide))⟩
 change 421709388892160+((-24683277)*z.back+((-447693488)*z.cr+(1850580545*z.db+(2846960461*z.dt+(1356709613*z.du+((-10)*z.joint+((-36694337)*z.sr+((-246935466)*z.x10+(493863912*z.x15+((-862838681)*z.x17+((-1039677825)*z.x18+((-810888680)*z.x19+((-1864460724)*z.x4+((-1748271510)*z.x5+(1641936221*z.x6+((-21971481)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F774 z:=by
 have h:=pay ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ (47722381) ⟨by decide,by decide,by decide,uBX3⟩
 change 427378991151104+((-27899027)*z.back+((-32756540)*z.cr+(1965098453*z.db+(3443519773*z.dt+(1373020626*z.du+((-2746014253)*z.joint+((-47722381)*z.mix+((-5323562)*z.sr+((-168652776)*z.x10+((-254772275)*z.x14+(337289553*z.x15+((-1035715074)*z.x17+(407552718*z.x18+((-2117846898)*z.x19+((-1642020581)*z.x4+((-1206375063)*z.x5+(1732580043*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx3 (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F775 z:=by
 have h:=pay ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,(uBWw (P:=2048) (by decide))⟩
 change 427570258296832+((-25016586)*z.back+((-90682351)*z.cr+(2154184927*z.db+(3008281999*z.dt+(1375041606*z.du+((-10)*z.joint+((-45580176)*z.sr+((-211417316)*z.x10+((-356308689)*z.x14+(422827612*z.x15+((-952206974)*z.x17+((-1332437392)*z.x18+((-465424806)*z.x19+((-1793853387)*z.x4+((-1771819788)*z.x5+(1759797004*z.x6+((-37128190)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F776 z:=by
 have h:=pay ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ (0) ⟨by decide,by decide,by decide,uBWr⟩
 change 440900678111232+((-25779071)*z.back+((-132817855)*z.cr+(2213447976*z.db+(3377151686*z.dt+(1416967984*z.du+((-1073355697)*z.joint+((-25964111)*z.sr+((-177112797)*z.x10+((-442254398)*z.x14+(354209594*z.x15+((-1062742390)*z.x17+((-1010562838)*z.x18+((-760598740)*z.x19+((-1860595789)*z.x4+((-1825630537)*z.x5+(1715168114*z.x6+((-55022373)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgA (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F777 z:=by
 have h:=pay ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,uDNi⟩
 change 457819243846528+((-35275668)*z.cr+(2580050862*z.db+((-16849857190)*z.dt+(1294703950*z.du+((-18910142)*z.sr+((-240108907)*z.x10+((-529440162)*z.x14+((-546586440)*z.x15+((-1090175072)*z.x17+(436607823*z.x18+((-433610015)*z.x19+((-275688936)*z.x27+((-2064040996)*z.x4+((-1561036206)*z.x5+(1886126686*z.x6+(275688936*z.x8+((-814244)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uyt (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F778 z:=by
 have h:=pay ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,uDNg⟩
 change 463240487279232+((-34003886)*z.cr+(2612235460*z.db+((-16805488744)*z.dt+(1314593406*z.du+((-19053046)*z.sr+((-245203487)*z.x10+((-533048534)*z.x14+((-552038316)*z.x15+((-1098372978)*z.x17+(441779199*z.x18+((-436075545)*z.x19+((-274186546)*z.x27+((-2065901078)*z.x4+((-1585017102)*z.x5+(1908210544*z.x6+(274186546*z.x8+((-1305136)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx5 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F779 z:=by
 have h:=pay ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩ ⟨by decide,by decide,by decide,uChC⟩
 change 475099083870208+((-27914468)*z.back+((-41897426)*z.cr+(2220272882*z.db+(56002*z.dt+(1535272754*z.du+((-10000)*z.joint+((-36138596)*z.sr+((-195510764)*z.x10+((-293978600)*z.x14+(390989528*z.x15+((-1144251226)*z.x17+(453031311*z.x18+((-2379261593)*z.x19+((-2000006000)*z.x4+((-1958135798)*z.x5+(1879617168*z.x6+((-15903982)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLb (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F780 z:=by
 have h:=pay ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩ ⟨by decide,by decide,by decide,(uChD (P:=2048) (by decide))⟩
 change 475506749657088+((-29714468)*z.back+((-41722720)*z.cr+(2217065524*z.db+(3839691164*z.dt+(1535272754*z.du+((-10000)*z.joint+((-36435180)*z.sr+((-194443981)*z.x10+((-292904808)*z.x14+(388855962*z.x15+((-1146384792)*z.x17+(453361111*z.x18+((-2377457827)*z.x19+((-2000006000)*z.x4+((-1958135798)*z.x5+(1879617168*z.x6+((-15184230)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLc (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F781 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=128) (by decide))⟩
 change 550783198224128+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F782 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=256) (by decide))⟩
 change 550789578866176+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLd (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F783 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=512) (by decide))⟩
 change 550802340150272+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·rcases ubS h.modT (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,uk,ezr,erz,z0x1,z0x3,Z13,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.bi,h.pay.pos,re,un,ue,erz,kwz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z40]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hr,h.b0,h.bi,h.pay.pos,re,ut,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30]
       ·rcases step53 k (-1) with Z60|Z60
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,uk,ez,z0x1,z0x3,Z10,Z13,yj,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ez,ezr,z0x0,z0x1,z0x3,Z13,yj,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,erz,z0x1,z0x3,Z13,yj,Z20,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z30,Z31,Z32,Z33]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z30,Z31,Z32,Z33]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,ya,ez,z0x0,z0x1,z0x3,Z13,yj,Z30,Z31,Z33,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x3,Z13,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z14,yj]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,z0x0,z0x1,Z11,yj,Z30,Z32,Z33]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[le_max_right (T-2) 0,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,Z31,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z30,Z40,Z50,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,ut,ez,erz,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z33,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z11,yj,Z20,Z33,Z40,Z41]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z30,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z12,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z12,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z12,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z12,yj,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z12,yj,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,z0x0,z0x1,Z12,yj,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z12,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z12,yj,Z30,Z40,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,hz.hw,z0x0,z0x1,Z12,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z12,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z12,yj,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z12,yj,Z20,Z33]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,z0x0,z0x1,Z11,yj,Z30,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z21]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,ut,av,ez,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z20]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·rcases h.fix with Z30|⟨Z30,Z31,Z32⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.bi,h.pay.pos,av,uk,ez,kwz,z0x0,z0x1,Z12,yj,Z20,Z21,Z31]
    ·rcases ubS h.q.hp (by decide) (31) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,z0x0,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,ez,kz,kwz,z0x1,Z10,Z12,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.floor,ut,ez,z0x0,z0x1,Z12,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,ez,z0x0,z0x1,Z12,yj,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.floor,ut,ez,z0x0,z0x1,Z12,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.bi,h.so,ut,ez,z0x0,z0x1,Z12,yj,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,ez,z0x0,z0x1,Z12,yj,Z20,Z21,Z22,Z23]
   ·rcases h.neg hz with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hK,h.b0,h.so,h.pay.pos,ut,uk,ez,z0x0,z0x1,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uv,ez,kwz,z0x0,z0x1,Z12,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z10,Z11,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.2,h.q.hK,h.b0,h.bi,h.pay.floor,ut,av,uk,cm,hg,ie,lf,z0x1,Z11,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,cm,hg,ie,z0x1,Z10,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,hg,z0x0,z0x1,Z12,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (140) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,cm,ie,z0x0,z0x1,Z12,yj,Z20,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,yj,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x2,Z11,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.pay.pos,un,ut,av,cm,hg,ie,ef,z0x0,z0x2,Z11,Z12,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.bi,h.pay.floor,um,ut,uv,av,cm,hg,ie,hw,gr,z0x2,Z10,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,z0x0,z0x2,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,z0x0,z0x1,Z11,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (134) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hk,hs,hL,wx0,wx1,wx3,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,ie,hs,hL,g0x0,wx0,wx1,wx3,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,hg,ie,hs,hL,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,ur,hs,rv,lmu,g0x0,wx2,wx5,yj,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,ie,hs,g0x0,wx0,wx2,wx5,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,g0x0,wx0,wx2,wx5,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,eSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,g0x0,y71,w71,yj,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,cm,ie,hs,lmu,g0x0,y71,w71,yj,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ur,cm,ie,hs,g0x0,y71,w71,yj,Z10,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   specialize jm g0x0
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22,yj]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (115) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·rcases step53 e (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax1,Z21,yj,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,wax0,wax1,Z21,yj,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,Z21,yj,Z30]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (102) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax3,Z23,yj,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z23,yj,Z30]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases h.cash67 with Z30|⟨Z30,Z31⟩
    ·rcases ubS h.q.hp (by decide) (89) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,yn,ya,hg,ie,high.eq,wax0,wax2,Z22,yj,Z30,Z40]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z30,Z50]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,ie,high.eq,g0x0,wax0,wax2,Z22,yj,Z30,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,ya,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,hg,ie,high.eq,wax0,wax2,Z22,yj,Z30,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.floor,ut,hg,high.eq,wax0,wax2,Z22,yj,Z30,Z52]
    ·rcases ubS h.q.hp (by decide) (89) with Z40|Z40
     ·rcases ubS h.modT (by decide) (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,av,yn,ya,hg,ie,high.eq,wax0,wax2,Z22,yj,Z40,Z50]
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·rcases ubS h.modT (by decide) (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,Z30,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ie,g0x0,wax0,wax2,Z22,yj,Z40,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,uv,hg,high.eq,wax0,wax2,Z22,yj,Z30,Z52]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.bi,h.pay.floor,av,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z41,Z50]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (85) with Z60|Z60
       ·rcases step53 i (0) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.ha,h.bi,ut,hg,high.eq,wax0,wax1,wax2,Z22,yj,Z40,Z42,Z43,Z60,Z70]
        ·rcases ubS h.q.hp (by decide) (84) with Z80|Z80
         ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z80]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z43,Z50,Z70,Z80]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z43,Z50,Z60]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,ay,Z51,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,ya,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z53,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z42,Z51,Z53]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.bi,ut,yn,ya,hg,high.eq,lm,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z43,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,Z30,Z41,Z60]
      ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
       ·linarith only[le_max_right (T-2) 0,Z40,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hi,high.eq,g0x0,Z30,Z41,Z42,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z50,Z62,Z63]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z50,Z63]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z41,Z43]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z43,Z50]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,Z34,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z35,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,ut,yn,ya,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z42,Z50,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,g0x0,g0x1,y,y2,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,g0x0,g0x1,y,y2,yj,Z10,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,g0x1,y,y2,yj,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,g0x0,y,y2,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,high.w2,lm,g0x0,y,y2,yj,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,av,cm,ie,high.eq,high.w2,lm,g0x0,y,y2,yj,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases ubV hb0 (by decide) (26) with Z10|Z10
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.w2,lm,g0x0,g0x1,y,y2,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ie,high.eq,high.w2,g0x0,g0x1,y,y2,yj,Z20,Z21,Z25]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,lm,y,y2,yj,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5199j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5199 z:=by
 have h:=pay ⟨25602023,22845439,-29040113,5241700,18083122,-23324683,-4101391,0,1364175,49610725,513593,3712004,-9878983,0,919895,0,525317⟩ (43472) (302705) ⟨by decide,by decide,by decide,jet75ek298k4⟩
 change (7330287786752+((-513593)*z.back+((-513593)*z.boost+((-1364175)*z.cr+(32667913*z.db+(53207367*z.dt+(23324822*z.du+((-49610725)*z.joint+((-43472)*z.mix+((-525317)*z.sr+((-2620850)*z.x10+((-4101391)*z.x14+(4636151*z.x15+((-18083122)*z.x17+(5779367*z.x18+((-33134791)*z.x19+((-25602023)*z.x4+((-22845439)*z.x5+29040113*z.x6))))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,yj,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x3,yj]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,h.limit,re,un,ut,ya,ezr,erz,z0x0,z0x1,z0x3,yj,Z30]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x3,yj,Z40]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ya,ez,z0x0,z0x1,z0x3,yj,Z20,Z21,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,ut,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,ut,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22,Z23]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13,yj]
  ·have yj:-256≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,un,ut,ezr,erz,z0x0,z0x1,yj,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,re,ut,yn,ya,erz,z0x0,z0x1,yj,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
      ·rcases step53 a (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.cz,re,un,ut,av,ue,erz,z0x0,z0x1,yj,Z33,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,yj,Z30,Z33,Z40]
      ·rcases step53 p (598) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,un,ut,ue,ezr,erz,z0x0,z0x1,yj,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,re,ut,yn,ya,erz,z0x0,z0x1,Z11,yj,Z30,Z32,Z33]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.limit,un,ut,ue,ez,z0x0,z0x1,Z11,yj,Z20,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z11,yj,Z20,Z33,Z40,Z41]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.limit,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.limit,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,yj,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,un,ut,ue,yn,ya,ezr,erz,z0x0,z0x1,yj,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,yj,Z33]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ut,rb,ezr,erz,z0x0,z0x1,yj]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (15) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ez,kz,z0x1,Z10,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x1,Z10,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-512≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,z0x1,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,ie,z0x0,z0x1,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x1,Z10,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,ie,z0x0,z0x1,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,yj,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (70) with Z40|Z40
     ·rcases step53 e (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,z0x0,Z20,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20,Z50]
     ·rcases h.bucket hg with Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,z0x0,z0x1,yj,Z20,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,z0x0,z0x1,yj,Z20,Z50,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,z0x0,z0x1,yj,Z20,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,ie,z0x0,z0x1,yj,Z20,Z50,Z51]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,ie,z0x0,z0x1,yj,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x0,z0x2,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x2,Z10,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x0,z0x2,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x0,z0x1,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,wx0,wx1,yj,Z20]
    ·rcases ubS h.q.hp (by decide) (95) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,wx0,wx1,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,hL,g0x0,wx1,yj,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (64) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,yj,Z20]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,h.limit,um,ut,ya,ie,hs,g0x0,wx1,wx3,yj,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,uk,hs,rv,lmu,g0x0,wx2,yj,Z20]
    ·rcases step53 k (2) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ie,hk,g0x0,wx0,wx2,yj]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.floor,ut,av,ue,rb,ie,hk,rv,g0x0,wx0,wx2,yj,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,eSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,yn,ya,cm,hs,lmu,g0x0,y71,yj,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hs,lmu,g0x0,y71,yj,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,cm,ie,hs,g0x0,y71,yj,Z10,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   specialize jm g0x0
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-256≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hw,high.eq,la,wax0,wax1,wax2,yj]
   ·have yj:-256≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (57) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,yj,Z30]
    ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax1,yj,Z30,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,ya,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,hg,ie,high.eq,wax0,wax1,yj,Z40,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,Z42]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (51) with Z30|Z30
    ·rcases step53 e (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (50) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,hg,high.eq,la,wax0,wax1,wax3,yj,Z40,Z50]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ay,ie,high.eq,g0x0,wax0,wax1,wax3,yj,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,yj,Z30]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (44) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax2,yj,Z30]
    ·rcases step53 k (83) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,yj,Z30,Z40]
     ·rcases step53 e (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax2,yj,Z30,Z50]
   ·have yj:-256≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,yj,Z31]
    ·rcases ubS h.q.hp (by decide) (43) with Z40|Z40
     ·rcases ubS h.q.hp (by decide) (42) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.cz,ut,yn,ya,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,yj,Z30,Z33,Z50]
      ·rcases step53 p (399) with Z60|Z60
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hv.2,high.eq,high.w2,g0x0,wax0,Z33,Z60,Z70,Z71]
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,high.eq,high.w2,wax1,wax2,Z20,yj,Z33,Z40,Z70,Z71,Z75]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z33,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z32,Z40,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z32,Z40,Z53]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases ubS h.q.hp (by decide) (42) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.ha,hg,lm,Z31,Z40,Z50]
      ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
       ·linarith only[le_max_right (T-2) 0,Z30,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hi,high.eq,g0x0,Z31,Z32,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z40,Z61,Z62,Z63]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z40,Z50,Z63]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z30,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,y,yj,Z10]
   ·rcases ubS h.q.hp (by decide) (89) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,ie,high.eq,la,g0x0,g0x1,y,yj,Z10,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,g0x1,y,yj,Z10,Z11,Z20]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,g0x1,y,yj,Z10,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,yj,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,g0x1,y,yj,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,yj,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,yj,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,la,g0x0,y,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.w2,lm,la,g0x0,y,yj,Z10,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,high.eq,high.w2,lm,g0x0,y,yj,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases ubV hb0 (by decide) (26) with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,lm,g0x0,g0x1,y,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,lm,y,yj,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5179j (z:Site74) (J:ℚ) (b:J+512≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5179 z:=by
 have h:=pay ⟨97895237,97895237,-97774177,20968909,56224189,-77192957,-14675946,0,5894563,141308725,1409826,20774090,-31273183,769264,2987233,0,1663387⟩ (0) (1088471) ⟨by decide,by decide,by decide,jet75ek208k134⟩
 change (48183033216256+((-2819652)*z.back+((-2819652)*z.boost+((-11789126)*z.cr+(225675906*z.db+(308772518*z.dt+(154386196*z.du+((-282617450)*z.joint+((-3326774)*z.sr+((-20968909)*z.x10+((-29351892)*z.x14+(37583652*z.x15+((-112448378)*z.x17+(36472097*z.x18+((-224087779)*z.x19+((-195790474)*z.x4+((-195790474)*z.x5+195548354*z.x6)))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·rcases h.ucJ with ⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.cz,h.pay.pos,re,ezr,erz,z0x0,z0x1,z0x3,Z13,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,re,ut,erz,kwz,z0x0,z0x1,z0x3,Z13,Z20,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.limit,re,ya,ezr,erz,z0x0,z0x1,z0x3,Z13,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ezr,erz,z0x1,z0x3,Z13,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x3,Z13,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z13,Z14]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (255) with Z20|Z20
    ·rcases h.noGPay with Z30|⟨Z30,Z31⟩|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,ay,az,hz.hw,z0x0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11,Z31]
     ·rcases h.ucJ with ⟨Z40,Z41⟩|⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,av,ez,ezr,erz,z0x0,z0x1,Z11,Z30,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z30,Z41]
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,Z40,Z43]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z11,Z42,Z43,Z50,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z43]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,re,un,ut,ue,erz,hz.hw,z0x0,z0x1,Z11,Z42,Z43]
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[le_max_right (T-2) 0,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,Z41,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,Z11,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,Z40,Z43,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,Z40,Z50]
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.cz,h.limit,un,ut,ue,ez,erz,z0x0,z0x1,Z11,Z43,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z11,Z42,Z43,Z50,Z51]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,h.limit,ut,uv,ya,ez,erz,z0x0,z0x1,Z11,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,um,ut,rb,ez,ezr,erz,z0x0,z0x1,Z11,Z12]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,av,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,re,un,ut,ue,erz,hz.hw,z0x0,z0x1,Z11,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12]
   ·rcases h.neg hz with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,kz,z0x1,Z10,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,ut,ez,z0x1,Z10,Z11,Z20,Z21]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,z0x1,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x1,Z10,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x1,Z12,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,z0x0,z0x2,Z11,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,her,z0x2,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,her,z0x0,z0x2,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,her,z0x0,z0x1,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hs,hL,wx0,wx1,wx3,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,wx0,wx1,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hs,wx0,wx1,wx3,wx7,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wx0,wx1,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hs,wx0,wx1,wx3,wx7,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wx0,wx1,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,yn,ya,ie,hs,lmu,g0x0,wx2,wx5,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,ie,hs,g0x0,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,g0x0,y71,w71,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,rv,lmu,g0x0,y71,w71,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22]
   ·have ineq:=ex rfl rfl g0x0 wax0
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (230) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,ineq,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,ineq,Z30]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (204) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax3,Z23,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z23,Z30]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (179) with Z30|Z30
    ·rcases step53 e (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax2,Z22,Z40]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ay,ie,high.eq,g0x0,wax0,wax2,Z22,Z30,Z40]
     ·rcases step53 k (333) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,g0x0,wax0,wax2,Z22,Z30,Z50]
      ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax2,Z22,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,ya,Z40,Z61]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z41]
     ·rcases ubS h.q.hp (by decide) (170) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,ut,yn,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,Z40,Z43,Z50]
      ·rcases step53 p (1679) with Z60|Z60
       ·rcases h.ueM high with ⟨Z70,Z71⟩|Z70|⟨Z70,Z71,Z72,Z73⟩|⟨Z70,Z71,Z72,Z73⟩
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,un,high.eq,g0x0,wax0,Z40,Z41,Z50,Z60,Z71]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z40,Z43,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z41,Z60,Z71,Z73]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z41,Z42,Z60,Z71,Z73]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z41,Z50,Z60]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,Z34,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z35,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z42,Z50,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·rcases ubS h.q.hp (by decide) (171) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,Z21,Z31,Z40,Z43,Z50]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,lm,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,lm,g0x0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,lm,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5066j (z:Site74) (J:ℚ) (b:J+1024≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5066 z:=by
 have h:=pay ⟨2389158661,2389158661,-2400269689,493932749,1372868887,-1866801496,-306606716,0,4000000010,4000000010,40026972,533131054,-811327312,4000000002,77356603,0,21964771⟩ (50703012) (0) ⟨by decide,by decide,by decide,jet75di355k20⟩
 change (1172318004505600+((-80053944)*z.back+((-80053944)*z.boost+((-8000000020)*z.cr+(5334682202*z.db+(7467206670*z.dt+(3733603272*z.du+((-8000000020)*z.joint+((-101406024)*z.mix+((-43929542)*z.sr+((-493932749)*z.x10+((-613213432)*z.x14+(987865218*z.x15+((-2745737774)*z.x17+((-2882065974)*z.x18+((-1839402236)*z.x19+((-4778317322)*z.x4+((-4778317322)*z.x5+4800539378*z.x6))))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ezr,erz,kwz,z0x0,z0x1,z0x2,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,z0x0,z0x1,z0x2,Z13]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,Z13,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,Z13,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,Z13,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,Z13,Z20,Z21,Z22]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.he.2,z0x0,Z21,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,kz,z0x0,z0x1,z0x2,Z13,Z30]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,ezr,erz,kwz,z0x0,z0x1,z0x2,Z13,Z14]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ue,ezr,erz,z0x0,Z11,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,Z11,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,Z11]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,Z11]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,Z11]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,Z11]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ue,ezr,erz,z0x0,Z11,Z12]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ue,ezr,erz,z0x0,Z11]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,ez,erz,az,z0x0,Z11,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ue,ezr,erz,z0x0,Z11,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ue,ezr,erz,z0x0,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (1) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,z0x0,Z11,Z12,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,ut,uk,ez,kz,kwz,z0x0,Z11,Z12]
   ·rcases ubS h.q.hp (by decide) (3) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,Z11,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,uk,cm,hg,Z11,Z20]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,Z11,Z20]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,cm,gr,her,z0x0,Z12]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,cm,gr,her,z0x0,Z12]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,cm,gr,her,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,hw,gr,her,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,hw,gr,her,z0x0,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,hw,gr,her,z0x0,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,av,yn,ya,hg,hs,hL,hX,wx0,wx3,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,hg,hs,hL,hX,wx0,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx2,wx7,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,hg,hs,wx0,wx1,wx2,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx2,wx7,Z20]
    ·rcases ubS h.q.hp (by decide) (3) with Z30|Z30
     ·rcases step53 k (1) with Z40|Z40
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,wx0,Z20,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,um,ut,hg,hk,wx0,wx1,wx2,wx7,Z20,Z30,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,hs,g0x0,wx1,wx2,wx7,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,un,av,ue,hg,hs,rv,lmu,xmu,wx5,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases uca nuq with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,um,ut,hs,g0x0,wx0,wx1,wx5,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,ut,ue,hs,g0x0,wx0,wx1,wx5,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,rv,g0x0,wx0,wx1,wx5,Z30,Z35]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-48+3*U67≤yT:=by linarith only[y,um67]
   have w71:-32+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,hs,hL,hX,lmu,g0x0,w71,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,un,uv,cm,hk,lmu,xmu,g0x0,w71,Z10,Z20]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ue,cm,hs,rv,xmu,g0x0,w71,Z20,Z21]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,ut,av,hg,hw,high.eq,la,wax0,wax1,Z22]
   ·obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,av,hg,high.eq,la,wax0,Z21,Z30]
    ·rcases ubS h.q.hp (by decide) (7) with Z40|Z40
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z31,Z33,Z40]
     ·linarith only[h.q.hi,ie,hw,high.eq,g0x0,Z30,Z31,Z40]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (6) with Z30|Z30
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,av,hg,high.eq,la,wax0,wax1,wax2,Z23,Z30,Z40]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z30,Z41,Z43]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,un,uv,g0x0,wax0,wax1,wax2,Z23,Z30]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases ubS h.q.hp (by decide) (5) with Z40|Z40
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,Z22,Z40]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,um,g0x0,wax0,wax1,Z22,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,ut,av,high.eq,g0x0,wax0,wax1,Z22,Z30,Z40,Z50]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
       ·linarith only[ay,Z51,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,g0x0,wax0,wax1,Z22,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,g0x0,wax0,wax1,Z22,Z30,Z40,Z50]
    ·rcases ubS h.q.hp (by decide) (5) with Z40|Z40
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z31,Z33,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,Z22,Z31,Z35,Z40]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,Z22,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,Z22,Z30,Z40,Z42]
     ·rcases ubS h.q.hp (by decide) (5) with Z50|Z50
      ·rcases ubS h.q.hp (by decide) (4) with Z60|Z60
       ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z41,Z60]
       ·rcases step53 e (0) with Z70|Z70
        ·linarith only[h.q.hi,hg,high.w2,lm,Z41,Z42,Z50,Z70]
        ·rcases step53 k (13) with Z80|Z80
         ·linarith only[h.q.he.2,high.eq,lm,g0x0,wax0,Z30,Z41,Z80]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,g0x0,wax1,Z20,Z22,Z30,Z40,Z60,Z80]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,wax1,Z22,Z30,Z40,Z41,Z50]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z22,Z30,Z40,Z41]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z22,Z30,Z40,Z41]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,Z22,Z30,Z31,Z35]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,av,yn,ya,high.eq,lm,g0x0,wax0,Z21,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,Z21,Z40,Z50,Z52]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,Z21,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z40,Z50,Z51]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z40,Z50,Z51]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,Z21,Z40,Z41,Z45]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.w2,high.w5,g0x0,Z21,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,y2,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,y2,Z10,Z11]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,av,yn,ya,high.eq,lm,g0x0,g0x1,y2,Z10,Z20]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y2,Z10,Z20,Z21,Z25]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,av,cm,high.eq,la,g0x0,y2,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,av,cm,high.eq,high.w2,la,g0x0,y2,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,cm,high.w2,high.w5,g0x0,y2,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases ubV hb0 (by decide) (26) with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,av,cm,high.eq,high.w2,lm,la,y2,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5139 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F5139 z:=by
 have h:=pay ⟨520159427,260079964,-293363388,90165348,113775573,-203940781,-55395959,0,6661712,74477382,0,29189776,-60824157,38344580,9206004,1260166,0⟩ (3604997) ⟨by decide,by decide,by decide,cast75xp959k0⟩
 change (60932959473472+((-6661712)*z.cr+(349502228*z.db+(407881904*z.dt+(203940921*z.du+((-74477382)*z.joint+((-3604997)*z.mix+((-45082674)*z.x10+((-55395959)*z.x14+(90165208*z.x15+((-113775573)*z.x17+(38937768*z.x18+((-333043757)*z.x19+((-520159427)*z.x4+((-260079964)*z.x5+(293363388*z.x6+(-1260166)*z.xr))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,un,ut,ue,erz,z0x0,z0x1,z0x2,z0x3,Z20]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,un,uk,ue,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,un,ut,ue,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3,Z13]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,um,ut,erz,az,z0x0,z0x1,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,ue,yn,ya,ezr,erz,z0x0,z0x1,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,un,av,ue,ezr,erz,z0x0,z0x1,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.floor,yn,ya,rb,ez,ezr,erz,z0x0,z0x1,Z11]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,yn,ya,rb,ez,ezr,erz,z0x0,z0x1]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,yn,ya,rb,ez,ezr,erz,z0x0,z0x1]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,uv,av,uk,cm,hg,lf,z0x1,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ya,cm,hg,z0x0,z0x1,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,z0x1,Z10]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,z0x0,z0x1]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x2,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,her,z0x2,Z10,Z11,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x2,Z10]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x2]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl g0x0).1 hL
    rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ya,hg,hs,hX,wx0,wx1,lh,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,hk,hX,wx0,wx1,lh,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ya,hg,hs,wx0,wx1,wx2,wx3,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,hk,wx0,wx1,wx2,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ya,hg,hs,wx0,wx1,wx2,wx3,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,hk,wx0,wx1,wx2,wx3,Z20]
   ·have lz:=(logs rfl g0x0).2 wx0
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,g0x0,wx1,wx2,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,yn,ya,cm,hs,lmu,xmu,g0x0,y71,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ur,ue,cm,hk,rv,lmu,xmu,g0x0,y71,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,la,wax0,wax2,lz]
   ·obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax1]
   ·have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax2,wax3,lz]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (22) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax1,wax2,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z30]
   ·have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax2,lz,Z30,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.cz,ut,yn,ya,high.eq,high.w2,lm,g0x0,wax0,wax2,lz,Z30,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax2,lz,Z30,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,lz,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,lz,Z40,Z41,Z43]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,wax0,wax2,lz,Z30,Z31,Z35]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.floor,uv,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,av,high.eq,high.w2,lm,g0x0,wax0,Z31,Z40,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,av,high.eq,high.w2,lm,g0x0,wax0,Z31,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,Z40,Z41,Z43]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,lm,la,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,lm,la,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,lm,la,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5074j (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5074 z:=by
 have h:=pay ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ (0) (0) ⟨by decide,by decide,by decide,jet75zk388k0⟩
 change (12704914403968+((-688378)*z.back+((-688378)*z.boost+((-18903572)*z.cr+(51230456*z.db+(100344764*z.dt+(40293676*z.du+((-35107182)*z.joint+((-233784)*z.sr+((-6242378)*z.x10+(1547976*z.x14+(12484474*z.x15+((-27808920)*z.x17+(11863169*z.x18+((-64641037)*z.x19+((-46044846)*z.x4+((-46044846)*z.x5+(55278642*z.x6+(-107786)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem LF5074 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5074 z:=by
 have h:=pay ⟨23022423,23022423,-27639321,6242378,13904460,-20146697,773988,0,9451786,17553591,344189,2399871,-12890101,252944,1946085,53893,116892⟩ (0) (0) ⟨by decide,by decide,by decide,jet75zk388k0⟩
 change (12704914403968+((-688378)*z.back+((-688378)*z.boost+((-18903572)*z.cr+(51230456*z.db+(100344764*z.dt+(40293676*z.du+((-35107182)*z.joint+((-233784)*z.sr+((-6242378)*z.x10+(1547976*z.x14+(12484474*z.x15+((-27808920)*z.x17+(11863169*z.x18+((-64641037)*z.x19+((-46044846)*z.x4+((-46044846)*z.x5+(55278642*z.x6+(-107786)*z.xr))))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,un,ue,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,re,un,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,z0x2,z0x3,Z10,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ezr,erz,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases ubS h.q.hp (by decide) (127) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,kz,z0x0,z0x1,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,ie,gr,her,z0x0,z0x1,sB]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,ie,gr,her,z0x1,z0x2,sB]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,ie,gr,her,z0x0,z0x1,z0x2,sB]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,cm,ie,hw,gr,her,z0x0,z0x1,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hk,hL,hX,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,hL,hX,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.cz,h.pay.pole.1,un,ue,ie,hk,g0x0,Z10,Z11,Z12,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,cm,ie,hk,lmu,xmu,g0x0,y,sn,sB,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,ie,hk,rv,lmu,xmu,g0x0,y,sn,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,sB]
   ·rcases ubS h.q.hp (by decide) (204) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,sB]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases ubS h.q.hp (by decide) (179) with Z30|Z30
     ·rcases step53 e (0) with Z40|Z40
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,hg,high.eq,la,wax0,wax1,wax2,sB,Z20,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,sB,Z20,Z30]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,sB,Z20,Z40]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,sB,Z21,Z25]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,uv,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,sn,Z20]
    ·rcases ubS h.q.hp (by decide) (170) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,un,ut,yn,ya,hg,high.eq,high.w2,wax0,wax1,wax2,sB,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,g0x0,wax0,wax1,wax2,sn,sB,Z22,Z30]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,sB,Z21,Z30]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z22,Z30,Z31]
    ·rcases ubS h.q.hp (by decide) (171) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,un,ut,hg,ie,high.eq,lm,wax0,wax1,wax2,sB,Z21,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.w5,g0x0,wax0,wax1,wax2,sB,Z22,Z30]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,sB,Z21,Z22]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,uv,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,sn,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,sn,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.w2,high.w5,g0x0,wax0,wax1,sn,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z31,Z32]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,uv,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20,sn,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,high.w2,g0x0,wax1,Z20,sn,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.w2,high.w5,g0x0,wax1,Z20,sn,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,lm,g0x0,wax1,Z20,sB,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,lm,g0x0,wax1,Z20,sB,Z31,Z32]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,ie,high.eq,high.w2,g0x0,g0x1,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,ie,high.eq,high.w2,g0x0,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,cm,ie,high.eq,high.w2,g0x1,y,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5231 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 512 d E → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F5231 z:=by
 have h:=pay ⟨3193887816,2771411937,-3999999980,1137881814,862118301,-1999999975,-518667240,0,282445049,4000000010,0,1156608825,-744849075,3738551,109979273,44050234,28796900⟩ (1860401642) (by decide) (by decide) (by decide) cast75xs1389k0
 change (662502751146496+((-282445049)*z.cr+(3656549169*z.db+(2030233641*z.dt+(2000000115*z.du+((-4000000010)*z.joint+((-28796900)*z.sr+((-568940907)*z.x10+((-518667240)*z.x14+(1137881674*z.x15+((-862118301)*z.x17+(629888882*z.x18+((-3767770531)*z.x19+((-1860401642)*z.x23+((-3193887816)*z.x4+((-2771411937)*z.x5+(3999999980*z.x6+(-44050234)*z.xr)))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,erz,z0x0,z0x3,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,erz,z0x0,z0x3,Z10]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,erz,az,z0x0,z0x3,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,erz,az,z0x0,z0x3,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,erz,az,z0x0,z0x3,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,erz,az,z0x0,z0x3,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,erz,az,z0x0,z0x3,Z10,Z21]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,ez,kz,z0x0,z0x3,Z10]
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pole.1,un,ue,erz,z0x0,z0x3,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,erz,hz.hw,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,erz,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,un,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,ez,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hg,ie,gr,her,z0x0,z0x1,sB]
  ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hg,ie,gr,her,z0x1,z0x2,sB]
  ·linarith only[h.q.hi,h.b0,h.cz,ut,uv,cm,hg,ie,ef,gr,her,z0x0,z0x2,sB]
  ·linarith only[h.q.he.2,h.q.hi,h.cz,ut,uv,cm,hg,ie,hw,her,z0x0,z0x1,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hg,ie,hs,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hs,Z10,Z13,sB,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hg,ie,hs,Z10,Z13,sB,Z20]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,un,hs,rv,g0x0,Z13,sn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,un,hs,rv,g0x0,Z12,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,yn,ya,cm,ie,hs,g0x0,y,sn,sB,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pole.1,un,cm,ie,hs,g0x0,y,sn,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,av,hg,ie,hw,high.eq,la,wax0,wax2,sB]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,sB]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax3,sB]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases ubS h.q.hp (by decide) (89) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax2,sB,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,av,high.eq,g0x0,wax0,wax2,sB,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,wax0,wax2,sB,Z20,Z21,Z25]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.hi,h.cz,un,ie,high.eq,high.w5,lm,g0x0,wax0,wax2,sn,sB,Z20]
    ·rcases ubS h.q.hp (by decide) (85) with Z30|Z30
     ·linarith only[h.q.hc,h.cz,un,ut,av,hg,high.eq,high.w2,lm,wax0,wax2,sB,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax2,sB,Z20,Z21,Z22,Z30]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax2,sB,Z20,Z21,Z30]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z22,Z30,Z31]
    ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,sB,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,sB,Z20,Z21,Z22]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,un,ie,high.eq,high.w5,lm,g0x0,wax0,wax1,sn,sB]
    ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,un,ie,high.eq,high.w5,lm,g0x0,wax1,Z20,sn,sB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,ie,high.eq,high.w2,la,g0x0,g0x1,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,cm,ie,high.eq,high.w2,la,g0x0,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,cm,ie,high.eq,high.w2,la,g0x1,y,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5229 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 256 d E → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F5229 z:=by
 have h:=pay ⟨4000000500,4000000500,-2921484481,873760826,586981539,-1277044635,-678830266,0,258946509,4000000010,0,523808060,-216376589,4988458,0,0,36062784⟩ (1139464920) (by decide) (by decide) (by decide) cast75xt1345k3
 change (938692423188480+((-517893018)*z.cr+(6026666914*z.db+(3564039766*z.dt+(2921484730*z.du+((-8000000020)*z.joint+((-72125568)*z.sr+((-873760826)*z.x10+((-1357660532)*z.x14+(1380126192*z.x15+((-1173963078)*z.x17+(890218397*z.x18+((-4824433859)*z.x19+((-2278929840)*z.x23+((-8000001000)*z.x4+((-8000001000)*z.x5+5842968962*z.x6))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.hs,ur,kwz]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.hs,ur,kwz]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,um,uk,kwz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,um,uk,kwz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,um,uk,kwz,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,uk,hg,her]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,hg,her,z0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,um,hg,ef,her,z0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,um,hg,hw,her,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,un,ue,cm,hk,hs,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,av,hg,hw,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,wax0]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,wax0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,high.eq,lm,la,g0x0,g0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,cm,high.eq,lm,la,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,high.eq,lm,la,g0x0,g0x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5155 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5155 z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-30489893,0,0,29895,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast75xh3k0⟩
 change ((-31345082368)+((-20)*z.cr+(324*z.db+(596*z.dt+(230*z.du+(60979786*z.joint+((-45)*z.x10+((-4)*z.x14+((-190)*z.x15+((-140)*z.x17+((-29893)*z.x18+(30133*z.x19+((-1000)*z.x4+((-1000)*z.x5+(-40)*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
