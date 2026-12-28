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
theorem uATt (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F730 z:=by
 have h:=pay ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ (0) ⟨by decide,by decide,by decide,uBR3⟩
 change 86136593580032+((-17771506)*z.cr+(527807232*z.db+(582045696*z.dt+(291022848*z.du+((-194779904)*z.joint+((-4123494)*z.sr+((-65975904)*z.x10+((-104832576)*z.x14+(131951808*z.x15+((-159071040)*z.x17+(82146257*z.x18+((-505120913)*z.x19+((-236784384)*z.x4+((-36377856)*z.x5+(582045696*z.x6+((-7464150)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxi (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F731 z:=by
 have h:=pay ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩ ⟨by decide,by decide,by decide,uDNl⟩
 change 86814570682816+((-3177542)*z.cr+(531460010*z.db+((-19321022370)*z.dt+(302609410*z.du+((-7867302)*z.sr+((-71572176)*z.x10+((-85706248)*z.x14+(143144272*z.x15+((-159465058)*z.x17+(80844331*z.x18+((-526597933)*z.x19+((-302609770)*z.x4+((-239918552)*z.x5+(605218618*z.x6+((-2727632)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F732 z:=by
 have h:=pay ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrO (P:=2048) (by decide))⟩⟩
 change 87509736357888+((-41635942)*z.cr+(626069764*z.db+((-19457315324)*z.dt+(292188610*z.du+((-212085398)*z.joint+((-83484739)*z.x10+((-166911676)*z.x14+(146534294*z.x15+((-125219132)*z.x17+(83455788*z.x18+((-501743508)*z.x19+(15738126*z.x27+((-418396952)*z.x4+((-269493570)*z.x5+(499859522*z.x6+((-15738126)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLR (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F733 z:=by
 have h:=pay ⟨100000000,100000000,100000000,66218723,79962598,67045585,-33644501,62688924,20705557,100000000,0,-100000000,-50416353,0,3968460,8674,1287325⟩ ⟨by decide,by decide,by decide,uDFn⟩
 change 88144702006784+((-41411114)*z.cr+(492089090*z.db+(1077361478*z.dt+(292362642*z.du+((-200000000)*z.joint+((-2574650)*z.sr+((-66218723)*z.x10+((-67289002)*z.x14+((-294016366)*z.x15+((-159925196)*z.x17+(84060854*z.x18+(344046682*z.x19+(125377848*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+((-200000000)*z.x6+((-125377848)*z.x8+((-17348)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxj (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F734 z:=by
 have h:=pay ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ (3834217) ⟨by decide,by decide,by decide,uBX0⟩
 change 89174145019648+((-5835646)*z.back+((-37665050)*z.cr+(418340644*z.db+(700389854*z.dt+(286871864*z.du+((-5000)*z.joint+((-3834217)*z.mix+((-1446332)*z.sr+((-57056400)*z.x10+((-17355980)*z.x14+(114096800*z.x15+((-172759064)*z.x17+(73537542*z.x18+((-474490206)*z.x19+((-358362232)*z.x4+((-250819430)*z.x5+(349537901*z.x6+((-11847343)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAxk (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F735 z:=by
 have h:=pay ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,uBXs⟩
 change 90979112929024+((-5903619)*z.back+((-87258919)*z.cr+(394074207*z.db+(733288889*z.dt+(290610391*z.du+((-354089061)*z.joint+((-7235551)*z.sr+((-51731908)*z.x10+(103447816*z.x15+((-187146575)*z.x17+(65056340*z.x18+((-459098547)*z.x19+((-343962956)*z.x4+((-255621738)*z.x5+(354081061*z.x6+((-6370938)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAf4 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F736 z:=by
 have h:=pay ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=2048) (by decide))⟩⟩
 change 91358741135360+((-4844332)*z.back+((-55043546)*z.cr+(596050744*z.db+(524706596*z.dt+(293463780*z.du+((-440870868)*z.joint+((-64166961)*z.x10+((-174253042)*z.x14+(123486962*z.x15+((-165129858)*z.x17+(87126485*z.x18+((-499230267)*z.x19+(3350502*z.x27+((-461023584)*z.x4+((-377412778)*z.x5+(355883836*z.x6+((-3350502)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxl (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F736 z:=by
 have h:=pay ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAvx (P:=512) (by decide))⟩⟩
 change 91358741135360+((-4844332)*z.back+((-55043546)*z.cr+(596050744*z.db+(524706596*z.dt+(293463780*z.du+((-440870868)*z.joint+((-64166961)*z.x10+((-174253042)*z.x14+(123486962*z.x15+((-165129858)*z.x17+(87126485*z.x18+((-499230267)*z.x19+(3350502*z.x27+((-461023584)*z.x4+((-377412778)*z.x5+(355883836*z.x6+((-3350502)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf5 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F737 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=128) (by decide))⟩
 change 93059219274240+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATu (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F738 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=256) (by decide))⟩
 change 93060366758912+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAq (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F739 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=512) (by decide))⟩
 change 93062661728256+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf6 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F740 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=1024) (by decide))⟩
 change 93067251666944+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf7 (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F741 z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(uAH5 (P:=2048) (by decide))⟩
 change 93076431544320+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxm (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F742 z:=by
 have h:=pay ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCGm (P:=128) (by decide))⟩⟩
 change 98226011111424+((-4969618)*z.back+((-55833914)*z.cr+(651325240*z.db+(585345532*z.dt+(319643426*z.du+((-100)*z.joint+((-71949313)*z.x10+((-187783188)*z.x14+(142725286*z.x15+((-175744800)*z.x17+(93675624*z.x18+((-554870996)*z.x19+(5726508*z.x27+((-483115766)*z.x4+((-410578548)*z.x5+(388128750*z.x6+((-5726508)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLS (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F743 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=128) (by decide))⟩
 change 102697137547520+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxn (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F744 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=256) (by decide))⟩
 change 102697368703488+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLT (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F745 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=512) (by decide))⟩
 change 102697831015424+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLU (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F746 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=1024) (by decide))⟩
 change 102698755639296+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLV (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F747 z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(uAH6 (P:=2048) (by decide))⟩
 change 102700604887040+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLW (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F748 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,82114216,86755348,75276244,-17586846,826837,27331135,-100000000,8792,100000000,-80839409,0,11156018,1298164,1403357⟩ (0) (0) ⟨by decide,by decide,by decide,uDCs⟩
 change 103208122748032+((-17584)*z.back+((-17584)*z.boost+((-54662270)*z.cr+(537141252*z.db+(413815260*z.dt+(337739128*z.du+(200000000*z.joint+((-2806714)*z.sr+((-82114216)*z.x10+((-35173692)*z.x14+((-324063184)*z.x15+((-173510696)*z.x17+(98426255*z.x18+(376189417*z.x19+(1653674*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-1653674)*z.x8+((-2596328)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxo (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F749 z:=by
 have h:=pay ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,uCRI⟩
 change 104907134770176+((-14884354)*z.cr+(647705310*z.db+(710283274*z.dt+(355145636*z.du+((-10000)*z.joint+((-9182144)*z.sr+((-88521965)*z.x10+((-115515744)*z.x14+((-89861170)*z.x15+((-178101706)*z.x17+(100046353*z.x18+((-98425719)*z.x19+((-454551454)*z.x4+((-6000)*z.x5+(429681500*z.x6+((-5600672)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAr (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F750 z:=by
 have h:=pay ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,uDNh⟩
 change 109802905785984+((-892332)*z.cr+(645249454*z.db+((-19122998998)*z.dt+(380565014*z.du+((-7457888)*z.sr+((-83831344)*z.x10+((-97021752)*z.x14+(167661408*z.x15+((-212902326)*z.x17+(104715543*z.x18+((-652940685)*z.x19+((-529371002)*z.x4+((-331368938)*z.x5+(730048498*z.x6+((-338472)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLX (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F751 z:=by
 have h:=pay ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩ ⟨by decide,by decide,by decide,uDNn⟩
 change 121499042430336+((-20202650)*z.cr+(734836776*z.db+((-19168145148)*z.dt+(367418408*z.du+((-6586586)*z.sr+((-82544294)*z.x10+((-153820782)*z.x14+(55944176*z.x15+((-250838818)*z.x17+(115870343*z.x18+((-478597513)*z.x19+((-48508998)*z.x27+((-637819062)*z.x4+((-409760252)*z.x5+(643986098*z.x6+(48508998*z.x8+((-9452718)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxp (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F752 z:=by
 have h:=pay ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,uDNW⟩
 change 122481662536320+((-121836730)*z.cr+(660603726*z.db+((-18999148502)*z.dt+(415363806*z.du+((-9735088)*z.sr+((-98924652)*z.x10+((-47390616)*z.x14+(109088400*z.x15+((-217514502)*z.x17+(87601715*z.x18+((-523293017)*z.x19+((-413666598)*z.x4+((-219635758)*z.x5+(830727414*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxq (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F753 z:=by
 have h:=pay ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,(uDNS (P:=1024) (by decide))⟩
 change 122966172786688+((-124147200)*z.cr+(662095408*z.db+((-19000640184)*z.dt+(415363806*z.du+((-20799642)*z.joint+((-10037986)*z.sr+((-101417763)*z.x10+((-43896076)*z.x14+((-21792762)*z.x15+((-212528280)*z.x17+(87145600*z.x18+((-256088356)*z.x19+((-329391420)*z.x4+((-219635758)*z.x5+(830727414*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLY (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F754 z:=by
 have h:=pay ⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩ ⟨by decide,by decide,by decide,(uDNd (P:=256) (by decide))⟩
 change 122975520723456+((-70779220)*z.cr+(676242664*z.db+((-19014787440)*z.dt+(415363806*z.du+((-55007318)*z.joint+((-3992380)*z.sr+((-93639859)*z.x10+((-73599140)*z.x14+((-34374560)*z.x15+((-228084088)*z.x17+(117275996*z.x18+((-276610964)*z.x19+((-445105120)*z.x4+((-219635758)*z.x5+(830727414*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxr (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F755 z:=by
 have h:=pay ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,(uDNT (P:=2048) (by decide))⟩
 change 130401217032192+((-107282972)*z.cr+(727533706*z.db+((-18947439002)*z.dt+(445026076*z.du+((-9031356)*z.sr+((-112044175)*z.x10+((-58419280)*z.x14+(224087070*z.x15+((-220937726)*z.x17+(97243705*z.x18+((-766355571)*z.x19+((-363508960)*z.x4+((-282510392)*z.x5+(890048352*z.x6+((-4264414)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATv (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F756 z:=by
 have h:=pay ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩ ⟨by decide,by decide,by decide,uChW⟩
 change 139018644283808+((-79611182)*z.cr+(731394146*z.db+(627405486*z.dt+(439699908*z.du+((-478622132)*z.joint+((-4422838)*z.sr+((-100000200)*z.x10+((-91693838)*z.x14+(125446298*z.x15+((-239699508)*z.x17+(132578335*z.x18+((-623170439)*z.x19+((-892969060)*z.x4+((-326223524)*z.x5+(819713822*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATw (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F757 z:=by
 have h:=pay ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩ ⟨by decide,by decide,by decide,uChX⟩
 change 139576881518560+((-61718122)*z.cr+(761979066*z.db+(738759742*z.dt+(475184702*z.du+((-100)*z.joint+((-3428778)*z.sr+((-100000200)*z.x10+((-86793964)*z.x14+(199999200*z.x15+((-275184302)*z.x17+(133110575*z.x18+((-808293277)*z.x19+((-1225024324)*z.x4+((-612512502)*z.x5+(579395484*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxs (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F758 z:=by
 have h:=pay ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,uChY⟩
 change 145458328064320+((-61781820)*z.cr+(764675622*z.db+(957041078*z.dt+(466642056*z.du+((-100)*z.joint+((-3432318)*z.sr+((-100000200)*z.x10+((-98033166)*z.x14+((-121790232)*z.x15+((-266641656)*z.x17+(121095187*z.x18+((-144156379)*z.x19+((-675447524)*z.x4+((-611493320)*z.x5+(576417474*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxt (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F759 z:=by
 have h:=pay ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,uBX6⟩
 change 176499044446464+((-11479068)*z.back+((-44445700)*z.cr+(880581260*z.db+(1338059880*z.dt+(563171430*z.du+((-686244056)*z.joint+((-18960928)*z.sr+((-82596599)*z.x10+((-152216632)*z.x14+(165161198*z.x15+((-397978232)*z.x17+(151311725*z.x18+((-879612353)*z.x19+((-757444632)*z.x4+((-488058262)*z.x5+(686228056*z.x6+((-15064802)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLZ (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F760 z:=by
 have h:=pay ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,uBX7⟩
 change 178254876725248+((-11586922)*z.back+((-43056102)*z.cr+(882059348*z.db+(1359944256*z.dt+(569103336*z.du+((-825212662)*z.joint+((-19416070)*z.sr+((-81532786)*z.x10+((-149890440)*z.x14+(163033572*z.x15+((-406037764)*z.x17+(150822929*z.x18+((-882927837)*z.x19+((-734597356)*z.x4+((-495678066)*z.x5+(693436672*z.x6+((-15523616)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F761 z:=by
 have h:=pay ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ (4207041) ⟨by decide,by decide,by decide,uBXz⟩
 change 179541127197184+((-11675226)*z.back+((-86250140)*z.cr+(835276744*z.db+(1402683912*z.dt+(573960116*z.du+((-699354762)*z.joint+((-8414082)*z.mix+((-2818228)*z.sr+((-113748945)*z.x10+((-33818738)*z.x14+(227465888*z.x15+((-346462226)*z.x17+(145978537*z.x18+((-947372539)*z.x19+((-715891032)*z.x4+((-501916818)*z.x5+(699338762*z.x6+((-20942424)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf8 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F762 z:=by
 have h:=pay ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,uBXx⟩
 change 186673448491008+((-12038022)*z.back+((-143918408)*z.cr+(761348508*z.db+(1578276820*z.dt+(593913854*z.du+((-1187773710)*z.joint+((-7995468)*z.sr+((-71718665)*z.x10+((-23997324)*z.x14+(143405330*z.x15+((-450476524)*z.x17+(107938167*z.x18+((-845225351)*z.x19+((-639037390)*z.x4+((-527548304)*z.x5+(723587090*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxv (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F763 z:=by
 have h:=pay ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrQ⟩⟩
 change 200899944251392+((-73822408)*z.cr+(1473552910*z.db+((-18689442374)*z.dt+(696027634*z.du+((-100)*z.joint+((-193693297)*z.x10+((-390138682)*z.x14+(387385396*z.x15+((-308641040)*z.x17+(191593117*z.x18+((-1275004949)*z.x19+(40749170*z.x27+((-1000000900)*z.x4+((-782617370)*z.x5+(999999800*z.x6+((-40749170)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAFg (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F764 z:=by
 have h:=pay ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩ ⟨by decide,by decide,by decide,uBR8⟩
 change 218633449868032+((-14468279)*z.cr+(1254106880*z.db+(1676748032*z.dt+(732713728*z.du+((-936272384)*z.joint+((-14914782)*z.sr+((-161371259)*z.x10+((-198650634)*z.x14+(322742518*z.x15+((-409971210)*z.x17+(208494839*z.x18+((-1263951085)*z.x19+((-521393152)*z.x4+((-521393152)*z.x5+(1465427456*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uAxw (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F765 z:=by
 have h:=pay ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCrP (P:=256) (by decide))⟩⟩
 change 219892266565632+((-102943120)*z.cr+(1575738028*z.db+((-18629680836)*z.dt+(736514298*z.du+((-100)*z.joint+((-209798571)*z.x10+((-419626588)*z.x14+(269285828*z.x15+((-316917156)*z.x17+(209705607*z.x18+((-1065194419)*z.x19+(13777538*z.x27+((-1000000900)*z.x4+((-811668954)*z.x5+(999999800*z.x6+((-13777538)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxx (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F766 z:=by
 have h:=pay ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrN⟩⟩
 change 219942908592128+((-99969900)*z.cr+(1580018210*z.db+((-18623093634)*z.dt+(739231144*z.du+((-100)*z.joint+((-210455547)*z.x10+((-419875972)*z.x14+(264909220*z.x15+((-318320050)*z.x17+(209753903*z.x18+((-1057892393)*z.x19+(11778142*z.x27+((-840787566)*z.x4+((-858026812)*z.x5+(999999800*z.x6+((-11778142)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATx (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F767 z:=by
 have h:=pay ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,(uDd5 (P:=128) (by decide))⟩
 change 276363771632128+((-14539466)*z.cr+(1594539656*z.db+(1540496648*z.dt+(933759576*z.du+((-100)*z.joint+((-18768906)*z.sr+((-206027533)*z.x10+((-248725014)*z.x14+(412053866*z.x15+((-521704510)*z.x17+(263557732*z.x18+((-1609369974)*z.x19+((-2007230068)*z.x4+((-803615374)*z.x5+(1128913796*z.x6+((-456354)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf9 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F768 z:=by
 have h:=pay ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBXv⟩⟩
 change 287043564339200+((-20418184)*z.back+((-187961480)*z.cr+(1839877052*z.db+(1747946604*z.dt+(907078820*z.du+((-1846191422)*z.joint+((-192647041)*z.x10+((-547504150)*z.x14+(352986264*z.x15+((-521784738)*z.x17+(273746075*z.x18+((-1501503341)*z.x19+(4798752*z.x27+((-1705596980)*z.x4+((-41879320)*z.x5+(1814087638*z.x6+((-4798752)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxy (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F769 z:=by
 have h:=pay ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ (15990174) ⟨by decide,by decide,by decide,uCBN⟩
 change 402086256316032+((-29056903)*z.back+((-152005347)*z.cr+(1888828262*z.db+(3175810508*z.dt+(1298683599*z.du+((-5000)*z.joint+((-15990174)*z.mix+((-6300521)*z.sr+((-257269204)*z.x10+((-75606255)*z.x14+(514522408*z.x15+((-784145191)*z.x17+(335482022*z.x18+((-2148672029)*z.x19+((-1597285302)*z.x4+((-994486403)*z.x5+(1592110262*z.x6+((-57940522)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAxz (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F770 z:=by
 have h:=pay ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩ ⟨by decide,by decide,by decide,uDNe⟩
 change 412477245679296+((-65757662)*z.cr+(2248633492*z.db+((-17061409276)*z.dt+(1153633570*z.du+((-3653204)*z.sr+((-139702363)*z.x10+((-529250228)*z.x14+((-674240828)*z.x15+((-1160573812)*z.x17+(341342396*z.x18+((-153434552)*z.x19+((-286344968)*z.x27+((-2116789612)*z.x4+((-1381345252)*z.x5+(1729492008*z.x6+(286344968*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx0 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F771 z:=by
 have h:=pay ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBWn⟩⟩
 change 416460984811520+((-23367056)*z.back+((-268812681)*z.cr+(2764266957*z.db+(2209909557*z.dt+(1319882919*z.du+((-1788309899)*z.joint+((-325019874)*z.x10+((-794344290)*z.x14+(418550345*z.x15+((-669843171)*z.x17+(397168145*z.x18+((-1904112006)*z.x19+(4380964*z.x27+((-1832886221)*z.x4+((-1700111931)*z.x5+(1597977550*z.x6+((-4380964)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F772 z:=by
 have h:=pay ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ (46951184) ⟨by decide,by decide,by decide,uBXy⟩
 change 420940696874240+((-27849232)*z.back+((-23862469)*z.cr+(1980520397*z.db+(3419419223*z.dt+(1370281928*z.du+((-5000)*z.joint+((-46951184)*z.mix+((-5249180)*z.sr+((-179721786)*z.x10+((-250794897)*z.x14+(359427572*z.x15+((-1010838356)*z.x17+(401433472*z.x18+((-2131126972)*z.x19+((-1652568929)*z.x4+((-1202857080)*z.x5+(1729251902*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx2 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F773 z:=by
 have h:=pay ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩ ⟨by decide,by decide,by decide,(uBWl (P:=2048) (by decide))⟩
 change 421709388892160+((-24683277)*z.back+((-447693488)*z.cr+(1850580545*z.db+(2846960461*z.dt+(1356709613*z.du+((-10)*z.joint+((-36694337)*z.sr+((-246935466)*z.x10+(493863912*z.x15+((-862838681)*z.x17+((-1039677825)*z.x18+((-810888680)*z.x19+((-1864460724)*z.x4+((-1748271510)*z.x5+(1641936221*z.x6+((-21971481)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F774 z:=by
 have h:=pay ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ (47722381) ⟨by decide,by decide,by decide,uBX3⟩
 change 427378991151104+((-27899027)*z.back+((-32756540)*z.cr+(1965098453*z.db+(3443519773*z.dt+(1373020626*z.du+((-2746014253)*z.joint+((-47722381)*z.mix+((-5323562)*z.sr+((-168652776)*z.x10+((-254772275)*z.x14+(337289553*z.x15+((-1035715074)*z.x17+(407552718*z.x18+((-2117846898)*z.x19+((-1642020581)*z.x4+((-1206375063)*z.x5+(1732580043*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx3 (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F775 z:=by
 have h:=pay ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,(uBWw (P:=2048) (by decide))⟩
 change 427570258296832+((-25016586)*z.back+((-90682351)*z.cr+(2154184927*z.db+(3008281999*z.dt+(1375041606*z.du+((-10)*z.joint+((-45580176)*z.sr+((-211417316)*z.x10+((-356308689)*z.x14+(422827612*z.x15+((-952206974)*z.x17+((-1332437392)*z.x18+((-465424806)*z.x19+((-1793853387)*z.x4+((-1771819788)*z.x5+(1759797004*z.x6+((-37128190)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAx4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F776 z:=by
 have h:=pay ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ (0) ⟨by decide,by decide,by decide,uBWr⟩
 change 440900678111232+((-25779071)*z.back+((-132817855)*z.cr+(2213447976*z.db+(3377151686*z.dt+(1416967984*z.du+((-1073355697)*z.joint+((-25964111)*z.sr+((-177112797)*z.x10+((-442254398)*z.x14+(354209594*z.x15+((-1062742390)*z.x17+((-1010562838)*z.x18+((-760598740)*z.x19+((-1860595789)*z.x4+((-1825630537)*z.x5+(1715168114*z.x6+((-55022373)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgA (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F777 z:=by
 have h:=pay ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,uDNi⟩
 change 457819243846528+((-35275668)*z.cr+(2580050862*z.db+((-16849857190)*z.dt+(1294703950*z.du+((-18910142)*z.sr+((-240108907)*z.x10+((-529440162)*z.x14+((-546586440)*z.x15+((-1090175072)*z.x17+(436607823*z.x18+((-433610015)*z.x19+((-275688936)*z.x27+((-2064040996)*z.x4+((-1561036206)*z.x5+(1886126686*z.x6+(275688936*z.x8+((-814244)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uyt (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F778 z:=by
 have h:=pay ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,uDNg⟩
 change 463240487279232+((-34003886)*z.cr+(2612235460*z.db+((-16805488744)*z.dt+(1314593406*z.du+((-19053046)*z.sr+((-245203487)*z.x10+((-533048534)*z.x14+((-552038316)*z.x15+((-1098372978)*z.x17+(441779199*z.x18+((-436075545)*z.x19+((-274186546)*z.x27+((-2065901078)*z.x4+((-1585017102)*z.x5+(1908210544*z.x6+(274186546*z.x8+((-1305136)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx5 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F779 z:=by
 have h:=pay ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩ ⟨by decide,by decide,by decide,uChC⟩
 change 475099083870208+((-27914468)*z.back+((-41897426)*z.cr+(2220272882*z.db+(56002*z.dt+(1535272754*z.du+((-10000)*z.joint+((-36138596)*z.sr+((-195510764)*z.x10+((-293978600)*z.x14+(390989528*z.x15+((-1144251226)*z.x17+(453031311*z.x18+((-2379261593)*z.x19+((-2000006000)*z.x4+((-1958135798)*z.x5+(1879617168*z.x6+((-15903982)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLb (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F780 z:=by
 have h:=pay ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩ ⟨by decide,by decide,by decide,(uChD (P:=2048) (by decide))⟩
 change 475506749657088+((-29714468)*z.back+((-41722720)*z.cr+(2217065524*z.db+(3839691164*z.dt+(1535272754*z.du+((-10000)*z.joint+((-36435180)*z.sr+((-194443981)*z.x10+((-292904808)*z.x14+(388855962*z.x15+((-1146384792)*z.x17+(453361111*z.x18+((-2377457827)*z.x19+((-2000006000)*z.x4+((-1958135798)*z.x5+(1879617168*z.x6+((-15184230)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLc (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F781 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=128) (by decide))⟩
 change 550783198224128+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F782 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=256) (by decide))⟩
 change 550789578866176+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLd (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F783 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=512) (by decide))⟩
 change 550802340150272+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
