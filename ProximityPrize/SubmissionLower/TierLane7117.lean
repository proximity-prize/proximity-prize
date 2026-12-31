import ProximityPrize.SubmissionLower.TierRoute7117
import ProximityPrize.SubmissionLower.MassBins7117
import ProximityPrize.SubmissionLower.SpeedBins7117
import ProximityPrize.SubmissionLower.CornerBase7117
set_option Elab.async false
set_option linter.all false
namespace Iris71.Certificate.Corridor
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
theorem passCorner0 : cb0.follow 11130545 cb1 = true := by decide +kernel
theorem passCorner1 : cb1.follow 11130545 cb2 = true := by decide +kernel
theorem passCorner2 : cb2.follow 11130545 cb3 = true := by decide +kernel
theorem passCorner3 : cb3.follow 11130545 cb4 = true := by decide +kernel
theorem passCorner4 : cb4.follow 11130545 cb5 = true := by decide +kernel
theorem passCorner5 : cb5.follow 11130545 cb6 = true := by decide +kernel
theorem passCorner6 : cb6.follow 11130545 cb7 = true := by decide +kernel
theorem passCorner7 : cb7.follow 11130545 cb8 = true := by decide +kernel
theorem passCorner8 : cb8.follow 11130545 cb9 = true := by decide +kernel
theorem passCorner9 : cb9.follow 11130545 cb10 = true := by decide +kernel
theorem passCorner10 : cb10.follow 11130545 cb11 = true := by decide +kernel
theorem passCorner11 : cb11.follow 11130545 cb12 = true := by decide +kernel
theorem passCorner12 : cb12.follow 11130545 cb13 = true := by decide +kernel
theorem passCorner13 : cb13.follow 11130545 cb14 = true := by decide +kernel
theorem passCorner14 : cb14.follow 11130545 cb15 = true := by decide +kernel
theorem passCorner15 : cb15.follow 11130545 cb16 = true := by decide +kernel
theorem passCorner16 : cb16.finish 11130545 = true := by decide +kernel
theorem firstCorner : cb0.first 11130545 5135242 = true := by decide +kernel
def tailNeg : List Bin := [cb1,cb2,cb3,cb4,cb5,cb6,cb7,cb8,cb9,cb10,cb11,cb12,cb13,cb14,cb15,cb16]
theorem routeNeg : Route 11130545 cb0 tailNeg :=
  .step cb0 cb1 _ passCorner0 <|
  .step cb1 cb2 _ passCorner1 <|
  .step cb2 cb3 _ passCorner2 <|
  .step cb3 cb4 _ passCorner3 <|
  .step cb4 cb5 _ passCorner4 <|
  .step cb5 cb6 _ passCorner5 <|
  .step cb6 cb7 _ passCorner6 <|
  .step cb7 cb8 _ passCorner7 <|
  .step cb8 cb9 _ passCorner8 <|
  .step cb9 cb10 _ passCorner9 <|
  .step cb10 cb11 _ passCorner10 <|
  .step cb11 cb12 _ passCorner11 <|
  .step cb12 cb13 _ passCorner12 <|
  .step cb13 cb14 _ passCorner13 <|
  .step cb14 cb15 _ passCorner14 <|
  .step cb15 cb16 _ passCorner15 <|
  .last cb16 passCorner16
def cornerLane : List Bin := [cb1,cb2,cb3,cb4,cb5,cb6,cb7,cb8,cb9,cb10,cb11,cb12,cb13,cb14,cb15,cb16,cby0U,cby1U,cby2A,cby3_0U,cby3_2A,cby4_0A,cby4_1A,cby4_2A,cby4_3A,cbm4_4A,cby4_5U,cby5_0A,cby5_1A,cby6_0A,cby6_1A,cby6_2A,cbm6_3A,cby7_0A,cby7_1A,cby7_2A,cby8_0A,cby8_1A,cby8_2A,cbl8_4A,cby9_1A,cby9_2A,cby9_3A,cbm9_0A,cby9_5U,cby10_1A,cby11_1A,cbm11_3A,cbm11_2A,cbm11_4A,cby12_1A,cby12_5U,cbm12_0U,cby13_1A,cby13_3A,cbm14_3A,cbm14_1A,cby14_2A,cbm14_4A,cby15_3A,cby15_5U,cbz30A,cbz60A,cbz40U,cbz10U,cbz20A,cbz00U,cbz31A,cbz61A,cbz41U,cbz32A,cbz62A,cbz42U,cbz21U,cbz11U,cbz63U,cbz33U]
def tierTail0 : List Bin := [cby1U,cby2A,cby3_0U,cby4_0A,cby5_0A,cby6_0A,cby7_0A,cby8_0A,cbm9_0A,cbm12_0U,cbz00U]
theorem nextTier17q18 : cby0U.nextTier cby1U = true := by decide +kernel
theorem nextTier18q19 : cby1U.nextTier cby2A = true := by decide +kernel
theorem nextTier19q20 : cby2A.nextTier cby3_0U = true := by decide +kernel
theorem nextTier20q22 : cby3_0U.nextTier cby4_0A = true := by decide +kernel
theorem nextTier22q28 : cby4_0A.nextTier cby5_0A = true := by decide +kernel
theorem nextTier28q30 : cby5_0A.nextTier cby6_0A = true := by decide +kernel
theorem nextTier30q34 : cby6_0A.nextTier cby7_0A = true := by decide +kernel
theorem nextTier34q37 : cby7_0A.nextTier cby8_0A = true := by decide +kernel
theorem nextTier37q44 : cby8_0A.nextTier cbm9_0A = true := by decide +kernel
theorem nextTier44q53 : cbm9_0A.nextTier cbm12_0U = true := by decide +kernel
theorem nextTier53q67 : cbm12_0U.nextTier cbz00U = true := by decide +kernel
theorem pathTier0 : TierRoute 11130545 256 4380000 cby0U tierTail0 :=
  .step cby0U cby1U _ nextTier17q18 <|
  .step cby1U cby2A _ nextTier18q19 <|
  .step cby2A cby3_0U _ nextTier19q20 <|
  .step cby3_0U cby4_0A _ nextTier20q22 <|
  .step cby4_0A cby5_0A _ nextTier22q28 <|
  .step cby5_0A cby6_0A _ nextTier28q30 <|
  .step cby6_0A cby7_0A _ nextTier30q34 <|
  .step cby7_0A cby8_0A _ nextTier34q37 <|
  .step cby8_0A cbm9_0A _ nextTier37q44 <|
  .step cbm9_0A cbm12_0U _ nextTier44q53 <|
  .step cbm12_0U cbz00U _ nextTier53q67 <|
  .last cbz00U (by decide +kernel)
def tierTail1 : List Bin := [cby1U,cby2A,cby3_0U,cby4_1A,cby5_1A,cby6_1A,cby7_1A,cby8_1A,cby9_1A,cby10_1A,cby11_1A,cby12_1A,cby13_1A,cbm14_1A,cbz10U,cbz11U]
theorem nextTier20q23 : cby3_0U.nextTier cby4_1A = true := by decide +kernel
theorem nextTier23q29 : cby4_1A.nextTier cby5_1A = true := by decide +kernel
theorem nextTier29q31 : cby5_1A.nextTier cby6_1A = true := by decide +kernel
theorem nextTier31q35 : cby6_1A.nextTier cby7_1A = true := by decide +kernel
theorem nextTier35q38 : cby7_1A.nextTier cby8_1A = true := by decide +kernel
theorem nextTier38q41 : cby8_1A.nextTier cby9_1A = true := by decide +kernel
theorem nextTier41q46 : cby9_1A.nextTier cby10_1A = true := by decide +kernel
theorem nextTier46q47 : cby10_1A.nextTier cby11_1A = true := by decide +kernel
theorem nextTier47q51 : cby11_1A.nextTier cby12_1A = true := by decide +kernel
theorem nextTier51q54 : cby12_1A.nextTier cby13_1A = true := by decide +kernel
theorem nextTier54q57 : cby13_1A.nextTier cbm14_1A = true := by decide +kernel
theorem nextTier57q65 : cbm14_1A.nextTier cbz10U = true := by decide +kernel
theorem nextTier65q75 : cbz10U.nextTier cbz11U = true := by decide +kernel
theorem pathTier1 : TierRoute 11130545 256 4445000 cby0U tierTail1 :=
  .step cby0U cby1U _ nextTier17q18 <|
  .step cby1U cby2A _ nextTier18q19 <|
  .step cby2A cby3_0U _ nextTier19q20 <|
  .step cby3_0U cby4_1A _ nextTier20q23 <|
  .step cby4_1A cby5_1A _ nextTier23q29 <|
  .step cby5_1A cby6_1A _ nextTier29q31 <|
  .step cby6_1A cby7_1A _ nextTier31q35 <|
  .step cby7_1A cby8_1A _ nextTier35q38 <|
  .step cby8_1A cby9_1A _ nextTier38q41 <|
  .step cby9_1A cby10_1A _ nextTier41q46 <|
  .step cby10_1A cby11_1A _ nextTier46q47 <|
  .step cby11_1A cby12_1A _ nextTier47q51 <|
  .step cby12_1A cby13_1A _ nextTier51q54 <|
  .step cby13_1A cbm14_1A _ nextTier54q57 <|
  .step cbm14_1A cbz10U _ nextTier57q65 <|
  .step cbz10U cbz11U _ nextTier65q75 <|
  .last cbz11U (by decide +kernel)
def tierTail2 : List Bin := [cby1U,cby2A,cby3_2A,cby4_2A,cby6_2A,cby7_2A,cby8_2A,cby9_2A,cbm11_2A,cby14_2A,cbz20A,cbz21U]
theorem nextTier19q21 : cby2A.nextTier cby3_2A = true := by decide +kernel
theorem nextTier21q24 : cby3_2A.nextTier cby4_2A = true := by decide +kernel
theorem nextTier24q32 : cby4_2A.nextTier cby6_2A = true := by decide +kernel
theorem nextTier32q36 : cby6_2A.nextTier cby7_2A = true := by decide +kernel
theorem nextTier36q39 : cby7_2A.nextTier cby8_2A = true := by decide +kernel
theorem nextTier39q42 : cby8_2A.nextTier cby9_2A = true := by decide +kernel
theorem nextTier42q49 : cby9_2A.nextTier cbm11_2A = true := by decide +kernel
theorem nextTier49q58 : cbm11_2A.nextTier cby14_2A = true := by decide +kernel
theorem nextTier58q66 : cby14_2A.nextTier cbz20A = true := by decide +kernel
theorem nextTier66q74 : cbz20A.nextTier cbz21U = true := by decide +kernel
theorem pathTier2 : TierRoute 11130545 256 4490000 cby0U tierTail2 :=
  .step cby0U cby1U _ nextTier17q18 <|
  .step cby1U cby2A _ nextTier18q19 <|
  .step cby2A cby3_2A _ nextTier19q21 <|
  .step cby3_2A cby4_2A _ nextTier21q24 <|
  .step cby4_2A cby6_2A _ nextTier24q32 <|
  .step cby6_2A cby7_2A _ nextTier32q36 <|
  .step cby7_2A cby8_2A _ nextTier36q39 <|
  .step cby8_2A cby9_2A _ nextTier39q42 <|
  .step cby9_2A cbm11_2A _ nextTier42q49 <|
  .step cbm11_2A cby14_2A _ nextTier49q58 <|
  .step cby14_2A cbz20A _ nextTier58q66 <|
  .step cbz20A cbz21U _ nextTier66q74 <|
  .last cbz21U (by decide +kernel)
def tierTail3 : List Bin := [cby1U,cby2A,cby3_2A,cby4_3A,cbm6_3A,cby9_3A,cbm11_3A,cby13_3A,cbm14_3A,cby15_3A,cbz30A,cbz31A,cbz32A,cbz33U]
theorem nextTier21q25 : cby3_2A.nextTier cby4_3A = true := by decide +kernel
theorem nextTier25q33 : cby4_3A.nextTier cbm6_3A = true := by decide +kernel
theorem nextTier33q43 : cbm6_3A.nextTier cby9_3A = true := by decide +kernel
theorem nextTier43q48 : cby9_3A.nextTier cbm11_3A = true := by decide +kernel
theorem nextTier48q55 : cbm11_3A.nextTier cby13_3A = true := by decide +kernel
theorem nextTier55q56 : cby13_3A.nextTier cbm14_3A = true := by decide +kernel
theorem nextTier56q60 : cbm14_3A.nextTier cby15_3A = true := by decide +kernel
theorem nextTier60q62 : cby15_3A.nextTier cbz30A = true := by decide +kernel
theorem nextTier62q68 : cbz30A.nextTier cbz31A = true := by decide +kernel
theorem nextTier68q71 : cbz31A.nextTier cbz32A = true := by decide +kernel
theorem nextTier71q77 : cbz32A.nextTier cbz33U = true := by decide +kernel
theorem pathTier3 : TierRoute 11130545 256 4560000 cby0U tierTail3 :=
  .step cby0U cby1U _ nextTier17q18 <|
  .step cby1U cby2A _ nextTier18q19 <|
  .step cby2A cby3_2A _ nextTier19q21 <|
  .step cby3_2A cby4_3A _ nextTier21q25 <|
  .step cby4_3A cbm6_3A _ nextTier25q33 <|
  .step cbm6_3A cby9_3A _ nextTier33q43 <|
  .step cby9_3A cbm11_3A _ nextTier43q48 <|
  .step cbm11_3A cby13_3A _ nextTier48q55 <|
  .step cby13_3A cbm14_3A _ nextTier55q56 <|
  .step cbm14_3A cby15_3A _ nextTier56q60 <|
  .step cby15_3A cbz30A _ nextTier60q62 <|
  .step cbz30A cbz31A _ nextTier62q68 <|
  .step cbz31A cbz32A _ nextTier68q71 <|
  .step cbz32A cbz33U _ nextTier71q77 <|
  .last cbz33U (by decide +kernel)
def tierTail4 : List Bin := [cby1U,cby2A,cby3_2A,cbm4_4A,cbl8_4A,cbm11_4A,cbm14_4A,cbz60A,cbz61A,cbz62A,cbz63U]
theorem nextTier21q26 : cby3_2A.nextTier cbm4_4A = true := by decide +kernel
theorem nextTier26q40 : cbm4_4A.nextTier cbl8_4A = true := by decide +kernel
theorem nextTier40q50 : cbl8_4A.nextTier cbm11_4A = true := by decide +kernel
theorem nextTier50q59 : cbm11_4A.nextTier cbm14_4A = true := by decide +kernel
theorem nextTier59q63 : cbm14_4A.nextTier cbz60A = true := by decide +kernel
theorem nextTier63q69 : cbz60A.nextTier cbz61A = true := by decide +kernel
theorem nextTier69q72 : cbz61A.nextTier cbz62A = true := by decide +kernel
theorem nextTier72q76 : cbz62A.nextTier cbz63U = true := by decide +kernel
theorem pathTier4 : TierRoute 11130545 256 4630000 cby0U tierTail4 :=
  .step cby0U cby1U _ nextTier17q18 <|
  .step cby1U cby2A _ nextTier18q19 <|
  .step cby2A cby3_2A _ nextTier19q21 <|
  .step cby3_2A cbm4_4A _ nextTier21q26 <|
  .step cbm4_4A cbl8_4A _ nextTier26q40 <|
  .step cbl8_4A cbm11_4A _ nextTier40q50 <|
  .step cbm11_4A cbm14_4A _ nextTier50q59 <|
  .step cbm14_4A cbz60A _ nextTier59q63 <|
  .step cbz60A cbz61A _ nextTier63q69 <|
  .step cbz61A cbz62A _ nextTier69q72 <|
  .step cbz62A cbz63U _ nextTier72q76 <|
  .last cbz63U (by decide +kernel)
def tierTail5 : List Bin := [cby1U,cby2A,cby3_2A,cby4_5U,cby9_5U,cby12_5U,cby15_5U,cbz40U,cbz41U,cbz42U]
theorem nextTier21q27 : cby3_2A.nextTier cby4_5U = true := by decide +kernel
theorem nextTier27q45 : cby4_5U.nextTier cby9_5U = true := by decide +kernel
theorem nextTier45q52 : cby9_5U.nextTier cby12_5U = true := by decide +kernel
theorem nextTier52q61 : cby12_5U.nextTier cby15_5U = true := by decide +kernel
theorem nextTier61q64 : cby15_5U.nextTier cbz40U = true := by decide +kernel
theorem nextTier64q70 : cbz40U.nextTier cbz41U = true := by decide +kernel
theorem nextTier70q73 : cbz41U.nextTier cbz42U = true := by decide +kernel
theorem pathTier5 : TierRoute 11130545 256 11130545 cby0U tierTail5 :=
  .step cby0U cby1U _ nextTier17q18 <|
  .step cby1U cby2A _ nextTier18q19 <|
  .step cby2A cby3_2A _ nextTier19q21 <|
  .step cby3_2A cby4_5U _ nextTier21q27 <|
  .step cby4_5U cby9_5U _ nextTier27q45 <|
  .step cby9_5U cby12_5U _ nextTier45q52 <|
  .step cby12_5U cby15_5U _ nextTier52q61 <|
  .step cby15_5U cbz40U _ nextTier61q64 <|
  .step cbz40U cbz41U _ nextTier64q70 <|
  .step cbz41U cbz42U _ nextTier70q73 <|
  .last cbz42U (by decide +kernel)
end Iris71.Certificate.Corridor
