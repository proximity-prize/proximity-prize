-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky082

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzRoundCover2 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,134,75,45,41,9898,3045,199955,2842,180264,30044,1556556,⟨798034,1038232,1955450,1998150,1628291,2202501⟩⟩
theorem sound43 : r43.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r43.by_tests (by decide +kernel)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696744,0,-240198,-178774,-264439,377986,12656,-50757,48366882830⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1191773⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,19119072⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65725395⟩ v := by
  have hh := r43.omitted v hc h sound43 rfl
  unfold Conflict at hh
  rw [show r43.margin = ⟨696744,0,-240198,-178774,-264439,377986,12656,-50757,48366882830⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.floorRow = ⟨75,0,0,26,-2,-1,-1,-14,-1191773⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.lossRow = ⟨0,0,0,-84,0,0,-1334,0,19119072⟩ by
        decide +kernel,
      show r43.ceilingRow = ⟨-75,0,0,-26,2,0,1,14,65725395⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r44 : Round := ⟨⟨116,28,79,0,23,24,14,23,7⟩,false,137,75,42,29,7465,2987,193140,2786,173908,30323,1589802,⟨797872,1039680,1905242,1947372,1700274,1711519⟩⟩
theorem sound44 : r44.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r44.by_tests (by decide +kernel)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨684423,0,-241808,-179940,-279638,378896,11807,-56132,48805856559⟩ v ∨
    Row.Holds ⟨75,0,0,24,-17,-1,-1,-10,-1107571⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1161,0,9627270⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,17,0,1,10,65903335⟩ v := by
  have hh := r44.omitted v hc h sound44 rfl
  unfold Conflict at hh
  rw [show r44.margin = ⟨684423,0,-241808,-179940,-279638,378896,11807,-56132,48805856559⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.floorRow = ⟨75,0,0,24,-17,-1,-1,-10,-1107571⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.lossRow = ⟨0,0,0,-60,0,0,-1161,0,9627270⟩ by
        decide +kernel,
      show r44.ceilingRow = ⟨-75,0,0,-24,17,0,1,10,65903335⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r45 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,138,75,38,28,7170,2958,189776,2758,170772,30358,1600884,⟨803244,1026450,1893485,1995616,1522514,1871237⟩⟩
theorem sound45 : r45.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r45.by_tests (by decide +kernel)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨675966,0,-223206,-149500,-239917,347488,11057,-42984,44273268648⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1143887⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1092,0,8107008⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66070722⟩ v := by
  have hh := r45.omitted v hc h sound45 rfl
  unfold Conflict at hh
  rw [show r45.margin = ⟨675966,0,-223206,-149500,-239917,347488,11057,-42984,44273268648⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.floorRow = ⟨75,0,0,27,-12,-2,-3,-17,-1143887⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.lossRow = ⟨0,0,0,-58,0,0,-1092,0,8107008⟩ by
        decide +kernel,
      show r45.ceilingRow = ⟨-75,0,0,-27,12,1,3,17,66070722⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r46 : Round := ⟨⟨118,29,80,0,27,27,11,27,20⟩,false,131,75,17,6,9206,3135,206570,2929,186441,29915,1564380,⟨793755,1035035,2012468,2023619,1594599,2081510⟩⟩
theorem sound46 : r46.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r46.by_tests (by decide +kernel)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨679245,0,-241280,-180879,-267296,380770,11151,-49620,48566405605⟩ v ∨
    Row.Holds ⟨75,0,0,27,-7,-1,0,-16,-1190199⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-558,0,1159704⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,7,0,0,16,65723821⟩ v := by
  have hh := r46.omitted v hc h sound46 rfl
  unfold Conflict at hh
  rw [show r46.margin = ⟨679245,0,-241280,-180879,-267296,380770,11151,-49620,48566405605⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.floorRow = ⟨75,0,0,27,-7,-1,0,-16,-1190199⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.lossRow = ⟨0,0,0,-14,0,0,-558,0,1159704⟩ by
        decide +kernel,
      show r46.ceilingRow = ⟨-75,0,0,-27,7,0,0,16,65723821⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r47 : Round := ⟨⟨118,28,80,0,22,26,18,22,14⟩,false,134,75,18,13,9898,3045,199955,2842,180264,30044,1556556,⟨798034,1038232,1865209,1998150,1819968,1907961⟩⟩
theorem sound47 : r47.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r47.by_tests (by decide +kernel)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696744,0,-240198,-178774,-270339,377986,12765,-62170,48410176234⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-8,-1190332⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-494,0,2632336⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,8,65723954⟩ v := by
  have hh := r47.omitted v hc h sound47 rfl
  unfold Conflict at hh
  rw [show r47.margin = ⟨696744,0,-240198,-178774,-270339,377986,12765,-62170,48410176234⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.floorRow = ⟨75,0,0,26,-12,-1,-4,-8,-1190332⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.lossRow = ⟨0,0,0,-28,0,0,-494,0,2632336⟩ by
        decide +kernel,
      show r47.ceilingRow = ⟨-75,0,0,-26,12,0,4,8,65723954⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r48 : Round := ⟨⟨117,28,80,0,22,26,7,22,18⟩,false,135,75,22,18,9559,3016,196533,2814,177072,30084,1567638,⟨803514,1045518,1877252,2010972,1486064,2038805⟩⟩
theorem sound48 : r48.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r48.by_tests (by decide +kernel)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨688662,0,-242004,-183270,-268505,377076,13384,-46688,48968346659⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-19,-1059475⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-598,0,4176409⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,19,65724168⟩ v := by
  have hh := r48.omitted v hc h sound48 rfl
  unfold Conflict at hh
  rw [show r48.margin = ⟨688662,0,-242004,-183270,-268505,377076,13384,-46688,48968346659⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.floorRow = ⟨75,0,0,26,-8,-1,-4,-19,-1059475⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.lossRow = ⟨0,0,0,-38,0,0,-598,0,4176409⟩ by
        decide +kernel,
      show r48.ceilingRow = ⟨-75,0,0,-26,8,0,4,19,65724168⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r49 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,125,75,91,80,4494,3441,239630,3225,217370,30225,1535430,⟨869240,1127780,2008473,2108416,1707270,2362448⟩⟩
theorem sound49 : r49.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r49.by_tests (by decide +kernel)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨731445,0,-258540,-194786,-284257,399900,9268,-52229,52351034920⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1040521⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,33474384⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64656646⟩ v := by
  have hh := r49.omitted v hc h sound49 rfl
  unfold Conflict at hh
  rw [show r49.margin = ⟨731445,0,-258540,-194786,-284257,399900,9268,-52229,52351034920⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.floorRow = ⟨75,0,0,26,-1,-1,-3,-15,-1040521⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.lossRow = ⟨0,0,0,-162,0,0,-2484,0,33474384⟩ by
        decide +kernel,
      show r49.ceilingRow = ⟨-75,0,0,-26,1,0,3,15,64656646⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r50 : Round := ⟨⟨75,18,79,10,31,20,7,31,19⟩,false,230,75,28,77,17092,1273,53181,1143,45192,31043,1918668,⟨674635,658205,1431581,1396231,1295563,934764⟩⟩
theorem sound50 : r50.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r50.by_tests (by decide +kernel)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨409557,0,16430,193264,119994,-48683,-4307,7539,-11584902759⟩ v ∨
    Row.Holds ⟨75,0,0,30,-11,-11,1,-3,-978080⟩ v ∨
    Row.Holds ⟨0,0,0,-156,0,0,-1015,0,38657580⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,11,10,-1,3,71147755⟩ v := by
  have hh := r50.omitted v hc h sound50 rfl
  unfold Conflict at hh
  rw [show r50.margin = ⟨409557,0,16430,193264,119994,-48683,-4307,7539,-11584902759⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.floorRow = ⟨75,0,0,30,-11,-11,1,-3,-978080⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.lossRow = ⟨0,0,0,-156,0,0,-1015,0,38657580⟩ by
        decide +kernel,
      show r50.ceilingRow = ⟨-75,0,0,-30,11,10,-1,3,71147755⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem cover_cubic {v : Profile} (hc : v.Condition) (hs : v.cubic) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := cubic_row v hs
  have hx := Row.bounded hc
  rcases miss31 hc h with h31 | h31 | h31 | h31
  · rcases miss17 hc h with h17 | h17 | h17 | h17
    · rcases miss22 hc h with h22 | h22 | h22 | h22
      · rcases miss26 hc h with h26 | h26 | h26 | h26
        · rcases miss25 hc h with h25 | h25 | h25 | h25
          · rcases miss30 hc h with h30 | h30 | h30 | h30
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 298633721136962011136) (Row.mul hb.h9 25182177192067076096)) (Row.sum (Row.mul ht 24294075900106362880) (Row.mul h17 104146543883099))) (Row.sum (Row.mul h22 325484921895862) (Row.mul h30 435624446158930))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 327508320700673359872) (Row.mul hb.h9 16484170013892900864)) (Row.sum (Row.mul ht 48908740147382566912) (Row.mul h17 189592393638495))) (Row.sum (Row.sum (Row.mul h22 98595264654392) (Row.mul h25 533129626543197)) (Row.mul h30 1138323982326053760))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 275010642032333160448) (Row.mul hb.h9 22151303767646453760)) (Row.sum (Row.mul ht 24450052972790386688) (Row.mul h17 737675571559146))) (Row.sum (Row.mul h22 253990528113669) (Row.mul h30 5859673748713141))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul h22 127315811155363) (Row.mul h30 3578019898804756992)) (by decide +kernel)
          · rcases miss19 hc h with h19 | h19 | h19 | h19
            · rcases miss30 hc h with h30 | h30 | h30 | h30
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 305779868735370625024) (Row.mul hb.h9 24863845423406977024)) (Row.sum (Row.mul ht 26717276337028669440) (Row.mul h22 312852185298702))) (Row.sum (Row.mul h25 137589199505352160) (Row.mul h30 524644696713132))) (by decide +kernel)
              · rcases miss43 hc h with h43 | h43 | h43 | h43
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 283968158140629811200) (Row.mul hb.h9 13176232606771810304)) (Row.sum (Row.mul ht 44639574321613824000) (Row.mul h22 67969516092361))) (Row.sum (Row.mul h30 1122628327022486912) (Row.mul h43 514039050858190))) (by decide +kernel)
                · rcases miss44 hc h with h44 | h44 | h44 | h44
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 271703532778112090112) (Row.mul hb.h9 11921207121664796672)) (Row.sum (Row.mul ht 44083468951198449664) (Row.mul h22 47195391978358))) (Row.sum (Row.mul h43 1126278172553331584) (Row.mul h44 497191845889378))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 319085975868108963840) (Row.mul hb.h9 15708423545216600064)) (Row.sum (Row.mul ht 48354646876594036736) (Row.mul h19 674617445801284))) (Row.mul h44 1818710393525222400)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 319635789961695395840) (Row.mul hb.h9 13962686764202584064)) (Row.sum (Row.mul ht 51983573962018660352) (Row.mul h22 20340683898543))) (Row.sum (Row.sum (Row.mul h19 674330331137892) (Row.mul h43 1546669342394120192)) (Row.mul h44 4892269378153510))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 581635045160423040) (Row.mul h22 38137802222587)) (Row.sum (Row.mul h43 2718953757318643200) (Row.mul h44 3061931589242636288))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 343676601105358651392) (Row.mul hb.h9 14434842694633869312)) (Row.sum (Row.mul ht 57049464887071907840) (Row.mul h22 31611500607103))) (Row.sum (Row.sum (Row.mul h25 1742359569361600256) (Row.mul h19 724175653847921)) (Row.mul h43 5640160168315165))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5870121608430590976) (Row.mul hb.h5 13710682913376557056)) (Row.sum (Row.mul ht 1467530402107650560) (Row.mul h22 224865370589487))) (Row.sum (Row.mul h30 2815096852845969408) (Row.mul h43 3001340542578843136))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 348963288983951245312) (Row.mul hb.h7 1299046025324558080)) (Row.sum (Row.mul hb.h9 13383800482070452224) (Row.mul ht 59498936762853441536))) (Row.sum (Row.sum (Row.mul h25 1873678215370680576) (Row.mul h19 743938497868060)) (Row.mul h30 9733266198392594))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h22 46898948084682) (Row.mul h25 3438812869486848000)) (Row.mul h30 3467282630927148544)) (by decide +kernel)
            · rcases miss45 hc h with h45 | h45 | h45 | h45
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288119665343641976832) (Row.mul hb.h9 15004763291448616960)) (Row.sum (Row.mul ht 42020389753013280768) (Row.mul h19 1306516585751369728))) (Row.mul h45 582441702453134)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 271809009604005068800) (Row.mul hb.h9 9694763772747284480)) (Row.sum (Row.mul ht 48562724855506673664) (Row.mul h22 23470967340064))) (Row.sum (Row.mul h26 627488140937763) (Row.mul h45 1192025637576957440))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 286567529895880130560) (Row.mul hb.h9 11701554690707206144)) (Row.sum (Row.mul ht 48238773092555554816) (Row.mul h22 34016254029040))) (Row.sum (Row.sum (Row.mul h26 650417209335556) (Row.mul h19 1447911561907189760)) (Row.mul h45 6079606472867880))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h22 281022716389161) (Row.mul h25 2331494994748864512)) (Row.mul h45 2993570010163461120)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6845146964923703) (Row.mul hb.h7 245332989914919)) (Row.sum (Row.mul hb.h9 290739821710211) (Row.mul ht 945807355374320))) (Row.sum (Row.sum (Row.mul h17 21101675683) (Row.mul h25 22077528094834)) (Row.mul h19 339089742219))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 57600000000000290) (Row.mul hb.h3 2400000000000018)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 7200000000000038))) (Row.sum (Row.sum (Row.mul hb.h7 14400000000000084) (Row.mul hb.h8 2400000000000015)) (Row.mul h19 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 10096978318624602) (Row.mul hb.h3 44698605080913)) (Row.sum (Row.mul hb.h9 813333042783892) (Row.mul ht 897578494088372))) (Row.sum (Row.sum (Row.mul h17 27074843375) (Row.mul h22 9344247807)) (Row.mul h25 231094840042))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50100000000000270) (Row.mul hb.h3 2400000000000017)) (Row.sum (Row.mul hb.h6 6200000000000036) (Row.mul hb.h7 12900000000000076))) (Row.sum (Row.mul hb.h8 1900000000000012) (Row.mul h25 100000000000000))) (by decide +kernel)
        · rcases miss33 hc h with h33 | h33 | h33 | h33
          · rcases miss46 hc h with h46 | h46 | h46 | h46
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 273777635293858627584) (Row.mul hb.h9 14555101242367948800)) (Row.sum (Row.mul ht 39334206338728771584) (Row.mul h22 31674619284652))) (Row.sum (Row.mul h26 1441405170032463104) (Row.mul h46 496712334204275))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 267121510092945096704) (Row.mul hb.h9 11040855306022924288)) (Row.sum (Row.mul ht 44698666911190409216) (Row.mul h22 14984664416767))) (Row.sum (Row.mul h33 627934733800637) (Row.mul h46 1229720914988130560))) (by decide +kernel)
            · rcases miss47 hc h with h47 | h47 | h47 | h47
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 268701855278094024704) (Row.mul hb.h9 12339340824277170176)) (Row.sum (Row.mul ht 42496782170969169920) (Row.mul h22 63183651834516))) (Row.sum (Row.sum (Row.mul h26 1165562998044700672) (Row.mul h46 8402644388878159)) (Row.mul h47 487309050064242))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 266928978408762900480) (Row.mul hb.h9 14392427766119471104)) (Row.sum (Row.mul ht 37947389069951729664) (Row.mul h26 641455060238285184))) (Row.sum (Row.mul h33 622072173359027) (Row.mul h47 858926153365457024))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 265962336802866561024) (Row.mul hb.h9 12935651469715974144)) (Row.sum (Row.mul ht 40619281261284753408) (Row.mul h26 1585035440590548736))) (Row.sum (Row.mul h33 624783746730382) (Row.mul h47 6985183467999873))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h22 32856519386771) (Row.mul h26 3201539249046952448)) (Row.mul h47 3070149970801579008)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 795940670603179776) (Row.mul h22 32830418685167)) (Row.sum (Row.mul h26 3198995996682620416) (Row.mul h46 3067711092010883072))) (by decide +kernel)
          · rcases miss27 hc h with h27 | h27 | h27 | h27
            · rcases miss21 hc h with h21 | h21 | h21 | h21
              · rcases miss34 hc h with h34 | h34 | h34 | h34
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7784434813684559) (Row.mul hb.h9 356812354436018)) (Row.sum (Row.mul ht 1232483994549100) (Row.mul h22 628315281))) (Row.sum (Row.sum (Row.mul h26 11260996605744) (Row.mul h33 28933140006474)) (Row.mul h34 18396062553))) (by decide +kernel)
                · rcases miss48 hc h with h48 | h48 | h48 | h48
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 257433424537524994048) (Row.mul hb.h9 10774486673481197568)) (Row.sum (Row.mul ht 42809382787418939392) (Row.mul h22 1736618628042))) (Row.sum (Row.sum (Row.mul h33 1332340273528142848) (Row.mul h34 94282663704568432)) (Row.mul h48 486793082953514))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288093480182752280576) (Row.mul hb.h9 8628783335798139904)) (Row.sum (Row.mul ht 54765803374091812864) (Row.mul h22 6369456037868))) (Row.sum (Row.mul h21 701327368656576) (Row.mul h48 1473541486066744320))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 307344323553421557760) (Row.mul hb.h9 10248047171315142656)) (Row.sum (Row.mul ht 56339986545725136896) (Row.mul h17 49384732975516))) (Row.sum (Row.sum (Row.mul h21 711921249821764) (Row.mul h34 1848851413814066688)) (Row.mul h48 18070862384777572))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul h22 33607214627913) (Row.mul h26 1982481351712520192)) (Row.sum (Row.mul h33 600087667675194368) (Row.mul h34 692117973956185600))) (Row.mul h48 3057392872185785856)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7432568539964061) (Row.mul hb.h7 239272941924144)) (Row.sum (Row.mul hb.h9 363324843443858) (Row.mul ht 952037741660195))) (Row.sum (Row.sum (Row.mul h17 22859357091) (Row.mul h26 26227950080924)) (Row.mul h34 446618703412))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45000000000000240) (Row.mul hb.h3 2500000000000015)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 5500000000000032))) (Row.sum (Row.sum (Row.mul hb.h7 12000000000000070) (Row.mul hb.h8 1500000000000012)) (Row.mul h34 100000000000000))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7450242575281663) (Row.mul hb.h9 286164972306263)) (Row.sum (Row.mul ht 1290230699207888) (Row.mul h22 1447233975))) (Row.sum (Row.mul h27 18321351474) (Row.mul h21 39101067736824))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7219242740795968) (Row.mul hb.h7 232345932104681)) (Row.sum (Row.mul hb.h9 353046006850282) (Row.mul ht 924459222419920))) (Row.sum (Row.sum (Row.mul h17 22202802518) (Row.mul h26 25451185924394)) (Row.mul h21 406290039377))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 42900000000000190) (Row.mul hb.h3 2100000000000013)) (Row.sum (Row.mul hb.h6 5300000000000026) (Row.mul hb.h7 11100000000000054))) (Row.sum (Row.mul hb.h8 1600000000000010) (Row.mul h21 100000000000000))) (by decide +kernel)
            · rcases miss20 hc h with h20 | h20 | h20 | h20
              · rcases miss49 hc h with h49 | h49 | h49 | h49
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 282024502955170496512) (Row.mul hb.h9 11026971209401819136)) (Row.sum (Row.mul ht 48452183319989018624) (Row.mul h27 1695807059155674624))) (Row.mul h49 505594431273148)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 309328539629051969536) (Row.mul hb.h7 967196328522734720)) (Row.sum (Row.mul hb.h9 11996573457591326720) (Row.mul ht 52613590745688317952))) (Row.sum (Row.sum (Row.mul h17 140833887277059) (Row.mul h20 727182222519936)) (Row.mul h49 1560720737681241344))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 302018767457228423168) (Row.mul hb.h7 10554889877136834560)) (Row.sum (Row.mul hb.h9 13308529309282414592) (Row.mul ht 40971465837889593344))) (Row.sum (Row.sum (Row.mul h17 930457405526363) (Row.mul h27 991988006425929984)) (Row.mul h49 4931626963321429))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 189105681774807200) (Row.mul h26 366392258438684352)) (Row.sum (Row.mul h33 1902875922858980096) (Row.mul h49 3108424644173363712))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7533818336953075) (Row.mul hb.h9 304348082564456)) (Row.sum (Row.mul ht 1274758419109356) (Row.mul h31 15855034841))) (Row.sum (Row.mul h17 4162222375) (Row.mul h20 43044784274834))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7129642019052100) (Row.mul hb.h3 1497048513479056)) (Row.sum (Row.mul hb.h5 1504113468838534) (Row.mul hb.h7 2376547339684038))) (Row.sum (Row.sum (Row.mul h17 9698229740) (Row.mul h22 2888627500)) (Row.mul h20 2273628020519))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58500000000000296) (Row.mul hb.h3 2500000000000019)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 7300000000000039))) (Row.sum (Row.sum (Row.mul hb.h7 14700000000000086) (Row.mul hb.h8 2400000000000015)) (Row.mul h20 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7603060126517866) (Row.mul hb.h7 243307816649858)) (Row.sum (Row.mul hb.h9 375301176456735) (Row.mul ht 967681816228607))) (Row.sum (Row.sum (Row.mul h17 23372555195) (Row.mul h26 26243833576271)) (Row.mul h27 216698999624))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 22200000000000136) (Row.mul hb.h3 2300000000000008)) (Row.sum (Row.mul hb.h6 2500000000000017) (Row.mul hb.h7 7200000000000037))) (Row.sum (Row.mul hb.h8 100000000000007) (Row.mul h27 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7544364732102992) (Row.mul hb.h7 242363457641132)) (Row.sum (Row.mul hb.h9 370063774068867) (Row.mul ht 964191041657171))) (Row.sum (Row.sum (Row.mul h17 23199289994) (Row.mul h26 26417566538355)) (Row.mul h33 492920469896))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60000000000000290) (Row.mul hb.h3 2500000000000018)) (Row.sum (Row.mul hb.h6 7500000000000037) (Row.mul hb.h7 15000000000000082))) (Row.sum (Row.mul hb.h8 2500000000000014) (Row.mul h33 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 10155410814931364) (Row.mul hb.h3 44504718018668)) (Row.sum (Row.mul hb.h9 817980760611412) (Row.mul ht 902891182510020))) (Row.sum (Row.sum (Row.mul h17 27241763929) (Row.mul h22 9376239885)) (Row.mul h26 206347434444))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 41700000000000230) (Row.mul hb.h3 2300000000000015)) (Row.sum (Row.mul hb.h6 5100000000000031) (Row.mul hb.h7 11100000000000068))) (Row.sum (Row.mul hb.h8 1400000000000012) (Row.mul h26 100000000000000))) (by decide +kernel)
      · rcases miss26 hc h with h26 | h26 | h26 | h26
        · rcases miss25 hc h with h25 | h25 | h25 | h25
          · rcases miss30 hc h with h30 | h30 | h30 | h30
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8400053317545030) (Row.mul hb.h3 230198132554975)) (Row.sum (Row.mul hb.h9 487951810478514) (Row.mul ht 1124109708429235))) (Row.sum (Row.sum (Row.mul h22 38866438912615) (Row.mul h25 10671546470)) (Row.mul h30 7843894732))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8202223647219270) (Row.mul hb.h9 343072319882513)) (Row.sum (Row.mul ht 1364411272039797) (Row.mul h17 3167476073))) (Row.sum (Row.sum (Row.mul h22 8297471311737) (Row.mul h25 15539667516)) (Row.mul h30 31205382712973))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7177423686517443) (Row.mul hb.h3 3331565641538)) (Row.sum (Row.mul hb.h9 426876767099778) (Row.mul ht 940602387429808))) (Row.sum (Row.sum (Row.mul h17 24165820272) (Row.mul h22 26427865816808)) (Row.mul h30 271485016504))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 51000000000000260) (Row.mul hb.h3 2500000000000016)) (Row.sum (Row.mul hb.h6 6300000000000034) (Row.mul hb.h7 13200000000000074))) (Row.sum (Row.mul hb.h8 1900000000000013) (Row.mul h30 100000000000000))) (by decide +kernel)
          · rcases miss30 hc h with h30 | h30 | h30 | h30
            · rcases miss43 hc h with h43 | h43 | h43 | h43
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 284569279336675639296) (Row.mul hb.h9 12120052282988685312)) (Row.sum (Row.mul ht 46902215268191567872) (Row.mul h22 226997034223149888))) (Row.sum (Row.mul h25 1255767703567253248) (Row.mul h43 541905375504164))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 321163369251344613376) (Row.mul hb.h9 15222839710569664512)) (Row.sum (Row.mul ht 49845162891696873472) (Row.mul h22 287822919779394912))) (Row.sum (Row.mul h30 692521343295804) (Row.mul h43 1312992200711568640))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 338776105699352707072) (Row.mul hb.h9 15284576727308716032)) (Row.sum (Row.mul ht 54124872970220765184) (Row.mul h22 340723560471288704))) (Row.sum (Row.sum (Row.mul h25 1463151443277999360) (Row.mul h30 734182679789077)) (Row.mul h43 6679506146442443))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 4223994872480628736) (Row.mul h17 85444954302903)) (Row.sum (Row.mul h22 1710154031438174208) (Row.mul h25 1356876828811415296))) (Row.mul h43 3019638373784438784)) (by decide +kernel)
            · rcases miss24 hc h with h24 | h24 | h24 | h24
              · rcases miss19 hc h with h19 | h19 | h19 | h19
                · rcases miss44 hc h with h44 | h44 | h44 | h44
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 284958798191180480512) (Row.mul hb.h9 10128251633442875392)) (Row.sum (Row.mul ht 50983196280909365248) (Row.mul h22 266081790306144832))) (Row.sum (Row.mul h30 1133203945006491904) (Row.mul h44 547339821106612))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 319085975868108963840) (Row.mul hb.h9 15708423545216595968)) (Row.sum (Row.mul ht 48354646876594061312) (Row.mul h19 674617445801285))) (Row.mul h44 1818710393525220352)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 344803071665897275392) (Row.mul hb.h9 13715786393972064256)) (Row.sum (Row.mul ht 58769195128530149376) (Row.mul h22 121919390890358496))) (Row.sum (Row.sum (Row.mul h25 1758806454377472512) (Row.mul h19 741771761709437)) (Row.mul h44 6789152604304766))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 13878) (Row.mul hb.h5 2089253113655294464)) (Row.sum (Row.mul h17 83569658527740) (Row.mul h22 1704358376204874752))) (Row.sum (Row.mul h30 1009718860723311744) (Row.mul h44 3054219189976600576))) (by decide +kernel)
                · rcases miss45 hc h with h45 | h45 | h45 | h45
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288119665343642042368) (Row.mul hb.h9 15004763291448600576)) (Row.sum (Row.mul ht 42020389753013313536) (Row.mul h19 1306516585751369216))) (Row.mul h45 582441702453132)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 272622156579437215744) (Row.mul hb.h9 9814092740357830656)) (Row.sum (Row.mul ht 48527353664143630336) (Row.mul h26 551277286868252))) (Row.sum (Row.mul h24 97041338295573) (Row.mul h45 1210526901039005440))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288090484595687325696) (Row.mul hb.h9 11921295594775279616)) (Row.sum (Row.mul ht 48180029959371194368) (Row.mul h26 539715742900155))) (Row.sum (Row.sum (Row.mul h24 141626122675972) (Row.mul h19 1480711282583361792)) (Row.mul h45 6211915318626982))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 12389226296691570688) (Row.mul hb.h5 4724294120808808448)) (Row.sum (Row.mul ht 3097306574172892160) (Row.mul h22 1203175878928228608))) (Row.sum (Row.sum (Row.mul h30 1967562109023704576) (Row.mul h24 74566216637596)) (Row.mul h45 2999386954802537984))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6845146964923702) (Row.mul hb.h7 245332989914921)) (Row.sum (Row.mul hb.h9 290739821710210) (Row.mul ht 945807355374320))) (Row.sum (Row.sum (Row.mul h17 21101675683) (Row.mul h25 22077528094834)) (Row.mul h19 339089742219))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 57600000000000290) (Row.mul hb.h3 2400000000000018)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 7200000000000038))) (Row.sum (Row.sum (Row.mul hb.h7 14400000000000084) (Row.mul hb.h8 2400000000000015)) (Row.mul h19 100000000000000))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8051394730309687) (Row.mul hb.h3 26114401219672)) (Row.sum (Row.mul hb.h9 303253306854841) (Row.mul ht 1406342068867746))) (Row.sum (Row.mul h26 18913200232) (Row.mul h24 39964537749565))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7998580158989482) (Row.mul hb.h7 281556818235522)) (Row.sum (Row.mul hb.h9 351421930179169) (Row.mul ht 1085633565712393))) (Row.sum (Row.sum (Row.mul h17 24626712491) (Row.mul h25 24467653071597)) (Row.mul h24 186967467837))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60600000000000300) (Row.mul hb.h3 2500000000000020)) (Row.sum (Row.mul hb.h6 7500000000000039) (Row.mul hb.h7 15200000000000088))) (Row.sum (Row.mul hb.h8 2500000000000016) (Row.mul h24 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7168837448227143) (Row.mul hb.h9 424490717123437)) (Row.sum (Row.mul ht 943227927809915) (Row.mul h17 24125823671))) (Row.sum (Row.sum (Row.mul h22 25912362516764) (Row.mul h25 568316015664)) (Row.mul h30 273731471930))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 51000000000000260) (Row.mul hb.h3 2500000000000016)) (Row.sum (Row.mul hb.h6 6300000000000034) (Row.mul hb.h7 13200000000000074))) (Row.sum (Row.mul hb.h8 1900000000000013) (Row.mul h30 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7142132673419419) (Row.mul hb.h3 3703758775222)) (Row.sum (Row.mul hb.h9 424296104168140) (Row.mul ht 936940960018578))) (Row.sum (Row.sum (Row.mul h17 24053642940) (Row.mul h22 26393292244400)) (Row.mul h25 290647990726))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50100000000000270) (Row.mul hb.h3 2400000000000017)) (Row.sum (Row.mul hb.h6 6200000000000036) (Row.mul hb.h7 12900000000000076))) (Row.sum (Row.mul hb.h8 1900000000000012) (Row.mul h25 100000000000000))) (by decide +kernel)
        · rcases miss21 hc h with h21 | h21 | h21 | h21
          · rcases miss33 hc h with h33 | h33 | h33 | h33
            · rcases miss47 hc h with h47 | h47 | h47 | h47
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 269236376071969603584) (Row.mul hb.h9 10752195013988188160)) (Row.sum (Row.mul ht 45804703990016008192) (Row.mul h22 257755074572303872))) (Row.sum (Row.mul h26 1168265962081028864) (Row.mul h47 515682865893956))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 266928978408762605568) (Row.mul hb.h9 14392427766119501824)) (Row.sum (Row.mul ht 37947389069951672320) (Row.mul h26 641455060238259712))) (Row.sum (Row.mul h33 622072173359027) (Row.mul h47 858926153365474560))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 265962336802866561024) (Row.mul hb.h9 12935651469715970048)) (Row.sum (Row.mul ht 40619281261284745216) (Row.mul h26 1585035440590549504))) (Row.sum (Row.mul h33 624783746730382) (Row.mul h47 6985183467999778))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h10 1731287577519686400) (Row.mul h26 3462575155039374848)) (Row.mul h47 3070149970801579008)) (by decide +kernel)
            · rcases miss34 hc h with h34 | h34 | h34 | h34
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7607046760348164) (Row.mul hb.h9 332630642924753)) (Row.sum (Row.mul ht 1236500404237534) (Row.mul h22 2476022502981))) (Row.sum (Row.sum (Row.mul h26 9928998121096) (Row.mul h33 29364442372919)) (Row.mul h34 18315960007))) (by decide +kernel)
              · rcases miss48 hc h with h48 | h48 | h48 | h48
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 257361918082878177280) (Row.mul hb.h9 10730912649225670656)) (Row.sum (Row.mul ht 42878654222268203008) (Row.mul h22 6500971031536058))) (Row.sum (Row.sum (Row.mul h33 1334985263991589632) (Row.mul h34 92109537836763392)) (Row.mul h48 487388829904519))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 286060092703630753792) (Row.mul hb.h9 8679361756188871680)) (Row.sum (Row.mul ht 54156299663529926656) (Row.mul h22 5171181891600447))) (Row.sum (Row.sum (Row.mul h21 698379127202736) (Row.mul h33 201754666648886944)) (Row.mul h48 1299426522113711616))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 307344323553421623296) (Row.mul hb.h9 10248047171315136512)) (Row.sum (Row.mul ht 56339986545725136896) (Row.mul h17 49384732975515))) (Row.sum (Row.sum (Row.mul h21 711921249821763) (Row.mul h34 1848851413814067200)) (Row.mul h48 18070862384777536))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul h17 15925675451278) (Row.mul h26 1708824256698127872)) (Row.sum (Row.mul h33 889046340586800128) (Row.mul h34 842505293428402560))) (Row.mul h48 3054622609381981696)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7432568539964064) (Row.mul hb.h7 239272941924145)) (Row.sum (Row.mul hb.h9 363324843443859) (Row.mul ht 952037741660195))) (Row.sum (Row.sum (Row.mul h17 22859357091) (Row.mul h26 26227950080924)) (Row.mul h34 446618703412))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45000000000000240) (Row.mul hb.h3 2500000000000015)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 5500000000000032))) (Row.sum (Row.sum (Row.mul hb.h7 12000000000000070) (Row.mul hb.h8 1500000000000012)) (Row.mul h34 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7544364732102999) (Row.mul hb.h7 242363457641132)) (Row.sum (Row.mul hb.h9 370063774068866) (Row.mul ht 964191041657170))) (Row.sum (Row.sum (Row.mul h17 23199289994) (Row.mul h26 26417566538355)) (Row.mul h33 492920469896))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60000000000000290) (Row.mul hb.h3 2500000000000018)) (Row.sum (Row.mul hb.h6 7500000000000037) (Row.mul hb.h7 15000000000000082))) (Row.sum (Row.mul hb.h8 2500000000000014) (Row.mul h33 100000000000000))) (by decide +kernel)
          · rcases miss27 hc h with h27 | h27 | h27 | h27
            · rcases miss49 hc h with h49 | h49 | h49 | h49
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 278185543970463285248) (Row.mul hb.h7 755199331779545472)) (Row.sum (Row.mul hb.h9 8450600035823152128) (Row.mul ht 52078786422134874112))) (Row.sum (Row.sum (Row.mul h17 47648276876427) (Row.mul h21 1715928820178284800)) (Row.mul h49 476787130004236))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 299218448598051061760) (Row.mul hb.h7 1483373512495083008)) (Row.sum (Row.mul hb.h9 11314010993183180800) (Row.mul ht 51064060028775129088))) (Row.sum (Row.mul h27 749697812876583) (Row.mul h49 1518630729637828096))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 307754014193623105536) (Row.mul hb.h7 2616416512896184320)) (Row.sum (Row.mul hb.h9 9018382857580895232) (Row.mul ht 56939425448571912192))) (Row.sum (Row.sum (Row.mul h21 1842919297306126080) (Row.mul h27 776495864847859)) (Row.mul h49 1454167241976912))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 22214989234217828352) (Row.mul h26 701525975817398528)) (Row.sum (Row.mul h21 4053261193611671040) (Row.mul h49 3039945895208747008))) (by decide +kernel)
            · rcases miss20 hc h with h20 | h20 | h20 | h20
              · rcases miss49 hc h with h49 | h49 | h49 | h49
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 282024502955170562048) (Row.mul hb.h9 11026971209401819136)) (Row.sum (Row.mul ht 48452183319989018624) (Row.mul h27 1695807059155677952))) (Row.mul h49 505594431273148)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 309328539629051904000) (Row.mul hb.h7 967196328522721664)) (Row.sum (Row.mul hb.h9 11996573457591326720) (Row.mul ht 52613590745688317952))) (Row.sum (Row.sum (Row.mul h17 140833887277059) (Row.mul h20 727182222519936)) (Row.mul h49 1560720737681251072))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 302018767457228423168) (Row.mul hb.h7 10554889877136834560)) (Row.sum (Row.mul hb.h9 13308529309282414592) (Row.mul ht 40971465837889593344))) (Row.sum (Row.sum (Row.mul h17 930457405526363) (Row.mul h27 991988006425929984)) (Row.mul h49 4931626963321429))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 22214989234217738240) (Row.mul h26 701525975817404416)) (Row.sum (Row.mul h21 4053261193611660288) (Row.mul h49 3039945895208747008))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7533818336953075) (Row.mul hb.h9 304348082564456)) (Row.sum (Row.mul ht 1274758419109356) (Row.mul h31 15855034841))) (Row.sum (Row.mul h17 4162222375) (Row.mul h20 43044784274834))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 4054673965432028) (Row.mul hb.h3 834421510493072)) (Row.sum (Row.mul hb.h5 1149338720101950) (Row.mul hb.h7 1351557988477346))) (Row.sum (Row.sum (Row.mul h17 6370748379) (Row.mul h26 24695671686484)) (Row.mul h20 1791377052889))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58500000000000296) (Row.mul hb.h3 2500000000000019)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 7300000000000039))) (Row.sum (Row.sum (Row.mul hb.h7 14700000000000086) (Row.mul hb.h8 2400000000000015)) (Row.mul h20 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7603060126517866) (Row.mul hb.h7 243307816649858)) (Row.sum (Row.mul hb.h9 375301176456735) (Row.mul ht 967681816228608))) (Row.sum (Row.sum (Row.mul h17 23372555195) (Row.mul h26 26243833576271)) (Row.mul h27 216698999624))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 22200000000000136) (Row.mul hb.h3 2300000000000008)) (Row.sum (Row.mul hb.h6 2500000000000017) (Row.mul hb.h7 7200000000000037))) (Row.sum (Row.mul hb.h8 100000000000007) (Row.mul h27 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7219242740795977) (Row.mul hb.h7 232345932104682)) (Row.sum (Row.mul hb.h9 353046006850282) (Row.mul ht 924459222419920))) (Row.sum (Row.sum (Row.mul h17 22202802518) (Row.mul h26 25451185924394)) (Row.mul h21 406290039377))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 42900000000000190) (Row.mul hb.h3 2100000000000013)) (Row.sum (Row.mul hb.h6 5300000000000026) (Row.mul hb.h7 11100000000000054))) (Row.sum (Row.mul hb.h8 1600000000000010) (Row.mul h21 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7202953289381109) (Row.mul hb.h3 3283011513197)) (Row.sum (Row.mul hb.h9 428470024239222) (Row.mul ht 943798273866835))) (Row.sum (Row.sum (Row.mul h17 24250743504) (Row.mul h22 26507042420957)) (Row.mul h26 259752355146))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 41700000000000230) (Row.mul hb.h3 2300000000000015)) (Row.sum (Row.mul hb.h6 5100000000000031) (Row.mul hb.h7 11100000000000068))) (Row.sum (Row.mul hb.h8 1400000000000012) (Row.mul h26 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 12701074346355806) (Row.mul hb.h3 312250462532709)) (Row.sum (Row.mul hb.h7 1079952005892143) (Row.mul hb.h8 947957363290430))) (Row.sum (Row.sum (Row.mul ht 943368537234206) (Row.mul h17 31264285054)) (Row.mul h22 499771194110))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 31200000000000224) (Row.mul hb.h3 2500000000000011)) (Row.sum (Row.mul hb.h6 3300000000000028) (Row.mul hb.h7 9600000000000058))) (Row.sum (Row.mul hb.h8 400000000000012) (Row.mul h22 100000000000000))) (by decide +kernel)
    · rcases miss22 hc h with h22 | h22 | h22 | h22
      · rcases miss34 hc h with h34 | h34 | h34 | h34
        · rcases miss23 hc h with h23 | h23 | h23 | h23
          · rcases miss50 hc h with h50 | h50 | h50 | h50
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 268096720780329156608) (Row.mul hb.h9 21441224066302201856)) (Row.sum (Row.mul ht 24141732062477885440) (Row.mul h22 202848861583283))) (Row.sum (Row.mul h23 509998764732741) (Row.mul h50 63243470736011))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 265651169879248568320) (Row.mul hb.h9 20554070391411286016)) (Row.sum (Row.mul ht 25304651686989565952) (Row.mul h22 222811234467835))) (Row.sum (Row.mul h23 501553543272521) (Row.mul h50 297525158553747776))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 261874925178778189824) (Row.mul hb.h7 3097806285633969152)) (Row.sum (Row.mul hb.h9 8809958008813676544) (Row.mul ht 45525460562841690112))) (Row.sum (Row.sum (Row.mul h17 1772014327232177152) (Row.mul h23 580582135666541)) (Row.mul h50 19787880800527824))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h17 1035785912857394048) (Row.mul h22 222715345289268)) (Row.mul h50 2886776471666132992)) (by decide +kernel)
          · rcases miss25 hc h with h25 | h25 | h25 | h25
            · rcases miss30 hc h with h30 | h30 | h30 | h30
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 12272922592648288) (Row.mul hb.h3 283573647357251)) (Row.sum (Row.mul hb.h9 1020892996753474) (Row.mul ht 1026444654655128))) (Row.sum (Row.sum (Row.mul h22 13103111409) (Row.mul h23 3331813729669)) (Row.mul h30 20821246756))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8617668581338448) (Row.mul hb.h9 378902970838072)) (Row.sum (Row.mul ht 1396611203658471) (Row.mul h22 1386706566))) (Row.sum (Row.sum (Row.mul h23 5698248386246) (Row.mul h25 17760937943)) (Row.mul h30 32392720328263))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7126783286277492) (Row.mul hb.h9 323146914135604)) (Row.sum (Row.mul ht 1135401993298169) (Row.mul h22 533393228))) (Row.sum (Row.sum (Row.mul h23 41644312633501) (Row.mul h25 14866573206)) (Row.mul h30 352043507373))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 51000000000000260) (Row.mul hb.h3 2500000000000016)) (Row.sum (Row.mul hb.h6 6300000000000034) (Row.mul hb.h7 13200000000000074))) (Row.sum (Row.mul hb.h8 1900000000000013) (Row.mul h30 100000000000000))) (by decide +kernel)
            · rcases miss26 hc h with h26 | h26 | h26 | h26
              · rcases miss19 hc h with h19 | h19 | h19 | h19
                · rcases miss44 hc h with h44 | h44 | h44 | h44
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 272880572392176320512) (Row.mul hb.h9 18008149123341524992)) (Row.sum (Row.mul ht 32203844851360989184) (Row.mul h22 213675135834296))) (Row.sum (Row.mul h25 409446547996578240) (Row.mul h44 438751587462242))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 319085975868108963840) (Row.mul hb.h9 15708423545216595968)) (Row.sum (Row.mul ht 48354646876594044928) (Row.mul h19 674617445801285))) (Row.mul h44 1818710393525219328)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 343742868465143316480) (Row.mul hb.h9 14451668594449743872)) (Row.sum (Row.mul ht 57032379927386300416) (Row.mul h22 31380947514751))) (Row.sum (Row.sum (Row.mul h25 1740767530248990720) (Row.mul h19 724336501827968)) (Row.mul h44 6486997916777764))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul h22 27432854068307) (Row.mul h23 2368754665405053952)) (Row.sum (Row.mul h25 304302635010786112) (Row.mul h44 3055322887450795008))) (by decide +kernel)
                · rcases miss45 hc h with h45 | h45 | h45 | h45
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288119665343641976832) (Row.mul hb.h9 15004763291448621056)) (Row.sum (Row.mul ht 42020389753013264384) (Row.mul h19 1306516585751370752))) (Row.mul h45 582441702453133)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 271809009604004937728) (Row.mul hb.h9 9694763772747233280)) (Row.sum (Row.mul ht 48562724855506780160) (Row.mul h22 23470967340063))) (Row.sum (Row.mul h26 627488140937763) (Row.mul h45 1192025637576963328))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 286567529895879704576) (Row.mul hb.h9 11701554690707220480)) (Row.sum (Row.mul ht 48238773092555522048) (Row.mul h22 34016254029040))) (Row.sum (Row.sum (Row.mul h26 650417209335557) (Row.mul h19 1447911561907186432)) (Row.mul h45 6079606472867861))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul h17 3203122574496318976) (Row.mul h22 11665259388424)) (Row.sum (Row.mul h25 964723301741341312) (Row.mul h45 3031183001429682688))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1069511334493855) (Row.mul hb.h3 52984882470394)) (Row.sum (Row.mul hb.h5 551117187254982) (Row.mul hb.h9 133688916811733))) (Row.sum (Row.sum (Row.mul h23 40776561554246) (Row.mul h26 2290899166)) (Row.mul h19 815324077114))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 57600000000000290) (Row.mul hb.h3 2400000000000018)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 7200000000000038))) (Row.sum (Row.sum (Row.mul hb.h7 14400000000000084) (Row.mul hb.h8 2400000000000015)) (Row.mul h19 100000000000000))) (by decide +kernel)
              · rcases miss33 hc h with h33 | h33 | h33 | h33
                · rcases miss47 hc h with h47 | h47 | h47 | h47
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 270070231040359825408) (Row.mul hb.h9 12419552379766132736)) (Row.sum (Row.mul ht 42678453000557682688) (Row.mul h22 63251036184669))) (Row.sum (Row.mul h26 1168176274769705472) (Row.mul h47 489801517012374))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 266928978408762736640) (Row.mul hb.h9 14392427766119520256)) (Row.sum (Row.mul ht 37947389069951688704) (Row.mul h26 641455060238258176))) (Row.sum (Row.mul h33 622072173359026) (Row.mul h47 858926153365476096))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 265962336802866692096) (Row.mul hb.h9 12935651469715963904)) (Row.sum (Row.mul ht 40619281261284737024) (Row.mul h26 1585035440590547712))) (Row.sum (Row.mul h33 624783746730382) (Row.mul h47 6985183467999429))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul h22 32856519386771) (Row.mul h26 3201539249046949376)) (Row.mul h47 3070149970801578496)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7784434813684555) (Row.mul hb.h9 356812354436019)) (Row.sum (Row.mul ht 1232483994549100) (Row.mul h22 628315281))) (Row.sum (Row.sum (Row.mul h34 18396062553) (Row.mul h26 11260996605743)) (Row.mul h33 28933140006474))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6482026750073574) (Row.mul hb.h7 16760852404969)) (Row.sum (Row.mul hb.h9 272910577080436) (Row.mul ht 1062114894053796))) (Row.sum (Row.sum (Row.mul h34 15530057991) (Row.mul h23 42113163436911)) (Row.mul h33 479934835059))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60000000000000290) (Row.mul hb.h3 2500000000000018)) (Row.sum (Row.mul hb.h6 7500000000000037) (Row.mul hb.h7 15000000000000082))) (Row.sum (Row.mul hb.h8 2500000000000014) (Row.mul h33 100000000000000))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6545431287968720) (Row.mul hb.h7 16531859850019)) (Row.sum (Row.mul hb.h9 276612628505814) (Row.mul ht 1070733670093037))) (Row.sum (Row.sum (Row.mul h34 15679628211) (Row.mul h23 42372349727492)) (Row.mul h26 379247360623))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 41700000000000230) (Row.mul hb.h3 2300000000000015)) (Row.sum (Row.mul hb.h6 5100000000000031) (Row.mul hb.h7 11100000000000068))) (Row.sum (Row.mul hb.h8 1400000000000012) (Row.mul h26 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6460762550947973) (Row.mul hb.h7 16838210226041)) (Row.sum (Row.mul hb.h9 271667536284478) (Row.mul ht 1059226907498512))) (Row.sum (Row.sum (Row.mul h34 15479899440) (Row.mul h23 42026456843565)) (Row.mul h25 424487155362))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50100000000000270) (Row.mul hb.h3 2400000000000017)) (Row.sum (Row.mul hb.h6 6200000000000036) (Row.mul hb.h7 12900000000000076))) (Row.sum (Row.mul hb.h8 1900000000000012) (Row.mul h25 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 21826457413312) (Row.mul hb.h5 409060787955592)) (Row.sum (Row.mul h17 34188344797847) (Row.mul h34 115178587))) (Row.mul h23 949400942523)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45900000000000220) (Row.mul hb.h3 2600000000000015)) (Row.sum (Row.mul hb.h5 500000000000000) (Row.mul hb.h6 5600000000000030))) (Row.sum (Row.sum (Row.mul hb.h7 12300000000000064) (Row.mul hb.h8 1500000000000010)) (Row.mul h23 100000000000000))) (by decide +kernel)
        · rcases miss20 hc h with h20 | h20 | h20 | h20
          · rcases miss27 hc h with h27 | h27 | h27 | h27
            · rcases miss21 hc h with h21 | h21 | h21 | h21
              · rcases miss33 hc h with h33 | h33 | h33 | h33
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7982343857070227) (Row.mul hb.h9 311486947399937)) (Row.sum (Row.mul ht 1372612069467685) (Row.mul h22 669772396))) (Row.sum (Row.mul h34 41515114622150) (Row.mul h33 18769714305))) (by decide +kernel)
                · rcases miss48 hc h with h48 | h48 | h48 | h48
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 257433424537525157888) (Row.mul hb.h9 10774486673481183232)) (Row.sum (Row.mul ht 42809382787418914816) (Row.mul h22 1736618628042))) (Row.sum (Row.sum (Row.mul h34 94282663704566448) (Row.mul h33 1332340273528142592)) (Row.mul h48 486793082953514))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288093480182752477184) (Row.mul hb.h9 8628783335798136832)) (Row.sum (Row.mul ht 54765803374091821056) (Row.mul h22 6369456037868))) (Row.sum (Row.mul h21 701327368656576) (Row.mul h48 1473541486066745856))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 307988667946971889664) (Row.mul hb.h9 10140945390502397952)) (Row.sum (Row.mul ht 56715276205738188800) (Row.mul h34 1876712768151397632))) (Row.sum (Row.mul h21 749923462417098) (Row.mul h48 17467796847680542))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul h34 1553506806399849472) (Row.mul h20 12838317631401)) (Row.sum (Row.mul h33 1799643507522313216) (Row.mul h48 3041525354561926656))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6979237654212738) (Row.mul hb.h7 49975254298067)) (Row.sum (Row.mul hb.h9 226987487230167) (Row.mul ht 1253352998369302))) (Row.sum (Row.sum (Row.mul h34 39382631259657) (Row.mul h27 17562911617)) (Row.mul h33 396549802876))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60000000000000290) (Row.mul hb.h3 2500000000000018)) (Row.sum (Row.mul hb.h6 7500000000000037) (Row.mul hb.h7 15000000000000082))) (Row.sum (Row.mul hb.h8 2500000000000014) (Row.mul h33 100000000000000))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7450242575281663) (Row.mul hb.h9 286164972306263)) (Row.sum (Row.mul ht 1290230699207888) (Row.mul h22 1447233975))) (Row.sum (Row.mul h27 18321351474) (Row.mul h21 39101067736824))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1148565697711878) (Row.mul hb.h3 60088581045075)) (Row.sum (Row.mul hb.h5 845725976075654) (Row.mul hb.h9 143570712213983))) (Row.sum (Row.sum (Row.mul h34 49580288404347) (Row.mul h27 2704136186)) (Row.mul h21 1168324933088))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 42900000000000190) (Row.mul hb.h3 2100000000000013)) (Row.sum (Row.mul hb.h6 5300000000000026) (Row.mul hb.h7 11100000000000054))) (Row.sum (Row.mul hb.h8 1600000000000010) (Row.mul h21 100000000000000))) (by decide +kernel)
            · rcases miss35 hc h with h35 | h35 | h35 | h35
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6888044967337025) (Row.mul hb.h9 285842536417246)) (Row.sum (Row.mul ht 1150326168999765) (Row.mul h22 208405615))) (Row.sum (Row.mul h27 41350018331676) (Row.mul h35 17740354444))) (by decide +kernel)
              · rcases miss49 hc h with h49 | h49 | h49 | h49
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 286411110900838268928) (Row.mul hb.h9 8940925019757283328)) (Row.sum (Row.mul ht 53720927685694988288) (Row.mul h27 262026781046206656))) (Row.sum (Row.mul h35 1546072563746324992) (Row.mul h49 519318598401260))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 321760561459503955968) (Row.mul hb.h9 10998834284960434176)) (Row.sum (Row.mul ht 58442471794955132928) (Row.mul h20 888970884536158))) (Row.sum (Row.mul h35 832474794590560768) (Row.mul h49 1030020931549229696))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 336223536410015236096) (Row.mul hb.h7 430264167590903104)) (Row.sum (Row.mul hb.h9 9664808266231066624) (Row.mul ht 64403569444348444672))) (Row.sum (Row.sum (Row.mul h20 934671734973969) (Row.mul h35 2155353923914445824)) (Row.mul h49 1307938385978068))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1972247533425256960) (Row.mul ht 493061883356306112)) (Row.sum (Row.mul h17 1320517932706548480) (Row.mul h22 142601347062132))) (Row.sum (Row.mul h35 2085347513807062784) (Row.mul h49 3102880833731583488))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1317091265479744) (Row.mul hb.h3 72583400419885)) (Row.sum (Row.mul hb.h5 912943334973512) (Row.mul hb.h9 164636408184967))) (Row.sum (Row.sum (Row.mul h34 53186891728382) (Row.mul h20 3355382749)) (Row.mul h35 916427047882))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000210) (Row.mul hb.h3 2100000000000015)) (Row.sum (Row.mul hb.h6 6300000000000029) (Row.mul hb.h7 12600000000000066))) (Row.sum (Row.mul hb.h8 2100000000000010) (Row.mul h35 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7009621464802108) (Row.mul hb.h3 1579767196340)) (Row.sum (Row.mul hb.h9 229117256162374) (Row.mul ht 1294170853875786))) (Row.sum (Row.sum (Row.mul h34 41870876036709) (Row.mul h20 19411560930)) (Row.mul h27 91646265374))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 22200000000000136) (Row.mul hb.h3 2300000000000008)) (Row.sum (Row.mul hb.h6 2500000000000017) (Row.mul hb.h7 7200000000000037))) (Row.sum (Row.mul hb.h8 100000000000007) (Row.mul h27 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7622674576863228) (Row.mul hb.h3 37449065309829)) (Row.sum (Row.mul hb.h9 298336116235742) (Row.mul ht 1308996411744323))) (Row.sum (Row.mul h31 19295400872) (Row.mul h20 45498279608275))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3326114826027450) (Row.mul hb.h3 893381334429710)) (Row.sum (Row.mul hb.h5 1888605127931809) (Row.mul hb.h7 1108704942009155))) (Row.sum (Row.mul h22 11378334791) (Row.mul h20 2317167786300))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58500000000000296) (Row.mul hb.h3 2500000000000019)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 7300000000000039))) (Row.sum (Row.sum (Row.mul hb.h7 14700000000000086) (Row.mul hb.h8 2400000000000015)) (Row.mul h20 100000000000000))) (by decide +kernel)
        · rcases miss20 hc h with h20 | h20 | h20 | h20
          · rcases miss35 hc h with h35 | h35 | h35 | h35
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5123998853741454) (Row.mul hb.h7 11171351437321)) (Row.sum (Row.mul hb.h9 178969816420691) (Row.mul ht 914681567015992))) (Row.sum (Row.sum (Row.mul h17 41320095349226) (Row.mul h34 680540280180)) (Row.mul h35 13361222943))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6295429744450052) (Row.mul hb.h5 79476866399662)) (Row.sum (Row.mul hb.h9 188188490842782) (Row.mul ht 1197480454426952))) (Row.sum (Row.sum (Row.mul h34 179322449194) (Row.mul h20 17529519942)) (Row.mul h35 45028789600414))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1089749594457796) (Row.mul hb.h3 65658059358575)) (Row.sum (Row.mul hb.h5 675824777478881) (Row.mul hb.h9 136218699307224))) (Row.sum (Row.sum (Row.mul h17 52674558743507) (Row.mul h20 2809402049)) (Row.mul h35 983988203509))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000210) (Row.mul hb.h3 2100000000000015)) (Row.sum (Row.mul hb.h6 6300000000000029) (Row.mul hb.h7 12600000000000066))) (Row.sum (Row.mul hb.h8 2100000000000010) (Row.mul h35 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1728218450287498) (Row.mul hb.h3 89514196950066)) (Row.sum (Row.mul hb.h5 864441106622312) (Row.mul hb.h9 216027306285939))) (Row.sum (Row.sum (Row.mul h31 4008565614) (Row.mul h34 1221072840878)) (Row.mul h20 55029121976876))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3326114826027450) (Row.mul hb.h3 893381334429710)) (Row.sum (Row.mul hb.h5 1888605127931809) (Row.mul hb.h7 1108704942009155))) (Row.sum (Row.mul h22 11378334791) (Row.mul h20 2317167786300))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58500000000000296) (Row.mul hb.h3 2500000000000019)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 7300000000000039))) (Row.sum (Row.sum (Row.mul hb.h7 14700000000000086) (Row.mul hb.h8 2400000000000015)) (Row.mul h20 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45000000000000240) (Row.mul hb.h3 2500000000000015)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 5500000000000032))) (Row.sum (Row.sum (Row.mul hb.h7 12000000000000070) (Row.mul hb.h8 1500000000000012)) (Row.mul h34 100000000000000))) (by decide +kernel)
      · rcases miss34 hc h with h34 | h34 | h34 | h34
        · rcases miss23 hc h with h23 | h23 | h23 | h23
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8353103244422288) (Row.mul hb.h3 193365206180632)) (Row.sum (Row.mul hb.h9 465225307584080) (Row.mul ht 1157825195937418))) (Row.sum (Row.mul h22 36570027554283) (Row.mul h23 19296721131))) (by decide +kernel)
          · rcases miss25 hc h with h25 | h25 | h25 | h25
            · rcases miss30 hc h with h30 | h30 | h30 | h30
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8400053317545028) (Row.mul hb.h3 230198132554977)) (Row.sum (Row.mul hb.h9 487951810478515) (Row.mul ht 1124109708429232))) (Row.sum (Row.sum (Row.mul h22 38866438912615) (Row.mul h25 10671546470)) (Row.mul h30 7843894732))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8212766599506880) (Row.mul hb.h9 327922026496650)) (Row.sum (Row.mul ht 1397347596883428) (Row.mul h22 5255209339241))) (Row.sum (Row.sum (Row.mul h23 4286961230314) (Row.mul h25 17562965507)) (Row.mul h30 32089072465111))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6975541981470402) (Row.mul hb.h9 303625654460450)) (Row.sum (Row.mul ht 1136634186446703) (Row.mul h22 2033130866792))) (Row.sum (Row.sum (Row.mul h23 40967953537634) (Row.mul h25 14800478466)) (Row.mul h30 350766790905))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 51000000000000260) (Row.mul hb.h3 2500000000000016)) (Row.sum (Row.mul hb.h6 6300000000000034) (Row.mul hb.h7 13200000000000074))) (Row.sum (Row.mul hb.h8 1900000000000013) (Row.mul h30 100000000000000))) (by decide +kernel)
            · rcases miss26 hc h with h26 | h26 | h26 | h26
              · rcases miss30 hc h with h30 | h30 | h30 | h30
                · rcases miss43 hc h with h43 | h43 | h43 | h43
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 284569279336675082240) (Row.mul hb.h9 12120052282988652544)) (Row.sum (Row.mul ht 46902215268191502336) (Row.mul h22 226997034223149728))) (Row.sum (Row.mul h25 1255767703567249152) (Row.mul h43 541905375504168))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 321163369251344613376) (Row.mul hb.h9 15222839710569650176)) (Row.sum (Row.mul ht 49845162891696873472) (Row.mul h22 287822919779395200))) (Row.sum (Row.mul h30 692521343295812) (Row.mul h43 1312992200711569664))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 338776105699352707072) (Row.mul hb.h9 15284576727308716032)) (Row.sum (Row.mul ht 54124872970220765184) (Row.mul h22 340723560471288704))) (Row.sum (Row.sum (Row.mul h25 1463151443277999360) (Row.mul h30 734182679789077)) (Row.mul h43 6679506146442443))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul h17 3184436903030548992) (Row.mul h22 183947591925212000)) (Row.sum (Row.mul h25 450480507415767488) (Row.mul h43 3057650983754177536))) (by decide +kernel)
                · rcases miss24 hc h with h24 | h24 | h24 | h24
                  · rcases miss19 hc h with h19 | h19 | h19 | h19
                    · rcases miss44 hc h with h44 | h44 | h44 | h44
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 284958798191180480512) (Row.mul hb.h9 10128251633442875392)) (Row.sum (Row.mul ht 50983196280909365248) (Row.mul h22 266081790306144832))) (Row.sum (Row.mul h30 1133203945006491904) (Row.mul h44 547339821106612))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 319085975868108963840) (Row.mul hb.h9 15708423545216595968)) (Row.sum (Row.mul ht 48354646876594061312) (Row.mul h19 674617445801285))) (Row.mul h44 1818710393525220352)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 344803071665897275392) (Row.mul hb.h9 13715786393972064256)) (Row.sum (Row.mul ht 58769195128530149376) (Row.mul h22 121919390890358496))) (Row.sum (Row.sum (Row.mul h25 1758806454377472512) (Row.mul h19 741771761709437)) (Row.mul h44 6789152604304766))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul h17 746281807847779200) (Row.mul h22 1334370915590896896)) (Row.sum (Row.mul h30 619715598988336000) (Row.mul h24 54053571659140))) (Row.mul h44 3061814921333790208)) (by decide +kernel)
                    · rcases miss45 hc h with h45 | h45 | h45 | h45
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288119665343642075136) (Row.mul hb.h9 15004763291448627200)) (Row.sum (Row.mul ht 42020389753013297152) (Row.mul h19 1306516585751379456))) (Row.mul h45 582441702453132)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 272622156579437051904) (Row.mul hb.h9 9814092740357793792)) (Row.sum (Row.mul ht 48527353664143712256) (Row.mul h26 551277286868255))) (Row.sum (Row.mul h24 97041338295570) (Row.mul h45 1210526901039010304))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 288090484595686932480) (Row.mul hb.h9 11921295594775308288)) (Row.sum (Row.mul ht 48180029959371161600) (Row.mul h26 539715742900153))) (Row.sum (Row.sum (Row.mul h24 141626122675975) (Row.mul h19 1480711282583358720)) (Row.mul h45 6211915318626969))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul h22 804650947016969344) (Row.mul h23 1132236098523282432)) (Row.sum (Row.mul h30 1362954462311327488) (Row.mul h24 27516557379536))) (Row.mul h45 3053564238197379072)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1069511334493852) (Row.mul hb.h3 52984882470394)) (Row.sum (Row.mul hb.h5 551117187254982) (Row.mul hb.h9 133688916811733))) (Row.sum (Row.sum (Row.mul h23 40776561554246) (Row.mul h26 2290899166)) (Row.mul h19 815324077114))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 57600000000000290) (Row.mul hb.h3 2400000000000018)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 7200000000000038))) (Row.sum (Row.sum (Row.mul hb.h7 14400000000000084) (Row.mul hb.h8 2400000000000015)) (Row.mul h19 100000000000000))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8051394730309687) (Row.mul hb.h3 26114401219672)) (Row.sum (Row.mul hb.h9 303253306854841) (Row.mul ht 1406342068867746))) (Row.sum (Row.mul h26 18913200232) (Row.mul h24 39964537749565))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7768979039522300) (Row.mul hb.h7 42819516630827)) (Row.sum (Row.mul hb.h9 273814098195883) (Row.mul ht 1362501926015695))) (Row.sum (Row.sum (Row.mul h25 40094476417368) (Row.mul h26 17893450724)) (Row.mul h24 82132270843))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60600000000000300) (Row.mul hb.h3 2500000000000020)) (Row.sum (Row.mul hb.h6 7500000000000039) (Row.mul hb.h7 15200000000000088))) (Row.sum (Row.mul hb.h8 2500000000000016) (Row.mul h24 100000000000000))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7601980109143244) (Row.mul hb.h9 283275853001538)) (Row.sum (Row.mul ht 1333943321282740) (Row.mul h22 4018000209168))) (Row.sum (Row.sum (Row.mul h25 36222207868835) (Row.mul h26 17748484856)) (Row.mul h30 164646554733))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 51000000000000260) (Row.mul hb.h3 2500000000000016)) (Row.sum (Row.mul hb.h6 6300000000000034) (Row.mul hb.h7 13200000000000074))) (Row.sum (Row.mul hb.h8 1900000000000013) (Row.mul h30 100000000000000))) (by decide +kernel)
              · rcases miss33 hc h with h33 | h33 | h33 | h33
                · rcases miss47 hc h with h47 | h47 | h47 | h47
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 269236376071969636352) (Row.mul hb.h9 10752195013988204544)) (Row.sum (Row.mul ht 45804703990016024576) (Row.mul h22 257755074572300032))) (Row.sum (Row.mul h26 1168265962081034496) (Row.mul h47 515682865893956))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 266928978408762736640) (Row.mul hb.h9 14392427766119497728)) (Row.sum (Row.mul ht 37947389069951664128) (Row.mul h26 641455060238259456))) (Row.sum (Row.mul h33 622072173359026) (Row.mul h47 858926153365479296))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 265962336802866724864) (Row.mul hb.h9 12935651469715965952)) (Row.sum (Row.mul ht 40619281261284761600) (Row.mul h26 1585035440590548992))) (Row.sum (Row.mul h33 624783746730382) (Row.mul h47 6985183467999445))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h10 1731287577519687424) (Row.mul h26 3462575155039375360)) (Row.mul h47 3070149970801579008)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7607046760348163) (Row.mul hb.h9 332630642924753)) (Row.sum (Row.mul ht 1236500404237533) (Row.mul h22 2476022502981))) (Row.sum (Row.sum (Row.mul h34 18315960007) (Row.mul h26 9928998121097)) (Row.mul h33 29364442372919))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6482026750073576) (Row.mul hb.h7 16760852404969)) (Row.sum (Row.mul hb.h9 272910577080436) (Row.mul ht 1062114894053796))) (Row.sum (Row.sum (Row.mul h34 15530057991) (Row.mul h23 42113163436911)) (Row.mul h33 479934835059))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60000000000000290) (Row.mul hb.h3 2500000000000018)) (Row.sum (Row.mul hb.h6 7500000000000037) (Row.mul hb.h7 15000000000000082))) (Row.sum (Row.mul hb.h8 2500000000000014) (Row.mul h33 100000000000000))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6545431287968718) (Row.mul hb.h7 16531859850018)) (Row.sum (Row.mul hb.h9 276612628505815) (Row.mul ht 1070733670093037))) (Row.sum (Row.sum (Row.mul h34 15679628211) (Row.mul h23 42372349727492)) (Row.mul h26 379247360623))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 41700000000000230) (Row.mul hb.h3 2300000000000015)) (Row.sum (Row.mul hb.h6 5100000000000031) (Row.mul hb.h7 11100000000000068))) (Row.sum (Row.mul hb.h8 1400000000000012) (Row.mul h26 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6460762550947979) (Row.mul hb.h7 16838210226042)) (Row.sum (Row.mul hb.h9 271667536284477) (Row.mul ht 1059226907498512))) (Row.sum (Row.sum (Row.mul h34 15479899440) (Row.mul h23 42026456843565)) (Row.mul h25 424487155362))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50100000000000270) (Row.mul hb.h3 2400000000000017)) (Row.sum (Row.mul hb.h6 6200000000000036) (Row.mul hb.h7 12900000000000076))) (Row.sum (Row.mul hb.h8 1900000000000012) (Row.mul h25 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 21826457413312) (Row.mul hb.h5 409060787955592)) (Row.sum (Row.mul h17 34188344797847) (Row.mul h34 115178587))) (Row.mul h23 949400942523)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45900000000000220) (Row.mul hb.h3 2600000000000015)) (Row.sum (Row.mul hb.h5 500000000000000) (Row.mul hb.h6 5600000000000030))) (Row.sum (Row.sum (Row.mul hb.h7 12300000000000064) (Row.mul hb.h8 1500000000000010)) (Row.mul h23 100000000000000))) (by decide +kernel)
        · rcases miss20 hc h with h20 | h20 | h20 | h20
          · rcases miss27 hc h with h27 | h27 | h27 | h27
            · rcases miss21 hc h with h21 | h21 | h21 | h21
              · rcases miss33 hc h with h33 | h33 | h33 | h33
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7781164282453483) (Row.mul hb.h9 287363137976841)) (Row.sum (Row.mul ht 1370564794659691) (Row.mul h22 2505364299097))) (Row.sum (Row.mul h34 40754264953325) (Row.mul h33 18646148370))) (by decide +kernel)
                · rcases miss48 hc h with h48 | h48 | h48 | h48
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 257361918082878177280) (Row.mul hb.h9 10730912649225676800)) (Row.sum (Row.mul ht 42878654222268203008) (Row.mul h22 6500971031537606))) (Row.sum (Row.sum (Row.mul h34 92109537836761360) (Row.mul h33 1334985263991586304)) (Row.mul h48 487388829904520))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 286060092703631802368) (Row.mul hb.h9 8679361756188740608)) (Row.sum (Row.mul ht 54156299663530442752) (Row.mul h22 5171181891613416))) (Row.sum (Row.sum (Row.mul h21 698379127202740) (Row.mul h33 201754666648771616)) (Row.mul h48 1299426522113815552))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 307988667946971889664) (Row.mul hb.h9 10140945390502393856)) (Row.sum (Row.mul ht 56715276205738188800) (Row.mul h34 1876712768151397120))) (Row.sum (Row.mul h21 749923462417098) (Row.mul h48 17467796847680540))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul h22 376147327636756096) (Row.mul h34 1470167419965380608)) (Row.sum (Row.mul h20 25510176497188) (Row.mul h33 1431183731732171008))) (Row.mul h48 3043060537203265536)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6979237654212733) (Row.mul hb.h7 49975254298067)) (Row.sum (Row.mul hb.h9 226987487230166) (Row.mul ht 1253352998369302))) (Row.sum (Row.sum (Row.mul h34 39382631259657) (Row.mul h27 17562911617)) (Row.mul h33 396549802876))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 60000000000000290) (Row.mul hb.h3 2500000000000018)) (Row.sum (Row.mul hb.h6 7500000000000037) (Row.mul hb.h7 15000000000000082))) (Row.sum (Row.mul hb.h8 2500000000000014) (Row.mul h33 100000000000000))) (by decide +kernel)
              · rcases miss49 hc h with h49 | h49 | h49 | h49
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 277656568856929075200) (Row.mul hb.h7 160755776628705536)) (Row.sum (Row.mul hb.h9 8355210345117063168) (Row.mul ht 52583154691526639616))) (Row.sum (Row.sum (Row.mul h34 117276503263802064) (Row.mul h21 1634345372869986304)) (Row.mul h49 503720663798269))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 299218448598050996224) (Row.mul hb.h7 1483373512495079680)) (Row.sum (Row.mul hb.h9 11314010993183162368) (Row.mul ht 51064060028775145472))) (Row.sum (Row.mul h27 749697812876583) (Row.mul h49 1518630729637826816))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 318793809062803734528) (Row.mul hb.h7 2303398755958050048)) (Row.sum (Row.mul hb.h9 10318623441119961088) (Row.mul ht 57333656316492513280))) (Row.sum (Row.sum (Row.mul h34 1804219347976641024) (Row.mul h27 802331586536336)) (Row.mul h49 5255026623453727))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 22118) (Row.mul h17 3008721847854403584)) (Row.sum (Row.mul h21 902616554356321536) (Row.mul h49 3109012576116216832))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1148565697711909) (Row.mul hb.h3 60088581045076)) (Row.sum (Row.mul hb.h5 845725976075654) (Row.mul hb.h9 143570712213989))) (Row.sum (Row.sum (Row.mul h34 49580288404347) (Row.mul h27 2704136186)) (Row.mul h21 1168324933088))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 42900000000000190) (Row.mul hb.h3 2100000000000013)) (Row.sum (Row.mul hb.h6 5300000000000026) (Row.mul hb.h7 11100000000000054))) (Row.sum (Row.mul hb.h8 1600000000000010) (Row.mul h21 100000000000000))) (by decide +kernel)
            · rcases miss35 hc h with h35 | h35 | h35 | h35
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6905247676640959) (Row.mul hb.h9 274984876692015)) (Row.sum (Row.mul ht 1176342165776209) (Row.mul h20 4911410104))) (Row.sum (Row.mul h27 42393408886148) (Row.mul h35 13260534627))) (by decide +kernel)
              · rcases miss49 hc h with h49 | h49 | h49 | h49
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 286411110900838268928) (Row.mul hb.h9 8940925019757283328)) (Row.sum (Row.mul ht 53720927685694988288) (Row.mul h27 262026781046206656))) (Row.sum (Row.mul h35 1546072563746324992) (Row.mul h49 519318598401260))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 321760561459503955968) (Row.mul hb.h9 10998834284960444416)) (Row.sum (Row.mul ht 58442471794955124736) (Row.mul h20 888970884536158))) (Row.sum (Row.mul h35 832474794590560512) (Row.mul h49 1030020931549228800))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 336223536410015236096) (Row.mul hb.h7 430264167590903104)) (Row.sum (Row.mul hb.h9 9664808266231066624) (Row.mul ht 64403569444348444672))) (Row.sum (Row.sum (Row.mul h20 934671734973969) (Row.mul h35 2155353923914445824)) (Row.mul h49 1307938385978068))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul h17 3026709454975297536) (Row.mul h22 148048217910293952)) (Row.sum (Row.mul h35 1015234160976967936) (Row.mul h49 3109012576116216832))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1317091265479744) (Row.mul hb.h3 72583400419885)) (Row.sum (Row.mul hb.h5 912943334973512) (Row.mul hb.h9 164636408184968))) (Row.sum (Row.sum (Row.mul h34 53186891728382) (Row.mul h20 3355382749)) (Row.mul h35 916427047882))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000210) (Row.mul hb.h3 2100000000000015)) (Row.sum (Row.mul hb.h6 6300000000000029) (Row.mul hb.h7 12600000000000066))) (Row.sum (Row.mul hb.h8 2100000000000010) (Row.mul h35 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7009621464802109) (Row.mul hb.h3 1579767196340)) (Row.sum (Row.mul hb.h9 229117256162374) (Row.mul ht 1294170853875786))) (Row.sum (Row.sum (Row.mul h34 41870876036709) (Row.mul h20 19411560930)) (Row.mul h27 91646265374))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 22200000000000136) (Row.mul hb.h3 2300000000000008)) (Row.sum (Row.mul hb.h6 2500000000000017) (Row.mul hb.h7 7200000000000037))) (Row.sum (Row.mul hb.h8 100000000000007) (Row.mul h27 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7622674576863226) (Row.mul hb.h3 37449065309829)) (Row.sum (Row.mul hb.h9 298336116235742) (Row.mul ht 1308996411744323))) (Row.sum (Row.mul h31 19295400872) (Row.mul h20 45498279608275))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 30012425152728) (Row.mul hb.h5 900259274312780)) (Row.sum (Row.mul hb.h7 8) (Row.mul h31 163106574))) (Row.sum (Row.mul h34 46189335164126) (Row.mul h20 1425128283716))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58500000000000296) (Row.mul hb.h3 2500000000000019)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 7300000000000039))) (Row.sum (Row.sum (Row.mul hb.h7 14700000000000086) (Row.mul hb.h8 2400000000000015)) (Row.mul h20 100000000000000))) (by decide +kernel)
        · rcases miss20 hc h with h20 | h20 | h20 | h20
          · rcases miss35 hc h with h35 | h35 | h35 | h35
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5123998853741453) (Row.mul hb.h7 11171351437321)) (Row.sum (Row.mul hb.h9 178969816420692) (Row.mul ht 914681567015991))) (Row.sum (Row.sum (Row.mul h17 41320095349226) (Row.mul h34 680540280180)) (Row.mul h35 13361222943))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6295429744450109) (Row.mul hb.h5 79476866399653)) (Row.sum (Row.mul hb.h9 188188490842783) (Row.mul ht 1197480454426963))) (Row.sum (Row.sum (Row.mul h34 179322449194) (Row.mul h20 17529519942)) (Row.mul h35 45028789600414))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1089749594457794) (Row.mul hb.h3 65658059358575)) (Row.sum (Row.mul hb.h5 675824777478880) (Row.mul hb.h9 136218699307224))) (Row.sum (Row.sum (Row.mul h17 52674558743507) (Row.mul h20 2809402049)) (Row.mul h35 983988203509))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000210) (Row.mul hb.h3 2100000000000015)) (Row.sum (Row.mul hb.h6 6300000000000029) (Row.mul hb.h7 12600000000000066))) (Row.sum (Row.mul hb.h8 2100000000000010) (Row.mul h35 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1728218450287498) (Row.mul hb.h3 89514196950066)) (Row.sum (Row.mul hb.h5 864441106622312) (Row.mul hb.h9 216027306285939))) (Row.sum (Row.sum (Row.mul h31 4008565614) (Row.mul h34 1221072840878)) (Row.mul h20 55029121976876))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 29507758327333) (Row.mul hb.h5 652452843346356)) (Row.sum (Row.mul hb.h7 2) (Row.mul h31 160363894))) (Row.sum (Row.mul h17 45412649340651) (Row.mul h20 1458359149135))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58500000000000296) (Row.mul hb.h3 2500000000000019)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 7300000000000039))) (Row.sum (Row.sum (Row.mul hb.h7 14700000000000086) (Row.mul hb.h8 2400000000000015)) (Row.mul h20 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45000000000000240) (Row.mul hb.h3 2500000000000015)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 5500000000000032))) (Row.sum (Row.sum (Row.mul hb.h7 12000000000000070) (Row.mul hb.h8 1500000000000012)) (Row.mul h34 100000000000000))) (by decide +kernel)
      · rcases miss20 hc h with h20 | h20 | h20 | h20
        · rcases miss34 hc h with h34 | h34 | h34 | h34
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5239061597452874) (Row.mul hb.h7 28488822043478)) (Row.sum (Row.mul hb.h9 181314608815326) (Row.mul ht 925769565199963))) (Row.sum (Row.sum (Row.mul h17 39846105198358) (Row.mul h22 447904337522)) (Row.mul h34 12641004305))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6745884973486000) (Row.mul hb.h3 448532620275)) (Row.sum (Row.mul hb.h9 216581704652231) (Row.mul ht 1253307834067046))) (Row.sum (Row.sum (Row.mul h22 153137230053) (Row.mul h20 18698043101)) (Row.mul h34 40778965671445))) (by decide +kernel)
          · rcases miss35 hc h with h35 | h35 | h35 | h35
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5123998853741453) (Row.mul hb.h7 11171351437321)) (Row.sum (Row.mul hb.h9 178969816420692) (Row.mul ht 914681567015991))) (Row.sum (Row.sum (Row.mul h17 41320095349226) (Row.mul h34 680540280180)) (Row.mul h35 13361222943))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6295429744450109) (Row.mul hb.h5 79476866399653)) (Row.sum (Row.mul hb.h9 188188490842783) (Row.mul ht 1197480454426963))) (Row.sum (Row.sum (Row.mul h20 17529519942) (Row.mul h34 179322449194)) (Row.mul h35 45028789600414))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1089749594457794) (Row.mul hb.h3 65658059358575)) (Row.sum (Row.mul hb.h5 675824777478880) (Row.mul hb.h9 136218699307224))) (Row.sum (Row.sum (Row.mul h17 52674558743507) (Row.mul h20 2809402049)) (Row.mul h35 983988203509))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000210) (Row.mul hb.h3 2100000000000015)) (Row.sum (Row.mul hb.h6 6300000000000029) (Row.mul hb.h7 12600000000000066))) (Row.sum (Row.mul hb.h8 2100000000000010) (Row.mul h35 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45000000000000240) (Row.mul hb.h3 2500000000000015)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 5500000000000032))) (Row.sum (Row.sum (Row.mul hb.h7 12000000000000070) (Row.mul hb.h8 1500000000000012)) (Row.mul h34 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1373762556894289) (Row.mul hb.h3 73832462202651)) (Row.sum (Row.mul hb.h5 741255959732193) (Row.mul hb.h9 171720319611788))) (Row.sum (Row.sum (Row.mul h31 3200964219) (Row.mul h22 859237661779)) (Row.mul h20 47863454176960))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 29507758327333) (Row.mul hb.h5 652452843346356)) (Row.sum (Row.mul hb.h7 2) (Row.mul h31 160363894))) (Row.sum (Row.mul h17 45412649340651) (Row.mul h20 1458359149135))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58500000000000296) (Row.mul hb.h3 2500000000000019)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 7300000000000039))) (Row.sum (Row.sum (Row.mul hb.h7 14700000000000086) (Row.mul hb.h8 2400000000000015)) (Row.mul h20 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 31200000000000224) (Row.mul hb.h3 2500000000000011)) (Row.sum (Row.mul hb.h6 3300000000000028) (Row.mul hb.h7 9600000000000058))) (Row.sum (Row.mul hb.h8 400000000000012) (Row.mul h22 100000000000000))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11055555555555696) (Row.mul hb.h3 981481481481488)) (Row.sum (Row.mul hb.h5 833333333333333) (Row.mul hb.h6 1277777777777793))) (Row.sum (Row.sum (Row.mul hb.h7 3388888888888922) (Row.mul hb.h8 148148148148157)) (Row.mul h17 514403292181))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000216) (Row.mul hb.h3 2600000000000015)) (Row.sum (Row.mul hb.h5 800000000000000) (Row.mul hb.h6 6200000000000030))) (Row.sum (Row.sum (Row.mul hb.h7 13200000000000066) (Row.mul hb.h8 1800000000000011)) (Row.mul h17 100000000000000))) (by decide +kernel)
  · rcases miss16 hc h with h16 | h16 | h16 | h16
    · rcases miss5 hc h with h5 | h5 | h5 | h5
      · rcases miss18 hc h with h18 | h18 | h18 | h18
        · rcases miss42 hc h with h42 | h42 | h42 | h42
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 245357352289469497344) (Row.mul hb.h9 9293134410285883392)) (Row.sum (Row.mul ht 42753069251795566592) (Row.mul h31 1436742122166766336))) (Row.mul h42 451002616305639)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 259499753085172547584) (Row.mul hb.h9 12920153282458060800)) (Row.sum (Row.mul ht 39034631706377027584) (Row.mul h18 739173738044095))) (Row.mul h42 1985925762440773632)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 247831097439657000960) (Row.mul hb.h9 10494716629740875776)) (Row.sum (Row.mul ht 40968341100432506880) (Row.mul h31 1437491074795074304))) (Row.sum (Row.mul h18 711510685872474) (Row.mul h42 2164656501978970))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 18973568959737778176) (Row.mul hb.h10 1735)) (Row.sum (Row.mul h31 1812761365580044544) (Row.mul h42 3069609245715542016))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6045351126333631) (Row.mul hb.h3 129846340485378)) (Row.sum (Row.mul hb.h9 141371898944391) (Row.mul ht 1228593983694632))) (Row.sum (Row.mul h5 18065996728) (Row.mul h18 47528900120219))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 34689413770616) (Row.mul hb.h5 1312908319451163)) (Row.sum (Row.mul h31 51311424535701) (Row.mul h16 177392273))) (Row.mul h18 773340252711)) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 31200000000000144) (Row.mul hb.h3 2300000000000010)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 3700000000000019))) (Row.sum (Row.sum (Row.mul hb.h7 9000000000000043) (Row.mul hb.h8 700000000000007)) (Row.mul h18 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5246618068306732) (Row.mul hb.h3 73461643386977)) (Row.sum (Row.mul hb.h9 15245260772776) (Row.mul ht 1281163995531134))) (Row.sum (Row.mul h16 13712595201) (Row.mul h5 46704721844092))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 27698685244772) (Row.mul hb.h5 1011150465463315)) (Row.sum (Row.mul h31 40970971924550) (Row.mul h16 141643579))) (Row.mul h5 868937693915)) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38700000000000200) (Row.mul hb.h3 1800000000000013)) (Row.sum (Row.mul hb.h6 4800000000000027) (Row.mul hb.h7 9900000000000058))) (Row.sum (Row.mul hb.h8 1500000000000010) (Row.mul h5 100000000000000))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3893087557603679) (Row.mul hb.h3 336589861751152)) (Row.sum (Row.mul hb.h9 446635944700461) (Row.mul hb.h12 1244239631336))) (Row.sum (Row.mul ht 80000000000000) (Row.mul h16 80000000000000))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h1 3) (Row.mul hb.h3 11129691624806)) (Row.sum (Row.mul hb.h5 330907764526083) (Row.mul hb.h12 7540441480))) (Row.sum (Row.mul h31 15472985917414) (Row.mul h16 194651626192))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 35400000000000164) (Row.mul hb.h3 1600000000000011)) (Row.sum (Row.mul hb.h6 4400000000000022) (Row.mul hb.h7 9000000000000046))) (Row.sum (Row.mul hb.h8 1400000000000008) (Row.mul h16 100000000000000))) (by decide +kernel)
  · rcases miss17 hc h with h17 | h17 | h17 | h17
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11794306865966566) (Row.mul hb.h3 1584637799178509)) (Row.sum (Row.mul hb.h5 1314632231177897) (Row.mul hb.h7 2784864521452266))) (Row.sum (Row.sum (Row.mul hb.h8 573285550268298) (Row.mul h31 1386786979466)) (Row.mul h17 20852584039))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h1 10) (Row.mul hb.h3 17316497849315)) (Row.sum (Row.mul hb.h5 826640765922021) (Row.mul hb.h6 17316497849311))) (Row.sum (Row.mul h31 1054530317747) (Row.mul h17 51949493547939))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11055555555555616) (Row.mul hb.h3 981481481481485)) (Row.sum (Row.mul hb.h5 833333333333334) (Row.mul hb.h6 1277777777777785))) (Row.sum (Row.sum (Row.mul hb.h7 3388888888888906) (Row.mul hb.h8 148148148148151)) (Row.mul h17 514403292181))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000216) (Row.mul hb.h3 2600000000000015)) (Row.sum (Row.mul hb.h5 800000000000000) (Row.mul hb.h6 6200000000000030))) (Row.sum (Row.sum (Row.mul hb.h7 13200000000000066) (Row.mul hb.h8 1800000000000011)) (Row.mul h17 100000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 61800000000000320) (Row.mul hb.h3 2700000000000020)) (Row.sum (Row.mul hb.h6 7700000000000041) (Row.mul hb.h7 15600000000000090))) (Row.sum (Row.mul hb.h8 2500000000000016) (Row.mul h31 100000000000000))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
