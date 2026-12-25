import ProximityPrize.SubmissionLower.Sky065
import ProximityPrize.SubmissionLower.Sky083
set_option autoImplicit false
set_option Elab.async true
/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 16000000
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
theorem cover_second {v : Profile} (hc : v.Condition) (hs : v.second) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := second_row v hs
  have hx := Row.bounded hc
  rcases miss37 hc h with h37 | h37 | h37 | h37
  · rcases miss36 hc h with h36 | h36 | h36 | h36
    · rcases miss51 hc h with h51 | h51 | h51 | h51
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 294491657108490027008) (Row.mul hb.h5 24549166017700200448)) (Row.sum (Row.mul hb.h7 50569790556932939776) (Row.mul hb.h9 7443995910458475520))) (Row.sum (Row.mul ht 20807579538505850880) (Row.mul h51 499525201296166))) (by decide +kernel)
      · rcases miss52 hc h with h52 | h52 | h52 | h52
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 298270943383959240704) (Row.mul hb.h5 10926211430215376896)) (Row.sum (Row.mul hb.h7 51298831318337757184) (Row.mul hb.h9 7403976256001099776))) (Row.sum (Row.mul ht 21285659845234323456) (Row.mul h52 496849230604123))) (by decide +kernel)
        · rcases miss168 hc h with h168 | h168 | h168 | h168
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 3035012860520074) (Row.sum (Row.mul hb.h7 543501046864760) (Row.mul hb.h9 52867730174336))) (Row.sum (Row.sum (Row.mul ht 245391969632777) (Row.mul h36 1401826956)) (Row.sum (Row.mul h52 411417532595) (Row.mul h168 5004684697)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 3497408993775526) (Row.sum (Row.mul hb.h5 283690663846589) (Row.mul hb.h7 643853905028294))) (Row.sum (Row.sum (Row.mul hb.h9 48794674931393) (Row.mul ht 293872469809874)) (Row.sum (Row.mul h36 6222402524) (Row.mul h168 926700658656)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2922465208747514) (Row.mul hb.h4 2922465208747515)) (Row.sum (Row.mul hb.h15 1232604373757456) (Row.mul h168 9940357852883))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 137805322639445) (Row.mul hb.h4 115202333211811)) (Row.sum (Row.mul hb.h6 22602989427634) (Row.sum (Row.mul h52 67808968282902) (Row.mul h168 61246810061976)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 339985914349305528320) (Row.mul hb.h5 26403546941206093824)) (Row.sum (Row.mul hb.h7 64611364356527742976) (Row.mul hb.h9 3682709738006718976))) (Row.sum (Row.sum (Row.mul ht 29172535843917152256) (Row.mul h36 604279375942964)) (Row.sum (Row.mul h51 117371393710217488) (Row.mul h52 54823601498235104)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul h51 3122319905224135680) (Row.mul h52 3122319905224136704)) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 306403630547834109952) (Row.mul hb.h5 25260102285030453248)) (Row.sum (Row.mul hb.h7 55762303040925073408) (Row.mul hb.h9 4298446428592112128))) (Row.sum (Row.sum (Row.mul ht 26182287499080519680) (Row.mul h37 493479584286418)) (Row.sum (Row.mul h36 90274369454259) (Row.mul h51 74070856293454736)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 68753978004447797248) (Row.mul hb.h4 26475682284184510464)) (Row.sum (Row.mul ht 17188494501111943168) (Row.mul h37 243804282779753))) (Row.mul h51 2753755720957476864)) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3181289030949861) (Row.mul hb.h5 294256882979206)) (Row.sum (Row.mul hb.h9 333416106198319) (Row.mul ht 128490045340829))) (Row.sum (Row.mul h37 6734800032) (Row.mul h36 64526662231478))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 2779569360998078) (Row.mul hb.h5 299383311028884)) (Row.sum (Row.mul hb.h7 579454470179352) (Row.mul ht 260301487615007))) (Row.sum (Row.mul h37 5335971326) (Row.mul h36 276243777665))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58600000000000120) (Row.mul hb.h6 8000000000000020)) (Row.sum (Row.mul hb.h7 13000000000000040) (Row.mul hb.h8 3000000000000004))) (Row.sum (Row.mul ht 400000000000009) (Row.mul h36 100000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3703132530120472) (Row.mul hb.h5 320000000000000)) (Row.sum (Row.mul hb.h9 347951807228915) (Row.mul hb.h12 1485943775100))) (Row.sum (Row.mul ht 229879518072289) (Row.mul h37 80000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5741130413506247) (Row.mul hb.h5 358208955223881)) (Row.sum (Row.mul hb.h6 620504037191096) (Row.mul hb.h7 1241008074382192))) (Row.sum (Row.sum (Row.mul hb.h10 585270369464154) (Row.mul ht 358208955223881)) (Row.mul h37 326237664138))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 65566666666666810) (Row.mul hb.h6 8966666666666688)) (Row.sum (Row.mul hb.h7 14966666666666720) (Row.mul hb.h8 3066666666666669))) (Row.sum (Row.mul ht 566666666666676) (Row.mul h37 100000000000000))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
set_option autoImplicit false
set_option Elab.async true
/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 16000000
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
theorem cover_thirdBound {v : Profile} (hc : v.Condition) (hs : v.thirdBound) : Covered v true := by
  by_contra h
  have hb := base v hc
  have ht := thirdBound_row v hs
  have hx := Row.bounded hc
  rcases miss39 hc h with h39 | h39 | h39 | h39
  · rcases miss38 hc h with h38 | h38 | h38 | h38
    · rcases miss169 hc h with h169 | h169 | h169 | h169
      · rcases miss170 hc h with h170 | h170 | h170 | h170
        · rcases miss171 hc h with h171 | h171 | h171 | h171
          · rcases miss172 hc h with h172 | h172 | h172 | h172
            · rcases miss173 hc h with h173 | h173 | h173 | h173
              · rcases miss174 hc h with h174 | h174 | h174 | h174
                · rcases miss175 hc h with h175 | h175 | h175 | h175
                  · rcases miss176 hc h with h176 | h176 | h176 | h176
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2830615930299218) (Row.sum (Row.mul hb.h5 72199703349715) (Row.mul hb.h9 293663123527837))) (Row.sum (Row.mul ht 240655471038260) (Row.sum (Row.mul h39 5119781039) (Row.mul h176 3229111470)))) (by decide +kernel)
                    · rcases miss177 hc h with h177 | h177 | h177 | h177
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2867219070683059) (Row.mul hb.h9 296327444720508)) (Row.sum (Row.mul ht 248299756459499) (Row.sum (Row.mul h39 4994535039) (Row.mul h177 3377509704)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2517861733029801) (Row.mul hb.h9 254084699819455)) (Row.sum (Row.mul ht 242592067237082) (Row.sum (Row.mul h39 6984495210) (Row.mul h177 8434031027719)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 945624065858458) (Row.mul ht 222687480724068)) (Row.sum (Row.mul h169 5931057389) (Row.sum (Row.mul h176 36956418590306) (Row.mul h177 509127388)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 383352190557915) (Row.sum (Row.mul hb.h4 1655467739236888) (Row.mul hb.h5 226429159508929))) (Row.sum (Row.mul ht 880152536448558) (Row.sum (Row.mul h169 12148138822) (Row.mul h177 163589046133662)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3333213358767943) (Row.mul hb.h4 3333213358767941)) (Row.sum (Row.mul hb.h15 359923696176) (Row.mul h176 1666313408))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 532229735884315) (Row.mul ht 509617034212713)) (Row.sum (Row.mul h169 8848003043) (Row.mul h176 40287658823983))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2480209044957082) (Row.sum (Row.mul hb.h5 74771159152184) (Row.mul hb.h9 250285058313786))) (Row.sum (Row.mul ht 238964289223398) (Row.sum (Row.mul h39 6880047450) (Row.mul h175 8307906572465)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 381854436395142) (Row.sum (Row.mul hb.h7 413796835718461) (Row.mul hb.h8 351748060140277))) (Row.sum (Row.mul ht 534322473893326) (Row.sum (Row.mul h169 20476779967) (Row.mul h175 795485525)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 395319526396036) (Row.mul hb.h4 703989162051036)) (Row.sum (Row.mul ht 213562646120097) (Row.sum (Row.mul h169 2947658008) (Row.mul h175 39693698673570)))) (by decide +kernel)
                · rcases miss177 hc h with h177 | h177 | h177 | h177
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2867219070682752) (Row.mul hb.h9 296327444720449)) (Row.sum (Row.mul ht 248299756459579) (Row.sum (Row.mul h39 4994535039) (Row.mul h177 3377509704)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2517861733029802) (Row.mul hb.h9 254084699819454)) (Row.sum (Row.mul ht 242592067237084) (Row.sum (Row.mul h39 6984495210) (Row.mul h177 8434031027719)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 381706035099548) (Row.sum (Row.mul hb.h7 413708347306985) (Row.mul hb.h8 351838838195047))) (Row.sum (Row.mul ht 534264254632376) (Row.sum (Row.mul h169 20476841211) (Row.mul h177 795661956)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 383352190557913) (Row.sum (Row.mul hb.h4 1655467739236885) (Row.mul hb.h5 226429159508928))) (Row.sum (Row.mul ht 880152536448558) (Row.sum (Row.mul h169 12148138822) (Row.mul h177 163589046133662)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3333128937398856) (Row.mul hb.h4 3333128937398858)) (Row.sum (Row.mul hb.h15 613187803428) (Row.mul h174 1666271205))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 896452105652519) (Row.mul ht 750124439451644)) (Row.sum (Row.mul h169 19978811044) (Row.mul h174 58422324665954))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2455726707295013) (Row.sum (Row.mul hb.h5 123388478643740) (Row.mul hb.h9 247814474907974))) (Row.sum (Row.mul ht 236605454015609) (Row.sum (Row.mul h39 6812133963) (Row.mul h173 8225898576249)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3333146714627674) (Row.mul hb.h4 3333146714627675)) (Row.sum (Row.mul hb.h15 559856116978) (Row.mul h173 1666238443))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1564994818463509) (Row.mul hb.h4 2327552547214740)) (Row.sum (Row.mul ht 527599179057139) (Row.sum (Row.mul h169 7282087825) (Row.mul h173 98061918665964)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2285200394905337) (Row.sum (Row.mul hb.h5 215019263445319) (Row.mul hb.h9 229738346373074))) (Row.sum (Row.mul ht 223646811960372) (Row.sum (Row.mul h39 6375708865) (Row.mul h172 12648191967372)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1666574468078017) (Row.mul hb.h4 1666574468078016)) (Row.sum (Row.mul hb.h15 276595765952) (Row.mul h172 833119777))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 973537434802670) (Row.mul hb.h4 62208417091564)) (Row.sum (Row.mul ht 745397821373222) (Row.sum (Row.mul h169 19300636082) (Row.mul h172 58068212975583)))) (by decide +kernel)
          · rcases miss176 hc h with h176 | h176 | h176 | h176
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2830615930299429) (Row.sum (Row.mul hb.h5 72199703349744) (Row.mul hb.h9 293663123527878))) (Row.sum (Row.mul ht 240655471038203) (Row.sum (Row.mul h39 5119781039) (Row.mul h176 3229111470)))) (by decide +kernel)
            · rcases miss177 hc h with h177 | h177 | h177 | h177
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2867219070682782) (Row.mul hb.h9 296327444720455)) (Row.sum (Row.mul ht 248299756459573) (Row.sum (Row.mul h39 4994535039) (Row.mul h177 3377509704)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2517861733029796) (Row.mul hb.h9 254084699819453)) (Row.sum (Row.mul ht 242592067237084) (Row.sum (Row.mul h39 6984495210) (Row.mul h177 8434031027719)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 945624065858459) (Row.mul ht 222687480724065)) (Row.sum (Row.mul h169 5931057389) (Row.sum (Row.mul h176 36956418590306) (Row.mul h177 509127388)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 383352190557915) (Row.sum (Row.mul hb.h4 1655467739236886) (Row.mul hb.h5 226429159508929))) (Row.sum (Row.mul ht 880152536448557) (Row.sum (Row.mul h169 12148138822) (Row.mul h177 163589046133662)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 833303339691985) (Row.mul hb.h4 833303339691985)) (Row.sum (Row.mul hb.h15 89980924044) (Row.mul h176 416578352))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 532229735884315) (Row.mul ht 509617034212713)) (Row.sum (Row.mul h169 8848003043) (Row.mul h176 40287658823983))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3333002321636070) (Row.mul hb.h4 3333002321636068)) (Row.sum (Row.mul hb.h15 993035091794) (Row.mul h171 1666166261))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1133784733036021) (Row.mul hb.h4 77943649339471)) (Row.sum (Row.mul ht 718473468718114) (Row.sum (Row.mul h169 18443835622) (Row.mul h171 58573230546716)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2455726707295026) (Row.sum (Row.mul hb.h5 123388478643751) (Row.mul hb.h9 247814474907978))) (Row.sum (Row.mul ht 236605454015598) (Row.sum (Row.mul h39 6812133963) (Row.mul h170 8225898576250)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3333106721959842) (Row.mul hb.h4 3333106721959842)) (Row.sum (Row.mul hb.h15 679834120475) (Row.mul h170 1666260099))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1564994818463508) (Row.mul hb.h4 2327552547214740)) (Row.sum (Row.mul ht 527599179057139) (Row.sum (Row.mul h169 7282087825) (Row.mul h170 98061918665964)))) (by decide +kernel)
      · rcases miss176 hc h with h176 | h176 | h176 | h176
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2830615930299402) (Row.sum (Row.mul hb.h5 72199703349742) (Row.mul hb.h9 293663123527873))) (Row.sum (Row.mul ht 240655471038209) (Row.sum (Row.mul h39 5119781039) (Row.mul h176 3229111470)))) (by decide +kernel)
        · rcases miss177 hc h with h177 | h177 | h177 | h177
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2867219070682745) (Row.mul hb.h9 296327444720448)) (Row.sum (Row.mul ht 248299756459581) (Row.sum (Row.mul h39 4994535039) (Row.mul h177 3377509704)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2517861733029802) (Row.mul hb.h9 254084699819455)) (Row.sum (Row.mul ht 242592067237082) (Row.sum (Row.mul h39 6984495210) (Row.mul h177 8434031027719)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 2008841838588810) (Row.sum (Row.mul hb.h6 216185787660412) (Row.mul ht 241722218737970))) (Row.sum (Row.mul h38 2796582813) (Row.sum (Row.mul h176 100439787218181) (Row.mul h177 960296358)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 143330606588259) (Row.mul hb.h4 1477372927910778)) (Row.sum (Row.mul ht 1016420785542471) (Row.sum (Row.mul h38 9424234127) (Row.mul h177 152051450149743)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3333213358767944) (Row.mul hb.h4 3333213358767941)) (Row.sum (Row.mul hb.h15 359923696174) (Row.mul h176 1666313408))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 589218377847470) (Row.mul hb.h4 469158017597408)) (Row.sum (Row.mul h38 659668685) (Row.sum (Row.mul h169 122721817117327) (Row.mul h176 115221454853201)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3333066741578950) (Row.mul hb.h4 3333066741578950)) (Row.sum (Row.mul hb.h15 799775263151) (Row.mul h169 1666198465))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1386566946143325) (Row.mul hb.h4 2200694385115622)) (Row.sum (Row.mul ht 620292203497378) (Row.sum (Row.mul h38 5751337474) (Row.mul h169 92792601646786)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 7972827531078394) (Row.mul hb.h9 804561054076922)) (Row.sum (Row.mul ht 768169549231512) (Row.mul h39 22116454995))) (Row.mul h38 26706420727399)) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1201061898188060) (Row.mul hb.h5 14690710793)) (Row.sum (Row.mul hb.h7 119744014035222) (Row.mul hb.h8 97597250822742))) (Row.sum (Row.sum (Row.mul ht 128123175572972) (Row.mul h39 2716697893)) (Row.mul h38 60207831))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 30750000000000064) (Row.mul hb.h6 4150000000000013)) (Row.sum (Row.mul hb.h7 7850000000000023) (Row.mul hb.h8 950000000000001))) (Row.sum (Row.mul ht 750000000000003) (Row.mul h38 100000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3057777777777766) (Row.mul hb.h9 266666666666666)) (Row.sum (Row.mul hb.h12 1481481481481) (Row.mul ht 462222222222221))) (Row.mul h39 80000000000000)) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 2295121967173121) (Row.mul hb.h5 15999984000)) (Row.sum (Row.mul hb.h6 327876852451018) (Row.mul hb.h7 590187934402232))) (Row.sum (Row.sum (Row.mul hb.h8 65565770499803) (Row.mul ht 65581770483804)) (Row.mul h39 65573705))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 19650000000000056) (Row.mul hb.h6 2650000000000011)) (Row.sum (Row.mul hb.h7 4950000000000019) (Row.mul hb.h8 650000000000002))) (Row.sum (Row.mul ht 450000000000002) (Row.mul h39 100000000000000))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
/- QuartzQuartic -/
section
set_option maxHeartbeats 1250000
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
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck Deck.Adjust
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem pick (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Round.Covered (C₀.facts R) false ∨
      C₀.Exceptional R ∧ Round.Covered (C₀.facts R) true := by
  have hc := C₀.condition R
  by_cases h₀ : Ordinary C₀ R
  · exact Or.inl (Round.cover_ordinary hc (C₀.ordinary_profile R h₀))
  by_cases h₁ : Balanced C₀
  · left
    apply Round.cover_balanced hc
    simpa only [facts,profile,Profile.balanced,Balanced] using h₁
  by_cases h₂ : CubicBound C₀ R
  · exact Or.inl (Round.cover_cubic hc (C₀.cubic_profile R h₂))
  by_cases h₃ : SecondBound C₀
  · left
    apply Round.cover_second hc
    simpa only [facts,profile,Profile.second,SecondBound] using h₃
  have ht := ((((C₀.limits R hs).resolve_left h₀).resolve_left h₁).resolve_left h₂).resolve_left h₃
  right
  refine ⟨⟨h₀,h₁,h₂,h₃⟩, Round.cover_thirdBound hc ?_⟩
  simpa only [facts,profile,Profile.thirdBound,ThirdBound] using ht
theorem approved : Adjust.Approved h E := by
  intro C hs R
  rcases C.pick R hs with ⟨p,hp,hb,hr⟩ | ⟨he,p,hp,hb,hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (by simp [hb]) hp hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (fun _ => he) hp hr⟩
end Fixed
end Shared
end Axis
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 30000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 300000*(p*b+30100) :=
  h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
end Quartz71
end
end

/- AtlasQuillFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem four : DivisorBox.Four := by
  intro r g Γ Δ B₁ V₁ J a s G q pp hs hn hx hv ha hb hc
  obtain ⟨h,hh,pk⟩ := pp
  by_cases hl : degreeOf 1 G = 0
  · exact (scalar q hs hn ((Quartz71.degree0_jetDegree G).trans hx) hl ha hb hc).trans (by decide)
  obtain ⟨H,⟨W,rfl⟩,hi,hv'⟩ := capture (show degreeOf 1 G = 1 by omega)
  have hw := right_ne_zero_of_mul hn
  have he : jetDegree (H*W) = jetDegree H + jetDegree W :=
    weightedTotalDegree_mul _ H W hi.ne_zero hw
  rw [he] at hx
  rw [degreeOf_mul_eq hi.ne_zero hw] at hv ha hb
  let A := Δ.filter (fun z => eval (Quartz71.point g z) W = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz71.point g z) W = 0)
  have hA : A.card ≤ 240000000000 :=
    scalar q ((filter_subset ..).trans hs) hw ((Quartz71.degree0_jetDegree W).trans (by omega))
      (by omega) (by omega) (by omega) (fun _ hz => (mem_filter.mp hz).2)
  have hc' : Counts g U H := by
    intro z hz
    have hh := hc z (mem_filter.mp hz).1
    rw [map_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mem_filter.mp hz).2
  have hU : U.card ≤ 3000000000000000 := by
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · exact (active q pk hh hsub ((Quartz71.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans (by decide)
    exact (q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg)
      (b:=4) (by omega) hc').trans (by decide)
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
theorem slender : DivisorBox.Slender := DivisorBox.slender four
end Iris71.Geo.Quill
end
end
