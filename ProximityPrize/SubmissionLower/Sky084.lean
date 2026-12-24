-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky083
import ProximityPrize.SubmissionLower.Sky065

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzRoundSet10 -/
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
def r36 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,122,10,60,200,16148,3345,232190,3132,210395,29118,127611,⟨903560,1163226,1724398,1726156,1767131,2754308⟩⟩
theorem sound36 : r36.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r36.by_tests (by decide +kernel)
def r38 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,125,11,60,1000000,7253,3379,231911,3165,210140,29915,151590,⟨1007624,1189625,1837710,1837710,1837710,2064953⟩⟩
theorem sound38 : r38.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r38.by_tests (by decide +kernel)
def r39 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,132,66,60,1000000,7389,3135,206570,2929,186441,30121,1336113,⟨952756,1166090,1657537,1657537,1657537,1919882⟩⟩
theorem sound39 : r39.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r39.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss10 -/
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
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨163569,0,-259666,-213514,-271084,378972,1758,-40975,53271535033⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-327155⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,197966106⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63943280⟩ v := by
  have hh := r36.omitted v hc h sound36 rfl
  unfold Conflict at hh
  rw [show r36.margin = ⟨163569,0,-259666,-213514,-271084,378972,1758,-40975,53271535033⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.floorRow = ⟨10,0,0,12,26,-1,0,0,-327155⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.lossRow = ⟨0,0,0,-402,0,0,-976,0,197966106⟩ by
        decide +kernel,
      show r36.ceilingRow = ⟨-10,0,0,-12,-26,0,0,0,63943280⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨177475,0,-182001,-49785,-167413,242885,0,0,34138656719⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-184633⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,442311442311⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64062900⟩ v := by
  have hh := r38.omitted v hc h sound38 rfl
  unfold Conflict at hh
  rw [show r38.margin = ⟨177475,0,-182001,-49785,-167413,242885,0,0,34138656719⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.floorRow = ⟨11,0,0,20,2,-6,0,0,-184633⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,442311442311⟩ by
        decide +kernel,
      show r38.ceilingRow = ⟨-11,0,0,-20,-2,5,0,0,64062900⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨651873,0,-213334,-129995,-202103,293336,0,0,41971873321⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-86370⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,450607450607⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64619992⟩ v := by
  have hh := r39.omitted v hc h sound39 rfl
  unfold Conflict at hh
  rw [show r39.margin = ⟨651873,0,-213334,-129995,-202103,293336,0,0,41971873321⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.floorRow = ⟨66,0,0,12,2,-4,0,0,-86370⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,450607450607⟩ by
        decide +kernel,
      show r39.ceilingRow = ⟨-66,0,0,-12,-2,3,0,0,64619992⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundCover3 -/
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
def r51 : Round := ⟨⟨122,28,85,0,14,21,7,14,72⟩,false,131,75,16,41,9607,3161,213933,2954,193312,30071,1523310,⟨863749,1116729,1731677,1940177,1568328,3746584⟩⟩
theorem sound51 : r51.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r51.by_tests (by decide +kernel)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨732015,0,-252980,-191957,-272786,384020,-1997,-49145,51599653305⟩ v ∨
    Row.Holds ⟨75,0,0,21,51,-1,-7,-14,-823288⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-306,0,6857970⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-51,0,7,14,64832626⟩ v := by
  have hh := r51.omitted v hc h sound51 rfl
  unfold Conflict at hh
  rw [show r51.margin = ⟨732015,0,-252980,-191957,-272786,384020,-1997,-49145,51599653305⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.floorRow = ⟨75,0,0,21,51,-1,-7,-14,-823288⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.lossRow = ⟨0,0,0,-84,0,0,-306,0,6857970⟩ by
        decide +kernel,
      show r51.ceilingRow = ⟨-75,0,0,-21,-51,0,7,14,64832626⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r52 : Round := ⟨⟨126,29,88,0,23,36,8,23,70⟩,false,125,75,17,25,9140,3375,235970,3161,213933,29911,1496124,⟨889787,1148699,2026277,2450178,1634661,3717200⟩⟩
theorem sound52 : r52.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r52.by_tests (by decide +kernel)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨747201,0,-258912,-224683,-250048,391964,35058,-21991,52839173195⟩ v ∨
    Row.Holds ⟨75,0,0,36,34,-1,-13,-28,-812231⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-486,0,4276584⟩ v ∨
    Row.Holds ⟨-75,0,0,-36,-34,0,13,28,64297285⟩ v := by
  have hh := r52.omitted v hc h sound52 rfl
  unfold Conflict at hh
  rw [show r52.margin = ⟨747201,0,-258912,-224683,-250048,391964,35058,-21991,52839173195⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.floorRow = ⟨75,0,0,36,34,-1,-13,-28,-812231⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.lossRow = ⟨0,0,0,-52,0,0,-486,0,4276584⟩ by
        decide +kernel,
      show r52.ceilingRow = ⟨-75,0,0,-36,-34,0,13,28,64297285⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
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
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 349567264706645721088) (Row.mul hb.h5 28279393397363195904)) (Row.sum (Row.mul hb.h7 64442884150391930880) (Row.mul hb.h9 4828961840920426496))) (Row.sum (Row.sum (Row.mul ht 29401729382026629120) (Row.mul h36 621935611257902)) (Row.mul h52 99842204502521408))) (by decide +kernel)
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

/- QuartzRoundCover4 -/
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
theorem cover_thirdBound {v : Profile} (hc : v.Condition) (hs : v.thirdBound) : Covered v true := by
  by_contra h
  have hb := base v hc
  have ht := thirdBound_row v hs
  have hx := Row.bounded hc
  rcases miss39 hc h with h39 | h39 | h39 | h39
  · rcases miss38 hc h with h38 | h38 | h38 | h38
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11674580617453738) (Row.mul hb.h9 1203368286971151)) (Row.sum (Row.mul ht 1023817160842266) (Row.mul h39 19867829287))) (Row.mul h38 13423403445)) (by decide +kernel)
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

