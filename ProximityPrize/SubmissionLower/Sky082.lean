-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky081

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzRoundCover0 -/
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
def r40 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,124,75,11,25,46062,2727,170982,2535,153270,26343,1367712,⟨719961,929430,1691601,1700022,1368546,1901203⟩⟩
theorem sound40 : r40.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r40.by_tests (by decide +kernel)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42852930014⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-535051⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,14370720⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65724028⟩ v := by
  have hh := r40.omitted v hc h sound40 rfl
  unfold Conflict at hh
  rw [show r40.margin = ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42852930014⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-535051⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.lossRow = ⟨0,0,0,-52,0,0,-324,0,14370720⟩ by
        decide +kernel,
      show r40.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65724028⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r41 : Round := ⟨⟨114,26,79,0,24,19,13,24,24⟩,false,141,75,36,67,15811,2754,174060,2561,156130,29774,1546110,⟨793752,1028532,1909784,1771657,1644703,2179912⟩⟩
theorem sound41 : r41.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r41.by_tests (by decide +kernel)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨686940,0,-234780,-177419,-259385,358540,10743,-51690,47760192444⟩ v ∨
    Row.Holds ⟨75,0,0,19,5,-1,5,-6,-846226⟩ v ∨
    Row.Holds ⟨0,0,0,-136,0,0,-1036,0,39775444⟩ v ∨
    Row.Holds ⟨-75,0,0,-19,-5,0,-5,6,65904132⟩ v := by
  have hh := r41.omitted v hc h sound41 rfl
  unfold Conflict at hh
  rw [show r41.margin = ⟨686940,0,-234780,-177419,-259385,358540,10743,-51690,47760192444⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.floorRow = ⟨75,0,0,19,5,-1,5,-6,-846226⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.lossRow = ⟨0,0,0,-136,0,0,-1036,0,39775444⟩ by
        decide +kernel,
      show r41.ceilingRow = ⟨-75,0,0,-19,-5,0,-5,6,65904132⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r42 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,121,75,30,27,10772,3472,243536,3255,221030,29512,1488750,⟨893225,1154225,2180970,1975391,1792677,2409015⟩⟩
theorem sound42 : r42.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r42.by_tests (by decide +kernel)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨724650,0,-261000,-201414,-286064,390600,1005,-53382,53414401952⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-633602⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-992,0,9348360⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64118656⟩ v := by
  have hh := r42.omitted v hc h sound42 rfl
  unfold Conflict at hh
  rw [show r42.margin = ⟨724650,0,-261000,-201414,-286064,390600,1005,-53382,53414401952⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.floorRow = ⟨75,0,0,21,5,-1,7,-8,-633602⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.lossRow = ⟨0,0,0,-56,0,0,-992,0,9348360⟩ by
        decide +kernel,
      show r42.ceilingRow = ⟨-75,0,0,-21,-5,0,-7,8,64118656⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r34 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,130,17,26,26,48405,2484,144495,2301,128700,26091,231816,⟨618150,807651,1594049,1550559,1197756,1553764⟩⟩
theorem sound34 : r34.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r34.by_tests (by decide +kernel)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨211731,0,-189501,-142815,-211933,296829,8692,-38562,38130178046⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-962024⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,35285787⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67330640⟩ v := by
  have hh := r34.omitted v hc h sound34 rfl
  unfold Conflict at hh
  rw [show r34.margin = ⟨211731,0,-189501,-142815,-211933,296829,8692,-38562,38130178046⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.floorRow = ⟨17,0,0,23,-8,-1,2,-15,-962024⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.lossRow = ⟨0,0,0,-54,0,0,-783,0,35285787⟩ by
        decide +kernel,
      show r34.ceilingRow = ⟨-17,0,0,-23,8,0,-2,15,67330640⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem cover_ordinary {v : Profile} (hc : v.Condition) (hs : v.ordinary) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := ordinary_row v hs
  have hx := Row.bounded hc
  rcases miss8 hc h with h8 | h8 | h8 | h8
  · rcases miss14 hc h with h14 | h14 | h14 | h14
    · rcases miss6 hc h with h6 | h6 | h6 | h6
      · rcases miss23 hc h with h23 | h23 | h23 | h23
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 9141562864007260) (Row.mul hb.h3 400389569444424)) (Row.sum (Row.mul hb.h5 911359060005476) (Row.mul hb.h9 381686826640184))) (Row.sum (Row.sum (Row.mul ht 1014678041814301) (Row.mul h6 12084480127)) (Row.mul h23 23551169850))) (by decide +kernel)
        · rcases miss2 hc h with h2 | h2 | h2 | h2
          · rcases miss34 hc h with h34 | h34 | h34 | h34
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 272153074591147196416) (Row.mul hb.h5 37159511911270154240)) (Row.sum (Row.mul ht 45358845765191172096) (Row.mul h6 266747771178212))) (Row.sum (Row.mul h23 838548273847834240) (Row.mul h34 807245091423928))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 236489539535614312448) (Row.mul hb.h5 32846134322740416512)) (Row.sum (Row.mul ht 39414923255935713280) (Row.mul h6 268259143749654))) (Row.sum (Row.mul h2 939954339557302) (Row.mul h34 561538347248440512))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 161811772018606178304) (Row.mul hb.h5 58178507337686573056)) (Row.sum (Row.mul ht 26968628669767557120) (Row.mul h23 3629906012384932864))) (Row.sum (Row.mul h2 620732693926947) (Row.mul h34 70184793400895440))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h8 3294150834830) (Row.mul h23 707428774232345600)) (Row.mul h34 3651005807220486656)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6369022087923729) (Row.mul hb.h3 409870586589385)) (Row.sum (Row.mul hb.h5 832093001401414) (Row.mul ht 1061503681320621))) (Row.sum (Row.sum (Row.mul h8 25876509846) (Row.mul h6 5163591832)) (Row.mul h2 17616985114113))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 174633620672265) (Row.mul hb.h5 1474262738273296)) (Row.sum (Row.mul h8 2420773310) (Row.mul h6 11574492498))) (Row.mul h2 2105179850524)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 48600000000000210) (Row.mul hb.h3 2400000000000010)) (Row.sum (Row.mul hb.h5 900000000000000) (Row.mul hb.h6 6000000000000024))) (Row.sum (Row.sum (Row.mul hb.h7 12600000000000050) (Row.mul hb.h8 1800000000000007)) (Row.mul h2 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 124129024609967) (Row.mul hb.h5 957859740231644)) (Row.sum (Row.mul hb.h7 1) (Row.mul h8 1720678003))) (Row.sum (Row.mul h6 8227112618) (Row.mul h23 1213348867619))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45900000000000210) (Row.mul hb.h3 2600000000000010)) (Row.sum (Row.mul hb.h5 500000000000000) (Row.mul hb.h6 5600000000000025))) (Row.sum (Row.sum (Row.mul hb.h7 12300000000000046) (Row.mul hb.h8 1500000000000008)) (Row.mul h23 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5779747174306221) (Row.mul hb.h3 535945239811813)) (Row.sum (Row.mul hb.h5 832983124810650) (Row.mul ht 963291195717703))) (Row.sum (Row.sum (Row.mul h8 23318795108) (Row.mul h14 2251240748)) (Row.mul h6 30143411440241))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 4787452638847459) (Row.mul hb.h3 1083251528640201)) (Row.sum (Row.mul hb.h5 1020958718032214) (Row.mul hb.h7 1595817546282483))) (Row.sum (Row.sum (Row.mul h8 6699552968) (Row.mul h14 2521162885)) (Row.mul h6 483829088091))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58200000000000250) (Row.mul hb.h3 2300000000000011)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 6900000000000029))) (Row.sum (Row.sum (Row.mul hb.h7 14800000000000058) (Row.mul hb.h8 2300000000000011)) (Row.mul h6 100000000000000))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5240103763524493) (Row.mul hb.h3 482964268234265)) (Row.sum (Row.mul hb.h5 691071242770755) (Row.mul hb.h9 27507648210437))) (Row.sum (Row.sum (Row.mul ht 836673762973499) (Row.mul h8 21687070309)) (Row.mul h14 37384039359229))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11044065811147378) (Row.mul hb.h3 1469400258381574)) (Row.sum (Row.mul hb.h5 994242152428767) (Row.mul hb.h7 2245756063793498))) (Row.sum (Row.sum (Row.mul hb.h8 717799603294481) (Row.mul h8 20484719066)) (Row.mul h14 535381299106))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000260) (Row.mul hb.h3 2000000000000011)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 6000000000000028))) (Row.sum (Row.sum (Row.mul hb.h7 12800000000000058) (Row.mul hb.h8 2000000000000010)) (Row.mul h14 100000000000000))) (by decide +kernel)
  · rcases miss37 hc h with h37 | h37 | h37 | h37
    · rcases miss4 hc h with h4 | h4 | h4 | h4
      · rcases miss7 hc h with h7 | h7 | h7 | h7
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss10 hc h with h10 | h10 | h10 | h10
            · rcases miss3 hc h with h3 | h3 | h3 | h3
              · rcases miss40 hc h with h40 | h40 | h40 | h40
                · rcases miss41 hc h with h41 | h41 | h41 | h41
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 273615893061143527424) (Row.mul hb.h5 30175174449717460992)) (Row.sum (Row.mul ht 45602648843523923968) (Row.mul h8 659149785724339200))) (Row.sum (Row.mul h10 887915562324516) (Row.mul h41 304355885341805))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 266636175582203215872) (Row.mul hb.h5 29021323765257031680)) (Row.sum (Row.mul ht 44439362597033902080) (Row.mul h10 722581695798874))) (Row.sum (Row.mul h40 402655194480002) (Row.mul h41 1177645070310707200))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 117673739497031385088) (Row.mul hb.h5 44802142437861998592)) (Row.sum (Row.mul ht 19612289916171919360) (Row.mul h8 3580063497471501312))) (Row.sum (Row.sum (Row.mul h10 2181437316762) (Row.mul h40 336512401112826)) (Row.mul h41 51257337283016400))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 15878997973165182976) (Row.mul ht 2887320139061235712)) (Row.sum (Row.mul h8 1039248626804321152) (Row.mul h14 265089854717733))) (Row.mul h41 2961961730444876288)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 274014919191939776512) (Row.mul hb.h5 35290777882934206464)) (Row.sum (Row.mul ht 45669153198656626688) (Row.mul h10 864766252703447))) (Row.sum (Row.mul h3 359971646212318) (Row.mul h40 968977977446477312))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 216840) (Row.mul hb.h5 85755703148562087936)) (Row.sum (Row.mul h8 5919721937217352704) (Row.mul h3 37970667161959))) (Row.mul h40 393560208942143424)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul ht 2652950534242647552) (Row.mul h8 1113318860717013376)) (Row.sum (Row.mul h14 249722186687547) (Row.mul h40 3021277616333770240))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6320524764993189) (Row.mul hb.h3 534220367755503)) (Row.sum (Row.mul hb.h5 971317926472517) (Row.mul ht 1053420794165531))) (Row.sum (Row.sum (Row.mul h7 27334175605) (Row.mul h10 2473044399)) (Row.mul h3 21310365911072))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 52536180529978) (Row.mul hb.h5 464319499076010)) (Row.sum (Row.mul h8 34147664885584) (Row.mul h14 390411094))) (Row.sum (Row.mul h10 324804764) (Row.mul h3 1175212916805))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
            · rcases miss3 hc h with h3 | h3 | h3 | h3
              · rcases miss40 hc h with h40 | h40 | h40 | h40
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 230425824918930030592) (Row.mul hb.h5 40985084448739016704)) (Row.sum (Row.mul ht 38404304153155010560) (Row.mul h14 357257884570629))) (Row.sum (Row.mul h10 1393293534866853120) (Row.mul h40 566799192544569))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 217726279697222238208) (Row.mul hb.h5 39481841880846196736)) (Row.sum (Row.mul ht 36287713282870407168) (Row.mul h14 365004527135247))) (Row.sum (Row.mul h3 512899250513732) (Row.mul h40 1225766432608040192))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 262302602142146297856) (Row.mul h10 13627512564303546368)) (Row.sum (Row.mul h3 218526203305007) (Row.mul h40 815255590432647680))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 6068709074167677952) (Row.mul ht 3056020064143247872)) (Row.sum (Row.mul h8 652567826071770880) (Row.mul h14 368279430262671))) (Row.sum (Row.mul h10 1271714506500953344) (Row.mul h40 2940559976299327488))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6304554673254131) (Row.mul hb.h3 531086084942373)) (Row.sum (Row.mul hb.h5 1002200335764467) (Row.mul ht 1050759112209021))) (Row.sum (Row.sum (Row.mul h7 28847118122) (Row.mul h14 773150630)) (Row.mul h3 22161857791021))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 52267028914122) (Row.mul hb.h5 467269766647939)) (Row.sum (Row.mul h8 34271872884008) (Row.mul h7 213554291))) (Row.sum (Row.mul h14 479014173) (Row.mul h3 1174730880365))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 54232148908365) (Row.mul hb.h5 652829257989567)) (Row.sum (Row.mul hb.h7 2) (Row.mul h8 38917268368451))) (Row.sum (Row.mul h7 429493537) (Row.mul h10 491358119164))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 35100000000000164) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000019) (Row.mul hb.h7 9700000000000038))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h10 100000000000000))) (by decide +kernel)
          · rcases miss3 hc h with h3 | h3 | h3 | h3
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 231497426165775990784) (Row.mul hb.h5 30557708554397679616)) (Row.sum (Row.mul ht 38582904360962711552) (Row.mul h7 57256544533100))) (Row.sum (Row.mul h14 2387137820064916992) (Row.mul h40 654327230669590))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 235056157456785211392) (Row.mul hb.h5 36584966568714772480)) (Row.sum (Row.mul ht 39176026242797543424) (Row.mul h7 1092377210786362))) (Row.sum (Row.mul h14 149596607975247744) (Row.mul h40 738466961782558336))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 85755703148562120704) (Row.mul h8 5919721937217354752)) (Row.sum (Row.mul h3 37970667161959) (Row.mul h40 393560208942143680))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 55511) (Row.mul hb.h5 16156166214563532800)) (Row.sum (Row.mul h8 320057597478665472) (Row.mul h7 167563702211684))) (Row.sum (Row.mul h14 3302938797183651840) (Row.mul h40 3020545499767821312))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6214713362973446) (Row.mul hb.h3 539530112382493)) (Row.sum (Row.mul hb.h5 967279832524487) (Row.mul ht 1035785560495573))) (Row.sum (Row.sum (Row.mul h7 28881656719) (Row.mul h14 3955225205273)) (Row.mul h3 19524527862518))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 261385578044221) (Row.mul hb.h3 51940923437964)) (Row.sum (Row.mul hb.h5 437571247622147) (Row.mul hb.h8 43564263007369))) (Row.sum (Row.sum (Row.mul h8 34450556101185) (Row.mul h7 1101365720)) (Row.mul h3 1146778943964))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6927007705312282) (Row.mul hb.h3 1608825289788407)) (Row.sum (Row.mul hb.h5 1490587656324763) (Row.mul hb.h7 2309002568437427))) (Row.sum (Row.mul h7 12741152212) (Row.mul h14 741730532968))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000260) (Row.mul hb.h3 2000000000000011)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 6000000000000028))) (Row.sum (Row.sum (Row.mul hb.h7 12800000000000058) (Row.mul hb.h8 2000000000000010)) (Row.mul h14 100000000000000))) (by decide +kernel)
        · rcases miss5 hc h with h5 | h5 | h5 | h5
          · rcases miss11 hc h with h11 | h11 | h11 | h11
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 4470979554515371) (Row.mul hb.h3 444850323748672)) (Row.sum (Row.mul hb.h5 868772842223032) (Row.mul ht 745163259085895))) (Row.sum (Row.sum (Row.mul h4 3171775607) (Row.mul h7 46558383229212)) (Row.mul h11 15370412292))) (by decide +kernel)
            · rcases miss42 hc h with h42 | h42 | h42 | h42
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 210796076073009217536) (Row.mul hb.h5 75544489511651082240)) (Row.sum (Row.mul ht 35132679345501523968) (Row.mul h11 4571598931894588928))) (Row.mul h42 473135162804140)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 234936173947081785344) (Row.mul hb.h5 46888680631298121728)) (Row.sum (Row.mul ht 39156028991180283904) (Row.mul h4 467569958887822))) (Row.sum (Row.mul h5 503788921483610) (Row.mul h42 2354146487363142656))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 197314199721368649728) (Row.mul hb.h5 73465805709324886016)) (Row.sum (Row.mul ht 32885699953561436160) (Row.mul h5 707062511136458))) (Row.sum (Row.mul h11 4674894453377902592) (Row.mul h42 44146879908143792))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 20599869437760884736) (Row.mul h8 77045559554998640)) (Row.sum (Row.mul h7 4185559510303985152) (Row.mul h5 68747143364158))) (Row.mul h42 3064520588748005376)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 72899854452607) (Row.mul hb.h5 895058627813974)) (Row.sum (Row.mul h8 53748197774392) (Row.mul h5 437377258))) (Row.mul h11 1323579929181)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 34200000000000150) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000018) (Row.mul hb.h7 9400000000000034))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h11 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3515661901076897) (Row.mul hb.h3 316623643854208)) (Row.sum (Row.mul hb.h5 969381127080496) (Row.mul ht 585943650179483))) (Row.sum (Row.sum (Row.mul h37 5670715454) (Row.mul h4 6206894183)) (Row.mul h5 55766732450719))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 58208642137030) (Row.mul hb.h5 686148714874291)) (Row.sum (Row.mul h8 42062087156759) (Row.mul h37 238646078))) (Row.mul h5 839838695114)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38700000000000180) (Row.mul hb.h3 1800000000000007)) (Row.sum (Row.mul hb.h6 4800000000000020) (Row.mul hb.h7 9900000000000042))) (Row.sum (Row.mul hb.h8 1500000000000008) (Row.mul h5 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h1 9) (Row.mul hb.h3 75592255463963)) (Row.sum (Row.mul hb.h5 947442265040679) (Row.mul h8 54623642142624))) (Row.sum (Row.mul h37 309916099) (Row.mul h7 677591192921))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 54300000000000240) (Row.mul hb.h3 2100000000000011)) (Row.sum (Row.mul hb.h6 6700000000000028) (Row.mul hb.h7 13500000000000056))) (Row.sum (Row.mul hb.h8 2300000000000010) (Row.mul h7 100000000000000))) (by decide +kernel)
      · rcases miss3 hc h with h3 | h3 | h3 | h3
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss10 hc h with h10 | h10 | h10 | h10
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · rcases miss41 hc h with h41 | h41 | h41 | h41
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 273615893061143527424) (Row.mul hb.h5 30175174449717460992)) (Row.sum (Row.mul ht 45602648843523923968) (Row.mul h8 659149785724339200))) (Row.sum (Row.mul h10 887915562324516) (Row.mul h41 304355885341805))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 266636175582203215872) (Row.mul hb.h5 29021323765257031680)) (Row.sum (Row.mul ht 44439362597033902080) (Row.mul h10 722581695798874))) (Row.sum (Row.mul h40 402655194480002) (Row.mul h41 1177645070310707200))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 117673739497031385088) (Row.mul hb.h5 44802142437861998592)) (Row.sum (Row.mul ht 19612289916171919360) (Row.mul h8 3580063497471501312))) (Row.sum (Row.sum (Row.mul h10 2181437316762) (Row.mul h40 336512401112826)) (Row.mul h41 51257337283016400))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 15878997973165182976) (Row.mul ht 2887320139061235712)) (Row.sum (Row.mul h8 1039248626804321152) (Row.mul h14 265089854717733))) (Row.mul h41 2961961730444876288)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 274014919191939776512) (Row.mul hb.h5 35290777882934206464)) (Row.sum (Row.mul ht 45669153198656626688) (Row.mul h3 359971646212318))) (Row.sum (Row.mul h10 864766252703447) (Row.mul h40 968977977446477312))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 216840) (Row.mul hb.h5 85755703148562087936)) (Row.sum (Row.mul h8 5919721937217352704) (Row.mul h3 37970667161959))) (Row.mul h40 393560208942143424)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul ht 2658330598914309120) (Row.mul h8 1114562830394750976)) (Row.sum (Row.mul h4 685326299826166) (Row.mul h14 249184675551526))) (Row.mul h40 3021163782418422272)) (by decide +kernel)
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 230425824918930030592) (Row.mul hb.h5 40985084448739016704)) (Row.sum (Row.mul ht 38404304153155010560) (Row.mul h14 357257884570629))) (Row.sum (Row.mul h10 1393293534866853120) (Row.mul h40 566799192544569))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 217726279697222238208) (Row.mul hb.h5 39481841880846196736)) (Row.sum (Row.mul ht 36287713282870407168) (Row.mul h3 512899250513732))) (Row.sum (Row.mul h14 365004527135247) (Row.mul h40 1225766432608040192))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 262302602142146297856) (Row.mul h3 218526203305007)) (Row.sum (Row.mul h10 13627512564303546368) (Row.mul h40 815255590432647680))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 6068709074167669760) (Row.mul ht 3056020064143247360)) (Row.sum (Row.mul h8 652567826071771264) (Row.mul h14 368279430262672))) (Row.sum (Row.mul h10 1271714506500953088) (Row.mul h40 2940559976299327488))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 52908463572122) (Row.mul hb.h5 644913214106324)) (Row.sum (Row.mul h8 39378436628109) (Row.mul h3 252583741))) (Row.mul h10 489490333254)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 35100000000000164) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000019) (Row.mul hb.h7 9700000000000038))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h10 100000000000000))) (by decide +kernel)
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 230775288241421451264) (Row.mul hb.h5 30630080217190096896)) (Row.sum (Row.mul ht 38462548040236957696) (Row.mul h4 20594818022735004))) (Row.sum (Row.mul h14 2468363316829599232) (Row.mul h40 688350039745241))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 235056157456785211392) (Row.mul hb.h5 36584966568714772480)) (Row.sum (Row.mul ht 39176026242797543424) (Row.mul h14 149596607975247744))) (Row.sum (Row.mul h7 1092377210786362) (Row.mul h40 738466961782558336))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 85755703148562120704) (Row.mul h8 5919721937217354752)) (Row.sum (Row.mul h3 37970667161959) (Row.mul h40 393560208942143680))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 111022) (Row.mul hb.h5 16156166214563526656)) (Row.sum (Row.mul h8 320057597478665984) (Row.mul h14 3302938797183652352))) (Row.sum (Row.mul h7 167563702211683) (Row.mul h40 3020545499767821824))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 220722670014775001088) (Row.mul hb.h5 44336110592861601792)) (Row.sum (Row.mul ht 36787111669129175040) (Row.mul h4 613289502464500352))) (Row.sum (Row.mul h3 632951030521562) (Row.mul h7 2588822553451724800))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 99098222058996760576) (Row.mul h8 5729051836283744256)) (Row.sum (Row.mul h3 36747658544819) (Row.mul h7 71179100482443336))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h37 53210637369706) (Row.mul h14 3270531793415002624)) (Row.mul h7 3284651713572415488)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 881448452833904) (Row.mul hb.h3 249793776578988)) (Row.sum (Row.mul hb.h5 778417354922781) (Row.mul hb.h7 293816150944639))) (Row.sum (Row.sum (Row.mul h8 39007139920452) (Row.mul h3 1192509520)) (Row.mul h14 518315164566))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000260) (Row.mul hb.h3 2000000000000011)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 6000000000000028))) (Row.sum (Row.sum (Row.mul hb.h7 12800000000000058) (Row.mul hb.h8 2000000000000010)) (Row.mul h14 100000000000000))) (by decide +kernel)
        · rcases miss11 hc h with h11 | h11 | h11 | h11
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss14 hc h with h14 | h14 | h14 | h14
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 233913433928010629120) (Row.mul hb.h5 37183930376071561216)) (Row.sum (Row.mul ht 38985572321335115776) (Row.mul h3 822255738395663232))) (Row.sum (Row.mul h7 1070294225151960) (Row.mul h14 28685661093619))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 235056157456785178624) (Row.mul hb.h5 36584966568714788864)) (Row.sum (Row.mul ht 39176026242797527040) (Row.mul h3 738466961782560896))) (Row.sum (Row.mul h7 1092377210786361) (Row.mul h14 149596607975247296))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 178888741535931924480) (Row.mul h3 8394108464396370944)) (Row.sum (Row.mul h11 37859049541747) (Row.mul h14 87415565675272192))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h4 14641) (Row.mul hb.h5 5500304923007610880)) (Row.sum (Row.mul h4 100513186410290768) (Row.mul h3 1608210982564663040))) (Row.mul h14 3389528008391494656)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 4210876629298103) (Row.mul hb.h3 431564617506095)) (Row.sum (Row.mul hb.h5 790789285142238) (Row.mul ht 701812771549686))) (Row.sum (Row.sum (Row.mul h4 7152686944713) (Row.mul h11 16756954638)) (Row.mul h7 42631172452495))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 38583163622583) (Row.mul hb.h5 1239510559511681)) (Row.sum (Row.mul hb.h9 2) (Row.mul h3 56503692459707))) (Row.sum (Row.mul h11 254842560) (Row.mul h7 632878446034))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 54300000000000240) (Row.mul hb.h3 2100000000000011)) (Row.sum (Row.mul hb.h6 6700000000000028) (Row.mul hb.h7 13500000000000056))) (Row.sum (Row.mul hb.h8 2300000000000010) (Row.mul h7 100000000000000))) (by decide +kernel)
          · rcases miss5 hc h with h5 | h5 | h5 | h5
            · rcases miss42 hc h with h42 | h42 | h42 | h42
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 224349917642675748864) (Row.mul hb.h5 59204153715680550912)) (Row.sum (Row.mul ht 37391652940445949952) (Row.mul h4 1062963938702573952))) (Row.sum (Row.mul h11 2920771630537761792) (Row.mul h42 507205907979565))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 213788254364112650240) (Row.mul hb.h5 40748731532207104000)) (Row.sum (Row.mul ht 35631375727352094720) (Row.mul h4 1122700274432124928))) (Row.sum (Row.mul h5 756449103474651) (Row.mul h42 2145898397561045504))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 197314199721368649728) (Row.mul hb.h5 73465805709324886016)) (Row.sum (Row.mul ht 32885699953561436160) (Row.mul h11 4674894453377902592))) (Row.sum (Row.mul h5 707062511136458) (Row.mul h42 44146879908143792))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h4 100049) (Row.mul hb.h5 21433387704208482304)) (Row.sum (Row.mul h3 2926258176614357504) (Row.mul h11 290687898339182592))) (Row.mul h42 3061912529172640256)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 2540801007585538) (Row.mul hb.h3 240171242512792)) (Row.sum (Row.mul hb.h5 928301242882169) (Row.mul ht 423466834597589))) (Row.sum (Row.mul h37 6193101390) (Row.mul h5 65771225693807))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 30631340672821) (Row.mul hb.h5 928956738509728)) (Row.sum (Row.mul h37 125583574) (Row.mul h3 44268963295021))) (Row.mul h5 796103008363)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38700000000000180) (Row.mul hb.h3 1800000000000007)) (Row.sum (Row.mul hb.h6 4800000000000020) (Row.mul hb.h7 9900000000000042))) (Row.sum (Row.mul hb.h8 1500000000000008) (Row.mul h5 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h1 1) (Row.mul hb.h3 38627513998191)) (Row.sum (Row.mul hb.h5 1191432180992038) (Row.mul h37 158366599))) (Row.sum (Row.mul h3 55825176495819) (Row.mul h11 1237576563133))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 34200000000000150) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000018) (Row.mul hb.h7 9400000000000034))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h11 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 439724651898478) (Row.mul hb.h5 407616392127659)) (Row.sum (Row.mul hb.h6 52568818010264) (Row.mul hb.h8 73287441983079))) (Row.sum (Row.sum (Row.mul h8 36851690885404) (Row.mul h37 385409762)) (Row.mul h3 1116882200777))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1270254287403821) (Row.mul hb.h3 156120638675331)) (Row.sum (Row.mul hb.h5 448255470136010) (Row.mul hb.h6 156120638675331))) (Row.sum (Row.sum (Row.mul hb.h7 423418095801274) (Row.mul h8 22471910112360)) (Row.mul h4 2365464222354))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38100000000000130) (Row.mul hb.h3 1700000000000006)) (Row.sum (Row.mul hb.h6 5300000000000018) (Row.mul hb.h7 10300000000000032))) (Row.sum (Row.mul ht 1200000000000004) (Row.mul h4 100000000000000))) (by decide +kernel)
    · rcases miss5 hc h with h5 | h5 | h5 | h5
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3298912424246513) (Row.mul hb.h3 294938601566630)) (Row.sum (Row.mul hb.h5 641401403806270) (Row.mul ht 549818737374421))) (Row.sum (Row.sum (Row.mul h8 8320533861429) (Row.mul h37 50711849745386)) (Row.mul h5 11665785593))) (by decide +kernel)
      · rcases miss16 hc h with h16 | h16 | h16 | h16
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 2882557508909454) (Row.mul hb.h3 297364294850110)) (Row.sum (Row.mul hb.h5 643667079012390) (Row.mul hb.h12 314391413351))) (Row.sum (Row.sum (Row.mul ht 480426251484909) (Row.mul h37 64173856668134)) (Row.mul h16 6517966184))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3696221198156680) (Row.mul hb.h3 345069124423963)) (Row.sum (Row.mul hb.h5 80000000000000) (Row.mul hb.h9 402027649769585))) (Row.sum (Row.sum (Row.mul hb.h12 1213517665131) (Row.mul ht 80000000000000)) (Row.mul h16 80000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 15374591957226) (Row.mul hb.h5 300643934763992)) (Row.sum (Row.mul hb.h12 10416390215) (Row.mul h5 21374432721022))) (Row.mul h16 176849373391)) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 35400000000000132) (Row.mul hb.h3 1600000000000006)) (Row.sum (Row.mul hb.h6 4400000000000015) (Row.mul hb.h7 9000000000000030))) (Row.sum (Row.mul hb.h8 1400000000000005) (Row.mul h16 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 28391023893885) (Row.mul hb.h5 681770691378214)) (Row.sum (Row.mul hb.h6 28391023893887) (Row.mul h8 42586535840829))) (Row.mul h5 840374307259)) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38700000000000180) (Row.mul hb.h3 1800000000000007)) (Row.sum (Row.mul hb.h6 4800000000000020) (Row.mul hb.h7 9900000000000042))) (Row.sum (Row.mul hb.h8 1500000000000008) (Row.mul h5 100000000000000))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 495255427011568) (Row.mul hb.h5 171714545690888)) (Row.sum (Row.mul hb.h6 79032887040167) (Row.mul hb.h7 86052255297023))) (Row.sum (Row.sum (Row.mul hb.h8 39516443520083) (Row.mul h8 16248537631613)) (Row.mul h37 259976602106))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 79800000000000320) (Row.mul hb.h3 1700000000000017)) (Row.sum (Row.mul hb.h6 10500000000000032) (Row.mul hb.h7 18200000000000052))) (Row.sum (Row.sum (Row.mul hb.h8 3800000000000010) (Row.mul ht 400000000000000)) (Row.mul h37 100000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 21000000000000108) (Row.mul hb.h3 1916666666666671)) (Row.sum (Row.mul hb.h5 1666666666666667) (Row.mul hb.h6 2416666666666679))) (Row.sum (Row.sum (Row.mul hb.h7 6500000000000026) (Row.mul hb.h8 250000000000004)) (Row.mul h8 1736111111111))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 30300000000000180) (Row.mul hb.h3 2500000000000008)) (Row.sum (Row.mul hb.h5 700000000000000) (Row.mul hb.h6 3500000000000022))) (Row.sum (Row.sum (Row.mul hb.h7 9100000000000042) (Row.mul hb.h8 500000000000007)) (Row.mul h8 100000000000000))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundCover1 -/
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
theorem cover_balanced {v : Profile} (hc : v.Condition) (hs : v.balanced) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := balanced_row v hs
  have hx := Row.bounded hc
  rcases miss5 hc h with h5 | h5 | h5 | h5
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8884802472205905) (Row.mul hb.h5 1387546178840101)) (Row.sum (Row.mul hb.h6 217131157442743) (Row.mul hb.h12 846214659815))) (Row.sum (Row.mul ht 4442401236102956) (Row.mul h5 44509725375))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11116190476190414) (Row.mul hb.h5 800000000000000)) (Row.sum (Row.mul hb.h6 807619047619041) (Row.mul hb.h12 6984126984127))) (Row.sum (Row.mul ht 5558095238095219) (Row.mul h5 80000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 26803234501347724) (Row.mul hb.h5 2095238095238095)) (Row.sum (Row.mul hb.h6 2397124887690925) (Row.mul hb.h7 4643306379155443))) (Row.sum (Row.sum (Row.mul hb.h11 2095238095238098) (Row.mul ht 4341419586702610)) (Row.mul h5 1796945193172))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 20099999999999996) (Row.mul hb.h6 3299999999999999)) (Row.sum (Row.mul hb.h7 5100000000000011) (Row.mul hb.h11 299999999999998))) (Row.sum (Row.mul ht 2100000000000006) (Row.mul h5 100000000000000))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet5 -/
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
def r18 : Round := ⟨⟨104,26,73,0,23,21,7,23,7⟩,false,109,68,62,28,82255,2484,144495,2301,128700,22248,1063638,⟨550197,714465,1349859,1308381,1028224,1183400⟩⟩
theorem sound18 : r18.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r18.by_tests (by decide +kernel)
def r19 : Round := ⟨⟨110,26,75,0,24,23,10,24,24⟩,false,137,10,33,61,28418,2646,161910,2457,144846,28350,129189,⟨709626,923554,1752170,1735268,1411436,1999546⟩⟩
theorem sound19 : r19.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r19.by_tests (by decide +kernel)
def r20 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,112,29,23,48,74963,2538,150192,2353,133978,23073,377490,⟨563994,732825,1434079,1391409,1125775,1598097⟩⟩
theorem sound20 : r20.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r20.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss5 -/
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
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨449226,0,-164268,-126708,-186491,248508,3018,-31315,33320592179⟩ v ∨
    Row.Holds ⟨68,0,0,21,-14,-1,2,-14,-605874⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1701,0,150276231⟩ v ∨
    Row.Holds ⟨-68,0,0,-21,14,0,-2,14,66974490⟩ v := by
  have hh := r18.omitted v hc h sound18 rfl
  unfold Conflict at hh
  rw [show r18.margin = ⟨449226,0,-164268,-126708,-186491,248508,3018,-31315,33320592179⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.floorRow = ⟨68,0,0,21,-14,-1,2,-14,-605874⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.lossRow = ⟨0,0,0,-58,0,0,-1701,0,150276231⟩ by
        decide +kernel,
      show r18.ceilingRow = ⟨-68,0,0,-21,14,0,-2,14,66974490⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨154311,0,-213928,-159664,-235928,334152,11448,-44718,43153266830⟩ v ∨
    Row.Holds ⟨10,0,0,23,1,-1,1,-13,-1035566⟩ v ∨
    Row.Holds ⟨0,0,0,-124,0,0,-952,0,59900928⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,-1,0,-1,13,66617756⟩ v := by
  have hh := r19.omitted v hc h sound19 rfl
  unfold Conflict at hh
  rw [show r19.margin = ⟨154311,0,-213928,-159664,-235928,334152,11448,-44718,43153266830⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.floorRow = ⟨10,0,0,23,1,-1,1,-13,-1035566⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.lossRow = ⟨0,0,0,-124,0,0,-952,0,59900928⟩ by
        decide +kernel,
      show r19.ceilingRow = ⟨-10,0,0,-23,-1,0,-1,13,66617756⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨291627,0,-168831,-127905,-183615,261183,3476,-34315,34048451435⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-867721⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,88154136⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66974195⟩ v := by
  have hh := r20.omitted v hc h sound20 rfl
  unfold Conflict at hh
  rw [show r20.margin = ⟨291627,0,-168831,-127905,-183615,261183,3476,-34315,34048451435⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.floorRow = ⟨29,0,0,23,1,-1,2,-13,-867721⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.lossRow = ⟨0,0,0,-98,0,0,-696,0,88154136⟩ by
        decide +kernel,
      show r20.ceilingRow = ⟨-29,0,0,-23,-1,0,-2,13,66974195⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet7 -/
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
def r24 : Round := ⟨⟨112,27,82,2,27,25,9,27,27⟩,false,127,112,64,18,36552,2786,173908,2592,155997,27230,2478196,⟨717276,894880,1728297,1730492,1382917,1903986⟩⟩
theorem sound24 : r24.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r24.by_tests (by decide +kernel)
def r25 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,122,15,28,22,34047,2987,193140,2786,173908,27308,200952,⟨717292,932430,1739448,1747032,1409970,1850426⟩⟩
theorem sound25 : r25.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r25.by_tests (by decide +kernel)
def r26 : Round := ⟨⟨110,26,75,0,23,23,13,23,14⟩,false,127,65,33,18,45071,2646,161910,2457,144846,26460,1160289,⟨661626,859824,1606599,1615848,1396023,1600376⟩⟩
theorem sound26 : r26.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r26.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss7 -/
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
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨571564,0,-177604,-100402,-173494,272132,2195,-33645,34466268850⟩ v ∨
    Row.Holds ⟨112,0,0,27,0,-3,0,-14,-1097014⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-2015,0,45139250⟩ v ∨
    Row.Holds ⟨-112,0,0,-27,0,2,0,14,66417062⟩ v := by
  have hh := r24.omitted v hc h sound24 rfl
  unfold Conflict at hh
  rw [show r24.margin = ⟨571564,0,-177604,-100402,-173494,272132,2195,-33645,34466268850⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.floorRow = ⟨112,0,0,27,0,-3,0,-14,-1097014⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.lossRow = ⟨0,0,0,-38,0,0,-2015,0,45139250⟩ by
        decide +kernel,
      show r24.ceilingRow = ⟨-112,0,0,-27,0,2,0,14,66417062⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨208668,0,-215138,-159210,-239934,337106,7584,-45250,43342480124⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1107096⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,22708015⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65902860⟩ v := by
  have hh := r25.omitted v hc h sound25 rfl
  unfold Conflict at hh
  rw [show r25.margin = ⟨208668,0,-215138,-159210,-239934,337106,7584,-45250,43342480124⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.floorRow = ⟨15,0,0,24,-5,-1,0,-14,-1107096⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.lossRow = ⟨0,0,0,-46,0,0,-812,0,22708015⟩ by
        decide +kernel,
      show r25.ceilingRow = ⟨-15,0,0,-24,5,0,0,14,65902860⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559611,0,-198198,-147444,-222668,309582,9249,-44775,39956691410⟩ v ∨
    Row.Holds ⟨65,0,0,23,-9,-1,0,-10,-1034483⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-918,0,29114574⟩ v ∨
    Row.Holds ⟨-65,0,0,-23,9,0,0,10,66616673⟩ v := by
  have hh := r26.omitted v hc h sound26 rfl
  unfold Conflict at hh
  rw [show r26.margin = ⟨559611,0,-198198,-147444,-222668,309582,9249,-44775,39956691410⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.floorRow = ⟨65,0,0,23,-9,-1,0,-10,-1034483⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.lossRow = ⟨0,0,0,-38,0,0,-918,0,29114574⟩ by
        decide +kernel,
      show r26.ceilingRow = ⟨-65,0,0,-23,9,0,0,10,66616673⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet8 -/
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
def r27 : Round := ⟨⟨101,25,69,0,21,23,10,21,1⟩,false,133,39,65,18,53619,2327,131326,2150,116525,25691,618240,⟨592370,773870,1439459,1502613,1206358,1150905⟩⟩
theorem sound27 : r27.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r27.by_tests (by decide +kernel)
def r30 : Round := ⟨⟨108,26,73,0,21,25,9,21,19⟩,false,139,24,34,18,28024,2592,155997,2405,139360,28398,372420,⟨688167,898065,1637350,1765399,1353139,1827016⟩⟩
theorem sound30 : r30.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r30.by_tests (by decide +kernel)
def r31 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,88,127,37,34,73951,3472,243536,3255,221030,22351,2269324,⟨647774,831779,1577381,1572791,1319414,1725522⟩⟩
theorem sound31 : r31.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r31.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss8 -/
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
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨383709,0,-181500,-137850,-213494,283800,11772,-37728,36518095899⟩ v ∨
    Row.Holds ⟨39,0,0,23,-22,-1,-2,-13,-926304⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-1650,0,67235718⟩ v ∨
    Row.Holds ⟨-39,0,0,-23,22,0,2,13,67688133⟩ v := by
  have hh := r27.omitted v hc h sound27 rfl
  unfold Conflict at hh
  rw [show r27.margin = ⟨383709,0,-181500,-137850,-213494,283800,11772,-37728,36518095899⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.floorRow = ⟨39,0,0,23,-22,-1,-2,-13,-926304⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.lossRow = ⟨0,0,0,-38,0,0,-1650,0,67235718⟩ by
        decide +kernel,
      show r27.ceilingRow = ⟨-39,0,0,-23,22,0,2,13,67688133⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨309132,0,-209898,-157384,-232005,331890,14457,-42108,42153732695⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-16,-1129316⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-875,0,18634630⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,16,66973648⟩ v := by
  have hh := r30.omitted v hc h sound30 rfl
  unfold Conflict at hh
  rw [show r30.margin = ⟨309132,0,-209898,-157384,-232005,331890,14457,-42108,42153732695⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.floorRow = ⟨24,0,0,25,-6,-1,-4,-16,-1129316⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.lossRow = ⟨0,0,0,-38,0,0,-875,0,18634630⟩ by
        decide +kernel,
      show r30.ceilingRow = ⟨-24,0,0,-25,6,0,4,16,66973648⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨569253,0,-184005,-137535,-197433,283185,-4590,-37186,37077114619⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-990843⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,98352170⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64475897⟩ v := by
  have hh := r31.omitted v hc h sound31 rfl
  unfold Conflict at hh
  rw [show r31.margin = ⟨569253,0,-184005,-137535,-197433,283185,-4590,-37186,37077114619⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.floorRow = ⟨127,0,0,27,-2,-1,0,-13,-990843⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.lossRow = ⟨0,0,0,-70,0,0,-1178,0,98352170⟩ by
        decide +kernel,
      show r31.ceilingRow = ⟨-127,0,0,-27,2,0,0,13,64475897⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet9 -/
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
def r33 : Round := ⟨⟨117,28,80,0,20,25,11,20,25⟩,false,108,110,29,18,57646,3016,196533,2814,177072,24630,2130544,⟨655554,848796,1479627,1608300,1303124,1818730⟩⟩
theorem sound33 : r33.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r33.by_tests (by decide +kernel)
def r35 : Round := ⟨⟨92,23,63,0,21,21,6,21,21⟩,false,155,24,44,24,46212,1956,100648,1794,88297,26904,372180,⟨568930,746030,1431477,1446618,1077498,1641470⟩⟩
theorem sound35 : r35.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r35.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss9 -/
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
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨578756,0,-193242,-143754,-210430,301098,5523,-39644,38928717446⟩ v ∨
    Row.Holds ⟨110,0,0,25,0,-1,-5,-14,-1059592⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-720,0,32857080⟩ v ∨
    Row.Holds ⟨-110,0,0,-25,0,0,5,14,65724285⟩ v := by
  have hh := r33.omitted v hc h sound33 rfl
  unfold Conflict at hh
  rw [show r33.margin = ⟨578756,0,-193242,-143754,-210430,301098,5523,-39644,38928717446⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.floorRow = ⟨110,0,0,25,0,-1,-5,-14,-1059592⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.lossRow = ⟨0,0,0,-38,0,0,-720,0,32857080⟩ by
        decide +kernel,
      show r33.ceilingRow = ⟨-110,0,0,-25,0,0,5,14,65724285⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨273516,0,-177100,-135604,-194852,276276,15141,-34440,35651061630⟩ v ∨
    Row.Holds ⟨24,0,0,21,0,-1,0,-15,-816980⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-1125,0,51986250⟩ v ∨
    Row.Holds ⟨-24,0,0,-21,0,0,0,15,68758448⟩ v := by
  have hh := r35.omitted v hc h sound35 rfl
  unfold Conflict at hh
  rw [show r35.margin = ⟨273516,0,-177100,-135604,-194852,276276,15141,-34440,35651061630⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.floorRow = ⟨24,0,0,21,0,-1,0,-15,-816980⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.lossRow = ⟨0,0,0,-50,0,0,-1125,0,51986250⟩ by
        decide +kernel,
      show r35.ceilingRow = ⟨-24,0,0,-21,0,0,0,15,68758448⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
