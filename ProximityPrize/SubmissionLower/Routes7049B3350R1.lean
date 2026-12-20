import ProximityPrize.SubmissionLower.Window7049B3350

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3350
namespace Route2
def v : Class4 := ((5,0,1,3),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,40,88,177⟩,6⟩,[⟨⟨168,229,73,73,34,76,153⟩,4⟩, ⟨⟨140,191,61,61,28,63,127⟩,2⟩],[⟨⟨194,264,85,85,40,88,177⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨140,191,60,60,27,46,140⟩,7⟩, ⟨⟨115,157,49,49,22,38,116⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨185,252,80,80,35,52,211⟩,20⟩,[⟨⟨153,208,65,65,30,41,167⟩,14⟩, ⟨⟨112,152,48,48,22,29,119⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨117,160,49,49,23,28,144⟩,11⟩,[⟨⟨97,132,41,41,19,21,109⟩,7⟩, ⟨⟨87,119,36,36,17,20,104⟩,5⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨181,248,75,75,28,38,233⟩,28⟩,[⟨⟨129,176,54,54,24,27,167⟩,17⟩, ⟨⟨98,134,40,40,18,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨108,147,45,45,20,19,139⟩,14⟩,[⟨⟨97,133,40,40,19,18,132⟩,11⟩, ⟨⟨89,122,37,37,17,16,118⟩,9⟩],[⟨⟨193,264,82,82,37,35,251⟩,40⟩],7⟩
def t7 : Pass := ⟨⟨⟨120,164,50,50,22,20,167⟩,20⟩,[⟨⟨101,138,42,42,18,17,143⟩,14⟩, ⟨⟨90,123,38,38,17,15,127⟩,11⟩],[⟨⟨195,266,82,82,37,31,255⟩,45⟩],8⟩
def t8 : Pass := ⟨⟨⟨109,149,44,44,17,17,161⟩,17⟩,[⟨⟨95,130,40,40,17,14,134⟩,14⟩, ⟨⟨86,117,36,36,16,13,125⟩,11⟩],[],10⟩
def t9 : Pass := ⟨⟨⟨91,124,37,37,14,12,142⟩,14⟩,[],[],13⟩
def t10 : Pass := ⟨⟨⟨78,107,32,32,13,8,125⟩,13⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨69,94,28,28,11,6,118⟩,11⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨65,89,26,26,11,5,118⟩,11⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨62,85,25,25,11,5,137⟩,11⟩,[],[],25⟩
def t14 : Pass := ⟨⟨⟨63,86,25,25,11,5,155⟩,12⟩,[],[],38⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 38 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 25 5047039835000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 6309001672000000 := .hop (s := t13) (t := 5047039835000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 7705426392000000 := .hop (s := t12) (t := 6309001672000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 9335379118000000 := .hop (s := t11) (t := 7705426392000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 13 11301359936000000 := .hop (s := t10) (t := 9335379118000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 13985922596000000 := .hop (s := t9) (t := 11301359936000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 16918479762000000 := .hop (s := t8) (t := 13985922596000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 18968304332000000 := .hop (s := t7) (t := 16918479762000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 21437510945000000 := .hop (s := t6) (t := 18968304332000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 26787001473000000 := .hop (s := t5) (t := 21437510945000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 36543571336000000 := .hop (s := t4) (t := 26787001473000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 49486533065000000 := .hop (s := t3) (t := 36543571336000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 67803982014000000 := .hop (s := t2) (t := 49486533065000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 104875042934000000 := .hop (s := t1) (t := 67803982014000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 104875042934000000 229185180399000000 := by decide +kernel
theorem boxes : Reserve W b D 1 229185180399000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 46)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 142)
      (Reserve.byW (x₀ := 68)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 68)
        (Reserve.byD (x₀ := 214)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 57)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 250)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 214)
          (Reserve.byD (x₀ := 178)
            (Reserve.byW (x₀ := 79)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 79)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 196)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 85)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 79)
            (Reserve.byD (x₀ := 250)
              (Reserve.byW (x₀ := 74)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 232)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 74)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 268)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 250)
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 232)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 232)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 241)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 268)
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 268)
                  (Reserve.byD (x₀ := 259)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 40840000000000000 0 0 63 19 :=
  BillBox.done ⟨6,229185180399000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((9,0,1,4),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,40,88,177⟩,6⟩,[⟨⟨168,229,73,73,34,76,153⟩,4⟩, ⟨⟨140,191,61,61,28,63,127⟩,2⟩],[⟨⟨194,264,85,85,40,88,177⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨140,191,60,60,27,46,140⟩,7⟩, ⟨⟨115,157,49,49,22,38,116⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨185,252,80,80,35,52,211⟩,20⟩,[⟨⟨153,208,65,65,30,41,167⟩,14⟩, ⟨⟨112,152,48,48,22,29,119⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨117,160,49,49,23,28,144⟩,11⟩,[⟨⟨97,132,41,41,19,21,109⟩,7⟩, ⟨⟨87,119,36,36,17,20,104⟩,5⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨181,248,75,75,28,38,233⟩,28⟩,[⟨⟨129,176,54,54,24,27,167⟩,17⟩, ⟨⟨98,134,40,40,18,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨108,147,45,45,20,19,139⟩,14⟩,[⟨⟨97,133,40,40,19,18,132⟩,11⟩, ⟨⟨89,122,37,37,17,16,118⟩,9⟩],[⟨⟨193,264,82,82,37,35,251⟩,40⟩],7⟩
def t7 : Pass := ⟨⟨⟨120,164,50,50,22,20,167⟩,20⟩,[⟨⟨101,138,42,42,18,17,143⟩,14⟩, ⟨⟨90,123,38,38,17,15,127⟩,11⟩],[⟨⟨195,266,82,82,37,31,255⟩,45⟩],8⟩
def t8 : Pass := ⟨⟨⟨109,149,44,44,17,17,161⟩,17⟩,[⟨⟨95,130,40,40,17,14,134⟩,14⟩, ⟨⟨86,117,36,36,16,13,125⟩,11⟩],[],10⟩
def t9 : Pass := ⟨⟨⟨91,124,37,37,14,12,142⟩,14⟩,[],[],13⟩
def t10 : Pass := ⟨⟨⟨78,107,32,32,13,8,125⟩,13⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨69,94,28,28,11,6,118⟩,11⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨65,89,26,26,11,5,118⟩,11⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨62,85,25,25,11,5,137⟩,11⟩,[],[],25⟩
def t14 : Pass := ⟨⟨⟨63,86,25,25,11,5,155⟩,12⟩,[],[],38⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 38 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 25 5047039835000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 6309001672000000 := .hop (s := t13) (t := 5047039835000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 7705426392000000 := .hop (s := t12) (t := 6309001672000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 9335379118000000 := .hop (s := t11) (t := 7705426392000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 13 11301359936000000 := .hop (s := t10) (t := 9335379118000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 13985922596000000 := .hop (s := t9) (t := 11301359936000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 16918479762000000 := .hop (s := t8) (t := 13985922596000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 18968304332000000 := .hop (s := t7) (t := 16918479762000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 21437510945000000 := .hop (s := t6) (t := 18968304332000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 26787001473000000 := .hop (s := t5) (t := 21437510945000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 33907411061000000 := .hop (s := t4) (t := 26787001473000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 43883456845000000 := .hop (s := t3) (t := 33907411061000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 59769108748000000 := .hop (s := t2) (t := 43883456845000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 93261215643000000 := .hop (s := t1) (t := 59769108748000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 93261215643000000 205295180399000000 := by decide +kernel
theorem boxes : Reserve W b D 1 205295180399000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 138)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 208)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 243)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 208)
          (Reserve.byD (x₀ := 173)
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 78)
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 191)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 243)
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 226)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 73)
                (Reserve.byW (x₀ := 70)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 260)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 243)
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 226)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 226)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 260)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 260)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 64730000000000000 0 0 63 19 :=
  BillBox.done ⟨6,205295180399000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank3350

end Koala7049
