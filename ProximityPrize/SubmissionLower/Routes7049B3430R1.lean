import ProximityPrize.SubmissionLower.Window7049B3430

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3430
namespace Route2
def v : Class4 := ((5,0,1,3),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,40,88,177⟩,6⟩,[⟨⟨168,228,73,73,34,77,155⟩,4⟩, ⟨⟨139,189,61,61,28,62,125⟩,2⟩],[⟨⟨194,264,85,85,40,88,177⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,39,63,191⟩,14⟩,[⟨⟨139,189,60,60,27,46,140⟩,7⟩, ⟨⟨113,154,49,49,23,37,113⟩,4⟩],[⟨⟨193,263,84,84,39,63,191⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨179,244,77,77,35,48,195⟩,19⟩,[⟨⟨137,187,57,57,26,38,155⟩,11⟩, ⟨⟨112,153,47,47,21,31,127⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨148,202,63,63,28,34,174⟩,18⟩,[⟨⟨116,158,49,49,22,27,139⟩,11⟩, ⟨⟨98,134,40,40,18,23,119⟩,7⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨181,248,74,74,28,39,239⟩,28⟩,[⟨⟨128,175,54,54,24,26,161⟩,17⟩, ⟨⟨96,131,40,40,18,19,119⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨111,152,46,46,20,21,153⟩,15⟩,[⟨⟨96,131,40,40,18,17,125⟩,11⟩, ⟨⟨88,120,37,37,17,15,111⟩,9⟩],[⟨⟨193,264,82,82,37,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨107,146,44,44,17,16,152⟩,17⟩,[⟨⟨95,130,39,39,17,15,143⟩,14⟩, ⟨⟨86,117,35,35,16,13,125⟩,11⟩],[],10⟩
def t8 : Pass := ⟨⟨⟨91,125,37,37,15,12,142⟩,15⟩,[⟨⟨87,119,36,36,15,11,131⟩,14⟩],[],13⟩
def t9 : Pass := ⟨⟨⟨79,108,31,31,13,9,139⟩,13⟩,[],[],16⟩
def t10 : Pass := ⟨⟨⟨70,96,28,28,12,6,118⟩,12⟩,[],[],19⟩
def t11 : Pass := ⟨⟨⟨62,85,25,25,10,5,119⟩,10⟩,[],[],22⟩
def t12 : Pass := ⟨⟨⟨68,93,27,27,12,5,137⟩,14⟩,[],[],25⟩
def t13 : Pass := ⟨⟨⟨67,92,26,26,11,5,155⟩,14⟩,[],[],40⟩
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
  (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c13 : Credit W b D 40 0 := .last (by decide +kernel)
private theorem c12 : Credit W b D 25 5582598120000000 := .hop (s := t13) (t := 0) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 22 6798478985000000 := .hop (s := t12) (t := 5582598120000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 19 8147682481000000 := .hop (s := t11) (t := 6798478985000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 16 9693799016000000 := .hop (s := t10) (t := 8147682481000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 13 11581303599000000 := .hop (s := t9) (t := 9693799016000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 14137489680000000 := .hop (s := t8) (t := 11581303599000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 16988566381000000 := .hop (s := t7) (t := 14137489680000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 21548610809000000 := .hop (s := t6) (t := 16988566381000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 26780744752000000 := .hop (s := t5) (t := 21548610809000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 36454597491000000 := .hop (s := t4) (t := 26780744752000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 49488652706000000 := .hop (s := t3) (t := 36454597491000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 67820838855000000 := .hop (s := t2) (t := 49488652706000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 106034046827000000 := .hop (s := t1) (t := 67820838855000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 106034046827000000 229395158472000000 := by decide +kernel
theorem boxes : Reserve W b D 1 229395158472000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 46)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 143)
      (Reserve.byW (x₀ := 68)
        (Reserve.free (by decide +kernel))
        (Reserve.byD (x₀ := 71)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 68)
        (Reserve.byD (x₀ := 215)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 57)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 251)
              (Reserve.byW (x₀ := 63)
                (Reserve.free (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 215)
          (Reserve.byD (x₀ := 179)
            (Reserve.byW (x₀ := 79)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 79)
              (Reserve.byW (x₀ := 74)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 197)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 85)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 79)
            (Reserve.byD (x₀ := 251)
              (Reserve.byW (x₀ := 74)
                (Reserve.byD (x₀ := 233)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 233)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 74)
                (Reserve.byW (x₀ := 71)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 269)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 269)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 251)
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 233)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 233)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 242)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 269)
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 269)
                  (Reserve.byD (x₀ := 260)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 40840000000000000 0 0 60 18 :=
  BillBox.done ⟨6,229395158472000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((9,0,1,4),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,40,88,177⟩,6⟩,[⟨⟨168,228,73,73,34,77,155⟩,4⟩, ⟨⟨139,189,61,61,28,62,125⟩,2⟩],[⟨⟨194,264,85,85,40,88,177⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,39,63,191⟩,14⟩,[⟨⟨139,189,60,60,27,46,140⟩,7⟩, ⟨⟨113,154,49,49,23,37,113⟩,4⟩],[⟨⟨193,263,84,84,39,63,191⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨179,244,77,77,35,48,195⟩,19⟩,[⟨⟨137,187,57,57,26,38,155⟩,11⟩, ⟨⟨112,153,47,47,21,31,127⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨148,202,63,63,28,34,174⟩,18⟩,[⟨⟨116,158,49,49,22,27,139⟩,11⟩, ⟨⟨98,134,40,40,18,23,119⟩,7⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨181,248,74,74,28,39,239⟩,28⟩,[⟨⟨128,175,54,54,24,26,161⟩,17⟩, ⟨⟨96,131,40,40,18,19,119⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨111,152,46,46,20,21,153⟩,15⟩,[⟨⟨96,131,40,40,18,17,125⟩,11⟩, ⟨⟨88,120,37,37,17,15,111⟩,9⟩],[⟨⟨193,264,82,82,37,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨107,146,44,44,17,16,152⟩,17⟩,[⟨⟨95,130,39,39,17,15,143⟩,14⟩, ⟨⟨86,117,35,35,16,13,125⟩,11⟩],[],10⟩
def t8 : Pass := ⟨⟨⟨91,125,37,37,15,12,142⟩,15⟩,[⟨⟨87,119,36,36,15,11,131⟩,14⟩],[],13⟩
def t9 : Pass := ⟨⟨⟨79,108,31,31,13,9,139⟩,13⟩,[],[],16⟩
def t10 : Pass := ⟨⟨⟨70,96,28,28,12,6,118⟩,12⟩,[],[],19⟩
def t11 : Pass := ⟨⟨⟨62,85,25,25,10,5,119⟩,10⟩,[],[],22⟩
def t12 : Pass := ⟨⟨⟨68,93,27,27,12,5,137⟩,14⟩,[],[],25⟩
def t13 : Pass := ⟨⟨⟨67,92,26,26,11,5,155⟩,14⟩,[],[],40⟩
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
  (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c13 : Credit W b D 40 0 := .last (by decide +kernel)
private theorem c12 : Credit W b D 25 5582598120000000 := .hop (s := t13) (t := 0) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 22 6798478985000000 := .hop (s := t12) (t := 5582598120000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 19 8147682481000000 := .hop (s := t11) (t := 6798478985000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 16 9693799016000000 := .hop (s := t10) (t := 8147682481000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 13 11581303599000000 := .hop (s := t9) (t := 9693799016000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 14137489680000000 := .hop (s := t8) (t := 11581303599000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 16988566381000000 := .hop (s := t7) (t := 14137489680000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 21548610809000000 := .hop (s := t6) (t := 16988566381000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 26780744752000000 := .hop (s := t5) (t := 21548610809000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 34212700180000000 := .hop (s := t4) (t := 26780744752000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 44569105356000000 := .hop (s := t3) (t := 34212700180000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 60530890365000000 := .hop (s := t2) (t := 44569105356000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 95649347384000000 := .hop (s := t1) (t := 60530890365000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 95649347384000000 205505158472000000 := by decide +kernel
theorem boxes : Reserve W b D 1 205505158472000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 139)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.byD (x₀ := 69)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 209)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 244)
              (Reserve.byW (x₀ := 62)
                (Reserve.free (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 62)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 209)
          (Reserve.byD (x₀ := 174)
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 78)
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 192)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 83)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 244)
              (Reserve.byW (x₀ := 73)
                (Reserve.byD (x₀ := 227)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 227)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 76)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 73)
                (Reserve.byW (x₀ := 70)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 262)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 262)
                  (Reserve.byW (x₀ := 76)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 76)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
            (Reserve.byD (x₀ := 244)
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 227)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 81)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 227)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 236)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 262)
                  (Reserve.byW (x₀ := 81)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 81)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 262)
                  (Reserve.byD (x₀ := 253)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 86)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 271)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 64730000000000000 0 0 60 18 :=
  BillBox.done ⟨6,205505158472000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank3430

end Koala7049
