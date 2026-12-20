import ProximityPrize.SubmissionLower.Window7049B3201

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3201
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,39,89,179⟩,6⟩,[⟨⟨170,232,73,73,34,79,159⟩,4⟩, ⟨⟨141,192,62,62,29,62,125⟩,2⟩],[⟨⟨194,264,85,85,39,89,179⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨140,191,61,61,28,45,137⟩,7⟩, ⟨⟨116,158,50,50,23,36,110⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨195,266,84,84,38,53,215⟩,22⟩,[⟨⟨155,211,65,65,30,42,171⟩,14⟩, ⟨⟨114,155,48,48,22,31,127⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨127,173,54,54,24,30,154⟩,13⟩,[⟨⟨108,147,46,46,21,25,129⟩,9⟩, ⟨⟨98,134,42,42,19,22,114⟩,7⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨185,253,77,77,30,39,239⟩,30⟩,[⟨⟨129,176,55,55,25,26,161⟩,17⟩, ⟨⟨98,134,41,41,18,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨113,154,47,47,21,20,146⟩,15⟩,[⟨⟨98,134,41,41,18,18,132⟩,11⟩, ⟨⟨90,123,38,38,17,16,118⟩,9⟩],[⟨⟨194,265,82,82,36,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨112,153,46,46,18,17,161⟩,18⟩,[⟨⟨97,133,40,40,18,15,143⟩,14⟩, ⟨⟨88,120,36,36,16,13,125⟩,11⟩],[],9⟩
def t8 : Pass := ⟨⟨⟨103,141,42,42,17,15,159⟩,17⟩,[⟨⟨93,127,38,38,17,13,139⟩,14⟩, ⟨⟨83,113,35,35,16,11,119⟩,11⟩],[],10⟩
def t9 : Pass := ⟨⟨⟨95,130,40,40,16,12,142⟩,16⟩,[⟨⟨89,121,37,37,16,12,142⟩,14⟩],[],13⟩
def t10 : Pass := ⟨⟨⟨83,114,33,33,14,9,139⟩,14⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨73,100,29,29,12,7,135⟩,12⟩,[⟨⟨70,96,28,28,12,6,118⟩,11⟩],[],19⟩
def t12 : Pass := ⟨⟨⟨67,91,27,27,11,5,119⟩,11⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨70,96,28,28,12,5,137⟩,14⟩,[],[],25⟩
def t14 : Pass := ⟨⟨⟨68,93,27,27,12,5,155⟩,14⟩,[],[],38⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 38 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 25 5331294007000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 6674209428000000 := .hop (s := t13) (t := 5331294007000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 8188458204000000 := .hop (s := t12) (t := 6674209428000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 9906164834000000 := .hop (s := t11) (t := 8188458204000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 13 11993835177000000 := .hop (s := t10) (t := 9906164834000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 15031044702000000 := .hop (s := t9) (t := 11993835177000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 16359618786000000 := .hop (s := t8) (t := 15031044702000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 17971309950000000 := .hop (s := t7) (t := 16359618786000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 22698767256000000 := .hop (s := t6) (t := 17971309950000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 28392457483000000 := .hop (s := t5) (t := 22698767256000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 38414902962000000 := .hop (s := t4) (t := 28392457483000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 51830019657000000 := .hop (s := t3) (t := 38414902962000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 72874579451000000 := .hop (s := t2) (t := 51830019657000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 117280751938000000 := .hop (s := t1) (t := 72874579451000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 117280751938000000 269783237397000000 := by decide +kernel
theorem boxes : Reserve W b D 1 269783237397000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 49)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 148)
      (Reserve.byW (x₀ := 73)
        (Reserve.free (by decide +kernel))
        (Reserve.byD (x₀ := 74)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 73)
        (Reserve.byD (x₀ := 222)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 61)
            (Reserve.free (by decide +kernel))
            (Reserve.byW (x₀ := 67)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 259)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 222)
          (Reserve.byD (x₀ := 185)
            (Reserve.byW (x₀ := 85)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 85)
              (Reserve.byW (x₀ := 79)
                (Reserve.free (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 204)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 85)
            (Reserve.byD (x₀ := 259)
              (Reserve.byW (x₀ := 79)
                (Reserve.byD (x₀ := 241)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 241)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 79)
                (Reserve.byD (x₀ := 278)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 278)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 259)
              (Reserve.byW (x₀ := 91)
                (Reserve.byD (x₀ := 241)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 241)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 91)
                (Reserve.byD (x₀ := 278)
                  (Reserve.byW (x₀ := 88)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 278)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 0 0 0 65 20 :=
  BillBox.done ⟨6,269783237397000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((2,0,1,2),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,39,89,179⟩,6⟩,[⟨⟨170,232,73,73,34,79,159⟩,4⟩, ⟨⟨141,192,62,62,29,62,125⟩,2⟩],[⟨⟨194,264,85,85,39,89,179⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨140,191,61,61,28,45,137⟩,7⟩, ⟨⟨116,158,50,50,23,36,110⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨195,266,84,84,38,53,215⟩,22⟩,[⟨⟨155,211,65,65,30,42,171⟩,14⟩, ⟨⟨114,155,48,48,22,31,127⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨127,173,54,54,24,30,154⟩,13⟩,[⟨⟨108,147,46,46,21,25,129⟩,9⟩, ⟨⟨98,134,42,42,19,22,114⟩,7⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨185,253,77,77,30,39,239⟩,30⟩,[⟨⟨129,176,55,55,25,26,161⟩,17⟩, ⟨⟨98,134,41,41,18,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨113,154,47,47,21,20,146⟩,15⟩,[⟨⟨98,134,41,41,18,18,132⟩,11⟩, ⟨⟨90,123,38,38,17,16,118⟩,9⟩],[⟨⟨194,265,82,82,36,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨112,153,46,46,18,17,161⟩,18⟩,[⟨⟨97,133,40,40,18,15,143⟩,14⟩, ⟨⟨88,120,36,36,16,13,125⟩,11⟩],[],9⟩
def t8 : Pass := ⟨⟨⟨103,141,42,42,17,15,159⟩,17⟩,[⟨⟨93,127,38,38,17,13,139⟩,14⟩, ⟨⟨83,113,35,35,16,11,119⟩,11⟩],[],10⟩
def t9 : Pass := ⟨⟨⟨95,130,40,40,16,12,142⟩,16⟩,[⟨⟨89,121,37,37,16,12,142⟩,14⟩],[],13⟩
def t10 : Pass := ⟨⟨⟨83,114,33,33,14,9,139⟩,14⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨73,100,29,29,12,7,135⟩,12⟩,[⟨⟨70,96,28,28,12,6,118⟩,11⟩],[],19⟩
def t12 : Pass := ⟨⟨⟨67,91,27,27,11,5,119⟩,11⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨70,96,28,28,12,5,137⟩,14⟩,[],[],25⟩
def t14 : Pass := ⟨⟨⟨68,93,27,27,12,5,155⟩,14⟩,[],[],38⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 38 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 25 5331294007000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 6674209428000000 := .hop (s := t13) (t := 5331294007000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 8188458204000000 := .hop (s := t12) (t := 6674209428000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 9906164834000000 := .hop (s := t11) (t := 8188458204000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 13 11993835177000000 := .hop (s := t10) (t := 9906164834000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 15031044702000000 := .hop (s := t9) (t := 11993835177000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 16359618786000000 := .hop (s := t8) (t := 15031044702000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 17971309950000000 := .hop (s := t7) (t := 16359618786000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 22698767256000000 := .hop (s := t6) (t := 17971309950000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 28392457483000000 := .hop (s := t5) (t := 22698767256000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 38406770061000000 := .hop (s := t4) (t := 28392457483000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 51821886756000000 := .hop (s := t3) (t := 38406770061000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 71442026946000000 := .hop (s := t2) (t := 51821886756000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 111240530242000000 := .hop (s := t1) (t := 71442026946000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 111240530242000000 244673237397000000 := by decide +kernel
theorem boxes : Reserve W b D 1 244673237397000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 47)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 146)
      (Reserve.byW (x₀ := 70)
        (Reserve.free (by decide +kernel))
        (Reserve.byD (x₀ := 73)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 70)
        (Reserve.byD (x₀ := 219)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 59)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 256)
              (Reserve.byW (x₀ := 65)
                (Reserve.free (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 65)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 219)
          (Reserve.byD (x₀ := 183)
            (Reserve.byW (x₀ := 81)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 81)
              (Reserve.byW (x₀ := 76)
                (Reserve.free (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 201)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 87)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 81)
            (Reserve.byD (x₀ := 256)
              (Reserve.byW (x₀ := 76)
                (Reserve.byD (x₀ := 238)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 238)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 76)
                (Reserve.byW (x₀ := 73)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 274)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 274)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 256)
              (Reserve.byW (x₀ := 87)
                (Reserve.byD (x₀ := 238)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 238)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 87)
                (Reserve.byD (x₀ := 274)
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 274)
                  (Reserve.byD (x₀ := 265)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 25110000000000000 0 0 65 20 :=
  BillBox.done ⟨6,244673237397000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank3201

end Koala7049
