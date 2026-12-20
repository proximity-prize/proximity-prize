import ProximityPrize.SubmissionLower.Window7049B3101

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3101
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,39,88,177⟩,6⟩,[⟨⟨168,229,74,74,35,76,153⟩,4⟩, ⟨⟨143,194,62,62,29,64,129⟩,2⟩],[⟨⟨194,264,85,85,39,88,177⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨141,192,61,61,28,46,140⟩,7⟩, ⟨⟨118,161,50,50,23,39,119⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨195,266,84,84,38,53,215⟩,22⟩,[⟨⟨153,209,66,66,30,41,167⟩,14⟩, ⟨⟨114,155,49,49,22,30,123⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨120,164,50,50,22,28,144⟩,11⟩,[⟨⟨100,136,42,42,19,22,114⟩,7⟩, ⟨⟨89,121,38,38,17,20,104⟩,5⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨188,257,77,77,30,40,245⟩,30⟩,[⟨⟨131,179,55,55,24,27,167⟩,17⟩, ⟨⟨98,134,42,42,19,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨115,157,47,47,21,22,160⟩,15⟩,[⟨⟨100,137,41,41,19,19,139⟩,11⟩, ⟨⟨92,126,38,38,17,17,125⟩,9⟩],[⟨⟨194,265,82,82,36,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨116,159,47,47,19,18,170⟩,19⟩,[⟨⟨97,132,41,41,19,15,143⟩,14⟩, ⟨⟨88,120,37,37,17,13,125⟩,11⟩],[],9⟩
def t8 : Pass := ⟨⟨⟨104,142,43,43,17,15,159⟩,17⟩,[⟨⟨93,127,39,39,17,13,139⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨86,118,35,35,14,10,142⟩,14⟩,[],[],14⟩
def t10 : Pass := ⟨⟨⟨80,109,32,32,13,8,134⟩,13⟩,[],[],17⟩
def t11 : Pass := ⟨⟨⟨74,101,30,30,13,6,124⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨67,91,27,27,11,5,125⟩,11⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨70,96,28,28,13,5,143⟩,14⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨70,96,28,28,13,5,161⟩,15⟩,[⟨⟨67,92,28,28,13,5,161⟩,14⟩],[],39⟩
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
  (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c14 : Credit W b D 39 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 5491961731000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 6856541949000000 := .hop (s := t13) (t := 5491961731000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 8375656923000000 := .hop (s := t12) (t := 6856541949000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 17 10087022101000000 := .hop (s := t11) (t := 8375656923000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 14 12111345817000000 := .hop (s := t10) (t := 10087022101000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 13687370077000000 := .hop (s := t9) (t := 12111345817000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 17493532183000000 := .hop (s := t8) (t := 13687370077000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 19216143707000000 := .hop (s := t7) (t := 17493532183000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 24007048725000000 := .hop (s := t6) (t := 19216143707000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 29713362936000000 := .hop (s := t5) (t := 24007048725000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 39694677258000000 := .hop (s := t4) (t := 29713362936000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 53258979520000000 := .hop (s := t3) (t := 39694677258000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 74280762124000000 := .hop (s := t2) (t := 53258979520000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 114000239357000000 := .hop (s := t1) (t := 74280762124000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 114000239357000000 269718291233000000 := by decide +kernel
theorem boxes : Reserve W b D 1 269718291233000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 48)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 147)
      (Reserve.byW (x₀ := 72)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 72)
        (Reserve.byD (x₀ := 221)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 60)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 66)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 221)
          (Reserve.byD (x₀ := 184)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 84)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 84)
            (Reserve.byD (x₀ := 258)
              (Reserve.byW (x₀ := 78)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 78)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 276)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 258)
              (Reserve.byW (x₀ := 90)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 90)
                (Reserve.byD (x₀ := 276)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 276)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 0 0 0 67 20 :=
  BillBox.done ⟨6,269718291233000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((2,0,1,2),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,39,88,177⟩,6⟩,[⟨⟨168,229,74,74,35,76,153⟩,4⟩, ⟨⟨143,194,62,62,29,64,129⟩,2⟩],[⟨⟨194,264,85,85,39,88,177⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨141,192,61,61,28,46,140⟩,7⟩, ⟨⟨118,161,50,50,23,39,119⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨195,266,84,84,38,53,215⟩,22⟩,[⟨⟨153,209,66,66,30,41,167⟩,14⟩, ⟨⟨114,155,49,49,22,30,123⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨120,164,50,50,22,28,144⟩,11⟩,[⟨⟨100,136,42,42,19,22,114⟩,7⟩, ⟨⟨89,121,38,38,17,20,104⟩,5⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨188,257,77,77,30,40,245⟩,30⟩,[⟨⟨131,179,55,55,24,27,167⟩,17⟩, ⟨⟨98,134,42,42,19,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨115,157,47,47,21,22,160⟩,15⟩,[⟨⟨100,137,41,41,19,19,139⟩,11⟩, ⟨⟨92,126,38,38,17,17,125⟩,9⟩],[⟨⟨194,265,82,82,36,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨116,159,47,47,19,18,170⟩,19⟩,[⟨⟨97,132,41,41,19,15,143⟩,14⟩, ⟨⟨88,120,37,37,17,13,125⟩,11⟩],[],9⟩
def t8 : Pass := ⟨⟨⟨104,142,43,43,17,15,159⟩,17⟩,[⟨⟨93,127,39,39,17,13,139⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨86,118,35,35,14,10,142⟩,14⟩,[],[],14⟩
def t10 : Pass := ⟨⟨⟨80,109,32,32,13,8,134⟩,13⟩,[],[],17⟩
def t11 : Pass := ⟨⟨⟨74,101,30,30,13,6,124⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨67,91,27,27,11,5,125⟩,11⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨70,96,28,28,13,5,143⟩,14⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨70,96,28,28,13,5,161⟩,15⟩,[⟨⟨67,92,28,28,13,5,161⟩,14⟩],[],39⟩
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
  (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c14 : Credit W b D 39 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 5491961731000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 6856541949000000 := .hop (s := t13) (t := 5491961731000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 8375656923000000 := .hop (s := t12) (t := 6856541949000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 17 10087022101000000 := .hop (s := t11) (t := 8375656923000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 14 12111345817000000 := .hop (s := t10) (t := 10087022101000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 13687370077000000 := .hop (s := t9) (t := 12111345817000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 17493532183000000 := .hop (s := t8) (t := 13687370077000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 19216143707000000 := .hop (s := t7) (t := 17493532183000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 24007048725000000 := .hop (s := t6) (t := 19216143707000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 29713362936000000 := .hop (s := t5) (t := 24007048725000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 39688527561000000 := .hop (s := t4) (t := 29713362936000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 53252829823000000 := .hop (s := t3) (t := 39688527561000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 72684207818000000 := .hop (s := t2) (t := 53252829823000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 110635618986000000 := .hop (s := t1) (t := 72684207818000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 110635618986000000 244608291233000000 := by decide +kernel
theorem boxes : Reserve W b D 1 244608291233000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 46)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 145)
      (Reserve.byW (x₀ := 69)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 69)
        (Reserve.byD (x₀ := 218)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 58)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 254)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 218)
          (Reserve.byD (x₀ := 182)
            (Reserve.byW (x₀ := 80)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 80)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 200)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 80)
            (Reserve.byD (x₀ := 254)
              (Reserve.byW (x₀ := 75)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 75)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 272)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 254)
              (Reserve.byW (x₀ := 86)
                (Reserve.byD (x₀ := 236)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 236)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 86)
                (Reserve.byD (x₀ := 272)
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 272)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 25110000000000000 0 0 67 20 :=
  BillBox.done ⟨6,244608291233000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank3101

end Koala7049
