import ProximityPrize.SubmissionLower.Window7049B2901

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank2901
namespace Route2
def v : Class4 := ((5,0,1,3),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨170,231,74,74,35,77,155⟩,4⟩,[⟨⟨157,213,69,69,33,71,143⟩,3⟩, ⟨⟨144,196,63,63,29,65,131⟩,2⟩],[⟨⟨170,232,74,74,34,77,155⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨172,234,75,75,34,55,167⟩,11⟩,[⟨⟨143,194,62,62,29,46,140⟩,7⟩, ⟨⟨120,164,51,51,24,40,122⟩,4⟩],[⟨⟨172,234,75,75,34,55,167⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨170,232,73,73,34,48,195⟩,17⟩,[⟨⟨127,173,55,55,26,34,139⟩,9⟩, ⟨⟨106,145,44,44,20,29,119⟩,5⟩],[⟨⟨170,232,73,73,34,48,195⟩,17⟩],4⟩
def t4 : Pass := ⟨⟨⟨172,234,73,73,34,41,209⟩,23⟩,[⟨⟨134,183,57,57,26,30,154⟩,14⟩, ⟨⟨102,139,43,43,19,24,124⟩,7⟩],[⟨⟨172,234,73,73,34,41,209⟩,23⟩],5⟩
def t5 : Pass := ⟨⟨⟨170,232,73,73,33,35,215⟩,28⟩,[⟨⟨132,180,56,56,25,26,161⟩,17⟩, ⟨⟨101,137,43,43,20,20,125⟩,9⟩],[⟨⟨170,232,73,73,33,35,215⟩,28⟩],6⟩
def t6 : Pass := ⟨⟨⟨115,157,49,49,21,21,153⟩,15⟩,[⟨⟨103,141,42,42,19,19,139⟩,11⟩, ⟨⟨95,130,39,39,17,18,132⟩,9⟩],[⟨⟨172,234,74,74,33,30,216⟩,33⟩],8⟩
def t7 : Pass := ⟨⟨⟨109,149,45,45,20,17,161⟩,17⟩,[⟨⟨99,135,42,42,19,15,143⟩,14⟩, ⟨⟨90,123,38,38,17,14,134⟩,11⟩],[⟨⟨170,232,72,72,32,27,251⟩,40⟩],10⟩
def t8 : Pass := ⟨⟨⟨102,139,42,42,17,13,153⟩,17⟩,[⟨⟨92,126,38,38,17,12,142⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨91,124,37,37,15,10,142⟩,15⟩,[],[],14⟩
def t10 : Pass := ⟨⟨⟨85,116,35,35,15,8,134⟩,15⟩,[⟨⟨82,112,34,34,15,8,134⟩,14⟩],[],17⟩
def t11 : Pass := ⟨⟨⟨76,104,31,31,13,7,143⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨77,105,31,31,14,6,146⟩,15⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨74,101,30,30,13,5,143⟩,15⟩,[⟨⟨72,99,29,29,13,5,143⟩,14⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨73,100,30,30,13,5,161⟩,16⟩,[],[],41⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe4, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe7, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe10, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 41 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 6688725019000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 8137356391000000 := .hop (s := t13) (t := 6688725019000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 9739240919000000 := .hop (s := t12) (t := 8137356391000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 17 11546137979000000 := .hop (s := t11) (t := 9739240919000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 14 13699386185000000 := .hop (s := t10) (t := 11546137979000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 15384468840000000 := .hop (s := t9) (t := 13699386185000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 17789274004000000 := .hop (s := t8) (t := 15384468840000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 21053663401000000 := .hop (s := t7) (t := 17789274004000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 25496910609000000 := .hop (s := t6) (t := 21053663401000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 34296712968000000 := .hop (s := t5) (t := 25496910609000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 44717477639000000 := .hop (s := t4) (t := 34296712968000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 57859167226000000 := .hop (s := t3) (t := 44717477639000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 76451794334000000 := .hop (s := t2) (t := 57859167226000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 118148770883000000 := .hop (s := t1) (t := 76451794334000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 118148770883000000 233755668248000000 := by decide +kernel
theorem boxes : Reserve W b D 1 233755668248000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 140)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 211)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 246)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 211)
          (Reserve.byD (x₀ := 176)
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 246)
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 264)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 246)
              (Reserve.byW (x₀ := 83)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 229)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 264)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 264)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 35780000000000000 0 0 68 21 :=
  BillBox.done ⟨6,233755668248000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((9,0,1,3),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨170,231,74,74,35,77,155⟩,4⟩,[⟨⟨157,213,69,69,33,71,143⟩,3⟩, ⟨⟨144,196,63,63,29,65,131⟩,2⟩],[⟨⟨170,232,74,74,34,77,155⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨172,234,75,75,34,55,167⟩,11⟩,[⟨⟨143,194,62,62,29,46,140⟩,7⟩, ⟨⟨120,164,51,51,24,40,122⟩,4⟩],[⟨⟨172,234,75,75,34,55,167⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨170,232,73,73,34,48,195⟩,17⟩,[⟨⟨127,173,55,55,26,34,139⟩,9⟩, ⟨⟨106,145,44,44,20,29,119⟩,5⟩],[⟨⟨170,232,73,73,34,48,195⟩,17⟩],4⟩
def t4 : Pass := ⟨⟨⟨172,234,73,73,34,41,209⟩,23⟩,[⟨⟨134,183,57,57,26,30,154⟩,14⟩, ⟨⟨102,139,43,43,19,24,124⟩,7⟩],[⟨⟨172,234,73,73,34,41,209⟩,23⟩],5⟩
def t5 : Pass := ⟨⟨⟨170,232,73,73,33,35,215⟩,28⟩,[⟨⟨132,180,56,56,25,26,161⟩,17⟩, ⟨⟨101,137,43,43,20,20,125⟩,9⟩],[⟨⟨170,232,73,73,33,35,215⟩,28⟩],6⟩
def t6 : Pass := ⟨⟨⟨115,157,49,49,21,21,153⟩,15⟩,[⟨⟨103,141,42,42,19,19,139⟩,11⟩, ⟨⟨95,130,39,39,17,18,132⟩,9⟩],[⟨⟨172,234,74,74,33,30,216⟩,33⟩],8⟩
def t7 : Pass := ⟨⟨⟨109,149,45,45,20,17,161⟩,17⟩,[⟨⟨99,135,42,42,19,15,143⟩,14⟩, ⟨⟨90,123,38,38,17,14,134⟩,11⟩],[⟨⟨170,232,72,72,32,27,251⟩,40⟩],10⟩
def t8 : Pass := ⟨⟨⟨102,139,42,42,17,13,153⟩,17⟩,[⟨⟨92,126,38,38,17,12,142⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨91,124,37,37,15,10,142⟩,15⟩,[],[],14⟩
def t10 : Pass := ⟨⟨⟨85,116,35,35,15,8,134⟩,15⟩,[⟨⟨82,112,34,34,15,8,134⟩,14⟩],[],17⟩
def t11 : Pass := ⟨⟨⟨76,104,31,31,13,7,143⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨77,105,31,31,14,6,146⟩,15⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨74,101,30,30,13,5,143⟩,15⟩,[⟨⟨72,99,29,29,13,5,143⟩,14⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨73,100,30,30,13,5,161⟩,16⟩,[],[],41⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe4, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe7, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe10, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 41 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 6688725019000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 8137356391000000 := .hop (s := t13) (t := 6688725019000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 9739240919000000 := .hop (s := t12) (t := 8137356391000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 17 11546137979000000 := .hop (s := t11) (t := 9739240919000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 14 13699386185000000 := .hop (s := t10) (t := 11546137979000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 15384468840000000 := .hop (s := t9) (t := 13699386185000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 17789274004000000 := .hop (s := t8) (t := 15384468840000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 21053663401000000 := .hop (s := t7) (t := 17789274004000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 25496910609000000 := .hop (s := t6) (t := 21053663401000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 34123407840000000 := .hop (s := t5) (t := 25496910609000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 44200792476000000 := .hop (s := t4) (t := 34123407840000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 56661815847000000 := .hop (s := t3) (t := 44200792476000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 74588687205000000 := .hop (s := t2) (t := 56661815847000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 115682227534000000 := .hop (s := t1) (t := 74588687205000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 115682227534000000 226405668248000000 := by decide +kernel
theorem boxes : Reserve W b D 1 226405668248000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 136)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 205)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 239)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 205)
          (Reserve.byD (x₀ := 171)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 239)
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 256)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 239)
              (Reserve.byW (x₀ := 83)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 256)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 256)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 43130000000000000 0 0 68 21 :=
  BillBox.done ⟨6,226405668248000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank2901

end Koala7049
