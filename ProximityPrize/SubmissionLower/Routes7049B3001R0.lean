import ProximityPrize.SubmissionLower.Window7049B3001

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3001
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨169,230,74,74,34,77,155⟩,4⟩,[⟨⟨157,214,68,68,32,73,147⟩,3⟩, ⟨⟨145,198,62,62,29,67,135⟩,2⟩],[⟨⟨169,230,74,74,34,77,155⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨172,234,75,75,34,60,182⟩,11⟩,[⟨⟨143,195,61,61,28,48,146⟩,7⟩, ⟨⟨118,161,51,51,23,38,116⟩,4⟩],[⟨⟨171,233,75,75,35,55,167⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨170,231,73,73,34,46,187⟩,17⟩,[⟨⟨127,173,54,54,25,34,139⟩,9⟩, ⟨⟨103,140,44,44,20,27,111⟩,5⟩],[⟨⟨170,232,73,73,33,44,179⟩,17⟩],4⟩
def t4 : Pass := ⟨⟨⟨171,233,73,73,33,40,204⟩,23⟩,[⟨⟨135,184,56,56,26,32,164⟩,14⟩, ⟨⟨100,136,43,43,20,23,119⟩,7⟩],[⟨⟨171,233,73,73,33,40,204⟩,23⟩],5⟩
def t5 : Pass := ⟨⟨⟨164,224,69,69,32,34,209⟩,26⟩,[⟨⟨131,178,56,56,25,27,167⟩,17⟩, ⟨⟨100,137,42,42,19,20,125⟩,9⟩],[⟨⟨171,234,72,72,33,36,221⟩,28⟩],6⟩
def t6 : Pass := ⟨⟨⟨114,156,48,48,21,21,153⟩,15⟩,[⟨⟨100,137,42,42,19,17,125⟩,11⟩, ⟨⟨92,126,39,39,18,17,125⟩,9⟩],[⟨⟨172,234,73,73,33,32,230⟩,33⟩],8⟩
def t7 : Pass := ⟨⟨⟨110,150,46,46,21,17,161⟩,18⟩,[⟨⟨99,135,41,41,18,15,143⟩,14⟩, ⟨⟨90,123,37,37,17,14,134⟩,11⟩],[⟨⟨169,231,72,72,33,26,242⟩,40⟩],10⟩
def t8 : Pass := ⟨⟨⟨101,138,41,41,17,14,164⟩,17⟩,[⟨⟨90,123,38,38,17,12,142⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨88,120,36,36,14,10,142⟩,14⟩,[],[],15⟩
def t10 : Pass := ⟨⟨⟨78,107,32,32,13,7,127⟩,13⟩,[],[],18⟩
def t11 : Pass := ⟨⟨⟨73,100,30,30,13,6,132⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨71,97,29,29,13,5,125⟩,13⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨69,94,28,28,12,5,143⟩,13⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨69,94,28,28,12,5,161⟩,14⟩,[],[],39⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe11, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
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
theorem c14 : Credit W b D 39 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 5580545010000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 6973649361000000 := .hop (s := t13) (t := 5580545010000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 8507581059000000 := .hop (s := t12) (t := 6973649361000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 18 9616453425000000 := .hop (s := t11) (t := 8507581059000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 15 11566612753000000 := .hop (s := t10) (t := 9616453425000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 14024938148000000 := .hop (s := t9) (t := 11566612753000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 16318338315000000 := .hop (s := t8) (t := 14024938148000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 19530485449000000 := .hop (s := t7) (t := 16318338315000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 23795498819000000 := .hop (s := t6) (t := 19530485449000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 32663923194000000 := .hop (s := t5) (t := 23795498819000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 43779058782000000 := .hop (s := t4) (t := 32663923194000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 58706317924000000 := .hop (s := t3) (t := 43779058782000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 80993397535000000 := .hop (s := t2) (t := 58706317924000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 127270778136000000 := .hop (s := t1) (t := 80993397535000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 127270778136000000 269495274218000000 := by decide +kernel
theorem boxes : Reserve W b D 1 269495274218000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 48)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 146)
      (Reserve.byW (x₀ := 72)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 72)
        (Reserve.byD (x₀ := 219)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 60)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 66)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 219)
          (Reserve.byD (x₀ := 183)
            (Reserve.byW (x₀ := 84)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 84)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 84)
            (Reserve.byD (x₀ := 256)
              (Reserve.byW (x₀ := 78)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 78)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 274)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 256)
              (Reserve.byW (x₀ := 90)
                (Reserve.byD (x₀ := 238)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 90)
                (Reserve.byD (x₀ := 274)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 274)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 0 0 0 68 21 :=
  BillBox.done ⟨5,269495274218000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((3,0,1,2),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨169,230,74,74,34,77,155⟩,4⟩,[⟨⟨157,214,68,68,32,73,147⟩,3⟩, ⟨⟨145,198,62,62,29,67,135⟩,2⟩],[⟨⟨169,230,74,74,34,77,155⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨172,234,75,75,34,60,182⟩,11⟩,[⟨⟨143,195,61,61,28,48,146⟩,7⟩, ⟨⟨118,161,51,51,23,38,116⟩,4⟩],[⟨⟨171,233,75,75,35,55,167⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨170,231,73,73,34,46,187⟩,17⟩,[⟨⟨127,173,54,54,25,34,139⟩,9⟩, ⟨⟨103,140,44,44,20,27,111⟩,5⟩],[⟨⟨170,232,73,73,33,44,179⟩,17⟩],4⟩
def t4 : Pass := ⟨⟨⟨171,233,73,73,33,40,204⟩,23⟩,[⟨⟨135,184,56,56,26,32,164⟩,14⟩, ⟨⟨100,136,43,43,20,23,119⟩,7⟩],[⟨⟨171,233,73,73,33,40,204⟩,23⟩],5⟩
def t5 : Pass := ⟨⟨⟨164,224,69,69,32,34,209⟩,26⟩,[⟨⟨131,178,56,56,25,27,167⟩,17⟩, ⟨⟨100,137,42,42,19,20,125⟩,9⟩],[⟨⟨171,234,72,72,33,36,221⟩,28⟩],6⟩
def t6 : Pass := ⟨⟨⟨114,156,48,48,21,21,153⟩,15⟩,[⟨⟨100,137,42,42,19,17,125⟩,11⟩, ⟨⟨92,126,39,39,18,17,125⟩,9⟩],[⟨⟨172,234,73,73,33,32,230⟩,33⟩],8⟩
def t7 : Pass := ⟨⟨⟨110,150,46,46,21,17,161⟩,18⟩,[⟨⟨99,135,41,41,18,15,143⟩,14⟩, ⟨⟨90,123,37,37,17,14,134⟩,11⟩],[⟨⟨169,231,72,72,33,26,242⟩,40⟩],10⟩
def t8 : Pass := ⟨⟨⟨101,138,41,41,17,14,164⟩,17⟩,[⟨⟨90,123,38,38,17,12,142⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨88,120,36,36,14,10,142⟩,14⟩,[],[],15⟩
def t10 : Pass := ⟨⟨⟨78,107,32,32,13,7,127⟩,13⟩,[],[],18⟩
def t11 : Pass := ⟨⟨⟨73,100,30,30,13,6,132⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨71,97,29,29,13,5,125⟩,13⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨69,94,28,28,12,5,143⟩,13⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨69,94,28,28,12,5,161⟩,14⟩,[],[],39⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe11, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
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
theorem c14 : Credit W b D 39 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 5580545010000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 6973649361000000 := .hop (s := t13) (t := 5580545010000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 8507581059000000 := .hop (s := t12) (t := 6973649361000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 18 9616453425000000 := .hop (s := t11) (t := 8507581059000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 15 11566612753000000 := .hop (s := t10) (t := 9616453425000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 14024938148000000 := .hop (s := t9) (t := 11566612753000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 16318338315000000 := .hop (s := t8) (t := 14024938148000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 19530485449000000 := .hop (s := t7) (t := 16318338315000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 23795498819000000 := .hop (s := t6) (t := 19530485449000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 32663923194000000 := .hop (s := t5) (t := 23795498819000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 43779058782000000 := .hop (s := t4) (t := 32663923194000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 57917251049000000 := .hop (s := t3) (t := 43779058782000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 77888049376000000 := .hop (s := t2) (t := 57917251049000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 120713429966000000 := .hop (s := t1) (t := 77888049376000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 120713429966000000 243865274218000000 := by decide +kernel
theorem boxes : Reserve W b D 1 243865274218000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 46)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 143)
      (Reserve.byW (x₀ := 69)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 69)
        (Reserve.byD (x₀ := 215)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 58)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 251)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 215)
          (Reserve.byD (x₀ := 179)
            (Reserve.byW (x₀ := 80)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 80)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 197)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 80)
            (Reserve.byD (x₀ := 251)
              (Reserve.byW (x₀ := 75)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 75)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 269)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 251)
              (Reserve.byW (x₀ := 86)
                (Reserve.byD (x₀ := 233)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 233)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 86)
                (Reserve.byD (x₀ := 269)
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 269)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 25630000000000000 0 0 68 21 :=
  BillBox.done ⟨5,243865274218000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank3001

end Koala7049
