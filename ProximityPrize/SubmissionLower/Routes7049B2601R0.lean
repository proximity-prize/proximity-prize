import ProximityPrize.SubmissionLower.Window7049B2601

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank2601
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨171,233,75,75,34,78,157⟩,4⟩,[⟨⟨159,216,70,70,33,71,143⟩,3⟩, ⟨⟨148,202,64,64,30,69,139⟩,2⟩],[⟨⟨171,233,75,75,34,78,157⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨180,245,78,78,36,58,176⟩,12⟩,[⟨⟨145,198,63,63,29,47,143⟩,7⟩, ⟨⟨123,168,53,53,24,40,122⟩,4⟩],[⟨⟨180,245,78,78,36,58,176⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨181,246,78,78,36,48,195⟩,19⟩,[⟨⟨131,178,56,56,26,35,143⟩,9⟩, ⟨⟨109,148,46,46,22,29,119⟩,5⟩],[⟨⟨181,246,78,78,36,48,195⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨180,246,77,77,35,42,214⟩,25⟩,[⟨⟨137,187,58,58,26,31,159⟩,14⟩, ⟨⟨105,143,45,45,21,23,119⟩,7⟩],[⟨⟨180,246,77,77,35,42,214⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨178,243,76,76,35,37,227⟩,30⟩,[⟨⟨135,184,57,57,26,27,167⟩,17⟩, ⟨⟨105,143,44,44,20,22,137⟩,9⟩],[⟨⟨181,247,78,78,35,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,44,44,20,18,132⟩,11⟩,[⟨⟨98,133,41,41,19,18,132⟩,9⟩, ⟨⟨90,123,38,38,17,16,117⟩,7⟩],[⟨⟨181,247,78,78,35,34,244⟩,36⟩],7⟩
def t7 : Pass := ⟨⟨⟨102,139,43,43,19,17,143⟩,12⟩,[⟨⟨100,137,41,41,19,17,143⟩,11⟩, ⟨⟨92,125,39,39,18,15,127⟩,9⟩],[⟨⟨180,246,77,77,35,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨117,160,49,49,22,18,170⟩,19⟩,[⟨⟨103,141,43,43,20,16,152⟩,14⟩, ⟨⟨95,130,39,39,18,15,143⟩,11⟩],[⟨⟨181,247,77,77,35,27,251⟩,44⟩],10⟩
def t9 : Pass := ⟨⟨⟨112,153,46,46,20,15,175⟩,20⟩,[⟨⟨103,141,43,43,19,14,164⟩,17⟩, ⟨⟨95,130,40,40,18,12,142⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨101,138,41,41,18,12,168⟩,18⟩,[⟨⟨98,134,40,40,18,11,155⟩,17⟩],[],16⟩
def t11 : Pass := ⟨⟨⟨86,117,35,35,15,8,152⟩,15⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨82,112,33,33,15,7,159⟩,15⟩,[⟨⟨79,107,33,33,15,6,139⟩,14⟩],[],22⟩
def t13 : Pass := ⟨⟨⟨76,104,31,31,14,5,137⟩,14⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,32,32,14,5,161⟩,17⟩,[],[],32⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 32 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 3190523598000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 5566700937000000 := .hop (s := t13) (t := 3190523598000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 7561128774000000 := .hop (s := t12) (t := 5566700937000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 9839995647000000 := .hop (s := t11) (t := 7561128774000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 13789121513000000 := .hop (s := t10) (t := 9839995647000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 16631593485000000 := .hop (s := t9) (t := 13789121513000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 20480321229000000 := .hop (s := t8) (t := 16631593485000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 22961049342000000 := .hop (s := t7) (t := 20480321229000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 25760363815000000 := .hop (s := t6) (t := 22961049342000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 34573192464000000 := .hop (s := t5) (t := 25760363815000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 45188013639000000 := .hop (s := t4) (t := 34573192464000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 59557793005000000 := .hop (s := t3) (t := 45188013639000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 80341718838000000 := .hop (s := t2) (t := 59557793005000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 126134106832000000 := .hop (s := t1) (t := 80341718838000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 126134106832000000 268057102330000000 := by decide +kernel
theorem boxes : Reserve W b D 1 268057102330000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 47)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 145)
      (Reserve.byW (x₀ := 70)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 70)
        (Reserve.byD (x₀ := 218)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 59)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
        (Reserve.byD (x₀ := 218)
          (Reserve.byD (x₀ := 182)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 82)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 82)
            (Reserve.byD (x₀ := 254)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 76)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 254)
              (Reserve.byW (x₀ := 88)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 88)
                (Reserve.byD (x₀ := 272)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 0 0 0 82 25 :=
  BillBox.done ⟨5,268057102330000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((4,0,1,2),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨171,233,75,75,34,78,157⟩,4⟩,[⟨⟨159,216,70,70,33,71,143⟩,3⟩, ⟨⟨148,202,64,64,30,69,139⟩,2⟩],[⟨⟨171,233,75,75,34,78,157⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨180,245,78,78,36,58,176⟩,12⟩,[⟨⟨145,198,63,63,29,47,143⟩,7⟩, ⟨⟨123,168,53,53,24,40,122⟩,4⟩],[⟨⟨180,245,78,78,36,58,176⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨181,246,78,78,36,48,195⟩,19⟩,[⟨⟨131,178,56,56,26,35,143⟩,9⟩, ⟨⟨109,148,46,46,22,29,119⟩,5⟩],[⟨⟨181,246,78,78,36,48,195⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨180,246,77,77,35,42,214⟩,25⟩,[⟨⟨137,187,58,58,26,31,159⟩,14⟩, ⟨⟨105,143,45,45,21,23,119⟩,7⟩],[⟨⟨180,246,77,77,35,42,214⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨178,243,76,76,35,37,227⟩,30⟩,[⟨⟨135,184,57,57,26,27,167⟩,17⟩, ⟨⟨105,143,44,44,20,22,137⟩,9⟩],[⟨⟨181,247,78,78,35,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,44,44,20,18,132⟩,11⟩,[⟨⟨98,133,41,41,19,18,132⟩,9⟩, ⟨⟨90,123,38,38,17,16,117⟩,7⟩],[⟨⟨181,247,78,78,35,34,244⟩,36⟩],7⟩
def t7 : Pass := ⟨⟨⟨102,139,43,43,19,17,143⟩,12⟩,[⟨⟨100,137,41,41,19,17,143⟩,11⟩, ⟨⟨92,125,39,39,18,15,127⟩,9⟩],[⟨⟨180,246,77,77,35,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨117,160,49,49,22,18,170⟩,19⟩,[⟨⟨103,141,43,43,20,16,152⟩,14⟩, ⟨⟨95,130,39,39,18,15,143⟩,11⟩],[⟨⟨181,247,77,77,35,27,251⟩,44⟩],10⟩
def t9 : Pass := ⟨⟨⟨112,153,46,46,20,15,175⟩,20⟩,[⟨⟨103,141,43,43,19,14,164⟩,17⟩, ⟨⟨95,130,40,40,18,12,142⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨101,138,41,41,18,12,168⟩,18⟩,[⟨⟨98,134,40,40,18,11,155⟩,17⟩],[],16⟩
def t11 : Pass := ⟨⟨⟨86,117,35,35,15,8,152⟩,15⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨82,112,33,33,15,7,159⟩,15⟩,[⟨⟨79,107,33,33,15,6,139⟩,14⟩],[],22⟩
def t13 : Pass := ⟨⟨⟨76,104,31,31,14,5,137⟩,14⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,32,32,14,5,161⟩,17⟩,[],[],32⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 32 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 3189528425000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 5564793954000000 := .hop (s := t13) (t := 3189528425000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 7558317698000000 := .hop (s := t12) (t := 5564793954000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 9835988943000000 := .hop (s := t11) (t := 7558317698000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 13782655827000000 := .hop (s := t10) (t := 9835988943000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 16622770857000000 := .hop (s := t9) (t := 13782655827000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 20467672829000000 := .hop (s := t8) (t := 16622770857000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 22945323114000000 := .hop (s := t7) (t := 20467672829000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 25740672553000000 := .hop (s := t6) (t := 22945323114000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 34538958581000000 := .hop (s := t5) (t := 25740672553000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 44960694240000000 := .hop (s := t4) (t := 34538958581000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 57991953598000000 := .hop (s := t3) (t := 44960694240000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 76419280871000000 := .hop (s := t2) (t := 57991953598000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 119900821373000000 := .hop (s := t1) (t := 76419280871000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 119900821373000000 240587102330000000 := by decide +kernel
theorem boxes : Reserve W b D 1 240587102330000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 141)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 212)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
        (Reserve.byD (x₀ := 212)
          (Reserve.byD (x₀ := 177)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 247)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 247)
              (Reserve.byW (x₀ := 84)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 84)
                (Reserve.byD (x₀ := 265)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 265)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 27470000000000000 0 0 82 25 :=
  BillBox.done ⟨6,240587102330000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank2601

end Koala7049
