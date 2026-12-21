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
def t1 : Pass := ⟨⟨⟨171,233,75,75,34,73,147⟩,4⟩,[⟨⟨159,216,70,70,33,66,133⟩,3⟩, ⟨⟨148,202,64,64,30,64,129⟩,2⟩],[⟨⟨171,233,75,75,34,73,147⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨182,248,79,79,36,58,176⟩,12⟩,[⟨⟨146,199,64,64,30,47,143⟩,7⟩, ⟨⟨124,169,54,54,25,40,122⟩,4⟩],[⟨⟨182,248,79,79,36,58,176⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨184,250,79,79,37,48,195⟩,19⟩,[⟨⟨132,180,57,57,26,35,143⟩,9⟩, ⟨⟨111,152,47,47,22,29,119⟩,5⟩],[⟨⟨184,250,79,79,37,48,195⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨182,248,79,79,36,42,214⟩,25⟩,[⟨⟨138,188,59,59,27,31,159⟩,14⟩, ⟨⟨108,147,46,46,21,23,119⟩,7⟩],[⟨⟨182,248,79,79,36,42,214⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨180,245,78,78,35,37,227⟩,30⟩,[⟨⟨136,185,59,59,27,27,167⟩,17⟩, ⟨⟨105,143,45,45,21,22,137⟩,9⟩],[⟨⟨185,251,79,79,36,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,45,45,21,18,132⟩,11⟩,[⟨⟨98,134,42,42,19,18,132⟩,9⟩, ⟨⟨91,124,39,39,18,17,125⟩,7⟩],[⟨⟨184,251,79,79,36,34,244⟩,36⟩],7⟩
def t7 : Pass := ⟨⟨⟨103,140,44,44,20,17,143⟩,12⟩,[⟨⟨100,137,42,42,19,17,143⟩,11⟩, ⟨⟨93,127,39,39,18,15,127⟩,9⟩],[⟨⟨182,248,79,79,36,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨118,161,50,50,22,18,170⟩,19⟩,[⟨⟨104,142,44,44,20,16,152⟩,14⟩, ⟨⟨95,130,40,40,18,15,143⟩,11⟩],[⟨⟨182,248,79,79,36,27,251⟩,44⟩],10⟩
def t9 : Pass := ⟨⟨⟨112,153,47,47,20,15,175⟩,20⟩,[⟨⟨104,142,44,44,19,14,164⟩,17⟩, ⟨⟨96,131,41,41,19,12,142⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨101,138,42,42,18,12,168⟩,18⟩,[⟨⟨98,134,41,41,18,11,155⟩,17⟩],[],16⟩
def t11 : Pass := ⟨⟨⟨87,119,36,36,15,8,152⟩,15⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨82,112,34,34,15,7,159⟩,15⟩,[⟨⟨79,108,33,33,15,6,139⟩,14⟩],[],22⟩
def t13 : Pass := ⟨⟨⟨76,104,32,32,14,5,137⟩,14⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,33,33,15,5,161⟩,17⟩,[],[],33⟩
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
theorem c14 : Credit W b D 33 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 3937770000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 6426849000000000 := .hop (s := t13) (t := 3937770000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 8511306000000000 := .hop (s := t12) (t := 6426849000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 10926889000000000 := .hop (s := t11) (t := 8511306000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 15015582000000000 := .hop (s := t10) (t := 10926889000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 18025632000000000 := .hop (s := t9) (t := 15015582000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 22035546000000000 := .hop (s := t8) (t := 18025632000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 24628546000000000 := .hop (s := t7) (t := 22035546000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 27540495000000000 := .hop (s := t6) (t := 24628546000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 37056252000000000 := .hop (s := t5) (t := 27540495000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 49306004000000000 := .hop (s := t4) (t := 37056252000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 64759665000000000 := .hop (s := t3) (t := 49306004000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 86779069000000000 := .hop (s := t2) (t := 64759665000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 133708672000000000 := .hop (s := t1) (t := 86779069000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 133708672000000000 267753102000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 267753102000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 165)
  (ReserveAt.byW (x₀ := 54)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 82)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 124)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 54)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 28)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 207)
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 74)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 207)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 186)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 186)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 238)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 238)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.byW (x₀ := 100)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 100)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 74)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 74)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 310)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 100)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 100)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.byD (x₀ := 310)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byD (x₀ := 310)
  (ReserveAt.byW (x₀ := 100)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 100)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c10 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 0 0 0 82 25 :=
  BillBox.done ⟨5,267753102000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((3,0,1,2),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨171,233,75,75,34,73,147⟩,4⟩,[⟨⟨159,216,70,70,33,66,133⟩,3⟩, ⟨⟨148,202,64,64,30,64,129⟩,2⟩],[⟨⟨171,233,75,75,34,73,147⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨182,248,79,79,36,58,176⟩,12⟩,[⟨⟨146,199,64,64,30,47,143⟩,7⟩, ⟨⟨124,169,54,54,25,40,122⟩,4⟩],[⟨⟨182,248,79,79,36,58,176⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨184,250,79,79,37,48,195⟩,19⟩,[⟨⟨132,180,57,57,26,35,143⟩,9⟩, ⟨⟨111,152,47,47,22,29,119⟩,5⟩],[⟨⟨184,250,79,79,37,48,195⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨182,248,79,79,36,42,214⟩,25⟩,[⟨⟨138,188,59,59,27,31,159⟩,14⟩, ⟨⟨108,147,46,46,21,23,119⟩,7⟩],[⟨⟨182,248,79,79,36,42,214⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨180,245,78,78,35,37,227⟩,30⟩,[⟨⟨136,185,59,59,27,27,167⟩,17⟩, ⟨⟨105,143,45,45,21,22,137⟩,9⟩],[⟨⟨185,251,79,79,36,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,45,45,21,18,132⟩,11⟩,[⟨⟨98,134,42,42,19,18,132⟩,9⟩, ⟨⟨91,124,39,39,18,17,125⟩,7⟩],[⟨⟨184,251,79,79,36,34,244⟩,36⟩],7⟩
def t7 : Pass := ⟨⟨⟨103,140,44,44,20,17,143⟩,12⟩,[⟨⟨100,137,42,42,19,17,143⟩,11⟩, ⟨⟨93,127,39,39,18,15,127⟩,9⟩],[⟨⟨182,248,79,79,36,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨118,161,50,50,22,18,170⟩,19⟩,[⟨⟨104,142,44,44,20,16,152⟩,14⟩, ⟨⟨95,130,40,40,18,15,143⟩,11⟩],[⟨⟨182,248,79,79,36,27,251⟩,44⟩],10⟩
def t9 : Pass := ⟨⟨⟨112,153,47,47,20,15,175⟩,20⟩,[⟨⟨104,142,44,44,19,14,164⟩,17⟩, ⟨⟨96,131,41,41,19,12,142⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨101,138,42,42,18,12,168⟩,18⟩,[⟨⟨98,134,41,41,18,11,155⟩,17⟩],[],16⟩
def t11 : Pass := ⟨⟨⟨87,119,36,36,15,8,152⟩,15⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨82,112,34,34,15,7,159⟩,15⟩,[⟨⟨79,108,33,33,15,6,139⟩,14⟩],[],22⟩
def t13 : Pass := ⟨⟨⟨76,104,32,32,14,5,137⟩,14⟩,[],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,33,33,15,5,161⟩,17⟩,[],[],33⟩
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
theorem c14 : Credit W b D 33 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 3937770000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 6426849000000000 := .hop (s := t13) (t := 3937770000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 8511306000000000 := .hop (s := t12) (t := 6426849000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 10926889000000000 := .hop (s := t11) (t := 8511306000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 15015582000000000 := .hop (s := t10) (t := 10926889000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 18025632000000000 := .hop (s := t9) (t := 15015582000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 22035546000000000 := .hop (s := t8) (t := 18025632000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 24628546000000000 := .hop (s := t7) (t := 22035546000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 27540495000000000 := .hop (s := t6) (t := 24628546000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 37056252000000000 := .hop (s := t5) (t := 27540495000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 48403341000000000 := .hop (s := t4) (t := 37056252000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 62524147000000000 := .hop (s := t3) (t := 48403341000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 82163726000000000 := .hop (s := t2) (t := 62524147000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 126419532000000000 := .hop (s := t1) (t := 82163726000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 126419532000000000 239132102000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 239132102000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 160)
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 80)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 120)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 120)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 201)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 221)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 201)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 181)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 181)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 221)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 221)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 281)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 271)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.byD (x₀ := 301)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 301)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 281)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 271)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 266)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 276)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 271)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 266)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 266)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 276)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 276)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 301)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 311)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 311)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 301)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.byU (x₀ := 44)
  (ReserveAt.byD (x₀ := 291)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.byU (x₀ := 44)
  (ReserveAt.byD (x₀ := 311)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c8 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 28621000000000000 0 0 82 25 :=
  BillBox.done ⟨5,239132102000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank2601

end Koala7049
