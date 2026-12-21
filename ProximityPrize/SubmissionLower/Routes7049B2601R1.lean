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
namespace Route2
def v : Class4 := ((7,0,1,3),0)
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
private theorem c4 : Credit W b D 5 33769109000000000 := .hop (s := t5) (t := 27540495000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 41621877000000000 := .hop (s := t4) (t := 33769109000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 52672438000000000 := .hop (s := t3) (t := 41621877000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 68951573000000000 := .hop (s := t2) (t := 52672438000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 109652568000000000 := .hop (s := t1) (t := 68951573000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 109652568000000000 217509102000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 217509102000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 154)
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 77)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 193)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 193)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 213)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 213)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 271)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 252)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 271)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 252)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 242)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 262)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 252)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 242)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 262)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 290)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byD (x₀ := 290)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c9 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 50244000000000000 0 0 82 25 :=
  BillBox.done ⟨5,217509102000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((9,0,2,4),0)
def W := fitWindow W0 0 0 6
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
private theorem c13 : Credit W b D 26 3936579000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 6424703000000000 := .hop (s := t13) (t := 3936579000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 8508215000000000 := .hop (s := t12) (t := 6424703000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 10922531000000000 := .hop (s := t11) (t := 8508215000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 15008679000000000 := .hop (s := t10) (t := 10922531000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 18016233000000000 := .hop (s := t9) (t := 15008679000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 22022161000000000 := .hop (s := t8) (t := 18016233000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 24611944000000000 := .hop (s := t7) (t := 22022161000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 27519768000000000 := .hop (s := t6) (t := 24611944000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 33738103000000000 := .hop (s := t5) (t := 27519768000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 41575352000000000 := .hop (s := t4) (t := 33738103000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 52598695000000000 := .hop (s := t3) (t := 41575352000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 68824630000000000 := .hop (s := t2) (t := 52598695000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 109039653000000000 := .hop (s := t1) (t := 68824630000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 109039653000000000 210511102000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 210511102000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 151)
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 75)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.byD (x₀ := 227)
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 227)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 189)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 189)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 208)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 237)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c6 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 57242000000000000 0 0 82 25 :=
  BillBox.done ⟨6,210511102000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank2601

end Koala7049
