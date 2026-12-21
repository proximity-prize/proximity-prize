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
namespace Route4
def v : Class4 := ((9,0,1,4),0)
namespace SL
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨170,231,74,74,35,75,151⟩,4⟩,[⟨⟨157,213,69,69,33,66,133⟩,3⟩, ⟨⟨144,196,63,63,29,63,127⟩,2⟩],[⟨⟨170,232,74,74,34,75,151⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨174,237,76,76,34,55,167⟩,11⟩,[⟨⟨144,196,63,63,29,46,140⟩,7⟩, ⟨⟨121,165,52,52,24,40,122⟩,4⟩],[⟨⟨174,237,76,76,34,55,167⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨172,234,75,75,34,48,195⟩,17⟩,[⟨⟨130,177,56,56,26,34,139⟩,9⟩, ⟨⟨107,146,45,45,20,29,119⟩,5⟩],[⟨⟨172,234,75,75,34,48,195⟩,17⟩],4⟩
def t4 : Pass := ⟨⟨⟨173,236,75,75,34,41,209⟩,23⟩,[⟨⟨135,184,58,58,26,30,154⟩,14⟩, ⟨⟨103,140,44,44,20,24,124⟩,7⟩],[⟨⟨173,236,75,75,34,41,209⟩,23⟩],5⟩
def t5 : Pass := ⟨⟨⟨172,234,75,75,34,35,215⟩,28⟩,[⟨⟨133,181,57,57,26,26,161⟩,17⟩, ⟨⟨102,139,43,43,20,20,125⟩,9⟩],[⟨⟨172,234,75,75,34,35,215⟩,28⟩],6⟩
def t6 : Pass := ⟨⟨⟨116,158,50,50,22,21,153⟩,15⟩,[⟨⟨103,141,43,43,19,19,139⟩,11⟩, ⟨⟨95,130,40,40,17,18,132⟩,9⟩],[⟨⟨174,237,75,75,33,30,216⟩,33⟩],8⟩
def t7 : Pass := ⟨⟨⟨110,150,46,46,20,17,161⟩,17⟩,[⟨⟨100,136,43,43,19,15,143⟩,14⟩, ⟨⟨91,124,39,39,18,14,134⟩,11⟩],[⟨⟨172,234,73,73,33,27,251⟩,40⟩],10⟩
def t8 : Pass := ⟨⟨⟨104,142,43,43,17,13,153⟩,17⟩,[⟨⟨93,127,39,39,17,12,142⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨93,127,38,38,15,10,142⟩,15⟩,[],[],14⟩
def t10 : Pass := ⟨⟨⟨87,119,36,36,15,8,134⟩,15⟩,[⟨⟨85,116,35,35,15,8,134⟩,14⟩],[],17⟩
def t11 : Pass := ⟨⟨⟨78,107,32,32,13,7,143⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨77,105,33,33,15,6,146⟩,15⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨74,101,31,31,14,5,143⟩,15⟩,[⟨⟨73,100,30,30,13,5,143⟩,14⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨74,101,31,31,14,5,161⟩,16⟩,[],[],42⟩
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
theorem c14 : Credit W b D 42 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 7652705000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 9191252000000000 := .hop (s := t13) (t := 7652705000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 10963339000000000 := .hop (s := t12) (t := 9191252000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 17 12907436000000000 := .hop (s := t11) (t := 10963339000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 14 15212724000000000 := .hop (s := t10) (t := 12907436000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 17011617000000000 := .hop (s := t9) (t := 15212724000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 19537780000000000 := .hop (s := t8) (t := 17011617000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 22949091000000000 := .hop (s := t7) (t := 19537780000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 27648367000000000 := .hop (s := t6) (t := 22949091000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 33660858000000000 := .hop (s := t5) (t := 27648367000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 41186424000000000 := .hop (s := t4) (t := 33660858000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 51305159000000000 := .hop (s := t3) (t := 41186424000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 66899334000000000 := .hop (s := t2) (t := 51305159000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 105653826000000000 := .hop (s := t1) (t := 66899334000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 105653826000000000 202037828000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 202037828000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 154)
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 77)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 116)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 116)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 193)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 193)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 174)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 174)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 203)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))))
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 236)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 236)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 266)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 266)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 275)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 299)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 299)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 280)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.pay c7 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 299)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.byD (x₀ := 304)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.pay c14 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 68838000000000000 0 0 68 9 :=
  BillBox.done ⟨5,202037828000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SL
namespace SR
def W := fitWindow W0 0 10 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨170,231,74,74,35,75,151⟩,4⟩,[⟨⟨157,213,69,69,33,66,133⟩,3⟩, ⟨⟨144,196,63,63,29,63,127⟩,2⟩],[⟨⟨170,232,74,74,34,75,151⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨174,237,76,76,34,55,167⟩,11⟩,[⟨⟨144,196,63,63,29,46,140⟩,7⟩, ⟨⟨121,165,52,52,24,40,122⟩,4⟩],[⟨⟨174,237,76,76,34,55,167⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨172,234,75,75,34,48,195⟩,17⟩,[⟨⟨130,177,56,56,26,34,139⟩,9⟩, ⟨⟨107,146,45,45,20,29,119⟩,5⟩],[⟨⟨172,234,75,75,34,48,195⟩,17⟩],4⟩
def t4 : Pass := ⟨⟨⟨173,236,75,75,34,41,209⟩,23⟩,[⟨⟨135,184,58,58,26,30,154⟩,14⟩, ⟨⟨103,140,44,44,20,24,124⟩,7⟩],[⟨⟨173,236,75,75,34,41,209⟩,23⟩],5⟩
def t5 : Pass := ⟨⟨⟨172,234,75,75,34,35,215⟩,28⟩,[⟨⟨133,181,57,57,26,26,161⟩,17⟩, ⟨⟨102,139,43,43,20,20,125⟩,9⟩],[⟨⟨172,234,75,75,34,35,215⟩,28⟩],6⟩
def t6 : Pass := ⟨⟨⟨116,158,50,50,22,21,153⟩,15⟩,[⟨⟨103,141,43,43,19,19,139⟩,11⟩, ⟨⟨95,130,40,40,17,18,132⟩,9⟩],[⟨⟨174,237,75,75,33,30,216⟩,33⟩],8⟩
def t7 : Pass := ⟨⟨⟨110,150,46,46,20,17,161⟩,17⟩,[⟨⟨100,136,43,43,19,15,143⟩,14⟩, ⟨⟨91,124,39,39,18,14,134⟩,11⟩],[⟨⟨172,234,73,73,33,27,251⟩,40⟩],10⟩
def t8 : Pass := ⟨⟨⟨104,142,43,43,17,13,153⟩,17⟩,[⟨⟨93,127,39,39,17,12,142⟩,14⟩],[],12⟩
def t9 : Pass := ⟨⟨⟨93,127,38,38,15,10,142⟩,15⟩,[],[],14⟩
def t10 : Pass := ⟨⟨⟨87,119,36,36,15,8,134⟩,15⟩,[⟨⟨85,116,35,35,15,8,134⟩,14⟩],[],17⟩
def t11 : Pass := ⟨⟨⟨78,107,32,32,13,7,143⟩,13⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨77,105,33,33,15,6,146⟩,15⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨74,101,31,31,14,5,143⟩,15⟩,[⟨⟨73,100,30,30,13,5,143⟩,14⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨74,101,31,31,14,5,161⟩,16⟩,[],[],42⟩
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
theorem c14 : Credit W b D 42 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 7205402000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 23 8654553000000000 := .hop (s := t13) (t := 7205402000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 10328328000000000 := .hop (s := t12) (t := 8654553000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 17 12160840000000000 := .hop (s := t11) (t := 10328328000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 14 14334646000000000 := .hop (s := t10) (t := 12160840000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 16097969000000000 := .hop (s := t9) (t := 14334646000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 18614308000000000 := .hop (s := t8) (t := 16097969000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 21862674000000000 := .hop (s := t7) (t := 18614308000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 26379359000000000 := .hop (s := t6) (t := 21862674000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 32162957000000000 := .hop (s := t5) (t := 26379359000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 39408581000000000 := .hop (s := t4) (t := 32162957000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 49191724000000000 := .hop (s := t3) (t := 39408581000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 64261939000000000 := .hop (s := t2) (t := 49191724000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 101836308000000000 := .hop (s := t1) (t := 64261939000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 101836308000000000 200393668000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 200393668000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 154)
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 77)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 116)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 116)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 193)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 193)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 174)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 67)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 236)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 266)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 275)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c8 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c14 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 68838000000000000 0 10 68 21 :=
  BillBox.done ⟨5,200393668000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SR
theorem paid : Plane W0 v 68838000000000000 0 0 68 21 :=
  Plane.byW 9 SL.paid SR.paid
end Route4
end Bank2901

end Koala7049
