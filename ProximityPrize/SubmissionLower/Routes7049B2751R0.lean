import ProximityPrize.SubmissionLower.Window7049B2751

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank2751
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨183,249,79,79,37,74,149⟩,5⟩,[⟨⟨158,215,69,69,33,67,135⟩,3⟩, ⟨⟨146,198,64,64,30,63,127⟩,2⟩],[⟨⟨183,249,79,79,37,74,149⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨182,248,79,79,36,62,188⟩,12⟩,[⟨⟨146,199,63,63,29,49,149⟩,7⟩, ⟨⟨122,166,53,53,24,40,122⟩,4⟩],[⟨⟨182,248,79,79,36,62,188⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨183,249,79,79,36,51,207⟩,19⟩,[⟨⟨130,177,57,57,26,35,143⟩,9⟩, ⟨⟨108,147,46,46,21,29,119⟩,5⟩],[⟨⟨183,249,79,79,36,51,207⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨178,243,76,76,35,41,209⟩,24⟩,[⟨⟨138,188,58,58,27,32,164⟩,14⟩, ⟨⟨106,145,44,44,20,24,124⟩,7⟩],[⟨⟨182,248,78,78,36,41,209⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨176,240,76,76,35,37,227⟩,29⟩,[⟨⟨134,183,58,58,27,28,173⟩,17⟩, ⟨⟨104,142,44,44,20,22,137⟩,9⟩],[⟨⟨180,245,77,77,35,37,227⟩,30⟩],6⟩
def t6 : Pass := ⟨⟨⟨124,169,53,53,24,23,167⟩,17⟩,[⟨⟨104,142,44,44,20,19,139⟩,11⟩, ⟨⟨96,131,41,41,19,17,125⟩,9⟩],[⟨⟨180,245,78,78,35,32,230⟩,35⟩],7⟩
def t7 : Pass := ⟨⟨⟨110,150,47,47,21,18,151⟩,15⟩,[⟨⟨98,134,41,41,19,16,135⟩,11⟩, ⟨⟨91,124,39,39,18,15,127⟩,9⟩],[⟨⟨182,248,78,78,35,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨113,154,48,48,22,17,161⟩,18⟩,[⟨⟨103,140,43,43,20,16,152⟩,14⟩, ⟨⟨93,127,39,39,18,14,134⟩,11⟩],[⟨⟨182,248,78,78,36,27,251⟩,44⟩],9⟩
def t9 : Pass := ⟨⟨⟨116,159,47,47,19,16,169⟩,19⟩,[⟨⟨98,134,41,41,19,13,139⟩,14⟩, ⟨⟨89,121,38,38,17,12,129⟩,11⟩],[],10⟩
def t10 : Pass := ⟨⟨⟨106,145,45,45,18,14,164⟩,18⟩,[⟨⟨95,130,39,39,18,12,142⟩,14⟩],[],11⟩
def t11 : Pass := ⟨⟨⟨102,139,42,42,17,12,155⟩,17⟩,[⟨⟨92,126,38,38,17,11,143⟩,14⟩],[],12⟩
def t12 : Pass := ⟨⟨⟨95,130,40,40,16,10,142⟩,16⟩,[],[],14⟩
def t13 : Pass := ⟨⟨⟨91,124,37,37,15,8,134⟩,15⟩,[],[],16⟩
def t14 : Pass := ⟨⟨⟨86,117,36,36,16,8,152⟩,16⟩,[],[],18⟩
def t15 : Pass := ⟨⟨⟨83,114,33,33,14,6,132⟩,14⟩,[],[],20⟩
def t16 : Pass := ⟨⟨⟨76,104,32,32,14,6,146⟩,14⟩,[],[],23⟩
def t17 : Pass := ⟨⟨⟨72,98,30,30,13,5,143⟩,13⟩,[],[],26⟩
def t18 : Pass := ⟨⟨⟨74,101,30,30,13,5,161⟩,15⟩,[⟨⟨72,98,30,30,13,5,161⟩,14⟩],[],30⟩
def t19 : Pass := ⟨⟨⟨66,90,28,28,12,4,148⟩,12⟩,[],[],34⟩
def t20 : Pass := ⟨⟨⟨66,90,28,28,13,4,167⟩,13⟩,[],[],42⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe38, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h15 : ∀ x ∈ t15.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe39, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h16 : ∀ x ∈ t16.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe40, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h17 : ∀ x ∈ t17.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe41, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h18 : ∀ x ∈ t18.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe42, (List.forall_mem_cons.mpr ⟨probe43, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h19 : ∀ x ∈ t19.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe44, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h20 : ∀ x ∈ t20.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe45, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c20 : Credit W b D 42 0 := .last (by decide +kernel)
private theorem c19 : Credit W b D 34 3649480000000000 := .hop (s := t20) (t := 0) h20 (by decide +kernel) c20
private theorem c18 : Credit W b D 30 5604879000000000 := .hop (s := t19) (t := 3649480000000000) h19 (by decide +kernel) c19
private theorem c17 : Credit W b D 26 7572258000000000 := .hop (s := t18) (t := 5604879000000000) h18 (by decide +kernel) c18
private theorem c16 : Credit W b D 23 9225387000000000 := .hop (s := t17) (t := 7572258000000000) h17 (by decide +kernel) c17
private theorem c15 : Credit W b D 20 11037296000000000 := .hop (s := t16) (t := 9225387000000000) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 18 12430033000000000 := .hop (s := t15) (t := 11037296000000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 16 13888687000000000 := .hop (s := t14) (t := 12430033000000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 14 15590198000000000 := .hop (s := t13) (t := 13888687000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 12 17578166000000000 := .hop (s := t12) (t := 15590198000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 11 18787282000000000 := .hop (s := t11) (t := 17578166000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 10 20280243000000000 := .hop (s := t10) (t := 18787282000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 9 22008522000000000 := .hop (s := t9) (t := 20280243000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 23904379000000000 := .hop (s := t8) (t := 22008522000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 26072815000000000 := .hop (s := t7) (t := 23904379000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 28899230000000000 := .hop (s := t6) (t := 26072815000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 38206220000000000 := .hop (s := t5) (t := 28899230000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 50237767000000000 := .hop (s := t4) (t := 38206220000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 65369645000000000 := .hop (s := t3) (t := 50237767000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 87202546000000000 := .hop (s := t2) (t := 65369645000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 129133547000000000 := .hop (s := t1) (t := 87202546000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 129133547000000000 268906854000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 268906854000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 165)
  (ReserveAt.byW (x₀ := 54)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 82)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 124)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 54)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 28)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 207)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 68)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 68)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.payBase c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 207)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 186)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 44)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 238)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 44)
  (ReserveAt.byD (x₀ := 238)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 68)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 68)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 44)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 254)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 264)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 44)
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 44)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 310)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 101)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c16 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 0 0 0 71 22 :=
  BillBox.done ⟨5,268906854000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((3,0,1,2),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨183,249,79,79,37,74,149⟩,5⟩,[⟨⟨158,215,69,69,33,67,135⟩,3⟩, ⟨⟨146,198,64,64,30,63,127⟩,2⟩],[⟨⟨183,249,79,79,37,74,149⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨182,248,79,79,36,62,188⟩,12⟩,[⟨⟨146,199,63,63,29,49,149⟩,7⟩, ⟨⟨122,166,53,53,24,40,122⟩,4⟩],[⟨⟨182,248,79,79,36,62,188⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨183,249,79,79,36,51,207⟩,19⟩,[⟨⟨130,177,57,57,26,35,143⟩,9⟩, ⟨⟨108,147,46,46,21,29,119⟩,5⟩],[⟨⟨183,249,79,79,36,51,207⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨178,243,76,76,35,41,209⟩,24⟩,[⟨⟨138,188,58,58,27,32,164⟩,14⟩, ⟨⟨106,145,44,44,20,24,124⟩,7⟩],[⟨⟨182,248,78,78,36,41,209⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨176,240,76,76,35,37,227⟩,29⟩,[⟨⟨134,183,58,58,27,28,173⟩,17⟩, ⟨⟨104,142,44,44,20,22,137⟩,9⟩],[⟨⟨180,245,77,77,35,37,227⟩,30⟩],6⟩
def t6 : Pass := ⟨⟨⟨124,169,53,53,24,23,167⟩,17⟩,[⟨⟨104,142,44,44,20,19,139⟩,11⟩, ⟨⟨96,131,41,41,19,17,125⟩,9⟩],[⟨⟨180,245,78,78,35,32,230⟩,35⟩],7⟩
def t7 : Pass := ⟨⟨⟨110,150,47,47,21,18,151⟩,15⟩,[⟨⟨98,134,41,41,19,16,135⟩,11⟩, ⟨⟨91,124,39,39,18,15,127⟩,9⟩],[⟨⟨182,248,78,78,35,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨113,154,48,48,22,17,161⟩,18⟩,[⟨⟨103,140,43,43,20,16,152⟩,14⟩, ⟨⟨93,127,39,39,18,14,134⟩,11⟩],[⟨⟨182,248,78,78,36,27,251⟩,44⟩],9⟩
def t9 : Pass := ⟨⟨⟨116,159,47,47,19,16,169⟩,19⟩,[⟨⟨98,134,41,41,19,13,139⟩,14⟩, ⟨⟨89,121,38,38,17,12,129⟩,11⟩],[],10⟩
def t10 : Pass := ⟨⟨⟨106,145,45,45,18,14,164⟩,18⟩,[⟨⟨95,130,39,39,18,12,142⟩,14⟩],[],11⟩
def t11 : Pass := ⟨⟨⟨102,139,42,42,17,12,155⟩,17⟩,[⟨⟨92,126,38,38,17,11,143⟩,14⟩],[],12⟩
def t12 : Pass := ⟨⟨⟨95,130,40,40,16,10,142⟩,16⟩,[],[],14⟩
def t13 : Pass := ⟨⟨⟨91,124,37,37,15,8,134⟩,15⟩,[],[],16⟩
def t14 : Pass := ⟨⟨⟨86,117,36,36,16,8,152⟩,16⟩,[],[],18⟩
def t15 : Pass := ⟨⟨⟨83,114,33,33,14,6,132⟩,14⟩,[],[],20⟩
def t16 : Pass := ⟨⟨⟨76,104,32,32,14,6,146⟩,14⟩,[],[],23⟩
def t17 : Pass := ⟨⟨⟨72,98,30,30,13,5,143⟩,13⟩,[],[],26⟩
def t18 : Pass := ⟨⟨⟨74,101,30,30,13,5,161⟩,15⟩,[⟨⟨72,98,30,30,13,5,161⟩,14⟩],[],30⟩
def t19 : Pass := ⟨⟨⟨66,90,28,28,12,4,148⟩,12⟩,[],[],34⟩
def t20 : Pass := ⟨⟨⟨66,90,28,28,13,4,167⟩,13⟩,[],[],42⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe38, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h15 : ∀ x ∈ t15.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe39, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h16 : ∀ x ∈ t16.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe40, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h17 : ∀ x ∈ t17.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe41, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h18 : ∀ x ∈ t18.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe42, (List.forall_mem_cons.mpr ⟨probe43, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h19 : ∀ x ∈ t19.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe44, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h20 : ∀ x ∈ t20.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe45, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c20 : Credit W b D 42 0 := .last (by decide +kernel)
private theorem c19 : Credit W b D 34 3649480000000000 := .hop (s := t20) (t := 0) h20 (by decide +kernel) c20
private theorem c18 : Credit W b D 30 5604879000000000 := .hop (s := t19) (t := 3649480000000000) h19 (by decide +kernel) c19
private theorem c17 : Credit W b D 26 7572258000000000 := .hop (s := t18) (t := 5604879000000000) h18 (by decide +kernel) c18
private theorem c16 : Credit W b D 23 9225387000000000 := .hop (s := t17) (t := 7572258000000000) h17 (by decide +kernel) c17
private theorem c15 : Credit W b D 20 11037296000000000 := .hop (s := t16) (t := 9225387000000000) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 18 12430033000000000 := .hop (s := t15) (t := 11037296000000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 16 13888687000000000 := .hop (s := t14) (t := 12430033000000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 14 15590198000000000 := .hop (s := t13) (t := 13888687000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 12 17578166000000000 := .hop (s := t12) (t := 15590198000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 11 18787282000000000 := .hop (s := t11) (t := 17578166000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 10 20280243000000000 := .hop (s := t10) (t := 18787282000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 9 22008522000000000 := .hop (s := t9) (t := 20280243000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 23904379000000000 := .hop (s := t8) (t := 22008522000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 26072815000000000 := .hop (s := t7) (t := 23904379000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 28899230000000000 := .hop (s := t6) (t := 26072815000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 38206220000000000 := .hop (s := t5) (t := 28899230000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 49307632000000000 := .hop (s := t4) (t := 38206220000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 63074998000000000 := .hop (s := t3) (t := 49307632000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 82210410000000000 := .hop (s := t2) (t := 63074998000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 120581954000000000 := .hop (s := t1) (t := 82210410000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 120581954000000000 245408854000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 245408854000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 160)
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 80)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 120)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 201)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 221)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 201)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 181)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 221)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 231)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 281)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 281)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 271)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 271)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 301)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))))))))
theorem paid : Plane W0 v 23498000000000000 0 0 71 22 :=
  BillBox.done ⟨5,245408854000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank2751

end Koala7049
