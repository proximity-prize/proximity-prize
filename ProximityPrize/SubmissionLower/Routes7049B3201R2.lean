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
namespace Route4
def v : Class4 := ((9,0,1,4),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨194,264,85,85,39,84,169⟩,6⟩,[⟨⟨170,232,73,73,34,74,149⟩,4⟩, ⟨⟨141,192,62,62,29,62,125⟩,2⟩],[⟨⟨194,264,85,85,39,84,169⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨195,265,85,85,39,64,194⟩,14⟩,[⟨⟨141,192,62,62,29,45,137⟩,7⟩, ⟨⟨118,161,50,50,23,36,110⟩,4⟩],[⟨⟨195,265,85,85,39,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨198,270,85,85,39,53,215⟩,22⟩,[⟨⟨155,211,67,67,31,42,171⟩,14⟩, ⟨⟨115,156,50,50,23,31,127⟩,7⟩],[⟨⟨198,270,85,85,39,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨128,175,55,55,25,30,154⟩,13⟩,[⟨⟨110,150,46,46,21,25,129⟩,9⟩, ⟨⟨100,136,42,42,19,22,114⟩,7⟩],[⟨⟨197,269,85,85,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨191,261,79,79,30,39,239⟩,30⟩,[⟨⟨130,177,57,57,26,26,161⟩,17⟩, ⟨⟨98,134,42,42,19,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨113,154,48,48,22,20,146⟩,15⟩,[⟨⟨98,134,42,42,19,18,132⟩,11⟩, ⟨⟨91,124,39,39,18,16,118⟩,9⟩],[⟨⟨198,269,83,83,37,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨114,156,47,47,18,17,161⟩,18⟩,[⟨⟨98,134,41,41,18,15,143⟩,14⟩, ⟨⟨88,120,37,37,17,13,125⟩,11⟩],[],9⟩
def t8 : Pass := ⟨⟨⟨104,142,43,43,17,15,159⟩,17⟩,[⟨⟨93,127,39,39,17,13,139⟩,14⟩, ⟨⟨85,116,35,35,16,11,119⟩,11⟩],[],10⟩
def t9 : Pass := ⟨⟨⟨97,132,41,41,16,12,142⟩,16⟩,[⟨⟨90,123,38,38,16,12,142⟩,14⟩],[],13⟩
def t10 : Pass := ⟨⟨⟨86,118,35,35,14,9,139⟩,14⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨75,102,30,30,12,7,135⟩,12⟩,[⟨⟨71,97,29,29,12,6,118⟩,11⟩],[],19⟩
def t12 : Pass := ⟨⟨⟨69,94,28,28,11,5,119⟩,11⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨71,97,29,29,12,5,137⟩,14⟩,[],[],25⟩
def t14 : Pass := ⟨⟨⟨68,93,28,28,12,5,155⟩,14⟩,[],[],39⟩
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
theorem c14 : Credit W b D 39 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 25 6044077000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 7469214000000000 := .hop (s := t13) (t := 6044077000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 9112536000000000 := .hop (s := t12) (t := 7469214000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 10948538000000000 := .hop (s := t11) (t := 9112536000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 13 13300308000000000 := .hop (s := t10) (t := 10948538000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 16496896000000000 := .hop (s := t9) (t := 13300308000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 17877134000000000 := .hop (s := t8) (t := 16496896000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 19603639000000000 := .hop (s := t7) (t := 17877134000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 24659702000000000 := .hop (s := t6) (t := 19603639000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 30784629000000000 := .hop (s := t5) (t := 24659702000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 37931652000000000 := .hop (s := t4) (t := 30784629000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 49309527000000000 := .hop (s := t3) (t := 37931652000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 65690906000000000 := .hop (s := t2) (t := 49309527000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 100016348000000000 := .hop (s := t1) (t := 65690906000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 100016348000000000 204057237000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 204057237000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 169)
  (ReserveAt.byW (x₀ := 53)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 84)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 127)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 127)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 53)
  (ReserveAt.byD (x₀ := 254)
  (ReserveAt.byW (x₀ := 27)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 27)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 254)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 191)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 233)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 223)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 244)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 244)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 239)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 249)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 212)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 191)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 191)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byD (x₀ := 233)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 223)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 223)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 244)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 239)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 249)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 244)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 239)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 233)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.byD (x₀ := 282)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 282)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 275)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 296)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byD (x₀ := 275)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 260)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 260)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 280)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 275)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c12 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (1 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))))))))
theorem paid : Plane W0 v 65422000000000000 0 0 65 20 :=
  BillBox.done ⟨5,204057237000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route4
end Bank3201

end Koala7049
