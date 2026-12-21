import ProximityPrize.SubmissionLower.Window7049B2031

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank2031
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨186,253,81,81,38,78,157⟩,5⟩,[⟨⟨164,223,72,72,34,65,131⟩,3⟩, ⟨⟨157,214,68,68,32,72,145⟩,2⟩],[⟨⟨186,253,81,81,38,78,157⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨178,242,78,78,36,59,179⟩,11⟩,[⟨⟨140,191,61,61,28,45,137⟩,5⟩, ⟨⟨126,172,55,55,25,43,131⟩,3⟩],[⟨⟨178,242,78,78,36,59,179⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨185,252,81,81,37,47,191⟩,19⟩,[⟨⟨139,189,61,61,28,36,147⟩,9⟩, ⟨⟨120,163,51,51,24,32,131⟩,5⟩],[⟨⟨185,252,81,81,37,47,191⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨174,237,76,76,34,43,219⟩,22⟩,[⟨⟨144,196,62,62,29,33,169⟩,14⟩, ⟨⟨116,158,50,50,22,26,134⟩,7⟩],[⟨⟨174,237,76,76,34,43,219⟩,22⟩],5⟩
def t5 : Pass := ⟨⟨⟨173,236,75,75,34,38,233⟩,27⟩,[⟨⟨142,193,62,62,29,28,173⟩,17⟩, ⟨⟨115,156,50,50,23,22,137⟩,9⟩],[⟨⟨173,236,75,75,34,38,233⟩,27⟩],6⟩
def t6 : Pass := ⟨⟨⟨123,168,53,53,24,22,160⟩,14⟩,[⟨⟨113,154,49,49,23,20,146⟩,11⟩, ⟨⟨108,147,46,46,21,19,139⟩,9⟩],[⟨⟨188,256,80,80,36,34,244⟩,36⟩],8⟩
def t7 : Pass := ⟨⟨⟨115,156,50,50,23,17,161⟩,15⟩,[⟨⟨112,152,48,48,22,17,161⟩,14⟩, ⟨⟨104,142,44,44,20,16,152⟩,11⟩],[⟨⟨186,253,81,81,37,27,251⟩,45⟩],9⟩
def t8 : Pass := ⟨⟨⟨113,154,48,48,22,16,169⟩,16⟩,[⟨⟨108,147,46,46,21,15,159⟩,14⟩, ⟨⟨100,136,43,43,19,14,149⟩,11⟩],[⟨⟨185,252,81,81,37,24,249⟩,48⟩],10⟩
def t9 : Pass := ⟨⟨⟨125,171,53,53,22,16,186⟩,22⟩,[⟨⟨112,152,48,48,22,14,164⟩,17⟩, ⟨⟨105,143,44,44,20,13,153⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨115,156,48,48,20,13,181⟩,20⟩,[⟨⟨107,146,45,45,20,12,168⟩,17⟩],[],14⟩
def t11 : Pass := ⟨⟨⟨107,146,45,45,19,11,179⟩,19⟩,[],[],17⟩
def t12 : Pass := ⟨⟨⟨104,142,44,44,20,9,179⟩,21⟩,[],[],20⟩
def t13 : Pass := ⟨⟨⟨95,130,40,40,18,7,167⟩,18⟩,[],[],23⟩
def t14 : Pass := ⟨⟨⟨91,124,39,39,18,6,167⟩,18⟩,[⟨⟨89,121,38,38,17,6,167⟩,17⟩],[],26⟩
def t15 : Pass := ⟨⟨⟨93,127,40,40,18,6,188⟩,21⟩,[],[],30⟩
def t16 : Pass := ⟨⟨⟨92,125,38,38,16,5,185⟩,19⟩,[],[],36⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe12, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe35, (List.forall_mem_cons.mpr ⟨probe36, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h15 : ∀ x ∈ t15.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h16 : ∀ x ∈ t16.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe38, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c16 : Credit W b D 36 0 := .last (by decide +kernel)
private theorem c15 : Credit W b D 30 4542216000000000 := .hop (s := t16) (t := 0) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 26 7615136000000000 := .hop (s := t15) (t := 4542216000000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 23 10141638000000000 := .hop (s := t14) (t := 7615136000000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 20 12905919000000000 := .hop (s := t13) (t := 10141638000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 17 15964640000000000 := .hop (s := t12) (t := 12905919000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 14 19554850000000000 := .hop (s := t11) (t := 15964640000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 22680364000000000 := .hop (s := t10) (t := 19554850000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 26798865000000000 := .hop (s := t9) (t := 22680364000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 29151896000000000 := .hop (s := t8) (t := 26798865000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 31768500000000000 := .hop (s := t7) (t := 29151896000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 38028924000000000 := .hop (s := t6) (t := 31768500000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 48344313000000000 := .hop (s := t5) (t := 38028924000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 61886017000000000 := .hop (s := t4) (t := 48344313000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 78000842000000000 := .hop (s := t3) (t := 61886017000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 100797790000000000 := .hop (s := t2) (t := 78000842000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 144764582000000000 := .hop (s := t1) (t := 100797790000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 144764582000000000 265865664000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 265865664000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 158)
  (ReserveAt.byW (x₀ := 52)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 79)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.byD (x₀ := 119)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 119)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 52)
  (ReserveAt.byD (x₀ := 238)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 27)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 238)
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.byD (x₀ := 198)
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 218)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 72)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 198)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 178)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 178)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 97)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 218)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 208)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 228)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 218)
  (ReserveAt.byW (x₀ := 97)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 97)
  (ReserveAt.byU (x₀ := 45)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 258)
  (ReserveAt.byW (x₀ := 72)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 72)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 298)
  (ReserveAt.byW (x₀ := 72)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 288)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 72)
  (ReserveAt.byW (x₀ := 69)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 308)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 258)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 243)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.byD (x₀ := 253)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 253)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 253)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 243)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 243)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 253)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 253)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.byD (x₀ := 263)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 263)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 263)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 263)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 263)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 258)
  (ReserveAt.byW (x₀ := 97)
  (ReserveAt.byU (x₀ := 45)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 97)
  (ReserveAt.byU (x₀ := 45)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.byD (x₀ := 298)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 288)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 288)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 308)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 308)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 308)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 298)
  (ReserveAt.byW (x₀ := 97)
  (ReserveAt.byU (x₀ := 45)
  (ReserveAt.byD (x₀ := 288)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 97)
  (ReserveAt.byU (x₀ := 45)
  (ReserveAt.byD (x₀ := 308)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 0 0 0 94 29 :=
  BillBox.done ⟨5,265865664000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((4,0,1,2),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨186,253,81,81,38,78,157⟩,5⟩,[⟨⟨164,223,72,72,34,65,131⟩,3⟩, ⟨⟨157,214,68,68,32,72,145⟩,2⟩],[⟨⟨186,253,81,81,38,78,157⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨178,242,78,78,36,59,179⟩,11⟩,[⟨⟨140,191,61,61,28,45,137⟩,5⟩, ⟨⟨126,172,55,55,25,43,131⟩,3⟩],[⟨⟨178,242,78,78,36,59,179⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨185,252,81,81,37,47,191⟩,19⟩,[⟨⟨139,189,61,61,28,36,147⟩,9⟩, ⟨⟨120,163,51,51,24,32,131⟩,5⟩],[⟨⟨185,252,81,81,37,47,191⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨174,237,76,76,34,43,219⟩,22⟩,[⟨⟨144,196,62,62,29,33,169⟩,14⟩, ⟨⟨116,158,50,50,22,26,134⟩,7⟩],[⟨⟨174,237,76,76,34,43,219⟩,22⟩],5⟩
def t5 : Pass := ⟨⟨⟨173,236,75,75,34,38,233⟩,27⟩,[⟨⟨142,193,62,62,29,28,173⟩,17⟩, ⟨⟨115,156,50,50,23,22,137⟩,9⟩],[⟨⟨173,236,75,75,34,38,233⟩,27⟩],6⟩
def t6 : Pass := ⟨⟨⟨123,168,53,53,24,22,160⟩,14⟩,[⟨⟨113,154,49,49,23,20,146⟩,11⟩, ⟨⟨108,147,46,46,21,19,139⟩,9⟩],[⟨⟨188,256,80,80,36,34,244⟩,36⟩],8⟩
def t7 : Pass := ⟨⟨⟨115,156,50,50,23,17,161⟩,15⟩,[⟨⟨112,152,48,48,22,17,161⟩,14⟩, ⟨⟨104,142,44,44,20,16,152⟩,11⟩],[⟨⟨186,253,81,81,37,27,251⟩,45⟩],9⟩
def t8 : Pass := ⟨⟨⟨113,154,48,48,22,16,169⟩,16⟩,[⟨⟨108,147,46,46,21,15,159⟩,14⟩, ⟨⟨100,136,43,43,19,14,149⟩,11⟩],[⟨⟨185,252,81,81,37,24,249⟩,48⟩],10⟩
def t9 : Pass := ⟨⟨⟨125,171,53,53,22,16,186⟩,22⟩,[⟨⟨112,152,48,48,22,14,164⟩,17⟩, ⟨⟨105,143,44,44,20,13,153⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨115,156,48,48,20,13,181⟩,20⟩,[⟨⟨107,146,45,45,20,12,168⟩,17⟩],[],14⟩
def t11 : Pass := ⟨⟨⟨107,146,45,45,19,11,179⟩,19⟩,[],[],17⟩
def t12 : Pass := ⟨⟨⟨104,142,44,44,20,9,179⟩,21⟩,[],[],20⟩
def t13 : Pass := ⟨⟨⟨95,130,40,40,18,7,167⟩,18⟩,[],[],23⟩
def t14 : Pass := ⟨⟨⟨91,124,39,39,18,6,167⟩,18⟩,[⟨⟨89,121,38,38,17,6,167⟩,17⟩],[],26⟩
def t15 : Pass := ⟨⟨⟨93,127,40,40,18,6,188⟩,21⟩,[],[],30⟩
def t16 : Pass := ⟨⟨⟨92,125,38,38,16,5,185⟩,19⟩,[],[],36⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe12, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe35, (List.forall_mem_cons.mpr ⟨probe36, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h15 : ∀ x ∈ t15.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h16 : ∀ x ∈ t16.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe38, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c16 : Credit W b D 36 0 := .last (by decide +kernel)
private theorem c15 : Credit W b D 30 4540956000000000 := .hop (s := t16) (t := 0) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 26 7612854000000000 := .hop (s := t15) (t := 4540956000000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 23 10138386000000000 := .hop (s := t14) (t := 7612854000000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 20 12901468000000000 := .hop (s := t13) (t := 10138386000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 17 15958664000000000 := .hop (s := t12) (t := 12901468000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 14 19546770000000000 := .hop (s := t11) (t := 15958664000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 22670061000000000 := .hop (s := t10) (t := 19546770000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 26785147000000000 := .hop (s := t9) (t := 22670061000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 29135839000000000 := .hop (s := t8) (t := 26785147000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 31749555000000000 := .hop (s := t7) (t := 29135839000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 38002211000000000 := .hop (s := t6) (t := 31749555000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 44742585000000000 := .hop (s := t5) (t := 38002211000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 53424211000000000 := .hop (s := t4) (t := 44742585000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 65223641000000000 := .hop (s := t3) (t := 53424211000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 83029865000000000 := .hop (s := t2) (t := 65223641000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 122269559000000000 := .hop (s := t1) (t := 83029865000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 122269559000000000 231090664000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 231090664000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 152)
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 76)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.byD (x₀ := 229)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 229)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 191)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 191)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 210)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 210)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.byD (x₀ := 267)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 286)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 267)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 239)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 258)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 258)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 248)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 258)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 286)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))
  (ReserveAt.byD (x₀ := 286)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c6 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 34775000000000000 0 0 94 29 :=
  BillBox.done ⟨6,231090664000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank2031

end Koala7049
