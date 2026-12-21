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
namespace Route2
def v : Class4 := ((7,0,1,3),0)
namespace SL
namespace SLL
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
theorem std : Standard W b D 1 122269559000000000 215498234000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 215498234000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 148)
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 74)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 111)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 111)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 167)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 213)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 213)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 237)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 253)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 253)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 74)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 264)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 74)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.byD (x₀ := 264)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 264)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 262)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 267)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 276)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.byW (x₀ := 74)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 285)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 292)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.byD (x₀ := 264)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 262)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 267)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 264)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 262)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byD (x₀ := 267)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 272)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 276)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 276)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 285)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.byD (x₀ := 292)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 292)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c6 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 55319000000000000 0 0 42 13 :=
  BillBox.done ⟨6,215498234000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SLL
namespace SLR
def W := fitWindow W0 43 0 6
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
private theorem c15 : Credit W b D 30 4323289000000000 := .hop (s := t16) (t := 0) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 26 7247084000000000 := .hop (s := t15) (t := 4323289000000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 23 9649608000000000 := .hop (s := t14) (t := 7247084000000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 20 12282491000000000 := .hop (s := t13) (t := 9649608000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 17 15201693000000000 := .hop (s := t12) (t := 12282491000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 14 18710250000000000 := .hop (s := t11) (t := 15201693000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 21816421000000000 := .hop (s := t10) (t := 18710250000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 25792681000000000 := .hop (s := t9) (t := 21816421000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 28045066000000000 := .hop (s := t8) (t := 25792681000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 30542757000000000 := .hop (s := t7) (t := 28045066000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 36645642000000000 := .hop (s := t6) (t := 30542757000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 43233406000000000 := .hop (s := t5) (t := 36645642000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 51613240000000000 := .hop (s := t4) (t := 43233406000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 63332782000000000 := .hop (s := t3) (t := 51613240000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 80587891000000000 := .hop (s := t2) (t := 63332782000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 119827540000000000 := .hop (s := t1) (t := 80587891000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 119827540000000000 214750372000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 214750372000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 148)
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 74)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 167)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 66)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 55319000000000000 43 0 94 13 :=
  BillBox.done ⟨6,214750372000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SLR
theorem paid : Plane W0 v 55319000000000000 0 0 94 13 :=
  Plane.byD 42 SLL.paid SLR.paid
end SL
namespace SR
namespace SRL
def W := fitWindow W0 0 14 6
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
private theorem c15 : Credit W b D 30 4207995000000000 := .hop (s := t16) (t := 0) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 26 7064160000000000 := .hop (s := t15) (t := 4207995000000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 23 9410115000000000 := .hop (s := t14) (t := 7064160000000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 20 11978546000000000 := .hop (s := t13) (t := 9410115000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 17 14878810000000000 := .hop (s := t12) (t := 11978546000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 14 18386165000000000 := .hop (s := t11) (t := 14878810000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 21498605000000000 := .hop (s := t10) (t := 18386165000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 25435539000000000 := .hop (s := t9) (t := 21498605000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 27636973000000000 := .hop (s := t8) (t := 25435539000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 30088554000000000 := .hop (s := t7) (t := 27636973000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 36159541000000000 := .hop (s := t6) (t := 30088554000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 42804862000000000 := .hop (s := t5) (t := 36159541000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 51164921000000000 := .hop (s := t4) (t := 42804862000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 62620827000000000 := .hop (s := t3) (t := 51164921000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 79676233000000000 := .hop (s := t2) (t := 62620827000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 118915865000000000 := .hop (s := t1) (t := 79676233000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 118915865000000000 214119378000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 214119378000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 148)
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 74)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 55319000000000000 0 14 42 29 :=
  BillBox.done ⟨6,214119378000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SRL
namespace SRR
def W := fitWindow W0 43 14 6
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
private theorem c15 : Credit W b D 30 3994815000000000 := .hop (s := t16) (t := 0) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 26 6705858000000000 := .hop (s := t15) (t := 3994815000000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 23 8931265000000000 := .hop (s := t14) (t := 6705858000000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 20 11372162000000000 := .hop (s := t13) (t := 8931265000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 17 14188660000000000 := .hop (s := t12) (t := 11372162000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 14 17696007000000000 := .hop (s := t11) (t := 14188660000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 20791545000000000 := .hop (s := t10) (t := 17696007000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 24678038000000000 := .hop (s := t9) (t := 20791545000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 26783231000000000 := .hop (s := t8) (t := 24678038000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 29130794000000000 := .hop (s := t7) (t := 26783231000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 35188889000000000 := .hop (s := t6) (t := 29130794000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 41776641000000000 := .hop (s := t5) (t := 35188889000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 49864102000000000 := .hop (s := t4) (t := 41776641000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 61291942000000000 := .hop (s := t3) (t := 49864102000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 77806711000000000 := .hop (s := t2) (t := 61291942000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 117046299000000000 := .hop (s := t1) (t := 77806711000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 117046299000000000 210546664000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 210546664000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 148)
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 74)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 48)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 60)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))))
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 83)
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 80)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c6 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 55319000000000000 43 14 94 29 :=
  BillBox.done ⟨6,210546664000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SRR
theorem paid : Plane W0 v 55319000000000000 0 14 94 29 :=
  Plane.byD 42 SRL.paid SRR.paid
end SR
theorem paid : Plane W0 v 55319000000000000 0 0 94 29 :=
  Plane.byW 13 SL.paid SR.paid
end Route2
end Bank2031

end Koala7049
