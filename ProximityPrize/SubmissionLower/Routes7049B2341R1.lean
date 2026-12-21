import ProximityPrize.SubmissionLower.Window7049B2341

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank2341
namespace Route2
def v : Class4 := ((7,0,1,2),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨185,252,80,80,38,80,161⟩,5⟩,[⟨⟨150,204,66,66,31,64,129⟩,2⟩],[⟨⟨172,234,76,76,35,71,143⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨182,248,80,80,37,61,185⟩,12⟩,[⟨⟨149,203,65,65,30,48,146⟩,7⟩, ⟨⟨129,176,55,55,25,41,125⟩,4⟩],[⟨⟨182,248,80,80,37,61,185⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨184,251,80,80,36,52,211⟩,19⟩,[⟨⟨136,185,59,59,27,37,151⟩,9⟩, ⟨⟨113,154,49,49,23,30,123⟩,5⟩],[⟨⟨184,251,80,80,36,52,211⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨173,235,74,74,34,43,219⟩,22⟩,[⟨⟨140,191,61,61,28,33,169⟩,14⟩, ⟨⟨111,152,47,47,22,24,124⟩,7⟩],[⟨⟨173,235,74,74,34,43,219⟩,22⟩],5⟩
def t5 : Pass := ⟨⟨⟨172,234,74,74,34,39,239⟩,27⟩,[⟨⟨138,188,60,60,27,29,179⟩,17⟩, ⟨⟨110,150,47,47,21,21,131⟩,9⟩],[⟨⟨184,251,79,79,36,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,45,45,21,19,139⟩,10⟩,[⟨⟨103,140,43,43,20,18,132⟩,9⟩, ⟨⟨95,130,40,40,18,17,125⟩,7⟩],[⟨⟨188,255,81,81,37,34,244⟩,37⟩],7⟩
def t7 : Pass := ⟨⟨⟨126,172,55,55,25,21,175⟩,19⟩,[⟨⟨112,153,48,48,22,19,159⟩,14⟩, ⟨⟨103,140,44,44,20,17,143⟩,11⟩],[⟨⟨185,252,81,81,37,31,255⟩,41⟩],9⟩
def t8 : Pass := ⟨⟨⟨121,165,52,52,24,17,179⟩,21⟩,[⟨⟨111,151,47,47,21,16,169⟩,17⟩, ⟨⟨103,140,44,44,20,14,149⟩,14⟩],[⟨⟨184,251,80,80,36,24,249⟩,48⟩],11⟩
def t9 : Pass := ⟨⟨⟨112,153,47,47,20,14,179⟩,20⟩,[⟨⟨104,142,44,44,20,13,167⟩,17⟩, ⟨⟨96,131,41,41,19,12,155⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨105,143,44,44,18,12,168⟩,18⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨95,130,40,40,18,9,169⟩,18⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨87,119,36,36,16,7,159⟩,16⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨88,120,37,37,17,6,160⟩,18⟩,[⟨⟨86,117,36,36,16,6,160⟩,17⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,33,33,15,5,161⟩,15⟩,[⟨⟨79,108,32,32,14,5,161⟩,14⟩],[],34⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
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
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c14 : Credit W b D 34 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 5208846000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 8139695000000000 := .hop (s := t13) (t := 5208846000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 10477631000000000 := .hop (s := t12) (t := 8139695000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 13200174000000000 := .hop (s := t11) (t := 10477631000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 17884748000000000 := .hop (s := t10) (t := 13200174000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 11 19426800000000000 := .hop (s := t9) (t := 17884748000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 23419900000000000 := .hop (s := t8) (t := 19426800000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 28528847000000000 := .hop (s := t7) (t := 23419900000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 31977548000000000 := .hop (s := t6) (t := 28528847000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 41420361000000000 := .hop (s := t5) (t := 31977548000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 52432817000000000 := .hop (s := t4) (t := 41420361000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 66209609000000000 := .hop (s := t3) (t := 52432817000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 85956188000000000 := .hop (s := t2) (t := 66209609000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 127454985000000000 := .hop (s := t1) (t := 85956188000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 127454985000000000 234904659000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 234904659000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 151)
  (ReserveAt.byW (x₀ := 50)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 75)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 113)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 113)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 50)
  (ReserveAt.byD (x₀ := 227)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 227)
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 189)
  (ReserveAt.byW (x₀ := 63)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 63)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 208)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 189)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 170)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 208)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 218)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 208)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 218)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 75)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 63)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.byW (x₀ := 69)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 69)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 63)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.byW (x₀ := 69)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 69)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 293)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 237)
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 237)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 242)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 251)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 261)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 237)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 78)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.byD (x₀ := 293)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 293)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 273)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.byU (x₀ := 42)
  (ReserveAt.byD (x₀ := 293)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 32026000000000000 0 0 87 27 :=
  BillBox.done ⟨5,234904659000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((7,0,1,3),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨185,252,80,80,38,80,161⟩,5⟩,[⟨⟨150,204,66,66,31,64,129⟩,2⟩],[⟨⟨172,234,76,76,35,71,143⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨182,248,80,80,37,61,185⟩,12⟩,[⟨⟨149,203,65,65,30,48,146⟩,7⟩, ⟨⟨129,176,55,55,25,41,125⟩,4⟩],[⟨⟨182,248,80,80,37,61,185⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨184,251,80,80,36,52,211⟩,19⟩,[⟨⟨136,185,59,59,27,37,151⟩,9⟩, ⟨⟨113,154,49,49,23,30,123⟩,5⟩],[⟨⟨184,251,80,80,36,52,211⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨173,235,74,74,34,43,219⟩,22⟩,[⟨⟨140,191,61,61,28,33,169⟩,14⟩, ⟨⟨111,152,47,47,22,24,124⟩,7⟩],[⟨⟨173,235,74,74,34,43,219⟩,22⟩],5⟩
def t5 : Pass := ⟨⟨⟨172,234,74,74,34,39,239⟩,27⟩,[⟨⟨138,188,60,60,27,29,179⟩,17⟩, ⟨⟨110,150,47,47,21,21,131⟩,9⟩],[⟨⟨184,251,79,79,36,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,45,45,21,19,139⟩,10⟩,[⟨⟨103,140,43,43,20,18,132⟩,9⟩, ⟨⟨95,130,40,40,18,17,125⟩,7⟩],[⟨⟨188,255,81,81,37,34,244⟩,37⟩],7⟩
def t7 : Pass := ⟨⟨⟨126,172,55,55,25,21,175⟩,19⟩,[⟨⟨112,153,48,48,22,19,159⟩,14⟩, ⟨⟨103,140,44,44,20,17,143⟩,11⟩],[⟨⟨185,252,81,81,37,31,255⟩,41⟩],9⟩
def t8 : Pass := ⟨⟨⟨121,165,52,52,24,17,179⟩,21⟩,[⟨⟨111,151,47,47,21,16,169⟩,17⟩, ⟨⟨103,140,44,44,20,14,149⟩,14⟩],[⟨⟨184,251,80,80,36,24,249⟩,48⟩],11⟩
def t9 : Pass := ⟨⟨⟨112,153,47,47,20,14,179⟩,20⟩,[⟨⟨104,142,44,44,20,13,167⟩,17⟩, ⟨⟨96,131,41,41,19,12,155⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨105,143,44,44,18,12,168⟩,18⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨95,130,40,40,18,9,169⟩,18⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨87,119,36,36,16,7,159⟩,16⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨88,120,37,37,17,6,160⟩,18⟩,[⟨⟨86,117,36,36,16,6,160⟩,17⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,33,33,15,5,161⟩,15⟩,[⟨⟨79,108,32,32,14,5,161⟩,14⟩],[],34⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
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
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c14 : Credit W b D 34 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 5207317000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 8137041000000000 := .hop (s := t13) (t := 5207317000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 10473917000000000 := .hop (s := t12) (t := 8137041000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 13195032000000000 := .hop (s := t11) (t := 10473917000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 17876689000000000 := .hop (s := t10) (t := 13195032000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 11 19417462000000000 := .hop (s := t9) (t := 17876689000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 23406952000000000 := .hop (s := t8) (t := 19417462000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 28510260000000000 := .hop (s := t7) (t := 23406952000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 31954076000000000 := .hop (s := t6) (t := 28510260000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 38493165000000000 := .hop (s := t5) (t := 31954076000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 46614200000000000 := .hop (s := t4) (t := 38493165000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 57932789000000000 := .hop (s := t3) (t := 46614200000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 75124872000000000 := .hop (s := t2) (t := 57932789000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 114134293000000000 := .hop (s := t1) (t := 75124872000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 114134293000000000 219307659000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 219307659000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 151)
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 75)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 49)
  (ReserveAt.byD (x₀ := 227)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 25)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 227)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 189)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 189)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 208)
  (ReserveAt.payBase c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 208)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 61)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 237)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 237)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byD (x₀ := 256)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 41)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 91)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c6 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 47623000000000000 0 0 87 27 :=
  BillBox.done ⟨6,219307659000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank2341

end Koala7049
