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
namespace Route4
def v : Class4 := ((9,0,2,4),0)
namespace SL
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
theorem std : Standard W b D 1 114134293000000000 206268433000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 206268433000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 148)
  (ReserveAt.byW (x₀ := 47)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 74)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.byD (x₀ := 111)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 111)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 47)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 24)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 167)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 213)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 213)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.byW (x₀ := 73)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 283)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 292)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.byD (x₀ := 292)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 292)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 64052000000000000 0 0 87 12 :=
  BillBox.done ⟨6,206268433000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SL
namespace SR
def W := fitWindow W0 0 13 6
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
private theorem c13 : Credit W b D 26 4825125000000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 7553334000000000 := .hop (s := t13) (t := 4825125000000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 9727033000000000 := .hop (s := t12) (t := 7553334000000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 12269703000000000 := .hop (s := t11) (t := 9727033000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 16901611000000000 := .hop (s := t10) (t := 12269703000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 11 18396420000000000 := .hop (s := t9) (t := 16901611000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 22368589000000000 := .hop (s := t8) (t := 18396420000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 27463662000000000 := .hop (s := t7) (t := 22368589000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 30702813000000000 := .hop (s := t6) (t := 27463662000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 36980126000000000 := .hop (s := t5) (t := 30702813000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 44721460000000000 := .hop (s := t4) (t := 36980126000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 55563475000000000 := .hop (s := t3) (t := 44721460000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 72755532000000000 := .hop (s := t2) (t := 55563475000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 110340414000000000 := .hop (s := t1) (t := 72755532000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 110340414000000000 202878659000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 202878659000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 148)
  (ReserveAt.byW (x₀ := 47)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 74)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 47)
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 24)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 24)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 222)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 185)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 167)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.payBase c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 204)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 59)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 259)
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 246)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 241)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 232)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 85)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 82)
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 79)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 287)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 278)
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.byD (x₀ := 268)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 88)
  (ReserveAt.byU (x₀ := 39)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.empty (by decide)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c6 (by decide +kernel) (by decide +kernel)))))))))))
theorem paid : Plane W0 v 64052000000000000 0 13 87 27 :=
  BillBox.done ⟨6,202878659000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SR
theorem paid : Plane W0 v 64052000000000000 0 0 87 27 :=
  Plane.byW 12 SL.paid SR.paid
end Route4
end Bank2341

end Koala7049
