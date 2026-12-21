import ProximityPrize.SubmissionLower.Window7049B1181

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank1181
namespace Route0
def v : Class4 := ((0,0,0,0),0)
namespace SL
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨188,255,83,83,39,80,161⟩,5⟩,[⟨⟨176,239,77,77,36,80,161⟩,3⟩, ⟨⟨170,231,74,74,35,80,161⟩,2⟩],[⟨⟨188,255,83,83,39,80,161⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨187,254,82,82,38,57,173⟩,12⟩,[⟨⟨167,227,73,73,34,60,182⟩,7⟩, ⟨⟨157,214,68,68,32,55,167⟩,5⟩],[⟨⟨187,254,82,82,38,57,173⟩,12⟩],4⟩
def t3 : Pass := ⟨⟨⟨184,250,80,80,36,39,199⟩,23⟩,[⟨⟨149,203,65,65,30,36,184⟩,11⟩, ⟨⟨135,184,58,58,27,32,164⟩,7⟩],[⟨⟨190,259,83,83,38,44,224⟩,26⟩],5⟩
def t4 : Pass := ⟨⟨⟨175,238,76,76,35,34,209⟩,25⟩,[⟨⟨148,202,64,64,29,29,179⟩,14⟩, ⟨⟨133,181,58,58,26,29,179⟩,9⟩],[⟨⟨190,259,83,83,38,39,239⟩,32⟩],6⟩
def t5 : Pass := ⟨⟨⟨160,218,69,69,31,31,223⟩,22⟩,[⟨⟨148,202,64,64,30,26,188⟩,17⟩, ⟨⟨133,181,57,57,26,25,181⟩,11⟩],[⟨⟨191,260,83,83,37,34,244⟩,37⟩],8⟩
def t6 : Pass := ⟨⟨⟨153,209,66,66,30,23,215⟩,25⟩,[⟨⟨138,188,59,59,27,21,197⟩,17⟩, ⟨⟨130,177,57,57,26,20,188⟩,14⟩],[⟨⟨189,257,82,82,38,27,251⟩,45⟩],11⟩
def t7 : Pass := ⟨⟨⟨145,198,62,62,28,17,215⟩,26⟩,[⟨⟨134,182,58,58,27,16,203⟩,21⟩, ⟨⟨127,173,55,55,26,15,191⟩,17⟩],[⟨⟨189,257,83,83,39,20,251⟩,55⟩],14⟩
def t8 : Pass := ⟨⟨⟨135,184,58,58,25,14,224⟩,25⟩,[⟨⟨128,175,55,55,25,13,209⟩,21⟩],[],16⟩
def t9 : Pass := ⟨⟨⟨131,178,56,56,25,12,220⟩,25⟩,[⟨⟨124,169,53,53,24,12,220⟩,21⟩],[],18⟩
def t10 : Pass := ⟨⟨⟨126,172,54,54,24,10,208⟩,24⟩,[],[],20⟩
def t11 : Pass := ⟨⟨⟨127,173,55,55,26,10,230⟩,26⟩,[],[],23⟩
def t12 : Pass := ⟨⟨⟨134,183,58,58,27,9,239⟩,35⟩,[],[],33⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c12 : Credit W b D 33 0 := .last (by decide +kernel)
private theorem c11 : Credit W b D 23 14113618000000000 := .hop (s := t12) (t := 0) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 20 19038286000000000 := .hop (s := t11) (t := 14113618000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 18 22445600000000000 := .hop (s := t10) (t := 19038286000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 16 26546239000000000 := .hop (s := t9) (t := 22445600000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 14 31295490000000000 := .hop (s := t8) (t := 26546239000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 11 40234551000000000 := .hop (s := t7) (t := 31295490000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 8 52434479000000000 := .hop (s := t6) (t := 40234551000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 6 64395840000000000 := .hop (s := t5) (t := 52434479000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 5 73229883000000000 := .hop (s := t4) (t := 64395840000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 4 84691615000000000 := .hop (s := t3) (t := 73229883000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 124285975000000000 := .hop (s := t2) (t := 84691615000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 171071807000000000 := .hop (s := t1) (t := 124285975000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 171071807000000000 267558001000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 267558001000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 156)
  (ReserveAt.byW (x₀ := 52)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 78)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 52)
  (ReserveAt.byD (x₀ := 235)
  (ReserveAt.byW (x₀ := 27)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 27)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 235)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.byD (x₀ := 196)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 216)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 196)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 216)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 216)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 245)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 245)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 286)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 286)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 286)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 0 0 0 136 19 :=
  BillBox.done ⟨5,267558001000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SL
namespace SR
def W := fitWindow W0 0 20 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨188,255,83,83,39,80,161⟩,5⟩,[⟨⟨176,239,77,77,36,80,161⟩,3⟩, ⟨⟨170,231,74,74,35,80,161⟩,2⟩],[⟨⟨188,255,83,83,39,80,161⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨187,254,82,82,38,57,173⟩,12⟩,[⟨⟨167,227,73,73,34,60,182⟩,7⟩, ⟨⟨157,214,68,68,32,55,167⟩,5⟩],[⟨⟨187,254,82,82,38,57,173⟩,12⟩],4⟩
def t3 : Pass := ⟨⟨⟨184,250,80,80,36,39,199⟩,23⟩,[⟨⟨149,203,65,65,30,36,184⟩,11⟩, ⟨⟨135,184,58,58,27,32,164⟩,7⟩],[⟨⟨190,259,83,83,38,44,224⟩,26⟩],5⟩
def t4 : Pass := ⟨⟨⟨175,238,76,76,35,34,209⟩,25⟩,[⟨⟨148,202,64,64,29,29,179⟩,14⟩, ⟨⟨133,181,58,58,26,29,179⟩,9⟩],[⟨⟨190,259,83,83,38,39,239⟩,32⟩],6⟩
def t5 : Pass := ⟨⟨⟨160,218,69,69,31,31,223⟩,22⟩,[⟨⟨148,202,64,64,30,26,188⟩,17⟩, ⟨⟨133,181,57,57,26,25,181⟩,11⟩],[⟨⟨191,260,83,83,37,34,244⟩,37⟩],8⟩
def t6 : Pass := ⟨⟨⟨153,209,66,66,30,23,215⟩,25⟩,[⟨⟨138,188,59,59,27,21,197⟩,17⟩, ⟨⟨130,177,57,57,26,20,188⟩,14⟩],[⟨⟨189,257,82,82,38,27,251⟩,45⟩],11⟩
def t7 : Pass := ⟨⟨⟨145,198,62,62,28,17,215⟩,26⟩,[⟨⟨134,182,58,58,27,16,203⟩,21⟩, ⟨⟨127,173,55,55,26,15,191⟩,17⟩],[⟨⟨189,257,83,83,39,20,251⟩,55⟩],14⟩
def t8 : Pass := ⟨⟨⟨135,184,58,58,25,14,224⟩,25⟩,[⟨⟨128,175,55,55,25,13,209⟩,21⟩],[],16⟩
def t9 : Pass := ⟨⟨⟨131,178,56,56,25,12,220⟩,25⟩,[⟨⟨124,169,53,53,24,12,220⟩,21⟩],[],18⟩
def t10 : Pass := ⟨⟨⟨126,172,54,54,24,10,208⟩,24⟩,[],[],20⟩
def t11 : Pass := ⟨⟨⟨127,173,55,55,26,10,230⟩,26⟩,[],[],23⟩
def t12 : Pass := ⟨⟨⟨134,183,58,58,27,9,239⟩,35⟩,[],[],33⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c12 : Credit W b D 33 0 := .last (by decide +kernel)
private theorem c11 : Credit W b D 23 13142495000000000 := .hop (s := t12) (t := 0) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 20 17813656000000000 := .hop (s := t11) (t := 13142495000000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 18 21162559000000000 := .hop (s := t10) (t := 17813656000000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 16 25006866000000000 := .hop (s := t9) (t := 21162559000000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 14 29727734000000000 := .hop (s := t8) (t := 25006866000000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 11 38401999000000000 := .hop (s := t7) (t := 29727734000000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 8 50583976000000000 := .hop (s := t6) (t := 38401999000000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 6 62427483000000000 := .hop (s := t5) (t := 50583976000000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 5 71261507000000000 := .hop (s := t4) (t := 62427483000000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 4 82668480000000000 := .hop (s := t3) (t := 71261507000000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 122135094000000000 := .hop (s := t2) (t := 82668480000000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 168795913000000000 := .hop (s := t1) (t := 122135094000000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 168795913000000000 254468373000000000 := by decide +kernel
theorem boxes : Reserve W b D 1 254468373000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 156)
  (ReserveAt.byW (x₀ := 52)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 78)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 117)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byW (x₀ := 52)
  (ReserveAt.byD (x₀ := 235)
  (ReserveAt.byW (x₀ := 27)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 27)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 235)
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.byD (x₀ := 196)
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 216)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
  (ReserveAt.byD (x₀ := 196)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.byD (x₀ := 176)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 176)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.byD (x₀ := 216)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 226)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 216)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byW (x₀ := 94)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))))
  (ReserveAt.byW (x₀ := 77)
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 65)
  (ReserveAt.byD (x₀ := 294)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 294)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 71)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 274)
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 245)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 245)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 260)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 260)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byD (x₀ := 255)
  (ReserveAt.byW (x₀ := 96)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 245)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 96)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 265)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.byD (x₀ := 260)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.byD (x₀ := 270)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 90)
  (ReserveAt.byD (x₀ := 294)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 81)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 87)
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 86)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.byW (x₀ := 89)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 84)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c2 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byD (x₀ := 294)
  (ReserveAt.byW (x₀ := 96)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byD (x₀ := 284)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.byD (x₀ := 279)
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c4 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.byD (x₀ := 289)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 96)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byU (x₀ := 43)
  (ReserveAt.byW (x₀ := 93)
  (ReserveAt.pay c5 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c3 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c7 (by decide +kernel) (by decide +kernel))))))))))
theorem paid : Plane W0 v 0 0 20 136 43 :=
  BillBox.done ⟨5,254468373000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end SR
theorem paid : Plane W0 v 0 0 0 136 43 :=
  Plane.byW 19 SL.paid SR.paid
end Route0
end Bank1181

end Koala7049
