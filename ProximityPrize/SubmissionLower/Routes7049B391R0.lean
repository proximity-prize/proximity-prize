import ProximityPrize.SubmissionLower.Window7049B391

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank391
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨211,287,93,93,43,57,231⟩,32⟩,[],[⟨⟨228,310,100,100,45,57,231⟩,45⟩],25⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c1 : Credit W b D 25 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 146723971000000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 146723971000000000 243040880000000000 := by decide +kernel
theorem boxes : Reserve W b D 3 243040880000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 153)
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 76)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 115)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 192)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 173)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 211)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.byD (x₀ := 221)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.byD (x₀ := 240)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 288)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
theorem paid : Plane W0 v 0 0 0 214 43 :=
  BillBox.done ⟨5,243040880000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 44 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨211,287,93,93,43,57,231⟩,32⟩,[⟨⟨202,275,89,89,41,58,235⟩,26⟩],[⟨⟨228,310,100,100,45,57,231⟩,45⟩],25⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe1, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
theorem c1 : Credit W b D 25 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 153770549000000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 153770549000000000 237131235000000000 := by decide +kernel
theorem boxes : Reserve W b D 3 237131235000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 153)
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 76)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 115)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 192)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byW (x₀ := 39)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 192)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.byD (x₀ := 173)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 173)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.byD (x₀ := 211)
  (ReserveAt.byW (x₀ := 58)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byD (x₀ := 211)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.byW (x₀ := 70)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 288)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
theorem paid : Plane W0 v 0 0 44 126 69 :=
  BillBox.done ⟨5,237131235000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
namespace Route2
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 127 44 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨211,287,93,93,43,57,231⟩,32⟩,[⟨⟨202,275,89,89,41,58,235⟩,26⟩],[⟨⟨228,310,100,100,45,57,231⟩,45⟩],25⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe1, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
theorem c1 : Credit W b D 25 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 140377874000000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 140377874000000000 226681418000000000 := by decide +kernel
theorem boxes : Reserve W b D 3 226681418000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 153)
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 76)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 115)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 192)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 192)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 173)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 211)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 288)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
theorem paid : Plane W0 v 0 127 44 214 55 :=
  BillBox.done ⟨6,226681418000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 127 56 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨211,287,93,93,43,57,231⟩,32⟩,[⟨⟨202,275,89,89,41,58,235⟩,26⟩],[⟨⟨228,310,100,100,45,57,231⟩,45⟩],25⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe1, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
theorem c1 : Credit W b D 25 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 135266404000000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 135266404000000000 224424421000000000 := by decide +kernel
theorem boxes : Reserve W b D 3 224424421000000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  (ReserveAt.byD (x₀ := 153)
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 76)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 115)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.byW (x₀ := 51)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 192)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 26)
  (ReserveAt.free (by decide +kernel))
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.peel0 false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 230)
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 192)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c0 (by decide +kernel) (by decide +kernel))
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byD (x₀ := 211)
  (ReserveAt.payBase c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))
  (ReserveAt.byW (x₀ := 76)
  (ReserveAt.byD (x₀ := 269)
  (ReserveAt.shield (2 : Fin 3) false c0 (by decide +kernel)
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.byD (x₀ := 250)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))
  (ReserveAt.byW (x₀ := 64)
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel))))
  (ReserveAt.pay c1 (by decide +kernel) (by decide +kernel)))))))
theorem paid : Plane W0 v 0 127 56 160 69 :=
  BillBox.done ⟨6,224424421000000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank391

end Koala7049
