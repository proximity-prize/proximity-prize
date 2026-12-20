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
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨186,253,82,82,38,90,180⟩,5⟩,[⟨⟨174,237,76,76,36,90,181⟩,3⟩, ⟨⟨168,228,74,74,35,90,181⟩,2⟩],[⟨⟨186,253,82,82,38,90,180⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨184,251,80,80,38,62,188⟩,12⟩,[⟨⟨163,222,71,71,33,60,182⟩,7⟩, ⟨⟨155,211,67,67,31,60,182⟩,5⟩],[⟨⟨184,251,80,80,38,62,188⟩,12⟩],4⟩
def t3 : Pass := ⟨⟨⟨179,244,78,78,35,39,199⟩,23⟩,[⟨⟨146,199,63,63,29,36,184⟩,11⟩, ⟨⟨133,181,58,58,26,35,179⟩,7⟩],[⟨⟨186,253,81,81,37,44,224⟩,26⟩],5⟩
def t4 : Pass := ⟨⟨⟨171,233,75,75,34,34,209⟩,25⟩,[⟨⟨145,197,63,63,29,29,179⟩,14⟩, ⟨⟨131,178,57,57,26,29,179⟩,9⟩],[⟨⟨187,255,81,81,37,39,239⟩,32⟩],6⟩
def t5 : Pass := ⟨⟨⟨157,214,68,68,30,31,223⟩,22⟩,[⟨⟨145,197,63,63,30,26,188⟩,17⟩, ⟨⟨131,179,56,56,26,25,181⟩,11⟩],[⟨⟨187,254,81,81,37,34,244⟩,37⟩],8⟩
def t6 : Pass := ⟨⟨⟨151,206,65,65,29,23,215⟩,25⟩,[⟨⟨135,184,58,58,27,21,197⟩,17⟩, ⟨⟨129,176,55,55,25,20,188⟩,14⟩],[⟨⟨187,255,80,80,37,27,251⟩,45⟩],11⟩
def t7 : Pass := ⟨⟨⟨141,192,61,61,27,17,215⟩,26⟩,[⟨⟨132,180,57,57,26,16,203⟩,21⟩, ⟨⟨125,170,54,54,25,15,191⟩,17⟩],[⟨⟨187,254,81,81,38,20,251⟩,55⟩],14⟩
def t8 : Pass := ⟨⟨⟨132,180,57,57,25,14,224⟩,25⟩,[⟨⟨125,170,54,54,25,13,209⟩,21⟩],[],16⟩
def t9 : Pass := ⟨⟨⟨128,175,55,55,25,12,220⟩,25⟩,[⟨⟨123,168,52,52,24,12,220⟩,21⟩],[],18⟩
def t10 : Pass := ⟨⟨⟨124,169,53,53,24,10,207⟩,24⟩,[],[],20⟩
def t11 : Pass := ⟨⟨⟨124,169,53,53,26,10,230⟩,26⟩,[],[],23⟩
def t12 : Pass := ⟨⟨⟨133,181,57,57,26,9,239⟩,35⟩,[],[],29⟩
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
theorem c12 : Credit W b D 29 0 := .last (by decide +kernel)
private theorem c11 : Credit W b D 23 8185245798000000 := .hop (s := t12) (t := 0) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 20 12731652558000000 := .hop (s := t11) (t := 8185245798000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 18 15992997815000000 := .hop (s := t10) (t := 12731652558000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 16 19927842752000000 := .hop (s := t9) (t := 15992997815000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 14 24414831043000000 := .hop (s := t8) (t := 19927842752000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 11 32931192626000000 := .hop (s := t7) (t := 24414831043000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 8 44504947159000000 := .hop (s := t6) (t := 32931192626000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 6 56030393223000000 := .hop (s := t5) (t := 44504947159000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 5 64444097332000000 := .hop (s := t4) (t := 56030393223000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 4 75310828558000000 := .hop (s := t3) (t := 64444097332000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 112944283670000000 := .hop (s := t2) (t := 75310828558000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 158749841258000000 := .hop (s := t1) (t := 112944283670000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 158749841258000000 254772373975000000 := by decide +kernel
theorem boxes : Reserve W b D 1 254772373975000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 50)
    (Reserve.byW (x₀ := 26)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 152)
        (Reserve.free (by decide +kernel))
        (Reserve.byW (x₀ := 38)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
    (Reserve.byD (x₀ := 152)
      (Reserve.byD (x₀ := 76)
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 114)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 75)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 75)
        (Reserve.byD (x₀ := 228)
          (Reserve.byW (x₀ := 63)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 63)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 69)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 266)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 228)
          (Reserve.byD (x₀ := 190)
            (Reserve.byW (x₀ := 87)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 87)
              (Reserve.byW (x₀ := 81)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 209)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 93)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c12 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 87)
            (Reserve.byD (x₀ := 266)
              (Reserve.byW (x₀ := 81)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 247)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 81)
                (Reserve.byD (x₀ := 285)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 285)
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))
            (Reserve.byD (x₀ := 266)
              (Reserve.byW (x₀ := 93)
                (Reserve.byD (x₀ := 247)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 90)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 257)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))
                (Reserve.pay c12 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 93)
                (Reserve.byD (x₀ := 285)
                  (Reserve.byW (x₀ := 90)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 276)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c5 (by decide +kernel) (by decide +kernel))))
                  (Reserve.byW (x₀ := 90)
                    (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 295)
                      (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))
                (Reserve.pay c12 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 0 0 0 136 43 :=
  BillBox.done ⟨5,254772373975000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
end Bank1181

end Koala7049
