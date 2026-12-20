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
def t1 : Pass := ⟨⟨⟨174,237,76,76,36,78,157⟩,4⟩,[⟨⟨164,223,72,72,34,72,145⟩,3⟩, ⟨⟨155,211,67,67,31,72,145⟩,2⟩],[⟨⟨174,237,76,76,36,78,157⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨176,240,76,76,35,59,179⟩,11⟩,[⟨⟨138,188,60,60,27,45,137⟩,5⟩, ⟨⟨124,169,54,54,25,42,128⟩,3⟩],[⟨⟨176,240,76,76,35,59,179⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨182,248,79,79,36,47,191⟩,19⟩,[⟨⟨138,188,59,59,27,36,147⟩,9⟩, ⟨⟨117,160,50,50,24,32,131⟩,5⟩],[⟨⟨182,248,79,79,36,47,191⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨184,251,80,80,36,43,219⟩,26⟩,[⟨⟨142,194,61,61,28,33,169⟩,14⟩, ⟨⟨114,155,49,49,22,25,129⟩,7⟩],[⟨⟨184,251,80,80,36,43,219⟩,26⟩],5⟩
def t5 : Pass := ⟨⟨⟨182,248,79,79,36,38,233⟩,31⟩,[⟨⟨140,191,60,60,28,28,173⟩,17⟩, ⟨⟨113,154,48,48,22,22,137⟩,9⟩],[⟨⟨182,248,79,79,36,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨122,166,52,52,24,22,160⟩,14⟩,[⟨⟨112,153,48,48,22,20,146⟩,11⟩, ⟨⟨106,144,45,45,21,19,139⟩,9⟩],[⟨⟨183,250,78,78,36,34,244⟩,36⟩],8⟩
def t7 : Pass := ⟨⟨⟨114,155,48,48,22,17,161⟩,15⟩,[⟨⟨111,151,47,47,21,17,161⟩,14⟩, ⟨⟨103,141,43,43,20,16,152⟩,11⟩],[⟨⟨184,251,79,79,36,27,251⟩,45⟩],9⟩
def t8 : Pass := ⟨⟨⟨112,153,47,47,22,16,169⟩,16⟩,[⟨⟨107,146,45,45,20,15,159⟩,14⟩, ⟨⟨98,134,42,42,19,14,149⟩,11⟩],[⟨⟨183,249,79,79,36,24,249⟩,48⟩],10⟩
def t9 : Pass := ⟨⟨⟨123,168,52,52,22,16,186⟩,22⟩,[⟨⟨110,150,47,47,21,14,164⟩,17⟩, ⟨⟨103,140,44,44,20,13,153⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨113,154,47,47,20,13,181⟩,20⟩,[⟨⟨105,143,44,44,20,12,168⟩,17⟩],[],14⟩
def t11 : Pass := ⟨⟨⟨106,144,44,44,19,11,179⟩,19⟩,[],[],17⟩
def t12 : Pass := ⟨⟨⟨103,141,43,43,20,9,179⟩,21⟩,[],[],20⟩
def t13 : Pass := ⟨⟨⟨94,128,39,39,18,7,166⟩,18⟩,[],[],23⟩
def t14 : Pass := ⟨⟨⟨90,123,38,38,17,6,167⟩,18⟩,[⟨⟨89,121,37,37,17,6,167⟩,17⟩],[],26⟩
def t15 : Pass := ⟨⟨⟨93,127,39,39,17,6,188⟩,21⟩,[],[],30⟩
def t16 : Pass := ⟨⟨⟨83,113,34,34,16,5,184⟩,16⟩,[],[],35⟩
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
theorem c16 : Credit W b D 35 0 := .last (by decide +kernel)
private theorem c15 : Credit W b D 30 3430879844000000 := .hop (s := t16) (t := 0) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 26 6358948296000000 := .hop (s := t15) (t := 3430879844000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 23 8745555540000000 := .hop (s := t14) (t := 6358948296000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 20 11359893825000000 := .hop (s := t13) (t := 8745555540000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 17 14289269485000000 := .hop (s := t12) (t := 11359893825000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 14 17698057478000000 := .hop (s := t11) (t := 14289269485000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 20670088045000000 := .hop (s := t10) (t := 17698057478000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 24509477904000000 := .hop (s := t9) (t := 20670088045000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 26748827927000000 := .hop (s := t8) (t := 24509477904000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 29224582069000000 := .hop (s := t7) (t := 26748827927000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 35110899543000000 := .hop (s := t6) (t := 29224582069000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 44264519082000000 := .hop (s := t5) (t := 35110899543000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 55320718955000000 := .hop (s := t4) (t := 44264519082000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 69825811923000000 := .hop (s := t3) (t := 55320718955000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 90737699033000000 := .hop (s := t2) (t := 69825811923000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 137237894110000000 := .hop (s := t1) (t := 90737699033000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 137237894110000000 266169664717000000 := by decide +kernel
theorem boxes : Reserve W b D 1 266169664717000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 47)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 142)
      (Reserve.byW (x₀ := 70)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 70)
        (Reserve.byD (x₀ := 213)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 59)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 249)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 213)
          (Reserve.byD (x₀ := 178)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 81)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 81)
            (Reserve.byD (x₀ := 249)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 76)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 249)
              (Reserve.byW (x₀ := 87)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 87)
                (Reserve.byD (x₀ := 267)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 0 0 0 94 29 :=
  BillBox.done ⟨5,266169664717000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((4,0,1,2),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨174,237,76,76,36,78,157⟩,4⟩,[⟨⟨164,223,72,72,34,72,145⟩,3⟩, ⟨⟨155,211,67,67,31,72,145⟩,2⟩],[⟨⟨174,237,76,76,36,78,157⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨176,240,76,76,35,59,179⟩,11⟩,[⟨⟨138,188,60,60,27,45,137⟩,5⟩, ⟨⟨124,169,54,54,25,42,128⟩,3⟩],[⟨⟨176,240,76,76,35,59,179⟩,11⟩],3⟩
def t3 : Pass := ⟨⟨⟨182,248,79,79,36,47,191⟩,19⟩,[⟨⟨138,188,59,59,27,36,147⟩,9⟩, ⟨⟨117,160,50,50,24,32,131⟩,5⟩],[⟨⟨182,248,79,79,36,47,191⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨184,251,80,80,36,43,219⟩,26⟩,[⟨⟨142,194,61,61,28,33,169⟩,14⟩, ⟨⟨114,155,49,49,22,25,129⟩,7⟩],[⟨⟨184,251,80,80,36,43,219⟩,26⟩],5⟩
def t5 : Pass := ⟨⟨⟨182,248,79,79,36,38,233⟩,31⟩,[⟨⟨140,191,60,60,28,28,173⟩,17⟩, ⟨⟨113,154,48,48,22,22,137⟩,9⟩],[⟨⟨182,248,79,79,36,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨122,166,52,52,24,22,160⟩,14⟩,[⟨⟨112,153,48,48,22,20,146⟩,11⟩, ⟨⟨106,144,45,45,21,19,139⟩,9⟩],[⟨⟨183,250,78,78,36,34,244⟩,36⟩],8⟩
def t7 : Pass := ⟨⟨⟨114,155,48,48,22,17,161⟩,15⟩,[⟨⟨111,151,47,47,21,17,161⟩,14⟩, ⟨⟨103,141,43,43,20,16,152⟩,11⟩],[⟨⟨184,251,79,79,36,27,251⟩,45⟩],9⟩
def t8 : Pass := ⟨⟨⟨112,153,47,47,22,16,169⟩,16⟩,[⟨⟨107,146,45,45,20,15,159⟩,14⟩, ⟨⟨98,134,42,42,19,14,149⟩,11⟩],[⟨⟨183,249,79,79,36,24,249⟩,48⟩],10⟩
def t9 : Pass := ⟨⟨⟨123,168,52,52,22,16,186⟩,22⟩,[⟨⟨110,150,47,47,21,14,164⟩,17⟩, ⟨⟨103,140,44,44,20,13,153⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨113,154,47,47,20,13,181⟩,20⟩,[⟨⟨105,143,44,44,20,12,168⟩,17⟩],[],14⟩
def t11 : Pass := ⟨⟨⟨106,144,44,44,19,11,179⟩,19⟩,[],[],17⟩
def t12 : Pass := ⟨⟨⟨103,141,43,43,20,9,179⟩,21⟩,[],[],20⟩
def t13 : Pass := ⟨⟨⟨94,128,39,39,18,7,166⟩,18⟩,[],[],23⟩
def t14 : Pass := ⟨⟨⟨90,123,38,38,17,6,167⟩,18⟩,[⟨⟨89,121,37,37,17,6,167⟩,17⟩],[],26⟩
def t15 : Pass := ⟨⟨⟨93,127,39,39,17,6,188⟩,21⟩,[],[],30⟩
def t16 : Pass := ⟨⟨⟨83,113,34,34,16,5,184⟩,16⟩,[],[],35⟩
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
theorem c16 : Credit W b D 35 0 := .last (by decide +kernel)
private theorem c15 : Credit W b D 30 3429901271000000 := .hop (s := t16) (t := 0) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 26 6356995648000000 := .hop (s := t15) (t := 3429901271000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 23 8742687079000000 := .hop (s := t14) (t := 6356995648000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 20 11355891652000000 := .hop (s := t13) (t := 8742687079000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 17 14283807006000000 := .hop (s := t12) (t := 11355891652000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 14 17690596881000000 := .hop (s := t11) (t := 14283807006000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 20660513629000000 := .hop (s := t10) (t := 17690596881000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 10 24496719914000000 := .hop (s := t9) (t := 20660513629000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 26733843943000000 := .hop (s := t8) (t := 24496719914000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 29206865464000000 := .hop (s := t7) (t := 26733843943000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 35085879815000000 := .hop (s := t6) (t := 29206865464000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 41786163753000000 := .hop (s := t5) (t := 35085879815000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 50535341605000000 := .hop (s := t4) (t := 41786163753000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 61793124360000000 := .hop (s := t3) (t := 50535341605000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 78877197213000000 := .hop (s := t2) (t := 61793124360000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 121109318560000000 := .hop (s := t1) (t := 78877197213000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 121109318560000000 232989664717000000 := by decide +kernel
theorem boxes : Reserve W b D 1 232989664717000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 138)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 207)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
        (Reserve.byD (x₀ := 207)
          (Reserve.byD (x₀ := 173)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 242)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 242)
              (Reserve.byW (x₀ := 83)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 83)
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 33180000000000000 0 0 94 29 :=
  BillBox.done ⟨6,232989664717000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank2031

end Koala7049
