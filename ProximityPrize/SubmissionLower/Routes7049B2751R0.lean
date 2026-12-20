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
def t1 : Pass := ⟨⟨⟨171,233,74,74,35,79,159⟩,4⟩,[⟨⟨158,215,69,69,33,72,145⟩,3⟩, ⟨⟨146,198,64,64,30,65,131⟩,2⟩],[⟨⟨171,233,74,74,35,79,159⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨180,245,78,78,35,62,188⟩,12⟩,[⟨⟨145,198,62,62,28,49,149⟩,7⟩, ⟨⟨121,165,52,52,24,40,122⟩,4⟩],[⟨⟨180,245,78,78,35,62,188⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨181,246,78,78,35,51,207⟩,19⟩,[⟨⟨130,177,55,55,25,35,143⟩,9⟩, ⟨⟨107,146,45,45,20,29,119⟩,5⟩],[⟨⟨181,246,78,78,35,51,207⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨176,240,75,75,34,41,209⟩,24⟩,[⟨⟨137,187,57,57,26,32,164⟩,14⟩, ⟨⟨104,142,44,44,19,24,124⟩,7⟩],[⟨⟨180,245,77,77,35,41,209⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨175,239,74,74,34,37,227⟩,29⟩,[⟨⟨134,183,56,56,26,28,173⟩,17⟩, ⟨⟨104,142,43,43,20,22,137⟩,9⟩],[⟨⟨178,243,76,76,34,37,227⟩,30⟩],6⟩
def t6 : Pass := ⟨⟨⟨123,168,52,52,23,23,167⟩,17⟩,[⟨⟨103,141,43,43,20,19,139⟩,11⟩, ⟨⟨96,131,40,40,18,17,125⟩,9⟩],[⟨⟨178,243,76,76,35,32,230⟩,35⟩],7⟩
def t7 : Pass := ⟨⟨⟨110,150,46,46,20,18,151⟩,15⟩,[⟨⟨96,131,41,41,19,16,135⟩,11⟩, ⟨⟨90,123,38,38,17,15,127⟩,9⟩],[⟨⟨180,245,77,77,35,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨113,154,47,47,22,17,161⟩,18⟩,[⟨⟨102,140,42,42,19,16,152⟩,14⟩, ⟨⟨92,125,39,39,18,14,134⟩,11⟩],[⟨⟨180,246,77,77,35,27,251⟩,44⟩],9⟩
def t9 : Pass := ⟨⟨⟨112,153,47,47,19,16,169⟩,19⟩,[⟨⟨96,131,41,41,19,13,139⟩,14⟩, ⟨⟨88,120,37,37,17,12,129⟩,11⟩],[],10⟩
def t10 : Pass := ⟨⟨⟨105,143,44,44,18,14,164⟩,18⟩,[⟨⟨93,127,39,39,18,12,142⟩,14⟩],[],11⟩
def t11 : Pass := ⟨⟨⟨100,136,41,41,17,12,155⟩,17⟩,[⟨⟨90,123,38,38,17,11,143⟩,14⟩],[],12⟩
def t12 : Pass := ⟨⟨⟨94,129,39,39,16,10,142⟩,16⟩,[],[],14⟩
def t13 : Pass := ⟨⟨⟨87,119,36,36,15,8,134⟩,15⟩,[],[],16⟩
def t14 : Pass := ⟨⟨⟨85,116,35,35,16,8,152⟩,16⟩,[],[],18⟩
def t15 : Pass := ⟨⟨⟨79,108,32,32,14,6,132⟩,14⟩,[],[],20⟩
def t16 : Pass := ⟨⟨⟨76,104,31,31,14,6,146⟩,14⟩,[],[],23⟩
def t17 : Pass := ⟨⟨⟨72,98,29,29,13,5,143⟩,13⟩,[],[],26⟩
def t18 : Pass := ⟨⟨⟨73,100,30,30,13,5,161⟩,15⟩,[⟨⟨72,98,29,29,13,5,161⟩,14⟩],[],30⟩
def t19 : Pass := ⟨⟨⟨66,90,27,27,12,4,144⟩,12⟩,[],[],34⟩
def t20 : Pass := ⟨⟨⟨66,90,27,27,13,4,165⟩,13⟩,[],[],41⟩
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
theorem c20 : Credit W b D 41 0 := .last (by decide +kernel)
private theorem c19 : Credit W b D 34 3024941657000000 := .hop (s := t20) (t := 0) h20 (by decide +kernel) c20
private theorem c18 : Credit W b D 30 4881639264000000 := .hop (s := t19) (t := 3024941657000000) h19 (by decide +kernel) c19
private theorem c17 : Credit W b D 26 6825542603000000 := .hop (s := t18) (t := 4881639264000000) h18 (by decide +kernel) c18
private theorem c16 : Credit W b D 23 8399762311000000 := .hop (s := t17) (t := 6825542603000000) h17 (by decide +kernel) c17
private theorem c15 : Credit W b D 20 10129696946000000 := .hop (s := t16) (t := 8399762311000000) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 18 11386711605000000 := .hop (s := t15) (t := 10129696946000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 16 12772171528000000 := .hop (s := t14) (t := 11386711605000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 14 14337070342000000 := .hop (s := t13) (t := 12772171528000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 12 16234293562000000 := .hop (s := t12) (t := 14337070342000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 11 17376875560000000 := .hop (s := t11) (t := 16234293562000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 10 18808359437000000 := .hop (s := t10) (t := 17376875560000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 9 20480819788000000 := .hop (s := t9) (t := 18808359437000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 22320822304000000 := .hop (s := t8) (t := 20480819788000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 24439576199000000 := .hop (s := t7) (t := 22320822304000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 27144649146000000 := .hop (s := t6) (t := 24439576199000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 35746834876000000 := .hop (s := t5) (t := 27144649146000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 46236397187000000 := .hop (s := t4) (t := 35746834876000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 60400355222000000 := .hop (s := t3) (t := 46236397187000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 81721247941000000 := .hop (s := t2) (t := 60400355222000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 131554205717000000 := .hop (s := t1) (t := 81721247941000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 131554205717000000 269210854831000000 := by decide +kernel
theorem boxes : Reserve W b D 1 269210854831000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 48)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 145)
      (Reserve.byW (x₀ := 71)
        (Reserve.free (by decide +kernel))
        (Reserve.byD (x₀ := 72)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 71)
        (Reserve.byD (x₀ := 218)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 60)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 254)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 218)
          (Reserve.byD (x₀ := 182)
            (Reserve.byW (x₀ := 83)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 83)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 83)
            (Reserve.byD (x₀ := 254)
              (Reserve.byW (x₀ := 77)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 77)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 272)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 254)
              (Reserve.byW (x₀ := 89)
                (Reserve.byD (x₀ := 236)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 89)
                (Reserve.byD (x₀ := 272)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 272)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 0 0 0 71 22 :=
  BillBox.done ⟨5,269210854831000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((3,0,1,2),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨171,233,74,74,35,79,159⟩,4⟩,[⟨⟨158,215,69,69,33,72,145⟩,3⟩, ⟨⟨146,198,64,64,30,65,131⟩,2⟩],[⟨⟨171,233,74,74,35,79,159⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨180,245,78,78,35,62,188⟩,12⟩,[⟨⟨145,198,62,62,28,49,149⟩,7⟩, ⟨⟨121,165,52,52,24,40,122⟩,4⟩],[⟨⟨180,245,78,78,35,62,188⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨181,246,78,78,35,51,207⟩,19⟩,[⟨⟨130,177,55,55,25,35,143⟩,9⟩, ⟨⟨107,146,45,45,20,29,119⟩,5⟩],[⟨⟨181,246,78,78,35,51,207⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨176,240,75,75,34,41,209⟩,24⟩,[⟨⟨137,187,57,57,26,32,164⟩,14⟩, ⟨⟨104,142,44,44,19,24,124⟩,7⟩],[⟨⟨180,245,77,77,35,41,209⟩,25⟩],5⟩
def t5 : Pass := ⟨⟨⟨175,239,74,74,34,37,227⟩,29⟩,[⟨⟨134,183,56,56,26,28,173⟩,17⟩, ⟨⟨104,142,43,43,20,22,137⟩,9⟩],[⟨⟨178,243,76,76,34,37,227⟩,30⟩],6⟩
def t6 : Pass := ⟨⟨⟨123,168,52,52,23,23,167⟩,17⟩,[⟨⟨103,141,43,43,20,19,139⟩,11⟩, ⟨⟨96,131,40,40,18,17,125⟩,9⟩],[⟨⟨178,243,76,76,35,32,230⟩,35⟩],7⟩
def t7 : Pass := ⟨⟨⟨110,150,46,46,20,18,151⟩,15⟩,[⟨⟨96,131,41,41,19,16,135⟩,11⟩, ⟨⟨90,123,38,38,17,15,127⟩,9⟩],[⟨⟨180,245,77,77,35,31,255⟩,40⟩],8⟩
def t8 : Pass := ⟨⟨⟨113,154,47,47,22,17,161⟩,18⟩,[⟨⟨102,140,42,42,19,16,152⟩,14⟩, ⟨⟨92,125,39,39,18,14,134⟩,11⟩],[⟨⟨180,246,77,77,35,27,251⟩,44⟩],9⟩
def t9 : Pass := ⟨⟨⟨112,153,47,47,19,16,169⟩,19⟩,[⟨⟨96,131,41,41,19,13,139⟩,14⟩, ⟨⟨88,120,37,37,17,12,129⟩,11⟩],[],10⟩
def t10 : Pass := ⟨⟨⟨105,143,44,44,18,14,164⟩,18⟩,[⟨⟨93,127,39,39,18,12,142⟩,14⟩],[],11⟩
def t11 : Pass := ⟨⟨⟨100,136,41,41,17,12,155⟩,17⟩,[⟨⟨90,123,38,38,17,11,143⟩,14⟩],[],12⟩
def t12 : Pass := ⟨⟨⟨94,129,39,39,16,10,142⟩,16⟩,[],[],14⟩
def t13 : Pass := ⟨⟨⟨87,119,36,36,15,8,134⟩,15⟩,[],[],16⟩
def t14 : Pass := ⟨⟨⟨85,116,35,35,16,8,152⟩,16⟩,[],[],18⟩
def t15 : Pass := ⟨⟨⟨79,108,32,32,14,6,132⟩,14⟩,[],[],20⟩
def t16 : Pass := ⟨⟨⟨76,104,31,31,14,6,146⟩,14⟩,[],[],23⟩
def t17 : Pass := ⟨⟨⟨72,98,29,29,13,5,143⟩,13⟩,[],[],26⟩
def t18 : Pass := ⟨⟨⟨73,100,30,30,13,5,161⟩,15⟩,[⟨⟨72,98,29,29,13,5,161⟩,14⟩],[],30⟩
def t19 : Pass := ⟨⟨⟨66,90,27,27,12,4,144⟩,12⟩,[],[],34⟩
def t20 : Pass := ⟨⟨⟨66,90,27,27,13,4,165⟩,13⟩,[],[],41⟩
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
theorem c20 : Credit W b D 41 0 := .last (by decide +kernel)
private theorem c19 : Credit W b D 34 3024204945000000 := .hop (s := t20) (t := 0) h20 (by decide +kernel) c20
private theorem c18 : Credit W b D 30 4880357426000000 := .hop (s := t19) (t := 3024204945000000) h19 (by decide +kernel) c19
private theorem c17 : Credit W b D 26 6823614090000000 := .hop (s := t18) (t := 4880357426000000) h18 (by decide +kernel) c18
private theorem c16 : Credit W b D 23 8397229723000000 := .hop (s := t17) (t := 6823614090000000) h17 (by decide +kernel) c17
private theorem c15 : Credit W b D 20 10126414170000000 := .hop (s := t16) (t := 8397229723000000) h16 (by decide +kernel) c16
private theorem c14 : Credit W b D 18 11382802202000000 := .hop (s := t15) (t := 10126414170000000) h15 (by decide +kernel) c15
private theorem c13 : Credit W b D 16 12767494981000000 := .hop (s := t14) (t := 11382802202000000) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 14 14331419388000000 := .hop (s := t13) (t := 12767494981000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 12 16227293231000000 := .hop (s := t12) (t := 14331419388000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 11 17368927815000000 := .hop (s := t11) (t := 16227293231000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 10 18799117403000000 := .hop (s := t10) (t := 17368927815000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 9 20469915268000000 := .hop (s := t9) (t := 18799117403000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 8 22307886877000000 := .hop (s := t8) (t := 20469915268000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 24424012045000000 := .hop (s := t7) (t := 22307886877000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 27125253443000000 := .hop (s := t6) (t := 24424012045000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 35713244148000000 := .hop (s := t5) (t := 27125253443000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 46182076099000000 := .hop (s := t4) (t := 35713244148000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 59440797386000000 := .hop (s := t3) (t := 46182076099000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 79065026874000000 := .hop (s := t2) (t := 59440797386000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 126237152741000000 := .hop (s := t1) (t := 79065026874000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 126237152741000000 246590854831000000 := by decide +kernel
theorem boxes : Reserve W b D 1 246590854831000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 46)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 142)
      (Reserve.byW (x₀ := 68)
        (Reserve.free (by decide +kernel))
        (Reserve.byD (x₀ := 71)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 68)
        (Reserve.byD (x₀ := 213)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 57)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 249)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 213)
          (Reserve.byD (x₀ := 178)
            (Reserve.byW (x₀ := 79)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 79)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 196)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 79)
            (Reserve.byD (x₀ := 249)
              (Reserve.byW (x₀ := 74)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 74)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 249)
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 231)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 231)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 267)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 267)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 22620000000000000 0 0 71 22 :=
  BillBox.done ⟨6,246590854831000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank2751

end Koala7049
