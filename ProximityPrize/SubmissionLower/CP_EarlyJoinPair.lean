import ProximityPrize.SubmissionLower.CP_NeckCubicScheduleTable10
import ProximityPrize.SubmissionLower.CP_CubicHelperBand07
import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
import ProximityPrize.SubmissionLower.CP_NeckGraphOnDegree
import ProximityPrize.SubmissionLower.CP_NeckQuadratic
import ProximityPrize.SubmissionLower.CP_NeckQuintAxis
import ProximityPrize.SubmissionLower.CP_NeckRescueCase
import ProximityPrize.SubmissionLower.CP_Batch_HeadLimits_307ea10b8117ff31
import ProximityPrize.SubmissionLower.CP_Batch_LightPacketRates_5267db97e8e24eda
import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescueEngine
set_option Elab.async false

-- merge9 module CP_NeckCubicScheduleTable15
section Merged_CP_NeckCubicScheduleTable15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Research6977.NeckCubicScheduleTable
open NeckCubicScheduleCover

private def plan15 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 726688421026)
        (.splitDeep 32768
          (.row 4 1551104990185)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 721317874910)
                (.splitDeep 40960
                  (.row 8 1024434400520)
                  (.splitShortened 37124
                    (.row 4 1576090700512)
                    (.splitDeep 45056
                      (.row 8 1024227333061)
                      (.splitShortened 38812
                        (.row 3 993851067868)
                        (.splitDeep 47104
                          (.row 8 1024123268390)
                          (.row 3 992059668882)))))))
              (.row 4 1569640521798))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1016852545892)
                (.splitDeep 40960
                  (.row 8 1010098961097)
                  (.splitShortened 50624
                    (.row 8 1013268686036)
                    (.row 6 894864778710))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 4 1567928236088)
                        (.row 9 839876503683))
                      (.row 3 988061674110))
                    (.row 9 836664971081))
                  (.row 4 1559161892117))
                (.splitDeep 57344
                  (.row 8 1009270691264)
                  (.row 9 830241905876)))))))
      (.splitShortened 26999
        (.row 2 1262770773424)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1806131573386)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1557951028243)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1553317145339)
                    (.row 9 829891066180))
                  (.row 4 1547472398562)))
              (.splitShortened 47249
                (.row 5 1794203340064)
                (.row 4 1546259982298))))
          (.row 5 1779518359485))))
    (.row 2 1218824952933)

theorem width15 : ∃ plan : Plan, plan.check 15 full = true :=
  ⟨plan15, by decide +kernel⟩

private def plan16 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.splitDeep 32768
          (.row 0 707202424620)
          (.splitShortened 13499
            (.row 1 752101141685)
            (.row 0 705705508584)))
        (.splitDeep 32768
          (.row 4 1534701096569)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 699976926062)
                (.splitDeep 40960
                  (.splitShortened 37124
                    (.row 3 980507003833)
                    (.row 7 727965417686))
                  (.splitShortened 37124
                    (.row 4 1561352520907)
                    (.splitDeep 45056
                      (.row 8 1010554651187)
                      (.splitShortened 38812
                        (.row 3 978153301661)
                        (.splitDeep 47104
                          (.row 8 1010443648871)
                          (.row 3 976242476077)))))))
              (.row 4 1554472330281))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1002688211543)
                (.splitDeep 40960
                  (.row 8 995484387765)
                  (.splitShortened 50624
                    (.row 8 998865427699)
                    (.row 6 885093623368))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 4 1552645892192)
                        (.row 9 826439463365))
                      (.row 4 1549529521853))
                    (.splitDeep 53248
                      (.row 8 1002467339588)
                      (.row 9 823013828590)))
                  (.row 4 1543295125293))
                (.splitDeep 57344
                  (.row 8 994600899944)
                  (.row 9 816162559042)))))))
      (.splitShortened 26999
        (.row 2 1244925930782)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1790154927240)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1542003537161)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1537060728733)
                    (.row 9 815788330033))
                  (.row 4 1530826332174)))
              (.splitShortened 47249
                (.row 5 1777431478369)
                (.row 4 1529533088159))))
          (.row 5 1761767499091))))
    (.row 2 1198050388945)

theorem width16 : ∃ plan : Plan, plan.check 16 full = true :=
  ⟨plan16, by decide +kernel⟩

private def plan17 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 909897106387)
        (.splitDeep 32768
          (.row 4 1906873072393)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 903810487460)
                (.splitDeep 40960
                  (.row 3 1226693028098)
                  (.splitShortened 37124
                    (.row 4 1935190210740)
                    (.splitDeep 45056
                      (.row 7 933349450638)
                      (.row 3 1226223675193)))))
              (.row 4 1927880008203))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1254322269114)
                (.splitDeep 40960
                  (.row 8 1246668206353)
                  (.splitShortened 50624
                    (.row 8 1250260561281)
                    (.row 6 1100496978271))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 1038176933292)
                      (.row 3 1221692614455))
                    (.row 9 1034537196345))
                  (.row 4 1916004227908))
                (.splitDeep 57344
                  (.row 8 1245729500543)
                  (.row 9 1027257722453)))))))
      (.splitShortened 26999
        (.row 2 1557987772454)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2216509365911)
            (.splitDeep 81920
              (.row 4 1902756135224)
              (.splitShortened 47249
                (.row 5 2202990701490)
                (.row 4 1901382063459))))
          (.row 5 2186347723514))))
    (.row 2 1508182509272)

theorem width17 : ∃ plan : Plan, plan.check 17 full = true :=
  ⟨plan17, by decide +kernel⟩

private def plan18 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 888914193945)
        (.splitDeep 32768
          (.row 4 1890469178777)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 882469538613)
                (.splitDeep 40960
                  (.row 3 1210903444287)
                  (.splitShortened 37124
                    (.row 4 1920452031135)
                    (.splitDeep 45056
                      (.row 8 1249007679358)
                      (.row 3 1210406482388)))))
              (.row 4 1912711816687))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1240157934765)
                (.splitDeep 40960
                  (.row 8 1232053633021)
                  (.splitShortened 50624
                    (.row 8 1235857302943)
                    (.row 6 1090725822928))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 1024739892973)
                      (.row 3 1205608888667))
                    (.row 9 1020886053855))
                  (.row 4 1900137461085))
                (.splitDeep 57344
                  (.row 8 1231059709222)
                  (.row 9 1013178375619)))))))
      (.splitShortened 26999
        (.row 2 1540142929811)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2200532719764)
            (.splitDeep 81920
              (.row 4 1886110068835)
              (.splitShortened 47249
                (.row 5 2186218839794)
                (.row 4 1884655169321))))
          (.row 5 2168596863120))))
    (.row 2 1487407945284)

theorem width18 : ∃ plan : Plan, plan.check 18 full = true :=
  ⟨plan18, by decide +kernel⟩

private def plan19 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 867931281503)
        (.splitDeep 32768
          (.row 4 1874065285162)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 861128589766)
                (.splitDeep 40960
                  (.row 8 1235597282930)
                  (.splitShortened 37124
                    (.row 4 1905713851530)
                    (.splitDeep 45056
                      (.row 8 1235334997483)
                      (.row 3 1194589289584)))))
              (.row 4 1897543625170))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1225993600416)
                (.splitDeep 40960
                  (.row 8 1217439059689)
                  (.splitShortened 50624
                    (.row 8 1221454044606)
                    (.row 6 1080954667586))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 1011302852655)
                      (.row 3 1189525162880))
                    (.row 9 1007234911365))
                  (.row 4 1884270694261))
                (.splitDeep 57344
                  (.row 8 1216389917902)
                  (.row 9 999099028784)))))))
      (.splitShortened 26999
        (.row 2 1522298087169)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2184556073618)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1882736933356)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1876867348354)
                    (.row 9 998654631837))
                  (.row 4 1869464002447)))
              (.splitShortened 47249
                (.row 5 2169446978099)
                (.row 4 1867928275182))))
          (.row 5 2150846002726))))
    (.row 2 1466633381296)

theorem width19 : ∃ plan : Plan, plan.check 19 full = true :=
  ⟨plan19, by decide +kernel⟩

end Research6977.NeckCubicScheduleTable

end Merged_CP_NeckCubicScheduleTable15

-- merge9 module CP_NeckCubicScheduleTable20
section Merged_CP_NeckCubicScheduleTable20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Research6977.NeckCubicScheduleTable
open NeckCubicScheduleCover

private def plan20 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.splitDeep 32768
          (.row 0 848819514103)
          (.splitShortened 13499
            (.row 1 903795555120)
            (.row 0 846948369061)))
        (.splitDeep 32768
          (.row 4 1857661391547)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 839787640918)
                (.splitDeep 40960
                  (.row 8 1221938405553)
                  (.splitShortened 37124
                    (.row 4 1890975671925)
                    (.splitDeep 45056
                      (.row 8 1221662315609)
                      (.row 3 1178772096779)))))
              (.row 4 1882375433654))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1211829266067)
                (.splitDeep 40960
                  (.row 8 1202824486357)
                  (.splitShortened 50624
                    (.row 8 1207050786268)
                    (.row 6 1071183512243))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 997865812336)
                      (.row 3 1173441437092))
                    (.row 9 993583768874))
                  (.row 4 1868403927438))
                (.splitDeep 57344
                  (.row 8 1201720126581)
                  (.row 9 985019681950)))))))
      (.splitShortened 26999
        (.row 2 1504453244526)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2168579427471)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1866789442275)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1860610931748)
                    (.row 9 984551895689))
                  (.row 4 1852817936059)))
              (.splitShortened 47249
                (.row 5 2152675116403)
                (.row 4 1851201381043))))
          (.row 5 2133095142332))))
    (.row 2 1445858817308)

theorem width20 : ∃ plan : Plan, plan.check 20 full = true :=
  ⟨plan20, by decide +kernel⟩

end Research6977.NeckCubicScheduleTable

end Merged_CP_NeckCubicScheduleTable20

-- merge9 module CP_NeckCubicPrice
section Merged_CP_NeckCubicPrice

set_option Elab.async false
set_option autoImplicit false

namespace Checkpoint.NeckCubicPrice
open Finset Polynomial
open K1 (K I)
open K1_14 (jetAt)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_14_3 (SeedField)
open Research6966
open Research6977
open NeckCubicScheduleCover
open NeckCubicScheduleTable

private theorem verified (k : Fin 21) : ∃ plan : Plan, plan.check k.val full=true := by
  fin_cases k <;> first
    | exact width0
    | exact width1
    | exact width2
    | exact width3
    | exact width4
    | exact width5
    | exact width6
    | exact width7
    | exact width8
    | exact width9
    | exact width10
    | exact width11
    | exact width12
    | exact width13
    | exact width14
    | exact width15
    | exact width16
    | exact width17
    | exact width18
    | exact width19
    | exact width20

/-- The numerical windows and both earlier exits bound the whole native
cubic population at the same agreement and height as the packet. -/
theorem count {u : P1.Words} {del : Finset I} {M : LightPacketGeometry.Model u del} {Γ : Finset K}
    (F : LightPacketGeometry.Family M Γ) (lo : 2329≤M.overhead.toNat) (hi : M.overhead.toNat≤2333)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (cubic : G.graphDegree=3) (seed : K1_14_2_2_2_1.seedDegree N.poly≤226)
    (small : PadeNativeQuotient.axis N.poly 1≤20)
    (D : PoleData M.overhead.toNat) (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z)) :
    (MixedCubicNative.OnCubic M F N.poly).card≤budget (PadeNativeQuotient.axis N.poly 1) := by
  let k : Fin 21 := ⟨PadeNativeQuotient.axis N.poly 1,by omega⟩
  obtain ⟨plan,ok⟩ := verified k
  have win := windows k.val plan ok M.overhead.toNat lo hi
  have covers : NeckCubicLinear.price≤budget k.val := by
    unfold budget
    split <;> decide
  exact NeckCubicContact.count F lo hi N gp cubic seed small D nodes res _ covers win

#print axioms count
end Checkpoint.NeckCubicPrice

end Merged_CP_NeckCubicPrice

-- merge9 module CP_NeckCubicSurfacePayment
section Merged_CP_NeckCubicSurfacePayment

set_option Elab.async false
set_option autoImplicit false
namespace Checkpoint.NeckCubicSurfacePayment
open Finset Polynomial
open K1 (I K)
open K1_14 (atMark Equation)
open K1_14_3 (SeedField Surface)
open K1_14_4 (seedDegree)
open K1_14_2_2_2_1 (seedDegree_le)
open K1_14_1 (PoleData nodeL MarkResidues)
open LightPacketGeometry (Model Family OnSurface)
open Research6966 Research6969
open scoped Classical

/-- When the retained ordinate is large, the same labels satisfy both the
surface interpolation bound and the uniform cubic contact bound. -/
theorem count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2333)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (cubic : G.graphDegree=3) (small : K1_14_2_2_2_1.seedDegree N.poly≤32)
    (H : Equation) (hn : H≠0) (grade : 64≤H.natDegree) (cap : H.natDegree≤82)
    (roots : ∀ z∈T, atMark H (M.label z) (F.scalar z)=0)
    (owns : ∀ z∈T, ∃ q : Surface, N.poly∈q.asIdeal ∧ OnSurface F q z)
    (contact : T.card≤45000000000000000) :
    240500000000000000+T.card ≤ DirectionalPrice.markAllowance+
      124918752822840*H.natDegree+1605290827928*seedDegree H := by
  have ord : 2≤G.graphDegree := by omega
  have char : (2*G.graphDegree-1)*32<K1.p := by rw [cubic]; decide
  have fit : 179720≤Fintype.card I := by rw [Fintype.card_fin]; decide
  have surface := NativeSurfaceCount.price_equation F sub hn N gp ord (by decide : 0<32)
    ((seedDegree_le ..).mp small) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char
    (d:=133404) (by omega) (by decide) (by decide) fit (by decide)
    (fun z hz=>by obtain ⟨q,hq,mark⟩ := owns z hz; exact NativeGraphMarks.mark_law N gp hq mark)
    (fun z hz=>roots z hz)
  have rounded := NativeSurfaceCount.round_price surface
  rw [show Fintype.card I=262144 from Fintype.card_fin _,cubic] at rounded
  have weights : (⌈MarkedAdaptive.price 262144 133404 179720*(32:ℕ)⌉₊+4 : ℕ)=12453531 ∧
      (⌈MarkedAdaptive.price 262144 133404 179720*(3-1:ℕ)+
        ((262144-133404:ℕ):ℚ)/(179720-133404:ℕ)⌉₊+4 : ℕ)=778353 := by decide +kernel
  dsimp only at rounded
  rw [weights.1,weights.2] at rounded
  change T.card≤340913029440+H.natDegree*12453531^2+2*seedDegree H*12453531*778353 at rounded
  unfold DirectionalPrice.markAllowance
  omega

#print axioms count
end Checkpoint.NeckCubicSurfacePayment

end Merged_CP_NeckCubicSurfacePayment

-- merge9 module CP_NeckTerminal
section Merged_CP_NeckTerminal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Checkpoint.NeckTerminal
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Equation FX Seeds atMark atX graphEval jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_3 (Parent ProjectedProduct SeedField Surface)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Research6966 Research6969.JointProjection
open LightPacketGeometry (Family Model OnSurface label_injective word)
open DirectionalPrice (localTariff markAllowance ordinateCredit seedCredit)
open CombinedPacket (Cover discount)
open NeckDirectional (count_factor)
open scoped Classical

private abbrev smallX (i : Fin 6) : ℕ := ![0,0,3891731,2724213,1945868,1556695] i
private abbrev smallY (i : Fin 6) : ℕ := ![0,0,778353,1167525,1556698,1945871] i

def smallGraphTariff (i : Fin 6) (e v : ℕ) : ℕ :=
  (2*(i.val+1)-1)*((p+1)*SmallGraph.width i) + e*smallX i^2 + 2*v*smallX i*smallY i

/-- The original geometric terminal banks fix the high-graph windows.
The two numerical checks depend on the new prefix invoice and surveyed
seed bounds. The second check uses the positive graph degree and the
off-graph bound to provide the retained grade floor. -/
structure Arithmetic (fee seedCap axisCap : ℕ) : Prop where
  highFee : fee ≤ 240500000000000000
  legalSeed : seedCap ≤ 100000
  small : ∀ e v, e ≤ 24 → v ≤ seedCap →
    fee + localTariff e v axisCap ≤ markAllowance + (ordinateCredit*e + seedCredit*v)
  smallGraph : ∀ (i : Fin 6) e v, 2 ≤ i.val → 24 < e + (10-(i.val+1)) → v ≤ seedCap →
    fee + smallGraphTariff i e v ≤ markAllowance + (ordinateCredit*e + seedCredit*v)

/-- Reduce the numerical checks to three seed values for each small
ordinate degree and one invoice for each narrow nonlinear graph. -/
theorem Arithmetic.of_endpoints {fee seedCap axisCap : ℕ}
    (highFee : fee ≤ 240500000000000000) (legalSeed : seedCap ≤ 100000) (axis : axisCap < p-1)
    (small : ∀ i : Fin 25,
      fee + localTariff i.val 0 axisCap ≤ markAllowance + ordinateCredit*i.val ∧
      fee + localTariff i.val (min seedCap axisCap) axisCap ≤
        markAllowance + (ordinateCredit*i.val + seedCredit*min seedCap axisCap) ∧
      fee + localTariff i.val (min seedCap (axisCap+1)) axisCap ≤
        markAllowance + (ordinateCredit*i.val + seedCredit*min seedCap (axisCap+1)))
    (narrow : ∀ i : Fin 6, 2 ≤ i.val →
      fee + smallGraphTariff i (25-(10-(i.val+1))) seedCap ≤
        markAllowance + (ordinateCredit*(25-(10-(i.val+1))) + seedCredit*seedCap)) :
    Arithmetic fee seedCap axisCap := by
  refine ⟨highFee, legalSeed, ?_, ?_⟩
  · intro e v degree seed
    obtain ⟨zero,mid,upper⟩ := small ⟨e, Nat.lt_succ_of_le degree⟩
    dsimp only at zero mid upper
    unfold localTariff at zero mid upper ⊢
    by_cases width : v ≤ axisCap
    · have first {x : ℕ} (hx : x ≤ axisCap) : min (p*x) (p*axisCap+x) = p*x :=
        min_eq_left ((Nat.mul_le_mul_left p hx).trans (Nat.le_add_right _ _))
      rw [first (Nat.zero_le _)] at zero
      rw [first (min_le_right ..)] at mid
      rw [first width]
      have atMost := le_min seed width
      interval_cases e <;> norm_num [DirectionalPrice.rate, Lower6960.MarkedEvaluation.rate, K1.p,
        ordinateCredit, seedCredit] at zero mid ⊢ <;> omega
    · have next : axisCap+1 ≤ v := by omega
      have latter {x : ℕ} (hx : axisCap+1 ≤ x) : min (p*x) (p*axisCap+x) = p*axisCap+x := by
        apply min_eq_right
        have step := Nat.mul_le_mul_left (p-1) hx
        norm_num [K1.p] at axis step ⊢
        omega
      rw [min_eq_right (next.trans seed), latter le_rfl] at upper
      rw [latter next]
      interval_cases e <;> norm_num [DirectionalPrice.rate, Lower6960.MarkedEvaluation.rate, K1.p,
        ordinateCredit, seedCredit] at upper ⊢ <;> omega
  · intro i e v pos degree seed
    have cap := narrow i pos
    fin_cases i <;> norm_num at pos
    all_goals norm_num [smallGraphTariff, smallX, smallY, SmallGraph.width, K1.p,
      ordinateCredit, seedCredit] at degree cap ⊢; omega

private theorem tariff_mono {e v b c : ℕ} (axis : b ≤ c) :
    localTariff e v b ≤ localTariff e v c := by
  unfold localTariff
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_min le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ axis) _))) _

private theorem small_fit {fee seedCap axisCap e v b : ℕ} (A : Arithmetic fee seedCap axisCap)
    (g : e ≤ 24) (s : v ≤ seedCap) (x : b ≤ axisCap) :
    fee + localTariff e v b ≤ markAllowance + (ordinateCredit*e + seedCredit*v) :=
  (Nat.add_le_add_left (tariff_mono x) fee).trans (A.small e v g s)

private theorem axis_budget {e v b : ℕ} (pos : 0<e)
    (window : (e≤26 ∧ b≤2844) ∨ (e≤36 ∧ b≤1437) ∨ (e≤63 ∧ b≤492)) :
    240500000000000000+localTariff e v b ≤ markAllowance+(ordinateCredit*e+seedCredit*v) := by
  unfold localTariff
  apply (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (min_le_right (p*v) (p*b+v))) _) _).trans
  rcases window with ⟨grade,axis⟩ | ⟨grade,axis⟩ | ⟨grade,axis⟩ <;>
    interval_cases e <;> norm_num [DirectionalPrice.rate,Lower6960.MarkedEvaluation.rate,K1.p,
      markAllowance,ordinateCredit,seedCredit] <;> omega

private theorem axis_factor {a b : Equation} (bn : b ≠ 0) (ab : a ∣ b) :
    axisDegree a 1 ≤ axisDegree b 1 := by
  obtain ⟨d,eq⟩ := ab
  have nz := eq ▸ bn
  rw [eq,KoalaRect.axisDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  omega

private theorem small_floor (i : Fin 6) (small : i.val+1≤2) : NeckGraphOnDegree.seedFloor i≤148 := by
  fin_cases i <;> first | decide | (simp at small)

private theorem middle_five (i : Fin 6) {w : ℕ} (deg : i.val+1=5)
    (lo : SmallGraph.width i<w) (hi : w<NeckGraphOnDegree.seedFloor i) : 6≤w ∧ w≤827 := by
  fin_cases i <;> simp [SmallGraph.width,NeckGraphOnDegree.seedFloor] at *; omega

private theorem middle_four (i : Fin 6) {w : ℕ} (deg : i.val+1=4)
    (lo : SmallGraph.width i<w) (hi : w<NeckGraphOnDegree.seedFloor i) : 8≤w ∧ w≤394 := by
  fin_cases i <;> simp [SmallGraph.width,NeckGraphOnDegree.seedFloor] at *; omega

private theorem middle_three (i : Fin 6) {w : ℕ} (deg : i.val+1=3)
    (hi : w<NeckGraphOnDegree.seedFloor i) : w≤226 := by
  fin_cases i <;> simp [NeckGraphOnDegree.seedFloor] at *; omega

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

/-- The same small-width graph price as the original terminal, with the
actual seed and grade left visible in the invoice. -/
private theorem small_graph_count {T : Finset K} (F : Family M Γ) (sub : T ⊆ Γ)
    (hi : M.overhead.toNat ≤ 2333) {G : Pade.Row SeedField}
    (N : PadeNativeQuotient.Native G) (gp : G.primitive) (i : Fin 6)
    (deg : G.graphDegree = i.val+1) (pos : 2 ≤ i.val) (cap : K1_14_2_2_2_1.seedDegree N.poly ≤ SmallGraph.width i)
    (H : Equation) (nz : H ≠ 0) (on : ∀ z ∈ T, atMark H (M.label z) (F.scalar z) = 0)
    (owns : ∀ z ∈ T, ∃ q : Surface, N.poly ∈ q.asIdeal ∧ OnSurface F q z) :
    T.card ≤ smallGraphTariff i H.natDegree (seedDegree H) := by
  have ip : 0 < SmallGraph.width i := by fin_cases i <;> decide
  have char : (2*G.graphDegree-1)*SmallGraph.width i < p := by
    rw [deg]
    fin_cases i <;> decide
  have fit : 179720 ≤ Fintype.card I := by rw [Fintype.card_fin]; decide
  have tally := Research6969.NativeSurfaceCount.price_equation F sub nz N gp (by omega) ip
    ((K1_14_2_2_2_1.seedDegree_le ..).mp cap) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char
    (d := 133404) (by omega) (by decide) (by decide) fit (by decide)
    (fun z hz => by obtain ⟨q, owner, mark⟩ := owns z hz; exact NativeGraphMarks.mark_law N gp owner mark)
    on
  have rounded := Research6969.NativeSurfaceCount.round_price tally
  rw [show Fintype.card I = 262144 from Fintype.card_fin _, deg, show i.val+1-1 = i.val by omega] at rounded
  have weights : (⌈Research6969.MarkedAdaptive.price 262144 133404 179720*SmallGraph.width i⌉₊+4 : ℕ) = smallX i ∧
      (⌈Research6969.MarkedAdaptive.price 262144 133404 179720*i.val+
        ((262144-133404:ℕ):ℚ)/(179720-133404:ℕ)⌉₊+4 : ℕ) = smallY i := by
    fin_cases i <;> first | (simp at pos; done) | decide +kernel
  dsimp only at rounded
  rw [weights.1, weights.2] at rounded
  exact rounded

private theorem graph_count (P : Cover F crt Γ)
    {fee seedCap axisCap : ℕ} (A : Arithmetic fee seedCap axisCap)
    (invoice : P.Invoice ordinateCredit seedCredit fee)
    (seed : seedDegree P.equation ≤ seedCap) (axis : axisDegree P.equation 1 ≤ axisCap)
    (lo : 2329 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2333)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (i : Fin 6) (degree : G.graphDegree = i.val+1)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10)
    (project : ProjectedProduct P.parents P.equation) (large : 24 < P.equation.natDegree) :
    Γ.card ≤ markAllowance := by
  classical
  obtain ⟨H,J,on,off,offDeg,_⟩ := NearTerminal.partition P.geometry project 10 (by omega) N gp control
  change Product (NearBook.outside N.poly P.parents) J at off
  have union : NearBook.outside N.poly P.parents ∪ NearBook.owning N.poly P.parents = P.parents := by
    ext q
    simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter]
    tauto
  obtain ⟨Q,eq,dvd,qn,deg,sep⟩ := Research6969.JointProjection.exclusive off (Or.inl on.1) (union ▸ P.projected)
  have jn := off.primitive.ne_zero
  have addSeed : seedDegree J + seedDegree Q = seedDegree P.equation := by
    rw [eq,K1_14_4.seedDegree_mul jn qn]
  have lowJ : J.natDegree ≤ 9 := by rw [degree] at offDeg; omega
  have axisQ := (axis_factor project.primitive.ne_zero (eq ▸ dvd_mul_left Q J)).trans axis
  have qSeed : seedDegree Q ≤ seedCap := by omega
  have legJ : seedDegree J ≤ 100000 := (show seedDegree J ≤ seedCap by omega).trans A.legalSeed
  have legQ := qSeed.trans A.legalSeed
  let val (z : K) : Equation →+* FX := eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let rem := Γ \ P.paid
  let offLabels := rem.filter (fun z => val z J=0)
  let rest := rem \ offLabels
  have offSub : offLabels ⊆ rem := filter_subset ..
  have remainSub : rem ⊆ Γ := sdiff_subset
  have restSub : rest ⊆ Γ := sdiff_subset.trans remainSub
  have size : rest.card + offLabels.card = rem.card := card_sdiff_add_card_eq_card offSub
  have partition : Γ.card ≤ rem.card + P.paid.card := card_le_card_sdiff_add_card
  have offNet : offLabels.card ≤ ordinateCredit*J.natDegree + seedCredit*seedDegree J := by
    by_cases j0 : J.natDegree = 0
    · have unit := Research6969.JointOwnership.zero_grade_unit off.primitive j0
      have empty : offLabels = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
        (unit.map (val z)).ne_zero (mem_filter.mp hz).2
      simp [empty]
    · exact (count_factor F hi (offSub.trans remainSub) J off.primitive off.separable
        (by omega) legJ (fun z hz => (mem_filter.mp hz).2)).trans
        (CombinedPacket.off_credit lowJ (Nat.pos_of_ne_zero j0))
  have roots (z : K) (hz : z ∈ rest) :
      val z Q = 0 ∧ ∃ q : Surface, N.poly ∈ q.asIdeal ∧ OnSurface F q z := by
    obtain ⟨hrem,away⟩ := mem_sdiff.mp hz
    have miss : val z J ≠ 0 := fun zero => away (mem_filter.mpr ⟨hrem,zero⟩)
    obtain ⟨mem,unpaid⟩ := mem_sdiff.mp hrem
    obtain ⟨q,hq,mark⟩ := (P.covers z mem).resolve_left unpaid
    have fromMark {f : Equation} (inside : C f ∈ q.asIdeal) : val z f = 0 := by
      simpa only [val,jetAt,eval₂_C,coe_eval₂RingHom] using mark (C f) inside
    have zero := fromMark (project.vanishes q hq)
    rw [eq,map_mul] at zero
    refine ⟨(mul_eq_zero.mp zero).resolve_left miss,q,?_,mark⟩
    by_contra no
    exact miss (fromMark (off.vanishes (mem_filter.mpr ⟨hq,no⟩)))
  have qRoots (z : K) (hz : z ∈ rest) : atMark Q (M.label z) (F.scalar z) = 0 := (roots z hz).1
  have qOwn (z : K) (hz : z ∈ rest) : ∃ q : Surface, N.poly ∈ q.asIdeal ∧ OnSurface F q z :=
    (roots z hz).2
  have qPrim := (Research6969.JointProjection.remainder (Or.inl on.1) dvd).1
  have qle := natDegree_le_of_dvd dvd on.1.primitive.ne_zero
  have fees := A.highFee
  have discountEq : discount ordinateCredit seedCredit P.equation =
      (ordinateCredit*J.natDegree + seedCredit*seedDegree J) +
      (ordinateCredit*Q.natDegree + seedCredit*seedDegree Q) := by
    unfold discount
    rw [← deg, ← addSeed, Nat.mul_add, Nat.mul_add]
    omega
  have finish (paid : fee + rest.card ≤ markAllowance + (ordinateCredit*Q.natDegree + seedCredit*seedDegree Q)) :
      Γ.card ≤ markAllowance := by
    unfold Cover.Invoice at invoice
    omega
  by_cases small : Q.natDegree ≤ 24
  · have counted := count_factor F hi restSub Q qPrim sep (by omega) legQ qRoots
    have paid := small_fit A small qSeed axisQ
    apply finish
    omega
  by_cases high : NeckGraphOnDegree.seedFloor i ≤ K1_14_2_2_2_1.seedDegree N.poly
  · have bound := NeckGraphOnDegree.bound crt (word M) lo hi N gp i degree high on P.geometry P.terminal
    omega
  by_cases quadratic : G.graphDegree ≤ 2
  · have floor := small_floor i (by omega)
    have counted := NeckQuadratic.graph_price M F rest restSub (by omega) (by omega)
      N.poly (NativeGraphMarks.slope_degree N gp) ((HelperWeightCap.native_degree N gp).le.trans quadratic)
      (by omega) (fun z hz => by obtain ⟨q,owns,mark⟩ := qOwn z hz; exact mark N.poly owns)
    unfold markAllowance
    apply finish
    unfold markAllowance
    omega
  by_cases narrow : K1_14_2_2_2_1.seedDegree N.poly ≤ SmallGraph.width i
  · have counted := small_graph_count F restSub hi N gp i degree (by omega) narrow Q qn qRoots qOwn
    have room := A.smallGraph i Q.natDegree (seedDegree Q) (by omega) (by omega) qSeed
    apply finish
    omega
  have spread := NeckOwnedSpread.bound_optimized crt (word M) lo hi N gp on P.geometry P.terminal
  have localPay (win : (Q.natDegree≤26 ∧ axisDegree Q 1≤2844) ∨
      (Q.natDegree≤36 ∧ axisDegree Q 1≤1437) ∨ (Q.natDegree≤63 ∧ axisDegree Q 1≤492)) :
      Γ.card ≤ markAllowance := by
    have grade : Q.natDegree < 64 := by rcases win with ⟨g,_⟩ | ⟨g,_⟩ | ⟨g,_⟩ <;> omega
    have counted := count_factor F hi restSub Q qPrim sep grade legQ qRoots
    have paid := axis_budget (v := seedDegree Q) (by omega : 0<Q.natDegree) win
    apply finish
    omega
  by_cases six : G.graphDegree = 6
  · have bound := spread.2.2.2 six
    omega
  by_cases five : G.graphDegree = 5
  · obtain ⟨l,r⟩ := middle_five i (w := K1_14_2_2_2_1.seedDegree N.poly) (degree.symm.trans five) (by omega) (by omega)
    have b := NeckQuintAxis.bound crt (word M) lo hi N gp five l r on P.geometry P.terminal
    exact localPay (Or.inl ⟨qle.trans (Nat.le_of_lt_succ (spread.2.2.1 five)),
      (axis_factor on.1.primitive.ne_zero dvd).trans b⟩)
  by_cases four : G.graphDegree = 4
  · obtain ⟨l,r⟩ := middle_four i (w := K1_14_2_2_2_1.seedDegree N.poly) (degree.symm.trans four) (by omega) (by omega)
    have b := NeckGraphAxes.quart crt (word M) lo hi N gp four l r on P.geometry P.terminal
    exact localPay (Or.inr (Or.inl ⟨qle.trans (Nat.le_of_lt_succ (spread.2.1 four)),
      (axis_factor on.1.primitive.ne_zero dvd).trans b⟩))
  have cubic : G.graphDegree = 3 := by omega
  have cubicSeed := middle_three i (w := K1_14_2_2_2_1.seedDegree N.poly) (degree.symm.trans cubic) (by omega)
  by_cases wide : 21 ≤ PadeNativeQuotient.axis N.poly 1
  · rcases NeckGraphAxes.cubic crt (word M) lo hi N gp cubic wide cubicSeed on P.geometry P.terminal with ⟨g,b⟩ | ⟨g,b⟩
    · exact localPay (Or.inr (Or.inr ⟨qle.trans g,(axis_factor on.1.primitive.ne_zero dvd).trans b⟩))
    · exact localPay (Or.inr (Or.inl ⟨qle.trans g,((axis_factor on.1.primitive.ne_zero dvd).trans b).trans (by decide)⟩))
  have cubicWords : rest ⊆ Research6977.MixedCubicNative.OnCubic M F N.poly := by
    intro z hz
    obtain ⟨q,mem,mark⟩ := qOwn z hz
    exact mem_filter.mpr ⟨restSub hz,mark N.poly mem⟩
  have contact := (card_le_card cubicWords).trans (NeckCubicPrice.count F lo hi N gp cubic cubicSeed (by omega) D nodes res)
  unfold Research6977.NeckCubicScheduleCover.budget at contact
  split at contact
  · apply finish
    unfold markAllowance ordinateCredit seedCredit
    omega
  rename_i heavy
  by_cases medium : Q.natDegree ≤ 63
  · have b := NeckGraphAxes.cubic_middle crt (word M) lo hi N gp cubic (by omega) (by omega) on P.geometry P.terminal
    exact localPay (Or.inr (Or.inr ⟨medium,
      ((axis_factor on.1.primitive.ne_zero dvd).trans b).trans (by decide)⟩))
  have narrowCubic : K1_14_2_2_2_1.seedDegree N.poly ≤ 32 := by
    by_contra! wideCubic
    have bound := NeckCubicPower.bound crt (word M) lo hi N gp cubic wideCubic on P.geometry P.terminal
    omega
  have counted := NeckCubicSurfacePayment.count F restSub hi N gp cubic narrowCubic Q qn (by omega)
    (qle.trans (Nat.le_of_lt_succ (spread.1 cubic))) qRoots qOwn contact
  change 240500000000000000 + rest.card ≤
    markAllowance + ordinateCredit*Q.natDegree + seedCredit*seedDegree Q at counted
  apply finish
  omega

private theorem classify_cover {labels : Finset K} (P : Cover F crt labels)
    (lo : 2329 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2333)
    (large : 24 ≤ P.equation.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10 := by
  have project := P.projected.resolve_right (fun ⟨_, eq⟩ => by rw [eq, natDegree_one] at large; omega)
  have live : P.parents.Nonempty := by
    by_contra! empty
    have dvd : P.equation ∣ (1 : Equation) :=
      P.projected.divides (by simp [empty])
    have le := natDegree_le_of_dvd dvd one_ne_zero
    rw [natDegree_one] at le
    omega
  exact NeckGraph24.classify crt (word M) lo hi P.parents live P.geometry P.terminal project large

/-- Count every mark covered by the combined native product. The only
invoice obligations are inequalities on the fee and the numerical caps. -/
theorem count (P : Cover F crt Γ)
    {fee seedCap axisCap : ℕ} (A : Arithmetic fee seedCap axisCap)
    (invoice : P.Invoice ordinateCredit seedCredit fee)
    (seed : seedDegree P.equation ≤ seedCap) (axis : axisDegree P.equation 1 ≤ axisCap)
    (lo : 2329 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2333)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ markAllowance := by
  by_cases small : P.equation.natDegree ≤ 24
  · exact NeckDirectional.count P hi invoice (by omega) (seed.trans A.legalSeed) (small_fit A small seed axis)
  obtain ⟨G,gp,cap,controlled⟩ := classify_cover P lo hi (by omega)
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  have pos : 0 < G.graphDegree := by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  let i : Fin 6 := ⟨G.graphDegree - 1, by omega⟩
  have eq : G.graphDegree = i.val + 1 := by dsimp [i]; omega
  have proj := P.projected.resolve_right (fun ⟨_,one⟩ => by rw [one,natDegree_one] at small; simp at small)
  exact graph_count P A invoice seed axis lo hi nodes res N gp i eq controlled proj (by omega)

/-- Assemble two paid prefix covers on the same CRT and count every mark. -/
theorem count_of_prefixes {A B : Finset K} (L : Cover F crt A) (R : Cover F crt B)
    (split : Γ ⊆ A ∪ B) {leftFee rightFee seedCap axisCap : ℕ}
    (checks : Arithmetic (leftFee + rightFee) seedCap axisCap)
    (left : L.Invoice ordinateCredit seedCredit leftFee)
    (right : R.Invoice ordinateCredit seedCredit rightFee)
    (seed : seedDegree L.equation + seedDegree R.equation ≤ seedCap)
    (axis : axisDegree L.equation 1 + axisDegree R.equation 1 ≤ axisCap)
    (lo : 2329 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2333)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ markAllowance := by
  obtain ⟨P, _, _, _, invoice, _, vsum, asum⟩ := CombinedPacket.combine_billed L R split left right
  exact count P checks invoice (vsum.trans seed) ((asum 1).trans axis) lo hi nodes res

#print axioms Arithmetic.of_endpoints
#print axioms count
#print axioms count_of_prefixes
end
end Checkpoint.NeckTerminal

end Merged_CP_NeckTerminal

-- merge9 module CP_NeckJoin
section Merged_CP_NeckJoin

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
namespace Checkpoint.NeckJoin
noncomputable section
open Finset Polynomial K1
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Model Family word)
open Lower6960.PrefixRows (Common)
open Research6966 Research6969
open DirectionalPrice (markAllowance ordinateCredit seedCredit)
open NeckPrefix (Certificate regular exceptional)
open CombinedPacket (Cover)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K} {D : PoleData M.overhead.toNat}

private theorem paid (F : Family M Γ) (crt : CRTLift D) {G : Jet}
    (lo : 2329≤M.overhead.toNat) (hi : M.overhead.toNat≤2333)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    (P : Cover F crt (regular F G)) {fee roots seed axis : ℕ}
    (bp : P.Invoice ordinateCredit seedCredit fee) (vs : K1_14_4.seedDegree P.equation≤seed)
    (ax : KoalaRect.axisDegree P.equation 1≤axis) (hit : (exceptional F G).card≤roots)
    (room : NeckTerminal.Arithmetic (fee+roots) seed axis) : Γ.card≤markAllowance := by
  classical
  let Q : Cover F crt Γ := ⟨P.paid∪exceptional F G,P.parents,P.equation,P.projected,P.geometry,P.terminal,
    fun z hz => by
      by_cases h : jetAt G (M.label z) (F.scalar z)=0
      · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
      · exact (P.covers z (mem_filter.mpr ⟨hz,h⟩)).imp_left (mem_union_left _)⟩
  have invoice : Q.Invoice ordinateCredit seedCredit (fee+roots) := by
    have join := card_union_le P.paid (exceptional F G)
    change (P.paid∪exceptional F G).card+CombinedPacket.discount ordinateCredit seedCredit P.equation≤fee+roots
    unfold CombinedPacket.Cover.Invoice at bp
    omega
  exact NeckTerminal.count Q room invoice vs ax lo hi nodes res

private theorem pair {c : NeckHead.Spec} {aLow aHigh v shift : ℕ}
    (P : Certificate c) (B : NeckRescue.SlopeOne shift aLow aHigh v)
    (F : Family M Γ) (crt : CRTLift D) (lo : 2329≤M.overhead.toNat) (hi : M.overhead.toNat≤2333)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (g : Common (LightRows.space crt (word M)) G) (prime : Prime G) (sl : G.natDegree=1)
    (pd : c.degree≤jetDegree G) (ps : c.seed≤seedDegree G)
    (bl : aLow≤jetDegree G) (bh : jetDegree G≤aHigh) (vl : shift+1≤seedDegree G) (vh : seedDegree G≤v)
    (room : NeckTerminal.Arithmetic (P.fee+B.fee) (P.seedCap+B.seedCap) (P.axisCap+B.seedCap)) :
    Γ.card≤markAllowance := by
  obtain ⟨left,lp,lseed,laxis⟩ := P.cover F crt lo hi nodes res (Or.inr ⟨g,sl,pd,ps⟩)
  obtain ⟨right,rp,_,rseed,raxis,_⟩ := B.cover F crt lo hi nodes res prime sl bl bh vl vh
  apply NeckTerminal.count_of_prefixes left right _ room lp rp (Nat.add_le_add lseed rseed)
    (Nat.add_le_add laxis raxis) lo hi nodes res
  intro z hz
  by_cases hit : jetAt G (M.label z) (F.scalar z)=0
  · exact mem_union_right _ (mem_filter.mpr ⟨hz,hit⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hz,hit⟩)

theorem count (M : Model u del) {Γ : Finset K} (F : Family M Γ)
    (low : 2329≤M.overhead) (high : M.overhead≤2333) : Γ.card≤markAllowance := by
  classical
  letI : UniqueFactorizationMonoid K1_14.Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  letI : UniqueFactorizationMonoid K1_14.Equation := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Seeds)
  letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Equation)
  obtain ⟨D,⟨crt⟩,node,res⟩ := PoleChart.of_family M F
  have lo : 2329≤M.overhead.toNat := by omega
  have hi : M.overhead.toNat≤2333 := by omega
  by_cases sel : ∃ G,Common (LightRows.space crt (word M)) G
  · obtain ⟨G,known⟩ := sel
    obtain ⟨sl,bound,seed,cubicSeed,quartSeed,largeSeed⟩ := NeckLimits.limits crt (word M) lo hi known
    obtain ⟨j,i,sz⟩ := known.2.2.1
    have positive := sz.trans_le ((K1_14_2_2_2_1.seedDegree_le G _).mp le_rfl j i)
    have degree : 1≤jetDegree G := by
      have coeff : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree≠0 := by
        rw [coeff_natDegree,coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr known.1.ne_zero)
      have := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ coeff
      omega
    by_cases small : jetDegree G≤2
    · obtain ⟨P,bill,vs,ax⟩ := NeckRegular.Full.certificate.cover F crt lo hi node res
        (Or.inr ⟨known,sl,degree,positive⟩)
      have hit := NeckQuadratic.graph_price M F (exceptional F G) (filter_subset ..) low high G sl small
        (seed.trans (by decide)) (fun _ hz=>(mem_filter.mp hz).2)
      apply paid F crt lo hi node res P bill vs ax hit
      apply NeckTerminal.Arithmetic.of_endpoints <;> decide +kernel
    by_cases cubic : jetDegree G=3
    · have vcap := cubicSeed cubic.ge
      by_cases little : PadeNativeQuotient.axis G 1≤20
      · obtain ⟨P,bill,vs,ax⟩ := NeckRegular.Cubic.certificate.cover F crt lo hi node res
          (Or.inr ⟨known,sl,cubic.ge,positive⟩)
        obtain ⟨H,N,gp,eq,grade⟩ := HelperGraph.of_prime known.1.prime sl
        have hits := NeckCubicPrice.count F lo hi N gp (grade.trans cubic) (eq ▸ vcap.trans (by decide))
          (eq ▸ little) D node res
        rw [eq] at hits
        have fixed : (exceptional F G).card ≤ 45000000000000000 := by
          change (Research6977.MixedCubicNative.OnCubic M F G).card ≤ _
          unfold Research6977.NeckCubicScheduleCover.budget at hits
          split at hits <;> omega
        apply paid F crt lo hi node res P bill vs ax fixed
        apply NeckTerminal.Arithmetic.of_endpoints <;> decide +kernel
      · have allseed : PadeNativeQuotient.axis G 1≤seedDegree G :=
          (PadeNativeQuotient.axis_le ..).mpr (fun j i=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans
            ((K1_14_2_2_2_1.seedDegree_le ..).mp le_rfl j i))
        by_cases medium : seedDegree G≤36
        · apply pair NeckRegular.Cubic21.certificate NeckRescue.Cubic21.certificate F crt lo hi node res known
            known.1.prime sl cubic.ge (by change 21≤_; omega) cubic.ge cubic.le (by omega) medium
          apply NeckTerminal.Arithmetic.of_endpoints <;> decide +kernel
        · apply pair NeckRegular.Cubic36.certificate NeckRescue.Cubic36.certificate F crt lo hi node res known
            known.1.prime sl cubic.ge (by change 36≤_; omega) cubic.ge cubic.le (by omega) vcap
          apply NeckTerminal.Arithmetic.of_endpoints <;> decide +kernel
    by_cases quartic : jetDegree G=4
    · apply pair NeckRegular.Quart.certificate NeckRescue.Quart.certificate F crt lo hi node res known
        known.1.prime sl quartic.ge positive quartic.ge quartic.le positive (quartSeed quartic.ge)
      apply NeckTerminal.Arithmetic.of_endpoints <;> decide +kernel
    have larger : 5≤jetDegree G := by omega
    apply pair NeckRegular.Higher.certificate NeckRescue.Higher.certificate F crt lo hi node res known
      known.1.prime sl larger positive larger bound positive (largeSeed larger)
    apply NeckTerminal.Arithmetic.of_endpoints <;> decide +kernel
  · have absent (H : Jet) : ¬Common (NeckRegular.Full.head.space crt (word M)) H :=
      fun h=>sel ⟨H,h⟩
    obtain ⟨P,bill,vs,ax⟩ := NeckRegular.Full.certificate.cover F crt lo hi node res
      (G:=1) (Or.inl ⟨rfl,absent⟩)
    have hit : (exceptional F (1:Jet)).card≤0 := by simp [exceptional,jetAt]
    apply paid F crt lo hi node res P bill vs ax hit
    apply NeckTerminal.Arithmetic.of_endpoints <;> decide +kernel

#print axioms count
end
end Checkpoint.NeckJoin

end Merged_CP_NeckJoin

-- merge9 module CP_EarlyJoinPair
section Merged_CP_EarlyJoinPair

namespace Lower6960.EarlyJoinPairExit
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet atX jetAt)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_3 (Surface Parent)
open Mid6971RescueGeometry (Model Family OnSurface)
open EarlyJoinRescue (graphShape regular)
open Research6969 Research6966
open scoped Classical Differential BigOperators

theorem compensate (w c n v : ℕ) (cap : n ≤ v) :
    w*n ≤ c*n+(w-c)*v := by
  have le : w ≤ c+(w-c) := by omega
  exact (Nat.mul_le_mul_right n le).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)

theorem graph_exit {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) {G : Jet} (prime : Prime G) (slope : G.natDegree=1)
    {a U d : ℕ} (low : 2≤K1_14_2_2_2_1.jetDegree G) (hp : 0<U) (caps : RowCaps G (graphShape a U))
    (physical : 131071+M.overhead≤(d:ℤ)) (dp : 0<d) (gap : d<179720) (tame : d<p)
    {S : Finset Surface} (geo : ∀q∈S,Parent q)
    (src : Finset (Ideal Ambient)) (active : ∀J∈src,Active J)
    (origin : ∀q∈S,∃J∈src,q.asIdeal=J.comap toJet)
    (on : ∀γ∈T,∃q∈S,OnSurface F q γ)
    (roots : ∀γ∈T,jetAt G (M.label γ) (F.scalar γ)=0)
    (reg : ∀γ∈T,regular G (M.label γ) (F.scalar γ))
    (credit : Fin 4→ℕ) {e v : ℕ} (ec : mass src 0 ≤ e) (vc : mass src 1 ≤ v) :
    T.card ≤ (∑k,credit k*mass src k)+
      (Checkpoint.MidJoinStockWords.Rates.seedWeight d U^2-credit 0)*e+
      (2*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1)-credit 1)*v := by
  obtain ⟨H,N,gp,eq,degree⟩ := HelperGraph.of_prime prime slope
  have hg : K1_14_2_2_2_1.jetDegree G ≤ a :=
    (K1_14_2_2_2_1.jetDegree_le G a).mpr fun j i hn => (caps j i hn).1
  have nonlinear : 2≤H.graphDegree := degree.symm ▸ low
  obtain ⟨f,proj⟩ := JointProjection.exists_product S geo
  have measures := JointProjection.measures proj src active origin
  have width (j i : ℕ) : ((N.poly.coeff j).coeff i).totalDegree≤U := by
    rw [eq]
    by_cases hz : (G.coeff j).coeff i = 0
    · simp [hz]
    · exact (caps j i hz).2.2
  have fit : 179720≤Fintype.card I := by
    rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)]
    decide
  have counted := NativeSurfaceCount.regular_equation F sub proj.primitive.ne_zero
    N gp nonlinear hp width ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) physical dp gap fit tame
    (fun γ mem => by simpa only [NativeGraphExceptional.den,NativeGraphExceptional.rhs,eq] using
      EarlyJoinRescue.graph_law slope (roots γ mem))
    (fun γ mem => by
      obtain ⟨q,hq,mark⟩ := on γ mem
      have hit := mark _ (proj.vanishes hq)
      simpa [jetAt,NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval] using hit)
    (fun γ mem => by simpa only [NativeGraphExceptional.den,eq,regular,EarlyJoinRescue.denominator,
      NativeLostCurve.seed,NativeSurfaceCount.label] using reg γ mem)
  have rounded := NativeSurfaceCount.round_price (bad:=0) (marks:=T.card) (g:=f.natDegree)
    (v:=K1_14_4.seedDegree f) (r:=H.graphDegree-1) (u:=U) (n:=Fintype.card I)
    (a:=179720) (d:=d) (by simpa using counted)
  simp only [Nat.zero_add] at rounded
  change T.card≤f.natDegree*Checkpoint.MidJoinStockWords.Rates.seedWeight d U^2+
    2*K1_14_4.seedDegree f*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (H.graphDegree-1) at rounded
  have ord : Checkpoint.MidJoinStockWords.Rates.ordWeight d (H.graphDegree-1) ≤ Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1) := by
    apply Nat.add_le_add_right
    apply Int.toNat_le_toNat
    apply Int.ceil_mono
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.sub_le_sub_right (degree.trans_le hg) 1
    · unfold MarkedAdaptive.price
      positivity
  have payE := compensate (Checkpoint.MidJoinStockWords.Rates.seedWeight d U^2) (credit 0) (mass src 0) e ec
  have payV := compensate (2*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1))
    (credit 1) (mass src 1) v vc
  have nd := rounded.trans (Nat.add_le_add (Nat.mul_le_mul_right _ measures.1)
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 measures.2)) ord))
  rw [show mass src 0 * Checkpoint.MidJoinStockWords.Rates.seedWeight d U ^ 2 =
    Checkpoint.MidJoinStockWords.Rates.seedWeight d U ^ 2 * mass src 0 by ring,
    show 2 * mass src 1 * Checkpoint.MidJoinStockWords.Rates.seedWeight d U * Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1) =
    (2*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1))*mass src 1 by ring] at nd
  simp only [Fin.sum_univ_four]
  omega


end
end Lower6960.EarlyJoinPairExit
section Z6969Source0643
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.EarlyJoinPair
noncomputable section

open Finset Polynomial
open K1 (K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (UsesSeed toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ)
open Mid6971RescueGeometry (Model Family OnSurface word)
open EarlyJoinMain (Band)
open PrefixRows (Common)
open Research6966
open scoped Classical

def zeros {u del} {M : Model u del} {Γ} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

def zeros_family {u del} {M : Model u del} {Γ} (F : Family M Γ) (G : Jet) :
    Family M (zeros F G) :=
  ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩

/-- One paired production theorem for every saved early rescue event. -/
theorem produce {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {first extra a low floor : ℕ} {outer : P1_7.Bank} {band : Band}
    {main : EarlyJoinMain.Plan} {mp : EarlyJoinMain.Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main band)
    (mainSource : main.Sources first band.last outer extra a low floor)
    {rescue : EarlyJoinRescue.Plan} {rp : EarlyJoinRescue.EarlyPrice}
    (rescueSource : rescue.Sources first band.last) (rescuePrice : rp.Valid rescue band)
    (firstPos : 0 < first)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ band.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G rescue.primeShape)
    (known : Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179720 M.overhead.toNat 10-1)) G)
    (mainDegree : a ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ (R : EarlyJoinMain.Rows main F Crt) (I : EarlyJoinMain.Initial R)
      (Q : EarlyJoinRescue.Run (zeros_family F G) Crt G rescue)
      (B : EarlyJoinRescue.Book Q) (paid : Finset K) (A S : Finset Surface),
      B.final=Q.live rp.stop ∧
      paid.card + mp.charge I.final + EarlyJoinRescue.Invoice.charge B rp.credit ≤ mp.fee+rp.fee ∧
      (∀ k, massQ I.final k ≤ main.history main.last k) ∧
      (∀ k, massQ B.final k ≤ rescue.history rp.stop k) ∧
      (∀ q∈A, Parent q ∧ EarlyJoinMain.SurfacePass Crt (word M) q) ∧
      (∀ q∈A, ∃ J∈I.final, q.asIdeal=J.comap toJet) ∧
      (∀ q∈S, Parent q ∧ G∈q.asIdeal ∧ ∃ J∈B.final, q.asIdeal=J.comap toJet) ∧
      ∀ γ∈Γ, γ∈paid ∨ (jetAt G (M.label γ) (F.scalar γ) ≠ 0 ∧ ∃ q∈A, OnSurface F q γ) ∨
        (jetAt G (M.label γ) (F.scalar γ) = 0 ∧ EarlyJoinRescue.regular G (M.label γ) (F.scalar γ) ∧
          ∃ q∈S, OnSurface F q γ) := by
  obtain ⟨R, I, C, A, identity, mainCount, mainMass, mainGeom, mainOrigin, mainCover⟩ :=
    EarlyJoinMain.main_prefix F Crt main mainValid band mp mainPrice mainSource firstPos lo hi
      noPole residues phys known mainDegree mainSeed mainFloor
  have subRes : ∀ γ∈zeros F G, MarkResidues D (M.label γ) ((zeros_family F G).scalar γ) :=
    fun γ hγ => residues γ (mem_filter.mp hγ).1
  have roots : ∀ γ∈zeros F G, jetAt G (M.label γ) ((zeros_family F G).scalar γ) = 0 :=
    fun γ hγ => (mem_filter.mp hγ).2
  obtain ⟨Q, B, S, bend, rescueCount, rescueMass, rescueGeom, rescueCover⟩ :=
    EarlyJoinRescue.early_prefix (zeros_family F G) (Crt := Crt) rescueSource rescuePrice lo hi noPole subRes
      phys prime slope seeded caps rescueDegree rescueSeed rescueFloor roots
  refine ⟨R, I, Q, B, C.paid ∪ EarlyJoinRescue.Invoice.paid B, A, S, bend,
    ?_, mainMass, rescueMass, mainGeom, mainOrigin, rescueGeom, ?_⟩
  · have union := card_union_le C.paid (EarlyJoinRescue.Invoice.paid B)
    omega
  · intro γ hγ
    by_cases root : jetAt G (M.label γ) (F.scalar γ) = 0
    · rcases rescueCover γ (mem_filter.mpr ⟨hγ, root⟩) with paid | ⟨reg, on⟩
      · exact Or.inl (mem_union_right _ paid)
      · exact Or.inr (Or.inr ⟨root, reg, on⟩)
    · have inMain : γ∈R.marks := mem_filter.mpr ⟨hγ, by simpa only [identity] using root⟩
      rcases mainCover γ inMain with paid | on
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr (Or.inl ⟨root, on⟩)

end
end Lower6960.EarlyJoinPair
end Z6969Source0643

end Merged_CP_EarlyJoinPair
