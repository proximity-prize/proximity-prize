import ProximityPrize.SubmissionLower.P16BevelTangent

set_option linter.all false
set_option Elab.async false

section UnitHingeGross
-- PairWalk

set_option autoImplicit false

section PairWalk
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Biv
open Tests Contact
variable {a b c d e h i j k l m n p q r s t u v w L : ℕ}

def feasible (d b u i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178305 ∧ e*(j+178305-d)+j ≤ m*178305) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def pairFits (b u n c v p : ℕ) (x : Step) :=
  decide (Below b u (x.total+c+b) (x.width+v+u) n ∧ Below c v (x.total+b+c) (x.width+u+v) p)

def walk (d b u : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178305 ≤ i)
  | i,x::xs => feasible d b u i x && walk d b u x.high xs

theorem traverse {xs : List Step} (h : walk d (b+c) (u+v) i xs=true)
    (hf : xs.all (pairFits b u n c v p)=true)
    (hi : i≤L) (hl : L≤(b+c+(u+v))*178305) (hj : i<L) :
    ∃ a w m e δ,Meter (b+c) (u+v) a w m e δ ∧ Gain d L (b+c) (u+v) a w m e δ ∧
      Below b u (a+c+b) (w+v+u) n ∧ Below c v (a+b+c) (w+u+v) p := by
  induction xs generalizing i with
  | nil =>
    rw [walk,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [walk,Bool.and_eq_true] at h
    rw [List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
    by_cases hx : L≤x.high
    · have he := h.1
      simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩ := he
      exact ⟨_,_,_,_,_,meter_sound hm,
        interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
    exact ih h.2 hf.2 (by omega) (by omega)

theorem walked {x : Step} {xs : List Step}
    (h : walk d (b+c) (u+v) (d*(b+c)) (x::xs)=true)
    (hf : (x::xs).all (pairFits b u n c v p)=true)
    (hc : Below b u (275+b) (120+u) n ∧ Below c v (275+c) (120+v) p) :
    JointCertificate d b u n c v p := by
  refine ⟨hc.1,hc.2,fun L hi hl _ _ _ => ?_⟩
  rw [walk,Bool.and_eq_true] at h
  rw [List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
  by_cases hx : L≤x.high
  · have he := h.1
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩ := he
    exact ⟨_,_,_,_,_,Or.inl ⟨meter_sound hm,
      interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx⟩,hf.1⟩
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := traverse h.2 hf.2 (by omega) hl (by omega)
  exact ⟨a,w,m,e,δ,Or.inl ⟨hm,hg⟩,hc⟩
end Pine71.Biv
end
end PairWalk
end UnitHingeGross

section UnitScripG12
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG88 : List Step := [
  ⟨2347,962,2000,19,2402790,1320507649045⟩,
  ⟨2432,924,2066,18,2613285,1352454993500⟩,
  ⟨2432,924,2088,18,2823780,1388197386909⟩,
  ⟨2347,962,2036,18,2929028,1405106892415⟩,
  ⟨2347,962,2047,18,3034275,1423935264592⟩,
  ⟨2347,962,2058,18,3139523,1442896843763⟩,
  ⟨2347,962,2068,18,3192146,1460240544955⟩,⟨2346,962,2070,18,3244770,1463702780501⟩,
  ⟨2432,924,2122,17,3350018,1472380526198⟩,
  ⟨2347,962,2068,17,3455265,1492805831443⟩,
  ⟨2347,962,2078,17,3560513,1510598889588⟩,
  ⟨2347,962,2089,17,3665760,1530330938610⟩,
  ⟨2347,962,2100,17,3771008,1550206560255⟩,
  ⟨2347,962,2110,17,3876255,1568378860613⟩,
  ⟨2347,962,2121,17,3981503,1588481150070⟩,
  ⟨2267,997,2071,17,4086750,1604758621726⟩,
  ⟨2193,1031,2031,17,4297245,1631663796945⟩,
  ⟨2267,997,2078,16,4507740,1664946142915⟩,
  ⟨2267,997,2098,16,4718235,1704424464565⟩,
  ⟨2267,997,2118,16,4928730,1744408434020⟩,
  ⟨2146,1052,2058,16,5349720,1806862446186⟩]
theorem phaseG88_ok : walk 132102 15 15 1981530 phaseG88 = true := by decide +kernel
theorem owed8_3_46000_7_12_11254 : Contact.JointCertificate 132102 3 8 46000000000000000 12 7 78778000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_11_11297 : Contact.JointCertificate 132102 4 8 46000000000000000 11 7 79079000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_11_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 11 6 15552000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_11_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 11 6 16842000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_11_3974 : Contact.JointCertificate 132102 4 9 63500000000000000 11 6 23844000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_11_2387 : Contact.JointCertificate 132102 4 10 83500000000000000 11 5 11935000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_10_11404 : Contact.JointCertificate 132102 5 8 46000000000000000 10 7 79828000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_10_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 10 6 15552000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_10_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 10 6 17346000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_10_3503 : Contact.JointCertificate 132102 5 9 63500000000000000 10 6 21018000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_10_2111 : Contact.JointCertificate 132102 5 10 83500000000000000 10 5 10555000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_9_11617 : Contact.JointCertificate 132102 6 8 46000000000000000 9 7 81319000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_9_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 9 6 15552000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_9_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 9 6 16842000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_9_3024 : Contact.JointCertificate 132102 6 9 63500000000000000 9 6 18144000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_5_9_1848 : Contact.JointCertificate 132102 6 10 83500000000000000 9 5 9240000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_8_12504 : Contact.JointCertificate 132102 7 8 46000000000000000 8 7 87528000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_34000_6_8_2592 : Contact.JointCertificate 132102 7 9 34000000000000000 8 6 15552000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_8_2615 : Contact.JointCertificate 132102 7 9 63500000000000000 8 6 15690000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_8_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 8 6 16842000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_83500_5_8_1620 : Contact.JointCertificate 132102 7 10 83500000000000000 8 5 8100000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_7_14446 : Contact.JointCertificate 132102 8 8 46000000000000000 7 7 101122000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_7_1933 : Contact.JointCertificate 132102 8 9 55000000000000000 7 6 11598000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_83500_5_7_1358 : Contact.JointCertificate 132102 8 10 83500000000000000 7 5 6790000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_6_10131 : Contact.JointCertificate 132102 9 8 46000000000000000 6 7 70917000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_6_1772 : Contact.JointCertificate 132102 9 9 55000000000000000 6 6 10632000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_5_4278 : Contact.JointCertificate 132102 10 7 151000000000000000 5 8 34224000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_7_5_11507 : Contact.JointCertificate 132102 10 8 46000000000000000 5 7 80549000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_6_5_1678 : Contact.JointCertificate 132102 10 9 55000000000000000 5 6 10068000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_8_4_4144 : Contact.JointCertificate 132102 11 7 151000000000000000 4 8 33152000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_7_4_11109 : Contact.JointCertificate 132102 11 8 46000000000000000 4 7 77763000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_6_4_1587 : Contact.JointCertificate 132102 11 9 55000000000000000 4 6 9522000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_210000_9_3_2580 : Contact.JointCertificate 132102 12 6 210000000000000000 3 9 23220000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_171800_9_3_3056 : Contact.JointCertificate 132102 12 6 171800000000000000 3 9 27504000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_12150_9_3_3402 : Contact.JointCertificate 132102 12 6 12150000000000000 3 9 30618000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_126000_9_3_6053 : Contact.JointCertificate 132102 12 6 126000000000000000 3 9 54477000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_46000_9_3_7633 : Contact.JointCertificate 132102 12 6 46000000000000000 3 9 68697000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_8_3_3918 : Contact.JointCertificate 132102 12 7 171800000000000000 3 8 31344000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_7_3_8865 : Contact.JointCertificate 132102 12 8 46000000000000000 3 7 62055000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_6_3_1763 : Contact.JointCertificate 132102 12 9 63500000000000000 3 6 10578000000000000 :=
  walked phaseG88_ok (by decide +kernel) (by decide +kernel)

def phaseG90 : List Step := [
  ⟨1417,538,1190,10,2425080,158755660619⟩,
  ⟨1368,561,1162,10,2646721,161340411550⟩,
  ⟨1367,560,1175,10,2868361,165301171162⟩,
  ⟨1368,561,1182,10,2923772,168301667990⟩,
  ⟨1361,564,1179,10,2951477,168872017396⟩,
  ⟨1451,522,1227,9,2979182,166929522131⟩,
  ⟨1451,522,1229,9,3006887,167596880872⟩,
  ⟨1451,522,1230,9,3034592,167931065203⟩,
  ⟨1417,537,1206,9,3090002,168844701511⟩,
  ⟨1417,538,1210,9,3200822,170834346305⟩,
  ⟨1417,538,1217,9,3311642,173273601691⟩,
  ⟨1417,538,1223,9,3422462,175378037003⟩,
  ⟨1417,538,1229,9,3533282,177494975959⟩,
  ⟨1368,561,1197,9,3644102,180319236927⟩,
  ⟨1368,561,1203,9,3754922,182550443854⟩,
  ⟨1368,561,1212,9,3976563,185921602082⟩,
  ⟨1366,561,1223,9,4198203,190072085029⟩,
  ⟨1322,582,1201,9,4419843,195217330582⟩,
  ⟨1322,582,1214,9,4641483,200424860783⟩,
  ⟨1322,582,1226,9,4752303,205299313628⟩,⟨1322,582,1227,9,4863124,205708237286⟩,
  ⟨1279,601,1205,9,5084764,209372570762⟩,
  ⟨1278,601,1185,8,5528044,213240239887⟩]
theorem phaseG90_ok : walk 132102 15 16 1981530 phaseG90 = true := by decide +kernel
theorem owed10_4_17050_6_11_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 11 6 13884000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed11_4_18675_5_11_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 11 5 5605000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_10_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 10 6 13884000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_10_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 10 5 5605000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_6_9_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 9 6 14700000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_5_9_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 9 5 5605000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_6_8_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 8 6 13884000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_5_8_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 8 5 5605000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_17850_6_7_2314 : Contact.JointCertificate 132102 8 10 17850000000000000 7 6 13884000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed11_8_19475_5_7_1121 : Contact.JointCertificate 132102 8 11 19475000000000000 7 5 5605000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_18050_6_6_2164 : Contact.JointCertificate 132102 9 10 18050000000000000 6 6 12984000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed10_11_18450_6_4_2314 : Contact.JointCertificate 132102 11 10 18450000000000000 4 6 13884000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)
theorem owed10_12_18650_6_3_2113 : Contact.JointCertificate 132102 12 10 18650000000000000 3 6 12678000000000000 :=
  walked phaseG90_ok (by decide +kernel) (by decide +kernel)

def phaseG28 : List Step := [
  ⟨14128,5369,11834,124,1917173,1365858744764532⟩,
  ⟨14128,5369,11879,119,2099197,1393009339285948⟩,
  ⟨14128,5369,11970,117,2281220,1426416730532857⟩,
  ⟨13529,5547,11606,118,2372232,1397129198648331⟩,
  ⟨13529,5547,11667,118,2463243,1415340722877949⟩,
  ⟨13529,5547,11696,116,2554255,1432496990600301⟩,
  ⟨13529,5547,11756,116,2645266,1450734898880206⟩,
  ⟨13529,5547,11782,114,2736278,1467940263079159⟩,
  ⟨13529,5547,11841,114,2827290,1486149124845916⟩,
  ⟨13529,5547,11882,113,2918302,1503841436301716⟩,
  ⟨13529,5547,11940,113,3009313,1521944677939113⟩,
  ⟨13529,5547,11961,111,3100325,1539204699963539⟩,
  ⟨13529,5547,12018,111,3191336,1557309985548304⟩,
  ⟨13529,5547,12055,110,3282348,1574883760610338⟩,
  ⟨13529,5547,12092,109,3373359,1592742504569284⟩,
  ⟨13529,5547,12127,108,3464371,1610242495713172⟩,
  ⟨13529,5547,12183,108,3555383,1628507459170344⟩,
  ⟨13529,5547,12217,107,3646395,1646255556123763⟩,
  ⟨13529,5547,12250,106,3737406,1663953695248538⟩,
  ⟨13529,5547,12282,105,3828418,1681614291226597⟩,
  ⟨13529,5547,12336,105,3919429,1699741538926505⟩,
  ⟨13529,5547,12343,103,4010441,1717135917432090⟩,
  ⟨13529,5547,12372,102,4101452,1734859882634293⟩]
theorem phaseG28_ok : walk 132102 9 14 1188918 phaseG28 = true := by decide +kernel
theorem owed7_5_46000_7_4_4778 : Contact.JointCertificate 132102 5 7 46000000000000000 4 7 33446000000000000 :=
  walked phaseG28_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_106000_7_4_6881 : Contact.JointCertificate 132102 5 7 106000000000000000 4 7 48167000000000000 :=
  walked phaseG28_ok (by decide +kernel) (by decide +kernel)
theorem owed5_6_9325_9_3_9312 : Contact.JointCertificate 132102 6 5 9325000000000000 3 9 83808000000000000 :=
  walked phaseG28_ok (by decide +kernel) (by decide +kernel)
theorem owed5_6_46000_9_3_10677 : Contact.JointCertificate 132102 6 5 46000000000000000 3 9 96093000000000000 :=
  walked phaseG28_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_46000_7_3_4721 : Contact.JointCertificate 132102 6 7 46000000000000000 3 7 33047000000000000 :=
  walked phaseG28_ok (by decide +kernel) (by decide +kernel)

def phaseG8 : List Step := [
  ⟨5118,2098,4195,44,1575322,28178420336745⟩,
  ⟨5288,2009,4352,40,1966623,29293499406289⟩,
  ⟨5288,2009,4422,39,2357924,30664564101324⟩,
  ⟨5118,2098,4361,40,2553575,31748050079705⟩,
  ⟨5118,2098,4388,39,2749225,32492789626221⟩,
  ⟨5118,2098,4412,38,2944876,33225347211140⟩,
  ⟨5118,2098,4455,38,3140526,34029764675193⟩,
  ⟨5118,2098,4476,37,3336177,34764297913710⟩,
  ⟨5118,2098,4518,37,3531827,35571765882534⟩,
  ⟨5118,2098,4536,36,3727478,36309340973088⟩,
  ⟨5118,2098,4552,35,3923128,37054290673130⟩]
theorem phaseG8_ok : walk 132102 6 16 792612 phaseG8 = true := by decide +kernel
theorem owed7_3_11975_9_3_3494 : Contact.JointCertificate 132102 3 7 11975000000000000 3 9 31446000000000000 :=
  walked phaseG8_ok (by decide +kernel) (by decide +kernel)
theorem owed7_3_46000_9_3_10678 : Contact.JointCertificate 132102 3 7 46000000000000000 3 9 96102000000000000 :=
  walked phaseG8_ok (by decide +kernel) (by decide +kernel)
theorem owed8_3_46000_8_3_11981 : Contact.JointCertificate 132102 3 8 46000000000000000 3 8 95848000000000000 :=
  walked phaseG8_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_6_2_1792 : Contact.JointCertificate 132102 4 10 83500000000000000 2 6 10752000000000000 :=
  walked phaseG8_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG12

section UnitScripG13
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG77 : List Step := [
  ⟨2347,962,1980,19,2264894,1287874812235⟩,
  ⟨2347,962,2005,19,2472502,1328624174958⟩,
  ⟨2432,924,2072,18,2680109,1362113742371⟩,
  ⟨2347,962,2020,18,2783913,1377935989725⟩,
  ⟨2347,962,2031,18,2887717,1396534605180⟩,
  ⟨2347,962,2042,18,2991521,1415290199671⟩,
  ⟨2347,962,2053,18,3095324,1434186816855⟩,
  ⟨2347,962,2064,18,3199128,1453204990420⟩,
  ⟨2432,924,2117,17,3302931,1463852558210⟩,
  ⟨2347,962,2063,17,3406735,1483892027508⟩,
  ⟨2347,962,2073,17,3510538,1501627702246⟩,
  ⟨2347,962,2084,17,3614342,1521279293241⟩,
  ⟨2347,962,2094,17,3718146,1539286023057⟩,
  ⟨2347,962,2105,17,3821950,1559207091891⟩,
  ⟨2347,962,2115,17,3925753,1577419444406⟩,
  ⟨2268,998,2071,17,4133360,1607812467782⟩,
  ⟨2268,998,2092,17,4340967,1648028582797⟩,
  ⟨2347,962,2142,16,4444771,1670701630748⟩,⟨2347,962,2144,16,4548575,1674509080851⟩,
  ⟨2268,998,2103,16,4756182,1717743262914⟩,
  ⟨2147,1052,2042,16,5171396,1772631812201⟩]
theorem phaseG77_ok : walk 132102 14 15 1849428 phaseG77 = true := by decide +kernel
theorem owed8_3_46000_7_11_13610 : Contact.JointCertificate 132102 3 8 46000000000000000 11 7 95270000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_10_11794 : Contact.JointCertificate 132102 4 8 46000000000000000 10 7 82558000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_10_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 10 6 15552000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_10_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 10 6 16842000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_10_3600 : Contact.JointCertificate 132102 4 9 63500000000000000 10 6 21600000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_10_2207 : Contact.JointCertificate 132102 4 10 83500000000000000 10 5 11035000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_9_12014 : Contact.JointCertificate 132102 5 8 46000000000000000 9 7 84098000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_9_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 9 6 15552000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_9_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 9 6 17346000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_9_3140 : Contact.JointCertificate 132102 5 9 63500000000000000 9 6 18840000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_9_1926 : Contact.JointCertificate 132102 5 10 83500000000000000 9 5 9630000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_8_12927 : Contact.JointCertificate 132102 6 8 46000000000000000 8 7 90489000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_8_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 8 6 15552000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_8_2703 : Contact.JointCertificate 132102 6 9 63500000000000000 8 6 16218000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_8_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 8 6 16842000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_5_8_1659 : Contact.JointCertificate 132102 6 10 83500000000000000 8 5 8295000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_7_10510 : Contact.JointCertificate 132102 7 8 46000000000000000 7 7 73570000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_7_2288 : Contact.JointCertificate 132102 7 9 63500000000000000 7 6 13728000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_34000_6_7_2592 : Contact.JointCertificate 132102 7 9 34000000000000000 7 6 15552000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_7_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 7 6 16842000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_83500_5_7_1404 : Contact.JointCertificate 132102 7 10 83500000000000000 7 5 7020000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_6_11844 : Contact.JointCertificate 132102 8 8 46000000000000000 6 7 82908000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_6_1815 : Contact.JointCertificate 132102 8 9 55000000000000000 6 6 10890000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_5_13819 : Contact.JointCertificate 132102 9 8 46000000000000000 5 7 96733000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_5_1714 : Contact.JointCertificate 132102 9 9 55000000000000000 5 6 10284000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_4_4023 : Contact.JointCertificate 132102 10 7 151000000000000000 4 8 32184000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_7_4_10441 : Contact.JointCertificate 132102 10 8 46000000000000000 4 7 73087000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_6_4_1621 : Contact.JointCertificate 132102 10 9 55000000000000000 4 6 9726000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_11950_9_3_3643 : Contact.JointCertificate 132102 11 6 11950000000000000 3 9 32787000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_9_3_3969 : Contact.JointCertificate 132102 11 6 151000000000000000 3 9 35721000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_46000_9_3_7420 : Contact.JointCertificate 132102 11 6 46000000000000000 3 9 66780000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_8_3_4276 : Contact.JointCertificate 132102 11 7 151000000000000000 3 8 34208000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_7_3_9200 : Contact.JointCertificate 132102 11 8 46000000000000000 3 7 64400000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_6_3_1557 : Contact.JointCertificate 132102 11 9 55000000000000000 3 6 9342000000000000 :=
  walked phaseG77_ok (by decide +kernel) (by decide +kernel)

def phaseG46 : List Step := [
  ⟨10101,4141,8464,93,1828917,402562860423383⟩,
  ⟨10436,3966,8828,88,2204515,420623843159383⟩,
  ⟨10436,3966,8892,86,2392314,430987293740988⟩,
  ⟨10101,4141,8722,88,2486214,441020543925046⟩,
  ⟨10101,4141,8752,87,2580113,446528788283087⟩,
  ⟨10101,4141,8781,86,2674013,452030639120753⟩,
  ⟨10101,4141,8810,85,2767912,457657283341469⟩,
  ⟨10101,4141,8855,85,2861811,463451042898737⟩,
  ⟨10101,4141,8882,84,2955710,469019843877202⟩,
  ⟨10101,4141,8908,83,3049610,474622765142790⟩,
  ⟨10101,4141,8952,83,3143509,480405720884628⟩,
  ⟨10101,4141,8977,82,3237409,486066192944242⟩,
  ⟨10101,4141,9000,81,3331308,491601088036984⟩,
  ⟨10101,4141,9023,80,3425208,497280877066111⟩,
  ⟨10101,4141,9066,80,3519107,503121662891151⟩,
  ⟨10101,4141,9087,79,3613006,508733921926052⟩,
  ⟨10101,4141,9129,79,3706905,514521501274337⟩,
  ⟨10101,4141,9148,78,3800805,520065018044367⟩,
  ⟨10101,4141,9190,78,3894704,525934826308310⟩,
  ⟨10101,4141,9208,77,3988604,531552078118205⟩,
  ⟨10101,4141,9249,77,4082503,537361632561189⟩,
  ⟨10101,4141,9265,76,4176403,542914200389992⟩,
  ⟨10101,4141,9306,76,4270302,548801914567469⟩,
  ⟨9491,4461,8970,78,4458100,572956932365037⟩]
theorem phaseG46_ok : walk 132102 11 14 1453122 phaseG46 = true := by decide +kernel
theorem owed8_3_46000_6_8_8878 : Contact.JointCertificate 132102 3 8 46000000000000000 8 6 53268000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_7_9774 : Contact.JointCertificate 132102 4 8 46000000000000000 7 6 58644000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_7_1679 : Contact.JointCertificate 132102 4 9 63500000000000000 7 5 8395000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_6_12759 : Contact.JointCertificate 132102 5 8 46000000000000000 6 6 76554000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_46000_7_5_4404 : Contact.JointCertificate 132102 6 7 46000000000000000 5 7 30828000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_5_7382 : Contact.JointCertificate 132102 6 8 46000000000000000 5 6 44292000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_46000_7_4_4337 : Contact.JointCertificate 132102 7 7 46000000000000000 4 7 30359000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_4_9208 : Contact.JointCertificate 132102 7 8 46000000000000000 4 6 55248000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed5_8_9725_9_3_7280 : Contact.JointCertificate 132102 8 5 9725000000000000 3 9 65520000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed5_8_46000_9_3_11341 : Contact.JointCertificate 132102 8 5 46000000000000000 3 9 102069000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed7_8_46000_7_3_4272 : Contact.JointCertificate 132102 8 7 46000000000000000 3 7 29904000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_3_12672 : Contact.JointCertificate 132102 8 8 46000000000000000 3 6 76032000000000000 :=
  walked phaseG46_ok (by decide +kernel) (by decide +kernel)

def phaseG31 : List Step := [
  ⟨1874,712,1551,14,2006335,465295752356⟩,
  ⟨1813,743,1516,14,2210649,473208733868⟩,
  ⟨1813,743,1533,14,2414963,486484386087⟩,
  ⟨1874,712,1577,13,2619277,493821495380⟩,
  ⟨1813,743,1545,13,2823590,507580645300⟩,
  ⟨1813,743,1561,13,3027904,520665910692⟩,
  ⟨1813,743,1577,13,3232218,533911147540⟩,
  ⟨1813,743,1593,13,3436532,547313050372⟩,
  ⟨1754,772,1564,13,3640845,561611061257⟩,
  ⟨1813,743,1598,12,3845159,568839121695⟩,
  ⟨1813,743,1613,12,4049473,582032891342⟩,
  ⟨1813,743,1628,12,4253787,595362802624⟩,
  ⟨1813,743,1642,12,4458100,607930827234⟩]
theorem phaseG31_ok : walk 132102 9 16 1188918 phaseG31 = true := by decide +kernel
theorem owed9_4_63500_7_5_3600 : Contact.JointCertificate 132102 4 9 63500000000000000 5 7 25200000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_6_5_2009 : Contact.JointCertificate 132102 4 10 83500000000000000 5 6 12054000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_8_4_7389 : Contact.JointCertificate 132102 5 8 46000000000000000 4 8 59112000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_7_4_3395 : Contact.JointCertificate 132102 5 9 63500000000000000 4 7 23765000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_6_4_1890 : Contact.JointCertificate 132102 5 10 83500000000000000 4 6 11340000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_4_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 4 6 13884000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_12575_9_3_3351 : Contact.JointCertificate 132102 6 7 12575000000000000 3 9 30159000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_46000_9_3_6918 : Contact.JointCertificate 132102 6 7 46000000000000000 3 9 62262000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_8_3_7519 : Contact.JointCertificate 132102 6 8 46000000000000000 3 8 60152000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_7_3_3213 : Contact.JointCertificate 132102 6 9 63500000000000000 3 7 22491000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_6_3_1780 : Contact.JointCertificate 132102 6 10 83500000000000000 3 6 10680000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_83500_6_2_1679 : Contact.JointCertificate 132102 7 10 83500000000000000 2 6 10074000000000000 :=
  walked phaseG31_ok (by decide +kernel) (by decide +kernel)

def phaseG5 : List Step := [
  ⟨15700,5966,12849,142,1486160,1954170998444072⟩,
  ⟨15698,5966,13058,138,1832880,2045811833342781⟩,
  ⟨15700,5966,13136,133,2006240,2095307254553876⟩,
  ⟨15700,5966,13252,132,2179600,2145743328737169⟩,
  ⟨15700,6437,13414,139,2266280,2496329435783955⟩,
  ⟨15700,6437,13453,137,2352960,2526380517156019⟩,
  ⟨15700,6437,13520,137,2439640,2557610300961070⟩,
  ⟨15700,6437,13557,135,2526320,2588109652114475⟩,
  ⟨15700,6437,13623,135,2613000,2619288778730591⟩,
  ⟨15700,6437,13656,133,2699680,2649284399211860⟩,
  ⟨15700,6437,13722,133,2786360,2680903877416786⟩,
  ⟨15700,6437,13752,131,2873040,2710852649371438⟩,
  ⟨15700,6437,13816,131,2959720,2741966837591615⟩,
  ⟨15700,6437,13844,129,3046400,2772343853367435⟩,
  ⟨15700,6437,13907,129,3133080,2803448158895112⟩,
  ⟨15700,6437,13952,128,3219760,2834754219987030⟩,
  ⟨15700,6437,13995,127,3306440,2865368699994579⟩,
  ⟨15700,6437,14037,126,3393120,2896105047999114⟩,
  ⟨15700,6437,14078,125,3479800,2926730083894198⟩,
  ⟨15700,6437,14139,125,3566480,2957890735086341⟩]
theorem phaseG5_ok : walk 132102 6 14 792612 phaseG5 = true := by decide +kernel
theorem owed5_3_8725_9_3_10676 : Contact.JointCertificate 132102 3 5 8725000000000000 3 9 96084000000000000 :=
  walked phaseG5_ok (by decide +kernel) (by decide +kernel)
theorem owed7_3_46000_7_3_6071 : Contact.JointCertificate 132102 3 7 46000000000000000 3 7 42497000000000000 :=
  walked phaseG5_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG13

section UnitScripG14
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG123 : List Step := [
  ⟨1808,741,1547,14,2597318,474571745333⟩,
  ⟨1808,741,1564,14,2816476,487587358940⟩,
  ⟨1808,741,1570,14,2871266,492223886135⟩,
  ⟨1869,710,1599,13,2926056,487724694761⟩,
  ⟨1868,710,1605,13,3035635,492236791921⟩,
  ⟨1866,709,1612,13,3145214,496186924162⟩,
  ⟨1869,710,1621,13,3200004,504381693387⟩,
  ⟨1869,710,1624,13,3227398,506674807613⟩,⟨1869,710,1625,13,3254793,507440329487⟩,
  ⟨1864,711,1624,13,3282188,508018364502⟩,
  ⟨1859,713,1620,13,3295886,507649454229⟩,
  ⟨1808,739,1584,13,3309583,514461603001⟩,
  ⟨1808,739,1586,13,3364373,516063835068⟩,
  ⟨1808,741,1592,13,3419162,523626549224⟩,⟨1808,741,1593,13,3473952,524436269297⟩,
  ⟨1808,741,1601,13,3583531,530935829972⟩,
  ⟨1808,741,1610,13,3693110,538293900858⟩,
  ⟨1808,741,1618,13,3747899,544875026339⟩,⟨1808,741,1619,13,3802689,545702015275⟩,
  ⟨1751,770,1583,13,3912268,556168577633⟩,
  ⟨1751,770,1592,13,4021847,563972632518⟩,
  ⟨1751,770,1600,13,4131426,570951268375⟩,
  ⟨1751,770,1609,13,4241006,578848636351⟩,
  ⟨1751,770,1617,13,4295795,585914020511⟩,⟨1751,770,1618,13,4350585,586802941054⟩,
  ⟨1808,741,1637,12,4405374,580608721705⟩,⟨1808,741,1639,12,4460164,582346107628⟩,
  ⟨1808,741,1647,12,4569743,589319112873⟩,
  ⟨1751,770,1615,12,4788901,606617032700⟩,
  ⟨1751,770,1631,12,5008059,621432614305⟩,
  ⟨1698,798,1615,12,5446376,651560582854⟩,
  ⟨1698,798,1608,11,5884692,676064127375⟩]
theorem phaseG123_ok : walk 132102 18 15 2377836 phaseG123 = true := by decide +kernel
theorem owed9_4_34000_6_14_2765 : Contact.JointCertificate 132102 4 9 34000000000000000 14 6 16590000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_14_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 14 6 16842000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_17050_5_14_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 14 5 11570000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_13_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 13 6 15552000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_13_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 13 6 17346000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_5_13_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 13 5 11570000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_12_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 12 6 15552000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_12_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 12 6 16842000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_34000_6_11_2592 : Contact.JointCertificate 132102 7 9 34000000000000000 11 6 15552000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_11_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 11 6 16842000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_10_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 10 6 15204000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_9_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 9 6 15204000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_8_4473 : Contact.JointCertificate 132102 10 7 151000000000000000 8 8 35784000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_16625_6_8_2534 : Contact.JointCertificate 132102 10 9 16625000000000000 8 6 15204000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed10_10_63500_5_8_1180 : Contact.JointCertificate 132102 10 10 63500000000000000 8 5 5900000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_16825_6_7_2534 : Contact.JointCertificate 132102 11 9 16825000000000000 7 6 15204000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_8_6_4173 : Contact.JointCertificate 132102 12 7 171800000000000000 6 8 33384000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_8_5_3714 : Contact.JointCertificate 132102 13 7 183000000000000000 5 8 29712000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_12510_9_3_2740 : Contact.JointCertificate 132102 15 6 12510000000000000 3 9 24660000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_9_3_3983 : Contact.JointCertificate 132102 15 6 151000000000000000 3 9 35847000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_46000_9_3_7420 : Contact.JointCertificate 132102 15 6 46000000000000000 3 9 66780000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)
theorem owed8_15_46000_7_3_7090 : Contact.JointCertificate 132102 15 8 46000000000000000 3 7 49630000000000000 :=
  walked phaseG123_ok (by decide +kernel) (by decide +kernel)

def phaseG113 : List Step := [
  ⟨1329,545,1130,10,2473455,142763311017⟩,
  ⟨1329,545,1130,10,2501882,142763311017⟩,
  ⟨1435,502,1193,9,2530309,144839187218⟩,
  ⟨1380,524,1153,9,2587163,144233861750⟩,
  ⟨1380,524,1157,9,2700871,145471053128⟩,
  ⟨1380,524,1167,9,2928287,148587748553⟩,
  ⟨1380,524,1180,9,3155703,152696456444⟩,
  ⟨1329,545,1149,9,3269411,154035361097⟩,
  ⟨1329,545,1155,9,3383119,156028811293⟩,
  ⟨1329,545,1162,9,3496827,158370379783⟩,
  ⟨1329,545,1168,9,3610535,160390936723⟩,
  ⟨1329,545,1174,9,3724243,162423848381⟩,
  ⟨1329,545,1181,9,3837951,164811056253⟩,
  ⟨1282,564,1151,9,3951659,165135067717⟩,
  ⟨1282,564,1157,9,4065366,167260747734⟩,
  ⟨1282,564,1163,9,4122220,169398876553⟩,⟨1282,564,1164,9,4179074,169756432283⟩,
  ⟨1275,567,1162,9,4235928,170757008376⟩,
  ⟨1246,579,1144,9,4292782,171016106053⟩,
  ⟨1238,582,1140,9,4321209,171217055343⟩,⟨1238,582,1142,9,4349636,171953551851⟩,
  ⟨1238,582,1143,9,4378063,172322315978⟩,⟨1238,582,1145,9,4406490,173060872247⟩,
  ⟨1231,585,1141,9,4434917,173259958500⟩,⟨1231,585,1142,9,4449130,173631088697⟩,⟨1231,585,1143,9,4463344,174002559603⟩,
  ⟨1231,585,1144,9,4477557,174374370445⟩,⟨1231,585,1144,9,4481110,174374370445⟩,⟨1231,585,1144,9,4482887,174374370445⟩,⟨1231,585,1145,9,4484664,174746738495⟩,⟨1231,585,1145,9,4491771,174746738495⟩,
  ⟨1298,519,1167,8,4520198,152382370331⟩,
  ⟨1298,519,1168,8,4548625,152700909898⟩,
  ⟨1298,519,1170,8,4577052,153340198022⟩,
  ⟨1298,519,1171,8,4605479,153660728841⟩,
  ⟨1298,519,1172,8,4633906,153981564988⟩,
  ⟨1296,519,1172,8,4662333,153975809709⟩,
  ⟨1293,520,1170,8,4690760,153919011328⟩,
  ⟨1326,544,1196,8,4747614,178009148445⟩,
  ⟨1282,564,1169,8,4975029,181023101416⟩,
  ⟨1238,582,1152,8,5429861,185959698793⟩,
  ⟨1282,564,1208,8,5884692,196137269638⟩]
theorem phaseG113_ok : walk 132102 17 16 2245734 phaseG113 = true := by decide +kernel
theorem owed11_4_18675_5_13_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 13 5 5605000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_12_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 12 5 5605000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_5_11_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 11 5 5605000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_5_10_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 10 5 5605000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)
theorem owed11_8_19475_5_9_1121 : Contact.JointCertificate 132102 8 11 19475000000000000 9 5 5605000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)
theorem owed11_9_19675_5_8_1121 : Contact.JointCertificate 132102 9 11 19675000000000000 8 5 5605000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)
theorem owed11_10_19875_5_7_1121 : Contact.JointCertificate 132102 10 11 19875000000000000 7 5 5605000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)
theorem owed11_11_20075_5_6_1043 : Contact.JointCertificate 132102 11 11 20075000000000000 6 5 5215000000000000 :=
  walked phaseG113_ok (by decide +kernel) (by decide +kernel)

def phaseG100 : List Step := [
  ⟨1354,555,1150,10,2562976,154156904591⟩,
  ⟨1358,554,1166,10,2675240,159012321485⟩,⟨1354,555,1163,10,2731372,158509993106⟩,⟨1344,560,1156,10,2787504,158700382258⟩,
  ⟨1457,510,1224,9,2815570,158836609186⟩,
  ⟨1457,510,1225,9,2843636,159154193924⟩,
  ⟨1403,532,1186,9,2899768,159151653084⟩,
  ⟨1403,533,1190,9,3012032,161054626438⟩,
  ⟨1403,533,1197,9,3124296,163395752969⟩,
  ⟨1403,533,1203,9,3236560,165415926021⟩,
  ⟨1403,533,1209,9,3348824,167448471858⟩,
  ⟨1403,533,1215,9,3461088,169493309170⟩,
  ⟨1354,555,1183,9,3573352,171503875424⟩,
  ⟨1354,555,1189,9,3685616,173650841647⟩,
  ⟨1354,555,1199,9,3910144,177257455610⟩,
  ⟨1307,575,1174,9,4022408,180185286622⟩,⟨1307,575,1176,9,4134672,180940675623⟩,
  ⟨1307,575,1188,9,4359200,185502968389⟩,
  ⟨1264,594,1167,9,4583728,189006643124⟩,
  ⟨1264,594,1180,9,4808256,194204443635⟩,
  ⟨1237,606,1172,9,5032784,198414674263⟩,
  ⟨1307,575,1200,8,5257312,200971212278⟩,
  ⟨1307,575,1216,8,5706368,207580979197⟩]
theorem phaseG100_ok : walk 132102 16 16 2113632 phaseG100 = true := by decide +kernel
theorem owed11_4_18675_5_12_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 12 5 5605000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_11_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 11 5 5605000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_5_10_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 10 5 5605000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_5_9_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 9 5 5605000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)
theorem owed11_8_19475_5_8_1121 : Contact.JointCertificate 132102 8 11 19475000000000000 8 5 5605000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)
theorem owed11_9_19675_5_7_1121 : Contact.JointCertificate 132102 9 11 19675000000000000 7 5 5605000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)
theorem owed10_12_18650_6_4_2113 : Contact.JointCertificate 132102 12 10 18650000000000000 4 6 12678000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)
theorem owed10_13_18850_6_3_2164 : Contact.JointCertificate 132102 13 10 18850000000000000 3 6 12984000000000000 :=
  walked phaseG100_ok (by decide +kernel) (by decide +kernel)

def phaseG13 : List Step := [
  ⟨15700,5966,12935,140,1629831,1992357602072484⟩,
  ⟨15700,6436,13128,146,1806079,2331855968484468⟩,
  ⟨15700,5966,13133,134,1982327,2090000332299721⟩,
  ⟨15700,5966,13238,132,2158575,2140244028640058⟩,
  ⟨15700,6437,13400,139,2246699,2490028522714259⟩,
  ⟨15700,6437,13454,138,2334822,2520986596425718⟩,
  ⟨15700,6437,13508,137,2422946,2552146373046935⟩,
  ⟨15700,6437,13576,137,2511070,2584042575340889⟩,
  ⟨15700,6437,13613,135,2599194,2614708002358664⟩,
  ⟨15700,6437,13680,135,2687318,2646585807599394⟩,
  ⟨15700,6437,13714,133,2775442,2677223648310178⟩,
  ⟨15700,6437,13780,133,2863566,2709079744605438⟩,
  ⟨15700,6437,13811,131,2951690,2739676295328231⟩,
  ⟨15700,6437,13876,131,3039813,2771524373539721⟩,
  ⟨15700,6437,13904,129,3127937,2802106164749607⟩,
  ⟨15700,6437,13968,129,3216061,2833919681634831⟩,
  ⟨15700,6437,13993,127,3304185,2864507526321518⟩,
  ⟨15700,6437,14036,126,3392309,2895760339833250⟩,
  ⟨15700,6437,14099,126,3480433,2927671442325256⟩,
  ⟨15700,6437,14141,125,3568557,2959074623341446⟩,
  ⟨15700,6437,14182,124,3656681,2990400415705680⟩,
  ⟨15700,6437,14221,123,3744804,3021328878524434⟩]
theorem phaseG13_ok : walk 132102 7 14 924714 phaseG13 = true := by decide +kernel
theorem owed5_4_8925_9_3_10677 : Contact.JointCertificate 132102 4 5 8925000000000000 3 9 96093000000000000 :=
  walked phaseG13_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_46000_7_3_5796 : Contact.JointCertificate 132102 4 7 46000000000000000 3 7 40572000000000000 :=
  walked phaseG13_ok (by decide +kernel) (by decide +kernel)

def phaseG1 : List Step := [
  ⟨15700,6437,12831,155,1342489,2173299257902646⟩,
  ⟨15700,5966,12939,138,1683434,1999798635712647⟩,
  ⟨15700,5966,13045,135,1853906,2051447226097438⟩,
  ⟨15700,5966,13148,133,2024378,2099974517045412⟩,
  ⟨15700,5966,13247,131,2194851,2148385430930190⟩,
  ⟨15700,6437,13424,139,2280087,2500786453528841⟩,
  ⟨15700,6437,13462,137,2365323,2530404799720473⟩,
  ⟨15700,6437,13528,137,2450559,2561201949891839⟩,
  ⟨15700,6437,13564,135,2535795,2591234044308135⟩,
  ⟨15700,6437,13629,135,2621031,2621987587772498⟩,
  ⟨15700,6437,13661,133,2706267,2651504025606886⟩,
  ⟨15700,6437,13725,133,2791504,2682200522617496⟩,
  ⟨15700,6437,13755,131,2876740,2712140102135572⟩,
  ⟨15700,6437,13818,131,2961976,2742797207095597⟩,
  ⟨15700,6437,13845,129,3047212,2772671700802502⟩,
  ⟨15700,6437,13907,129,3132448,2803302788537637⟩,
  ⟨15700,6437,13950,128,3217684,2833596552588331⟩,
  ⟨15700,6437,13992,127,3302920,2863717226555676⟩,
  ⟨15700,6437,14053,127,3388156,2894430512331778⟩]
theorem phaseG1_ok : walk 132102 5 14 660510 phaseG1 = true := by decide +kernel
theorem owed5_2_8525_9_3_10676 : Contact.JointCertificate 132102 2 5 8525000000000000 3 9 96084000000000000 :=
  walked phaseG1_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG14

section UnitScripG15
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG75 : List Step := [
  ⟨8032,3293,6856,71,2242604,170485639061788⟩,
  ⟨8514,3235,7258,69,2439066,191978631144886⟩,
  ⟨8514,3235,7315,68,2635528,196640927966848⟩,
  ⟨8032,3293,7001,68,2733759,182192941341648⟩,
  ⟨8031,3293,7020,67,2831990,184418253185562⟩,
  ⟨8032,3293,7056,67,2881105,186761519599728⟩,⟨8032,3293,7058,67,2930221,186892091058520⟩,
  ⟨8032,3293,7075,66,2979336,189088741904734⟩,⟨8032,3293,7077,66,3028452,189220516412930⟩,
  ⟨8012,3296,7095,66,3077567,190725191809260⟩,⟨8032,3293,7114,66,3126683,191666308111145⟩,
  ⟨8032,3293,7128,65,3175798,193767442978174⟩,⟨8032,3293,7131,65,3224914,193968125005836⟩,
  ⟨8032,3293,7154,65,3274030,195509959011042⟩,
  ⟨8032,3293,7152,64,3323145,196626195039342⟩,
  ⟨8032,3293,7180,64,3372260,198522816578455⟩,⟨8032,3293,7182,64,3421376,198658616127549⟩,
  ⟨8032,3293,7206,64,3470492,200291590917272⟩,
  ⟨8032,3293,7203,63,3519607,201432634723595⟩,
  ⟨8032,3293,7230,63,3568722,203288983172644⟩,⟨8032,3293,7232,63,3617838,203426802995132⟩,
  ⟨8032,3293,7264,63,3666953,205637748876124⟩,⟨8032,3293,7267,63,3716069,205845585556027⟩,
  ⟨8029,3292,7276,62,3814300,207799609683925⟩,
  ⟨8032,3293,7312,62,3863415,210448944189389⟩,⟨8032,3293,7313,62,3912531,210519217621587⟩,
  ⟨8032,3293,7324,61,4010762,212856849028780⟩,
  ⟨8031,3293,7357,61,4108993,215211963765362⟩,
  ⟨8032,3293,7367,60,4207224,217598463570191⟩,
  ⟨7214,3391,6791,59,4403686,189725490393277⟩,
  ⟨7215,3391,6830,58,4600148,194126008006397⟩,
  ⟨7602,3345,7181,58,4796610,214080919302249⟩,
  ⟨7602,3345,7216,57,4993072,218599021577094⟩]
theorem phaseG75_ok : walk 132102 14 14 1849428 phaseG75 = true := by decide +kernel
theorem owed8_3_46000_6_11_14688 : Contact.JointCertificate 132102 3 8 46000000000000000 11 6 88128000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_10_8318 : Contact.JointCertificate 132102 4 8 46000000000000000 10 6 49908000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_10_2455 : Contact.JointCertificate 132102 4 9 63500000000000000 10 5 12275000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_9_8796 : Contact.JointCertificate 132102 5 8 46000000000000000 9 6 52776000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_9_2138 : Contact.JointCertificate 132102 5 9 63500000000000000 9 5 10690000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_8_9555 : Contact.JointCertificate 132102 6 8 46000000000000000 8 6 57330000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_7_5202 : Contact.JointCertificate 132102 7 6 151000000000000000 7 8 41616000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_46000_7_7_6381 : Contact.JointCertificate 132102 7 7 46000000000000000 7 7 44667000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_7_10898 : Contact.JointCertificate 132102 7 8 46000000000000000 7 6 65388000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed7_8_46000_7_6_6379 : Contact.JointCertificate 132102 8 7 46000000000000000 6 7 44653000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_6_15194 : Contact.JointCertificate 132102 8 8 46000000000000000 6 6 91164000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_8_5_4428 : Contact.JointCertificate 132102 9 6 151000000000000000 5 8 35424000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed7_9_46000_7_5_6710 : Contact.JointCertificate 132102 9 7 46000000000000000 5 7 46970000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_5_12477 : Contact.JointCertificate 132102 9 8 46000000000000000 5 6 74862000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_4_4226 : Contact.JointCertificate 132102 10 6 151000000000000000 4 8 33808000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_4_4754 : Contact.JointCertificate 132102 10 7 151000000000000000 4 7 33278000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_4_6506 : Contact.JointCertificate 132102 10 7 46000000000000000 4 7 45542000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_4_10771 : Contact.JointCertificate 132102 10 8 46000000000000000 4 6 64626000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed5_11_10325_9_3_5619 : Contact.JointCertificate 132102 11 5 10325000000000000 3 9 50571000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed5_11_46000_9_3_11171 : Contact.JointCertificate 132102 11 5 46000000000000000 3 9 100539000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_8_3_4323 : Contact.JointCertificate 132102 11 6 151000000000000000 3 8 34584000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_3_4697 : Contact.JointCertificate 132102 11 7 151000000000000000 3 7 32879000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_3_4980 : Contact.JointCertificate 132102 11 7 46000000000000000 3 7 34860000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_3_11984 : Contact.JointCertificate 132102 11 8 46000000000000000 3 6 71904000000000000 :=
  walked phaseG75_ok (by decide +kernel) (by decide +kernel)

def phaseG48 : List Step := [
  ⟨2436,999,2030,21,1851208,1426830428111⟩,
  ⟨2517,956,2098,19,2249096,1471652061799⟩,
  ⟨2517,956,2125,19,2448040,1518910135638⟩,
  ⟨2517,956,2147,19,2646984,1557972302247⟩,
  ⟨2436,999,2104,19,2746456,1605732073908⟩,⟨2436,999,2106,19,2845928,1609507655211⟩,
  ⟨2436,999,2121,19,2945400,1637961372086⟩,
  ⟨2436,999,2132,19,3044872,1658979698702⟩,
  ⟨2436,999,2122,18,3144344,1673317204109⟩,
  ⟨2436,999,2132,18,3243816,1692801545032⟩,
  ⟨2436,999,2143,18,3343288,1714357504587⟩,
  ⟨2436,999,2153,18,3442760,1734064725639⟩,
  ⟨2436,999,2164,18,3542232,1755863913236⟩,
  ⟨2436,999,2175,18,3641704,1777866468603⟩,
  ⟨2358,1038,2131,18,3840648,1818930733888⟩,
  ⟨2360,1038,2154,18,4039592,1867432472233⟩,
  ⟨2436,999,2205,17,4238536,1883364296140⟩,
  ⟨2436,999,2225,17,4437480,1925386883725⟩,
  ⟨2360,1038,2187,17,4636424,1989955547135⟩]
theorem phaseG48_ok : walk 132102 11 15 1453122 phaseG48 = true := by decide +kernel
theorem owed8_3_46000_7_8_10102 : Contact.JointCertificate 132102 3 8 46000000000000000 8 7 70714000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_7_11088 : Contact.JointCertificate 132102 4 8 46000000000000000 7 7 77616000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_7_2477 : Contact.JointCertificate 132102 4 9 63500000000000000 7 6 14862000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_7_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 7 6 15552000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_7_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 7 6 16842000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_7_1489 : Contact.JointCertificate 132102 4 10 83500000000000000 7 5 7445000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_6_12454 : Contact.JointCertificate 132102 5 8 46000000000000000 6 7 87178000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_6_2265 : Contact.JointCertificate 132102 5 9 63500000000000000 6 6 13590000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_5_5628 : Contact.JointCertificate 132102 6 8 46000000000000000 5 7 39396000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_5_2126 : Contact.JointCertificate 132102 6 9 63500000000000000 5 6 12756000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_4_5889 : Contact.JointCertificate 132102 7 8 46000000000000000 4 7 41223000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_4_1999 : Contact.JointCertificate 132102 7 9 63500000000000000 4 6 11994000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_171800_9_3_4029 : Contact.JointCertificate 132102 8 6 171800000000000000 3 9 36261000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_11350_9_3_4712 : Contact.JointCertificate 132102 8 6 11350000000000000 3 9 42408000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_126000_9_3_5984 : Contact.JointCertificate 132102 8 6 126000000000000000 3 9 53856000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_46000_9_3_10198 : Contact.JointCertificate 132102 8 6 46000000000000000 3 9 91782000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_3_6222 : Contact.JointCertificate 132102 8 8 46000000000000000 3 7 43554000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_3_1634 : Contact.JointCertificate 132102 8 9 55000000000000000 3 6 9804000000000000 :=
  walked phaseG48_ok (by decide +kernel) (by decide +kernel)

def phaseG37 : List Step := [
  ⟨12364,4698,10424,107,2060844,816485730339208⟩,
  ⟨12364,4698,10450,102,2245755,832186116291948⟩,
  ⟨12364,4698,10540,101,2430666,852574725906775⟩,
  ⟨11784,4831,10169,101,2523122,820567938095618⟩,
  ⟨11784,4831,10222,101,2615577,831162287192766⟩,
  ⟨11784,4831,10258,100,2708033,841449716952043⟩,
  ⟨11784,4831,10293,99,2800488,851697482890887⟩,
  ⟨11784,4831,10327,98,2892944,861935922396262⟩,
  ⟨11784,4831,10379,98,2985399,872657427893262⟩,
  ⟨11784,4831,10411,97,3077855,882841918133122⟩,
  ⟨11784,4831,10443,96,3170310,893218050003832⟩,
  ⟨11784,4831,10474,95,3262766,903572055121802⟩,
  ⟨11784,4831,10523,95,3355221,914001154432263⟩,
  ⟨11784,4831,10553,94,3447677,924484884071746⟩,
  ⟨11784,4831,10602,94,3540132,935022641633475⟩,
  ⟨11784,4831,10629,93,3632588,945215752432257⟩,
  ⟨11784,4831,10656,92,3725043,955612986307335⟩,
  ⟨11784,4831,10682,91,3817499,966004002955682⟩,
  ⟨11784,4831,10729,91,3909954,976441706220488⟩,
  ⟨11784,4831,10753,90,4002410,986704674528912⟩,
  ⟨11784,4831,10800,90,4094865,997285623737712⟩,
  ⟨10772,5063,10128,90,4187320,931143152224252⟩,⟨10772,5063,10130,90,4279776,931593279562849⟩]
theorem phaseG37_ok : walk 132102 10 14 1321020 phaseG37 = true := by decide +kernel
theorem owed7_5_106000_7_5_5938 : Contact.JointCertificate 132102 5 7 106000000000000000 5 7 41566000000000000 :=
  walked phaseG37_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_46000_7_5_12218 : Contact.JointCertificate 132102 5 7 46000000000000000 5 7 85526000000000000 :=
  walked phaseG37_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_46000_7_4_4241 : Contact.JointCertificate 132102 6 7 46000000000000000 4 7 29687000000000000 :=
  walked phaseG37_ok (by decide +kernel) (by decide +kernel)
theorem owed5_7_9525_9_3_8151 : Contact.JointCertificate 132102 7 5 9525000000000000 3 9 73359000000000000 :=
  walked phaseG37_ok (by decide +kernel) (by decide +kernel)
theorem owed5_7_46000_9_3_10678 : Contact.JointCertificate 132102 7 5 46000000000000000 3 9 96102000000000000 :=
  walked phaseG37_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_46000_7_3_4170 : Contact.JointCertificate 132102 7 7 46000000000000000 3 7 29190000000000000 :=
  walked phaseG37_ok (by decide +kernel) (by decide +kernel)

def phaseG69 : List Step := [
  ⟨1118,458,930,8,2171580,71079870688⟩,
  ⟨1118,458,940,8,2398590,72994601928⟩,
  ⟨1118,458,943,8,2455343,73574232795⟩,
  ⟨1113,461,940,8,2483719,73832713202⟩,
  ⟨1195,418,986,7,2512095,72157098159⟩,
  ⟨1195,418,987,7,2540472,72336803514⟩,
  ⟨1195,418,988,7,2568848,72516738980⟩,
  ⟨1156,439,960,7,2625600,73997758845⟩,
  ⟨1156,439,965,7,2852610,74952003749⟩,
  ⟨1156,439,975,7,3079620,76879124165⟩,
  ⟨1156,439,985,7,3306630,78831682642⟩,
  ⟨1118,458,964,7,3533640,81012466439⟩,
  ⟨1118,458,974,7,3760650,83096828887⟩,
  ⟨1118,458,985,7,3987660,85418700543⟩,
  ⟨1082,476,966,7,4214670,87664356126⟩,
  ⟨1082,476,976,7,4441680,89906876461⟩,
  ⟨1082,476,986,7,4668690,92178969696⟩,
  ⟨1049,493,971,7,4895700,94952805268⟩,
  ⟨1049,493,981,7,5122710,97355846763⟩,
  ⟨1082,476,977,6,5349720,96648256543⟩]
theorem phaseG69_ok : walk 132102 13 17 1717326 phaseG69 = true := by decide +kernel
theorem owed12_4_20300_5_9_1121 : Contact.JointCertificate 132102 4 12 20300000000000000 9 5 5605000000000000 :=
  walked phaseG69_ok (by decide +kernel) (by decide +kernel)
theorem owed12_5_20500_5_8_1121 : Contact.JointCertificate 132102 5 12 20500000000000000 8 5 5605000000000000 :=
  walked phaseG69_ok (by decide +kernel) (by decide +kernel)
theorem owed12_6_20700_5_7_1121 : Contact.JointCertificate 132102 6 12 20700000000000000 7 5 5605000000000000 :=
  walked phaseG69_ok (by decide +kernel) (by decide +kernel)

def phaseG67 : List Step := [
  ⟨2376,974,2006,20,2126999,1340744436796⟩,
  ⟨2376,974,2007,19,2331719,1362597193999⟩,
  ⟨2376,974,2030,19,2536438,1401681489363⟩,
  ⟨2459,934,2096,18,2741158,1429698403451⟩,
  ⟨2376,974,2047,18,2843518,1458006774595⟩,
  ⟨2376,974,2058,18,2945877,1477422156039⟩,
  ⟨2376,974,2069,18,3048237,1496962890347⟩,
  ⟨2376,974,2080,18,3150597,1516628791210⟩,
  ⟨2376,974,2090,18,3252957,1534668465045⟩,
  ⟨2376,974,2101,18,3355316,1554629509237⟩,
  ⟨2376,974,2112,18,3406496,1574712376546⟩,⟨2376,974,2113,18,3457676,1576544089907⟩,
  ⟨2376,974,2099,17,3560036,1586738720247⟩,
  ⟨2376,974,2109,17,3662396,1605355866819⟩,
  ⟨2376,974,2120,17,3764755,1625952551179⟩,
  ⟨2376,974,2130,17,3867115,1644850449614⟩,
  ⟨2376,974,2140,17,3969475,1663848099599⟩,
  ⟨2297,1011,2096,17,4174194,1699614794646⟩,
  ⟨2297,1011,2116,17,4378914,1739530383366⟩,
  ⟨2297,1011,2107,16,4583633,1772584570328⟩,
  ⟨2376,974,2186,16,4788353,1800654490389⟩,
  ⟨2297,1011,2146,16,4993072,1853841639712⟩]
theorem phaseG67_ok : walk 132102 13 15 1717326 phaseG67 = true := by decide +kernel
theorem owed9_6_15825_6_7_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 7 6 16842000000000000 :=
  walked phaseG67_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG15

section UnitScripG8
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG97 : List Step := [
  ⟨6837,2802,5908,59,2518395,92885377104551⟩,
  ⟨7269,2762,6277,58,2720633,105767558640289⟩,
  ⟨6837,2801,5974,57,2821752,96586218422477⟩,
  ⟨6764,2811,5942,57,2872311,95931356312834⟩,⟨6839,2802,6009,57,2922870,98057001906579⟩,
  ⟨6837,2803,6008,56,2973430,98746388707450⟩,
  ⟨6837,2803,6024,56,3023989,99396372138368⟩,
  ⟨6837,2803,6040,56,3074549,100048439920694⟩,
  ⟨6837,2803,6056,56,3125108,100702584055708⟩,
  ⟨6837,2803,6053,55,3175668,101303927247058⟩,
  ⟨6837,2803,6069,55,3226227,101964143349282⟩,
  ⟨6837,2803,6084,55,3276786,102584970465168⟩,
  ⟨6837,2803,6100,55,3327345,103249177403728⟩,
  ⟨6837,2803,6096,54,3377905,103869441957858⟩,
  ⟨6837,2803,6111,54,3428464,104497913443572⟩,
  ⟨6837,2803,6127,54,3479024,105172214063594⟩,
  ⟨6837,2803,6142,54,3529583,105806672533230⟩,
  ⟨6837,2803,6158,54,3580143,106485404182530⟩,
  ⟨6837,2803,6152,53,3630702,107092235361780⟩,
  ⟨6455,2840,5893,53,3731820,98679994054978⟩,
  ⟨6455,2840,5901,52,3832939,99890802046997⟩,
  ⟨6455,2840,5931,52,3934058,101143324380547⟩,
  ⟨6837,2803,6241,52,3984617,111876392151824⟩,⟨6837,2803,6244,52,4035177,112007816532543⟩,
  ⟨6837,2803,6246,51,4085736,113106132089505⟩,⟨6837,2803,6249,51,4136295,113239306684268⟩,
  ⟨6837,2803,6276,51,4186854,114441034178379⟩,⟨6837,2803,6278,51,4237414,114530276177617⟩,
  ⟨6455,2840,5999,50,4338533,106010030620147⟩,
  ⟨6113,2873,5766,49,4540770,99227813814195⟩,
  ⟨6453,2840,6073,49,4743008,110365864046627⟩,
  ⟨6455,2840,6102,48,4945245,112863553307901⟩,
  ⟨5441,2938,5354,45,5349720,89966241764760⟩]
theorem phaseG97_ok : walk 132102 16 14 2113632 phaseG97 = true := by decide +kernel
theorem owed8_3_46000_6_13_12504 : Contact.JointCertificate 132102 3 8 46000000000000000 13 6 75024000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_12_13734 : Contact.JointCertificate 132102 4 8 46000000000000000 12 6 82404000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_12_3014 : Contact.JointCertificate 132102 4 9 63500000000000000 12 5 15070000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_11_15670 : Contact.JointCertificate 132102 5 8 46000000000000000 11 6 94020000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_11_2675 : Contact.JointCertificate 132102 5 9 63500000000000000 11 5 13375000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_10_8919 : Contact.JointCertificate 132102 6 8 46000000000000000 10 6 53514000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_10_2482 : Contact.JointCertificate 132102 6 9 63500000000000000 10 5 12410000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_9_5334 : Contact.JointCertificate 132102 7 6 151000000000000000 9 8 42672000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_9_9622 : Contact.JointCertificate 132102 7 8 46000000000000000 9 6 57732000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_9_2145 : Contact.JointCertificate 132102 7 9 63500000000000000 9 5 10725000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_171800_8_8_4179 : Contact.JointCertificate 132102 8 6 171800000000000000 8 8 33432000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_8_46000_7_8_8483 : Contact.JointCertificate 132102 8 7 46000000000000000 8 7 59381000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_8_10764 : Contact.JointCertificate 132102 8 8 46000000000000000 8 6 64584000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_8_7_4658 : Contact.JointCertificate 132102 9 6 151000000000000000 7 8 37264000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_9_46000_7_7_6627 : Contact.JointCertificate 132102 9 7 46000000000000000 7 7 46389000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_7_12801 : Contact.JointCertificate 132102 9 8 46000000000000000 7 6 76806000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_6_4446 : Contact.JointCertificate 132102 10 6 151000000000000000 6 8 35568000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_6_4219 : Contact.JointCertificate 132102 10 7 151000000000000000 6 7 29533000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_6_7362 : Contact.JointCertificate 132102 10 7 46000000000000000 6 7 51534000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_6_13220 : Contact.JointCertificate 132102 10 8 46000000000000000 6 6 79320000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_8_5_4439 : Contact.JointCertificate 132102 11 6 151000000000000000 5 8 35512000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_5_4940 : Contact.JointCertificate 132102 11 7 151000000000000000 5 7 34580000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_5_6755 : Contact.JointCertificate 132102 11 7 46000000000000000 5 7 47285000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_5_7098 : Contact.JointCertificate 132102 11 8 46000000000000000 5 6 42588000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_4_3902 : Contact.JointCertificate 132102 12 7 171800000000000000 4 7 27314000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_4_6787 : Contact.JointCertificate 132102 12 7 126000000000000000 4 7 47509000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_4_10124 : Contact.JointCertificate 132102 12 7 46000000000000000 4 7 70868000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_4_15162 : Contact.JointCertificate 132102 12 8 46000000000000000 4 6 90972000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed5_13_10425_9_3_4800 : Contact.JointCertificate 132102 13 5 10425000000000000 3 9 43200000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed5_13_46000_9_3_8139 : Contact.JointCertificate 132102 13 5 46000000000000000 3 9 73251000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_3_4721 : Contact.JointCertificate 132102 13 6 171800000000000000 3 8 37768000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_3_3736 : Contact.JointCertificate 132102 13 7 183000000000000000 3 7 26152000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_3_5705 : Contact.JointCertificate 132102 13 7 146000000000000000 3 7 39935000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_3_6439 : Contact.JointCertificate 132102 13 7 78000000000000000 3 7 45073000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_6_3_13782 : Contact.JointCertificate 132102 13 8 46000000000000000 3 6 82692000000000000 :=
  walked phaseG97_ok (by decide +kernel) (by decide +kernel)

def phaseG24 : List Step := [
  ⟨1874,712,1533,14,1862664,451992586768⟩,
  ⟨1813,743,1504,14,2064090,463928608046⟩,
  ⟨1813,743,1521,14,2265516,477068025188⟩,
  ⟨1813,743,1537,14,2466942,489601414316⟩,
  ⟨1874,712,1581,13,2668368,496901965201⟩,
  ⟨1813,743,1549,13,2869794,510820500458⟩,
  ⟨1813,743,1565,13,3071220,523941181012⟩,
  ⟨1813,743,1581,13,3272646,537220004334⟩,
  ⟨1811,743,1595,13,3474072,548947593829⟩,
  ⟨1755,772,1567,13,3675498,564229172824⟩,
  ⟨1813,743,1600,12,3876924,570576605622⟩,
  ⟨1813,743,1615,12,4078350,583784704897⟩,
  ⟨1813,743,1630,12,4279776,597127693135⟩]
theorem phaseG24_ok : walk 132102 8 16 1056816 phaseG24 = true := by decide +kernel
theorem owed8_4_46000_8_4_8565 : Contact.JointCertificate 132102 4 8 46000000000000000 4 8 68520000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_7_4_3485 : Contact.JointCertificate 132102 4 9 63500000000000000 4 7 24395000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_6_4_1936 : Contact.JointCertificate 132102 4 10 83500000000000000 4 6 11616000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_17050_6_4_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 4 6 13884000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_12375_9_3_3396 : Contact.JointCertificate 132102 5 7 12375000000000000 3 9 30564000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_106000_9_3_6918 : Contact.JointCertificate 132102 5 7 106000000000000000 3 9 62262000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_46000_9_3_10678 : Contact.JointCertificate 132102 5 7 46000000000000000 3 9 96102000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_8_3_8787 : Contact.JointCertificate 132102 5 8 46000000000000000 3 8 70296000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_7_3_3289 : Contact.JointCertificate 132102 5 9 63500000000000000 3 7 23023000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_6_3_1819 : Contact.JointCertificate 132102 5 10 83500000000000000 3 6 10914000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_3_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 3 6 13884000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_6_2_1715 : Contact.JointCertificate 132102 6 10 83500000000000000 2 6 10290000000000000 :=
  walked phaseG24_ok (by decide +kernel) (by decide +kernel)

def phaseG21 : List Step := [
  ⟨15700,5966,13050,139,1773502,2039854952058253⟩,
  ⟨15700,5966,13113,134,1952638,2082221513399449⟩,
  ⟨15700,5966,13220,132,2131773,2133152340828381⟩,
  ⟨15700,5966,13323,130,2310909,2184021442412310⟩,
  ⟨15674,6426,13473,137,2400477,2527973083975414⟩,
  ⟨15674,6426,13542,137,2490044,2560051765076155⟩,
  ⟨15674,6426,13580,135,2579612,2590957958224278⟩,
  ⟨15674,6426,13632,134,2669180,2622487027840893⟩,
  ⟨15674,6426,13683,133,2758748,2653907806730320⟩,
  ⟨15674,6426,13733,132,2848315,2685423527549203⟩,
  ⟨15674,6426,13782,131,2937883,2716822622568977⟩,
  ⟨15674,6426,13830,130,3027451,2748338878519539⟩,
  ⟨15674,6426,13877,129,3117019,2779702398835019⟩,
  ⟨15674,6426,13942,129,3206586,2811728899077623⟩,
  ⟨15674,6426,13969,127,3296154,2843045439513233⟩,
  ⟨15674,6426,14033,127,3385722,2875111855541050⟩,
  ⟨15674,6426,14056,125,3475290,2905930022176296⟩,
  ⟨15674,6426,14119,125,3564857,2937977797598692⟩,
  ⟨15674,6426,14161,124,3654425,2969668260530027⟩,
  ⟨15674,6426,14202,123,3743993,3001339559707799⟩,
  ⟨15674,6426,14242,122,3833561,3032948035793234⟩,
  ⟨15674,6426,14280,121,3923128,3064170214149545⟩]
theorem phaseG21_ok : walk 132102 8 14 1056816 phaseG21 = true := by decide +kernel
theorem owed5_5_9125_9_3_10659 : Contact.JointCertificate 132102 5 5 9125000000000000 3 9 95931000000000000 :=
  walked phaseG21_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_46000_7_3_5332 : Contact.JointCertificate 132102 5 7 46000000000000000 3 7 37324000000000000 :=
  walked phaseG21_ok (by decide +kernel) (by decide +kernel)

def phaseG25 : List Step := [
  ⟨1446,549,1175,10,1907245,166698240565⟩,
  ⟨1446,549,1204,10,2332388,177086803608⟩,
  ⟨1398,573,1179,10,2544959,181022180889⟩,
  ⟨1398,573,1192,10,2757530,185999428589⟩,
  ⟨1446,549,1219,9,2970102,187676066576⟩,
  ⟨1446,549,1231,9,3182673,192257251784⟩,
  ⟨1398,573,1204,9,3395244,197248981117⟩,
  ⟨1398,573,1216,9,3607815,202120077238⟩,
  ⟨1398,573,1228,9,3820387,207057371822⟩,
  ⟨1398,573,1240,9,4032958,212054098388⟩,
  ⟨1353,595,1216,9,4245529,217052798548⟩,
  ⟨1398,573,1230,8,4458100,217970918015⟩]
theorem phaseG25_ok : walk 132102 8 17 1056816 phaseG25 = true := by decide +kernel
theorem owed11_4_18675_6_4_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 4 6 6726000000000000 :=
  walked phaseG25_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_6_3_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 3 6 6726000000000000 :=
  walked phaseG25_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_6_2_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 2 6 6726000000000000 :=
  walked phaseG25_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG8

section UnitScripG11
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG86 : List Step := [
  ⟨7420,3042,6380,65,2380499,126766572792970⟩,
  ⟨7877,2993,6752,63,2579849,143152497586060⟩,
  ⟨7420,3042,6452,63,2679524,131727609347551⟩,
  ⟨7420,3042,6470,62,2779199,133412558788822⟩,
  ⟨7420,3042,6504,62,2829036,135152010595337⟩,⟨7420,3042,6505,62,2878874,135203338913173⟩,
  ⟨7420,3041,6519,61,2928711,136679495887317⟩,⟨7420,3042,6521,61,2978549,136868718888466⟩,
  ⟨7398,3045,6535,61,3028386,137842868525128⟩,⟨7420,3042,6556,61,3078224,138687601156020⟩,
  ⟨7420,3042,6558,60,3128062,139702861335617⟩,
  ⟨7420,3042,6575,60,3177899,140596578848671⟩,
  ⟨7420,3042,6593,60,3227737,141545847166658⟩,
  ⟨7420,3042,6610,60,3277574,142445179753677⟩,
  ⟨7420,3042,6606,59,3327412,143219790174416⟩,
  ⟨7420,3042,6623,59,3377249,144127317799598⟩,
  ⟨7420,3042,6640,59,3427087,145037551909835⟩,
  ⟨7420,3042,6657,59,3476924,145950480052513⟩,
  ⟨7420,3042,6652,58,3526761,146746887654847⟩,
  ⟨7420,3042,6669,58,3576598,147668206583924⟩,
  ⟨7420,3042,6693,58,3626435,148973449673203⟩,⟨7420,3042,6696,58,3676273,149136978624498⟩,
  ⟨7420,3042,6703,57,3726110,150669451777304⟩,⟨7420,3042,6706,57,3775948,150835130190487⟩,
  ⟨7420,3042,6736,57,3825785,152496494537585⟩,⟨7420,3042,6738,57,3875623,152607547195803⟩,
  ⟨7013,3086,6445,56,3975298,141676960450591⟩,
  ⟨7420,3042,6776,56,4025135,155978275293452⟩,⟨7420,3042,6778,56,4074973,156090931546976⟩,
  ⟨7420,3042,6808,56,4124810,157785127410420⟩,⟨7420,3042,6810,56,4174648,157898362822672⟩,
  ⟨7418,3042,6814,55,4274323,159467293232276⟩,
  ⟨7420,3042,6847,55,4373997,161358444010755⟩,
  ⟨6648,3125,6300,54,4573347,139531571288822⟩,
  ⟨7013,3086,6602,53,4772697,154471445838931⟩,
  ⟨7013,3086,6633,52,4972047,157827072430149⟩,
  ⟨7013,3086,6692,52,5171396,161268648105142⟩]
theorem phaseG86_ok : walk 132102 15 14 1981530 phaseG86 = true := by decide +kernel
theorem owed8_3_46000_6_12_16598 : Contact.JointCertificate 132102 3 8 46000000000000000 12 6 99588000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_11_10674 : Contact.JointCertificate 132102 4 8 46000000000000000 11 6 64044000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_11_2713 : Contact.JointCertificate 132102 4 9 63500000000000000 11 5 13565000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_10_11693 : Contact.JointCertificate 132102 5 8 46000000000000000 10 6 70158000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_10_2389 : Contact.JointCertificate 132102 5 9 63500000000000000 10 5 11945000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_9_13357 : Contact.JointCertificate 132102 6 8 46000000000000000 9 6 80142000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_9_2082 : Contact.JointCertificate 132102 6 9 63500000000000000 9 5 10410000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_8_5116 : Contact.JointCertificate 132102 7 6 151000000000000000 8 8 40928000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_8_16502 : Contact.JointCertificate 132102 7 8 46000000000000000 8 6 99012000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_171800_8_7_4428 : Contact.JointCertificate 132102 8 6 171800000000000000 7 8 35424000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_8_46000_7_7_7349 : Contact.JointCertificate 132102 8 7 46000000000000000 7 7 51443000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_7_9666 : Contact.JointCertificate 132102 8 8 46000000000000000 7 6 57996000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_8_6_4272 : Contact.JointCertificate 132102 9 6 151000000000000000 6 8 34176000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_9_46000_7_6_7816 : Contact.JointCertificate 132102 9 7 46000000000000000 6 7 54712000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_6_12931 : Contact.JointCertificate 132102 9 8 46000000000000000 6 6 77586000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_5_4471 : Contact.JointCertificate 132102 10 6 151000000000000000 5 8 35768000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_5_4798 : Contact.JointCertificate 132102 10 7 151000000000000000 5 7 33586000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_5_6989 : Contact.JointCertificate 132102 10 7 46000000000000000 5 7 48923000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_5_9023 : Contact.JointCertificate 132102 10 8 46000000000000000 5 6 54138000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_8_4_4272 : Contact.JointCertificate 132102 11 6 151000000000000000 4 8 34176000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_4_4736 : Contact.JointCertificate 132102 11 7 151000000000000000 4 7 33152000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_4_5786 : Contact.JointCertificate 132102 11 7 46000000000000000 4 7 40502000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_4_6427 : Contact.JointCertificate 132102 11 8 46000000000000000 4 6 38562000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed5_12_10425_9_3_5200 : Contact.JointCertificate 132102 12 5 10425000000000000 3 9 46800000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed5_12_46000_9_3_9655 : Contact.JointCertificate 132102 12 5 46000000000000000 3 9 86895000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_3_4447 : Contact.JointCertificate 132102 12 7 171800000000000000 3 7 31129000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_3_5764 : Contact.JointCertificate 132102 12 7 126000000000000000 3 7 40348000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_3_9572 : Contact.JointCertificate 132102 12 7 46000000000000000 3 7 67004000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_3_13127 : Contact.JointCertificate 132102 12 8 46000000000000000 3 6 78762000000000000 :=
  walked phaseG86_ok (by decide +kernel) (by decide +kernel)

def phaseG78 : List Step := [
  ⟨1430,543,1188,10,2287185,160750966020⟩,
  ⟨1425,544,1211,10,2724690,169101414391⟩,
  ⟨1381,566,1188,10,2943443,173261600422⟩,
  ⟨1381,566,1197,10,3052819,176518205013⟩,
  ⟨1377,569,1199,10,3107507,178979815403⟩,
  ⟨1446,534,1231,9,3134851,175704919005⟩,
  ⟨1447,534,1233,9,3162195,176406223502⟩,
  ⟨1447,535,1234,9,3189540,177392951221⟩,
  ⟨1447,535,1236,9,3216884,178099133955⟩,
  ⟨1447,535,1237,9,3244228,178452750182⟩,
  ⟨1430,542,1226,9,3271572,178989699641⟩,
  ⟨1427,542,1227,9,3380948,179343064221⟩,
  ⟨1430,543,1235,9,3490324,182877402161⟩,
  ⟨1430,543,1241,9,3599700,185064234044⟩,
  ⟨1381,564,1209,9,3709077,186770750399⟩,
  ⟨1381,566,1215,9,3818453,190376108260⟩,
  ⟨1381,566,1224,9,4037205,193859843073⟩,
  ⟨1381,566,1237,9,4255958,198943611516⟩,
  ⟨1337,588,1215,9,4474710,205064634533⟩,
  ⟨1337,588,1227,9,4693463,210057493013⟩,
  ⟨1337,588,1239,9,4912215,215101416026⟩,
  ⟨1267,621,1204,9,5349720,222897127267⟩]
theorem phaseG78_ok : walk 132102 14 16 1849428 phaseG78 = true := by decide +kernel
theorem owed10_4_17050_6_10_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 10 6 13884000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed11_4_18675_5_10_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 10 5 5605000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_9_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 9 6 13884000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_9_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 9 5 5605000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_6_8_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 8 6 14700000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_5_8_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 8 5 5605000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_6_7_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 7 6 13884000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_5_7_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 7 5 5605000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_17850_6_6_2314 : Contact.JointCertificate 132102 8 10 17850000000000000 6 6 13884000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_18050_6_5_2164 : Contact.JointCertificate 132102 9 10 18050000000000000 5 6 12984000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)
theorem owed10_11_18450_6_3_2314 : Contact.JointCertificate 132102 11 10 18450000000000000 3 6 13884000000000000 :=
  walked phaseG78_ok (by decide +kernel) (by decide +kernel)

def phaseG49 : List Step := [
  ⟨1428,585,1172,11,1873498,173095098005⟩,
  ⟨1428,585,1200,11,2293677,183565077889⟩,
  ⟨1474,560,1230,10,2503767,185347551416⟩,
  ⟨1474,560,1243,10,2713856,190218185138⟩,
  ⟨1474,560,1255,10,2923945,194770338496⟩,
  ⟨1428,585,1232,10,3134034,201766325293⟩,
  ⟨1428,585,1245,10,3344124,207052776401⟩,
  ⟨1428,585,1254,10,3449169,210750696201⟩,
  ⟨1428,585,1261,10,3554213,213648053079⟩,
  ⟨1384,609,1233,10,3659258,218026406913⟩,
  ⟨1384,609,1239,10,3764302,220638531423⟩,
  ⟨1384,609,1245,10,3869347,223264550596⟩,
  ⟨1384,609,1252,10,3974391,226353483647⟩,
  ⟨1343,631,1227,10,4079436,230334380709⟩,
  ⟨1428,585,1268,9,4184481,225878827369⟩,
  ⟨1428,585,1277,9,4394570,229820578251⟩,
  ⟨1428,585,1288,9,4604659,234698274380⟩,
  ⟨1428,585,1300,9,4814748,240071025619⟩]
theorem phaseG49_ok : walk 132102 11 16 1453122 phaseG49 = true := by decide +kernel
theorem owed10_4_17050_6_7_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 7 6 13884000000000000 :=
  walked phaseG49_ok (by decide +kernel) (by decide +kernel)
theorem owed11_4_18675_5_7_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 7 5 5605000000000000 :=
  walked phaseG49_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_6_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 6 6 13884000000000000 :=
  walked phaseG49_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_6_4_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 4 6 13884000000000000 :=
  walked phaseG49_ok (by decide +kernel) (by decide +kernel)
theorem owed7_8_12975_9_3_3268 : Contact.JointCertificate 132102 8 7 12975000000000000 3 9 29412000000000000 :=
  walked phaseG49_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_17850_6_3_2314 : Contact.JointCertificate 132102 8 10 17850000000000000 3 6 13884000000000000 :=
  walked phaseG49_ok (by decide +kernel) (by decide +kernel)

def phaseG2 : List Step := [
  ⟨8571,3514,6980,79,1387070,204725313226674⟩,
  ⟨8846,3361,7269,73,1750305,213744292414889⟩,
  ⟨8571,3514,7153,74,1931923,220818270249716⟩,
  ⟨8571,3514,7215,73,2113540,226451698908746⟩,
  ⟨8571,3514,7273,72,2204349,231923870624427⟩,⟨8571,3514,7275,72,2295158,232081709380805⟩,
  ⟨8846,3361,7494,68,2476775,234706823757140⟩,
  ⟨8846,3361,7547,67,2658393,239906246275765⟩,
  ⟨8571,3514,7418,69,2749202,246896995632794⟩,
  ⟨8571,3514,7436,68,2840010,249665338750049⟩,
  ⟨8571,3514,7471,68,2930819,252568139968047⟩,
  ⟨8571,3514,7488,67,3021628,255378982306909⟩,
  ⟨8571,3514,7523,67,3112437,258322448891928⟩,
  ⟨8571,3514,7538,66,3203245,261093789545132⟩,
  ⟨8571,3514,7572,66,3294054,263992445789667⟩,
  ⟨8571,3514,7586,65,3384863,266809760359742⟩,
  ⟨8571,3514,7620,65,3475672,269747914626299⟩,
  ⟨8571,3514,7568,61,3566480,272177515195417⟩]
theorem phaseG2_ok : walk 132102 5 15 660510 phaseG2 = true := by decide +kernel
theorem owed6_2_10150_9_3_5834 : Contact.JointCertificate 132102 2 6 10150000000000000 3 9 52506000000000000 :=
  walked phaseG2_ok (by decide +kernel) (by decide +kernel)
theorem owed6_2_46000_9_3_10677 : Contact.JointCertificate 132102 2 6 46000000000000000 3 9 96093000000000000 :=
  walked phaseG2_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG11

section UnitScripG17
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG66 : List Step := [
  ⟨2405,986,2028,20,2126999,1408228190845⟩,
  ⟨2487,945,2115,19,2536438,1470048540045⟩,
  ⟨2405,986,2071,19,2638798,1506785325939⟩,⟨2405,986,2073,19,2741158,1510388942066⟩,
  ⟨2487,945,2137,18,2945877,1532860866308⟩,
  ⟨2405,986,2089,18,3048237,1569571893336⟩,
  ⟨2405,986,2100,18,3150597,1590019393058⟩,
  ⟨2405,986,2111,18,3252957,1610594213532⟩,
  ⟨2405,986,2122,18,3355316,1631295171833⟩,
  ⟨2405,986,2133,18,3457676,1652159415968⟩,
  ⟨2405,986,2144,18,3560036,1673178018555⟩,
  ⟨2405,985,2130,17,3662396,1682145930108⟩,
  ⟨2405,986,2140,17,3764755,1704996904367⟩,
  ⟨2405,986,2150,17,3867115,1724588310112⟩,
  ⟨2405,986,2161,17,3969475,1746257050613⟩,
  ⟨2327,1024,2117,17,4174194,1787515475219⟩,
  ⟨2327,1024,2138,17,4378914,1831273067486⟩,
  ⟨2327,1024,2158,17,4583633,1873364427626⟩,
  ⟨2404,986,2206,16,4788353,1888038245052⟩,
  ⟨2405,986,2226,16,4993072,1929998769065⟩]
theorem phaseG66_ok : walk 132102 13 15 1717326 phaseG66 = true := by decide +kernel
theorem owed8_3_46000_7_10_14034 : Contact.JointCertificate 132102 3 8 46000000000000000 10 7 98238000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_9_10361 : Contact.JointCertificate 132102 4 8 46000000000000000 9 7 72527000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_9_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 9 6 15552000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_9_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 9 6 16842000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_9_3185 : Contact.JointCertificate 132102 4 9 63500000000000000 9 6 19110000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_9_1938 : Contact.JointCertificate 132102 4 10 83500000000000000 9 5 9690000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_8_10891 : Contact.JointCertificate 132102 5 8 46000000000000000 8 7 76237000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_8_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 8 6 15552000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_8_2775 : Contact.JointCertificate 132102 5 9 63500000000000000 8 6 16650000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_8_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 8 6 17346000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_8_1673 : Contact.JointCertificate 132102 5 10 83500000000000000 8 5 8365000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_7_12187 : Contact.JointCertificate 132102 6 8 46000000000000000 7 7 85309000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_7_2348 : Contact.JointCertificate 132102 6 9 63500000000000000 7 6 14088000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_7_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 7 6 15552000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_5_7_1421 : Contact.JointCertificate 132102 6 10 83500000000000000 7 5 7105000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_6_14078 : Contact.JointCertificate 132102 7 8 46000000000000000 6 7 98546000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_6_2147 : Contact.JointCertificate 132102 7 9 63500000000000000 6 6 12882000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_5_9993 : Contact.JointCertificate 132102 8 8 46000000000000000 5 7 69951000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_5_1753 : Contact.JointCertificate 132102 8 9 55000000000000000 5 6 10518000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_4_11367 : Contact.JointCertificate 132102 9 8 46000000000000000 4 7 79569000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_4_1656 : Contact.JointCertificate 132102 9 9 55000000000000000 4 6 9936000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_11750_9_3_3930 : Contact.JointCertificate 132102 10 6 11750000000000000 3 9 35370000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_9_3_4033 : Contact.JointCertificate 132102 10 6 151000000000000000 3 9 36297000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_46000_9_3_7420 : Contact.JointCertificate 132102 10 6 46000000000000000 3 9 66780000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_3_4065 : Contact.JointCertificate 132102 10 7 151000000000000000 3 8 32520000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_7_3_13464 : Contact.JointCertificate 132102 10 8 46000000000000000 3 7 94248000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_6_3_1564 : Contact.JointCertificate 132102 10 9 55000000000000000 3 6 9384000000000000 :=
  walked phaseG66_ok (by decide +kernel) (by decide +kernel)

def phaseG55 : List Step := [
  ⟨9481,3887,7992,86,1966813,318447350555753⟩,
  ⟨9481,3887,8066,85,2157500,326939013191583⟩,
  ⟨10011,3804,8502,82,2348186,362577827002918⟩,
  ⟨10011,3804,8572,81,2443529,371402134232948⟩,⟨10011,3804,8573,81,2538873,371508992457458⟩,
  ⟨9481,3887,8229,81,2634216,349025682201707⟩,
  ⟨9481,3887,8256,80,2729559,353447596858903⟩,
  ⟨9481,3887,8299,80,2824903,358002828738870⟩,
  ⟨9481,3887,8324,79,2920246,362374267864293⟩,
  ⟨9481,3887,8348,78,3015589,366754214243985⟩,
  ⟨9479,3887,8389,78,3110932,371200752078155⟩,
  ⟨9481,3887,8413,77,3206276,375745051493412⟩,
  ⟨9479,3887,8433,76,3301619,379968549588163⟩,
  ⟨9481,3887,8476,76,3396962,384750296011170⟩,
  ⟨9481,3887,8496,75,3492305,389145168502629⟩,
  ⟨9479,3887,8535,75,3587649,393541059873405⟩,
  ⟨9481,3887,8555,74,3682992,398112203032249⟩,
  ⟨9481,3887,8595,74,3778335,402689247367414⟩,
  ⟨9481,3887,8612,73,3873678,407093670131401⟩,
  ⟨9481,3887,8628,72,3969022,411521951051177⟩,
  ⟨9481,3887,8667,72,4064365,416089561930274⟩,
  ⟨9481,3887,8681,71,4159708,420468445889736⟩,
  ⟨9481,3887,8720,71,4255051,425099870492845⟩,
  ⟨8575,4030,8086,70,4445738,380810837005167⟩,
  ⟨8575,4030,8135,69,4636424,389408908102868⟩]
theorem phaseG55_ok : walk 132102 12 14 1585224 phaseG55 = true := by decide +kernel
theorem owed8_3_46000_6_9_11482 : Contact.JointCertificate 132102 3 8 46000000000000000 9 6 68892000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_8_13220 : Contact.JointCertificate 132102 4 8 46000000000000000 8 6 79320000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_8_1938 : Contact.JointCertificate 132102 4 9 63500000000000000 8 5 9690000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_7_7984 : Contact.JointCertificate 132102 5 8 46000000000000000 7 6 47904000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_7_1634 : Contact.JointCertificate 132102 5 9 63500000000000000 7 5 8170000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_46000_7_6_6081 : Contact.JointCertificate 132102 6 7 46000000000000000 6 7 42567000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_6_9898 : Contact.JointCertificate 132102 6 8 46000000000000000 6 6 59388000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_46000_7_5_6064 : Contact.JointCertificate 132102 7 7 46000000000000000 5 7 42448000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_5_13466 : Contact.JointCertificate 132102 7 8 46000000000000000 5 6 80796000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed7_8_46000_7_4_6061 : Contact.JointCertificate 132102 8 7 46000000000000000 4 7 42427000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_4_9384 : Contact.JointCertificate 132102 8 8 46000000000000000 4 6 56304000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed5_9_9925_9_3_6603 : Contact.JointCertificate 132102 9 5 9925000000000000 3 9 59427000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed5_9_46000_9_3_10494 : Contact.JointCertificate 132102 9 5 46000000000000000 3 9 94446000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed7_9_46000_7_3_6394 : Contact.JointCertificate 132102 9 7 46000000000000000 3 7 44758000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_3_13231 : Contact.JointCertificate 132102 9 8 46000000000000000 3 6 79386000000000000 :=
  walked phaseG55_ok (by decide +kernel) (by decide +kernel)

def phaseG30 : List Step := [
  ⟨8290,3150,6909,68,1961754,170988394940102⟩,
  ⟨7984,3273,6742,68,2154923,171816812950380⟩,
  ⟨7984,3273,6783,66,2348091,175976924928928⟩,
  ⟨8290,3150,7036,63,2541260,182504164976156⟩,
  ⟨8290,3150,7087,62,2734428,186732199170616⟩,
  ⟨7984,3273,6918,63,2831013,187711723264847⟩,
  ⟨7984,3273,6953,63,2927597,190061300499971⟩,
  ⟨7984,3273,6969,62,3024181,192282067861236⟩,
  ⟨7984,3273,7003,62,3120765,194597787531563⟩,
  ⟨7984,3273,7017,61,3217350,196792159752260⟩,
  ⟨7984,3273,7051,61,3313934,199148460985393⟩,
  ⟨7984,3273,7084,61,3410518,201448685718496⟩,
  ⟨7984,3273,7097,60,3507102,203712211092602⟩,
  ⟨7984,3273,7130,60,3603687,206044947317753⟩,
  ⟨7984,3273,7140,59,3700271,208213130552377⟩,
  ⟨7984,3273,7173,59,3796855,210577988164013⟩,
  ⟨7984,3273,7182,58,3893439,212793202278265⟩,
  ⟨7984,3273,7214,58,3990024,215117697688873⟩,
  ⟨7984,3273,7246,58,4086608,217455376318937⟩,
  ⟨7701,3388,7086,58,4279776,220047127529876⟩]
theorem phaseG30_ok : walk 132102 9 15 1188918 phaseG30 = true := by decide +kernel
theorem owed8_3_46000_7_6_6316 : Contact.JointCertificate 132102 3 8 46000000000000000 6 7 44212000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_5_6617 : Contact.JointCertificate 132102 4 8 46000000000000000 5 7 46319000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_5_2243 : Contact.JointCertificate 132102 4 9 63500000000000000 5 6 13458000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_4_7005 : Contact.JointCertificate 132102 5 8 46000000000000000 4 7 49035000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_4_2101 : Contact.JointCertificate 132102 5 9 63500000000000000 4 6 12606000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed6_6_10950_9_3_5470 : Contact.JointCertificate 132102 6 6 10950000000000000 3 9 49230000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed6_6_87500_9_3_7915 : Contact.JointCertificate 132102 6 6 87500000000000000 3 9 71235000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed6_6_46000_9_3_10678 : Contact.JointCertificate 132102 6 6 46000000000000000 3 9 96102000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_3_7518 : Contact.JointCertificate 132102 6 8 46000000000000000 3 7 52626000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_3_1974 : Contact.JointCertificate 132102 6 9 63500000000000000 3 6 11844000000000000 :=
  walked phaseG30_ok (by decide +kernel) (by decide +kernel)

def phaseG40 : List Step := [
  ⟨1772,727,1449,14,1735603,406710217022⟩,
  ⟨1772,727,1483,14,2150006,430893475409⟩,
  ⟨1835,697,1542,13,2564409,449373727271⟩,
  ⟨1772,727,1513,13,2771611,462575820692⟩,
  ⟨1772,727,1529,13,2978812,474750960565⟩,
  ⟨1835,697,1570,12,3186014,481522197886⟩,
  ⟨1835,697,1585,12,3393215,492899969792⟩,
  ⟨1772,727,1552,12,3600417,507136471078⟩,
  ⟨1772,727,1567,12,3807618,519254290387⟩,
  ⟨1772,727,1582,12,4014820,531512330292⟩,
  ⟨1771,727,1596,12,4222021,543089306654⟩,
  ⟨1713,754,1566,12,4429223,555843667580⟩,
  ⟨1772,727,1594,11,4636424,562086020027⟩]
theorem phaseG40_ok : walk 132102 10 16 1321020 phaseG40 = true := by decide +kernel
theorem owed10_4_17050_6_6_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 6 6 13884000000000000 :=
  walked phaseG40_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_7_5_3507 : Contact.JointCertificate 132102 5 9 63500000000000000 5 7 24549000000000000 :=
  walked phaseG40_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_6_4_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 4 6 14700000000000000 :=
  walked phaseG40_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_12775_9_3_3308 : Contact.JointCertificate 132102 7 7 12775000000000000 3 9 29772000000000000 :=
  walked phaseG40_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_46000_9_3_6441 : Contact.JointCertificate 132102 7 7 46000000000000000 3 9 57969000000000000 :=
  walked phaseG40_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_6_3_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 3 6 13884000000000000 :=
  walked phaseG40_ok (by decide +kernel) (by decide +kernel)

def phaseG41 : List Step := [
  ⟨1369,561,1112,10,1757893,150693225482⟩,
  ⟨1369,561,1137,10,2194587,159279995672⟩,
  ⟨1417,538,1175,9,2631281,165043789440⟩,
  ⟨1417,538,1199,9,3067974,173486700937⟩,
  ⟨1369,561,1178,9,3286321,179446542754⟩,
  ⟨1369,561,1190,9,3504668,183985977952⟩,
  ⟨1369,561,1203,9,3723015,188964145323⟩,
  ⟨1323,582,1179,9,3941361,192593977522⟩,
  ⟨1323,582,1191,9,4159708,197430769262⟩,
  ⟨1281,602,1171,9,4378055,201750783830⟩,
  ⟨1369,560,1217,8,4596402,203028224931⟩,
  ⟨1369,561,1227,8,4814748,207867199352⟩]
theorem phaseG41_ok : walk 132102 10 17 1321020 phaseG41 = true := by decide +kernel
theorem owed11_5_18875_6_5_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 5 6 6726000000000000 :=
  walked phaseG41_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_6_4_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 4 6 6726000000000000 :=
  walked phaseG41_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_6_3_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 3 6 6726000000000000 :=
  walked phaseG41_ok (by decide +kernel) (by decide +kernel)
theorem owed11_8_19475_6_2_1121 : Contact.JointCertificate 132102 8 11 19475000000000000 2 6 6726000000000000 :=
  walked phaseG41_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG17

section UnitScripG18
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG64 : List Step := [
  ⟨8683,3560,7376,78,2104708,228994609017885⟩,
  ⟨8683,3560,7438,77,2298283,234726331625416⟩,
  ⟨9188,3491,7862,75,2491857,262263883273483⟩,
  ⟨8683,3560,7515,74,2588645,243997173622771⟩,
  ⟨8683,3560,7556,74,2685432,247305122340729⟩,
  ⟨8683,3560,7579,73,2782219,250392344639895⟩,
  ⟨8683,3560,7601,72,2879006,253505974524085⟩,
  ⟨8683,3560,7640,72,2975793,256720915742403⟩,
  ⟨8683,3560,7661,71,3072580,259879778427521⟩,
  ⟨8683,3560,7700,71,3169367,263143732492942⟩,
  ⟨8682,3560,7718,70,3266154,266179030886920⟩,
  ⟨8683,3560,7757,70,3362942,269492393625927⟩,
  ⟨8682,3560,7774,69,3459729,272573656166550⟩,
  ⟨8681,3560,7811,69,3556516,275761025042082⟩,
  ⟨8683,3560,7828,68,3653303,278980387590084⟩,
  ⟨8683,3560,7843,67,3701696,282132730829518⟩,⟨8683,3560,7844,67,3750090,282220736618638⟩,
  ⟨8683,3560,7880,67,3846877,285397605073103⟩,
  ⟨8683,3560,7893,66,3943664,288514087404092⟩,
  ⟨8683,3560,7930,66,4040451,291836041474322⟩,
  ⟨8683,3560,7941,65,4137239,294915691312843⟩,
  ⟨8683,3560,7977,65,4234026,298196751145825⟩,
  ⟨7823,3677,7374,64,4427600,263212552758216⟩,
  ⟨7823,3677,7417,63,4621174,269190729282145⟩,
  ⟨8230,3621,7758,62,4814748,294578599841450⟩]
theorem phaseG64_ok : walk 132102 13 14 1717326 phaseG64 = true := by decide +kernel
theorem owed8_3_46000_6_10_15402 : Contact.JointCertificate 132102 3 8 46000000000000000 10 6 92412000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_9_11538 : Contact.JointCertificate 132102 4 8 46000000000000000 9 6 69228000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_9_2197 : Contact.JointCertificate 132102 4 9 63500000000000000 9 5 10985000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_8_13389 : Contact.JointCertificate 132102 5 8 46000000000000000 8 6 80334000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_8_1886 : Contact.JointCertificate 132102 5 9 63500000000000000 8 5 9430000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_7_12358 : Contact.JointCertificate 132102 6 8 46000000000000000 7 6 74148000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_6_5256 : Contact.JointCertificate 132102 7 6 151000000000000000 6 8 42048000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_46000_7_6_7104 : Contact.JointCertificate 132102 7 7 46000000000000000 6 7 49728000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_6_9490 : Contact.JointCertificate 132102 7 8 46000000000000000 6 6 56940000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed7_8_46000_7_5_7152 : Contact.JointCertificate 132102 8 7 46000000000000000 5 7 50064000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_5_12783 : Contact.JointCertificate 132102 8 8 46000000000000000 5 6 76698000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed7_9_46000_7_4_7650 : Contact.JointCertificate 132102 9 7 46000000000000000 4 7 53550000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_4_10481 : Contact.JointCertificate 132102 9 8 46000000000000000 4 6 62886000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed5_10_10125_9_3_6062 : Contact.JointCertificate 132102 10 5 10125000000000000 3 9 54558000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed5_10_46000_9_3_8978 : Contact.JointCertificate 132102 10 5 46000000000000000 3 9 80802000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_3_4189 : Contact.JointCertificate 132102 10 7 151000000000000000 3 7 29323000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_3_6538 : Contact.JointCertificate 132102 10 7 46000000000000000 3 7 45766000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_3_6076 : Contact.JointCertificate 132102 10 8 46000000000000000 3 6 36456000000000000 :=
  walked phaseG64_ok (by decide +kernel) (by decide +kernel)

def phaseG162 : List Step := [
  ⟨1813,689,1558,13,2888430,432182256267⟩,
  ⟨1813,689,1562,13,2945386,434920019548⟩,
  ⟨1749,716,1517,13,3002341,434913536774⟩,
  ⟨1749,715,1525,13,3116252,439433024113⟩,
  ⟨1749,717,1530,13,3173208,445374768471⟩,
  ⟨1749,717,1534,13,3201685,448255715668⟩,⟨1749,717,1535,13,3230163,448977410474⟩,
  ⟨1671,673,1461,12,3287119,362546812860⟩,
  ⟨1727,673,1505,12,3301358,390184330037⟩,⟨1728,674,1507,12,3315597,392583353540⟩,
  ⟨1728,674,1508,12,3344074,393223184231⟩,
  ⟨1728,674,1510,12,3372552,394504408004⟩,
  ⟨1728,674,1512,12,3401030,395789577013⟩,
  ⟨1728,674,1513,12,3415269,396433640880⟩,⟨1727,674,1514,12,3429508,397075262916⟩,
  ⟨1717,677,1508,12,3457985,396592989687⟩,
  ⟨1718,677,1510,12,3472224,397890659176⟩,⟨1717,685,1510,12,3486463,407071361588⟩,
  ⟨1708,683,1505,12,3514941,401447259385⟩,
  ⟨1708,683,1507,12,3543419,402759148829⟩,
  ⟨1708,683,1509,12,3571896,404073145258⟩,
  ⟨1708,683,1511,12,3600374,405389245327⟩,
  ⟨1708,683,1513,12,3614612,406707445661⟩,⟨1707,683,1513,12,3628851,406703179498⟩,
  ⟨1698,686,1507,12,3657329,406159133706⟩,
  ⟨1698,686,1509,12,3685806,407482883991⟩,
  ⟨1687,692,1503,12,3714284,410391126526⟩,
  ⟨1687,692,1505,12,3742762,411735095539⟩,
  ⟨1687,692,1507,12,3771240,413081190311⟩,
  ⟨1687,692,1509,12,3799717,414429407025⟩,
  ⟨1682,693,1508,12,3828195,414898401458⟩,
  ⟨1677,695,1505,12,3856673,415180391026⟩,
  ⟨1574,645,1409,11,3885151,315759253231⟩,
  ⟨1574,645,1411,11,3913628,316860880932⟩,
  ⟨1745,709,1560,12,3942106,471992457320⟩,
  ⟨1746,716,1563,12,3970584,483571587792⟩,
  ⟨1749,717,1568,12,4027539,488742763096⟩,
  ⟨1749,717,1574,12,4084494,493336344364⟩,⟨1749,717,1575,12,4141449,494103916213⟩,
  ⟨1749,717,1582,12,4198404,499510181982⟩,⟨1749,717,1583,12,4255360,500284933400⟩,
  ⟨1689,743,1545,12,4369271,505665280403⟩,
  ⟨1688,743,1557,12,4597092,515354133695⟩,
  ⟨1689,743,1574,12,4711003,529247996470⟩,⟨1689,743,1575,12,4824914,530069696526⟩,
  ⟨1634,768,1549,12,5052735,543158474878⟩,
  ⟨1689,743,1572,11,5280557,551035718235⟩,
  ⟨1689,743,1587,11,5508378,563991982654⟩,
  ⟨1634,768,1568,11,5964021,585714436777⟩,
  ⟨1634,768,1599,11,6419664,614304467018⟩]
theorem phaseG162_ok : walk 132102 21 15 2774142 phaseG162 = true := by decide +kernel
theorem owed10_7_17650_5_14_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 14 5 11570000000000000 :=
  walked phaseG162_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_17850_5_13_2314 : Contact.JointCertificate 132102 8 10 17850000000000000 13 5 11570000000000000 :=
  walked phaseG162_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_16625_6_11_2534 : Contact.JointCertificate 132102 10 9 16625000000000000 11 6 15204000000000000 :=
  walked phaseG162_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_16825_6_10_2534 : Contact.JointCertificate 132102 11 9 16825000000000000 10 6 15204000000000000 :=
  walked phaseG162_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_17025_6_9_2635 : Contact.JointCertificate 132102 12 9 17025000000000000 9 6 15810000000000000 :=
  walked phaseG162_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_17225_6_8_2635 : Contact.JointCertificate 132102 13 9 17225000000000000 8 6 15810000000000000 :=
  walked phaseG162_ok (by decide +kernel) (by decide +kernel)
theorem owed9_14_17425_6_7_2635 : Contact.JointCertificate 132102 14 9 17425000000000000 7 6 15810000000000000 :=
  walked phaseG162_ok (by decide +kernel) (by decide +kernel)

def phaseG173 : List Step := [
  ⟨1731,709,1512,13,3021994,423370916351⟩,
  ⟨1747,703,1523,13,3079672,424197036780⟩,
  ⟨1733,659,1496,12,3108511,369275422327⟩,
  ⟨1730,658,1496,12,3137349,368199640831⟩,
  ⟨1723,662,1492,12,3166188,370031070837⟩,
  ⟨1723,662,1494,12,3195027,371251019820⟩,
  ⟨1710,667,1487,12,3223866,372292392340⟩,
  ⟨1710,667,1489,12,3252704,373526382758⟩,
  ⟨1710,667,1491,12,3281543,374762432401⟩,
  ⟨1710,667,1493,12,3310381,376000538677⟩,
  ⟨1700,670,1487,12,3339220,375500412133⟩,
  ⟨1710,675,1497,12,3368058,387279174200⟩,
  ⟨1690,676,1484,12,3396897,380084089359⟩,
  ⟨1690,676,1486,12,3425736,381344622857⟩,
  ⟨1690,676,1488,12,3454575,382607240088⟩,
  ⟨1690,676,1490,12,3483413,383871938148⟩,
  ⟨1685,677,1488,12,3512252,383679770673⟩,
  ⟨1683,688,1488,12,3541091,395879719814⟩,
  ⟨1668,685,1479,12,3555510,386652036383⟩,⟨1670,685,1481,12,3562720,387948950282⟩,⟨1669,685,1481,12,3569930,387944561839⟩,
  ⟨1670,688,1483,12,3598768,392558860745⟩,
  ⟨1670,688,1485,12,3627607,393861958228⟩,
  ⟨1670,688,1487,12,3656446,395167176182⟩,
  ⟨1687,696,1501,12,3685285,413711049911⟩,
  ⟨1699,696,1511,12,3714123,420578156476⟩,
  ⟨1699,696,1513,12,3742962,421947417227⟩,
  ⟨1658,699,1486,12,3771800,406876903836⟩,
  ⟨1539,646,1378,11,3800639,299732256254⟩,
  ⟨1726,698,1539,12,3815058,442594936753⟩,⟨1728,703,1541,12,3829477,450312734320⟩,
  ⟨1730,709,1544,12,3858316,460125008236⟩,⟨1730,710,1546,12,3887155,462885505460⟩,
  ⟨1730,710,1549,12,3944832,465097618991⟩,
  ⟨1731,710,1554,12,4002510,468801070126⟩,
  ⟨1731,710,1558,12,4060187,471769859024⟩,
  ⟨1670,734,1518,12,4175542,472403780385⟩,
  ⟨1671,735,1527,12,4290896,480640949042⟩,
  ⟨1671,735,1535,12,4406251,486848699113⟩,
  ⟨1671,735,1544,12,4521605,493875912530⟩,
  ⟨1615,759,1513,12,4636959,500464249442⟩,⟨1615,759,1515,12,4752314,502086971013⟩,
  ⟨1615,759,1530,12,4867669,514333865650⟩,⟨1615,759,1531,12,4983024,515158529048⟩,
  ⟨1671,735,1555,11,5213733,524507334500⟩,
  ⟨1615,759,1536,11,5675151,543158462698⟩,
  ⟨1615,759,1567,11,6136570,570294707978⟩,
  ⟨1671,735,1596,10,6597988,588692697387⟩]
theorem phaseG173_ok : walk 132102 22 15 2906244 phaseG173 = true := by decide +kernel
theorem owed10_8_17850_5_14_2314 : Contact.JointCertificate 132102 8 10 17850000000000000 14 5 11570000000000000 :=
  walked phaseG173_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_18050_5_13_2164 : Contact.JointCertificate 132102 9 10 18050000000000000 13 5 10820000000000000 :=
  walked phaseG173_ok (by decide +kernel) (by decide +kernel)
theorem owed9_14_17425_6_8_2635 : Contact.JointCertificate 132102 14 9 17425000000000000 8 6 15810000000000000 :=
  walked phaseG173_ok (by decide +kernel) (by decide +kernel)

def phaseG112 : List Step := [
  ⟨1890,718,1615,14,2678581,498319081184⟩,
  ⟨1830,750,1576,14,2786717,508325989378⟩,
  ⟨1830,750,1585,14,2894852,515534938871⟩,
  ⟨1830,750,1594,14,3002987,522794797250⟩,
  ⟨1830,750,1600,14,3057055,527662808678⟩,
  ⟨1890,716,1629,13,3111122,518853929976⟩,
  ⟨1889,718,1632,13,3165190,524009105111⟩,
  ⟨1890,718,1637,13,3219258,527963460261⟩,
  ⟨1887,717,1639,13,3273326,528118505103⟩,
  ⟨1890,718,1644,13,3300359,533519824856⟩,⟨1889,718,1645,13,3313876,534312111104⟩,⟨1888,718,1645,13,3327393,534308230914⟩,
  ⟨1880,721,1639,13,3354427,533776337185⟩,
  ⟨1870,729,1635,13,3381461,541965336148⟩,
  ⟨1870,729,1637,13,3408495,543595303856⟩,
  ⟨1870,729,1639,13,3435528,545227661611⟩,
  ⟨1830,748,1612,13,3489596,550071534734⟩,
  ⟨1830,750,1616,13,3543663,556336463701⟩,
  ⟨1830,750,1622,13,3651799,561428119031⟩,
  ⟨1830,750,1630,13,3759934,568251342172⟩,
  ⟨1830,750,1639,13,3868069,575974019624⟩,
  ⟨1830,750,1647,13,3976204,582879630753⟩,
  ⟨1774,781,1613,13,4084340,599252267182⟩,
  ⟨1774,781,1621,13,4192475,606571435421⟩,
  ⟨1774,781,1633,13,4300610,617624326742⟩,⟨1774,781,1634,13,4408745,618549377962⟩,
  ⟨1721,809,1610,13,4625016,638874476682⟩,
  ⟨1774,781,1635,12,4841286,643862896265⟩,
  ⟨1774,781,1651,12,5057557,659380266446⟩,
  ⟨1774,781,1666,12,5273827,674123461640⟩,
  ⟨1721,809,1650,12,5706368,706660949687⟩]
theorem phaseG112_ok : walk 132102 17 15 2245734 phaseG112 = true := by decide +kernel
theorem owed10_4_17050_5_13_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 13 5 11570000000000000 :=
  walked phaseG112_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_8_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 8 6 15204000000000000 :=
  walked phaseG112_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_16625_6_7_2534 : Contact.JointCertificate 132102 10 9 16625000000000000 7 6 15204000000000000 :=
  walked phaseG112_ok (by decide +kernel) (by decide +kernel)

def phaseG17 : List Step := [
  ⟨1461,555,1172,10,1763574,168806386095⟩,
  ⟨1461,555,1203,10,2182941,180112924190⟩,
  ⟨1413,579,1180,10,2392625,184867704270⟩,
  ⟨1413,579,1193,10,2602308,189956170812⟩,
  ⟨1413,579,1205,10,2811992,194717409324⟩,
  ⟨1461,555,1232,9,3021675,196645863481⟩,
  ⟨1461,555,1243,9,3231359,200990544953⟩,
  ⟨1413,579,1217,9,3441042,206682174510⟩,
  ⟨1413,579,1229,9,3650726,211734546861⟩,
  ⟨1413,579,1241,9,3860409,216843662103⟩,
  ⟨1413,579,1252,9,4070093,221588242411⟩,
  ⟨1413,579,1264,9,4279776,226820216011⟩]
theorem phaseG17_ok : walk 132102 7 17 924714 phaseG17 = true := by decide +kernel
theorem owed11_4_18675_6_3_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 3 6 6726000000000000 :=
  walked phaseG17_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_6_2_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 2 6 6726000000000000 :=
  walked phaseG17_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG18

section UnitScripG4
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG121 : List Step := [
  ⟨6294,2392,5460,50,2794186,60198613824494⟩,
  ⟨5949,2401,5215,49,2898193,54468827359727⟩,
  ⟨5909,2423,5198,49,2950196,54962441536660⟩,
  ⟨5909,2423,5193,48,3002199,55267932978244⟩,
  ⟨5909,2423,5208,48,3054203,55662378534171⟩,
  ⟨5909,2423,5222,48,3106206,56031779889731⟩,
  ⟨5909,2423,5236,48,3158209,56402386086140⟩,
  ⟨5909,2423,5250,48,3210212,56774535104468⟩,
  ⟨5909,2423,5244,47,3262216,57101020539085⟩,
  ⟨5909,2423,5258,47,3314219,57477418852685⟩,
  ⟨5909,2423,5272,47,3366222,57855015247902⟩,
  ⟨5909,2423,5286,47,3418225,58233805189419⟩,
  ⟨5909,2423,5300,47,3470229,58613784069888⟩,
  ⟨5909,2423,5292,46,3522232,58930157013942⟩,
  ⟨5909,2423,5306,46,3574235,59313612075701⟩,
  ⟨5909,2423,5320,46,3626238,59698248739924⟩,
  ⟨5909,2423,5333,46,3678242,60056465047500⟩,
  ⟨5909,2423,5347,46,3730245,60443625017120⟩,
  ⟨5569,2450,5094,45,3834251,55286662831339⟩,
  ⟨5569,2450,5121,45,3938258,56010205660368⟩,
  ⟨5569,2450,5123,44,4042264,56667119257070⟩,
  ⟨5569,2450,5149,44,4146271,57375687206502⟩,
  ⟨5569,2450,5150,43,4250277,58053756627970⟩,
  ⟨5569,2450,5175,43,4354284,58746824010700⟩,
  ⟨5569,2450,5201,43,4458290,59473689517712⟩,
  ⟨5266,2475,4991,42,4666303,55391301942520⟩,
  ⟨5569,2450,5264,42,4874316,61985647760764⟩,
  ⟨5569,2450,5284,41,5082329,63360279185674⟩,
  ⟨5569,2450,5301,40,5290342,64715649093643⟩,
  ⟨5078,2489,4985,39,5706368,58058241640799⟩]
theorem phaseG121_ok : walk 132102 18 14 2377836 phaseG121 = true := by decide +kernel
theorem owed8_3_46000_6_15_12640 : Contact.JointCertificate 132102 3 8 46000000000000000 15 6 75840000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_14_13588 : Contact.JointCertificate 132102 4 8 46000000000000000 14 6 81528000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_14_3667 : Contact.JointCertificate 132102 4 9 63500000000000000 14 5 18335000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_13_15006 : Contact.JointCertificate 132102 5 8 46000000000000000 13 6 90036000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_13_3293 : Contact.JointCertificate 132102 5 9 63500000000000000 13 5 16465000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_12_12848 : Contact.JointCertificate 132102 6 8 46000000000000000 12 6 77088000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_12_2939 : Contact.JointCertificate 132102 6 9 63500000000000000 12 5 14695000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_11_5361 : Contact.JointCertificate 132102 7 6 151000000000000000 11 8 42888000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_11_14532 : Contact.JointCertificate 132102 7 8 46000000000000000 11 6 87192000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_11_2605 : Contact.JointCertificate 132102 7 9 63500000000000000 11 5 13025000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_171800_8_10_4494 : Contact.JointCertificate 132102 8 6 171800000000000000 10 8 35952000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_10_15132 : Contact.JointCertificate 132102 8 8 46000000000000000 10 6 90792000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_10_1982 : Contact.JointCertificate 132102 8 9 55000000000000000 10 5 9910000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_8_9_4690 : Contact.JointCertificate 132102 9 6 151000000000000000 9 8 37520000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_9_46000_7_9_8054 : Contact.JointCertificate 132102 9 7 46000000000000000 9 7 56378000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_9_16916 : Contact.JointCertificate 132102 9 8 46000000000000000 9 6 101496000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_9_1721 : Contact.JointCertificate 132102 9 9 55000000000000000 9 5 8605000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_8_4577 : Contact.JointCertificate 132102 10 6 151000000000000000 8 8 36616000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_8_4267 : Contact.JointCertificate 132102 10 7 151000000000000000 8 7 29869000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_8_6199 : Contact.JointCertificate 132102 10 7 46000000000000000 8 7 43393000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_8_12620 : Contact.JointCertificate 132102 10 8 46000000000000000 8 6 75720000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_8_7_4383 : Contact.JointCertificate 132102 11 6 151000000000000000 7 8 35064000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_7_4186 : Contact.JointCertificate 132102 11 7 151000000000000000 7 7 29302000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_7_6806 : Contact.JointCertificate 132102 11 7 46000000000000000 7 7 47642000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_7_12130 : Contact.JointCertificate 132102 11 8 46000000000000000 7 6 72780000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_171800_8_6_3448 : Contact.JointCertificate 132102 12 6 171800000000000000 6 8 27584000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_6_3951 : Contact.JointCertificate 132102 12 7 171800000000000000 6 7 27657000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_6_7214 : Contact.JointCertificate 132102 12 7 126000000000000000 6 7 50498000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_6_7669 : Contact.JointCertificate 132102 12 7 46000000000000000 6 7 53683000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_6_11870 : Contact.JointCertificate 132102 12 8 46000000000000000 6 6 71220000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_5_4736 : Contact.JointCertificate 132102 13 6 171800000000000000 5 8 37888000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_5_3789 : Contact.JointCertificate 132102 13 7 183000000000000000 5 7 26523000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_5_4091 : Contact.JointCertificate 132102 13 7 146000000000000000 5 7 28637000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_5_6218 : Contact.JointCertificate 132102 13 7 78000000000000000 5 7 43526000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_5_16839 : Contact.JointCertificate 132102 13 7 46000000000000000 5 7 117873000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_6_5_11339 : Contact.JointCertificate 132102 13 8 46000000000000000 5 6 68034000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_151000_8_4_3702 : Contact.JointCertificate 132102 14 6 151000000000000000 4 8 29616000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_4_3876 : Contact.JointCertificate 132102 14 7 160000000000000000 4 7 27132000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_4_5120 : Contact.JointCertificate 132102 14 7 99000000000000000 4 7 35840000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_4_11355 : Contact.JointCertificate 132102 14 7 46000000000000000 4 7 79485000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_14_46000_6_4_13703 : Contact.JointCertificate 132102 14 8 46000000000000000 4 6 82218000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed5_15_10425_9_3_4160 : Contact.JointCertificate 132102 15 5 10425000000000000 3 9 37440000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed5_15_46000_9_3_8885 : Contact.JointCertificate 132102 15 5 46000000000000000 3 9 79965000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_8_3_4267 : Contact.JointCertificate 132102 15 6 151000000000000000 3 8 34136000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_3_3537 : Contact.JointCertificate 132102 15 7 193000000000000000 3 7 24759000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_3_3805 : Contact.JointCertificate 132102 15 7 160000000000000000 3 7 26635000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_3_5233 : Contact.JointCertificate 132102 15 7 99000000000000000 3 7 36631000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_3_14102 : Contact.JointCertificate 132102 15 7 46000000000000000 3 7 98714000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_15_46000_6_3_6275 : Contact.JointCertificate 132102 15 8 46000000000000000 3 6 37650000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)
theorem owed8_16_46000_6_2_7370 : Contact.JointCertificate 132102 16 8 46000000000000000 2 6 44220000000000000 :=
  walked phaseG121_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG4

section UnitScripG7
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG109 : List Step := [
  ⟨6746,2563,5813,54,2656290,77930277810098⟩,
  ⟨6340,2599,5524,53,2758853,70904734398349⟩,
  ⟨6340,2598,5555,53,2861416,71841421195333⟩,
  ⟨6340,2599,5555,52,2912698,72413952752466⟩,
  ⟨6340,2599,5570,52,2963979,72898042138610⟩,
  ⟨6340,2599,5585,52,3015260,73383725552277⟩,
  ⟨6340,2599,5600,52,3066541,73870997391390⟩,
  ⟨6340,2599,5596,51,3117823,74310531722306⟩,
  ⟨6340,2599,5611,51,3169104,74802338446236⟩,
  ⟨6340,2599,5626,51,3220386,75295724155123⟩,
  ⟨6340,2599,5641,51,3271667,75790682805488⟩,
  ⟨6340,2599,5656,51,3322949,76287208259171⟩,
  ⟨6340,2599,5650,50,3374230,76713016702939⟩,
  ⟨6340,2599,5665,50,3425511,77214092449095⟩,
  ⟨6340,2599,5679,50,3476792,77684542930224⟩,
  ⟨6340,2599,5694,50,3528074,78190401454794⟩,
  ⟨6340,2599,5709,50,3579355,78697813712007⟩,
  ⟨6340,2599,5701,49,3630636,79115689084928⟩,
  ⟨6340,2599,5715,49,3681917,79593611380548⟩,
  ⟨5980,2631,5471,49,3733198,73108150953434⟩,⟨5980,2631,5473,49,3784480,73173916828848⟩,
  ⟨5980,2631,5477,48,3887042,74012523953506⟩,
  ⟨5980,2631,5505,48,3989605,74945016328894⟩,
  ⟨5980,2631,5509,47,4092168,75841293684630⟩,
  ⟨5980,2631,5536,47,4194731,76754447534728⟩,
  ⟨5980,2631,5564,47,4297293,77710816954421⟩,
  ⟨5658,2659,5344,46,4502418,72483717329815⟩,
  ⟨5658,2659,5370,45,4707543,74202173081840⟩,
  ⟨5980,2631,5660,45,4912669,82827745194026⟩,
  ⟨5980,2631,5682,44,5117794,84610718327898⟩,
  ⟨5028,2715,4970,41,5528044,66867939393556⟩]
theorem phaseG109_ok : walk 132102 17 14 2245734 phaseG109 = true := by decide +kernel
theorem owed8_3_46000_6_14_13042 : Contact.JointCertificate 132102 3 8 46000000000000000 14 6 78252000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_13_14278 : Contact.JointCertificate 132102 4 8 46000000000000000 13 6 85668000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_13_3390 : Contact.JointCertificate 132102 4 9 63500000000000000 13 5 16950000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_12_16181 : Contact.JointCertificate 132102 5 8 46000000000000000 12 6 97086000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_12_3024 : Contact.JointCertificate 132102 5 9 63500000000000000 12 5 15120000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_11_11072 : Contact.JointCertificate 132102 6 8 46000000000000000 11 6 66432000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_11_2677 : Contact.JointCertificate 132102 6 9 63500000000000000 11 5 13385000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_10_5196 : Contact.JointCertificate 132102 7 6 151000000000000000 10 8 41568000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_10_12321 : Contact.JointCertificate 132102 7 8 46000000000000000 10 6 73926000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_10_2350 : Contact.JointCertificate 132102 7 9 63500000000000000 10 5 11750000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_171800_8_9_4555 : Contact.JointCertificate 132102 8 6 171800000000000000 9 8 36440000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_9_14414 : Contact.JointCertificate 132102 8 8 46000000000000000 9 6 86484000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_9_1767 : Contact.JointCertificate 132102 8 9 55000000000000000 9 5 8835000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_8_8_4640 : Contact.JointCertificate 132102 9 6 151000000000000000 8 8 37120000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_9_46000_7_8_7108 : Contact.JointCertificate 132102 9 7 46000000000000000 8 7 49756000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_8_16026 : Contact.JointCertificate 132102 9 8 46000000000000000 8 6 96156000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_7_4443 : Contact.JointCertificate 132102 10 6 151000000000000000 7 8 35544000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_7_4710 : Contact.JointCertificate 132102 10 7 151000000000000000 7 7 32970000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_7_6297 : Contact.JointCertificate 132102 10 7 46000000000000000 7 7 44079000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_7_9852 : Contact.JointCertificate 132102 10 8 46000000000000000 7 6 59112000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_8_6_4381 : Contact.JointCertificate 132102 11 6 151000000000000000 6 8 35048000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_6_4642 : Contact.JointCertificate 132102 11 7 151000000000000000 6 7 32494000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_6_6972 : Contact.JointCertificate 132102 11 7 46000000000000000 6 7 48804000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_6_14209 : Contact.JointCertificate 132102 11 8 46000000000000000 6 6 85254000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_171800_8_5_3438 : Contact.JointCertificate 132102 12 6 171800000000000000 5 8 27504000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_5_4375 : Contact.JointCertificate 132102 12 7 171800000000000000 5 7 30625000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_5_5669 : Contact.JointCertificate 132102 12 7 126000000000000000 5 7 39683000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_5_7947 : Contact.JointCertificate 132102 12 7 46000000000000000 5 7 55629000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_5_14724 : Contact.JointCertificate 132102 12 8 46000000000000000 5 6 88344000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_4_4328 : Contact.JointCertificate 132102 13 6 171800000000000000 4 8 34624000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_4_3971 : Contact.JointCertificate 132102 13 7 183000000000000000 4 7 27797000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_4_5230 : Contact.JointCertificate 132102 13 7 146000000000000000 4 7 36610000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_4_7569 : Contact.JointCertificate 132102 13 7 78000000000000000 4 7 52983000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_4_14574 : Contact.JointCertificate 132102 13 7 46000000000000000 4 7 102018000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_6_4_11458 : Contact.JointCertificate 132102 13 8 46000000000000000 4 6 68748000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed5_14_10425_9_3_4456 : Contact.JointCertificate 132102 14 5 10425000000000000 3 9 40104000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed5_14_46000_9_3_6623 : Contact.JointCertificate 132102 14 5 46000000000000000 3 9 59607000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_151000_8_3_3602 : Contact.JointCertificate 132102 14 6 151000000000000000 3 8 28816000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_3_4350 : Contact.JointCertificate 132102 14 7 160000000000000000 3 7 30450000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_3_6030 : Contact.JointCertificate 132102 14 7 99000000000000000 3 7 42210000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_3_12079 : Contact.JointCertificate 132102 14 7 46000000000000000 3 7 84553000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_14_46000_6_3_11794 : Contact.JointCertificate 132102 14 8 46000000000000000 3 6 70764000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)
theorem owed8_15_46000_6_2_7512 : Contact.JointCertificate 132102 15 8 46000000000000000 2 6 45072000000000000 :=
  walked phaseG109_ok (by decide +kernel) (by decide +kernel)

def phaseG59 : List Step := [
  ⟨1129,463,926,8,2033684,71701114171⟩,
  ⟨1129,463,948,8,2481929,76010344246⟩,
  ⟨1129,463,957,8,2593991,77810352789⟩,
  ⟨1124,466,956,8,2650022,78499301501⟩,
  ⟨1206,422,1000,7,2678037,76020127764⟩,
  ⟨1206,422,1002,7,2706052,76393336522⟩,
  ⟨1206,422,1003,7,2734068,76580291425⟩,
  ⟨1167,442,974,7,2762083,77687806913⟩,
  ⟨1167,443,975,7,2818113,78219768653⟩,
  ⟨1167,443,978,7,2930174,78814296932⟩,
  ⟨1167,443,986,7,3154296,80410809240⟩,
  ⟨1167,443,995,7,3378418,82226010873⟩,
  ⟨1167,443,1005,7,3602541,84266407195⟩,
  ⟨1129,463,985,7,3826663,87258882998⟩,
  ⟨1129,463,995,7,4050785,89449395845⟩,
  ⟨1129,463,1005,7,4274907,91666349576⟩,
  ⟨1094,481,987,7,4499030,94372333678⟩,
  ⟨1094,481,997,7,4723152,96730058672⟩,
  ⟨1094,481,1007,7,4947274,99114994857⟩,
  ⟨1062,499,992,7,5171396,102557849606⟩]
theorem phaseG59_ok : walk 132102 12 17 1585224 phaseG59 = true := by decide +kernel
theorem owed12_4_20300_5_8_1121 : Contact.JointCertificate 132102 4 12 20300000000000000 8 5 5605000000000000 :=
  walked phaseG59_ok (by decide +kernel) (by decide +kernel)
theorem owed12_5_20500_5_7_1121 : Contact.JointCertificate 132102 5 12 20500000000000000 7 5 5605000000000000 :=
  walked phaseG59_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG7

section UnitAdditionalG0
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def jointAdditional0 : List Step := [
  ⟨1889,774,1612,15,2462310,557315705470⟩,
  ⟨1889,774,1621,15,2570446,565069461193⟩,
  ⟨1980,752,1676,14,2678581,595399174556⟩,
  ⟨1980,752,1685,14,2786717,603313817411⟩,
  ⟨1980,752,1694,14,2894852,611281615614⟩,
  ⟨1980,752,1703,14,3002987,619302269847⟩,
  ⟨1888,774,1643,14,3111122,598417722416⟩,
  ⟨1889,774,1653,14,3219258,607444348691⟩,
  ⟨1889,774,1662,14,3327393,615618933702⟩,
  ⟨1889,774,1671,14,3435528,623846736860⟩,
  ⟨1889,774,1678,14,3489596,630290262556⟩,
  ⟨1781,730,1579,13,3543663,498312975262⟩,
  ⟨1880,733,1657,13,3570697,566056131969⟩,
  ⟨1880,733,1659,13,3597731,567730554593⟩,
  ⟨1880,733,1661,13,3624765,569407362072⟩,
  ⟨1875,734,1659,13,3651799,569204419597⟩,
  ⟨1875,734,1661,13,3678833,570884795661⟩,
  ⟨1850,740,1645,13,3705867,566260662633⟩,
  ⟨1850,740,1647,13,3732901,567951315853⟩,
  ⟨1850,740,1649,13,3759934,569644362550⟩,
  ⟨1850,740,1651,13,3786968,571339797812⟩,
  ⟨1850,740,1653,13,3814002,573037616690⟩,
  ⟨1850,740,1655,13,3827519,574737814196⟩,⟨1848,740,1654,13,3841036,573872584348⟩,
  ⟨1889,772,1684,13,3868069,652198183945⟩,
  ⟨1889,774,1687,13,3922136,658421798349⟩,⟨1889,774,1689,13,3976204,660336002192⟩,
  ⟨1889,774,1697,13,4084340,668021614814⟩,
  ⟨1889,774,1705,13,4192475,675774151332⟩,
  ⟨1805,794,1655,13,4408745,660053534696⟩,
  ⟨1805,794,1672,13,4625016,676766782592⟩,
  ⟨1803,794,1688,13,4841286,692673171657⟩,
  ⟨1680,824,1588,12,5273827,667186360305⟩,
  ⟨1730,813,1656,12,5706368,720458765398⟩]
theorem jointAdditional0_ok : walk 132102 17 15 2245734 jointAdditional0 = true := by decide +kernel
theorem owed6_2_46000_9_15_2023 : Contact.JointCertificate 132102 2 6 46000000000000000 15 9 18207000000000000 :=
  walked jointAdditional0_ok (by decide +kernel) (by decide +kernel)

def jointAdditional1 : List Step := [
  ⟨5661,2321,4910,45,2816476,47386339862989⟩,
  ⟨5661,2321,4944,44,3035635,48591670929883⟩,
  ⟨5661,2321,4976,44,3145214,49372562266587⟩,
  ⟨5661,2321,4981,43,3254793,49928647446260⟩,
  ⟨5661,2321,5008,43,3364373,50597832369691⟩,
  ⟨5661,2321,5035,43,3473952,51273263791641⟩,
  ⟨5661,2321,5039,42,3583531,51863456839857⟩,
  ⟨5661,2321,5065,42,3693110,52523589426677⟩,
  ⟨5661,2321,5068,41,3802689,53140487856269⟩,
  ⟨5661,2321,5094,41,3912268,53812708493053⟩,
  ⟨5661,2321,5119,41,4021847,54462811662722⟩,
  ⟨5661,2321,5120,40,4131426,55089735117605⟩,
  ⟨5661,2321,5145,40,4241006,55751687248577⟩,
  ⟨5661,2321,5170,40,4350585,56417258038852⟩,
  ⟨5183,2436,4855,40,4460164,53059286702029⟩,⟨5183,2436,4857,40,4569743,53112927584115⟩,
  ⟨5412,2381,5047,39,4788901,56568701167454⟩,
  ⟨5412,2381,5065,38,5008059,57823056280999⟩,
  ⟨5412,2381,5113,38,5227218,59169059536837⟩,
  ⟨5412,2381,5128,37,5446376,60436180797951⟩,
  ⟨5041,2470,4895,36,5884692,58840651276156⟩]
theorem jointAdditional1_ok : walk 132102 18 15 2377836 jointAdditional1 = true := by decide +kernel
theorem owed6_3_46000_9_15_6000 : Contact.JointCertificate 132102 3 6 46000000000000000 15 9 54000000000000000 :=
  walked jointAdditional1_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitAdditionalG0
