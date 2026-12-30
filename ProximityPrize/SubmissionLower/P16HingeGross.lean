import ProximityPrize.SubmissionLower.P16BevelTangent
set_option Elab.async false
set_option linter.all false

section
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
  decide (d≤178315 ∧ e*(j+178315-d)+j ≤ m*178315) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def pairFits (b u n c v p : ℕ) (x : Step) :=
  decide (Below b u (x.total+c+b) (x.width+v+u) n ∧ Below c v (x.total+b+c) (x.width+u+v) p)

def walk (d b u : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178315 ≤ i)
  | i,x::xs => feasible d b u i x && walk d b u x.high xs

theorem traverse {xs : List Step} (h : walk d (b+c) (u+v) i xs=true)
    (hf : xs.all (pairFits b u n c v p)=true)
    (hi : i≤L) (hl : L≤(b+c+(u+v))*178315) (hj : i<L) :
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
  refine ⟨hc.1,hc.2,fun L hi hl => ?_⟩
  rw [walk,Bool.and_eq_true] at h
  rw [List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
  by_cases hx : L≤x.high
  · have he := h.1
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩ := he
    exact ⟨_,_,_,_,_,meter_sound hm,
      interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
  exact traverse h.2 hf.2 (by omega) hl (by omega)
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
  ⟨2347,962,2069,18,3244770,1461980431110⟩,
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
  ⟨1368,561,1175,10,2868361,165848466377⟩,
  ⟨1368,561,1182,10,2923772,168301667990⟩,
  ⟨1368,561,1184,10,2951477,169005870054⟩,
  ⟨1451,522,1227,9,2979182,166929522131⟩,
  ⟨1451,522,1229,9,3006887,167596880872⟩,
  ⟨1451,522,1230,9,3034592,167931065203⟩,
  ⟨1417,538,1206,9,3090002,169448231518⟩,
  ⟨1417,538,1210,9,3200822,170834346305⟩,
  ⟨1417,538,1217,9,3311642,173273601691⟩,
  ⟨1417,538,1223,9,3422462,175378037003⟩,
  ⟨1417,538,1229,9,3533282,177494975959⟩,
  ⟨1368,561,1197,9,3644102,180319236927⟩,
  ⟨1368,561,1203,9,3754922,182550443854⟩,
  ⟨1368,561,1212,9,3976563,185921602082⟩,
  ⟨1368,561,1224,9,4198203,190461291618⟩,
  ⟨1322,582,1201,9,4419843,195217330582⟩,
  ⟨1322,582,1214,9,4641483,200424860783⟩,
  ⟨1322,582,1226,9,4863124,205299313628⟩,
  ⟨1279,601,1205,9,5084764,209372570762⟩,
  ⟨1279,601,1185,8,5528044,213250266275⟩]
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
  ⟨2347,962,2143,16,4548575,1672604880627⟩,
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
  ⟨1755,772,1564,13,3640845,561629598664⟩,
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
  ⟨15700,5966,13060,138,1832880,2046595324518801⟩,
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
  ⟨1869,710,1606,13,3035635,492994134450⟩,
  ⟨1869,710,1614,13,3145214,499051280641⟩,
  ⟨1869,710,1621,13,3200004,504381693387⟩,
  ⟨1869,710,1625,13,3254793,507440329487⟩,
  ⟨1869,710,1628,13,3282188,509740340604⟩,
  ⟨1869,710,1629,13,3295886,510508158024⟩,
  ⟨1808,741,1584,13,3309583,517170701311⟩,
  ⟨1808,741,1586,13,3364373,518781003543⟩,
  ⟨1808,741,1593,13,3473952,524436269297⟩,
  ⟨1808,741,1601,13,3583531,530935829972⟩,
  ⟨1808,741,1610,13,3693110,538293900858⟩,
  ⟨1808,741,1618,13,3802689,544875026339⟩,
  ⟨1751,770,1583,13,3912268,556168577633⟩,
  ⟨1751,770,1592,13,4021847,563972632518⟩,
  ⟨1751,770,1600,13,4131426,570951268375⟩,
  ⟨1751,770,1609,13,4241006,578848636351⟩,
  ⟨1751,770,1617,13,4350585,585914020511⟩,
  ⟨1808,741,1639,12,4460164,582346107628⟩,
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
  ⟨1282,564,1163,9,4179074,169398876553⟩,
  ⟨1282,564,1168,9,4235928,171190063422⟩,
  ⟨1238,582,1138,9,4292782,170481939443⟩,
  ⟨1238,582,1141,9,4349636,171585131391⟩,
  ⟨1238,582,1144,9,4406490,172691423027⟩,
  ⟨1238,582,1147,9,4463344,173800794191⟩,
  ⟨1238,582,1150,9,4491771,174913224503⟩,
  ⟨1298,519,1167,8,4520198,152382370331⟩,
  ⟨1298,519,1168,8,4548625,152700909898⟩,
  ⟨1298,519,1170,8,4577052,153340198022⟩,
  ⟨1298,519,1171,8,4605479,153660728841⟩,
  ⟨1298,519,1172,8,4633906,153981564988⟩,
  ⟨1298,519,1174,8,4662333,154624151031⟩,
  ⟨1298,519,1175,8,4690760,154945899824⟩,
  ⟨1329,545,1198,8,4747614,179414814610⟩,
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
  ⟨1354,555,1164,10,2787504,158847388809⟩,
  ⟨1457,510,1224,9,2815570,158836609186⟩,
  ⟨1457,510,1225,9,2843636,159154193924⟩,
  ⟨1403,533,1186,9,2899768,159724494751⟩,
  ⟨1403,533,1190,9,3012032,161054626438⟩,
  ⟨1403,533,1197,9,3124296,163395752969⟩,
  ⟨1403,533,1203,9,3236560,165415926021⟩,
  ⟨1403,533,1209,9,3348824,167448471858⟩,
  ⟨1403,533,1215,9,3461088,169493309170⟩,
  ⟨1354,555,1183,9,3573352,171503875424⟩,
  ⟨1354,555,1189,9,3685616,173650841647⟩,
  ⟨1354,555,1199,9,3910144,177257455610⟩,
  ⟨1307,575,1175,9,4134672,180562801352⟩,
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
  ⟨15700,6437,13128,146,1806079,2332491852465279⟩,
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
  ⟨8032,3293,7021,67,2831990,184483715232734⟩,
  ⟨8032,3293,7058,67,2930221,186892091058520⟩,
  ⟨8032,3293,7076,66,3028452,189154623623894⟩,
  ⟨8032,3293,7113,66,3126683,191600007559343⟩,
  ⟨8032,3293,7130,65,3224914,193901220032190⟩,
  ⟨8032,3293,7154,65,3274030,195509959011042⟩,
  ⟨8032,3293,7152,64,3323145,196626195039342⟩,
  ⟨8032,3293,7181,64,3421376,198590710923846⟩,
  ⟨8032,3293,7206,64,3470492,200291590917272⟩,
  ⟨8032,3293,7203,63,3519607,201432634723595⟩,
  ⟨8032,3293,7231,63,3617838,203357887709650⟩,
  ⟨8032,3293,7266,63,3716069,205776296021920⟩,
  ⟨8032,3293,7278,62,3814300,208065933770040⟩,
  ⟨8032,3293,7313,62,3912531,210519217621587⟩,
  ⟨8032,3293,7324,61,4010762,212856849028780⟩,
  ⟨8032,3293,7358,61,4108993,215284378725656⟩,
  ⟨8032,3293,7367,60,4207224,217598463570191⟩,
  ⟨7215,3391,6792,59,4403686,189795522673888⟩,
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
  ⟨2436,999,2105,19,2845928,1607619325458⟩,
  ⟨2436,999,2121,19,2945400,1637961372086⟩,
  ⟨2436,999,2132,19,3044872,1658979698702⟩,
  ⟨2436,999,2122,18,3144344,1673317204109⟩,
  ⟨2436,999,2132,18,3243816,1692801545032⟩,
  ⟨2436,999,2143,18,3343288,1714357504587⟩,
  ⟨2436,999,2153,18,3442760,1734064725639⟩,
  ⟨2436,999,2164,18,3542232,1755863913236⟩,
  ⟨2436,999,2175,18,3641704,1777866468603⟩,
  ⟨2360,1038,2132,18,3840648,1821102773456⟩,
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
  ⟨10772,5063,10129,90,4279776,931368205386866⟩]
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
  ⟨1118,458,944,8,2483719,73767958770⟩,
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
  ⟨2376,974,2112,18,3457676,1574712376546⟩,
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
  ⟨6837,2803,5908,59,2518395,92946701249381⟩,
  ⟨7269,2762,6277,58,2720633,105767558640289⟩,
  ⟨6837,2803,5974,57,2821752,96716459962456⟩,
  ⟨6837,2803,6006,57,2922870,98001450788344⟩,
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
  ⟨6837,2803,6243,52,4035177,111964000660582⟩,
  ⟨6837,2803,6248,51,4136295,113194907334361⟩,
  ⟨6837,2803,6277,51,4237414,114485651309024⟩,
  ⟨6455,2840,5999,50,4338533,106010030620147⟩,
  ⟨6113,2873,5766,49,4540770,99227813814195⟩,
  ⟨6455,2840,6075,49,4743008,110456192929256⟩,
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
  ⟨1813,743,1596,13,3474072,549818063266⟩,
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
  ⟨7420,3042,6505,62,2878874,135203338913173⟩,
  ⟨7420,3042,6521,61,2978549,136868718888466⟩,
  ⟨7420,3042,6555,61,3078224,138635471458879⟩,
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
  ⟨7420,3042,6695,58,3676273,149082459773801⟩,
  ⟨7420,3042,6705,57,3775948,150779894770717⟩,
  ⟨7420,3042,6737,57,3875623,152552016271585⟩,
  ⟨7013,3086,6445,56,3975298,141676960450591⟩,
  ⟨7420,3042,6777,56,4074973,156034598871036⟩,
  ⟨7420,3042,6809,56,4174648,157841740616604⟩,
  ⟨7420,3042,6816,55,4274323,159582856698363⟩,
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
  ⟨1430,543,1215,10,2724690,169928331405⟩,
  ⟨1381,566,1188,10,2943443,173261600422⟩,
  ⟨1381,566,1197,10,3052819,176518205013⟩,
  ⟨1381,566,1202,10,3107507,178343303098⟩,
  ⟨1447,535,1232,9,3134851,176688170582⟩,
  ⟨1447,535,1233,9,3162195,177040385456⟩,
  ⟨1447,535,1234,9,3189540,177392951221⟩,
  ⟨1447,535,1236,9,3216884,178099133955⟩,
  ⟨1447,535,1237,9,3244228,178452750182⟩,
  ⟨1430,543,1226,9,3271572,179626551428⟩,
  ⟨1430,543,1229,9,3380948,180706113829⟩,
  ⟨1430,543,1235,9,3490324,182877402161⟩,
  ⟨1430,543,1241,9,3599700,185064234044⟩,
  ⟨1381,566,1209,9,3709077,188070138871⟩,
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
  ⟨8571,3514,7275,72,2295158,232081709380805⟩,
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
  ⟨2405,986,2073,19,2741158,1510388942066⟩,
  ⟨2487,945,2137,18,2945877,1532860866308⟩,
  ⟨2405,986,2089,18,3048237,1569571893336⟩,
  ⟨2405,986,2100,18,3150597,1590019393058⟩,
  ⟨2405,986,2111,18,3252957,1610594213532⟩,
  ⟨2405,986,2122,18,3355316,1631295171833⟩,
  ⟨2405,986,2133,18,3457676,1652159415968⟩,
  ⟨2405,986,2144,18,3560036,1673178018555⟩,
  ⟨2405,986,2130,17,3662396,1685508895322⟩,
  ⟨2405,986,2140,17,3764755,1704996904367⟩,
  ⟨2405,986,2150,17,3867115,1724588310112⟩,
  ⟨2405,986,2161,17,3969475,1746257050613⟩,
  ⟨2327,1024,2117,17,4174194,1787515475219⟩,
  ⟨2327,1024,2138,17,4378914,1831273067486⟩,
  ⟨2327,1024,2158,17,4583633,1873364427626⟩,
  ⟨2405,986,2207,16,4788353,1890150341394⟩,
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
  ⟨10011,3804,8573,81,2538873,371508992457458⟩,
  ⟨9481,3887,8229,81,2634216,349025682201707⟩,
  ⟨9481,3887,8256,80,2729559,353447596858903⟩,
  ⟨9481,3887,8299,80,2824903,358002828738870⟩,
  ⟨9481,3887,8324,79,2920246,362374267864293⟩,
  ⟨9481,3887,8348,78,3015589,366754214243985⟩,
  ⟨9481,3887,8391,78,3110932,371420908354260⟩,
  ⟨9481,3887,8413,77,3206276,375745051493412⟩,
  ⟨9481,3887,8435,76,3301619,380192574346756⟩,
  ⟨9481,3887,8476,76,3396962,384750296011170⟩,
  ⟨9481,3887,8496,75,3492305,389145168502629⟩,
  ⟨9481,3887,8536,75,3587649,393656844006079⟩,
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
  ⟨1772,727,1597,12,4222021,543933728935⟩,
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
  ⟨1418,539,1175,9,2631281,165612144284⟩,
  ⟨1418,539,1200,9,3067974,174441616817⟩,
  ⟨1369,561,1178,9,3286321,179446542754⟩,
  ⟨1369,561,1190,9,3504668,183985977952⟩,
  ⟨1369,561,1203,9,3723015,188964145323⟩,
  ⟨1323,582,1179,9,3941361,192593977522⟩,
  ⟨1323,582,1191,9,4159708,197430769262⟩,
  ⟨1281,602,1171,9,4378055,201750783830⟩,
  ⟨1369,561,1216,8,4596402,203345194556⟩,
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
  ⟨8683,3560,7719,70,3266154,266264654524873⟩,
  ⟨8683,3560,7757,70,3362942,269492393625927⟩,
  ⟨8683,3560,7775,69,3459729,272660595809756⟩,
  ⟨8683,3560,7813,69,3556516,275936011090369⟩,
  ⟨8683,3560,7828,68,3653303,278980387590084⟩,
  ⟨8683,3560,7843,67,3750090,282132730829518⟩,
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
  ⟨1749,717,1517,13,3002341,436076392541⟩,
  ⟨1749,717,1525,13,3116252,441786736009⟩,
  ⟨1749,717,1530,13,3173208,445374768471⟩,
  ⟨1749,717,1535,13,3230163,448977410474⟩,
  ⟨1749,717,1539,13,3287119,451870009776⟩,
  ⟨1728,674,1506,12,3315597,391944044109⟩,
  ⟨1728,674,1508,12,3344074,393223184231⟩,
  ⟨1728,674,1510,12,3372552,394504408004⟩,
  ⟨1728,674,1512,12,3401030,395789577013⟩,
  ⟨1728,674,1514,12,3429508,397078225434⟩,
  ⟨1728,674,1516,12,3457985,398368955095⟩,
  ⟨1728,674,1518,12,3486463,399661762957⟩,
  ⟨1708,683,1505,12,3514941,401447259385⟩,
  ⟨1708,683,1507,12,3543419,402759148829⟩,
  ⟨1708,683,1509,12,3571896,404073145258⟩,
  ⟨1708,683,1511,12,3600374,405389245327⟩,
  ⟨1708,683,1513,12,3628851,406707445661⟩,
  ⟨1708,683,1515,12,3657329,408027742859⟩,
  ⟨1708,683,1517,12,3685806,409350133490⟩,
  ⟨1687,692,1503,12,3714284,410391126526⟩,
  ⟨1687,692,1505,12,3742762,411735095539⟩,
  ⟨1687,692,1507,12,3771240,413081190311⟩,
  ⟨1687,692,1509,12,3799717,414429407025⟩,
  ⟨1687,692,1511,12,3828195,415779741833⟩,
  ⟨1687,692,1513,12,3856673,417132190858⟩,
  ⟨1574,645,1409,11,3885151,315759253231⟩,
  ⟨1574,645,1411,11,3913628,316860880932⟩,
  ⟨1749,717,1563,12,3942106,484930356237⟩,
  ⟨1749,717,1565,12,3970584,486453614760⟩,
  ⟨1749,717,1568,12,4027539,488742763096⟩,
  ⟨1749,717,1574,12,4141449,493336344364⟩,
  ⟨1749,717,1583,12,4255360,500284933400⟩,
  ⟨1689,743,1545,12,4369271,505665280403⟩,
  ⟨1689,743,1558,12,4597092,516177454460⟩,
  ⟨1689,743,1574,12,4824914,529247996470⟩,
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
  ⟨1731,710,1512,13,3021994,424503342411⟩,
  ⟨1731,710,1512,13,3079672,424503342411⟩,
  ⟨1733,659,1496,12,3108511,369275422327⟩,
  ⟨1733,659,1498,12,3137349,370489742648⟩,
  ⟨1733,659,1500,12,3166188,371706092024⟩,
  ⟨1733,659,1502,12,3195027,372924468183⟩,
  ⟨1710,667,1487,12,3223866,372292392340⟩,
  ⟨1710,667,1489,12,3252704,373526382758⟩,
  ⟨1710,667,1491,12,3281543,374762432401⟩,
  ⟨1710,667,1493,12,3310381,376000538677⟩,
  ⟨1710,667,1495,12,3339220,377240698970⟩,
  ⟨1710,667,1497,12,3368058,378482910640⟩,
  ⟨1690,676,1484,12,3396897,380084089359⟩,
  ⟨1690,676,1486,12,3425736,381344622857⟩,
  ⟨1690,676,1488,12,3454575,382607240088⟩,
  ⟨1690,676,1490,12,3483413,383871938148⟩,
  ⟨1690,676,1492,12,3512252,385138714109⟩,
  ⟨1690,676,1494,12,3541091,386407565019⟩,
  ⟨1670,685,1481,12,3569930,387948950282⟩,
  ⟨1670,685,1483,12,3598768,389239353948⟩,
  ⟨1670,685,1485,12,3627607,390531865961⟩,
  ⟨1670,685,1487,12,3656446,391826483000⟩,
  ⟨1557,638,1384,11,3685285,295716101223⟩,
  ⟨1557,638,1386,11,3714123,296768100728⟩,
  ⟨1557,638,1388,11,3742962,297821921665⟩,
  ⟨1650,693,1480,12,3771800,396055748384⟩,
  ⟨1539,646,1378,11,3800639,299732256254⟩,
  ⟨1731,710,1542,12,3829477,459948546856⟩,
  ⟨1731,710,1545,12,3887155,462154076955⟩,
  ⟨1731,710,1550,12,3944832,465841233884⟩,
  ⟨1731,710,1554,12,4002510,468801070126⟩,
  ⟨1731,710,1558,12,4060187,471769859024⟩,
  ⟨1671,735,1519,12,4175542,474469928591⟩,
  ⟨1671,735,1527,12,4290896,480640949042⟩,
  ⟨1671,735,1535,12,4406251,486848699113⟩,
  ⟨1671,735,1544,12,4521605,493875912530⟩,
  ⟨1615,759,1514,12,4752314,501275323661⟩,
  ⟨1615,759,1531,12,4983024,515158529048⟩,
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
  ⟨1890,718,1628,13,3111122,520862010842⟩,
  ⟨1890,718,1633,13,3165190,524801348534⟩,
  ⟨1890,718,1637,13,3219258,527963460261⟩,
  ⟨1890,718,1641,13,3273326,531135000183⟩,
  ⟨1890,718,1645,13,3327393,534315939128⟩,
  ⟨1890,718,1648,13,3354427,536707793597⟩,
  ⟨1870,729,1635,13,3381461,541965336148⟩,
  ⟨1870,729,1637,13,3408495,543595303856⟩,
  ⟨1870,729,1639,13,3435528,545227661611⟩,
  ⟨1830,750,1612,13,3489596,552954368688⟩,
  ⟨1830,750,1616,13,3543663,556336463701⟩,
  ⟨1830,750,1622,13,3651799,561428119031⟩,
  ⟨1830,750,1630,13,3759934,568251342172⟩,
  ⟨1830,750,1639,13,3868069,575974019624⟩,
  ⟨1830,750,1647,13,3976204,582879630753⟩,
  ⟨1774,781,1613,13,4084340,599252267182⟩,
  ⟨1774,781,1621,13,4192475,606571435421⟩,
  ⟨1774,781,1634,13,4408745,618549377962⟩,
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
  ⟨5909,2423,5181,49,2898193,54519566585774⟩,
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
  ⟨5081,2490,4987,39,5706368,58165985489158⟩]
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
  ⟨6340,2599,5555,53,2861416,71893641589065⟩,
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
  ⟨5980,2631,5472,49,3784480,73141030529811⟩,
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
  ⟨1129,463,960,8,2650022,78415933727⟩,
  ⟨1206,422,1000,7,2678037,76020127764⟩,
  ⟨1206,422,1002,7,2706052,76393336522⟩,
  ⟨1206,422,1003,7,2734068,76580291425⟩,
  ⟨1167,443,974,7,2762083,78022099962⟩,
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
  ⟨1889,774,1644,14,3111122,599323398087⟩,
  ⟨1889,774,1653,14,3219258,607444348691⟩,
  ⟨1889,774,1662,14,3327393,615618933702⟩,
  ⟨1889,774,1671,14,3435528,623846736860⟩,
  ⟨1889,774,1678,14,3489596,630290262556⟩,
  ⟨1889,774,1682,14,3543663,633993079743⟩,
  ⟨1880,733,1657,13,3570697,566056131969⟩,
  ⟨1880,733,1659,13,3597731,567730554593⟩,
  ⟨1880,733,1661,13,3624765,569407362072⟩,
  ⟨1880,733,1663,13,3651799,571086549959⟩,
  ⟨1880,733,1665,13,3678833,572768113773⟩,
  ⟨1850,740,1645,13,3705867,566260662633⟩,
  ⟨1850,740,1647,13,3732901,567951315853⟩,
  ⟨1850,740,1649,13,3759934,569644362550⟩,
  ⟨1850,740,1651,13,3786968,571339797812⟩,
  ⟨1850,740,1653,13,3814002,573037616690⟩,
  ⟨1850,740,1655,13,3841036,574737814196⟩,
  ⟨1889,774,1684,13,3868069,655555358679⟩,
  ⟨1889,774,1689,13,3976204,660336002192⟩,
  ⟨1889,774,1697,13,4084340,668021614814⟩,
  ⟨1889,774,1705,13,4192475,675774151332⟩,
  ⟨1805,794,1655,13,4408745,660053534696⟩,
  ⟨1805,794,1672,13,4625016,676766782592⟩,
  ⟨1805,794,1689,13,4841286,693714226771⟩,
  ⟨1682,824,1589,12,5273827,668273752592⟩,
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
  ⟨5183,2436,4856,40,4569743,53086104279836⟩,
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
end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000

section UnitScripG1
noncomputable section
namespace Pine71.Biv
def phaseG181 : List Step := [
  ⟨7408,3037,6567,60,3149985,139789884670611⟩,
  ⟨7408,3037,6584,60,3205598,140686011681358⟩,
  ⟨7408,3037,6579,59,3261211,141382855130992⟩,
  ⟨7408,3037,6598,59,3316824,142393183701146⟩,
  ⟨7408,3037,6616,59,3372437,143353658587672⟩,
  ⟨7408,3037,6627,59,3400244,143942202849408⟩,
  ⟨7408,3037,6615,58,3428050,144335643303383⟩,
  ⟨7408,3037,6624,58,3455857,144820194274271⟩,
  ⟨7408,3037,6633,58,3483663,145305548622844⟩,
  ⟨7408,3037,6643,58,3511470,145845772130282⟩,
  ⟨7408,3037,6652,58,3539276,146332818883186⟩,
  ⟨7408,3037,6661,58,3567083,146820665569390⟩,
  ⟨7408,3037,6670,58,3594889,147309311063367⟩,
  ⟨7408,3037,6679,58,3622696,147798754230287⟩,
  ⟨7408,3037,6666,57,3650502,148211387066870⟩,
  ⟨7408,3037,6675,57,3678309,148703872215674⟩,
  ⟨7408,3037,6684,57,3706115,149197152921965⟩,
  ⟨7408,3037,6699,57,3761728,150021052041278⟩,
  ⟨7408,3037,6717,57,3817341,151012635586427⟩,
  ⟨7135,3139,6531,57,3872954,150342113111513⟩,
  ⟨7408,3037,6729,56,3928567,152887861213711⟩,
  ⟨7408,3037,6747,56,3984180,153891891649874⟩,
  ⟨7408,3037,6765,56,4039793,154902070776512⟩,
  ⟨7135,3139,6591,56,4151019,155079000087144⟩,
  ⟨7135,3139,6626,56,4262245,157108685873627⟩,
  ⟨7135,3139,6635,55,4373471,159049049170608⟩,
  ⟨7135,3139,6670,55,4484697,161119230129512⟩,
  ⟨7135,3139,6677,54,4595923,163048698693138⟩,
  ⟨6880,3234,6546,54,4818374,164803224225828⟩,
  ⟨6880,3234,6584,53,5040826,168871788877497⟩,
  ⟨7135,3139,6809,52,5263278,174489420540866⟩,
  ⟨6352,3430,6310,51,5708181,174676942029226⟩,
  ⟨6721,3293,6637,49,6153085,186844401354188⟩,
  ⟨6880,3234,6840,48,6597988,196275664520961⟩]
theorem phaseG181_ok : walk 132102 23 14 3038346 phaseG181 = true := by decide +kernel
theorem owed8_3_46000_6_20_12359 : Contact.JointCertificate 132102 3 8 46000000000000000 20 6 74154000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_19_12774 : Contact.JointCertificate 132102 4 8 46000000000000000 19 6 76644000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_19_5261 : Contact.JointCertificate 132102 4 9 63500000000000000 19 5 26305000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_18_13344 : Contact.JointCertificate 132102 5 8 46000000000000000 18 6 80064000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_18_4820 : Contact.JointCertificate 132102 5 9 63500000000000000 18 5 24100000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_17_14132 : Contact.JointCertificate 132102 6 8 46000000000000000 17 6 84792000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_17_4404 : Contact.JointCertificate 132102 6 9 63500000000000000 17 5 22020000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_16_15255 : Contact.JointCertificate 132102 7 8 46000000000000000 16 6 91530000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_16_4012 : Contact.JointCertificate 132102 7 9 63500000000000000 16 5 20060000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_15_16984 : Contact.JointCertificate 132102 8 8 46000000000000000 15 6 101904000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_15_3056 : Contact.JointCertificate 132102 8 9 55000000000000000 15 5 15280000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_14_8166 : Contact.JointCertificate 132102 9 8 46000000000000000 14 6 48996000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_14_2767 : Contact.JointCertificate 132102 9 9 55000000000000000 14 5 13835000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_13_8391 : Contact.JointCertificate 132102 10 8 46000000000000000 13 6 50346000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_13_2494 : Contact.JointCertificate 132102 10 9 55000000000000000 13 5 12470000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_12_4741 : Contact.JointCertificate 132102 11 7 151000000000000000 12 7 33187000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_12_9650 : Contact.JointCertificate 132102 11 8 46000000000000000 12 6 57900000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_12_2234 : Contact.JointCertificate 132102 11 9 55000000000000000 12 5 11170000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_11_4258 : Contact.JointCertificate 132102 12 7 171800000000000000 11 7 29806000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_11_6556 : Contact.JointCertificate 132102 12 7 126000000000000000 11 7 45892000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_11_8881 : Contact.JointCertificate 132102 12 7 46000000000000000 11 7 62167000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_11_14096 : Contact.JointCertificate 132102 12 8 46000000000000000 11 6 84576000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_5_11_2252 : Contact.JointCertificate 132102 12 9 63500000000000000 11 5 11260000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_10_4448 : Contact.JointCertificate 132102 13 6 171800000000000000 10 8 35584000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_10_3836 : Contact.JointCertificate 132102 13 7 183000000000000000 10 7 26852000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_10_5207 : Contact.JointCertificate 132102 13 7 78000000000000000 10 7 36449000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_10_5743 : Contact.JointCertificate 132102 13 7 146000000000000000 10 7 40201000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_10_9366 : Contact.JointCertificate 132102 13 7 46000000000000000 10 7 65562000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_5_10_1867 : Contact.JointCertificate 132102 13 9 63500000000000000 10 5 9335000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_9_3580 : Contact.JointCertificate 132102 14 7 160000000000000000 9 7 25060000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_9_4256 : Contact.JointCertificate 132102 14 7 99000000000000000 9 7 29792000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_9_10219 : Contact.JointCertificate 132102 14 7 46000000000000000 9 7 71533000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_8_3198 : Contact.JointCertificate 132102 15 7 193000000000000000 8 7 22386000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_8_4820 : Contact.JointCertificate 132102 15 7 160000000000000000 8 7 33740000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_8_6566 : Contact.JointCertificate 132102 15 7 99000000000000000 8 7 45962000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_8_12239 : Contact.JointCertificate 132102 15 7 46000000000000000 8 7 85673000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_7_5077 : Contact.JointCertificate 132102 16 6 151000000000000000 7 8 40616000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_7_4607 : Contact.JointCertificate 132102 16 7 171800000000000000 7 7 32249000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_7_5483 : Contact.JointCertificate 132102 16 7 126000000000000000 7 7 38381000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_7_6763 : Contact.JointCertificate 132102 16 7 46000000000000000 7 7 47341000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_6_4536 : Contact.JointCertificate 132102 17 7 171800000000000000 6 7 31752000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_6_5522 : Contact.JointCertificate 132102 17 7 126000000000000000 6 7 38654000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_6_7983 : Contact.JointCertificate 132102 17 7 46000000000000000 6 7 55881000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_6_7189 : Contact.JointCertificate 132102 17 8 74500000000000000 6 6 43134000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_5_5723 : Contact.JointCertificate 132102 18 7 74500000000000000 5 7 40061000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_46000_7_5_10074 : Contact.JointCertificate 132102 18 7 46000000000000000 5 7 70518000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_5_8266 : Contact.JointCertificate 132102 18 8 74500000000000000 5 6 49596000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_4_8466 : Contact.JointCertificate 132102 19 8 74500000000000000 4 6 50796000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed5_20_46000_9_3_11070 : Contact.JointCertificate 132102 20 5 46000000000000000 3 9 99630000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG1

section UnitScripG2
noncomputable section
namespace Pine71.Biv
def phaseG134 : List Step := [
  ⟨5898,2241,5078,46,2721180,45816651687238⟩,
  ⟨5532,2268,4837,46,2826631,41524873767610⟩,
  ⟨5898,2241,5136,46,2932081,47116123448018⟩,
  ⟨5532,2268,4859,45,2984807,42346966022271⟩,
  ⟨5532,2268,4873,45,3037532,42648741668212⟩,
  ⟨5532,2268,4886,45,3090257,42929918836446⟩,
  ⟨5532,2268,4900,45,3142982,43233752269216⟩,
  ⟨5532,2268,4893,44,3195708,43472188847362⟩,
  ⟨5532,2268,4906,44,3248433,43757778154800⟩,
  ⟨5532,2268,4920,44,3301158,44066360123388⟩,
  ⟨5532,2268,4933,44,3353883,44353848301902⟩,
  ⟨5532,2268,4946,44,3406609,44642245914190⟩,
  ⟨5532,2268,4959,44,3459334,44931549747964⟩,
  ⟨5532,2268,4951,43,3512059,45189890419326⟩,
  ⟨5532,2268,4964,43,3564784,45481872805049⟩,
  ⟨5532,2268,4977,43,3617510,45774755650609⟩,
  ⟨5532,2268,4990,43,3670235,46068535487387⟩,
  ⟨5532,2268,5003,43,3722960,46363243089644⟩,
  ⟨5532,2268,5016,43,3775685,46659848918654⟩,
  ⟨5210,2292,4775,42,3881136,42584026874303⟩,
  ⟨5210,2292,4800,42,3986586,43134942223458⟩,
  ⟨5210,2292,4801,41,4092036,43655104658024⟩,
  ⟨5210,2292,4825,41,4197486,44192294302418⟩,
  ⟨5210,2292,4824,40,4302937,44711129825161⟩,
  ⟨5210,2292,4848,40,4408387,45259226376423⟩,
  ⟨4924,2314,4649,39,4619288,42075397526248⟩,
  ⟨5210,2292,4906,39,4830189,47202743902828⟩,
  ⟨5210,2292,4923,38,5041089,48260031838241⟩,
  ⟨4363,2356,4313,36,5462891,37629635389185⟩,
  ⟨4749,2327,4647,35,5884692,45089900835458⟩]
theorem phaseG134_ok : walk 132102 19 14 2509938 phaseG134 = true := by decide +kernel
theorem owed8_3_46000_6_16_13720 : Contact.JointCertificate 132102 3 8 46000000000000000 16 6 82320000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_15_14795 : Contact.JointCertificate 132102 4 8 46000000000000000 15 6 88770000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_15_3945 : Contact.JointCertificate 132102 4 9 63500000000000000 15 5 19725000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_14_12748 : Contact.JointCertificate 132102 5 8 46000000000000000 14 6 76488000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_14_3563 : Contact.JointCertificate 132102 5 9 63500000000000000 14 5 17815000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_13_13885 : Contact.JointCertificate 132102 6 8 46000000000000000 13 6 83310000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_13_3201 : Contact.JointCertificate 132102 6 9 63500000000000000 13 5 16005000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_12_5323 : Contact.JointCertificate 132102 7 6 151000000000000000 12 8 42584000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_12_15627 : Contact.JointCertificate 132102 7 8 46000000000000000 12 6 93762000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_12_2860 : Contact.JointCertificate 132102 7 9 63500000000000000 12 5 14300000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_171800_8_11_4460 : Contact.JointCertificate 132102 8 6 171800000000000000 11 8 35680000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_11_8355 : Contact.JointCertificate 132102 8 8 46000000000000000 11 6 50130000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_11_2255 : Contact.JointCertificate 132102 8 9 55000000000000000 11 5 11275000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_8_10_4728 : Contact.JointCertificate 132102 9 6 151000000000000000 10 8 37824000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_10_8817 : Contact.JointCertificate 132102 9 8 46000000000000000 10 6 52902000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_10_1976 : Contact.JointCertificate 132102 9 9 55000000000000000 10 5 9880000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_9_4537 : Contact.JointCertificate 132102 10 6 151000000000000000 9 8 36296000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_9_4999 : Contact.JointCertificate 132102 10 7 151000000000000000 9 7 34993000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_9_7084 : Contact.JointCertificate 132102 10 7 46000000000000000 9 7 49588000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_9_9570 : Contact.JointCertificate 132102 10 8 46000000000000000 9 6 57420000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_9_1712 : Contact.JointCertificate 132102 10 9 55000000000000000 9 5 8560000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_8_8_4465 : Contact.JointCertificate 132102 11 6 151000000000000000 8 8 35720000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_8_5086 : Contact.JointCertificate 132102 11 7 151000000000000000 8 7 35602000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_8_6484 : Contact.JointCertificate 132102 11 7 46000000000000000 8 7 45388000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_8_13295 : Contact.JointCertificate 132102 11 8 46000000000000000 8 6 79770000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_171800_8_7_3470 : Contact.JointCertificate 132102 12 6 171800000000000000 7 8 27760000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_7_4460 : Contact.JointCertificate 132102 12 7 171800000000000000 7 7 31220000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_7_5444 : Contact.JointCertificate 132102 12 7 126000000000000000 7 7 38108000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_7_8650 : Contact.JointCertificate 132102 12 7 46000000000000000 7 7 60550000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_7_10683 : Contact.JointCertificate 132102 12 8 46000000000000000 7 6 64098000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_6_4165 : Contact.JointCertificate 132102 13 6 171800000000000000 6 8 33320000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_6_3260 : Contact.JointCertificate 132102 13 7 183000000000000000 6 7 22820000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_6_5048 : Contact.JointCertificate 132102 13 7 146000000000000000 6 7 35336000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_6_7354 : Contact.JointCertificate 132102 13 7 78000000000000000 6 7 51478000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_6_10388 : Contact.JointCertificate 132102 13 7 46000000000000000 6 7 72716000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_6_6_12653 : Contact.JointCertificate 132102 13 8 46000000000000000 6 6 75918000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_151000_8_5_3631 : Contact.JointCertificate 132102 14 6 151000000000000000 5 8 29048000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_5_4418 : Contact.JointCertificate 132102 14 7 160000000000000000 5 7 30926000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_5_5974 : Contact.JointCertificate 132102 14 7 99000000000000000 5 7 41818000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_5_13618 : Contact.JointCertificate 132102 14 7 46000000000000000 5 7 95326000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_14_46000_6_5_10005 : Contact.JointCertificate 132102 14 8 46000000000000000 5 6 60030000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_8_4_3873 : Contact.JointCertificate 132102 15 6 151000000000000000 4 8 30984000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_4_3032 : Contact.JointCertificate 132102 15 7 193000000000000000 4 7 21224000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_4_4735 : Contact.JointCertificate 132102 15 7 160000000000000000 4 7 33145000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_4_6163 : Contact.JointCertificate 132102 15 7 99000000000000000 4 7 43141000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_4_13328 : Contact.JointCertificate 132102 15 7 46000000000000000 4 7 93296000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_15_46000_6_4_6427 : Contact.JointCertificate 132102 15 8 46000000000000000 4 6 38562000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed5_16_10425_9_3_3899 : Contact.JointCertificate 132102 16 5 10425000000000000 3 9 35091000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed5_16_46000_9_3_11552 : Contact.JointCertificate 132102 16 5 46000000000000000 3 9 103968000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_3_4774 : Contact.JointCertificate 132102 16 6 151000000000000000 3 8 38192000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_3_4504 : Contact.JointCertificate 132102 16 7 171800000000000000 3 7 31528000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_3_5577 : Contact.JointCertificate 132102 16 7 126000000000000000 3 7 39039000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_3_10622 : Contact.JointCertificate 132102 16 7 46000000000000000 3 7 74354000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_16_46000_6_3_8346 : Contact.JointCertificate 132102 16 8 46000000000000000 3 6 50076000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_2_7163 : Contact.JointCertificate 132102 17 8 74500000000000000 2 6 42978000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG2

section UnitScripG3
noncomputable section
namespace Pine71.Biv
def phaseG170 : List Step := [
  ⟨7409,3038,6550,61,3016422,138083387911900⟩,
  ⟨7409,3038,6553,60,3126204,139135006342794⟩,
  ⟨7409,3038,6573,60,3181095,140186859416559⟩,
  ⟨7409,3038,6592,60,3235986,141189809768038⟩,
  ⟨7409,3038,6588,59,3290877,141944655711093⟩,
  ⟨7409,3038,6607,59,3345768,142956805424672⟩,
  ⟨7409,3038,6625,59,3400659,143918978297289⟩,
  ⟨7409,3038,6637,59,3428105,144562202999270⟩,
  ⟨7409,3038,6625,58,3455550,144960516457955⟩,
  ⟨7409,3038,6640,58,3510441,145770141730613⟩,
  ⟨7409,3038,6658,58,3565332,146744609719757⟩,
  ⟨7409,3038,6676,58,3620223,147722251394525⟩,
  ⟨7409,3038,6666,57,3647669,148300626890017⟩,
  ⟨7409,3038,6675,57,3675114,148793183173582⟩,
  ⟨7409,3038,6689,57,3730005,149560951666690⟩,
  ⟨7409,3038,6707,57,3784896,150550883612066⟩,
  ⟨7409,3038,6725,57,3839787,151543956817504⟩,
  ⟨7409,3038,6719,56,3894678,152423592592985⟩,
  ⟨7409,3038,6736,56,3949569,153370234032848⟩,
  ⟨7409,3038,6754,56,4004460,154378773892711⟩,
  ⟨7135,3139,6604,57,4114242,154492554446596⟩,
  ⟨7135,3139,6614,56,4224024,156395592984980⟩,
  ⟨7135,3139,6622,55,4333806,158270988555619⟩,
  ⟨7135,3139,6657,55,4443588,160335243036917⟩,
  ⟨7135,3139,6691,55,4553370,162351930291089⟩,
  ⟨7135,3139,6698,54,4663152,164294870562035⟩,
  ⟨6881,3234,6566,54,4882716,166022555786734⟩,
  ⟨6881,3234,6603,53,5102280,170047148380248⟩,
  ⟨7135,3139,6826,52,5321844,175539923442686⟩,
  ⟨7135,3139,6858,51,5541408,179440810562983⟩,
  ⟨6352,3430,6352,50,5980536,179633340126238⟩,
  ⟨6721,3293,6673,48,6419664,191699448773281⟩]
theorem phaseG170_ok : walk 132102 22 14 2906244 phaseG170 = true := by decide +kernel
theorem owed8_3_46000_6_19_9708 : Contact.JointCertificate 132102 3 8 46000000000000000 19 6 58248000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_18_9847 : Contact.JointCertificate 132102 4 8 46000000000000000 18 6 59082000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_18_4776 : Contact.JointCertificate 132102 4 9 63500000000000000 18 5 23880000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_17_10050 : Contact.JointCertificate 132102 5 8 46000000000000000 17 6 60300000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_17_4370 : Contact.JointCertificate 132102 5 9 63500000000000000 17 5 21850000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_16_10338 : Contact.JointCertificate 132102 6 8 46000000000000000 16 6 62028000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_16_3987 : Contact.JointCertificate 132102 6 9 63500000000000000 16 5 19935000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_15_10749 : Contact.JointCertificate 132102 7 8 46000000000000000 15 6 64494000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_15_3624 : Contact.JointCertificate 132102 7 9 63500000000000000 15 5 18120000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_14_11339 : Contact.JointCertificate 132102 8 8 46000000000000000 14 6 68034000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_14_2841 : Contact.JointCertificate 132102 8 9 55000000000000000 14 5 14205000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_13_12225 : Contact.JointCertificate 132102 9 8 46000000000000000 13 6 73350000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_13_2559 : Contact.JointCertificate 132102 9 9 55000000000000000 13 5 12795000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_12_13618 : Contact.JointCertificate 132102 10 8 46000000000000000 12 6 81708000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_12_2290 : Contact.JointCertificate 132102 10 9 55000000000000000 12 5 11450000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_11_3909 : Contact.JointCertificate 132102 11 7 151000000000000000 11 7 27363000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_11_6583 : Contact.JointCertificate 132102 11 7 46000000000000000 11 7 46081000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_11_6986 : Contact.JointCertificate 132102 11 8 46000000000000000 11 6 41916000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_11_2035 : Contact.JointCertificate 132102 11 9 55000000000000000 11 5 10175000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_10_4697 : Contact.JointCertificate 132102 12 7 171800000000000000 10 7 32879000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_10_5136 : Contact.JointCertificate 132102 12 7 126000000000000000 10 7 35952000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_10_6611 : Contact.JointCertificate 132102 12 7 46000000000000000 10 7 46277000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_10_9027 : Contact.JointCertificate 132102 12 8 46000000000000000 10 6 54162000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_5_10_2032 : Contact.JointCertificate 132102 12 9 63500000000000000 10 5 10160000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_9_4906 : Contact.JointCertificate 132102 13 6 171800000000000000 9 8 39248000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_9_4198 : Contact.JointCertificate 132102 13 7 183000000000000000 9 7 29386000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_9_4479 : Contact.JointCertificate 132102 13 7 146000000000000000 9 7 31353000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_9_6325 : Contact.JointCertificate 132102 13 7 78000000000000000 9 7 44275000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_9_15754 : Contact.JointCertificate 132102 13 7 46000000000000000 9 7 110278000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_8_4098 : Contact.JointCertificate 132102 14 7 160000000000000000 8 7 28686000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_8_5160 : Contact.JointCertificate 132102 14 7 99000000000000000 8 7 36120000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_8_7218 : Contact.JointCertificate 132102 14 7 46000000000000000 8 7 50526000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_7_3784 : Contact.JointCertificate 132102 15 7 193000000000000000 7 7 26488000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_7_4019 : Contact.JointCertificate 132102 15 7 160000000000000000 7 7 28133000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_7_5229 : Contact.JointCertificate 132102 15 7 99000000000000000 7 7 36603000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_7_8426 : Contact.JointCertificate 132102 15 7 46000000000000000 7 7 58982000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_6_4404 : Contact.JointCertificate 132102 16 6 151000000000000000 6 8 35232000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_6_3838 : Contact.JointCertificate 132102 16 7 171800000000000000 6 7 26866000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_6_4446 : Contact.JointCertificate 132102 16 7 126000000000000000 6 7 31122000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_6_10402 : Contact.JointCertificate 132102 16 7 46000000000000000 6 7 72814000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_5_4438 : Contact.JointCertificate 132102 17 7 126000000000000000 5 7 31066000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_5_6193 : Contact.JointCertificate 132102 17 7 46000000000000000 5 7 43351000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_5_6330 : Contact.JointCertificate 132102 17 7 171800000000000000 5 7 44310000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_5_4821 : Contact.JointCertificate 132102 17 8 74500000000000000 5 6 28926000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_4_4485 : Contact.JointCertificate 132102 18 7 74500000000000000 4 7 31395000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_46000_7_4_7359 : Contact.JointCertificate 132102 18 7 46000000000000000 4 7 51513000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_4_6525 : Contact.JointCertificate 132102 18 8 74500000000000000 4 6 39150000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed5_19_46000_9_3_11070 : Contact.JointCertificate 132102 19 5 46000000000000000 3 9 99630000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_3_7746 : Contact.JointCertificate 132102 19 8 74500000000000000 3 6 46476000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG3

section UnitScripG5
noncomputable section
namespace Pine71.Biv
def phaseG147 : List Step := [
  ⟨7410,3038,6500,62,2856188,134649672303260⟩,
  ⟨7410,3038,6515,61,2963083,136249304179914⟩,
  ⟨7410,3038,6552,61,3069977,138170641454717⟩,
  ⟨7410,3038,6552,60,3123425,139067982552980⟩,
  ⟨7410,3038,6570,60,3176872,140013304088321⟩,
  ⟨7410,3038,6588,60,3230319,140961804205979⟩,
  ⟨7410,3038,6585,59,3283766,141771136744389⟩,
  ⟨7410,3038,6603,59,3337213,142728429444965⟩,
  ⟨7410,3038,6621,59,3390660,143688880521591⟩,
  ⟨7410,3038,6639,59,3444107,144652479402674⟩,
  ⟨7410,3038,6636,58,3497554,145539438509032⟩,
  ⟨7410,3038,6653,58,3551002,146458085064102⟩,
  ⟨7410,3038,6671,58,3604449,147433809549630⟩,
  ⟨7410,3038,6689,58,3657896,148412649505542⟩,
  ⟨7410,3038,6683,57,3711343,149216627700671⟩,
  ⟨7410,3038,6701,57,3764790,150204497183619⟩,
  ⟨7410,3038,6718,57,3818237,151140326672585⟩,
  ⟨7410,3038,6736,57,3871684,152134201900981⟩,
  ⟨7410,3038,6729,56,3925131,152965617749714⟩,
  ⟨7136,3140,6577,57,4032026,153012546156397⟩,
  ⟨7136,3140,6587,56,4138920,154903915256726⟩,
  ⟨7136,3140,6621,56,4245814,156877805384223⟩,
  ⟨7136,3140,6629,55,4352708,158761117508101⟩,
  ⟨7136,3140,6662,55,4459603,160707853298031⟩,
  ⟨7136,3140,6696,55,4566497,162724420578307⟩,
  ⟨6881,3234,6534,54,4780285,163999450718481⟩,
  ⟨7136,3140,6759,53,4994074,169706117302756⟩,
  ⟨7136,3140,6792,52,5207862,173501121542159⟩,
  ⟨6353,3431,6288,51,5635439,173141575758152⟩,
  ⟨6722,3294,6649,50,6063016,185435836738310⟩]
theorem phaseG147_ok : walk 132102 20 14 2642040 phaseG147 = true := by decide +kernel
theorem owed8_3_46000_6_17_10498 : Contact.JointCertificate 132102 3 8 46000000000000000 17 6 62988000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_16_10810 : Contact.JointCertificate 132102 4 8 46000000000000000 16 6 64860000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_16_4387 : Contact.JointCertificate 132102 4 9 63500000000000000 16 5 21935000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_15_11256 : Contact.JointCertificate 132102 5 8 46000000000000000 15 6 67536000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_15_3971 : Contact.JointCertificate 132102 5 9 63500000000000000 15 5 19855000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_14_11889 : Contact.JointCertificate 132102 6 8 46000000000000000 14 6 71334000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_14_3463 : Contact.JointCertificate 132102 6 9 63500000000000000 14 5 17315000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_13_12873 : Contact.JointCertificate 132102 7 8 46000000000000000 13 6 77238000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_13_3114 : Contact.JointCertificate 132102 7 9 63500000000000000 13 5 15570000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_12_14384 : Contact.JointCertificate 132102 8 8 46000000000000000 12 6 86304000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_12_2411 : Contact.JointCertificate 132102 8 9 55000000000000000 12 5 12055000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_11_16874 : Contact.JointCertificate 132102 9 8 46000000000000000 11 6 101244000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_11_2140 : Contact.JointCertificate 132102 9 9 55000000000000000 11 5 10700000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_10_4417 : Contact.JointCertificate 132102 10 6 151000000000000000 10 8 35336000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_10_4933 : Contact.JointCertificate 132102 10 7 151000000000000000 10 7 34531000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_10_6263 : Contact.JointCertificate 132102 10 7 46000000000000000 10 7 43841000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_10_6308 : Contact.JointCertificate 132102 10 8 46000000000000000 10 6 37848000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_10_1882 : Contact.JointCertificate 132102 10 9 55000000000000000 10 5 9410000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_9_4496 : Contact.JointCertificate 132102 11 7 151000000000000000 9 7 31472000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_9_6244 : Contact.JointCertificate 132102 11 7 46000000000000000 9 7 43708000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_9_7157 : Contact.JointCertificate 132102 11 8 46000000000000000 9 6 42942000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_9_1637 : Contact.JointCertificate 132102 11 9 55000000000000000 9 5 8185000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_8_4091 : Contact.JointCertificate 132102 12 7 171800000000000000 8 7 28637000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_8_7426 : Contact.JointCertificate 132102 12 7 126000000000000000 8 7 51982000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_8_11028 : Contact.JointCertificate 132102 12 7 46000000000000000 8 7 77196000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_8_10475 : Contact.JointCertificate 132102 12 8 46000000000000000 8 6 62850000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_7_4910 : Contact.JointCertificate 132102 13 6 171800000000000000 7 8 39280000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_7_3933 : Contact.JointCertificate 132102 13 7 183000000000000000 7 7 27531000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_7_4211 : Contact.JointCertificate 132102 13 7 146000000000000000 7 7 29477000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_7_6169 : Contact.JointCertificate 132102 13 7 78000000000000000 7 7 43183000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_7_13993 : Contact.JointCertificate 132102 13 7 46000000000000000 7 7 97951000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_6_4003 : Contact.JointCertificate 132102 14 7 160000000000000000 6 7 28021000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_6_5166 : Contact.JointCertificate 132102 14 7 99000000000000000 6 7 36162000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_6_8652 : Contact.JointCertificate 132102 14 7 46000000000000000 6 7 60564000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_5_3679 : Contact.JointCertificate 132102 15 7 193000000000000000 5 7 25753000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_5_3928 : Contact.JointCertificate 132102 15 7 160000000000000000 5 7 27496000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_5_5255 : Contact.JointCertificate 132102 15 7 99000000000000000 5 7 36785000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_5_10822 : Contact.JointCertificate 132102 15 7 46000000000000000 5 7 75754000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_4_4388 : Contact.JointCertificate 132102 16 6 151000000000000000 4 8 35104000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_4_3743 : Contact.JointCertificate 132102 16 7 171800000000000000 4 7 26201000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_4_5593 : Contact.JointCertificate 132102 16 7 46000000000000000 4 7 39151000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_4_7489 : Contact.JointCertificate 132102 16 7 126000000000000000 4 7 52423000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed5_17_46000_9_3_12117 : Contact.JointCertificate 132102 17 5 46000000000000000 3 9 109053000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_3_4404 : Contact.JointCertificate 132102 17 7 126000000000000000 3 7 30828000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_3_6236 : Contact.JointCertificate 132102 17 7 171800000000000000 3 7 43652000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_3_6500 : Contact.JointCertificate 132102 17 7 46000000000000000 3 7 45500000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_3_6550 : Contact.JointCertificate 132102 17 8 74500000000000000 3 6 39300000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_2_3525 : Contact.JointCertificate 132102 18 8 74500000000000000 2 6 21150000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG5

section UnitScripG6
noncomputable section
namespace Pine71.Biv
def phaseG159 : List Step := [
  ⟨7409,3038,6529,61,2991196,136982392523123⟩,
  ⟨7409,3038,6541,60,3099534,138498659577652⟩,
  ⟨7409,3038,6562,60,3153703,139600123583908⟩,
  ⟨7409,3038,6581,60,3207872,140600447910167⟩,
  ⟨7409,3038,6578,59,3262042,141406362769095⟩,
  ⟨7409,3038,6596,59,3316211,142362886662135⟩,
  ⟨7409,3038,6614,59,3370380,143322596676324⟩,
  ⟨7409,3038,6633,59,3424549,144339069729668⟩,
  ⟨7409,3038,6629,58,3478718,145168888524972⟩,
  ⟨7409,3038,6647,58,3532887,146140916467198⟩,
  ⟨7409,3038,6665,58,3587056,147116099280564⟩,
  ⟨7409,3038,6683,58,3641225,148094426336614⟩,
  ⟨7409,3038,6678,57,3695395,148949932635607⟩,
  ⟨7409,3038,6695,57,3749564,149882485915187⟩,
  ⟨7409,3038,6713,57,3803733,150872931462341⟩,
  ⟨7409,3038,6731,57,3857902,151866488608403⟩,
  ⟨7409,3038,6724,56,3912071,152693834841791⟩,
  ⟨7409,3038,6742,56,3966240,153698902625688⟩,
  ⟨7135,3139,6591,57,4074578,153730868397994⟩,
  ⟨7135,3139,6600,56,4182916,155569374029744⟩,
  ⟨7135,3139,6635,56,4291254,157606414655866⟩,
  ⟨7135,3139,6643,55,4399592,159495081284794⟩,
  ⟨7135,3139,6677,55,4507930,161505684516009⟩,
  ⟨6881,3234,6546,55,4724607,163156924632310⟩,
  ⟨6881,3234,6584,54,4941283,167117789459214⟩,
  ⟨7135,3139,6777,52,5157959,172465126189278⟩,
  ⟨7135,3139,6841,52,5374635,176465934145662⟩,
  ⟨6353,3431,6338,51,5807988,176577715304251⟩,
  ⟨6721,3293,6662,49,6241340,188511022549606⟩]
theorem phaseG159_ok : walk 132102 21 14 2774142 phaseG159 = true := by decide +kernel
theorem owed8_3_46000_6_18_14488 : Contact.JointCertificate 132102 3 8 46000000000000000 18 6 86928000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_17_15469 : Contact.JointCertificate 132102 4 8 46000000000000000 17 6 92814000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_17_4500 : Contact.JointCertificate 132102 4 9 63500000000000000 17 5 22500000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_16_7836 : Contact.JointCertificate 132102 5 8 46000000000000000 16 6 47016000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_16_4101 : Contact.JointCertificate 132102 5 9 63500000000000000 16 5 20505000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_15_7895 : Contact.JointCertificate 132102 6 8 46000000000000000 15 6 47370000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_15_3725 : Contact.JointCertificate 132102 6 9 63500000000000000 15 5 18625000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_14_8000 : Contact.JointCertificate 132102 7 8 46000000000000000 14 6 48000000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_14_3369 : Contact.JointCertificate 132102 7 9 63500000000000000 14 5 16845000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_13_8170 : Contact.JointCertificate 132102 8 8 46000000000000000 13 6 49020000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_13_2626 : Contact.JointCertificate 132102 8 9 55000000000000000 13 5 13130000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_12_8434 : Contact.JointCertificate 132102 9 8 46000000000000000 12 6 50604000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_12_2349 : Contact.JointCertificate 132102 9 9 55000000000000000 12 5 11745000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_11_4708 : Contact.JointCertificate 132102 10 7 151000000000000000 11 7 32956000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_11_8831 : Contact.JointCertificate 132102 10 8 46000000000000000 11 6 52986000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_11_2086 : Contact.JointCertificate 132102 10 9 55000000000000000 11 5 10430000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_10_4312 : Contact.JointCertificate 132102 11 7 151000000000000000 10 7 30184000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_10_5131 : Contact.JointCertificate 132102 11 7 46000000000000000 10 7 35917000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_10_10912 : Contact.JointCertificate 132102 11 8 46000000000000000 10 6 65472000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_10_1836 : Contact.JointCertificate 132102 11 9 55000000000000000 10 5 9180000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_9_3802 : Contact.JointCertificate 132102 12 7 171800000000000000 9 7 26614000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_9_5889 : Contact.JointCertificate 132102 12 7 126000000000000000 9 7 41223000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_9_9314 : Contact.JointCertificate 132102 12 7 46000000000000000 9 7 65198000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_9_6363 : Contact.JointCertificate 132102 12 8 46000000000000000 9 6 38178000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_8_4317 : Contact.JointCertificate 132102 13 6 171800000000000000 8 8 34536000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_8_3506 : Contact.JointCertificate 132102 13 7 183000000000000000 8 7 24542000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_8_5263 : Contact.JointCertificate 132102 13 7 146000000000000000 8 7 36841000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_8_7916 : Contact.JointCertificate 132102 13 7 78000000000000000 8 7 55412000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_8_10591 : Contact.JointCertificate 132102 13 7 46000000000000000 8 7 74137000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_7_3542 : Contact.JointCertificate 132102 14 7 160000000000000000 7 7 24794000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_7_4334 : Contact.JointCertificate 132102 14 7 99000000000000000 7 7 30338000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_7_13547 : Contact.JointCertificate 132102 14 7 46000000000000000 7 7 94829000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_8_6_4028 : Contact.JointCertificate 132102 15 6 151000000000000000 6 8 32224000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_6_3278 : Contact.JointCertificate 132102 15 7 193000000000000000 6 7 22946000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_6_4353 : Contact.JointCertificate 132102 15 7 99000000000000000 6 7 30471000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_6_4950 : Contact.JointCertificate 132102 15 7 160000000000000000 6 7 34650000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_6_6290 : Contact.JointCertificate 132102 15 7 46000000000000000 6 7 44030000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_5_5180 : Contact.JointCertificate 132102 16 6 151000000000000000 5 8 41440000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_5_4528 : Contact.JointCertificate 132102 16 7 171800000000000000 5 7 31696000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_5_5767 : Contact.JointCertificate 132102 16 7 126000000000000000 5 7 40369000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_5_7306 : Contact.JointCertificate 132102 16 7 46000000000000000 5 7 51142000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_4_4664 : Contact.JointCertificate 132102 17 7 171800000000000000 4 7 32648000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_4_5849 : Contact.JointCertificate 132102 17 7 126000000000000000 4 7 40943000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_4_8971 : Contact.JointCertificate 132102 17 7 46000000000000000 4 7 62797000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_4_3699 : Contact.JointCertificate 132102 17 8 74500000000000000 4 6 22194000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed5_18_46000_9_3_12657 : Contact.JointCertificate 132102 18 5 46000000000000000 3 9 113913000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_3_6872 : Contact.JointCertificate 132102 18 7 74500000000000000 3 7 48104000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_3_4637 : Contact.JointCertificate 132102 18 8 74500000000000000 3 6 27822000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_2_6560 : Contact.JointCertificate 132102 19 8 74500000000000000 2 6 39360000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG6

section UnitScripG10
noncomputable section
namespace Pine71.Biv
def phaseG99 : List Step := [
  ⟨2382,905,2027,18,2540685,1241981231090⟩,
  ⟨2295,941,1979,18,2754068,1256419110656⟩,
  ⟨2382,905,2045,17,2967451,1292241268368⟩,
  ⟨2382,905,2059,17,3074143,1314105645147⟩,
  ⟨2295,941,2003,17,3180834,1321621628429⟩,
  ⟨2295,941,2014,17,3287526,1339600419287⟩,
  ⟨2295,941,2025,17,3394217,1357697085448⟩,
  ⟨2295,941,2035,17,3500909,1374250041277⟩,
  ⟨2295,941,2046,17,3607600,1392568916055⟩,
  ⟨2214,974,1996,17,3714291,1398946824895⟩,
  ⟨2214,974,2006,17,3820982,1416258594677⟩,
  ⟨2295,941,2052,16,3927674,1438498044330⟩,
  ⟨2295,941,2062,16,4034365,1455742081291⟩,
  ⟨2214,974,2016,16,4247748,1473519478514⟩,
  ⟨2214,974,2036,16,4461131,1509628970264⟩,
  ⟨2214,974,2057,16,4674513,1548046670777⟩,
  ⟨2214,974,2045,15,4887896,1575670347824⟩,
  ⟨2295,941,2125,15,5101279,1614543507052⟩,
  ⟨2137,1004,2035,15,5528044,1653977588047⟩]
theorem phaseG99_ok : walk 132102 16 15 2113632 phaseG99 = true := by decide +kernel
theorem owed8_3_46000_7_13_13159 : Contact.JointCertificate 132102 3 8 46000000000000000 13 7 92113000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_12_13382 : Contact.JointCertificate 132102 4 8 46000000000000000 12 7 93674000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_12_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 12 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_12_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 12 6 16842000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_12_4348 : Contact.JointCertificate 132102 4 9 63500000000000000 12 6 26088000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_12_2672 : Contact.JointCertificate 132102 4 10 83500000000000000 12 5 13360000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_11_13734 : Contact.JointCertificate 132102 5 8 46000000000000000 11 7 96138000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_11_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 11 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_11_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 11 6 17346000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_11_3867 : Contact.JointCertificate 132102 5 9 63500000000000000 11 6 23202000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_11_2380 : Contact.JointCertificate 132102 5 10 83500000000000000 11 5 11900000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_10_9434 : Contact.JointCertificate 132102 6 8 46000000000000000 10 7 66038000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_10_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 10 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_10_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 10 6 16842000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_10_3412 : Contact.JointCertificate 132102 6 9 63500000000000000 10 6 20472000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_5_10_2102 : Contact.JointCertificate 132102 6 10 83500000000000000 10 5 10510000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_9_9404 : Contact.JointCertificate 132102 7 8 46000000000000000 9 7 65828000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_34000_6_9_2592 : Contact.JointCertificate 132102 7 9 34000000000000000 9 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_9_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 9 6 16842000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_9_2980 : Contact.JointCertificate 132102 7 9 63500000000000000 9 6 17880000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_83500_5_9_1807 : Contact.JointCertificate 132102 7 10 83500000000000000 9 5 9035000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_8_9836 : Contact.JointCertificate 132102 8 8 46000000000000000 8 7 68852000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_8_2211 : Contact.JointCertificate 132102 8 9 55000000000000000 8 6 13266000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_8_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 8 6 15204000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_83500_5_8_1583 : Contact.JointCertificate 132102 8 10 83500000000000000 8 5 7915000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_7_10924 : Contact.JointCertificate 132102 9 8 46000000000000000 7 7 76468000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_7_1883 : Contact.JointCertificate 132102 9 9 55000000000000000 7 6 11298000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_7_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 7 6 15204000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_83500_5_7_1341 : Contact.JointCertificate 132102 9 10 83500000000000000 7 5 6705000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_6_4094 : Contact.JointCertificate 132102 10 7 151000000000000000 6 8 32752000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_7_6_12478 : Contact.JointCertificate 132102 10 8 46000000000000000 6 7 87346000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_6_6_1733 : Contact.JointCertificate 132102 10 9 55000000000000000 6 6 10398000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_8_5_4390 : Contact.JointCertificate 132102 11 7 151000000000000000 5 8 35120000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_7_5_10383 : Contact.JointCertificate 132102 11 8 46000000000000000 5 7 72681000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_6_5_1638 : Contact.JointCertificate 132102 11 9 55000000000000000 5 6 9828000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_8_4_3758 : Contact.JointCertificate 132102 12 7 171800000000000000 4 8 30064000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_7_4_10395 : Contact.JointCertificate 132102 12 8 46000000000000000 4 7 72765000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_6_4_1763 : Contact.JointCertificate 132102 12 9 63500000000000000 4 6 10578000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_193000_9_3_2623 : Contact.JointCertificate 132102 13 6 193000000000000000 3 9 23607000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_12350_9_3_3120 : Contact.JointCertificate 132102 13 6 12350000000000000 3 9 28080000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_9_3_4365 : Contact.JointCertificate 132102 13 6 171800000000000000 3 9 39285000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_126000_9_3_6053 : Contact.JointCertificate 132102 13 6 126000000000000000 3 9 54477000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_46000_9_3_7633 : Contact.JointCertificate 132102 13 6 46000000000000000 3 9 68697000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_8_3_3585 : Contact.JointCertificate 132102 13 7 183000000000000000 3 8 28680000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_8_3_5257 : Contact.JointCertificate 132102 13 7 146000000000000000 3 8 42056000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_7_3_11118 : Contact.JointCertificate 132102 13 8 46000000000000000 3 7 77826000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_6_3_1763 : Contact.JointCertificate 132102 13 9 63500000000000000 3 6 10578000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)

def phaseG137 : List Step := [
  ⟨1357,516,1154,9,2976662,140406801916⟩,
  ⟨1357,516,1169,9,3209854,144938486150⟩,
  ⟨1305,535,1136,9,3326450,144512970558⟩,
  ⟨1305,535,1142,9,3443045,146400806581⟩,
  ⟨1305,535,1149,9,3559641,148622631128⟩,
  ⟨1092,426,953,7,3588790,66136440139⟩,
  ⟨1078,431,943,7,3617939,65898381475⟩,
  ⟨1078,431,945,7,3647088,66241890370⟩,
  ⟨1078,431,946,7,3676237,66413971728⟩,
  ⟨1078,431,947,7,3705386,66586270581⟩,
  ⟨1078,431,948,7,3734535,66758786621⟩,
  ⟨1078,431,950,7,3763684,67104468903⟩,
  ⟨1064,436,940,7,3792833,66844863235⟩,
  ⟨1064,436,941,7,3821982,67019667212⟩,
  ⟨1064,436,943,7,3851131,67369933169⟩,
  ⟨1064,436,944,7,3880280,67545394425⟩,
  ⟨1051,441,935,7,3909428,67432445302⟩,
  ⟨1275,510,1123,8,3938577,133914298769⟩,
  ⟨1275,510,1124,8,3967726,134207420813⟩,
  ⟨1275,510,1126,8,3996875,134794586365⟩,
  ⟨1275,510,1127,8,4026024,135088629030⟩,
  ⟨1275,510,1128,8,4055173,135382977735⟩,
  ⟨1275,510,1130,8,4084322,135972591511⟩,
  ⟨1275,510,1131,8,4113471,136267855718⟩,
  ⟨1275,510,1133,8,4142619,136859296612⟩,
  ⟨1275,510,1134,8,4171768,137155472420⟩,
  ⟨1275,510,1135,8,4200917,137451951197⟩,
  ⟨1275,510,1137,8,4230066,138045815913⟩,
  ⟨1275,510,1138,8,4259215,138343200952⟩,
  ⟨1275,510,1140,8,4288364,138938874099⟩,
  ⟨1275,510,1141,8,4317513,139237161291⟩,
  ⟨1275,510,1143,8,4346662,139834634624⟩,
  ⟨1275,510,1144,8,4375810,140133819833⟩,
  ⟨1275,510,1145,8,4404959,140433303430⟩,
  ⟨1259,516,1135,8,4434108,140634766828⟩,
  ⟨1259,516,1136,8,4463257,140938515790⟩,
  ⟨1305,535,1170,8,4492406,163025157791⟩,
  ⟨1305,535,1173,8,4609002,164050743440⟩,
  ⟨1257,553,1145,8,4842193,165167769636⟩,
  ⟨1305,535,1193,8,5075384,170966824700⟩,
  ⟨1257,553,1168,8,5308575,173406448947⟩,
  ⟨1213,570,1153,8,5774958,178377768930⟩,
  ⟨1213,570,1132,7,6241340,183080130642⟩]
theorem phaseG137_ok : walk 132102 19 16 2509938 phaseG137 = true := by decide +kernel
theorem owed11_11_20075_5_8_1043 : Contact.JointCertificate 132102 11 11 20075000000000000 8 5 5215000000000000 :=
  walked phaseG137_ok (by decide +kernel) (by decide +kernel)
theorem owed11_12_20275_5_7_1043 : Contact.JointCertificate 132102 12 11 20275000000000000 7 5 5215000000000000 :=
  walked phaseG137_ok (by decide +kernel) (by decide +kernel)
theorem owed11_13_20475_5_6_1043 : Contact.JointCertificate 132102 13 11 20475000000000000 6 5 5215000000000000 :=
  walked phaseG137_ok (by decide +kernel) (by decide +kernel)

def phaseG15 : List Step := [
  ⟨8257,3385,6819,74,1674412,183614138771684⟩,
  ⟨8548,3248,7123,69,2049198,193917271711174⟩,
  ⟨8257,3385,6981,69,2236591,198240152067273⟩,
  ⟨8257,3385,7038,68,2423984,203199995862557⟩,
  ⟨8548,3248,7280,65,2611377,208035288223658⟩,
  ⟨8548,3248,7331,64,2798770,212690312616523⟩,
  ⟨8257,3385,7174,65,2892467,216375235695888⟩,
  ⟨8257,3385,7209,65,2986163,218987651170289⟩,
  ⟨8257,3385,7225,64,3079860,221472455408652⟩,
  ⟨8257,3385,7259,64,3173556,224048494109565⟩,
  ⟨8257,3385,7273,63,3267253,226502294198181⟩,
  ⟨8257,3385,7307,63,3360949,229114590485594⟩,
  ⟨8257,3385,7320,62,3454646,231615105549751⟩,
  ⟨8257,3385,7353,62,3548342,234185938441529⟩,
  ⟨8257,3385,7386,62,3642039,236769448349137⟩,
  ⟨8257,3385,7397,61,3735735,239262536110231⟩,
  ⟨8257,3385,7429,61,3829432,241801555222243⟩,
  ⟨8257,3385,7415,59,3923128,244183957072208⟩]
theorem phaseG15_ok : walk 132102 7 15 924714 phaseG15 = true := by decide +kernel
theorem owed8_3_46000_7_4_9822 : Contact.JointCertificate 132102 3 8 46000000000000000 4 7 68754000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_4_10550_9_3_5639 : Contact.JointCertificate 132102 4 6 10550000000000000 3 9 50751000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_4_46000_9_3_7572 : Contact.JointCertificate 132102 4 6 46000000000000000 3 9 68148000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_3_11015 : Contact.JointCertificate 132102 4 8 46000000000000000 3 7 77105000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_3_2072 : Contact.JointCertificate 132102 4 9 63500000000000000 3 6 12432000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_2_1948 : Contact.JointCertificate 132102 5 9 63500000000000000 2 6 11688000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)

def phaseG32 : List Step := [
  ⟨1432,544,1180,10,2050916,165825407329⟩,
  ⟨1383,567,1152,10,2266375,167701518642⟩,
  ⟨1383,567,1165,10,2481834,172436573414⟩,
  ⟨1432,544,1194,9,2697293,175292896518⟩,
  ⟨1432,544,1206,9,2912752,179671927060⟩,
  ⟨1383,567,1179,9,3128211,183529516526⟩,
  ⟨1383,567,1191,9,3343670,188169862712⟩,
  ⟨1383,567,1203,9,3559129,192874097060⟩,
  ⟨1383,567,1215,9,3774588,197638259268⟩,
  ⟨1383,567,1227,9,3990047,202455933772⟩,
  ⟨1338,589,1204,9,4205506,207602155118⟩,
  ⟨1338,589,1216,9,4420965,212691249311⟩,
  ⟨1383,567,1228,8,4636424,212725286032⟩]
theorem phaseG32_ok : walk 132102 9 17 1188918 phaseG32 = true := by decide +kernel
theorem owed11_4_18675_6_5_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 5 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_6_4_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 4 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_6_3_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 3 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_6_2_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 2 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG10

section UnitScripG19
noncomputable section
namespace Pine71.Biv
def phaseG57 : List Step := [
  ⟨2405,986,2006,20,1989103,1370443223837⟩,
  ⟨2488,945,2097,19,2392767,1439320034643⟩,
  ⟨2405,986,2056,19,2594599,1479827041107⟩,
  ⟨2488,945,2122,18,2796431,1506499197121⟩,
  ⟨2405,986,2094,19,2897347,1548379374562⟩,
  ⟨2405,986,2084,18,2998263,1560262940306⟩,
  ⟨2405,986,2095,18,3099179,1580644023030⟩,
  ⟨2405,986,2106,18,3200094,1601152105814⟩,
  ⟨2405,986,2116,18,3301010,1619904995806⟩,
  ⟨2405,986,2127,18,3401926,1640671281375⟩,
  ⟨2405,986,2138,18,3502842,1661611915016⟩,
  ⟨2405,986,2148,18,3603758,1680755793591⟩,
  ⟨2405,986,2134,17,3704674,1693237360048⟩,
  ⟨2405,986,2144,17,3805590,1712759729296⟩,
  ⟨2405,986,2160,17,4007421,1744208954695⟩,
  ⟨2405,986,2180,17,4209253,1784037381350⟩,
  ⟨2328,1024,2142,17,4411085,1839557227128⟩,
  ⟨2328,1024,2162,17,4612917,1881762139513⟩,
  ⟨2405,986,2209,16,4814748,1894265339236⟩]
theorem phaseG57_ok : walk 132102 12 15 1585224 phaseG57 = true := by decide +kernel
theorem owed8_3_46000_7_9_11093 : Contact.JointCertificate 132102 3 8 46000000000000000 9 7 77651000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_8_11763 : Contact.JointCertificate 132102 4 8 46000000000000000 8 7 82341000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_8_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 8 6 15552000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_8_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 8 6 16842000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_8_2824 : Contact.JointCertificate 132102 4 9 63500000000000000 8 6 16944000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_8_1742 : Contact.JointCertificate 132102 4 10 83500000000000000 8 5 8710000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_7_13308 : Contact.JointCertificate 132102 5 8 46000000000000000 7 7 93156000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_7_2399 : Contact.JointCertificate 132102 5 9 63500000000000000 7 6 14394000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_7_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 7 6 15552000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_7_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 7 6 17346000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_7_1454 : Contact.JointCertificate 132102 5 10 83500000000000000 7 5 7270000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_6_8148 : Contact.JointCertificate 132102 6 8 46000000000000000 6 7 57036000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_6_2206 : Contact.JointCertificate 132102 6 9 63500000000000000 6 6 13236000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_5_8841 : Contact.JointCertificate 132102 7 8 46000000000000000 5 7 61887000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_5_2072 : Contact.JointCertificate 132102 7 9 63500000000000000 5 6 12432000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_4_9786 : Contact.JointCertificate 132102 8 8 46000000000000000 4 7 68502000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_4_1693 : Contact.JointCertificate 132102 8 9 55000000000000000 4 6 10158000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_9_3_4139 : Contact.JointCertificate 132102 9 6 151000000000000000 3 9 37251000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_11550_9_3_4280 : Contact.JointCertificate 132102 9 6 11550000000000000 3 9 38520000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_46000_9_3_7420 : Contact.JointCertificate 132102 9 6 46000000000000000 3 9 66780000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_3_11142 : Contact.JointCertificate 132102 9 8 46000000000000000 3 7 77994000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_3_1598 : Contact.JointCertificate 132102 9 9 55000000000000000 3 6 9588000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)

def phaseG124 : List Step := [
  ⟨1368,520,1142,9,2608463,138835084246⟩,
  ⟨1368,520,1155,9,2838767,142769139506⟩,
  ⟨1368,520,1167,9,3069071,146450592161⟩,
  ⟨1317,540,1136,9,3184223,147126761386⟩,
  ⟨1317,540,1143,9,3299374,149374643065⟩,
  ⟨1317,540,1149,9,3414526,151314827363⟩,
  ⟨1317,540,1155,9,3529678,153267314126⟩,
  ⟨1317,540,1162,9,3644830,155560642587⟩,
  ⟨1317,540,1166,9,3702406,156878521148⟩,
  ⟨1269,558,1133,9,3759981,155535064672⟩,
  ⟨1269,558,1136,9,3817557,156551628688⟩,
  ⟨1269,558,1139,9,3875133,157571306079⟩,
  ⟨1269,558,1142,9,3903921,158594082003⟩,
  ⟨1074,440,953,7,3932709,70390828436⟩,
  ⟨1074,440,954,7,3961497,70572288913⟩,
  ⟨1074,440,956,7,3990285,70935873268⟩,
  ⟨1074,440,957,7,4019073,71117996346⟩,
  ⟨1074,440,958,7,4047861,71300339486⟩,
  ⟨1286,514,1137,8,4076649,140222033761⟩,
  ⟨1286,514,1139,8,4105437,140826698218⟩,
  ⟨1286,514,1140,8,4134225,141129492295⟩,
  ⟨1286,514,1141,8,4163013,141432593659⟩,
  ⟨1286,514,1143,8,4191801,142039716388⟩,
  ⟨1286,514,1144,8,4220588,142343736818⟩,
  ⟨1286,514,1146,8,4249376,142952693453⟩,
  ⟨1286,514,1147,8,4278164,143257628706⟩,
  ⟨1286,514,1148,8,4306952,143563575885⟩,
  ⟨1286,514,1150,8,4335740,144176929703⟩,
  ⟨1286,514,1151,8,4364528,144484064040⟩,
  ⟨1286,514,1152,8,4393316,144791502664⟩,
  ⟨1286,514,1154,8,4422104,145407290847⟩,
  ⟨1286,514,1155,8,4450892,145715639414⟩,
  ⟨1286,514,1157,8,4479680,146333242976⟩,
  ⟨1286,514,1158,8,4508468,146642496962⟩,
  ⟨1286,514,1159,8,4537256,146952051755⟩,
  ⟨1270,521,1149,8,4566044,147759175076⟩,
  ⟨1270,521,1150,8,4594832,148073251770⟩,
  ⟨1317,540,1184,8,4623620,171063348822⟩,
  ⟨1317,540,1186,8,4681195,171772084640⟩,
  ⟨1269,558,1157,8,4911499,172628993729⟩,
  ⟨1317,540,1204,8,5141802,178210000382⟩,
  ⟨1225,576,1152,8,5602409,181953208841⟩,
  ⟨1225,576,1175,8,6063016,190935257601⟩]
theorem phaseG124_ok : walk 132102 18 16 2377836 phaseG124 = true := by decide +kernel
theorem owed11_6_19075_5_12_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 12 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_5_11_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 11 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_8_19475_5_10_1121 : Contact.JointCertificate 132102 8 11 19475000000000000 10 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_9_19675_5_9_1121 : Contact.JointCertificate 132102 9 11 19675000000000000 9 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_10_19875_5_8_1121 : Contact.JointCertificate 132102 10 11 19875000000000000 8 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_11_20075_5_7_1043 : Contact.JointCertificate 132102 11 11 20075000000000000 7 5 5215000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_12_20275_5_6_1043 : Contact.JointCertificate 132102 12 11 20275000000000000 6 5 5215000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)

def phaseG39 : List Step := [
  ⟨7140,2713,5991,58,2105425,95840672700787⟩,
  ⟨6918,2836,5877,58,2301482,98704987228917⟩,
  ⟨6918,2836,5923,57,2497538,101166089602680⟩,
  ⟨7140,2713,6103,54,2693594,102278403260044⟩,
  ⟨7140,2713,6144,53,2889650,104610368496934⟩,
  ⟨6918,2836,6032,54,2987679,107820212333634⟩,
  ⟨6918,2836,6062,54,3085707,109146685404593⟩,
  ⟨6918,2836,6073,53,3183735,110419282038697⟩,
  ⟨6918,2836,6103,53,3281763,111765124814789⟩,
  ⟨6918,2836,6132,53,3379791,113073305574102⟩,
  ⟨6918,2836,6141,52,3477819,114348916244966⟩,
  ⟨6918,2836,6170,52,3575847,115680393457011⟩,
  ⟨6918,2836,6177,51,3673875,116946830875621⟩,
  ⟨6918,2836,6205,51,3771904,118250366007219⟩,
  ⟨6918,2836,6234,51,3869932,119607282440198⟩,
  ⟨6918,2836,6238,50,3967960,120826386475990⟩,
  ⟨6918,2836,6266,50,4065988,122159618227177⟩,
  ⟨6710,2952,6180,51,4262044,126478873804438⟩,
  ⟨6710,2952,6211,50,4458100,129241200971069⟩]
theorem phaseG39_ok : walk 132102 10 15 1321020 phaseG39 = true := by decide +kernel
theorem owed8_3_46000_7_7_4960 : Contact.JointCertificate 132102 3 8 46000000000000000 7 7 34720000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_6_5076 : Contact.JointCertificate 132102 4 8 46000000000000000 6 7 35532000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_6_2318 : Contact.JointCertificate 132102 4 9 63500000000000000 6 6 13908000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_5_5227 : Contact.JointCertificate 132102 5 8 46000000000000000 5 7 36589000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_5_2179 : Contact.JointCertificate 132102 5 9 63500000000000000 5 6 13074000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_4_5420 : Contact.JointCertificate 132102 6 8 46000000000000000 4 7 37940000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_4_2046 : Contact.JointCertificate 132102 6 9 63500000000000000 4 6 12276000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_9_3_4714 : Contact.JointCertificate 132102 7 6 151000000000000000 3 9 42426000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_11150_9_3_5264 : Contact.JointCertificate 132102 7 6 11150000000000000 3 9 47376000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_46000_9_3_7359 : Contact.JointCertificate 132102 7 6 46000000000000000 3 9 66231000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_3_5662 : Contact.JointCertificate 132102 7 8 46000000000000000 3 7 39634000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_3_1929 : Contact.JointCertificate 132102 7 9 63500000000000000 3 6 11574000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)

def phaseG23 : List Step := [
  ⟨8115,3327,6754,72,1818083,175066183259577⟩,
  ⟨8414,3197,7056,67,2198645,185533220288499⟩,
  ⟨8115,3327,6908,67,2388926,188843819976992⟩,
  ⟨8414,3197,7155,64,2579206,194531051819320⟩,
  ⟨8414,3197,7206,63,2769487,198958930792995⟩,
  ⟨8115,3327,7043,64,2864628,201220940900027⟩,
  ⟨8115,3327,7078,64,2959768,203692055024112⟩,
  ⟨8115,3327,7094,63,3054909,206035780520561⟩,
  ⟨8115,3327,7128,63,3150049,208473276340663⟩,
  ⟨8115,3327,7142,62,3245189,210790109270626⟩,
  ⟨8115,3327,7176,62,3340329,213268407393326⟩,
  ⟨8115,3327,7209,62,3435470,215686487670512⟩,
  ⟨8115,3327,7222,61,3530610,218070564626407⟩,
  ⟨8115,3327,7255,61,3625751,220522347858053⟩,
  ⟨8115,3327,7265,60,3720891,222804617993708⟩,
  ⟨8115,3327,7298,60,3816032,225289711878985⟩,
  ⟨8115,3327,7307,59,3911172,227619795268075⟩,
  ⟨7837,3448,7175,60,4101452,231357003014927⟩]
theorem phaseG23_ok : walk 132102 8 15 1056816 phaseG23 = true := by decide +kernel
theorem owed8_3_46000_7_5_8374 : Contact.JointCertificate 132102 3 8 46000000000000000 5 7 58618000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_4_9106 : Contact.JointCertificate 132102 4 8 46000000000000000 4 7 63742000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_4_2151 : Contact.JointCertificate 132102 4 9 63500000000000000 4 6 12906000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed6_5_10750_9_3_5551 : Contact.JointCertificate 132102 5 6 10750000000000000 3 9 49959000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed6_5_46000_9_3_7997 : Contact.JointCertificate 132102 5 6 46000000000000000 3 9 71973000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_3_10115 : Contact.JointCertificate 132102 5 8 46000000000000000 3 7 70805000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_3_2022 : Contact.JointCertificate 132102 5 9 63500000000000000 3 6 12132000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)

def phaseG9 : List Step := [
  ⟨1430,586,1159,11,1619903,176574682605⟩,
  ⟨1476,561,1202,10,2033495,183183657282⟩,
  ⟨1476,561,1228,10,2447086,193151035599⟩,
  ⟨1430,586,1208,10,2653882,200291306602⟩,
  ⟨1430,586,1220,10,2860678,205246827787⟩,
  ⟨1430,586,1233,10,3067474,210682784958⟩,
  ⟨1476,561,1256,9,3274269,210470419959⟩,
  ⟨1476,561,1268,9,3481065,215440127979⟩,
  ⟨1430,586,1243,9,3687861,222903126927⟩,
  ⟨1430,586,1254,9,3894657,227778446661⟩,
  ⟨1430,586,1266,9,4101452,233155616806⟩]
theorem phaseG9_ok : walk 132102 6 17 792612 phaseG9 = true := by decide +kernel
theorem owed11_4_18675_6_2_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 2 6 6726000000000000 :=
  walked phaseG9_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG19

section UnitScripG9
noncomputable section
namespace Pine71.Biv
def phaseG111 : List Step := [
  ⟨2406,914,2059,18,2678581,1314554368266⟩,
  ⟨2320,951,2011,18,2894852,1333611694894⟩,
  ⟨2320,951,2025,18,3002987,1356685288820⟩,
  ⟨2406,914,2080,17,3111122,1372953480693⟩,
  ⟨2406,914,2091,17,3219258,1390866464015⟩,
  ⟨2320,951,2036,17,3327393,1404611844186⟩,
  ⟨2320,951,2047,17,3435528,1423385165697⟩,
  ⟨2320,951,2057,17,3543663,1440575066463⟩,
  ⟨2320,951,2068,17,3651799,1459598203330⟩,
  ⟨2320,951,2079,17,3759934,1478740016641⟩,
  ⟨2239,985,2029,17,3868069,1489644898868⟩,
  ⟨2239,985,2040,17,3976204,1509539897150⟩,
  ⟨2320,951,2084,16,4084340,1526327764182⟩,
  ⟨2320,951,2095,16,4192475,1546149086655⟩,
  ⟨2239,985,2049,16,4408745,1569165554298⟩,
  ⟨2239,985,2070,16,4625016,1608817475302⟩,
  ⟨2239,985,2090,16,4841286,1647149441709⟩,
  ⟨2239,985,2078,15,5057557,1677717977478⟩,
  ⟨2239,985,2097,15,5273827,1715521771873⟩,
  ⟨2164,1017,2070,15,5706368,1772237533098⟩]
theorem phaseG111_ok : walk 132102 17 15 2245734 phaseG111 = true := by decide +kernel
theorem owed8_3_46000_7_14_13524 : Contact.JointCertificate 132102 3 8 46000000000000000 14 7 94668000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_13_13740 : Contact.JointCertificate 132102 4 8 46000000000000000 13 7 96180000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_13_2634 : Contact.JointCertificate 132102 4 9 34000000000000000 13 6 15804000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_13_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 13 6 16842000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_13_5066 : Contact.JointCertificate 132102 4 9 63500000000000000 13 6 30396000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_13_3161 : Contact.JointCertificate 132102 4 10 83500000000000000 13 5 15805000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_12_11178 : Contact.JointCertificate 132102 5 8 46000000000000000 12 7 78246000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_12_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 12 6 15552000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_12_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 12 6 17346000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_12_4504 : Contact.JointCertificate 132102 5 9 63500000000000000 12 6 27024000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_12_2819 : Contact.JointCertificate 132102 5 10 83500000000000000 12 5 14095000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_11_11255 : Contact.JointCertificate 132102 6 8 46000000000000000 11 7 78785000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_11_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 11 6 15552000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_11_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 11 6 16842000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_11_3975 : Contact.JointCertificate 132102 6 9 63500000000000000 11 6 23850000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_5_11_2494 : Contact.JointCertificate 132102 6 10 83500000000000000 11 5 12470000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_10_11413 : Contact.JointCertificate 132102 7 8 46000000000000000 10 7 79891000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_34000_6_10_2592 : Contact.JointCertificate 132102 7 9 34000000000000000 10 6 15552000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_10_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 10 6 16842000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_10_3475 : Contact.JointCertificate 132102 7 9 63500000000000000 10 6 20850000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_83500_5_10_2129 : Contact.JointCertificate 132102 7 10 83500000000000000 10 5 10645000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_9_11688 : Contact.JointCertificate 132102 8 8 46000000000000000 9 7 81816000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_9_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 9 6 15204000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_9_2566 : Contact.JointCertificate 132102 8 9 55000000000000000 9 6 15396000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_83500_5_9_1852 : Contact.JointCertificate 132102 8 10 83500000000000000 9 5 9260000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_8_12668 : Contact.JointCertificate 132102 9 8 46000000000000000 8 7 88676000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_8_2196 : Contact.JointCertificate 132102 9 9 55000000000000000 8 6 13176000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_83500_5_8_1588 : Contact.JointCertificate 132102 9 10 83500000000000000 8 5 7940000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_7_4363 : Contact.JointCertificate 132102 10 7 151000000000000000 7 8 34904000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_7_7_11708 : Contact.JointCertificate 132102 10 8 46000000000000000 7 7 81956000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_6_7_1846 : Contact.JointCertificate 132102 10 9 55000000000000000 7 6 11076000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_10_63500_5_7_1121 : Contact.JointCertificate 132102 10 10 63500000000000000 7 5 5605000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_8_6_4484 : Contact.JointCertificate 132102 11 7 151000000000000000 6 8 35872000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_7_6_12134 : Contact.JointCertificate 132102 11 8 46000000000000000 6 7 84938000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_6_6_1695 : Contact.JointCertificate 132102 11 9 55000000000000000 6 6 10170000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_8_5_4004 : Contact.JointCertificate 132102 12 7 171800000000000000 5 8 32032000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_7_5_9906 : Contact.JointCertificate 132102 12 8 46000000000000000 5 7 69342000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_6_5_1821 : Contact.JointCertificate 132102 12 9 63500000000000000 5 6 10926000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_8_4_3708 : Contact.JointCertificate 132102 13 7 183000000000000000 4 8 29664000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_8_4_4932 : Contact.JointCertificate 132102 13 7 146000000000000000 4 8 39456000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_7_4_11859 : Contact.JointCertificate 132102 13 8 46000000000000000 4 7 83013000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_6_4_1763 : Contact.JointCertificate 132102 13 9 63500000000000000 4 6 10578000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_12510_9_3_3012 : Contact.JointCertificate 132102 14 6 12510000000000000 3 9 27108000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_151000_9_3_3328 : Contact.JointCertificate 132102 14 6 151000000000000000 3 9 29952000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_46000_9_3_7420 : Contact.JointCertificate 132102 14 6 46000000000000000 3 9 66780000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_8_3_3797 : Contact.JointCertificate 132102 14 7 160000000000000000 3 8 30376000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_8_3_5038 : Contact.JointCertificate 132102 14 7 99000000000000000 3 8 40304000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_14_46000_7_3_12852 : Contact.JointCertificate 132102 14 8 46000000000000000 3 7 89964000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_14_63500_6_3_1763 : Contact.JointCertificate 132102 14 9 63500000000000000 3 6 10578000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)

def phaseG58 : List Step := [
  ⟨1412,579,1175,11,2011394,171029283580⟩,
  ⟨1459,554,1212,10,2437348,175199449292⟩,
  ⟨1459,554,1229,10,2650325,181328493528⟩,
  ⟨1412,579,1204,10,2863302,186918800461⟩,
  ⟨1412,579,1217,10,3076279,191944680122⟩,
  ⟨1412,579,1230,10,3289256,197035463142⟩,
  ⟨1412,579,1240,10,3395745,200994846199⟩,
  ⟨1368,602,1212,10,3502233,204320494210⟩,
  ⟨1368,602,1218,10,3608722,206814204726⟩,
  ⟨1368,602,1225,10,3715210,209744384055⟩,
  ⟨1368,602,1230,10,3768455,211854282619⟩,
  ⟨1368,602,1232,10,3795077,212700896366⟩,
  ⟨1443,563,1264,9,3821699,207772472135⟩,
  ⟨1443,563,1265,9,3848321,208175114253⟩,
  ⟨1443,563,1266,9,3874943,208578124860⟩,
  ⟨1443,563,1268,9,3901565,209385249228⟩,
  ⟨1412,579,1246,9,3928187,211929119264⟩,
  ⟨1412,579,1249,9,4034676,213182045029⟩,
  ⟨1412,579,1255,9,4141164,215701287617⟩,
  ⟨1412,579,1263,9,4354141,219089462354⟩,
  ⟨1412,579,1275,9,4567118,224216260952⟩,
  ⟨1412,579,1287,9,4780095,229395386957⟩,
  ⟨1368,602,1265,9,4993072,237468791630⟩]
theorem phaseG58_ok : walk 132102 12 16 1585224 phaseG58 = true := by decide +kernel
theorem owed10_4_17050_6_8_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 8 6 13884000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed11_4_18675_5_8_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 8 5 5605000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_7_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 7 6 13884000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_7_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 7 5 5605000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_6_6_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 6 6 14700000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_17850_6_4_2314 : Contact.JointCertificate 132102 8 10 17850000000000000 4 6 13884000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_18050_6_3_2164 : Contact.JointCertificate 132102 9 10 18050000000000000 3 6 12984000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)

def phaseG7 : List Step := [
  ⟨8408,3447,6913,77,1530741,194395300833456⟩,
  ⟨8692,3303,7194,71,1899752,203336704942509⟩,
  ⟨8408,3447,7072,72,2084257,208956061146987⟩,
  ⟨8408,3447,7132,71,2268762,214230264476385⟩,
  ⟨8692,3303,7358,67,2453268,218259005555398⟩,
  ⟨8692,3303,7411,66,2637773,223171946367043⟩,
  ⟨8692,3303,7462,65,2822278,228083922721309⟩,
  ⟨8408,3447,7311,66,2914531,233369924717211⟩,
  ⟨8408,3447,7345,66,3006783,236053834798764⟩,
  ⟨8408,3447,7361,65,3099036,238698516253557⟩,
  ⟨8408,3447,7395,65,3191289,241420262906030⟩,
  ⟨8408,3447,7429,65,3283542,244156073343166⟩,
  ⟨8408,3447,7443,64,3375794,246789999516718⟩,
  ⟨8408,3447,7477,64,3468047,249563515258165⟩,
  ⟨8408,3447,7489,63,3560299,252163043923016⟩,
  ⟨8408,3447,7522,63,3652552,254891376035290⟩,
  ⟨8408,3447,7488,60,3744804,257288677367512⟩]
theorem phaseG7_ok : walk 132102 6 15 792612 phaseG7 = true := by decide +kernel
theorem owed6_3_10350_9_3_5734 : Contact.JointCertificate 132102 3 6 10350000000000000 3 9 51606000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)
theorem owed6_3_46000_9_3_8021 : Contact.JointCertificate 132102 3 6 46000000000000000 3 9 72189000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)
theorem owed8_3_46000_7_3_11442 : Contact.JointCertificate 132102 3 8 46000000000000000 3 7 80094000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_2_1996 : Contact.JointCertificate 132102 4 9 63500000000000000 2 6 11976000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)

def phaseG89 : List Step := [
  ⟨2320,951,1982,19,2402790,1264342446401⟩,
  ⟨2407,915,2050,18,2613285,1302955900350⟩,
  ⟨2320,951,1994,18,2718533,1305744852295⟩,
  ⟨2320,951,2005,18,2823780,1323650988529⟩,
  ⟨2320,951,2017,18,2929028,1343323385039⟩,
  ⟨2320,951,2028,18,3034275,1361482308374⟩,
  ⟨2407,915,2083,17,3139523,1380653787370⟩,
  ⟨2320,951,2028,17,3244770,1390951722327⟩,
  ⟨2320,951,2038,17,3350018,1407899507825⟩,
  ⟨2320,951,2049,17,3455265,1426700413596⟩,
  ⟨2320,951,2059,17,3560513,1443895322996⟩,
  ⟨2320,951,2070,17,3665760,1462922176865⟩,
  ⟨2320,951,2080,17,3771008,1480320601920⟩,
  ⟨2240,986,2030,17,3876255,1494162682941⟩,
  ⟨2320,951,2075,16,3981503,1510111602515⟩,
  ⟨2320,951,2085,16,4086750,1528026136190⟩,
  ⟨2320,951,2095,16,4191998,1546037114415⟩,
  ⟨2320,951,2105,16,4297245,1564143553190⟩,
  ⟨2240,986,2059,16,4507740,1591033509498⟩,
  ⟨2240,986,2079,16,4718235,1629145783496⟩,
  ⟨2240,986,2099,16,4928730,1667684205926⟩,
  ⟨2117,1037,2004,15,5349720,1701402850475⟩]
theorem phaseG89_ok : walk 132102 15 15 1981530 phaseG89 = true := by decide +kernel
theorem owed9_8_16225_6_7_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 7 6 15204000000000000 :=
  walked phaseG89_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG9

section UnitScripG0
noncomputable section
namespace Pine71.Biv
def phaseG193 : List Step := [
  ⟨7116,2918,6344,57,3283549,121275297620365⟩,
  ⟨5893,2357,5233,46,3311717,54337602923742⟩,
  ⟨7223,2889,6409,56,3325801,122890950841988⟩,
  ⟨7223,2889,6414,56,3339884,123127093218792⟩,
  ⟨7116,2918,6342,56,3368052,122073152109447⟩,
  ⟨7116,2918,6351,56,3396219,122500227948533⟩,
  ⟨7116,2918,6367,56,3452554,123262279037638⟩,
  ⟨7116,2918,6378,56,3480722,123788448403820⟩,
  ⟨7116,2918,6387,56,3508889,124219779630458⟩,
  ⟨7116,2918,6396,56,3537057,124651855933812⟩,
  ⟨7116,2918,6401,56,3551141,124892219912230⟩,
  ⟨7116,2918,6384,55,3565224,125045569264677⟩,
  ⟨5806,2380,5218,45,3593392,55482739838571⟩,
  ⟨7116,2918,6400,55,3621559,125819175917423⟩,
  ⟨7116,2918,6409,55,3649727,126255360533117⟩,
  ⟨7116,2918,6418,55,3677894,126692286055947⟩,
  ⟨7116,2918,6427,55,3706062,127129951425268⟩,
  ⟨7116,2918,6435,55,3734229,127519607550467⟩,
  ⟨7116,2918,6444,55,3762397,127958667482392⟩,
  ⟨7116,2918,6453,55,3790564,128398464146427⟩,
  ⟨7116,2918,6439,54,3818732,128765623308881⟩,
  ⟨7116,2918,6447,54,3846899,129159015375737⟩,
  ⟨6815,2999,6262,55,3903234,125753140920537⟩,
  ⟨6815,2999,6255,54,3959569,126501964050807⟩,
  ⟨6815,2999,6272,54,4015904,127352084903983⟩,
  ⟨6815,2999,6290,54,4072238,128255135206052⟩,
  ⟨6815,2999,6307,54,4128573,129110765815662⟩,
  ⟨7116,2918,6523,53,4184908,134075126179016⟩,
  ⟨6815,2999,6327,53,4297578,131311615724273⟩,
  ⟨6815,2999,6361,53,4410248,133051566942136⟩,
  ⟨6815,2999,6368,52,4522917,134688560554664⟩,
  ⟨6815,2999,6401,52,4635587,136404184500877⟩,
  ⟨6815,2999,6406,51,4748257,138042496545943⟩,
  ⟨6538,3073,6257,51,4973596,136746018712988⟩,
  ⟨6538,3073,6290,50,5198936,140023065970283⟩,
  ⟨6815,2999,6527,49,5424275,147634257559193⟩,
  ⟨5972,3225,5944,47,5874954,138799857304645⟩,
  ⟨6366,3119,6316,46,6325633,152898712794569⟩,
  ⟨6538,3073,6521,45,6776312,162585910824031⟩]
theorem phaseG193_ok : walk 132102 24 14 3170448 phaseG193 = true := by decide +kernel
theorem owed8_3_46000_6_21_17099 : Contact.JointCertificate 132102 3 8 46000000000000000 21 6 102594000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_20_9473 : Contact.JointCertificate 132102 4 8 46000000000000000 20 6 56838000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_20_5331 : Contact.JointCertificate 132102 4 9 63500000000000000 20 5 26655000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_19_9573 : Contact.JointCertificate 132102 5 8 46000000000000000 19 6 57438000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_19_4908 : Contact.JointCertificate 132102 5 9 63500000000000000 19 5 24540000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_18_9726 : Contact.JointCertificate 132102 6 8 46000000000000000 18 6 58356000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_18_4511 : Contact.JointCertificate 132102 6 9 63500000000000000 18 5 22555000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_17_9948 : Contact.JointCertificate 132102 7 8 46000000000000000 17 6 59688000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_17_4132 : Contact.JointCertificate 132102 7 9 63500000000000000 17 5 20660000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_16_10261 : Contact.JointCertificate 132102 8 8 46000000000000000 16 6 61566000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_16_3271 : Contact.JointCertificate 132102 8 9 55000000000000000 16 5 16355000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_15_10707 : Contact.JointCertificate 132102 9 8 46000000000000000 15 6 64242000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_15_2977 : Contact.JointCertificate 132102 9 9 55000000000000000 15 5 14885000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_14_4740 : Contact.JointCertificate 132102 10 7 151000000000000000 14 7 33180000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_14_11339 : Contact.JointCertificate 132102 10 8 46000000000000000 14 6 68034000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_14_2698 : Contact.JointCertificate 132102 10 9 55000000000000000 14 5 13490000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_13_4408 : Contact.JointCertificate 132102 11 7 151000000000000000 13 7 30856000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_13_14025 : Contact.JointCertificate 132102 11 8 46000000000000000 13 6 84150000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_13_2433 : Contact.JointCertificate 132102 11 9 55000000000000000 13 5 12165000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_12_5778 : Contact.JointCertificate 132102 12 7 126000000000000000 12 7 40446000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_12_7050 : Contact.JointCertificate 132102 12 7 46000000000000000 12 7 49350000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_12_14035 : Contact.JointCertificate 132102 12 8 46000000000000000 12 6 84210000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_5_12_2473 : Contact.JointCertificate 132102 12 9 63500000000000000 12 5 12365000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_11_4913 : Contact.JointCertificate 132102 13 6 171800000000000000 11 8 39304000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_11_5135 : Contact.JointCertificate 132102 13 7 146000000000000000 11 7 35945000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_11_6948 : Contact.JointCertificate 132102 13 7 78000000000000000 11 7 48636000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_11_14705 : Contact.JointCertificate 132102 13 7 46000000000000000 11 7 102935000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_6_11_14333 : Contact.JointCertificate 132102 13 8 46000000000000000 11 6 85998000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_5_11_2069 : Contact.JointCertificate 132102 13 9 63500000000000000 11 5 10345000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_10_3380 : Contact.JointCertificate 132102 14 7 160000000000000000 10 7 23660000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_10_5617 : Contact.JointCertificate 132102 14 7 99000000000000000 10 7 39319000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_10_7314 : Contact.JointCertificate 132102 14 7 46000000000000000 10 7 51198000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_14_63500_5_10_1763 : Contact.JointCertificate 132102 14 9 63500000000000000 10 5 8815000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_8_9_4468 : Contact.JointCertificate 132102 15 6 151000000000000000 9 8 35744000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_9_4185 : Contact.JointCertificate 132102 15 7 160000000000000000 9 7 29295000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_9_5264 : Contact.JointCertificate 132102 15 7 99000000000000000 9 7 36848000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_9_7649 : Contact.JointCertificate 132102 15 7 46000000000000000 9 7 53543000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_8_4484 : Contact.JointCertificate 132102 16 6 151000000000000000 8 8 35872000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_8_3842 : Contact.JointCertificate 132102 16 7 171800000000000000 8 7 26894000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_8_8578 : Contact.JointCertificate 132102 16 7 46000000000000000 8 7 60046000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_7_10601 : Contact.JointCertificate 132102 17 7 46000000000000000 7 7 74207000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_7_7947 : Contact.JointCertificate 132102 17 8 74500000000000000 7 6 47682000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_6_8059 : Contact.JointCertificate 132102 18 7 74500000000000000 6 7 56413000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_46000_7_6_14505 : Contact.JointCertificate 132102 18 7 46000000000000000 6 7 101535000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_6_8379 : Contact.JointCertificate 132102 18 8 74500000000000000 6 6 50274000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_19_46000_7_5_9098 : Contact.JointCertificate 132102 19 7 46000000000000000 5 7 63686000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_5_8226 : Contact.JointCertificate 132102 19 8 74500000000000000 5 6 49356000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_21_74500_6_3_15708 : Contact.JointCertificate 132102 21 8 74500000000000000 3 6 94248000000000000 :=
  walked phaseG193_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG0

section UnitScripG16
noncomputable section
namespace Pine71.Biv
def phaseG150 : List Step := [
  ⟨1831,696,1567,13,2867333,446778338687⟩,
  ⟨1831,696,1584,13,3092267,458795567343⟩,
  ⟨1768,725,1541,13,3148501,463105607976⟩,
  ⟨1768,725,1546,13,3204734,466818544582⟩,
  ⟨1768,725,1553,13,3317201,472054719558⟩,
  ⟨1768,725,1559,13,3373435,476566914073⟩,
  ⟨1768,725,1563,13,3429668,479586817123⟩,
  ⟨1768,725,1566,13,3457785,481857904231⟩,
  ⟨1768,725,1568,13,3485902,483374888464⟩,
  ⟨1748,734,1555,13,3514019,484825049681⟩,
  ⟨1746,681,1535,12,3542135,419108285296⟩,
  ⟨1725,690,1521,12,3570252,420349263383⟩,
  ⟨1725,690,1523,12,3598369,421708838792⟩,
  ⟨1725,690,1525,12,3626486,423070553745⟩,
  ⟨1725,690,1527,12,3654602,424434404530⟩,
  ⟨1725,690,1529,12,3682719,425800387403⟩,
  ⟨1725,690,1531,12,3710836,427168498588⟩,
  ⟨1725,690,1533,12,3738953,428538734277⟩,
  ⟨1725,690,1535,12,3767069,429911090630⟩,
  ⟨1725,690,1537,12,3795186,431285563775⟩,
  ⟨1725,690,1539,12,3823303,432662149808⟩,
  ⟨1706,699,1526,12,3851420,434557305396⟩,
  ⟨1706,699,1528,12,3879536,435958004181⟩,
  ⟨1706,699,1530,12,3907653,437360849259⟩,
  ⟨1706,699,1532,12,3935770,438765836338⟩,
  ⟨1706,699,1534,12,3963887,440172961091⟩,
  ⟨1706,699,1536,12,3992003,441582219158⟩,
  ⟨1706,699,1539,12,4020120,443700096591⟩,
  ⟨1706,699,1541,12,4048237,445114668642⟩,
  ⟨1768,725,1587,12,4104470,514778274330⟩,
  ⟨1768,725,1593,12,4216937,519559073238⟩,
  ⟨1768,725,1601,12,4329404,525965495635⟩,
  ⟨1768,725,1609,12,4441870,532418361764⟩,
  ⟨1709,752,1577,12,4666804,544996487045⟩,
  ⟨1709,752,1593,12,4891738,558634848899⟩,
  ⟨1709,752,1609,12,5116672,572418573777⟩,
  ⟨1709,752,1590,11,5341605,581167881505⟩,
  ⟨1654,777,1571,11,5791473,603263324560⟩,
  ⟨1709,752,1642,11,6241340,628637943811⟩]
theorem phaseG150_ok : walk 132102 20 15 2642040 phaseG150 = true := by decide +kernel
theorem owed9_4_15425_6_16_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 16 6 16842000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_15_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 15 6 17346000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_14_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 14 6 16842000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_5_14_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 14 5 12250000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_13_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 13 6 16842000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_5_13_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 13 5 11570000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_12_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 12 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_11_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 11 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_16625_6_10_2534 : Contact.JointCertificate 132102 10 9 16625000000000000 10 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_16825_6_9_2534 : Contact.JointCertificate 132102 11 9 16825000000000000 9 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_17025_6_8_2635 : Contact.JointCertificate 132102 12 9 17025000000000000 8 6 15810000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_17225_6_7_2635 : Contact.JointCertificate 132102 13 9 17225000000000000 7 6 15810000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)

def phaseG136 : List Step := [
  ⟨1808,741,1559,14,2732326,483769728664⟩,
  ⟨1808,741,1568,14,2843349,490709076149⟩,
  ⟨1869,710,1597,13,2898861,486231549412⟩,
  ⟨1869,710,1601,13,2954372,489235092567⟩,
  ⟨1869,710,1608,13,3065395,494513864794⟩,
  ⟨1869,710,1617,13,3176418,501342894327⟩,
  ⟨1869,710,1623,13,3231930,505921729295⟩,
  ⟨1869,710,1626,13,3259686,508218959965⟩,
  ⟨1848,721,1612,13,3287441,512342057740⟩,
  ⟨1848,721,1614,13,3315197,513906028279⟩,
  ⟨1808,741,1586,13,3342953,518799919216⟩,
  ⟨1808,741,1589,13,3398464,521220893087⟩,
  ⟨1808,741,1595,13,3509487,526079375526⟩,
  ⟨1808,741,1604,13,3620510,533408224111⟩,
  ⟨1808,741,1613,13,3731533,540786074955⟩,
  ⟨1808,741,1619,13,3787045,545731667122⟩,
  ⟨1808,741,1623,13,3842556,549046888443⟩,
  ⟨1751,770,1586,13,3953579,558808564244⟩,
  ⟨1751,770,1595,13,4064602,566634709311⟩,
  ⟨1751,770,1604,13,4175625,574510813493⟩,
  ⟨1751,770,1612,13,4286648,581553303365⟩,
  ⟨1697,798,1580,13,4397671,593317681621⟩,
  ⟨1808,741,1642,12,4508694,584974901391⟩,
  ⟨1751,770,1611,12,4730740,602981879380⟩,
  ⟨1751,770,1627,12,4952786,617742934886⟩,
  ⟨1751,770,1643,12,5174832,632710903094⟩,
  ⟨1697,798,1626,12,5618924,662486158021⟩,
  ⟨1751,770,1660,11,6063016,679038992807⟩]
theorem phaseG136_ok : walk 132102 19 15 2509938 phaseG136 = true := by decide +kernel
theorem owed9_4_15425_6_15_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 15 6 16842000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_14_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 14 6 17346000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_5_14_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 14 5 11570000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_13_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 13 6 16842000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_12_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 12 6 16842000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_11_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 11 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_10_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 10 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_16625_6_9_2534 : Contact.JointCertificate 132102 10 9 16625000000000000 9 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_16825_6_8_2534 : Contact.JointCertificate 132102 11 9 16825000000000000 8 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_17025_6_7_2635 : Contact.JointCertificate 132102 12 9 17025000000000000 7 6 15810000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_12510_9_3_2643 : Contact.JointCertificate 132102 16 6 12510000000000000 3 9 23787000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)

def phaseG68 : List Step := [
  ⟨1444,549,1186,10,2149289,163306629988⟩,
  ⟨1444,549,1212,10,2581019,172303445242⟩,
  ⟨1396,572,1189,10,2796884,177098255243⟩,
  ⟨1396,572,1202,10,3012749,181921389740⟩,
  ⟨1396,572,1212,10,3120682,185674820248⟩,
  ⟨1396,572,1218,10,3228614,187944726230⟩,
  ⟨1396,572,1222,10,3255597,189465362800⟩,
  ⟨1396,572,1222,10,3269089,189465362800⟩,
  ⟨1352,595,1190,10,3282580,190910277556⟩,
  ⟨1352,595,1192,10,3309563,191701172682⟩,
  ⟨1352,595,1193,10,3336546,192097197315⟩,
  ⟨1352,595,1196,10,3390512,193287571736⟩,
  ⟨1352,595,1199,10,3444478,194483115115⟩,
  ⟨1352,595,1201,10,3471462,195283682246⟩,
  ⟨1444,549,1248,9,3498445,191699798011⟩,
  ⟨1444,549,1250,9,3552411,192452694173⟩,
  ⟨1444,549,1254,9,3660343,193962782191⟩,
  ⟨1444,549,1260,9,3768276,196244337634⟩,
  ⟨1396,572,1229,9,3876208,199966723243⟩,
  ⟨1396,572,1238,9,4092073,203581842871⟩,
  ⟨1396,572,1250,9,4307937,208454231881⟩,
  ⟨1396,572,1262,9,4523802,213378767962⟩,
  ⟨1352,595,1240,9,4739667,220802448181⟩,
  ⟨1310,616,1226,9,5171396,229803954638⟩]
theorem phaseG68_ok : walk 132102 13 16 1717326 phaseG68 = true := by decide +kernel
theorem owed10_4_17050_6_9_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 9 6 13884000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed11_4_18675_5_9_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 9 5 5605000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_8_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 8 6 13884000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_8_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 8 5 5605000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_6_7_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 7 6 14700000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_5_7_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 7 5 5605000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_6_6_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 6 6 13884000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_18050_6_4_2164 : Contact.JointCertificate 132102 9 10 18050000000000000 4 6 12984000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)

def phaseG16 : List Step := [
  ⟨1835,752,1504,15,1718993,466075398541⟩,
  ⟨1895,720,1568,14,2116070,487420739633⟩,
  ⟨1835,752,1540,14,2314608,502843936867⟩,
  ⟨1835,752,1556,14,2513146,515889141315⟩,
  ⟨1895,720,1599,13,2711685,521656270361⟩,
  ⟨1835,752,1568,13,2910223,538646479912⟩,
  ⟨1835,752,1583,13,3108761,551459192823⟩,
  ⟨1835,752,1599,13,3307299,565283422817⟩,
  ⟨1835,752,1614,13,3505838,578387970747⟩,
  ⟨1835,752,1630,13,3704376,592538323211⟩,
  ⟨1835,752,1618,12,3902914,600685545385⟩,
  ⟨1835,752,1632,12,4101452,613477358958⟩]
theorem phaseG16_ok : walk 132102 7 16 924714 phaseG16 = true := by decide +kernel
theorem owed7_4_12175_9_3_3443 : Contact.JointCertificate 132102 4 7 12175000000000000 3 9 30987000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_46000_9_3_7263 : Contact.JointCertificate 132102 4 7 46000000000000000 3 9 65367000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_8_3_10858 : Contact.JointCertificate 132102 4 8 46000000000000000 3 8 86864000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_7_3_3370 : Contact.JointCertificate 132102 4 9 63500000000000000 3 7 23590000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_6_3_1863 : Contact.JointCertificate 132102 4 10 83500000000000000 3 6 11178000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_17050_6_3_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 3 6 13884000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_6_2_1753 : Contact.JointCertificate 132102 5 10 83500000000000000 2 6 10518000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)

def phaseG50 : List Step := [
  ⟨1178,448,981,8,2338258,78169651490⟩,
  ⟨1142,468,962,8,2559493,80376225687⟩,
  ⟨1142,468,973,8,2780727,82668455968⟩,
  ⟨1142,468,977,8,2808382,83509869859⟩,
  ⟨1217,426,1015,7,2836036,80239707697⟩,
  ⟨1217,426,1016,7,2863691,80433417847⟩,
  ⟨1217,426,1017,7,2891345,80627365401⟩,
  ⟨1217,426,1018,7,2919000,80821550065⟩,
  ⟨1217,426,1019,7,2946654,81015971567⟩,
  ⟨1178,448,991,7,3001962,83187596176⟩,
  ⟨1178,448,996,7,3223196,84224341544⟩,
  ⟨1178,448,1006,7,3444431,86316990960⟩,
  ⟨1178,448,1015,7,3665665,88221945124⟩,
  ⟨1142,468,996,7,3886900,91594219653⟩,
  ⟨1142,468,1006,7,4108134,93869327046⟩,
  ⟨1142,468,1016,7,4329369,96170180233⟩,
  ⟨1142,468,1026,7,4550603,98500417647⟩,
  ⟨1107,487,1008,7,4771838,101881983353⟩,
  ⟨1107,487,1018,7,4993072,104368703313⟩]
theorem phaseG50_ok : walk 132102 11 17 1453122 phaseG50 = true := by decide +kernel
theorem owed12_4_20300_5_7_1121 : Contact.JointCertificate 132102 4 12 20300000000000000 7 5 5605000000000000 :=
  walked phaseG50_ok (by decide +kernel) (by decide +kernel)
theorem owed11_9_19675_6_2_1121 : Contact.JointCertificate 132102 9 11 19675000000000000 2 6 6726000000000000 :=
  walked phaseG50_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG16

section UnitLarchNotesG0
noncomputable section
namespace Pine71.Biv
def larchCellG123 : List Step := [
  ⟨12551,4769,10887,100,2794186,952884086395362⟩,
  ⟨12161,4986,10667,101,2898193,981056082079498⟩,
  ⟨12161,4986,10726,101,3002199,994501485141906⟩,
  ⟨12161,4986,10722,99,3054203,1001378371828444⟩,
  ⟨12161,4986,10751,99,3106206,1008082332736788⟩,
  ⟨12161,4986,10780,99,3158209,1014808293492227⟩,
  ⟨12161,4986,10790,98,3210212,1021323127340449⟩,
  ⟨12161,4986,10819,98,3262216,1028092103555106⟩,
  ⟨12161,4986,10847,98,3314219,1034648322535459⟩,
  ⟨12161,4986,10876,98,3366222,1041460007272650⟩,
  ⟨12161,4986,10884,97,3418225,1047834331968404⟩,
  ⟨12161,4986,10892,96,3470229,1054344446384533⟩,
  ⟨12161,4986,10920,96,3522232,1061025112343059⟩,
  ⟨12161,4986,10927,95,3574235,1067486229359334⟩,
  ⟨12161,4986,10955,95,3626238,1074226543605299⟩,
  ⟨12161,4986,10983,95,3678242,1080991046099167⟩,
  ⟨12161,4986,11011,95,3730245,1087775533901938⟩,
  ⟨12161,4986,11017,94,3782248,1094336566479240⟩,
  ⟨12161,4986,11044,94,3834251,1100916025996622⟩,
  ⟨11794,5189,10864,96,3938258,1132005317757566⟩,
  ⟨11794,5189,10896,95,4042264,1145888731982678⟩,
  ⟨11794,5189,10903,93,4146271,1159563528185853⟩,
  ⟨11794,5189,10958,93,4250277,1173991477293118⟩,
  ⟨11794,5189,10987,92,4354284,1187968577894166⟩,
  ⟨11794,5189,11041,92,4458290,1202311149711889⟩,
  ⟨11230,5503,10742,93,4666303,1255116787414261⟩,
  ⟨11449,5381,10957,91,4874316,1275385266229968⟩,
  ⟨11449,5381,10974,88,5082329,1303971760626939⟩,
  ⟨11794,5189,11273,86,5290342,1310482375660752⟩,
  ⟨10718,5788,10685,87,5706368,1421064305167513⟩]
theorem larchCellG123_ok : walk 132102 18 14 2377836 larchCellG123 = true := by decide +kernel
theorem owed5_15_132000_9_3_8277 : Contact.JointCertificate 132102 15 5 132000000000000000 3 9 74493000000000000 :=
  walked larchCellG123_ok (by decide +kernel) (by decide +kernel)

def larchCellG125 : List Step := [
  ⟨11583,4749,10162,97,2856188,805287466787155⟩,
  ⟨11583,4749,10197,96,2963083,815324957984532⟩,
  ⟨11583,4749,10233,95,3069977,825814303360319⟩,
  ⟨11583,4749,10245,94,3123425,831684238540531⟩,
  ⟨11583,4749,10274,94,3176872,837509074661543⟩,
  ⟨11583,4749,10282,93,3230319,842748495686303⟩,
  ⟨11583,4749,10310,93,3283766,848417723012911⟩,
  ⟨11583,4749,10338,93,3337213,854114451936069⟩,
  ⟨11583,4749,10346,92,3390660,859625421759110⟩,
  ⟨11583,4749,10374,92,3444107,865358791991539⟩,
  ⟨11583,4749,10401,92,3497554,870904977666284⟩,
  ⟨11583,4749,10408,91,3551002,876445020291727⟩,
  ⟨11583,4749,10435,91,3604449,882043645469317⟩,
  ⟨11583,4749,10441,90,3657896,887555251665509⟩,
  ⟨11583,4749,10468,90,3711343,893207230998210⟩,
  ⟨11583,4749,10473,89,3764790,898694791370432⟩,
  ⟨11583,4749,10500,89,3818237,904401011420947⟩,
  ⟨11583,4749,10526,89,3871684,909911994586492⟩,
  ⟨11583,4749,10530,88,3925131,915438717404797⟩,
  ⟨11211,4933,10346,90,4032026,934744076357168⟩,
  ⟨11211,4933,10376,89,4138920,946520574575901⟩,
  ⟨11211,4933,10404,88,4245814,958094514707909⟩,
  ⟨11211,4933,10431,87,4352708,969693544041817⟩,
  ⟨11211,4933,10484,87,4459603,981837715700750⟩,
  ⟨11211,4933,10510,86,4566497,993591382305077⟩,
  ⟨10862,5105,10340,86,4780285,1022067521391262⟩,
  ⟨10862,5105,10415,85,4994074,1046936256685941⟩,
  ⟨10862,5105,10456,83,5207862,1071075940651402⟩,
  ⟨9572,5743,9646,82,5635439,1114597800320700⟩,
  ⟨10127,5469,10183,80,6063016,1176469086985251⟩]
theorem larchCellG125_ok : walk 132102 20 14 2642040 larchCellG125 = true := by decide +kernel
theorem owed5_15_132000_9_5_8299 : Contact.JointCertificate 132102 15 5 132000000000000000 5 9 74691000000000000 :=
  walked larchCellG125_ok (by decide +kernel) (by decide +kernel)

def larchCellG129 : List Step := [
  ⟨10603,4347,9498,85,3396219,605449400138895⟩,
  ⟨10603,4347,9500,84,3452554,608758533747757⟩,
  ⟨10603,4347,9527,84,3508889,613026406219041⟩,
  ⟨10603,4347,9530,83,3565224,616656175059261⟩,
  ⟨10603,4347,9546,83,3593392,619207169737797⟩,
  ⟨10603,4347,9559,83,3621559,621283689993800⟩,
  ⟨10603,4347,9550,82,3649727,623141585947535⟩,
  ⟨10603,4347,9563,82,3677894,625231123344424⟩,
  ⟨10603,4347,9577,82,3706062,627485228796422⟩,
  ⟨10603,4347,9590,82,3734229,629581882124740⟩,
  ⟨10603,4347,9603,82,3762397,631681954214159⟩,
  ⟨10603,4347,9616,82,3790564,633785440182743⟩,
  ⟨10603,4347,9606,81,3818732,635645333035016⟩,
  ⟨10603,4347,9619,81,3846899,637762222547989⟩,
  ⟨10227,4500,9384,82,3903234,638641166622290⟩,
  ⟨10227,4500,9410,82,3959569,643009623179924⟩,
  ⟨10227,4500,9412,81,4015904,647146270973008⟩,
  ⟨10227,4500,9438,81,4072238,651559836321819⟩,
  ⟨10227,4500,9483,81,4184908,659231935110247⟩,
  ⟨10227,4500,9509,80,4297578,667730310889454⟩,
  ⟨10227,4500,9533,79,4410248,676098423118495⟩,
  ⟨10227,4500,9557,78,4522917,684688192899246⟩,
  ⟨10227,4500,9606,78,4635587,693348542052872⟩,
  ⟨10227,4500,9628,77,4748257,701902661890740⟩,
  ⟨9877,4642,9454,77,4973596,714297141317232⟩,
  ⟨9877,4642,9521,76,5198936,731995957581559⟩,
  ⟨9877,4642,9554,74,5424275,749356109954820⟩,
  ⟨9145,4938,9146,73,5874954,767570552715352⟩,
  ⟨9656,4731,9597,70,6325633,813511607665242⟩,
  ⟨9656,4731,9696,68,6776312,849181681182455⟩]
theorem larchCellG129_ok : walk 132102 24 14 3170448 larchCellG129 = true := by decide +kernel
theorem owed5_15_132000_9_9_8358 : Contact.JointCertificate 132102 15 5 132000000000000000 9 9 75222000000000000 :=
  walked larchCellG129_ok (by decide +kernel) (by decide +kernel)

def larchCellG124 : List Step := [
  ⟨11876,4869,10466,100,2932081,897973234690607⟩,
  ⟨11876,4869,10484,98,3037532,908701977698036⟩,
  ⟨11876,4869,10522,97,3142982,920518506387513⟩,
  ⟨11876,4869,10555,97,3195708,927644775502032⟩,
  ⟨11876,4869,10564,96,3248433,933509234547457⟩,
  ⟨11876,4869,10573,95,3301158,939502310318936⟩,
  ⟨11876,4869,10601,95,3353883,945645221748682⟩,
  ⟨11876,4869,10609,94,3406609,951592326243164⟩,
  ⟨11876,4869,10637,94,3459334,957794217190717⟩,
  ⟨11876,4869,10665,94,3512059,964015521654217⟩,
  ⟨11876,4869,10671,93,3564784,969809766963701⟩,
  ⟨11876,4869,10699,93,3617510,976068306256532⟩,
  ⟨11876,4869,10727,93,3670235,982346043720600⟩,
  ⟨11876,4869,10755,93,3722960,988642903559765⟩,
  ⟨11876,4869,10760,92,3775685,994522013682361⟩,
  ⟨11876,4869,10787,92,3828411,1000650563168274⟩,
  ⟨11876,4869,10792,91,3881136,1006721823738236⟩,
  ⟨11506,5063,10585,92,3986586,1031152754568496⟩,
  ⟨11506,5063,10640,92,4092036,1044388566114316⟩,
  ⟨11506,5063,10670,91,4197486,1057214693222707⟩,
  ⟨11506,5063,10724,91,4302937,1070378432866194⟩,
  ⟨11506,5063,10726,89,4408387,1082826131852315⟩,
  ⟨11506,5063,10780,89,4513838,1096230952293329⟩,
  ⟨11506,5063,10805,88,4619288,1108830733723865⟩,
  ⟨11158,5244,10637,88,4830189,1144452002211014⟩,
  ⟨11158,5244,10712,87,5041089,1171555085961758⟩,
  ⟨11158,5244,10785,86,5251990,1198771296679712⟩,
  ⟨11506,5063,11050,83,5462891,1208373166951953⟩,
  ⟨10424,5629,10456,84,5884692,1296466928347431⟩]
theorem larchCellG124_ok : walk 132102 19 14 2509938 larchCellG124 = true := by decide +kernel
theorem owed5_15_132000_9_4_8296 : Contact.JointCertificate 132102 15 5 132000000000000000 4 9 74664000000000000 :=
  walked larchCellG124_ok (by decide +kernel) (by decide +kernel)

def larchCellG126 : List Step := [
  ⟨11328,4644,9995,94,2991196,749555728166251⟩,
  ⟨11328,4644,10029,93,3099534,758998278581135⟩,
  ⟨11328,4644,10063,92,3207872,768630254033792⟩,
  ⟨11328,4644,10074,91,3262042,774108988676675⟩,
  ⟨11328,4644,10102,91,3316211,779417171184177⟩,
  ⟨11328,4644,10130,91,3370380,784755147534376⟩,
  ⟨11328,4644,10136,90,3424549,789540009537793⟩,
  ⟨11328,4644,10164,90,3478718,794916011538568⟩,
  ⟨11328,4644,10170,89,3532887,799878420798428⟩,
  ⟨11328,4644,10197,89,3587056,805111684083077⟩,
  ⟨11328,4644,10202,88,3641225,810052042688480⟩,
  ⟨11328,4644,10229,88,3695395,815335137712826⟩,
  ⟨11328,4644,10234,87,3749564,820454789115839⟩,
  ⟨11328,4644,10261,87,3803733,825789177511224⟩,
  ⟨11328,4644,10287,87,3857902,830941529815942⟩,
  ⟨11328,4644,10314,87,3912071,836308121024749⟩,
  ⟨11328,4644,10317,86,3966240,841291733413156⟩,
  ⟨10953,4819,10131,88,4074578,855932074735598⟩,
  ⟨10953,4819,10160,87,4182916,866724362038724⟩,
  ⟨10953,4819,10188,86,4291254,877544930715373⟩,
  ⟨10953,4819,10214,85,4399592,888185657610874⟩,
  ⟨10953,4819,10240,84,4507930,899114445535032⟩,
  ⟨10953,4819,10291,84,4616269,910117935241219⟩,
  ⟨10953,4819,10315,83,4724607,920998533873941⟩,
  ⟨10603,4983,10143,83,4941283,944973060664251⟩,
  ⟨10603,4983,10183,81,5157959,967049578173569⟩,
  ⟨10953,4819,10511,80,5374635,983393304831436⟩,
  ⟨9867,5328,9845,79,5807988,1031845553833104⟩,
  ⟨9867,5328,9929,76,6241340,1079041479103972⟩]
theorem larchCellG126_ok : walk 132102 21 14 2774142 larchCellG126 = true := by decide +kernel
theorem owed5_15_132000_9_6_8319 : Contact.JointCertificate 132102 15 5 132000000000000000 6 9 74871000000000000 :=
  walked larchCellG126_ok (by decide +kernel) (by decide +kernel)

def larchCellG127 : List Step := [
  ⟨11079,4542,9802,90,3126204,696180846036591⟩,
  ⟨11079,4542,9861,90,3235986,706581300657590⟩,
  ⟨11079,4542,9869,89,3290877,711189131046398⟩,
  ⟨11079,4542,9896,89,3345768,715990043994175⟩,
  ⟨11079,4542,9902,88,3400659,720455974964647⟩,
  ⟨11079,4542,9930,88,3455550,725481546854580⟩,
  ⟨11079,4542,9935,87,3510441,729928391116448⟩,
  ⟨11079,4542,9962,87,3565332,734820521537741⟩,
  ⟨11079,4542,9989,87,3620223,739728623660402⟩,
  ⟨11079,4542,9994,86,3675114,744372785722522⟩,
  ⟨11079,4542,10020,86,3730005,749144196457982⟩,
  ⟨11079,4542,10024,85,3784896,753778285581365⟩,
  ⟨11079,4542,10051,85,3839787,758780859073099⟩,
  ⟨11079,4542,10077,85,3894678,763613088509338⟩,
  ⟨11079,4542,10080,84,3949569,768274029213957⟩,
  ⟨11079,4542,10106,84,4004460,773152583814417⟩,
  ⟨10703,4709,9895,85,4114242,783869409569110⟩,
  ⟨10703,4709,9923,84,4224024,793898521678748⟩,
  ⟨10703,4709,9949,83,4333806,803769030813548⟩,
  ⟨10703,4709,10001,83,4443588,814139273540260⟩,
  ⟨10703,4709,10025,82,4553370,823966060217902⟩,
  ⟨10703,4709,10048,81,4663152,833879718452060⟩,
  ⟨10353,4866,9905,82,4882716,853953570437726⟩,
  ⟨10353,4866,9946,80,5102280,874333398927900⟩,
  ⟨10353,4866,9982,78,5321844,894664392781643⟩,
  ⟨10703,4709,10307,77,5541408,911804261785604⟩,
  ⟨9617,5193,9636,76,5980536,948529006690454⟩,
  ⟨10131,4964,10092,73,6419664,995016556360941⟩]
theorem larchCellG127_ok : walk 132102 22 14 2906244 larchCellG127 = true := by decide +kernel
theorem owed5_15_132000_9_7_8335 : Contact.JointCertificate 132102 15 5 132000000000000000 7 9 75015000000000000 :=
  walked larchCellG127_ok (by decide +kernel) (by decide +kernel)

def larchCellG128 : List Step := [
  ⟨10842,4445,9666,88,3261211,650944609845292⟩,
  ⟨10842,4445,9695,87,3372437,658789616632810⟩,
  ⟨10842,4445,9702,86,3428050,663158654147782⟩,
  ⟨10842,4445,9730,86,3483663,667879853340478⟩,
  ⟨10842,4445,9734,85,3539276,671906684711736⟩,
  ⟨10842,4445,9761,85,3594889,676502354696272⟩,
  ⟨10842,4445,9788,85,3650502,681113418806690⟩,
  ⟨10842,4445,9792,84,3706115,685329678915772⟩,
  ⟨10842,4445,9818,84,3761728,689812174365516⟩,
  ⟨10842,4445,9821,83,3817341,694023564915278⟩,
  ⟨10842,4445,9848,83,3872954,698723095680632⟩,
  ⟨10842,4445,9874,83,3928567,703262955559493⟩,
  ⟨10842,4445,9876,82,3984180,707503652086666⟩,
  ⟨10842,4445,9902,82,4039793,712086914761826⟩,
  ⟨10465,4605,9690,83,4151019,719868382269748⟩,
  ⟨10465,4605,9717,82,4262245,729113425298147⟩,
  ⟨10465,4605,9742,81,4373471,738214196284275⟩,
  ⟨10465,4605,9793,81,4484697,747750760783141⟩,
  ⟨10465,4605,9817,80,4595923,756992268369418⟩,
  ⟨9893,4848,9480,80,4818374,769541530046837⟩,
  ⟨10114,4754,9715,79,5040826,791511693628602⟩,
  ⟨10114,4754,9752,77,5263278,810322105540442⟩,
  ⟨8831,5299,8909,75,5708181,815262581708910⟩,
  ⟨9380,5065,9430,73,6153085,873858827629740⟩,
  ⟨9893,4848,9916,71,6597988,920990841174791⟩]
theorem larchCellG128_ok : walk 132102 23 14 3038346 larchCellG128 = true := by decide +kernel
theorem owed5_15_132000_9_8_8351 : Contact.JointCertificate 132102 15 5 132000000000000000 8 9 75159000000000000 :=
  walked larchCellG128_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitLarchNotesG0
end
