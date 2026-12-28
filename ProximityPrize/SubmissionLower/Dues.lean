import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false

section AgMerge_BevelTangent
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

theorem Precision.times (h : Precision α β H i) (g : Precision α β G j) :
    Precision α β (H*G) (i+j) := by
  constructor
  · rw [map_mul,pow_add]
    exact mul_dvd_mul h.divides g.divides
  · rw [h.cancel,show i+j+1-i=j+1 by omega]
    exact g.next

theorem Meter.pick_exact {μ : I → ℕ} {δ : ℕ}
    (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : ∀ i, μ i ≤ H.totalDegree+Raw.index H)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    ∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬H ∣ F ∧ congruent (grid ρ) (word ρ fam) (fun i => m-e*μ i) H F := by
  apply quotient_pick (δ:=δ) (r₀:=fun i => m-e*μ i)
  · intro i
    obtain ⟨t,ht,hb⟩ := hm.high
    have hh := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      hm.size hm.width (hμ i) hb (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d (limitAt d (altitude d H) m e)) phys_le
    have hl := hm.localFee (μ i) (hu i)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    exact Nat.le_of_add_le_add_right (hh.trans hl)
  · rw [IRSProfile.card_index]
    exact hg

theorem component_forced (h : Rich fam jets R H n) (g : Setup fam jets)
    (hc : IsRelPrime H G) (hb : F ∈ box k a w w)
    (hs : Below H.totalDegree (Raw.index H)
      (a+G.totalDegree+H.totalDegree) (w+Raw.index G+Raw.index H) n)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) (H*G) = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G)) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) : H ∣ F := by
  by_contra hn
  have hg : G ∈ box k G.totalDegree (Raw.index G) (Raw.index G) :=
    full_box.mpr ⟨le_rfl,le_rfl⟩
  have hn' : ¬ H ∣ F*G := fun hd => hn (hc.dvd_of_dvd_mul_right hd)
  refine hs.sound.not_ge (regular_section h g (mul_box hb hg) hn' ?_).le
  intro z h1 h2 h3
  rw [map_mul,mul_eq_zero]
  by_cases h4 : eval (state ((fam.g z).map ρ)) G = 0
  · exact Or.inr h4
  left
  apply hz _ h1
  · rw [map_mul,h2,zero_mul]
  · rw [pderiv_mul,map_add,map_mul,map_mul,h2,zero_mul]
    simpa using mul_ne_zero h3 h4

structure JointCertificate (d b u n c v p : ℕ) : Prop where
  left : Below b u (229+b) (98+u) n
  right : Below c v (229+c) (98+v) p
  supply : ∀ L : ℕ,d*(b+c) ≤ L → L ≤ (b+c+(u+v))*178353 →
    ∃ a w m e δ,Meter (b+c) (u+v) a w m e δ ∧ Gain d L (b+c) (u+v) a w m e δ ∧
      Below b u (a+c+b) (w+v+u) n ∧ Below c v (a+b+c) (w+u+v) p

theorem joint_reject (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (hs : JointCertificate d H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p)
    (hd : d ≤ 132040) (hf : Fits fam d) : False := by
  by_cases ht : (H.totalDegree+Raw.index H)*178353 ≤ altitude d H
  · exact hs.left.sound.not_ge (tall_cost h src ht hd hf).le
  by_cases hv : (G.totalDegree+Raw.index G)*178353 ≤ altitude d G
  · exact hs.right.sound.not_ge (tall_cost g src hv hd hf).le
  have h0 := h.prime.ne_zero
  have g0 := g.prime.ne_zero
  have hdg := totalDegree_mul_of_isDomain h0 g0
  have hix := index_mul h0 g0
  have he := altitude_mul h0 g0 d
  have hge := altitude_degree d (mul_ne_zero h0 g0)
  rw [hdg] at hge
  obtain ⟨a,w,m,e,δ,hm,hg,hs₁,hs₂⟩ := hs.supply _ hge (by omega)
  rw [←hdg,←hix] at hm hg
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  choose ν₀ hν using fun i => precision_exists g.toAtom (grid ρ i) (word ρ fam i)
  have hu (i : I) : μ i+ν₀ i ≤ (H*G).totalDegree+Raw.index (H*G) := by
    have := contact_bound h.toAtom (hμ i).divides
    have := contact_bound g.toAtom (hν i).divides
    omega
  obtain ⟨F,hF,hn,hr⟩ := hm.pick_exact (μ:=fun i => μ i+ν₀ i)
    (fun i => (hμ i).times (hν i)) hu hg
  have h0' : F ≠ 0 := fun he => hn (he ▸ dvd_zero (H*G))
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0'
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  have hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) (H*G) = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G)) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0 := by
    intro z hz h₁ h₂
    obtain ⟨s,hs,ht⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hf z hz))
      ht hs (fun i => (hμ i).times (hν i)) hr h₁ h₂ hh
  have hc' : IsRelPrime H G := by
    apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
    exact fun he => (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ he)
  obtain ⟨q⟩ := src.table
  have ha := component_forced h q.toSetup hc' hb hs₁ hz
  have ht := component_forced g q.toSetup hc'.symm hb hs₂ (by rw [mul_comm G];exact hz)
  exact hn (hc'.mul_dvd ha ht)
end Aster71.Contact
end
end AgMerge_BevelTangent

section AgMerge_Grid08
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_15 : Contact.GridCertificate 132040 15 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨7597,5066,8264,208,2243121,193025370598646⟩,
    ⟨602,452,665,15,2685184,10997203589⟩,
    ⟨602,453,671,13,3210354,12566136398⟩]) (by decide +kernel)
theorem box3_27 : Contact.GridCertificate 132040 27 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨602,453,685,9,5115232,18248392697⟩,
    ⟨602,453,682,8,5350590,19789939429⟩]) (by decide +kernel)
theorem box3_39 : Contact.GridCertificate 132040 39 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1142,859,1310,12,7490826,333392075704⟩]) (by decide +kernel)
theorem box4_24 : Contact.GridCertificate 132040 24 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨3932,2957,4510,69,4204188,31367254491589⟩,
    ⟨602,453,650,8,4993884,18001031618⟩]) (by decide +kernel)
theorem box4_34 : Contact.GridCertificate 132040 34 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨707,532,791,8,6527696,43435494023⟩,
    ⟨707,532,787,7,6777414,47620564679⟩]) (by decide +kernel)
theorem box5_22 : Contact.GridCertificate 132040 22 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨1237,814,1336,22,3470645,200675487160⟩,
    ⟨602,453,654,9,4398086,17170204357⟩,
    ⟨602,453,654,8,4815531,18722540229⟩]) (by decide +kernel)
theorem box5_25 : Contact.GridCertificate 132040 25 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨766,504,849,12,4353401,34365323208⟩,
    ⟨766,504,848,10,5350590,39087800036⟩]) (by decide +kernel)
theorem box5_35 : Contact.GridCertificate 132040 35 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨808,532,904,9,6560828,56980487225⟩,
    ⟨808,532,898,8,7134120,61336801524⟩]) (by decide +kernel)
theorem box6_31 : Contact.GridCertificate 132040 31 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨808,532,898,10,5634511,53175710553⟩,
    ⟨808,532,875,8,6599061,58721349860⟩]) (by decide +kernel)
theorem box7_32 : Contact.GridCertificate 132040 32 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨766,504,840,9,5648920,44406617439⟩,
    ⟨766,504,818,7,6955767,49699993924⟩]) (by decide +kernel)
theorem box8_29 : Contact.GridCertificate 132040 29 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[⟨929,531,959,11,4508702,62708254963⟩,
    ⟨871,591,950,10,5680390,81934502226⟩,
    ⟨688,453,716,6,6599061,31929004853⟩]) (by decide +kernel)
theorem box12_8 : Contact.GridCertificate 132040 8 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1360,504,1134,13,1684700,95601364612⟩,
    ⟨1359,506,1135,13,1712408,96475173084⟩,
    ⟨1436,531,1202,13,1937836,121227843361⟩,
    ⟨1434,531,1205,13,1988311,121972778506⟩,
    ⟨1359,504,1149,12,2136083,100865529111⟩,
    ⟨1358,503,1151,12,2167847,100924008489⟩,
    ⟨1480,558,1262,13,2291219,149889414369⟩,
    ⟨1477,559,1260,13,2295023,149806316050⟩,
    ⟨1479,558,1271,13,2412343,152526767741⟩,
    ⟨1477,559,1271,13,2430477,153042506962⟩,
    ⟨1314,531,1144,12,2544384,110020051668⟩,
    ⟨1312,531,1147,12,2607336,110727421659⟩,
    ⟨1313,532,1156,12,2714948,113285820077⟩,
    ⟨1312,531,1159,12,2753218,113595641602⟩,
    ⟨1411,591,1254,13,2875150,164524477079⟩,
    ⟨1411,591,1257,13,2915444,165491335276⟩,
    ⟨1411,591,1267,13,3040572,168732616111⟩,
    ⟨1411,591,1270,13,3075384,169710467395⟩,
    ⟨1083,477,983,10,3236470,65858500976⟩,
    ⟨1083,477,986,10,3286602,66352095638⟩,
    ⟨1206,532,1107,11,3502911,105281331258⟩,
    ⟨1270,656,1205,13,3567060,181774361126⟩]) (by decide +kernel)
theorem box12_11 : Contact.GridCertificate 132040 11 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1223,452,1018,11,1862512,62799976263⟩,
    ⟨1221,452,1021,11,1923795,63255719555⟩,
    ⟨1358,503,1145,12,2088807,99640961823⟩,
    ⟨1358,503,1148,12,2126707,100284478512⟩,
    ⟨1360,504,1158,12,2224971,102824682645⟩,
    ⟨1359,504,1160,12,2249192,103260095233⟩,
    ⟨1179,476,1017,11,2299128,68903340887⟩,
    ⟨1180,478,1021,11,2349069,70124484850⟩,
    ⟨1178,477,1022,11,2374579,70014895195⟩,
    ⟨1179,478,1024,11,2397412,70631261817⟩,
    ⟨1314,531,1140,12,2466485,109089818825⟩,
    ⟨1312,531,1142,12,2522552,109556880515⟩,
    ⟨1314,531,1150,12,2614687,111459829114⟩,
    ⟨1312,531,1151,12,2645436,111694494695⟩,
    ⟨1313,532,1157,12,2706009,113543489170⟩,
    ⟨1313,532,1160,12,2728462,114268213129⟩,
    ⟨1311,534,1160,12,2754760,115088223167⟩,
    ⟨1244,504,1096,11,2809240,92509862491⟩,
    ⟨1243,504,1099,11,2875660,93129810389⟩,
    ⟨1242,503,1100,11,2898779,92976937442⟩,
    ⟨1331,560,1187,12,2989935,133595505052⟩,
    ⟨1331,560,1190,12,3039059,134425223151⟩,
    ⟨1331,560,1199,12,3172651,136928455000⟩,
    ⟨1207,532,1098,11,3334333,103225272718⟩,
    ⟨1205,531,1101,11,3405013,103522378646⟩,
    ⟨1176,560,1091,11,3619493,112413801748⟩,
    ⟨1178,561,1109,11,3903398,117428588289⟩,
    ⟨1100,657,1067,11,4102119,145983782685⟩]) (by decide +kernel)
end Aster71.Biv
end
end AgMerge_Grid08

section AgMerge_Grid09
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_16 : Contact.GridCertificate 132040 16 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨7600,5074,8397,198,2484045,209729032107560⟩,
    ⟨635,478,728,15,3174082,15660293231⟩,
    ⟨635,478,693,12,3388707,16488038975⟩]) (by decide +kernel)
theorem box3_28 : Contact.GridCertificate 132040 28 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨635,478,717,9,5313745,23218410819⟩,
    ⟨635,478,715,8,5528943,25307569761⟩]) (by decide +kernel)
theorem box3_40 : Contact.GridCertificate 132040 40 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1204,906,1363,12,7669179,418131985719⟩]) (by decide +kernel)
theorem box4_25 : Contact.GridCertificate 132040 25 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨635,478,705,10,4438355,21080850360⟩,
    ⟨635,478,685,8,5172237,23287919949⟩]) (by decide +kernel)
theorem box4_35 : Contact.GridCertificate 132040 35 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨707,532,802,8,6752777,45038190464⟩,
    ⟨707,532,796,7,6955767,49040865007⟩]) (by decide +kernel)
theorem box5_26 : Contact.GridCertificate 132040 26 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨2062,1551,2339,33,4479793,2578218053107⟩,
    ⟨688,453,737,8,5528943,25588199687⟩]) (by decide +kernel)
theorem box5_36 : Contact.GridCertificate 132040 36 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨829,624,922,9,6607858,86483706925⟩,
    ⟨829,624,920,8,7312473,94117577784⟩]) (by decide +kernel)
theorem box6_23 : Contact.GridCertificate 132040 23 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨1585,906,1646,25,3401473,412393784877⟩,
    ⟨1583,905,1649,25,3432927,413275652584⟩,
    ⟨688,453,736,10,4237943,22342962168⟩,
    ⟨688,453,724,8,5172237,25144393214⟩]) (by decide +kernel)
theorem box6_32 : Contact.GridCertificate 132040 32 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨688,453,744,8,5631631,27196148919⟩,
    ⟨688,453,755,7,6777414,31072726416⟩]) (by decide +kernel)
theorem box7_33 : Contact.GridCertificate 132040 33 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨808,532,873,9,5788708,55209304104⟩,
    ⟨808,532,853,7,7134120,62554772071⟩]) (by decide +kernel)
theorem box8_30 : Contact.GridCertificate 132040 30 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[⟨963,560,1000,11,4832297,78174390637⟩,
    ⟨725,477,761,7,6263393,37466408694⟩,
    ⟨726,478,753,6,6777414,40978295758⟩]) (by decide +kernel)
theorem box12_9 : Contact.GridCertificate 132040 9 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1393,513,1157,13,1742340,103673893043⟩,
    ⟨1290,478,1075,12,1791758,77695820654⟩,
    ⟨1440,522,1209,13,1941138,119234456712⟩,
    ⟨1436,532,1211,13,2036809,123905086663⟩,
    ⟨1186,453,1009,11,2079326,61657702138⟩,
    ⟨1244,504,1068,12,2153104,84090692759⟩,
    ⟨1429,559,1223,13,2273547,139144343144⟩,
    ⟨1428,560,1227,13,2338539,140735654249⟩,
    ⟨1428,560,1237,13,2464276,143570429794⟩,
    ⟨1423,560,1241,13,2543491,144703807799⟩,
    ⟨1426,561,1248,13,2583266,147222055622⟩,
    ⟨1378,538,1199,12,2637262,126759896037⟩,
    ⟨1118,453,981,10,2708704,59336811358⟩,
    ⟨1118,453,982,10,2726645,59485134532⟩,
    ⟨1118,457,985,10,2775011,60961623963⟩,
    ⟨1244,504,1098,11,2859803,92916177838⟩,
    ⟨1232,509,1094,11,2944714,93851048285⟩,
    ⟨1244,504,1109,11,3024521,95211509337⟩,
    ⟨1252,518,1116,11,3068865,102042374541⟩,
    ⟨1085,478,983,10,3205725,66142619044⟩,
    ⟨1207,532,1101,11,3393658,103902400937⟩,
    ⟨1207,532,1103,11,3425156,104365737772⟩,
    ⟨1178,561,1095,11,3681338,113809638484⟩,
    ⟨1178,561,1097,11,3717009,114316744697⟩,
    ⟨1178,561,876,0,3745413,116877108704⟩]) (by decide +kernel)
theorem box12_10 : Contact.GridCertificate 132040 10 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1289,478,1083,12,1856273,79131564427⟩,
    ⟨1288,480,1084,12,1890024,79902310137⟩,
    ⟨1360,503,1143,12,2043551,99213037233⟩,
    ⟨1358,503,1146,12,2103099,99853426682⟩,
    ⟨1359,504,1156,12,2215242,102385779506⟩,
    ⟨1359,504,1160,12,2253277,103257424536⟩,
    ⟨1380,560,1194,13,2348939,131499761681⟩,
    ⟨1380,560,1197,13,2386685,132315061860⟩,
    ⟨1313,531,1139,12,2468186,108847593705⟩,
    ⟨1312,531,1142,12,2528381,109551353960⟩,
    ⟨1313,531,1150,12,2629075,111452972002⟩,
    ⟨1312,531,1152,12,2662968,111928330081⟩,
    ⟨1118,453,982,10,2717331,59487950085⟩,
    ⟨1117,453,985,10,2779447,59932594166⟩,
    ⟨1117,453,986,10,2794631,60081660180⟩,
    ⟨1243,504,1099,11,2882798,93125513012⟩,
    ⟨1242,503,1102,11,2936359,93386826538⟩,
    ⟨1244,504,1109,11,3018484,95215415120⟩,
    ⟨1241,504,1111,11,3062559,95630237513⟩,
    ⟨1207,531,1089,11,3173930,100783096825⟩,
    ⟨1205,531,1092,11,3258555,101456486825⟩,
    ⟨1207,532,1105,11,3450968,104838706476⟩,
    ⟨1026,452,943,9,3682227,55940583596⟩,
    ⟨1028,453,958,9,3923766,58399420415⟩]) (by decide +kernel)
end Aster71.Biv
end
end AgMerge_Grid09

section AgMerge_Slateord9_4
set_option autoImplicit false

section TwinMeter
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

def shortCost (a w m : ℕ) := cost a w w m

def leftRank (H : Form k) (a w d n m : ℕ) (α β : k) :=
  finrank k ((physical k a w w d n).map
    (modTest H α β (a-H.totalDegree) (w-Raw.index H) m))

theorem split_pick (h₂ : (∑ i,leftRank H a w d n (r₀ i) (pin i) (msg i))+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      d (n-altitude d H) < columns a w w d n) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ ∀ i,∃ G,lineX (pin i)^(r₀ i) ∣
      tube (pin i) (msg i) (F-H*G) := by
  by_contra! h
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  have he : ∀ F ∈ physical k a w w d n,(∀ i,f i F=0) → F ∈ multiple H a w d n := by
    intro F hF hh
    apply factor_physical hF
    by_contra hn
    obtain ⟨i,hi⟩ := h F hF hn
    obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
    exact hi G hg
  let T (i : ι) := Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
    (P:=T) f he
  rw [physical_dim] at ht
  apply h₂.not_ge
  exact ht.trans (Nat.add_le_add le_rfl (multiple_dim ..))

theorem split_right (hs : (∑ i,shortCost a w (r₀ i)) < columns a w w d n) :
    ∃ F ∈ physical k a w w d n,F ≠ 0 ∧ ∀ i,lineX (pin i)^(r₀ i) ∣ tube (pin i) (msg i) F := by
  by_contra! hx
  have ht := simultaneous (P:=fun i => Image (pin i) (r₀ i)) (V:=physical k a w w d n)
    (W:=(⊥ : Submodule k (Form k))) (fun i => channel (pin i) (msg i) (r₀ i))
    (by
      intro F hF he
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨i,hi⟩ := hx F hF hn
      exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
  rw [physical_dim,finrank_bot,add_zero] at ht
  apply hs.not_ge
  refine ht.trans (sum_le_sum fun i _ => ?_)
  exact (Submodule.finrank_mono (show _ ≤ rangeAt (pin i) (msg i) a w w (r₀ i)
    from Submodule.map_mono phys_le)).trans (upper_dim ..)

structure TwinMeter (b u a w m e A U M r p q δ : ℕ) : Prop where
  degree : b≤a
  width : u≤w
  enough : ∃ n,m≤n ∧ Balanced (a-b) (w-u) n
  tariff : ∀ j≤b+u, p*shortCost a w (m-e*j)+q*shortCost A U (M-r*j)
    ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)

def TwinGain (d L b u a w m e A U M r p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ + p*columns (a-b) (w-u) (w-u) d (n-L)
    < p*columns a w w d n + q*columns A U U d (M*178353-r*L)

theorem TwinMeter.cover {μ : ι → ℕ}
    (h : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : TwinGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U M r p q δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178353-r*altitude d H),F ≠ 0 ∧
      ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F) := by
  let n := limitAt d (altitude d H) m e
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := shortCost A U (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := h.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      h.degree h.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := h.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  by_cases he : (∑ i,rightCost i) < columns A U U d (M*178353-r*altitude d H)
  · exact Or.inr (split_right (r₀:=fun i => M-r*μ i) he)
  left
  apply split_pick (r₀:=fun i => m-e*μ i)
  by_contra! hn
  have ht := Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
  rw [mul_add,add_right_comm] at ht
  exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))

end Aster71.Contact
end
end TwinMeter

section TwinSeed
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {A U M L : ℕ}

def TwinUsable (L b u n A U : ℕ) :=
  ∃ a w m e M r p q δ, 0<r ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    TwinGain 132040 L b u a w m e A U M r p q δ ∧
    Below b u (a+b) (w+u) n ∧ M≤170

structure TwinPlan (b u n A U : ℕ) : Prop where
  reduced : A+b≤229 ∧ U+u≤98
  tall : Below b u (229+b) (98+u) n
  care : ∀ L,132040*b≤L → L≤(b+u)*178353 → TwinUsable L b u n A U

theorem TwinPlan.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132040) (s : TwinPlan H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178353 ≤ altitude 132040 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  obtain ⟨a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩ :=
    s.care _ (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht)
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  rcases hm.cover h.toAtom hμ IRSProfile.card_index hg with
    ⟨F,hF,hn,he⟩|⟨F,hF,h0,hg⟩
  · exfalso
    obtain ⟨table⟩ := src.table
    have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
    obtain ⟨x,hx⟩ := support_nonempty.mpr hf
    have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
    obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
    refine hb.sound.not_ge (regular_section h table.toSetup hb₀ hn ?_).le
    intro z hz h₁ h₂
    obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
      hs hc hμ he h₁ h₂ hh
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude 132040 (H^j*F) = j*altitude 132040 H + altitude 132040 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132040 (H^r*F) < M*178353 := by
    rw [hx]
    omega
  have hk : altitude 132040 (H*F) < M*178353 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132040 H) (show 1≤r from hr)
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=46313) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

theorem return_factor {S : Form k} (hr : Seed fam jets R) (g : Setup fam jets)
    (h : Rich fam jets S H n) (hb : Below H.totalDegree (Raw.index H)
      (229+H.totalDegree) (98+Raw.index H) n) : H ∣ R := by
  by_contra hn
  refine hb.sound.not_ge (regular_section h g (full_box.mpr ⟨hr.degree,hr.order⟩) hn ?_).le
  intro z hz _ _
  exact read_zero.mp (hr.vanishes z hz)

end Aster71.Contact
end
end TwinSeed
end AgMerge_Slateord9_4

section AgMerge_SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

theorem OnLine.volume_hi (h : OnLine p q i j l) (a w r d : ℕ) :
    BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.volume_eq (h : OnLine p q i j l) (r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)

def entryFee (d L b u a w y r m e δ : ℕ) :=
  volumeTest b u a w y r d (Contact.limitAt d L m e) L δ

def interval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178353 ∧ e*(l+178353-d)+l≤m*178353) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
  meter b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

theorem interval_sound (h : interval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.SlopeSupply d b u n r j := by
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  refine ⟨_,_,_,_,_,_,hm,?_,hb⟩
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volume_sound h₁) (volume_sound h₂)


structure SlopeStep where
  a : ℕ
  w : ℕ
  m : ℕ
  e : ℕ
  y : ℕ
  edge : ℕ
  fee : ℕ

def slopeList (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => interval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      slopeList d b u n r (t.edge+1) hi ts

theorem slopeList_sound {ts : List SlopeStep} (h : slopeList d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.SlopeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [slopeList,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [slopeList,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact interval_sound h.1 hi hj
    exact ih h.2 (by omega)

theorem split_grid {ts : List Step} (tall : Tests.Below b u (229+b) (98+u) n)
    (low : ∀ r j, b ≤ r → r ≤ b+u → d*b ≤ j → j ≤ l → Contact.SlopeSupply d b u n r j)
    (hi : schedule d b u n (l+1) ts = true) : Contact.GridCertificate d b u n := by
  refine ⟨tall,?_⟩
  intro j hj hj' r hr hr'
  by_cases h : j ≤ l
  · exact Or.inr (Or.inl (low r j hr hr' hj h))
  exact Or.inl (schedule_sound hi (by omega) hj')

end Aster71.Biv
end
end
end AgMerge_SlopeRows

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def due (u : ℕ) := if u=3 then 10590000000000000 else if u=4 then 50810000000000000 else millionBillion 47
def firstDue (b u : ℕ) :=
  if u = 4 ∧ b ≤ 6 then 13560000000000000 else
  if u = 4 ∧ b = 7 then 16950000000000000 else due u
end Aster71.Tests
end
