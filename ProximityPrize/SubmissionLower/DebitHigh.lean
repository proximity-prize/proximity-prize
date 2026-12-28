import ProximityPrize.SubmissionLower.Dues
set_option linter.all false
set_option Elab.async false

section AgMerge_HingeGross
set_option autoImplicit false

section PairWalk
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
open Tests Contact
variable {a b c d e h i j k l m n p q r s t u v w L : ℕ}

def feasible (d b u i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178353 ∧ e*(j+178353-d)+j ≤ m*178353) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def pairFits (b u n c v p : ℕ) (x : Step) :=
  decide (Below b u (x.total+c+b) (x.width+v+u) n ∧ Below c v (x.total+b+c) (x.width+u+v) p)

def walk (d b u : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178353 ≤ i)
  | i,x::xs => feasible d b u i x && walk d b u x.high xs

theorem traverse {xs : List Step} (h : walk d (b+c) (u+v) i xs=true)
    (hf : xs.all (pairFits b u n c v p)=true)
    (hi : i≤L) (hl : L≤(b+c+(u+v))*178353) (hj : i<L) :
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
    (hc : Below b u (229+b) (98+u) n ∧ Below c v (229+c) (98+v) p) :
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
end Aster71.Biv
end
end PairWalk

section Walk30
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv

def payRoad8_30 : List Step := [⟨13465,6598,13808,158,4314004,2011135049987364⟩,
    ⟨13465,6598,13918,151,4666028,2111766123636736⟩,
    ⟨13465,6598,14037,145,5018052,2215428830407745⟩,
    ⟨13465,6598,14165,140,5370077,2320074103661400⟩,
    ⟨13465,6598,14275,135,5722101,2425036676314286⟩,
    ⟨13465,6598,14365,130,6074125,2529539260945983⟩,
    ⟨13465,6598,14399,124,6426149,2633136010386448⟩,
    ⟨13465,6598,14449,119,6777414,2737619755982073⟩]
theorem payRoad8_30_ok : walk 132040 30 8 3961020 payRoad8_30 = true := by decide +kernel
theorem owed5_2_3_28 : Contact.JointCertificate 132040 2 5 12785000000000000 28 3 8802000000000000 :=
  walked payRoad8_30_ok (by decide +kernel) (by decide +kernel)

def payRoad9_30 : List Step := [⟨6646,3257,6699,73,4336300,124197654789557⟩,
    ⟨6646,3257,6761,70,4710621,130394580622954⟩,
    ⟨6646,3257,6784,66,5084942,136560283323289⟩,
    ⟨6646,3257,6858,64,5459263,143144539751684⟩,
    ⟨6646,3257,6924,62,5833584,149728154855831⟩,
    ⟨6646,3257,6945,59,6207905,156124670421646⟩,
    ⟨6646,3257,6993,57,6582226,162702841412955⟩,
    ⟨6646,3257,7033,55,6955767,169284550392111⟩]
theorem payRoad9_30_ok : walk 132040 30 9 3961020 payRoad9_30 = true := by decide +kernel
theorem owed5_2_4_28 : Contact.JointCertificate 132040 2 5 12785000000000000 28 4 11736000000000000 :=
  walked payRoad9_30_ok (by decide +kernel) (by decide +kernel)
theorem owed6_2_3_28 : Contact.JointCertificate 132040 2 6 15342000000000000 28 3 7662000000000000 :=
  walked payRoad9_30_ok (by decide +kernel) (by decide +kernel)

def payRoad8_31 : List Step := [⟨13465,6598,13824,154,4451858,2050933086455905⟩,
    ⟨13465,6598,13957,148,4809671,2155299580956200⟩,
    ⟨13465,6598,14069,142,5167483,2260281695700779⟩,
    ⟨13465,6598,14192,137,5525296,2366824387325902⟩,
    ⟨13465,6598,14295,132,5883108,2473020954131959⟩,
    ⟨13465,6598,14379,127,6240921,2579309119661330⟩,
    ⟨13465,6598,14482,123,6598734,2686636849590187⟩,
    ⟨13465,6598,14529,118,6955767,2792797872034990⟩]
theorem payRoad8_31_ok : walk 132040 31 8 4094046 payRoad8_31 = true := by decide +kernel
theorem owed5_2_3_29 : Contact.JointCertificate 132040 2 5 12785000000000000 29 3 8802000000000000 :=
  walked payRoad8_31_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_28 : Contact.JointCertificate 132040 3 5 12785000000000000 28 3 8802000000000000 :=
  walked payRoad8_31_ok (by decide +kernel) (by decide +kernel)

def payRoad9_31 : List Step := [⟨6408,3140,6476,69,4474155,109346937283239⟩,
    ⟨6408,3140,6530,66,4854264,114771157322110⟩,
    ⟨6408,3140,6608,64,5234373,120537423833512⟩,
    ⟨6408,3140,6643,61,5614483,126074467295041⟩,
    ⟨6408,3140,6667,58,5994592,131658947358536⟩,
    ⟨6408,3140,6717,56,6374701,137428947696061⟩,
    ⟨6408,3140,6758,54,6754810,143156852988248⟩,
    ⟨6408,3140,6791,52,7134120,148891109541206⟩]
theorem payRoad9_31_ok : walk 132040 31 9 4094046 payRoad9_31 = true := by decide +kernel
theorem owed5_2_4_29 : Contact.JointCertificate 132040 2 5 12785000000000000 29 4 11736000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_4_28 : Contact.JointCertificate 132040 3 5 12785000000000000 28 4 11736000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)
theorem owed6_2_3_29 : Contact.JointCertificate 132040 2 6 15342000000000000 29 3 7662000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)
theorem owed6_3_3_28 : Contact.JointCertificate 132040 3 6 15342000000000000 28 3 7170000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)

def payRoad8_32 : List Step := [⟨13465,6598,13863,151,4589713,2092556820056931⟩,
    ⟨13465,6598,13990,145,4953314,2198448536068421⟩,
    ⟨13465,6598,14096,139,5316915,2305089064159079⟩,
    ⟨13465,6598,14213,134,5680516,2413213395954438⟩,
    ⟨13465,6598,14310,129,6044117,2521134564516264⟩,
    ⟨13465,6598,14425,125,6407718,2630190301906561⟩,
    ⟨13465,6598,14524,121,6771319,2739129507700922⟩,
    ⟨13465,6598,14607,117,7134120,2847952120381809⟩]
theorem payRoad8_32_ok : walk 132040 32 8 4226112 payRoad8_32 = true := by decide +kernel
theorem owed5_2_3_30 : Contact.JointCertificate 132040 2 5 12785000000000000 30 3 8802000000000000 :=
  walked payRoad8_32_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_29 : Contact.JointCertificate 132040 3 5 12785000000000000 29 3 8802000000000000 :=
  walked payRoad8_32_ok (by decide +kernel) (by decide +kernel)
theorem owed5_4_3_28 : Contact.JointCertificate 132040 4 5 12785000000000000 28 3 8802000000000000 :=
  walked payRoad8_32_ok (by decide +kernel) (by decide +kernel)

def payRoad8_33 : List Step := [⟨13465,6598,13987,151,4727567,2139613462342814⟩,
    ⟨13465,6598,14018,142,5096956,2241435334675425⟩,
    ⟨13465,6598,14150,137,5466345,2350969285304251⟩,
    ⟨13465,6598,14263,132,5835735,2460694400027766⟩,
    ⟨13465,6598,14356,127,6205124,2570278308555237⟩,
    ⟨13465,6598,14467,123,6574514,2680891018004769⟩,
    ⟨13465,6598,14562,119,6943903,2791503749566061⟩,
    ⟨13465,6598,14641,115,7312473,2902116501982996⟩]
theorem payRoad8_33_ok : walk 132040 33 8 4358178 payRoad8_33 = true := by decide +kernel
theorem owed5_2_3_31 : Contact.JointCertificate 132040 2 5 12785000000000000 31 3 8802000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_30 : Contact.JointCertificate 132040 3 5 12785000000000000 30 3 8802000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)
theorem owed5_4_3_29 : Contact.JointCertificate 132040 4 5 12785000000000000 29 3 8802000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)
theorem owed5_5_3_28 : Contact.JointCertificate 132040 5 5 12785000000000000 28 3 8283000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)

def payRoad8_34 : List Step := [⟨13465,6598,13987,147,4865421,2178546436064168⟩,
    ⟨13465,6598,14136,142,5240599,2288666827382235⟩,
    ⟨13465,6598,14201,135,5615777,2396960297871958⟩,
    ⟨13465,6598,14274,129,5990955,2506678172661760⟩,
    ⟨13465,6598,14398,125,6366132,2619319227246870⟩,
    ⟨13465,6598,14466,120,6741310,2730488429135893⟩,
    ⟨13465,6598,14596,117,7116488,2843759576953758⟩,
    ⟨13465,6598,14671,113,7490826,2956225322992640⟩]
theorem payRoad8_34_ok : walk 132040 34 8 4490244 payRoad8_34 = true := by decide +kernel
theorem owed5_2_3_32 : Contact.JointCertificate 132040 2 5 12785000000000000 32 3 8802000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_31 : Contact.JointCertificate 132040 3 5 12785000000000000 31 3 8802000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_4_3_30 : Contact.JointCertificate 132040 4 5 12785000000000000 30 3 8802000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_5_3_29 : Contact.JointCertificate 132040 5 5 12785000000000000 29 3 8283000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_6_3_28 : Contact.JointCertificate 132040 6 5 12785000000000000 28 3 7761000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)

end Aster71.Biv
end
end Walk30
end AgMerge_HingeGross

section Walk30
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv

def payRoad12_11 : List Step := [⟨6413,2379,5368,61,1783957,48391982165009⟩,
    ⟨6333,2419,5363,61,1949573,49745602786446⟩,
    ⟨6333,2419,5404,60,2115189,50949259601880⟩,
    ⟨6333,2419,5445,59,2280804,52194060458152⟩,
    ⟨6333,2419,5463,58,2363612,52931631835541⟩,
    ⟨6220,2476,5420,59,2446420,53888139882716⟩,
    ⟨6220,2476,5432,58,2529228,54530589061502⟩,
    ⟨6220,2476,5459,58,2612036,55200983628714⟩,
    ⟨6220,2476,5487,58,2694844,55900374793116⟩,
    ⟨6220,2476,5497,57,2777652,56534788026560⟩,
    ⟨6085,2544,5440,58,2860459,57611722914344⟩,
    ⟨6085,2544,5449,57,2943267,58272825736930⟩,
    ⟨6085,2544,5476,57,3026075,58985209094556⟩,
    ⟨5949,2612,5401,57,3108883,59981769829627⟩,
    ⟨5949,2612,5428,57,3191691,60721832132425⟩,
    ⟨5949,2612,5435,56,3274499,61416513907877⟩,
    ⟨5949,2612,5462,56,3357307,62168599058800⟩,
    ⟨5819,2677,5391,56,3440115,63137820662064⟩,
    ⟨5819,2677,5435,56,3605731,64408262079499⟩,
    ⟨5643,2765,5356,56,3771347,66129828139264⟩,
    ⟨5643,2765,5385,55,3936963,67648549801994⟩,
    ⟨5643,2765,5413,54,4102119,69191557435419⟩]
theorem payRoad12_11_ok : walk 132040 11 12 1452374 payRoad12_11 = true := by decide +kernel
theorem owed6_6_6_5 : Contact.JointCertificate 132040 6 6 15342000000000000 5 6 10410000000000000 :=
  walked payRoad12_11_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_6_4 : Contact.JointCertificate 132040 7 6 15342000000000000 4 6 9258000000000000 :=
  walked payRoad12_11_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_6_3 : Contact.JointCertificate 132040 8 6 15342000000000000 3 6 7536000000000000 :=
  walked payRoad12_11_ok (by decide +kernel) (by decide +kernel)

def payRoad12_12 : List Step := [⟨6093,2328,5159,59,1921812,42559373885862⟩,
    ⟨6093,2328,5198,58,2090322,43583256744650⟩,
    ⟨6093,2328,5236,57,2258832,44622128561308⟩,
    ⟨6093,2328,5253,56,2343087,45252177142294⟩,
    ⟨5985,2382,5213,57,2427342,46055882970866⟩,
    ⟨5985,2382,5225,56,2511597,46622736566761⟩,
    ⟨5985,2382,5251,56,2595852,47195235515617⟩,
    ⟨5985,2382,5278,56,2680107,47794170507747⟩,
    ⟨5985,2382,5288,55,2764362,48353584949725⟩,
    ⟨5855,2447,5234,56,2848617,49264669277078⟩,
    ⟨5855,2447,5243,55,2932872,49847290276120⟩,
    ⟨5855,2447,5269,55,3017127,50457983290498⟩,
    ⟨5855,2447,5277,54,3101382,51051441422577⟩,
    ⟨5721,2512,5222,55,3185637,51902322235827⟩,
    ⟨5721,2512,5228,54,3269892,52490763149883⟩,
    ⟨5721,2512,5254,54,3354147,53134734652219⟩,
    ⟨5721,2512,5260,53,3438402,53759044465370⟩,
    ⟨5591,2572,5209,54,3522657,54451730158957⟩,
    ⟨5591,2572,5214,53,3606912,55090877641929⟩,
    ⟨5591,2572,5255,53,3775422,56154204408670⟩,
    ⟨5414,2653,5151,52,3943932,57361663622982⟩,
    ⟨5414,2653,5176,51,4112442,58664436176532⟩,
    ⟨5414,2653,5225,51,4280472,60026148671244⟩]
theorem payRoad12_12_ok : walk 132040 12 12 1584408 payRoad12_12 = true := by decide +kernel
theorem owed6_6_6_6 : Contact.JointCertificate 132040 6 6 15342000000000000 6 6 10410000000000000 :=
  walked payRoad12_12_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_6_5 : Contact.JointCertificate 132040 7 6 15342000000000000 5 6 9258000000000000 :=
  walked payRoad12_12_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_6_4 : Contact.JointCertificate 132040 8 6 15342000000000000 4 6 7536000000000000 :=
  walked payRoad12_12_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_6_3 : Contact.JointCertificate 132040 9 6 15342000000000000 3 6 7254000000000000 :=
  walked payRoad12_12_ok (by decide +kernel) (by decide +kernel)

def payRoad12_13 : List Step := [⟨5776,2206,4920,55,2059666,35029335283613⟩,
    ⟨5776,2206,4957,54,2231070,35892923740010⟩,
    ⟨5776,2206,4992,53,2402474,36752947350944⟩,
    ⟨5678,2260,4964,54,2488176,37669661134722⟩,
    ⟨5678,2260,4974,53,2573878,38120259149456⟩,
    ⟨5678,2260,5000,53,2659580,38613339699090⟩,
    ⟨5678,2260,5008,52,2745282,39054433095409⟩,
    ⟨5560,2324,4962,53,2830984,39956067209923⟩,
    ⟨5560,2324,4970,52,2916686,40437733545921⟩,
    ⟨5560,2324,4995,52,3002388,40940369775565⟩,
    ⟨5560,2324,5021,52,3088091,41466182314700⟩,
    ⟨5560,2324,5027,51,3173793,41942877077891⟩,
    ⟨5442,2389,4963,51,3259495,42884524181922⟩,
    ⟨5442,2389,4988,51,3345197,43417629761032⟩,
    ⟨5442,2389,5013,51,3430899,43953646869947⟩,
    ⟨5328,2451,4953,51,3516601,44855902678748⟩,
    ⟨5328,2451,4956,50,3602303,45371572699654⟩,
    ⟨5328,2451,4996,50,3773708,46275843844234⟩,
    ⟨5174,2535,4930,50,3945112,47842932182314⟩,
    ⟨5174,2535,4954,49,4116516,48948341464172⟩,
    ⟨5174,2535,4977,48,4287920,50075474031643⟩,
    ⟨5174,2535,4997,47,4458825,51175557515586⟩]
theorem payRoad12_13_ok : walk 132040 13 12 1716442 payRoad12_13 = true := by decide +kernel
theorem owed6_7_6_6 : Contact.JointCertificate 132040 7 6 15342000000000000 6 6 9258000000000000 :=
  walked payRoad12_13_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_6_5 : Contact.JointCertificate 132040 8 6 15342000000000000 5 6 7536000000000000 :=
  walked payRoad12_13_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_6_4 : Contact.JointCertificate 132040 9 6 15342000000000000 4 6 7254000000000000 :=
  walked payRoad12_13_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_6_3 : Contact.JointCertificate 132040 10 6 15342000000000000 3 6 6978000000000000 :=
  walked payRoad12_13_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_6_2 : Contact.JointCertificate 132040 11 6 15342000000000000 2 6 6630000000000000 :=
  walked payRoad12_13_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_5_9 : Contact.JointCertificate 132040 4 7 17899000000000000 9 5 7525000000000000 :=
  walked payRoad12_13_ok (by decide +kernel) (by decide +kernel)

def payRoad12_14 : List Step := [⟨5633,2090,4825,52,2197520,30754146848497⟩,
    ⟨5563,2125,4818,52,2371818,31594216864236⟩,
    ⟨5563,2125,4829,51,2458967,31981705722521⟩,
    ⟨5464,2175,4779,51,2546117,32565385349152⟩,
    ⟨5464,2175,4804,51,2633266,32986173107581⟩,
    ⟨5464,2175,4812,50,2720415,33378230135889⟩,
    ⟨5464,2175,4837,50,2807564,33806812326216⟩,
    ⟨5345,2234,4772,50,2894714,34420497493635⟩,
    ⟨5345,2234,4797,50,2981863,34866619760871⟩,
    ⟨5345,2234,4822,50,3069012,35315449096538⟩,
    ⟨5345,2234,4827,49,3156161,35719288816300⟩,
    ⟨5345,2234,4851,49,3243311,36156965023992⟩,
    ⟨5225,2294,4786,49,3330460,36828078646532⟩,
    ⟨5225,2294,4810,49,3417609,37283553650239⟩,
    ⟨5111,2351,4749,49,3504758,37897911784240⟩,
    ⟨5111,2351,4752,48,3591907,38350523749893⟩,
    ⟨5111,2351,4791,48,3766205,39128404610822⟩,
    ⟨4955,2428,4723,48,3940504,40231783347952⟩,
    ⟨4955,2428,4746,47,4114802,41178410084037⟩,
    ⟨4955,2428,4767,46,4289101,42124157686854⟩,
    ⟨4955,2428,4786,45,4463399,43068099817406⟩,
    ⟨4955,2428,4831,45,4637178,44061358492485⟩]
theorem payRoad12_14_ok : walk 132040 14 12 1848476 payRoad12_14 = true := by decide +kernel
theorem owed6_7_6_7 : Contact.JointCertificate 132040 7 6 15342000000000000 7 6 9258000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_6_6 : Contact.JointCertificate 132040 8 6 15342000000000000 6 6 7536000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_6_5 : Contact.JointCertificate 132040 9 6 15342000000000000 5 6 7254000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_6_4 : Contact.JointCertificate 132040 10 6 15342000000000000 4 6 6978000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_6_3 : Contact.JointCertificate 132040 11 6 15342000000000000 3 6 6630000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_6_2 : Contact.JointCertificate 132040 12 6 15342000000000000 2 6 6468000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_5_10 : Contact.JointCertificate 132040 4 7 17899000000000000 10 5 7525000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_5_9 : Contact.JointCertificate 132040 5 7 17899000000000000 9 5 7300000000000000 :=
  walked payRoad12_14_ok (by decide +kernel) (by decide +kernel)

def payRoad12_15 : List Step := [⟨5365,2049,4636,50,2335375,27192696272052⟩,
    ⟨5265,2095,4608,50,2512567,27917217097387⟩,
    ⟨5265,2095,4618,49,2601163,28277885045479⟩,
    ⟨5265,2095,4643,49,2689760,28656805722871⟩,
    ⟨5265,2095,4650,48,2778356,28996315880167⟩,
    ⟨5265,2095,4674,48,2866952,29365809481064⟩,
    ⟨5135,2146,4601,48,2955548,29580976385063⟩,
    ⟨5135,2146,4625,48,3044145,29962490633111⟩,
    ⟨5135,2146,4630,47,3132741,30319712868215⟩,
    ⟨5135,2146,4653,47,3221337,30691190315135⟩,
    ⟨4999,2195,4576,47,3309933,30771578538205⟩,
    ⟨4999,2195,4600,47,3398530,31170361348089⟩,
    ⟨4999,2195,4602,46,3487126,31525160779548⟩,
    ⟨4870,2240,4530,46,3575722,31548998441622⟩,
    ⟨4870,2240,4568,46,3752915,32201022944724⟩,
    ⟨4696,2301,4461,45,3930107,32371112305011⟩,
    ⟨4696,2301,4482,44,4107300,33149582373421⟩,
    ⟨4696,2301,4527,44,4284492,33968487352166⟩,
    ⟨4696,2301,4545,43,4461685,34741200436734⟩,
    ⟨4696,2301,4589,42,4815531,36052006939399⟩]
theorem payRoad12_15_ok : walk 132040 15 12 1980510 payRoad12_15 = true := by decide +kernel
theorem owed6_8_6_7 : Contact.JointCertificate 132040 8 6 15342000000000000 7 6 7536000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_6_6 : Contact.JointCertificate 132040 9 6 15342000000000000 6 6 7254000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_6_5 : Contact.JointCertificate 132040 10 6 15342000000000000 5 6 6978000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_6_4 : Contact.JointCertificate 132040 11 6 15342000000000000 4 6 6630000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_6_3 : Contact.JointCertificate 132040 12 6 15342000000000000 3 6 6468000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_6_2 : Contact.JointCertificate 132040 13 6 15342000000000000 2 6 6546000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed7_3_5_12 : Contact.JointCertificate 132040 3 7 17899000000000000 12 5 10230000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_5_11 : Contact.JointCertificate 132040 4 7 17899000000000000 11 5 7525000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_5_10 : Contact.JointCertificate 132040 5 7 17899000000000000 10 5 7300000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_5_9 : Contact.JointCertificate 132040 6 7 17899000000000000 9 5 7300000000000000 :=
  walked payRoad12_15_ok (by decide +kernel) (by decide +kernel)

def payRoad12_16 : List Step := [⟨4616,1837,4036,44,2473229,16427699360896⟩,
    ⟨4616,1837,4060,43,2653316,16809411915019⟩,
    ⟨4616,1837,4066,42,2743359,17026222767631⟩,
    ⟨4616,1837,4088,42,2833403,17253914018858⟩,
    ⟨4484,1874,4011,42,2923446,17102392647818⟩,
    ⟨4484,1874,4033,42,3013489,17333830144493⟩,
    ⟨4484,1874,4035,41,3103532,17537899111336⟩,
    ⟨4484,1874,4056,41,3193576,17763323535847⟩,
    ⟨4352,1911,3979,41,3283619,17595327443212⟩,
    ⟨4352,1911,4000,41,3373663,17824066736401⟩,
    ⟨4352,1911,4000,40,3463706,18033541337153⟩,
    ⟨4352,1911,4020,40,3553750,18256103348983⟩,
    ⟨4228,1945,3949,40,3643793,18080001605216⟩,
    ⟨4228,1945,3947,39,3733836,18290519284986⟩,
    ⟨4228,1945,3980,39,3913923,18666961998125⟩,
    ⟨4062,1926,3849,37,4094010,17297755123518⟩,
    ⟨4062,1926,3887,37,4274097,17718044023600⟩,
    ⟨4062,1926,3898,36,4454183,18113857931174⟩,
    ⟨4062,1926,3908,35,4634270,18521634383819⟩,
    ⟨4062,1926,3967,35,4993884,19211750717753⟩]
theorem payRoad12_16_ok : walk 132040 16 12 2112544 payRoad12_16 = true := by decide +kernel
theorem owed6_8_6_8 : Contact.JointCertificate 132040 8 6 15342000000000000 8 6 7536000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_6_7 : Contact.JointCertificate 132040 9 6 15342000000000000 7 6 7254000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_6_6 : Contact.JointCertificate 132040 10 6 15342000000000000 6 6 6978000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_6_5 : Contact.JointCertificate 132040 11 6 15342000000000000 5 6 6630000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_6_4 : Contact.JointCertificate 132040 12 6 15342000000000000 4 6 6468000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_6_3 : Contact.JointCertificate 132040 13 6 15342000000000000 3 6 6546000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_6_2 : Contact.JointCertificate 132040 14 6 15342000000000000 2 6 6468000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed7_3_5_13 : Contact.JointCertificate 132040 3 7 17899000000000000 13 5 10230000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_5_12 : Contact.JointCertificate 132040 4 7 17899000000000000 12 5 7525000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_5_11 : Contact.JointCertificate 132040 5 7 17899000000000000 11 5 7300000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed7_6_5_10 : Contact.JointCertificate 132040 6 7 17899000000000000 10 5 7300000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)
theorem owed7_7_5_9 : Contact.JointCertificate 132040 7 7 17899000000000000 9 5 7300000000000000 :=
  walked payRoad12_16_ok (by decide +kernel) (by decide +kernel)

def payRoad12_17 : List Step := [⟨4907,1953,4311,46,2611083,21368570464091⟩,
    ⟨4907,1953,4320,45,2702573,21659392567546⟩,
    ⟨4907,1953,4344,45,2794064,21956449069610⟩,
    ⟨4907,1953,4367,45,2885554,22243012922488⟩,
    ⟨4786,2001,4299,45,2977045,22417484504285⟩,
    ⟨4786,2001,4303,44,3068535,22686215270881⟩,
    ⟨4786,2001,4326,44,3160026,22985923479109⟩,
    ⟨4786,2001,4349,44,3251516,23287878194083⟩,
    ⟨4786,2001,4351,43,3343007,23556614378779⟩,
    ⟨4666,2048,4284,43,3434497,23729071560448⟩,
    ⟨4666,2048,4307,43,3525988,24043629216008⟩,
    ⟨4551,2093,4243,43,3617478,24181951641085⟩,
    ⟨4551,2093,4243,42,3708969,24472169010598⟩,
    ⟨4551,2093,4280,42,3891950,24998365364826⟩,
    ⟨4397,2155,4209,42,4074931,25406319907752⟩,
    ⟨4397,2155,4227,41,4257912,26012008393121⟩,
    ⟨4397,2155,4243,40,4440893,26618005817194⟩,
    ⟨4397,2155,4258,39,4623874,27242975889448⟩,
    ⟨4397,2155,4299,39,4806855,27887694941493⟩,
    ⟨4397,2155,4336,38,5172237,28915277892668⟩]
theorem payRoad12_17_ok : walk 132040 17 12 2244578 payRoad12_17 = true := by decide +kernel
theorem owed6_11_6_6 : Contact.JointCertificate 132040 11 6 15342000000000000 6 6 6630000000000000 :=
  walked payRoad12_17_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_6_5 : Contact.JointCertificate 132040 12 6 15342000000000000 5 6 6468000000000000 :=
  walked payRoad12_17_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_6_4 : Contact.JointCertificate 132040 13 6 15342000000000000 4 6 6546000000000000 :=
  walked payRoad12_17_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_6_3 : Contact.JointCertificate 132040 14 6 15342000000000000 3 6 6468000000000000 :=
  walked payRoad12_17_ok (by decide +kernel) (by decide +kernel)

end Aster71.Biv
end
end Walk30
