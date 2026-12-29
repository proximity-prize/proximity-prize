import ProximityPrize.SubmissionLower.BevelGridThree
set_option linter.all false
set_option Elab.async false
section
-- ListGraph02
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

section

namespace Aster71

structure ListRate where
  lo : ℕ
  hi : ℕ
  x : ℕ
  c : ℕ
  surface : ℕ
  graph : ℕ
  alpha : ℕ
  beta : ℕ
  cross : ℕ

namespace ListRate

def wt (r : ListRate) (d : ℕ) := r.x*r.x + 2*r.x - d*d

def Good (r : ListRate) : Prop :=
    r.lo ≤ r.hi ∧ r.hi ≤ 18286 ∧
    31008 ≤ r.x ∧ r.x ≤ 36798 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 114500 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18286 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65534 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18286)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18286)+r.lo*r.lo ∧
    65532+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ (r.hi ≤ 13500 ∧ r.cross=178324+(65532+r.hi))) ∧
    (r.alpha+r.hi+2)*r.cross ≤ r.c*(65532+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18286) ∧
    r.wt r.lo + 1600010 ≤ r.graph*(r.x-18286) ∧
    (r.c+1)*r.surface+114500 < 7500000000 ∧
    (r.c+1)*r.graph*(max 64000 r.surface) ≤ 519550000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000 ∧
    r.wt r.lo + 21000000 ≤ (r.x-18286)*(r.surface+1190) ∧
    (r.c+1)*(r.surface+1190) ≤ 89000^2 ∧ r.surface ≤ 74786

instance (r : ListRate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List ListRate → Bool
  | l, [] => decide (18286 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List ListRate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18286) :
    ∃ r : ListRate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi := by
  induction rs generalizing l with
  | nil =>
    simp [chain] at h
    omega
  | cons r rs ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hl,hr⟩,ht⟩
    by_cases h' : d ≤ r.hi
    · exact ⟨r,hr,hl.symm ▸ h₁,h'⟩
    · exact ih ht (by omega)

private def table : List ListRate := [
  ⟨0,2258,36572,96979,73149,73236,24452,72525,246114⟩,
  ⟨2259,2825,36432,97728,72868,72957,24254,73472,246681⟩,
  ⟨2826,3144,36353,98155,72709,72798,24145,74008,247000⟩,
  ⟨3145,3356,36300,98440,72604,72692,24073,74365,247212⟩,
  ⟨3357,3509,36262,98648,72527,72616,24022,74624,247365⟩,
  ⟨3510,3624,36232,98805,72468,72558,23984,74819,247480⟩,
  ⟨3625,3715,36210,98930,72423,72512,23954,74974,247571⟩,
  ⟨3716,3791,36191,99034,72385,72475,23929,75103,247647⟩,
  ⟨3792,3853,36175,99120,72354,72443,23909,75209,247709⟩,
  ⟨3854,3907,36162,99193,72327,72417,23891,75300,247763⟩,
  ⟨3908,3953,36150,99256,72304,72393,23876,75378,247809⟩,
  ⟨3954,3993,36140,99311,72283,72373,23863,75446,247849⟩,
  ⟨3994,4028,36131,99361,72266,72355,23852,75507,247884⟩,
  ⟨4029,4060,36123,99406,72250,72339,23842,75562,247916⟩,
  ⟨4061,4089,36116,99445,72235,72325,23832,75611,247945⟩,
  ⟨4090,4114,36109,99479,72222,72312,23824,75653,247970⟩,
  ⟨4115,4137,36104,99512,72211,72300,23817,75693,247993⟩,
  ⟨4138,4158,36098,99541,72200,72290,23810,75729,248014⟩,
  ⟨4159,4177,36093,99567,72190,72280,23804,75761,248033⟩,
  ⟨4178,4196,36089,99594,72181,72271,23798,75794,248052⟩,
  ⟨4197,4214,36084,99618,72172,72262,23792,75824,248070⟩,
  ⟨4215,4230,36080,99641,72164,72254,23787,75852,248086⟩,
  ⟨4231,4245,36076,99661,72156,72246,23782,75877,248101⟩,
  ⟨4246,4259,36073,99682,72149,72239,23778,75902,248115⟩,
  ⟨4260,4273,36069,99701,72142,72232,23773,75926,248129⟩,
  ⟨4274,4285,36066,99717,72136,72226,23769,75946,248141⟩,
  ⟨4286,4296,36063,99733,72130,72220,23766,75965,248152⟩,
  ⟨4297,4309,36060,99752,72124,72214,23762,75988,248165⟩,
  ⟨4310,4321,36057,99768,72118,72208,23758,76008,248177⟩,
  ⟨4322,4333,36054,99785,72112,72202,23754,76029,248189⟩,
  ⟨4334,4343,36052,99799,72107,72197,23751,76046,248199⟩,
  ⟨4344,4352,36049,99811,72102,72192,23748,76061,248208⟩,
  ⟨4353,4362,36047,99825,72097,72187,23745,76078,248218⟩,
  ⟨4363,4372,36044,99840,72092,72182,23742,76096,248228⟩,
  ⟨4373,4381,36042,99852,72087,72177,23739,76111,248237⟩,
  ⟨4382,4390,36040,99864,72083,72173,23736,76126,248246⟩,
  ⟨4391,4399,36037,99876,72078,72169,23733,76141,248255⟩,
  ⟨4400,4408,36035,99890,72074,72164,23730,76158,248264⟩,
  ⟨4409,4416,36033,99901,72070,72160,23728,76171,248272⟩,
  ⟨4417,4424,36031,99911,72066,72156,23725,76184,248280⟩,
  ⟨4425,4431,36029,99921,72062,72152,23723,76196,248287⟩,
  ⟨4432,4438,36027,99932,72058,72148,23721,76209,248294⟩,
  ⟨4439,4446,36026,99943,72055,72145,23718,76223,248302⟩,
  ⟨4447,4453,36024,99952,72051,72141,23716,76234,248309⟩,
  ⟨4454,4461,36022,99965,72047,72137,23714,76249,248317⟩,
  ⟨4462,4469,36020,99975,72043,72133,23711,76262,248325⟩,
  ⟨4470,4476,36018,99985,72039,72129,23709,76274,248332⟩,
  ⟨4477,4482,36016,99993,72036,72126,23707,76284,248338⟩,
  ⟨4483,4489,36014,100004,72032,72123,23705,76297,248345⟩,
  ⟨4490,4497,36013,100014,72029,72119,23702,76310,248353⟩,
  ⟨4498,4505,36011,100026,72025,72115,23700,76324,248361⟩,
  ⟨4506,4513,36009,100036,72021,72111,23697,76337,248369⟩,
  ⟨4514,4520,36007,100047,72017,72107,23695,76350,248376⟩,
  ⟨4521,4529,36005,100059,72013,72103,23692,76365,248385⟩,
  ⟨4530,4536,36003,100069,72009,72099,23690,76377,248392⟩,
  ⟨4537,4545,36001,100081,72005,72095,23687,76392,248401⟩,
  ⟨4546,4553,35998,100094,72000,72091,23685,76407,248409⟩,
  ⟨4554,4561,35996,100104,71996,72087,23682,76420,248417⟩,
  ⟨4562,4568,35994,100114,71992,72083,23680,76432,248424⟩,
  ⟨4569,4577,35993,100126,71989,72079,23677,76447,248433⟩,
  ⟨4578,4586,35990,100139,71984,72074,23674,76463,248442⟩,
  ⟨4587,4594,35988,100151,71979,72070,23672,76477,248450⟩,
  ⟨4595,4603,35986,100163,71975,72065,23669,76492,248459⟩,
  ⟨4604,4612,35983,100175,71970,72061,23666,76507,248468⟩,
  ⟨4613,4622,35981,100190,71966,72056,23663,76525,248478⟩,
  ⟨4623,4632,35978,100205,71960,72051,23660,76543,248488⟩,
  ⟨4633,4642,35976,100219,71955,72046,23657,76560,248498⟩,
  ⟨4643,4653,35973,100234,71950,72040,23653,76579,248509⟩,
  ⟨4654,4664,35970,100250,71944,72035,23650,76598,248520⟩,
  ⟨4665,4676,35967,100266,71938,72029,23646,76618,248532⟩,
  ⟨4677,4687,35964,100283,71932,72023,23643,76638,248543⟩,
  ⟨4688,4699,35961,100299,71926,72017,23639,76658,248555⟩,
  ⟨4700,4712,35958,100317,71920,72010,23635,76680,248568⟩,
  ⟨4713,4725,35955,100336,71913,72004,23631,76703,248581⟩,
  ⟨4726,4740,35951,100356,71906,71997,23626,76728,248596⟩,
  ⟨4741,4754,35947,100377,71898,71989,23622,76753,248610⟩,
  ⟨4755,4770,35943,100399,71890,71981,23617,76780,248626⟩,
  ⟨4771,4787,35939,100424,71882,71972,23612,76810,248643⟩,
  ⟨4788,4805,35935,100448,71873,71963,23606,76840,248661⟩,
  ⟨4806,4824,35930,100475,71863,71954,23600,76873,248680⟩,
  ⟨4825,4844,35924,100504,71853,71943,23594,76908,248700⟩,
  ⟨4845,4866,35919,100534,71842,71932,23587,76945,248722⟩,
  ⟨4867,4889,35913,100567,71831,71920,23580,76985,248745⟩,
  ⟨4890,4915,35907,100604,71818,71907,23572,77030,248771⟩,
  ⟨4916,4941,35899,100641,71804,71893,23564,77075,248797⟩,
  ⟨4942,4970,35892,100682,71790,71879,23555,77125,248826⟩,
  ⟨4971,5002,35884,100727,71775,71862,23545,77180,248858⟩,
  ⟨5003,5038,35875,100778,71757,71844,23534,77242,248894⟩,
  ⟨5039,5077,35865,100834,71737,71824,23522,77310,248933⟩,
  ⟨5078,5120,35853,100895,71716,71801,23509,77384,248976⟩,
  ⟨5121,5169,35841,100965,71691,71776,23494,77469,249025⟩,
  ⟨5170,5224,35826,101043,71664,71748,23477,77564,249080⟩,
  ⟨5225,5288,35810,101136,71632,71715,23458,77676,249144⟩,
  ⟨5289,5362,35791,101239,71595,71677,23435,77802,249218⟩,
  ⟨5363,5449,35768,101365,71552,71632,23409,77954,249305⟩,
  ⟨5450,5553,35741,101515,71500,71578,23378,78135,249409⟩,
  ⟨5554,5681,35709,101700,71436,71513,23340,78358,249537⟩,
  ⟨5682,5841,35667,101932,71356,71430,23293,78637,249697⟩,
  ⟨5842,6045,35614,102227,71254,71324,23233,78992,249901⟩,
  ⟨6046,6316,35544,102624,71119,71184,23155,79467,250172⟩,
  ⟨6317,6691,35447,103178,70931,70990,23049,80127,250547⟩,
  ⟨6692,7239,35304,103995,70656,70706,22898,81095,251095⟩,
  ⟨7240,8109,35078,105312,70221,70255,22668,82642,251965⟩,
  ⟨8110,9657,34676,107715,69446,69453,22288,85425,253513⟩,
  ⟨9658,11743,33814,110625,67794,67735,21700,88923,255599⟩,
  ⟨11744,13716,32303,114497,64918,64724,20895,93600,262144⟩,
  ⟨13717,14931,31008,114498,61254,64000,20211,94285,262144⟩,
  ⟨14932,15760,31008,114497,58518,64000,19744,94751,262144⟩,
  ⟨15761,16360,31008,114497,56518,64000,19406,95089,262144⟩,
  ⟨16361,16811,31008,114498,55003,64000,19152,95344,262144⟩,
  ⟨16812,17157,31008,114497,53827,64000,18957,95538,262144⟩,
  ⟨17158,17431,31008,114498,52903,64000,18803,95693,262144⟩,
  ⟨17432,17649,31008,114497,52158,64000,18680,95815,262144⟩,
  ⟨17650,17825,31008,114498,51557,64000,18581,95915,262144⟩,
  ⟨17826,17967,31008,114498,51066,64000,18501,95995,262144⟩,
  ⟨17968,18084,31008,114497,50666,64000,18435,96060,262144⟩,
  ⟨18085,18180,31008,114497,50335,64000,18381,96114,262144⟩,
  ⟨18181,18260,31008,114498,50061,64000,18336,96160,262144⟩,
  ⟨18261,18286,31008,114428,49832,64000,18299,96127,262144⟩]

private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18286) :
    ∃ r : ListRate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : ListRate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18286) : ∃ r : ListRate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : ListRate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18286 ∧ 31008 ≤ r.x ∧ r.x ≤ 36798 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 114500 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18286 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65534 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18286) ∧
    r.wt d + 1600010 ≤ r.graph*(r.x-18286) ∧
    (r.c+1)*r.surface+114500 < 7500000000 ∧
    (r.c+1)*r.graph*(max 64000 r.surface) ≤ 519550000000000 ∧
    (r.x+d+2)*1000000 + r.wt d ≤ 51000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  have hr : r.x + d + 2 ≤ r.x + r.hi + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
  exact ⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
    (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩

include h in
theorem determinant {y : ℕ} (ha : r.alpha ≤ y) (hb : y ≤ r.beta) :
    y*y + 2*y + 10 ≤ r.c*(y-18286) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18286 + r.c*(y-18286) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18286 + r.c*(r.alpha-18286) = r.c*r.alpha := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h6 : y*y + r.alpha*r.beta ≤ y*r.alpha + y*r.beta := by
    have hm := Nat.mul_le_mul_left (r.beta-y) ha
    rw [Nat.sub_mul,Nat.sub_mul] at hm
    have h₁ := Nat.mul_le_mul_right r.alpha hb
    have h₂ := Nat.mul_le_mul_right y hb
    rw [mul_comm r.beta r.alpha] at h₁ hm
    rw [mul_comm r.beta y] at h₂ hm
    omega
  have h7 : r.c*y = y*r.alpha+y*r.beta+2*y := by rw [← he]; ring
  have h8 : r.c*r.alpha = r.alpha*r.alpha + r.alpha*r.beta + 2*r.alpha := by rw [← he]; ring
  omega

end Valid
end ListRate
end Aster71
end

section

noncomputable section

namespace Aster71.ListRate

private theorem interpolate_price {m c H h u t μ : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hcm : c ≤ m) (hh : h ≤ H)
    (hμ : h ≤ m*μ) (hprice : (u+H-t)*m ≤ c*H) :
    u+h-t ≤ c*μ := by
  apply le_of_mul_le_mul_right _ hm
  have h1 := mul_le_mul_of_nonneg_left hμ hc
  have h2 := mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
  linarith only [h1,h2,hprice]

namespace Valid

variable {r : ListRate} {d : ℕ} (h : r.Valid d)

include h in

theorem adjusted_cross {n μ u δ : ℝ}
    (hu : u ≤ 65534+d) (hn : n ≤ 262144) (hμ : 0 ≤ μ) (hle : μ ≤ 1)
    (hδ : 0 ≤ δ) (hfloor : u-2 ≤ n*μ)
    (hbulk : d ≤ 13500 → μ ≤ 1/3 → n*(1-μ) ≤ 178324+4*δ) :
    u-2 ≤ (r.cross:ℝ)*(μ+δ/120000) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩ := h.good
  rcases hcr with hfull | ⟨hsmall,hcross⟩
  · rw [hfull,Nat.cast_ofNat]
    linarith only [hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
  have hc : (r.cross:ℝ) = 178324+(65532+r.hi:ℝ) := by exact_mod_cast hcross
  have hl : (243438:ℝ) ≤ r.cross := by
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) r.hi]
  have ha : u-2 ≤ 65532+(r.hi:ℝ) := by
    have hd : (d:ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [hu,hd]
  have hx := mul_le_mul_of_nonneg_right hl hδ
  rcases le_or_gt μ (1/3) with hm|hm
  · have hb := hbulk (h.right.trans hsmall) hm
    have h₁ := mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
    have h₂ := mul_le_mul_of_nonneg_right hb hμ
    have h₃ := mul_le_mul_of_nonneg_right ha hμ
    have h₄ := mul_le_mul_of_nonneg_right hm hδ
    have h₅ := congrArg (fun v : ℝ => v*μ) hc
    linarith only [h₁,h₂,h₃,h₄,h₅,hx,hδ]
  · have hh : (r.hi:ℝ) ≤ 13500 := by exact_mod_cast hsmall
    linarith only [ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]

include h in
theorem miss {μ h' : ℝ}
    (hmax : h' ≤ 65534 + d) (hbound : h'-2 ≤ r.cross*μ) :
    (r.alpha : ℝ) + h' - 65532 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65532 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-2 ≤ (65532 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hp' : ((r.alpha : ℝ)+r.hi+2)*r.cross ≤ (r.c : ℝ)*(65532+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65530) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65534+d) (hcross : u-2 ≤ (r.cross:ℝ)*μ)
    (hminor : (r.c : ℝ)*(s-18286+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65533)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18286:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
  rw [Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
  have h1 := mul_le_mul_of_nonneg_left (h.miss hu hcross)
    (sub_nonneg.mpr (hs.trans hA))
  have h2 := congrArg (fun x : ℝ => x*(s-r.alpha)) he'
  linarith only [hminor,hl,h1,h2,hs,hA]

end Valid
end Aster71.ListRate
end
end

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

structure ListDistribution (f : ListFamily) where
  support : Finset K
  inside : support ⊆ f.labels
  weight : K → ℝ
  pos : ∀ z ∈ support, 0 ≤ weight z
  total : ∑ z ∈ support, weight z = 1
  atom : ∀ z ∈ support, 262144 * weight z ≤ 5

namespace ListDistribution

variable {f : ListFamily} (p : ListDistribution f) {s : Finset I}

def hit (i : I) := ∑ z ∈ p.support, if i ∈ f.hits z then p.weight z else 0

theorem hit_nonneg (i : I) : 0 ≤ p.hit i := by
  apply sum_nonneg
  intro z hz
  exact ite_nonneg (p.pos z hz) le_rfl

theorem hit_le (i : I) : p.hit i ≤ 1 := by
  rw [← p.total]
  apply sum_le_sum
  intro z hz
  split_ifs
  · exact le_rfl
  · exact p.pos z hz

theorem sum_hit (s : Finset I) :
    ∑ i ∈ s, p.hit i =
      ∑ z ∈ p.support, p.weight z * ((s ∩ f.hits z).card : ℝ) := by
  unfold hit
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter, show s.filter (fun i => i ∈ f.hits z) = s ∩ f.hits z by
    ext i; simp, sum_const, nsmul_eq_mul, mul_comm]

theorem except (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ 262144)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 5 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 5 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ 262144 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        have hn := mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α := ℝ) a)
        linarith only [p.atom z hy, hz, hn]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem hit_cap (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3)
    (z : K) (hz : z ∈ p.support) :
    (s ∩ f.hits z).card ≤ 178324 + 4*b.saving z := by
  have hs : ∑ j ∈ s ∩ f.hits z, p.hit j ≤ 131081 := by
    rw [p.sum_hit]
    have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 131076 z
      (by rw [← IRSProfile.card_index]; exact card_le_univ _) (by
        intro y hy hne
        have hd := f.pair_hits (p.inside hz) (p.inside hy) hne.symm
        rw [inter_assoc]
        exact (card_le_card (inter_subset_right (s₁ := s))).trans (hd.trans (by decide)))
    exact hh.trans_eq (by norm_num)
  have hf : ∀ j ∈ s ∩ f.hits z, (2:ℝ)/3 ≤ p.hit j := by
    intro j hj
    exact le_trans (by linarith only [hi]) (hmin j (mem_inter.mp hj).1)
  have hconst := (sum_le_sum hf).trans hs
  rw [sum_const,nsmul_eq_mul] at hconst
  have hu : (s ∩ f.hits z).card ≤ 196630 := by
    exact_mod_cast (show ((s ∩ f.hits z).card:ℝ) ≤ 196630 by linarith only [hconst])
  have ht : (s ∩ f.hits z).card ≤ (f.hits z).card := card_le_card inter_subset_right
  unfold ListFamily.Basis.saving
  omega

def credit (b : f.Basis) := ∑ z ∈ p.support, p.weight z * (b.saving z:ℝ)

theorem bulk (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3) :
    (s.card:ℝ)*(1-(1-p.hit i)) ≤ 178324+4*p.credit b := by
  rw [sub_sub_cancel]
  have h := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,p.sum_hit] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ z ∈ p.support, (p.weight z * 178324 + 4*(p.weight z * (b.saving z:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have hc : ((s ∩ f.hits z).card:ℝ) ≤ 178324 + 4*(b.saving z:ℝ) := by
        exact_mod_cast p.hit_cap b hd hmin hi z hz
      exact (mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total, one_mul]; rfl

theorem except_restricted (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ a + 83820)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 2 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ (a:ℝ) + 83820 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        linarith only [p.atom z hy, hz]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem reduced (b : Duo P1.node f.r s 131076) (hsz : s.card ≤ b.a + 83820) :
    ∑ i ∈ s, p.hit i ≤ (b.a : ℝ)+2 := by
  let v (y : K) := (s ∩ f.hits y).card
  rw [p.sum_hit]
  have singled : ∃ z : K, ∀ y, y ∈ p.support → y ≠ z → b.P ≠ f.g y*b.Q := by
    by_cases he : ∃ z ∈ p.support, b.P = f.g z*b.Q
    · obtain ⟨z,hz,hp⟩ := he
      refine ⟨z,fun y hy hne H => ?_⟩
      have hq : b.Q ≠ 0 := by
        intro h
        apply b.det_ne
        simp [hp,h]
      exact f.distinct (p.inside hy) (p.inside hz) hne
        (mul_right_cancel₀ hq (H.symm.trans hp))
    · exact ⟨0,fun y hy _ hp => he ⟨y,hy,hp⟩⟩
  obtain ⟨z,hz⟩ := singled
  apply p.except_restricted v b.a z
  · exact (card_le_card (inter_subset_left (s₁ := s) (s₂ := f.hits z))).trans hsz
  intro y hy hne
  have ht : v y ≤ (b.P-f.g y*b.Q).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    rw [eval_sub, eval_mul, f.mem_hits.mp hj, b.left i hi, sub_self]
  apply ht.trans
  apply (natDegree_sub_le ..).trans
  refine max_le b.fitL.num ?_
  rcases b.fitL.den with hq|hq
  · simp [hq]
  apply natDegree_mul_le.trans
  have := f.degree (p.inside hy)
  omega

theorem find_site (b : Duo P1.node f.r s 131076) (hs : s.Nonempty)
    (hsz : s.card ≤ b.a + 83820) :
    ∃ i ∈ s, 0 ≤ 1-p.hit i ∧
      (s.card:ℝ)-b.a-2 ≤ s.card*(1-p.hit i) ∧ (∀ j ∈ s, p.hit i ≤ p.hit j) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s p.hit hs
  refine ⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
  · have hx := (sum_le_sum hmin).trans (p.reduced b hsz)
    rw [sum_const,nsmul_eq_mul] at hx
    linarith only [hx]

theorem sum_base (i : I) (x y : ℝ) :
    ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then x else y) =
      x+(y-x)*(1-p.hit i) := by
  calc
    _ = ∑ z ∈ p.support, (p.weight z * y + (x-y)*
        (if i ∈ f.hits z then p.weight z else 0)) := by
      apply sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total]
      unfold hit
      ring

theorem minor_false (b : f.Basis) {r : ListRate} (hr : r.Valid b.d)
    (g : Duo P1.node f.r s 131076) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65534 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65534+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hsz : s.card ≤ g.a + 83820 := by have := b.range; omega
  obtain ⟨i,hi,hμ,hfloor,hmin⟩ := p.find_site g hs hsz
  have hu : (s.card : ℝ)-g.a ≤ 65534 + b.d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  have hn : (s.card : ℝ) ≤ 262144 := by
    exact_mod_cast (show s.card ≤ 262144 by rw [← IRSProfile.card_index]; exact card_le_univ _)
  have hδ : 0 ≤ p.credit b :=
    sum_nonneg (fun z hz => mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
  have hcross := hr.adjusted_cross hu hn hμ
    (by linarith only [p.hit_nonneg i]) hδ hfloor (fun hd => p.bulk b hd hmin)
  apply hr.impossible (s := (x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
  obtain ⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩ := hr.bounds
  have hbx : x₀ ≤ r.beta := hx₂.trans hβ.le
  have hbx' : (x₀:ℝ) ≤ r.beta := by exact_mod_cast hbx
  have hA : (A:ℝ)+g.a+65534 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65533 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  have hupper : (r.beta:ℝ) ≤ 120000 := by
    exact_mod_cast (show r.beta ≤ 120000 by omega)
  have hgap : (r.beta:ℝ)-x₀ ≤ 120000 := by
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) x₀]
  have hgain : (x₀:ℝ)-18286+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
      ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) := by
    calc
      _ ≤ (x₀:ℝ)-18286+(r.beta-x₀)*(1-p.hit i)+p.credit b := by
        linarith only [mul_le_mul_of_nonneg_right hgap hδ]
      _ = (∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then (x₀:ℝ)-18286
          else (r.beta:ℝ)-18286))+p.credit b := by rw [p.sum_base]; ring
      _ ≤ _ := by
        unfold credit
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
        have hbase (w : ℕ) : (w:ℝ)-18286+b.saving z ≤ ((w-b.heightDiscount z:ℕ):ℝ) := by
          have h : w + b.saving z ≤ w-b.heightDiscount z+18286 := by
            unfold ListFamily.Basis.heightDiscount
            have hh : b.saving z ≤ 18286 := (min_le_left ..).trans (Nat.sub_le ..)
            omega
          have h' := (Nat.cast_le (α:=ℝ)).mpr h
          rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
          linarith only [h']
        split_ifs <;> exact hbase _
  have hw := (mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
  push_cast at hw
  rw [Nat.cast_sub hbx] at hw
  linarith only [hw, hA']

end ListDistribution
end Aster71
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem proper_mix (p : Primitive V W b.d x t) (ht : 0 < t) :
    (b.shift ι u).mixQ ρ p.A p.B ≠ 0 := by
  let d := b.shift ι u
  exact p.mix_nonzero d ρ v h.fresh ht h.left h.right

end ListGeneric
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

theorem size_bound_list {k : ℕ} (hk : k=262144) (hx : x ≤ 65534) :
    196610+x < k+131076 := by omega

theorem price_bound_list {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=196610+x) :
    t+a+65534 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65534) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 131076) (A : ℕ),
      s.Nonempty ∧ A+g.a+65534 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 196610+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 196610+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound_list (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=196610+x) ha hb hq hn
  exact ⟨s,g,A,hs,price_bound_list hA,hG⟩

end ListGeneric
end Aster71
end
end
end
