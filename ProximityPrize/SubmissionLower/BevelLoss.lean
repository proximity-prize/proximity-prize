-- ListGraph02
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.BevelGridThree
set_option linter.all false

set_option autoImplicit false
set_option Elab.async true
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
    r.lo ≤ r.hi ∧ r.hi ≤ 18235 ∧
    31008 ≤ r.x ∧ r.x ≤ 36796 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 114500 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18235 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65536 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18235)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18235)+r.lo*r.lo ∧
    65534+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ (r.hi ≤ 13500 ∧ r.cross=178373+(65534+r.hi))) ∧
    (r.alpha+r.hi+2)*r.cross ≤ r.c*(65534+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18235) ∧
    r.wt r.lo + 1600010 ≤ r.graph*(r.x-18235) ∧
    (r.c+1)*r.surface+114500 < 7500000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 516000000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000 ∧
    r.wt r.lo + 21000000 ≤ (r.x-18235)*(r.surface+1190) ∧
    (r.c+1)*(r.surface+1190) ≤ 89000^2 ∧ r.surface ≤ 74786

instance (r : ListRate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List ListRate → Bool
  | l, [] => decide (18235 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List ListRate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18235) :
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
  ⟨0,2260,36470,96742,72945,73032,24380,72360,246167⟩,
  ⟨2261,2827,36330,97488,72663,72752,24181,73305,246734⟩,
  ⟨2828,3147,36250,97919,72503,72592,24072,73845,247054⟩,
  ⟨3148,3360,36197,98205,72397,72486,24000,74203,247267⟩,
  ⟨3361,3513,36158,98414,72320,72409,23949,74463,247420⟩,
  ⟨3514,3631,36129,98575,72261,72350,23910,74663,247538⟩,
  ⟨3632,3724,36105,98703,72214,72303,23879,74822,247631⟩,
  ⟨3725,3800,36086,98807,72176,72265,23854,74951,247707⟩,
  ⟨3801,3862,36070,98894,72143,72233,23834,75058,247769⟩,
  ⟨3863,3916,36057,98966,72117,72207,23816,75148,247823⟩,
  ⟨3917,3962,36045,99031,72093,72183,23801,75228,247869⟩,
  ⟨3963,4002,36035,99086,72073,72163,23788,75296,247909⟩,
  ⟨4003,4038,36026,99136,72055,72145,23777,75357,247945⟩,
  ⟨4039,4070,36018,99180,72039,72129,23766,75412,247977⟩,
  ⟨4071,4099,36010,99221,72024,72114,23757,75462,248006⟩,
  ⟨4100,4125,36004,99257,72011,72101,23749,75506,248032⟩,
  ⟨4126,4149,35998,99290,71999,72089,23741,75547,248056⟩,
  ⟨4150,4170,35992,99320,71988,72078,23734,75584,248077⟩,
  ⟨4171,4190,35987,99348,71978,72068,23728,75618,248097⟩,
  ⟨4191,4210,35982,99375,71968,72058,23721,75652,248117⟩,
  ⟨4211,4227,35978,99400,71959,72049,23716,75682,248134⟩,
  ⟨4228,4243,35974,99422,71951,72041,23711,75709,248150⟩,
  ⟨4244,4259,35970,99444,71943,72033,23706,75736,248166⟩,
  ⟨4260,4274,35966,99464,71935,72026,23701,75761,248181⟩,
  ⟨4275,4289,35962,99486,71928,72018,23696,75788,248196⟩,
  ⟨4290,4302,35959,99505,71921,72011,23692,75811,248209⟩,
  ⟨4303,4315,35956,99522,71915,72005,23688,75832,248222⟩,
  ⟨4316,4327,35952,99538,71908,71999,23684,75852,248234⟩,
  ⟨4328,4339,35949,99555,71902,71993,23680,75873,248246⟩,
  ⟨4340,4351,35947,99571,71897,71987,23676,75893,248258⟩,
  ⟨4352,4362,35944,99588,71891,71981,23673,75913,248269⟩,
  ⟨4363,4373,35941,99602,71885,71976,23669,75931,248280⟩,
  ⟨4374,4384,35938,99619,71880,71970,23666,75951,248291⟩,
  ⟨4385,4393,35935,99632,71874,71965,23663,75967,248300⟩,
  ⟨4394,4403,35933,99646,71870,71960,23660,75984,248310⟩,
  ⟨4404,4413,35931,99660,71865,71955,23657,76001,248320⟩,
  ⟨4414,4424,35928,99674,71860,71950,23653,76019,248331⟩,
  ⟨4425,4434,35925,99688,71854,71945,23650,76036,248341⟩,
  ⟨4435,4444,35923,99702,71849,71940,23647,76053,248351⟩,
  ⟨4445,4453,35920,99716,71844,71935,23644,76070,248360⟩,
  ⟨4454,4463,35918,99729,71840,71930,23641,76086,248370⟩,
  ⟨4464,4473,35916,99743,71835,71925,23638,76103,248380⟩,
  ⟨4474,4482,35913,99757,71830,71920,23635,76120,248389⟩,
  ⟨4483,4491,35911,99768,71825,71916,23632,76134,248398⟩,
  ⟨4492,4501,35909,99782,71821,71911,23629,76151,248408⟩,
  ⟨4502,4510,35906,99796,71816,71906,23626,76168,248417⟩,
  ⟨4511,4519,35904,99807,71811,71902,23623,76182,248426⟩,
  ⟨4520,4529,35901,99821,71806,71897,23620,76199,248436⟩,
  ⟨4530,4538,35899,99835,71801,71892,23617,76216,248445⟩,
  ⟨4539,4548,35897,99849,71797,71887,23614,76233,248455⟩,
  ⟨4549,4558,35894,99863,71792,71882,23611,76250,248465⟩,
  ⟨4559,4567,35891,99876,71786,71877,23608,76266,248474⟩,
  ⟨4568,4577,35889,99890,71782,71872,23605,76283,248484⟩,
  ⟨4578,4587,35887,99904,71777,71867,23602,76300,248494⟩,
  ⟨4588,4597,35884,99918,71771,71862,23599,76317,248504⟩,
  ⟨4598,4608,35881,99932,71766,71857,23595,76335,248515⟩,
  ⟨4609,4619,35878,99949,71761,71851,23592,76355,248526⟩,
  ⟨4620,4631,35876,99965,71755,71845,23588,76375,248538⟩,
  ⟨4632,4643,35872,99982,71749,71839,23584,76396,248550⟩,
  ⟨4644,4654,35869,99999,71743,71833,23581,76416,248561⟩,
  ⟨4655,4667,35866,100016,71737,71827,23577,76437,248574⟩,
  ⟨4668,4680,35863,100035,71731,71820,23573,76460,248587⟩,
  ⟨4681,4695,35859,100055,71724,71813,23568,76485,248602⟩,
  ⟨4696,4710,35855,100077,71716,71805,23563,76512,248617⟩,
  ⟨4711,4725,35851,100099,71709,71797,23559,76538,248632⟩,
  ⟨4726,4741,35847,100122,71701,71789,23554,76566,248648⟩,
  ⟨4742,4757,35843,100144,71692,71781,23549,76593,248664⟩,
  ⟨4758,4775,35839,100169,71684,71772,23543,76624,248682⟩,
  ⟨4776,4795,35834,100197,71675,71762,23537,76658,248702⟩,
  ⟨4796,4814,35829,100225,71664,71752,23531,76692,248721⟩,
  ⟨4815,4836,35823,100256,71654,71741,23524,76730,248743⟩,
  ⟨4837,4859,35817,100289,71643,71729,23517,76770,248766⟩,
  ⟨4860,4885,35811,100325,71630,71716,23509,76814,248792⟩,
  ⟨4886,4912,35804,100365,71616,71702,23501,76862,248819⟩,
  ⟨4913,4943,35796,100407,71602,71687,23491,76914,248850⟩,
  ⟨4944,4976,35788,100454,71585,71670,23481,76971,248883⟩,
  ⟨4977,5013,35778,100508,71567,71651,23470,77036,248920⟩,
  ⟨5014,5054,35768,100566,71547,71630,23457,77107,248961⟩,
  ⟨5055,5100,35756,100631,71524,71607,23443,77186,249007⟩,
  ⟨5101,5153,35743,100707,71498,71580,23427,77278,249060⟩,
  ⟨5154,5213,35727,100794,71468,71549,23409,77383,249120⟩,
  ⟨5214,5282,35709,100893,71434,71514,23388,77503,249189⟩,
  ⟨5283,5365,35688,101012,71394,71472,23363,77647,249272⟩,
  ⟨5366,5462,35663,101153,71345,71422,23334,77817,249369⟩,
  ⟨5463,5582,35633,101326,71287,71361,23298,78026,249489⟩,
  ⟨5583,5731,35595,101542,71213,71285,23254,78286,249638⟩,
  ⟨5732,5920,35546,101819,71119,71188,23199,78618,249827⟩,
  ⟨5921,6169,35482,102183,70996,71061,23127,79054,250076⟩,
  ⟨6170,6510,35395,102686,70827,70887,23030,79654,250417⟩,
  ⟨6511,7001,35269,103420,70583,70635,22894,80524,250908⟩,
  ⟨7002,7764,35073,104574,70206,70244,22690,81882,251671⟩,
  ⟨7765,9081,34735,106610,69556,69570,22360,84248,252988⟩,
  ⟨9082,11259,34048,109906,68238,68201,21815,88089,255166⟩,
  ⟨11260,13588,32579,114498,65435,65273,20968,93528,262144⟩,
  ⟨13589,14989,31008,114498,61278,64000,20179,94317,262144⟩,
  ⟨14990,15941,31008,114498,58143,64000,19643,94853,262144⟩,
  ⟨15942,16632,31008,114498,55838,64000,19254,95242,262144⟩,
  ⟨16633,17155,31008,114498,54076,64000,18959,95537,262144⟩,
  ⟨17156,17566,31008,114498,52692,64000,18728,95768,262144⟩,
  ⟨17567,17892,31008,114498,51575,64000,18544,95952,262144⟩,
  ⟨17893,18157,31008,114498,50670,64000,18395,96101,262144⟩,
  ⟨18158,18235,31008,114498,49922,64000,18351,96145,262144⟩]

set_option maxHeartbeats 5000000 in
private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18235) :
    ∃ r : ListRate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : ListRate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18235) : ∃ r : ListRate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : ListRate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18235 ∧ 31008 ≤ r.x ∧ r.x ≤ 36796 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 114500 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18235 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65536 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18235) ∧
    r.wt d + 1600010 ≤ r.graph*(r.x-18235) ∧
    (r.c+1)*r.surface+114500 < 7500000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 516000000000000 ∧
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
    y*y + 2*y + 10 ≤ r.c*(y-18235) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18235 + r.c*(y-18235) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18235 + r.c*(r.alpha-18235) = r.c*r.alpha := by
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
    (hu : u ≤ 65536+d) (hn : n ≤ 262144) (hμ : 0 ≤ μ) (hle : μ ≤ 1)
    (hδ : 0 ≤ δ) (hfloor : u-2 ≤ n*μ)
    (hbulk : d ≤ 13500 → μ ≤ 1/3 → n*(1-μ) ≤ 178373+4*δ) :
    u-2 ≤ (r.cross:ℝ)*(μ+δ/120000) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩ := h.good
  rcases hcr with hfull | ⟨hsmall,hcross⟩
  · rw [hfull,Nat.cast_ofNat]
    linarith only [hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
  have hc : (r.cross:ℝ) = 178373+(65534+r.hi:ℝ) := by exact_mod_cast hcross
  have hl : (243447:ℝ) ≤ r.cross := by
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) r.hi]
  have ha : u-2 ≤ 65534+(r.hi:ℝ) := by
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
    (hmax : h' ≤ 65536 + d) (hbound : h'-2 ≤ r.cross*μ) :
    (r.alpha : ℝ) + h' - 65534 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65534 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-2 ≤ (65534 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hp' : ((r.alpha : ℝ)+r.hi+2)*r.cross ≤ (r.c : ℝ)*(65534+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65532) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65536+d) (hcross : u-2 ≤ (r.cross:ℝ)*μ)
    (hminor : (r.c : ℝ)*(s-18235+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65535)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18235:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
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
    (s ∩ f.hits z).card ≤ 178373 + 4*b.saving z := by
  have hs : ∑ j ∈ s ∩ f.hits z, p.hit j ≤ 131077 := by
    rw [p.sum_hit]
    have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 131072 z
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
    (s.card:ℝ)*(1-(1-p.hit i)) ≤ 178373+4*p.credit b := by
  rw [sub_sub_cancel]
  have h := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,p.sum_hit] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ z ∈ p.support, (p.weight z * 178373 + 4*(p.weight z * (b.saving z:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have hc : ((s ∩ f.hits z).card:ℝ) ≤ 178373 + 4*(b.saving z:ℝ) := by
        exact_mod_cast p.hit_cap b hd hmin hi z hz
      exact (mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total, one_mul]; rfl

theorem except_restricted (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ a + 83771)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 2 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ (a:ℝ) + 83771 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        linarith only [p.atom z hy, hz]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem reduced (b : Duo P1.node f.r s 131072) (hsz : s.card ≤ b.a + 83771) :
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

theorem find_site (b : Duo P1.node f.r s 131072) (hs : s.Nonempty)
    (hsz : s.card ≤ b.a + 83771) :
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
    (g : Duo P1.node f.r s 131072) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65536 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65536+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hsz : s.card ≤ g.a + 83771 := by have := b.range; omega
  obtain ⟨i,hi,hμ,hfloor,hmin⟩ := p.find_site g hs hsz
  have hu : (s.card : ℝ)-g.a ≤ 65536 + b.d := by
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
  have hA : (A:ℝ)+g.a+65536 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65535 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  have hupper : (r.beta:ℝ) ≤ 120000 := by
    exact_mod_cast (show r.beta ≤ 120000 by omega)
  have hgap : (r.beta:ℝ)-x₀ ≤ 120000 := by
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) x₀]
  have hgain : (x₀:ℝ)-18235+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
      ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) := by
    calc
      _ ≤ (x₀:ℝ)-18235+(r.beta-x₀)*(1-p.hit i)+p.credit b := by
        linarith only [mul_le_mul_of_nonneg_right hgap hδ]
      _ = (∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then (x₀:ℝ)-18235
          else (r.beta:ℝ)-18235))+p.credit b := by rw [p.sum_base]; ring
      _ ≤ _ := by
        unfold credit
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
        have hbase (w : ℕ) : (w:ℝ)-18235+b.saving z ≤ ((w-b.heightDiscount z:ℕ):ℝ) := by
          have h : w + b.saving z ≤ w-b.heightDiscount z+18235 := by
            unfold ListFamily.Basis.heightDiscount
            have hh : b.saving z ≤ 18235 := (min_le_left ..).trans (Nat.sub_le ..)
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

theorem size_bound_list {k : ℕ} (hk : k=262144) (hx : x ≤ 65536) :
    196608+x < k+131072 := by omega

theorem price_bound_list {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=196608+x) :
    t+a+65536 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65536) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 131072) (A : ℕ),
      s.Nonempty ∧ A+g.a+65536 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 196608+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 196608+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound_list (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=196608+x) ha hb hq hn
  exact ⟨s,g,A,hs,price_bound_list hA,hG⟩

end ListGeneric
end Aster71
end
end
