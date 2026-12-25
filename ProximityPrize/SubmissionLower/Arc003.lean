-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc002
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false

/- AsterFeed71 -/
section
/-! Turning a denominator-cleared Taylor stream of the value coordinate into
the two streams of the shifted interpolation problem. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c : ℕ} {w : σ → ℕ}

def defect (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) (P Q : Polynomial E) :=
  ofFn n fun i => D^i.val * MvPolynomial.C (P.coeff i) -
    ∑ j ∈ antidiagonal i.val, (D^j.1 * MvPolynomial.C (Q.coeff j.1)) * G j.2

theorem defect_cap (hD : WeightCap w c D)
    (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) (P Q : Polynomial E)
    (i : ℕ) (hi : i < n) :
    WeightCap w (i*c+c) ((defect D G n P Q).coeff i) := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi]
  refine (WeightCap.mono ((hD.pow i).mul (WeightCap.const _)) (by omega)).sub ?_
  refine WeightCap.sum fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  have h := ((hD.pow j.1).mul (WeightCap.const (Q.coeff j.1))).mul (hG j.2 (by omega))
  exact h.mono (by rw [add_zero,←add_assoc,←add_mul,he])

theorem defect_eval (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    {A : Polynomial F} (hG : ∀ i < n, φ (G i) = (φ D)^i * A.coeff i)
    (P Q : Polynomial E) (i : ℕ) (hi : i < n) :
    φ ((defect D G n P Q).coeff i) =
      (φ D)^i * (P.map ρ - Q.map ρ*A).coeff i := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
    coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
  apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
  refine sum_congr rfl fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  rw [map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,← he,pow_add]
  ring

namespace Family.Basis

def sourceL (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.P) (translate ι u b.Q)

def sourceR (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.R) (translate ι u b.S)

theorem source_budget (b : f.Basis) (ι : K →+* E) (u : E)
    (hD : WeightCap w c D) (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) :
    Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n) :=
  ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩

theorem source_sample (b : f.Basis) (ι : K →+* E) (u : E) (z : K) {j : σ → E}
    (hD : MvPolynomial.eval j D ≠ 0)
    (hG : ∀ i < n, MvPolynomial.eval j (G i) =
      (MvPolynomial.eval j D)^i * (translate ι u (f.g z)).coeff i) :
    b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j := by
  have H (P Q : Polynomial K) (i : ℕ) (hi : i < n) :
      MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
      (MvPolynomial.eval j D)^i * (translate ι u (P-f.g z*Q)).coeff i := by
    have hh := defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c => MvPolynomial.eval_C c) hG
      (translate ι u P) (translate ι u Q) i hi
    rw [Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
      ←translate_mul,←translate_sub] at hh
    exact hh
  exact ⟨hD,H _ _,H _ _⟩

end Family.Basis
end Aster71
end
end

/- AsterRate71 -/
section
/-! Common integer windows for the scalar and regular graph determinant estimates. -/

set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Aster71

structure Rate where
  lo : ℕ
  hi : ℕ
  x : ℕ
  c : ℕ
  surface : ℕ
  graph : ℕ
  alpha : ℕ
  beta : ℕ
  cross : ℕ

namespace Rate

def wt (r : Rate) (d : ℕ) := r.x*r.x + 2*r.x - d*d

def Good (r : Rate) : Prop :=
    r.lo ≤ r.hi ∧ r.hi ≤ 18671 ∧
    31008 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 116980 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18671 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65071 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18671)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18671)+r.lo*r.lo ∧
    65069+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ 132007*r.cross ≤ (r.cross-(65069+r.hi))^2) ∧
    (r.alpha+r.hi+2)*r.cross ≤ r.c*(65069+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18671) ∧
    r.wt r.lo + 1600010 ≤ r.graph*(r.x-18671) ∧
    (r.c+1)*r.surface+116980 < 7744000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 562300000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000 ∧
    r.wt r.lo + 21000000 ≤ (r.x-18671)*(r.surface+1190) ∧
    (r.c+1)*(r.surface+1190) ≤ 89000^2

instance (r : Rate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List Rate → Bool
  | l, [] => decide (18671 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List Rate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18671) :
    ∃ r : Rate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi := by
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

private def rateBlock0 : List Rate := [
  ⟨0,2544,37236,100565,74689,74775,24776,75787,248864⟩,
  ⟨2545,3185,37236,101511,74340,74426,24541,76968,249871⟩,
  ⟨3186,3546,37113,102053,74141,74228,24412,77639,250438⟩,
  ⟨3547,3787,37047,102417,74009,74096,24327,78088,250817⟩,
  ⟨3788,3961,36999,102686,73912,73999,24267,78417,251090⟩,
  ⟨3962,4094,36962,102889,73838,73926,24221,78666,251298⟩,
  ⟨4095,4200,36933,103053,73779,73867,24185,78866,251464⟩,
  ⟨4201,4287,36909,103187,73731,73819,24155,79030,251601⟩,
  ⟨4288,4361,36888,103302,73691,73778,24130,79170,251717⟩,
  ⟨4362,4424,36871,103400,73655,73743,24109,79289,251816⟩,
  ⟨4425,4477,36856,103484,73625,73713,24091,79391,251899⟩,
  ⟨4478,4524,36843,103557,73599,73687,24075,79480,251972⟩,
  ⟨4525,4566,36831,103622,73575,73664,24061,79559,252038⟩,
  ⟨4567,4605,36820,103684,73554,73642,24048,79634,252099⟩,
  ⟨4606,4639,36811,103737,73535,73623,24037,79698,252153⟩,
  ⟨4640,4672,36802,103788,73517,73605,24026,79760,252204⟩,
  ⟨4673,4702,36793,103836,73500,73588,24016,79818,252251⟩,
  ⟨4703,4729,36786,103878,73485,73573,24007,79869,252294⟩,
  ⟨4730,4754,36779,103918,73471,73559,23999,79917,252333⟩,
  ⟨4755,4778,36772,103955,73457,73546,23991,79962,252370⟩,
  ⟨4779,4801,36766,103991,73445,73533,23983,80006,252406⟩,
  ⟨4802,4822,36760,104025,73433,73521,23976,80047,252439⟩,
  ⟨4823,4841,36754,104056,73421,73510,23970,80084,252469⟩,
  ⟨4842,4860,36749,104085,73411,73500,23964,80119,252499⟩,
  ⟨4861,4880,36744,104116,73401,73489,23957,80157,252530⟩,
  ⟨4881,4898,36739,104144,73390,73479,23951,80191,252558⟩,
  ⟨4899,4915,36734,104173,73380,73469,23946,80225,252585⟩,
  ⟨4916,4932,36729,104198,73371,73460,23940,80256,252612⟩,
  ⟨4933,4949,36724,104227,73362,73450,23935,80290,252638⟩,
  ⟨4950,4966,36720,104252,73352,73441,23929,80321,252665⟩,
  ⟨4967,4982,36715,104278,73343,73432,23924,80352,252690⟩,
  ⟨4983,4997,36711,104303,73334,73423,23919,80382,252713⟩,
  ⟨4998,5012,36707,104326,73326,73415,23914,80410,252737⟩,
  ⟨5013,5028,36702,104352,73318,73406,23909,80441,252762⟩,
  ⟨5029,5044,36698,104377,73309,73397,23904,80471,252787⟩,
  ⟨5045,5061,36693,104403,73300,73388,23898,80503,252814⟩,
  ⟨5062,5076,36689,104428,73290,73379,23893,80533,252837⟩,
  ⟨5077,5092,36684,104454,73282,73370,23888,80564,252862⟩,
  ⟨5093,5108,36680,104480,73273,73361,23883,80595,252887⟩,
  ⟨5109,5124,36675,104505,73264,73352,23878,80625,252912⟩,
  ⟨5125,5141,36671,104531,73254,73343,23872,80657,252939⟩,
  ⟨5142,5157,36666,104557,73245,73334,23867,80688,252964⟩,
  ⟨5158,5175,36661,104585,73235,73324,23861,80722,252992⟩,
  ⟨5176,5193,36656,104614,73225,73314,23855,80757,253020⟩,
  ⟨5194,5210,36651,104642,73215,73304,23850,80790,253047⟩,
  ⟨5211,5228,36646,104671,73205,73294,23844,80825,253075⟩,
  ⟨5229,5247,36641,104702,73194,73283,23838,80862,253105⟩,
  ⟨5248,5268,36635,104734,73183,73272,23831,80901,253138⟩,
  ⟨5269,5290,36629,104768,73171,73260,23824,80942,253172⟩,
  ⟨5291,5312,36623,104805,73158,73247,23817,80986,253206⟩,
  ⟨5313,5335,36616,104842,73145,73234,23810,81030,253242⟩,
  ⟨5336,5360,36609,104882,73131,73220,23802,81078,253282⟩,
  ⟨5361,5385,36602,104922,73116,73206,23794,81126,253321⟩,
  ⟨5386,5412,36595,104965,73101,73191,23785,81178,253363⟩,
  ⟨5413,5442,36586,105014,73085,73174,23776,81236,253410⟩,
  ⟨5443,5475,36577,105066,73067,73156,23765,81299,253461⟩,
  ⟨5476,5510,36567,105123,73047,73136,23754,81367,253516⟩,
  ⟨5511,5549,36556,105187,73025,73114,23742,81443,253577⟩,
  ⟨5550,5592,36544,105256,73001,73090,23728,81526,253645⟩,
  ⟨5593,5639,36531,105331,72974,73064,23713,81616,253718⟩,
  ⟨5640,5691,36516,105417,72944,73034,23697,81718,253799⟩,
  ⟨5692,5751,36500,105513,72911,73001,23678,81833,253893⟩,
  ⟨5752,5819,36480,105625,72873,72962,23657,81966,254000⟩,
  ⟨5820,5897,36458,105753,72828,72918,23633,82118,254121⟩,
  ⟨5898,5989,36433,105901,72777,72867,23604,82295,254265⟩,
  ⟨5990,6098,36402,106081,72715,72805,23571,82508,254436⟩,
  ⟨6099,6229,36365,106297,72640,72731,23531,82764,254640⟩,
  ⟨6230,6392,36319,106567,72549,72639,23482,83083,254895⟩,
  ⟨6393,6598,36261,106907,72435,72523,23420,83485,255217⟩,
  ⟨6599,6757,36184,107124,72288,72370,23359,83763,255465⟩,
  ⟨6758,6886,36124,107299,72170,72249,23310,83987,255666⟩,
  ⟨6887,6992,36073,107445,72072,72148,23270,84173,255832⟩,
  ⟨6993,7080,36581,107567,71990,72080,23237,84328,255969⟩,
  ⟨7081,7156,36546,107674,71919,72008,23209,84463,256088⟩,
  ⟨7157,7224,36516,107768,71856,71946,23184,84582,256194⟩,
  ⟨7225,7283,36488,107852,71800,71890,23162,84688,256286⟩,
  ⟨7284,7336,36464,107927,71750,71840,23143,84782,256368⟩,
  ⟨7337,7385,36443,107995,71705,71795,23125,84868,256445⟩,
  ⟨7386,7429,36422,108058,71663,71753,23109,84947,256513⟩,
  ⟨7430,7470,36404,108116,71625,71715,23094,85020,256577⟩,
  ⟨7471,7508,36387,108170,71589,71680,23080,85088,256637⟩,
  ⟨7509,7542,36371,108220,71556,71647,23068,85150,256690⟩,
  ⟨7543,7575,36356,108265,71526,71617,23056,85207,256741⟩,
  ⟨7576,7606,36342,108309,71497,71588,23045,85262,256789⟩,
  ⟨7607,7634,36329,108350,71470,71560,23035,85313,256833⟩,
  ⟨7635,7661,36317,108388,71445,71535,23025,85361,256875⟩,
  ⟨7662,7686,36305,108424,71421,71511,23016,85406,256914⟩,
  ⟨7687,7708,36294,108456,71400,71489,23008,85446,256948⟩,
  ⟨7709,7730,36284,108487,71380,71469,23000,85485,256983⟩,
  ⟨7731,7750,36275,108516,71361,71449,22993,85521,257014⟩,
  ⟨7751,7769,36266,108543,71343,71431,22986,85555,257043⟩,
  ⟨7770,7786,36258,108567,71327,71414,22980,85585,257070⟩,
  ⟨7787,7803,36250,108590,71312,71398,22974,85614,257096⟩,
  ⟨7804,7819,36243,108613,71297,71383,22968,85643,257121⟩,
  ⟨7820,7835,36235,108636,71282,71368,22962,85672,257146⟩,
  ⟨7836,7850,36228,108657,71268,71353,22957,85698,257170⟩,
  ⟨7851,7863,36222,108677,71255,71339,22952,85723,257190⟩,
  ⟨7864,7877,36216,108695,71243,71327,22947,85746,257212⟩,
  ⟨7878,7891,36209,108715,71230,71314,22942,85771,257234⟩,
  ⟨7892,7903,36203,108733,71218,71301,22938,85793,257252⟩,
  ⟨7904,7914,36198,108750,71207,71290,22934,85814,257269⟩,
  ⟨7915,7925,36193,108765,71197,71280,22930,85833,257287⟩,
  ⟨7926,7936,36188,108781,71187,71270,22926,85853,257304⟩,
  ⟨7937,7947,36183,108796,71177,71259,22922,85872,257321⟩,
  ⟨7948,7958,36178,108811,71167,71249,22918,85891,257338⟩,
  ⟨7959,7969,36173,108827,71157,71239,22914,85911,257355⟩,
  ⟨7970,7978,36168,108842,71147,71228,22911,85929,257369⟩,
  ⟨7979,7987,36164,108854,71139,71220,22908,85944,257383⟩,
  ⟨7988,7995,36160,108866,71131,71212,22905,85959,257396⟩,
  ⟨7996,8004,36156,108879,71123,71204,22902,85975,257410⟩,
  ⟨8005,8012,36152,108891,71115,71195,22899,85990,257422⟩,
  ⟨8013,8020,36148,108902,71108,71188,22896,86004,257435⟩,
  ⟨8021,8028,36145,108912,71101,71180,22893,86017,257447⟩,
  ⟨8029,8037,36141,108925,71093,71173,22890,86033,257461⟩,
  ⟨8038,8045,36137,108937,71085,71164,22887,86048,257473⟩,
  ⟨8046,8053,36133,108948,71078,71157,22884,86062,257486⟩,
  ⟨8054,8062,36129,108960,71070,71149,22881,86077,257500⟩,
  ⟨8063,8070,36125,108972,71062,71140,22878,86092,257512⟩,
  ⟨8071,8077,36122,108983,71055,71133,22876,86105,257523⟩,
  ⟨8078,8085,36118,108994,71048,71126,22873,86119,257536⟩,
  ⟨8086,8092,36115,109004,71041,71118,22870,86132,257547⟩,
  ⟨8093,8099,36111,109015,71034,71112,22868,86145,257558⟩,
  ⟨8100,8106,36108,109024,71028,71105,22865,86157,257569⟩,
  ⟨8107,8113,36105,109035,71021,71098,22863,86170,257579⟩,
  ⟨8114,8119,36102,109044,71015,71092,22861,86181,257589⟩,
  ⟨8120,8126,36099,109053,71009,71086,22858,86193,257600⟩,
  ⟨8127,8133,36095,109064,71002,71079,22856,86206,257611⟩,
  ⟨8134,8139,36092,109073,70996,71072,22854,86217,257620⟩,
  ⟨8140,8147,36089,109083,70990,71067,22851,86230,257632⟩,
  ⟨8148,8153,36086,109093,70983,71059,22849,86242,257642⟩,
  ⟨8154,8161,36083,109103,70977,71053,22846,86255,257654⟩,
  ⟨8162,8167,36079,109113,70970,71045,22844,86267,257664⟩,
  ⟨8168,8175,36076,109123,70964,71039,22841,86280,257676⟩,
  ⟨8176,8181,36073,109133,70957,71032,22839,86292,257685⟩,
  ⟨8182,8187,36070,109143,70951,71026,22837,86304,257695⟩,
  ⟨8188,8195,36067,109152,70945,71020,22834,86316,257707⟩,
  ⟨8196,8201,36063,109163,70938,71012,22832,86329,257716⟩,
  ⟨8202,8208,36060,109172,70932,71006,22829,86341,257727⟩,
  ⟨8209,8215,36057,109181,70926,71000,22827,86352,257738⟩,
  ⟨8216,8221,36054,109192,70919,70993,22825,86365,257748⟩,
  ⟨8222,8228,36051,109201,70913,70987,22822,86377,257758⟩,
  ⟨8229,8234,36048,109210,70907,70980,22820,86388,257768⟩,
  ⟨8235,8241,36045,109220,70901,70974,22818,86400,257779⟩,
  ⟨8242,8248,36041,109230,70894,70967,22815,86413,257790⟩,
  ⟨8249,8255,36038,109240,70888,70961,22813,86425,257801⟩,
  ⟨8256,8262,36035,109250,70881,70954,22810,86438,257811⟩,
  ⟨8263,8269,36031,109261,70874,70947,22808,86451,257822⟩,
  ⟨8270,8276,36028,109270,70868,70940,22805,86463,257833⟩,
  ⟨8277,8283,36025,109281,70861,70933,22803,86476,257844⟩,
  ⟨8284,8291,36021,109292,70854,70926,22800,86490,257857⟩,
  ⟨8292,8298,36018,109303,70847,70918,22798,86503,257867⟩,
  ⟨8299,8306,36014,109314,70840,70911,22795,86517,257880⟩,
  ⟨8307,8314,36010,109326,70832,70903,22792,86532,257892⟩,
  ⟨8315,8322,36007,109337,70825,70896,22789,86546,257905⟩,
  ⟨8323,8329,36003,109349,70817,70888,22787,86560,257916⟩,
  ⟨8330,8337,35999,109360,70810,70881,22784,86574,257928⟩]

private def rateBlock1 : List Rate := [
  ⟨8338,8345,35996,109371,70803,70873,22781,86588,257941⟩,
  ⟨8346,8354,35992,109383,70795,70865,22778,86603,257955⟩,
  ⟨8355,8363,35987,109397,70786,70856,22775,86620,257969⟩,
  ⟨8364,8372,35983,109411,70777,70847,22772,86637,257983⟩,
  ⟨8373,8380,35979,109423,70769,70838,22769,86652,257995⟩,
  ⟨8381,8389,35975,109436,70761,70830,22766,86668,258009⟩,
  ⟨8390,8398,35970,109450,70752,70821,22763,86685,258023⟩,
  ⟨8399,8408,35966,109462,70744,70812,22759,86701,258039⟩,
  ⟨8409,8418,35961,109477,70734,70802,22756,86719,258054⟩,
  ⟨8419,8429,35956,109493,70724,70792,22752,86739,258071⟩,
  ⟨8430,8440,35951,109510,70713,70781,22748,86760,258089⟩,
  ⟨8441,8451,35946,109525,70703,70770,22744,86779,258106⟩,
  ⟨8452,8463,35940,109542,70692,70758,22740,86800,258124⟩,
  ⟨8464,8475,35934,109561,70680,70746,22736,86823,258143⟩,
  ⟨8476,8488,35928,109580,70668,70734,22732,86846,258163⟩,
  ⟨8489,8501,35922,109598,70656,70721,22727,86869,258184⟩,
  ⟨8502,8515,35916,109618,70643,70708,22722,86894,258205⟩,
  ⟨8516,8529,35909,109640,70629,70693,22717,86921,258227⟩,
  ⟨8530,8544,35902,109662,70615,70679,22712,86948,258250⟩,
  ⟨8545,8559,35894,109685,70600,70664,22707,86976,258274⟩,
  ⟨8560,8576,35887,109709,70585,70648,22701,87006,258300⟩,
  ⟨8577,8594,35878,109735,70568,70631,22695,87038,258328⟩,
  ⟨8595,8613,35869,109763,70550,70612,22688,87073,258358⟩,
  ⟨8614,8632,35860,109793,70531,70593,22682,87109,258387⟩,
  ⟨8633,8652,35850,109822,70512,70573,22675,87145,258419⟩,
  ⟨8653,8675,35840,109853,70492,70552,22667,87184,258454⟩,
  ⟨8676,8698,35829,109889,70469,70528,22659,87228,258490⟩,
  ⟨8699,8722,35817,109925,70446,70504,22651,87272,258527⟩,
  ⟨8723,8749,35805,109964,70421,70479,22642,87320,258569⟩,
  ⟨8750,8777,35791,110006,70394,70451,22632,87372,258613⟩,
  ⟨8778,8809,35777,110052,70365,70421,22621,87429,258663⟩,
  ⟨8810,8843,35760,110103,70332,70387,22610,87491,258716⟩,
  ⟨8844,8880,35743,110158,70297,70351,22597,87559,258773⟩,
  ⟨8881,8921,35724,110218,70259,70311,22583,87633,258837⟩,
  ⟨8922,8966,35702,110285,70216,70267,22568,87715,258907⟩,
  ⟨8967,9017,35678,110361,70168,70218,22551,87808,258986⟩,
  ⟨9018,9073,35651,110446,70114,70162,22532,87912,259073⟩,
  ⟨9074,9136,35622,110539,70055,70100,22511,88026,259171⟩,
  ⟨9137,9206,35588,110646,69987,70030,22488,88156,259280⟩,
  ⟨9207,9286,35550,110766,69911,69952,22461,88303,259405⟩,
  ⟨9287,9378,35506,110906,69823,69861,22431,88473,259548⟩,
  ⟨9379,9486,35455,111068,69721,69755,22395,88671,259715⟩,
  ⟨9487,9614,35394,111263,69599,69629,22354,88907,259914⟩,
  ⟨9615,9767,35321,111497,69453,69478,22304,89191,260152⟩,
  ⟨9768,9953,35231,111785,69274,69293,22245,89538,260441⟩,
  ⟨9954,10185,35120,112144,69052,69063,22172,89970,260801⟩,
  ⟨10186,10481,34978,112609,68767,68767,22080,90527,261260⟩,
  ⟨10482,10875,34789,113231,68389,68376,21960,91269,261871⟩,
  ⟨10876,11549,34526,114109,67863,67829,21800,92307,262144⟩,
  ⟨11550,12914,34042,115760,66895,66823,21520,94238,262144⟩,
  ⟨12915,14463,32914,116978,64639,64467,21025,95951,262144⟩,
  ⟨14464,15477,31338,116978,61487,64000,20463,96513,262144⟩,
  ⟨15478,16194,31009,116978,59035,64000,20066,96910,262144⟩,
  ⟨16195,16727,31009,116978,57195,64000,19771,97205,262144⟩,
  ⟨16728,17135,31009,116978,55772,64000,19545,97431,262144⟩,
  ⟨17136,17455,31009,116978,54652,64000,19368,97608,262144⟩,
  ⟨17456,17709,31009,116978,53755,64000,19227,97749,262144⟩,
  ⟨17710,17915,31009,116978,53031,64000,19113,97863,262144⟩,
  ⟨17916,18083,31009,116978,52436,64000,19020,97956,262144⟩,
  ⟨18084,18220,31009,116978,51946,64000,18944,98032,262144⟩,
  ⟨18221,18334,31009,116978,51543,64000,18881,98095,262144⟩,
  ⟨18335,18430,31009,116978,51205,64000,18828,98148,262144⟩,
  ⟨18431,18509,31009,116978,50919,64000,18784,98192,262144⟩,
  ⟨18510,18576,31009,116978,50683,64000,18747,98229,262144⟩,
  ⟨18577,18632,31009,116978,50481,64000,18716,98260,262144⟩,
  ⟨18633,18671,31009,116978,50312,64000,18690,98286,262144⟩]

private def table : List Rate := rateBlock0 ++ rateBlock1

set_option maxHeartbeats 6000000 in
private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18671) :
    ∃ r : Rate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : Rate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18671) : ∃ r : Rate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : Rate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18671 ∧ 31008 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 116980 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18671 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65071 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem tight : r.c+2 ≤ 116980 := h.good.2.2.2.2.2.1

include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem fresh_cost : r.wt d + 21000000 ≤ (r.x-18671)*(r.surface+1190) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  exact (Nat.add_le_add_right hw _).trans hp.1

include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem pole_product : (r.c+1)*(r.surface+1190) ≤ 89000^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  exact hp.2

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18671) ∧
    r.wt d + 1600010 ≤ r.graph*(r.x-18671) ∧
    (r.c+1)*r.surface+116980 < 7744000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 562300000000000 ∧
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
    y*y + 2*y + 10 ≤ r.c*(y-18671) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18671 + r.c*(y-18671) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18671 + r.c*(r.alpha-18671) = r.c*r.alpha := by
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
end Rate
end Aster71
end

/- AsterMiss71 -/
section
/-! The crossing bound for the weighted miss fraction, and the terminal
inequality excluding the rectangular Taylor minor with additional order. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section

namespace Aster71.Rate

private theorem after_cross {n m H D μ : ℝ}
    (hm : 0 < m) (hh : H ≤ m) (hn : m < n)
    (hc : D*m ≤ (m-H)^2) (hμ : n*(1-μ)^2 ≤ D) :
    H ≤ m*μ := by
  by_contra! h
  have h₁ : m-H < m*(1-μ) := by linarith only [h]
  have h₂ : (m-H)^2 < (m*(1-μ))^2 :=
    pow_lt_pow_left₀ h₁ (by linarith only [hh]) (by decide)
  have h₃ := mul_le_mul_of_nonneg_right hn.le (sq_nonneg (1-μ))
  have h₄ := mul_le_mul_of_nonneg_right (h₃.trans hμ) hm.le
  linarith only [h₂,h₄,hc]

private theorem interpolate_price {m c H h u t μ : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hcm : c ≤ m) (hh : h ≤ H)
    (hμ : h ≤ m*μ) (hprice : (u+H-t)*m ≤ c*H) :
    u+h-t ≤ c*μ := by
  apply le_of_mul_le_mul_right _ hm
  have h1 := mul_le_mul_of_nonneg_left hμ hc
  have h2 := mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
  linarith only [h1,h2,hprice]

namespace Valid

variable {r : Rate} {d : ℕ} (h : r.Valid d)

include h in
theorem miss {n μ h' : ℝ}
    (hmax : h' ≤ 65071 + d) (hn : n ≤ 262144) (hnn : 0 ≤ μ)
    (hfloor : h'-2 ≤ n*μ) (hpair : n*(1-μ)^2 ≤ 132007) :
    (r.alpha : ℝ) + h' - 65069 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65069 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-2 ≤ (65069 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hbound : h'-2 ≤ r.cross*μ := by
    rcases le_or_gt n (r.cross : ℝ) with h₁|h₁
    · exact hfloor.trans (mul_le_mul_of_nonneg_right h₁ hnn)
    apply hh'.trans
    apply after_cross hm hm' h₁ _ hpair
    rcases hcr with H|H
    · have hx : (r.cross : ℝ) = 262144 := by exact_mod_cast H
      linarith only [hn,h₁,hx]
    have hc : 132007*(r.cross : ℝ) ≤ ((r.cross - (65069 + r.hi) : ℕ) : ℝ)^2 := by
      exact_mod_cast H
    rw [Nat.cast_sub hh,Nat.cast_add,Nat.cast_ofNat] at hc
    exact hc
  have hp' : ((r.alpha : ℝ)+r.hi+2)*r.cross ≤ (r.c : ℝ)*(65069+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65067) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {n μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65071+d)
    (hn : n ≤ 262144) (hμ : 0 ≤ μ)
    (hfloor : u-2 ≤ n*μ) (hpair : n*(1-μ)^2 ≤ 132007)
    (hminor : (r.c : ℝ)*(s-18671+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65070)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18671:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
  rw [Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
  have h1 := mul_le_mul_of_nonneg_left (h.miss hu hn hμ hfloor hpair)
    (sub_nonneg.mpr (hs.trans hA))
  have h2 := congrArg (fun x : ℝ => x*(s-r.alpha)) he'
  linarith only [hminor,hl,h1,h2,hs,hA]

end Valid
end Aster71.Rate
end
end

/- AsterDistribution71 -/
section
/-! Weighted sampling on any set of remaining sites. Choose a site of least
hit mass. Its miss probability satisfies both required one-dimensional bounds. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

structure Distribution (f : Family) where
  support : Finset K
  inside : support ⊆ f.labels
  weight : K → ℝ
  pos : ∀ z ∈ support, 0 ≤ weight z
  total : ∑ z ∈ support, weight z = 1
  atom : ∀ z ∈ support, 262144 * weight z ≤ 5

namespace Distribution

variable {f : Family} (p : Distribution f) {s : Finset I}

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

theorem sum_sq (s : Finset I) :
    ∑ i ∈ s, (p.hit i)^2 ≤ 132007 := by
  calc
    _ = ∑ z ∈ p.support, p.weight z * ∑ i ∈ s ∩ f.hits z, p.hit i := by
      conv_rhs =>
        arg 2
        ext z
        rw [show s ∩ f.hits z = s.filter (fun i => i ∈ f.hits z) by ext i; simp,
          sum_filter, mul_sum]
      rw [sum_comm (s := p.support)]
      apply sum_congr rfl
      intro i _
      rw [sq]
      conv_lhs =>
        lhs
        unfold hit
      rw [sum_mul]
      apply sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ ≤ ∑ z ∈ p.support, p.weight z * 132007 := by
      apply sum_le_sum
      intro z hz
      apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
      rw [p.sum_hit]
      have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 132002 z
        (by rw [← IRSProfile.card_index]; exact card_le_univ _) (by
          intro y hy hne
          have hd := f.pair_hits (p.inside hz) (p.inside hy) hne.symm
          rw [inter_assoc]
          exact (card_le_card (inter_subset_right (s₁ := s))).trans (hd.trans (by decide)))
      exact hh.trans_eq (by norm_num)
    _ = _ := by rw [← sum_mul, p.total, one_mul]

/-- For the selected set of sites only the excess over the degree bound
can contribute a diagonal error. At most 83742 extra sites remain. -/
theorem except_restricted (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ a + 83742)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 2 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ (a:ℝ) + 83742 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        linarith only [p.atom z hy, hz]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem reduced (b : Duo P1.node f.r s 132002) (hsz : s.card ≤ b.a + 83742) :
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

theorem find_site (b : Duo P1.node f.r s 132002) (hs : s.Nonempty)
    (hsz : s.card ≤ b.a + 83742) :
    ∃ i ∈ s, 0 ≤ 1-p.hit i ∧
      (s.card:ℝ)-b.a-2 ≤ s.card*(1-p.hit i) ∧ s.card*(1-(1-p.hit i))^2 ≤ 132007 := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s p.hit hs
  refine ⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,?_⟩
  · have hx := (sum_le_sum hmin).trans (p.reduced b hsz)
    rw [sum_const,nsmul_eq_mul] at hx
    linarith only [hx]
  · have hmin₂ : ∀ j ∈ s, p.hit i ^ 2 ≤ p.hit j ^ 2 :=
      fun j hj => pow_le_pow_left₀ (p.hit_nonneg i) (hmin j hj) 2
    have hx := (sum_le_sum hmin₂).trans (p.sum_sq s)
    rw [sum_const,nsmul_eq_mul] at hx
    rw [sub_sub_cancel]
    exact hx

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

/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem minor_false (b : f.Basis) {r : Rate} (hr : r.Valid b.d)
    (g : Duo P1.node f.r s 132002) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65071 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-18671:ℕ):ℝ)
          else ((r.beta-18671:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65071+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hsz : s.card ≤ g.a + 83742 := by have := b.range; omega
  obtain ⟨i,hi,hμ,hfloor,hpair⟩ := p.find_site g hs hsz
  have hu : (s.card : ℝ)-g.a ≤ 65071 + b.d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  have hn : (s.card : ℝ) ≤ 262144 := by
    exact_mod_cast (show s.card ≤ 262144 by rw [← IRSProfile.card_index]; exact card_le_univ _)
  apply hr.impossible (s := (x₀:ℝ)) (by exact_mod_cast hx₂) hu hn hμ hfloor hpair
  obtain ⟨_,_,_,_,_,_,_,hα,hβ,_⟩ := hr.bounds
  have hbx : x₀ ≤ r.beta := hx₂.trans hβ.le
  have hbx' : (x₀:ℝ) ≤ r.beta := by exact_mod_cast hbx
  have hA : (A:ℝ)+g.a+65071 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65070 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  rw [p.sum_base, Nat.cast_sub (hα.trans hβ).le, Nat.cast_add,Nat.cast_add,
    Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hc
  push_cast at hc
  rw [Nat.cast_sub hbx] at hc
  have hbase : (x₀:ℝ)-18671 ≤ ((x₀-18671:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show x₀ ≤ (x₀-18671)+18671 by omega)
  have hgain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hbase (p.hit_nonneg i)) (Nat.cast_nonneg (α := ℝ) r.c)
  linarith only [hgain, hc, hA']

end Distribution
end Aster71
end
end

/- AsterMass71 -/
section
/-! One finite truncation witnesses the weighted curve inequalities for all
proper polynomial cuts, with orders bounded by the four-jet windows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ J : Type} [Field E] [Finite σ] {x : σ → E} {n t L l c : ℕ}
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E}

theorem not_linear_bound {F : ℕ → ℕ} {a : ℚ} (h : ¬Cap F 1 a) (L : ℕ) :
    ∃ n : ℕ, ((n:ℚ)+L)*a < F n := by
  by_contra! hn
  apply h
  refine ⟨Polynomial.C a*Polynomial.X+Polynomial.C ((L:ℚ)*a),?_,?_,
    Eventually.of_forall fun i => ?_⟩
  · exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le ..).trans_eq Polynomial.natDegree_X)
      (by rw [Polynomial.natDegree_C];omega)
  · simp
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C, mul_comm a,←add_mul]
  exact hn i

def curveRate (P : Ideal (MvPolynomial σ E)) (l c : ℕ) :=
  ((c:ℚ)*(affineHilbertPolynomial P).leadingCoeff)/l

structure CurveLevel (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (l c L n : ℕ) : Prop where
  prime : P.IsPrime
  dim : Koala73.Geometry.dim P = 1
  inj : Set.InjOn u (T : Set J)
  scale : 0 < l
  high : ((n:ℚ)+L*l)*curveRate P l c < volume P (T.image u) n

namespace CurveLevel

variable (h : CurveLevel P T u l c L n)
def weight (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (n : ℕ) (z : J) :=
  (localSize P (u z) n : ℝ) / volume P (T.image u) n

include h in
theorem positive : 0 < volume P (T.image u) n := by
  have hc : 0 < (affineHilbertPolynomial P).leadingCoeff :=
    leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hl := h.scale
  have he : 0 < (volume P (T.image u) n : ℚ) := lt_of_le_of_lt
    (by unfold curveRate;positivity) h.high
  exact_mod_cast he

include h in
theorem total : ∑ z ∈ T, weight P T u n z = 1 := by
  have hp := h.positive
  unfold weight
  rw [←sum_div,←Nat.cast_sum,volume,sum_image h.inj,div_self]
  rw [volume,sum_image h.inj] at hp
  positivity

include h in
theorem normalized {q : ℕ} {ord : J → ℕ} (hg : g ∉ P)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z*l))
    (ht : ∀ z ∈ T, ord z ≤ L) (hq : g.totalDegree ≤ q) :
    (c:ℝ)*(∑ z ∈ T, weight P T u n z*(ord z:ℝ)) ≤ (q:ℝ) := by
  have hl : 0 < (l:ℚ) := by exact_mod_cast h.scale
  have hp : 0 < (volume P (T.image u) n : ℝ) := by exact_mod_cast h.positive
  have hcut := site_degree h.inj h.prime h.dim hg hv
    (fun z hz => Nat.mul_le_mul_right l (ht z hz)) n
  simp_rw [Nat.cast_mul,←mul_assoc] at hcut
  rw [←sum_mul] at hcut
  have H : (∑ z ∈ T, (localSize P (u z) n : ℚ)*(ord z:ℚ))*c ≤
      (q:ℚ)*volume P (T.image u) n := by
    apply le_of_mul_le_mul_right _ hl
    rw [mul_right_comm _ (c:ℚ) (l:ℚ),mul_assoc (q:ℚ)]
    refine (mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg c)).trans ?_
    have hr := h.high
    rw [curveRate,←mul_div_assoc,div_lt_iff₀ hl] at hr
    rw [show ((n:ℚ)+L*l)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff*c =
        g.totalDegree*(((n:ℚ)+L*l)*(c*(affineHilbertPolynomial P).leadingCoeff)) by ring]
    exact mul_le_mul (by exact_mod_cast hq) hr.le
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top).le)) (by positivity)
  unfold weight
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div,mul_comm,div_mul_eq_mul_div,div_le_iff₀ hp]
  exact_mod_cast H

end CurveLevel
end Aster71
end
end

/- AsterRetain71 -/
section
/-! Specialization of the reduction formula with a variable degree shift. -/
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {w : I → K}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {A B : Polynomial F} {n D : ℕ}

theorem Duo.retain (d : Duo (nodeAt ι u) (ι ∘ w) univ D)
    (ha : d.a+A.natDegree ≤ n) (hb : d.b+B.natDegree ≤ n)
    (hq : d.mixQ ρ A B ≠ 0) (hn : n < Fintype.card I+D) :
    ∃ (s : Finset I) (g : Duo P1.node w s D) (t : ℕ),
      s.Nonempty ∧ t+g.a+sᶜ.card=n ∧ Nonempty (d.Residual (g.shift ι u) ρ A B t) := by
  let s := d.retained ρ A B
  have hs : s.Nonempty := d.active (nodeAt_inj ι u) ha hb hq hn
  obtain ⟨g,hg⟩ := Duo.ordered P1.node w s D
  obtain ⟨t,ht,hr⟩ := d.residual (g.shift ι u) ρ A B (nodeAt_inj ι u)
    hg ha hb hq (show s = d.retained ρ A B from rfl)
  exact ⟨s,g,t,hs,ht,hr⟩

end Aster71
end
end

/- AsterProper71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem proper_mix (p : Primitive V W b.d x t) (ht : 0 < t) :
    (b.shift ι u).mixQ ρ p.A p.B ≠ 0 := by
  let d := b.shift ι u
  exact p.mix_nonzero d ρ v h.fresh ht h.left h.right

end Generic
end Aster71
end
end

/- AsterRecover71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

theorem size_bound {k : ℕ} (hk : k=262144) (hx : x ≤ 65071) :
    197073+x < k+132002 := by omega

theorem price_bound {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=197073+x) :
    t+a+65071 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65071) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 132002) (A : ℕ),
      s.Nonempty ∧ A+g.a+65071 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 197073+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 197073+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=197073+x) ha hb hq hn
  exact ⟨s,g,A,hs,price_bound hA,hG⟩

end Generic
end Aster71
end
end

/- AsterCurve71 -/
section
/-! Exclusion of a moving curve once its weighted proper-cut inequality is
available. This uses consecutive singular orders and one common rectangular
minor at the best remaining grid site. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 55000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F} {r : Rate}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

structure Curve (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (n : ℕ) (r : Rate) where
  valid : r.Valid b.d
  enough : 2*r.beta ≤ n
  p : Distribution f
  j : K → σ → E
  samples : ∀ z ∈ p.support, b.Sample ι u D P Q n z (j z)
  cut : ∀ (R : MvPolynomial σ E) (height : ℕ) (order : K → ℕ),
    φ R ≠ 0 → Cost D P Q n height R → (∀ z ∈ p.support, order z ≤ 262144) →
    (∀ z ∈ p.support, Near φ (j z) (order z) R) →
    (r.c:ℝ)*(∑ z ∈ p.support, p.weight z*(order z:ℝ)) ≤ (height:ℝ)

namespace Curve

variable (C : Curve b ι u φ D P Q n r)
  (h : Generic b ι u φ ρ D P Q V W v n)

include C in
theorem singular (h₁ : r.alpha ≤ y) (h₂ : y ≤ r.beta) :
    φ (square P Q (y+b.d) (y-b.d)).det = 0 := by
  by_contra hne
  obtain ⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩ := C.valid.bounds
  have hy : 18671 ≤ y := ha.le.trans h₁
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  generalize hδ : (18671:ℕ) = δ at hd hy
  have hs (z : K) (hz : z ∈ C.p.support) :=
    Family.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
  have hk := C.cut _ _ (fun _ => y-δ) hne (square_cost (hd.trans hy) hn)
    (fun _ _ => by omega) (fun z hz => Ideal.mem_sup_right (hs z hz))
  rw [←hδ,←sum_mul,C.p.total,one_mul] at hk
  have hx : r.c*(y-18671) ≤ y*y-b.d*b.d+2*y := by exact_mod_cast hk
  have hdy := Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
  have he := C.valid.determinant h₁ h₂
  omega

include C h in
theorem primitive : ∃ x, b.d ≤ x ∧ x < r.alpha ∧
    Nonempty (Primitive V W b.d x (r.beta+x)) := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩ := C.valid.bounds
  refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
  intro y h₁ h₂
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  exact (h.presents.square_zero (by omega : y+b.d+(y-b.d) ≤ n)).mp (C.singular h₁ h₂)

include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.bounds
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.enough
  let c := Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := Family.Basis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-18671 else r.beta-18671) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only [Nat.cast_ite] using hc

end Curve
end Aster71
end
end

/- AsterSlice71 -/
section
/-! A curve cannot carry more than its charged leading coefficient in the
affine embedding by a fixed weighted box of monomials. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t l h c : ℕ}
  {T : Finset K} {S : Ideal (MvPolynomial τ E)} {r : Rate} {j : K → τ → E}

def orderPower {E σ : Type} [Field E] (P : Ideal (MvPolynomial σ E)) (s : σ → E)
    (h : ℕ) := P ⊔ thick s h

theorem orderPower_pow {p : MvPolynomial σ E} {s : σ → E}
    {P : Ideal (MvPolynomial σ E)} (hp : p ∈ orderPower P s h) (l : ℕ) :
    p^l ∈ orderPower P s (h*l) := by
  induction l with
  | zero =>
    apply Ideal.mem_sup_right
    rw [Nat.mul_zero]
    exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim
  | succ l ih =>
    obtain ⟨a,ha,b,hb,h1⟩ := Submodule.mem_sup.mp ih
    obtain ⟨c,hc,d,hd,h2⟩ := Submodule.mem_sup.mp hp
    rw [pow_succ,Nat.mul_succ,←h1,←h2,add_mul,mul_add b]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ha))
      (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hc))
        (Ideal.mem_sup_right (thick_mul hb hd)))

structure Chart (φ : MvPolynomial σ E →+* F) (S : Ideal (MvPolynomial τ E))
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E)) (n l : ℕ) where
  coord : σ → MvPolynomial τ E
  kernel : ∀ p, φ p = 0 ↔ aeval coord p ∈ S
  scale : 0 < l
  reduce : ∀ {p h}, Cost D P Q n h p →
    ∃ g : MvPolynomial τ E, g.totalDegree ≤ h ∧ g-(aeval coord p)^l ∈ S

namespace Chart
variable (C : Chart φ S D P Q n l)

def point (y : τ → E) : σ → E := fun i => eval y (C.coord i)

theorem proper {p : MvPolynomial σ E} (hp : φ p ≠ 0)
    (hh : Cost D P Q n h p) (hs : S.IsPrime) :
    ∃ g : MvPolynomial τ E, g ∉ S ∧ g.totalDegree ≤ h ∧
      ∀ y a, Near φ (C.point y) a p → g ∈ S ⊔ thick y (a*l) := by
  obtain ⟨g,hg,he⟩ := C.reduce hh
  refine ⟨g,?_,hg,fun y a hv => ?_⟩
  · intro hn
    have hx : (aeval C.coord p)^l ∈ S := by
      have H := S.sub_mem hn he
      rwa [sub_sub_cancel] at H
    exact hp ((C.kernel _).mpr (hs.mem_of_pow_mem _ hx))
  have ht : aeval C.coord p ∈ orderPower S y a := by
    obtain ⟨a',ha,b',hb,heq⟩ := Submodule.mem_sup.mp hv
    rw [←heq,map_add]
    exact Submodule.mem_sup.mpr
      ⟨_,(C.kernel _).mp ha,_,mapped_thick (fun i => rfl) hb,rfl⟩
  have H := Ideal.add_mem (S ⊔ thick y (a*l)) (Ideal.mem_sup_left he) (orderPower_pow ht l)
  rwa [sub_add_cancel] at H

theorem counted (hl : CurveLevel S T j l c 262144 t) {p : MvPolynomial σ E}
    {ord : K → ℕ} (hp : φ p ≠ 0) (hc : Cost D P Q n h p)
    (ho : ∀ z ∈ T, ord z ≤ 262144)
    (hv : ∀ z ∈ T, Near φ (C.point (j z)) (ord z) p) :
    (c:ℝ)*(∑ z ∈ T, CurveLevel.weight S T j t z*(ord z:ℝ)) ≤ (h:ℝ) := by
  obtain ⟨g,hg,hd,hv'⟩ := C.proper hp hc hl.prime
  exact hl.normalized hg (fun z hz => hv' _ _ (hv z hz)) ho hd

end Chart
end Aster71
end
end

/- AsterAtom71 -/
section
/-! The constant Taylor coefficient supplies an atom bound for every
weighted sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t l h c : ℕ}
  {T : Finset K} {S : Ideal (MvPolynomial τ E)} {r : Rate} {j : K → τ → E}

theorem moving_base {P Q : Polynomial E} (hv : ∀ c, v ≠ ρ c)
    (hq : eval 0 Q ≠ 0)
    (h : eval 0 V = eval 0 (P.map ρ) - v*eval 0 (Q.map ρ)) :
    ∀ c, V.coeff 0 ≠ ρ c := by
  intro c hc
  have h₀ (U : Polynomial E) : eval 0 (U.map ρ) = ρ (eval 0 U) := by
    simpa only [map_zero] using eval_map_apply (p:=U) ρ 0
  rw [h₀,h₀,←coeff_zero_eq_eval_zero V,hc] at h
  apply hv ((eval 0 P-c)/eval 0 Q)
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq),map_sub]
  linear_combination h

namespace Generic
variable (H : Generic b ι u φ ρ D P Q V W v n)

include H in
theorem moving_polynomial (hn : 0 < n) :
    ∃ G, Cost D P Q n 1 G ∧ ∀ c, φ G ≠ ρ c := by
  have hL := H.presents.left 0 hn
  have hR := H.presents.right 0 hn
  rw [pow_zero,one_mul] at hL hR
  let d := b.shift ι u
  by_cases hq : eval 0 d.Q ≠ 0
  · refine ⟨P.coeff 0,fun w c _ hB => ?_,?_⟩
    · simpa only [zero_mul,zero_add,one_mul] using hB.left 0 hn
    rw [hL]
    exact moving_base H.moving hq H.left
  have hs : eval 0 d.S ≠ 0 := by
    intro hs
    apply d.unit_at_zero H.fresh
    rw [not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
  refine ⟨Q.coeff 0,fun w c _ hB => ?_,?_⟩
  · simpa only [zero_mul,zero_add,one_mul] using hB.right 0 hn
  rw [hR]
  exact moving_base H.moving hs H.right

include H in
theorem separator (hn : 0 < n) (x : σ → E) :
    ∃ G, φ G ≠ 0 ∧ Cost D P Q n 1 G ∧ Near φ x 1 G := by
  obtain ⟨G,hG,hc⟩ := H.moving_polynomial hn
  refine ⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB => ?_,?_⟩
  · rw [map_sub,H.coeff,sub_ne_zero]
    exact hc _
  · exact (hG w c hD hB).sub ((WeightCap.const _).mono (Nat.zero_le _))
  apply Ideal.mem_sup_right
  rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]

end Generic

namespace Chart
variable (C : Chart φ S D P Q n l)
  (hl : CurveLevel S T j l r.c 262144 t)
  (H : Generic b ι u φ ρ D P Q V W v n)

include C H hl in
theorem atom (hr : r.Valid b.d) (hn : 0 < n) {z : K} (hz : z ∈ T) :
    262144 * CurveLevel.weight S T j t z ≤ 5 := by
  let ord := fun y : K => if z=y then 1 else (0:ℕ)
  obtain ⟨G,hG,hc,he⟩ := H.separator hn (C.point (j z))
  have hh := C.counted hl (ord:=ord) hG hc
    (fun _ _ => by unfold ord;split_ifs <;> decide) (by
      intro y hy
      unfold ord
      split_ifs with h
      · subst y
        exact he
      apply Ideal.mem_sup_right
      exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim)
  have hh' : (r.c:ℝ)*CurveLevel.weight S T j t z ≤ 1 := by
    simpa [ord,mul_ite,hz] using hh
  have hc : (95000:ℝ) ≤ r.c := by exact_mod_cast hr.bounds.2.2.2.1
  have hp : 0 ≤ CurveLevel.weight S T j t z := by unfold CurveLevel.weight;positivity
  linarith only [hh',mul_le_mul_of_nonneg_right hc hp,hp]

include C H in
theorem curve (hr : r.Valid b.d) (hn : 2*r.beta ≤ n)
    (ht : T ⊆ f.labels) (hu : Set.InjOn j (T : Set K)) (hs : S.IsPrime) (hd : dim S = 1)
    (hj : ∀ z ∈ T, b.Sample ι u D P Q n z (C.point (j z))) :
    Cap (volume S (T.image j)) 1 (curveRate S l r.c) := by
  by_contra heavy
  obtain ⟨m,hm⟩ := not_linear_bound heavy (262144*l)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  have h₀ : CurveLevel S T j l r.c 262144 m := ⟨hs,hd,hu,C.scale,hm⟩
  have hp : 0 < n := by
    obtain ⟨_,_,_,_,_,_,_,ha,hb,_⟩ := hr.bounds
    omega
  let p : Distribution f := ⟨T,ht,CurveLevel.weight S T j m,
    fun z _ => by unfold CurveLevel.weight;positivity, h₀.total,
    fun z hz => C.atom h₀ H hr hp hz⟩
  let curve : Curve b ι u φ D P Q n r :=
    ⟨hr,hn,p,fun z => C.point (j z),hj,fun R h order hne hc ho hv =>
      C.counted h₀ hne hc ho hv⟩
  exact curve.impossible H

end Chart
end Aster71
end
end

/- AsterUnwind71 -/
section
/-! A denominator-cleared Taylor stream on a curve gives the affine
Hilbert bound at the shifted interpolation rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}

def unwind (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  ofFn n fun i => φ (G i)/(φ D)^i.val

theorem unwind_coeff (hD : φ D ≠ 0) (G : ℕ → MvPolynomial σ E)
    (i : ℕ) (hi : i < n) :
    φ (G i) = (φ D)^i * (unwind φ D G n).coeff i := by
  rw [unwind,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]

theorem unwind_value (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (hn : 0 < n) :
    eval 0 (unwind φ D G n) = φ (G 0) := by
  rw [←coeff_zero_eq_eval_zero,unwind,ofFn_coeff_eq_val_of_lt _ hn]
  simp

namespace Family.Basis

theorem source_generic (b : f.Basis) (ι : K →+* E) (u : E)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c) (hn : 0 < n) :
    Generic b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
      ((translate ι u b.P).map ρ - (translate ι u b.Q).map ρ * unwind φ D G n)
      ((translate ι u b.R).map ρ - (translate ι u b.S).map ρ * unwind φ D G n)
      (φ (G 0)) n := by
  refine ⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
    defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
  · rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
    rfl
  rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
  rfl

end Family.Basis
end Aster71
end
end

/- AsterLift71 -/
section
/-! The curve estimate for a general monomial embedding. Its ordinary
degree is measured in the embedding coordinates, and its local orders in
the original coordinates. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}

structure Embedding (E σ τ : Type) [Field E] where
  tile : MvPolynomial τ E →ₐ[E] MvPolynomial σ E
  slot : σ → τ
  unit : ∀ i, tile (MvPolynomial.X (slot i)) = MvPolynomial.X i

namespace Embedding

variable (B : Embedding E σ τ)

def image (x : σ → E) (i : τ) := eval x (B.tile (MvPolynomial.X i))

def pull (P : Ideal (MvPolynomial σ E)) := Ideal.comap B.tile P

theorem value (x : σ → E) (i : σ) : B.image x (B.slot i) = x i := by
  rw [image,B.unit,eval_X]

theorem image_inj : Function.Injective B.image := by
  intro x y h
  funext i
  exact (B.value x i).symm.trans ((congrFun h (B.slot i)).trans (B.value y i))

theorem eval_image (x : σ → E) (R : MvPolynomial τ E) :
    eval (B.image x) R = eval x (B.tile R) := by
  have he : (aeval (B.image x) : MvPolynomial τ E →ₐ[E] E) =
      (aeval x).comp B.tile := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,aeval_eq_eval]
    rfl
  simpa only [aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R

theorem retract (R : MvPolynomial σ E) :
    B.tile (aeval (fun i => MvPolynomial.X (B.slot i)) R) = R := by
  have h : B.tile.comp (aeval fun i => MvPolynomial.X (B.slot i)) =
      AlgHom.id E (MvPolynomial σ E) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
  exact DFunLike.congr_fun h R

theorem surjective : Function.Surjective B.tile := fun R => ⟨_,B.retract R⟩

def lifts (R : MvPolynomial σ E) (r : ℕ) : Prop :=
  ∃ L : MvPolynomial τ E, L.totalDegree ≤ r ∧ B.tile L = R

def Realizes (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E)) (n l : ℕ) : Prop :=
  ∀ {R h}, Cost D P Q n h R → B.lifts (R^l) h

def chart (φ : MvPolynomial σ E →+* F) (hl : 0 < l)
    (h : B.Realizes D P Q n l) : Chart φ (B.pull (RingHom.ker φ)) D P Q n l where
  coord := fun i => MvPolynomial.X (B.slot i)
  kernel := by
    intro R
    change φ R = 0 ↔ φ (B.tile (aeval (fun i => MvPolynomial.X (B.slot i)) R)) = 0
    rw [B.retract]
  scale := hl
  reduce := by
    intro R h' hr
    obtain ⟨L,hL,e⟩ := h hr
    refine ⟨L,hL,?_⟩
    change φ (B.tile (L-(aeval (fun i => MvPolynomial.X (B.slot i)) R)^l)) = 0
    rw [map_sub,map_pow,B.retract,e,sub_self,map_zero]

theorem chart_point (φ : MvPolynomial σ E →+* F) (hl : 0 < l)
    (h : B.Realizes D P Q n l) (x : σ → E) :
    (B.chart φ hl h).point (B.image x) = x := by
  funext i
  change eval (B.image x) (MvPolynomial.X (B.slot i)) = _
  rw [eval_X,B.value]

variable [Finite τ] {r : Rate} {T : Finset K} {j : K → σ → E}

theorem curve (hr : r.Valid b.d) (hn : 2*r.beta ≤ n) (hl : 0 < l)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c)
    (h : B.Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l)
    (hd : dim (B.pull (RingHom.ker φ)) = 1)
    (ht : T ⊆ f.labels) (hj : Set.InjOn j (T : Set K))
    (hu : ∀ z ∈ T, eval (j z) D ≠ 0)
    (hG : ∀ z ∈ T, ∀ i < n, eval (j z) (G i) =
      (eval (j z) D)^i * (translate ι u (f.g z)).coeff i) :
    Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
      (curveRate (B.pull (RingHom.ker φ)) l r.c) := by
  have hi : 0 < n := by
    obtain ⟨_,_,_,_,_,_,_,ha,hb,_⟩ := hr.bounds
    omega
  have H := b.source_generic ι u hf hφ hD hm hi
  have hp : (B.pull (RingHom.ker φ)).IsPrime :=
    (RingHom.ker_isPrime φ).comap B.tile
  have hji : Set.InjOn (B.image ∘ j) (T : Set K) :=
    fun _ hx _ hy he => hj hx hy (B.image_inj he)
  refine (B.chart φ hl h).curve H hr hn ht hji hp hd (fun z hz => ?_)
  rw [Function.comp_apply,B.chart_point]
  exact b.source_sample ι u z (hu z hz) (hG z hz)

end Embedding
end Aster71
end
end

/- AsterImage71 -/
section
/-! Pullback along an affine monomial embedding preserves dimension and
every truncated local length. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Embedding
open MvPolynomial Finset Koala73.Geometry Module
open scoped Classical

variable {E σ τ : Type} [Field E] (B : Embedding E σ τ)

def factor (P : Ideal (MvPolynomial σ E)) :
    MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P :=
  Ideal.quotientMapₐ P B.tile le_rfl

theorem factor_mk (P : Ideal (MvPolynomial σ E)) (p : MvPolynomial τ E) :
    B.factor P (Ideal.Quotient.mk (B.pull P) p) = Ideal.Quotient.mk P (B.tile p) := rfl

theorem factor_bij (P : Ideal (MvPolynomial σ E)) : Function.Bijective (B.factor P) := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
    exact h
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := B.surjective x
  exact ⟨_,B.factor_mk P y⟩

theorem dimension [Finite σ] [Finite τ] (P : Ideal (MvPolynomial σ E)) :
    dim (B.pull P) = dim P :=
  (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
    (RingHom.Finite.of_surjective _ (B.factor_bij P).2) (B.factor_bij P).1).symm

theorem thick_map (x : σ → E) (n : ℕ) :
    thick (B.image x) n ≤ B.pull (thick x n) := by
  have h : (thick (B.image x) 1).map B.tile ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change B.tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←B.eval_image,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [pull,←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono h _

theorem pull_local (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    B.pull P ⊔ thick (B.image x) n = B.pull (P ⊔ thick x n) := by
  refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
    ((B.thick_map x n).trans (Ideal.comap_mono le_sup_right))) ?_
  intro p hp
  change B.tile p ∈ P ⊔ thick x n at hp
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hp
  let q : MvPolynomial τ E := aeval (fun i => MvPolynomial.X (B.slot i)) b
  have hq : q ∈ thick (B.image x) n :=
    mapped_thick (fun i => by rw [eval_X,B.value]) hb
  have hq' : p-q ∈ B.pull P := by
    change B.tile (p-q) ∈ P
    rw [map_sub,←he,show B.tile q = b from B.retract b,add_sub_cancel_right]
    exact ha
  exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩

theorem local_eq (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize (B.pull P) (B.image x) n = localSize P x n := by
  rw [localSize,localSize,B.pull_local]
  exact (LinearEquiv.ofBijective (B.factor (P ⊔ thick x (n+1))).toLinearMap
    (B.factor_bij _)).finrank_eq

theorem volume_eq (P : Ideal (MvPolynomial σ E)) (T : Finset (σ → E)) :
    volume (B.pull P) (T.image B.image) = volume P T := by
  funext n
  rw [volume,volume,sum_image B.image_inj.injOn]
  exact sum_congr rfl fun _ _ => B.local_eq _ _ _

end Aster71.Embedding
end
end

/- AsterHilbert71 -/
section
/-! A single local length is bounded by the ordinary affine Hilbert
function. Consequently lower-dimensional primes can always be dropped
from an upper estimate of the leading coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

theorem around_degree (u : σ → E) (f : MvPolynomial σ E) :
    (around u f).totalDegree ≤ f.totalDegree := by
  letI := Fintype.ofFinite σ
  exact mapped_price (F := fun i => MvPolynomial.C (u i) + MvPolynomial.X i)
    (fun i => (totalDegree_add ..).trans (by simp)) (WeightCap.of_total le_rfl)

theorem local_hilbert (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize P x n ≤ affineHilbertFunction P n := by
  let hP : P ≤ P ⊔ thick x (n+1) := le_sup_left
  let F := (Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
  suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
  intro a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g,hg,he⟩ := low_part (around x f) n
  refine ⟨⟨Ideal.Quotient.mk P (around (-x) g),
    mk_mem_quotientDegreeLE ((around_degree _ _).trans hg)⟩,?_⟩
  symm
  change Ideal.Quotient.mk _ f = Ideal.Quotient.mk _ (around (-x) g)
  rw [Ideal.Quotient.eq]
  apply Ideal.mem_sup_right
  change around x (f - around (-x) g) ∈ idealOfVars σ E ^ (n+1)
  rwa [map_sub,around_around]

theorem load_hilbert (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    Cap (load P T u w) (dim P)
      ((∑ z ∈ T, w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff) := by
  have h : Cap (affineHilbertFunction P) (dim P)
      (affineHilbertPolynomial P).leadingCoeff :=
    ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h => h.ge⟩
  refine cap_mono (cap_scale h (∑ z ∈ T, w z)) (fun n => ?_) le_rfl
  rw [load,sum_mul]
  exact sum_le_sum fun z _ => Nat.mul_le_mul_left _ (local_hilbert P (u z) n)

theorem load_lower_dim (hd : dim P < d) :
    Cap (load P T u w) d 0 := cap_raise (load_hilbert ..) hd le_rfl

def coeff (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E)) (d : ℕ) : ℚ :=
  (affineHilbertPolynomial (B.pull P)).coeff d

theorem coeff_nonneg (hd : dim P ≤ d) : 0 ≤ coeff B P d :=
  hp_nonneg _ _ ((B.dimension P).trans_le hd)

theorem coeff_pos (hp : P ≠ ⊤) (hd : dim P = d) : 0 < coeff B P d := by
  have h : B.pull P ≠ ⊤ := by
    intro h
    have ht : (1 : MvPolynomial τ E) ∈ B.pull P := (Ideal.eq_top_iff_one _).mp h
    change B.tile 1 ∈ P at ht
    rw [map_one] at ht
    exact hp ((Ideal.eq_top_iff_one _).mpr ht)
  rw [coeff,← hd,←B.dimension P]
  exact leadingCoeff_affineHilbertPolynomial_pos h

theorem coeff_lower (hd : dim P < d) : coeff B P d = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)

theorem Embedding.pull_span (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P ⊔ Ideal.span {B.tile g}) = B.pull P ⊔ Ideal.span {g} := by
  refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · intro p hp
    change B.tile p ∈ P ⊔ Ideal.span {B.tile g} at hp
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
    obtain ⟨a,rfl⟩ := B.surjective q
    have h : p-g*a ∈ B.pull P := by
      change B.tile (p-g*a) ∈ P
      rwa [map_sub,map_mul,←he,add_sub_cancel_right]
    exact Submodule.mem_sup.mpr
      ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem Embedding.pull_colon (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P.colon {B.tile g}) = (B.pull P).colon {g} := by
  ext p
  rw [Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
    Submodule.mem_colon_singleton,smul_eq_mul,map_mul]

theorem coeff_step (hd : dim P ≤ d) (g : MvPolynomial σ E) :
    coeff B (P ⊔ Ideal.span {g}) d + coeff B (P.colon {g}) d ≤ coeff B P d := by
  obtain ⟨a,rfl⟩ := B.surjective g
  rw [coeff,coeff,B.pull_span,B.pull_colon]
  exact hp_step _ _ _ ((B.dimension P).trans_le hd)

end Aster71
end
end

/- AsterLength71 -/
section
/-! Length of the image of an arbitrary ideal in a truncated
neighbourhood. The ambient quotient always has finite dimension. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

def slot (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I ⊔ thick x (n+1))).toLinearMap

def jetLength (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  Module.finrank E (slot I J x n)

theorem slot_mem (g : MvPolynomial σ E) (hg : g ∈ J) :
    Ideal.Quotient.mk (I ⊔ thick x (n+1)) g ∈ slot I J x n :=
  Submodule.mem_map.mpr ⟨g,hg,rfl⟩

theorem split_jet (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize I x n = localSize (I ⊔ J) x n + jetLength I J x n := by
  let h : I ⊔ thick x (n+1) ≤ I ⊔ J ⊔ thick x (n+1) :=
    sup_le_sup_right le_sup_left _
  let f := (Ideal.Quotient.factorₐ E h).toLinearMap
  have he : LinearMap.ker f = slot I J x n := by
    ext y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (I ⊔ J ⊔ thick x (n+1)) p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
      exact slot_mem _ hb
    · intro hp
      obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hp
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ p at he
      have hh := Ideal.Quotient.eq.mp he.symm
      exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
  exact hr.symm

theorem jet_le (h : I ≤ A) (hh : A ≤ I ⊔ J) :
    localSize I x n = localSize A x n + jetLength I J x n - jetLength A J x n := by
  have hi : A ⊔ J = I ⊔ J :=
    le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
  have h1 := split_jet I J x n
  have h2 := split_jet A J x n
  rw [hi] at h2
  omega

end Aster71
end
end

end
