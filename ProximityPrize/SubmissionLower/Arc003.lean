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
    r.lo ≤ r.hi ∧ r.hi ≤ 18618 ∧
    31000 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 116700 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18618 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65066 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18618)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18618)+r.lo*r.lo ∧
    65061+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ 132017*r.cross ≤ (r.cross-(65061+r.hi))^2) ∧
    (r.alpha+r.hi+5)*r.cross ≤ r.c*(65061+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18618) ∧
    r.wt r.lo + 2000010 ≤ r.graph*(r.x-18618) ∧
    (r.c+1)*r.surface+1167000 < 7700000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 558000000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000

instance (r : Rate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List Rate → Bool
  | l, [] => decide (18618 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List Rate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18618) :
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

private def table : List Rate := [
  ⟨0,2541,37236,100306,74477,74584,24702,75602,248857⟩,
  ⟨2542,3180,37116,101251,74128,74236,24468,76781,249862⟩,
  ⟨3181,3540,37017,101791,73929,74038,24339,77450,250427⟩,
  ⟨3541,3780,36951,102157,73797,73906,24255,77900,250804⟩,
  ⟨3781,3954,36903,102422,73701,73810,24194,78226,251077⟩,
  ⟨3955,4088,36866,102628,73627,73736,24148,78478,251287⟩,
  ⟨4089,4194,36837,102793,73568,73677,24112,78679,251453⟩,
  ⟨4195,4281,36813,102927,73519,73629,24082,78843,251590⟩,
  ⟨4282,4352,36793,103037,73479,73589,24058,78977,251701⟩,
  ⟨4353,4414,36776,103133,73445,73555,24037,79094,251798⟩,
  ⟨4415,4468,36761,103219,73415,73525,24019,79198,251883⟩,
  ⟨4469,4516,36747,103294,73388,73498,24003,79289,251958⟩,
  ⟨4517,4557,36736,103357,73364,73475,23989,79366,252022⟩,
  ⟨4558,4594,36725,103416,73344,73454,23977,79437,252080⟩,
  ⟨4595,4629,36716,103471,73325,73435,23965,79504,252135⟩,
  ⟨4630,4660,36707,103520,73307,73418,23955,79563,252184⟩,
  ⟨4661,4689,36699,103565,73291,73402,23945,79618,252229⟩,
  ⟨4690,4714,36692,103605,73276,73387,23937,79666,252268⟩,
  ⟨4715,4738,36685,103643,73263,73374,23929,79712,252306⟩,
  ⟨4739,4762,36679,103680,73250,73361,23921,79757,252344⟩,
  ⟨4763,4784,36672,103716,73238,73348,23914,79800,252378⟩,
  ⟨4785,4804,36667,103746,73226,73337,23907,79837,252409⟩,
  ⟨4805,4824,36661,103780,73215,73326,23901,79877,252441⟩,
  ⟨4825,4844,36656,103810,73205,73315,23894,79914,252472⟩,
  ⟨4845,4862,36651,103838,73194,73305,23888,79948,252500⟩,
  ⟨4863,4880,36646,103866,73184,73295,23882,79982,252528⟩,
  ⟨4881,4897,36641,103895,73174,73285,23877,80016,252555⟩,
  ⟨4898,4914,36636,103921,73165,73276,23871,80048,252582⟩,
  ⟨4915,4930,36632,103947,73156,73267,23866,80079,252607⟩,
  ⟨4931,4945,36627,103970,73147,73258,23861,80107,252630⟩,
  ⟨4946,4960,36623,103994,73139,73250,23856,80136,252654⟩,
  ⟨4961,4975,36619,104017,73130,73242,23851,80164,252677⟩,
  ⟨4976,4990,36615,104041,73122,73233,23846,80193,252701⟩,
  ⟨4991,5005,36611,104065,73114,73225,23841,80222,252724⟩,
  ⟨5006,5019,36607,104089,73105,73217,23837,80250,252746⟩,
  ⟨5020,5034,36603,104112,73098,73209,23832,80278,252770⟩,
  ⟨5035,5049,36598,104136,73089,73200,23827,80307,252793⟩,
  ⟨5050,5064,36594,104159,73081,73192,23822,80335,252817⟩,
  ⟨5065,5079,36590,104183,73072,73184,23817,80364,252840⟩,
  ⟨5080,5094,36586,104208,73064,73175,23812,80394,252864⟩,
  ⟨5095,5108,36582,104230,73055,73167,23808,80420,252885⟩,
  ⟨5109,5123,36578,104254,73047,73159,23803,80449,252909⟩,
  ⟨5124,5139,36573,104280,73039,73150,23798,80480,252934⟩,
  ⟨5140,5154,36569,104303,73030,73141,23793,80508,252957⟩,
  ⟨5155,5170,36564,104329,73021,73132,23788,80539,252982⟩,
  ⟨5171,5187,36560,104356,73012,73123,23782,80572,253009⟩,
  ⟨5188,5204,36555,104384,73002,73113,23777,80605,253036⟩,
  ⟨5205,5221,36550,104409,72992,73104,23771,80636,253062⟩,
  ⟨5222,5238,36545,104438,72982,73094,23766,80670,253089⟩,
  ⟨5239,5256,36540,104466,72972,73084,23760,80704,253117⟩,
  ⟨5257,5275,36535,104497,72962,73073,23754,80741,253147⟩,
  ⟨5276,5296,36529,104530,72950,73062,23747,80781,253180⟩,
  ⟨5297,5318,36523,104565,72938,73050,23740,80823,253214⟩,
  ⟨5319,5341,36517,104603,72925,73037,23733,80868,253250⟩,
  ⟨5342,5365,36510,104641,72911,73023,23725,80914,253288⟩,
  ⟨5366,5391,36502,104684,72897,73008,23717,80965,253328⟩,
  ⟨5392,5419,36495,104729,72881,72993,23708,81019,253372⟩,
  ⟨5420,5449,36486,104777,72864,72976,23698,81077,253419⟩,
  ⟨5450,5481,36477,104827,72846,72958,23688,81137,253469⟩,
  ⟨5482,5517,36467,104887,72826,72938,23677,81208,253526⟩,
  ⟨5518,5555,36456,104949,72804,72916,23665,81282,253585⟩,
  ⟨5556,5598,36444,105017,72780,72892,23651,81364,253652⟩,
  ⟨5599,5646,36431,105095,72753,72865,23636,81457,253727⟩,
  ⟨5647,5700,36416,105183,72723,72835,23619,81562,253812⟩,
  ⟨5701,5761,36399,105282,72688,72801,23600,81680,253907⟩,
  ⟨5762,5832,36379,105398,72649,72761,23578,81818,254018⟩,
  ⟨5833,5913,36356,105531,72602,72715,23553,81976,254145⟩,
  ⟨5914,6008,36329,105687,72548,72661,23524,82161,254293⟩,
  ⟨6009,6121,36297,105872,72484,72597,23489,82381,254470⟩,
  ⟨6122,6259,36258,106099,72406,72520,23447,82650,254686⟩,
  ⟨6260,6431,36210,106383,72309,72423,23395,82986,254954⟩,
  ⟨6432,6606,36147,106654,72184,72298,23337,83315,255228⟩,
  ⟨6607,6746,36082,106847,72053,72168,23284,83561,255446⟩,
  ⟨6747,6861,36029,107007,71946,72061,23241,83764,255626⟩,
  ⟨6862,6958,35984,107143,71855,71971,23205,83936,255777⟩,
  ⟨6959,7040,35945,107256,71778,71893,23174,84080,255905⟩,
  ⟨7041,7111,35912,107356,71711,71827,23148,84206,256016⟩,
  ⟨7112,7174,35883,107445,71653,71769,23125,84318,256114⟩,
  ⟨7175,7228,35857,107521,71601,71717,23105,84414,256198⟩,
  ⟨7229,7277,35834,107590,71555,71672,23087,84501,256275⟩,
  ⟨7278,7321,35813,107652,71514,71630,23071,84579,256343⟩,
  ⟨7322,7362,35795,107710,71476,71593,23056,84652,256407⟩,
  ⟨7363,7398,35777,107762,71441,71558,23043,84717,256464⟩,
  ⟨7399,7431,35762,107809,71410,71527,23031,84776,256515⟩,
  ⟨7432,7462,35747,107854,71381,71498,23020,84832,256563⟩,
  ⟨7463,7491,35734,107895,71354,71471,23009,84884,256609⟩,
  ⟨7492,7517,35721,107932,71329,71446,23000,84930,256649⟩,
  ⟨7518,7541,35710,107965,71306,71423,22991,84972,256686⟩,
  ⟨7542,7564,35699,107999,71285,71402,22983,85014,256722⟩,
  ⟨7565,7586,35689,108030,71264,71382,22975,85053,256757⟩,
  ⟨7587,7606,35679,108059,71245,71362,22968,85089,256788⟩,
  ⟨7607,7625,35670,108086,71227,71344,22961,85123,256817⟩,
  ⟨7626,7644,35662,108113,71210,71327,22954,85157,256847⟩,
  ⟨7645,7661,35653,108138,71193,71310,22948,85188,256874⟩,
  ⟨7662,7678,35646,108162,71178,71295,22942,85218,256900⟩,
  ⟨7679,7694,35638,108185,71162,71280,22936,85247,256925⟩,
  ⟨7695,7709,35631,108207,71148,71265,22931,85274,256948⟩,
  ⟨7710,7723,35624,108227,71134,71252,22926,85299,256970⟩,
  ⟨7724,7737,35618,108247,71121,71239,22921,85324,256992⟩,
  ⟨7738,7751,35611,108267,71108,71226,22916,85349,257014⟩,
  ⟨7752,7764,35605,108285,71096,71213,22911,85372,257034⟩,
  ⟨7765,7776,35599,108303,71084,71202,22907,85394,257053⟩,
  ⟨7777,7788,35594,108321,71073,71191,22903,85416,257071⟩,
  ⟨7789,7799,35588,108337,71062,71180,22899,85436,257089⟩,
  ⟨7800,7810,35583,108353,71052,71169,22895,85456,257106⟩,
  ⟨7811,7821,35578,108368,71041,71159,22891,85475,257123⟩,
  ⟨7822,7832,35573,108384,71031,71149,22887,85495,257140⟩,
  ⟨7833,7843,35568,108399,71021,71139,22883,85514,257157⟩,
  ⟨7844,7853,35563,108416,71011,71129,22880,85534,257173⟩,
  ⟨7854,7863,35558,108428,71002,71120,22876,85550,257188⟩,
  ⟨7864,7873,35553,108445,70992,71110,22873,85570,257204⟩,
  ⟨7874,7883,35549,108458,70983,71101,22869,85587,257220⟩,
  ⟨7884,7892,35544,108472,70974,71092,22866,85604,257234⟩,
  ⟨7893,7901,35540,108485,70965,71083,22863,85620,257248⟩,
  ⟨7902,7911,35536,108498,70957,71075,22859,85637,257263⟩,
  ⟨7912,7921,35531,108514,70947,71066,22856,85656,257279⟩,
  ⟨7922,7931,35526,108527,70938,71056,22852,85673,257294⟩,
  ⟨7932,7940,35522,108541,70928,71047,22849,85690,257308⟩,
  ⟨7941,7949,35517,108554,70920,71038,22846,85706,257322⟩,
  ⟨7950,7957,35513,108566,70912,71030,22843,85721,257335⟩,
  ⟨7958,7966,35509,108579,70904,71022,22840,85737,257349⟩,
  ⟨7967,7975,35505,108593,70895,71014,22837,85754,257363⟩,
  ⟨7976,7983,35501,108604,70887,71005,22834,85768,257375⟩,
  ⟨7984,7992,35497,108617,70879,70998,22831,85784,257389⟩,
  ⟨7993,8000,35493,108629,70871,70989,22828,85799,257402⟩,
  ⟨8001,8009,35489,108642,70863,70982,22825,85815,257416⟩,
  ⟨8010,8017,35485,108653,70855,70973,22822,85829,257428⟩,
  ⟨8018,8026,35481,108667,70847,70966,22819,85846,257442⟩,
  ⟨8027,8035,35477,108680,70838,70957,22816,85862,257456⟩,
  ⟨8036,8045,35472,108693,70830,70948,22812,85879,257472⟩,
  ⟨8046,8054,35468,108707,70820,70939,22809,85896,257486⟩,
  ⟨8055,8063,35463,108721,70812,70930,22806,85913,257500⟩,
  ⟨8064,8072,35459,108734,70803,70922,22803,85929,257514⟩,
  ⟨8073,8082,35455,108747,70794,70913,22799,85946,257530⟩,
  ⟨8083,8091,35450,108761,70785,70903,22796,85963,257544⟩,
  ⟨8092,8100,35446,108775,70776,70895,22793,85980,257558⟩,
  ⟨8101,8111,35441,108790,70767,70886,22789,85999,257575⟩,
  ⟨8112,8120,35436,108804,70757,70876,22786,86016,257589⟩,
  ⟨8121,8131,35432,108819,70748,70867,22782,86035,257606⟩,
  ⟨8132,8142,35426,108835,70737,70856,22778,86055,257623⟩,
  ⟨8143,8152,35421,108851,70727,70846,22775,86074,257639⟩,
  ⟨8153,8163,35416,108867,70717,70836,22771,86094,257656⟩,
  ⟨8164,8174,35411,108882,70706,70825,22767,86113,257673⟩,
  ⟨8175,8186,35405,108900,70695,70814,22763,86135,257692⟩,
  ⟨8187,8198,35400,108918,70684,70803,22759,86157,257710⟩,
  ⟨8199,8209,35394,108934,70672,70791,22755,86177,257727⟩,
  ⟨8210,8221,35388,108952,70661,70780,22751,86199,257746⟩,
  ⟨8222,8234,35383,108970,70649,70769,22746,86222,257766⟩,
  ⟨8235,8247,35376,108991,70636,70756,22742,86247,257787⟩,
  ⟨8248,8261,35370,109010,70624,70743,22737,86271,257808⟩,
  ⟨8262,8275,35363,109030,70610,70729,22732,86296,257830⟩,
  ⟨8276,8290,35356,109053,70596,70715,22727,86324,257853⟩,
  ⟨8291,8305,35349,109076,70581,70701,22722,86352,257877⟩,
  ⟨8306,8322,35341,109100,70566,70686,22716,86382,257903⟩,
  ⟨8323,8339,35333,109125,70549,70669,22710,86413,257930⟩,
  ⟨8340,8356,35324,109150,70532,70652,22704,86444,257956⟩,
  ⟨8357,8374,35316,109177,70515,70635,22698,86477,257984⟩,
  ⟨8375,8394,35307,109206,70497,70617,22691,86513,258015⟩,
  ⟨8395,8414,35297,109235,70477,70597,22684,86549,258047⟩,
  ⟨8415,8436,35286,109270,70456,70576,22677,86591,258081⟩,
  ⟨8437,8459,35275,109304,70434,70554,22669,86633,258117⟩,
  ⟨8460,8484,35264,109340,70411,70531,22660,86678,258155⟩,
  ⟨8485,8511,35251,109380,70385,70505,22651,86727,258198⟩,
  ⟨8512,8540,35237,109423,70357,70478,22641,86780,258243⟩,
  ⟨8541,8570,35222,109468,70328,70448,22631,86835,258289⟩,
  ⟨8571,8602,35207,109515,70297,70417,22620,86893,258339⟩,
  ⟨8603,8638,35190,109569,70263,70384,22608,86959,258395⟩,
  ⟨8639,8677,35171,109628,70226,70346,22595,87031,258456⟩,
  ⟨8678,8720,35151,109691,70185,70306,22580,87109,258523⟩,
  ⟨8721,8768,35128,109763,70139,70260,22564,87197,258597⟩,
  ⟨8769,8820,35103,109843,70088,70210,22547,87294,258678⟩,
  ⟨8821,8879,35075,109931,70032,70154,22527,87402,258770⟩,
  ⟨8880,8945,35043,110030,69969,70090,22505,87523,258873⟩,
  ⟨8946,9020,35008,110143,69897,70019,22480,87661,258989⟩,
  ⟨9021,9106,34966,110275,69814,69936,22452,87821,259123⟩,
  ⟨9107,9206,34919,110426,69718,69841,22419,88005,259279⟩,
  ⟨9207,9323,34862,110606,69605,69728,22381,88223,259461⟩,
  ⟨9324,9462,34796,110819,69471,69595,22336,88481,259677⟩,
  ⟨9463,9630,34715,111077,69309,69433,22282,88793,259938⟩,
  ⟨9631,9837,34615,111401,69108,69233,22217,89182,260259⟩,
  ⟨9838,10099,34488,111810,68854,68980,22135,89673,260666⟩,
  ⟨10100,10441,34323,112354,68522,68649,22031,90321,261197⟩,
  ⟨10442,10907,34098,113101,68069,68199,21892,91207,261919⟩,
  ⟨10908,11760,33773,114196,67417,67549,21700,92494,262144⟩,
  ⟨11761,13597,33121,116459,66107,66245,21342,95115,262144⟩,
  ⟨13598,14867,31414,116697,62676,64000,20709,95986,262144⟩,
  ⟨14868,15727,31000,116698,59765,64000,20232,96464,262144⟩,
  ⟨15728,16347,31000,116698,57640,64000,19888,96808,262144⟩,
  ⟨16348,16810,31000,116698,56034,64000,19631,97065,262144⟩,
  ⟨16811,17167,31000,116698,54794,64000,19433,97263,262144⟩,
  ⟨17168,17448,31000,116697,53814,64000,19277,97418,262144⟩,
  ⟨17449,17672,31000,116698,53029,64000,19153,97543,262144⟩,
  ⟨17673,17852,31000,116698,52393,64000,19053,97643,262144⟩,
  ⟨17853,17998,31000,116698,51877,64000,18972,97724,262144⟩,
  ⟨17999,18119,31000,116698,51454,64000,18905,97791,262144⟩,
  ⟨18120,18218,31000,116698,51101,64000,18850,97846,262144⟩,
  ⟨18219,18301,31000,116698,50811,64000,18804,97892,262144⟩,
  ⟨18302,18369,31000,116697,50566,64000,18766,97929,262144⟩,
  ⟨18370,18425,31000,116698,50364,64000,18735,97961,262144⟩,
  ⟨18426,18472,31000,116698,50198,64000,18709,97987,262144⟩,
  ⟨18473,18511,31000,116697,50058,64000,18687,98008,262144⟩,
  ⟨18512,18544,31000,116698,49941,64000,18669,98027,262144⟩,
  ⟨18545,18573,31000,116698,49843,64000,18653,98043,262144⟩,
  ⟨18574,18596,31000,116697,49756,64000,18640,98055,262144⟩,
  ⟨18597,18616,31000,116698,49687,64000,18629,98067,262144⟩,
  ⟨18617,18618,31000,116670,49627,64000,18619,98049,262144⟩]

private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18618) :
    ∃ r : Rate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : Rate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18618) : ∃ r : Rate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : Rate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18618 ∧ 31000 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 116700 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18618 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65066 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem tight : r.c+2 ≤ 116700 := h.good.2.2.2.2.2.1

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18618) ∧
    r.wt d + 2000010 ≤ r.graph*(r.x-18618) ∧
    (r.c+1)*r.surface+1167000 < 7700000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 558000000000000 ∧
    (r.x+d+2)*1000000 + r.wt d ≤ 51000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  have hr : r.x + d + 2 ≤ r.x + r.hi + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
  exact ⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
    (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩

include h in
theorem determinant {y : ℕ} (ha : r.alpha ≤ y) (hb : y ≤ r.beta) :
    y*y + 2*y + 10 ≤ r.c*(y-18618) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18618 + r.c*(y-18618) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18618 + r.c*(r.alpha-18618) = r.c*r.alpha := by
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
    (hmax : h' ≤ 65066 + d) (hn : n ≤ 262144) (hnn : 0 ≤ μ)
    (hfloor : h'-5 ≤ n*μ) (hpair : n*(1-μ)^2 ≤ 132017) :
    (r.alpha : ℝ) + h' - 65061 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65061 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-5 ≤ (65061 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hbound : h'-5 ≤ r.cross*μ := by
    rcases le_or_gt n (r.cross : ℝ) with h₁|h₁
    · exact hfloor.trans (mul_le_mul_of_nonneg_right h₁ hnn)
    apply hh'.trans
    apply after_cross hm hm' h₁ _ hpair
    rcases hcr with H|H
    · have hx : (r.cross : ℝ) = 262144 := by exact_mod_cast H
      linarith only [hn,h₁,hx]
    have hc : 132017*(r.cross : ℝ) ≤ ((r.cross - (65061 + r.hi) : ℕ) : ℝ)^2 := by
      exact_mod_cast H
    rw [Nat.cast_sub hh,Nat.cast_add,Nat.cast_ofNat] at hc
    exact hc
  have hp' : ((r.alpha : ℝ)+r.hi+5)*r.cross ≤ (r.c : ℝ)*(65061+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65056) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {n μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65066+d)
    (hn : n ≤ 262144) (hμ : 0 ≤ μ)
    (hfloor : u-5 ≤ n*μ) (hpair : n*(1-μ)^2 ≤ 132017)
    (hminor : (r.c : ℝ)*(s-18618+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65065)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18618:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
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
    ∑ i ∈ s, (p.hit i)^2 ≤ 132017 := by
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
    _ ≤ ∑ z ∈ p.support, p.weight z * 132017 := by
      apply sum_le_sum
      intro z hz
      apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
      rw [p.sum_hit]
      have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 132012 z
        (by rw [← IRSProfile.card_index]; exact card_le_univ _) (by
          intro y hy hne
          have hd := f.pair_hits (p.inside hz) (p.inside hy) hne.symm
          rw [inter_assoc]
          exact (card_le_card (inter_subset_right (s₁ := s))).trans (hd.trans (by decide)))
      exact hh.trans_eq (by norm_num)
    _ = _ := by rw [← sum_mul, p.total, one_mul]

theorem reduced (b : Duo P1.node f.r s 132012) :
    ∑ i ∈ s, p.hit i ≤ (b.a : ℝ)+5 := by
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
  apply p.except v b.a z
  · rw [← IRSProfile.card_index]
    exact card_le_univ _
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

theorem find_site (b : Duo P1.node f.r s 132012) (hs : s.Nonempty) :
    ∃ i ∈ s, 0 ≤ 1-p.hit i ∧
      (s.card:ℝ)-b.a-5 ≤ s.card*(1-p.hit i) ∧ s.card*(1-(1-p.hit i))^2 ≤ 132017 := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s p.hit hs
  refine ⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,?_⟩
  · have hx := (sum_le_sum hmin).trans (p.reduced b)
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
    (g : Duo P1.node f.r s 132012) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65066 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-18618:ℕ):ℝ)
          else ((r.beta-18618:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  obtain ⟨i,hi,hμ,hfloor,hpair⟩ := p.find_site g hs
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65066+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hu : (s.card : ℝ)-g.a ≤ 65066 + b.d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  have hn : (s.card : ℝ) ≤ 262144 := by
    exact_mod_cast (show s.card ≤ 262144 by rw [← IRSProfile.card_index]; exact card_le_univ _)
  apply hr.impossible (s := (x₀:ℝ)) (by exact_mod_cast hx₂) hu hn hμ hfloor hpair
  obtain ⟨_,_,_,_,_,_,_,hα,hβ,_⟩ := hr.bounds
  have hbx : x₀ ≤ r.beta := hx₂.trans hβ.le
  have hbx' : (x₀:ℝ) ≤ r.beta := by exact_mod_cast hbx
  have hA : (A:ℝ)+g.a+65066 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65065 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  rw [p.sum_base, Nat.cast_sub (hα.trans hβ).le, Nat.cast_add,Nat.cast_add,
    Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hc
  push_cast at hc
  rw [Nat.cast_sub hbx] at hc
  have hbase : (x₀:ℝ)-18618 ≤ ((x₀-18618:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show x₀ ≤ (x₀-18618)+18618 by omega)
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

theorem size_bound {k : ℕ} (hk : k=262144) (hx : x ≤ 65066) :
    197078+x < k+132012 := by omega

theorem price_bound {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=197078+x) :
    t+a+65066 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65066) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 132012) (A : ℕ),
      s.Nonempty ∧ A+g.a+65066 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 197078+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 197078+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=197078+x) ha hb hq hn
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
  have hy : 18618 ≤ y := ha.le.trans h₁
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  generalize hδ : (18618:ℕ) = δ at hd hy
  have hs (z : K) (hz : z ∈ C.p.support) :=
    Family.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
  have hk := C.cut _ _ (fun _ => y-δ) hne (square_cost (hd.trans hy) hn)
    (fun _ _ => by omega) (fun z hz => Ideal.mem_sup_right (hs z hz))
  rw [←hδ,←sum_mul,C.p.total,one_mul] at hk
  have hx : r.c*(y-18618) ≤ y*y-b.d*b.d+2*y := by exact_mod_cast hk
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
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-18618 else r.beta-18618) hne hw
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
