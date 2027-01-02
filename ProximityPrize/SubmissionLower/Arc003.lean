-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc002
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 55000
section
set_option autoImplicit false
/- AsterFeed71 -/
section
/-! Turning a denominator-cleared Taylor stream of the value coordinate into
the two streams of the shifted interpolation problem. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
def defect(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ)(P Q:Polynomial E):=
 ofFn n fun i=>D^i.val*MvPolynomial.C (P.coeff i) -
  ∑j∈antidiagonal i.val,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2
theorem amy(hD:abo w c D)
  (hG:∀i<n,abo w (i*c+c) (G i))(P Q:Polynomial E)
  (i:ℕ)(hi:i<n):
  abo w (i*c+c) ((defect D G n P Q).coeff i):=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi]
 refine(abo.mono ((hD.pow i).mul (abo.const _)) (by omega)).sub ?_
 refine abo.sum fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 have h:=((hD.pow j.1).mul (abo.const (Q.coeff j.1))).mul (hG j.2 (by omega))
 exact h.mono (by rw[add_zero,←add_assoc,←add_mul,he])
theorem amz(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  {A:Polynomial F}(hG:∀i<n,φ (G i)=(φ D)^i*A.coeff i)
  (P Q:Polynomial E)(i:ℕ)(hi:i<n):
  φ ((defect D G n P Q).coeff i) =
   (φ D)^i*(P.map ρ-Q.map ρ*A).coeff i:=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
  coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
 apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
 refine sum_congr rfl fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 rw[map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,←he,pow_add]
 ring
namespace Family.Basis
def anr(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def ans(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem ant(b:f.Basis)(ι:K →+* E)(u:E)
  (hD:abo w c D)(hG:∀i<n,abo w (i*c+c) (G i)):
  ajS w c c n (b.anr ι u D G n) (b.ans ι u D G n):=
 ⟨amy hD hG _ _,amy hD hG _ _⟩
theorem anv(b:f.Basis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.ajY ι u D (b.anr ι u D G n) (b.ans ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=amz (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←al4,←anF] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end Family.Basis
end aaa
end
end
/- AsterRate71 -/
section
/-! Common integer windows for the scalar and regular graph determinant estimates. -/
namespace aaa
structure aeQ where
 lo:ℕ
 hi:ℕ
 x:ℕ
 c:ℕ
 agK:ℕ
 graph:ℕ
 alpha:ℕ
 beta:ℕ
 cross:ℕ
namespace aeQ
def wt(r:aeQ)(d:ℕ):=r.x*r.x+2*r.x-d*d
def amg(r:aeQ):Prop:=
  r.lo≤r.hi∧r.hi≤18836 ∧
  31008≤r.x∧r.x≤37236 ∧
  95000≤r.c∧r.c+2≤117765 ∧
  49584≤r.agK∧64000≤r.graph∧r.c≤r.cross ∧
  18836<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65032 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18836)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18836)+r.lo*r.lo ∧
  65030+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178276+(65030+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(65030+r.hi) ∧
  r.wt r.lo<r.agK*(r.x-18836) ∧
  r.wt r.lo+1600010≤r.graph*(r.x-18836) ∧
  (r.c+1)*r.agK+117765<7732000000 ∧
  (r.c+1)*r.graph*r.graph≤570000000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18836)*(r.agK+1240) ∧
  (r.c+1)*(r.agK+1240)≤89000^2∧r.agK≤75359 ∧
  79000*r.agK+(r.c+1)*1380≤6086500000 ∧
  77000*r.agK+(r.c+1)*1510≤77000*75359+1510*100000
instance (r:aeQ):Decidable r.amg:=by unfold amg;infer_instance
def chain:ℕ→ List aeQ→Bool
 | l,[]=>decide (18836<l)
 | l,r :: rs=>decide (r.lo=l∧r.amg) && chain (r.hi+1) rs
theorem amI{d l:ℕ}{rs:List aeQ}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18836):
  ∃r:aeQ,r.amg∧r.lo≤d∧d≤r.hi:=by
 induction rs generalizing l with
 | nil=>
  simp[chain] at h
  omega
 | cons r rs ih=>
  rw[chain,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hl,hr⟩,ht⟩
  by_cases h':d≤r.hi
  · exact⟨r,hr,hl.symm ▸ h₁,h'⟩
  · exact ih ht (by omega)
private def table:List aeQ:=[
 ⟨0,170,37236,96476,75359,75446,25663,70811,243476⟩,
 ⟨171,238,37236,96591,75357,75444,25645,70944,243544⟩,
 ⟨239,273,37236,96648,75356,75443,25636,71010,243579⟩,
 ⟨274,307,37236,96705,75355,75442,25627,71076,243613⟩,
 ⟨308,341,37236,96762,75354,75441,25618,71142,243647⟩,
 ⟨342,376,37236,96820,75353,75439,25609,71209,243682⟩,
 ⟨377,443,37236,96933,75351,75438,25592,71339,243749⟩,
 ⟨444,546,37236,97106,75348,75435,25565,71539,243852⟩,
 ⟨547,715,37236,97390,75343,75430,25522,71866,244021⟩,
 ⟨716,1122,37236,98079,75331,75418,25420,72657,244428⟩,
 ⟨1123,2430,37236,100320,75290,75377,25108,75210,245736⟩,
 ⟨2431,2941,37236,100994,75038,75125,24934,76058,246247⟩,
 ⟨2942,3244,37236,101399,74888,74975,24833,76564,246550⟩,
 ⟨3245,3447,37236,101672,74787,74874,24766,76904,246753⟩,
 ⟨3448,3597,37236,101874,74713,74800,24717,77155,246903⟩,
 ⟨3598,3714,37236,102033,74655,74742,24679,77352,247020⟩,
 ⟨3715,3806,37236,102157,74609,74696,24649,77506,247112⟩,
 ⟨3807,3881,37236,102260,74571,74658,24625,77633,247187⟩,
 ⟨3882,3945,37236,102347,74540,74627,24604,77741,247251⟩,
 ⟨3946,3999,37236,102421,74513,74600,24587,77832,247305⟩,
 ⟨4000,4047,37236,102487,74489,74576,24572,77913,247353⟩,
 ⟨4048,4090,37232,102545,74468,74555,24558,77985,247396⟩,
 ⟨4091,4127,37223,102596,74449,74536,24546,78048,247433⟩,
 ⟨4128,4159,37215,102640,74433,74520,24536,78102,247465⟩,
 ⟨4160,4189,37207,102683,74418,74505,24527,78154,247495⟩,
 ⟨4190,4216,37201,102718,74405,74492,24518,78198,247522⟩,
 ⟨4217,4241,37194,102752,74392,74479,24510,78240,247547⟩,
 ⟨4242,4264,37189,102785,74381,74468,24503,78280,247570⟩,
 ⟨4265,4286,37183,102815,74370,74457,24496,78317,247592⟩,
 ⟨4287,4305,37178,102841,74360,74447,24490,78349,247611⟩,
 ⟨4306,4324,37174,102867,74351,74438,24484,78381,247630⟩,
 ⟨4325,4343,37169,102893,74342,74429,24478,78413,247649⟩,
 ⟨4344,4359,37165,102916,74333,74420,24473,78441,247665⟩,
 ⟨4360,4374,37161,102935,74325,74413,24468,78465,247680⟩,
 ⟨4375,4388,37157,102956,74318,74406,24464,78490,247694⟩,
 ⟨4389,4403,37154,102976,74312,74399,24459,78515,247709⟩,
 ⟨4404,4416,37150,102994,74304,74392,24455,78537,247722⟩,
 ⟨4417,4429,37147,103012,74298,74386,24451,78559,247735⟩,
 ⟨4430,4442,37144,103030,74292,74379,24447,78581,247748⟩,
 ⟨4443,4454,37141,103046,74286,74373,24443,78601,247760⟩,
 ⟨4455,4467,37138,103064,74280,74367,24439,78623,247773⟩,
 ⟨4468,4478,37135,103081,74273,74361,24436,78643,247784⟩,
 ⟨4479,4490,37132,103097,74268,74355,24432,78663,247796⟩,
 ⟨4491,4500,37129,103111,74262,74350,24429,78680,247806⟩,
 ⟨4501,4510,37127,103125,74257,74345,24426,78697,247816⟩,
 ⟨4511,4521,37124,103139,74252,74340,24422,78715,247827⟩,
 ⟨4522,4532,37122,103155,74247,74334,24419,78734,247838⟩,
 ⟨4533,4542,37119,103170,74241,74329,24416,78752,247848⟩,
 ⟨4543,4552,37116,103184,74236,74324,24413,78769,247858⟩,
 ⟨4553,4561,37114,103196,74231,74319,24410,78784,247867⟩,
 ⟨4562,4570,37112,103207,74227,74315,24407,78798,247876⟩,
 ⟨4571,4580,37109,103222,74222,74310,24404,78816,247886⟩,
 ⟨4581,4590,37107,103236,74217,74305,24401,78833,247896⟩,
 ⟨4591,4600,37104,103250,74212,74300,24398,78850,247906⟩,
 ⟨4601,4610,37102,103264,74207,74295,24395,78867,247916⟩,
 ⟨4611,4621,37099,103278,74202,74290,24391,78885,247927⟩,
 ⟨4622,4632,37097,103294,74197,74284,24388,78904,247938⟩,
 ⟨4633,4642,37094,103309,74191,74279,24385,78922,247948⟩,
 ⟨4643,4653,37091,103323,74186,74274,24381,78940,247959⟩,
 ⟨4654,4664,37089,103339,74181,74268,24378,78959,247970⟩,
 ⟨4665,4674,37086,103353,74175,74263,24375,78976,247980⟩,
 ⟨4675,4686,37083,103368,74170,74257,24371,78995,247992⟩,
 ⟨4687,4699,37080,103387,74164,74251,24367,79018,248005⟩,
 ⟨4700,4710,37077,103403,74157,74245,24364,79037,248016⟩,
 ⟨4711,4722,37074,103419,74151,74239,24360,79057,248028⟩,
 ⟨4723,4735,37071,103437,74145,74233,24356,79079,248041⟩,
 ⟨4736,4748,37067,103455,74138,74226,24352,79101,248054⟩,
 ⟨4749,4762,37064,103476,74132,74219,24348,79126,248068⟩,
 ⟨4763,4777,37060,103495,74124,74212,24343,79150,248083⟩,
 ⟨4778,4791,37056,103516,74116,74204,24339,79175,248097⟩,
 ⟨4792,4806,37053,103536,74109,74197,24334,79200,248112⟩,
 ⟨4807,4822,37049,103558,74101,74189,24329,79227,248128⟩,
 ⟨4823,4839,37045,103582,74093,74181,24324,79256,248145⟩,
 ⟨4840,4856,37040,103607,74084,74172,24319,79286,248162⟩,
 ⟨4857,4874,37036,103630,74075,74163,24313,79315,248180⟩,
 ⟨4875,4894,37031,103659,74065,74153,24307,79350,248200⟩,
 ⟨4895,4915,37025,103689,74054,74142,24301,79386,248221⟩,
 ⟨4916,4938,37020,103722,74043,74131,24294,79426,248244⟩,
 ⟨4939,4964,37013,103758,74030,74118,24286,79470,248270⟩,
 ⟨4965,4991,37006,103797,74016,74104,24278,79517,248297⟩,
 ⟨4992,5019,36999,103834,74001,74090,24269,79563,248325⟩,
 ⟨5020,5050,36991,103879,73986,74074,24260,79617,248356⟩,
 ⟨5051,5086,36983,103929,73969,74057,24249,79678,248392⟩,
 ⟨5087,5125,36973,103984,73949,74037,24237,79745,248431⟩,
 ⟨5126,5169,36962,104046,73927,74015,24224,79820,248475⟩,
 ⟨5170,5219,36949,104117,73902,73990,24209,79906,248525⟩,
 ⟨5220,5276,36935,104198,73873,73961,24192,80004,248582⟩,
 ⟨5277,5342,36918,104290,73840,73928,24172,80116,248648⟩,
 ⟨5343,5417,36899,104398,73801,73890,24150,80246,248723⟩,
 ⟨5418,5508,36877,104527,73757,73845,24123,80402,248814⟩,
 ⟨5509,5616,36849,104681,73701,73790,24091,80588,248922⟩,
 ⟨5617,5749,36816,104870,73635,73724,24052,80816,249055⟩,
 ⟨5750,5915,36773,105109,73550,73640,24004,81103,249221⟩,
 ⟨5916,6053,36719,105276,73442,73532,23955,81319,249359⟩,
 ⟨6054,6165,36673,105409,73350,73439,23915,81492,249471⟩,
 ⟨6166,6259,36635,105520,73273,73363,23881,81637,249565⟩,
 ⟨6260,6338,36602,105615,73207,73297,23853,81760,249644⟩,
 ⟨6339,6405,36574,105695,73151,73241,23829,81864,249711⟩,
 ⟨6406,6464,36550,105765,73103,73193,23808,81955,249770⟩,
 ⟨6465,6515,36528,105827,73060,73151,23790,82035,249821⟩,
 ⟨6516,6560,36510,105880,73023,73113,23774,82104,249866⟩,
 ⟨6561,6602,36493,105930,72989,73080,23759,82169,249908⟩,
 ⟨6603,6639,36477,105975,72958,73049,23746,82227,249945⟩,
 ⟨6640,6673,36463,106016,72930,73021,23734,82280,249979⟩,
 ⟨6674,6702,36451,106051,72905,72995,23724,82325,250008⟩,
 ⟨6703,6730,36440,106085,72883,72973,23714,82369,250036⟩,
 ⟨6731,6756,36429,106116,72861,72952,23705,82409,250062⟩,
 ⟨6757,6779,36419,106144,72841,72932,23697,82445,250085⟩,
 ⟨6780,6801,36410,106171,72824,72915,23689,82480,250107⟩,
 ⟨6802,6821,36402,106195,72807,72898,23682,82511,250127⟩,
 ⟨6822,6840,36394,106219,72791,72882,23676,82541,250146⟩,
 ⟨6841,6857,36386,106240,72776,72867,23670,82568,250163⟩,
 ⟨6858,6874,36380,106260,72763,72854,23664,82594,250180⟩,
 ⟨6875,6889,36373,106279,72750,72841,23659,82618,250195⟩,
 ⟨6890,6903,36367,106296,72738,72829,23654,82640,250209⟩,
 ⟨6904,6917,36362,106312,72727,72818,23649,82661,250223⟩,
 ⟨6918,6929,36356,106328,72716,72807,23645,82681,250235⟩,
 ⟨6930,6941,36351,106343,72706,72798,23641,82700,250247⟩,
 ⟨6942,6952,36347,106355,72697,72788,23637,82716,250258⟩,
 ⟨6953,6963,36342,106368,72688,72780,23633,82733,250269⟩,
 ⟨6964,6974,36338,106381,72679,72771,23629,82750,250280⟩,
 ⟨6975,6983,36334,106392,72671,72762,23626,82764,250289⟩,
 ⟨6984,6993,36330,106406,72663,72755,23623,82781,250299⟩,
 ⟨6994,7003,36326,106417,72655,72747,23619,82796,250309⟩,
 ⟨7004,7012,36322,106428,72647,72739,23616,82810,250318⟩,
 ⟨7013,7021,36318,106439,72640,72732,23613,82824,250327⟩,
 ⟨7022,7029,36315,106448,72633,72725,23610,82836,250335⟩,
 ⟨7030,7036,36312,106458,72627,72718,23608,82848,250342⟩,
 ⟨7037,7044,36309,106467,72621,72712,23605,82860,250350⟩,
 ⟨7045,7052,36305,106478,72614,72706,23602,82874,250358⟩,
 ⟨7053,7059,36302,106486,72608,72700,23600,82884,250365⟩,
 ⟨7060,7067,36299,106495,72602,72694,23597,82896,250373⟩,
 ⟨7068,7073,36296,106503,72596,72688,23595,82906,250379⟩,
 ⟨7074,7079,36294,106510,72591,72683,23593,82915,250385⟩,
 ⟨7080,7085,36291,106518,72586,72678,23591,82925,250391⟩,
 ⟨7086,7091,36289,106525,72581,72673,23589,82934,250397⟩,
 ⟨7092,7097,36286,106533,72576,72668,23587,82944,250403⟩,
 ⟨7098,7102,36284,106538,72572,72663,23585,82951,250408⟩,
 ⟨7103,7108,36282,106546,72567,72659,23583,82961,250414⟩,
 ⟨7109,7114,36280,106553,72563,72654,23581,82970,250420⟩,
 ⟨7115,7119,36277,106558,72558,72649,23579,82977,250425⟩,
 ⟨7120,7125,36275,106566,72554,72645,23577,82987,250431⟩,
 ⟨7126,7130,36273,106573,72549,72640,23575,82996,250436⟩,
 ⟨7131,7134,36271,106577,72545,72636,23574,83001,250440⟩,
 ⟨7135,7140,36269,106585,72541,72633,23572,83011,250446⟩,
 ⟨7141,7145,36266,106591,72536,72628,23570,83019,250451⟩,
 ⟨7146,7149,36264,106596,72532,72624,23569,83025,250455⟩,
 ⟨7150,7154,36263,106601,72529,72621,23567,83032,250460⟩,
 ⟨7155,7158,36261,106608,72525,72617,23566,83040,250464⟩,
 ⟨7159,7163,36259,106613,72522,72614,23564,83047,250469⟩,
 ⟨7164,7167,36257,106619,72518,72609,23563,83054,250473⟩,
 ⟨7168,7172,36255,106624,72514,72606,23561,83061,250478⟩,
 ⟨7173,7176,36253,106630,72510,72602,23560,83068,250482⟩,
 ⟨7177,7180,36252,106633,72507,72599,23558,83073,250486⟩,
 ⟨7181,7184,36250,106639,72504,72595,23557,83080,250490⟩,
 ⟨7185,7188,36248,106645,72500,72592,23556,83087,250494⟩,
 ⟨7189,7192,36247,106648,72497,72589,23554,83092,250498⟩,
 ⟨7193,7196,36245,106654,72494,72586,23553,83099,250502⟩,
 ⟨7197,7201,36243,106660,72490,72582,23551,83107,250507⟩,
 ⟨7202,7205,36241,106666,72486,72578,23550,83114,250511⟩,
 ⟨7206,7209,36240,106670,72483,72575,23548,83120,250515⟩,
 ⟨7210,7213,36238,106675,72480,72572,23547,83126,250519⟩,
 ⟨7214,7216,36236,106679,72476,72568,23546,83131,250522⟩,
 ⟨7217,7219,36235,106682,72474,72566,23545,83135,250525⟩,
 ⟨7220,7223,36234,106688,72471,72563,23544,83142,250529⟩,
 ⟨7224,7227,36232,106691,72468,72560,23542,83147,250533⟩,
 ⟨7228,7231,36231,106697,72465,72557,23541,83154,250537⟩,
 ⟨7232,7234,36229,106701,72461,72553,23540,83159,250540⟩,
 ⟨7235,7237,36228,106705,72459,72551,23539,83164,250543⟩,
 ⟨7238,7240,36226,106709,72456,72548,23538,83169,250546⟩,
 ⟨7241,7243,36225,106713,72454,72546,23537,83174,250549⟩,
 ⟨7244,7246,36224,106716,72451,72543,23536,83178,250552⟩,
 ⟨7247,7249,36223,106720,72449,72541,23535,83183,250555⟩,
 ⟨7250,7254,36221,106725,72446,72538,23533,83190,250560⟩,
 ⟨7255,7258,36219,106731,72442,72534,23532,83197,250564⟩,
 ⟨7259,7261,36218,106735,72439,72531,23531,83202,250567⟩,
 ⟨7262,7265,36216,106739,72436,72528,23529,83208,250571⟩,
 ⟨7266,7269,36215,106744,72433,72525,23528,83214,250575⟩,
 ⟨7270,7272,36213,106748,72430,72522,23527,83219,250578⟩,
 ⟨7273,7275,36212,106752,72427,72519,23526,83224,250581⟩,
 ⟨7276,7278,36211,106755,72425,72517,23525,83228,250584⟩,
 ⟨7279,7281,36209,106759,72422,72514,23524,83233,250587⟩,
 ⟨7282,7284,36208,106763,72420,72512,23523,83238,250590⟩,
 ⟨7285,7287,36207,106767,72417,72509,23522,83243,250593⟩,
 ⟨7288,7289,36206,106768,72415,72507,23521,83245,250595⟩,
 ⟨7290,7292,36205,106772,72413,72505,23520,83250,250598⟩,
 ⟨7293,7296,36203,106778,72410,72502,23519,83257,250602⟩,
 ⟨7297,7299,36202,106782,72407,72499,23518,83262,250605⟩,
 ⟨7300,7304,36200,106787,72404,72497,23516,83269,250610⟩,
 ⟨7305,7307,36198,106791,72400,72492,23515,83274,250613⟩,
 ⟨7308,7310,36197,106795,72398,72490,23514,83279,250616⟩,
 ⟨7311,7313,36196,106798,72395,72487,23513,83283,250619⟩,
 ⟨7314,7316,36195,106802,72393,72485,23512,83288,250622⟩,
 ⟨7317,7319,36193,106806,72390,72482,23511,83293,250625⟩,
 ⟨7320,7322,36192,106810,72388,72480,23510,83298,250628⟩,
 ⟨7323,7325,36191,106814,72385,72477,23509,83303,250631⟩,
 ⟨7326,7328,36190,106817,72383,72475,23508,83307,250634⟩,
 ⟨7329,7331,36188,106821,72380,72472,23507,83312,250637⟩,
 ⟨7332,7334,36187,106825,72377,72470,23506,83317,250640⟩,
 ⟨7335,7337,36186,106829,72375,72467,23505,83322,250643⟩,
 ⟨7338,7342,36184,106834,72372,72465,23503,83329,250648⟩,
 ⟨7343,7346,36182,106840,72368,72460,23502,83336,250652⟩,
 ⟨7347,7350,36181,106844,72365,72457,23500,83342,250656⟩,
 ⟨7351,7354,36179,106849,72361,72454,23499,83348,250660⟩,
 ⟨7355,7357,36177,106853,72358,72450,23498,83353,250663⟩,
 ⟨7358,7361,36176,106859,72355,72448,23497,83360,250667⟩,
 ⟨7362,7365,36174,106862,72352,72444,23495,83365,250671⟩,
 ⟨7366,7369,36173,106868,72349,72441,23494,83372,250675⟩,
 ⟨7370,7374,36171,106874,72345,72438,23492,83380,250680⟩,
 ⟨7375,7378,36169,106879,72341,72433,23491,83386,250684⟩,
 ⟨7379,7383,36167,106884,72338,72430,23489,83393,250689⟩,
 ⟨7384,7387,36165,106890,72333,72426,23488,83400,250693⟩,
 ⟨7388,7392,36163,106896,72330,72422,23486,83408,250698⟩,
 ⟨7393,7396,36161,106902,72326,72418,23485,83415,250702⟩,
 ⟨7397,7401,36159,106907,72322,72415,23483,83422,250707⟩,
 ⟨7402,7407,36157,106914,72318,72410,23481,83431,250713⟩,
 ⟨7408,7412,36155,106921,72313,72405,23479,83440,250718⟩,
 ⟨7413,7416,36153,106926,72309,72401,23478,83446,250722⟩,
 ⟨7417,7422,36151,106933,72305,72398,23476,83455,250728⟩,
 ⟨7423,7427,36148,106938,72300,72392,23474,83462,250733⟩,
 ⟨7428,7431,36146,106945,72296,72388,23473,83470,250737⟩,
 ⟨7432,7437,36144,106952,72292,72385,23471,83479,250743⟩,
 ⟨7438,7442,36142,106957,72287,72380,23469,83486,250748⟩,
 ⟨7443,7448,36140,106965,72283,72375,23467,83496,250754⟩,
 ⟨7449,7454,36137,106972,72278,72370,23465,83505,250760⟩,
 ⟨7455,7460,36135,106980,72273,72365,23463,83515,250766⟩,
 ⟨7461,7466,36132,106987,72267,72360,23461,83524,250772⟩,
 ⟨7467,7472,36129,106995,72262,72355,23459,83534,250778⟩,
 ⟨7473,7478,36127,107003,72257,72350,23457,83544,250784⟩,
 ⟨7479,7484,36124,107010,72252,72344,23455,83553,250790⟩,
 ⟨7485,7490,36122,107018,72247,72339,23453,83563,250796⟩,
 ⟨7491,7497,36119,107028,72241,72334,23451,83575,250803⟩,
 ⟨7498,7505,36116,107036,72235,72328,23448,83586,250811⟩,
 ⟨7506,7513,36112,107046,72228,72321,23445,83599,250819⟩,
 ⟨7514,7520,36109,107055,72221,72314,23443,83610,250826⟩,
 ⟨7521,7528,36106,107064,72215,72308,23440,83622,250834⟩,
 ⟨7529,7537,36102,107076,72208,72301,23437,83637,250843⟩,
 ⟨7538,7546,36098,107087,72200,72293,23434,83651,250852⟩,
 ⟨7547,7555,36095,107098,72193,72285,23431,83665,250861⟩,
 ⟨7556,7564,36091,107109,72185,72277,23428,83679,250870⟩,
 ⟨7565,7573,36087,107121,72177,72270,23425,83694,250879⟩,
 ⟨7574,7583,36083,107134,72169,72262,23422,83710,250889⟩,
 ⟨7584,7594,36078,107147,72160,72253,23418,83727,250900⟩,
 ⟨7595,7606,36073,107162,72150,72243,23414,83746,250912⟩,
 ⟨7607,7618,36068,107177,72140,72233,23410,83765,250924⟩,
 ⟨7619,7630,36063,107192,72129,72222,23406,83784,250936⟩,
 ⟨7631,7642,36058,107207,72119,72212,23402,83803,250948⟩,
 ⟨7643,7656,36052,107225,72108,72201,23397,83826,250962⟩,
 ⟨7657,7669,36046,107241,72096,72189,23393,83846,250975⟩,
 ⟨7670,7684,36040,107260,72084,72177,23388,83870,250990⟩,
 ⟨7685,7699,36034,107279,72071,72164,23383,83894,251005⟩,
 ⟨7700,7717,36027,107301,72057,72150,23377,83922,251023⟩,
 ⟨7718,7735,36019,107324,72041,72134,23371,83951,251041⟩,
 ⟨7736,7753,36011,107346,72025,72118,23365,83979,251059⟩,
 ⟨7754,7773,36003,107370,72009,72102,23358,84010,251079⟩,
 ⟨7774,7795,35994,107399,71991,72084,23351,84046,251101⟩,
 ⟨7796,7819,35984,107429,71971,72064,23343,84084,251125⟩,
 ⟨7820,7844,35973,107461,71949,72042,23335,84124,251150⟩,
 ⟨7845,7871,35961,107495,71926,72019,23326,84167,251177⟩,
 ⟨7872,7901,35949,107533,71901,71995,23316,84215,251207⟩,
 ⟨7902,7935,35935,107576,71873,71967,23305,84269,251241⟩,
 ⟨7936,7971,35919,107621,71842,71936,23293,84326,251277⟩,
 ⟨7972,8011,35902,107672,71808,71902,23280,84390,251317⟩,
 ⟨8012,8055,35884,107726,71771,71865,23265,84459,251361⟩,
 ⟨8056,8105,35863,107791,71729,71823,23249,84540,251411⟩,
 ⟨8106,8160,35839,107860,71682,71776,23231,84627,251466⟩,
 ⟨8161,8223,35813,107942,71629,71723,23211,84729,251529⟩,
 ⟨8224,8296,35782,108034,71568,71663,23187,84845,251602⟩,
 ⟨8297,8377,35747,108138,71499,71592,23161,84975,251683⟩,
 ⟨8378,8469,35707,108255,71422,71512,23131,85122,251775⟩,
 ⟨8470,8576,35661,108390,71333,71420,23096,85292,251882⟩,
 ⟨8577,8700,35607,108548,71229,71312,23056,85490,252006⟩,
 ⟨8701,8846,35543,108736,71106,71184,23009,85725,252152⟩,
 ⟨8847,9021,35466,108961,70958,71031,22954,86005,252327⟩,
 ⟨9022,9238,35371,109243,70776,70843,22886,86355,252544⟩,
 ⟨9239,9510,35251,109599,70545,70603,22802,86795,252816⟩,
 ⟨9511,9865,35095,110068,70245,70292,22694,87372,253171⟩,
 ⟨9866,10346,34882,110711,69837,69867,22551,88158,253652⟩,
 ⟨10347,11036,34576,111650,69250,69258,22353,89295,254342⟩,
 ⟨11037,12103,34100,113137,68340,68309,22062,91073,255409⟩,
 ⟨12104,13500,33269,114904,66756,66652,21635,93267,256806⟩,
 ⟨13501,14814,31972,117762,64305,64068,21052,96708,262144⟩,
 ⟨14815,15700,31008,117762,61451,64000,20564,97196,262144⟩,
 ⟨15701,16337,31008,117762,59230,64000,20213,97547,262144⟩,
 ⟨16338,16815,31008,117763,57553,64000,19950,97811,262144⟩,
 ⟨16816,17184,31008,117763,56251,64000,19747,98014,262144⟩,
 ⟨17185,17474,31008,117763,55221,64000,19587,98174,262144⟩,
 ⟨17475,17706,31008,117762,54395,64000,19459,98301,262144⟩,
 ⟨17707,17895,31008,117762,53724,64000,19355,98405,262144⟩,
 ⟨17896,18050,31008,117763,53172,64000,19270,98491,262144⟩,
 ⟨18051,18177,31008,117763,52714,64000,19200,98561,262144⟩,
 ⟨18178,18282,31008,117763,52336,64000,19142,98619,262144⟩,
 ⟨18283,18369,31008,117762,52021,64000,19094,98666,262144⟩,
 ⟨18370,18442,31008,117763,51759,64000,19054,98707,262144⟩,
 ⟨18443,18503,31008,117762,51539,64000,19020,98740,262144⟩,
 ⟨18504,18554,31008,117762,51353,64000,18992,98768,262144⟩,
 ⟨18555,18598,31008,117763,51198,64000,18968,98793,262144⟩,
 ⟨18599,18634,31008,117762,51064,64000,18948,98812,262144⟩,
 ⟨18635,18665,31008,117762,50954,64000,18931,98829,262144⟩,
 ⟨18666,18691,31008,117763,50859,64000,18917,98844,262144⟩,
 ⟨18692,18712,31008,117762,50779,64000,18905,98855,262144⟩,
 ⟨18713,18730,31008,117762,50714,64000,18895,98865,262144⟩,
 ⟨18731,18747,31008,117763,50659,64000,18886,98875,262144⟩,
 ⟨18748,18761,31008,117762,50607,64000,18878,98882,262144⟩,
 ⟨18762,18772,31008,117762,50563,64000,18872,98888,262144⟩,
 ⟨18773,18781,31008,117762,50530,64000,18867,98893,262144⟩,
 ⟨18782,18790,31008,117762,50502,64000,18862,98898,262144⟩,
 ⟨18791,18798,31008,117763,50474,64000,18858,98903,262144⟩,
 ⟨18799,18805,31008,117763,50449,64000,18854,98907,262144⟩,
 ⟨18806,18810,31008,117762,50428,64000,18851,98909,262144⟩,
 ⟨18811,18814,31008,117763,50412,64000,18849,98912,262144⟩,
 ⟨18815,18818,31008,117763,50400,64000,18847,98914,262144⟩,
 ⟨18819,18821,31008,117762,50387,64000,18845,98915,262144⟩,
 ⟨18822,18823,31008,117763,50378,64000,18844,98917,262144⟩,
 ⟨18824,18825,31008,117763,50372,64000,18843,98918,262144⟩,
 ⟨18826,18827,31008,117763,50366,64000,18842,98919,262144⟩,
 ⟨18828,18828,31008,117762,50360,64000,18841,98919,262144⟩,
 ⟨18829,18830,31008,117762,50357,64000,18840,98920,262144⟩,
 ⟨18831,18832,31008,117762,50350,64000,18839,98921,262144⟩,
 ⟨18833,18834,31008,117763,50344,64000,18838,98923,262144⟩,
 ⟨18835,18836,31008,117763,50338,64000,18837,98924,262144⟩]
set_option maxHeartbeats 16000000 in
private theorem anB:chain 0 table=true:=by decide+kernel
theorem amE{d:ℕ}(hd:d≤18836):
  ∃r:aeQ,r.amg∧r.lo≤d∧d≤r.hi:=
 amI anB (Nat.zero_le d) hd
structure Valid(r:aeQ) (d:ℕ):Prop where
 good:r.amg
 left:r.lo≤d
 right:d≤r.hi
theorem valid{d:ℕ}(hd:d≤18836):∃r:aeQ,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=amE hd
 exact⟨r,hr,h₁,h₂⟩
namespace Valid
variable{r:aeQ}{d:ℕ}(h:r.Valid d)
include h in
theorem aay:
  d≤18836∧31008≤r.x∧r.x≤37236 ∧
  95000≤r.c∧r.c+1≤117765∧49584≤r.agK∧64000≤r.graph ∧
  18836<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65032 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩
include h in
theorem anE:r.c+2≤117765:=h.good.2.2.2.2.2.1
include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem amH:r.wt d+21000000≤(r.x-18836)*(r.agK+1240):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 exact(Nat.add_le_add_right hw _).trans hp.1
include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem anc:(r.c+1)*(r.agK+1240)≤89000^2:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.1
include h in
theorem af6:r.agK≤75359:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.1
include h in
theorem amU:79000*r.agK+(r.c+1)*1380≤6086500000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.1
include h in
theorem anl:77000*r.agK+(r.c+1)*1510≤77000*75359+1510*100000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.2
include h in
theorem af7:
  r.wt d<r.agK*(r.x-18836) ∧
  r.wt d+1600010≤r.graph*(r.x-18836) ∧
  (r.c+1)*r.agK+117765<7732000000 ∧
  (r.c+1)*r.graph*r.graph≤570000000000000 ∧
  (r.x+d+2)*1000000+r.wt d≤51000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 have hr:r.x+d+2≤r.x+r.hi+2:=
  Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
 exact⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
  (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩
include h in
theorem determinant{y:ℕ}(ha:r.alpha≤y)(hb:y≤r.beta):
  y*y+2*y+10≤r.c*(y-18836)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18836+r.c*(y-18836)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18836+r.c*(r.alpha-18836)=r.c*r.alpha:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h6:y*y+r.alpha*r.beta≤y*r.alpha+y*r.beta:=by
  have hm:=Nat.mul_le_mul_left (r.beta-y) ha
  rw[Nat.sub_mul,Nat.sub_mul] at hm
  have h₁:=Nat.mul_le_mul_right r.alpha hb
  have h₂:=Nat.mul_le_mul_right y hb
  rw[mul_comm r.beta r.alpha] at h₁ hm
  rw[mul_comm r.beta y] at h₂ hm
  omega
 have h7:r.c*y=y*r.alpha+y*r.beta+2*y:=by rw[←he];ring
 have h8:r.c*r.alpha=r.alpha*r.alpha+r.alpha*r.beta+2*r.alpha:=by rw[←he];ring
 omega
end Valid
end aeQ
end aaa
end
/- AsterMiss71 -/
section
/-! The crossing bound for the weighted miss fraction, and the terminal
inequality excluding the rectangular Taylor minor with additional order. -/
noncomputable section
namespace aaa.aeQ
private theorem amQ{m c H h u t μ:ℝ}
  (hm:0< m)(hc:0≤c)(hcm:c≤ m)(hh:h≤H)
  (hμ:h≤ m*μ)(hprice:(u+H-t)*m≤c*H):
  u+h-t≤c*μ:=by
 apply le_of_mul_le_mul_right _ hm
 have h1:=mul_le_mul_of_nonneg_left hμ hc
 have h2:=mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
 linarith only[h1,h2,hprice]
namespace Valid
variable{r:aeQ}{d:ℕ}(h:r.Valid d)
include h in
/-- An additional match improves the minor order and can be charged as
a fractional miss. On the lower rows this gives a direct crossing bound. -/
theorem ami{n μ u δ:ℝ}
  (hu:u≤65032+d)(hn:n≤262144)(hμ:0≤μ)(hle:μ≤1)
  (hδ:0≤δ)(hfloor:u-2≤n*μ)
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178276+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178276+(65030+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243306:ℝ)≤r.cross:=by
  linarith only[hc,Nat.cast_nonneg (α:=ℝ) r.hi]
 have ha:u-2≤65030+(r.hi:ℝ):=by
  have hd:(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[hu,hd]
 have hx:=mul_le_mul_of_nonneg_right hl hδ
 rcases le_or_gt μ (1/3) with hm|hm
 · have hb:=hbulk (h.right.trans hsmall) hm
   have h₁:=mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
   have h₂:=mul_le_mul_of_nonneg_right hb hμ
   have h₃:=mul_le_mul_of_nonneg_right ha hμ
   have h₄:=mul_le_mul_of_nonneg_right hm hδ
   have h₅:=congrArg (fun v:ℝ=>v*μ) hc
   linarith only[h₁,h₂,h₃,h₄,h₅,hx,hδ]
 · have hh:(r.hi:ℝ)≤13500:=by exact_mod_cast hsmall
   linarith only[ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]
include h in
theorem am5{μ h':ℝ}
  (hmax:h'≤65032+d)(hbound:h'-2≤r.cross*μ):
  (r.alpha:ℝ)+h'-65030≤r.c*μ:=by
 obtain⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩:=h.good
 have hm:(0:ℝ)<r.cross:=by exact_mod_cast (show 0<r.cross by omega)
 have hm':(65030:ℝ)+r.hi≤r.cross:=by exact_mod_cast hh
 have hh':h'-2≤(65030:ℝ)+r.hi:=by
  have h':(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[h',hmax]
 have hp':((r.alpha:ℝ)+r.hi+2)*r.cross≤(r.c:ℝ)*(65030+r.hi):=by
  exact_mod_cast hp
 have hfinal:=amQ (u:=(r.alpha:ℝ)) (t:=65028) (c:=(r.c:ℝ))
  hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only[hp'])
 linarith only[hfinal]
include h in
theorem impossible{μ u s:ℝ}
  (hs:s≤r.alpha)(hu:u≤65032+d)(hcross:u-2≤(r.cross:ℝ)*μ)
  (hminor:(r.c:ℝ)*(s-18836+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-65031)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.aay
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have amJ:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18836:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast amJ
 rw[Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
 have h1:=mul_le_mul_of_nonneg_left (h.am5 hu hcross)
  (sub_nonneg.mpr (hs.trans hA))
 have h2:=congrArg (fun x:ℝ=>x*(s-r.alpha)) he'
 linarith only[hminor,hl,h1,h2,hs,hA]
end Valid
end aaa.aeQ
end
end
/- AsterDistribution71 -/
section
/-! Weighted sampling on any set of remaining sites. Choose a site of least
hit mass. Its miss probability satisfies both required one-dimensional bounds. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
structure Distribution(f:Family) where
 support:Finset K
 inside:support⊆f.aaR
 weight:K→ℝ
 pos:∀z∈support,0≤weight z
 total: ∑z∈support,weight z=1
 atom:∀z∈support,262144*weight z≤5
namespace Distribution
variable{f:Family}(p:Distribution f){s:Finset I}
def hit(i:I):= ∑z∈p.support,if i∈f.akt z then p.weight z else 0
theorem amM(i:I):0≤p.hit i:=by
 apply sum_nonneg
 intro z hz
 exact ite_nonneg (p.pos z hz) le_rfl
theorem amL(i:I):p.hit i≤1:=by
 rw[←p.total]
 apply sum_le_sum
 intro z hz
 split_ifs
 · exact le_rfl
 · exact p.pos z hz
theorem anA(s:Finset I):
  ∑i∈s,p.hit i =
   ∑z∈p.support,p.weight z*((s ∩ f.akt z).card:ℝ):=by
 unfold hit
 rw[sum_comm]
 apply sum_congr rfl
 intro z _
 rw[←sum_filter,show s.filter (fun i=>i∈f.akt z)=s ∩ f.akt z by
  ext i;simp,sum_const,nsmul_eq_mul,mul_comm]
theorem except(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤262144)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+5:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 5 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤262144:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     have hn:=mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α:=ℝ) a)
     linarith only[p.atom z hy,hz,hn]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith
/-- At large minimum hit probability, the pair-intersection bound controls
the contribution of each individual label, even after truncating the saving. -/
theorem amK(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3)
  (z:K)(hz:z∈p.support):
  (s ∩ f.akt z).card≤178276+4*b.aln z:=by
 have hs: ∑j∈s ∩ f.akt z,p.hit j≤132085:=by
  rw[p.anA]
  have hh:=p.except (fun y=>((s ∩ f.akt z) ∩ f.akt y).card) 132080 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.anb b.aj9 (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans (by decide)))
  exact hh.trans_eq (by norm_num)
 have hf:∀j∈s ∩ f.akt z,(2:ℝ)/3≤p.hit j:=by
  intro j hj
  exact le_trans (by linarith only[hi]) (hmin j (mem_inter.mp hj).1)
 have hconst:=(sum_le_sum hf).trans hs
 rw[sum_const,nsmul_eq_mul] at hconst
 have hu:(s ∩ f.akt z).card≤198180:=by
  exact_mod_cast (show((s ∩ f.akt z).card:ℝ)≤198180 by linarith only[hconst])
 have ht:(s ∩ f.akt z).card≤(f.akt z).card:=card_le_card inter_subset_right
 unfold Family.Basis.aln
 omega
def amv(b:f.Basis):= ∑z∈p.support,p.weight z*(b.aln z:ℝ)
theorem aml(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178276+4*p.amv b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.anA] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178276+4*(p.weight z*(b.aln z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.akt z).card:ℝ)≤178276+4*(b.aln z:ℝ):=by
    exact_mod_cast (p.amK b hd hmin hi z hz).trans (Nat.add_le_add_right (by decide:178276≤178276) _)
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl
/-- For the selected set of sites only the excess over the degree bound
can contribute a diagonal error. At most 83868 extra sites remain. -/
theorem amD(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤a+83868)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+2:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 2 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤(a:ℝ)+83868:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     linarith only[p.atom z hy,hz]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith
theorem reduced(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤131961)
  (b:Duo P1.node f.r s 132080)(hsz:s.card≤b.a+83868):
  ∑i∈s,p.hit i≤(b.a:ℝ)+2:=by
 let v (y:K):=(s ∩ f.akt y).card
 rw[p.anA]
 have singled:∃z:K, ∀y,y∈p.support→y≠z→ b.P≠f.g y*b.Q:=by
  by_cases he:∃z∈p.support,b.P=f.g z*b.Q
  · obtain⟨z,hz,hp⟩:=he
    refine⟨z,fun y hy hne H=> ?_⟩
    have hq:b.Q≠0:=by
     intro h
     apply b.amA
     simp[hp,h]
    exact f.distinct (p.inside hy) (p.inside hz) hne
     (mul_right_cancel₀ hq (H.symm.trans hp))
  · exact⟨0,fun y hy _ hp=>he ⟨y,hy,hp⟩⟩
 obtain⟨z,hz⟩:=singled
 apply p.amD v b.a z
 · exact(card_le_card (inter_subset_left (s₁:=s) (s₂:=f.akt z))).trans hsz
 intro y hy hne
 have ht:v y≤(b.P-f.g y*b.Q).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hj⟩:=mem_inter.mp hi
  rw[eval_sub,eval_mul,f.am3.mp hj,b.left i hi,sub_self]
 apply ht.trans
 apply(natDegree_sub_le ..).trans
 refine max_le b.akj.num ?_
 rcases b.akj.den with hq|hq
 · simp[hq]
 apply natDegree_mul_le.trans
 have:=hdeg (p.inside hy)
 omega
theorem amG(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤131961)
  (b:Duo P1.node f.r s 132080)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83868):
  ∃i∈s,0≤1-p.hit i ∧
   (s.card:ℝ)-b.a-2≤ s.card*(1-p.hit i)∧(∀j∈s,p.hit i≤p.hit j):=by
 obtain⟨i,hi,hmin⟩:=exists_min_image s p.hit hs
 refine⟨i,hi,sub_nonneg.mpr (p.amL i),?_,hmin⟩
 · have hx:=(sum_le_sum hmin).trans (p.reduced hdeg b hsz)
   rw[sum_const,nsmul_eq_mul] at hx
   linarith only[hx]
theorem anx(i:I)(x y:ℝ):
  ∑z∈p.support,p.weight z*(if i∈f.akt z then x else y) =
   x+(y-x)*(1-p.hit i):=by
 calc
  _= ∑z∈p.support,(p.weight z*y+(x-y)*
    (if i∈f.akt z then p.weight z else 0)):=by
   apply sum_congr rfl
   intro z _
   split_ifs<;>ring
  _=_:=by
   rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total]
   unfold hit
   ring
/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem am4(b:f.Basis){r:aeQ}(hr:r.Valid b.d)
  (g:Duo P1.node f.r s 132080)(hs:s.Nonempty){x₀ A:ℕ}
  (hx₁:b.d≤x₀)(hx₂:x₀≤r.alpha)
  (ha:A+g.a+65032≤x₀+s.card)
  (hm:∀i∈s,(r.c:ℝ) *
    ∑z∈p.support,p.weight z*(if i∈f.akt z then ((x₀-b.akp z:ℕ):ℝ)
     else ((r.beta-b.akp z:ℕ):ℝ)) ≤
    ((x₀*x₀-b.d*b.d+2*x₀+(r.beta-x₀)*(A+1):ℕ):ℝ)):False:=by
 have bound:=b.anj P1.node.injective g (subset_univ _)
 have hsize:s.card≤65032+b.d+g.a:=by
  have:=b.akD
  have:=b.ali
  have:=g.sum
  omega
 have hsz:s.card≤g.a+83868:=by have:=b.range;omega
 obtain⟨i,hi,hμ,hfloor,hmin⟩:=p.amG b.aj9 g hs hsz
 have hu:(s.card:ℝ)-g.a≤65032+b.d:=by
  rw[sub_le_iff_le_add]
  exact_mod_cast hsize
 have hn:(s.card:ℝ)≤262144:=by
  exact_mod_cast (show s.card≤262144 by rw[←IRSProfile.card_index];exact card_le_univ _)
 have hδ:0≤p.amv b:=
  sum_nonneg (fun z hz=>mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
 have hcross:=hr.ami hu hn hμ
  (by linarith only[p.amM i]) hδ hfloor (fun hd=>p.aml b hd hmin)
 apply hr.impossible (s:=(x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
 obtain⟨_,_,_,_,amP,_,_,hα,hβ,_,_,he⟩:=hr.aay
 have hbx:x₀≤r.beta:=hx₂.trans hβ.le
 have hbx':(x₀:ℝ)≤r.beta:=by exact_mod_cast hbx
 have hA:(A:ℝ)+g.a+65032≤x₀+(s.card:ℝ):=by exact_mod_cast ha
 have hA':=mul_le_mul_of_nonneg_left
  (show(A:ℝ)+1≤x₀+((s.card:ℝ)-g.a)-65031 by linarith only[hA])
  (sub_nonneg.mpr hbx')
 have hc:=hm i hi
 have hupper:(r.beta:ℝ)≤120000:=by
  exact_mod_cast (show r.beta≤120000 by omega)
 have hgap:(r.beta:ℝ)-x₀≤120000:=by
  linarith only[hupper,Nat.cast_nonneg (α:=ℝ) x₀]
 have hgain:(x₀:ℝ)-18836+(r.beta-x₀)*(1-p.hit i+p.amv b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.akt z then ((x₀-b.akp z:ℕ):ℝ)
     else ((r.beta-b.akp z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18836+(r.beta-x₀)*(1-p.hit i)+p.amv b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.akt z then (x₀:ℝ)-18836
     else (r.beta:ℝ)-18836))+p.amv b:=by rw[p.anx];ring
   _≤_:=by
    unfold amv
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18836+b.aln z≤((w-b.akp z:ℕ):ℝ):=by
     have h:w+b.aln z≤w-b.akp z+18836:=by
      unfold Family.Basis.akp
      have hh:b.aln z≤18836:=(min_le_left ..).trans (Nat.sub_le ..)
      omega
     have h':=(Nat.cast_le (α:=ℝ)).mpr h
     rw[Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
     linarith only[h']
    split_ifs<;>exact hbase _
 have hw:=(mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
 push_cast at hw
 rw[Nat.cast_sub hbx] at hw
 linarith only[hw,hA']
end Distribution
end aaa
end
end
/- AsterMass71 -/
section
/-! One finite truncation witnesses the weighted curve inequalities for all
proper polynomial cuts, with orders bounded by the four-jet windows. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Finite σ]{x:σ→E}{n t L l c:ℕ}
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}
theorem am8{F:ℕ→ℕ}{a:ℚ}(h:¬Cap F 1 a)(L:ℕ):
  ∃n:ℕ,((n:ℚ)+L)*a<F n:=by
 by_contra! hn
 apply h
 refine⟨Polynomial.C a*Polynomial.X+Polynomial.C ((L:ℚ)*a),?_,?_,
  Eventually.of_forall fun i=> ?_⟩
 · exact Polynomial.natDegree_add_le_of_degree_le
    ((Polynomial.natDegree_C_mul_le ..).trans_eq Polynomial.natDegree_X)
    (by rw[Polynomial.natDegree_C];omega)
 · simp
 rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.eval_C,mul_comm a,←add_mul]
 exact hn i
def amx(P:Ideal (MvPolynomial σ E))(l c:ℕ):=
 ((c:ℚ)*(affineHilbertPolynomial P).leadingCoeff)/l
structure amf(P:Ideal (MvPolynomial σ E)) (T:Finset J)
  (u:J→σ→E)(l c L n:ℕ):Prop where
 prime:P.IsPrime
 dim:abk.Geometry.dim P=1
 inj:Set.InjOn u (T:Set J)
 scale:0<l
 high:((n:ℚ)+L*l)*amx P l c<volume P (T.image u) n
namespace amf
variable(h:amf P T u l c L n)
def weight(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(n:ℕ)(z:J):=
 (amX P (u z) n:ℝ)/volume P (T.image u) n
include h in
theorem positive:0<volume P (T.image u) n:=by
 have hc:0<(affineHilbertPolynomial P).leadingCoeff:=
  leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hl:=h.scale
 have he:0<(volume P (T.image u) n:ℚ):=lt_of_le_of_lt
  (by unfold amx;positivity) h.high
 exact_mod_cast he
include h in
theorem total: ∑z∈T,weight P T u n z=1:=by
 have hp:=h.positive
 unfold weight
 rw[←sum_div,←Nat.cast_sum,volume,sum_image h.inj,div_self]
 rw[volume,sum_image h.inj] at hp
 positivity
include h in
theorem normalized{q:ℕ}{ord:J→ℕ}(hg:g∉P)
  (hv:∀z∈T,g∈P⊔afE (u z) (ord z*l))
  (ht:∀z∈T,ord z≤L)(hq:g.totalDegree≤q):
  (c:ℝ)*(∑z∈T,weight P T u n z*(ord z:ℝ))≤(q:ℝ):=by
 have hl:0<(l:ℚ):=by exact_mod_cast h.scale
 have hp:0<(volume P (T.image u) n:ℝ):=by exact_mod_cast h.positive
 have hcut:=anm h.inj h.prime h.dim hg hv
  (fun z hz=>Nat.mul_le_mul_right l (ht z hz)) n
 simp_rw [Nat.cast_mul,←mul_assoc] at hcut
 rw[←sum_mul] at hcut
 have H:(∑z∈T,(amX P (u z) n:ℚ)*(ord z:ℚ))*c ≤
   (q:ℚ)*volume P (T.image u) n:=by
  apply le_of_mul_le_mul_right _ hl
  rw[mul_right_comm _ (c:ℚ) (l:ℚ),mul_assoc (q:ℚ)]
  refine(mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg c)).trans ?_
  have hr:=h.high
  rw[amx,←mul_div_assoc,div_lt_iff₀ hl] at hr
  rw[show((n:ℚ)+L*l)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff*c =
    g.totalDegree*(((n:ℚ)+L*l)*(c*(affineHilbertPolynomial P).leadingCoeff)) by ring]
  exact mul_le_mul (by exact_mod_cast hq) hr.le
   (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top).le)) (by positivity)
 unfold weight
 simp_rw [div_mul_eq_mul_div]
 rw[←sum_div,mul_comm,div_mul_eq_mul_div,div_le_iff₀ hp]
 exact_mod_cast H
end amf
end aaa
end
end
/- AsterRetain71 -/
section
/-! Specialization of the reduction formula with a variable degree shift. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{w:I→K}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{A B:Polynomial F}{n D:ℕ}
theorem Duo.ank(d:Duo (ak0 ι u) (ι ∘ w) univ D)
  (ha:d.a+A.natDegree≤n)(hb:d.b+B.natDegree≤n)
  (hq:d.akT ρ A B≠0)(hn:n<Fintype.card I+D):
  ∃(s:Finset I) (g:Duo P1.node w s D) (t:ℕ),
   s.Nonempty∧t+g.a+sᶜ.card=n∧Nonempty (d.Residual (g.shift ι u) ρ A B t):=by
 let s:=d.alf ρ A B
 have hs:s.Nonempty:=d.active (ak1 ι u) ha hb hq hn
 obtain⟨g,hg⟩:=Duo.ordered P1.node w s D
 obtain⟨t,ht,hr⟩:=d.residual (g.shift ι u) ρ A B (ak1 ι u)
  hg ha hb hq (show s=d.alf ρ A B from rfl)
 exact⟨s,g,t,hs,ht,hr⟩
end aaa
end
end
/- AsterProper71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)
include h in
theorem anf(p:Primitive V W b.d x t)(ht:0<t):
  (b.shift ι u).akT ρ p.A p.B≠0:=by
 let d:=b.shift ι u
 exact p.akW d ρ v h.ae6 ht h.left h.right
end Generic
end aaa
end
end
/- AsterRecover71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
theorem ano{k:ℕ}(hk:k=262144)(hx:x≤65032):
  197112+x<k+132080:=by omega
theorem ane{s:Finset I}{a t:ℕ}(h:t+a+sᶜ.card=197112+x):
  t+a+65032≤x+s.card:=by
 have hs:=card_add_card_compl s
 rw[IRSProfile.card_index] at hs
 omega
namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)
include h in
theorem residual(p:Primitive V W b.d x t)(ht:0<t)(hx:x≤65032):
  ∃(s:Finset I) (g:Duo P1.node f.r s 132080) (A:ℕ),
   s.Nonempty∧A+g.a+65032≤x+s.card ∧
   Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A):=by
 let d:=b.shift ι u
 have hq:=h.anf p ht
 have ha:d.a+p.A.natDegree≤197112+x:=by
  change b.a+p.A.natDegree≤_
  have:=b.akD
  have:=p.aj7
  omega
 have hb:d.b+p.B.natDegree≤197112+x:=by
  change b.b+p.B.natDegree≤_
  have:=b.ali
  have:=p.aj8
  omega
 have hn:=ano (k:=Fintype.card I) IRSProfile.card_index hx
 obtain⟨s,g,A,hs,hA,hG⟩:=d.ank (n:=197112+x) ha hb hq hn
 exact⟨s,g,A,hs,ane hA,hG⟩
end Generic
end aaa
end
end
/- AsterCurve71 -/
section
/-! Exclusion of a moving curve once its weighted proper-cut inequality is
available. This uses consecutive singular orders and one common rectangular
minor at the best remaining grid site. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}{r:aeQ}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure Curve(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (n:ℕ)(r:aeQ) where
 valid:r.Valid b.d
 amB:2*r.beta≤n
 p:Distribution f
 j:K→σ→E
 afs:∀z∈p.support,b.ajY ι u D P Q n z (j z)
 cut:∀(R:MvPolynomial σ E) (height:ℕ) (order:K→ℕ),
  φ R≠0→ Cost D P Q n height R→(∀z∈p.support,order z≤262144) →
  (∀z∈p.support,ajV φ (j z) (order z) R) →
  (r.c:ℝ)*(∑z∈p.support,p.weight z*(order z:ℝ))≤(height:ℝ)
namespace Curve
variable(C:Curve b ι u φ D P Q n r)
 (h:Generic b ι u φ ρ D P Q V W v n)
include C in
theorem singular(h₁:r.alpha≤y)(h₂:y≤r.beta):
  φ (square P Q (y+b.d) (y-b.d)).det=0:=by
 by_contra hne
 obtain⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩:=C.valid.aay
 have hy:18836≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.amB
 generalize hδ:(18836:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  Family.Basis.ajY.square (C.afs z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (alC (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18836)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 omega
include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.aay
 refine amT (hd.trans_lt ha) hb.le h.akF h.akG ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.amB
 exact(h.ak6.alG (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)
include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.aay
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.amB
  let c := Classical.choice (p'.common h.coeff h.ak6 h.akF
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.am4 b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := Family.Basis.ale (Classical.choice H)
    h.ae6 hx (hx'.trans hb) (ha.trans hb).le C.amB e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.akt z then x-b.akp z else r.beta-b.akp z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.afs z hz))
  simpa only [Nat.cast_ite] using hc
end Curve
end aaa
end
end
/- AsterSlice71 -/
section
/-! A curve cannot carry more than its charged leading coefficient in the
affine embedding by a fixed weighted box of monomials. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:aeQ}{j:K→τ→E}
def am9{E σ:Type} [Field E](P:Ideal (MvPolynomial σ E))(s:σ→E)
  (h:ℕ):=P⊔afE s h
theorem ana{p:MvPolynomial σ E}{s:σ→E}
  {P:Ideal (MvPolynomial σ E)}(hp:p∈am9 P s h)(l:ℕ):
  p^l∈am9 P s (h*l):=by
 induction l with
 | zero=>
  apply Ideal.mem_sup_right
  rw[Nat.mul_zero]
  exact aku.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 | succ l ih=>
  obtain⟨a,ha,b,hb,h1⟩:=Submodule.mem_sup.mp ih
  obtain⟨c,hc,d,hd,h2⟩:=Submodule.mem_sup.mp hp
  rw[pow_succ,Nat.mul_succ,←h1,←h2,add_mul,mul_add b]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ha))
   (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hc))
    (Ideal.mem_sup_right (al1 hb hd)))
structure Chart(φ:MvPolynomial σ E →+* F) (S:Ideal (MvPolynomial τ E))
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))(n l:ℕ) where
 coord:σ→MvPolynomial τ E
 kernel:∀p,φ p=0↔aeval coord p∈S
 scale:0<l
 reduce:∀{p h},Cost D P Q n h p →
  ∃g:MvPolynomial τ E,g.totalDegree≤h∧g-(aeval coord p)^l∈S
namespace Chart
variable(C:Chart φ S D P Q n l)
def point(y:τ→E):σ→E:=fun i=>eval y (C.coord i)
theorem proper{p:MvPolynomial σ E}(hp:φ p≠0)
  (hh:Cost D P Q n h p)(hs:S.IsPrime):
  ∃g:MvPolynomial τ E,g∉S∧g.totalDegree≤h ∧
   ∀y a,ajV φ (C.point y) a p→ g∈S⊔afE y (a*l):=by
 obtain⟨g,hg,he⟩:=C.reduce hh
 refine⟨g,?_,hg,fun y a hv=> ?_⟩
 · intro hn
   have hx:(aeval C.coord p)^l∈S:=by
    have H:=S.sub_mem hn he
    rwa[sub_sub_cancel] at H
   exact hp ((C.kernel _).mpr (hs.mem_of_pow_mem _ hx))
 have ht:aeval C.coord p∈am9 S y a:=by
  obtain⟨a',ha,b',hb,heq⟩:=Submodule.mem_sup.mp hv
  rw[←heq,map_add]
  exact Submodule.mem_sup.mpr
   ⟨_,(C.kernel _).mp ha,_,am2 (fun i=>rfl) hb,rfl⟩
 have H:=Ideal.add_mem (S⊔afE y (a*l)) (Ideal.mem_sup_left he) (ana ht l)
 rwa[sub_add_cancel] at H
theorem amu(hl:amf S T j l c 262144 t){p:MvPolynomial σ E}
  {ord:K→ℕ}(hp:φ p≠0)(hc:Cost D P Q n h p)
  (ho:∀z∈T,ord z≤262144)
  (hv:∀z∈T,ajV φ (C.point (j z)) (ord z) p):
  (c:ℝ)*(∑z∈T,amf.weight S T j t z*(ord z:ℝ))≤(h:ℝ):=by
 obtain⟨g,hg,hd,hv'⟩:=C.proper hp hc hl.prime
 exact hl.normalized hg (fun z hz=>hv' _ _ (hv z hz)) ho hd
end Chart
end aaa
end
end
/- AsterAtom71 -/
section
/-! The constant Taylor coefficient supplies an atom bound for every
weighted sample. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:aeQ}{j:K→τ→E}
theorem am6{P Q:Polynomial E}(hv:∀c,v≠ρ c)
  (hq:eval 0 Q≠0)
  (h:eval 0 V=eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)):
  ∀c,V.coeff 0≠ρ c:=by
 intro c hc
 have h₀ (U:Polynomial E):eval 0 (U.map ρ)=ρ (eval 0 U):=by
  simpa only[map_zero] using eval_map_apply (p:=U) ρ 0
 rw[h₀,h₀,←coeff_zero_eq_eval_zero V,hc] at h
 apply hv ((eval 0 P-c)/eval 0 Q)
 rw[map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq),map_sub]
 linear_combination h
namespace Generic
variable(H:Generic b ι u φ ρ D P Q V W v n)
include H in
theorem am7(hn:0<n):
  ∃G,Cost D P Q n 1 G∧ ∀c,φ G≠ρ c:=by
 have hL:=H.ak6.left 0 hn
 have hR:=H.ak6.right 0 hn
 rw[pow_zero,one_mul] at hL hR
 let d:=b.shift ι u
 by_cases hq:eval 0 d.Q≠0
 · refine⟨P.coeff 0,fun w c _ hB=> ?_,?_⟩
   · simpa only[zero_mul,zero_add,one_mul] using hB.left 0 hn
   rw[hL]
   exact am6 H.agu hq H.left
 have hs:eval 0 d.S≠0:=by
  intro hs
  apply d.amb H.ae6
  rw[not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
 refine⟨Q.coeff 0,fun w c _ hB=> ?_,?_⟩
 · simpa only[zero_mul,zero_add,one_mul] using hB.right 0 hn
 rw[hR]
 exact am6 H.agu hs H.right
include H in
theorem separator(hn:0<n)(x:σ→E):
  ∃G,φ G≠0∧Cost D P Q n 1 G∧ajV φ x 1 G:=by
 obtain⟨G,hG,hc⟩:=H.am7 hn
 refine⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB=> ?_,?_⟩
 · rw[map_sub,H.coeff,sub_ne_zero]
   exact hc _
 · exact(hG w c hD hB).sub ((abo.const _).mono (Nat.zero_le _))
 apply Ideal.mem_sup_right
 rw[afF,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
end Generic
namespace Chart
variable(C:Chart φ S D P Q n l)
 (hl:amf S T j l r.c 262144 t)
 (H:Generic b ι u φ ρ D P Q V W v n)
include C H hl in
theorem atom(hr:r.Valid b.d)(hn:0<n){z:K}(hz:z∈T):
  262144*amf.weight S T j t z≤5:=by
 let ord:=fun y:K=>if z=y then 1 else (0:ℕ)
 obtain⟨G,hG,hc,he⟩:=H.separator hn (C.point (j z))
 have hh:=C.amu hl (ord:=ord) hG hc
  (fun _ _=>by unfold ord;split_ifs<;>decide) (by
   intro y hy
   unfold ord
   split_ifs with h
   · subst y
     exact he
   apply Ideal.mem_sup_right
   exact aku.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim)
 have hh':(r.c:ℝ)*amf.weight S T j t z≤1:=by
  simpa[ord,mul_ite,hz] using hh
 have hc:(95000:ℝ)≤r.c:=by exact_mod_cast hr.aay.2.2.2.1
 have hp:0≤amf.weight S T j t z:=by unfold amf.weight;positivity
 linarith only[hh',mul_le_mul_of_nonneg_right hc hp,hp]
include C H in
theorem curve(hr:r.Valid b.d)(hn:2*r.beta≤n)
  (ht:T⊆f.aaR)(hu:Set.InjOn j (T:Set K))(hs:S.IsPrime)(hd:dim S=1)
  (hj:∀z∈T,b.ajY ι u D P Q n z (C.point (j z))):
  Cap (volume S (T.image j)) 1 (amx S l r.c):=by
 by_contra agl
 obtain⟨m,hm⟩:=am8 agl (262144*l)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hm
 have h₀:amf S T j l r.c 262144 m:=⟨hs,hd,hu,C.scale,hm⟩
 have hp:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.aay
  omega
 let p:Distribution f:=⟨T,ht,amf.weight S T j m,
  fun z _=>by unfold amf.weight;positivity,h₀.total,
  fun z hz=>C.atom h₀ H hr hp hz⟩
 let curve:Curve b ι u φ D P Q n r:=
  ⟨hr,hn,p,fun z=>C.point (j z),hj,fun R h order hne hc ho hv=>
   C.amu h₀ hne hc ho hv⟩
 exact curve.impossible H
end Chart
end aaa
end
end
/- AsterUnwind71 -/
section
/-! A denominator-cleared Taylor stream on a curve gives the affine
Hilbert bound at the shifted interpolation rate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
def anG(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(n:ℕ):=
 ofFn n fun i=>φ (G i)/(φ D)^i.val
theorem anH(hD:φ D≠0)(G:ℕ→MvPolynomial σ E)
  (i:ℕ)(hi:i<n):
  φ (G i)=(φ D)^i*(anG φ D G n).coeff i:=by
 rw[anG,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]
theorem anI(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(hn:0<n):
  eval 0 (anG φ D G n)=φ (G 0):=by
 rw[←coeff_zero_eq_eval_zero,anG,ofFn_coeff_eq_val_of_lt _ hn]
 simp
namespace Family.Basis
theorem anu(b:f.Basis)(ι:K →+* E)(u:E)
  (hf:∀i,ak0 ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  Generic b ι u φ ρ D (b.anr ι u D G n) (b.ans ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*anG φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*anG φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,amz hφ (anH hD G) _ _,
  amz hφ (anH hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end Family.Basis
end aaa
end
end
/- AsterLift71 -/
section
/-! The curve estimate for a general monomial embedding. Its ordinary
degree is measured in the embedding coordinates, and its local orders in
the original coordinates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
structure Embedding(E σ τ:Type) [Field E] where
 afH:MvPolynomial τ E →ₐ[E] MvPolynomial σ E
 anp:σ→τ
 unit:∀i,afH (MvPolynomial.X (anp i))=MvPolynomial.X i
namespace Embedding
variable(B:Embedding E σ τ)
def image(x:σ→E)(i:τ):=eval x (B.afH (MvPolynomial.X i))
def pull(P:Ideal (MvPolynomial σ E)):=Ideal.comap B.afH P
theorem value(x:σ→E)(i:σ):B.image x (B.anp i)=x i:=by
 rw[image,B.unit,eval_X]
theorem image_inj:Function.Injective B.image:=by
 intro x y h
 funext i
 exact(B.value x i).symm.trans ((congrFun h (B.anp i)).trans (B.value y i))
theorem amC(x:σ→E)(R:MvPolynomial τ E):
  eval (B.image x) R=eval x (B.afH R):=by
 have he:(aeval (B.image x):MvPolynomial τ E →ₐ[E] E) =
   (aeval x).comp B.afH:=by
  ext i
  rw[aeval_X,AlgHom.comp_apply,aeval_eq_eval]
  rfl
 simpa only[aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R
theorem retract(R:MvPolynomial σ E):
  B.afH (aeval (fun i=>MvPolynomial.X (B.anp i)) R)=R:=by
 have h:B.afH.comp (aeval fun i=>MvPolynomial.X (B.anp i)) =
   AlgHom.id E (MvPolynomial σ E):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
 exact DFunLike.congr_fun h R
theorem surjective:Function.Surjective B.afH:=fun R=>⟨_,B.retract R⟩
def lifts(R:MvPolynomial σ E)(r:ℕ):Prop:=
 ∃L:MvPolynomial τ E,L.totalDegree≤r∧B.afH L=R
def amh(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))(n l:ℕ):Prop:=
 ∀{R h},Cost D P Q n h R→B.lifts (R^l) h
def aeX(φ:MvPolynomial σ E →+* F)(hl:0<l)
  (h:B.amh D P Q n l):Chart φ (B.pull (RingHom.ker φ)) D P Q n l where
 coord:=fun i=>MvPolynomial.X (B.anp i)
 kernel:=by
  intro R
  change φ R=0↔φ (B.afH (aeval (fun i=>MvPolynomial.X (B.anp i)) R))=0
  rw[B.retract]
 scale:=hl
 reduce:=by
  intro R h' hr
  obtain⟨L,hL,e⟩:=h hr
  refine⟨L,hL,?_⟩
  change φ (B.afH (L-(aeval (fun i=>MvPolynomial.X (B.anp i)) R)^l))=0
  rw[map_sub,map_pow,B.retract,e,sub_self,map_zero]
theorem amo(φ:MvPolynomial σ E →+* F)(hl:0<l)
  (h:B.amh D P Q n l)(x:σ→E):
  (B.aeX φ hl h).point (B.image x)=x:=by
 funext i
 change eval (B.image x) (MvPolynomial.X (B.anp i))=_
 rw[eval_X,B.value]
variable[Finite τ]{r:aeQ}{T:Finset K}{j:K→σ→E}
theorem curve(hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:0<l)
  (hf:∀i,ak0 ι u i≠0)(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (h:B.amh D (b.anr ι u D G n) (b.ans ι u D G n) n l)
  (hd:dim (B.pull (RingHom.ker φ))=1)
  (ht:T⊆f.aaR)(hj:Set.InjOn j (T:Set K))
  (hu:∀z∈T,eval (j z) D≠0)
  (hG:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i):
  Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
   (amx (B.pull (RingHom.ker φ)) l r.c):=by
 have hi:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.aay
  omega
 have H:=b.anu ι u hf hφ hD hm hi
 have hp:(B.pull (RingHom.ker φ)).IsPrime:=
  (RingHom.ker_isPrime φ).comap B.afH
 have hji:Set.InjOn (B.image ∘ j) (T:Set K):=
  fun _ hx _ hy he=>hj hx hy (B.image_inj he)
 refine(B.aeX φ hl h).curve H hr hn ht hji hp hd (fun z hz=> ?_)
 rw[Function.comp_apply,B.amo]
 exact b.anv ι u z (hu z hz) (hG z hz)
end Embedding
end aaa
end
end
/- AsterImage71 -/
section
/-! Pullback along an affine monomial embedding preserves dimension and
every truncated local length. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Embedding
open MvPolynomial Finset abk.Geometry Module
open scoped Classical
variable{E σ τ:Type} [Field E](B:Embedding E σ τ)
def factor(P:Ideal (MvPolynomial σ E)):
  MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P:=
 Ideal.quotientMapₐ P B.afH le_rfl
theorem factor_mk(P:Ideal (MvPolynomial σ E))(p:MvPolynomial τ E):
  B.factor P (Ideal.Quotient.mk (B.pull P) p)=Ideal.Quotient.mk P (B.afH p):=rfl
theorem amF(P:Ideal (MvPolynomial σ E)):Function.Bijective (B.factor P):=by
 constructor
 · intro x y h
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
   rw[B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
   rw[Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
   exact h
 intro a
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨y,rfl⟩:=B.surjective x
 exact⟨_,B.factor_mk P y⟩
theorem dimension[Finite σ][Finite τ](P:Ideal (MvPolynomial σ E)):
  dim (B.pull P)=dim P:=
 (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
  (RingHom.Finite.of_surjective _ (B.amF P).2) (B.amF P).1).symm
theorem anD(x:σ→E)(n:ℕ):
  afE (B.image x) n≤B.pull (afE x n):=by
 have h:(afE (B.image x) 1).map B.afH≤afE x 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro p hp
  change B.afH p∈afE x 1
  rw[afF,aeval_eq_eval,←B.amC,←aeval_eq_eval]
  exact afF.mp hp
 rw[pull,←Ideal.map_le_iff_le_comap,anC,anC x,Ideal.map_pow]
 exact Ideal.pow_right_mono h _
theorem anh(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  B.pull P⊔afE (B.image x) n=B.pull (P⊔afE x n):=by
 refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
  ((B.anD x n).trans (Ideal.comap_mono le_sup_right))) ?_
 intro p hp
 change B.afH p∈P⊔afE x n at hp
 obtain⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hp
 let q:MvPolynomial τ E:=aeval (fun i=>MvPolynomial.X (B.anp i)) b
 have hq:q∈afE (B.image x) n:=
  am2 (fun i=>by rw[eval_X,B.value]) hb
 have hq':p-q∈B.pull P:=by
  change B.afH (p-q)∈P
  rw[map_sub,←he,show B.afH q=b from B.retract b,add_sub_cancel_right]
  exact ha
 exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩
theorem amY(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  amX (B.pull P) (B.image x) n=amX P x n:=by
 rw[amX,amX,B.anh]
 exact(LinearEquiv.ofBijective (B.factor (P⊔afE x (n+1))).toLinearMap
  (B.amF _)).finrank_eq
theorem volume_eq(P:Ideal (MvPolynomial σ E))(T:Finset (σ→E)):
  volume (B.pull P) (T.image B.image)=volume P T:=by
 funext n
 rw[volume,volume,sum_image B.image_inj.injOn]
 exact sum_congr rfl fun _ _=>B.amY _ _ _
end aaa.Embedding
end
end
/- AsterHilbert71 -/
section
/-! A single local length is bounded by the ordinary affine Hilbert
function. Consequently lower-dimensional primes can always be dropped
from an upper estimate of the leading coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
theorem amk(u:σ→E)(f:MvPolynomial σ E):
  (around u f).totalDegree≤f.totalDegree:=by
 letI:=Fintype.ofFinite σ
 exact am1 (F:=fun i=>MvPolynomial.C (u i)+MvPolynomial.X i)
  (fun i=>(totalDegree_add ..).trans (by simp)) (abo.acJ le_rfl)
theorem amZ(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  amX P x n≤affineHilbertFunction P n:=by
 let hP:P≤P⊔afE x (n+1):=le_sup_left
 let F:=(Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
 suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
 intro a
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨g,hg,he⟩:=am0 (around x f) n
 refine⟨⟨Ideal.Quotient.mk P (around (-x) g),
  mk_mem_quotientDegreeLE ((amk _ _).trans hg)⟩,?_⟩
 symm
 change Ideal.Quotient.mk _ f=Ideal.Quotient.mk _ (around (-x) g)
 rw[Ideal.Quotient.eq]
 apply Ideal.mem_sup_right
 change around x (f-around (-x) g)∈idealOfVars σ E^(n+1)
 rwa[map_sub,amj]
theorem amV(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(w:J→ℕ):
  Cap (load P T u w) (dim P)
   ((∑z∈T,w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff):=by
 have h:Cap (affineHilbertFunction P) (dim P)
   (affineHilbertPolynomial P).leadingCoeff:=
  ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h=>h.ge⟩
 refine af5 (amn h (∑z∈T,w z)) (fun n=> ?_) le_rfl
 rw[load,sum_mul]
 exact sum_le_sum fun z _=>Nat.mul_le_mul_left _ (amZ P (u z) n)
theorem amW(hd:dim P<d):
  Cap (load P T u w) d 0:=amm (amV ..) hd le_rfl
def coeff(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))(d:ℕ):ℚ:=
 (affineHilbertPolynomial (B.pull P)).coeff d
theorem amq(hd:dim P≤d):0≤coeff B P d:=
 amN _ _ ((B.dimension P).trans_le hd)
theorem amr(hp:P≠ ⊤)(hd:dim P=d):0<coeff B P d:=by
 have h:B.pull P≠ ⊤ := by
  intro h
  have ht:(1:MvPolynomial τ E)∈B.pull P:=(Ideal.eq_top_iff_one _).mp h
  change B.afH 1∈P at ht
  rw[map_one] at ht
  exact hp ((Ideal.eq_top_iff_one _).mpr ht)
 rw[coeff,←hd,←B.dimension P]
 exact leadingCoeff_affineHilbertPolynomial_pos h
theorem amp(hd:dim P<d):coeff B P d=0:=
 Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)
theorem Embedding.ani(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P⊔Ideal.span {B.afH g})=B.pull P⊔Ideal.span {g}:=by
 refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
 · intro p hp
   change B.afH p∈P⊔Ideal.span {B.afH g} at hp
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hp
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hv
   obtain⟨a,rfl⟩:=B.surjective q
   have h:p-g*a∈B.pull P:=by
    change B.afH (p-g*a)∈P
    rwa[map_sub,map_mul,←he,add_sub_cancel_right]
   exact Submodule.mem_sup.mpr
    ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
 exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
theorem Embedding.ang(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P.colon {B.afH g})=(B.pull P).colon {g}:=by
 ext p
 rw[Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
  Submodule.mem_colon_singleton,smul_eq_mul,map_mul]
theorem ams(hd:dim P≤d)(g:MvPolynomial σ E):
  coeff B (P⊔Ideal.span {g}) d+coeff B (P.colon {g}) d≤coeff B P d:=by
 obtain⟨a,rfl⟩:=B.surjective g
 rw[coeff,coeff,B.ani,B.ang]
 exact amO _ _ _ ((B.dimension P).trans_le hd)
end aaa
end
end
/- AsterLength71 -/
section
/-! Length of the image of an arbitrary ideal in a truncated
neighbourhood. The ambient quotient always has finite dimension. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Finite σ]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
def anp(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I⊔afE x (n+1))).toLinearMap
def amR(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 Module.finrank E (anp I J x n)
theorem anq(g:MvPolynomial σ E)(hg:g∈J):
  Ideal.Quotient.mk (I⊔afE x (n+1)) g∈anp I J x n:=
 Submodule.mem_map.mpr ⟨g,hg,rfl⟩
theorem anw(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  amX I x n=amX (I⊔J) x n+amR I J x n:=by
 let h:I⊔afE x (n+1)≤I⊔J⊔afE x (n+1):=
  sup_le_sup_right le_sup_left _
 let f:=(Ideal.Quotient.factorₐ E h).toLinearMap
 have he:LinearMap.ker f=anp I J x n:=by
  ext y
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mk (I⊔J⊔afE x (n+1)) p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
  constructor
  · intro hp
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    rw[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
    exact anq _ hb
  · intro hp
    obtain⟨a,ha,he⟩:=Submodule.mem_map.mp hp
    change Ideal.Quotient.mk _ a=Ideal.Quotient.mk _ p at he
    have hh:=Ideal.Quotient.eq.mp he.symm
    exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
 have hr:=f.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
 exact hr.symm
theorem amS(h:I≤A)(hh:A≤I⊔J):
  amX I x n=amX A x n+amR I J x n-amR A J x n:=by
 have hi:A⊔J=I⊔J:=
  le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
 have h1:=anw I J x n
 have h2:=anw A J x n
 rw[hi] at h2
 omega
end aaa
end
end
end
