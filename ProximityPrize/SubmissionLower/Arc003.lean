-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc002
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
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
    r.lo ≤ r.hi ∧ r.hi ≤ 18740 ∧
    31008 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 117300 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18740 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65051 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18740)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18740)+r.lo*r.lo ∧
    65049+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ (r.hi ≤ 13500 ∧ r.cross=178353+(65049+r.hi))) ∧
    (r.alpha+r.hi+2)*r.cross ≤ r.c*(65049+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18740) ∧
    r.wt r.lo + 1600010 ≤ r.graph*(r.x-18740) ∧
    (r.c+1)*r.surface+117300 < 7660000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 564400000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000 ∧
    r.wt r.lo + 21000000 ≤ (r.x-18740)*(r.surface+1190) ∧
    (r.c+1)*(r.surface+1190) ≤ 89000^2 ∧ r.surface ≤ 74968 ∧
    79000*r.surface + (r.c+1)*1380 ≤ 6060800000

instance (r : Rate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List Rate → Bool
  | l, [] => decide (18740 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List Rate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18740) :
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
  ⟨0,2588,37236,100190,74968,75054,24958,75230,245990⟩,
  ⟨2589,3322,37236,101164,74605,74692,24710,76452,246724⟩,
  ⟨3323,3795,37227,101804,74371,74457,24555,77247,247197⟩,
  ⟨3796,4162,37136,102305,74188,74275,24437,77866,247564⟩,
  ⟨4163,4479,37056,102742,74028,74116,24337,78403,247881⟩,
  ⟨4480,4779,36981,103160,73878,73966,24244,78914,248181⟩,
  ⟨4780,5084,36905,103589,73725,73813,24151,79436,248486⟩,
  ⟨5085,5415,36822,104057,73559,73647,24051,80004,248817⟩,
  ⟨5416,5691,36725,104405,73365,73454,23957,80446,249093⟩,
  ⟨5692,5899,36640,104650,73194,73283,23881,80767,249301⟩,
  ⟨5900,6063,36572,104842,73059,73148,23821,81019,249465⟩,
  ⟨6064,6197,36517,105003,72948,73038,23773,81228,249599⟩,
  ⟨6198,6310,36471,105137,72855,72946,23732,81403,249712⟩,
  ⟨6311,6406,36431,105252,72775,72866,23698,81552,249808⟩,
  ⟨6407,6490,36397,105352,72706,72797,23668,81682,249892⟩,
  ⟨6491,6563,36366,105439,72646,72735,23642,81795,249965⟩,
  ⟨6564,6625,36339,105514,72594,72681,23620,81892,250027⟩,
  ⟨6626,6681,36316,105581,72549,72635,23600,81979,250083⟩,
  ⟨6682,6731,36294,105640,72508,72592,23582,82056,250133⟩,
  ⟨6732,6774,36275,105692,72471,72554,23567,82123,250176⟩,
  ⟨6775,6814,36259,105741,72438,72521,23553,82186,250216⟩,
  ⟨6815,6851,36243,105785,72408,72490,23540,82243,250253⟩,
  ⟨6852,6885,36229,105826,72380,72461,23528,82296,250287⟩,
  ⟨6886,6916,36215,105863,72355,72434,23517,82344,250318⟩,
  ⟨6917,6945,36203,105899,72331,72410,23507,82390,250347⟩,
  ⟨6946,6973,36192,105932,72308,72387,23497,82433,250375⟩,
  ⟨6974,6998,36180,105962,72287,72364,23488,82472,250400⟩,
  ⟨6999,7022,36170,105992,72267,72344,23480,82510,250424⟩,
  ⟨7023,7044,36161,106018,72249,72325,23472,82544,250446⟩,
  ⟨7045,7064,36152,106042,72232,72307,23465,82575,250466⟩,
  ⟨7065,7084,36144,106066,72216,72291,23458,82606,250486⟩,
  ⟨7085,7102,36136,106089,72200,72275,23452,82635,250504⟩,
  ⟨7103,7120,36128,106112,72186,72260,23446,82664,250522⟩,
  ⟨7121,7137,36121,106132,72172,72245,23440,82690,250539⟩,
  ⟨7138,7154,36114,106153,72158,72232,23434,82717,250556⟩,
  ⟨7155,7170,36107,106171,72145,72218,23428,82741,250572⟩,
  ⟨7171,7185,36100,106190,72132,72204,23423,82765,250587⟩,
  ⟨7186,7200,36094,106209,72120,72192,23418,82789,250602⟩,
  ⟨7201,7215,36638,106228,72107,72196,23413,82813,250617⟩,
  ⟨7216,7229,36082,106244,72096,72167,23408,82834,250631⟩,
  ⟨7230,7244,36627,106263,72083,72172,23403,82858,250646⟩,
  ⟨7245,7259,36621,106282,72070,72160,23398,82882,250661⟩,
  ⟨7260,7273,36615,106299,72058,72147,23393,82904,250675⟩,
  ⟨7274,7288,36609,106318,72046,72136,23388,82928,250690⟩,
  ⟨7289,7303,36603,106337,72033,72123,23383,82952,250705⟩,
  ⟨7304,7317,36597,106353,72021,72110,23378,82973,250719⟩,
  ⟨7318,7332,36591,106372,72009,72098,23373,82997,250734⟩,
  ⟨7333,7347,36585,106391,71996,72086,23368,83021,250749⟩,
  ⟨7348,7362,36579,106410,71983,72073,23363,83045,250764⟩,
  ⟨7363,7378,36572,106429,71971,72060,23357,83070,250780⟩,
  ⟨7379,7394,36566,106449,71957,72047,23352,83095,250796⟩,
  ⟨7395,7411,36559,106470,71943,72033,23346,83122,250813⟩,
  ⟨7412,7427,36552,106491,71929,72018,23341,83148,250829⟩,
  ⟨7428,7444,36545,106511,71915,72005,23335,83174,250846⟩,
  ⟨7445,7462,36538,106534,71900,71990,23329,83203,250864⟩,
  ⟨7463,7479,36531,106554,71885,71975,23323,83229,250881⟩,
  ⟨7480,7497,36524,106577,71870,71960,23317,83258,250899⟩,
  ⟨7498,7516,36516,106602,71854,71944,23311,83289,250918⟩,
  ⟨7517,7536,36508,106626,71838,71928,23304,83320,250938⟩,
  ⟨7537,7556,36500,106650,71820,71910,23297,83351,250958⟩,
  ⟨7557,7577,36491,106677,71803,71893,23290,83385,250979⟩,
  ⟨7578,7599,36482,106706,71784,71874,23283,83421,251001⟩,
  ⟨7600,7622,36473,106733,71765,71855,23275,83456,251024⟩,
  ⟨7623,7646,36463,106764,71744,71834,23267,83495,251048⟩,
  ⟨7647,7672,36452,106797,71723,71813,23258,83537,251074⟩,
  ⟨7673,7699,36441,106829,71700,71790,23249,83578,251101⟩,
  ⟨7700,7728,36429,106868,71675,71766,23240,83626,251130⟩,
  ⟨7729,7760,36417,106907,71649,71740,23229,83676,251162⟩,
  ⟨7761,7793,36403,106949,71620,71711,23218,83729,251195⟩,
  ⟨7794,7829,36388,106994,71590,71681,23206,83786,251231⟩,
  ⟨7830,7868,36372,107043,71558,71648,23193,83848,251270⟩,
  ⟨7869,7910,36355,107095,71523,71612,23179,83914,251312⟩,
  ⟨7911,7954,36336,107151,71486,71573,23164,83985,251356⟩,
  ⟨7955,8001,36316,107211,71446,71532,23149,84060,251403⟩,
  ⟨8002,8052,36295,107275,71403,71488,23132,84141,251454⟩,
  ⟨8053,8108,36272,107344,71357,71440,23113,84229,251510⟩,
  ⟨8109,8170,36246,107423,71305,71387,23093,84328,251572⟩,
  ⟨8171,8239,36217,107510,71247,71327,23070,84438,251641⟩,
  ⟨8240,8316,36184,107608,71182,71260,23045,84561,251718⟩,
  ⟨8317,8402,36148,107718,71109,71185,23017,84699,251804⟩,
  ⟨8403,8500,36107,107842,71027,71100,22985,84855,251902⟩,
  ⟨8501,8614,36059,107987,70931,71001,22948,85037,252016⟩,
  ⟨8615,8748,36002,108159,70818,70884,22905,85252,252150⟩,
  ⟨8749,8909,35935,108368,70683,70745,22854,85512,252311⟩,
  ⟨8910,9105,35852,108622,70517,70574,22792,85828,252507⟩,
  ⟨9106,9349,35748,108941,70310,70360,22716,86223,252751⟩,
  ⟨9350,9662,35616,109354,70045,70085,22620,86732,253064⟩,
  ⟨9663,10079,35438,109912,69690,69718,22495,87415,253481⟩,
  ⟨10080,10662,35190,110702,69193,69204,22325,88375,254064⟩,
  ⟨10663,11530,34818,111902,68450,68433,22082,89818,254932⟩,
  ⟨11531,12955,34208,113935,67229,67164,21711,92222,256357⟩,
  ⟨12956,14472,32340,117298,64919,64683,21108,96188,262144⟩,
  ⟨14473,15467,31008,117297,61827,64000,20558,96737,262144⟩,
  ⟨15468,16171,31008,117297,59399,64000,20169,97126,262144⟩,
  ⟨16172,16692,31008,117297,57583,64000,19881,97414,262144⟩,
  ⟨16693,17092,31008,117297,56188,64000,19660,97635,262144⟩,
  ⟨17093,17406,31008,117298,55086,64000,19487,97809,262144⟩,
  ⟨17407,17655,31008,117297,54203,64000,19349,97946,262144⟩,
  ⟨17656,17856,31008,117297,53491,64000,19238,98057,262144⟩,
  ⟨17857,18019,31008,117298,52909,64000,19148,98148,262144⟩,
  ⟨18020,18153,31008,117298,52433,64000,19074,98222,262144⟩,
  ⟨18154,18263,31008,117297,52038,64000,19013,98282,262144⟩,
  ⟨18264,18356,31008,117298,51711,64000,18962,98334,262144⟩,
  ⟨18357,18433,31008,117297,51433,64000,18919,98376,262144⟩,
  ⟨18434,18497,31008,117298,51203,64000,18884,98412,262144⟩,
  ⟨18498,18551,31008,117297,51010,64000,18854,98441,262144⟩,
  ⟨18552,18596,31008,117297,50847,64000,18829,98466,262144⟩,
  ⟨18597,18634,31008,117297,50711,64000,18808,98487,262144⟩,
  ⟨18635,18667,31008,117298,50595,64000,18790,98506,262144⟩,
  ⟨18668,18694,31008,117297,50495,64000,18775,98520,262144⟩,
  ⟨18695,18718,31008,117298,50413,64000,18762,98534,262144⟩,
  ⟨18719,18738,31008,117298,50339,64000,18751,98545,262144⟩,
  ⟨18739,18740,31008,117271,50278,64000,18741,98528,262144⟩]

set_option maxHeartbeats 16000000 in
private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18740) :
    ∃ r : Rate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : Rate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18740) : ∃ r : Rate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : Rate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18740 ∧ 31008 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 117300 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18740 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65051 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem tight : r.c+2 ≤ 117300 := h.good.2.2.2.2.2.1

include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem fresh_cost : r.wt d + 21000000 ≤ (r.x-18740)*(r.surface+1190) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  exact (Nat.add_le_add_right hw _).trans hp.1

include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem pole_product : (r.c+1)*(r.surface+1190) ≤ 89000^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  exact hp.2.1

include h in
theorem ceiling : r.surface ≤ 74968 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  exact hp.2.2.1

include h in
theorem joint_price : 79000*r.surface + (r.c+1)*1380 ≤ 6060800000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  exact hp.2.2.2

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18740) ∧
    r.wt d + 1600010 ≤ r.graph*(r.x-18740) ∧
    (r.c+1)*r.surface+117300 < 7660000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 564400000000000 ∧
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
    y*y + 2*y + 10 ≤ r.c*(y-18740) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18740 + r.c*(y-18740) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18740 + r.c*(r.alpha-18740) = r.c*r.alpha := by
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
/-- An additional match improves the minor order and can be charged as
a fractional miss. On the lower rows this gives a direct crossing bound. -/
theorem adjusted_cross {n μ u δ : ℝ}
    (hu : u ≤ 65051+d) (hn : n ≤ 262144) (hμ : 0 ≤ μ) (hle : μ ≤ 1)
    (hδ : 0 ≤ δ) (hfloor : u-2 ≤ n*μ)
    (hbulk : d ≤ 13500 → μ ≤ 1/3 → n*(1-μ) ≤ 178353+4*δ) :
    u-2 ≤ (r.cross:ℝ)*(μ+δ/120000) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩ := h.good
  rcases hcr with hfull | ⟨hsmall,hcross⟩
  · rw [hfull,Nat.cast_ofNat]
    linarith only [hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
  have hc : (r.cross:ℝ) = 178353+(65049+r.hi:ℝ) := by exact_mod_cast hcross
  have hl : (243402:ℝ) ≤ r.cross := by
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) r.hi]
  have ha : u-2 ≤ 65049+(r.hi:ℝ) := by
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
    (hmax : h' ≤ 65051 + d) (hbound : h'-2 ≤ r.cross*μ) :
    (r.alpha : ℝ) + h' - 65049 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65049 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-2 ≤ (65049 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hp' : ((r.alpha : ℝ)+r.hi+2)*r.cross ≤ (r.c : ℝ)*(65049+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65047) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65051+d) (hcross : u-2 ≤ (r.cross:ℝ)*μ)
    (hminor : (r.c : ℝ)*(s-18740+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65050)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18740:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
  rw [Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
  have h1 := mul_le_mul_of_nonneg_left (h.miss hu hcross)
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

/-- At large minimum hit probability, the pair-intersection bound controls
the contribution of each individual label, even after truncating the saving. -/
theorem hit_cap (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3)
    (z : K) (hz : z ∈ p.support) :
    (s ∩ f.hits z).card ≤ 178353 + 4*b.saving z := by
  have hs : ∑ j ∈ s ∩ f.hits z, p.hit j ≤ 132047 := by
    rw [p.sum_hit]
    have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 132042 z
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
  have hu : (s ∩ f.hits z).card ≤ 198150 := by
    exact_mod_cast (show ((s ∩ f.hits z).card:ℝ) ≤ 198150 by linarith only [hconst])
  have ht : (s ∩ f.hits z).card ≤ (f.hits z).card := card_le_card inter_subset_right
  unfold Family.Basis.saving
  omega

def credit (b : f.Basis) := ∑ z ∈ p.support, p.weight z * (b.saving z:ℝ)

theorem bulk (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3) :
    (s.card:ℝ)*(1-(1-p.hit i)) ≤ 178353+4*p.credit b := by
  rw [sub_sub_cancel]
  have h := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,p.sum_hit] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ z ∈ p.support, (p.weight z * 178353 + 4*(p.weight z * (b.saving z:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have hc : ((s ∩ f.hits z).card:ℝ) ≤ 178353 + 4*(b.saving z:ℝ) := by
        exact_mod_cast p.hit_cap b hd hmin hi z hz
      exact (mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total, one_mul]; rfl

/-- For the selected set of sites only the excess over the degree bound
can contribute a diagonal error. At most 83791 extra sites remain. -/
theorem except_restricted (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ a + 83791)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 2 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ (a:ℝ) + 83791 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        linarith only [p.atom z hy, hz]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem reduced (b : Duo P1.node f.r s 132042) (hsz : s.card ≤ b.a + 83791) :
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

theorem find_site (b : Duo P1.node f.r s 132042) (hs : s.Nonempty)
    (hsz : s.card ≤ b.a + 83791) :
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

/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem minor_false (b : f.Basis) {r : Rate} (hr : r.Valid b.d)
    (g : Duo P1.node f.r s 132042) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65051 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65051+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hsz : s.card ≤ g.a + 83791 := by have := b.range; omega
  obtain ⟨i,hi,hμ,hfloor,hmin⟩ := p.find_site g hs hsz
  have hu : (s.card : ℝ)-g.a ≤ 65051 + b.d := by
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
  have hA : (A:ℝ)+g.a+65051 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65050 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  have hupper : (r.beta:ℝ) ≤ 120000 := by
    exact_mod_cast (show r.beta ≤ 120000 by omega)
  have hgap : (r.beta:ℝ)-x₀ ≤ 120000 := by
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) x₀]
  have hgain : (x₀:ℝ)-18740+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
      ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) := by
    calc
      _ ≤ (x₀:ℝ)-18740+(r.beta-x₀)*(1-p.hit i)+p.credit b := by
        linarith only [mul_le_mul_of_nonneg_right hgap hδ]
      _ = (∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then (x₀:ℝ)-18740
          else (r.beta:ℝ)-18740))+p.credit b := by rw [p.sum_base]; ring
      _ ≤ _ := by
        unfold credit
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
        have hbase (w : ℕ) : (w:ℝ)-18740+b.saving z ≤ ((w-b.heightDiscount z:ℕ):ℝ) := by
          have h : w + b.saving z ≤ w-b.heightDiscount z+18740 := by
            unfold Family.Basis.heightDiscount
            have hh : b.saving z ≤ 18740 := (min_le_left ..).trans (Nat.sub_le ..)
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

theorem size_bound {k : ℕ} (hk : k=262144) (hx : x ≤ 65051) :
    197093+x < k+132042 := by omega

theorem price_bound {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=197093+x) :
    t+a+65051 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65051) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 132042) (A : ℕ),
      s.Nonempty ∧ A+g.a+65051 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 197093+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 197093+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=197093+x) ha hb hq hn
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
  have hy : 18740 ≤ y := ha.le.trans h₁
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  generalize hδ : (18740:ℕ) = δ at hd hy
  have hs (z : K) (hz : z ∈ C.p.support) :=
    Family.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
  have hk := C.cut _ _ (fun _ => y-δ) hne (square_cost (hd.trans hy) hn)
    (fun _ _ => by omega) (fun z hz => Ideal.mem_sup_right (hs z hz))
  rw [←hδ,←sum_mul,C.p.total,one_mul] at hk
  have hx : r.c*(y-18740) ≤ y*y-b.d*b.d+2*y := by exact_mod_cast hk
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
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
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
