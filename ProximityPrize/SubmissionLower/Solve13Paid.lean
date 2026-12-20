import ProximityPrize.SubmissionLower.Solve13Degree
import ProximityPrize.SubmissionLower.Proof07Continued
import ProximityPrize.SubmissionLower.Merge03Row
/-! Per-prime payments for integrated components. A coefficient surface
is charged at its own contracted prime, which need not be the surface
from which the initial curve was cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section

open Finset
open K1 (K)
open K1_13 (Geom Row shape extend atJet taylorLength)
open K1_13_6 (GeoJets GenericField separant toGeneric membershipTest)
open K1_13_6_3 (dimension CoeffIdeal extendIdeal freshImage FreshBirational markPoint
  marksOn mem_marksOn curveSections_of_prime surfaceSections_of_prime
  degreeAllowance degreeAllowance_pos degreeAllowance_le)
open MvPolynomial (affineDegree weightedTotalDegree)
open Part19 (Messages6979)
open Part23 (four Upper delta)
open Part26 (NativeJets extendJets)
open Proof06 (Surface point test Survivor localLength)
open Proof07 (Scalar Word)
open Koala6978.Jet4.Subcase2b (toGen support_toGen shape4_toGen)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open scoped Classical BigOperators

variable {Γ Δ:Finset K} {w:Word} {s:Scalar} {F:Row 4}
  {P C:Surface} {d b j:ℕ} {B:ℝ}

structure Image (F:Row 4) (A:CoeffIdeal) (d:ℕ):Prop where
  prime:A.IsPrime
  extended: (extendIdeal A).IsPrime
  bir:FreshBirational A
  dim:dimension A = d
  geo:dimension (freshImage A) = d
  row:toGeneric F ∈ freshImage A
  reg:toGeneric (separant F) ∉ freshImage A

def surfaceHit (F:Row 4) (s:Scalar) (P:Surface) (a:K):Prop:=
  ∃ A:CoeffIdeal,Image F A 2 ∧ (freshImage A).comap extendJets = P ∧
    markPoint s a ∈ MvPolynomial.zeroLocus Geom A

def onSurface (s:Scalar) (P:Surface) (a:K):Prop:=
  ∃ F:Row 4,surfaceHit F s P a

/-- This one coefficient ideal works on the entire regular part of C. -/
def curveImage (F:Row 4) (s:Scalar) (C:Surface):Prop:=
  ∃ A:CoeffIdeal,Image F A 1 ∧ (freshImage A).comap extendJets = C ∧
    ∀ a,(s a).natDegree < taylorLength → C ≤ point s a →
    atJet (separant F) (extend (s a)) ≠ 0 →
    markPoint s a ∈ MvPolynomial.zeroLocus Geom A

def sectionIdeal (P:Surface) (F:Row 4):=P ⊔ Ideal.span {test F}

def curveHit (F:Row 4) (s:Scalar) (P:Surface) (a:K):Prop:=
  test F ∉ P ∧ ∃ C:Surface,(sectionIdeal P F).IsMinimalPrime C ∧
    cycleWeight (sectionIdeal P F) C = 1 ∧ curveImage F s C ∧ C ≤ point s a

theorem unique_branch {U:ℕ → Submodule GenericField NativeJets} {«Z» :Ideal GeoJets}
    (hs:Survivor U P) (hz: «Z».IsPrime) (hover: «Z».comap extendJets = P) :
    «Z» = P.map extendJets:=by
  obtain ⟨W,a,hw,_⟩:=hs
  rw [hw]
  exact Eq.symm (by
    by_contra ne
    exact Part26.incomparable a.prime hz (a.over.trans hover.symm) ne
      (hw.ge.trans (Ideal.map_le_iff_le_comap.mpr hover.ge)))

theorem surface_unique {A D:CoeffIdeal} {U:ℕ → Submodule GenericField NativeJets}
    (hs:Survivor U P) (ha:Image F A 2) (hd:Image F D 2)
    (oa: (freshImage A).comap extendJets = P) (od: (freshImage D).comap extendJets = P) :
    A = D:=
  P0_9_6_3.freshImage_injective F ⟨ha.prime,0,ha.row,ha.reg⟩ ⟨hd.prime,0,hd.row,hd.reg⟩
    ((unique_branch hs (P0_9_6_3.fresh_prime ha.extended) oa).trans
      (unique_branch hs (P0_9_6_3.fresh_prime hd.extended) od).symm)

theorem surface_chart {U:Proof06.Rows} {a:K}
    (hs:Survivor U P) (hf:toGen F ∈ P) (hr:toGen (separant F) ∉ P)
    (h:onSurface s P a):surfaceHit F s P a:=by
  obtain ⟨_,A,ha,oa,hit⟩:=h
  have row (x:Row 4):toGeneric x ∈ freshImage A ↔ toGen x ∈ P:=by
    rw [← Koala6978.Jet4.Subcase2b.genToGeo_comp_toGen,← Ideal.mem_comap,← oa] <;> rfl
  exact ⟨A,⟨ha.prime,ha.extended,ha.bir,ha.dim,ha.geo,(row _).mpr hf,
    fun h' => hr ((row _).mp h')⟩,oa,hit⟩

theorem short (hm:Messages6979 w Γ s) (a:K) (ha:a ∈ Γ) :
    (s a).natDegree < taylorLength:= (hm.degree a ha).trans_lt (by decide)

theorem image_cost {A:CoeffIdeal} (hm:Messages6979 w Γ s)
    (ha:Image F A d) (hd:d = 1 ∨ d = 2)
    (onA: ∀ a ∈ Γ,markPoint s a ∈ MvPolynomial.zeroLocus Geom A) :
    (Γ.card:ℝ) ≤ (if d = 1 then 2 else 267342) * (affineDegree (freshImage A):ℝ):=by
  have hn:=MvPolynomial.affineDegree_nonneg (freshImage A)
  rcases Γ.eq_empty_or_nonempty with h | ⟨a,h⟩
  · rw [h,card_empty,Nat.cast_zero]
    have nn: (0:ℝ) ≤ (affineDegree (freshImage A):ℝ):=by exact_mod_cast hn
    split <;> exact mul_nonneg (by norm_num) nn
  have inj:=P0_9_6_3.markPoint_inj hm.distinct (short hm)
  have hpos:0 < degreeAllowance A:=degreeAllowance_pos ha.prime
    (show (marksOn Γ s A).Nonempty from ⟨a,mem_marksOn.mpr ⟨h,onA a h⟩⟩)
  rcases hd with rfl | rfl
  · rw [if_pos rfl]
    have hcap:=Part19.curve_capacity_integral_79 hm
      (curveSections_of_prime ha.prime ha.dim (short hm) inj onA) hpos
    have hold: (Γ.card:ℚ) ≤ 2 * affineDegree (freshImage A):=by
      rw [← P0_9_6_3.curve_degree A ha.prime ha.extended ha.dim ha.bir]
      exact (show (Γ.card:ℚ) ≤ 2 * degreeAllowance A by exact_mod_cast hcap).trans
        (mul_le_mul_of_nonneg_left (degreeAllowance_le A) (by norm_num))
    exact_mod_cast hold
  · rw [if_neg (by decide: (2:ℕ) ≠ 1)]
    have hcap:=Part19.surface_capacity_79 hm
      (surfaceSections_of_prime ha.prime ha.dim (short hm) inj onA) hpos
    have hdg:=Koala6978.Jet4.Subcase2b5D.surface_degree_bound_5d A
      ha.prime ha.extended ha.dim ha.bir
    have hold: (Γ.card:ℚ) ≤ 267342 * affineDegree (freshImage A):=by
      have h' : (Γ.card:ℚ) ≤ 4 * degreeAllowance A:=by exact_mod_cast hcap
      linarith only [h',degreeAllowance_le A,hdg]
    exact_mod_cast hold

theorem surface_cost {U:ℕ → Submodule GenericField NativeJets}
    (hm:Messages6979 w Γ s) (hb:0 < b) (hj:3 ≤ j)
    (hu:Upper (slices hb (by omega:0 < j)) P 2 B)
    (hs:Survivor U P) (hit: ∀ a ∈ Γ,surfaceHit F s P a) :
    (Γ.card:ℝ) ≤ 267342 * delta (slices hb (by omega:0 < j)) P 2:=by
  rcases Γ.eq_empty_or_nonempty with h | ⟨a,h⟩
  · rw [h,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) hu.delta_nonneg
  obtain ⟨A,ha,oa,_⟩:=hit a h
  have hh:=image_cost hm ha (Or.inr rfl) (by
    intro c hc
    obtain ⟨D,hd,od,x⟩:=hit c hc
    rwa [surface_unique hs ha hd oa od])
  rw [if_neg (by decide: (2:ℕ) ≠ 1)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (degree_le_delta hb hj hu oa.ge ha.geo (Or.inr rfl)) (by norm_num))

theorem curve_cost (hm:Messages6979 w Γ s) (hb:0 < b) (hj:3 ≤ j)
    (hu:Upper (slices hb (by omega:0 < j)) C 1 B)
    (img:curveImage F s C) (inc: ∀ a ∈ Γ,C ≤ point s a)
    (reg: ∀ a ∈ Γ,atJet (separant F) (extend (s a)) ≠ 0) :
    (Γ.card:ℝ) ≤ 2 * delta (slices hb (by omega:0 < j)) C 1:=by
  obtain ⟨A,ha,oa,all⟩:=img
  have hh:=image_cost hm ha (Or.inl rfl)
    (fun a h => all a (short hm a h) (inc a h) (reg a h))
  rw [if_pos rfl] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (degree_le_delta hb hj hu oa.ge ha.geo (Or.inl rfl)) (by norm_num))

theorem test_box (hb:0 < b) (hj:3 ≤ j)
    (hF: (shape F).b ≤ b) (hJ: (shape F).j ≤ j) :
    test F ∈ four.box GenericField ((267344:ℕ) • (![b,j]:Part23.Caps 2)):=by
  have eq (x:Row 4) (w:Fin 4 → ℕ) :
      weightedTotalDegree w (toGen x) = weightedTotalDegree w x:=by
    unfold weightedTotalDegree
    rw [support_toGen]
  have hd:weightedTotalDegree 1 F ≤ b:=by
    rw [MvPolynomial.weightedTotalDegree_one]
    exact hF
  have hi:weightedTotalDegree Fin.val F ≤ j:=by
    rw [← eq]
    change (shape4 (toGen F)).j ≤ j
    rwa [shape4_toGen]
  have t:=K1_13_7_1.jet_bound 1 0 (by simp)
    (show (1:Fin 4 → ℕ) 3 ≤ b from hb) hd taylorLength
  have u:=K1_13_7_1.jet_bound Fin.val 1 (fun _ => le_rfl)
    (show (3:Fin 4).val ≤ j from hj) hi taylorLength
  apply four.mem_box.mpr
  intro i
  fin_cases i
  · change weightedTotalDegree 1 (toGen (membershipTest F)) ≤ 267344*b
    rw [eq]
    exact t.trans (by change 1+133672*(2*(b-1)+0) ≤ 267344*b; omega)
  · change weightedTotalDegree Fin.val (toGen (membershipTest F)) ≤ 267344*j
    rw [eq]
    exact u.trans (by change 0+133672*(2*(j-3)+1) ≤ 267344*j; omega)

theorem curve_sum (hm:Messages6979 w Γ s) (hb:0 < b) (hj:3 ≤ j)
    (hu:Upper (slices hb (by omega:0 < j)) P 2 B)
    (hp:P.IsPrime) (hF: (shape F).b ≤ b) (hJ: (shape F).j ≤ j)
    (reg: ∀ a ∈ Γ,atJet (separant F) (extend (s a)) ≠ 0)
    (hit: ∀ a ∈ Γ,curveHit F s P a) :
    (Γ.card:ℝ) ≤ 534688 * delta (slices hb (by omega:0 < j)) P 2:=by
  rcases Γ.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · rw [h,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) hu.delta_nonneg
  have ne:= (hit a ha).1
  let V:=slices hb (by omega:0 < j)
  let T:= (sectionIdeal P F).minimalPrimesFinset.filter fun C =>
    cycleWeight (sectionIdeal P F) C = 1 ∧ curveImage F s C
  let L (C:Surface):=Γ.filter fun a => C ≤ point s a
  have hT (C:Surface) (hc:C ∈ T): (sectionIdeal P F).IsMinimalPrime C:=
    Ideal.mem_minimalPrimesFinset.mp (mem_filter.mp hc).1
  have cover:Γ ⊆ T.biUnion L:=by
    intro a ha
    obtain ⟨_,C,hc,one,img,inc⟩:=hit a ha
    exact mem_biUnion.mpr ⟨C,mem_filter.mpr
      ⟨Ideal.mem_minimalPrimesFinset.mpr hc,one,img⟩,mem_filter.mpr ⟨ha,inc⟩⟩
  have hsec:Upper V (sectionIdeal P F) 1 (267344 * delta V P 2):=by
    have step:=Part23.cut_upper (F:=V) (d:=1)
      (Part23.RegularMod.of_prime hp ne) (by decide:0 < 267344) (by decide:0 < 1)
      (fun n x hx => by
        rw [pow_one]
        exact four.shift_box (test_box hb hj hF hJ) 267344 le_rfl n x hx) hu.at_delta
    simp only [Nat.cast_one,Nat.cast_ofNat,div_one] at step
    exact step
  have total:=Part23.prime_budget V _ T hT hsec
  have hcard: (Γ.card:ℝ) ≤ ((∑ C ∈ T,(L C).card:ℕ):ℝ):=
    Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)
  rw [Nat.cast_sum] at hcard
  change (Γ.card:ℝ) ≤ 534688 * delta V P 2
  refine hcard.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left total
    (by norm_num: (0:ℝ) ≤ 2)).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun C hc => ?_
  rw [(mem_filter.mp hc).2.1,Nat.cast_one,one_mul]
  exact curve_cost (hm.mono (show L C ⊆ Γ from filter_subset _ _)) hb hj
    (hsec.of_le (hT C hc).le) (mem_filter.mp hc).2.2
    (fun _ h => (mem_filter.mp h).2) (fun a h => reg a (mem_filter.mp h).1)

/-- Both forms of continued incidence may occur on the same native
surface. Their combined cost is paid once, before multiplying by the
cycle weight in the pair budget. -/
theorem continued_cost {U:Proof06.Rows} (hm:Messages6979 w Γ s)
    (hb:0 < b) (hj:3 ≤ j)
    (hu:Upper (slices hb (by omega:0 < j)) P 2 B)
    (hs:Survivor U P) (hF: (shape F).b ≤ b) (hJ: (shape F).j ≤ j)
    (reg: ∀ a ∈ Γ,atJet (separant F) (extend (s a)) ≠ 0)
    (hit: ∀ a ∈ Γ,surfaceHit F s P a ∨ curveHit F s P a) :
    (Γ.card:ℝ) ≤ 802030 * delta (slices hb (by omega:0 < j)) P 2:=by
  let L:=Γ.filter (surfaceHit F s P)
  let M:=Γ.filter (curveHit F s P)
  have hl:L ⊆ Γ:=filter_subset _ _
  have hm' :M ⊆ Γ:=filter_subset _ _
  have sub:Γ ⊆ L ∪ M:=by
    intro a ha
    exact mem_union.mpr ((hit a ha).imp (fun h => mem_filter.mpr ⟨ha,h⟩)
      (fun h => mem_filter.mpr ⟨ha,h⟩))
  have s1:=surface_cost (F:=F) (hm.mono hl) hb hj hu hs
    (fun _ ha => (mem_filter.mp ha).2)
  have s2:=curve_sum (hm.mono hm') hb hj hu hs.prime hF hJ
    (fun a ha => reg a (hm' ha)) (fun _ ha => (mem_filter.mp ha).2)
  have hcard: (Γ.card:ℝ) ≤ ((L.card+M.card:ℕ):ℝ):=
    Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcard
  exact hcard.trans ((add_le_add s1 s2).trans_eq (by ring))


end
end Koala6979.Solve13
