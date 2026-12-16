import ProximityPrize.SubmissionLower.Proof04Native

/-! The four-dimensional pair price, for all minimal primes including
nonreduced intersections, and the actual support of the graph slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial
open Koala6978.Jet4.AlgGeo (cycleWeight cycleLength principalCut_cycleLength_ge totalDeriv)
open K1_13 (Row)

variable {k:Type*} [Field k] {n:ℕ}
def deg (f:Jets k n):=weightedTotalDegree (1:Fin n → ℕ) f
def idx (f:Jets k n):=weightedTotalDegree Fin.val f

theorem deg_wd (f:Jets k 4):deg f = Part27.wd Part27.grade f:=by
  have e: (fun m:Fin 4 →₀ ℕ => m.weight (1:Fin 4 → ℕ)) = Part27.grade:=by
    funext m
    simp [Finsupp.weight_eq_sum,smul_eq_mul,Fin.sum_univ_four,Part27.grade]
  exact congrArg (fun w => f.support.sup w) e

theorem idx_wd (f:Jets k 4):idx f = Part27.wd Part27.idx f:=by
  have e: (fun m:Fin 4 →₀ ℕ => m.weight (Fin.val:Fin 4 → ℕ)) = Part27.idx:=by
    funext m
    norm_num [Finsupp.weight_eq_sum,smul_eq_mul,Fin.sum_univ_four,Part27.idx,mul_comm]
  exact congrArg (fun w => f.support.sup w) e

theorem top_wd (f:Jets k 4):f.degreeOf 3 = Part27.wd Part27.topExp f:=by
  rw [degreeOf_eq_sup] <;> rfl

theorem deg_four (f:Jets k 4):four.degrees f = ![deg f,idx f]:=by
  funext i
  fin_cases i <;> rfl

theorem deg_five (f:Jets k 4):five.degrees (up f) = firstCap (deg f) (idx f):=by
  funext i
  fin_cases i
  · exact wt_up f (1:Fin 5 → ℕ)
  · exact wt_up f (Fin.val:Fin 5 → ℕ)
  · change weightedTotalDegree (Pi.single (Fin.last 4) 1) (up f) = 0
    rw [weightedTotalDegree_piSingle,deg_up]

theorem bank_box {x y z:ℕ} {q:Jets k 4} (h:Part27.Fits x y z q) :
    q ∈ four.box k ![x,y]:=by
  rw [four.mem_box,deg_four,deg_wd,idx_wd]
  intro i
  fin_cases i
  · exact (Part27.fits_iff.mp h).1
  · exact (Part27.fits_iff.mp h).2.1

theorem support_range {f:Jets k 4} (ht:0 < f.degreeOf 3) :
    3 ≤ idx f ∧ idx f ≤ 3 * deg f:=by
  rw [top_wd] at ht
  rw [idx_wd,deg_wd]
  constructor
  · by_contra! e
    have h:Part27.wd Part27.topExp f ≤ 0:=by
      apply Finset.sup_le
      intro m hm
      have hl:= (Finset.le_sup (f:=Part27.idx) hm).trans_lt e
      unfold Part27.idx Part27.topExp at *
      omega
    omega
  · apply Finset.sup_le
    intro m hm
    refine le_trans ?_ (Nat.mul_le_mul_left 3 (Finset.le_sup (f:=Part27.grade) hm))
    unfold Part27.idx Part27.grade
    omega

theorem factor_range {f q:Jets k 4} (ht:0 < f.degreeOf 3) (hn:q ≠ 0)
    (hd:f ∣ q) (hq:Part27.Fits 32160 13920 4320 q) :
    3 ≤ idx f ∧ idx f ≤ 3 * deg f ∧ deg f ≤ 32160 ∧ idx f ≤ 13920 ∧
      f.degreeOf 3 < K1.p:=by
  obtain ⟨hx,hy,hz⟩:=Part27.fits_iff.mp (Part27.fits_factor hn hq hd)
  rw [← deg_wd] at hx
  rw [← idx_wd] at hy
  rw [← top_wd] at hz
  exact ⟨(support_range ht).1,(support_range ht).2,hx,hy,
    hz.trans_lt (by decide:4320 < K1.p)⟩

theorem top_proper [CharP k K1.p] {f:Jets k 4} (ht:0 < f.degreeOf 3)
    (hp:f.degreeOf 3 < K1.p):pderiv 3 f ∉ Ideal.span {f}:=by
  have hcast: (f.degreeOf 3:k) ≠ 0:=fun e => hp.not_ge
    (Nat.le_of_dvd ht ((CharP.cast_eq_zero_iff k K1.p _).mp e))
  have hn:=pderiv_ne_zero_of_natCast_ne_zero 3 f hcast
  intro h
  have hd:=weightedTotalDegree_le_of_dvd (Pi.single (3:Fin 4) 1:Fin 4 → ℕ)
    (Ideal.mem_span_singleton.mp h) hn
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at hd
  have he:=degreeOf_pderiv_le_sub_one 3 f
  omega

def direct (b j:ℕ):Caps 2:= ![b,j+1]
theorem direct_pos {b:ℕ} (hb:0 < b) (j:ℕ): ∀ i,0 < direct b j i:=by
  intro i
  fin_cases i
  · exact hb
  · exact Nat.succ_pos _

theorem four_upper {f q:Jets k 4} {v a:Caps 2} (hv: ∀ i,0 < v i)
    (hf:Prime f) (hq:q ∉ Ideal.span {f}) (ha:q ∈ four.box k a) :
    Upper (four.along k v hv) (pairIdeal f q) 2 (pol4 v ![deg f,idx f] a):=
  pair_upper_explicit four rfl hv hf.ne_zero
    (fun e => hq (e.symm ▸ (Ideal.span {f}).zero_mem)) (deg_four f) ha
    (RegularMod.of_prime ((Ideal.span_singleton_prime hf.ne_zero).mpr hf) hq)
    (polar_four _ _ _)

theorem four_budget {f q:Jets k 4} {v a:Caps 2} (hv: ∀ i,0 < v i)
    (hf:Prime f) (hq:q ∉ Ideal.span {f}) (ha:q ∈ four.box k a)
    (T:Finset (Ideal (Jets k 4))) (hT: ∀ P ∈ T,(pairIdeal f q).IsMinimalPrime P) :
    (∀ P ∈ T,P.height = 2) ∧
    ∑ P ∈ T,(cycleWeight (pairIdeal f q) P:ℝ) *
      delta (four.along k v hv) P 2 ≤ pol4 v ![deg f,idx f] a:=
  ⟨fun _ hp => pair_height hf hq (hT _ hp),
    prime_budget _ _ _ hT (four_upper hv hf hq ha)⟩

def «Y» (b j:ℕ):=pol4 (direct b j) ![b,j] ![b-1,j-3]

theorem singular [CharP k K1.p] {f:Jets k 4} (hf:Prime f)
    (ht:0 < f.degreeOf 3) (hp:f.degreeOf 3 < K1.p) (hb:0 < deg f) :
    let I:=pairIdeal f (pderiv 3 f)
    (∀ P ∈ I.minimalPrimesFinset,P.height = 2) ∧
    ∑ P ∈ I.minimalPrimesFinset,(cycleWeight I P:ℝ) *
      delta (four.along k _ (direct_pos hb (idx f))) P 2 ≤ «Y» (deg f) (idx f):=by
  have hbox:pderiv 3 f ∈ four.box k ![deg f-1,idx f-3]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) 3 f
    · exact weightedTotalDegree_pderiv_le_sub Fin.val 3 f
  exact four_budget (direct_pos hb _) hf (top_proper ht hp) hbox _
    (fun _ h => Ideal.mem_minimalPrimesFinset.mp h)

theorem generator {f q:Jets k 4} (hf:Irreducible f) (hr:IsRelPrime f q)
    (hb:0 < deg f) (hq:Part27.Fits 32160 13920 4320 q)
    (T:Finset (Ideal (Jets k 4))) (hT: ∀ P ∈ T,(Ideal.span {f,q}).IsMinimalPrime P) :
    (∀ P ∈ T,P.height = 2) ∧
    ∑ P ∈ T,(cycleWeight (Ideal.span {f,q}) P:ℝ) *
      delta (four.along k _ (direct_pos hb (idx f))) P 2 ≤
      pol4 (direct (deg f) (idx f)) ![deg f,idx f] ![32160,13920]:=by
  have h:q ∉ Ideal.span {f}:=fun e =>
    hf.not_isUnit (hr (dvd_refl _) (Ideal.mem_span_singleton.mp e))
  rw [← pairIdeal_eq] at hT ⊢
  exact four_budget (direct_pos hb _) hf.prime h (bank_box hq) T hT

/-- Relate the power test used in Part27 to the coefficient in the mixed
bound. No separability or regularity of the surface is needed. -/
theorem local_weight {f q:Jets k 4} (hf:Prime f) (hq:q ∉ Ideal.span {f})
    {P:Ideal (Jets k 4)} (hP: (pairIdeal f q).IsMinimalPrime P)
    {l:ℕ} (h:Part27.LocalOrder P q l):l ≤ cycleWeight (pairIdeal f q) P:=by
  letI:=hP.isPrime
  letI:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let L:=Localization.AtPrime P
  let i:=algebraMap (Jets k 4) L
  have he:i q ∈ IsLocalRing.maximalIdeal L ^ l:=by
    obtain ⟨s,hs,hq'⟩:=h
    have h' :=Ideal.mem_map_of_mem i hq'
    rw [map_mul,Ideal.map_pow] at h'
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I:=P)]
    exact ((P.map i ^ l).unit_mul_mem_iff_mem
      ((IsLocalization.AtPrime.isUnit_to_map_iff L P s).mpr hs)).mp h'
  have hl:=principalCut_cycleLength_ge hq hP he
  have hfin:= (prime_filtration (four.along k _ (direct_pos (by decide:0 < 1) 1))
    (pairIdeal f q) ∅ (by simp)).1 P hP
  have e: (cycleWeight (pairIdeal f q) P:ℕ∞) = cycleLength (pairIdeal f q) P:=by
    simp only [cycleWeight,dite_eq_left hP.isPrime]
    exact ENat.natCast_toNat hfin
  change (l:ℕ∞) ≤ cycleLength (pairIdeal f q) P at hl
  rw [← e] at hl
  exact_mod_cast hl

/-- The selected primes need only contain the pair and have height two.
This form is useful when they were selected by a local order test. -/
theorem retained_pair {f q:Jets k 4} (hf:Irreducible f) (hr:IsRelPrime f q)
    (hb:0 < deg f) (hq:Part27.Fits 32160 13920 4320 q)
    (T:Finset (Ideal (Jets k 4))) (r:Ideal (Jets k 4) → ℕ)
    (hT: ∀ P ∈ T,P.IsPrime ∧ P.height = 2 ∧ f ∈ P ∧ q ∈ P ∧ Part27.LocalOrder P q (r P)) :
    ∑ P ∈ T,(r P:ℝ) * delta (four.along k _ (direct_pos hb (idx f))) P 2 ≤
      pol4 (direct (deg f) (idx f)) ![deg f,idx f] ![32160,13920]:=by
  have he:q ∉ Ideal.span {f}:=fun e =>
    hf.not_isUnit (hr (dvd_refl _) (Ideal.mem_span_singleton.mp e))
  have hm (P:Ideal (Jets k 4)) (hP:P ∈ T): (pairIdeal f q).IsMinimalPrime P:=by
    obtain ⟨hp,ht,hfP,hqP,_⟩:=hT P hP
    letI:=hp
    have hle:pairIdeal f q ≤ P:=sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hfP)
      ((Ideal.span_singleton_le_iff_mem _).mpr hqP)
    obtain ⟨Q,hQ,hsub⟩:=Ideal.exists_minimalPrimes_le hle
    have hEq:Q = P:=by
      by_contra hn
      letI:=hQ.isPrime
      have hl:=Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hsub hn)
      rw [pair_height hf.prime he hQ,ht] at hl
      norm_num at hl
    exact hEq ▸ hQ
  have hu:=four_upper (direct_pos hb (idx f)) hf.prime he (bank_box hq)
  refine le_trans ?_ (prime_budget _ _ T hm hu)
  refine Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_right ?_
    (hu.of_le (hm P hP).le).delta_nonneg
  exact Nat.cast_le.mpr (local_weight hf.prime he (hm P hP) (hT P hP).2.2.2.2)

theorem flow_five {f:Row 4} (hb:0 < deg (rowMap f)) (hj:3 ≤ idx (rowMap f)) :
    graphEq (rowMap (rest f)) (rowMap (slope f)) ∈
      five.box K (graphCap (deg (rowMap f)) (idx (rowMap f))):=by
  rw [← flow_eq,five.mem_box]
  have hb' :weightedTotalDegree (1:Fin 4 → ℕ) f ≤ deg (rowMap f):=
    (rowMap_wt f 1).symm.le
  have hj' :weightedTotalDegree (Fin.val:Fin 4 → ℕ) f ≤ idx (rowMap f):=
    (rowMap_wt f _).symm.le
  intro i
  fin_cases i
  · exact flow_bound 1 _ 0 (by simp) (fun _ => hb) f hb'
  · exact flow_bound Fin.val _ 1 (fun _ => le_rfl)
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) f hj'
  · let w:Fin 5 → ℕ:=Pi.single 4 1
    have hw:w ∘ Fin.castSucc = (0:Fin 4 → ℕ):=by
      funext i
      have hi:i.castSucc ≠ (4:Fin 5):=Fin.castSucc_ne_last i
      simp [w,hi]
    exact flow_bound w 0 1 (by intro i; fin_cases i <;> simp [w,Pi.single_apply])
      (fun i => (congrFun hw i).le) f (by
        rw [hw]
        simp [weightedTotalDegree,Finsupp.weight_apply])

theorem lower_box_at {u:Jets k 3} {power extra:ℕ} (ht:u.totalDegree ≤ power+extra)
    (hj:weightedTotalDegree Fin.val u ≤ 2*power) :
    up (up u) ∈ five.box k (lo power extra):=by
  rw [five.mem_box,deg_five]
  intro i
  fin_cases i
  · change weightedTotalDegree (1:Fin 4 → ℕ) (up u) ≤ power+extra
    rw [wt_up,show (1:Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl,weightedTotalDegree_one]
    exact ht
  · exact (wt_up u Fin.val).le.trans hj
  · exact le_rfl

theorem lower_box {u:Jets k 3} (ht:u.totalDegree ≤ 173906377)
    (hj:weightedTotalDegree Fin.val u ≤ 58895002) :
    up (up u) ∈ five.box k lowerCap:=
  lower_box_at (power:=29447501) (extra:=144458876) ht hj

end
end Koala6979.Proof04
