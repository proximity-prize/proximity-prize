import ProximityPrize.SubmissionLower.Proof04

section Pack
/- Reuse the comparison and saturated chart proofs of PR 829 for arbitrary
   total/index pairs (power+extra, 2*power) with extra at least the graph degree.
   This accommodates four-variable sections without lowering the last coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04.Dynamic
noncomputable section
open Part23 MvPolynomial Finset
variable {k:Type*} [Field k]
private def mono (k:Type*) [Field k] (e:E):Jets k 5:=monomial e 1

private theorem mono_ne (e:E):mono k e ≠ 0:=by
  intro h
  have he:=congrArg (fun p:Jets k 5 => p.coeff e) h
  simpa [mono] using he

private theorem mono_box (e:E) {a:Caps 3} (h:e ∈ five.lattice a) :
    mono k e ∈ five.box k a:=
  (monomial_mem_restrictSupport k).mpr (Or.inl h)

private theorem shift_mem {e m:E} {p:Jets k 5} (h:m ∈ (mono k e * p).support) :
    ∃ d ∈ p.support,e + d = m:=by
  rw [mem_support_iff,mono,coeff_monomial_mul'] at h
  split_ifs at h with he
  · exact ⟨m-e,mem_support_iff.mpr (by simpa using h),add_tsub_cancel_of_le he⟩
  · exact (h rfl).elim

private theorem shift_in (e:E) {m:E} {p:Jets k 5} (h:m ∈ p.support) :
    e+m ∈ (mono k e * p).support:=by
  rw [mem_support_iff,mono,coeff_monomial_mul,one_mul]
  exact mem_support_iff.mp h

private theorem mono_part {e d:E} {a:Caps 3} (h:d ∈ five.lattice a) (r:k) :
    monomial (e+d) r ∈ (five.box k a).map (LinearMap.mulLeft k (mono k e)):=by
  refine ⟨monomial d r,(monomial_mem_restrictSupport k).mpr (Or.inl h),?_⟩
  change monomial e (1:k) * monomial d r = _
  rw [monomial_mul_monomial,one_mul]

private theorem supported {p:Jets k 5} {V:Submodule k (Jets k 5)}
    (h: ∀ e ∈ p.support,monomial e (p.coeff e) ∈ V):p ∈ V:=by
  rw [p.as_sum]
  exact V.sum_mem h

/-- g, h and n are the exponents of the comparison graph monomial.
B and J are the scaled bounds in the first equation. -/
private def graph (g h n:ℕ):E:=Finsupp.equivFunOnFinite.symm ![g,0,0,h,n]
private def first (w:ℕ):E:=Finsupp.equivFunOnFinite.symm ![0,w,0,0,0]
private def low (P D:ℕ):E:=Finsupp.equivFunOnFinite.symm ![D,0,P,0,0]
private def gr (g h n:ℕ):Caps 3:= ![g+h+n,3*h+4*n,n]
private def fi (B J:ℕ):Caps 3:= ![B,J,0]
def lo (P D:ℕ):Caps 3:= ![P+D,2*P,0]

private theorem graph_deg (g h n:ℕ) :
    five.degrees (mono k (graph g h n)) = gr g h n:=by
  funext i
  rw [Weights.degrees,mono,weightedTotalDegree_monomial _ _ _ one_ne_zero]
  fin_cases i <;> norm_num [five,graph,gr,Finsupp.weight_eq_sum,Fin.sum_univ_five,
    Pi.single_apply,mul_comm]

private theorem first_box {B J w:ℕ} (hb:w ≤ B) (hj:w ≤ J) :
    mono k (first w) ∈ five.box k (fi B J):=by
  apply mono_box
  rw [mem_five]
  simp [total,index,first,fi,hb,hj]

private theorem low_box (P D:ℕ) :
    mono k (low P 0) + mono k (low P D) ∈ five.box k (lo P D):=by
  apply Submodule.add_mem
  · apply mono_box
    rw [mem_five]
    simp [low,total,index,lo]
  · apply mono_box
    rw [mem_five]
    simp [low,total,index,lo,add_comm]

private theorem low_ne (P D:ℕ) (hd:0 < D) :
    mono k (low P 0) + mono k (low P D) ≠ 0:=by
  have he:low P D ≠ low P 0:=fun h => hd.ne' (congrArg (fun e:E => e 0) h)
  intro h
  have ht:=congrArg (fun p:Jets k 5 => p.coeff (low P 0)) h
  simp [mono,MvPolynomial.coeff_monomial,he,Ne.symm he] at ht

private theorem coprime (g h n w:ℕ) :
    RegularMod (Ideal.span {mono k (graph g h n)}) (mono k (first w)):=by
  intro x hx
  obtain ⟨p,hp⟩:=Ideal.mem_span_singleton.mp hx
  rw [x.as_sum]
  apply Ideal.sum_mem
  intro e he
  have ht:=shift_in (first w) he
  rw [hp] at ht
  obtain ⟨d,_,hd⟩:=shift_mem ht
  have hl:graph g h n ≤ e:=by
    intro i
    have hv:=congrArg (fun m:E => m i) hd
    simp only [Finsupp.add_apply] at hv
    fin_cases i <;> simp [first,graph] at hv ⊢ <;> omega
  apply Ideal.mem_span_singleton.mpr
  refine ⟨monomial (e - graph g h n) (x.coeff e),?_⟩
  rw [mono,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le hl]

private def Hit (g h n w:ℕ) (t:Caps 3) (e:E):Prop:=
  (g ≤ e 0 ∧ h ≤ e 3 ∧ n ≤ e 4) ∨
    (w ≤ e 1 ∧ total e ≤ t 0 + (g+h+n) + w ∧ index e ≤ t 1 + (3*h+4*n) + w)

private theorem hit_of_rel {g h n w B J:ℕ} {t:Caps 3} {x:Jets k 5}
    (hx:x ∈ five.relations (mono k (graph g h n)) (mono k (first w)) t
      (gr g h n) (fi B J)) {e:E} (he:e ∈ x.support):Hit g h n w t e:=by
  obtain ⟨_,⟨p,_,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
  rcases mem_union.mp (support_add he) with hp | hm
  · obtain ⟨d,_,rfl⟩:=shift_mem (p:=p) (e:=graph g h n) hp
    left
    simp [graph]
  · obtain ⟨d,hd,rfl⟩:=shift_mem (p:=q) (e:=first w) hm
    have ht:=mem_five.mp ((mem_restrictSupport_iff k).mp hq hd)
    right
    simp [total,index,gr,first] at ht ⊢
    <;> omega

private theorem hit_term {g h n w B J:ℕ} {t:Caps 3} {e:E}
    (he:e ∈ five.lattice (t + gr g h n + fi B J)) (hh:Hit g h n w t e) (r:k) :
    monomial e r ∈ five.relations (mono k (graph g h n)) (mono k (first w)) t
      (gr g h n) (fi B J):=by
  rw [mem_five] at he
  have et₀:Matrix.vecHead t = t 0:=rfl
  have et₁:Matrix.vecHead (Matrix.vecTail t) = t 1:=rfl
  have et₂:Matrix.vecHead (Matrix.vecTail (Matrix.vecTail t)) = t 2:=rfl
  rcases hh with h₁ | h₁
  · have le:graph g h n ≤ e:=by
      intro i
      fin_cases i <;> simp [graph] <;> omega
    have hm:e - graph g h n ∈ five.lattice (t + fi B J):=by
      rw [mem_five]
      simp [gr,fi,total,index,graph,Finsupp.tsub_apply,et₀,et₁,et₂] at he ⊢
      <;> omega
    have h:=mono_part (e:=graph g h n) hm r
    rw [add_tsub_cancel_of_le le] at h
    exact Submodule.mem_sup_left h
  · have le:first w ≤ e:=by
      intro i
      fin_cases i <;> simp [first] <;> omega
    have hm:e - first w ∈ five.lattice (t + gr g h n):=by
      rw [mem_five]
      simp [gr,fi,total,index,first,Finsupp.tsub_apply,et₀,et₁,et₂] at he h₁ ⊢
      <;> omega
    have h:=mono_part (e:=first w) hm r
    rw [add_tsub_cancel_of_le le] at h
    exact Submodule.mem_sup_right h

private theorem collision {p q e:E} {x:Jets k 5} (he:e ∈ x.support)
    (hm:p+e ∉ ((mono k p + mono k q)*x).support) :
    ∃ d ∈ x.support,q+d = p+e:=by
  apply shift_mem (e:=q)
  rw [add_mul,mem_support_iff,MvPolynomial.coeff_add,not_not] at hm
  rw [mem_support_iff]
  intro h
  rw [h,add_zero] at hm
  exact mem_support_iff.mp (shift_in p he) hm

private theorem hit_shift {g h n w P D:ℕ} {t:Caps 3} {e:E}
    (he:Hit g h n w t e) :
    Hit g h n w (t+lo P D) (low P D + e):=by
  simp [Hit,lo,low,total,index] at he ⊢
  <;> omega

set_option maxHeartbeats 220000 in
private theorem third {g h n w B J P D:ℕ} {t:Caps 3}
    (hd:0 < D) (hw:B ≤ w+D)
    (gap:w < B → t 1 + (3*h+4*n) + J + g ≤ t 0 + (g+h+n) + w) :
    five.ThirdRegular (mono k (graph g h n)) (mono k (first w))
      (mono k (low P 0) + mono k (low P D)) t (gr g h n) (fi B J) (lo P D):=by
  classical
  intro x hx hmul
  have box (e:E) (he:e ∈ x.support):= (mem_restrictSupport_iff k).mp hx he
  apply supported
  intro u hu
  apply hit_term (box u hu)
  by_contra bad
  let S:=x.support.filter fun e => ¬ Hit g h n w t e
  have hS:S.Nonempty:= ⟨u,mem_filter.mpr ⟨hu,bad⟩⟩
  obtain ⟨e,he,hmin⟩:=S.exists_min_image (fun m => m 0) hS
  obtain ⟨he',hne⟩:=mem_filter.mp he
  have et₀:Matrix.vecHead t = t 0:=rfl
  have et₁:Matrix.vecHead (Matrix.vecTail t) = t 1:=rfl
  have et₂:Matrix.vecHead (Matrix.vecTail (Matrix.vecTail t)) = t 2:=rfl
  have ht:=mem_five.mp (box e he')
  have hp:Hit g h n w (t+lo P D) (low P 0+e):=by
    by_contra hh
    obtain ⟨d,hx',heq⟩:=collision he' (p:=low P 0) (q:=low P D)
      (fun hm => hh (hit_of_rel hmul hm))
    have hd' :Hit g h n w t d:=by
      by_contra h'
      have hle:e 0 ≤ d 0:=hmin d (mem_filter.mpr ⟨hx',h'⟩)
      have h0:=congrArg (fun m:E => m 0) heq
      simp [low] at h0
      omega
    have moved:=hit_shift (P:=P) (D:=D) hd'
    rw [heq] at moved
    exact hh moved
  have big:t 0 + (g+h+n) + w < total e:=by
    simp [Hit,lo,low,total,index,et₀,et₁,et₂] at hp hne ⊢
    <;> omega
  have hw' :w < B:=by
    simp [gr,fi,et₀,et₁,et₂] at ht
    omega
  have high:g ≤ e 0:=by
    have bound:=gap hw'
    simp [gr,fi,total,index,et₀,et₁,et₂] at ht big
    omega
  have hq: ¬ Hit g h n w (t+lo P D) (low P D+e):=by
    simp [Hit,lo,low,total,index,et₀,et₁,et₂] at hne big ⊢
    <;> omega
  obtain ⟨d,hd',heq⟩:=collision he' (p:=low P D) (q:=low P 0)
    (fun hm => hq (hit_of_rel hmul (by rwa [add_comm (mono k (low P 0))])))
  have ht' :=mem_five.mp (box d hd')
  have hh:=congrArg total heq
  simp [gr,fi,total,low,et₀,et₁,et₂] at ht' big hh
  omega

private theorem compare (k:Type*) [Field k] {g h n w B J P D:ℕ} {t:Caps 3}
    (hb:w ≤ B) (hj:w ≤ J) (hd:0 < D) (hw:B ≤ w+D)
    (gap:w < B → t 1 + (3*h+4*n) + J + g ≤ t 0 + (g+h+n) + w) :
    Comparison five k t (gr g h n) (fi B J) (lo P D):=
  ⟨mono k (graph g h n),mono k (first w),mono k (low P 0) + mono k (low P D),
    mono_ne (graph g h n),mono_ne (first w),low_ne P D hd,
    graph_deg g h n,first_box hb hj,low_box P D,coprime g h n w,third hd hw gap⟩

/-- Graph first in the comparison, because this slot attains all
three bounds. The actual system can be permuted independently. -/
theorem arbitrary_comparison (k:Type*) [Field k] (power extra:ℕ) (pos:0 < extra) {b j:ℕ}
    (hb:2 ≤ b) (hj:3 ≤ j) (hjb:j ≤ 3*b) (hb' :b ≤ extra)
    (l q:ℕ) (hl:b < l) (hq:0 < q) :
    Comparison five k ((3*q*l) • graphDirection b j)
      ((3*q) • graphCap b j) ((3*q) • firstCap b j) ((3*q) • lo power extra):=by
  let n:=3*q
  let B:=n*b
  let J:=n*j
  let g:=q*(3*b-j)
  let h:=q*(j-3)
  have h₁:g+h+n = B:=by
    dsimp [g,h,n,B]
    rw [Nat.mul_sub,Nat.mul_sub]
    have l₁:=Nat.mul_le_mul_left q hjb
    have l₂:=Nat.mul_le_mul_left q hj
    rw [show 3*q*b = q*(3*b) by ring,show 3*q = q*3 by ring]
    omega
  have h₂:3*h+4*n = J+n:=by
    change 3*(q*(j-3))+4*(3*q) = 3*q*j+3*q
    rw [← Nat.mul_assoc,Nat.mul_sub]
    have l₁:=Nat.mul_le_mul_left (3*q) hj
    omega
  have hA: (3*q) • graphCap b j = gr g h n:=by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    fin_cases i
    · change n*b = g+h+n
      exact h₁.symm
    · change n*(j+1) = 3*h+4*n
      rw [h₂,Nat.mul_add,Nat.mul_one]
    · change n*1 = n
      exact Nat.mul_one _
  have hB: (3*q) • firstCap b j = fi B J:=by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    fin_cases i <;> simp [firstCap,fi,B,J,n]
  have hC: (3*q) • lo power extra = lo (n*power) (n*extra):=by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    fin_cases i
    · change n * (power + extra) = n * power + n * extra
      rw [← Nat.mul_add]
    · change n * (2 * power) = 2 * (n * power)
      rw [Nat.mul_left_comm]
    · change n * 0 = 0
      exact Nat.mul_zero _
  rw [hA,hB,hC]
  refine compare k (g:=g) (h:=h) (n:=n) (B:=B) (J:=J) (w:=min B J) (P:=n*power) (D:=n*extra) (min_le_left B J) (min_le_right B J) (by dsimp [n]; positivity)
    ((Nat.mul_le_mul_left n hb').trans (Nat.le_add_left _ _)) ?_
  intro hw
  have hjb' :j < b:=by
    by_contra! e
    have hle:B ≤ J:=Nat.mul_le_mul_left n e
    rw [min_eq_left hle] at hw
    exact (lt_irrefl _ hw)
  have hgap:n*l*(j-2) + B ≤ n*l*(b-1):=by
    have lo' :=Nat.mul_le_mul_left n hl.le
    have hi:=Nat.mul_le_mul_left (n*l) (show j-2+1 ≤ b-1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hi
    exact (Nat.add_le_add_left lo' _).trans hi
  have hle:J+n ≤ B:=by
    rw [show J+n = n*(j+1) by unfold J; ring]
    exact Nat.mul_le_mul_left n hjb'
  have hJ:min B J = J:=min_eq_right (by omega)
  rw [hJ,h₂,h₁]
  simp only [Pi.smul_apply,smul_eq_mul]
  change n*l*(j-2) + (J+n) + J + g ≤ n*l*(b-1) + B + J
  omega

end
end Koala6979.Proof04.Dynamic
#print axioms Koala6979.Proof04.Dynamic.arbitrary_comparison
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Koala6979.Proof04.Dynamic
noncomputable section
open Part23 MvPolynomial
open Koala6978.Jet4.AlgGeo (cycleWeight)
variable {k:Type*} [Field k]
private theorem lead_flip (v a b c:Caps 3) {r:ℝ} (h:TripleLead v a b c five.vol r) :
    TripleLead v b a c five.vol r:=by
  have e (t:Caps 3):sq five.vol t b a = sq five.vol t a b:=by
    unfold sq
    rw [add_right_comm t b a,add_comm (five.vol (t+a))]
  unfold TripleLead at *
  simpa only [cube,e] using h

/-- The triple calculation with the original order of the two graph
slots in the price. The order is exchanged only in the rank comparison. -/
theorem graph_triple_upper (power extra : ℕ) {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (hj' :j ≤ 3*b) (hb' :b ≤ extra)
    {f a c u:Jets k 4} (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (hu:u ∉ Ideal.span {f})
    (hF:up f ∈ five.box k (firstCap b j))
    (hG:graphEq a c ∈ five.box k (graphCap b j))
    (hU:up u ∈ five.box k (lo power extra)) :
    Upper (five.along k (graphDirection b j) (graphDirection_pos hb hj))
      (graphSection f a c u) 2
      (pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) (lo power extra)):=by
  let L:=Localization.Away (up c)
  let i:=algebraMap (Jets k 5) L
  let ι:=IsScalarTower.toAlgHom k (Jets k 5) L
  have hcn:up c ≠ 0:=up_ne (fun he => hc (he.symm ▸ (Ideal.span {f}).zero_mem))
  letI:IsDomain L:=IsLocalization.Away.isDomain L hcn
  have inj:Function.Injective i:=
    IsLocalization.Away.algebraMap_injective_of_isLeftRegular
      (show IsLeftRegular (up c) from fun _ _ h => mul_left_cancel₀ hcn h)
  have hfn:i (up f) ≠ 0:= (map_ne_zero_iff i inj).mpr (up_ne hf.ne_zero)
  have hcp:up c ∉ Ideal.span {up f}:=mt (up_mem f c).mp hc
  have hfp:= (Ideal.span_singleton_prime (up_ne hf.ne_zero)).mpr (up_prime hf)
  have hi: (Ideal.span {i (up f)}).IsPrime:=by
    have hm:=prime_away hfp hcp
    rw [Ideal.map_span,Set.image_singleton] at hm
    exact hm
  have hg:i (graphEq a c) ∉ Ideal.span {i (up f)}:=by
    intro he
    apply proper_graph a hc
    apply sat_le hfp hcp le_rfl
    change i (graphEq a c) ∈ (Ideal.span {up f}).map i
    rw [Ideal.map_span,Set.image_singleton]
    exact he
  have hgn:i (graphEq a c) ≠ 0:=fun e => hg (e.symm ▸ (Ideal.span {i (up f)}).zero_mem)
  have he: (graphPrime f a c).map i = pairIdeal (i (up f)) (i (graphEq a c)):=by
    have hm: (graphPrime f a c).map i = (pairIdeal (up f) (graphEq a c)).map i:=
      IsLocalization.map_under (Submonoid.powers (up c)) L _
    rw [hm,pairIdeal,pairIdeal,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
      Set.image_singleton,Set.image_singleton]
  have hpp: (pairIdeal (i (up f)) (i (graphEq a c))).IsPrime:=by
    rw [← he]
    exact prime_away (graph_prime a hf hc) (fun h => hc ((graph_up a c hf hc).mp h))
  have hpu:i (up u) ∉ pairIdeal (i (up f)) (i (graphEq a c)):=by
    rw [← he]
    intro h
    have hs:up u ∈ sat (up c) (graphPrime f a c):=h
    exact hu ((graph_up a u hf hc).mp
      (sat_le (graph_prime a hf hc) (fun h => hc ((graph_up a c hf hc).mp h)) le_rfl hs))
  have eq:graphSection f a c u =
      pull ι (tri (ι (graphEq a c)) (ι (up f)) (ι (up u))):=by
    unfold graphSection sat pull tri
    rw [pairIdeal_swap (ι (graphEq a c))]
    simp only [pairIdeal,Ideal.map_sup,Ideal.map_span,Set.image_singleton] <;> rfl
  rw [eq]
  have hr:=RegularMod.of_prime hi hg
  have hs:=RegularMod.of_prime hpp hpu
  rw [pairIdeal_swap] at hs
  have hv:Feasible (graphDirection b j):=by change 1 ≤ b-1; omega
  have ha:Feasible (firstCap b j):=Nat.zero_le _
  have hg' :Feasible (graphCap b j):=show 1 ≤ b by omega
  have hl:Feasible (lo power extra):=Nat.zero_le _
  exact triple_upper_explicit ι (graphDirection_pos hb hj) hgn hfn
    (RegularMod.swap_pair hfn hr) hs hG hF hU (lead_flip _ _ _ _ (polar_triple hv ha hg' hl))
    b (arbitrary_comparison k power extra (by omega) hb hj hj' hb')


end
end Koala6979.Proof04.Dynamic
#print axioms Koala6979.Proof04.Dynamic.graph_triple_upper
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04.Dynamic
noncomputable section
open Part23 MvPolynomial
open Koala6978.Jet4.AlgGeo (cycleWeight totalDeriv liftRow atJet_liftRow totalDeriv_atJet_eq_zero)
open Koala6978.Jet4 (evalGeneric5 atJet_eq_zero_iff_evalGeneric5)
open K1_13 (Geom Row atJet)
variable [regime87 : ContactRegime87] {k : Type*} [Field k]

def cap := lo 21777840 78850800
def rCost (b j : ℕ) :=
  pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) cap / contactOrder87
theorem fourth_box (N : ℕ) (hN : N ≤ 3129) {u : Jets k 4} (ht : deg u ≤ 32160) (hj : idx u ≤ 13920) :
    up (u^N) ∈ five.box k cap := by
  rw [five.mem_box,deg_five]
  intro i
  fin_cases i
  · exact (weightedTotalDegree_pow_le (1:Fin 4 → ℕ) u N).trans
      ((Nat.mul_le_mul hN ht).trans (by decide))
  · exact (weightedTotalDegree_pow_le Fin.val u N).trans
      ((Nat.mul_le_mul hN hj).trans (by decide))
  · exact le_rfl

structure MixedSizes (F D d U:Jets k 5) {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j):Prop where
  prime: (locus F D d).IsPrime
  minimal: (pairIdeal F D).IsMinimalPrime (locus F D d)
  graphHeight: (locus F D d).height = 2
  proper:U ∉ locus F D d
  graphSize:delta (chartSlices k hb hj) (locus F D d) 3 ≤ «Z» b j
  sectionPrimes: ∀ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    P.height = 3 ∧ d ∉ P ∧ (tri F D U).IsMinimalPrime P ∧
      cycleWeight (sectionIdeal F D d U) P = cycleWeight (tri F D U) P
  sectionSize: (∑ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    (cycleWeight (tri F D U) P:ℝ) * delta (chartSlices k hb hj) P 2) ≤ contactOrder87 * rCost b j


theorem graph_sizes {f a c u:Jets k 4}
    (hf:Prime f) (ht:0 < f.degreeOf 3) (hc:c ∉ Ideal.span {f})
    (hb:2 ≤ deg f) (hb' :deg f ≤ 78850800)
    (hg:graphEq a c ∈ five.box k (graphCap (deg f) (idx f)))
    (hu:¬ f ∣ u) (hd:deg u ≤ 32160) (hi:idx u ≤ 13920) :
    MixedSizes (up f) (graphEq a c) (up c) (up (u^3129)) hb (support_range ht).1 ∧
    Upper (chartSlices k hb (support_range ht).1) (graphSection f a c (u^3129))
      2 (contactOrder87 * rCost (deg f) (idx f)) := by
  obtain ⟨hj,hj'⟩:=support_range ht
  have hcut:u^3129 ∉ Ideal.span {f}:=fun hx =>
    hu (hf.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hx))
  have hjoint:=graph_triple_upper 21777840 78850800 hb hj hj' hb' hf hc hcut
    (five.mem_box.mpr (deg_five f).le) hg (fourth_box 3129 le_rfl hd hi)
  have heq : pol5Third (graphDirection (deg f) (idx f)) (firstCap (deg f) (idx f))
      (graphCap (deg f) (idx f)) cap = contactOrder87 * rCost (deg f) (idx f) := by
    unfold rCost
    rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> norm_num <;> ring
  refine ⟨?_, fun m hm => (hjoint m hm).trans_eq heq⟩
  let T:=graphSection f a c (u^3129)
  have hT: ∀ P ∈ T.minimalPrimesFinset,T.IsMinimalPrime P:=
    fun _ h => Ideal.mem_minimalPrimesFinset.mp h
  have hP:=fun P h => section_height a hf hc hcut (hT P h)
  refine ⟨graph_prime a hf hc,graph_minimal a hf hc,graph_height a hf hc,
    mt (graph_up a (u^3129) hf hc).mp hcut,(graph_pair hf hc hb hj hg).2.delta_le,hP,?_⟩
  refine le_trans (b:= ∑ P ∈ T.minimalPrimesFinset,(cycleWeight T P:ℝ) *
    delta (chartSlices k hb hj) P 2) ?_ ?_
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro P hp
    rw [← (hP P hp).2.2.2]

  · exact (prime_budget _ T _ hT hjoint).trans_eq heq

theorem marked_section {N n:ℕ} (hn:1 ≤ n) (hh:n ≤ 4*N)
    {f:Row 4} {u:Jets K 4} {S:Polynomial Geom}
    (hf:atJet f S = 0) (hs:atJet (slope f) S ≠ 0)
    (hu:u ∈ (Ideal.comap up (mark5 S)) ^ 4) :
    up (u^N) ∈ mark5 S ^ n ∧
    ∃ P ∈ (sectionIdeal (rowMap (liftRow f)) (rowMap (totalDeriv f))
      (rowMap (liftRow (slope f))) (up (u^N))).minimalPrimesFinset,P ≤ mark5 S:=by
  have h : up (u^N) ∈ mark5 S ^ n := by
    have e := Ideal.mem_map_of_mem up hu
    rw [Ideal.map_pow] at e
    have e' : up u ∈ mark5 S ^ 4 := Ideal.pow_right_mono
      (Ideal.map_le_iff_le_comap.mpr le_rfl) _ e
    rw [map_pow]
    have hp := Ideal.pow_mem_pow e' N
    rw [← pow_mul] at hp
    exact Ideal.pow_le_pow_right hh hp
  have hm (g:Row 5):rowMap g ∈ mark5 S ↔ atJet g S = 0:=
    (atJet_eq_zero_iff_evalGeneric5 g S).symm
  letI: (mark5 S).IsPrime:=RingHom.ker_isPrime _
  have hd:rowMap (liftRow (slope f)) ∉ mark5 S:=by
    rw [hm,atJet_liftRow]
    exact hs
  have he:tri (rowMap (liftRow f)) (rowMap (totalDeriv f)) (up (u^N)) ≤ mark5 S:=by
    simp only [tri,pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    refine ⟨⟨(hm _).mpr (by rw [atJet_liftRow,hf]),(hm _).mpr (totalDeriv_atJet_eq_zero hf)⟩,?_⟩
    have h' :up (u^N) ∈ mark5 S ^ 1:=Ideal.pow_le_pow_right hn h
    simpa only [pow_one] using h'
  obtain ⟨P,hP,hsub⟩:=Ideal.exists_minimalPrimes_le (sat_le (inferInstance: (mark5 S).IsPrime) hd he)
  exact ⟨h,P,Ideal.mem_minimalPrimesFinset.mpr hP,hsub⟩



end
end Koala6979.Proof04.Dynamic
#print axioms Koala6979.Proof04.Dynamic.graph_sizes
#print axioms Koala6979.Proof04.Dynamic.marked_section
end Pack
