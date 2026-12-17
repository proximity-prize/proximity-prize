import ProximityPrize.SubmissionLower.Proof04Ranks

/-!
The comparison row uses two disjoint monomials and a binomial.
Use powers divisible by three to make the graph index exact.
The two terms in the third slot have equal index and differ only in
the exponent of jet zero. This permits an elementary triangularity
argument even when the total and index slacks cannot both be avoided.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial Finset

abbrev E:=Fin 5 →₀ ℕ
variable {k:Type*} [Field k]

def total (e:E):=e 0 + e 1 + e 2 + e 3 + e 4
def index (e:E):=e 1 + 2*e 2 + 3*e 3 + 4*e 4

theorem mem_five {a:Caps 3} {e:E}:e ∈ five.lattice a ↔
    total e ≤ a 0 ∧ index e ≤ a 1 ∧ e 4 ≤ a 2:=by
  have h₀:e.weight (five.wt 0) = total e:=by
    simp [five,total,Finsupp.weight_eq_sum,Fin.sum_univ_five]
  have h₁:e.weight (five.wt 1) = index e:=by
    norm_num [five,index,Finsupp.weight_eq_sum,Fin.sum_univ_five,mul_comm]
  have h₂:e.weight (five.wt 2) = e 4:=by
    norm_num [five,Finsupp.weight_eq_sum,Fin.sum_univ_five,Pi.single_apply]
  change (∀ i,e.weight (five.wt i) ≤ a i) ↔ _
  rw [← h₀,← h₁,← h₂]
  refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
  rintro ⟨h₀',h₁',h₂'⟩ i
  fin_cases i <;> assumption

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
private def lo (P D:ℕ):Caps 3:= ![P+D,2*P,0]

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
private theorem arbitrary_comparison (k:Type*) [Field k] (power extra:ℕ) (pos:0 < extra) {b j:ℕ}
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

theorem graph_comparison [c:ContactRegime87] (k:Type*) [Field k] {b j:ℕ}
    (hb:2 ≤ b) (hj:3 ≤ j) (hjb:j ≤ 3*b) (hb' :b ≤ 150917771)
    (l q:ℕ) (hl:b < l) (hq:0 < q) :
    Comparison five k ((3*q*l) • graphDirection b j)
      ((3*q) • graphCap b j) ((3*q) • firstCap b j) ((3*q) • lowerCap):=by
  let P := capIndex97 c.tier/2
  let D := capTotal97 c.tier-P
  obtain ⟨le,even,gap,_⟩:=tier_bounds99 c.tier
  have he:lowerCap = lo P D:=by
    funext a
    fin_cases a
    · change capTotal97 c.tier=P+D
      unfold D P
      omega
    · exact even.symm
    · rfl
  rw [he]
  exact arbitrary_comparison k P D (by unfold D P;omega) hb hj hjb (hb'.trans gap) l q hl hq

end
end Koala6979.Proof04
