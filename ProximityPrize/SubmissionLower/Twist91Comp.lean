import ProximityPrize.SubmissionLower.CutAxis97
import ProximityPrize.SubmissionLower.Twist91Space

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04

noncomputable section
open Part23 MvPolynomial Finset
namespace Twisted
variable {k:Type*} [Field k]

def Clean (F:Jets k 5) (t:Caps 3) : Prop := ∀e∈F.support,e 4=t 2
def Witness (k:Type*) [Field k] (D:Caps 2) (n:ℕ) (t a b c:Caps 3) : Prop :=
  ∃ F G U:Jets k 5,F≠0 ∧ G≠0 ∧ U≠0 ∧ (gauge D).degrees F=face D 0 a ∧
    G∈five.box k b ∧ U∈five.box k c ∧ RegularMod (Ideal.span {F}) G ∧
    (gauge D).ThirdRegular F G U (face D n t) (face D 0 a) (face D 0 b) (face D 0 c) ∧
    Clean F a ∧ Clean G b ∧ Clean U c
namespace Compare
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

private theorem mono_part {D:Caps 2} {e d:E} {a:Caps 5} (h:d ∈ (gauge D).lattice a) (r:k) :
    monomial (e+d) r ∈ ((gauge D).box k a).map (LinearMap.mulLeft k (mono k e)):=by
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

private theorem graph_deg (S:Caps 2) (g h n:ℕ) :
    (gauge S).degrees (mono k (graph g h n)) = face S 0 (gr g h n):=by
  funext i
  rw [Weights.degrees,mono,weightedTotalDegree_monomial _ _ _ one_ne_zero]
  fin_cases i <;> norm_num [gauge,slope,face,graph,gr,Finsupp.weight_eq_sum,Fin.sum_univ_five,
    Pi.single_apply,mul_comm] <;> ring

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


private def pen (N n h q:ℕ):ℕ:=2*q+N-2*(h+n)

private def Hit (S:Caps 2) (N g h n w:ℕ) (t:Caps 3) (e:E):Prop:=
  (g ≤ e 0 ∧ h ≤ e 3 ∧ n ≤ e 4) ∨
    (w ≤ e 1 ∧ total e + pen N n (t 2) (e 4)*S 0 ≤ t 0 + (g+h+n) + w ∧
      index e + pen N n (t 2) (e 4)*S 1 ≤ t 1 + (3*h+4*n) + w)

private theorem hit_of_rel {S:Caps 2} {N g h n w B J:ℕ} {t:Caps 3} {x:Jets k 5} (hn:N≤t 2)
    (hx:x ∈ (gauge S).relations (mono k (graph g h n)) (mono k (first w)) (face S N t)
      (face S 0 (gr g h n)) (face S 0 (fi B J))) {e:E} (he:e ∈ x.support):
    Hit S N g h n w t e:=by
  obtain ⟨_,⟨p,_,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
  rcases mem_union.mp (support_add he) with hp | hm
  · obtain ⟨d,_,rfl⟩:=shift_mem (p:=p) (e:=graph g h n) hp
    left
    simp [graph]
  · obtain ⟨d,hd,rfl⟩:=shift_mem (p:=q) (e:=first w) hm
    rw [←face_add _ _ _ _ hn] at hq
    have ht:=(mem_gauge (t:=t+gr g h n) (hn.trans (Nat.le_add_right _ _))).mp ((mem_restrictSupport_iff k).mp hq hd)
    right
    simp [total,index,gr,first,pen,debt] at ht ⊢
    <;> omega

private theorem hit_term {S:Caps 2} {N g h n w B J:ℕ} {t:Caps 3} {e:E}
    (hn:N≤t 2)
    (he:e ∈ (gauge S).lattice (face S N t + face S 0 (gr g h n) + face S 0 (fi B J)))
    (hh:Hit S N g h n w t e) (r:k) :
    monomial e r ∈ (gauge S).relations (mono k (graph g h n)) (mono k (first w))
      (face S N t) (face S 0 (gr g h n)) (face S 0 (fi B J)):=by
  have et₀:Matrix.vecHead t = t 0:=rfl
  have et₁:Matrix.vecHead (Matrix.vecTail t) = t 1:=rfl
  have et₂:Matrix.vecHead (Matrix.vecTail (Matrix.vecTail t)) = t 2:=rfl
  rw [←face_add _ _ _ _ hn,←face_add _ _ _ _ (by simp [et₀,et₁,et₂,gr];omega),
    mem_gauge (by simp [et₀,et₁,et₂,gr,fi];omega)] at he
  rcases hh with h₁ | h₁
  · have le:graph g h n ≤ e:=by
      intro i
      fin_cases i <;> simp [et₀,et₁,et₂,graph] <;> omega
    have hm:e - graph g h n ∈ (gauge S).lattice (face S N t+face S 0 (fi B J)):=by
      rw [←face_add _ _ _ _ hn,mem_gauge (by simp [et₂,fi];omega)]
      have hp : 2*(e 4-n)+N-2*t 2=2*e 4+N-2*(t 2+n):=by omega
      simp [et₀,et₁,et₂,gr,fi,total,index,graph,Finsupp.tsub_apply,debt,hp] at he ⊢
      <;> omega
    have h:=mono_part (e:=graph g h n) hm r
    rw [add_tsub_cancel_of_le le] at h
    exact Submodule.mem_sup_left h

  · have le:first w ≤ e:=by
      intro i
      fin_cases i <;> simp [first] <;> omega
    have hm:e - first w ∈ (gauge S).lattice (face S N t+face S 0 (gr g h n)):=by
      rw [←face_add _ _ _ _ hn,mem_gauge (by simp [et₀,et₁,et₂,gr];omega)]
      simp [et₀,et₁,et₂,gr,fi,total,index,first,Finsupp.tsub_apply,debt,pen] at he h₁ ⊢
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

private theorem hit_shift {S:Caps 2} {N g h n w P D:ℕ} {t:Caps 3} {e:E}
    (he:Hit S N g h n w t e) :
    Hit S N g h n w (t+lo P D) (low P D + e):=by
  simp [Hit,lo,low,total,index] at he ⊢
  <;> omega


private theorem third {δd:Caps 2} {N g h n w B J P D:ℕ} {t:Caps 3}
    (hn:N≤t 2) (hd:0 < D) (hw:B ≤ w+D)
    (gap:∀ i≤t 2+n, t 1 + (3*h+4*n) + J + g + pen N n (t 2) i * δd 0 ≤
      t 0 + (g+h+n) + w + 3*i + pen N n (t 2) i * δd 1) :
    (gauge δd).ThirdRegular (mono k (graph g h n)) (mono k (first w))
      (mono k (low P 0) + mono k (low P D)) (face δd N t)
      (face δd 0 (gr g h n)) (face δd 0 (fi B J)) (face δd 0 (lo P D)):=by
  classical
  have et₀:Matrix.vecHead t = t 0:=rfl
  have et₁:Matrix.vecHead (Matrix.vecTail t) = t 1:=rfl
  have et₂:Matrix.vecHead (Matrix.vecTail (Matrix.vecTail t)) = t 2:=rfl

  intro x hx hmul
  rw [←face_add _ _ _ _ hn] at hmul
  have hn' : N ≤ (t+lo P D) 2 := hn.trans (Nat.le_add_right _ _)
  have box (e:E) (he:e ∈ x.support):= (mem_restrictSupport_iff k).mp hx he
  have heights (e:E) (he:e∈x.support):=
    show total e + pen N n (t 2) (e 4)*δd 0 ≤ t 0+(g+h+n)+B ∧
      index e + pen N n (t 2) (e 4)*δd 1≤t 1+(3*h+4*n)+J ∧ e 4≤ t 2+n from by
      have hh:=box e he
      rw [←face_add _ _ _ _ hn,←face_add _ _ _ _ (by simp [et₀,et₁,et₂,gr];omega),
        mem_gauge (by simp [et₀,et₁,et₂,gr,fi];omega)] at hh
      simpa [et₀,et₁,et₂,gr,fi,pen,debt] using hh

  apply supported
  intro u hu
  apply hit_term hn (box u hu)
  by_contra bad
  let S:=x.support.filter fun e => ¬ Hit δd N g h n w t e
  have hS:S.Nonempty:= ⟨u,mem_filter.mpr ⟨hu,bad⟩⟩
  obtain ⟨e,he,hmin⟩:=S.exists_min_image (fun m => m 0) hS
  obtain ⟨he',hne⟩:=mem_filter.mp he
  have ht:=heights e he'
  have hp:Hit δd N g h n w (t+lo P D) (low P 0+e):=by
    by_contra hh
    obtain ⟨d,hx',heq⟩:=collision he' (p:=low P 0) (q:=low P D)
      (fun hm => hh (hit_of_rel hn' hmul hm))
    have hd' :Hit δd N g h n w t d:=by
      by_contra h'
      have hle:e 0 ≤ d 0:=hmin d (mem_filter.mpr ⟨hx',h'⟩)
      have h0:=congrArg (fun m:E => m 0) heq
      simp [low] at h0
      omega
    have moved:=hit_shift (P:=P) (D:=D) hd'
    rw [heq] at moved
    exact hh moved
  have big:t 0 + (g+h+n) + w < total e + pen N n (t 2) (e 4)*δd 0:=by
    simp [Hit,lo,low,total,index,et₀,et₁,et₂] at hp hne ⊢
    <;> omega
  have high:g ≤ e 0:=by
    have bound:=gap (e 4) ht.2.2
    simp only [total,index] at ht big
    omega
  have hq: ¬ Hit δd N g h n w (t+lo P D) (low P D+e):=by
    simp [Hit,lo,low,total,index,et₀,et₁,et₂] at hne big ⊢
    <;> omega
  obtain ⟨d,hd',heq⟩:=collision he' (p:=low P D) (q:=low P 0)
    (fun hm => hq (hit_of_rel hn' hmul (by rwa [add_comm (mono k (low P 0))])))
  have ht' :=heights d hd'
  have hi:=congrArg (fun m:E=>m 4) heq
  simp [low] at hi
  have hh:=congrArg total heq
  simp [gr,fi,total,low,et₀,et₁,et₂] at ht' big hh
  rw [hi] at ht'
  omega

private theorem compare (k:Type*) [Field k] {δd:Caps 2} {N g h n w B J P D:ℕ} {t:Caps 3}
    (hn:N≤t 2) (hb:w≤B) (hj:w≤J) (hd:0 < D) (hw:B ≤ w+D)
    (gap:∀ i≤t 2+n, t 1 + (3*h+4*n) + J + g + pen N n (t 2) i * δd 0 ≤
      t 0 + (g+h+n) + w + 3*i + pen N n (t 2) i * δd 1) :
    Witness k δd N t (gr g h n) (fi B J) (lo P D):=by
  refine ⟨mono k (graph g h n),mono k (first w),mono k (low P 0) + mono k (low P D),
    mono_ne (graph g h n),mono_ne (first w),low_ne P D hd,
    graph_deg δd g h n,first_box hb hj,low_box P D,coprime g h n w,
    third hn hd hw gap,?_,?_,?_⟩
  · intro e he
    simpa [mono,graph,gr] using congrArg (fun m:E=>m 4)
      (show e = graph g h n from by symm; simpa [mono] using he)
  · intro e he
    simpa [mono,first,fi] using congrArg (fun m:E=>m 4)
      (show e = first w from by symm; simpa [mono] using he)
  · intro e he
    rcases mem_union.mp (support_add he) with h|h
    · rw [show e=low P 0 from by symm; simpa [mono] using h];simp [low,lo]
    · rw [show e=low P D from by symm; simpa [mono] using h];simp [low,lo]

end Compare

def boost (b j N:ℕ):Caps 3 := ![N*(b-1)+6*b,N*(j-2),N]

namespace Compare

variable [regime97:ContactRegime87]
theorem graph_witness (k:Type*) [Field k] {b j:ℕ} (hj:7≤j) (hjb:(j≤b ∨ (b=11 ∧ j=12)))
    (hb':b≤149208355) (N:ℕ) :
    Witness k (step b j) N (boost b j N) (6 • graphCap b j)
      (6 • firstCap b j) (6 • twistCap97) := by
  let g:=6*b-2*j
  let h:=2*j-6
  have gB : g+h+6=6*b:=by unfold g h;omega
  have gJ : 3*h+4*6=6*j+6:=by unfold h;omega
  have hG:6 • graphCap b j=gr g h 6:=by
    funext i
    fin_cases i <;> change 6 * _ = _ <;> simp [graphCap,gr,g,h] <;> omega
  have hF:6 • firstCap b j=fi (6*b) (6*j):=by
    funext i
    fin_cases i <;> change 6 * _ = _ <;> simp [firstCap,fi]
  let P := 3 * capIndex97 regime97.tier
  let D := 6 * capTotal97 regime97.tier - P
  obtain ⟨le,even,gap,_⟩:=tier_bounds99 regime97.tier
  have hU:6 • twistCap97=lo P D:=by
    funext a
    fin_cases a
    · change 6 * capTotal97 regime97.tier=P+D
      unfold D P
      omega
    · change 6 * capIndex97 regime97.tier=2*P
      unfold P
      omega
    · rfl
  rw [hG,hF,hU]
  apply compare k (w:=min (6*b) (6*j)) le_rfl (by omega) (by omega)
    (by unfold D P; omega) (by unfold D P; omega)
  intro i hi
  change i≤N+6 at hi
  let e:=pen N 6 N i
  have he:e≤N:=by unfold e pen;omega
  have he':e ≤ i:=by unfold e pen;omega
  have hx:=Nat.mul_le_mul_right (b+1-j) he
  have B : e*(b-2)=e*(j-6)+e*(b+1-j)+3*e:=by
    rw [show b-2=(j-6)+(b+1-j)+3 by omega]
    ring
  have J : N*(b-1)=N*(j-2)+N*(b+1-j):=by
    rw [show b-1=(j-2)+(b+1-j) by omega,Nat.mul_add]
  change N*(j-2)+(3*h+4*6)+6*j+g+e*(b-2)≤
    N*(b-1)+6*b+(g+h+6)+min (6*b) (6*j)+3*i+e*(j-6)
  have he'' : g≤6*b-2*j:=le_rfl
  omega













end Compare

end Twisted

end
end Koala6979.Proof04

