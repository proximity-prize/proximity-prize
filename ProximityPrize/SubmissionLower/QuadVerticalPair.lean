import ProximityPrize.SubmissionLower.QuadLift
import ProximityPrize.SubmissionLower.QuadTangent
set_option Elab.async false

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace Aster71.Plane.Quad
section
set_option Elab.async false
open MvPolynomial
open scoped Classical
variable{E:Type} [Field E][CharP E 2130706433]
private theorem small_cast_ne_zero{m:ℕ}(hm:0< m)(hn:m<2130706433):(m:E)≠0:=by
 intro h
 exact(Nat.not_le.mpr hn) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff E 2130706433 m).mp h))

private theorem extract_power(R:A E)(hR:R≠0)(hr:0<R.degreeOf 1)
  (F:A E)(hF:F≠0):∃n:ℕ, ∃S:A E,F=R^n*S∧ ¬R∣S:=by
 by_cases he:R∣F
 · obtain⟨G,hG⟩:=he
   have hG₀:G≠0:=fun hz=>hF (by simp[hG,hz])
   obtain⟨n,S,hS,hn⟩:=extract_power R hR hr G hG₀
   exact⟨n+1,S,by rw[hG,hS,pow_succ' R n,mul_assoc],hn⟩
 · exact⟨0,F,by simp,he⟩
termination_by F.degreeOf 1
decreasing_by
 rw[hG,degreeOf_mul_eq hR hG₀]
 omega

private theorem derivative_not_dvd(R:A E)(hr:0<R.degreeOf 1)
  (hp:R.degreeOf 1<2130706433):¬R∣pderiv 1 R:=by
 have hR:R≠0:=by rintro rfl;simp at hr
 have hlt:(pderiv 1 R).degreeOf 1<R.degreeOf 1:=(degreeOf_lt_iff hr).2 <| by
  intro m hm
  have hc:=mem_support_iff.mp hm
  rw[coeff_pderiv] at hc
  have hs:m+Finsupp.single 1 1∈R.support:=mem_support_iff.mpr <| fun z=>hc (by simp[z])
  have hd:=monomial_le_degreeOf 1 hs
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hd
  omega
 have hD:pderiv 1 R≠0:=by
  obtain⟨m,hm,he⟩:=Finset.exists_mem_eq_sup R.support (support_nonempty.mpr hR) (fun m=>m 1)
  rw[←degreeOf_eq_sup] at he
  let x:Fin 3 →₀ ℕ:=m-Finsupp.single 1 1
  have hx:x+Finsupp.single 1 1=m:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hx₁:x 1+1=m 1:=by
   simpa only[Finsupp.add_apply,Finsupp.single_eq_same] using congrArg (fun t:Fin 3 →₀ ℕ=>t 1) hx
  have hn:(m 1:E)≠0:=small_cast_ne_zero (by omega) (by omega)
  intro hz
  have hc:(pderiv 1 R).coeff x≠0:=by
   rw[coeff_pderiv,hx,←Nat.cast_one,←Nat.cast_add,hx₁]
   exact mul_ne_zero (mem_support_iff.mp hm) hn
  exact hc (by simp[hz])
 rintro ⟨S,h⟩
 have hS:S≠0:=fun hz=>hD (by simp[h,hz])
 rw[h,degreeOf_mul_eq hR hS] at hlt
 omega

private theorem exists_vertical_factor(Q:A E)(hQ:0<Q.degreeOf 1):
  ∃R:A E,Prime R∧R∣Q∧0<R.degreeOf 1:=by
 induction Q using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hQ
 | unit U hU=>
  obtain⟨a,_,rfl⟩:=isUnit_iff_eq_C_of_isReduced.mp hU
  simp at hQ
 | mul G R hG hR ih=>
  by_cases hd:0<R.degreeOf 1
  · exact⟨R,hR.prime,dvd_mul_right _ _,hd⟩
  rw[degreeOf_mul_eq hR.ne_zero hG] at hQ
  obtain⟨T,hT,hTG,hTd⟩:=ih (by omega)
  exact⟨T,hT,dvd_mul_of_dvd_right hTG _,hTd⟩

private theorem divisor_degree_le{F G:A E}(hG:G≠0)(h:F∣G)(i:Fin 3):
  F.degreeOf i≤G.degreeOf i:=by
 obtain⟨T,rfl⟩:=h
 have hf:F≠0:=fun h=>hG (by simp[h])
 have ht:T≠0:=fun h=>hG (by simp[h])
 rw[degreeOf_mul_eq hf ht]
 omega

theorem vertical_lead{P Q e u v:A E}(D:Derivation ℤ (A E) (A E))
  (hq:Q≠0)(hv:Q.degreeOf 1<2130706433)(hpq:IsRelPrime P Q)
  (he:let J:=Q^2*D P+P*Q*pderiv 1 P-P*Q*D Q-P^2*pderiv 1 Q
   e*J^2+Q*J*u+Q^3*v=0)
  (he0:e≠0)(he1:degreeOf 1 e≤1)(hQpos:0<degreeOf 1 Q)
  {b:A E}(hu:Q∣u-b*P^2)(hbd:degreeOf 1 b=0):
  ∃m:ℕ,0< m∧m≤degreeOf 1 Q∧b=(m:A E)*pderiv 1 e∧b≠0:=by
 obtain⟨R,hr,hd,hy⟩:=exists_vertical_factor Q hQpos
 have hRe:=vertical_factor D hq hv hpq he hr hd hy
 have hp:¬R∣P:=fun h=>hr.not_unit (hpq h hd)
 obtain⟨S₁,hS₁⟩:=hd
 have hS₁₀:S₁≠0:=fun hz=>hq (by simp[hS₁,hz])
 obtain⟨n,S,hS,hSn⟩:=extract_power R hr.ne_zero hy S₁ hS₁₀
 have hQ:Q=R^(n+1)*S:=by rw[hS₁,hS,pow_succ' R n,mul_assoc]
 have hS₀:S≠0:=fun hz=>hq (by simp[hQ,hz])
 have hdeg:Q.degreeOf 1=(n+1)*R.degreeOf 1+S.degreeOf 1:=by
  rw[hQ,degreeOf_mul_eq (pow_ne_zero _ hr.ne_zero) hS₀,degreeOf_pow_eq _ _ _ hr.ne_zero]
 have hRle:R.degreeOf 1≤(n+1)*R.degreeOf 1:=by rw[Nat.add_mul,one_mul];omega
 have hnle:n+1≤(n+1)*R.degreeOf 1:=calc
  n+1=(n+1)*1:=(Nat.mul_one _).symm
  _≤(n+1)*R.degreeOf 1:=Nat.mul_le_mul_left _ hy
 have hm:((n+1:ℕ):E)≠0:=small_cast_ne_zero (by omega) (by omega)
 have hmu:IsUnit ((n+1:ℕ):A E):=by rw[←C_eq_natCast];exact hm.isUnit.map C
 have hdR:¬R∣pderiv 1 R:=derivative_not_dvd R hy (by omega)
 let J:=Q^2*D P+P*Q*pderiv 1 P-P*Q*D Q-P^2*pderiv 1 Q
 change e*J^2+Q*J*u+Q^3*v=0 at he
 let T:=R^(n+1)*S^2*D P+P*S*pderiv 1 P-P*S*D Q-P^2*pderiv 1 S
 let B:=P^2*((n+1:ℕ):A E)*pderiv 1 R*S
 let H:=R*T-B
 have hQ':pderiv 1 Q=((n+1:ℕ):A E)*R^n*pderiv 1 R*S+R^(n+1)*pderiv 1 S:=by
  rw[hQ,pderiv_mul,pderiv_pow,Nat.add_sub_cancel]
 have hJ:J=R^n*H:=by
  dsimp only[J,H,T,B]
  rw[hQ',hQ,pow_succ R n]
  ring
 have hB:¬R∣B:=by
  intro h
  change R∣P^2*((n+1:ℕ):A E)*pderiv 1 R*S at h
  rcases hr.dvd_mul.mp h with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact hp (hr.dvd_of_dvd_pow h)
      · exact hr.not_unit (isUnit_of_dvd_unit h hmu)
    · exact hdR h
  · exact hSn h
 have hH:¬R∣H:=by
  intro h
  have hg:=dvd_sub (dvd_mul_right R T) h
  change R∣R*T-(R*T-B) at hg
  exact hB (by simpa using hg)

 obtain⟨L,hL⟩:=hRe
 have hL₀:L≠0:=fun hz=>he0 (by simp[hL,hz])
 have hEde:degreeOf 1 (pderiv 1 e)<1:=by
  exact(degreeOf_lt_iff (by decide:0<1)).2 (by
   intro m hm
   have hc:=mem_support_iff.mp hm
   rw[coeff_pderiv] at hc
   have hs:m+Finsupp.single 1 1∈e.support:=mem_support_iff.mpr <| fun z=>hc (by simp[z])
   have hh:=monomial_le_degreeOf 1 hs
   simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hh
   omega)
 have hmain:H*(L*H+S*u)+R^(n+2)*S^3*v=0:=by
  apply mul_left_cancel₀ (pow_ne_zero (2*n+1) hr.ne_zero)
  rw[mul_zero, ←he,hL,hJ,hQ,pow_succ R n,pow_add R n 2,pow_succ R (2*n),
   two_mul,pow_add R n n]
  ring
 have hdiv:R∣L*H+S*u:=by
  have hit:R∣H*(L*H+S*u):=by
   rw[eq_neg_of_add_eq_zero_left hmain]
   exact(dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self R (by omega:n+2≠0)) _) _).neg_right
  exact(hr.dvd_mul.mp hit).resolve_left hH
 obtain⟨U,hU⟩:=dvd_trans (show R∣Q from ⟨S₁,hS₁⟩) hu
 have hcong:R∣S*P^2*(b-((n+1:ℕ):A E)*pderiv 1 e):=by
  obtain⟨a,ha⟩:=hdiv
  refine⟨a-L*T-S*U-S*P^2*((n+1:ℕ):A E)*pderiv 1 L,?_⟩
  rw[hL,pderiv_mul]
  dsimp only[H,B] at ha
  linear_combination ha-S*hU
 have hc:=(hr.dvd_mul.mp hcong).resolve_left
  (fun h=>hp (hr.dvd_of_dvd_pow ((hr.dvd_mul.mp h).resolve_left hSn)))
 have hdeg:degreeOf 1 (b-((n+1:ℕ):A E)*pderiv 1 e)≤0:=by
  apply(degreeOf_sub_le ..).trans
  apply max_le hbd.le
  apply(degreeOf_mul_le ..).trans
  rw[←C_eq_natCast,degreeOf_C,zero_add]
  omega
 have hb:b=((n+1:ℕ):A E)*pderiv 1 e:=by
  by_contra h
  exact(Nat.not_lt_of_ge ((divisor_degree_le (sub_ne_zero.mpr h) hc 1).trans hdeg)) hy
 refine⟨n+1,by omega,by omega,hb,?_⟩
 intro h
 apply hB
 have hh:R∣S*P^2*b:=by rw[h,mul_zero];exact dvd_zero _
 have hB':R∣R*(L*T+S*U)-L*B:=
  (show R*(L*T+S*U)-L*B=L*H+S*u-S*P^2*b by
   dsimp only[H]
   linear_combination -S*hU) ▸ dvd_sub hdiv hh
 have hLB:=dvd_sub (dvd_mul_right R (L*T+S*U)) hB'
 simp only[sub_sub_cancel] at hLB
 exact(hr.dvd_mul.mp hLB).resolve_left (by
  intro hRL
  have hx:=divisor_degree_le hL₀ hRL 1
  have ht:=he1
  rw[hL,degreeOf_mul_eq hr.ne_zero hL₀] at ht
  omega)

end
section
open MvPolynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
variable{f:Polynomial Φ}{G:B E}
local notation "ι" => algebraMap E Φ
local notation "pc" => Polynomial.C
def mixed223(H:MvPolynomial (Fin 4) E):A E:=
 let p:=(lastEquiv H).coeff 1
 ∑m∈p.support,if m 2=2 then C (p.coeff m)*(X 0)^m 0 else 0

theorem mixed_flat(H:MvPolynomial (Fin 4) E):degreeOf 1 (mixed223 H)=0:=by
 apply Nat.eq_zero_of_le_zero
 unfold mixed223
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=> ?_)
 split
 · exact(degreeOf_C_mul_le ..).trans (degreeOf_X_pow_of_ne _ (by decide:(1:Fin 3)≠0)).le
 simp

theorem weight_one{H:MvPolynomial (Fin 4) E}{b:ℕ}(hb:RawBounds b 7 7 H)
  {m:Fin 3 →₀ ℕ}(hm:m∈((lastEquiv H).coeff 1).support):
  m 1+2*m 2≤4:=by
 have hmem:exponent m 1∈H.support:=by
  simpa only[mem_support_iff,coeff_lastEquiv] using hm
 have h:=(hb _ hmem).2.1
 simp only[Finsupp.weight_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_zero,smul_eq_mul] at h
 change exponent m 1 0*0+(exponent m 1 1*1+(exponent m 1 2*2 +
  (exponent m 1 3*3+0)))≤7 at h
 rw[show exponent m 1 (1:Fin 4)=m 1 from exponent_lower m 1 1,
   show exponent m 1 (2:Fin 4)=m 2 from exponent_lower m 1 2,exponent_last] at h
 omega

theorem mixed_congruence(P Q:A E){H:MvPolynomial (Fin 4) E}{b:ℕ}
  (hb:RawBounds b 7 7 H):
  let p:=(lastEquiv H).coeff 1
  Q∣(∑m∈p.support,pushed 2 P Q m (p.coeff m))-mixed223 H*P^2:=by
 dsimp only[mixed223]
 rw[Finset.sum_mul,←Finset.sum_sub_distrib]
 refine Finset.dvd_sum ?_
 intro m hm
 have h:=weight_one hb hm
 split
 next he=>
  simp[pushed,he,show m 1=0 by omega]
 next hne=>
  rw[zero_mul,sub_zero]
  exact dvd_mul_of_dvd_right (dvd_pow_self Q (by omega:2-m 2≠0)) _

private theorem raw_explicit(H:MvPolynomial (Fin 4) E){b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H):
  let e:=(lastEquiv H).coeff 2
  let u:=(lastEquiv H).coeff 1
  let v:=(lastEquiv H).coeff 0
  e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
   degreeOf 2 u≤2∧degreeOf 2 v≤3 ∧
   frontMap φ e*φ (X 3)^2+frontMap φ u*φ (X 3)+frontMap φ v=0:=by
 have hd:=(lastEquiv_natDegree H).trans h₂
 have he:(lastEquiv H).coeff 2≠0:=by
  rw[←hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr fun ht=>by simp[ht] at hd
 have hdeg (i:ℕ) (hi:i≤2):
   degreeOf 1 ((lastEquiv H).coeff i)+3*i≤7 ∧
   2*degreeOf 2 ((lastEquiv H).coeff i)+3*i≤7:=by
  by_cases hzero:(lastEquiv H).coeff i=0
  · simp[hzero];omega
  exact(lifted_coeff_bounds hb i hzero).2
 have he':=hdeg 2 (by decide)
 have hu:=hdeg 1 (by decide)
 have hv:=hdeg 0 (by decide)
 refine⟨he,by omega,by omega,by omega,by omega,?_⟩
 rw[←lift_read φ,Polynomial.eval₂_eq_sum_range' _ (n:=3) (by omega)] at hφ
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
  finalJet] at hφ
 linear_combination hφ


def VerticalSource(Q e:A E):Prop:=
 e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
  ∀R:A E,Prime R→R∣Q→0<degreeOf 1 R→R∣e

theorem vertical_pair[CharP E 2130706433]
  {F:Subfield Φ}(hbase:∀c:E,ι c∈F)
  (hy:φ (X 0)∈F)(h₁:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬ ∀i,IsAlgebraic F (f.coeff i))
  {H:MvPolynomial (Fin 4) E}{b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H)
  (D:Derivation ℤ (A E) (A E))
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))
  (hc:∀a,T (back φ (C a))=back φ (D (C a)))
  (hv:∀i,T (back φ (X i)) =
   back φ (D (X i))+pc (φ (X 2))*back φ (pderiv 1 (X i)))
  (hw:T (pc (φ (X 2)))=pc (φ (X 3)))(hf:T f=0)
  (hd:level (some 2) G=1)(hs:f∣G.map (frontMap φ))
  (hg:Irreducible G)(hp:0<degreeOf 1 (headQ G))
  (h30:degreeOf 1 (headQ G)≤30):
  ∃m:ℕ,0< m∧m≤30 ∧
   mixed223 H=(m:A E)*pderiv 1 ((lastEquiv H).coeff 2)∧mixed223 H≠0 ∧
    VerticalSource (headQ G) ((lastEquiv H).coeff 2):=by
 obtain⟨he,ha,hc',hu,hv',heq⟩:=raw_explicit H hφ h₂ hb
 let e:=(lastEquiv H).coeff 2
 let p:=(lastEquiv H).coeff 1
 let u:= ∑m∈p.support,pushed 2 (headP G) (headQ G) m (p.coeff m)
 have hu':let α:=(AdjoinRoot.mk f).comp (back φ)
       α u=α (headQ G)^2*AdjoinRoot.mk f (pc (frontMap φ p)):=by
  dsimp only[u]
  rw[map_sum]
  conv_rhs=>rw[p.as_sum]
  rw[map_sum,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm=>
   back_monomial hd hs ((le_degreeOf_of_mem_support 2 hm).trans hu) _
 obtain⟨v,hv''⟩:=back_reduce hd hs hv'
 suffices h:e*tip D (headP G) (headQ G)^2 +
    headQ G*tip D (headP G) (headQ G)*u+(headQ G)^3*v=0 by
  obtain⟨m,hm,hml,hmE,hB⟩:=
   vertical_lead D (headQ_ne hd) (h30.trans_lt (by decide)) (head_coprime hg hd)
    h he ha hp (mixed_congruence (headP G) (headQ G) hb) (mixed_flat H)
  exact⟨m,hm,hml.trans h30,hmE,hB,he,ha,hc',
   fun _=>vertical_factor D (headQ_ne hd) (h30.trans_lt (by decide)) (head_coprime hg hd) h⟩
 let α:=(AdjoinRoot.mk f).comp (back φ)
 let θ:=(AdjoinRoot.mk f).comp (Polynomial.C:Φ →+* Polynomial Φ)
 have ht':=tip_formula D T hc hv hw hf hd hs
 apply back_faithful hbase hy h₁ hinj hm ht
 change α _=0
 have he':α e=θ (frontMap φ e):=by simp only[e,α,θ,RingHom.comp_apply,back_plain hc']
 have htop:=congrArg θ heq
 simp only[map_add,map_mul,map_pow,map_zero] at htop
 dsimp only at hu'
 rw[map_add,map_add,map_mul,map_pow,map_mul,map_mul,map_mul,map_pow,hu',hv'',ht',he']
 change θ _*(α _^3*θ _)^2+α _*(α _^3*θ _)*(α _^2*θ _) +
  α _^3*(α _^3*θ _)=0
 linear_combination (α (headQ G))^6*htop

end
end Aster71.Plane.Quad
end
