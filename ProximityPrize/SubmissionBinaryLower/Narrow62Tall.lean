import ProximityPrize.SubmissionBinaryLower.Narrow62Eight
import ProximityPrize.SubmissionBinaryLower.Narrow62LowSlope
import ProximityPrize.SubmissionBinaryLower.Narrow62Cubic
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private theorem drop62 (A B : F[X]) (hb:0<B.natDegree) :
    ∃ K:F[X], K.natDegree=0 ∧ (A-K*B).natDegree≤A.natDegree ∧ (A-K*B).natDegree≠B.natDegree ∧
       ((A-K*B)=A ∨ (A-K*B).natDegree<B.natDegree) := by
  by_cases eq:A.natDegree=B.natDegree
  · let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at hb;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,←eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree≤A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[←h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw [r,natDegree_zero] at h
      omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩

private theorem dropRight62 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree<B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 ∧ J.natDegree=0 ∧ (A-K*B-J*D).natDegree≤A.natDegree ∧
       (A-K*B-J*D).natDegree≠B.natDegree ∧ (A-K*B-J*D).natDegree≠D.natDegree := by
  obtain ⟨K,k,kl,kn,_⟩:=drop62 A B hb
  obtain ⟨J,j,jl,jn,t⟩:=drop62 (A-K*B) D hd
  refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩
  rcases t with t | t
  · rw[t];exact kn
  omega

theorem dropTwo62 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree≠B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 ∧ J.natDegree=0 ∧ (A-K*B-J*D).natDegree≤A.natDegree ∧
       (A-K*B-J*D).natDegree≠B.natDegree ∧ (A-K*B-J*D).natDegree≠D.natDegree := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact dropRight62 A B D hb hd lt
  obtain ⟨J,K,j,k,t,b,d⟩:=dropRight62 A D B hd hb gt
  refine ⟨K,J,k,j,?_⟩
  rw[sub_right_comm]
  exact ⟨t,d,b⟩

theorem constpow62 [IsAlgClosed F] {A:F[X]} (d:A.natDegree=0) : Power62 A := by
  rw [eq_C_of_natDegree_eq_zero d]
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq (A.coeff 0) (n:=256) (by decide)
  exact ⟨C q, by rw [←map_pow,e]⟩

private theorem low32 (η:BF64 →+* F) {e p K A B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (low:W.natDegree<e.natDegree):
    C (η coh62)+B=0 ∧ C (η cog62)+A≠0 ∧ e.natDegree<V.natDegree := by
  obtain ⟨U,R,rl,eq⟩:=decompose62 e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[←eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-A*linear η coT62-B*(linear η coV62+U-K)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,←eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+A*linear η coT62+(J+B*K)+U^2=0:=by
    unfold P at pz
    rw[eb] at pz ⊢
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
  have lowj:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_add_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  obtain ⟨n,t⟩:=lowSlope62 η A (J+B*K) a lowj U q
  refine ⟨hz,n,?_⟩
  have deg:0<(linear η coV62+U-K).natDegree:=by
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact t
  have pn:linear η coV62+U-K≠0:=by intro z;rw[z,natDegree_zero] at deg;omega
  have dm:=natDegree_mul en pn
  have ve:V=e*(linear η coV62+U-K)+R:=by
    rw[v,←eq];ring
  rw[ve,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega

private theorem sparse32 (η:BF64 →+* F) (A:F[X]) (ha:A.natDegree=0) :
    let P:=(linear η coV62)^2-A*linear η coT62
    P.natDegree≤32 ∨ 64≤P.natDegree:=by
  intro P
  by_cases h:P.natDegree≤32
  · exact Or.inl h
  right
  have nz:P≠0:=by intro eq;rw[eq,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have se:(linear η coV62)^2=linear η (B6444Field.sq coV62):=by
    unfold linear;rw[lsq]
  have s:Sparse P:=by
    intro n hn nn
    unfold P at nn
    rw[se,coeff_sub,eq_C_of_natDegree_eq_zero ha,coeff_C_mul] at nn
    by_cases x:(linear η (B6444Field.sq coV62)).coeff n=0
    · exact sparse_linear η coT62 n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact sparse_linear _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  rcases le_or_gt j 5 with l|l
  · have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6≤j by omega)
  omega

private theorem bound32 (η:BF64 →+* F) {e p K A B J:F[X]}
    (en:e≠0) (gap:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree≤e.natDegree):
    W.natDegree≤2*e.natDegree+32:=by
  let P:=(linear η coV62)^2-A*linear η coT62
  let R:=e^2*linear η coW62+(V+K*e)^2-C (η coh62)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η coV62*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have dw:(linear η coW62).natDegree≤16:=linear_degree_le η coW62 4 (by decide)
  have de:=natDegree_pow e 2
  have d1:(K*e).natDegree≤e.natDegree:=natDegree_mul_le.trans (by omega)
  have d2:(V+K*e).natDegree≤e.natDegree:=(natDegree_add_le _ _).trans (max_le q d1)
  have dr:R.natDegree≤2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    · rw[natDegree_pow];omega
    · exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    · exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases sparse32 η A a with x|x
  · change P.natDegree≤32 at x
    rw[id]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) dr)
  change 64≤P.natDegree at x
  have pn:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have d3:=natDegree_mul pn (pow_ne_zero 2 en)
  rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega

theorem thirtytwo62 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 55) (gap:p.natDegree=e.natDegree+32) :
    NarrowShift62.Independent e (e*linear η high6+p) (linear η low6) ∨
      (12288≤256*p.natDegree ∧ NarrowShift62.Independent31 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=coordExplicit62 η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=linear_degree η low6 7 (by decide) (by decide +kernel)
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=drop62 (e*V₀+p) e he
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree≤e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree≤2*e.natDegree+64:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=drop62 W₁ (T*e^2) (by omega)
  have dw1:(W₁-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=dropTwo62 (W₁-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W W₁ at wz;linear_combination wz⟩
    have uni:=cop.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η coV62+p-K*e:=by rw[←eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2:=by
    rw[←eW,←eh,←eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':Power62 (h+B):=mix256add ph (constpow62 dB)
  have pg':Power62 (g+A):=mix256add pg (constpow62 dA)
  have pc':Power62 (c+K):=mix256add pc (constpow62 dK)
  have pu':Power62 (u+J+h*K):=mix256add (mix256add pu (constpow62 dJ)) (mix256mul ph (constpow62 dK))
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree≤e.natDegree
      · have:=bound32 η en gap dK dA dB dJ V W pv pw nw q;omega
      omega
    exact peakOuter62 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      an bn da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
  right
  obtain ⟨hz,gn,q⟩:=low32 η he cop dK dA dB dJ V W pv pw (by omega)
  rw[←eh] at hz
  rw[←eg] at gn
  have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
  refine ⟨by omega,?_⟩
  exact indep31 (v:=V.natDegree-e.natDegree) en dl dt (V:=V) (W:=W) (by omega)
    (by omega) (by omega) (by omega) bn D da db dd dg' dh' dj pa pb pj pk pc' pd pg' ph' pu' ll rv rw0

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62

