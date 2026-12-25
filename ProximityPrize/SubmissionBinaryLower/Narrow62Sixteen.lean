import ProximityPrize.SubmissionBinaryLower.Narrow62Tall
import ProximityPrize.SubmissionBinaryLower.Narrow62SixSlope
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section


private theorem low16 (η:BF64 →+* F) {e p B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2) :
    e.natDegree≤W.natDegree := by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=decompose62 e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[←eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-B*(linear η coV62+U)-J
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
  have q:linear η coW62+C (η coh62)*linear η coV62+0*linear η coT62+J+U^2=0:=by
    unfold P at pz
    rw[eb] at pz
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])

  have ds : (U^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de := congrArg derivative q
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  apply slope62 η 0 natDegree_zero _ de
  rw [add_zero,←map_mul,←map_mul,←map_sub,←map_sub]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw [CharTwo.sub_eq_add];decide +kernel))

theorem sixteen62 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (_hi:max e.natDegree p.natDegree ≤ 55) (gap:p.natDegree=e.natDegree+16) :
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

  let V:=e*V₀+p
  have nz : V₀≠0 := by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv : V.natDegree=e.natDegree+32 := by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree≤2*e.natDegree+32:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))

  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=dropTwo62 W₁ (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-B*(V*e)-J*e^2
  have nw:W.natDegree≤2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η coV62+p:=by rw[←eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2:=by
    rw[←eW,←eh]
  have low:=low16 η he cop dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':Power62 (h+B):=mix256add ph (constpow62 dB)
  have pu':Power62 (u+J):=mix256add pu (constpow62 dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    exact peakOuter62 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  right
  have D:b*(h+B)-g≠0:=by
    intro z
    have eq:=sub_eq_zero.mp z
    rw[eb,eg] at eq
    have big':=degree16 η he gap.le eq
    have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-((h+B)-C (η coh62))*(e*linear η coV62+p)*e =
        W+J*e^2 := by rw[←eh,pw,pv,←eh];ring
    rw [eq'] at big'
    have t:(W+J*e^2).natDegree≤2*e.natDegree:=
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
  refine ⟨by omega,?_⟩
  exact indep31 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
