import ProximityPrize.SubmissionLower.Scalar020
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
section
noncomputable section
namespace aaa.aeP.gjI
open Finset
open scoped Classical
def fee:ℚ:=50023/50000
def ati:ℚ:=500001/500000
def bGl:ℚ:=ati*fee
def scale:ℚ:=bGl*fee
theorem neZ:1≤fee:=by norm_num[fee]
theorem ne0:0<fee:=lt_of_lt_of_le zero_lt_one neZ
theorem nfa:1≤ati:=by norm_num[ati]
theorem nfb:0<ati:=lt_of_lt_of_le zero_lt_one nfa
theorem ne7:1≤bGl:=by norm_num[bGl,fee,ati]
theorem gjK:0<bGl:=lt_of_lt_of_le zero_lt_one ne7
theorem ne1:1≤ scale:=by norm_num[scale,bGl,fee,ati]
theorem gj8:0<scale:=lt_of_lt_of_le zero_lt_one ne1
variable{h k c z d q p t a b x:ℚ}{i j e m N:ℕ}
private theorem upper(hx:0≤x)(hq:0<q)(hu:2*(23/100000)*q≤x):
  x^3*(4*q)≤ati*((x+q-q*(fee/2))^4-(x-q*(fee/2))^4):=by
 let δ:ℚ:=23/100000
 change 2*δ*q≤x at hu
 have A:0≤ati-1-18*ati*δ^2:=by norm_num[ati,δ]
 have B:0≤3*x-δ*q:=by linarith only[hx,hu]
 have D:0≤δ:=by norm_num[δ]
 have eqF:fee/2=1/2+δ:=by norm_num[fee,δ]
 rw[eqF]
 refine sub_nonneg.mp ?_
 rw[show ati*((x+q-q*(1/2+δ))^4-(x-q*(1/2+δ))^4)-x^3*(4*q) =
   4*q*((ati-1-18*ati*δ^2)*x^3+ati*x*(q-12*δ*x)^2/8 +
      ati*q^2*(x-2*δ*q)/8+ati*δ^2*q^2*(3*x-δ*q)) by ring]
 have hp:=nfb
 have hc:=sub_nonneg.mpr hu
 positivity
theorem midpoint(x:ℚ)(hq:0<q):
  aqf x≤ati*(tail (x+q-q*(fee/2)) q-tail (x-q*(fee/2)) q):=by
 rcases le_total x 0 with hx|hx
 · rw[aqf,max_eq_left hx,zero_pow (by decide:3≠0)]
   exact mul_nonneg nfb.le (sub_nonneg.mpr (ah2 (by linarith) hq))
 unfold tail
 rw[aqf,max_eq_right hx,←sub_div,←mul_div_assoc,le_div_iff₀ (by positivity)]
 have h₀:q/4≤x+q-q*(fee/2):=by unfold fee;linarith
 have h₁:aum (x+q-q*(fee/2))=(x+q-q*(fee/2))^4:=by
  rw[aum,max_eq_right (by linarith)]
 rw[h₁]
 rcases le_total (2*(23/100000)*q) x with hu|hu
 · exact(upper hx hq hu).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (aDp _) _) nfb.le)
 have ht:x-q*(fee/2)≤0:=by unfold fee;linarith
 rw[aum,max_eq_left ht,zero_pow (by decide:4≠0),sub_zero]
 have hm:x≤q/16:=by linarith
 calc
  _≤(q/16)^3*(4*q):=by gcongr
  _≤ati*(q/4)^4:=by
   unfold ati
   linarith only[show 0≤q^4 by positivity]
  _≤_:=mul_le_mul_of_nonneg_left (by gcongr) nfb.le
def primitive(y q:ℚ)(m x:ℕ):=
 ((↑(m-x:ℕ)):ℚ)*aqf y+ati*tail (y-q*(((↑(x-m:ℕ)):ℚ)+fee/2)) q
theorem ne8(hc:0≤c)(hq:0<c+p)(y:ℚ)(m x:ℕ):
  agd y c p m x≤primitive y (c+p) m x-primitive y (c+p) m (x+1):=by
 rcases lt_or_ge x m with hx|hx
 · unfold agd primitive
   rw[Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le (show x+1≤ m from hx),
    Nat.cast_zero,mul_zero,sub_zero,show m-x=m-(x+1)+1 by omega,Nat.cast_add,Nat.cast_one]
   have hh:=aC9 (sub_le_self y (show 0≤c*((x:ℚ)+1) by positivity))
   linarith only[hh]
 unfold agd primitive
 rw[Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le (show m≤x+1 by omega),Nat.cast_zero,
  zero_mul,zero_add,zero_add,show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one,←mul_sub]
 let z:=y-(c+p)*((↑(x-m:ℕ):ℚ)+1)
 have h₁:y-c*((x:ℚ)+1)-p*((↑(x-m:ℕ):ℚ)+1)≤z:=by
  unfold z
  rw[Nat.cast_sub hx]
  linarith only[mul_nonneg hc (Nat.cast_nonneg m:(0:ℚ)≤_)]
 refine(aC9 h₁).trans ((midpoint z hq).trans_eq ?_)
 unfold z
 congr 3<;>ring
theorem ne9(hc:0≤c)(hq:0<c+p)(y:ℚ)(m N:ℕ):
  (∑x∈range N,agd y c p m x)≤ m*aqf y+ati*tail (y-(c+p)*(fee/2)) (c+p):=by
 have hh:=telescope (P:=primitive y (c+p) m)
  (fun n=>add_nonneg (mul_nonneg (Nat.cast_nonneg _) (aDa _))
   (mul_nonneg nfb.le (aEb _ hq)))
  (ne8 hc hq _ _) N
 simpa[primitive] using hh
theorem nfc(hc:0≤c)(hd:0<d)(y u:ℚ)(hu:1≤u):
  ati*tail (y-(c+u*(d/fee))*(fee/2)) (c+u*(d/fee)) ≤
  bGl*tail (y-(c+d)/2) (c+u*d):=by
 have ht:=ne0
 have hu':0<u:=lt_of_lt_of_le zero_lt_one hu
 have hq:0<c+u*(d/fee):=by positivity
 have hq':0<c+u*d:=by positivity
 have hx:(c+u*(d/fee))*fee=c*fee+u*d:=by field_simp
 have ha:c+u*d≤(c+u*(d/fee))*fee:=by
  rw[hx]
  gcongr
  exact le_mul_of_one_le_right hc neZ
 have hb:y-(c+u*(d/fee))*(fee/2)≤y-(c+d)/2:=by
  linarith only[ha,le_mul_of_one_le_left hd.le hu]
 rw[bGl,mul_assoc]
 refine mul_le_mul_of_nonneg_left ((ah2 hb hq).trans ?_) nfb.le
 unfold tail
 rw[←mul_div_assoc fee,div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only[mul_le_mul_of_nonneg_left ha (aDr (y-(c+d)/2))]
theorem aDS(he:1≤e)(hc:0≤c)(hd:0<d)(h k z:ℚ)(N i:ℕ):
  row h k c z (d/fee) N e i≤bGl*(
   ((e:ℚ)-1)*i*aqf (z-i*(k+c))/(6*720*h^2) +
   aum (z-(c+d)/2-i*(k+c))/(24*720*h^2*(c+e*d))):=by
 have he':(1:ℚ)≤e:=by exact_mod_cast he
 have ht:=ne0
 have hq:0<c+e*(d/fee):=by positivity
 have hq':0<c+e*d:=by positivity
 rw[aA1 he]
 refine(div_le_div_of_nonneg_right (ne9 hc hq _ _ _) (by positivity)).trans ?_
 have hp:((↑(i*(e-1):ℕ)):ℚ)*aqf (z-i*(k+c)) ≤
   bGl*((↑(i*(e-1):ℕ)):ℚ)*aqf (z-i*(k+c)):=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) ne7) (aDa _)
 refine(div_le_div_of_nonneg_right (add_le_add hp (nfc hc hd _ _ he')) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,tail,
  show z-i*(k+c)-(c+d)/2=z-(c+d)/2-i*(k+c) by ring]
 by_cases hh:h=0
 · simp[hh]
 field_simp
 ring
def gjJ(h k c z d:ℚ)(N e:ℕ):=
 aav h k c z (d/fee) N e/bGl
theorem aCT(he:1≤e)(hc:0≤c)(hd:0<d)
  (hh:0<h)(hk:0<k+c)(z:ℚ)(N:ℕ):
  gjJ h k c z d N e ≤
   ((e:ℚ)-1)*aDI h z (k+c) N+basic h z (k+c) (c+d) N*(c+d)/(c+e*d):=by
 have hq:0<c+e*d:=by positivity
 rw[gjJ,div_le_iff₀ gjK,mul_comm _ bGl]
 refine(sum_le_sum (s:=range N) (fun i _=>aDS he hc hd h k z 144500 i)).trans_eq ?_
 rw[←mul_sum]
 congr 1
 simp only[sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
 rw[moment hk]
 unfold basic aaL aDI
 rw[show(∑i∈range N,aum (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
 generalize powers z (k+c) N 3=x₁
 generalize powers z (k+c) N 4=x₂
 generalize powers (z-(c+d)/2) (k+c) N 4=x₃
 have hq':0<c+d:=by positivity
 field_simp
theorem kDm(hc:0<c)(hu:0≤x)(hy:0≤a)(hb:a≤b):
  b/c-(x/fee)*a/(c*(c+x/fee)) ≤
  bGl*(b/c-x*a/(c*(c+x))):=by
 have hp:=ne0
 have hq:0<c+x/fee:=by positivity
 have hq':0<c+x:=by positivity
 have hx:c+x≤fee*(c+x/fee):=by
  rw[mul_add,mul_div_cancel₀ _ hp.ne']
  exact add_le_add_left (le_mul_of_one_le_left hc.le neZ) _
 have ht:c+x≤bGl*(c+x/fee):=
  hx.trans (mul_le_mul_of_nonneg_right (by norm_num[bGl,ati,fee]) hq.le)
 have ht':a/(c+x/fee)≤bGl*(a/(c+x)):=by
  rw[←mul_div_assoc bGl,div_le_div_iff₀ hq hq']
  linarith only[mul_le_mul_of_nonneg_left ht hy]
 have e₁ (v:ℚ) (hv:0<c+v):
   b/c-v*a/(c*(c+v))=(b-a)/c+a/(c+v):=by field_simp;ring
 rw[e₁ _ hq,e₁ _ hq',mul_add]
 exact add_le_add (le_mul_of_one_le_left (div_nonneg (sub_nonneg.mpr hb) hc.le) ne7) ht'
theorem aCU(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N:ℕ):
  gjJ h k c z d N e ≤
   aaL h z (k+c) N/c-e*d*aaL h z (k+e*c) N/(c*(c+e*d)):=by
 have he':(1:ℚ)≤e:=by exact_mod_cast he
 rw[gjJ,div_le_iff₀ gjK,mul_comm _ bGl]
 refine(aeP.aCU he hc (div_pos hd ne0) hh k z N).trans ?_
 rw[←mul_div_assoc (e:ℚ)]
 refine kDm hc (by positivity) (aDt ..) ?_
 refine div_le_div_of_nonneg_right (sum_le_sum fun i _=>aDq ?_) (by positivity)
 exact sub_le_sub_left (mul_le_mul_of_nonneg_left
  (add_le_add_right (le_mul_of_one_le_left hc.le he') _) (Nat.cast_nonneg _)) _
end aaa.aeP.gjI
end
end
section
noncomputable section
namespace aaa.aeP.gjI
open Finset
open scoped Classical
variable{h k c z d q p t a b x A κ σ:ℚ}{i j e m N:ℕ}
def Bound(h k c z d:ℚ)(N m:ℕ)(a t:ℚ):=
 0≤t∧ ∀e:ℕ,1≤e→e≤ m→ gjJ h k c z d N e≤a+((e:ℚ)-1)*e*t
def Valid(h k c z d:ℚ)(N m:ℕ)(A κ σ:ℚ):Prop:=
 aeP.Valid h k c z (d/fee) N m (scale*A) κ (scale*σ)
theorem Bound.valid(hb:Bound h k c z d N m a t)
  (hd:0<d)(ht:A+a+κ*t/d<σ):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw
 obtain⟨i,hi⟩:=hS
 have ha:0≤a:=by
  have h₁:0≤gjJ h k c z d N 1:=
   div_nonneg (sum_nonneg fun _ _=>sum_nonneg fun _ _=>aCV ..) gjK.le
  exact h₁.trans (by simpa using hb.2 1 le_rfl ((hw i hi).1.trans (hw i hi).2))
 have hp:=gjK
 have hr:aeP.Bound h k c z (d/fee) N m (scale*a) (bGl*t):=by
  refine⟨mul_nonneg hp.le hb.1,fun e he hm=> ?_⟩
  have hx:=(div_le_iff₀ hp).mp (hb.2 e he hm)
  have hz:=mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha neZ) hp.le
  rw[scale]
  linarith only[hx,hz]
 have ht':scale*A+scale*a+κ*(bGl*t)/(d/fee)<scale*σ:=by
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left ht gj8)
  rw[div_div_eq_mul_div,scale]
  ring
 exact hr.valid (div_pos hd ne0) ht' S w ⟨i,hi⟩ hw
theorem aCW(hc:0≤c)(hd:0<d)(hh:0<h)(hk:0<k+c)
  (ht:0≤t)
  (hp:aDI h z (k+c) N≤t ∨
   (aDI h z (k+c) N)^2*(c+d)≤4*basic h z (k+c) (c+d) N*t*d)(m:ℕ):
  Bound h k c z d N m (basic h z (k+c) (c+d) N) t:=by
 refine⟨ht,fun e he _=> ?_⟩
 exact(aCT he hc hd hh hk z N).trans (aDg hc hd
  (by exact_mod_cast he) ht (div_nonneg (aDt ..) (by positivity)) hp)
end aaa.aeP.gjI
end
end
