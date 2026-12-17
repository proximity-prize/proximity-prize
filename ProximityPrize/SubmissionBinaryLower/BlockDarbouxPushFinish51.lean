import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushResidues51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
omit [CharP L 2] in
theorem pull {b:L[X]} {a:ℕ}
   (r:X^(3*a+2*v) ∣ X^(2*t)*b):
   X^(3*a+2*(v-t))∣X^(2*(t-v))*b:=by
   have n:X^(2*min v t)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left n).mp
   rw [←pow_add,←mul_assoc,←pow_add,show 2*min v t+(3*a+2*(v-t))=3*a+2*v by omega,
      show 2*min v t+2*(t-v)=2*t by omega]
   exact r

omit [CharP L 2] in
theorem formC (B:L[X][X]) (e:ℕ) (u v t:L[X]):
    form (C t*B) e u v=t*form B e u v:=by
   simp only [form,coeff_C_mul,Finset.mul_sum,mul_assoc]

omit [CharP L 2] in
theorem charge (h:L[X][X]) (e:ℕ) (u v:L[X]) (c:ℕ)
    (fn:form (C (X^c)*h) e u v≠0):
    form h e u v≠0∧rootMultiplicity 0 (form (C (X^c)*h) e u v)=
       rootMultiplicity 0 (form h e u v)+c:=by
   rw [formC] at fn ⊢
   have n:=right_ne_zero_of_mul fn
   refine ⟨n,?_⟩
   rw [mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c) n

omit [CharP L 2] in
theorem costs (rn:resultant (C (X^c)*h) B 4 e ≠0) (k:ℕ):
    resultant h (C (X^k)*B) 4 e≠0 ∧
    rootMultiplicity 0 (resultant h (C (X^k)*B) 4 e)+c*e=
      rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+k*4:=by
   rw [resultant_C_mul_left,←pow_mul] at rn ⊢
   have n:=right_ne_zero_of_mul rn
   rw [resultant_C_mul_right,←pow_mul]
   refine ⟨mul_ne_zero (pow_ne_zero _ X_ne_zero) n,?_⟩
   have eq (m:ℕ):rootMultiplicity 0 (X^m*resultant h B 4 e)=
      rootMultiplicity 0 (resultant h B 4 e)+m:=by
      rw [mul_comm]
      simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=m) n
   rw [eq,eq];omega
#print axioms costs
#print axioms pull
end
section
theorem build (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
    (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
    (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
    (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
    (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
    (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
      X^(2*t)*form B e (P i) (Q i)):
    Repair h (C (X^(2*(t-v)))*B) e P Q
      (fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))) (fun _=>0) 0 (2*(v-t)) 0 0:=by
   have n:X^c≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans bd,(costs rn _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   · have f:h≠0:=by intro z;rw [z,Polynomial.map_zero] at hn;contradiction
     rw [natDegree_mul (C_ne_zero.mpr n) f,natDegree_C,zero_add] at hd
     exact hd
   · intro pos
     rw [show t-v=0 by omega,mul_zero,pow_zero,C_1,one_mul]
     exact ⟨rfl,vp (by omega)⟩
   intro i
   rw [formC]
   have b:=pull (raw i)
   rw [(charge h _ _ _ _ (fn i)).2] at b
   exact (pow_dvd_pow _ (by omega)).trans b
#print axioms build
end
section
theorem fee {n z:ℝ} (pos:0< n) (ze:z=13/2∨z=7)
    (lo:13≤ e) (hi:e≤15) {a b k R S:ℝ}
    (te:a=b+n*c)
    (rt:S+(c:ℝ)*e=R+((↑(2*(t-v)):ℝ)*4))
    (p:6*(z/n)*(b+n*((↑(2*(v-t)):ℝ)/3))≤ S+(↑(2*(v-t)):ℝ)/3*e+3*(z/n)^2*k):
    6*(z/n)*a+(38/3+4*z*(1-141/200)-2*(e:ℝ)/3)*v-R-3*(z/n)^2*k
       ≤29*c+13*t:=by
   have n0:n≠0:=ne_of_gt pos
   have h:6*(z/n)*(b+n*((↑(2*(v-t)):ℝ)/3))=
       6*(z/n)*a-6*z*c+4*z*(↑(v-t):ℝ):=by
      rw [te];push_cast;field_simp;ring
   rw [h] at p
   push_cast at p rt
   have el:(13:ℝ)≤ e:=by exact_mod_cast lo
   have ce:13*(c:ℝ)≤ c*e:=by nlinarith only [Nat.cast_nonneg (α:=ℝ) c,
      el]
   have cp:0≤(c:ℝ):=Nat.cast_nonneg _
   have vp:0≤(v:ℝ):=Nat.cast_nonneg _
   have tp:0≤(t:ℝ):=Nat.cast_nonneg _
   by_cases u:v≤ t
   · have vu:(v:ℝ)≤ t:=by exact_mod_cast u
     have ve:13*(v:ℝ)≤ v*e:=by nlinarith only [vp,el]
     rw [Nat.cast_sub u] at rt
     rw [Nat.sub_eq_zero_of_le u,Nat.cast_zero] at p
     rcases ze with rfl|rfl <;> linarith only [p,rt,ve,ce,cp,vp,vu,tp]
   have vu:(t:ℝ)≤ v:=by exact_mod_cast le_of_not_ge u
   have re:13*(t:ℝ)≤ t*e:=by nlinarith only [tp,el]
   rw [Nat.cast_sub (le_of_not_ge u)] at p
   rw [Nat.sub_eq_zero_of_le (le_of_not_ge u),Nat.cast_zero] at rt
   rcases ze with rfl|rfl <;> linarith only [p,rt,re,ce,cp,vp,vu,tp]
#print axioms fee
end
section
theorem billed [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
    (ze:z=13/2∨z=7) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
    (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
    (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
    (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
    (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
    (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
      X^(2*t)*form B e (P i) (Q i)):
    let n:ℝ:=Fintype.card I
    let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
    let M:=capV a (fun _=>0) v
    6*(z/n)*(∑i,(a i:ℝ))+(38/3+4*z*(1-141/200)-2*(e:ℝ)/3)*v-
      rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
       ≤29*c+13*t:=by
   intro n a M
   let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
   have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
   have re:Repair h (C (X^(2*(t-v)))*B) e P Q b (fun _=>0) 0 (2*(v-t)) 0 0:=
       build hd bd rn hn vp qn pq fn raw
   have m (i:I):3*b i+2*(v-t)+0*0≤ M i:=by
      change _≤3*a i+2*v+2*0
      rw [eq];omega
   have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
   have cost:(rootMultiplicity 0 (resultant h (C (X^(2*(t-v)))*B) 4 e):ℝ)+(c:ℝ)*e=
      (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+((↑(2*(t-v)):ℝ)*4):=by
      exact_mod_cast (costs rn (2*(t-v))).2
   refine fee (n:=n) (b:=∑i,(b i:ℝ)) (by unfold n;exact_mod_cast pos) ze lo hi ?_ cost ?_
   · simp only [eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,n]
   simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
      mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
   exact q
#print axioms billed
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
omit [CharP L 2] in
theorem posPrim (x:Option L) (pos:0< varG w G g x):
    (chart w J B x).map (evalRingHom 0)≠0:=by
   refine (f.sheet.local_prim x).resolve_left (not_not.mpr ?_)
   apply Polynomial.ext
   intro i
   rw [coeff_map,coe_evalRingHom,coeff_zero]
   by_cases z:i=0
   · subst i
     by_contra n
     exact (ne_of_gt pos) (rootMultiplicity_eq_zero n)
   have b:=f.sheet.gd
   have d:=(chart_ne f.sheet.gn w G x).2
   rw [coeff_eq_zero_of_natDegree_lt (p:=chart w G g x) (by omega),eval_zero]

theorem unmarked [Fintype I] [Infinite L] {z:ℝ}
   (pos:0< Fintype.card I) (ze:z=13/2∨z=7)
   (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
   (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
      X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
   (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
   ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
   let n:ℝ:=Fintype.card I
   6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+(38/3+4*z*(1-141/200)-2*(e:ℝ)/3)*varG w G g x-
      varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
       ≤29*c+13*tord T x:=by
   have n:=chart_ne f.hSheet.gn w H x
   obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
   have bd:(chart w J B x).natDegree≤ e:=by
      by_cases bn:B=0
      · subst B
        cases x
        · exact (infinity_ordinate _ _ _).trans f.sheet.bd
        exact natDegree_map_le.trans f.sheet.bd
      exact (chart_ne bn w J x).2.trans_le f.sheet.bd
   have hd:=n.2.trans f.hd
   have rn:=f.chart_rn x
   have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
     rw [up,dn,form_place 4 f.hc (f.sheet.pd i)]
     exact uni_ne (f.fn i) _ _
   refine ⟨c,⟨u,v⟩,?_⟩
   rw [v] at hd
   rw [v] at rn
   unfold valueG at raw
   rw [v] at fn raw
   unfold metric valueG varRes
   rw [pe,v]
   have pay:=Outside.billed (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos ze lo hi hd bd rn pr (f.posPrim x)
      (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
   exact pay
#print axioms unmarked
end Frame

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push

theorem scale514 (w G L β n b k:ℝ)
    (wl:0≤ w) (wu:w≤1049575) (bl:0≤ b) (bu:b≤ n*2030)
    (ll:14700000≤ L) (lu:L≤14789010) (be:β≤209715200)
    (nn:3498600≤ n) (gl:0≤ G) (kk:n*L≤ k)
    (bill:2*(18/n)*(4*(n*G)+k) ≤
             8*15*G+β+(18/n)^2*(2*(n*G)+k+(n-1)*(n*w+2*b))):
    G≤1000000:=by
   have n0:0< n:=by linarith
   have a:18/n≤2:=(div_le_iff₀ n0).mpr (by linarith)
   have b1:=mul_nonneg (sub_nonneg.mpr a) (show 0≤18/n by positivity)
   have b2:=mul_nonneg b1 (sub_nonneg.mpr kk)
   have db:=mul_nonneg (sq_nonneg (18/n)) (show 0≤ n*w+2*b by positivity)
   have db':=mul_nonneg (sq_nonneg (18/n)) (mul_nonneg n0.le (sub_nonneg.mpr bu))
   have r:2*(18/n)*(4*(n*G)+n*L) ≤
             8*15*G+β+(18/n)^2*(2*(n*G)+n*L+n*(n*w+2*(n*2030))):=by
     linarith only [bill,b2,db,db']
   have s:36*(4*G+L)≤8*15*G+β+324*(w+4060)+324/n*(2*G+L):=by
      field_simp at r ⊢
      linarith only [r]
   have d:324/n≤1/10000:=(div_le_iff₀ n0).mpr (by linarith)
   linarith only [s,wu,ll,lu,be,mul_le_mul_of_nonneg_right d (show 0≤2*G+L by linarith)]
#print axioms scale514
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push

theorem scale501 (N d z r G w k L budget:ℝ)
    (n:3498600≤ N) (dl:1≤ d) (du:d≤55) (sl:0≤ z) (su:z≤4*d+16)
    (rl:0≤ r) (ru:r≤2030) (wl:0≤ w) (wu:w≤1049575)
    (gl:0≤ G-d*w) (ll:0≤ L) (lu:L≤14789010) (kl:N*L≤ k)
    (win:2*(z/N)*(4*(N*G+d*(N*r))+k) ≤
       budget+(z/N)^2*(2*(N*G+d*(N*r))+k+(N-1)*(N*w+2*(N*r)))):
    2*z*(4*(G+d*r)+L) ≤
       budget+z^2*(w+2*r)+(G-d*w)/25+44000*(d-1)+2100:=by
  have nn:0< N:=by linarith
  have dn:0≤ d:=by linarith
  have gn:0≤ G:=by linarith [mul_nonneg dn wl]
  have z1:0≤ z/N:=div_nonneg sl nn.le
  have z2:z/N≤2:=(div_le_iff₀ nn).mpr (by linarith)
  have f:=mul_nonneg (sub_nonneg.mpr z2) z1
  have base:2*(z/N)*(4*(N*G+d*(N*r))+N*L) ≤
       budget+(z/N)^2*(2*(N*G+d*(N*r))+N*L+N*(N*w+2*(N*r))):=by
    linarith only [win,mul_nonneg f (sub_nonneg.mpr kl),
      mul_nonneg (sq_nonneg (z/N)) (show 0≤ N*w+2*(N*r) by positivity)]
  have norm:2*z*(4*(G+d*r)+L)≤budget+z^2*(w+2*r)+(z^2/N)*(2*(G+d*r)+L):=by
    field_simp at base ⊢
    linarith only [base]
  have dec:z^2/N≤ (15*(d-1)+6)/50000:=by
    apply (div_le_iff₀ nn).mpr
    have q:=mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl)
    have h:=mul_le_mul su su sl (by positivity)
    linarith only [q,h,mul_le_mul_of_nonneg_right n (sub_nonneg.mpr dl),n,dl]
  have prod:=mul_le_mul_of_nonneg_right dec (show 0≤2*(G+d*r)+L by positivity)
  have bot:2*(G+d*r)+L≤2*(G-d*w)+132000000:=by
    linarith only [lu,mul_le_mul_of_nonneg_left (show w+r≤1051605 by linarith) dn,du]
  have bot1:2*(G+d*r)+L≤2*(G-d*w)+17000000+2103210*(d-1):=by
    linarith only [lu,mul_le_mul_of_nonneg_left (show w+r≤1051605 by linarith) dn,dl]
  have end1:=mul_le_mul_of_nonneg_left bot (sub_nonneg.mpr dl)
  linarith only [norm,prod,end1,bot1,mul_le_mul_of_nonneg_right du gl,gl,dl]
#print axioms scale501
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push

structure Prices52 (t n m r i J:ℕ):Prop where
  small:10*n+6*m+10*J≤76000
  first:2400*t+26200*n+6840*m+51042*r+30281*i+36200*J<806795425
  firstLarge:2400*t+26200*n+13320*m+51042*r+30281*i+36200*J<879795425
  second:9600*t+116400*n+29680*m+243202*r+138321*i+156400*J<3371089025
  secondLarge:2400*t+30000*n+15600*m+64000*r+36000*i+40000*J<969064800

theorem finish502 (t w r G J d e L β n b k:ℝ)
    (tl:t≤308000) (wl:0≤ w) (wu:w≤1049575)
    (rl:0≤ r) (ru:r≤2030) (ll:14700000≤ L) (lu:L≤14789010)
    (nn:3498600≤ n) (dl:1≤ d) (du:d≤55)
    (em:(e=2*d+14∧30281*w+2400*t+51042*r+100*β+209200<3620*L+73000000*(d-1)) ∨
       (e=2*d+15∧d*w+586500≤ G∧
         ((d=1∧138321*w+9600*t+243202*r+400*β+836800<15640*L+1022856000) ∨
          (2≤d∧360*w+24*t+640*r+β+2092<40*L+4668540+730000*(d-1)))))
    (gl:d*w≤ G) (ju:J+1≤2*G+3*(4*w+t)+w)
    (bl:0≤ b) (bu:b≤ n*r) (kk:n*L≤ k)
    (bill:∀s:ℝ,(d=1→0≤s∧s*n≤(if e=16 then 181/10 else 391/20))→2*s*(4*(n*G+d*b)+k) ≤
             8*(e*G+d*J-d*e*w)+β+s^2*(2*(n*G+d*b)+k+(n-1)*(n*w+2*b))):
    False:=by
   have n0:0< n:=by linarith
   have d0:0≤ d:=by linarith
   let f:=b/n
   have fl:0≤ f:=div_nonneg bl n0.le
   have fr:f≤ r:=(div_le_iff₀ n0).mpr (by rwa [mul_comm])
   have small (z:ℝ) (sl:0≤ z) (su:z≤4*d+16) (safe:d=1→z≤(if e=16 then 181/10 else 391/20)):
       2*z*(4*(G+d*f)+L) ≤
        8*(e*G+d*J-d*e*w)+β+z^2*(w+2*f)+(G-d*w)/25+44000*(d-1)+2100:=by
     apply scale501 n d z f G w k L _ nn dl du sl su fl (fr.trans ru) wl wu
       (sub_nonneg.mpr gl) (by linarith) lu kk
     rw [show n*f=b from mul_div_cancel₀ _ n0.ne']
     apply bill
     intro d1
     exact ⟨div_nonneg sl n0.le,(div_mul_cancel₀ _ n0.ne').trans_le (safe d1)⟩
   have bj:=mul_le_mul_of_nonneg_left ju d0
   have zb:0≤8*L-104*w-24*t+8-128*f-44000-730000:=by linarith
   have zn:=mul_nonneg (sub_nonneg.mpr dl) zb
   rcases em with ⟨rfl,price⟩|⟨rfl,x,price⟩
   · have a:=small (4*d+141/10) (by linarith) (by linarith) (by intro;split<;>linarith)
     linarith only [a,bj,zn,price,gl,fr,fl,mul_nonneg (sub_nonneg.mpr dl) fl]
   · rcases price with ⟨rfl,price⟩|⟨hi,price⟩
     · have a:=small (391/20) (by norm_num) (by norm_num) (by intro;norm_num)
       linarith only [a,bj,price,x,fr,fl]
     have a:=small (4*d+16) (by linarith) (by linarith) (by intro;linarith)
     linarith only [a,bj,zn,price,x,fr,dl,fl,mul_nonneg (sub_nonneg.mpr dl) fl]
#print axioms finish502
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
