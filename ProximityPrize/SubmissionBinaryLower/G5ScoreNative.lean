import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.TSpill73
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubl ubY ucB ubQ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
/-- Native 2-digit `AuxBill70.Line53` cut (`a = j = p = x = 0`) for `H = 16`.
    Closes `ScoreJoin60L1991` (`qFm`) to `DUAL` with ZERO changes to `ShiftNative73` or `Layer74`. -/
def d_aux_g5:Line53:=
 ⟨32,32,-144,28,44,40,-4,0,21,0,0,20,-40,12,1,0,3⟩
theorem d_aux_g5_valid:wtI 16 d_aux_g5:=by
 constructor
 · -- zero branch
   intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
   norm_num [ubJ] at lev
   subst H
   obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,
    hc,hz0,hL,hbi,hv0,hi0,hso,he1,hX,he0,hiv,hT,hb,hp0,hr0,hlim,ha0,hfl,hhs,hK⟩:=h.udq
   have hpar:r-e=2*((r-e) / 2):=by have:=h.q.hp;lia
   simp only [d_aux_g5,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
   obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
   have hv_zero:v=0\/(v=1/\e=0/\2<=r/\w<=0/\(0<=w\/1-w<=k)):=by
    rcases (show v=0\/v=1 by omega) with rfl | rfl
    ·exact Or.inl rfl
    ·obtain ⟨h1,h2,h3,h4⟩:=hz.hv rfl
     refine Or.inr ⟨rfl,h1,h2,h3,?_⟩
     by_cases hwn:w < 0
     ·exact Or.inr (h4 hwn)
     ·exact Or.inl (by omega)
   simp only [Zero,whm] at cost
   rcases cost with ⟨A,B,C,Q⟩ | ⟨A,B,C,Q,V⟩ | ⟨A,B⟩ | ⟨A,B,C⟩ | ⟨A,B⟩ | ⟨A,B,C⟩ | ⟨A,B,C⟩ | ⟨A,B⟩ <;>
   ·rcases hv_zero with rfl | ⟨rfl,hze,hzr,hzw,hw0 | hwk⟩ <;> (clear h hz;lia)
 · -- far branch
   intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
   norm_num [ubJ] at lev
   subst H
   obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,
    hc,hz0,hL,hbi,hv0,hi0,hso,he1,hX,he0,hiv,hT,hb,hp0,hr0,hlim,ha0,hfl,hhs,hK⟩:=h.udq
   have hpar:r-e=2*((r-e) / 2):=by have:=h.q.hp;lia
   simp only [d_aux_g5,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
   obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
   simp only [whm] at cost
   rcases ucN cost hp with ⟨B,A⟩ | ⟨B,A,J⟩ | ⟨B,A,J⟩ | ⟨B,A⟩ <;>
   rcases hf with C | C <;>
   (clear h hp cost;lia)
 · -- near branch
   intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
   norm_num [ubJ] at lev
   subst H
   obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,
    hc,hz0,hL0,hbi,hv0,hi0,hso,he1,hX0,he0,hiv,hT,hb,hp0,hr0,hlim,ha0,hfl,hhs,hK⟩:=h.udq
   have hpar:r-e=2*((r-e) / 2):=by have:=h.q.hp;lia
   simp only [d_aux_g5,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
   have rv:2*v<=r:=by by_cases tv:v=1 <;> [have:=hv tv;skip] <;> lia
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   obtain R | R:=h.step hg
   ·specialize eqn R
    simp only [whm,ubL,ubM] at eqn
    rcases eqn with ⟨K,B⟩ | ⟨K,B,F,O⟩ | ⟨K,B,F,O⟩ | ⟨K,B,F⟩ <;>
    rcases nu with A | A <;>
    (clear h hv rest nuq;lia)
   ·have y:=rest (by omega)
    simp only [whm,ubL,ubM] at y
    rcases nu with A | A
    ·(clear h hv rest eqn nuq;lia)
    ·rcases h.bucket hg with P | ⟨P,g⟩ | ⟨P,g⟩ | ⟨P,g⟩
     ·(clear h hv rest eqn nuq;lia)
     ·(clear h hv rest eqn nuq;lia)
     ·rcases uca nuq with I | ⟨I,C0⟩ <;> (clear h hv rest eqn nuq;lia)
     ·(clear h hv rest eqn nuq;lia)
 · -- main branch
   intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
   norm_num [ubJ] at lev
   subst H
   obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,
    hc,hz0,hL,hbi,hv0,hi0,hso,he1,hX,he0,hiv,hT,hb,hp0,hr0,hlim,ha0,hfl,hhs,hK⟩:=h.udq
   have hpar:r-e=2*((r-e) / 2):=by have:=h.q.hp;lia
   simp only [d_aux_g5,Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
   have hg:=high.hi
   have ie:=high.src
   have hw:r+1<=w:=high.hw
   have heq:=high.eq
   have hw2:=high.w2
   have hw5:=high.w5
   obtain ⟨lm,la,lb⟩:=h.peak high
   obtain ⟨rest,hb2,hb3,one,se⟩:=cost
   rcases h.bucket hg with C | ⟨C,m⟩ | ⟨C,m⟩ | ⟨C,m⟩
   ·specialize one C
    simp only [Main,whm,ubL,ubM] at one
    rcases one with ⟨A,B,D,x⟩ | ⟨A,B,D⟩ | ⟨A,B,D⟩ | ⟨A,B⟩ | ⟨A,B,D,x⟩ | ⟨A,B,D⟩ | ⟨A,B,D,_⟩ | ⟨A,B⟩
    ·clear h high rest hb2 hb3 se;lia
    ·clear h high rest hb2 hb3 se;lia
    ·clear h high rest hb2 hb3 se;lia
    ·clear h high rest hb2 hb3 se;lia
    ·clear h high rest hb2 hb3 se;lia
    ·clear h high rest hb2 hb3 se;lia
    ·rcases h.vCases with hv0' | ⟨hv1',_,_,_,_,ha1'⟩ <;> rcases h.ubv high with ⟨R,j⟩ | ⟨R,j,o,s⟩ | ⟨R,j,o,s⟩ | ⟨R,j,o,s,E0⟩ | ⟨R,j,o,s,E0⟩ <;> (clear h high rest hb2 hb3 se;lia)
    ·rcases se C A with ⟨eq7,y7⟩ | ge8 <;> (clear h high rest hb2 hb3 se;lia)
   ·have y:=rest (by omega);simp only [whm,ubL,ubM] at y;clear h high rest hb2 hb3 one se;lia
   ·have y:=rest (by omega);simp only [whm,ubL,ubM] at y;clear h high rest hb2 hb3 one se;lia
   ·have y:=rest (by omega);simp only [whm,ubL,ubM] at y;clear h high rest hb2 hb3 one se;lia
def zbI_g5_row (db dt δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0<=32*(nLow-nOne)+32*nOne-144*nThree +
  28*(degK / 2-2*db-dt)+44*(degU-db-dt - δ)+40*degY -
  4*(524288+zDen-degR+db - δ)+21*(zDen+degY / 4) -
  40*(524288+zDen)+12*zDen+1*(-16)+3*(6*zDen+3*degY / 2) +
  20*(2 * δ)
theorem qSf_g5_row {db dt δ R z K U y low b v a j c x S k i p L:ℤ}
 (cc:4*c<=4*z+y) (hk:2*k=K) (hi:i<=low) (hl:L<=-16)
 (fee:2*S<=3*(4*z+y))
 (sumG5:0<=d_aux_g5.val (k-2*db-dt) (U-db-dt - δ) y
  (524288+z-R+db - δ) (a-d_aux_g5.offset*dt) (524288+z)
  c b v i p (2 * δ) z L x S j) :
 zbI_g5_row db dt δ R z K U y low b v:=by
 norm_num [d_aux_g5,Line53.val,Line53.offset] at sumG5
 have rat (x y:ℤ) (h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace fee:=rat _ _ fee
 replace sumG5:=rat _ _ sumG5
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at *
 unfold zbI_g5_row
 linarith only [cc,hk,hi,hl,fee,sumG5]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.T60
open Polynomial ubl ubY ucB ubQ ugh ube ucl ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
theorem FIj_even43 {i b k r e w g a z u n D t y F c m h d₁ : ℤ}
 (s:uuC i a h t y F g e c m k w r)
 (credit:0<=b/\b<=i)
 (so:b-3*i<=2*k-w)
 (gd:(2:ℤ) ^ 4 ∣ g) (zd:(2:ℤ) ^ 4 ∣ z) (gn:0<=g) (zn:0<=z)
 (cop:0 < g->z=0) (fd:0<=d₁)
 (ho:(2:ℤ) ^ 3*u=z+k-r+w) (lo : -(u % 2)<=D)
 (near:0 < g->c < g->0 < a+2*g-w-r->
  u=0/\n-n % 2<=D/\min (a+2*g-w-r) (g+d₁ - c)<=(2:ℤ) ^ 3*n) :
 EFrame false 4 3 i b 0 k r e w g a z u n D:=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have hh:(0:ℤ) < (2:ℤ) ^ 3:=by decide
 have h2:(2:ℤ)*2 ^ 3 ∣ 2 ^ 4:=by decide
 refine ⟨st,s.lead,zn,gd,zd,ho,lo,?_⟩
 simp only [cond_false,show (0:ℤ) ≠ 1 by decide,false_implies,true_and,and_true,mul_zero,sub_zero]
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  exact Or.inl ⟨gz,wi,ww,uAR7 hh (h2.trans zd)
   (by linarith only [ho]:(2:ℤ) ^ 3*u=z+(k-r+w)) lo⟩
 have gp:0 < g:=by omega
 have gg:16<=g:=Int.le_of_dvd gp gd
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g<=c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c < g:=by omega
 have al:=s.lead
 by_cases lf:0 < a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  rw [un,mul_zero] at ho
  have kw:k=r-w:=by omega
  by_cases wide:2*g<=w+r
  ·by_cases lr:w<=r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w<=r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have cr:2*c<=r+i:=by have:=s.pay;have:=s.first;omega
  have cp:=s.poly
  have pn:0 < n:=by
   by_contra! hn
   exact (not_le_of_gt (lt_min lf (by omega))) (pm.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hn))
  right;left
  refine ⟨kw,nd,un,pn,?_⟩
  rcases min_le_iff.mp pm with x | x
  ·exact .inl (by omega)
  ·exact .inr (by omega)
 by_cases rw:r < w
 ·right;right
  simpa only [show (0:ℤ) ≠ 1 by decide,false_implies,and_true,mul_zero,sub_zero] using
   s.atMain (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩
theorem uuC_evenSite47 {i b k r e w g a z u n D t y F c m h cr:ℤ}
 (s:uuC i a h t y F g e c m k w r)
 (ef:EFrame false 4 3 i b 0 k r e w g a z u n D)
 (gn:0<=g) (gd:16 ∣ g) (hc0:0<=cr) (hc:cr=g-16*((g / 16) % 2)) :
 ugh.EvenSite47 16 i b 0 k r e w a g cr:=by
 have hkm:16 ∣ 2*(k-r+w):=by
  have h1:=ef.ord
  have h2:=ef.zd
  norm_num at h1 h2
  omega
 refine ⟨ef.st,s.lead,by omega,hc0,hkm,gd,?_⟩
 rcases ef.cases with ⟨g0,wi,_,_⟩ | ⟨g4,_,_,hpos⟩
 ·exact Or.inl wi
 ·have hg16:16<=g:=Int.le_of_dvd (by omega) gd
  have hcr:g=16\/(32<=g/\2*g<=3*cr):=by omega
  rcases hpos with ⟨_,_,_,wi | wmain,_⟩ | ⟨kw,_,_,_,_⟩ | ⟨we,wu,wp,_⟩
  ·exact Or.inl wi
  ·by_cases hlr:w<=r+i
   ·exact Or.inl hlr
   ·have hii:=ef.st.ii
    have hmain:=s.atMain hg16 (by by_contra! hc';have:=s.atFar (by omega) hc';omega)
     (by clear * - wmain;omega) (by clear * - hlr hii;omega)
    exact Or.inr ⟨hmain.1,by clear * - hmain;omega,by clear * - hmain;omega,hcr⟩
  ·by_cases hlr:w<=r+i
   ·exact Or.inl hlr
   ·by_cases hc' : g<=c
    ·have:=s.atFar (by omega) hc';rcases s.low with rfl | rfl <;> omega
    ·rcases s.low with rfl | rfl
     ·have:=s.atNear (by omega) (by omega) kw;have:=ef.st.rn;omega
     ·have:=s.atNear (by omega) (by omega) kw;have:=ef.st.rn;omega
  ·exact Or.inr ⟨we,by omega,wp,hcr⟩
theorem q3_500_site {i b v k r e w a g c D ρ : ℤ}
 (hx:xNW true i b v k r e w a g c D)
 (hpos:0 < g->i+v<=e)
 (hz:g=0->(i=1->e=0)/\(e=1->w < r)/\2*w-2*i<=a/\a<=2*r+1+i)
 (hρ0:0<=ρ)
 (hρf:8*k-4*w-34-31*i<=ρ)
 (hone:i=0->k=14->r=11->w=21->a=0->g=16->40<=ρ)
 (htwo:i=0->k=14->r=12->w=22->a=2->g=16->30<=ρ) :
 500*v-500*i<=
  165*k+120*r-137*w+99*e+59*(a-a % 2)+56*c-43*g+344*D+7 * ρ:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,es_cs⟩,gn,hc,fr⟩:=hx
 simp only [if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,ef_cs⟩:=fr
 norm_num at zd ord ef_cs
 have hre2:r - e=2 * ((r - e) / 2):=by clear * - er;omega
 have ha2a:0<=a % 2:=by omega
 have ha2b:a % 2<=1:=by omega
 have ha2c:a=2*(a / 2)+a % 2:=by omega
 have ha2d:0<=a - a % 2:=by clear * - an;omega
 have ha2e:0<=a / 2:=by clear * - an;omega
 have hu2a:0<=u % 2:=by omega
 have hu2b:u % 2<=1:=by omega
 have hu2c:u=2*(u / 2)+u % 2:=by omega
 obtain ⟨qG,hqG⟩:=gd
 obtain ⟨qZ,hqZ⟩:=zd
 have hcq1:c=32*(qG / 2):=by
  have:g / 16=qG:=by rw [hqG];omega
  rw [this] at hc;omega
 have hcq2:qG=2*(qG / 2)\/qG=2*(qG / 2)+1:=by omega
 have hv_split:v=0\/(v=1/\a=1):=by
  have:v=0\/v=1:=by clear * - ii iv vn;omega
  rcases this with rfl | rfl
  ·exact Or.inl rfl
  ·exact Or.inr ⟨rfl,av rfl⟩
 by_contra! hbad
 have hneg:165*k+120*r-137*w+99*e+59*(a-a % 2)+56*c-43*g+344*D+7 * ρ - 500*v+500*i<=-1:=by omega
 rcases ef_cs with ⟨g0,wi,wneg,hv3,hd8⟩ | ⟨g4,z0,ve,hfar | hnear | hmain⟩
 ·obtain ⟨_,_,hza1,hza2⟩:=hz g0
  have hqg0:qG=0:=by clear * - g0 hqG;omega
  have hqg20:qG / 2=0:=by clear * - hqg0;omega
  have hc0:c=0:=by clear * - hcq1 hqg20;omega
  rcases (show w>=0\/w<=-1 by omega) with hw0 | hw0
  ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
   ·rcases hd8 with hd8 | hd8
    ·
     (clear * - an bi bn cn en eu g0 gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hneg hqG hqZ hqg0 hqg20 hre2 hu2a hu2b hu2c hv0 hw0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
    ·
     (clear * - an bi bn cn en eu g0 gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hneg hqG hqZ hqg0 hqg20 hre2 hu2a hu2b hu2c hv0 hw0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
   ·obtain ⟨hr2,hwle0,_⟩:=hv3 hv1
    rcases hd8 with hd8 | hd8
    ·
     (clear * - an bi bn cn en eu g0 gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hneg hqG hqZ hqg0 hqg20 hr2 hre2 hu2a hu2b hu2c hv1 hw0 hwle0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
    ·
     (clear * - an bi bn cn en eu g0 gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hneg hqG hqZ hqg0 hqg20 hr2 hre2 hu2a hu2b hu2c hv1 hw0 hwle0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
  ·have hkw : -w<=k:=wneg (by omega)
   rcases hv_split with hv0 | ⟨hv1,ha1⟩
   ·rcases hd8 with hd8 | hd8
    ·
     (clear * - an bi bn cn en eu g0 gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hkw hneg hqG hqZ hqg0 hqg20 hre2 hu2a hu2b hu2c hv0 hw0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
    ·
     (clear * - an bi bn cn en eu g0 gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hkw hneg hqG hqZ hqg0 hqg20 hre2 hu2a hu2b hu2c hv0 hw0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
   ·obtain ⟨hr2,hwle0,hkw1⟩:=hv3 hv1
    have hkw1' : 1-w<=k:=by have:=hkw1 (by omega);omega
    rcases hd8 with hd8 | hd8
    ·
     (clear * - an bi bn cn en eu g0 gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hkw hkw1' hneg hqG hqZ hqg0 hqg20 hr2 hre2 hu2a hu2b hu2c hv1 hw0 hwle0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
    ·
     (clear * - an bi bn cn en eu g0 gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hd8 hkw hkw1' hneg hqG hqZ hqg0 hqg20 hr2 hre2 hu2a hu2b hu2c hv1 hw0 hwle0 hza1 hza2 hρ0 hρf ii iv kn loU ord rn so vn wi zn;linarith)
 ·have hp:=hpos (by omega)
  have hg16:16<=g:=by clear * - g4 hqG;omega
  obtain ⟨gr,_,_,hfar_w,w2r⟩:=hfar
  rcases hfar_w with wf | wm
  ·rcases hcq2 with hge | hgo
   ·
    (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hge hneg hp hqG hqZ hre2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn w2r wf z0 zn;linarith)
   ·
    rcases (show u<=1\/2<=u by omega) with hs_0 | hs_0
    ·
     (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn w2r wf z0 zn;linarith)
    ·
     (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn w2r wf z0 zn;linarith)
  ·rcases hcq2 with hge | hgo
   ·
    (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hge hneg hp hqG hqZ hre2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn w2r wm z0 zn;linarith)
   ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
    ·
     rcases (show (a % 2)<=0\/1<=(a % 2) by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn w2r wm z0 zn;linarith)
     ·
      rcases (show u<=1\/2<=u by omega) with hs_1 | hs_1
      ·
       (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn w2r wm z0 zn;linarith)
      ·
       rcases (show (u / 2)<=0\/1<=(u / 2) by omega) with hs_2 | hs_2
       ·
        (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn w2r wm z0 zn;linarith)
       ·
        (clear * - an bi bn cn en eu gn gr ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn w2r wm z0 zn;linarith)
    ·
     rcases (show u<=1\/2<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn gr ha1 ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn w2r wm z0 zn;linarith)
     ·
      (clear * - an bi bn cn en eu gn gr ha1 ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hneg hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn w2r wm z0 zn;linarith)
 ·have hp:=hpos (by omega)
  have hg16:16<=g:=by clear * - g4 hqG;omega
  obtain ⟨kw,nd,_,un,np,hn_d⟩:=hnear
  have hn2a:0<=n % 2:=by omega
  have hn2b:n % 2<=1:=by omega
  have hn2c:n=2*(n / 2)+n % 2:=by omega
  have hnp1:1<=n:=by clear * - np;omega
  rcases hn_d with n1 | n2
  ·rcases hcq2 with hge | hgo
   ·
    (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hge hn2a hn2b hn2c hneg hnp1 hp hqG hqZ hre2 hu2a hu2b hu2c hρ0 hρf ii iv kn kw loU n1 nd ord rn so un vn z0 zn;linarith)
   ·
    (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hn2a hn2b hn2c hneg hnp1 hp hqG hqZ hre2 hu2a hu2b hu2c hρ0 hρf ii iv kn kw loU n1 nd ord rn so un vn z0 zn;linarith)
  ·rcases hcq2 with hge | hgo
   ·
    (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hge hn2a hn2b hn2c hneg hnp1 hp hqG hqZ hre2 hu2a hu2b hu2c hρ0 hρf ii iv kn kw loU n2 nd ord rn so un vn z0 zn;linarith)
   ·
    rcases (show (n / 2)<=0\/1<=(n / 2) by omega) with hs_0 | hs_0
    ·
     (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hn2a hn2b hn2c hneg hnp1 hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hρ0 hρf ii iv kn kw loU n2 nd ord rn so un vn z0 zn;linarith)
    ·
     (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg16 hgo hn2a hn2b hn2c hneg hnp1 hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hρ0 hρf ii iv kn kw loU n2 nd ord rn so un vn z0 zn;linarith)
 ·have hp:=hpos (by omega)
  rcases hmain with ⟨we,wu,wp,_⟩
  rcases (show g=16\/32<=g by clear * - g4 hqG;omega) with hg16 | hg32
  ·have hqg1:qG=1:=by clear * - hg16 hqG;omega
   have hqg20:qG / 2=0:=by clear * - hqg1;omega
   have hc0:c=0:=by clear * - hcq1 hqg20;omega
   rcases (show r<=10\/r=11\/r=12\/r=13\/r=14\/r=15\/16<=r by omega) with hr | hr | hr | hr | hr | hr | hr
   ·
    (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
   ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
    ·rcases (show i=0\/i=1 by clear * - ii iv vn;omega) with hi0 | hi1
     ·rcases (show a=0\/1<=a by clear * - an;omega) with ha0 | ha1
      ·rcases (show k<=13\/k=14\/15<=k by omega) with hk | hk | hk
       ·
        rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
        ·
         (clear * - an bi bn cn en eu gn ha0 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         (clear * - an bi bn cn en eu gn ha0 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·have h40:40<=ρ:=hone hi0 hk hr (by clear * - we hg16 ha0 hr;omega) ha0 hg16
        (clear * - an bi bn cn en eu gn h40 ha0 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_0 | hs_0
        ·
         (clear * - an bi bn cn en eu gn ha0 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         rcases (show u<=3\/4<=u by omega) with hs_1 | hs_1
         ·
          (clear * - an bi bn cn en eu gn ha0 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
         ·
          (clear * - an bi bn cn en eu gn ha0 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
       ·
        (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        rcases (show ((r-e) / 2)<=5\/6<=((r-e) / 2) by omega) with hs_1 | hs_1
        ·
         (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
      ·
       (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi1 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       rcases (show (a / 2)<=0\/1<=(a / 2) by omega) with hs_1 | hs_1
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi1 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi1 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
   ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
    ·rcases (show i=0\/i=1 by clear * - ii iv vn;omega) with hi0 | hi1
     ·rcases (show a<=1\/a=2\/3<=a by omega) with ha | ha | ha
      ·
       rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
       ·
        (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·rcases (show k<=13\/k=14\/15<=k by omega) with hk | hk | hk
       ·
        rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
        ·
         (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·have h30:30<=ρ:=htwo hi0 hk hr (by clear * - we hg16 ha hr;omega) ha hg16
        rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_0 | hs_0
        ·
         (clear * - an bi bn cn en eu gn h30 ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         rcases (show (a / 2)<=0\/1<=(a / 2) by omega) with hs_1 | hs_1
         ·
          (clear * - an bi bn cn en eu gn h30 ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
         ·
          (clear * - an bi bn cn en eu gn h30 ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_0 | hs_0
        ·
         (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         rcases (show u<=3\/4<=u by omega) with hs_1 | hs_1
         ·
          (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
         ·
          (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hk hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       (clear * - an bi bn cn en eu gn ha ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi0 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
      ·
       (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi1 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hi1 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
   ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
    ·
     rcases (show u<=1\/2<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show (u / 2)<=0\/1<=(u / 2) by omega) with hs_1 | hs_1
      ·
       (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_2 | hs_2
       ·
        rcases (show ((r-e) / 2)<=6\/7<=((r-e) / 2) by omega) with hs_3 | hs_3
        ·
         rcases (show (a % 2)<=0\/1<=(a % 2) by omega) with hs_4 | hs_4
         ·
          rcases (show (a / 2)<=0\/1<=(a / 2) by omega) with hs_5 | hs_5
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
          ·
           rcases (show u<=2\/3<=u by omega) with hs_6 | hs_6
           ·
            (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hs_6 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
           ·
            (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hs_6 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
         ·
          rcases (show u<=2\/3<=u by omega) with hs_5 | hs_5
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        rcases (show (a / 2)<=1\/2<=(a / 2) by omega) with hs_3 | hs_3
        ·
         (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         rcases (show ((r-e) / 2)<=6\/7<=((r-e) / 2) by omega) with hs_4 | hs_4
         ·
          rcases (show (a % 2)<=0\/1<=(a % 2) by omega) with hs_5 | hs_5
          ·
           rcases (show (a / 2)<=2\/3<=(a / 2) by omega) with hs_6 | hs_6
           ·
            (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hs_6 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
           ·
            (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hs_6 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
         ·
          (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
   ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
    ·
     rcases (show u<=1\/2<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show (a % 2)<=0\/1<=(a % 2) by omega) with hs_1 | hs_1
      ·
       rcases (show (u / 2)<=0\/1<=(u / 2) by omega) with hs_2 | hs_2
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_3 | hs_3
        ·
         (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         rcases (show (a / 2)<=3\/4<=(a / 2) by omega) with hs_4 | hs_4
         ·
          (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
         ·
          (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       rcases (show (u / 2)<=0\/1<=(u / 2) by omega) with hs_2 | hs_2
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        rcases (show (a / 2)<=0\/1<=(a / 2) by omega) with hs_3 | hs_3
        ·
         (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
        ·
         rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_4 | hs_4
         ·
          rcases (show u<=2\/3<=u by omega) with hs_5 | hs_5
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
         ·
          rcases (show (a / 2)<=2\/3<=(a / 2) by omega) with hs_5 | hs_5
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
          ·
           (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hs_3 hs_4 hs_5 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     rcases (show u<=2\/3<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
   ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
    ·
     rcases (show u<=1\/2<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show (u / 2)<=0\/1<=(u / 2) by omega) with hs_1 | hs_1
      ·
       (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_2 | hs_2
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     rcases (show (u % 2)<=0\/1<=(u % 2) by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show u<=1\/2<=u by omega) with hs_1 | hs_1
      ·
       (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
   ·rcases hv_split with hv0 | ⟨hv1,ha1⟩
    ·
     rcases (show (a % 2)<=0\/1<=(a % 2) by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show u<=1\/2<=u by omega) with hs_1 | hs_1
      ·
       (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       rcases (show (u / 2)<=0\/1<=(u / 2) by omega) with hs_2 | hs_2
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hv0 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     rcases (show u<=1\/2<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      (clear * - an bi bn cn en eu gn ha1 ha2a ha2b ha2c ha2d ha2e hc0 hcq1 hg16 hneg hp hqG hqZ hqg1 hqg20 hr hre2 hs_0 hu2a hu2b hu2c hv1 hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
  ·have es_32:w<=r+i\/2*g<=3*c:=by
    rcases es_cs with hw | ⟨_,_,_,hg16 | ⟨_,hgc⟩⟩
    ·exact Or.inl hw
    ·omega
    ·exact Or.inr hgc
   rcases es_32 with hwi | hgc
   ·rcases hcq2 with hge | hgo
    ·
     (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hge hneg hp hqG hqZ hre2 hu2a hu2b hu2c hwi hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hgo hneg hp hqG hqZ hre2 hu2a hu2b hu2c hwi hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
   ·rcases hcq2 with hge | hgo
    ·
     (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hgc hge hneg hp hqG hqZ hre2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
    ·
     rcases (show u<=7\/8<=u by omega) with hs_0 | hs_0
     ·
      (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hgc hgo hneg hp hqG hqZ hre2 hs_0 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
     ·
      rcases (show u<=8\/9<=u by omega) with hs_1 | hs_1
      ·
       rcases (show (u / 2)<=3\/4<=(u / 2) by omega) with hs_2 | hs_2
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hgc hgo hneg hp hqG hqZ hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hgc hgo hneg hp hqG hqZ hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
      ·
       rcases (show qG<=3\/4<=qG by omega) with hs_2 | hs_2
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hgc hgo hneg hp hqG hqZ hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
       ·
        (clear * - an bi bn cn en eu gn ha2a ha2b ha2c ha2d ha2e hcq1 hg32 hgc hgo hneg hp hqG hqZ hre2 hs_0 hs_1 hs_2 hu2a hu2b hu2c hρ0 hρf ii iv kn loU ord rn so vn we wp wu z0 zn;linarith)
section GlobalSum
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D : ubN} {s : ubh D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem uA8R_even {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
 (x:F) {B:FractionRing F[X]} (Bn:B ≠ 0) (dB:rationalDerivative B ≠ 0)
 (ne:B+1 ≠ 0) (unit:ord x B=0) :
 ord x (B+1)-ord x (B+1) % 2<=ord x (rationalDerivative B / B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw [ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw [ord_div x dB Bn,unit,sub_zero,<- d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem uAlL_even (data:A.TerminalData B r) (x:L) {f:EL}
 (df:rationalDerivative f ≠ 0) {l:ℕ} (hf:rho data=f ^ ((2:ℕ) ^ l))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (hz:(data.pointNumbers x m).secondDenominator=0)
 (hF:0 < (data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
  ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
  (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
 (hS:0 < (data.pointNumbers x m).logSecond) :
 let n:=data.pointNumbers x m
 ord x f=0/\f+1 ≠ 0/\
  min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection) -
   (2*n.terminalDenominator+n.finalSource)) n.logSecond<=
  ((2 ^ l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1 ≠ 0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw [e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1) ^ ((2:ℕ) ^ l):=by
  rw [hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data) ≠ 0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B) ≠ 0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B) ≠ 0:=by
  rw [<- uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw [<- uwA data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading +
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection -
  2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have oa' : ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator -
  (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only [oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw [oa',ob] at hm
 have hn:0 < ord x (f+1):=by
  have hmin:=lt_min hF hS
  have hpos:(0:ℤ) < ((2 ^ l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt hmin) (hm.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have fn:f ≠ 0:=by intro hn';exact rho_ne data (by rw [hf,hn',zero_pow (by positivity)])
 have h1' : (1:EL) ≠ 0:=one_ne_zero
 have hord1:ord x (1:EL)=0:=ord_one x
 have hlo:ord x f=0:=by
  have h12:=ulG x h1' h1 (by rw [eq];exact fn)
  rw [eq,hord1] at h12
  have h21:ord x (1:EL)>=min (ord x f) (ord x (f+1)):=by
   have h0:=ulG x fn h1 (by
    have:f+(f+1)=1:=by rw [<- add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [this];exact h1')
   have:f+(f+1)=1:=by rw [<- add_assoc,CharTwo.add_self_eq_zero,zero_add]
   rw [this] at h0;exact h0
  rw [hord1] at h21
  omega
 exact ⟨hlo,h1,hm⟩
private theorem FRo_even43 (data:A.TerminalData B r) (x:L) {f:EL}
 (df:rationalDerivative f ≠ 0) (hf:rho data=f ^ 8)
 {kind:TerminalSiteKind} {m:ℤ} {n:TerminalPointNumbers}
 (hn_eq:n=data.pointNumbers x m) (pr:TerminalPointRows kind n) :
 0 < n.secondNumerator->n.crossPolynomial < n.secondNumerator->
  0 < n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection) -
   (2*n.terminalDenominator+n.finalSource)->
  ord x f=0/\ord x (f+1)-ord x (f+1) % 2<=ord x (rationalDerivative f / f)/\
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection) -
    (2*n.terminalDenominator+n.finalSource))
    (n.secondNumerator-n.crossPolynomial+n.firstDenominator)<=8*ord x (f+1):=by
 subst hn_eq
 intro gp cg lf
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have hS:0 < (data.pointNumbers x m).logSecond:=by
  unfold TerminalPointNumbers.logSecond
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.first_denominator_nonneg))
 have fn:f ≠ 0:=by intro hn;exact rho_ne data (by rw [hf,hn,zero_pow (by positivity)])
 have hf3:rho data=f ^ ((2:ℕ) ^ 3):=by simpa using hf
 obtain ⟨un,plus,pm⟩:=uAlL_even data x df (l:=3) hf3 pr hz lf hS
 refine ⟨un,uA8R_even x fn df plus un,?_⟩
 unfold TerminalPointNumbers.logSecond at pm
 norm_num at pm ⊢
 omega
/-- Unified `EvenCuts47.sum75` extension carrying `-TT * pole.natDegree` (with `SS = 0`),
    accepting ANY pre-move site theorem on `(xNW true, hpos, hz, huddf, Reserve53-bounds)`
    whose move coefficients satisfy the exact cut (`BB`) and `uuB` pole (`TT`) bounds. -/
theorem sum75_dt (data:A.TerminalData B r) (input:NativeInputs A r)
 (level:((2 ^ 4:ℕ):ℤ)=8\/16<=((2 ^ 4:ℕ):ℤ))
 (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0) (df:(J*e).derivative ≠ 0)
 (gPow:A.secondG B=J ^ (2 ^ 4)) (dPow:B.den=e ^ (2 ^ 4))
 (hpower:xUC data 4)
 (f:EL) (fn:f ≠ 0) (hf:rho data=f ^ 8) (df8:rationalDerivative f ≠ 0)
 (cut pole T₀ : K[X]) (cn:cut ≠ 0) (pn:pole ≠ 0) (tn:T₀ ≠ 0) (moved:um0 data cut pole T₀)
 (A0 V D0 U F W AA C0 GG DD CC BB TT:ℤ)
 (hD:0<=DD) (hp:0<=CC) (hA:0<=A0) (hC:0<=C0)
 (hBB:BB<=2*D0+U+W) (hDU:TT<=D0+U) (hAA:0<=AA)
 (hTT_even:2*TT<=2*D0+3*U-W+4*AA-16*CC)
 (hTT_odd:2*TT<=2*D0+2*U+2*AA-20*CC)
 (pay : ∀ {i b v k r e w a g c Dd ρ : ℤ},
  xNW true i b v k r e w a g c Dd->
  (0 < g->i+v<=e)->
  (g=0->(i=1->e=0)/\(e=1->w < r)/\2*w-2*i<=a/\a<=2*r+1+i)->
  0<=ρ->8*k-4*w-34-31*i<=ρ->
  (i=0->k=14->r=11->w=21->a=0->g=16->40<=ρ)->
  (i=0->k=14->r=12->w=22->a=2->g=16->30<=ρ)->
  V*v-A0*i<=D0*k+U*r-W*w-F*e+AA*(a-a % 2)+C0*c-GG*g+DD*Dd+CC * ρ) :
 uwR A0 0 V D0 U F W AA C0 GG (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (CC*(ujD D cut pole:ℚ)-BB*cut.natDegree-TT*pole.natDegree):=by
 let db:=ext (planeMap cut)
 let dp:=ext (planeMap pole)
 let H:=((2 ^ 4:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let logf:=rationalDerivative f / f
 let sites:Finset L:=(terminalSupport db ∪ terminalSupport dp) ∪ terminalSupport logf ∪ (
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map (algebraMap K L)).roots.toFinset)
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp [sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp [sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp [sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp [sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp [sites,hx]
 have sv:uil D ⊆ sites:=by intro x hx;simp [sites,hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp [sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp [sites,hx]
 let odd (x:L):=ord x (ext lead) % 2
 have osum:(∑ x ∈ sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq (algebraMap K L) (D.gj 2) D.ucc sites (by intro x hx;simp [sites,hx])
  rw [h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [odd,lead]
  rw [ucj];omega
 have asum:(∑ x ∈ sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw [ucW (ext lead) sites sa,uec (algebraMap K L) lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint (x:L) (_:x ∈ sites) :
  V*udQ D x-A0*ucY D x+0*uem D x<=
  D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y +
  AA*(ord x (ext lead)-odd x)+C0*uf0 4 J x-GG*ord x g+DD*ord x logf +
  CC*(uhB D cut pole x:ℤ)-BB*ord x db-TT*ord x dp:=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 4 J Jn x
  have hz:=uk9 4 e en x
  dsimp only at hg hz
  rw [<- gPow] at hg
  rw [<- dPow] at hz
  have hGdiv:H ∣ n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H ∣ n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.secondNumerator-H*((n.secondNumerator / H) % 2):=by
   change uf0 4 J x=
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B))) / H % 2)
   have hd' : ((2 ^ 4:ℕ):ℤ) ∣ ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only [H]
   rw [hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H ∣ 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource) +
   (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw [show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource) +
    (n.secondNumerator-n.firstDirection))=
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource) +
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  have ef0:=flex_frame false data input 4 3 (by decide) (by decide) (by simp)
   J e Jn en gPow dPow f df8 hf x
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have db0:0<=ord x db:=by unfold db;rw [ucj];positivity
  have dp0:0<=ord x dp:=by unfold dp;rw [ucj];positivity
  have hH0:0<=(uhB D cut pole x:ℤ):=Int.natCast_nonneg _
  rw [ai,av] at ef0 ⊢
  simp only [zero_mul,add_zero]
  have mv:=moved x m kind atSite pr
  change ukf (ord x db) (ord x dp) (ord x (ext (planeMap T₀))) kind n at mv
  change up7 kind n (ord x db) (ord x dp) (uhB D cut pole x:ℤ) at ticket
  rcases mv with ⟨hdb,hdp,_⟩ | ⟨hdp,_,raw⟩ | ⟨hdb,hdp,B0,m0,raw⟩
  · -- Branch 1: free site (db = 0, dp = 0)
    rw [hdb,hdp] at ticket ⊢
    have es:=qbB pr (u6G data input atSite pr) level hGdiv hc km
    have hx:xNW true kind.lowAllowance (uem D x) kind.threeCredit n.determinantRoot
     (2*n.terminalDenominator+n.finalSource) n.finalSource
     (n.secondNumerator-n.firstDirection) n.leading n.secondNumerator (uf0 4 J x) (ord x logf):=by
     refine ⟨es,pr.second_numerator_nonneg,hc,?_⟩
     simp only [if_true]
     exact ⟨_,_,_,ef0⟩
    have res:=ticket.free pr
    have ss0:=uABY pr
    have hpos_iv:0 < n.secondNumerator->kind.lowAllowance+kind.threeCredit<=n.finalSource:=by
     intro gp
     have h1:kind.lowAllowance=1->n.finalSource=1:=ss0.pos gp
     have h2:kind.threeCredit=1->n.finalSource=1:=by
      intro hv
      have:=pr.originY1 (by cases kind <;> simp [TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hv ⊢)
      rw [if_pos gp] at this;exact this
     have:=ef0.st.ii;have:=ef0.st.vn;have:=ef0.st.iv
     rcases pr.second_source_simple with he0 | he1 <;>
      by_cases hi1:kind.lowAllowance=1 <;> by_cases hv1:kind.threeCredit=1 <;> omega
    have hz0:n.secondNumerator=0->
     (kind.lowAllowance=1->n.finalSource=0)/\
     (n.finalSource=1->n.secondNumerator-n.firstDirection < 2*n.terminalDenominator+n.finalSource)/\
     2*(n.secondNumerator-n.firstDirection)-2*kind.lowAllowance<=n.leading/\
     n.leading<=2*(2*n.terminalDenominator+n.finalSource)+1+kind.lowAllowance:=by
     intro g0
     have az:=ss0.atZero g0
     have tg:=res.tight g0
     exact ⟨ss0.zero g0,az.2.1,tg.1,tg.2⟩
    have hone:kind.lowAllowance=0->n.determinantRoot=14->
     2*n.terminalDenominator+n.finalSource=11->
     n.secondNumerator-n.firstDirection=21->n.leading=0->n.secondNumerator=16->
     40<=(uhB D cut pole x:ℤ):=by
     intro hi hk hr hw ha hg16
     have he:=pr.second_source_simple
     have ht:=res.litH (by omega) (by omega) (by omega) rfl
     have hv:=ef0.st.iv;have hvn:=ef0.st.vn;have hav:=es.av
     have ee:n.finalSource=1:=by omega
     have vv:kind.threeCredit=0:=by omega
     unfold uct.SH uct.HighLimit at ht
     rw [hk,hr,hw,ha,ee,hi,vv] at ht
     norm_num at ht;omega
    have htwo:kind.lowAllowance=0->n.determinantRoot=14->
     2*n.terminalDenominator+n.finalSource=12->
     n.secondNumerator-n.firstDirection=22->n.leading=2->n.secondNumerator=16->
     30<=(uhB D cut pole x:ℤ):=by
     intro hi hk hr hw ha hg16
     have he:=pr.second_source_simple
     have ht:=res.litH (by omega) (by omega) (by omega) rfl
     have hv:=ef0.st.iv;have hvn:=ef0.st.vn;have hav:=es.av
     have ee:n.finalSource=0:=by omega
     have vv:kind.threeCredit=0:=by omega
     unfold uct.SH uct.HighLimit at ht
     rw [hk,hr,hw,ha,ee,hi,vv] at ht
     norm_num at ht;omega
    have hfl:8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)-34-31*kind.lowAllowance<=
     (uhB D cut pole x:ℤ):=by
     have:=res.floor;have:=pr.leading_nonneg
     rcases pr.second_source_simple with he0 | he1 <;> omega
    have hval:=pay hx hpos_iv hz0 hH0 hfl hone htwo
    simp only [mul_zero,sub_zero]
    exact hval
  · -- Branch 2: cut site (dp = 0, db >= 0)
    rw [hdp]
    obtain ⟨hkc,hrc,hwc,hec⟩:=raw.paid pr
    have hg0:=raw.noG
    have hi0:=raw.low
    have hv0:=raw.three
    have hc0:uf0 4 J x=0:=by rw [hc,hg0];simp
    have hord:8*ord x f=n.secondDenominator+n.determinantRoot -
     (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection):=by
     have h1:=ef0.ord
     have h2:(2:ℤ) ^ 3=8:=by decide
     rw [h2] at h1
     exact h1
    have hu2:ord x f % 2=0:=by
     have h16:16 ∣ n.secondDenominator:=hzdiv
     omega
    have hD0:0<=ord x logf:=by have:=ef0.lo;dsimp only [logf];omega
    have ha0:0<=n.leading:=pr.leading_nonneg
    have hae:0<=n.leading-n.leading % 2:=by omega
    have h1:=mul_nonneg hD hD0
    have h2:=mul_nonneg hp hH0
    have h3:=mul_nonneg hAA hae
    have h4:=mul_nonneg (sub_nonneg.mpr hDU) ha0
    have h5:=mul_nonneg (sub_nonneg.mpr hBB) db0
    have hgoal_y:ord x y=n.finalSource:=rfl
    have hgoal_k:ord x k=n.determinantRoot:=rfl
    have hgoal_d:ord x d=n.terminalDenominator:=rfl
    have hgoal_g:ord x g=n.secondNumerator:=rfl
    have hgoal_r:ord x rv=n.firstDirection:=rfl
    have hgoal_a:ord x (ext lead)=n.leading:=rfl
    have hgoal_o:odd x=n.leading % 2:=rfl
    have hkc' : n.determinantRoot=n.leading+2*ord x db:=by omega
    have hrc' : 2*n.terminalDenominator=n.leading+ord x db:=by omega
    have hwc' : n.firstDirection=ord x db:=by omega
    rw [hi0,hv0,hgoal_y,hgoal_k,hgoal_d,hgoal_g,hgoal_r,hgoal_a,hgoal_o,hg0,hc0,hec,hkc',hrc',hwc']
    linarith only [h1,h2,h3,h4,h5]
  · -- Branch 3: pole site (db = 0, dp = 2 * dt, raw : uuB dt kind n B0 m0)
    rw [hdb,hdp] at ticket ⊢
    let dt:ℤ:=ord x (ext (planeMap T₀))
    have hdt0:0<=dt:=le_trans (by decide) raw.pos
    have ss:=raw.normalize pr
    have cop:0 < n.secondNumerator->n.secondDenominator=0:=by
     intro hp';exact pr.coprime_second.resolve_left (by omega)
    have so0:=raw.so pr 0 (by cases kind <;> decide) (by simp)
    have cc0:0<=kind.lowAllowance:=by cases kind <;> decide
    have hG16:(2:ℤ) ^ 4 ∣ n.secondNumerator:=hGdiv
    have hZ16:(2:ℤ) ^ 4 ∣ n.secondDenominator:=hzdiv
    have hord3:(2:ℤ) ^ 3*ord x f=n.secondDenominator+n.determinantRoot -
     (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection):=ef0.ord
    have hord8:8*ord x f=n.secondDenominator+n.determinantRoot -
     (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection):=by
     have h2:(2:ℤ) ^ 3=8:=by decide
     rw [h2] at hord3;exact hord3
    have hlo0 : -(ord x f % 2)<=ord x logf:=ef0.lo
    have ef':=FIj_even43 (b:=0) (u:=ord x f) (n:=ord x (f+1)) (D:=ord x logf)
     ss ⟨le_rfl,cc0⟩ (by clear * - so0 raw;have:=raw.three;omega)
     hG16 hZ16 pr.second_numerator_nonneg pr.second_denominator_nonneg cop
     pr.first_denominator_nonneg (by clear * - hord8;omega)
     hlo0 (by
      intro gp cg lf
      have hn:=FRo_even43 data x df8 hf (n:=n) rfl pr gp cg (by clear * - lf;omega)
      refine ⟨hn.1,hn.2.1,?_⟩
      have hpm:=hn.2.2
      clear * - hpm
      omega)
    have hc0:0<=uf0 4 J x:=by rw [hc];have:=pr.second_numerator_nonneg;omega
    have es':=uuC_evenSite47 ss ef' pr.second_numerator_nonneg hGdiv hc0 hc
    have hx' : xNW true kind.lowAllowance 0 0 (n.determinantRoot-2*dt)
     (2*n.terminalDenominator+n.finalSource-3*dt+dt % 2) n.finalSource
     (n.secondNumerator-n.firstDirection-dt+dt % 2)
     (n.leading-4*dt+2*(dt % 2)) n.secondNumerator (uf0 4 J x) (ord x logf):=by
     refine ⟨es',pr.second_numerator_nonneg,hc,?_⟩
     simp only [if_true]
     exact ⟨_,_,_,ef'⟩
    have res:Reserve53 (n.determinantRoot-2*dt)
     (2*n.terminalDenominator+n.finalSource-3*dt+dt % 2)
     (n.secondNumerator-n.firstDirection-dt+dt % 2) n.finalSource
     kind.threeCredit kind.lowAllowance (n.leading-4*dt+2*(dt % 2))
     n.secondNumerator (uhB D cut pole x:ℤ) (2*dt) (dt % 2):=
     ticket.fixed pr (by simpa [dt] using raw)
    let ρ' : ℤ:=(uhB D cut pole x:ℤ)+16*dt+4*(dt % 2)
    have hpos_iv' : 0 < n.secondNumerator->kind.lowAllowance+0<=n.finalSource:=by
     intro gp;have h1:=ss.pos gp;have:=ef'.st.ii;have:=ef'.st.iv;have:=ef'.st.vn
     rcases pr.second_source_simple with he0 | he1 <;>
      by_cases hi1:kind.lowAllowance=1 <;> omega
    have hz0' : n.secondNumerator=0->
     (kind.lowAllowance=1->n.finalSource=0)/\
     (n.finalSource=1->n.secondNumerator-n.firstDirection-dt+dt % 2 <
      2*n.terminalDenominator+n.finalSource-3*dt+dt % 2)/\
     2*(n.secondNumerator-n.firstDirection-dt+dt % 2)-2*kind.lowAllowance<=
      n.leading-4*dt+2*(dt % 2)/\
     n.leading-4*dt+2*(dt % 2)<=
      2*(2*n.terminalDenominator+n.finalSource-3*dt+dt % 2)+1+kind.lowAllowance:=by
     intro g0
     have az:=ss.atZero g0
     have tg:=res.tight g0
     exact ⟨ss.zero g0,az.2.1,tg.1,tg.2⟩
    have hρ0' : 0<=ρ':=by dsimp [ρ'];omega
    have hρf' : 8*(n.determinantRoot-2*dt) -
     4*(n.secondNumerator-n.firstDirection-dt+dt % 2)-34-31*kind.lowAllowance<=ρ':=by
     have:=res.floor;have:=ss.lead;dsimp [ρ']
     rcases pr.second_source_simple with he0 | he1 <;> omega
    have hone' : kind.lowAllowance=0->n.determinantRoot-2*dt=14->
     2*n.terminalDenominator+n.finalSource-3*dt+dt % 2=11->
     n.secondNumerator-n.firstDirection-dt+dt % 2=21->
     n.leading-4*dt+2*(dt % 2)=0->n.secondNumerator=16->40<=ρ':=by
     intro hi hk hr hw ha hg16
     have hpos_dt:0 < dt:=raw.pos
     have hfx:=res.fixed (by omega:0 < 2*dt)
     have hres0:=res.pos
     have hpar:=ss.parity
     have he:=ss.src
     dsimp [ρ'];omega
    have htwo' : kind.lowAllowance=0->n.determinantRoot-2*dt=14->
     2*n.terminalDenominator+n.finalSource-3*dt+dt % 2=12->
     n.secondNumerator-n.firstDirection-dt+dt % 2=22->
     n.leading-4*dt+2*(dt % 2)=2->n.secondNumerator=16->30<=ρ':=by
     intro hi hk hr hw ha hg16
     have hpos_dt:0 < dt:=raw.pos
     have hfx:=res.fixed (by omega:0 < 2*dt)
     have hres0:=res.pos
     have hpar:=ss.parity
     have he:=ss.src
     dsimp [ρ'];omega
    have hval:=pay hx' hpos_iv' hz0' hρ0' hρf' hone' htwo'
    have ha_mod:(n.leading-4*dt+2*(dt % 2)) % 2=n.leading % 2:=by omega
    have hdt_even:0<=dt-dt % 2:=by omega
    have hdt_rem:0<=dt % 2:=by omega
    have hshift_e:=mul_nonneg (sub_nonneg.mpr hTT_even) hdt_even
    have hshift_o:=mul_nonneg (sub_nonneg.mpr hTT_odd) hdt_rem
    have hgoal_y:ord x y=n.finalSource:=rfl
    have hgoal_k:ord x k=n.determinantRoot:=rfl
    have hgoal_d:ord x d=n.terminalDenominator:=rfl
    have hgoal_g:ord x g=n.secondNumerator:=rfl
    have hgoal_r:ord x rv=n.firstDirection:=rfl
    have hgoal_a:ord x (ext lead)=n.leading:=rfl
    have hgoal_o:odd x=n.leading % 2:=rfl
    rw [raw.three,hgoal_y,hgoal_k,hgoal_d,hgoal_g,hgoal_r,hgoal_a,hgoal_o]
    dsimp only [ρ',dt] at hval ha_mod hshift_e hshift_o ⊢
    rw [ha_mod] at hval
    linarith only [hval,hshift_e,hshift_o]
 have logs:DD*(∑ x ∈ sites,ord x logf)<=0:=by
  have su:terminalSupport logf ⊆ sites:=by intro x hx;simp [sites,hx]
  rw [ucW logf sites su]
  exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn df8).trans (by decide))
 have sdp:terminalSupport dp ⊆ sites:=by intro x hx;simp [sites,hx]
 have dgdp:spatialDegree dp=pole.natDegree:=by
  rw [uec (algebraMap K L) _ (plane_ne pn)];exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp [sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by
  rw [uec (algebraMap K L) _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have bd:(∑ x ∈ sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have sum:=Finset.sum_le_sum hpoint
 simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  ucW g sites sg,ucW rv sites sr,ucW k sites sk,
  ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
  urE D sites sb,osum,asum,ucW db sites sdb,ucW dp sites sdp,dgdp,dgdb] at sum
 have low:=mul_le_mul_of_nonneg_left (umP D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 rw [hg,hy,hr] at sum
 have row :
  4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+0*(D.n1:ℤ))<=
  2*D0*spatialDegree (udG p q r) +
  4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree) -
  4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R) -
  4*F*(alphaY (C A.eta) B.num B.den).natDegree +
  4*AA*(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)) +
  C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree) -
  4*GG*(524288+(B.den.natDegree:ℤ)) +
  4*(CC*(ujD D cut pole:ℤ)-BB*cut.natDegree-TT*pole.natDegree):=by
  linarith only [sum,low,charge,logs,mul_le_mul_of_nonneg_left bd hp,
   congrArg (D0 * ·) hk,congrArg (U * ·) hd]
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw [uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r),u5t (A:=A) (B:=B) (r:=r)] at qRow
 unfold uwR qDegree
 simp only [terminalCoordinates] at qRow ⊢
 push_cast
 linarith only [qRow]
/-- Ready-to-wire `Strong53` tiny-branch (`Y ≤ 4500`) pair of cuts closing BOTH `ScoreJoin60L1191` & `L1331`!
    Matches `Strong53.lean:438`'s exact inputs (only adds `pole.natDegree` already present in `Strong53.u9V`). -/
theorem strong53_zi8_g5 (data:A.TerminalData B r) (input:NativeInputs A r)
 (level:((2 ^ 4:ℕ):ℤ)=8\/16<=((2 ^ 4:ℕ):ℤ))
 (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0) (df:(J*e).derivative ≠ 0)
 (gPow:A.secondG B=J ^ (2 ^ 4)) (dPow:B.den=e ^ (2 ^ 4))
 (hpower:xUC data 4)
 (f:EL) (fn:f ≠ 0) (hf:rho data=f ^ 8) (df8:rationalDerivative f ≠ 0)
 (cut pole T₀ : K[X]) (cn:cut ≠ 0) (pn:pole ≠ 0) (tn:T₀ ≠ 0) (moved:um0 data cut pole T₀) :
 uwR 17 0 22 10 5 0 7 1 2 2 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (-32*cut.natDegree-15*pole.natDegree)/\
 uwR 500 0 500 165 120 (-99) 137 59 56 43 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (7*(ujD D cut pole:ℚ)-587*cut.natDegree-274*pole.natDegree):=by
 have bill:=sum75_dt data input level J e Jn en df gPow dPow hpower f fn hf df8 cut pole T₀ cn pn tn moved
 refine ⟨?_,?_⟩
 ·have t:=bill 17 22 10 5 0 7 1 2 2 16 0 32 15
   (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun hx _ _ _ _ _ _ => by linarith only [xJM hx])
  simpa using t
 ·have t:=bill 500 500 165 120 (-99) 137 59 56 43 344 7 587 274
   (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun hx hpos hz hρ0 hρf hone htwo =>
    by linarith only [q3_500_site hx hpos hz hρ0 hρf hone htwo])
  simpa using t
end GlobalSum
end ProximityPrize.SubmissionBinaryLower.T60
