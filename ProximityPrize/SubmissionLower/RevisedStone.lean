import ProximityPrize.SubmissionLower.Sky096
import ProximityPrize.SubmissionLower.Arc005
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 100000
section
section
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def amv(p:ℚ):=
 if p≤μ then ρ*(p-μ) else if p≤Λ then ρ*(p-μ)/(1-p) else p-μ
def aDc(p:ℚ):=η₀*max (p-Λ) 0
def ajE(p:ℚ):=max (μ-p) 0
theorem average{p:ℚ}(hl:0≤p)(hp:p≤1):
  ρ*(p-μ)≤(1-p)*amv p+p*aDc p:=by
 unfold amv aDc
 split_ifs with h h'
 · rw[max_eq_right (by linarith:p-Λ≤0)]
   nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
 · rw[max_eq_right (by linarith:p-Λ≤0),mul_div_cancel₀ _ (by linarith:1-p≠0)]
   linarith
 · rw[max_eq_left (by linarith:0≤p-Λ)]
   nlinarith [mul_nonneg (by linarith:0≤p-Λ) (by linarith:0≤η₀*p-(p-μ))]
theorem rGU{p:ℚ}(h:p≤μ):amv p= -ρ*ajE p:=by
 rw[amv,ite_eq_left h,ajE,max_eq_left (by linarith:0≤μ-p)]
 ring
theorem rGS(p:ℚ):amv p≤p-μ+Λ*ajE p:=by
 by_cases h:p≤μ
 · rw[rGU h,ajE,max_eq_left (by linarith:0≤μ-p)]
   linarith
 rw[ajE,max_eq_right (by linarith:μ-p≤0),mul_zero,add_zero,amv,ite_eq_right h]
 split_ifs with h'
 · rw[div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤p-μ) (by linarith:0≤Λ-p)]
 · exact le_rfl
theorem rGT{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:p≤t):
  (1-t)*amv p≤ρ*(t-μ):=by
 unfold amv
 split_ifs with h h'
 · have hn:=mul_nonpos_of_nonneg_of_nonpos (by linarith:0≤1-t)
    (by linarith:ρ*(p-μ)≤0)
   linarith
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   linarith
 · linarith
theorem rGV{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:t≤p):
  (1-t)*amv p≤α₀*(p-μ)-(Λ-μ)*(t-μ):=by
 unfold amv
 split_ifs with h h'
 · have:p=μ:=by linarith
   have:t=μ:=by linarith
   subst p t
   norm_num
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤Λ-p) (by linarith:0≤p-t)]
 · nlinarith [mul_nonneg (by linarith:0≤t-μ) (by linarith:0≤p-Λ)]
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{x r y l u a c v t:ℚ}
theorem rHm(hx:0≤x)(hx':x≤806/10000)
  (hl:0≤l)(hl':l≤156/1000)
  (h:μ-x-l-(μ-y-((γ₀+x)*μ+r)-(Λ*l+u))≤κ₀*(μ-x-l-450/N₀)^2+ε₀):
  r+u<405/1000*x-y+2*κ₀*l*x:=by
 linarith only[h,hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem rGZ(hx:0≤x)(ha:0≤a)(ha':a≤156/1000)
  (hv:(137109/262144)*v≤(γ₀+x)*(a-v))(hc:c≤r+v-ρ*a):
  c≤r+203/1000*x:=by
 have hp:0<α₀+x:=by linarith
 apply(mul_le_mul_iff_right₀ hp).mp
 linarith only[hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
  mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem rHo(hx:0≤x)(hy:0≤y)
  (hr:r<405/1000*x-y)(ht:(γ₀+x)*(t-μ)≤r):t≤Λ:=by
 by_contra! hn
 linarith only[hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
  (by linarith:0≤γ₀+x)]
theorem rGY(hx:0≤x)(hx':x≤806/10000)(hy:0≤y)
  (hr:r<405/1000*x-y)(hm:μ≤t)(ht:(γ₀+x)*(t-μ)≤r)
  (hc:(1-t)*c≤α₀*r+((137109/262144)*ρ-(Λ-μ)*(γ₀+x))*(t-μ)):
  c≤r+203/1000*x:=by
 have h:t≤Λ:=rHo hx hy hr ht
 have hs:0<γ₀+x:=by linarith
 have h0:0≤r:=le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
 have h1:0≤(137109/262144)*ρ-(Λ-μ)*(γ₀+x):=by linarith
 have h2:(γ₀+x)*(1-t)*c≤ρ*(α₀+x)*r:=by
  linarith only[mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
 have h3:ρ*(α₀+x)≤3/2*((γ₀+x)*(1-t)):=by linarith only[hx,hy,hr,ht]
 have h4:c≤3/2*r:=by
  apply(mul_le_mul_iff_right₀ (mul_pos hs (by linarith:0<1-t))).mp
  linarith only[h2,mul_le_mul_of_nonneg_right h3 h0]
 linarith
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def mdH(s:Finset ι):ℚ:=s.card/N₀
def part(s:Finset ι)(f:ι→ℚ):ℚ:=(∑i∈s,f i)/N₀
theorem rG1(s:Finset ι):0≤ mdH s:=by unfold mdH;positivity
theorem rG2(h:s⊆b):mdH (b \ s)=mdH b-mdH s:=by
 unfold mdH
 rw[card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem rHf(h:s⊆b)(f:ι→ℚ):part (b \ s) f=part b f-part s f:=by
 unfold part
 rw[sum_sdiff_eq_sub h,sub_div]
theorem rHb(s:Finset ι)(q:ℚ):part s (fun _=>q)=mdH s*q:=by
 unfold part mdH
 rw[sum_const,nsmul_eq_mul]
 ring
theorem rG9(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i+g i)=part s f+part s g:=by
 unfold part
 rw[sum_add_distrib,add_div]
theorem rHg(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i-g i)=part s f-part s g:=by
 unfold part
 rw[sum_sub_distrib,sub_div]
theorem rHd(s:Finset ι)(q:ℚ)(f:ι→ℚ):
  part s (fun i=>q*f i)=q*part s f:=by
 unfold part
 rw[←mul_sum,mul_div_assoc]
theorem rHc(h:∀i∈s,f i≤g i):part s f≤part s g:=
 div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset(h:s⊆b)(hf:∀i∈b,0≤f i):part s f≤part b f:=
 div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _=>hf i hi) (by norm_num)
theorem rHe(h:∀i∈s,0≤f i):0≤part s f:=
 div_nonneg (sum_nonneg h) (by norm_num)
theorem rHa(h:∀i∈s,f i=g i):part s f=part s g:=by
 unfold part
 rw[sum_congr rfl h]
theorem rHh(p:ι→ℚ){k:ℕ}(hk:0<k)(h:k≤b.card):
  ∃s⊆b,s.card=k∧ ∃t:ℚ,(∀i∈s,p i≤t)∧(∀i∈b \ s,t≤p i):=by
 obtain⟨s,hs,hmin⟩:=exists_min_image (b.powersetCard k) (fun r=> ∑i∈r,p i)
  (powersetCard_nonempty.mpr h)
 obtain⟨hs,hk'⟩:=mem_powersetCard.mp hs
 obtain⟨j,hj,hmax⟩:=exists_max_image s p (card_pos.mp (by omega))
 refine⟨s,hs,hk',p j,hmax,fun i hi=> ?_⟩
 obtain⟨hib,his⟩:=mem_sdiff.mp hi
 have hi':i∉s.erase j:=fun ht=>his (mem_of_mem_erase ht)
 have ht:insert i (s.erase j)∈b.powersetCard k:=by
  apply mem_powersetCard.mpr
  refine⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
  rw[card_insert_of_notMem hi',card_erase_of_mem hj]
  omega
 specialize hmin _ ht
 rw[sum_insert hi'] at hmin
 linarith [sum_erase_add s p hj]
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem rHi(h:mdH b≤228/1000)(hf:∀i∈b,0≤f i):
  ∃s⊆b,mdH s≤156/1000∧η₀*part b f≤part s f:=by
 by_cases hb:b.card=0
 · rw[card_eq_zero.mp hb] at *
   exact⟨∅,Subset.rfl,by norm_num[mdH],by simp[part]⟩
 let k:=(681*b.card+999)/1000
 have hk:0<k:=by unfold k;omega
 obtain⟨s,hs,hc,t,hs',ho'⟩:=rHh (fun i=> -f i) hk (b:=b) (by unfold k;omega)
 have hs1:681*b.card≤1000*s.card:=by unfold k at hc;omega
 have hs2:1000*s.card≤681*b.card+999:=by unfold k at hc;omega
 have hs3:681*(b.card:ℚ)≤1000*s.card:=by exact_mod_cast hs1
 have hs4:1000*(s.card:ℚ)≤681*b.card+999:=by exact_mod_cast hs2
 have hq:η₀*mdH b≤ mdH s:=by unfold mdH;linarith
 refine⟨s,hs,by unfold mdH at *;linarith,?_⟩
 let r:=max (-t) 0
 have h1:part s (fun _=>r)≤part s f:=rHc fun i hi=>
  max_le (by linarith [hs' i hi]) (hf i (hs hi))
 have h2:part (b \ s) f≤part (b \ s) (fun _=>r):=rHc fun i hi=>
  le_max_of_le_left (by linarith [ho' i hi])
 rw[rHb] at h1
 rw[rHb,rHf hs,rG2 hs] at h2
 linarith only[h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _:0≤r)]
def hot(p:ι→ℚ)(b:Finset ι):=b.filter fun i=>Λ<p i
theorem rHk(h:mdH (hot p b)≤228/1000):
  ∃s⊆b,mdH s≤156/1000∧Λ*mdH s+part b (fun i=>aDc (p i))≤part s p:=by
 let f (i:ι):=p i-Λ
 have hh:∀i∈hot p b,0≤f i:=
  fun i hi=>sub_nonneg.mpr (mem_filter.mp hi).2.le
 obtain⟨s,hs,hs',hf⟩:=rHi h hh
 refine⟨s,hs.trans (filter_subset _ _),hs',?_⟩
 have he:part (hot p b) f=part b (fun i=>max (p i-Λ) 0):=by
  unfold part hot f
  rw[sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs with h'
  · exact(max_eq_left (by linarith:0≤p i-Λ)).symm
  · exact(max_eq_right (by linarith:p i-Λ≤0)).symm
 rw[he] at hf
 unfold f at hf
 rw[rHg,rHb] at hf
 unfold aDc
 rw[rHd]
 linarith
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
variable{x r y t:ℚ}
 (hs:s⊆b)(hc:mdH s=(137109/262144))(ho:mdH (b \ s)=γ₀+x)
 (hr:part (b \ s) (fun i=>p i-μ)=r)
 (hl:∀i∈s,p i≤t)(hh:∀i∈b \ s,t≤p i)
 (hx:0≤x)(hx':x≤806/10000)(hy:0≤y)(hr':r<405/1000*x-y)
include hs hc ho hr hl hh hx
theorem rG6(ht:t≤μ)(ha:part b (fun i=>ajE (p i))≤156/1000):
  part b (fun i=>amv (p i))≤r+203/1000*x:=by
 let L i:=ajE (p i)
 let C i:=amv (p i)
 have h1:part s (fun _=>μ-t)≤part s L:=
  rHc fun i hi=>le_max_of_le_left (by linarith [hl i hi])
 have h2:part (b \ s) L≤part (b \ s) (fun _=>μ-t):=
  rHc fun i hi=>max_le (by linarith [hh i hi]) (by linarith)
 rw[rHb,hc] at h1
 rw[rHb,ho] at h2
 have he:part s C=part s (fun i=> -ρ*L i):=
  rHa fun i hi=>rGU ((hl i hi).trans ht)
 rw[rHd] at he
 have hg:part (b \ s) C≤part (b \ s) (fun i=>p i-μ+Λ*L i):=
  rHc fun i _=>rGS _
 rw[rG9,hr,rHd,rHf hs C] at hg
 apply rGZ (a:=part b L) (v:=part (b \ s) L) hx
  (rHe fun _ _=>le_max_right _ _) ha
 · linarith only[rHf hs L,h2,mul_le_mul_of_nonneg_left h1
    (by linarith:0≤γ₀+x),congrArg (fun q=>(γ₀+x)*q) (rHf hs L)]
 · change part b C≤_
   linarith only[he,hg,rHf hs L]
include hx' hy hr' in
theorem rG3(ht:μ≤t):
  part b (fun i=>amv (p i))≤r+203/1000*x:=by
 have hm:part (b \ s) (fun _=>t-μ)≤part (b \ s) (fun i=>p i-μ):=
  rHc fun i hi=>sub_le_sub (hh i hi) le_rfl
 rw[rHb,ho,hr] at hm
 have h:=rHo hx hy hr' hm
 have h1:part s (fun i=>(1-t)*amv (p i))≤part s (fun _=>ρ*(t-μ)):=
  rHc fun i hi=>rGT ht h (hl i hi)
 have h2:part (b \ s) (fun i=>(1-t)*amv (p i)) ≤
   part (b \ s) (fun i=>α₀*(p i-μ)-(Λ-μ)*(t-μ)):=
  rHc fun i hi=>rGV ht h (hh i hi)
 rw[rHd,rHb,hc] at h1
 rw[rHd,rHg,rHd,hr,rHb,ho,rHf hs] at h2
 apply rGY hx hx' hy hr' ht hm
 linarith only[h1,h2]
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def Pass(w b:Finset ι)(p:ι→ℚ):Prop:=
 ∀s⊆b,s.card=137109→ ∀m⊆w \ b,
  mdH m-(part s p+part m p)≤κ₀*(mdH m-450/N₀)^2+ε₀
def score(w b:Finset ι)(p:ι→ℚ):=
 part b (fun i=>amv (p i))+part (w \ b) (fun i=>aDc (p i))
theorem dQ1(hw:w.card=262144)(hb:b⊆w)
  (hmin:178276≤b.card)(hmax:b.card≤199401)
  (ha:part w (fun i=>ajE (p i))≤156/1000)
  (hh:mdH (hot p w)≤228/1000)
  (hy:part w p≤μ)(htest:Pass w b p):
  score w b p<Λ*(μ-mdH (w \ b))-(μ-part w p):=by
 obtain⟨s,hs,hs',t,hl,hh'⟩:=rHh p (b:=b)
  (by norm_num:0<137109) (by omega)
 let x:=μ-mdH (w \ b)
 let y:=μ-part w p
 let r:=part (b \ s) (fun i=>p i-μ)
 have hw':mdH w=1:=by norm_num[mdH,hw]
 have hc:mdH s=(137109/262144):=by norm_num[mdH,hs']
 have hx:0≤x:=by
  unfold x
  rw[rG2 hb,hw']
  unfold mdH
  linarith [show(178276:ℚ)≤b.card by exact_mod_cast hmin]
 have hx':x≤806/10000:=by
  unfold x
  rw[rG2 hb,hw']
  unfold mdH
  linarith [show(b.card:ℚ)≤199401 by exact_mod_cast hmax]
 have ho:mdH (b \ s)=γ₀+x:=by
  unfold x
  rw[rG2 hb,hw',rG2 hs,hc]
  ring
 have hr:part (b \ s) p=(γ₀+x)*μ+r:=by
  unfold r
  rw[rHg,rHb,ho]
  ring
 have he (d:Finset ι) (hd:d⊆w \ b) (hd':mdH d≤156/1000)
   (u:ℚ)(hu:Λ*mdH d+u≤part d p):
   r+u<405/1000*x-y+2*κ₀*mdH d*x:=by
  have hm:=htest s hs hs' _ (sdiff_subset (t:=d))
  rw[rG2 hd,rHf hd,rHf hb] at hm
  rw[rHf hs] at hr
  apply rHm hx hx' (rG1 _) hd'
  rw[show μ-x=mdH (w \ b) by unfold x;ring,show μ-y=part w p by unfold y;ring]
  linarith only[hm,hr,hu]
 have hr':r<405/1000*x-y:=by
  have hr0:=he ∅ (empty_subset _) (by norm_num[mdH]) 0 (by simp[part,mdH])
  simpa[mdH] using hr0
 have hc':part b (fun i=>amv (p i))≤r+203/1000*x:=by
  rcases le_total t μ with ht|ht
  · exact rG6 hs hc ho (r:=r) rfl hl hh' hx ht
     ((part_subset hb (fun _ _=>le_max_right _ _)).trans ha)
  · exact rG3 hs hc ho (r:=r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
 have hhot:mdH (hot p (w \ b))≤228/1000:=by
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
 obtain⟨d,hd,hd',hu⟩:=rHk hhot
 have hr2:=he d hd hd' _ hu
 change part b _+part (w \ b) _<Λ*x-y
 linarith only[hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem second(hw:w.card=262144)
  (h2:47866/100000≤part w (fun i=>2*p i-(p i)^2))
  (a:ℚ):
  part w (fun i=>(p i-a)^2)≤(2-2*a)*part w p+a^2-47866/100000:=by
 have h:=rHa (s:=w) (f:=fun i=>(p i-a)^2)
  (g:=fun i=>(2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _=>by ring)
 rw[h,rHg,rG9,rHd,rHb,show mdH w=1 by norm_num[mdH,hw]]
 linarith
theorem kBC(hw:w.card=262144)(hy:part w p≤μ)
  (h2:47866/100000≤part w (fun i=>2*p i-(p i)^2)):
  part w (fun i=>ajE (p i))≤156/1000∧mdH (hot p w)≤228/1000:=by
 constructor
 · have h:part w (fun i=>(8/10)*ajE (p i))≤part w (fun i=>(p i-(μ+1/5))^2):=by
    apply rHc
    intro i _
    unfold ajE
    rcases le_total 0 (μ-p i) with hi|hi
    · rw[max_eq_left hi]
      linarith only[sq_nonneg (p i-μ+1/5)]
    · rw[max_eq_right hi,mul_zero]
      exact sq_nonneg _
   rw[rHd] at h
   linarith only[hy,h,second hw h2 (μ+1/5)]
 · have h:part (hot p w) (fun _=>(Λ-21/100)^2)≤part w (fun i=>(p i-21/100)^2):=by
    apply le_trans _ (part_subset (filter_subset (fun i=>Λ<p i) w) (fun _ _=>sq_nonneg _))
    apply rHc
    intro i hi
    exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
   rw[rHb] at h
   linarith only[hy,h,second hw h2 (21/100)]
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
 wt : «Z» → ℚ
 nonneg:∀z∈c,0≤wt z
 atom:∀z∈c,wt z≤1/20000
 mass: ∑z∈c,wt z=1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const(a:ℚ):d.expect (fun _=>a)=a:=by
 rw[expect,←sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
 simp only[expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
 simp only[expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
 rw[expect,expect,mul_sum]
 apply sum_congr rfl
 intro i _
 ring
theorem mono(h:∀z∈c,f z≤g z):d.expect f≤d.expect g:=
 sum_le_sum fun z hz=>mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict(h:∀z∈c,f z<g z):d.expect f<d.expect g:=by
 have he:∃z∈c,0<d.wt z:=by
  by_contra! hn
  have:(∑z∈c,d.wt z)≤0:=sum_nonpos hn
  linarith [d.mass]
 obtain⟨z,hz,hp⟩:=he
 exact sum_lt_sum (fun i hi=>mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
  ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
  d.expect (fun z=>part s (F z))=part s (fun i=>d.expect (fun z=>F z i)):=by
 unfold part expect
 simp only[div_eq_mul_inv,←mul_assoc,mul_sum]
 rw[←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def am5(i:ι):=d.expect (fun z=>if i∈b z then 0 else 1)
theorem domain(i:ι):0≤d.am5 b i∧d.am5 b i≤1:=by
 unfold am5
 constructor
 · conv_lhs=>rw[←d.const 0]
   apply d.mono
   intro z _
   split<;>simp
 · conv_rhs=>rw[←d.const 1]
   apply d.mono
   intro z _
   split<;>simp
theorem missing(s:Finset ι)(f:ι→ℚ):
  d.expect (fun z=>part (s \ b z) f)=part s (fun i=>d.am5 b i*f i):=by
 let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
 have he (z : «Z») : part (s \ b z) f = part s (F z) := by
  have he':s \ b z=s.filter (fun i=>i∉b z):=by ext;simp
  unfold part F
  rw[he',sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h:i∈b z<;>simp[h]
 simp_rw [he]
 rw[d.exchange]
 apply rHa
 intro i _
 unfold F am5
 rw[d.mul,mul_comm]
theorem count(s:Finset ι):
  d.expect (fun z=>mdH (s \ b z))=part s (d.am5 b):=by
 simpa only[rHb,mul_one] using d.missing b s (fun _=>1)
theorem rG4(s:Finset ι)(h:∀z∈c,b z⊆s)(f:ι→ℚ):
  d.expect (fun z=>part (b z) f)=part s (fun i=>(1-d.am5 b i)*f i):=by
 have he:d.expect (fun z=>part (b z) f) =
   d.expect (fun z=>part s f-part (s \ b z) f):=by
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw[rHf (h i hi)]
  ring
 rw[he,d.sub,d.const,d.missing,←rHg]
 apply rHa
 intro i _
 ring
end Law
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure rGL (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
 size:w.card=262144
 contained:∀z∈c,b z⊆w
 many:∀z∈c,178276≤(b z).card
 few:∀z∈c,(b z).card≤199401
 pair:∀z∈c, ∀y∈c,y≠z→(b z ∩ b y).card≤136659
namespace rGL
variable(h:rGL c w b)(d:Law c)
include h
theorem mean:part w (d.am5 b)≤μ:=by
 rw[←d.count,←d.const μ]
 apply d.mono
 intro z hz
 unfold mdH
 rw[card_sdiff_of_subset (h.contained z hz),h.size]
 have hc:(262144-(b z).card:ℕ)≤83868:=by have:=h.many z hz;omega
 linarith [show(((262144-(b z).card:ℕ):ℚ))≤83868 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
  47866/100000≤ mdH (w \ b z)+part (b z) (d.am5 b):=by
 classical
 have h0:d.expect (fun y=>(125485/262144)-(if y=z then (125485/262144) else 0)) ≤
   d.expect (fun y=>mdH (w \ b z)+mdH (b z \ b y)):=by
  apply d.mono
  intro y hy
  split_ifs with e
  · linarith [rG1 (w \ b z),rG1 (b z \ b y)]
  · have hm:=card_sdiff_add_card_inter (b z) (b y)
    have hi:=h.pair z hz y hy e
    have ht:=h.contained z hz
    have he:125485≤(w \ b z).card+(b z \ b y).card:=by
     rw[card_sdiff_of_subset ht,h.size]
     omega
    have he':(125485:ℚ)≤((w \ b z).card:ℚ)+(b z \ b y).card:=by exact_mod_cast he
    unfold mdH
    linarith
 have he:d.expect (fun y=>if y=z then (125485/262144) else 0)=d.wt z*((125485/262144)):=by
  simp[Law.expect,mul_ite,hz]
 rw[d.sub,d.const,he,d.add,d.const,d.count] at h0
 linarith [d.atom z hz]
theorem rHp:47866/100000≤part w (fun i=>2*d.am5 b i-(d.am5 b i)^2):=by
 have he:d.expect (fun _=>47866/100000) ≤
   d.expect (fun z=>mdH (w \ b z)+part (b z) (d.am5 b)):=
  d.mono fun _ hz=>h.row d hz
 rw[d.const,d.add,d.count,d.rG4 b w h.contained,←rG9] at he
 apply he.trans
 apply rHc
 intro i _
 exact le_of_eq (by ring)
end rGL
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible(h:rGL c w b)(d:Law c)(test:∀z∈c,Pass w (b z) (d.am5 b)):False:=by
 obtain⟨ha,hh⟩:=kBC h.size (h.mean d) (h.rHp d)
 have he:d.expect (fun z=>score w (b z) (d.am5 b)) <
   d.expect (fun z=>Λ*(μ-mdH (w \ b z))-(μ-part w (d.am5 b))):=
  d.strict fun z hz=>dQ1 h.size (h.contained z hz) (h.many z hz)
   (h.few z hz) ha hh (h.mean d) (test z hz)
 unfold score at he
 rw[d.add,d.rG4 b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
  d.count,←rG9] at he
 have hl:part w (fun i=>ρ*(d.am5 b i-μ)) ≤
   part w (fun i=>(1-d.am5 b i)*amv (d.am5 b i)+d.am5 b i*aDc (d.am5 b i)):=
  rHc fun i _=>average (d.domain b i).1 (d.domain b i).2
 rw[rHd,rHg,rHb,show mdH w=1 by norm_num[mdH,h.size]] at hl
 linarith only[he,hl]
end abk.r5m
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.r5m
open Finset
open scoped Classical
local notation "μ" => (83868 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178276 / 262144 : ℚ)
local notation "γ₀" => (178276 / 262144 - 137109 / 262144 : ℚ)
local notation "κ₀" => (131072 / 264237 : ℚ)
local notation "η₀" => (178276 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force(h:rGL c w b)(d:Law c)
  (he:∀z∈c, ∀T⊆w, ∀e:ℕ,e+137109≤T.card→(T \ b z).card=e →
   d.expect (fun y=>((e-(T \ b y).card:ℕ):ℚ))/N₀≤κ₀*((e:ℚ)/N₀-450/N₀)^2+ε₀):
  False:=by
 apply impossible h d
 intro z hz s hs hc m hm
 have hd:Disjoint s m:=disjoint_left.mpr fun _ hi hj=>(mem_sdiff.mp (hm hj)).2 (hs hi)
 have ht:s ∪ m⊆w:=union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
 have hm':(s ∪ m) \ b z=m:=by
  ext i
  rw[mem_sdiff,mem_union]
  constructor
  · rintro ⟨hi|hi,hh⟩
    · exact(hh (hs hi)).elim
    · exact hi
  · intro hi
    exact⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
 refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw[card_union_of_disjoint hd,hc];omega)
  (by rw[hm']))
 have hu:=d.mono (f:=fun y=>(m.card:ℚ)-((s ∪ m) \ b y).card)
  (g:=fun y=>((m.card-((s ∪ m) \ b y).card:ℕ):ℚ)) (by
   intro y _
   by_cases hi:((s ∪ m) \ b y).card≤ m.card
   · rw[Nat.cast_sub hi]
   · exact(sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
 rw[d.sub,d.const] at hu
 apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
 have he':=d.count b (s ∪ m)
 unfold mdH at he'
 simp only[div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
 have hpart:part (s ∪ m) (d.am5 b)=part s (d.am5 b)+part m (d.am5 b):=by
  unfold part
  rw[sum_union hd,add_div]
 rw[sub_div,←hpart,←he']
 unfold mdH
 exact le_of_eq (by ring)
end abk.r5m
end
end
section
noncomputable section
namespace abk.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open r5m
namespace Weights
variable(W:Weights c j w P L)
def r5E(hp:0<W.total)(ha:∀z∈c,20000*W.m z≤W.total):Law c where
 wt z:=W.m z/W.total
 nonneg z hz:=div_nonneg (W.pos z hz) hp.le
 atom z hz:=(div_le_iff₀ hp).mpr (by linarith [ha z hz])
 mass:=by
  simp only[div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ hp.ne'
theorem r5C(hp:0<W.total)(ha:∀z∈c,20000*W.m z≤W.total)
  {g:R}{n:ℕ}(hg:g∉P)(hc:abo w n g)
  (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ afE (j z) (t z)) :
  (W.r5E hp ha).expect (fun z=>(t z:ℚ))*W.total≤n+1:=by
 rw[Law.expect,sum_mul]
 refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
 apply sum_congr rfl
 intro z _
 change W.m z/W.total*(t z:ℚ)*W.total=_
 field_simp
theorem r5D{a m n q:ℕ}{u M:ℚ}(ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (hq:q≤83868)(ht:264237*(a:ℚ)≤M)(hu:0≤u)
  (he:u*M≤ ↑(q*m+aj0.j4M (q-min q 450)*n)+1):
  u/262144≤131072/264237*((q:ℚ)/262144-450/262144)^2+1/81000:=by
 have ha':(1:ℚ)≤a:=by exact_mod_cast ha
 have hh:4*(q*m+aj0.j4M (q-min q 450)*n)≤4*(83868*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a):=by
  rw[mul_add,←mul_assoc 4 (aj0.j4M (q-min q 450)),mul_comm 4 (aj0.j4M (q-min q 450))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
   (Nat.mul_le_mul (aj0.span_le (q-min q 450)) hn)
 have hh':4*((q:ℚ)*m+aj0.j4M (q-min q 450)*(n:ℚ)) ≤
   4*(83868*(10*(a:ℚ)))+ ((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)*(2*a):=by exact_mod_cast hh
 have lower:((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)≤((q:ℚ)-450)^2:=by
  rcases le_total q 450 with h|h
  · rw[min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
    exact sq_nonneg _
  · rw[min_eq_right h,Nat.cast_sub h,pow_two]
    norm_num
 have lm:=mul_le_mul_of_nonneg_right lower (by positivity:(0:ℚ)≤2*a)
 push_cast at he
 apply(mul_le_mul_iff_right₀ (show 0<(a:ℚ) by positivity)).mp
 linarith only[ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
  mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (sq_nonneg ((q:ℚ)-450))]
end Weights
end abk.Geometry
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open r5m aj0
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem Weights.r5p(W:Weights c j w P 262144)(h:rGL c S A)
  (ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (htot:264237*(a:ℚ)≤W.total)(ha':∀z∈c,20000*W.m z≤W.total)
  (v r:ι→k)(hv:Function.Injective v)(hv':∀i∈S,v i≠0)
  (hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (lAZ 136659 v r B G i)=0↔i∈A z)
  (hc:abo w n B)(hg:∀l≤136659,abo w (m+l*n) (G l)):False:=by
 have hp:0<W.total:=lt_of_lt_of_le (by positivity) htot
 let D:=W.r5E hp ha'
 apply r5m.force h D
 intro z hz T ht e hs he'
 obtain⟨g,hg',hc',ho⟩:=rGN.rHn v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
 have hq:e≤83868:=by
  have hsmall:T \ A z⊆S \ A z:=by
   intro x hx
   exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hbound:=card_le_card hsmall
  rw[he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
  have hmany:=h.many z hz
  omega
 let t (y : «Z») := e - (T \ A y).card
 have hd:0≤D.expect (fun y=>(t y:ℚ)):=
  sum_nonneg fun i hi=>mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
 exact r5D ha hm hn hq htot hd (W.r5C hp ha' hg' hc' t
  (fun y _=>(Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end abk.Geometry
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.r5n
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
theorem rG8(hg:Packet r g t a)(hd:a≤136659)
  {y:K}(hz:z∈t)(hy:y∈t)(hne:y≠z):
  (marks r (g z) ∩ marks r (g y)).card≤136659:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem rGW(hg:Packet r g t a)(hd:a≤136659):
  ∃y:K, ∀z∈t,z≠y→(marks r (g z)).card≤199401:=by
 by_cases h:∃y∈t,199401<(marks r (g y)).card
 · obtain⟨y,hy,hμ⟩:=h
   refine⟨y,fun z hz hne=> ?_⟩
   have hp:=rG8 hg hd hy hz hne
   have hs:=card_le_univ (marks r (g y) ∪ marks r (g z))
   rw[IRSProfile.card_index] at hs
   have ht:=card_union_add_card_inter (marks r (g y)) (marks r (g z))
   omega
 push Not at h
 exact⟨0,fun z hz _=>h z hz⟩
end abk.a5m.Orbit.r5n
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.r5n
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end abk.a5m.Orbit.r5n
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.r5n
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end abk.a5m.Orbit.r5n
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.r5n
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
abbrev rGQ:=Option (Fin (136659+1))
def rHq(m n:ℕ):rGQ→ℕ
 | none=>n
 | some l=>m+l.val*n
def rHl(l:ℕ):rGQ:=some ⟨min l 136659,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem rHj(m n:ℕ)(l:ℕ):rHq m n (rHl l)≤ m+l*n:=by
 simp only[rHl,rHq]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end abk.a5m.Orbit.r5n
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.r5n
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
end abk.a5m.Orbit.r5n
end
end
end
end
section
noncomputable section
namespace ahk.Geo.baE.gip
set_option backward.isDefEq.respectTransparency false
section
open abk.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Polynomial Classical
open r5n
def Agreement(g:a5j)(s:K)(t:Finset K)(h:ℕ):Prop:=
 ∃(r:I→K) (U V:Polynomial K) (F:a5j) (a:ℕ),
  Chord r g t U V F a s∧(∀z∈t,178276≤(marks r (g z)).card) ∧
  (a+891≤U.natDegree∧(1145≤U.natDegree+a∨a+1097≤U.natDegree))∧h≤U.natDegree+a∧U.natDegree≤a+h
def embed:Polynomial K →+* Ω:=
 (algebraMap dVZ Ω).comp ((algebraMap (Polynomial a6C.L) dVZ).comp
  (Polynomial.mapRingHom (algebraMap K a6C.L)))
theorem embed_injective:Function.Injective embed:=
 (algebraMap dVZ Ω).injective.comp ((IsFractionRing.injective _ _).comp
  (Polynomial.map_injective _ (algebraMap K a6C.L).injective))
variable{r:I→K}{g:a5j}{t u:Finset K}{a d h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
abbrev embedK:K →+* Ω:=embed.comp Polynomial.C
def offset (i : I) : Ω := embedK (P1.node i) - embed Polynomial.X
theorem r5t:Function.Injective offset:=
 fun _ _ he↦P1.node.injective (embedK.injective (sub_left_inj.mp he))
theorem nsH(i:I):offset i≠0:=
 sub_ne_zero.mpr (fun h↦Polynomial.X_ne_C _ (embed_injective h.symm))
def hFF(x:K→σ→Ω)(g:a5j)(u:Finset K)
  (B:MvPolynomial σ Ω)(G:ℕ→MvPolynomial σ Ω)(d:ℕ):=
 ∀z∈u, ∀l≤d,eval (x z) (G l)=eval (x z) B^l*embed (Polynomial.hasseDeriv l (g z))
theorem hFF.test(q:hFF x g u B G d)(hz:z∈u)(hd:(g z).natDegree≤d)(i:I):
  eval (x z) (lAZ d offset (embedK ∘ r) B G i) =
   eval (x z) B^d*embedK (Polynomial.eval (P1.node i) (g z)-r i):=by
 have hh:=congrArg embed (kZ0 (g z) (P1.node i) d hd)
 simp only[map_sum,map_mul,map_pow,map_sub] at hh
 rw[lAZ,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
 congr 1
 · change _=_*embed _
   rw[hh,Finset.mul_sum]
   refine sum_congr rfl fun l hl↦ ?_
   have hj:=Nat.le_of_lt_succ (mem_range.mp hl)
   rw[map_mul,eval_C,map_mul,map_pow,q z hz l hj,←mul_assoc _ _ (embed _)]
   let b:=eval (x z) B
   have ht:b^(d-l)*b^l=b^d:=by rw[←pow_add,Nat.sub_add_cancel hj]
   rw[ht]
   unfold offset embedK
   simp only[RingHom.comp_apply]
   ring
 · rw[mul_comm]
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}
theorem hFF.screen(hg:Agreement g s t h)(hd:h≤5588)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hB:abo v 2 B)(hG:∀l≤136659,abo v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (W:Weights u x v P 262144):W.total<264248:=by
 by_contra! hw
 obtain⟨r,U,V,F,a,H,hfull,hdeg⟩:=hg
 have hcap:131071+U.natDegree-a≤136659:=by omega
 obtain⟨y,hy⟩:=rGW H.toPacket hcap
 let c:=u.filter fun z=>z≠y
 have hu:c⊆u:=filter_subset _ _
 have h:abk.r5m.rGL c univ (fun z=>marks r (g z)):=by
  refine⟨by rw[card_univ,IRSProfile.card_index],fun _ _=>subset_univ _,
   fun z hz=>hfull _ (hs (hu hz)),fun z hz=>hy z (hs (hu hz)) (mem_filter.mp hz).2,
   fun z hz z' hz' hne=>rG8 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
 have hL (z:K):abo v 10 (MvPolynomial.X i-C (x z i)):=
  ((abo.var (w:=v) _).mono hi).sub ((abo.const _).mono (Nat.zero_le _))
 let D:=W.trim hu
 have ht:264237*(↑(1:ℕ):ℚ)≤D.total:=by
  have hq:=W.ank hu (by decide) (hv y) (hL y) (by
   intro z hz hu'
   have hzy:z=y:=by
    by_contra hne
    exact hu' (mem_filter.mpr ⟨hz,hne⟩)
   rw[map_sub,eval_X,eval_C,hzy,sub_self])
  change W.total-((↑(10:ℕ):ℚ)+1)≤D.total at hq
  norm_num at hq ⊢
  linarith only[hw,hq]
 have ha (z:K) (hz:z∈c):20000*D.m z≤D.total:=by
  have he:=D.atom (by decide) (hv z) (hL z) hz (by rw[map_sub,eval_X,eval_C,sub_self])
  norm_num at he ht
  linarith only[he,ht]
 refine D.r5p h (by decide) (by decide) (by decide) ht ha
  offset (embedK ∘ r) r5t (fun i _=>nsH i)
  (fun z hz=>hb _ (hu hz)) (fun q hq z hz=>hon _ hq _ (hu hz)) ?_ hB hG
 intro z hz i _
 rw[hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
  map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
 simp only[mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end
section
open abk.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
open r5n
variable{g:a5j}{t u:Finset K}{h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B U:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}{μ:K→ℚ}{b:ℚ}
def dZr(u:Finset K)(x:K→σ→Ω)(v:σ→ℕ)(P:Ideal (MvPolynomial σ Ω))
  (μ:K→ℚ)(b:ℚ):Prop:=
 ∀{f:MvPolynomial σ Ω} {n:ℕ},f∉P→abo v n f →
  ∀t:K→ℕ,(∀z∈u,t z≤262144)→(∀z∈u,f∈afE (x z) (t z)) →
   4*(∑z∈u,μ z*t z)≤(n:ℚ)*b
theorem hFF.alZ(hg:Agreement g s t h)(hd:h≤5588)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hB:abo v 2 B)(hG:∀l≤136659,abo v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)(ha:dZr u x v P μ b):
  ∑z∈u,μ z≤66062*b:=by
 by_contra! hl
 let M:= ∑z∈u,μ z
 have hM:0<M:=(mul_nonneg (by norm_num) hn).trans_lt hl
 let W:Weights u x v P 262144:={
  m:=fun z=>264248/M*μ z
  pos:=fun z hz=>mul_nonneg (by positivity) (hm z hz)
  cut:=by
   intro f n hf hc t ht ho
   simp only[mul_assoc,←Finset.mul_sum]
   rw[div_mul_eq_mul_div,div_le_iff₀ hM]
   have h₀:66062*b≤M:=hl.le
   linarith only[mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
  }
 have hl':=hc.screen hg hd hs hb hB hG hon i hi hv W
 apply(lt_irrefl (264248:ℚ))
 apply lt_of_eq_of_lt _ hl'
 change 264248= ∑z∈u,264248/M*μ z
 rw[←Finset.mul_sum]
 exact(div_mul_cancel₀ _ hM.ne').symm
abbrev r5o:=Option rGQ
def ticket:r5o→ℕ
 | none=>4
 | some i=>rHq 10 2 i
def inputs(U B:MvPolynomial σ Ω)(G:ℕ→MvPolynomial σ Ω):r5o→MvPolynomial σ Ω
 | none=>U
 | some none=>B
 | some (some i)=>G i.val
theorem r5q{l:ℕ}(hl:l≤136659):
  inputs U B G (some (rHl l))=G l:=by
 simp only[rHl,inputs,min_eq_left hl]
theorem hFF.recover(hg:Agreement g s t h)(hd:h≤5588)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hon:∀z∈u,x z∈zeroLocus Ω P)(hv:∀y:Ω,U-C y∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)
  (ha:dZr u (fun z i=>eval (x z) (inputs U B G i)) ticket
   (P.comap (aeval (R:=Ω) (inputs U B G))) μ b):
  ∑z∈u,μ z≤66062*b:=by
 refine hFF.alZ (B:=MvPolynomial.X (some none)) (G:=fun l=>MvPolynomial.X (some (rHl l)))
  hg hd hs ?_ ?_ (abo.var (w:=ticket) (some none))
  (fun l _=>(abo.var (w:=ticket) _).mono (rHj 10 2 l)) ?_
  none (by decide) ?_ hm hn ha
 · intro z hz l hl
   simp only[eval_X,r5q hl]
   exact hc z hz _ hl
 · intro z hz
   rw[eval_X]
   exact hb z hz
 · intro f hf z hz
   rw[←lBw (F:=inputs U B G) (x:=x z) (fun _=>rfl),←aeval_eq_eval]
   exact hon z hz _ hf
 · intro z he
   rw[Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
   exact hv _ he
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{n h:ℕ}{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}{t u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}{s:K}{g:a5j}
def ajh(D:Submodule Ω A)(U B:A)(G:ℕ→ A):Prop:=
 ∀{f:MvPolynomial r5o Ω} {k:ℕ},abo ticket k f →
  (aeval (R:=Ω) (inputs U B G) f)^4∈D^k
structure rQ6(P:Ideal A) (D:Submodule Ω A) (B:A) (G:ℕ→ A):Prop where
 good:amg D
 aIu:∀J:Ideal A,J.IsPrime→ P≤J→0<dim J →
  ∃U:A,(∀y:Ω,U-C y∉J)∧ajh D U B G
theorem r5v{f:A}{y:σ→Ω}(h:f∈afE y n):f^4∈afE y (4*n):=by
 rw[anC,mul_comm,pow_mul,←anC]
 exact Ideal.pow_mem_pow h _
theorem rQ6.rTM(q:rQ6 P D B G)
  (hg:Agreement g s t h)(hd:h≤5588)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n):
  mass x u n J≤66062^n*mixed J (List.replicate n D):=by
 induction n generalizing J u with
 | zero=>
  rw[pow_zero,one_mul,List.replicate_zero]
  exact r5s hp hdim hi
 | succ n ih=>
  obtain⟨U,hv,hfit⟩:=q.aIu J hp hle (by omega)
  let m z:=(fAl (x z)).mass (n+1) J
  let v:=u.filter (fun z=>x z∈zeroLocus Ω J)
  have hu:v⊆u:=filter_subset _ _
  have hon:∀z∈v,x z∈zeroLocus Ω J:=fun _ hz=>(mem_filter.mp hz).2
  have he:mass x u (n+1) J= ∑z∈v,m z:=by
   symm
   refine Finset.sum_subset hu ?_
   intro z hz hn
   exact kfu (fun h=>hn (mem_filter.mpr ⟨hz,h⟩))
  have hm:∀z∈v,0≤ m z:=fun _ _=>hJd.nonneg _ hdim.le
  have hl:hEW (List.replicate n D):=hEW.replicate q.good n
  have hpos:0≤66062^n*mixed J (D :: List.replicate n D):=
   mul_nonneg (by positivity) (gdM (hl.cons q.good) (by simp[hdim]))
  have hc':hFF x g v B G 136659:=fun z hz=>hc z (hu hz)
  rw[he,List.replicate_succ,pow_succ',mul_assoc]
  refine hc'.recover hg hd (hu.trans hs) (fun z hz=>hb z (hu hz)) hon hv hm hpos ?_
  intro f k hf hf' τ _ hτ
  let a:=aeval (R:=Ω) (inputs U B G) f
  have ha:a∉J:=hf
  have ha':a^4∉J:=fun h=>ha (hp.mem_of_pow_mem 4 h)
  have hτ':∀z∈v,a^4∈afE (x z) (4*τ z):=
   fun z hz=>r5v (am2 (F:=inputs U B G) (fun _=>rfl) (hτ z hz))
  have H:=r5r hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
   (fun J' hp' hj' hd'=>ih (u:=v) (J:=J') (hu.trans hs) hc'
    (fun z hz=>hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
   (by positivity) (fun z=>4*τ z) hτ'
  refine le_trans (le_of_eq ?_) H
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _=>by dsimp[m];push_cast;ring
theorem rQ6.total(q:rQ6 P D B G)
  (hg:Agreement g s t h)(hd:h≤5588)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤66062^n*mixed J (List.replicate n D):=by
 refine le_trans ?_ (q.rTM hg hd hs hc hb hi hp hle hdim)
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n J:=Finset.sum_le_sum (fun z hz=>r5u hp hdim (hon z hz))
end
section
open scoped Classical
variable{σ ι α:Type}
local notation "A" => MvPolynomial σ Ω
variable{P:Ideal (MvPolynomial σ Ω)}{B U f q:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{c:Ω}{d w i j k:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
def j4M:r5o→ℕ
 | none=>2
 | some none=>1
 | some (some i)=>5+i.val
theorem r5w(i:r5o):ticket i=2*j4M i:=by
 rcases i with _|(_|i)
 · rfl
 · rfl
 · simp only[ticket,abk.a5m.Orbit.r5n.rHq,j4M];omega
variable[Fintype σ]
theorem rRp(hw:w≤d)(hU:U∈afH E d w a 2)
  (hB:B∈afH E d w a 1)(hG:∀l≤136659,G l∈afH E d w a (5+l)):
  ajh (afH E d w a 2) U B G:=by
 have hh:∀i,inputs U B G i∈afH E d w a (j4M i):=by
  rintro (_|(_|i))
  · exact hU
  · exact hB
  · exact hG i.val (Nat.le_of_lt_succ i.isLt)
 intro f k hf
 have hs:=r5y r5w hh (hf.pow 2)
 rw[map_pow] at hs
 have ht:=r5x hs hs
 rw[←pow_add] at ht
 rw[afH,hJg E (Nat.mul_le_mul_left 2 hw)]
 simp only[afH,add_mul] at ht
 simpa only[←Nat.two_mul,←mul_assoc,mul_comm k 2] using ht
end
end
end ahk.Geo.baE.gip
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
/-! Local order charges are read out by lifting once to the full affine
space. This also works with varying orders and weights. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
theorem apT(hd:Nat.card σ=d)
  (h:Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u w) d c):
  (↑(∑z∈T,w z):ℚ)≤c*d.factorial:=by
 let H:=affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))
 have hh:H.natDegree=d:=natDegree_affineHilbertPolynomial_bot.trans hd
 let M:=Polynomial.C (↑(∑z∈T,w z):ℚ)*H
 have hm:M.natDegree≤d:=(Polynomial.natDegree_C_mul_le _ _).trans_eq hh
 obtain⟨Q,hq,hc,he⟩:=h
 have hl:M.coeff d≤c:=by
  apply le_trans _ hc
  apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm hq
  filter_upwards [he,eventually_eval_affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))]
   with n hn hn'
  unfold M H
  rw[Polynomial.eval_mul,Polynomial.eval_C,hn',←Nat.cast_mul,sum_mul]
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  apply sum_le_sum
  intro z _
  have hs:amX ⊥ (u z) n=affineHilbertFunction (⊥ : Ideal (MvPolynomial σ E)) n:=by
   simpa only[volume,sum_singleton,card_singleton,one_mul] using apU {u z} n
  rw[hs]
 have h₀:(d.factorial:ℚ)*H.coeff d=1:=by
  have h₁:affineDegree (⊥ : Ideal (MvPolynomial σ E))=1:=by rw[affineDegree_bot]
  change (↑(H.natDegree.factorial):ℚ)*H.coeff H.natDegree=1 at h₁
  rwa[hh] at h₁
 unfold M at hl
 rw[Polynomial.coeff_C_mul] at hl
 have h':=mul_le_mul_of_nonneg_right hl (by positivity:(0:ℚ)≤d.factorial)
 rwa[mul_assoc,mul_comm (H.coeff d),h₀,mul_one] at h'
theorem apR(hd:Nat.card σ=d+1)
  (hv:∀z∈T,g∈afE (u z) (v z))
  (h:Cap (load (Ideal.span {g}) T u w) d c):
  (↑(∑z∈T,w z*v z):ℚ)≤c*d.factorial:=by
 have hh:Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u (fun z=>w z*v z)) (d+1)
   (c/↑(d+1:ℕ)):=by
  apply aoj (g:=g) (c:=c) (fun z hz=>Ideal.mem_sup_right (hv _ hz)) (by omega)
  · simpa using h
  rw[mul_div_cancel₀ _ (by positivity)]
 have h':=apT hd hh
 rwa[Nat.factorial_succ,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity)] at h'
theorem apS(hd:Nat.card σ=d+1)
  (hv:∀z∈T,u z∈zeroLocus E (Ideal.span {g}))
  (h:Cap (load (Ideal.span {g}) T u (fun _=>1)) d c):
  (T.card:ℚ)≤c*d.factorial:=by
 simpa using apR hd (v:=fun _=>1)
  (fun z hz=>afF.mpr (hv z hz _ (Ideal.mem_span_singleton_self g))) h
end aaa
end
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace ahk.Geo.baE.gip
open abk.Geometry MvPolynomial Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{σ ι:Type} [Fintype σ][Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable{P J:Ideal (MvPolynomial σ Ω)}{B U:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{d w n h:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
variable{x:K→σ→Ω}{t u:Finset K}{s:K}{g:a5j}
def Coverage(P:Ideal A)(E:(Fin 3 ⊕ ι) ≃ σ)(d w:ℕ)(a:ι→ℕ):Prop:=
 ∀i:σ,MvPolynomial.X i∈afH E d w a 2∨ ∃c:Ω,MvPolynomial.X i-C c∈P
theorem Coverage.akA(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈afH E d w a 1)(hG:∀l≤136659,G l∈afH E d w a (5+l)):
  rQ6 P (afH E d w a 2) B G:=by
 refine⟨fyC ..,?_⟩
 intro J hp hj hd
 by_contra! h'
 have h:∀i:σ, ∃c:Ω,MvPolynomial.X i-C c∈J:=by
  intro i
  rcases q i with h|⟨c,hc⟩
  · by_contra! hn
    exact h' _ hn (rRp hw h hB hG)
  · exact⟨c,hj hc⟩
 choose b hb using h
 have hf:zeroLocus Ω J⊆{b}:=by
  intro y hy
  apply Set.mem_singleton_iff.mpr
  ext i
  have hu:=hy _ (hb i)
  rw[map_sub,aeval_X,aeval_C] at hu
  exact sub_eq_zero.mp hu
 exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
  ((Set.finite_singleton _).subset hf))
theorem Coverage.agx(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈afH E d w a 1)(hG:∀l≤136659,G l∈afH E d w a (5+l))
  (hg:Agreement g s t h)(hd:h≤5588)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤66062^n*mixed J (List.replicate n (afH E d w a 2)):=
 (q.akA hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.rTS(hw:1≤w)(hd:1≤d)
  (ha:∀i,0<a i∨ ∃c:Ω,MvPolynomial.X (rqv E i)-C c∈P):
  Coverage P E d w a:=by
 intro i
 obtain⟨i,rfl⟩:=E.surjective i
 rcases i with i|i
 · left
   rw[afH,ba8,mem_restrictSupport_iff]
   intro m hm
   rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
   subst m
   simp only[box,Set.mem_setOf_eq,rqG,rqv,Finsupp.single_apply,E.injective.eq_iff,
    Sum.inl.injEq,reduceCtorEq,ite_false]
   fin_cases i<;>norm_num<;>omega
 · rcases ha i with h|h
   case inr=>exact Or.inr h
   left
   rw[afH,ba8,mem_restrictSupport_iff]
   intro m hm
   rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
   subst m
   simp only[box,Set.mem_setOf_eq,rqG,rqv,Finsupp.single_apply,E.injective.eq_iff,
    Sum.inr.injEq,reduceCtorEq,ite_false]
   refine⟨by omega,by omega,?_⟩
   intro j
   split_ifs with h'
   · subst j;omega
   · omega
end ahk.Geo.baE.gip
end
namespace ahk.Geo.baE
open abk.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) dVZ
section
namespace bbU
variable{M:bbU}{i:ℕ}{y:Polynomial L}
theorem rT0(h:i+1≤136659):(↑(i+1:ℕ):dVZ)≠0:=by
 have hn:=nmx (n:=i+1) (by omega) (h.trans_lt (by decide))
 intro he
 apply hn
 rw[←map_natCast (algebraMap dVZ Ω),he,map_zero]
theorem rTy{x:Fin 5→dVZ}(hx:x 0=ι y)(hM:M.Regular)
  (he:M.Exact x)(hb:eval x M.B≠0)(hi:i≤136659):
  eval x (M.num i)=eval x M.B^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x M.ajE=dX (eval x M.B):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←show M.aNz M.B=_ from hM,he]
 induction i with
 | zero=>rw[num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
   mCx,mCC,rRq]
  apply mul_left_cancel₀ (rT0 hi)
  rw[←mul_assoc,mul_inv_cancel₀ (rT0 hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end bbU
end
section
variable{g:a5j}{s z:K}{Γ:Finset K}{H:Raw}
theorem bbU.rTX(M:bbU)(hm:M.Regular)
  (he:M.Exact (kfg g s z))
  (hb:eval (point g s z) (bb4 M.B)≠0){i:ℕ}(hi:i≤136659):
  eval (point g s z) (bb4 (M.num i))=eval (point g s z) (bb4 M.B)^i *
   embed (Polynomial.hasseDeriv i (g z)):=by
 rw[←aeval_eq_eval,h5A] at hb
 rw[←aeval_eq_eval,h5A,h5A]
 have hn:eval (kfg g s z) M.B≠0:=fun h=>hb (by rw[h,map_zero])
 rw[M.rTy (y:=a7X (g z)) rfl hm he hn hi,map_mul,map_pow,
  a7X,Polynomial.hasseDeriv_map]
 rfl
theorem rTC(hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0):
  gip.hFF (point g s) g Γ (bb4 (rTA H).B)
   (fun i=>bb4 ((rTA H).num i)) 136659:=by
 intro z hm i hi
 refine bbU.rTX _ (rTD _) ?_ (hb z hm) hi
 apply rTB (y:=a7X (g z)) (c:=algebraMap K L (z-s)) (n:=bb9)
 have he:=hz z hm
 rw[h5A,map_eq_zero_iff _ (algebraMap dVZ Ω).injective] at he
 exact he
end
end ahk.Geo.baE
namespace ahk.Geo.baE.gip
section
open abk.Geometry MvPolynomial Finset Flow baw
open baw.baA (mixed)
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{M:bbU}
variable{J:Ideal lI2}{g:a5j}{s:K}{t Γ:Finset K}{F:R}
theorem rTL(hg:Agreement g s t h)(hs:Γ⊆t):Set.InjOn (jets g s) ↑Γ:=by
 obtain⟨r,B,V,F,a,q,_⟩:=hg
 intro x hx y hy he
 apply q.inj (hs hx) (hs hy)
 exact embed_injective (congrFun he 0)
theorem rTJ(q:nPq M d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hc:hFF (point g s) g Γ (bb4 M.B) (fun i=>bb4 (M.num i)) 136659)
  (hb:∀z∈Γ,eval (point g s z) (bb4 M.B)≠0):
  (Γ.card:ℚ)≤66062^n*mixed J (List.replicate n (afH fzd d w (fun _=>0) 2)):=by
 obtain⟨A,hA,ha⟩:=rTW q.rT1
 choose G hG hg' using fun i=>rTW (q.rT2 i)
 have he:Coverage J fzd d w (fun _=>0):=
  Coverage.rTS q.positive (q.positive.trans q.range) (fun i=>Fin.elim0 i)
 refine he.agx q.range hA (fun i _=>hG i) hg hh hs ?_ ?_
  (rTL hg hs) hp le_rfl hn hon
 · intro z hz i hi
   rw[rTK,rTK,hg',ha];exact hc z hz i hi
 intro z hz
 rw[rTK,ha];exact hb z hz
theorem rTZ(hw:1≤w)(hd:w≤d)
  (hF:bb4 H∈ba8 slots Ω d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))≠0):
  (Γ.card:ℚ)≤66062^n *
   mixed J (List.replicate n (afH fzd (2*d) (2*w) (fun _=>0) 2)):=by
 have he:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0:=
  fun z hz=>(rTE _).mpr (hb z hz)
 have hq:=rTF (qse.mpr hF) hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 exact rTJ hq hp hn hg hh hs hon (rTC hz he) he
theorem rTI(hw:1≤w)(hd:w≤d)(hF:Bound H d w ![0,0])
  (hp:J.IsPrime)(hn:dim J=1)(hg:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))≠0):
  mass (jets g s) Γ 1 J≤66062*mixed J [d3a d w]:=by
 have he:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0:=
  fun z hz=>(rTE _).mpr (hb z hz)
 have hc:=rTC hz he
 have hq:=rTF hF hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 obtain⟨A,hA,ha⟩:=rTW hq.rT1
 choose G hG hg' using fun i=>rTW (hq.rT2 i)
 have hh':Coverage J fzd (2*d) (2*w) (fun _=>0):=
  Coverage.rTS hq.positive (hq.positive.trans hq.range) (fun i=>Fin.elim0 i)
 have hu:=hh'.akA hq.range hA (fun i _=>hG i)
 rw[←pow_one (66062:ℚ)]
 refine hu.rTM hg hh hs ?_ ?_ (rTL hg hs) hp le_rfl hn
 · intro z hz i hi
   rw[rTK,rTK,hg',ha];exact hc z hz i hi
 intro z hz
 rw[rTK,ha];exact he z hz
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
section
variable{H:Raw}{d w h:ℕ}{J:Ideal lI2}
variable{g:a5j}{s:K}{t Γ:Finset K}{f:lI2}
theorem adk(hf:f∈J){y:Fin 3→Ω}(hy:y∈zeroLocus Ω J)
  (hv:ajR f y):∃i,khM f i∈J∧khM f (i+1)∉J:=by
 by_contra! hn
 have he (i:ℕ):khM f i∈J:=by
  induction i with
  | zero=>exact hf
  | succ i ih=>exact hn i ih
 obtain⟨i,hi⟩:=hv
 exact hi (hy _ (he i))
theorem rT5(hw:1≤w)(hd:w≤d)(hf:bb4 H=pxe f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=1)(hm:f∈J)
  (hg:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hv:∀z∈Γ,ajR f (jets g s z)):
  mass (jets g s) Γ 1 J≤66063*mixed J [d3a d w]:=by
 let U:=Γ.filter fun z=>jets g s z∈zeroLocus Ω J
 have hu:U⊆Γ:=filter_subset _ _
 have hu' (z:K) (hz:z∈U):jets g s z∈zeroLocus Ω J:=(mem_filter.mp hz).2
 rw[rTQ]
 change mass _ U _ _≤_
 have hd':hEW [d3a d w]:=by simpa[hEW] using rTY d w
 rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
 · rw[he,mass,sum_empty]
   exact mul_nonneg (by norm_num) (gdM hd' hn.le)
 obtain⟨i,hi,hi'⟩:=adk hm (hu' z hz) (hv z (hu hz))
 let p z:=aeval (jets g s z) (khM f (i+1))=0
 let V:=U.filter p
 let W:=U.filter fun z=> ¬p z
 have h₀:V⊆U:=filter_subset _ _
 have h₁:W⊆U:=filter_subset _ _
 have h₂:mass (jets g s) V 1 J≤mixed J [d3a d w]:=
  rTO hp hn (rTL hg (h₀.trans (hu.trans hs))) (rTY d w)
   (rTU hf hq (i+1)) hi' (fun _ hz=>(mem_filter.mp hz).2)
 obtain⟨F,hF,hb⟩:=rTV hf hq i
 have h₃:mass (jets g s) W 1 J≤66062*mixed J [d3a d w]:=by
  refine rTI hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
  · intro z hz
    rw[hF,pxm];exact hu' z (h₁ hz) _ hi
  intro z hz
  rw[hF,rTT,pxm];exact(mem_filter.mp hz).2
 rw[rTR J _ U 1 p]
 change mass (jets g s) V 1 J+mass (jets g s) W 1 J≤_
 linarith only[h₂,h₃]
theorem rT6(hw:1≤w)(hd:w≤d)(hf:bb4 H=pxe f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)(hm:f∈J)
  (hu:pderiv 2 f∉J)(hg:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hv:∀z∈Γ,ajR f (jets g s z))
  (he:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)=0):
  (Γ.card:ℚ)≤66063/4*mixed J [d3a d w,d3a d w]:=by
 obtain⟨L,hL⟩:=gds (n:=1) hp hu hn
 have hl:hEW [d3a d w]:=by simpa[hEW] using rTY d w
 have hc:∀I∈L,mass (jets g s) Γ 1 I≤66063*mixed I [d3a d w]:=by
  intro I hi
  obtain⟨hi',hj,_,hd'⟩:=hL.has I hi
  exact rT5 hw hd hf hq hi' hd' (hj hm) hg hh hs hv
 obtain⟨H₁,he₁,hb₁⟩:=rTV hf hq 1
 have h₁:=qse.mp hb₁
 rw[he₁,rTz] at h₁
 have ha:=fyC baw.avW.fzd Ω d w (fun _=>0)
 have hi:(ba8 baw.avW.fzd Ω d w (fun _=>0))^4≤d3a d w:=by
  unfold d3a afH
  rw[show 2*(2*d)=4*d by omega,show 2*(2*w)=4*w by omega]
  intro u h
  exact dJ7 baw.avW.fzd h
 have hu':=hJu hl hn.le (ha.pow 4) (rTY d w) hi
 rw[hJv hl hn.le ha 4,Nat.cast_ofNat] at hu'
 have ht:=rTP hL hl rfl ha h₁ hc (by norm_num)
  (fun z hz=>afF.mpr (he z hz))
 rw[Nat.cast_one,one_mul] at ht
 linarith only[hu',ht,rTN hp hn hz]
end
section
variable{f:lI2}{y:Fin 3→Ω}{g:a5j}{s:K}{t Γ:Finset K}
variable{J:Ideal lI2}{h:ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
theorem rTG(hp:J.IsPrime)(hn:dim J=2)(he:J=Ideal.span {f})
  (hu:pderiv 2 f∉J)(hd:f.totalDegree<bb9)
  (hg:Agreement g s t h)(hs:Γ⊆t)(hv:∀z∈Γ, ¬ajR f (jets g s z)):
  (Γ.card:ℚ)≤(f.totalDegree:ℚ)^2:=by
 obtain⟨L,hl⟩:=gds (n:=1) hp hu hn
 have hi:Γ.card≤L.toFinset.card:=by
  apply Finset.card_le_card_of_injOn (fun z=>vertical (jets g s z))
  · exact fun z hz=>List.mem_toFinset.mpr (rT4 hp hn he hu hd (hv z hz) hl)
  obtain⟨r,A,B,F,a,q,_⟩:=hg
  intro z hz z' hz' h
  exact q.inj (hs hz) (hs hz') (embed_injective (rT3 h))
 have hv':hEW [std]:=by simpa[hEW] using ptD (Fin 3) Ω
 have hs':(L.length:ℚ)≤(L.map (fun I=>mixed I [std])).sum:=by
  have hh:=hl.has
  clear hi hl
  induction L with
  | nil=>simp
  | cons I L ih=>
   obtain⟨hI,_,_,hd'⟩:=hh I (List.mem_cons_self ..)
   simp only[List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
   linarith only[rTH hI hd',ih (fun _ hi=>hh _ (List.mem_cons_of_mem _ hi))]
 have hm:pderiv 2 f∈std^f.totalDegree:=by
  rw[rPD,mem_restrictTotalDegree]
  exact(kfc (fun h=>hu (h.symm ▸ J.zero_mem))).le
 have ht:=hl.ptj [std] _ hv' rfl ((ptD ..).pow _) hm
 have hf:f≠0:=fun h=>hu (by rw[h,map_zero];exact J.zero_mem)
 have h₁:=ifC J
 rw[deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
  affineDegree_span_singleton hf] at h₁
 rw[hJv hv' hn.le (ptD ..),he,h₁,←sq] at ht
 exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end
section
variable{H:Raw}{f:lI2}{g:a5j}{s:K}{t Γ:Finset K}
variable{J:Ideal lI2}{d w h:ℕ}
theorem pxx(hw:1≤w)(hd:w≤d)(hf:bb4 H=pxe f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)
  (he:J=Ideal.span {f})(hu:pderiv 2 f∉J)(hc:f.totalDegree<bb9)
  (hg:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (h₀:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))=0):
  (Γ.card:ℚ)≤66063/4*mixed J [d3a d w,d3a d w]+(f.totalDegree:ℚ)^2:=by
 let p z:=ajR f (jets g s z)
 let U:=Γ.filter p
 let W:=Γ.filter fun z=> ¬p z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hF:f∈J:=by rw[he];exact Ideal.mem_span_singleton_self _
 have hu':∀z∈U,aeval (jets g s z) (pderiv 2 f)=0:=by
  intro z hz
  have hm:=h₀ z (hU hz)
  rw[hf,show pderiv 2 (pxe f)=pxe (pderiv 2 f) from pderiv_rename nsx 2 f,
   pxm] at hm
  exact hm
 have h₁:=rT6 hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
  (fun z h=>hz z (hU h)) (fun z h=>(mem_filter.mp h).2) hu'
 have h₂:=rTG hp hn he hu hc hg (hW.trans hs) (fun z h=>(mem_filter.mp h).2)
 refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
 exact_mod_cast (card_filter_add_card_filter_not p).symm
end
end
end ahk.Geo.baE.gip
end
end
end
section
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
section
theorem power_mul(hx:x∈V^m)(hy:y∈V^n):x*y∈V^(m+n):=by
 rw[pow_add]
 exact Submodule.mul_mem_mul hx hy
theorem auI(h:1∈V)(hm:m≤n):V^m≤V^n:=by
 induction hm with
 | refl=>exact le_rfl
 | @step l h' ih=>
  rw[pow_succ]
  exact fun x hx=>by simpa using Submodule.mul_mem_mul (ih hx) h
def aur(E:Type)[Field E][Algebra E F](s:Set F):Subalgebra E (Polynomial F):=
 Algebra.adjoin E (monomial 1 '' s)
theorem auv(E:Type)[Field E][Algebra E F](hs:s.Finite):
  IsNoetherianRing (aur E s):=
 isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,hs.image (monomial 1),rfl⟩)
theorem aus{p:Polynomial F}(hp:p∈aur E s)(i:ℕ):
  p.coeff i∈(Submodule.span E s)^i:=by
 induction hp using Algebra.adjoin_induction generalizing i with
 | mem p hp=>
  obtain⟨y,hy,rfl⟩:=hp
  rw[coeff_monomial,Finsupp.single_apply]
  split_ifs with h
  · subst i
    rw[pow_one]
    exact Submodule.subset_span hy
  · exact Submodule.zero_mem _
 | algebraMap a=>
  rw[Polynomial.algebraMap_apply,coeff_C]
  split_ifs with h
  · subst i
    rw[pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  · exact Submodule.zero_mem _
 | add p q _ _ hp hq=>
  rw[coeff_add]
  exact Submodule.add_mem _ (hp i) (hq i)
 | mul p q _ _ hp hq=>
  rw[coeff_mul]
  apply Submodule.sum_mem
  rintro ⟨a,b⟩ h
  rw[←mem_antidiagonal.mp h]
  exact power_mul (hp a) (hq b)
theorem auu(hx:x∈(Submodule.span E s)^n):
  monomial n x∈aur E s:=by
 induction n generalizing x with
 | zero=>
  rw[pow_zero] at hx
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
  exact(aur E s).algebraMap_mem a
 | succ n ih=>
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on (C:=fun z=>monomial (n+1) z∈aur E s) hx ?_ ?_
  · intro x hx y hy
    rw[←monomial_mul_monomial]
    refine Subalgebra.mul_mem _ (ih hx) ?_
    induction hy using Submodule.span_induction with
    | mem y hy=>exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
    | zero=>rw[map_zero];exact Subalgebra.zero_mem _
    | add _ _ _ _ hu hv=>rw[map_add];exact Subalgebra.add_mem _ hu hv
    | smul r y _ hy=>
     rw[Algebra.smul_def,←C_mul_monomial]
     exact Subalgebra.mul_mem _ ((aur E s).algebraMap_mem r) hy
  · intro _ _ hx hy;rw[map_add];exact Subalgebra.add_mem _ hx hy
end
section
theorem auH(h:∀z∈V,z*x∈V^m)
  (hy:y∈V^(n+1)):y*x∈V^(n+m):=by
 rw[pow_succ] at hy
 refine Submodule.mul_induction_on (C:=fun z=>z*x∈V^(n+m)) hy ?_ ?_
 · intro a ha b hb
   rw[mul_assoc]
   exact power_mul ha (h b hb)
 · intro _ _ ha hb;rw[add_mul];exact add_mem ha hb
def stuck(E:Type)[Field E][Algebra E F](s:Set F):Set (aur E s):=
 {p | ∃m x,x≠0∧p.val=monomial m x ∧
  ∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^m}
theorem au6{p q:aur E s}(hp:p∈stuck E s)
  (hn:p.val.natDegree≤n):
  (q.val*p.val).coeff (n+1)∈(Submodule.span E s)^n:=by
 obtain⟨m,x,hx,he,hg⟩:=hp
 rw[he,natDegree_monomial_eq _ hx] at hn
 have ha:=auH hg (aus q.property (n-m+1))
 rw[Nat.sub_add_cancel hn] at ha
 change (q.val*p.val).coeff (n+1)∈_
 rw[he,show n+1=n-m+1+m by omega,coeff_mul_monomial]
 exact ha
theorem auG(E:Type)[Field E][Algebra E F](hs:s.Finite):
  ∃l:ℕ, ∀n≥l, ∀x∈(Submodule.span E s)^(n+1),
   (∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^(n+1)) →
   x∈(Submodule.span E s)^n:=by
 letI:=auv E hs
 let R:=aur E s
 obtain⟨t,ht,he⟩:=(Submodule.fg_span_iff_fg_span_finset_subset (R:=R) (stuck E s)).mp
  (Ideal.fg_of_isNoetherianRing _)
 refine⟨t.sup (fun p=>p.val.natDegree),fun n hn x hx hz=> ?_⟩
 by_cases h:x=0
 · rw[h];exact zero_mem _
 let p:R:=⟨_,auu hx⟩
 have hh:p∈Submodule.span R (t:Set R):=by
  rw[←he]
  exact Submodule.subset_span (show p∈stuck E s from ⟨n+1,x,h,rfl,hz⟩)
 have aux (g:R) (hg:g∈Submodule.span R (t:Set R)):
   ∀q:R,(q.val*g.val).coeff (n+1)∈(Submodule.span E s)^n:=by
  induction hg using Submodule.span_induction with
  | mem g hg=>exact fun q=>au6 (ht hg) ((le_sup hg).trans hn)
  | zero=>
   intro q
   rw[Subalgebra.coe_zero,mul_zero,coeff_zero]
   exact zero_mem _
  | add g f _ _ hg hf=>
   intro q
   rw[Subalgebra.coe_add,mul_add,coeff_add]
   exact add_mem (hg q) (hf q)
  | smul r g _ hg=>
   intro q
   rw[smul_eq_mul,Subalgebra.coe_mul,←mul_assoc]
   exact hg (q*r)
 have hh':=aux p hh 1
 change (1*monomial (n+1) x).coeff (n+1)∈_ at hh'
 rwa[one_mul,coeff_monomial,Finsupp.single_eq_same] at hh'
end
section
variable{G H:Polynomial F}{l:ℕ}
theorem atW(hg:∀i,G.coeff i∈V)
  (hp:∀i,(G*H).coeff i∈V^(n+1))
  (hh:∀b,j<b→H.coeff b∈V^n)
  (hi:∀a,i<a→ ∀b,G.coeff a*H.coeff b∈V^(n+1)):
  G.coeff i*H.coeff j∈V^(n+1):=by
 have hb:=hp (i+j)
 rw[coeff_mul,←sum_erase_add _ _ (show(i,j)∈antidiagonal (i+j) from mem_antidiagonal.mpr rfl)] at hb
 suffices ∑p∈(antidiagonal (i+j)).erase (i,j),G.coeff p.1*H.coeff p.2∈V^(n+1) by
  simpa only[add_sub_cancel_left] using sub_mem hb this
 apply Submodule.sum_mem
 rintro ⟨a,b⟩ h
 obtain⟨hne,hab⟩:=mem_erase.mp h
 have he:a+b=i+j:=mem_antidiagonal.mp hab
 rcases lt_or_ge i a with ha|ha
 · exact hi a ha b
 have hj:j<b:=by
  by_contra! h
  exact hne (Prod.ext (by change a=i;omega) (by change b=j;omega))
 rw[mul_comm]
 have:=power_mul (hh _ hj) (show G.coeff a∈V^1 by rw[pow_one];exact hg a)
 exact this
theorem auc(hg:∀i,G.coeff i∈V)
  (hd:∀n≥l, ∀z:F,(∀i,G.coeff i*z∈V^(n+1))→z∈V^n)
  (hn:l≤n)(hp:∀i,(G*H).coeff i∈V^(n+1))(j:ℕ):
  H.coeff j∈V^n:=by
 suffices h:∀t m,l≤ m→ ∀P:Polynomial F,
   (∀i,(G*P).coeff i∈V^(m+1)) →
   (∀i≥t,P.coeff i∈V^m)→ ∀i,P.coeff i∈V^m by
  exact h (H.natDegree+1) n hn H hp
   (fun i hi=>by rw[coeff_eq_zero_of_natDegree_lt hi];exact zero_mem _) j
 intro t
 induction t with
 | zero=>exact fun _ _ _ _ h i=>h i (Nat.zero_le i)
 | succ t ih=>
  intro m hm P hp hh
  refine ih m hm P hp ?_
  intro j hj
  rcases eq_or_lt_of_le hj with rfl|hj'
  · by_contra hne
    have hex:∃i,G.coeff i*P.coeff t∉V^(m+1):=by
     by_contra! h
     exact hne (hd _ hm _ h)
    let s:=G.support.filter (fun a=> ∃b,G.coeff a*P.coeff b∉V^(m+1))
    have hs:s.Nonempty:=by
     obtain⟨i,hi⟩:=hex
     exact⟨i,mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hi (by rw[h,zero_mul];exact zero_mem _),t,hi⟩⟩
    let i:=s.max' hs
    have hi (a:ℕ) (ha:i<a) (b:ℕ):G.coeff a*P.coeff b∈V^(m+1):=by
     by_contra hn
     exact ha.not_ge (le_max' s _ (mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hn (by rw[h,zero_mul];exact zero_mem _),b,hn⟩))
    have ht:=atW (i:=i) (j:=t) hg hp hh hi
    have hm' {b:F} {r:ℕ} (hb:b∈V^r):G.coeff i*b∈V^(r+1):=by
     rw[pow_succ']
     exact Submodule.mul_mem_mul (hg i) hb
    have hp' (a:ℕ):(G*(C (G.coeff i)*P)).coeff a∈V^(m+1+1):=by
     rw[mul_left_comm,coeff_C_mul]
     exact hm' (hp a)
    have hh' (a:ℕ) (ha:t≤a):(C (G.coeff i)*P).coeff a∈V^(m+1):=by
     rw[coeff_C_mul]
     rcases eq_or_lt_of_le ha with rfl|ha'
     · exact ht
     exact hm' (hh _ ha')
    obtain⟨b,hb⟩:=(mem_filter.mp (max'_mem s hs)).2
    have h':=ih (m+1) (Nat.le.step hm) _ hp' hh' b
    rw[coeff_C_mul] at h'
    exact hb h'
  · exact hh _ hj'
end
section
variable{P:Polynomial (Polynomial F)}{J:ℕ}
def auh(J:ℕ):Polynomial (Polynomial F) →+* Polynomial F:=
 evalRingHom (Polynomial.X^J)
theorem aul(J:ℕ)(hn:P.natDegree<n):
  auh J P= ∑i∈range n,P.coeff i*Polynomial.X^(J*i):=by
 change eval _ _=_
 rw[eval_eq_sum_range' hn]
 simp_rw [pow_mul]
theorem auj(J:ℕ)(h:∀i j,(P.coeff i).coeff j∈V)(l:ℕ):
  (auh J P).coeff l∈V:=by
 rw[aul J (Nat.lt_succ_self _),finsetSum_coeff]
 apply Submodule.sum_mem
 intro i _
 rw[coeff_mul_X_pow']
 split_ifs
 · exact h i _
 · exact zero_mem _
theorem auk(h:∀i,(P.coeff i).natDegree<J)(i j:ℕ)(hj:j<J):
  (auh J P).coeff (j+J*i)=(P.coeff i).coeff j:=by
 rw[aul J (show P.natDegree<P.natDegree+i+1 by omega),finsetSum_coeff,
  sum_eq_single i,coeff_mul_X_pow]
 · intro l _ hne
   rw[coeff_mul_X_pow']
   split_ifs with hl
   · have hlt:l< i:=by
      by_contra! hn
      have h':=Nat.mul_le_mul_left J (show i+1≤l by omega)
      rw[Nat.mul_succ] at h'
      omega
     have h':=Nat.mul_le_mul_left J hlt
     rw[Nat.mul_succ] at h'
     exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (h l) (by omega))
   · rfl
 · exact fun h'=>(h' (mem_range.mpr (by omega))).elim
theorem aui(P:Polynomial (Polynomial F)):
  ∃J:ℕ, ∀i,(P.coeff i).natDegree<J:=by
 refine⟨(P.support.sup fun i=>(P.coeff i).natDegree)+1,fun i=> ?_⟩
 by_cases hi:i∈P.support
 · exact Nat.lt_succ_of_le (le_sup (f:=fun i=>(P.coeff i).natDegree) hi)
 rw[notMem_support_iff.mp hi,natDegree_zero]
 omega
end
section
variable{A B:Polynomial F}{J:ℕ}
def entries(A B:Polynomial F):Set F:=
 Set.range A.coeff ∪ Set.range B.coeff
def avd(E:Type)[Field E][Algebra E F](A B:Polynomial F):=
 Submodule.span E (entries A B)
theorem aud(A B:Polynomial F):(entries A B).Finite:=by
 have h (P:Polynomial F):(Set.range P.coeff).Finite:=by
  apply(Set.finite_singleton (0:F) |>.union (P.support.finite_toSet.image P.coeff)).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi:i∈P.support
  · exact Or.inr ⟨i,hi,rfl⟩
  exact Or.inl (notMem_support_iff.mp hi)
 exact(h A).union (h B)
def aua(A B:Polynomial F):Polynomial (Polynomial F):=
 C A-C B*Polynomial.X
theorem aue(A B:Polynomial F)(J:ℕ):
  auh J (aua A B)=A-B*Polynomial.X^J:=by
 change eval _ _=_
 rw[aua,eval_sub,eval_C,eval_mul,eval_C,eval_X]
theorem auf(E:Type)[Field E][Algebra E F](A B:Polynomial F)(J i:ℕ):
  (auh J (aua A B)).coeff i∈avd E A B:=by
 rw[aue,coeff_sub,coeff_mul_X_pow']
 refine sub_mem (Submodule.subset_span (Or.inl ⟨i,rfl⟩:A.coeff i∈entries A B)) ?_
 split_ifs
 · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
 · exact zero_mem _
theorem aug(h:A.natDegree<J)(x:F)
  (hx:∀i,(auh J (aua A B)).coeff i*x∈V):
  ∀z∈avd E A B,z*x∈V:=by
 intro z hz
 rw[aue] at hx
 induction hz using Submodule.span_induction with
 | mem z hz=>
  rcases hz with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases lt_or_ge i J with hi|hi
    · have hg:=hx i
      rwa[coeff_sub,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),sub_zero] at hg
    rw[coeff_eq_zero_of_natDegree_lt (h.trans_le hi),zero_mul]
    exact zero_mem _
  · have hg:=hx (i+J)
    rw[coeff_sub,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt (h.trans_le (by omega)),
     zero_sub,neg_mul] at hg
    simpa using neg_mem hg
 | zero=>rw[zero_mul];exact zero_mem _
 | add _ _ _ _ hu hv=>rw[add_mul];exact add_mem hu hv
 | smul r u _ hu=>
  rw[smul_mul_assoc]
  exact V.smul_mem r hu
theorem aub(h1:1∈avd E A B):
  ∃l:ℕ, ∀n≥l, ∀P:Polynomial (Polynomial F),
  (∀i j,((aua A B*P).coeff i).coeff j∈(avd E A B)^(n+1)) →
   ∀i j,(P.coeff i).coeff j∈(avd E A B)^n:=by
 obtain⟨l,hl⟩:=auG E (aud A B)
 refine⟨l,fun n hn P hp i j=> ?_⟩
 obtain⟨L,hL⟩:=aui P
 let J:=L+A.natDegree+j+1
 have hJ:A.natDegree<J:=by unfold J;omega
 rw[←auk (J:=J) (P:=P) (fun i=>by unfold J;have:=hL i;omega) i j
  (by unfold J;omega)]
 refine auc (auf E A B J) ?_ hn ?_ _
 · intro n hn x hx
   have hh:=aug (V:=(avd E A B)^(n+1)) hJ _ hx
   apply hl n hn _ _ hh
   simpa[avd] using hh _ h1
 · rw[←map_mul]
   exact auj _ hp
end
section
variable{A B:Polynomial F}{P:Polynomial (Polynomial F)}
theorem auz(h:IsCoprime A B):(aua A B).IsPrimitive:=by
 intro r hr
 have ha:=(C_dvd_iff_dvd_coeff _ _).mp hr 0
 have hb:=(C_dvd_iff_dvd_coeff _ _).mp hr 1
 apply h.isUnit_of_dvd'
 · simpa[aua] using ha
 · simpa[aua] using hb
theorem auw{H:Type} [Field H][Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H]{u:H}
  (h:IsCoprime A B)(hb:B≠0)
  (hu:algebraMap (Polynomial F) H B*u=algebraMap (Polynomial F) H A)
  (hp:P.eval₂ (algebraMap (Polynomial F) H) u=0):
  aua A B∣P:=by
 let κ:=algebraMap (Polynomial F) H
 have hz:κ B≠0:=(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hb
 have he:(aua A B).map κ=C (-(κ B))*(Polynomial.X-C u):=by
  rw[aua,Polynomial.map_sub,map_C,Polynomial.map_mul,map_C,map_X,mul_sub,
   ←map_mul,neg_mul,hu,map_neg,map_neg]
  ring
 have hh:(Polynomial.X-C u)∣P.map κ:=
  dvd_iff_isRoot.mpr (show IsRoot (P.map κ) u by rw[eval₂_eq_eval_map] at hp;exact hp)
 apply(auz h).dvd_of_fraction_map_dvd_fraction_map (K:=H)
 rw[he]
 obtain⟨w,hw⟩:=(show C (-κ B)∣1 from ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)).map (C (R:=H))).dvd)
 apply dvd_trans _ hh
 exact⟨w,by rw[mul_right_comm,←hw,one_mul]⟩
theorem auy(hb:B≠0)(hm:(aua A B*P).natDegree≤ m)
  (h:∀i j,(P.coeff i).coeff j∈V):
  ∃Q:Polynomial F,(∀j,Q.coeff j∈V) ∧
   (aua A B*P).coeff m=B*Q:=by
 by_cases hp:P=0
 · exact⟨0,fun _=>by rw[coeff_zero];exact zero_mem _,by simp[hp]⟩
 have hB:(aua A B).coeff 1= -B:=by simp[aua]
 have he:1≤(aua A B).natDegree:=
  le_natDegree_of_ne_zero (hB ▸ neg_ne_zero.mpr hb)
 have hg:aua A B≠0:=by
  intro hg
  exact(neg_ne_zero.mpr hb) (by rw[←hB,hg,coeff_zero])
 rw[natDegree_mul hg hp] at hm
 cases m with
 | zero=>omega
 | succ m=>
  refine⟨-P.coeff m,fun j=>by rw[coeff_neg];exact neg_mem (h _ _),?_⟩
  rw[aua,sub_mul,mul_right_comm (C B),coeff_sub,coeff_C_mul,coeff_mul_X,
   coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< m+1),
   mul_zero,zero_sub,mul_neg]
end
end
section
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
abbrev afd(H:Type) [Field H] [Algebra (Polynomial F) H]:F →+* H:=
 (algebraMap (Polynomial F) H).comp C
def atz(E F L H:Type)[Field E][Field F][Field L][Field H]
  [Algebra E F][Algebra (Polynomial E) L][Algebra (Polynomial F) H]
  [Algebra L H]:Prop:=
 ∀p:Polynomial E,
  algebraMap L H (algebraMap (Polynomial E) L p) =
   algebraMap (Polynomial F) H (p.map (algebraMap E F))
def aba(L H:Type)[Field L][Field H][Algebra (Polynomial F) H][Algebra L H]
  (V:Submodule E F):Submodule L H:=
 Submodule.span L (afd H '' (V:Set F))
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
theorem atR[Finite I](f:I→ L):
  ∃d:Polynomial E,ν d≠0∧ ∃p:I→ Polynomial E, ∀i,ν (p i)=ν d*f i:=by
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial E)) f
 have h (i:I):∃p:Polynomial E,ν p=ν d*f i:=by
  obtain⟨p,hp⟩:=hd i
  exact⟨p,hp.trans (Algebra.smul_def ..)⟩
 choose p hp using h
 exact⟨d,(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
  (nonZeroDivisors.ne_zero d.property),p,hp⟩
namespace atz
variable(h:atz E F L H)
include h in
theorem independent[Fintype I]{v:I→F}(hv:LinearIndependent E v):
  LinearIndependent L (afd H ∘ v):=by
 rw[Fintype.linearIndependent_iff] at hv ⊢
 intro c hc i
 obtain⟨d,hd,p,hp⟩:=atR (E:=E) c
 have hh: ∑j,(p j).map (algebraMap E F)*C (v j)=0:=by
  apply(IsFractionRing.injective (Polynomial F) H)
  rw[map_sum,map_zero]
  have he:=congrArg (fun a:H=>λ₀ (ν d)*a) hc
  simp only[mul_sum,mul_zero,Algebra.smul_def,Function.comp_apply] at he
  refine Eq.trans (sum_congr rfl fun j _=> ?_) he
  rw[map_mul,←h,hp,map_mul,mul_assoc]
  rfl
 have hp0:p i=0:=by
  ext l
  rw[coeff_zero]
  apply hv (fun i=>(p i).coeff l) _ i
  have hs:=congrArg (fun P:Polynomial F=>P.coeff l) hh
  simp only[finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at hs
  simpa only[Algebra.smul_def] using hs
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[hp0,map_zero]))).resolve_left hd
end atz
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E](d:Derivation ℤ E E)
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
def anT(P:MvPolynomial σ E):MvPolynomial σ E:=
 ∑i∈P.support,monomial i (d (P.coeff i))
theorem anU(P:MvPolynomial σ E)(i:σ →₀ ℕ):
  (anT d P).coeff i=d (P.coeff i):=by
 rw[anT,coeff_sum]
 by_cases h:i∈P.support
 · simp[coeff_monomial,h]
 have hh:=not_not.mp (mt (mem_support_iff.mpr) h)
 simp[coeff_monomial,h,hh]
def anV:MvPolynomial σ E →+ MvPolynomial σ E where
 toFun:=anT d
 map_zero':=by ext;simp[anU]
 map_add' p q:=by
  ext i
  change (anT d (p+q)).coeff i=(anT d p).coeff i+(anT d q).coeff i
  rw[anU,anU,anU]
  exact map_add d (p.coeff i) (q.coeff i)
def shift:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E):=
 Derivation.mk' (anV d).toIntLinearMap (by
  intro P Q
  change anT d (P*Q)=P*anT d Q+Q*anT d P
  ext i
  change (anT d (P*Q)).coeff i=(P*anT d Q).coeff i+(Q*anT d P).coeff i
  rw[anU,coeff_mul,coeff_mul,mul_comm Q,coeff_mul,map_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _=>by
   rw[d.leibniz,smul_eq_mul,smul_eq_mul,anU,anU,mul_comm (d _)])
theorem shift_coeff(P:MvPolynomial σ E)(i:σ →₀ ℕ):
  (shift d P).coeff i=d (P.coeff i):=anU d P i
theorem aoz(c:E):shift d (C c:MvPolynomial σ E)=C (d c):=by
 ext i
 rw[shift_coeff,coeff_C,coeff_C]
 split_ifs<;>simp
theorem aoA (i : σ) : shift d («X» i) = 0 := by
 ext j
 rw[shift_coeff,coeff_X]
 split_ifs<;>simp
theorem aoB(h:abo w n P):abo w n (shift d P):=by
 refine h.via fun i hi=> ?_
 rw[mem_support_iff,shift_coeff] at hi
 exact mem_support_iff.mpr (fun hh=>hi (by rw[hh,map_zero]))
variable[Fintype σ](D:MvPolynomial σ E)(v:σ→MvPolynomial σ E)
def dr:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E):=
 D•shift d + ∑i,v i•(pderiv i).restrictScalars ℤ
theorem aeJ(P:MvPolynomial σ E):
  dr d D v P=D*shift d P + ∑i,v i*pderiv i P:=by
 simp[dr,smul_eq_mul]
theorem acD(c:E):dr d D v (C c)=D*C (d c):=by
 simp[aeJ,aoz]
theorem acE (i : σ) : dr d D v («X» i) = v i := by
 simp[aeJ,aoA,pderiv_X,Pi.single_apply,mul_ite]
theorem adX(hD:abo w c D)(hv:∀i,abo w (w i+c) (v i))
  (h:abo w n P):abo w (n+c) (dr d D v P):=by
 rw[aeJ,mul_comm D]
 refine((aoB d h).mul hD).add (abo.sum fun i _=> ?_)
 rw[mul_comm]
 exact h.aor i (hv i)
theorem agc(x:σ→E)(hx:∀i,eval x (v i)=eval x D*d (x i))
  (P:MvPolynomial σ E):
  eval x (dr d D v P)=eval x D*d (eval x P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>rw[acD,eval_mul,eval_C,eval_C]
 | add p q hp hq=>rw[map_add,eval_add,eval_add,map_add,hp,hq,mul_add]
 | mul_X p i hp=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,acE,eval_add,eval_mul,eval_mul,eval_X,
   hp,eval_mul,eval_X,hx,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol abk.a5m
open abk.a5m.Orbit
open scoped Classical
structure Family where
 r:I→K
 g:a5j
 aaR:Finset K
 count:264940000000000000=aaR.card
 mass:∀z∈aaR,178276≤(marks r (g z)).card
 gap:ℕ
 low:19030≤gap
 high:gap≤21126
 degree:∀{z},z∈aaR→(g z).natDegree≤94407+2*gap
 inj:Set.InjOn g (aaR:Set K)
 anE:∀{z},z∈aaR→(g z).natDegree≤136659
namespace Family
variable(f:Family){z y:K}{i:I}
theorem distinct(hz:z∈f.aaR)(hy:y∈f.aaR)(hne:z≠y):
  f.g z≠f.g y:=fun h=>hne (f.inj hz hy h)
def akt(z:K):=marks f.r (f.g z)
def akR(z:K):=(f.akt z)ᶜ
theorem am3:i∈f.akt z↔eval (P1.node i) (f.g z)=f.r i:=by
 simp only[akt,marks,mem_filter,mem_univ,true_and]
theorem ayh:i∈f.akR z↔eval (P1.node i) (f.g z)≠f.r i:=by
 rw[akR,mem_compl,am3]
theorem be2(hz:z∈f.aaR):(f.akR z).card≤83868:=by
 have hh:178276≤(f.akt z).card:=f.mass z hz
 rw[akR,card_compl,IRSProfile.card_index]
 omega
theorem aTi(hz:z∈f.aaR):
  ∃s⊆f.akt z,s.card=178276:=
 exists_subset_card_eq (f.mass z hz)
theorem ayl(hz:z∈f.aaR)(hy:y∈f.aaR)(hne:z≠y):
  (f.akt z ∩ f.akt y).card≤136659:=by
 have h:(f.akt z ∩ f.akt y).card≤(f.g z-f.g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
  intro i hi
  rw[eval_sub,f.am3.mp (mem_inter.mp hi).1,
   f.am3.mp (mem_inter.mp hi).2,sub_self]
 exact h.trans ((natDegree_sub_le ..).trans (max_le (f.anE hz) (f.anE hy)))
theorem pair:∃z∈f.aaR, ∃y∈f.aaR,z≠y:=by
 exact Finset.one_lt_card.mp (show 1<f.aaR.card by rw[←f.count];decide)
end Family
section SiteProduct
variable{E J:Type} [Field E](x:J→E)(s:Finset J)
def akH:Polynomial E:= ∏i∈s,(Polynomial.X-C (x i))
theorem beZ:(akH x s).Monic:=
 monic_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)
theorem aJv:akH x s≠0:=(beZ x s).ne_zero
theorem akI:(akH x s).natDegree=s.card:=by
 unfold akH
 rw[natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)]
 simp
theorem akJ(hx:Function.Injective x)(i:J):
  eval (x i) (akH x s)=0↔i∈s:=by
 simp[akH,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,hx.eq_iff]
theorem a5N(hx:Function.Injective x){P:Polynomial E}:
  akH x s∣P↔ ∀i∈s,eval (x i) P=0:=by
 constructor
 · rintro ⟨F,rfl⟩ i hi
   rw[eval_mul,(akJ x s hx i).mpr hi,zero_mul]
 intro h
 apply Finset.prod_dvd_of_coprime
 · intro i _ j _ hij
   exact pairwise_coprime_X_sub_C hx hij
 intro i hi
 exact dvd_iff_isRoot.mpr (h i hi)
end SiteProduct
namespace Family
variable(f:Family){z:K}
def akO(z:K):Polynomial K:=akH P1.node (f.akR z)
theorem a5R(z:K):f.akO z≠0:=aJv _ _
theorem a5Q(z:K)(i:I):
  eval (P1.node i) (f.akO z)=0↔i∈f.akR z:=
 akJ P1.node _ P1.node.injective i
theorem a5P(hz:z∈f.aaR):(f.akO z).natDegree≤83868:=by
 rw[akO,akI]
 exact f.be2 hz
theorem interpolate(z:K)(i:I):
  eval (P1.node i) (f.g z*f.akO z)=f.r i*eval (P1.node i) (f.akO z):=by
 rw[eval_mul]
 by_cases h:i∈f.akR z
 · rw[(f.a5Q z i).mpr h,mul_zero,mul_zero]
 · rw[not_not.mp (mt f.ayh.mpr h)]
end Family
end
section
open Finset Polynomial
open scoped Classical
section
variable{E J:Type} [Field E]{D a b n:ℕ}
variable{P Q R S:Polynomial E}
structure Fit(D n:ℕ) (P Q:Polynomial E):Prop where
 num:P.natDegree≤n
 den:Q=0∨Q.natDegree+D≤n
namespace Fit
theorem mono(h:Fit D a P Q)(hab:a≤b):Fit D b P Q:=
 ⟨h.num.trans hab,h.den.imp_right (fun x=>x.trans hab)⟩
theorem neg(h:Fit D a P Q):Fit D a (-P) (-Q):=by
 exact⟨by simpa using h.num,by simpa using h.den⟩
theorem lower(h:Fit D a P Q)(hne:Q≠0):D≤a:=
 le_trans (Nat.le_add_left _ _) (h.den.resolve_left hne)
theorem scale(h:Fit D a P Q)(c:E):Fit D a (C c*P) (C c*Q):=by
 refine⟨(natDegree_C_mul_le ..).trans h.num, ?_⟩
 rcases h.den with hq|hq
 · exact Or.inl (by rw[hq,mul_zero])
 exact Or.inr (le_trans (Nat.add_le_add_right (natDegree_C_mul_le ..) _) hq)
theorem sub(h:Fit D a P Q)(g:Fit D a R S):Fit D a (P-R) (Q-S):=by
 refine⟨(natDegree_sub_le ..).trans (max_le h.num g.num), ?_⟩
 rcases h.den with hq|hq
 · rw[hq,zero_sub,natDegree_neg,neg_eq_zero]
   exact g.den
 rcases g.den with hs|hs
 · rw[hs,sub_zero]
   exact .inr hq
 right
 have h':=natDegree_sub_le Q S
 omega
theorem mul(h:Fit D a P Q)(A:Polynomial E):
  Fit D (a+A.natDegree) (P*A) (Q*A):=by
 refine⟨(natDegree_mul_le ..).trans (Nat.add_le_add_right h.num _), ?_⟩
 rcases h.den with hq | hq
 · exact Or.inl (by rw[hq,zero_mul])
 right
 have:=show(Q*A).natDegree≤Q.natDegree+A.natDegree from natDegree_mul_le
 omega
theorem step(h:Fit D a P Q)(x:E):
  Fit D (a+1) (P*(Polynomial.X-C x)) (Q*(Polynomial.X-C x)):=by
 have hg:(Polynomial.X-C x).natDegree=1:=Polynomial.natDegree_X_sub_C x
 exact(h.mul _).mono (Nat.add_le_add_left hg.le _)
theorem det(h:Fit D a P Q)(g:Fit D b R S)(hne:P*S-Q*R≠0):
  (P*S-Q*R).natDegree+D≤a+b:=by
 have hp:=h.num
 have hr:=g.num
 have ht:=natDegree_sub_le (P*S) (Q*R)
 have h₁:=show(P*S).natDegree≤P.natDegree+S.natDegree from natDegree_mul_le
 have h₂:=show(Q*R).natDegree≤Q.natDegree+R.natDegree from natDegree_mul_le
 rcases h.den with hq | hq<;>rcases g.den with hs | hs
 · simp[hq,hs] at hne
 · rw[hq,zero_mul,sub_zero]
   omega
 · rw[hs,mul_zero,zero_sub,natDegree_neg]
   omega
 · omega
end Fit
def Matches(x w:J→E)(s:Finset J)(P Q:Polynomial E):Prop:=
 ∀i∈s,eval (x i) P=w i*eval (x i) Q
variable{x w:J→E}{s:Finset J}
structure Duo(x w:J→E) (s:Finset J) (D:ℕ) where
 P:Polynomial E
 Q:Polynomial E
 R:Polynomial E
 S:Polynomial E
 a:ℕ
 b:ℕ
 akj:Fit D a P Q
 akk:Fit D b R S
 sum:a+b=D+s.card
 det:P*S-Q*R=akH x s
 left:Matches x w s P Q
 right:Matches x w s R S
namespace Duo
variable(d:Duo x w s D)
def swap:Duo x w s D where
 P:=d.R
 Q:=d.S
 R:= -d.P
 S:= -d.Q
 a:=d.b
 b:=d.a
 akj:=d.akk
 akk:=d.akj.neg
 sum:=(add_comm ..).trans d.sum
 det:=by rw[←d.det];ring
 left:=d.right
 right:=by
  intro i hi
  rw[eval_neg,eval_neg,d.left i hi,mul_neg]
def diff(x v:E)(P Q:Polynomial E):=eval x P-v*eval x Q
theorem beX(hx:Function.Injective x){i:J}(hi:i∉s):
  diff (x i) (w i) d.P d.Q≠0∨diff (x i) (w i) d.R d.S≠0:=by
 by_contra! h
 have h₁:=sub_eq_zero.mp h.1
 have h₂:=sub_eq_zero.mp h.2
 apply hi
 apply(akJ x s hx i).mp
 rw[←d.det,eval_sub,eval_mul,eval_mul,h₁,h₂]
 ring
def addLeft{i:J}(hi:i∉s)(c:E)
  (hc:diff (x i) (w i) d.R d.S=c*diff (x i) (w i) d.P d.Q)
  (hab:c=0∨d.a≤d.b):Duo x w (insert i s) D where
 P:=d.P*(Polynomial.X-C (x i))
 Q:=d.Q*(Polynomial.X-C (x i))
 R:=d.R-C c*d.P
 S:=d.S-C c*d.Q
 a:=d.a+1
 b:=d.b
 akj:=d.akj.step _
 akk:=by
  apply d.akk.sub
  rcases hab with hc|hle
  · simp only[hc,map_zero,zero_mul]
    exact⟨by simp, .inl rfl⟩
  · exact(d.akj.scale _).mono hle
 sum:=by
  rw[card_insert_of_notMem hi]
  have:=d.sum
  omega
 det:=by
  rw[akH,prod_insert hi,←akH,←d.det]
  ring
 left:=by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · simp
  · rw[eval_mul,eval_mul,d.left j hj,mul_assoc]
 right:=by
  intro j hj
  rw[eval_sub,eval_sub,eval_mul,eval_mul,eval_C]
  rcases mem_insert.mp hj with rfl|hj
  · unfold diff at hc
    linear_combination hc
  · rw[d.right j hj,d.left j hj]
    ring
include d in
theorem extend{i:J}(hi:i∉s):
  Nonempty (Duo x w (insert i s) D):=by
 let u:=diff (x i) (w i) d.P d.Q
 let v:=diff (x i) (w i) d.R d.S
 have neg:diff (x i) (w i) d.swap.R d.swap.S= -u:=by
  simp only[swap,diff,u,eval_neg,mul_neg]
  ring
 by_cases hv:v=0
 · exact⟨d.addLeft hi 0 (by rw[zero_mul];exact hv) (.inl rfl)⟩
 by_cases hu:u=0
 · exact⟨d.swap.addLeft hi 0 (by rw[neg,hu,neg_zero,zero_mul]) (.inl rfl)⟩
 rcases Nat.le_total d.a d.b with h|h
 · exact⟨d.addLeft hi (v/u) (div_mul_cancel₀ v hu).symm (.inr h)⟩
 · exact⟨d.swap.addLeft hi (-u/v) (neg.trans (div_mul_cancel₀ (-u) hv).symm) (.inr h)⟩
theorem beY(x w:J→E)(s:Finset J)(D:ℕ):
  Nonempty (Duo x w s D):=by
 induction s using Finset.induction_on with
 | empty=>
  refine⟨⟨1,0,0,1,0,D,⟨by simp, .inl rfl⟩,⟨by simp, .inr (by simp)⟩,
   by simp,by simp[akH], ?_, ?_⟩⟩<;>intro i hi<;>simp at hi
 | @insert i s hi ih=>
  obtain⟨d⟩:=ih
  exact d.extend hi
theorem ordered(x w:J→E)(s:Finset J)(D:ℕ):
  ∃d:Duo x w s D,d.a≤d.b:=by
 obtain⟨d⟩:=beY x w s D
 rcases Nat.le_total d.a d.b with h|h
 · exact⟨d,h⟩
 · exact⟨d.swap,h⟩
end Duo
end
section
variable{E J:Type} [Field E]{D a b n:ℕ}{x w:J→E}{s:Finset J}
variable{P Q R S A B:Polynomial E}
def Small(a n:ℕ)(P:Polynomial E):Prop:=
 P=0∨P.natDegree+a≤n
theorem Small.le(h:Small a n P)(hp:P≠0):a≤n:=
 le_trans (Nat.le_add_left _ _) (h.resolve_left hp)
theorem Small.mul(h:Small a n P)(Q:Polynomial E):
  Small a (n+Q.natDegree) (P*Q):=by
 rcases h with rfl|h
 · exact Or.inl (zero_mul _)
 right
 have hh:(P*Q).natDegree≤P.natDegree+Q.natDegree:=natDegree_mul_le
 omega
theorem Matches.beW(h:Matches x w s P Q)(g:Matches x w s R S)
  (hx:Function.Injective x):akH x s∣P*S-Q*R:=by
 apply(a5N x s hx).mpr
 intro i hi
 rw[eval_sub,eval_mul,eval_mul,h i hi,g i hi]
 ring
namespace Duo
variable(d:Duo x w s D)
theorem amA:d.P*d.S-d.Q*d.R≠0:=d.det.symm ▸ aJv x s
include d in
theorem clean(hx:Function.Injective x){i:J}(hi:i∈s):
  eval (x i) d.Q≠0∨eval (x i) d.S≠0:=by
 by_contra! hn
 have hq:=dvd_iff_isRoot.mpr (show IsRoot d.Q (x i) from hn.1)
 have hs:=dvd_iff_isRoot.mpr (show IsRoot d.S (x i) from hn.2)
 have hp:=dvd_iff_isRoot.mpr (show IsRoot d.P (x i) by
  rw[IsRoot,d.left i hi,hn.1,mul_zero])
 have hr:=dvd_iff_isRoot.mpr (show IsRoot d.R (x i) by
  rw[IsRoot,d.right i hi,hn.2,mul_zero])
 have hd:(Polynomial.X-C (x i))*(Polynomial.X-C (x i))∣akH x s:=
  d.det ▸ dvd_sub (mul_dvd_mul hp hs) (mul_dvd_mul hq hr)
 have dec:akH x s=(Polynomial.X-C (x i))*akH x (s.erase i):=
  (Finset.mul_prod_erase _ (fun j=>Polynomial.X-C (x j)) hi).symm
 rw[dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 exact notMem_erase i s ((akJ x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
theorem solve(hx:Function.Injective x)
  (h:Matches x w s P Q)(hn:Fit D n P Q):
  ∃A B:Polynomial E,Small d.a n A∧Small d.b n B ∧
   P=A*d.P+B*d.R∧Q=A*d.Q+B*d.S:=by
 obtain⟨A,hA⟩:=h.beW d.right hx
 obtain⟨B,hB⟩:=d.left.beW h hx
 have h0:=aJv x s
 have ht:=d.sum
 refine⟨A,B,?_,?_,?_,?_⟩
 · by_cases ha:A=0
   · exact .inl ha
   right
   have hc:=hn.det d.akk (by rw[hA];exact mul_ne_zero h0 ha)
   rw[hA,natDegree_mul h0 ha,akI] at hc
   omega
 · by_cases hb:B=0
   · exact .inl hb
   right
   have hc:=d.akj.det hn (by rw[hB];exact mul_ne_zero h0 hb)
   rw[hB,natDegree_mul h0 hb,akI] at hc
   omega
 · apply mul_left_cancel₀ h0
   rw[mul_add,←mul_assoc,←mul_assoc _ B,←hA,←hB,←d.det]
   ring
 · apply mul_left_cancel₀ h0
   rw[mul_add,←mul_assoc,←mul_assoc _ B,←hA,←hB,←d.det]
   ring
theorem independent(hp:A*d.P+B*d.R=0)(hq:A*d.Q+B*d.S=0):
  A=0∧B=0:=by
 constructor
 · apply mul_right_cancel₀ d.amA
   rw[zero_mul]
   linear_combination d.S*hp-d.R*hq
 · apply mul_right_cancel₀ d.amA
   rw[zero_mul]
   linear_combination d.P*hq-d.Q*hp
theorem bound(hx:Function.Injective x)
  (hm:Matches x w s P Q)(hn:Fit D n P Q)
  (gm:Matches x w s R S)(gn:Fit D n R S)(hne:P*S-Q*R≠0):
  d.a≤n∧d.b≤n:=by
 obtain⟨A,B,ha,hb,hp,hq⟩:=d.solve hx hm hn
 obtain⟨A',B',ha',hb',hr,hs⟩:=d.solve hx gm gn
 rw[hp,hq,hr,hs] at hne
 constructor
 · by_contra! hn'
   have h0:A=0:=Classical.byContradiction (fun h=>hn'.not_ge (ha.le h))
   have h1:A'=0:=Classical.byContradiction (fun h=>hn'.not_ge (ha'.le h))
   apply hne
   rw[h0,h1]
   ring
 · by_contra! hn'
   have h0:B=0:=Classical.byContradiction (fun h=>hn'.not_ge (hb.le h))
   have h1:B'=0:=Classical.byContradiction (fun h=>hn'.not_ge (hb'.le h))
   apply hne
   rw[h0,h1]
   ring
theorem anj(hx:Function.Injective x)
  {t:Finset J}(d':Duo x w t D)(ht:t⊆s):
  d'.a≤ max d.a d.b∧d'.b≤ max d.a d.b:=by
 exact d'.bound hx (fun i hi=>d.left i (ht hi)) (d.akj.mono (le_max_left ..))
  (fun i hi=>d.right i (ht hi)) (d.akk.mono (le_max_right ..)) d.amA
end Duo
end
end
end ie4
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
theorem a5O{E J:Type} [Field E](x:J→E)(s:Finset J)
  (hx:Function.Injective x){i:J}(hi:i∈s):
  ¬ (Polynomial.X-C (x i))*(Polynomial.X-C (x i))∣akH x s:=by
 intro hd
 have dec:akH x s=(Polynomial.X-C (x i))*akH x (s.erase i):=
  (Finset.mul_prod_erase _ (fun j=>Polynomial.X-C (x j)) hi).symm
 rw[dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 exact notMem_erase i s ((akJ x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
namespace Family
variable(f:Family){z y:K}
theorem fits(hz:z∈f.aaR):
  Fit (94408+2*f.gap) (178276+2*f.gap) (f.g z*f.akO z) (f.akO z):=by
 have h:=f.a5P hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=f.degree hz
 omega
theorem akl(z:K):
  Matches P1.node f.r univ (f.g z*f.akO z) (f.akO z):=
 fun i _=>f.interpolate z i
theorem independent(hz:z∈f.aaR)(hy:y∈f.aaR)(hne:z≠y):
  f.g z*f.akO z*f.akO y-f.akO z*(f.g y*f.akO y)≠0:=by
 rw[show f.g z*f.akO z*f.akO y-f.akO z*(f.g y*f.akO y) =
  (f.g z-f.g y)*f.akO z*f.akO y by ring]
 exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.a5R z))
  (f.a5R y)
structure Basis extends Duo P1.node f.r univ (94408+2*f.gap) where
 d:ℕ
 akD:a+d=(178276+f.gap)
 ali:b=(178276+f.gap)+d
 range:d≤f.gap
theorem basis:Nonempty f.Basis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ (94408+2*f.gap)
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.akl z) (f.fits hz)
  (f.akl y) (f.fits hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-(178276+f.gap),by omega,by omega,by omega⟩⟩
theorem a5T{i:I}(hi:i∈f.akR z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i))∣f.akO z:=by
 exact a5O P1.node _ P1.node.injective hi
theorem a5V{i:I}(hi:i∈f.akR z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
   f.g z*f.akO z-C (f.r i)*f.akO z:=by
 intro hd
 rw[←sub_mul] at hd
 have hpr:=prime_X_sub_C (P1.node i)
 have hn:¬ Polynomial.X-C (P1.node i)∣f.g z-C (f.r i):=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_C,sub_eq_zero]
  exact f.ayh.mp hi
 obtain⟨T,hT⟩:=dvd_iff_isRoot.mpr ((f.a5Q z i).mpr hi)
 rw[hT,mul_left_comm,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 have hc:=(hpr.dvd_or_dvd hd).resolve_left hn
 apply f.a5T hi
 rw[hT]
 exact mul_dvd_mul_left _ hc
end Family
namespace Family.Basis
variable{f:Family}(b:f.Basis){z:K}
structure ajU(z:K) where
 L:Polynomial K
 M:Polynomial K
 a5W:Small b.a (178276+2*f.gap) L
 a5X:Small b.b (178276+2*f.gap) M
 abE:f.g z*f.akO z=L*b.P+M*b.R
 denominator:f.akO z=L*b.Q+M*b.S
theorem akh(hz:z∈f.aaR):Nonempty (b.ajU z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.akl z) (f.fits hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace ajU
variable{b}(h:b.ajU z)
theorem ne:h.L≠0∨h.M≠0:=by
 by_contra! hn
 exact f.a5R z (by rw[h.denominator,hn.1,hn.2,zero_mul,zero_add,zero_mul])
theorem aj1{i:I}(hi:i∈f.akR z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.a5V hi
 rw[h.abE,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end ajU
end Family.Basis
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:Family}{z:K}{b:f.Basis}
def translate(ρ:K →+* E)(u:E)(P:Polynomial K):=
 taylor u (P.map ρ)
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
theorem al2:(translate ρ u P).natDegree=P.natDegree:=by
 rw[translate,natDegree_taylor,natDegree_map]
theorem al4:translate ρ u (P*Q)=translate ρ u P*translate ρ u Q:=by
 rw[translate,Polynomial.map_mul,taylor_mul]
 rfl
theorem anF:translate ρ u (P-Q)=translate ρ u P-translate ρ u Q:=by
 rw[translate,Polynomial.map_sub,map_sub]
 rfl
theorem a5Y:translate ρ u (-P)= -translate ρ u P:=by
 rw[translate,Polynomial.map_neg,map_neg]
 rfl
theorem al3(v:K):
  eval (ρ v-u) (translate ρ u P)=ρ (eval v P):=by
 rw[translate,taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
  eval_map_apply]
namespace Family
def aks(f:Family)(z:K):=akH P1.node (f.akt z)
theorem cover(f:Family)(z:K):
  f.akO z*f.aks z=akH P1.node univ:=by
 unfold akO aks akH akR
 rw[mul_comm]
 exact prod_mul_prod_compl _ _
namespace Basis.ajU
variable(l:b.ajU z)
theorem alA:b.P-f.g z*b.Q=f.aks z*l.M:=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.abE
theorem alB:b.R-f.g z*b.S=f.aks z*(-l.L):=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.abE
theorem akr:l.M.natDegree+b.d≤f.gap:=by
 have:=b.ali
 rcases l.a5X with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem akq:l.L.natDegree≤f.gap+b.d:=by
 have:=b.akD
 rcases l.a5W with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem akQ{i:I}(hi:i∈f.akR z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.a5Q z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.aj1 hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end Basis.ajU
end Family
end
section
open Polynomial abk.Protocol
open scoped Classical
variable{E:Type} [Field E]{d:Derivation ℤ E E}{ι:K →+* E}{u:E}
theorem translate_add(ι:K →+* E)(u:E)(p q:Polynomial K):
  translate ι u (p+q)=translate ι u p+translate ι u q:=by
 rw[translate,Polynomial.map_add,map_add];rfl
theorem aoO(ι:K →+* E)(u:E)(a:K):
  translate ι u (C a)=C (ι a):=by rw[translate,Polynomial.map_C,taylor_C]
theorem aoP(ι:K →+* E)(u:E):
  translate ι u Polynomial.X=Polynomial.X+C u:=by
 rw[translate,Polynomial.map_X,taylor_X]
theorem aoq{A:Type} [Field A](a:A)(n:ℕ):
  monomial (n+1) a=monomial n a*Polynomial.X:=by
 rw[←C_mul_X_pow_eq_monomial,pow_succ,←mul_assoc,C_mul_X_pow_eq_monomial]
theorem aoQ(hd:∀c,d (ι c)=0)(hu:d u=1)
  (p:Polynomial K)(i:ℕ):
  d ((translate ι u p).coeff i) =
   (i+1:E)*(translate ι u p).coeff (i+1):=by
 induction p using Polynomial.induction_on' generalizing i with
 | add p q hp hq=>
  rw[translate_add,coeff_add,coeff_add,map_add,hp,hq,mul_add]
 | monomial n a=>
  induction n generalizing i with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,aoO]
   cases i<;>simp[hd]
  | succ n ih=>
   rw[aoq,
    al4,aoP,mul_add,coeff_add,coeff_add,coeff_mul_C,
    coeff_mul_C,coeff_mul_X]
   cases i with
   | zero=>
    rw[coeff_mul_X_zero,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,hu]
    simp;ring
   | succ i=>
    rw[coeff_mul_X,map_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,ih,hu]
    push_cast
    ring
theorem advance(d:Derivation ℤ E E)(a z y:E)(i:ℕ)
  (hi:(i+1:E)≠0)(hd:d z=(i+1:E)*y):
  (i+1:E)⁻¹*(a*d (a^i*z)-(i:E)*(d a)*(a^i*z))=a^(i+1)*y:=by
 rw[d.leibniz,smul_eq_mul,smul_eq_mul,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd]
 apply mul_left_cancel₀ hi
 rw[←mul_assoc,mul_inv_cancel₀ hi,one_mul]
 cases i with
 | zero=>simp
 | succ i=>
  rw[Nat.succ_sub_one,pow_succ,pow_succ]
  ring
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F J:Type} [Field E][Field F]{x w:J→E}{s:Finset J}
 {D a b n:ℕ}{P Q R S:Polynomial E}
def ak0(ρ:K →+* E)(u:E)(i:I):=ρ (P1.node i)-u
theorem ak1(ρ:K →+* E)(u:E):Function.Injective (ak0 ρ u):=
 fun _ _ h=>P1.node.injective (ρ.injective (sub_left_inj.mp h))
def move(ρ:K →+* E)(u:E):Polynomial K →+* Polynomial E:=
 (taylorAlgHom u).toRingHom.comp (Polynomial.mapRingHom ρ)
theorem a5S(ρ:K →+* E)(u:E)(a:K):
  move ρ u (Polynomial.X-C a)=Polynomial.X-C (ρ a-u):=by
 have hm:∀P,move ρ u P=translate ρ u P:=fun _=>rfl
 rw[hm,translate,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
  taylor_X,taylor_C,map_sub]
 ring
namespace Duo
def a5U(d:Duo x w s D)(T:Polynomial E →+* Polynomial F)
  (ρ:E →+* F)(y:J→F)
  (hdeg:∀U,(T U).natDegree=U.natDegree)
  (hline:∀i,T (Polynomial.X-C (x i))=Polynomial.X-C (y i))
  (heval:∀i U,eval (y i) (T U)=ρ (eval (x i) U)):
  Duo y (ρ ∘ w) s D where
 P:=T d.P
 Q:=T d.Q
 R:=T d.R
 S:=T d.S
 a:=d.a
 b:=d.b
 akj:=by
  refine⟨by rw[hdeg];exact d.akj.num,?_⟩
  rw[hdeg]
  exact d.akj.den.imp_left fun h=>by rw[h,map_zero]
 akk:=by
  refine⟨by rw[hdeg];exact d.akk.num,?_⟩
  rw[hdeg]
  exact d.akk.den.imp_left fun h=>by rw[h,map_zero]
 sum:=d.sum
 det:=by
  rw[←map_mul,←map_mul,←map_sub,d.det,akH,akH,map_prod]
  exact prod_congr rfl fun i _=>hline i
 left:=fun i hi=>by rw[heval,heval,d.left i hi,map_mul,Function.comp_apply]
 right:=fun i hi=>by rw[heval,heval,d.right i hi,map_mul,Function.comp_apply]
def lift(d:Duo x w s D)(ρ:E →+* F):Duo (ρ ∘ x) (ρ ∘ w) s D:=
 d.a5U (Polynomial.mapRingHom ρ) ρ (ρ ∘ x) (fun _=>natDegree_map ρ)
  (fun i=>by
   change (Polynomial.X-C (x i)).map ρ=_
   rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply])
  (fun i _=>eval_map_apply ρ (x i))
def shift{w:I→K}{s:Finset I}(d:Duo P1.node w s D)
  (ρ:K →+* E)(u:E):Duo (ak0 ρ u) (ρ ∘ w) s D:=
 d.a5U (move ρ u) ρ (ak0 ρ u) (al2 ρ u)
  (fun i=>a5S ρ u (P1.node i)) (fun i U=>al3 ρ u U (P1.node i))
end Duo
theorem Fit.combine(h:Fit D a P Q)(g:Fit D b R S)(A B:Polynomial E)
  (ha:a+A.natDegree≤n)(hb:b+B.natDegree≤n):
  Fit D n (P*A+R*B) (Q*A+S*B):=by
 simpa only[sub_neg_eq_add] using ((h.mul A).mono ha).sub ((g.mul B).mono hb).neg
theorem Matches.combine(h:Matches x w s P Q)(g:Matches x w s R S)
  (A B:Polynomial E):
  Matches x w s (P*A+R*B) (Q*A+S*B):=by
 intro i hi
 simp only[eval_add,eval_mul,h i hi,g i hi]
 ring
variable[Fintype J][DecidableEq J]
theorem a5M(hx:Function.Injective x)(h:Matches x w univ P Q)
  (hg:Fit D n P Q)(hq:Q≠0)(hs:∀i,i∈s↔eval (x i) Q≠0):
  ∃U V,P=akH x sᶜ*U∧Q=akH x sᶜ*V ∧
   Matches x w s U V∧Fit D (n-sᶜ.card) U V∧sᶜ.card≤n:=by
 obtain⟨V,hV⟩:=(a5N x sᶜ hx (P:=Q)).mpr (fun i hi=>
  not_not.mp (mt (hs i).mpr (mem_compl.mp hi)))
 obtain⟨U,hU⟩:=(a5N x sᶜ hx (P:=P)).mpr (fun i hi=>by
  rw[h i (mem_univ i),hV,eval_mul,(akJ x sᶜ hx i).mpr hi,zero_mul,mul_zero])
 have hne:V≠0:=fun hh=>hq (by rw[hV,hh,mul_zero])
 have hb:=hg.den.resolve_left hq
 rw[hV,natDegree_mul (aJv _ _) hne,akI] at hb
 refine⟨U,V,hU,hV,?_,⟨?_,.inr (by omega)⟩,by omega⟩
 · intro i hi
   have hn:eval (x i) (akH x sᶜ)≠0:=fun e=>
    (mem_compl.mp ((akJ x sᶜ hx i).mp e)) hi
   apply mul_left_cancel₀ hn
   rw[←eval_mul,←hU,h i (mem_univ i),hV,eval_mul,mul_left_comm]
 · by_cases hu:U=0
   · rw[hu,natDegree_zero];omega
   have h':=hg.num
   rw[hU,natDegree_mul (aJv _ _) hu,akI] at h'
   omega
end
section
open Polynomial Finset
open scoped Classical
variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]{x w:J→E}
 {s:Finset J}{D n t k:ℕ}
namespace Duo
variable(d:Duo x w univ D)(g:Duo x w s D)(ρ:E →+* F)(A B:Polynomial F)
def akS:Polynomial F:=d.P.map ρ*A+d.R.map ρ*B
def akT:Polynomial F:=d.Q.map ρ*A+d.S.map ρ*B
def alf:Finset J:=univ.filter fun i=>eval (ρ (x i)) (d.akT ρ A B)≠0
theorem akN(i:J):i∈d.alf ρ A B↔
  eval (ρ (x i)) (d.akT ρ A B)≠0:=by simp only[alf,mem_filter,mem_univ,true_and]
structure Residual(d:Duo x w univ D) (g:Duo x w s D) (ρ:E →+* F)
  (A B:Polynomial F)(t:ℕ) where
 L:Polynomial F
 M:Polynomial F
 aka:L.natDegree≤t
 akb:M.natDegree≤t
 num:d.akS ρ A B=akH (ρ ∘ x) sᶜ*(L*g.P.map ρ+M*g.R.map ρ)
 den:d.akT ρ A B=akH (ρ ∘ x) sᶜ*(L*g.Q.map ρ+M*g.S.map ρ)
 agI:∀i∈s,eval (ρ (x i)) (d.akT ρ A B)≠0
theorem residual(hx:Function.Injective x)(hg:g.a≤g.b)
  (ha:d.a+A.natDegree≤n)(hb:d.b+B.natDegree≤n)
  (hq:d.akT ρ A B≠0)(hs:s=d.alf ρ A B):
  ∃t,t+g.a+sᶜ.card=n∧Nonempty (d.Residual g ρ A B t):=by
 have hin:=ρ.injective.comp hx
 have htm:Matches (ρ ∘ x) (ρ ∘ w) univ (d.akS ρ A B) (d.akT ρ A B):=
  (d.lift ρ).left.combine (d.lift ρ).right A B
 have htf:Fit D n (d.akS ρ A B) (d.akT ρ A B):=
  (d.lift ρ).akj.combine (d.lift ρ).akk A B ha hb
 have hmem:∀i,i∈s↔eval ((ρ ∘ x) i) (d.akT ρ A B)≠0:=
  fun i=>hs.symm ▸ d.akN ρ A B i
 obtain⟨U,V,hU,hV,hm,hf,hc⟩:=a5M hin htm htf hq hmem
 obtain⟨L,M,hL,hM,hu,hv⟩:=(g.lift ρ).solve hin hm hf
 change Small g.a (n-sᶜ.card) L at hL
 change Small g.b (n-sᶜ.card) M at hM
 have hne:L≠0∨M≠0:=by
  by_contra! hh
  apply hq
  rw[hV,hv,hh.1,hh.2,zero_mul,zero_mul,zero_add,mul_zero]
 have hc':g.a≤n-sᶜ.card:=hne.elim (fun h=>hL.le h) (fun h=>hg.trans (hM.le h))
 refine⟨n-sᶜ.card-g.a,by omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi=>(hmem i).mp hi⟩⟩⟩
 · rcases hL with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rcases hM with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rw[hU,hu]
   rfl
 · rw[hV,hv]
   rfl
end Duo
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial
open scoped Classical
variable{E:Type} [Field E]{a b d k m n y:ℕ}
variable{V W L M R S A B:Polynomial E}
def Approx(V W:Polynomial E)(d y:ℕ)(L M:Polynomial E):Prop:=
 (L≠0∨M≠0)∧L.natDegree<y+d∧M.natDegree+d<y ∧
  Polynomial.X^(2*y)∣V*L+W*M
theorem au3{f:Polynomial E}(hd:f.natDegree<n)
  (h:Polynomial.X^n∣f):f=0:=by
 by_contra hn
 have he:=Polynomial.natDegree_le_of_dvd h hn
 rw[natDegree_X_pow] at he
 exact hd.not_ge he
theorem auF{f g:Polynomial E}(hg:g≠0)
  (hd:g.natDegree+m≤n)(h:Polynomial.X^n∣g*f):
  Polynomial.X^m∣f:=by
 by_cases hf:f=0
 · rw[hf];exact dvd_zero _
 have h₁:n≤(g*f).rootMultiplicity 0:=
  (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
 rw[rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
 have h₂:g.rootMultiplicity 0≤g.natDegree:=by
  have hx:(Polynomial.X:Polynomial E)^(g.rootMultiplicity 0)∣g:=by
   simpa using ((le_rootMultiplicity_iff hg (a:=0)).mp le_rfl)
  simpa only[natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
 have h₃:m≤f.rootMultiplicity 0:=by omega
 simpa using (le_rootMultiplicity_iff hf).mp h₃
theorem bfv(hv:¬ Polynomial.X∣V)
  (hL:Polynomial.X^n∣V*L+W*M)(hR:Polynomial.X^n∣V*R+W*S)
  (hs:L.natDegree+S.natDegree<n)(hr:M.natDegree+R.natDegree<n):
  L*S=M*R:=by
 apply sub_eq_zero.mp
 apply au3 (lt_of_le_of_lt (natDegree_sub_le _ _)
  (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
 apply prime_X.pow_dvd_of_dvd_mul_left n hv
 rw[show V*(L*S-M*R)=(V*L+W*M)*S-(V*R+W*S)*M by ring]
 exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)
namespace Approx
theorem nonzero(h:Approx V W d y L M)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W):
  L≠0∧M≠0:=by
 obtain⟨hne,hl,hm,hf⟩:=h
 constructor
 · intro h
   have hM:=hne.resolve_left (not_not.mpr h)
   rw[h,mul_zero,zero_add] at hf
   exact hM (au3 (by omega:M.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
 · intro h
   have hL:=hne.resolve_right (not_not.mpr h)
   rw[h,mul_zero,add_zero] at hf
   exact hL (au3 (by omega:L.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))
theorem bfu(h:Approx V W d y L M)(h':Approx V W d (y+1) R S)
  (hv:¬Polynomial.X∣V):L*S=M*R:=by
 obtain⟨_,hl,hm,h₀⟩:=h
 obtain⟨_,hr,hs,h₁⟩:=h'
 exact bfv hv h₀ ((pow_dvd_pow _ (by omega:2*y≤2*(y+1))).trans h₁)
  (by omega) (by omega)
theorem bfx(h:Approx V W d a L M)(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃U T,Approx V W d b U T∧L*T=M*U:=by
 induction b,hab using Nat.le_induction with
 | base=>exact⟨L,M,h,mul_comm ..⟩
 | succ k ha ih=>
  obtain⟨U,T,hk,he⟩:=ih (fun y hy hy'=>all y hy (Nat.le_succ_of_le hy'))
  obtain⟨U',T',h'⟩:=all (k+1) (Nat.le_succ_of_le ha) le_rfl
  have hf:=hk.bfu h' hv
  refine⟨U',T',h',?_⟩
  apply mul_left_cancel₀ (hk.nonzero hv hw).1
  linear_combination L*hf+U'*he
end Approx
theorem atV{L M:Polynomial E}(hl:L≠0)(hm:M≠0):
  ∃C A B:Polynomial E,C≠0∧A≠0∧B≠0 ∧
   IsCoprime A B∧L=C*A∧M=C*B:=by
 let C:=GCDMonoid.gcd L M
 have hc:C≠0:=gcd_ne_zero_of_right hm
 refine⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
  isCoprime_div_gcd_div_gcd hm,?_,?_⟩
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm
theorem bfr(hc:IsCoprime A B)(ha:A≠0)(h:A*M=B*L):
  ∃C:Polynomial E,L=C*A∧M=C*B:=by
 have hd:A∣L:=hc.dvd_of_dvd_mul_left (by rw[←h];exact dvd_mul_right _ _)
 obtain⟨C,hC⟩:=hd
 refine⟨C,hC.trans (mul_comm _ _),?_⟩
 apply mul_left_cancel₀ ha
 rw[h,hC]
 ring
structure Primitive(V W:Polynomial E) (d x n:ℕ) where
 A:Polynomial E
 B:Polynomial E
 ak2:A≠0
 auE:B≠0
 gcd:IsCoprime A B
 aj7:A.natDegree≤x+d
 aj8:B.natDegree+d≤x
 full:A.natDegree=x+d∨B.natDegree+d=x
 adO:Polynomial.X^n∣V*A+W*B
theorem bfq(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃x,d≤x∧x<a∧Nonempty (Primitive V W d x (b+x)):=by
 obtain⟨L,M,h⟩:=all a le_rfl hab
 obtain⟨R,S,hb,he⟩:=h.bfx hv hw hab all
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨hr,hs⟩:=hb.nonzero hv hw
 obtain⟨C,A,B,hc,ha,hb',cop,hL,hM⟩:=atV hl hm
 have h':A*S=B*R:=by
  apply mul_left_cancel₀ hc
  rw[←mul_assoc, ←mul_assoc, ←hL, ←hM]
  exact he
 obtain⟨C',hR,hS⟩:=bfr cop ha h'
 have hc':C'≠0:=by
  intro h0
  apply hr
  rw[hR,h0,zero_mul]
 obtain⟨_,h₁,h₂,_⟩:=h
 obtain⟨_,h₃,h₄,h₅⟩:=hb
 rw[hL,natDegree_mul hc ha] at h₁
 rw[hM,natDegree_mul hc hb'] at h₂
 rw[hR,natDegree_mul hc' ha] at h₃
 rw[hS,natDegree_mul hc' hb'] at h₄
 let x:=max (A.natDegree-d) (B.natDegree+d)
 have hx:x=max (A.natDegree-d) (B.natDegree+d):=rfl
 refine⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
 apply auF hc' (by omega:C'.natDegree+(b+x)≤2*b)
 rw[show C'*(V*A+W*B)=V*R+W*S by rw[hR,hS];ring]
 exact h₅
namespace Primitive
variable{x:ℕ}(p:Primitive V W d x n)
theorem kernel(hv:¬Polynomial.X∣V)(hprec:2*x+k≤n)(hk:0<k):
  (L.natDegree<x+d+k∧M.natDegree+d<x+k ∧
   Polynomial.X^(2*x+k)∣V*L+W*M)↔
  ∃C:Polynomial E,C.natDegree<k∧L=C*p.A∧M=C*p.B:=by
 have hd:=p.aj8
 have ha:=p.aj7
 have hc:=(pow_dvd_pow Polynomial.X hprec).trans p.adO
 constructor
 · rintro ⟨hl,hm,hf⟩
   have ray:p.A*M=p.B*L:=bfv hv hc hf (by omega) (by omega)
   obtain⟨C,hL,hM⟩:=bfr p.gcd p.ak2 ray
   refine⟨C,?_,hL,hM⟩
   by_cases hC:C=0
   · simpa[hC] using hk
   rw[hL,natDegree_mul hC p.ak2] at hl
   rw[hM,natDegree_mul hC p.auE] at hm
   have:=p.full
   omega
 · rintro ⟨C,hC,rfl,rfl⟩
   refine⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
   · have h':(C*p.B).natDegree≤C.natDegree+p.B.natDegree:=natDegree_mul_le
     omega
   · rw[show V*(C*p.A)+W*(C*p.B)=C*(V*p.A+W*p.B) by ring]
     exact dvd_mul_of_dvd_right hc _
end Primitive
end
section
open Polynomial Matrix Finset
open scoped Classical
abbrev Col(a b:ℕ):=Fin a ⊕ Fin b
def index{a b:ℕ}:Col a b→ℕ:=Sum.elim Fin.val Fin.val
variable{R:Type} [CommRing R]{a b m k d n x:ℕ}
def alu(V W:Polynomial R)(i:ℕ):Col a b→R:=
 Sum.elim (fun j=>(V*Polynomial.X^(j:ℕ)).coeff i)
  (fun j=>(W*Polynomial.X^(j:ℕ)).coeff i)
def alV(V W:Polynomial R)(a b m:ℕ):Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i=>alu V W i
def square(V W:Polynomial R)(a b:ℕ):Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i=>alu V W (finSumFinEquiv i)
def akC(v:Col a b→R):=Polynomial.ofFn a (v ∘ Sum.inl)
def alh(v:Col a b→R):=Polynomial.ofFn b (v ∘ Sum.inr)
theorem row_sum(V:Polynomial R)(i:ℕ)(v:Fin a→R):
  ∑j:Fin a,(V*Polynomial.X^(j:ℕ)).coeff i*v j =
   (V*Polynomial.ofFn a v).coeff i:=by
 rw[ofFn_eq_sum_monomial,mul_sum,finsetSum_coeff]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_comm (C _), ←mul_assoc,coeff_mul_C]
theorem bft(V W:Polynomial R)(i:ℕ)(v:Col a b→R):
  alu V W i ⬝ᵥ v=(V*akC v+W*alh v).coeff i:=by
 rw[dotProduct,Fintype.sum_sum_type,coeff_add]
 exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))
theorem bfy{v:Col a b→R}(hl:akC v=0)(hr:alh v=0):
  v=0:=by
 have h₁:v ∘ Sum.inl=0:=injective_ofFn a (hl.trans (ofFn_zero a).symm)
 have h₂:v ∘ Sum.inr=0:=injective_ofFn b (hr.trans (ofFn_zero b).symm)
 funext j
 cases j with
 | inl j=>exact congrFun h₁ j
 | inr j=>exact congrFun h₂ j
theorem alW(V W:Polynomial R)(v:Col a b→R):
  alV V W a b m *ᵥ v=0↔
   Polynomial.X^m∣V*akC v+W*alh v:=by
 rw[ X_pow_dvd_iff]
 constructor
 · intro h j hj
   rw[←bft]
   exact congrFun h (⟨j,hj⟩:Fin m)
 intro h
 funext i
 exact(bft _ _ i _).trans (h i i.isLt)
theorem awK(V W:Polynomial R)(v:Col a b→R):
  square V W a b *ᵥ v=0↔
   Polynomial.X^(a+b)∣V*akC v+W*alh v:=by
 rw[ X_pow_dvd_iff]
 constructor
 · intro h j hj
   obtain⟨i,hi⟩:=(finSumFinEquiv (m:=a) (n:=b)).surjective ⟨j,hj⟩
   have hh:alu V W (finSumFinEquiv i) ⬝ᵥ v=0:=congrFun h i
   rw[bft,hi] at hh
   exact hh
 intro h
 funext i
 exact(bft _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)
theorem bfw(V:Polynomial R)(v:Fin k→R):
  (Matrix.of (fun i:Fin a=>fun j:Fin k=>
   (V*Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v=toFn a (V*Polynomial.ofFn k v):=by
 funext i
 exact row_sum V i v
def alx(A B:Polynomial R)(a b k:ℕ):Matrix (Col a b) (Fin k) R:=
 Matrix.of (Sum.elim
  (fun i j=>(A*Polynomial.X^(j:ℕ)).coeff i)
  (fun i j=>(B*Polynomial.X^(j:ℕ)).coeff i))
theorem alb(A B:Polynomial R)(v:Fin k→R)(h:A.natDegree+k≤a):
  akC (alx A B a b k *ᵥ v)=A*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,akC]
 unfold akC
 change Polynomial.ofFn a ((Matrix.of fun i:Fin a=>fun j:Fin k=>
  (A*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[bfw]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
theorem alc(A B:Polynomial R)(v:Fin k→R)(h:B.natDegree+k≤b):
  alh (alx A B a b k *ᵥ v)=B*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,alh]
 unfold alh
 change Polynomial.ofFn b ((Matrix.of fun i:Fin b=>fun j:Fin k=>
  (B*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[bfw]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
section
variable{E:Type} [Field E]{V W:Polynomial E}{y:ℕ}
theorem avi(hy:d<y)(hs:(square V W (y+d) (y-d)).det=0):
  ∃L M,Approx V W d y L M:=by
 obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hs
 rw[awK,show y+d+(y-d)=2*y by omega] at h
 refine⟨akC v,alh v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
 · by_contra! hn
   exact hv (bfy hn.1 hn.2)
 · have he:(alh v).natDegree<y-d:=ofFn_natDegree_lt (by omega) _
   omega
theorem amT{l u:ℕ}(hd:d<l)(h:l≤u)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hs:∀y,l≤y→y≤u→(square V W (y+d) (y-d)).det=0):
  ∃x,d≤x∧x<l∧Nonempty (Primitive V W d x (u+x)):=
 bfq hv hw h (fun y hl hu=>
  avi (hd.trans_le hl) (hs y hl hu))
end
end
end ie4
end
end
section
noncomputable section
namespace ie4
open Matrix Module
open scoped Classical
variable{I J U E R:Type} [Fintype I][Fintype J][Fintype U]
 [DecidableEq I][DecidableEq J][CommRing R][Field E]
def alH(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):R:=
 ((fromRows M N).submatrix id e).det
theorem alK(e:(I ⊕ J) ≃ U)
  (M:Matrix I U E)(A:Matrix U J E)
  (H:∀v,M *ᵥ v=0↔ ∃w,A *ᵥ w=v)
  (Hin:∀v,A *ᵥ v=0→v=0):
  ∃c:E,c≠0∧ ∀N:Matrix J U E,alH e M N=c*(N*A).det:=by
 have ker:LinearMap.ker M.mulVecLin=LinearMap.range A.mulVecLin:=by
  ext v
  exact H v
 have surj:Function.Surjective M.mulVec:=by
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hd:=M.mulVecLin.finrank_range_add_finrank_ker
  have hp:=A.mulVecLin.finrank_range_le
  have ht:=Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw[ker,Module.finrank_pi] at hd
  rw[Module.finrank_pi] at hp ht ⊢
  have he:=Fintype.card_congr e
  rw[Fintype.card_sum] at he
  omega
 obtain⟨B,hB⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
 have hA:M*A=0:=by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw[zero_mulVec,←mulVec_mulVec]
  exact(H _).mpr ⟨_,rfl⟩
 let T:=(fromCols B A).submatrix e id
 have hT:T.det≠0:=by
  intro hd
  obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hx:fromCols B A *ᵥ v=0:=by
   funext i
   obtain⟨j,rfl⟩:=e.surjective i
   exact congrFun h j
  rw[fromCols_mulVec] at hx
  have h1:=congrArg (fun z=>M *ᵥ z) hx
  change M *ᵥ (_+_)=M *ᵥ 0 at h1
  rw[mulVec_add,mulVec_mulVec,mulVec_mulVec,hA,hB,one_mulVec,
   zero_mulVec,add_zero,mulVec_zero] at h1
  rw[h1,mulVec_zero,zero_add] at hx
  have h2:=Hin _ hx
  apply hv
  funext i
  cases i with
  | inl i=>exact congrFun h1 i
  | inr j=>exact congrFun h2 j
 refine⟨T.det⁻¹,inv_ne_zero hT,fun N=> ?_⟩
 apply mul_left_cancel₀ hT
 rw[←mul_assoc,mul_inv_cancel₀ hT,one_mul]
 rw[mul_comm,alH,←Matrix.det_mul]
 unfold T
 rw[submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
  det_fromBlocks_zero₁₂,det_one,one_mul]
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Matrix
open scoped Classical
variable{E:Type} [Field E]{V W:Polynomial E}{x d a b m k n:ℕ}
theorem alm{v w:Col a b→E}(l:akC v=akC w)
  (r:alh v=alh w):v=w:=by
 have hl:v ∘ Sum.inl=w ∘ Sum.inl:=injective_ofFn a l
 have hr:v ∘ Sum.inr=w ∘ Sum.inr:=injective_ofFn b r
 funext j
 cases j with
 | inl j=>exact congrFun hl j
 | inr j=>exact congrFun hr j
namespace Primitive
variable(p:Primitive V W d x n)
theorem alv(ha:a=x+d+k)(v:Fin k→E)
  (h:alx p.A p.B a b k *ᵥ v=0):v=0:=by
 have h':p.A*ofFn k v=0:=by
  rw[←alb (b:=b) p.A p.B v
   (show p.A.natDegree+k≤a from by have:=p.aj7;omega),h]
  exact ofFn_zero _
 exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.ak2 |>.trans
  (ofFn_zero _).symm)
theorem ald(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(v:Col a b→E):
  alV V W a b m *ᵥ v=0↔ ∃w,alx p.A p.B a b k *ᵥ w=v:=by
 have hd:=p.aj8
 have hl:p.A.natDegree+k≤a:=by have:=p.aj7;omega
 have hr:p.B.natDegree+k≤b:=by omega
 rw[alW,hm]
 have H:=p.kernel (L:=akC v) (M:=alh v) hv (by omega) hk
 constructor
 · intro h
   have h₁:(akC v).natDegree<a:=ofFn_natDegree_lt (by omega) _
   have h₂:(alh v).natDegree<b:=ofFn_natDegree_lt (by omega) _
   obtain⟨C,hc,hA,hB⟩:=H.mp ⟨by omega,by omega,h⟩
   refine⟨toFn k C,alm ?_ ?_⟩
   · rw[alb _ _ _ hl,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hA,mul_comm]
   · rw[alc _ _ _ hr,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hB,mul_comm]
 rintro ⟨w,hw⟩
 refine(H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
 · rw[←hw,alb _ _ _ hl,mul_comm]
 · rw[←hw,alc _ _ _ hr,mul_comm]
theorem akY(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(e:(Fin m ⊕ Fin k) ≃ Col a b):
  ∃c:E,c≠0∧ ∀N:Matrix (Fin k) (Col a b) E,
   alH e (alV V W a b m) N=c*(N*alx p.A p.B a b k).det:=
 alK e _ _ (p.ald hv ha hb hm hp hk) (p.alv ha)
end Primitive
end
section
open Polynomial Finset
open scoped Classical
variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]
 {x w:J→E}{D n t d k:ℕ}{ρ:E →+* F}
 {V W A B:Polynomial F}
namespace Duo
variable(g:Duo x w univ D)
theorem amb(hx:∀i,x i≠0):
  eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R≠0:=by
 rw[←eval_mul,←eval_mul,←eval_sub,g.det,akH,eval_prod]
 exact prod_ne_zero_iff.mpr fun i _=>by
  rw[eval_sub,eval_X,eval_C,zero_sub]
  exact neg_ne_zero.mpr (hx _)
theorem akV(hx:∀i,x i≠0)
  (hp:eval 0 (g.akS ρ A B)=0)(hq:eval 0 (g.akT ρ A B)=0):
  eval 0 A=0∧eval 0 B=0:=by
 let D:=g.lift ρ
 have hh:=D.amb (fun i=>(map_ne_zero_iff ρ ρ.injective).mpr (hx i))
 change eval 0 (D.P*A+D.R*B)=0 at hp
 change eval 0 (D.Q*A+D.S*B)=0 at hq
 rw[eval_add,eval_mul,eval_mul] at hp hq
 constructor
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.S*hp-eval 0 D.R*hq
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.P*hq-eval 0 D.Q*hp
theorem akU(ρ:E →+* F)(A B:Polynomial F)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.akT ρ A B≠0):
  (g.akT ρ A B).natDegree+D≤n:=by
 have H:Fit D n (g.akS ρ A B) (g.akT ρ A B):=
  (g.lift ρ).akj.combine (g.lift ρ).akk A B ha hb
 exact H.den.resolve_left hq
theorem active(hx:Function.Injective x)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.akT ρ A B≠0)(hn:n<Fintype.card J+D):
  (g.alf ρ A B).Nonempty:=by
 by_contra hempty
 have hall (i:J) (_:i∈(univ:Finset J)):eval ((ρ ∘ x) i) (g.akT ρ A B)=0:=
  not_not.mp fun h=>hempty ⟨i,(g.akN _ _ _ _).mpr h⟩
 have hh:=Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
  (ρ.injective.comp hx).injOn hall
 rw[card_univ] at hh
 have:=g.akU _ _ _ ha hb hq
 omega
end Duo
theorem Primitive.akW(p:Primitive V W d t n)(g:Duo x w univ D)
  (ρ:E →+* F)(u:F)(hx:∀i,x i≠0)(hn:0<n)
  (hv:eval 0 V=eval 0 (g.P.map ρ)-u*eval 0 (g.Q.map ρ))
  (hw:eval 0 W=eval 0 (g.R.map ρ)-u*eval 0 (g.S.map ρ)):
  g.akT ρ p.A p.B≠0:=by
 have hc:eval 0 (V*p.A+W*p.B)=0:=by
  obtain⟨G,hG⟩:=p.adO
  rw[hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
 rw[eval_add,eval_mul,eval_mul,hv,hw] at hc
 intro h
 have hq:eval 0 (g.akT ρ p.A p.B)=0:=by rw[h,eval_zero]
 have hp:eval 0 (g.akS ρ p.A p.B)=0:=by
  unfold Duo.akT at hq
  unfold Duo.akS
  rw[eval_add,eval_mul,eval_mul] at hq ⊢
  linear_combination hc+u*hq
 obtain⟨hA,hB⟩:=g.akV hx hp hq
 obtain⟨L,M,hLM⟩:=p.gcd
 have he:=congrArg (eval (0:F)) hLM
 rw[eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
 exact zero_ne_one he
end
section
open Finset
open scoped Classical
variable{x d m a b k e:ℕ}
def akA(m:ℕ):= ∑i:Fin m,i.val
def aj3(a b:ℕ):= ∑j:Col a b,index j
def alX(e k:ℕ):=k*e+akA k
def alZ(d x k e:ℕ):=x*x-d*d+k*e
theorem akB(m:ℕ):2*akA m+m=m*m:=by
 rw[akA,Fin.sum_univ_eq_sum_range (fun i=>i),mul_comm,sum_range_id_mul_two]
 cases m<;>simp only[Nat.succ_sub_one,Nat.zero_sub]<;>ring
theorem aj4(a b:ℕ):aj3 a b=akA a+akA b:=by
 rw[aj3,Fintype.sum_sum_type]
 rfl
theorem alU(s:Finset ℕ):
  s.card*s.card≤2*(∑i∈s,i)+s.card:=by
 induction s using Finset.induction_on_max with
 | empty=>simp
 | insert i s h ih=>
  have hn:i∉s:=fun hi=>(h _ hi).false
  have hs:s⊆range i:=fun j hj=>mem_range.mpr (h j hj)
  have hc:s.card≤ i:=by simpa using card_le_card hs
  rw[card_insert_of_notMem hn,sum_insert hn]
  nlinarith only[hc,ih]
theorem alY(f:Fin k→Fin (e+k))(hf:Function.Injective f):
  (∑i,(f i).val)≤alX e k:=by
 let g:=fun i=>e+k-1-(f i).val
 have hg:Function.Injective g:=by
  intro i j h
  apply hf
  apply Fin.ext
  unfold g at h
  have:=(f i).isLt
  have:=(f j).isLt
  omega
 have hlo:=alU (univ.image g)
 rw[card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
 have ht:(∑i,(f i).val)+(∑i,g i)+k=k*(e+k):=by
  have ht:(∑i,((f i).val+g i+1))= ∑_:Fin k,(e+k):=by
   exact sum_congr rfl fun i _=>by unfold g;have:=(f i).isLt;omega
  simpa[sum_add_distrib] using ht
 unfold alX
 nlinarith only[hlo,ht,akB k]
theorem ak8(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hd:d≤x)(e:ℕ):
  akA m+alX e k=aj3 a b+alZ d x k e:=by
 rw[aj4,alX,alZ]
 have hx:x*x-d*d+d*d=x*x:=Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
 have ha₂:=congrArg (fun i:ℕ=>i*i) ha
 have hm₂:=congrArg (fun i:ℕ=>i*i) hm
 have hb':b*b+2*d*(x+k)=(x+k)*(x+k)+d*d:=by
  rw[←hb]
  ring
 nlinarith only[hx,ha,hb,hm,ha₂,hm₂,hb',akB a,akB b,
  akB m,akB k]
theorem alE(hd:d≤x):
  akA (x+d+(x-d))=aj3 (x+d) (x-d)+(x*x-d*d):=by
 have h:=ak8 (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
  (by omega) (by omega) (by omega) hd 0
 simpa[alX,alZ,show akA 0=0 by simp[akA]] using h
end
section
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E σ I:Type} [Field E][Fintype I][DecidableEq I]{w:σ→ℕ}
 {c s n d x a b r q i j:ℕ}
def ajX(w:σ→ℕ)(c s i j:ℕ)(p:MvPolynomial σ E):Prop:=
 p≠0→j≤ i∧abo w ((i-j)*c+s) p
theorem ak7{M:Matrix I I (MvPolynomial σ E)}(u v h:I→ℕ)
  (hh:∀i j,ajX w c (h i) (u i) (v j) (M i j))
  (hu:(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q):
  abo w (r*c+q) M.det:=by
 rw[det_apply']
 refine abo.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
 refine abo.alo ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he]
   exact abo.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply(abo.prod (fun i _=>(hc i).2)).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega
structure ajS(w:σ→ℕ) (c s n:ℕ) (V W:Polynomial (MvPolynomial σ E)):Prop where
 left:∀i<n,abo w (i*c+s) (V.coeff i)
 right:∀i<n,abo w (i*c+s) (W.coeff i)
variable{V W:Polynomial (MvPolynomial σ E)}
theorem ak9(h:∀i<n,abo w (i*c+s) (V.coeff i))(hi:i<n):
  ajX w c s i j ((V*Polynomial.X^j).coeff i):=by
 rw[coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,h _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem ajS.row(h:ajS w c s n V W)(hi:i<n)(j:Col a b):
  ajX w c s i (index j) (alu V W i j):=by
 cases j with
 | inl j=>exact ak9 h.left hi
 | inr j=>exact ak9 h.right hi
theorem ajS.square(h:ajS w c s n V W)(hd:d≤x)(hn:2*x≤n):
  abo w ((x*x-d*d)*c+2*x*s) (ie4.square V W (x+d) (x-d)).det:=by
 refine ak7 (fun i=>(finSumFinEquiv i).val) index (fun _=>s)
  (fun i j=>h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
 · rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact le_of_eq ((alE hd).trans (add_comm _ _))
 · rw[sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    smul_eq_mul,show x+d+(x-d)=2*x by omega]
end
section
open Polynomial Matrix Finset
open scoped Classical
variable{R E:Type} [CommRing R][Field E]{m n a b k:ℕ}
 {φ:R →+* E}{D:R}{V W:Polynomial R}{P Q:Polynomial E}
structure ajW(φ:R →+* E) (D:R) (V W:Polynomial R)
  (P Q:Polynomial E)(m:ℕ):Prop where
 unit:φ D≠0
 left:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i
 right:∀i< m,φ (W.coeff i)=(φ D)^i*Q.coeff i
def ak5(D:R)(V W:Polynomial R)(a b m:ℕ):
  Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i j=>D^index j*alu V W i j
def amc(D:R)(V W:Polynomial R)(a b:ℕ):
  Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i j=>D^index j*square V W a b i j
theorem akg:
  (amc D V W a b).det =
   (∏j:Col a b,D^index j)*(square V W a b).det:=
 Matrix.det_mul_row _ _
theorem aly(h:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i)
  {i:ℕ}(hi:i< m)(j:ℕ):
  φ (D^j*(V*Polynomial.X^j).coeff i) =
   (φ D)^i*(P*Polynomial.X^j).coeff i:=by
 rw[coeff_mul_X_pow',coeff_mul_X_pow',map_mul,map_pow]
 by_cases hh:j≤ i
 · rw[ite_eq_left hh,ite_eq_left hh,h _ (by omega),←mul_assoc,←pow_add,Nat.add_sub_of_le hh]
 rw[ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]
namespace ajW
variable(h:ajW φ D V W P Q n)
include h in
theorem row{i:ℕ}(hi:i<n)(j:Col a b):
  φ (D^index j*alu V W i j)=(φ D)^i*alu P Q i j:=by
 cases j with
 | inl j=>exact aly h.left hi j
 | inr j=>exact aly h.right hi j
include h in
theorem alD(hn:a+b≤n):
  φ (∏j:Col a b,D^index j)*φ (square V W a b).det =
   (∏i:Col a b,(φ D)^(finSumFinEquiv i).val)*(square P Q a b).det:=by
 rw[←map_mul, ←akg,RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j
include h in
theorem alG(hn:a+b≤n):
  φ (square V W a b).det=0↔(square P Q a b).det=0:=by
 have hd₁:φ (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 have hd₂:(∏i:Col a b,(φ D)^(finSumFinEquiv i).val)≠0:=
  prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 have hc:=congrArg (· = 0) (h.alD hn)
 simpa only[mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc
include h in
theorem alJ(hn:m≤n)(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (N:Matrix (Fin k) (Col a b) R):
  φ (alH e (ak5 D V W a b m) N) =
   (∏i:Fin m,(φ D)^i.val)*alH e (alV P Q a b m) (N.map φ):=by
 let v:Fin m ⊕ Fin k→E:=Sum.elim (fun i=>(φ D)^i.val) (fun _=>1)
 have hp:(∏i:Fin m,(φ D)^i.val)= ∏i,v i:=by
  simp[Fintype.prod_sum_type,v]
 rw[hp,alH,alH,RingHom.map_det, ←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>exact h.row (i.isLt.trans_le hn) (e j)
 | inr i=>
  change φ (N i (e j))=1*φ (N i (e j))
  simp
end ajW
end
section
open Matrix Finset
open scoped Classical
variable{R I J U V:Type} [CommRing R][Fintype I][Fintype J][Fintype V]
 [DecidableEq I][DecidableEq J]
theorem alP(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):
  alH e M N=((fromRows M N).submatrix id e).transpose.det:=
 (det_transpose _).symm
theorem alO(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (B:Matrix J V R)(A:Matrix V U R):
  alH e M (B*A) =
   ∑f:J→V,(∏i,B i (f i))*alH e M (A.submatrix f id):=by
 simp only[alP,det_apply',transpose_apply,submatrix_apply,id_eq,
  Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
 simp_rw [prod_univ_sum (fun _:J=>(univ:Finset V)) (fun j v=>B j v*A v _),
  Fintype.piFinset_univ,mul_sum]
 rw[sum_comm]
 refine sum_congr rfl fun f _=> ?_
 refine sum_congr rfl fun π _=> ?_
 rw[prod_mul_distrib]
 ring
omit [Fintype V] in
theorem alN(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (A:Matrix V U R){f:J→V}(h:¬Function.Injective f):
  alH e M (A.submatrix f id)=0:=by
 unfold Function.Injective at h
 push Not at h
 obtain⟨i,j,he,hij⟩:=h
 have hne:(Sum.inr i:I ⊕ J)≠Sum.inr j:=fun hh=>hij (Sum.inr.inj hh)
 unfold alH
 apply Matrix.det_zero_of_row_eq hne
 funext l
 simp only[submatrix_apply,id_eq,fromRows_apply_inr,he]
end
section
open Polynomial Matrix Finset
open scoped Classical
variable{E:Type} [Field E]{m n a b k:ℕ}
def ak3(U V:Polynomial E){a b:ℕ}:Col a b→ Polynomial E:=
 Sum.elim (fun j=>U*Polynomial.X^(j:ℕ)) (fun j=>V*Polynomial.X^(j:ℕ))
def completion(U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)(a b:ℕ):
  Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>L i (ak3 U V j)
def akx(c:E)(i:ℕ):Polynomial E →ₗ[E] E:=
 lcoeff E i ∘ₗ taylor c
def akv(P:Polynomial E)(c:E)(k:ℕ):Matrix (Fin k) (Fin k) E:=
 Matrix.of fun i j=>(taylor c (P*Polynomial.X^(j:ℕ))).coeff i
theorem aj6(P:Polynomial E)(c:E)(k:ℕ):
  (akv P c k).det=(eval c P)^k:=by
 let L:=Matrix.of fun i j:Fin k=>(taylor c P*Polynomial.X^(j:ℕ)).coeff i
 let U:=Matrix.of fun i j:Fin k=>(taylor c (Polynomial.X^(j:ℕ):Polynomial E)).coeff i
 have hL:L.IsLowerTriangular:=by
  intro i j h
  change i.val<j.val at h
  rw[show L i j=_ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
 have hU:U.IsUpperTriangular:=by
  intro i j h
  change j.val< i.val at h
  exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor,natDegree_X_pow];exact h)
 have mU (i:Fin k):U i i=1:=by
  have h:=coeff_taylor_natDegree c (Polynomial.X^(i:ℕ):Polynomial E)
  rw[natDegree_X_pow,leadingCoeff_X_pow] at h
  exact h
 have mL (i:Fin k):L i i=eval c P:=by
  dsimp only[L,Matrix.of_apply]
  rw[coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero]
 have h:akv P c k=L*U:=by
  ext i j
  rw[Matrix.mul_apply,akv,Matrix.of_apply,taylor_mul]
  change _= ∑r:Fin k,(taylor c P*Polynomial.X^(r:ℕ)).coeff i *
   toFn k (taylor c (Polynomial.X^(j:ℕ):Polynomial E)) r
  rw[row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
   (by rw[natDegree_taylor,natDegree_X_pow];exact j.isLt)]
 rw[h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
 simp[mL,mU]
theorem ako(L:Polynomial E →ₗ[E] E)(P:Polynomial E)(v:Fin a→E):
  ∑j:Fin a,L (P*Polynomial.X^(j:ℕ))*v j =
   L (P*Polynomial.ofFn a v):=by
 rw[ofFn_eq_sum_monomial,mul_sum,map_sum]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_left_comm, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
theorem akn(L:Polynomial E →ₗ[E] E)(U V:Polynomial E)
  (v:Col a b→E):
  (fun j=>L (ak3 U V j)) ⬝ᵥ v=L (U*akC v+V*alh v):=by
 rw[dotProduct,Fintype.sum_sum_type,map_add]
 exact congrArg₂ (· + ·) (ako L U (v ∘ Sum.inl)) (ako L V (v ∘ Sum.inr))
theorem akf(A B U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)(i j:Fin k):
  (completion U V L a b*alx A B a b k) i j =
   L i ((U*A+V*B)*Polynomial.X^(j:ℕ)):=by
 let v:=(alx A B a b k).col j
 have hA:akC v=A*Polynomial.X^(j:ℕ):=by
  change ofFn a (toFn a (A*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 have hB:alh v=B*Polynomial.X^(j:ℕ):=by
  change ofFn b (toFn b (B*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 change (fun j=>L i (ak3 U V j)) ⬝ᵥ v=_
 rw[akn,hA,hB,add_mul,mul_assoc,mul_assoc V]
theorem aky(A B U V:Polynomial E)(c:E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b):
  (completion U V (fun i:Fin k=>akx c i) a b*alx A B a b k).det =
   (eval c (U*A+V*B))^k:=by
 rw[←aj6]
 congr 1
 ext i j
 exact akf A B U V _ ha hb i j
end
section
open Polynomial Matrix Finset abk.Geometry
open scoped Classical
variable{E σ I J U V:Type} [Field E][Fintype I][DecidableEq I]
 [Fintype J][DecidableEq J][Fintype U][Fintype V]
 {d m:ℕ}{a:σ→E}
local notation "R" => MvPolynomial σ E
theorem ala{M:Matrix I I R}(P:U→I→E)(Q:U→I→E)
  (h:∀i j,MvPolynomial.eval a (M i j)= ∑l,P l i*Q l j)
  (he:Fintype.card U+m≤Fintype.card I):
  M.det∈afE a m:=by
 let v:=(Fintype.equivFin I).symm
 let u:=(Fintype.equivFin U).symm
 rw[←det_submatrix_equiv_self v M]
 refine abk.aj0.defect (fun l i=>P (u l) (v i))
  (fun l j=>Q (u l) (v j)) (fun i j=> ?_) he
 rw[submatrix_apply,h]
 exact(Equiv.sum_comp u (fun l=>P l (v i)*Q l (v j))).symm
theorem ake(L:Polynomial E →ₗ[E] E){P:Polynomial E}
  (h:P.natDegree<d):
  L P= ∑i:Fin d,L (Polynomial.X^(i:ℕ))*P.coeff i:=by
 conv=>lhs;rw[←ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
 rw[map_sum]
 apply sum_congr rfl
 intro i _
 rw[←C_mul_X_pow_eq_monomial, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
 rfl
theorem alj{M:Matrix I I R}(L:I→ Polynomial E →ₗ[E] E)(P:I→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  M.det∈afE a m:=by
 refine ala (fun (l:Fin d) i=>L i (Polynomial.X^(l:ℕ)))
  (fun l j=>(P j).coeff l) (fun i j=> ?_) (by rwa[Fintype.card_fin])
 rw[h]
 exact ake _ (hp _)
theorem alI(e:(I ⊕ J) ≃ V){M:Matrix I V R}(N:Matrix J V R)
  (L:I→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  alH e M N∈afE a m:=by
 let A:Fin d ⊕ J→I ⊕ J→E:=Sum.elim
  (fun l=>Sum.elim (fun i=>L i (Polynomial.X^(l:ℕ))) (fun _=>0))
  (fun l=>Sum.elim (fun _=>0) (fun j=>if l=j then 1 else 0))
 let B:Fin d ⊕ J→I ⊕ J→E:=Sum.elim (fun l j=>(P (e j)).coeff l)
  (fun i j=>MvPolynomial.eval a (N i (e j)))
 refine ala A B (fun i j=> ?_) (by simp only[Fintype.card_sum,Fintype.card_fin];omega)
 cases i with
 | inl i=>
  change MvPolynomial.eval a (M i (e j))=_
  rw[h,Fintype.sum_sum_type]
  simp only[A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
  exact ake _ (hp _)
 | inr i=>
  change MvPolynomial.eval a (N i (e j))=_
  simp[A,B,Fintype.sum_sum_type,ite_mul]
theorem alL(e:(I ⊕ J) ≃ V){M:Matrix I V R}{N:Matrix J V R}
  (L:I→ Polynomial E →ₗ[E] E)(W:J→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hw:∀i j,MvPolynomial.eval a (N i j)=W i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I+Fintype.card J):
  alH e M N∈afE a m:=by
 refine alj (Sum.elim L W) (P ∘ e) (fun i j=> ?_) (fun j=>hp _)
  (by rwa[Fintype.card_sum])
 cases i with
 | inl i=>exact h i _
 | inr i=>exact hw i _
end
end ie4
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial Matrix Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E]{m n a b k d r:ℕ}{s:σ→E}
variable{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}{P Q H:Polynomial E}
def aki(c:E)(H:Polynomial E)(i:ℕ):Polynomial E →ₗ[E] E:=
 c^i•(lcoeff E i ∘ₗ LinearMap.mulLeft E H)
structure Short(P Q:Polynomial E) (a b d:ℕ):Prop where
 left:P.natDegree+a≤d
 right:Q.natDegree+b≤d
theorem Short.bound(h:Short P Q a b d)(j:Col a b):
  (ak3 P Q j).natDegree<d:=by
 cases j with
 | inl j=>
  change (P*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.left;omega)
 | inr j=>
  change (Q*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.right;omega)
namespace Trace
theorem factors(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  {i:ℕ}(hi:i<n)(j:Col a b):
  MvPolynomial.eval s (D^index j*alu V W i j) =
   aki (MvPolynomial.eval s D) H i (ak3 P Q j):=by
 rw[h.row hi]
 cases j with
 | inl j=>
  change _*((H*P)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(P*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]
 | inr j=>
  change _*((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(Q*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]
theorem alF(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:a+b≤n)(hd:Short P Q a b d)(he:d+r≤a+b):
  (square V W a b).det∈afE s r:=by
 have hne:MvPolynomial.eval s (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 apply abk.aj0.cancel hne
 rw[←akg]
 refine alj (fun i=>aki (MvPolynomial.eval s D) H (finSumFinEquiv i))
  (ak3 P Q) (fun i j=>factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
  hd.bound (by simpa using he)
theorem alM(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(N:Matrix (Fin k) (Col a b) (MvPolynomial σ E)):
  alH e (ak5 D V W a b m) N∈afE s r:=by
 refine alI e N (fun i=>aki (MvPolynomial.eval s D) H i)
  (ak3 P Q) (fun i j=>factors h (i.isLt.trans_le hn) _) hd.bound ?_
 simpa using he
theorem akP(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m+k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(c:E):
  alH e (ak5 D V W a b m)
   ((completion P Q (fun i:Fin k=>akx c i) a b).map MvPolynomial.C) ∈
    afE s r:=by
 refine alL e (fun i=>aki (MvPolynomial.eval s D) H i)
  (fun i=>akx c i) (ak3 P Q) (fun i j=>factors h (i.isLt.trans_le hn) _)
  (fun i j=> ?_) hd.bound (by simpa using he)
 rw[Matrix.map_apply,MvPolynomial.eval_C]
 rfl
end Trace
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r:ℕ}{s:σ→E}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def ajV(φ:MvPolynomial σ E →+* F)(s:σ→E)(n:ℕ)
  (P:MvPolynomial σ E):Prop:=
 P∈RingHom.ker φ⊔afE s n
theorem ajV.cancel{p q:MvPolynomial σ E}(h:ajV φ s n (q*p))
  (hu:MvPolynomial.eval s q≠0):ajV φ s n p:=by
 induction n with
 | zero=>
  apply Ideal.mem_sup_right
  exact aku.mpr fun i hi=>(Nat.not_lt_zero _ hi).elim
 | succ n ih=>
  have h₀:=ih ((sup_le_sup_left (al0 s (Nat.le_succ n)) _) h)
  have hv:MvPolynomial.C (MvPolynomial.eval s q)-q∈afE s 1:=by
   rw[afF,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
  obtain⟨u,hu',v,hv',he⟩:=Submodule.mem_sup.mp h₀
  have h₁:ajV φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)):=by
   rw[←he,add_mul]
   exact Submodule.mem_sup.mpr
    ⟨_,Ideal.mul_mem_right _ _ hu',_,al1 hv' hv,rfl⟩
  have h₂:=Ideal.mul_mem_left (RingHom.ker φ⊔afE s (n+1))
   (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
  rwa[mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
   map_one,one_mul] at h₂
theorem akZ{p q:MvPolynomial σ E}
  (he:φ p=φ q)(h:q∈afE s n):ajV φ s n p:=by
 have hh:p-q∈RingHom.ker φ:=by rw[RingHom.mem_ker,map_sub,he,sub_self]
 exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩
structure Common(φ:MvPolynomial σ E →+* F) (ρ:E →+* F)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(D:MvPolynomial σ E)
  (P Q:Polynomial (MvPolynomial σ E))(A B:Polynomial F) where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 unit:φ D≠0
 aj7:A.natDegree+k≤a
 aj8:B.natDegree+k≤b
 c:F
 ne:c≠0
 mul:∀N:Matrix (Fin k) (Col a b) E,
  φ (alH e (ak5 D P Q a b m) (N.map MvPolynomial.C)) =
   c*(N.map ρ*alx A B a b k).det
theorem Primitive.common(p:Primitive V W d x n)
  (hφ:∀y,φ (MvPolynomial.C y)=ρ y)
  (h:ajW φ D P Q V W r)
  (hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hr:m≤r)(hk:0<k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b):
  Nonempty (Common φ ρ e D P Q p.A p.B):=by
 obtain⟨c,hc,H⟩:=p.akY hv ha hb hm hp hk e
 let g:= ∏i:Fin m,(φ D)^i.val
 have hg:g≠0:=prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 refine⟨⟨hφ,h.unit,by have:=p.aj7;omega,by have:=p.aj8;omega,
  g*c,mul_ne_zero hg hc,fun N=> ?_⟩⟩
 have hmap:(N.map (MvPolynomial.C (σ:=σ))).map φ=N.map ρ:=
  Matrix.ext fun i j=>hφ _
 rw[h.alJ hr,hmap,H,←mul_assoc]
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Matrix Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s (94408+2*f.gap)}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
theorem aj5{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
  {H L M:Polynomial E}{j:σ→E}{n y d δ:ℕ}
  (h:ajW (MvPolynomial.eval j) D V W (H*L) (H*M) n)
  (hn:2*y≤n)(hd:d≤δ)(hy:δ≤y)
  (hs:Short L M (y+d) (y-d) (y+δ)):
  (ie4.square V W (y+d) (y-d)).det∈afE j (y-δ):=by
 exact Trace.alF h (by omega) hs (by omega)
namespace Family.Basis
def ajY(b:f.Basis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 ajW (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem ajY.present(h:b.ajY ι u D V W n z j)(l:b.ajU z):
  ajW (MvPolynomial.eval j) D V W
   (translate ι u (f.aks z)*translate ι u l.M)
   (translate ι u (f.aks z)*translate ι u (-l.L)) n:=by
 rw[←al4,←al4,←l.alA,←l.alB]
 exact h
theorem ajU.short(l:b.ajU z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+f.gap):=by
 constructor
 · rw[al2]
   have:=l.akr
   omega
 rw[al2,natDegree_neg]
 have:=l.akq
 omega
theorem ajY.square(h:b.ajY ι u D V W n z j)(hz:z∈f.aaR)
  {δ:ℕ}(hδ:f.gap=δ)(hy:δ≤y)(hn:2*y≤n):
  (ie4.square V W (y+b.d) (y-b.d)).det∈afE j (y-δ):=by
 let l:b.ajU z:=Classical.choice (b.akh hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact aj5 (ajY.present h l) hn hb hy hs
end Family.Basis
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
theorem akX{P Q:Polynomial E}(h:∀c,v≠ρ c)
  (hp:eval 0 Q=0→eval 0 P≠0)
  (hv:eval 0 V=eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)):
  ¬ Polynomial.X∣V:=by
 intro hd
 obtain⟨G,hG⟩:=hd
 rw[hG,eval_mul,eval_X,zero_mul] at hv
 have h₀ (U:Polynomial E):eval 0 (U.map ρ)=ρ (eval 0 U):=by
  simpa only[map_zero] using eval_map_apply (p:=U) ρ 0
 rw[h₀,h₀] at hv
 by_cases hq:eval 0 Q=0
 · rw[hq,map_zero,mul_zero,sub_zero] at hv
   exact(map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
 apply h (eval 0 P/eval 0 Q)
 rw[map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
 exact(sub_eq_zero.mp hv.symm).symm
structure Generic(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 ae6:∀i,ak0 ι u i≠0
 agu:∀c,v≠ρ c
 ak6:ajW φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)
include h in
theorem akF:¬ Polynomial.X∣V:=by
 refine akX h.agu ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem akG:¬ Polynomial.X∣W:=by
 refine akX h.agu ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end Generic
end
section
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
def defect(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ)(P Q:Polynomial E):=
 ofFn n fun i=>D^i.val*MvPolynomial.C (P.coeff i) -
  ∑j∈antidiagonal i.val,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2
theorem amy(hD:abo w c D)
  (hG:∀i<n,abo w (i*c+c) (G i))(P Q:Polynomial E)
  (i:ℕ)(hi:i<n):
  abo w (i*c+c) ((defect D G n P Q).coeff i):=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi]
 refine(abo.mono ((hD.pow i).mul (abo.const _)) (by omega)).sub ?_
 refine abo.sum fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 have h:=((hD.pow j.1).mul (abo.const (Q.coeff j.1))).mul (hG j.2 (by omega))
 exact h.mono (by rw[add_zero,←add_assoc,←add_mul,he])
theorem amz(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  {A:Polynomial F}(hG:∀i<n,φ (G i)=(φ D)^i*A.coeff i)
  (P Q:Polynomial E)(i:ℕ)(hi:i<n):
  φ ((defect D G n P Q).coeff i) =
   (φ D)^i*(P.map ρ-Q.map ρ*A).coeff i:=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
  coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
 apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
 refine sum_congr rfl fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 rw[map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,←he,pow_add]
 ring
namespace Family.Basis
def anr(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def ans(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem ant(b:f.Basis)(ι:K →+* E)(u:E)
  (hD:abo w c D)(hG:∀i<n,abo w (i*c+c) (G i)):
  ajS w c c n (b.anr ι u D G n) (b.ans ι u D G n):=
 ⟨amy hD hG _ _,amy hD hG _ _⟩
theorem anv(b:f.Basis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.ajY ι u D (b.anr ι u D G n) (b.ans ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=amz (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←al4,←anF] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end Family.Basis
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
def anG(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(n:ℕ):=
 ofFn n fun i=>φ (G i)/(φ D)^i.val
theorem anH(hD:φ D≠0)(G:ℕ→MvPolynomial σ E)
  (i:ℕ)(hi:i<n):
  φ (G i)=(φ D)^i*(anG φ D G n).coeff i:=by
 rw[anG,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]
theorem anI(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(hn:0<n):
  eval 0 (anG φ D G n)=φ (G 0):=by
 rw[←coeff_zero_eq_eval_zero,anG,ofFn_coeff_eq_val_of_lt _ hn]
 simp
namespace Family.Basis
theorem anu(b:f.Basis)(ι:K →+* E)(u:E)
  (hf:∀i,ak0 ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  Generic b ι u φ ρ D (b.anr ι u D G n) (b.ans ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*anG φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*anG φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,amz hφ (anH hD G) _ _,
  amz hφ (anH hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end Family.Basis
end
end
section
open MvPolynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
structure Embedding(E σ τ:Type) [Field E] where
 afH:MvPolynomial τ E →ₐ[E] MvPolynomial σ E
 anp:σ→τ
 unit:∀i,afH (MvPolynomial.X (anp i))=MvPolynomial.X i
namespace Embedding
variable(B:Embedding E σ τ)
def image(x:σ→E)(i:τ):=eval x (B.afH (MvPolynomial.X i))
def pull(P:Ideal (MvPolynomial σ E)):=Ideal.comap B.afH P
theorem value(x:σ→E)(i:σ):B.image x (B.anp i)=x i:=by
 rw[image,B.unit,eval_X]
theorem image_inj:Function.Injective B.image:=by
 intro x y h
 funext i
 exact(B.value x i).symm.trans ((congrFun h (B.anp i)).trans (B.value y i))
theorem amC(x:σ→E)(R:MvPolynomial τ E):
  eval (B.image x) R=eval x (B.afH R):=by
 have he:(aeval (B.image x):MvPolynomial τ E →ₐ[E] E) =
   (aeval x).comp B.afH:=by
  ext i
  rw[aeval_X,AlgHom.comp_apply,aeval_eq_eval]
  rfl
 simpa only[aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R
theorem retract(R:MvPolynomial σ E):
  B.afH (aeval (fun i=>MvPolynomial.X (B.anp i)) R)=R:=by
 have h:B.afH.comp (aeval fun i=>MvPolynomial.X (B.anp i)) =
   AlgHom.id E (MvPolynomial σ E):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
 exact DFunLike.congr_fun h R
theorem surjective:Function.Surjective B.afH:=fun R=>⟨_,B.retract R⟩
def lifts(R:MvPolynomial σ E)(r:ℕ):Prop:=
 ∃L:MvPolynomial τ E,L.totalDegree≤r∧B.afH L=R
end Embedding
end
section
open MvPolynomial Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
def inside(S T:σ→ℕ)(a b n:ℕ)(x:σ →₀ ℕ):=
 Finsupp.weight S x≤a*n∧Finsupp.weight T x≤b*n
structure Box(σ:Type) where
 S:σ→ℕ
 T:σ→ℕ
 a:ℕ
 b:ℕ
 positive:∀i,1≤S i
 first:∀i,S i≤a
 second:∀i,T i≤b
 split:∀{n x},inside S T a b (n+1) x →
  ∃u v,x=u+v∧inside S T a b n u∧inside S T a b 1 v
namespace Box
variable(p:Box σ)
def mem(n:ℕ):=inside p.S p.T p.a p.b n
abbrev anL(n:ℕ):={x:σ →₀ ℕ // p.mem n x}
theorem degree{x:σ →₀ ℕ}(hx:p.mem n x):x.degree≤p.a*n:=by
 rw[Finsupp.degree_eq_weight_one]
 refine le_trans ?_ hx.1
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (p.positive i)
instance (p:Box σ) (n:ℕ):Fintype (p.anL n):=by
 let f:p.anL n→ ↥(Finsupp.degreeLEFinset σ (p.a*n)):=
  fun x=>⟨x.val,Finsupp.mem_degreeLEFinset.mpr (p.degree x.property)⟩
 exact Fintype.ofInjective f (fun _ _ h=>Subtype.ext (congrArg (fun y=>(y.1:σ →₀ ℕ)) h))
def single(i:σ):p.anL 1:=
 ⟨Finsupp.single i 1,by
  rw[mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul,mul_one,mul_one]
  exact⟨p.first _,p.second _⟩⟩
def aeX(E:Type)[Field E]:Embedding E σ (p.anL 1) where
 afH:=aeval (fun a=>monomial a.val 1)
 anp:=p.single
 unit:=by
  intro i
  rw[aeval_X]
  rfl
theorem aoN(i:p.anL 1):(p.aeX E).afH (MvPolynomial.X i)=monomial i.val 1:=
 by simp[aeX]
theorem aoM{x:σ →₀ ℕ}(hx:p.mem n x)(c:E):
  (p.aeX E).lifts (monomial x c) n:=by
 induction n generalizing x with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using p.degree hx))
  subst x
  exact⟨C c,by simp,by rw[monomial_zero'];exact(p.aeX E).afH.commutes _⟩
 | succ n ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=p.split hx
  obtain⟨Q,hQ,e⟩:=ih hu
  refine⟨Q*MvPolynomial.X ⟨v,hv⟩,(totalDegree_mul _ _).trans
   (Nat.add_le_add hQ (totalDegree_X _).le),?_⟩
  rw[map_mul,p.aoN,e,monomial_mul_monomial,mul_one]
theorem lift{R:MvPolynomial σ E}(hS:abo p.S (p.a*n) R)
  (hT:abo p.T (p.b*n) R):
  (p.aeX E).lifts R n:=by
 choose Q hQ e using fun x: ↥R.support=>p.aoM (n:=n) (x:=x.val)
  ⟨hS x.val x.property,hT x.val x.property⟩ (R.coeff x.val)
 refine⟨∑x,Q x,totalDegree_finsetSum_le fun i _=>hQ i,?_⟩
 rw[map_sum]
 simp_rw [e]
 exact(sum_attach R.support (fun x=>monomial x (R.coeff x))).trans (as_sum R).symm
theorem power{R:MvPolynomial σ E}(hS:abo p.S (n*a) R)
  (hT:abo p.T (n*b) R)(ha:l*a≤p.a)(hb:l*b≤p.b):
  (p.aeX E).lifts (R^l) n:=by
 exact p.lift ((hS.pow l).mono (by rw[mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ ha))
  ((hT.pow l).mono (by rw[mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ hb))
end Box
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{d:Derivation ℤ E E}
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
structure aeH(E σ:Type) [Field E] where
 D:MvPolynomial σ E
 R:MvPolynomial σ E
 v:σ→MvPolynomial σ E
 value:σ
namespace aeH
variable(m:aeH E σ)
def step(d:Derivation ℤ E E)(i:ℕ)(P:MvPolynomial σ E):=
 C (i+1:E)⁻¹*(dr d m.D m.v P-C (i:E)*(m.R*P))
def flow(d:Derivation ℤ E E):ℕ→MvPolynomial σ E
 | 0=>MvPolynomial.X m.value
 | i+1=>m.step d i (flow d i)
structure Small(m:aeH E σ) (w:σ→ℕ) (c:ℕ):Prop where
 denom:abo w c m.D
 rate:abo w c m.R
 acz:∀i,abo w (w i+c) (m.v i)
 start:w m.value≤c
theorem Small.flow{m:aeH E σ}(h:m.Small w c)(d:Derivation ℤ E E)(i:ℕ):
  abo w (i*c+c) (m.flow d i):=by
 induction i with
 | zero=>
  rw[aeH.flow,zero_mul,zero_add]
  exact(abo.var _).mono h.start
 | succ i ih=>
  rw[aeH.flow,step,Nat.succ_mul]
  apply abo.alo
  refine(adX d _ _ h.denom h.acz ih).sub ?_
  rw[mul_comm m.R]
  exact(ih.mul h.rate).alo _
structure Regular(m:aeH E σ) (d:Derivation ℤ E E) (x:σ→E):Prop where
 unit:eval x m.D≠0
 rate:eval x m.R=d (eval x m.D)
 acz:∀i,eval x (m.v i)=eval x m.D*d (x i)
theorem Regular.run{m:aeH E σ}{x:σ→E}(h:m.Regular d x)
  (q:ℕ→E)(h0:x m.value=q 0)
  (hq:∀i,d (q i)=(i+1:E)*q (i+1))
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (i:ℕ)(hi:i<n):
  eval x (m.flow d i)=(eval x m.D)^i*q i:=by
 induction i with
 | zero=>rw[flow,eval_X,h0,pow_zero,one_mul]
 | succ i ih=>
  rw[flow,step,eval_mul,eval_C,eval_sub,agc _ _ _ _ h.acz,eval_mul,eval_C,
   eval_mul,h.rate,ih (by omega),←mul_assoc (i:E)]
  exact advance d _ _ _ i (hc i hi) (hq i)
variable{f:Family}{ι:K →+* E}{u:E}{j:K→σ→E}
 {T:Finset K}{B:Box σ}{a l:ℕ}
theorem aow(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (z:K)(hz:z∈T)(i:ℕ)(hi:i<n):
  eval (j z) (m.flow d i) =
   (eval (j z) m.D)^i*(translate ι u (f.g z)).coeff i:=
 (h z hz).run (fun i=>(translate ι u (f.g z)).coeff i)
  (h₀ z hz) (aoQ hd hu (f.g z)) hc i hi
end aeH
end
section
open MvPolynomial Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{w:σ→ℕ}{n t c:ℕ}
 {Q:MvPolynomial σ E}{x:σ→E}{i:σ}
namespace Implicit
variable(d:Derivation ℤ E E)(nextJet:σ→MvPolynomial σ E)
 (Q:MvPolynomial σ E)(i:σ)
def W(j:σ):=
 pderiv i Q*nextJet j-if j=i then dr d 1 nextJet Q else 0
def delta:=dr d (pderiv i Q) (W d nextJet Q i)
def agt(head:σ):aeH E σ where
 D:=pderiv i Q*pderiv i Q
 R:=delta d nextJet Q i (pderiv i Q)+delta d nextJet Q i (pderiv i Q)
 v:=fun j=>pderiv i Q*W d nextJet Q i j
 value:=head
theorem agb(P:MvPolynomial σ E):
  delta d nextJet Q i P=pderiv i Q*dr d 1 nextJet P-dr d 1 nextJet Q*pderiv i P:=by
 rw[delta,aeJ,aeJ d 1 nextJet P,one_mul,mul_add,mul_sum]
 simp only[W,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
  mem_univ,if_true,mul_assoc]
 ring
theorem an5:delta d nextJet Q i Q=0:=by
 rw[agb,mul_comm,sub_self]
theorem aoR(hY:∀j,abo w (w j+t) (nextJet j))
  (hQ:abo w n Q)(j:σ):
  abo w (w j+(n-w i+t)) (W d nextJet Q i j):=by
 apply abo.sub ((hQ.pd i |>.mul (hY j)).mono (by omega))
 split
 · subst j
   exact(adX d _ _ (abo.one.mono (Nat.zero_le _)) hY hQ).mono (by omega)
 exact abo.zero
theorem aoS(hY:∀j,abo w (w j+t) (nextJet j))
  (hQ:abo w n Q){P:MvPolynomial σ E}(hP:abo w c P):
  abo w (c+(n-w i+t)) (delta d nextJet Q i P):=
 adX d _ _ ((hQ.pd i).mono (by omega)) (aoR d nextJet Q i hY hQ) hP
theorem small(head:σ)(hY:∀j,abo w (w j+t) (nextJet j))
  (hQ:abo w n Q)(hh:w head≤c)(hc:2*(n-w i)+t≤c):
  (agt d nextJet Q i head).Small w c:=by
 have h:=hQ.pd i
 have hk:=(aoS d nextJet Q i hY hQ h).mono (show _≤c by omega)
 exact⟨(h.mul h).mono (by omega),hk.add hk,fun j=>
  (h.mul (aoR d nextJet Q i hY hQ j)).mono (by omega),hh⟩
theorem correction(x:σ→E)(hY:∀j,j≠i→eval x (nextJet j)=d (x j))
  (hQ:eval x Q=0):
  eval x (dr d 1 nextJet Q)=(eval x (nextJet i)-d (x i))*eval x (pderiv i Q):=by
 let V:σ→MvPolynomial σ E:=
  fun j=>nextJet j-if j=i then C (eval x (nextJet i)-d (x i)) else 0
 have hh (j:σ):eval x (V j)=eval x (1: MvPolynomial σ E)*d (x j):=by
  by_cases e:j=i
  · simp[V,e]
  simp[V,e,hY j e]
 have h:=agc d _ _ x hh Q
 rw[hQ,map_zero,mul_zero,aeJ] at h
 simp only[V,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at h
 rw[aeJ]
 rw[←add_sub_assoc,map_sub,eval_mul,eval_C] at h
 exact sub_eq_zero.mp h
theorem regular(head:σ)(x:σ→E)
  (hY:∀j,j≠i→eval x (nextJet j)=d (x j))
  (hQ:eval x Q=0)(hu:eval x (pderiv i Q)≠0):
  (agt d nextJet Q i head).Regular d x:=by
 have hW (j:σ):eval x (W d nextJet Q i j)=eval x (pderiv i Q)*d (x j):=by
  by_cases e:j=i
  · subst j
    rw[W,if_pos rfl,eval_sub,eval_mul,correction d nextJet Q i x hY hQ]
    ring
  rw[W,if_neg e,sub_zero,eval_mul,hY j e]
 refine⟨?_,?_,?_⟩
 · simpa only[agt,eval_mul] using mul_ne_zero hu hu
 · simp only[agt,delta,eval_add,agc d _ _ x hW,eval_mul,Derivation.leibniz,smul_eq_mul]
 intro j
 simp only[agt,eval_mul,hW,mul_assoc]
end Implicit
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset abk.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n t c:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i j:Coord}
def active(Q:MvPolynomial Coord E)(i:Coord):Prop:=
 ∀j∈Q.vars,j≤ i
def mask(i j:Coord):=if j≤ i then 0 else 1
def an8(i:Coord)(x:Coord→E)(j:Coord):=if j≤ i then x j else 0
def after(i j:Coord):MvPolynomial Coord E:=
 if h:j< i then MvPolynomial.X ⟨j.val+1,by omega⟩ else 0
theorem aca:abo (mask i) 0 Q↔active Q i:=by
 constructor
 · intro h j hj
   obtain⟨a,ha,hj⟩:=an0 hj
   obtain⟨u,rfl⟩:=aoo hj
   have hh:=h _ ha
   rw[map_add,Finsupp.weight_single,one_smul,mask] at hh
   split at hh<;>omega
 intro h a ha
 rw[Finsupp.weight_eq_sum]
 have he (j:Coord):a j•mask i j=0:=by
  by_cases hj:a j=0
  · simp[hj]
  have h':=h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
  simp[mask,h']
 exact(sum_eq_zero fun j _=>he j).le
theorem aoh(h:abo (mask i) 0 Q)(x:Coord→E):
  eval (an8 i x) Q=eval x Q:=by
 apply hom_congr_vars _ _ rfl
 · ext a;simp
 intro j hj _
 rw[eval_X,eval_X,an8,ite_eq_left (aca.mp h j hj)]
theorem acB(h:active Q i):active (pderiv j Q) i:=
 aca.mp ((aca.mpr h).pd j |>.mono (by omega))
theorem aop (i j : Coord) : abo (mask i) (mask i j+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (abo.var _).mono (by
      simp only [mask,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from h),Nat.zero_le])
  exact abo.zero
theorem aoC(h:active Q i):
  (Implicit.agt d (after i) Q i 0).Small (mask i) 0:=
 Implicit.small _ _ _ _ _ (aop i) (aca.mpr h) (by simp[mask]) (by simp)
theorem an6(h:active Q i)(d:Derivation ℤ E E)(x:Coord→E)(n:ℕ):
  eval (an8 i x) ((Implicit.agt d (after i) Q i 0).flow d n) =
  eval x ((Implicit.agt d (after i) Q i 0).flow d n):=
 aoh (by simpa using (aoC (d:=d) h).flow d n) x
def Aligned(d:Derivation ℤ E E)(x:Coord→E)(i:Coord):Prop:=
 ∀j:Coord, ∀h:j< i,d (x j)=x ⟨j.val+1,by omega⟩
theorem Aligned.sub(h:Aligned d x i)(hj:j≤ i):Aligned d x j:=
 fun _ h'=>h _ (h'.trans_le hj)
theorem Aligned.trimmed(h:Aligned d x i)(j:Coord)(hj:j≠i):
  eval (an8 i x) (after i j)=d (an8 i x j):=by
 unfold after
 split
 · rename_i hj'
   rw[eval_X,an8,an8,ite_eq_left (show(⟨j.val+1,by omega⟩:Coord)≤ i from hj'),
    ite_eq_left hj'.le,h _ hj']
 rw[map_zero,an8,ite_eq_right (by omega),map_zero]
theorem Aligned.regular(ha:Aligned d x i)(h:active Q i)
  (hQ:eval x Q=0)(hA:eval x (pderiv i Q)≠0):
  (Implicit.agt d (after i) Q i 0).Regular d (an8 i x):=
 Implicit.regular d _ _ _ _ _ ha.trimmed
  ((aoh (aca.mpr h) _).trans hQ)
  (by rwa[aoh (aca.mpr (acB h))])
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Finite σ]{x:σ→E}{n t L:ℕ}
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
theorem a4n(h:g∈P⊔afE x t)(n:ℕ):
  amX P x (n+t)≤amX (P⊔Ideal.span {g}) x (n+t)+amX P x n:=by
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
 have hv':v∈P⊔Ideal.span {g}:=by
  have hh:=(P⊔Ideal.span {g}).sub_mem (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
  rwa[←he,add_sub_cancel_left,he] at hh
 have heq:P⊔Ideal.span {v}=P⊔Ideal.span {g}:=by
  apply le_antisymm
  · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
  refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rw[←he]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self v))
 rw[←heq]
 exact a4q P P v x n t Ideal.le_colon hv
theorem a4p(h:g∈P⊔afE x t)(hn:n<t):
  amX P x n=amX (P⊔Ideal.span {g}) x n:=by
 have hh:g∈P⊔afE x (n+1):=(sup_le_sup_left (al0 x hn) _) h
 have he:P⊔Ideal.span {g}⊔afE x (n+1)=P⊔afE x (n+1):=by
  rw[sup_right_comm]
  exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
 rw[amX,amX,he]
theorem a4o(h:g∈P⊔afE x t)(n:ℕ):
  amX P x n*t≤(n+t)*amX (P⊔Ideal.span {g}) x n:=by
 by_cases ht:t=0
 · rw[ht,mul_zero]
   exact Nat.zero_le _
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  by_cases hn:n<t
  · rw[a4p h hn,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hu:=ih (n-t) (by omega)
  rw[Nat.sub_add_cancel (by omega)] at hu
  have hw:=hu.trans (Nat.mul_le_mul_left n
   (a4m (P⊔Ideal.span {g}) x (Nat.sub_le _ _)))
  have hh:=a4n h (n-t)
  rw[Nat.sub_add_cancel (by omega)] at hh
  apply(Nat.mul_le_mul_right t hh).trans
  rw[add_mul,add_mul,mul_comm _ t,add_comm]
  exact Nat.add_le_add_right hw _
theorem a4r{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hv:∀z∈T,g∈P⊔afE (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,amX P (u z) n*ord z) ≤
   (n+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
 rw[volume,sum_image hu,mul_sum]
 refine sum_le_sum fun z hz=> ?_
 exact(a4o (hv z hz) n).trans
  (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))
theorem anm{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hp:P.IsPrime)(hd:dim P=1)
  (hg:g∉P)(hv:∀z∈T,g∈P⊔afE (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,(amX P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff:=by
 have h₁:(∑z∈T,(amX P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
  exact_mod_cast a4r hu hv hl n
 obtain⟨h₂,h₃⟩:=principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
  le_rfl
 rw[show(affineHilbertPolynomial P).natDegree=1 from hd] at h₂ h₃
 have h₄:=apQ _ (show dim (P⊔Ideal.span {g})=0 by exact Nat.eq_zero_of_le_zero h₂)
  (T.image u) n
 rw[mul_assoc]
 refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
 simpa[Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=1 from hd] using h₃
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Filter abk.Geometry
open scoped Classical
variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}
theorem a4t(m:ℕ)(t c:ℚ):
  (backwardDifference t (monomial (m+1) c)).coeff m=t*(m+1:ℕ)*c:=by
 by_cases h:c=0
 · simp[h,backwardDifference]
 have H:=coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
 simpa only[natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H
theorem a4s(t:ℚ)(ht:t≠0)(d:ℕ)
  (P:ℚ[X])(hp:P.natDegree≤d):
  ∃Q:ℚ[X],Q.natDegree≤d+1∧backwardDifference t Q=P ∧
   Q.coeff (d+1)=P.coeff d/(t*(d+1:ℕ)):=by
 induction d using Nat.strong_induction_on generalizing P with
 | ind d ih=>
  let c:=P.coeff d/(t*(d+1:ℕ))
  let M:=monomial (d+1) c
  let R:=P-backwardDifference t M
  have hm:M.natDegree≤d+1:=by unfold M;rw[natDegree_monomial];split<;>omega
  have hr:R.natDegree≤d:=
   (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
  have hc:R.coeff d=0:=by
   unfold R M c
   rw[coeff_sub,a4t,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
  by_cases hz:R=0
  · refine⟨M,hm,(sub_eq_zero.mp hz).symm,by simp[M,c]⟩
  have hh:R.natDegree<d:=lt_of_le_of_ne hr fun e=>
   leadingCoeff_ne_zero.mpr hz (by rw[leadingCoeff,e,hc])
  obtain⟨L,hL,he,_⟩:=ih (d-1) (by omega) R (by omega)
  refine⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
  · rw[backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
    exact add_sub_cancel _ _
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (by omega:L.natDegree<d+1),add_zero]
  simp[M,c]
theorem accumulate(hv:∀n,V (n+t)≤F (n+t)+V n)
  (hf:Cap F (d-1) c)(ht:0<t)(hd:0<d)
  (he:c≤t*(d:ℚ)*q):Cap V d q:=by
 obtain⟨Q,hq,hc,hf⟩:=hf
 obtain⟨P,hp,hP,hP'⟩:=a4s t (by positivity) (d-1) Q hq
 rw[Nat.sub_add_cancel hd] at hp hP'
 obtain⟨N,hN⟩:=eventually_atTop.mp hf
 let diff:=fun n:ℕ=>(V n:ℚ)-P.eval (n:ℚ)
 obtain⟨M,hM⟩:=((Set.finite_Iic (N+t)).image diff).bddAbove
 have hbd (n:ℕ):diff n≤M:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   rcases le_or_gt n (N+t) with hn|hn
   · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
   have hvt:(V n:ℚ)≤F n+(V (n-t):ℚ):=by
    have a:=hv (n-t)
    rw[Nat.sub_add_cancel (by omega:t≤n)] at a
    exact_mod_cast a
   have h₁:=hN n (by omega)
   have hh:=ih (n-t) (by omega)
   rw[←hP,eval_backwardDifference,←Nat.cast_sub (by omega:t≤n)] at h₁
   unfold diff at hh ⊢
   linarith only[hvt,h₁,hh]
 refine⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
 · rw[coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
   exact hc.trans he
 filter_upwards with n
 rw[eval_add,eval_C,add_comm]
 exact sub_le_iff_le_add.mp (hbd n)
end
section
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Finite σ]
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{F G:ℕ→ℕ}
theorem af5(h:Cap F d c)(hg:∀n,G n≤F n)(hb:c≤b):Cap G d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Q,hq,hc.trans hb,?_⟩
 filter_upwards [he] with n hn
 exact(show(G n:ℚ)≤F n by exact_mod_cast hg n).trans hn
theorem amn(h:Cap F d c)(l:ℕ):
  Cap (fun n=>l*F n) d (l*c):=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul]
   exact mul_le_mul_of_nonneg_left hc (by positivity)
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left hn (by positivity)
theorem aoX(h:Cap (fun n=>l*F n) d c)(hl:0<l)(hb:c≤l*b):
  Cap F d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)⁻¹*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
   exact hc.trans hb
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
 rwa[Nat.cast_mul] at hn
def load(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w:J→ℕ)(n:ℕ):= ∑z∈T,w z*amX P (u z) n
def band(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w v:J→ℕ)(n:ℕ):=
 ∑z∈T,w z * ∑i∈range (v z),amX P (u z) (n+i)
omit [Finite σ] in
theorem aph(h:Set.InjOn u (T:Set J)):
  load P T u (fun _=>1)=volume P (T.image u):=by
 funext n
 rw[load,volume,sum_image h]
 simp
omit [Finite σ] in
theorem api(l:ℕ):
  load P T u (fun z=>l*w z)=fun n=>l*load P T u w n:=by
 funext n
 rw[load,load,mul_sum]
 simp only[mul_assoc]
omit [Finite σ] in
theorem aBv(hw:∀z∈T,w z≤v z)(n:ℕ):load P T u w n≤load P T u v n:=
 sum_le_sum fun z hz=>Nat.mul_le_mul_right _ (hw z hz)
theorem aol(g:MvPolynomial σ E)(n:ℕ):
  load P T u w n≤load (P⊔Ideal.span {g}) T u w n+load (P.colon {g}) T u w n:=by
 rw[load,load,load,←sum_add_distrib]
 apply sum_le_sum
 intro z _
 rw[←mul_add]
 exact Nat.mul_le_mul_left _ (by
  simpa[volume] using a4u P g {u z} n)
theorem a4k(n:ℕ):load P T u (fun z=>w z*v z) n≤band P T u w v n:=by
 apply sum_le_sum
 intro z _
 rw[mul_assoc]
 apply Nat.mul_le_mul_left
 have he:=sum_le_sum (s:=range (v z)) (f:=fun _=>amX P (u z) n)
  (g:=fun i=>amX P (u z) (n+i)) (fun i _=>a4m P (u z) (by omega))
 simpa only[sum_const,card_range,smul_eq_mul] using he
theorem a4l(hv:∀z∈T,g∈P⊔afE (u z) (v z))(hl:∀z∈T,v z≤l)
  (n:ℕ):band P T u w v (n+1) ≤
   load (P⊔Ideal.span {g}) T u w (n+1+l)+band P T u w v n:=by
 rw[band,load,band,←sum_add_distrib]
 apply sum_le_sum
 intro z hz
 rw[←mul_add]
 apply Nat.mul_le_mul_left
 have he:=sum_range_succ' (fun i=>amX P (u z) (n+i)) (v z)
 rw[sum_range_succ] at he
 have heq:(fun i=>amX P (u z) (n+(i+1)))=(fun i=>amX P (u z) (n+1+i)):=by
  funext i
  rw[show n+(i+1)=n+1+i by omega]
 rw[heq] at he
 simp only[Nat.add_zero] at he
 have hi:=a4n (hv z hz) n
 have ht:=a4m (P⊔Ideal.span {g}) (u z)
  (show n+v z≤n+1+l by have:=hl z hz;omega)
 refine Nat.add_le_add_iff_right.mp (show _+amX P (u z) n≤_ from ?_)
 rw[←he]
 omega
theorem aoj(hv:∀z∈T,g∈P⊔afE (u z) (v z))
  (hd:0<d)(h:Cap (load (P⊔Ideal.span {g}) T u w) (d-1) c)
  (hb:c≤d*b):Cap (load P T u (fun z=>w z*v z)) d b:=by
 let l:=T.sup v
 have hh:∀z∈T,v z≤l:=fun z hz=>le_sup hz
 have ha:Cap (band P T u w v) d b:=
  accumulate (t:=1) (F:=fun n=>load (P⊔Ideal.span {g}) T u w (n+l))
   (a4l hv hh) (h.shift l) (by decide) hd (by simpa using hb)
 exact af5 ha a4k le_rfl
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4.Embedding
open MvPolynomial Finset abk.Geometry Module
open scoped Classical
variable{E σ τ:Type} [Field E](B:Embedding E σ τ)
def factor(P:Ideal (MvPolynomial σ E)):
  MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P:=
 Ideal.quotientMapₐ P B.afH le_rfl
theorem factor_mk(P:Ideal (MvPolynomial σ E))(p:MvPolynomial τ E):
  B.factor P (Ideal.Quotient.mk (B.pull P) p)=Ideal.Quotient.mk P (B.afH p):=rfl
theorem amF(P:Ideal (MvPolynomial σ E)):Function.Bijective (B.factor P):=by
 constructor
 · intro x y h
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
   rw[B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
   rw[Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
   exact h
 intro a
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨y,rfl⟩:=B.surjective x
 exact⟨_,B.factor_mk P y⟩
theorem dimension[Finite σ][Finite τ](P:Ideal (MvPolynomial σ E)):
  dim (B.pull P)=dim P:=
 (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
  (RingHom.Finite.of_surjective _ (B.amF P).2) (B.amF P).1).symm
theorem anD(x:σ→E)(n:ℕ):
  afE (B.image x) n≤B.pull (afE x n):=by
 have h:(afE (B.image x) 1).map B.afH≤afE x 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro p hp
  change B.afH p∈afE x 1
  rw[afF,aeval_eq_eval,←B.amC,←aeval_eq_eval]
  exact afF.mp hp
 rw[pull,←Ideal.map_le_iff_le_comap,anC,anC x,Ideal.map_pow]
 exact Ideal.pow_right_mono h _
theorem anh(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  B.pull P⊔afE (B.image x) n=B.pull (P⊔afE x n):=by
 refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
  ((B.anD x n).trans (Ideal.comap_mono le_sup_right))) ?_
 intro p hp
 change B.afH p∈P⊔afE x n at hp
 obtain⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hp
 let q:MvPolynomial τ E:=aeval (fun i=>MvPolynomial.X (B.anp i)) b
 have hq:q∈afE (B.image x) n:=
  am2 (fun i=>by rw[eval_X,B.value]) hb
 have hq':p-q∈B.pull P:=by
  change B.afH (p-q)∈P
  rw[map_sub,←he,show B.afH q=b from B.retract b,add_sub_cancel_right]
  exact ha
 exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩
theorem amY(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  amX (B.pull P) (B.image x) n=amX P x n:=by
 rw[amX,amX,B.anh]
 exact(LinearEquiv.ofBijective (B.factor (P⊔afE x (n+1))).toLinearMap
  (B.amF _)).finrank_eq
theorem volume_eq(P:Ideal (MvPolynomial σ E))(T:Finset (σ→E)):
  volume (B.pull P) (T.image B.image)=volume P T:=by
 funext n
 rw[volume,volume,sum_image B.image_inj.injOn]
 exact sum_congr rfl fun _ _=>B.amY _ _ _
end ie4.Embedding
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
section
theorem amk(u:σ→E)(f:MvPolynomial σ E):
  (around u f).totalDegree≤f.totalDegree:=by
 letI:=Fintype.ofFinite σ
 exact am1 (F:=fun i=>MvPolynomial.C (u i)+MvPolynomial.X i)
  (fun i=>(totalDegree_add ..).trans (by simp)) (abo.acJ le_rfl)
theorem amZ(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  amX P x n≤affineHilbertFunction P n:=by
 let hP:P≤P⊔afE x (n+1):=le_sup_left
 let F:=(Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
 suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
 intro a
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨g,hg,he⟩:=am0 (around x f) n
 refine⟨⟨Ideal.Quotient.mk P (around (-x) g),
  mk_mem_quotientDegreeLE ((amk _ _).trans hg)⟩,?_⟩
 symm
 change Ideal.Quotient.mk _ f=Ideal.Quotient.mk _ (around (-x) g)
 rw[Ideal.Quotient.eq]
 apply Ideal.mem_sup_right
 change around x (f-around (-x) g)∈idealOfVars σ E^(n+1)
 rwa[map_sub,amj]
theorem amV(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(w:J→ℕ):
  Cap (load P T u w) (dim P)
   ((∑z∈T,w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff):=by
 have h:Cap (affineHilbertFunction P) (dim P)
   (affineHilbertPolynomial P).leadingCoeff:=
  ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h=>h.ge⟩
 refine af5 (amn h (∑z∈T,w z)) (fun n=> ?_) le_rfl
 rw[load,sum_mul]
 exact sum_le_sum fun z _=>Nat.mul_le_mul_left _ (amZ P (u z) n)
theorem amW(hd:dim P<d):
  Cap (load P T u w) d 0:=amm (amV ..) hd le_rfl
def coeff(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))(d:ℕ):ℚ:=
 (affineHilbertPolynomial (B.pull P)).coeff d
theorem amq(hd:dim P≤d):0≤coeff B P d:=
 amN _ _ ((B.dimension P).trans_le hd)
theorem amr(hp:P≠ ⊤)(hd:dim P=d):0<coeff B P d:=by
 have h:B.pull P≠ ⊤ := by
  intro h
  have ht:(1:MvPolynomial τ E)∈B.pull P:=(Ideal.eq_top_iff_one _).mp h
  change B.afH 1∈P at ht
  rw[map_one] at ht
  exact hp ((Ideal.eq_top_iff_one _).mpr ht)
 rw[coeff,←hd,←B.dimension P]
 exact leadingCoeff_affineHilbertPolynomial_pos h
theorem amp(hd:dim P<d):coeff B P d=0:=
 Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)
theorem Embedding.ani(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P⊔Ideal.span {B.afH g})=B.pull P⊔Ideal.span {g}:=by
 refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
 · intro p hp
   change B.afH p∈P⊔Ideal.span {B.afH g} at hp
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hp
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hv
   obtain⟨a,rfl⟩:=B.surjective q
   have h:p-g*a∈B.pull P:=by
    change B.afH (p-g*a)∈P
    rwa[map_sub,map_mul,←he,add_sub_cancel_right]
   exact Submodule.mem_sup.mpr
    ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
 exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
theorem Embedding.ang(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P.colon {B.afH g})=(B.pull P).colon {g}:=by
 ext p
 rw[Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
  Submodule.mem_colon_singleton,smul_eq_mul,map_mul]
theorem ams(hd:dim P≤d)(g:MvPolynomial σ E):
  coeff B (P⊔Ideal.span {g}) d+coeff B (P.colon {g}) d≤coeff B P d:=by
 obtain⟨a,rfl⟩:=B.surjective g
 rw[coeff,coeff,B.ani,B.ang]
 exact amO _ _ _ ((B.dimension P).trans_le hd)
end
section
def aeR(B:Embedding E σ τ)(I:Ideal (MvPolynomial σ E))
  (T:Finset J)(u:J→σ→E)(w:J→ℕ)(d:ℕ)(b:ℚ):=
 ∀P:Ideal (MvPolynomial σ E),I≤P→ P.IsPrime→dim P=d →
  Cap (load P T u w) d (b*coeff B P d)
theorem aeR.restrict(h:aeR B I T u w d b)(hi:I≤P):
  aeR B P T u w d b:=
 fun Q hq=>h Q (hi.trans hq)
omit [Finite σ] in
theorem aoG(hp:¬ P.IsPrime)(ht:P≠ ⊤):
  ∃g,P<P⊔Ideal.span {g}∧P<P.colon {g}:=by
 have he:∃f g,f*g∈P∧f∉P∧g∉P:=by
  by_contra! h
  exact hp ⟨ht,fun {f g} hm=>or_iff_not_imp_left.mpr (h f g hm)⟩
 obtain⟨f,g,hfg,hf,hg⟩:=he
 refine⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
 · exact fun h=>hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
 exact fun h=>hf (h (Submodule.mem_colon_singleton.mpr hfg))
theorem aeR.all(h:aeR B I T u w d b)(hb:0≤b)(hd:0<d)(hI:dim I≤d):
  Cap (load I T u w) d (b*coeff B I d):=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal (MvPolynomial σ E))) with
 | h I ih=>
  rcases hI.eq_or_lt with hI|hI
  · by_cases hp:I.IsPrime
    · exact h _ le_rfl hp hI
    have ht:I≠ ⊤ := by
     rintro rfl
     simp[dim] at hI
     omega
    obtain⟨g,ha,hc⟩:=aoG hp ht
    have h₁:=ih _ ha (h.restrict ha.le) ((natDegree_affineHilbertPolynomial_le_of_le ha.le).trans_eq hI)
    have h₂:=ih _ hc (h.restrict hc.le) ((natDegree_affineHilbertPolynomial_le_of_le hc.le).trans_eq hI)
    refine Cap.plus (aol g) h₁ h₂ ?_
    rw[←mul_add]
    exact mul_le_mul_of_nonneg_left (ams hI.le g) hb
  rw[amp hI,mul_zero]
  exact amW hI
theorem aeR.bound(h:aeR B I T u w d b)(hb:0≤b)(hd:0<d)
  (hP:I≤P)(hp:dim P≤d)(hc:b*coeff B P d≤c):
  Cap (load P T u w) d c:=
 af5 ((h.restrict hP).all hb hd hp) (fun _=>le_rfl) hc
theorem an4(hp:P.IsPrime)(hg:g∉P):
  dim (P⊔Ideal.span {g})≤dim P-1:=
 (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg le_rfl).1
theorem anY(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)
  (h:B.lifts g l):
  coeff B (P⊔Ideal.span {g}) (d-1)≤l*(d:ℚ)*coeff B P d:=by
 obtain⟨a,ha,rfl⟩:=h
 have hp':(B.pull P).IsPrime:=Ideal.comap_isPrime _ _
 have hg':a∉B.pull P:=hg
 have hd':dim (B.pull P)=d:=(B.dimension P).trans hd
 have hc:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hp' hg' le_rfl).2
 change (affineHilbertPolynomial (B.pull P)).natDegree=d at hd'
 rw[hd',Polynomial.leadingCoeff,hd'] at hc
 rw[coeff,B.ani]
 refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
  (amq hd.le))
 exact_mod_cast ha
end
end ie4
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
section
omit [Finite σ] in
theorem anZ(hp:P.IsPrime)(hg:g∉P)(n:ℕ):
  (P⊔Ideal.span {g^(n+1)}).colon {g}=P⊔Ideal.span {g^n}:=by
 ext f
 rw[Submodule.mem_colon_singleton,smul_eq_mul]
 constructor
 · intro h
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
   obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hv
   have h:(f-g^n*a)*g∈P:=by
    rw[sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
    exact hu
   exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
    _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
 intro h
 obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp h
 obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hv
 rw[add_mul]
 exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
  (Ideal.mem_span_singleton.mpr ⟨a,by rw[pow_succ,mul_right_comm]⟩)
omit [Finite σ] in
theorem aoE(P:Ideal (MvPolynomial σ E))(g:MvPolynomial σ E)(n:ℕ):
  P⊔Ideal.span {g^(n+1)}⊔Ideal.span {g}=P⊔Ideal.span {g}:=by
 rw[sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
  (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]
theorem anX(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)(n:ℕ):
  n*coeff B (P⊔Ideal.span {g}) (d-1)≤coeff B (P⊔Ideal.span {g^n}) (d-1):=by
 have he (m:ℕ):dim (P⊔Ideal.span {g^m})≤d-1:=
  (an4 hp (fun h=>hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw[hd])
 induction n with
 | zero=>rw[Nat.cast_zero,zero_mul];exact amq (he _)
 | succ n ih=>
  have h:=ams (B:=B) (he (n+1)) g
  rw[anZ hp hg,aoE] at h
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add_right ih _).trans h
def anJ(B:Embedding E σ τ)(g:MvPolynomial σ E)(c:ℚ):=
 ∃n l:ℕ,0<n∧B.lifts (g^n) l∧(l:ℚ)≤n*c
theorem anW(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)
  (h:anJ B g c):
  coeff B (P⊔Ideal.span {g}) (d-1)≤c*d*coeff B P d:=by
 obtain⟨n,l,hn,hl,h⟩:=h
 apply le_of_mul_le_mul_left _ (show 0<(n:ℚ) by positivity)
 have hk:=anY hp hd (g:=g^n) (fun h=>hg (hp.mem_of_pow_mem _ h)) hl
 rw[←mul_assoc,←mul_assoc]
 exact(anX hp hd hg n).trans (hk.trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
   (amq hd.le)))
theorem aeR.cut(h:aeR B I T u w (d-1) b)(hb:0≤b)(hd:1<d)
  (hP:I≤P)(hp:P.IsPrime)(he:dim P=d)
  (hg:g∉P)(hl:anJ B g c)
  (hv:∀z∈T,g∈P⊔afE (u z) (v z)):
  Cap (load P T u (fun z=>w z*v z)) d (b*c*coeff B P d):=by
 refine aoj hv (by omega) (h.bound hb (by omega)
  (hP.trans le_sup_left) ((an4 hp hg).trans_eq (by rw[he])) le_rfl) ?_
 exact(mul_le_mul_of_nonneg_left (anW hp he hg hl) hb).trans_eq (by ring)
end
section
def agn(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E):=
 T.filter fun z=>u z∈zeroLocus E P
omit [Finite σ] in
theorem agr{z:J}:
  z∈agn P T u↔z∈T∧u z∈zeroLocus E P:=mem_filter
omit [Finite σ] in
theorem ago:agn P T u⊆T:=filter_subset _ _
omit [Finite σ] in
theorem aob{z:J}(h:z∈agn P T u)(hg:g∈P):
  eval (u z) g=0:=by
 rw[←aeval_eq_eval]
 exact(agr.mp h).2 g hg
omit [Finite σ] in
theorem agp(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(w:J→ℕ):
  load P (agn P T u) u w=load P T u w:=by
 funext n
 apply sum_subset ago
 intro z hz h
 rw[aon _ _ n (fun h'=>h (agr.mpr ⟨hz,h'⟩)),mul_zero]
omit [Finite σ] in
theorem aok(S:Finset J)(h:S⊆T):
  ∀n,load P S u w n≤load P T u w n:=fun _=>sum_le_sum_of_subset h
theorem aeR.sub(h:aeR B I T u w d b){S:Finset J}(hs:S⊆T):
  aeR B I S u w d b:=by
 intro P hi hp hd
 exact af5 (h P hi hp hd) (aok S hs) le_rfl
theorem aeR.mono(h:aeR B I T u w d b)(hb:b≤c):
  aeR B I T u w d c:=by
 intro P hi hp hd
 exact af5 (h P hi hp hd) (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right hb (amq hd.le))
theorem aom(hd:dim P=d)(hb:(∑z∈T,w z:ℕ)≤b):
  Cap (load P T u w) d (b*coeff B P d):=by
 have h:=amV (B.pull P) T (B.image ∘ u) w
 have h':(affineHilbertPolynomial (B.pull P)).natDegree=d:=
  (B.dimension P).trans hd
 rw[B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
 refine af5 h (fun n=> ?_) (mul_le_mul_of_nonneg_right hb (amq hd.le))
 rw[load,load]
 simp only[Function.comp_apply,B.amY,le_refl]
theorem agq(hd:dim P=d)(hb:(T.card:ℚ)≤b):
  Cap (load P T u (fun _=>1)) d (b*coeff B P d):=
 aom hd (by simpa using hb)
omit [Finite σ] in
theorem aot(hp:P.IsPrime):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial σ E →+* F),P=RingHom.ker φ:=by
 let _:=hp
 let R:=MvPolynomial σ E ⧸ P
 let F:=FractionRing R
 let ρ:=algebraMap R F
 refine⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
 ext g
 rw[RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
  Ideal.Quotient.eq_zero_iff_mem]
end
section
theorem apc(N n:ℕ)
  (h:load P T u (fun _=>1) n<affineHilbertFunction (B.pull P) N):
  ∃g,g∉P∧B.lifts g N∧ ∀z∈T,g∈P⊔afE (u z) (n+1):=by
 let R:=MvPolynomial σ E
 let A:=quotientDegreeLE (B.pull P) N
 let U (z:T):=P⊔afE (u z.val) (n+1)
 have hu (z:T):P≤U z:=le_sup_left
 let F:A →ₗ[E] ((z:T)→R ⧸ U z):=
  LinearMap.pi fun z=>((Ideal.Quotient.factorₐ E (hu z)).toLinearMap.comp
   (B.factor P).toLinearMap).domRestrict A
 let _:∀z:T,Module.Finite E (R ⧸ U z):=fun z=>apK P (u z.val) n
 have hn:¬ Function.Injective F:=by
  intro hF
  have hb:=LinearMap.finrank_le_finrank_of_injective hF
  rw[Module.finrank_pi_fintype] at hb
  rw[load,←sum_coe_sort] at h
  simp only[one_mul] at h
  exact h.not_ge hb
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hne⟩:=hn
 obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨B.afH p,?_,⟨p,hp,rfl⟩,?_⟩
 · intro hm
   exact hne (Subtype.ext ((Ideal.Quotient.eq_zero_iff_mem).mpr hm))
 intro z hz
 exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he ⟨z,hz⟩)
omit [Finite σ] in
theorem apk{Q:Ideal (MvPolynomial τ E)}(hd:dim Q=d)
  (hc:c<(affineHilbertPolynomial Q).coeff d):
  ∀ᶠ n:ℕ in atTop,c*(n:ℚ)^d<affineHilbertFunction Q n:=by
 have hl:(Polynomial.monomial d c).natDegree≤d:=Polynomial.natDegree_monomial_le c
 have hh:(Polynomial.monomial d c).coeff d<(affineHilbertPolynomial Q).coeff d:=by
  simpa using hc
 filter_upwards [aoY hl hd.le hh,eventually_eval_affineHilbertPolynomial Q] with n hn he
 rwa[Polynomial.eval_monomial,he] at hn
theorem apE(h:Cap (load P T u (fun _=>1)) d c)
  (hd:dim P=d){a:ℕ}(ha:0<a)(hl:0<l)
  (hc:c*(l:ℚ)^d<coeff B P d*(a:ℚ)^d):
  ∃n:ℕ,0<n∧ ∃g,g∉P∧B.lifts g (a*n) ∧
   ∀z∈T,g∈P⊔afE (u z) (l*n):=by
 have ha':0<(a:ℚ)^d:=by positivity
 have hl':0<(l:ℚ)^d:=by positivity
 obtain⟨x,hx,hx'⟩:=exists_between hc
 have hv:=h.strict ((lt_div_iff₀ hl').mpr hx)
 have hh:=apk ((B.dimension P).trans hd) ((div_lt_iff₀ ha').mpr hx')
 obtain⟨N,hN⟩:=eventually_atTop.mp hv
 obtain⟨M,hM⟩:=eventually_atTop.mp hh
 let n:=N+M+1
 have hn:0<n:=by unfold n;omega
 have h₁:=hN (l*n) ((show N≤n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ hl))
 have h₂:=hM (a*n) ((show M≤n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ ha))
 rw[Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ hl'.ne'] at h₁
 rw[Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ ha'.ne'] at h₂
 have h₃:load P T u (fun _=>1) (l*n)<affineHilbertFunction (B.pull P) (a*n):=
  by exact_mod_cast h₁.trans h₂
 obtain⟨g,hg,hg',hv⟩:=apc _ _ h₃
 exact⟨n,hn,g,hg,hg',fun z hz=>(sup_le_sup_left (al0 _ (Nat.le_succ _)) _) (hv z hz)⟩
end
section
theorem aeR.uniform(h:aeR B I T u (fun _=>1) (d-1) b)(hb:0≤b)
  (hd:1<d)(hP:I≤P)(hp:P.IsPrime)(he:dim P=d)
  (hg:g∉P){a:ℚ}(ha:anJ B g a)
  (hv:∀z∈T,g∈P⊔afE (u z) l)(hl:0<l)
  (hc:b*a≤l*c):
  Cap (load P T u (fun _=>1)) d (c*coeff B P d):=by
 have H:=h.cut hb hd hP hp he hg ha (v:=fun _=>l) hv
 have hw:(fun _:J=>1*l)=fun _=>l*1:=by simp
 rw[hw,api (w:=fun _=>1)] at H
 refine aoX H hl ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right hc (amq he.le)
omit [Finite σ] [Finite τ] in
theorem apf{n:ℕ}(h:B.lifts g n):anJ B g n:=
 ⟨1,n,by decide,by simpa using h,by simp⟩
theorem apA{a m:ℕ}(ha:a< m)(hl:0<l):
  ((a:ℚ)/l*((m+1:ℚ)/l))*l^2<(m:ℚ)^2:=by
 have hx:(a:ℚ)+1≤(m:ℚ):=by exact_mod_cast ha
 have h:=mul_le_mul_of_nonneg_right hx (show 0≤(m:ℚ)+1 by positivity)
 have h':(a:ℚ)*(m+1)<(m:ℚ)^2:=by linarith
 convert h' using 1
 field_simp
theorem aeR.reduce{a m:ℕ}
  (h:aeR B I T u (fun _=>1) 1 ((a:ℚ)/l))
  (hP:I≤P)(hp:P.IsPrime)(hd:dim P=2)
  (ha:a< m)(hl:0<l)
  (hcap:Cap (load P T u (fun _=>1)) 2
   ((a:ℚ)/l*((m+1:ℚ)/l)*coeff B P 2)):
  Cap (load P T u (fun _=>1)) 2 ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2):=by
 have hc:=mul_lt_mul_of_pos_left (apA ha hl) (amr (B:=B) hp.ne_top hd)
 rw[←mul_assoc,mul_comm (coeff B P 2)] at hc
 obtain⟨n,hn,g,hg,hg',hv⟩:=apE hcap hd (Nat.zero_lt_of_lt ha) hl hc
 refine h.uniform (d:=2) (by positivity) (by decide) hP hp hd hg (apf hg') hv
  (by positivity) ?_
 rw[Nat.cast_mul,Nat.cast_mul]
 exact le_of_eq (by field_simp)
theorem aeR.agK{a:ℕ}(h:aeR B I T u (fun _=>1) 1 ((a:ℚ)/l))
  (ha:0<a)(hl:0<l):
  aeR B I T u (fun _=>1) 2 ((a:ℚ)/l*((a+1:ℚ)/l)):=by
 intro P hP hp hd
 let H (m:ℕ):=Cap (load P T u (fun _=>1)) 2
  ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2)
 have hex:∃m,a< m∧H m:=by
  obtain⟨n,hn⟩:=exists_nat_gt ((T.card:ℚ)*l/((a:ℚ)/l))
  refine⟨n+a+1,by omega,agq hd ?_⟩
  rw[div_lt_iff₀ (by positivity),mul_comm (n:ℚ)] at hn
  rw[←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact hn.le.trans (mul_le_mul_of_nonneg_left
   (Nat.cast_le.mpr (by omega)) (by positivity))
 obtain⟨m,hm,hm'⟩:=hex
 have aux (n:ℕ) (hn:a<n) (hn':H n):H (a+1):=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   by_cases he:n=a+1
   · rwa[←he]
   cases n with
   | zero=>omega
   | succ n=>
    have hc:H n:=h.reduce hP hp hd (by omega) hl (by simpa[H] using hn')
    exact ih n (by omega) (by omega) hc
 simpa[H] using aux m hm hm'
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}  {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
structure afR(f:Family) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(i:Coord)(n:ℕ):Prop where
 constant:∀c,d (ι c)=0
 unit:d u=1
 char:∀m,m+1<n→(m+1:E)≠0
 ae6:∀a,ak0 ι u a≠0
 inside:T⊆f.aaR
 values:Set.InjOn (fun z=>j z 0) (T:Set K)
 init:∀z∈T,j z 0=(translate ι u (f.g z)).coeff 0
 aeW:∀z∈T,Aligned d (j z) i
theorem afR.inj(h:afR f ι u d j T i n):Set.InjOn j (T:Set K):=
 fun _ hz _ hy h'=>h.values hz hy (congrFun h' 0)
theorem afR.sub{a:Coord}(h:afR f ι u d j T i n)
  (hs:S⊆T)(ha:a≤ i):afR f ι u d j S a n:=
 ⟨h.constant,h.unit,h.char,h.ae6,Subset.trans hs h.inside,h.values.mono hs,
  fun z hz=>h.init z (hs hz),fun z hz=>(h.aeW z (hs hz)).sub ha⟩
structure af0(B:Box Coord) (l s v:ℕ):Prop where
 first:B.S=fun _=>1
 second:B.T=Fin.val
 pos:0<l
 agv:0<s
 index:0<v
 horizontal:l*s≤B.a
 vertical:l*v≤B.b
theorem adL(i j:Coord):
  abo (fun _=>1) (1+0) (after i j:MvPolynomial Coord E):=by
 unfold after
 split
 · exact abo.var _
 exact abo.zero
theorem adK(i j:Coord):
  abo Fin.val (j.val+1) (after i j:MvPolynomial Coord E):=by
 unfold after
 split
 · exact abo.var _
 exact abo.zero
structure Law(Q:MvPolynomial Coord E) (i:Coord) (b w:ℕ):Prop where
 agv:Q.totalDegree≤b
 index:abo Fin.val w Q
 upper:active Q i
theorem Law.first(h:Law Q i b w)(hs:0<s)(hb:2*(b-1)≤ s):
  (Implicit.agt d (after i) Q i 0).Small (fun _=>1) s:=
 Implicit.small _ _ _ _ _ (adL i) (abo.acJ h.agv) hs hb
theorem Law.second(h:Law Q i b w)(hw:2*(w-i.val)+1≤v):
  (Implicit.agt d (after i) Q i 0).Small Fin.val v:=
 Implicit.small _ _ _ _ _ (adK i) h.index (Nat.zero_le _) hw
theorem Law.allowed(h:Law Q i b w)(hc:af0 B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v):
  anJ (B.aeX E) (pderiv i Q) (1/(l:ℚ)):=by
 have hl:=hc.pos
 refine⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
 · rw[hc.first,one_mul]
   exact((abo.acJ h.agv).pd i).mono (by omega)
 · rw[hc.second,one_mul]
   exact(h.index.pd i).mono (by omega)
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
end
section
open MvPolynomial Finset abk.Geometry
open scoped Classical
variable{R:Type} [CommRing R]{P:Ideal R}{D:Derivation ℤ R R}
 {f g:R}{m n:ℕ}
def af1(D:Derivation ℤ R R)(P:Ideal R)(n:ℕ)(f:R):=
 ∀i<n,D^[i] f∈P
def Tangent(D:Derivation ℤ R R)(P:Ideal R):= ∀f∈P,D f∈P
theorem Tangent.agJ(h:Tangent D P)(hf:f∈P)(n:ℕ):af1 D P n f:=by
 intro i hi
 clear hi
 induction i with
 | zero=>exact hf
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  exact h _ ih
theorem apd(D:Derivation ℤ R R)(n:ℕ)(f g:R):
  D^[n] (f+g)=D^[n] f+D^[n] g:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Function.iterate_succ_apply',ih,map_add,
   Function.iterate_succ_apply',Function.iterate_succ_apply']
theorem ape(D:Derivation ℤ R R)(n:ℕ)(f g:R):
  D^[n+1] (f*g)=D^[n] (D f*g)+D^[n] (f*D g):=by
 rw[Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm g,
  apd]
namespace af1
theorem mono(h:af1 D P n f)(hm:m≤n):af1 D P m f:=
 fun i hi=>h i (hi.trans_le hm)
theorem now(h:af1 D P (n+1) f):f∈P:=h 0 (by omega)
theorem step(h:af1 D P (n+1) f):af1 D P n (D f):=
 fun i hi=>h (i+1) (by omega)
theorem mul(h:af1 D P n f)(g:R):af1 D P n (f*g):=by
 induction n generalizing f g with
 | zero=>intro _ hi;omega
 | succ n ih=>
  rintro (_|i) hi
  · exact Ideal.mul_mem_right _ _ h.now
  rw[ape]
  exact P.add_mem (ih h.step _ i (by omega)) (ih (h.mono (Nat.le_succ _)) _ i (by omega))
theorem leading(h:af1 D P n f)(g:R):
  D^[n] (f*g)-D^[n] f*g∈P:=by
 induction n generalizing f with
 | zero=>simp
 | succ n ih=>
  rw[ape,Function.iterate_succ_apply,add_sub_right_comm]
  exact P.add_mem (ih h.step) (h.mul (D g) n (Nat.lt_succ_self _))
theorem next(h:af1 D P n f)(g:R):
  D^[n+1] (f*g)-D^[n+1] f*g-(n+1:R)*D^[n] f*D g∈P:=by
 induction n generalizing f with
 | zero=>
  rw[ape]
  simp
 | succ n ih=>
  have h₁:=ih h.step
  have h₂:=h.leading (D g)
  convert P.add_mem h₁ h₂ using 1
  rw[ape,Function.iterate_succ_apply (n:=n+1),
   Function.iterate_succ_apply (n:=n) D f,Nat.cast_add_one]
  ring
def ideal(D:Derivation ℤ R R)(P:Ideal R)(n:ℕ):Ideal R where
 carrier:={f | af1 D P n f}
 zero_mem':=by
  intro i hi
  clear hi
  have he:D^[i] 0=0:=by
   induction i with
   | zero=>rfl
   | succ i ih=>rw[Function.iterate_succ_apply',ih,map_zero]
  rw[he]
  exact P.zero_mem
 add_mem':=by
  intro f g hf hg i hi
  rw[apd]
  exact P.add_mem (hf i hi) (hg i hi)
 smul_mem':=by
  intro r f hf
  rw[smul_eq_mul,mul_comm]
  exact af1.mul hf r
theorem apn:f∈ideal D P n↔af1 D P n f:=Iff.rfl
theorem cancel(hp:P.IsPrime)(hg:g∈P)(ht:D g∉P)
  (hc:∀i:ℕ,i<n→(i+1:R)∉P)(h:af1 D P (n+1) (f*g)):
  af1 D P n f:=by
 intro i hi
 induction i using Nat.strong_induction_on with
 | ind i ih=>
  have hh:af1 D P i f:=fun j hj=>ih j hj (hj.trans hi)
  have h₁:=P.sub_mem (h (i+1) (by omega)) (Ideal.mul_mem_left P (D^[i+1] f) hg)
  have h₂:=P.sub_mem h₁ (hh.next g)
  rw[sub_sub_cancel] at h₂
  exact(hp.mem_or_mem ((hp.mem_or_mem h₂).resolve_right ht)).resolve_left (hc i hi)
end af1
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open scoped Classical
variable{R E F:Type} [CommRing R][Field E][Field F]
 {φ:R →+* F}{D:Derivation ℤ R R}
def Fractions(φ:R →+* F):Prop:=
 ∀x, ∃a b,φ b≠0∧φ a=x*φ b
def aty(φ:R →+* F)(D:Derivation ℤ R R)(x y:F):=
 ∃a b,φ b≠0∧φ a=x*φ b∧φ (D a)=y*φ b+x*φ (D b)
namespace aty
variable{x y z w:F}
theorem auA(φ:R →+* F)(D:Derivation ℤ R R)(a:R):
  aty φ D (φ a) (φ (D a)):=
 ⟨a,1,by simp,by simp,by simp⟩
theorem exists_value(h:Fractions φ)(D:Derivation ℤ R R)(x:F):
  ∃y,aty φ D x y:=by
 obtain⟨a,b,hb,he⟩:=h x
 refine⟨(φ (D a)-x*φ (D b))/φ b,a,b,hb,he,?_⟩
 rw[div_mul_cancel₀ _ hb,sub_add_cancel]
theorem unique(ht:Tangent D (RingHom.ker φ))
  (h:aty φ D x y)(h':aty φ D x z):y=z:=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 have h₀:a*d-c*b∈RingHom.ker φ:=by
  rw[RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
  ring
 have he:=RingHom.mem_ker.mp (ht _ h₀)
 rw[map_sub,Derivation.leibniz,Derivation.leibniz] at he
 simp only[smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
 apply mul_left_cancel₀ hb
 apply mul_left_cancel₀ hd
 linear_combination he
theorem add(h:aty φ D x y)(h':aty φ D z w):
  aty φ D (x+z) (y+w):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*d+c*b,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
theorem mul(h:aty φ D x y)(h':aty φ D z w):
  aty φ D (x*z) (x*w+z*y):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
end aty
theorem Fractions.extend(h:Fractions φ)(ht:Tangent D (RingHom.ker φ)):
  ∃d:Derivation ℤ F F, ∀a,d (φ a)=φ (D a):=by
 choose g hg using aty.exists_value h D
 let f:F →+ F:=
  { toFun:=g
    map_zero':=(hg 0).unique ht (by simpa using aty.auA φ D 0)
    map_add':=fun x y=>(hg _).unique ht ((hg x).add (hg y)) }
 let d:Derivation ℤ F F:=Derivation.mk' f.toIntLinearMap (fun x y=>
  (hg _).unique ht ((hg x).mul (hg y)))
 exact⟨d,fun a=>(hg _).unique ht (aty.auA φ D a)⟩
theorem agh(P:Ideal R)(hp:P.IsPrime):
  ∃(F:Type) (_:Field F) (φ:R →+* F),P=RingHom.ker φ∧Fractions φ:=by
 let _:=hp
 let A:=R ⧸ P
 let F:=FractionRing A
 let ρ:=algebraMap A F
 refine⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
 · ext a
   rw[RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
    Ideal.Quotient.eq_zero_iff_mem]
 intro x
 obtain⟨a,b,hb,he⟩:=IsFractionRing.div_surjective (A:=A) x
 obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
 have hv:ρ (Ideal.Quotient.mk P v)≠0:=
  (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
 exact⟨u,v,hv,(div_eq_iff hv).mp he⟩
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
section
def ai3(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs-derivative'.restrictScalars ℤ
theorem ava(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (ai3 d P).coeff i=d (P.coeff i)-(i+1:E)*P.coeff (i+1):=by
 change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P)-derivative P).coeff i=_
 rw[coeff_sub,coeff_derivative,mul_comm]
 rfl
theorem au7(d:Derivation ℤ E E)(a:E):ai3 d (C a)=C (d a):=by
 ext i
 rw[ava,coeff_C,coeff_C,coeff_C]
 split_ifs<;>simp_all
theorem au8(d:Derivation ℤ E E):ai3 d Polynomial.X= -1:=by
 ext i
 rw[ava]
 cases i<;>simp[coeff_X,coeff_one]
 split<;>simp
theorem avb(d:Derivation ℤ E E)(A:Polynomial E):
  (ai3 d A).natDegree≤A.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[ava,coeff_eq_zero_of_natDegree_lt hi,
  coeff_eq_zero_of_natDegree_lt (show A.natDegree< i+1 by omega),map_zero,mul_zero,sub_zero]
theorem avc(d:Derivation ℤ E E)(A:Polynomial E):
  (ai3 d A).coeff A.natDegree=d A.leadingCoeff:=by
 rw[ava,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
 rfl
def atE(d:Derivation ℤ E E)(n:ℕ)(A:Polynomial E):=
 Polynomial.X^n∣ai3 d A
namespace atE
theorem of_zero(h:ai3 d A=0):atE d n A:=by rw[atE,h];exact dvd_zero _
theorem mono(h:atE d n A)(hm:m≤n):atE d m A:=
 (pow_dvd_pow _ hm).trans h
theorem add(h:atE d n A)(h':atE d n B):atE d n (A+B):=by
 rw[atE,map_add];exact dvd_add h h'
theorem sub(h:atE d n A)(h':atE d n B):atE d n (A-B):=by
 rw[atE,map_sub];exact dvd_sub h h'
theorem mul(h:atE d n A)(h':atE d n B):atE d n (A*B):=by
 rw[atE,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
theorem drop(h:Polynomial.X^(n+1)∣A):atE d n A:=by
 rw[atE,Polynomial.X_pow_dvd_iff]
 rw[Polynomial.X_pow_dvd_iff] at h
 intro i hi
 rw[ava,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]
theorem auO:atE d n A↔
  ∀i<n,d (A.coeff i)=(i+1:E)*A.coeff (i+1):=by
 simp only[atE,Polynomial.X_pow_dvd_iff,ava,sub_eq_zero]
theorem at9(h:atE d n A)(h₀:A.coeff 0=0)
  (hc:∀i<n,(i+1:E)≠0):Polynomial.X^(n+1)∣A:=by
 apply Polynomial.X_pow_dvd_iff.mpr
 intro i hi
 induction i with
 | zero=>exact h₀
 | succ i ih=>
  exact(mul_eq_zero.mp (((auO.mp h _ (by omega)).symm).trans
   (by rw[ih (by omega),map_zero]))).resolve_left (hc i (by omega))
end atE
end
section
theorem au5(h:Approx V W k b A B)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W):
  ∃x,k≤x∧x<b∧Nonempty (Primitive V W k x (2*x+2)):=by
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩:=atV hl hm
 obtain⟨_,ha,hb,hc⟩:=h
 rw[natDegree_mul hL hP] at ha
 rw[natDegree_mul hL hQ] at hb
 let x:=max (P.natDegree-k) (Q.natDegree+k)
 have hx:x=max (P.natDegree-k) (Q.natDegree+k):=rfl
 refine⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
 apply auF hL (by omega:L.natDegree+(2*x+2)≤2*b)
 rwa[show L*(V*P+W*Q)=V*(L*P)+W*(L*Q) by ring]
namespace Primitive
variable(p:Primitive V W k x (2*x+2))
theorem auU(hv:¬ Polynomial.X∣V)
  (h₁:atE d (2*x+1) V)(h₂:atE d (2*x+1) W):
  ∃z:E,ai3 d p.A=C z*p.A∧ai3 d p.B=C z*p.B:=by
 obtain⟨L,hL,hA,hB⟩:=(p.kernel (L:=ai3 d p.A) (M:=ai3 d p.B) (k:=1)
  hv (by omega) (by decide)).mp (by
   refine⟨(avb _ _).trans_lt (Nat.lt_succ_of_le p.aj7),
    (Nat.add_le_add_right (avb _ _) _).trans_lt (Nat.lt_succ_of_le p.aj8),?_⟩
   have hh:=atE.drop (d:=d) (n:=2*x+1) p.adO
   have hh':=dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
   have ht:=dvd_sub hh hh'
   rw[map_add,Derivation.leibniz,Derivation.leibniz] at ht
   simp only[smul_eq_mul] at ht
   convert ht using 1
   ring)
 have he:=eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)
 exact⟨L.coeff 0,by rw[←he,hA],by rw[←he,hB]⟩
include p in
theorem normalized(hv:¬ Polynomial.X∣V)
  (h₁:atE d (2*x+1) V)(h₂:atE d (2*x+1) W):
  ∃q:Primitive V W k x (2*x+2),ai3 d q.A=0∧ai3 d q.B=0:=by
 obtain⟨z,hA,hB⟩:=p.auU hv h₁ h₂
 let a:=p.A.leadingCoeff
 have ha:a≠0:=leadingCoeff_ne_zero.mpr p.ak2
 have h₀:d a=z*a:=by
  rw[show a=p.A.leadingCoeff from rfl,←avc,hA,coeff_C_mul]
  rfl
 have hi:d a⁻¹+a⁻¹*z=0:=by
  have ht:=d.leibniz a a⁻¹
  rw[mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
  apply mul_left_cancel₀ ha
  rw[mul_zero]
  linear_combination -ht
 have norm {T:Polynomial E} (hT:ai3 d T=C z*T):
   ai3 d (C a⁻¹*T)=0:=by
  rw[Derivation.leibniz,hT,au7,smul_eq_mul,smul_eq_mul]
  calc
   _=C (d a⁻¹+a⁻¹*z)*T:=by rw[map_add,map_mul];ring
   _=0:=by rw[hi,map_zero,zero_mul]
 have he:C a⁻¹*C a=1:=by rw[←map_mul,inv_mul_cancel₀ ha,map_one]
 have hu:C a⁻¹≠(0:Polynomial E):=left_ne_zero_of_mul_eq_one he
 have hcop:IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B):=by
  obtain⟨L,M,h⟩:=p.gcd
  refine⟨C a*L,C a*M,?_⟩
  calc
   _=(C a⁻¹*C a)*(L*p.A+M*p.B):=by ring
   _=1:=by rw[he,h,one_mul]
 have hd (T:Polynomial E):(C a⁻¹*T).natDegree=T.natDegree:=
  natDegree_C_mul (inv_ne_zero ha)
 refine⟨⟨_,_,mul_ne_zero hu p.ak2,mul_ne_zero hu p.auE,hcop,
  (hd _).trans_le p.aj7,by rw[hd];exact p.aj8,by rw[hd,hd];exact p.full,?_⟩,
  norm hA,norm hB⟩
 rw[show V*(C a⁻¹*p.A)+W*(C a⁻¹*p.B)=C a⁻¹*(V*p.A+W*p.B) by ring]
 exact dvd_mul_of_dvd_right p.adO _
end Primitive
end
section
variable{u:E}
def ab0(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem ab2(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (ab0 d P).coeff i=d (P.coeff i):=rfl
theorem ab1(d:Derivation ℤ E E)(a:E):
  ab0 d (C a)=C (d a):=by
 ext i;rw[ab2,coeff_C,coeff_C];split<;>simp
theorem ave(hu:d u=1)(P:Polynomial E):
  ai3 d (taylor u P)=taylor u (ab0 d P):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add _ p q,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  induction n with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,au7,ab1,taylor_C]
  | succ n ih=>
   have hX:ab0 d Polynomial.X=0:=by
    ext i;rw[ab2,coeff_X];split<;>simp
   rw[aoq,taylor_mul,Derivation.leibniz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
    taylor_X,map_add _ Polynomial.X,au8,au7,hu,map_one,neg_add_cancel,
    mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]
theorem au9(hu:d u=1)(hp:ai3 d P=0):
  ab0 d (taylor (-u) P)=0:=by
 have hh:=ave hu (taylor (-u) P)
 rw[taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
 have he:=congrArg (taylor (-u)) hh.symm
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem const_zero(hu:d u=1)(hp:ab0 d P=0)
  (hc:∀i<P.natDegree,(i+1:E)≠0)(he:eval u P=0):P=0:=by
 have hh:atE d P.natDegree (taylor u P):=
  atE.of_zero (by rw[ave hu,hp,map_zero])
 have h0:(taylor u P).coeff 0=0:=by rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
 have hs:(taylor u P).natDegree<P.natDegree+1:=by rw[natDegree_taylor];omega
 have h:=au3 hs (hh.at9 h0 hc)
 have he:=congrArg (taylor (-u)) h
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem atT(φ:F →+* E)(hd:∀x,d (φ x)=0)(p:Polynomial F):
  ab0 d (p.map φ)=0:=by
 ext i;rw[ab2,coeff_map,hd,coeff_zero]
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
section
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def afS(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E):=
 ∀p:Polynomial k,d (algebraMap (Polynomial k) E p)=algebraMap (Polynomial k) E (derivative p)
theorem aun(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Fractions (algebraMap (Polynomial k) E):=by
 intro z
 obtain⟨p,q,hq,h⟩:=IsFractionRing.div_surjective (Polynomial k) z
 have hn:algebraMap (Polynomial k) E q≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
 exact⟨p,q,hn,(div_eq_iff hn).mp h⟩
theorem auD(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:∃d:Derivation ℤ E E,afS k d:=by
 let D:Derivation ℤ (Polynomial k) (Polynomial k):=derivative'.restrictScalars ℤ
 apply(aun k E).extend (D:=D)
 intro f hf
 have h0:=IsFractionRing.injective (Polynomial k) E
  ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
 rw[h0,map_zero]
 exact zero_mem _
theorem afS.var(h:afS k d):d (ν Polynomial.X)=1:=by
 rw[h,derivative_X,map_one]
theorem afS.constant(h:afS k d)(a:k):
  d (afd E a)=0:=by
 change d (ν (C a))=0
 rw[h,derivative_C,map_zero]
variable[Algebra k F]
def auo(k E F H:Type)[Field k][Field E][Field F][Field H]
  [Algebra k F][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [Algebra (Polynomial F) H][IsFractionRing (Polynomial F) H]:E →+* H:=
 IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
  ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))
theorem aup(p:Polynomial k):
  auo k E F H (ν p)=κ (p.map (algebraMap k F)):=
 IsFractionRing.lift_algebraMap _ p
variable[Algebra E H]
theorem atz.deriv(h:atz k F E H)
  (he:afS k d)(hf:afS F δ)(a:E):
  δ (algebraMap E H a)=algebraMap E H (d a):=by
 let f:=algebraMap E H
 have hp (p:Polynomial k):δ (f (ν p))=f (d (ν p)):=by
  unfold f
  rw[he,h,h,hf,derivative_map]
 obtain⟨p,q,hq,h'⟩:=aun k E a
 apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
 have hh:=hp p
 rw[h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
  smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
 exact add_left_cancel hh
end
section
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def atG(v x:F)(a:H):=
 ∃p q:Polynomial F,eval v q≠0∧eval v p=x*eval v q∧κ p=a*κ q
theorem atG.add(h:atG v x a)(g:atG v y b):atG v (x+y) (a+b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*s+q*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
 · rw[map_add,map_mul,map_mul,map_mul,hp',hr'];ring
theorem atG.mul(h:atG v x a)(g:atG v y b):atG v (x*y) (a*b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_mul,eval_mul,hp,hr];ring
 · rw[map_mul,map_mul,hp',hr'];ring
theorem atG.zero(h:atG v x a)(ha:a=0):x=0:=by
 subst a
 obtain⟨p,q,hq,hp,hp'⟩:=h
 rw[zero_mul] at hp'
 have he:=(map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
 rw[he,eval_zero] at hp
 exact(mul_eq_zero.mp hp.symm).resolve_right hq
theorem auQ(ρ:E →+* F)[Algebra k F]
  (hc:∀a:k,ρ (afd E a)=algebraMap k F a)
  (p:Polynomial k):
  eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F))=ρ (ν p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  rw[Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
  rfl
variable[Algebra k F][Algebra E H]
theorem atz.auP(h:atz k F E H)(ρ:E →+* F)
  (hc:∀a:k,ρ (afd E a)=algebraMap k F a)(w:E):
  atG (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w):=by
 obtain⟨p,q,hq,he⟩:=aun k E w
 refine⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
 · rw[auQ ρ hc]
   exact(map_ne_zero_iff _ ρ.injective).mpr hq
 · rw[auQ ρ hc,auQ ρ hc,he,map_mul]
 · rw[←h,←h,he,map_mul]
theorem auR(hc:∀a,atG v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,atG v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i)))(p:MvPolynomial σ E):
  atG v (φ p) (ψ p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>exact hc a
 | add _ _ h g=>rw[map_add,map_add];exact h.add g
 | mul_X _ i h=>rw[map_mul,map_mul];exact h.mul (hv i)
theorem auS(hc:∀a,atG v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,atG v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))):
  RingHom.ker ψ≤RingHom.ker φ:=
 fun p hp=>(auR hc hv p).zero hp
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
section
theorem auJ{I:Type} [Fintype I][DecidableEq I]
  {M:Matrix I I (MvPolynomial σ E)}{l q:ℕ}
  (u v h:I→ℕ)
  (hh:∀i j,ajX w c (h i) (u i) (v j) (M i j))
  (hu:l+(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q)
  (hD:abo w c D):
  abo w (r*c+q) (D^l*M.det):=by
 rw[det_apply',mul_sum]
 refine abo.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
 refine abo.alo ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he,mul_zero]
   exact abo.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply((hD.pow l).mul (abo.prod (fun i _=>(hc i).2))).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':l+((∑i,(u (π i)-v i))+(∑i,v i))≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega
def atJ(E:Type)[CommRing E](f:Fin k→ Col a b):=
 (1:Matrix (Col a b) (Col a b) E).submatrix f id
theorem atK{R S:Type} [CommRing R][CommRing S]
  (η:R →+* S)(f:Fin k→ Col a b):
  (atJ R f).map η=atJ S f:=by
 ext i j:1
 simp[atJ,Matrix.one_apply]
theorem atM{R:Type} [CommRing R]
  (f:Fin k→ Col a b)(M:Matrix (Col a b) (Fin k) R):
  (atJ R f)*M=M.submatrix f id:=by
 ext i j:1
 change ((1:Matrix (Col a b) (Col a b) R)*M) (f i) j=M (f i) j
 exact congrArg (fun N:Matrix (Col a b) (Fin k) R=>N (f i) j) (Matrix.one_mul M)
theorem atO{R:Type} [CommRing R](e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q:Polynomial R)(f:Fin k→ Col a b):
  D^aj3 a b*alH e (alV P Q a b m) (atJ R f) =
  D^(∑i,index (f i))*alH e (ak5 D P Q a b m) (atJ R f):=by
 let g:Fin m ⊕ Fin k→R:=Sum.elim (fun _=>1) (fun i=>D^index (f i))
 let h:Fin m ⊕ Fin k→R:=fun i=>D^index (e i)
 have hg:D^(∑i,index (f i))= ∏i,g i:=by
  simp[g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
 have hh:D^aj3 a b= ∏i,h i:=by
  unfold h aj3
  rw[prod_pow_eq_pow_sum,Equiv.sum_comp e index]
 rw[hh,hg,alH,alH,←det_mul_row,←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>
  change D^index (e j)*alu P Q i (e j)=1*(D^index (e j)*alu P Q i (e j))
  rw[one_mul]
 | inr i=>
  change D^index (e j)*atJ R f i (e j)=D^index (f i)*atJ R f i (e j)
  simp only[atJ,submatrix_apply,id_eq,Matrix.one_apply]
  split_ifs with he
  · rw[he]
  · rw[mul_zero,mul_zero]
theorem ajS.minor(h:ajS w c s n P Q)(hD:abo w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(f:Fin k→ Col a b)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (hf:(∑i,index (f i))≤alX t k):
  abo w (alZ d x k t*c+m*s)
   (D^(alX t k - ∑i,index (f i)) *
    alH e (alV P Q a b m) (atJ _ f)):=by
 let L:Fin m ⊕ Fin k→ℕ:=Sum.elim Fin.val (fun i=>index (f i))
 let J:Fin m ⊕ Fin k→ℕ:=Sum.elim (fun _=>s) (fun _=>0)
 refine auJ L (fun i=>index (e i)) J ?_ ?_ ?_ hD
 · rintro (i|i) j
   · exact h.row (i.isLt.trans_le hn) (e j)
   · change ajX w c 0 (index (f i)) (index (e j)) (atJ _ f i (e j))
     simp only[atJ,submatrix_apply,id_eq,Matrix.one_apply]
     split_ifs with he
     · rw[he]
       exact fun _=>⟨le_rfl,abo.one.mono (Nat.zero_le _)⟩
     · exact fun h=>(h rfl).elim
 · rw[Equiv.sum_comp e index,Fintype.sum_sum_type]
   change _+(akA m+(∑i,index (f i)))≤_+aj3 a b
   have:=ak8 ha hb hm hd t
   omega
 · simp[J,Fintype.sum_sum_type]
end
section
theorem auV(ha:A.natDegree≤t)(hb:B.natDegree≤t)
  {f:Fin k→ Col a b}(hf:alX t k<(∑i,index (f i))):
  (atJ F f*alx A B a b k).det=0:=by
 rw[atM,det_apply']
 refine sum_eq_zero fun π _=> ?_
 suffices H: ∏i,(alx A B a b k) (f (π i)) i=0 from (mul_eq_zero_of_right _ H)
 by_contra he
 have hi (i:Fin k):index (f (π i))≤t+i.val:=by
  have hn:=prod_ne_zero_iff.mp he i (mem_univ i)
  by_contra! h
  apply hn
  cases hj:f (π i) with
  | inl j=>
   rw[hj] at h
   change (A*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right ha _).trans_lt h))
  | inr j=>
   rw[hj] at h
   change (B*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right hb _).trans_lt h))
 apply hf.not_ge
 have h:=sum_le_sum (s:=univ) (fun i _=>hi i)
 rw[Equiv.sum_comp π (fun i=>index (f i)),sum_add_distrib] at h
 simpa only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul,alX,akA] using h
def ajh(φ:MvPolynomial σ E →+* F)(w:σ→ℕ)(m:ℕ)(v:F):=
 ∃g,abo w m g∧φ g=v
theorem ajh.zero:ajh φ w m 0:=⟨0,abo.zero,map_zero _⟩
theorem ajh.sum{ι:Type}{S:Finset ι}{v:ι→F}
  (h:∀i∈S,ajh φ w m (v i)):ajh φ w m (∑i∈S,v i):=by
 choose! g hc he using h
 exact⟨_,abo.sum hc,by rw[map_sum];exact sum_congr rfl he⟩
theorem ajh.alo{v:F}(h:ajh φ w m v)(hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (z:E):ajh φ w m (ρ z*v):=by
 obtain⟨g,hg,rfl⟩:=h
 exact⟨_,hg.alo z,by rw[map_mul,hc]⟩
namespace Common
variable(H:Common φ ρ e D P Q A B)
include H
theorem minor(h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (f:Fin k→ Col a b):
  ajh φ w (alZ d x k (x+d)*c+m*s)
   (((φ D)^aj3 a b)⁻¹*((φ D)^alX (x+d) k *
    φ (alH e (ak5 D P Q a b m) (atJ _ f)))):=by
 rcases le_or_gt (∑i,index (f i)) (alX (x+d) k) with hf|hf
 · refine⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero (aj3 a b) H.unit)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
   rw[←map_pow,←map_mul,←map_pow,←map_mul]
   apply congrArg φ
   rw[mul_left_comm,atO,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
 have hc:=H.mul (atJ E f)
 rw[atK,atK,auV (A:=A) (B:=B)
  (by have:=H.aj7;omega) (by have:=H.aj8;omega) hf,mul_zero] at hc
 rw[hc,mul_zero,mul_zero]
 exact ajh.zero
theorem all(h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (N:Matrix (Fin k) (Col a b) E):
  ajh φ w (alZ d x k (x+d)*c+m*s)
   ((((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c) *
    (N.map ρ*alx A B a b k).det):=by
 rw[mul_assoc,mul_assoc,←H.mul,←Matrix.mul_one (N.map MvPolynomial.C),
  alO,map_sum,mul_sum,mul_sum]
 refine ajh.sum fun f _=> ?_
 have hh:=(H.minor h hD ha hb hm hd hn f).alo H.coeff (∏i,N i (f i))
 rw[map_mul,map_prod]
 simp_rw [Matrix.map_apply,H.coeff]
 rw[map_prod] at hh
 rw[mul_left_comm ((φ D)^alX (x+d) k),mul_left_comm (((φ D)^aj3 a b)⁻¹)]
 exact hh
end Common
end
section
def auL(u:Fin k→E)(y:Fin k→Bool)(a b:ℕ):Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>eval (u i) (ak3 (if y i then 1 else 0) (if y i then 0 else 1) j)
theorem auN(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F)(i j:Fin k):
  ((auL u y a b).map ρ*alx A B a b k) i j =
   eval (ρ (u i)) (if y i then A else B)*ρ (u i^j.val):=by
 let U:Polynomial F:=if y i then 1 else 0
 let V:Polynomial F:=if y i then 0 else 1
 let L:=fun i:Fin k=>leval (ρ (u i))
 have hrow (l:Col a b):
   (auL u y a b).map ρ i l=completion U V L a b i l:=by
  change ρ (eval (u i) (ak3 _ _ l))=eval (ρ (u i)) (ak3 U V l)
  cases l<;>cases hy:y i<;>simp[ak3,U,V,hy]
 rw[Matrix.mul_apply]
 simp_rw [hrow]
 rw[←Matrix.mul_apply,akf A B U V L ha hb i j]
 change eval _ _=_
 cases hy:y i<;>simp[U,V,hy]
theorem auM(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F):
  ((auL u y a b).map ρ*alx A B a b k).det =
   (∏i,eval (ρ (u i)) (if y i then A else B))*ρ (vandermonde u).det:=by
 rw[RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact auN ha hb u y ρ i j
theorem Common.at2(H:Common φ ρ e D P Q A B)
  (h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:Fin k→E)(hu:Function.Injective u)(y:Fin k→Bool):
  ajh φ w (alZ d x k (x+d)*c+m*s)
   ((((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c) *
    ∏i,eval (ρ (u i)) (if y i then A else B)):=by
 have hh:=(H.all h hD ha hb hm hd hn (auL u y a b)).alo H.coeff
  (vandermonde u).det⁻¹
 rw[auM H.aj7 H.aj8,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
  mul_left_comm,inv_mul_cancel₀
   ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
 exact hh
end
section
theorem avQ(ρ:E →+* F)(u:Fin k→E)(h:A.natDegree<k):
  (vandermonde u).map ρ *ᵥ toFn k A=fun i=>eval (ρ (u i)) A:=by
 funext i
 have he:=ako (leval (ρ (u i))) 1 (toFn k A)
 rw[ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
 refine Eq.trans ?_ he
 unfold mulVec dotProduct
 refine sum_congr rfl fun j _=> ?_
 change ρ (u i^j.val)*_=eval _ _*_
 rw[one_mul,eval_X_pow,map_pow]
theorem ajh.avp[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (S:Set E)(hS:S.Finite)(v:F)(w:σ→ℕ)(m:ℕ)
  (h:∀z∉S,ajh φ w m (v*eval (ρ z) A))(l:ℕ):
  ajh φ w m (v*A.coeff l):=by
 let k:=A.natDegree+1
 let e:=hS.infinite_compl.natEmbedding _
 let u:=fun i:Fin k=>(e i.val).val
 have hu:Function.Injective u:=
  fun _ _ h=>Fin.ext (e.injective (Subtype.ext h))
 have hv:=nonsing_inv_mul (vandermonde u)
  (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
 have hI:=congrArg (fun M:Matrix (Fin k) (Fin k) E=>M.map ρ) hv
 rw[Matrix.map_mul,Matrix.map_one] at hI<;>try simp
 have he:((vandermonde u)⁻¹).map ρ *ᵥ (fun i=>eval (ρ (u i)) A)=toFn k A:=by
  rw[←avQ ρ u (show A.natDegree<k from Nat.lt_succ_self _),
   mulVec_mulVec,hI,one_mulVec]
 by_cases hl:l<k
 · change ajh φ w m (v*toFn k A ⟨l,hl⟩)
   rw[←he,mulVec,dotProduct,mul_sum]
   refine ajh.sum fun i _=> ?_
   rw[Matrix.map_apply,mul_left_comm]
   exact(h (u i) (e i.val).property).alo hc _
 rw[coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
 exact ajh.zero
end
section
theorem ajh.avB[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (p:Fin k→ Polynomial F)(v:F)
  (h:∀u:Fin k→E,Function.Injective u →
   ajh φ w m (v * ∏i,eval (ρ (u i)) (p i))) (l:Fin k→ℕ):
  ajh φ w m (v * ∏i,(p i).coeff (l i)):=by
 let g:=fun (s:Finset (Fin k)) (u:Fin k→E) (i:Fin k)=>
  if i∈s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
 have hS (s:Finset (Fin k)) (u:Fin k→E) (hu:∀i∉s, ∀j∉s,u i=u j→i=j):
   ajh φ w m (v * ∏i,g s u i):=by
  induction s using Finset.induction_on generalizing u with
  | empty=>
   simpa[g] using h u (fun i j hh=>hu i (by simp) j (by simp) hh)
  | @insert i s hi ih=>
   rw[←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i=_ from
    if_pos (mem_insert_self i s)]
   refine ajh.avp hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
   intro z hz
   let u':=Function.update u i z
   have hu':∀a∉s, ∀b∉s,u' a=u' b→a=b:=by
    intro a ha b hb he
    by_cases ha':a=i
    · subst a
      by_contra hb'
      simp only[u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
      exact hz ⟨b,he.symm⟩
    by_cases hb':b=i
    · subst b
      simp only[u',Function.update_self,Function.update_of_ne ha'] at he
      exact(hz ⟨a,he⟩).elim
    apply hu a (by simp[ha,ha']) b (by simp[hb,hb'])
    simpa[u',ha',hb'] using he
   have hv:=ih u' hu'
   have he:(∏j∈univ.erase i,g s u' j) =
     ∏j∈univ.erase i,g (insert i s) u j:=by
    apply prod_congr rfl
    intro j hj
    simp[g,u',(mem_erase.mp hj).1]
   rw[←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
   simpa only[g,u',if_neg hi,Function.update_self] using hv
 simpa[g] using hS univ (fun _=>0) (by simp)
theorem Common.block[Infinite E](H:Common φ ρ e D P Q A B)
  (h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   ajh φ w (alZ d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then A else B).coeff (l i)):=by
 refine⟨(((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c),
  mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne,fun y l=> ?_⟩
 exact ajh.avB H.coeff (fun i=>if y i then A else B) _
  (fun u hu=>H.at2 h hD ha hb hm hd hn u hu y) l
end
end ie4
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{D:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
 {n p:ℕ}
theorem aoZ(hi:I≤P)(hd:dim I≤d):
  coeff B P d≤coeff B I d:=by
 have h:B.pull I≤B.pull P:=Ideal.comap_mono hi
 have h₁:=(B.dimension I).trans_le hd
 exact Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
  ((natDegree_affineHilbertPolynomial_le_of_le h).trans h₁) h₁
   (eventually_eval_affineHilbertPolynomial_le_of_le h)
theorem af1.ahu(hp:P.IsPrime)(hg:g∈P)(ht:D g∉P)
  (hc:∀i:ℕ,i<n→(i+1:MvPolynomial σ E)∉P)
  (hd:dim I≤d)(h:I≤af1.ideal D P n):
  n*coeff B P d≤coeff B I d:=by
 induction n generalizing I with
 | zero=>
  rw[Nat.cast_zero,zero_mul]
  exact amq hd
 | succ n ih=>
  have h₁:I⊔Ideal.span {g}≤P:=
   sup_le (fun f hf=>af1.now (apn.mp (h hf))) ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₂:I.colon {g}≤af1.ideal D P n:=by
   intro f hf
   have hfg:=Submodule.mem_colon_singleton.mp hf
   rw[smul_eq_mul] at hfg
   exact af1.cancel hp hg ht (fun i hi=>hc i (by omega)) (apn.mp (h hfg))
  have h₃:=ih (fun i hi=>hc i (by omega))
   ((natDegree_affineHilbertPolynomial_le_of_le (I:=I) (show I≤I.colon {g} from Ideal.le_colon)).trans hd) h₂
  have h₄:=aoZ (B:=B) h₁ ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hd)
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add h₄ h₃).trans (ams hd g)
omit [Finite σ] in
theorem ao9[CharP E p](hp:P.IsPrime)(hn:n<p):
  ∀i:ℕ,i<n→(i+1:MvPolynomial σ E)∉P:=by
 intro i hi ht
 have hc:(↑(i+1:ℕ):E)≠0:=
  fun h=>Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff E p _).mp h)
 have he:=Ideal.mul_mem_left P (C ((↑(i+1:ℕ):E)⁻¹)) ht
 rw[←Nat.cast_add_one,←map_natCast (MvPolynomial.C (σ:=σ) (R:=E)),←map_mul,
  inv_mul_cancel₀ hc,map_one] at he
 exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr he)
theorem Tangent.apo[CharP E p](hp:P.IsPrime)
  (hn:n<p)(hd:dim I≤d)(h:I≤af1.ideal D P n)
  (hc:coeff B I d<n*coeff B P d):Tangent D P:=by
 intro g hg
 by_contra ht
 exact hc.not_ge (af1.ahu hp hg ht (ao9 hp hn) hd h)
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Tangent
section
variable{R:Type} [CommRing R]{δ:Derivation ℤ R R}{I J:Ideal R}
theorem avx(h:Tangent δ I)(h':Tangent δ J):Tangent δ (I*J):=by
 intro x hx
 refine Submodule.mul_induction_on hx (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
 · rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
   exact(I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
 rw[map_add]
 exact(I*J).add_mem ha hb
theorem power(h:Tangent δ I)(n:ℕ):Tangent δ (I^n):=by
 induction n with
 | zero=>intro _ _;simp
 | succ n ih=>rw[pow_succ];exact ih.avx h
theorem principal{Q:R}(h:δ Q∈Ideal.span {Q}):Tangent δ (Ideal.span {Q}):=by
 intro f hf
 obtain⟨g,rfl⟩:=Ideal.mem_span_singleton.mp hf
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
  (Ideal.mul_mem_left _ _ h)
theorem inside(h:Tangent δ I)(hI:I≤J){f:R}(hf:f∈I)(n:ℕ):
  af1 δ J n f:=fun i hi=>hI (h.agJ hf n i hi)
end
theorem agM{σ:Type} [Fintype σ]{d:Derivation ℤ E E}
  {x:σ→E}{V:σ→MvPolynomial σ E}{A:MvPolynomial σ E}
  (hv:∀i,eval x (V i)=eval x A*d (x i))(n:ℕ):
  Tangent (dr d A V) (afE x n):=by
 rw[anC]
 apply Tangent.power
 intro Q hQ
 rw[afF,aeval_eq_eval] at hQ ⊢
 rw[agc _ _ _ _ hv,hQ,map_zero,mul_zero]
end Tangent
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}  {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{M:aeH E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
def aeH.differential(M:aeH E Coord)(d:Derivation ℤ E E):=dr d M.D M.v
theorem aeH.Small.ai0{W:Coord→ℕ}{k:ℕ}(h:M.Small W s)
  (hQ:abo W (k*s) Q):
  abo W ((k+1)*s) (M.differential d Q):=by
 rw[Nat.succ_mul]
 exact adX _ _ _ h.denom h.acz hQ
theorem agi(x:Coord→E):an8 2 x=x:=by
 funext k
 rw[an8,ite_eq_left (by omega)]
def agF(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):=
 Implicit.agt d (after 2) Q 2 0
theorem avK(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (agF d Q).differential d Q=0:=by
 have h:=Implicit.an5 d (after 2) Q 2
 rw[Implicit.delta,aeJ] at h
 unfold agF aeH.differential
 rw[aeJ]
 simp only[Implicit.agt,mul_assoc]
 rw[←mul_sum,←mul_add,h,mul_zero]
theorem Aligned.agj(ha:Aligned d x 2)
  (hQ:eval x Q=0)(hA:eval x (pderiv 2 Q)≠0):
  (agF d Q).Regular d x:=
 by simpa only[agi,agF] using ha.regular (fun _ _=>by omega) hQ hA
end
section
variable{M:aeH E Coord}{c:ℚ}
def aeH.check(M:aeH E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.Basis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.anr ι u M.D (M.flow d) n) (basis.ans ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem aeH.Small.check{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.Basis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  abo W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y):=by
 have hh:=(basis.ant (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem afR.check(h:afR f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.Basis){y δ:ℕ}(hδ:f.gap=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.check d basis ι u n y∈afE (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.aow hm hc h.constant h.unit h.char z hz
 exact(basis.anv ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
end
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 3)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
structure Orbit(φ:MvPolynomial (Fin 3) E →+* F) (M:aeH E (Fin 3))
  (d:Derivation ℤ E E)(δ:Derivation ℤ F F):Prop where
 coeff:∀P,φ (M.differential d P)=φ M.D*δ (φ P)
 denom:φ M.D≠0
 rate:φ M.R=δ (φ M.D)
namespace Orbit
theorem agf(h:Fractions φ)(ht:Tangent (M.differential d) (RingHom.ker φ))
  (hu:φ M.D≠0)(hr:φ (M.differential d M.D)=φ M.D*φ M.R):
  ∃δ,Orbit φ M d δ:=by
 obtain⟨D,hD⟩:=h.extend ht
 let δ:Derivation ℤ F F:=(φ M.D)⁻¹•D
 have he (P:MvPolynomial (Fin 3) E):φ (M.differential d P)=φ M.D*δ (φ P):=by
  change _=φ M.D*((φ M.D)⁻¹*D (φ P))
  rw[←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
 exact⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩
theorem base(h:Orbit φ M d δ)(c:E):
  δ (φ (C c))=φ (C (d c)):=by
 apply mul_left_cancel₀ h.denom
 rw[←h.coeff,aeH.differential,acD,map_mul]
theorem avG(δ:Derivation ℤ F F)(a z y:F)(i:ℕ)
  (ha:a≠0)
  (h:a^(i+1)*y=(i+1:F)⁻¹*(a*δ (a^i*z)-(i:F)*(δ a*(a^i*z))))
  (hi:(i+1:F)≠0):
  δ z=(i+1:F)*y:=by
 have h₀:=advance δ a z (δ z/(i+1:F)) i hi (by rw[mul_div_cancel₀ _ hi])
 rw[mul_assoc (i:F)] at h₀
 have he:=mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
 rw[he,mul_div_cancel₀ _ hi]
theorem horizontal(h:Orbit φ M d δ)(hc:∀i,i+1<n→(i+1:E)≠0):
  atE δ (n-1) (anG φ M.D (M.flow d) n):=by
 rw[atE.auO]
 intro i hi
 have hi':i+1<n:=by omega
 have hi₀:(i+1:F)≠0:=by
  have he:=(map_ne_zero_iff (φ.comp MvPolynomial.C)
   (RingHom.injective _)).mpr (hc i hi')
  simpa using he
 apply avG _ (φ M.D) _ _ _ h.denom _ hi₀
 have hh:=anH h.denom (M.flow d) _ hi'
 rw[aeH.flow,aeH.step,←aeH.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
  h.rate,anH h.denom _ i (by omega:i<n)] at hh
 have he:φ (C (i+1:E)⁻¹)=(i+1:F)⁻¹:=by
  change (φ.comp C) _=_
  rw[map_inv₀,map_add,map_natCast,map_one]
 rw[he] at hh
 simpa only[map_natCast,map_add,map_one] using hh.symm
end Orbit
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
theorem continuation
  (hc:∀i<n,(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:atE d n V)(h₂:atE d n W)
  (hx:k<x)(hn:2*x≤n+1)
  (hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y (n+1),
   ai3 d q.A=0∧ai3 d q.B=0:=by
 obtain⟨A,B,ha⟩:=avi hx hs
 obtain⟨y,hy,hxy,⟨p⟩⟩:=au5 ha hv hw
 have hd:2*y+1≤n:=by omega
 obtain⟨q,hA,hB⟩:=p.normalized hv (h₁.mono hd) (h₂.mono hd)
 have H:=(h₁.mul (atE.of_zero hA)).add (h₂.mul (atE.of_zero hB))
 have hcontact:=H.at9 (X_pow_dvd_iff.mp q.adO 0 (by omega)) hc
 exact⟨y,hy,hxy,⟨q.A,q.B,q.ak2,q.auE,q.gcd,
  q.aj7,q.aj8,q.full,hcontact⟩,hA,hB⟩
theorem avq(hn:2*x≤n)(hc:∀i,i+1<n→(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:atE d (n-1) V)(h₂:atE d (n-1) W)
  (hx:k<x)(hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y n,
   ai3 d q.A=0∧ai3 d q.B=0:=by
 have hh:=continuation (n:=n-1) (fun i hi=>hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
 rwa[Nat.sub_add_cancel (by omega:1≤n)] at hh
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 3)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
def af4(φ:MvPolynomial (Fin 3) E →+* F):E →+* F:=
 φ.comp MvPolynomial.C
def row(φ:MvPolynomial (Fin 3) E →+* F)(ι:K →+* E)(u:E)
  (G:Polynomial F)(P Q:Polynomial K):=
 (translate ι u P).map (af4 φ)-(translate ι u Q).map (af4 φ)*G
abbrev avh(φ:MvPolynomial (Fin 3) E →+* F) (b:f.Basis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem avP(hc:∀a,d (ι a)=0)(hu:d u=1)(P:Polynomial K):
  ai3 δ ((translate ι u P).map (af4 φ))=0:=by
 have hρ (a:E):δ (af4 φ a)=af4 φ (d a):=h.base a
 ext i
 rw[ava,coeff_map,coeff_map,hρ,aoQ hc hu,
  map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]
theorem avu(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)(P Q:Polynomial K):
  atE δ (n-1) (row φ ι u (anG φ M.D (M.flow d) n) P Q):=
 (atE.of_zero (n:=n-1) (h.avP hc hu P)).sub
  ((atE.of_zero (n:=n-1) (h.avP hc hu Q)).mul (h.horizontal hchar))
theorem pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, ak0 ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ af4 φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : avh φ b ι u (anG φ M.D (M.flow d) n) y n,
        ai3 δ q.A = 0 ∧ ai3 δ q.B = 0 := by
  have hh := b.anu ι u hf (φ:=φ) (ρ:=af4 φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [aeH.flow];exact hm) (by omega : 0<n)
  have hv := (hh.ak6.alG (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr (hchar i hi)
  have hm₁ := h.avu hc hu hchar b.P b.Q
  have hm₂ := h.avu hc hu hchar b.R b.S
  exact avq (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.akF hh.akG hm₁ hm₂ hx hv
end Orbit
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}  {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
theorem agH(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (agF d Q).differential d (agF d Q).D =
   (agF d Q).D*(agF d Q).R:=by
 have he (P:MvPolynomial Coord E):
   (agF d Q).differential d P =
    pderiv 2 Q*(Implicit.delta d (after 2) Q 2 P):=by
  unfold agF aeH.differential Implicit.delta
  rw[aeJ,aeJ]
  simp only[Implicit.agt,mul_add,mul_sum,mul_assoc]
 rw[he]
 simp only[agF,Implicit.agt,Derivation.leibniz,smul_eq_mul]
 ring
structure afV(φ:MvPolynomial Coord E →+* F) (basis:f.Basis)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 agu:∀a,φ (MvPolynomial.X M.value)≠af4 φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:avh φ basis ι u (anG φ M.D (M.flow d) n) size n
 left:ai3 deriv pair.A=0
 right:ai3 deriv pair.B=0
end ie4
end
namespace ie4
structure aeQ where
 x:ℕ
def aeQ.wt(r:aeQ)(d:ℕ):=r.x*r.x+2*r.x-d*d
structure aeQ.Valid(r:aeQ) (d:ℕ):Prop where
 degree:d≤21126
 upper:r.x≤41970
 af7:(r.x+d+2)*1000000+r.wt d≤65000000000
end ie4
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def back(ρ:E →+* F)(u:E)(z:F)(A:Polynomial F):=
 C z*taylor (-(ρ u)) A
theorem avk(u y:E)(z:F):
  eval (ρ y) (back ρ u z A)=z*eval (ρ (y-u)) A:=by
 rw[back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]
theorem avj(ρ:E →+* F)(u:E){z:F}(hz:z≠0)(A:Polynomial F):
  (back ρ u z A).natDegree=A.natDegree:=by
 rw[back,natDegree_C_mul hz,natDegree_taylor]
theorem avl{δ:Derivation ℤ F F}{u:E}
  (hu:δ (ρ u)=1)(hA:ai3 δ A=0){z:F}(hz:δ z=0):
  ab0 δ (back ρ u z A)=0:=by
 rw[back,Derivation.leibniz,au9 hu hA,ab1,hz,map_zero,smul_zero,smul_zero,zero_add]
theorem avn(ρ:E →+* F)(u:E)(hA:A≠0):
  (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree=1:=by
 rw[back,coeff_C_mul,coeff_taylor_natDegree,
  inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]
theorem avm{δ:Derivation ℤ F F}{v:F}
  (hv:δ v=1)(hA:ai3 δ A=0):δ A.leadingCoeff⁻¹=0:=by
 have h:=congrArg (fun p:Polynomial F=>p.coeff A.natDegree) (au9 hv hA)
 rw[ab2,coeff_taylor_natDegree,coeff_zero] at h
 rw[Derivation.leibniz_inv,h]
 simp
theorem Common.back[Infinite E](H:Common φ ρ e D P Q A B)
  (h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:E){z:F}(hz:z≠0):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   ajh φ w (alZ d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then ie4.back ρ u z A else ie4.back ρ u z B).coeff (l i)):=by
 let g:=((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c
 have hg:g≠0:=mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne
 refine⟨g*(z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l=> ?_⟩
 refine ajh.avB H.coeff
  (fun i=>if y i then ie4.back ρ u z A else ie4.back ρ u z B) _ ?_ l
 intro p hp
 have he (i:Fin k):
   eval (ρ (p i)) (if y i then ie4.back ρ u z A else ie4.back ρ u z B) =
   z*eval (ρ (p i-u)) (if y i then A else B):=by
  cases hy:y i<;>exact avk _ _ _
 simp_rw [he]
 rw[prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
  inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
 exact H.at2 h hD ha hb hm hd hn (fun i=>p i-u)
  (fun _ _ h=>hp (sub_left_inj.mp h)) y
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 3)}
 {n a k x s:ℕ}{w:Fin 3→ℕ}{r:aeQ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
theorem aeQ.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  alZ a x k (x+a)*s+(2*x+k)*s≤k*(65000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 have hh:=h.af7
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold aeQ.wt at hh
 unfold alZ
 rw[←hk] at hh
 have he:k*65000=65000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega
namespace afV
variable(h:afV φ b ι u M d n x)
def A:=back (af4 φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (af4 φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center(hu:d u=1):h.deriv (af4 φ u)=1:=by
 have he:h.deriv (af4 φ u)=af4 φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):ab0 h.deriv h.A=0∧ab0 h.deriv h.B=0:=
 let hf:=avm (h.center hu) h.left
 ⟨avl (h.center hu) h.left hf,avl (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 avn _ _ h.pair.ak2
theorem avo [Infinite E] (g : afV φ b ι u M d n r.x)
    (hr : r.Valid b.d) (hk : k = 1000000)
    (hf : ∀ i, ak0 ι u i ≠ 0) (hn : 2*r.x+k ≤ n) (hs : M.Small w s) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      ajh φ w (k*(65000*s)) (v * ∏ i,(if y i then g.A else g.B).coeff (l i)) := by
  have hd := g.lower
  have hx := g.upper
  have hk' : 0 < k := by omega
  have hm : 2*g.size+k ≤ n := by omega
  let e : (Fin (2*g.size+k) ⊕ Fin k) ≃ Col (g.size+b.d+k) (g.size-b.d+k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.anu ι u hf (φ:=φ) (ρ:=af4 φ) (G:=M.flow d)
    (fun _ => rfl) g.orbit.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  let H := Classical.choice (g.pair.common hh.coeff hh.ak6 hh.akF
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.ant (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := H.back hc hs.denom rfl (by omega) rfl hd hm u
    (inv_ne_zero (leadingCoeff_ne_zero.mpr g.pair.ak2))
  refine ⟨v,hv,fun y l => ?_⟩
  obtain ⟨p,hp,he'⟩ := he y l
  exact ⟨p,hp.mono (hr.block hk hd hx _),he'⟩
end afV
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 3)}
 {n a k x s:ℕ}{w:Fin 3→ℕ}{r:aeQ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
section
theorem awJ(ρ:E →+* F)(ι:K →+* E)(u:E)(P:Polynomial K):
  eval 0 ((translate ι u P).map ρ)=eval (ρ u) (P.map (ρ.comp ι)):=by
 rw[translate,map_taylor,taylor_eval,zero_add,Polynomial.map_map]
theorem av0(ρ:E →+* F)(u:E)(z:F)(P:Polynomial F):
  eval (ρ u) (back ρ u z P)=z*eval 0 P:=by
 rw[avk,sub_self,map_zero]
theorem avY(h:IsCoprime P Q)(ρ:E →+* F)(u:E)(hz:z≠0):
  IsCoprime (back ρ u z P) (back ρ u z Q):=by
 obtain⟨x,y,he⟩:=h.map (taylorAlgHom (-(ρ u))).toRingHom
 change x*taylor _ P+y*taylor _ Q=1 at he
 refine⟨C z⁻¹*x,C z⁻¹*y,?_⟩
 rw[back,back,mul_mul_mul_comm,mul_mul_mul_comm (C z⁻¹) y,
  ←map_mul,inv_mul_cancel₀ hz,map_one,one_mul,one_mul,he]
theorem avZ(ρ:E →+* F)(u:E)(hz:z≠0)(hp:P≠0):
  back ρ u z P≠0:=
 mul_ne_zero (C_ne_zero.mpr hz)
  ((map_ne_zero_iff (taylorAlgHom (-(ρ u))) (taylorEquiv (-(ρ u))).injective).mpr hp)
theorem awm(b:f.Basis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.akS χ A B)=z*eval v (b.akT χ A B)):
  eval v (b.akT χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,akH,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at hv hq
 have ha:eval v A=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.S.map χ)*hv-eval v (b.R.map χ)*hq
 have hb:eval v B=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.P.map χ)*hq-eval v (b.Q.map χ)*hv
 obtain⟨x,y,he⟩:=h
 have he':=congrArg (eval v) he
 rw[eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
 exact zero_ne_one he'
end
section
namespace afV
variable(h:afV φ b ι u M d n x)
def num:=b.akS ((af4 φ).comp ι) h.A h.B
def den:=b.akT ((af4 φ).comp ι) h.A h.B
theorem normalizer:h.pair.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.ak2)
theorem coprime:IsCoprime h.A h.B:=
 avY h.pair.gcd _ _ h.normalizer
theorem neA:h.A≠0:=avZ _ _ h.normalizer h.pair.ak2
theorem neB:h.B≠0:=avZ _ _ h.normalizer h.pair.auE
theorem value(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.num=φ (MvPolynomial.X M.value)*eval (af4 φ u) h.den:=by
 have hh:=b.anu ι u hf (φ:=φ)
  (ρ:=af4 φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[aeH.flow];exact h.agu) hn
 obtain⟨G,hG⟩:=h.pair.adO
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (af4 φ)))*eval 0 h.pair.A +
  (eval 0 ((translate ι u b.R).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (af4 φ)))*eval 0 h.pair.B=0 at hc
 simp only[awJ] at hc
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,A,B,av0]
 linear_combination h.pair.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.den≠0:=by
 apply awm _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((af4 φ).injective he)
theorem awb(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((af4 φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (af4 φ (ι a))=af4 φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  ab0 h.deriv h.num=0∧ab0 h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.akS,Duo.akT,map_add,Derivation.leibniz,ha,hb,
  atT _ (h.awb hc),smul_zero,zero_add]
end afV
end
section
structure avW(δ:Derivation ℤ F F) (v z:F) (P Q:Polynomial F):Prop where
 deriv:δ v=1
 left:ab0 δ P=0
 right:ab0 δ Q=0
 akE:eval v Q≠0
 value:eval v P=z*eval v Q
 num:P.natDegree≤242912
 den:Q.natDegree≤106531
namespace afV
variable(h:afV φ b ι u M d n x)
theorem awt:
  h.A.natDegree=h.pair.A.natDegree∧h.B.natDegree=h.pair.B.natDegree:=
 ⟨avj _ _ h.normalizer _,avj _ _ h.normalizer _⟩
theorem fit(hx:x≤2*f.gap):Fit (94408+2*f.gap) (178276+f.gap+2*f.gap) h.num h.den:=by
 let g:=b.lift ((af4 φ).comp ι)
 apply g.akj.combine g.akk h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.awt.1]
   have:=b.akD
   have:=h.pair.aj7
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.awt.2]
   have:=b.ali
   have:=h.pair.aj8
   have:=h.upper
   omega
theorem awu(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,ak0 ι u i≠0)(hn:0<n)(hx:x≤2*f.gap):
  avW h.deriv (af4 φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 have:=f.low
 have:=f.high
 have hh':=(h.fit hx).num
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,by omega,by omega⟩
end afV
end
section
variable{i j:ℕ}
def aww(P Q:Polynomial F):ℕ→ Polynomial F
 | 0=>P
 | i+1=>Q*derivative (aww P Q i)-C (i+1:F)*derivative Q*aww P Q i
theorem awc(h:ab0 δ P=0):
  ab0 δ (derivative P)=0:=by
 ext i
 have h':δ (P.coeff (i+1))=0:=by rw[←ab2,h,coeff_zero]
 rw[ab2,coeff_derivative,Derivation.leibniz,h']
 simp
theorem awd(hv:δ v=1)(h:ab0 δ P=0):
  δ (eval v P)=eval v (derivative P):=by
 have hh:=congrArg (fun q:Polynomial F=>q.coeff 0) (ave hv P)
 rw[ava,taylor_coeff_zero,Nat.cast_zero,zero_add,one_mul,
  taylor_coeff_one,h] at hh
 simpa using sub_eq_zero.mp (show δ (eval v P)-eval v (derivative P)=0 by simpa using hh)
theorem awy(hP:ab0 δ P=0)(hQ:ab0 δ Q=0)(i:ℕ):
  ab0 δ (aww P Q i)=0:=by
 induction i with
 | zero=>exact hP
 | succ i ih=>
  rw[aww,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
   hQ,awc ih,ih,awc hQ,ab1]
  simp
theorem awx(hp:P.natDegree≤242912)(hq:Q.natDegree≤106531)
  (i:ℕ):(aww P Q i).natDegree≤136659+(i+1)*106531:=by
 induction i with
 | zero=>exact hp.trans (by decide)
 | succ i ih=>
  rw[aww,Nat.succ_mul]
  apply(natDegree_sub_le ..).trans
  have hd:=natDegree_derivative_le (aww P Q i)
  have he:=natDegree_derivative_le Q
  apply max_le
  · exact(natDegree_mul_le ..).trans (by omega)
  · exact(natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
     (by omega))
theorem awA(h:avW δ v z P Q)(i:ℕ):
  eval v (aww P Q i)=(δ^[i] z)*(eval v Q)^(i+1):=by
 induction i with
 | zero=>rw[aww,pow_one,Function.iterate_zero_apply,h.value]
 | succ i ih=>
  have he:=congrArg δ ih
  rw[awd h.deriv (awy h.left h.right i),Derivation.leibniz,
   Derivation.leibniz_pow,awd h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
   smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
  rw[aww,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
  push_cast
  ring
end
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
section
def awn(H:Type)[Field H][Algebra (Polynomial F) H]
  (P Q:Polynomial F)(i:ℕ):=
 algebraMap (Polynomial F) H (aww P Q i)/algebraMap (Polynomial F) H Q^(i+1)
theorem awz(ρ:F →+* H)(P Q:Polynomial F)(i:ℕ):
  (aww P Q i).map ρ=aww (P.map ρ) (Q.map ρ) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  rw[aww,aww,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
   Polynomial.map_mul,map_C,map_add,map_one,map_natCast,←derivative_map,←derivative_map,ih]
theorem awg(P:Polynomial F):
  eval (κ Polynomial.X) (P.map (afd H))=κ P:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[Polynomial.map_add,eval_add,hp,hq,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_pow]
  rfl
theorem avW.awq(h:avW δ₀ v x P Q):κ Q≠0:=
 (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he=>
  h.akE (by rw[he,eval_zero])
theorem avW.awh(h:avW δ₀ v x P Q)(hd:afS F δ):
  avW δ (κ Polynomial.X) (κ P/κ Q) (P.map (afd H)) (Q.map (afd H)):=by
 refine⟨hd.var,atT _ hd.constant _,atT _ hd.constant _,
  ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
 · rw[awg]
   exact h.awq
 · rw[awg,awg,div_mul_cancel₀ _ h.awq]
theorem avW.awr(h:avW δ₀ v x P Q)(hd:afS F δ)(i:ℕ):
  awn H P Q i=δ^[i] (κ P/κ Q):=by
 have hh:=awA (h.awh hd) i
 rw[←awz,awg,awg] at hh
 exact(div_eq_iff (pow_ne_zero _ h.awq)).mpr hh
theorem avW.awH(h:avW δ₀ v x P Q)(i:ℕ):
  atG v (δ₀^[i] x) (awn H P Q i):=by
 refine⟨aww P Q i,Q^(i+1),?_,?_,?_⟩
 · rw[eval_pow]
   exact pow_ne_zero _ h.akE
 · rw[eval_pow]
   exact awA h i
 · rw[awn,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.awq)]
end
section
variable{l t:ℕ}
def avR(δ₀:Derivation ℤ F F)(v:F)(Q:Polynomial F)(n g:ℕ)
  (x:F)(a:H):=
 ∃R:Polynomial F,ab0 δ₀ R=0∧R.natDegree≤g+n*106531 ∧
  eval v R=x*(eval v Q)^n∧κ R=a*(κ Q)^n
namespace avR
theorem mono(h:avR δ₀ v Q n i x a)(hi:i≤j):
  avR δ₀ v Q n j x a:=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 exact⟨R,hR,by omega,hx,ha⟩
theorem one:avR δ₀ v Q 0 0 1 (1:H):=⟨1,by simp,by simp,by simp,by simp⟩
theorem zero:avR δ₀ v Q n i 0 (0:H):=⟨0,by simp,by simp,by simp,by simp⟩
theorem mul(h:avR δ₀ v Q n i x a)(g:avR δ₀ v Q m j y b):
  avR δ₀ v Q (n+m) (i+j) (x*y) (a*b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R*S,by rw[Derivation.leibniz,hR,hS,smul_zero,smul_zero,zero_add],
  (natDegree_mul_le ..).trans (by rw[add_mul];omega),?_,?_⟩
 · rw[eval_mul,hx,hy,pow_add,mul_mul_mul_comm]
 · rw[map_mul,ha,hb,pow_add,mul_mul_mul_comm]
theorem add(h:avR δ₀ v Q n i x a)(g:avR δ₀ v Q n i y b):
  avR δ₀ v Q n i (x+y) (a+b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R+S,by rw[map_add,hR,hS,zero_add],natDegree_add_le_of_degree_le hg hs,?_,?_⟩
 · rw[eval_add,hx,hy,add_mul]
 · rw[map_add,ha,hb,add_mul]
theorem pad(h:avR δ₀ v Q n i x a)(hn:n≤ m)
  (hQ:ab0 δ₀ Q=0)(hd:Q.natDegree≤106531):
  avR δ₀ v Q m i x a:=by
 have hu:avR δ₀ v Q 1 0 1 (1:H):=⟨Q,hQ,by omega,by simp,by simp⟩
 induction hn with
 | refl=>exact h
 | step _ ih=>simpa using ih.mul hu
theorem pow(h:avR δ₀ v Q n i x a)(l:ℕ):
  avR δ₀ v Q (l*n) (l*i) (x^l) (a^l):=by
 induction l with
 | zero=>rw[zero_mul,zero_mul,pow_zero,pow_zero];exact one
 | succ l ih=>rw[Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem prod{s:Finset σ}{X₀:σ→F}{X₁:σ→H}{r g:σ→ℕ}
  (h:∀i∈s,avR δ₀ v Q (r i) (g i) (X₀ i) (X₁ i)):
  avR δ₀ v Q (∑i∈s,r i) (∑i∈s,g i) (∏i∈s,X₀ i) (∏i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (one (δ₀:=δ₀) (v:=v) (Q:=Q) (H:=H))
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi,prod_insert hi,prod_insert hi]
  exact(h _ (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem sum{s:Finset σ}{X₀:σ→F}{X₁:σ→H}
  (h:∀i∈s,avR δ₀ v Q n j (X₀ i) (X₁ i)):
  avR δ₀ v Q n j (∑i∈s,X₀ i) (∑i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty,sum_empty];exact zero
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi]
  exact(h _ (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
end avR
end
end
section
open Polynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
variable{r:σ→ℕ}{N g:ℕ}
theorem avW.awj(h:avW δ₀ v x P Q)(i:ℕ):
  avR δ₀ v Q (i+1) 136659 (δ₀^[i] x) (awn H P Q i):=
 ⟨aww P Q i,awy h.left h.right _,awx h.num h.den _,
  awA h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.awq)).symm⟩
theorem avR.awe(h:avR δ₀ v Q N g x a)
  (hv:δ₀ v=1)(hq:Q≠0)(hn:∀i<g+N*106531,(i+1:F)≠0)
  (hx:x=0):a=0:=by
 obtain⟨R,hR,hd,he,ha⟩:=h
 rw[hx,zero_mul] at he
 rw[const_zero hv hR (fun i hi=>hn i (hi.trans_le hd)) he,map_zero] at ha
 exact(mul_eq_zero.mp ha.symm).resolve_right
  (pow_ne_zero _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hq))
theorem av9[Fintype σ]
  (hc:∀j,avR δ₀ v Q (r j+1) 136659
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))(a:σ →₀ ℕ):
  avR δ₀ v Q (a.degree+Finsupp.weight r a) (136659*a.degree)
   (φ (∏j,MvPolynomial.X j^a j)) (ψ (∏j,MvPolynomial.X j^a j)):=by
 rw[map_prod,map_prod]
 simp_rw [map_pow]
 have h:=avR.prod (s:=univ) (fun j _=>(hc j).pow (a j))
 have he:a.degree= ∑j,a j:=by
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp
 rw[Finsupp.weight_eq_sum,he]
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h
 rw[add_comm,mul_comm 136659]
 exact h
def Height(t g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 ∀a∈R.support,(R.coeff a).natDegree+t*a.degree≤g
def avX(r:σ→ℕ)(N g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 Height 136659 g R∧ ∀a∈R.support,a.degree+Finsupp.weight r a≤N
theorem awa[Fintype σ]{R:MvPolynomial σ (Polynomial k)}
  (hc:∀p:Polynomial k,avR δ₀ v Q 0 p.natDegree
   (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
  (hv:∀j,avR δ₀ v Q (r j+1) 136659
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
  (hQ:ab0 δ₀ Q=0)(hd:Q.natDegree≤106531)
  (h:avX r N g R):
  avR δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)):=by
 rw[MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
 refine avR.sum fun a ha=> ?_
 rw[MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
  map_mul,map_mul]
 have he:=(hc (R.coeff a)).mul (av9 hv a)
 rw[zero_add] at he
 exact(he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
def awo(E H:Type)[Field E][Field H][Algebra (Polynomial F) H][Algebra E H]
  (P Q:Polynomial F):MvPolynomial Coord E →ₐ[E] H:=
 MvPolynomial.aeval (fun i:Coord=>awn H P Q i)
structure avV(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:avW δ₀ (af4 φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,af4 φ (afd E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))
variable[Algebra E H][Algebra k F]
variable(h:avV k φ δ₀ P Q)(hf:atz k F E H)
theorem awp(P Q:Polynomial F)(i:Coord):
  awo E H P Q (MvPolynomial.X i)=awn H P Q i:=by
 rw[awo,MvPolynomial.aeval_X]
include h hf in
theorem avV.specialize:
  RingHom.ker (awo E H P Q).toRingHom≤RingHom.ker φ:=by
 refine auS (v:=af4 φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change atG _ _ (awo E H P Q (MvPolynomial.C a))
   rw[show awo E H P Q (MvPolynomial.C a)=algebraMap E H a from
    (awo E H P Q).commutes _]
   exact hf.auP (af4 φ) h.scale a
 · change atG _ _ (awo E H P Q (MvPolynomial.X i))
   rw[h.jets i,awp]
   exact h.old.awH i
include h hf in
theorem avV.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:avX Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*106531,(i+1:F)≠0):
  awo E H P Q (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.akE (by rw[hh,eval_zero])
 refine avR.awe (awa (φ:=φ)
  (ψ:=(awo E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),atT _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,auQ (af4 φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((awo E H P Q).commutes _).symm
 · intro j
   change avR _ _ _ _ _ _ (awo E H P Q (MvPolynomial.X j))
   rw[h.jets j,awp]
   exact h.old.awj _
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
section
theorem awI(d:Derivation ℤ E E)(R:MvPolynomial Coord E)
  (i:Coord)(hi:i<2):
  (agF d R).v i=(agF d R).D*MvPolynomial.X ⟨i.val+1,by omega⟩:=by
 simp only[agF,Implicit.agt,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
  dite_eq_left hi,mul_assoc]
theorem Orbit.lower(h:Orbit φ (agF d R) d δ₀):
  ∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0)):=by
 have he (i:Coord) (hi:i<2):
   φ (MvPolynomial.X ⟨i.val+1,by omega⟩)=δ₀ (φ (MvPolynomial.X i)):=by
  have hh:=h.coeff (MvPolynomial.X i)
  rw[aeH.differential,acE,awI _ _ i hi,map_mul] at hh
  exact mul_left_cancel₀ h.denom hh
 intro i
 fin_cases i
 · rfl
 · exact he 0 (by decide)
 · exact(he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
theorem awk(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (R:MvPolynomial Coord E):
  ψ (M.differential d R)-ψ M.D*δ (ψ R) =
   (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R):=by
 induction R using MvPolynomial.induction_on with
 | C c=>rw[aeH.differential,acD,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
 | add p q hp hq=>
  simp only[map_add]
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:ψ (M.differential d (MvPolynomial.X i))-ψ M.D*δ (ψ (MvPolynomial.X i)) =
    (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)):=by
   rw[aeH.differential,acE]
   by_cases he:i=2
   · subst i;rw[pderiv_X_self,map_one,mul_one]
   rw[pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
  simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul]
  linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp
theorem aws(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (hq:ψ R=0)(hp:ψ (pderiv 2 R)≠0)(hM:M.differential d R=0)
  (hD:ψ M.D≠0)(hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
 have hh:=awk hd hv R
 rw[hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
 have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
 have h (p:MvPolynomial Coord E):=awk hd hv p
 have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
  apply sub_eq_zero.mp
  rw[h,he,zero_mul]
 refine⟨ha,hD,mul_left_cancel₀ hD ?_⟩
 rw[←ha,hr,map_mul]
end
section
variable[Algebra k F][Algebra E H]
theorem avV.orbit(h:avV k φ δ₀ P Q)
  (hf:atz k F E H)(he:afS k d)(hd:afS F δ)
  (hR:awo E H P Q R=0)(hs:φ (pderiv 2 R)≠0):
  Orbit (awo E H P Q).toRingHom (agF d R) d δ:=by
 let g:=awo E H P Q
 have hp:g (pderiv 2 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (agF d R).D≠0:=by
  change g (pderiv 2 R*pderiv 2 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine aws ?_ ?_ hR hp (avK ..) hD (agH ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g ((agF d R).v i)=g (agF d R).D*δ (g (MvPolynomial.X i))
   rw[awI _ _ i hi,map_mul]
   congr 1
   unfold g
   rw[awp,awp,h.old.awr hd,h.old.awr hd]
   exact Function.iterate_succ_apply' _ _ _
theorem afV.old(h:afV φ b ι (ν Polynomial.X)
  (agF d R) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤2*f.gap):
  avV k φ h.deriv h.num h.den:=by
 refine⟨h.awu hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
 intro c
 have hd:h.deriv (af4 φ (afd E c)) =
   af4 φ (d (afd E c)):=h.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
end
end
end ie4
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
section
structure avT(δ:Derivation ℤ H H) (b:f.Basis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 aj7:A.natDegree≤y+b.d
 aj8:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:ab0 δ A=0
 right:ab0 δ B=0
theorem afV.awl(h:afV φ b ι u M d n s)
  (hd:afS F δ):
  avT δ b (h.A.map (afd H)) (h.B.map (afd H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (afd H)
 have ha:(h.A.map (afd H)).natDegree=h.pair.A.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.A).trans h.awt.1
 have hb:(h.B.map (afd H)).natDegree=h.pair.B.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.B).trans h.awt.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair.aj7,by rw[hb];exact h.pair.aj8,
  by rw[ha,hb];exact h.pair.full,
  atT _ hd.constant _,atT _ hd.constant _⟩
theorem avT.av8(h:avT δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,ak0 ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a)
  (hn:0<n)
  (he:eval (af4 ψ u) (b.akS ((af4 ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (af4 ψ u) (b.akT ((af4 ψ).comp ι) A B)):
  ∃p:avh ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B:=by
 let T:=taylorAlgHom (af4 ψ u)
 have hd:δ (af4 ψ u)=1:=by
  have h':δ (af4 ψ u)=af4 ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.aj7,
  by rw[hT];exact h.aj8,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:ab0 δ P=0):
   atE δ (n-1) (T P):=by
  apply atE.of_zero
  change ai3 δ (taylor _ P)=0
  rw[ave hd,hP,map_zero]
 have hh:=((r.avu hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.avu hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (af4 ψ) (af4 ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.anu ι u hf (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[aeH.flow];exact hm) hn
 have hc':=hh.at9
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (af4 ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (af4 ψ)) =
   eval (af4 ψ u) (b.P.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (af4 ψ)) =
   eval (af4 ψ u) (b.Q.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (af4 ψ)) =
   eval (af4 ψ u) (b.R.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (af4 ψ)) =
   eval (af4 ψ u) (b.S.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.S
 simp only[ht,aeH.flow,hP,hQ,hR,hS]
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
section
structure avS(ψ:MvPolynomial Coord E →+* H) (b:f.Basis)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 agu:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a
 ae6:∀i,ak0 ι u i≠0
 pair:∃p:avh ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B
theorem avS.block [Infinite E] (g : avS ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      ajh ψ W (l*(65000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.aj8
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.ak6 hh.akF
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.ant (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
section
theorem Primitive.singular{V W:Polynomial H}(p:Primitive V W t y n)
  (hy:y<s)(hn:2*s≤n):
  (square V W (s+t) (s-t)).det=0:=by
 have hb:=p.aj8
 let v:=Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
 have ha:akC v=p.A:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (p.aj7.trans_lt (Nat.add_lt_add_right hy _))
 have hh:alh v=p.B:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega:p.B.natDegree<s-t)
 refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
 · intro hv
   rw[hv] at ha
   exact p.ak2 (by simpa[akC] using ha.symm)
 rw[awK,ha,hh]
 exact dvd_trans (pow_dvd_pow _ (by omega)) p.adO
theorem avS.singular (g : avS ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.aj8
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  exact (hh.ak6.alG (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
section
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem av1(θ:MvPolynomial Coord E →ₐ[E] H):
  af4 θ.toRingHom=algebraMap E H:=RingHom.ext fun x=>θ.commutes x
theorem atz.const_map(h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀):
  (algebraMap E H).comp ι=(afd H).comp ((af4 φ).comp ι):=by
 subst ι
 ext a
 change algebraMap E H (ν (C (κ₀ a)))=afd H (af4 φ (afd E (κ₀ a)))
 rw[hc,h,map_C];rfl
theorem atz.mix(h:atz k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(afd H).comp (ρ.comp ι))
  (R S:Polynomial K)(A B:Polynomial F):
  eval (algebraMap E H (ν Polynomial.X))
   (R.map ((algebraMap E H).comp ι)*A.map (afd H) +
    S.map ((algebraMap E H).comp ι)*B.map (afd H)) =
   κ (R.map (ρ.comp ι)*A+S.map (ρ.comp ι)*B):=by
 rw[h,map_X,hi]
 conv_rhs=>rw[←awg]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]
theorem afV.awi
  (g:afV φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akS ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akT ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))):=by
 rw[av1,Duo.akS,Duo.akT,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem afV.awf
  (g:afV φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (he:afS k d)(hd:afS F δ)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  avS θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠af4 θ.toRingHom a:=by
  intro hh
  apply g.agu a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.awl hd).av8 hor hι he.var hchar hf hm hn
  (g.awi h hc hi hQ hθ)⟩
end
end
end
section
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace atz
variable(h:atz E F L H)
section
include h in
theorem scalar(a:E):afd H (algebraMap E F a)=λ₀ (ν (C a)):=by
 rw[h,map_C]
 rfl
include h in
theorem span(s:Set F):
  aba L H (Submodule.span E s)=Submodule.span L (afd H '' s):=by
 apply le_antisymm
 · rw[aba,Submodule.span_le]
   rintro _ ⟨x,hx,rfl⟩
   change x∈Submodule.span E s at hx
   change afd H x∈Submodule.span L (afd H '' s)
   induction hx using Submodule.span_induction with
   | mem y hy=>exact Submodule.subset_span ⟨y,hy,rfl⟩
   | zero=>rw[map_zero];exact zero_mem _
   | add _ _ _ _ hu hv=>rw[map_add];exact add_mem hu hv
   | smul r y _ hy=>
    rw[Algebra.smul_def,map_mul,h.scalar,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ hy
 · exact Submodule.span_mono (Set.image_mono (Submodule.subset_span (R:=E)))
include h in
theorem power(s:Set F)(n:ℕ):
  aba L H ((Submodule.span E s)^n)=(Submodule.span L (afd H '' s))^n:=by
 rw[Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]
theorem basis[FiniteDimensional E V]:
  ∃v:Fin (finrank E V)→F,LinearIndependent E v ∧
   Submodule.span E (Set.range v)=V:=by
 let b:=Module.finBasis E V
 refine⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
 rw[Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
include h in
theorem rank[FiniteDimensional E V]:
  finrank L (aba L H V)=finrank E V:=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 conv_lhs=>rw[←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]
include h in
theorem finite[FiniteDimensional E V]:FiniteDimensional L (aba L H V):=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 rw[←he,h.span]
 exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)
end
section
include h in
theorem clear[Finite I][FiniteDimensional E V]{v:I→H}
  (hv:∀i,v i∈aba L H V):
  ∃d:L,d≠0∧ ∃p:I→ Polynomial F,
   (∀i l,(p i).coeff l∈V)∧(∀i,κ (p i)=λ₀ d*v i):=by
 obtain⟨w,hw,he⟩:=basis (V:=V)
 have h' (i:I):=(Submodule.mem_span_range_iff_exists_fun L).mp
  (show v i∈Submodule.span L (Set.range (afd H ∘ w)) by
   rw[Set.range_comp,←h.span,he];exact hv i)
 choose c hc using h'
 obtain⟨d,hd,p,hp⟩:=atR (E:=E) (Function.uncurry c)
 refine⟨ν d,hd,fun i=> ∑j,(p (i,j)).map (algebraMap E F)*C (w j),
  fun i l=> ?_,fun i=> ?_⟩
 · rw[finsetSum_coeff]
   refine V.sum_mem fun j _=> ?_
   rw[coeff_mul_C,coeff_map,←Algebra.smul_def]
   exact V.smul_mem _ (by rw[←he];exact Submodule.subset_span ⟨_,rfl⟩)
 · rw[map_sum,←hc i,mul_sum]
   refine sum_congr rfl fun j _=> ?_
   rw[map_mul,←h,hp,map_mul,mul_assoc,Algebra.smul_def]
   rfl
include h in
theorem awv{p:Polynomial F}(hp:∀i,p.coeff i∈V):
  κ p∈aba L H V:=by
 have hX:κ Polynomial.X=λ₀ (ν Polynomial.X):=by rw[h,map_X]
 rw[p.as_sum_range,map_sum]
 apply Submodule.sum_mem
 intro i hi
 rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)
end
section
variable{A B:Polynomial F}{u:H}
theorem awL(E:Type)[Field E][Algebra E F]
  (A B:Polynomial F)(n:ℕ):FiniteDimensional E ↥((avd E A B)^n:Submodule E F):=by
 rw[avd,Submodule.span_pow]
 refine FiniteDimensional.span_of_finite E ?_
 induction n with
 | zero=>rw[pow_zero];exact Set.finite_singleton _
 | succ n ih=>rw[pow_succ];exact ih.mul (aud A B)
include h in
theorem leading(h1:1∈avd E A B)(hab:IsCoprime A B)(hb:B≠0)
  (hu:κ B*u=κ A):
  ∃l:ℕ, ∀n≥l, ∀m:ℕ, ∀v:ℕ→H,
   (∀i≤ m,v i∈aba L H ((avd E A B)^(n+1))) →
   (∑i∈range (m+1),v i*u^i)=0 →
   ∃z∈aba L H ((avd E A B)^n),v m=κ B*z:=by
 obtain⟨l,hl⟩:=aub h1
 refine⟨l,fun n hn m v hv he=> ?_⟩
 letI:=awL E A B (n+1)
 obtain⟨d,hd,p,hp,hp'⟩:=h.clear (v:=fun i:Fin (m+1)=>v i)
  (fun i=>hv i (Nat.lt_succ_iff.mp i.isLt))
 let P:=ofFn (m+1) p
 have hm:P.natDegree< m+1:=ofFn_natDegree_lt (by omega) _
 have hv':P.eval₂ κ u=0:=by
  rw[eval₂_eq_sum_range' _ hm]
  have hs:=congrArg (fun x=>λ₀ d*x) he
  simp only[mul_sum,mul_zero] at hs
  refine Eq.trans (sum_congr rfl fun i hi=> ?_) hs
  rw[show P.coeff i=p ⟨i,mem_range.mp hi⟩ from ofFn_coeff_eq_val_of_lt p _,
   hp',mul_assoc]
 have hc (i j:ℕ):(P.coeff i).coeff j∈(avd E A B)^(n+1):=by
  by_cases hi:i< m+1
  · rw[show P.coeff i=p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
    exact hp _ _
  rw[coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
  exact zero_mem _
 obtain⟨Q,hQ⟩:=auw hab hb hu hv'
 rw[hQ] at hc hm
 obtain⟨R,hR,hr⟩:=auy hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
 rw[←hQ,show P.coeff m=p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
 have hs:κ (p ⟨m,Nat.lt_succ_self m⟩)=λ₀ d*v m:=hp' _
 rw[hr,map_mul] at hs
 refine⟨d⁻¹•κ R,Submodule.smul_mem _ _ (h.awv hR),?_⟩
 rw[Algebra.smul_def,map_inv₀,mul_left_comm,hs,
  inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]
end
end atz
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
def av2(x:F)(V:Submodule E F):Submodule E F:=
 V.map (LinearMap.mul E F x)
theorem av4:y∈av2 x V↔ ∃z∈V,x*z=y:=Iff.rfl
theorem av6(x:F)(hy:y∈V):x*y∈av2 x V:=av4.mpr ⟨y,hy,rfl⟩
instance av3 [FiniteDimensional E V]:FiniteDimensional E (av2 x V):=by
 unfold av2
 infer_instance
theorem av7(hx:x≠0)(V:Submodule E F):
  finrank E (av2 x V)=finrank E V:=by
 exact(Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem av5[FiniteDimensional E V](x:F):
  finrank E (av2 x V)≤finrank E V:=by
 by_cases hx:x=0
 · have hb:av2 x V= ⊥ := by simp[av2,hx]
   rw[hb,finrank_bot]
   exact Nat.zero_le _
 exact le_of_eq (av7 hx V)
def awB(u:F)(V:Submodule E F):ℕ→ Submodule E F
 | 0=> ⊥
 | n+1=>awB u V n⊔av2 (u^n) V
instance awD [FiniteDimensional E V]:FiniteDimensional E (awB u V n):=by
 induction n with
 | zero=>rw[awB];infer_instance
 | succ n ih=>rw[awB];infer_instance
theorem awE(u:F)(V:Submodule E F):Monotone (awB u V):=
 monotone_nat_of_le_succ fun i=>by rw[awB];exact le_sup_left
theorem awG(hy:y∈V)(hi:i<n):u^i*y∈awB u V n:=
 awE u V hi (show u^i*y∈awB u V (i+1) by
  rw[awB];exact Submodule.mem_sup_right (av6 _ hy))
theorem awC(u:F)(hy:y∈V)(hn:0<n):y∈awB u V n:=by
 simpa using awG (u:=u) hy hn
theorem awF(hx:x∈awB u V n):
  ∃v:ℕ→F,(∀i,v i∈V)∧ ∑i∈range n,v i*u^i=x:=by
 induction n generalizing x with
 | zero=>
  rw[awB,Submodule.mem_bot] at hx
  exact⟨fun _=>0,fun _=>zero_mem _,by simp[hx]⟩
 | succ n ih=>
  rw[awB] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
  obtain⟨c,hc,rfl⟩:=av4.mp hb
  obtain⟨v,hv,he⟩:=ih ha
  refine⟨fun i=>if i=n then c else v i,fun i=>by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
  dsimp only
  rw[sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
  congr 1
  exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne]
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Polynomial Finset Module
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
section
variable{b:F}
def avU(u b:F)(V W:Submodule E F):=
 ∀m:ℕ, ∀v:ℕ→F,(∀i≤ m,v i∈V) →
  (∑i∈range (m+1),v i*u^i)=0→ ∃z∈W,v m=b*z
theorem avU.inter(h:avU u b V W)(n:ℕ):
  awB u V n⊓av2 (u^n) V≤av2 (u^n*b) W:=by
 intro x hx
 obtain⟨v,hv,he⟩:=awF hx.1
 obtain⟨y,hy,rfl⟩:=av4.mp hx.2
 have hzero:(∑i∈range (n+1),(if i=n then y else -v i)*u^i)=0:=by
  rw[sum_range_succ,ite_eq_left rfl,mul_comm y]
  have hh:(∑i∈range n,(if i=n then y else -v i)*u^i) =
    -∑i∈range n,v i*u^i:=by
   rw[←sum_neg_distrib]
   exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne,neg_mul]
  rw[hh,he,neg_add_cancel]
 obtain⟨z,hz,hz'⟩:=h n (fun i=>if i=n then y else -v i) (fun i _=>by split_ifs;exact hy;exact neg_mem (hv _)) hzero
 rw[ite_eq_left rfl] at hz'
 exact av4.mpr ⟨z,hz,by rw[hz',mul_assoc]⟩
theorem avU.rank[FiniteDimensional E V][FiniteDimensional E W]
  (h:avU u b V W)(hu:u≠0)(n:ℕ):
  n*finrank E V≤finrank E (awB u V n)+n*finrank E W:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have hr:=Submodule.finrank_sup_add_finrank_inf_eq (awB u V n) (av2 (u^n) V)
  have hi:=(Submodule.finrank_mono (h.inter n)).trans (av5 _)
  rw[av7 (pow_ne_zero _ hu)] at hr
  rw[awB,Nat.succ_mul,Nat.succ_mul]
  omega
end
section
theorem axE(h:∀i<n, ∀x∈V,u^i*x∈W):
  awB u V n≤W:=by
 induction n with
 | zero=>rw[awB];exact bot_le
 | succ n ih=>
  rw[awB]
  refine sup_le (ih (fun i hi=>h i (by omega))) ?_
  intro a ha
  obtain⟨x,hx,rfl⟩:=av4.mp ha
  exact h n (by omega) x hx
theorem axz(u:F)(V:Submodule E F)(m n:ℕ):
  awB u V (m+n)≤awB u V m⊔av2 (u^m) (awB u V n):=by
 apply axE
 intro i hi z hz
 by_cases h:i< m
 · exact Submodule.mem_sup_left (awG hz h)
 rw[←Nat.add_sub_of_le (not_lt.mp h),pow_add,mul_assoc]
 exact Submodule.mem_sup_right (av6 _ (awG hz (by omega)))
theorem axC(u:F)(V:Submodule E F)
  [FiniteDimensional E V](m n:ℕ):
  finrank E (awB u V (m+n))≤finrank E (awB u V m)+finrank E (awB u V n):=by
 have h:=Submodule.finrank_mono (axz u V m n)
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (awB u V m)
  (av2 (u^m) (awB u V n))
 have hi:=av5 (V:=awB u V n) (u^m)
 omega
theorem axF(u:F)(V:Submodule E F)[FiniteDimensional E V](m n:ℕ):
  finrank E (awB u V (m*n))≤ m*finrank E (awB u V n):=by
 induction m with
 | zero=>rw[zero_mul,awB,finrank_bot,zero_mul]
 | succ m ih=>
  rw[Nat.succ_mul,Nat.succ_mul]
  exact(axC u V _ _).trans (Nat.add_le_add_right ih _)
theorem axG(hx:x∈awB u V n):u*x∈awB u V (n+1):=by
 obtain⟨v,hv,rfl⟩:=awF hx
 rw[mul_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 rw[mul_comm (v i),←mul_assoc,←pow_succ']
 exact awG (hv _) (Nat.succ_lt_succ (mem_range.mp hi))
def Aff(E:Type)[Field E][Algebra E F](u a:F):=
 ∃c d:E,a=algebraMap E F c+algebraMap E F d*u
theorem Aff.step{a:F}(h:Aff E u a)(hx:x∈awB u V n):
  a*x∈awB u V (n+1):=by
 obtain⟨c,d,rfl⟩:=h
 rw[add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
 exact add_mem (Submodule.smul_mem _ _ (awE u V (Nat.le_succ _) hx))
  (Submodule.smul_mem _ _ (axG hx))
theorem Aff.axs{a:F}(h:Aff E u a)(hx:x∈awB u V n)(m:ℕ):
  a^m*x∈awB u V (n+m):=by
 induction m with
 | zero=>simpa using hx
 | succ m ih=>
  rw[pow_succ',mul_assoc]
  exact h.step ih
end
section
variable{a b z:F}{D:Submodule E F}
theorem axA(h:Aff E y a)(h':Aff E y b)(hu:b*u=a)
  (hv:∀w∈V,z*w∈awB y W m)(n:ℕ):
  av2 (b^n*z) (awB u V n)≤awB y W (m+n):=by
 let P:=(awB y W (m+n)).comap (LinearMap.mul E F (b^n*z))
 suffices hle:awB u V n≤P from Submodule.map_le_iff_le_comap.mpr hle
 apply axE
 intro i hi w hw
 change b^n*z*(u^i*w)∈awB y W (m+n)
 have h1:=h'.axs (h.axs (hv w hw) i) (n-i)
 rw[show m+i+(n-i)=m+n by omega,←hu,mul_pow] at h1
 rw[show b^n*z*(u^i*w)=b^(n-i)*(b^i*u^i*(z*w)) by
  rw[←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
  ring]
 exact h1
theorem axf{d a b c:ℕ}(h:(c+1)*a≤c+(c+1)*b+(c+1)*d):
  a≤b+d:=by
 by_contra! ha
 have hi:=Nat.mul_le_mul_left (c+1) ha
 rw[Nat.mul_succ,mul_add] at hi
 omega
theorem avU.compare[FiniteDimensional E V][FiniteDimensional E W]
  [FiniteDimensional E D]{g:F}(hp:avU u g V D)(hu:u≠0)
  (h:Aff E y a)(h':Aff E y b)(hbu:b*u=a)(hb:b≠0)
  (hz:z≠0)(hv:∀w∈V,z*w∈awB y W m)(q:ℕ):
  q*finrank E V≤finrank E (awB y W q)+q*finrank E D:=by
 let c:=finrank E (awB y W m)
 let n:=(c+1)*q
 have hl:=hp.rank hu n
 have hi:=Submodule.finrank_mono (axA h h' hbu hv n)
 rw[av7 (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
 have hh:=(axC y W m n).trans (Nat.add_le_add_left (axF y W (c+1) q) c)
 apply axf (c:=c)
 rw[←mul_assoc,←mul_assoc (c+1) q]
 exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)
end
end
section
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace atz
variable(h:atz E F L H)
variable{A B:Polynomial F}{u a b y:H}
include h in
theorem compare(h1:1∈avd E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L y a)(h₂:Aff L y b)(he:b*u=a)(hb':b≠0):
  ∃l:ℕ, ∀n≥l, ∀W:Submodule L H,[FiniteDimensional L W] →
   ∀(m q:ℕ) (z:H),z≠0 →
   (∀w∈(Submodule.span L (afd H '' entries A B))^(n+1),z*w∈awB y W m) →
   q*finrank E ↥((avd E A B)^(n+1):Submodule E F)≤finrank L (awB y W q) +
   q*finrank E ↥((avd E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.leading h1 hab hb hu
 refine⟨l,?_⟩
 intro n hn W _ m q z hz hv
 have hu':u≠0:=by
  intro h'
  rw[h',mul_zero] at hu
  exact(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
 letI:=awL E A B n
 letI:=awL E A B (n+1)
 letI:=h.finite (V:=((avd E A B)^n:Submodule E F))
 letI:=h.finite (V:=((avd E A B)^(n+1):Submodule E F))
 have hp:avU u (κ B) (aba L H ((avd E A B)^(n+1)))
   (aba L H ((avd E A B)^n)):=hl n hn
 rw[←h.power] at hv
 have hh:=hp.compare hu' h₁ h₂ he hb' hz hv q
 rw[h.rank,h.rank] at hh
 exact hh
end atz
end
end
section
open Finset Module abk.Geometry MvPolynomial
open scoped Classical Pointwise
variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}
section
theorem acP{b:ℕ}{σ:Type}{H:MvPolynomial σ E}
  (h:abo (fun _=>1) b H):H.totalDegree≤b:=by
 apply Finset.sup_le
 intro a ha
 change Finsupp.degree a≤_
 rw[Finsupp.degree_eq_weight_one]
 exact h a ha
def aw6(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ)(m:ℕ):Submodule E F where
 carrier:={x | ajh φ.toRingHom w m x}
 zero_mem':=ajh.zero
 add_mem':=by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact⟨_,hp.add hq,map_add _ _ _⟩
 smul_mem':=by
  rintro c _ ⟨p,hp,rfl⟩
  exact⟨MvPolynomial.C c*p,hp.alo c,by
   rw[map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩
theorem aw7:x∈aw6 φ w n↔ajh φ.toRingHom w n x:=Iff.rfl
theorem aw9(hx:x∈aw6 φ w m)(hy:y∈aw6 φ w n):
  x*y∈aw6 φ w (m+n):=by
 obtain⟨p,hp,rfl⟩:=hx
 obtain⟨q,hq,rfl⟩:=hy
 exact⟨_,hp.mul hq,map_mul _ _ _⟩
theorem aw8(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ):
  Monotone (aw6 φ w):=by
 rintro m n h _ ⟨p,hp,rfl⟩
 exact⟨p,hp.mono h,rfl⟩
def axh(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F:=
 (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h=>h)).toLinearMap.domRestrict _
theorem axj(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  aw6 φ (fun _=>1) m=LinearMap.range (axh φ m):=by
 ext x
 constructor
 · rintro ⟨p,hp,rfl⟩
   exact⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (acP hp)⟩,rfl⟩
 · rintro ⟨⟨v,hv⟩,rfl⟩
   obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hv
   exact⟨p,abo.acJ hp,rfl⟩
instance axi [Finite σ]:
  FiniteDimensional E (aw6 φ (fun _=>1) m):=by
 rw[axj]
 infer_instance
theorem axk[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  finrank E (aw6 φ (fun _=>1) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) m:=by
 rw[axj]
 exact LinearMap.finrank_range_le _
end
section
theorem axw{s:Set F}(hx:x∈s^k):
  ∃y:Fin k→F,(∀i,y i∈s)∧ ∏i,y i=x:=by
 induction k generalizing x with
 | zero=>
  rw[pow_zero] at hx
  exact⟨fun _=>1,fun i=>Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
 | succ k ih=>
  rw[pow_succ'] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=hx
  obtain⟨v,hv,rfl⟩:=ih hb
  refine⟨Fin.cons a v,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero=>simpa using ha
    | succ i=>simpa using hv i
  · rw[Fin.prod_univ_succ]
    simp
theorem awU{s:Set F}{z:F}
  (h:∀y:Fin k→F,(∀i,y i∈s)→z * ∏i,y i∈aw6 φ w q):
  ∀x∈(Submodule.span E s)^k,z*x∈aw6 φ w q:=by
 rw[Submodule.span_pow]
 intro x hx
 induction hx using Submodule.span_induction with
 | mem x hx=>
  obtain⟨v,hv,rfl⟩:=axw hx
  exact h _ hv
 | zero=>rw[mul_zero];exact zero_mem _
 | add _ _ _ _ ha hb=>rw[mul_add];exact add_mem ha hb
 | smul c _ _ ha=>
  rw[mul_smul_comm]
  exact Submodule.smul_mem _ _ ha
theorem awS{V:Submodule E F}{z:F}
  (h:∀x∈V,z*x∈aw6 φ w q)(n:ℕ):
  ∀x∈V^n,z^n*x∈aw6 φ w (n*q):=by
 induction n with
 | zero=>
  intro x hx
  rw[pow_zero,one_mul,zero_mul]
  rw[pow_zero] at hx
  obtain⟨c,rfl⟩:=Submodule.mem_one.mp hx
  exact⟨_,abo.const c,φ.commutes c⟩
 | succ n ih=>
  intro x hx
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on
   (C:=fun x=>z^(n+1)*x∈aw6 φ w ((n+1)*q)) hx ?_ ?_
  · intro a ha b hb
    rw[Nat.succ_mul,pow_succ,mul_mul_mul_comm]
    exact aw9 (ih _ ha) (h _ hb)
  · intro a b ha hb;rw[mul_add];exact add_mem ha hb
theorem awT{V:Submodule E F}{z:F}(h1:1∈V)(hk:0<k)
  (h:∀x∈V^k,z*x∈aw6 φ w (k*q))(hz:z≠0)(n:ℕ):
  ∃v:F,v≠0∧ ∀x∈V^n,v*x∈aw6 φ w ((n+k)*q):=by
 let j:=n/k+1
 have hlo:n≤k*j:=by
  have h':=Nat.mod_add_div n k
  have hm:=Nat.mod_lt n hk
  rw[show j=n/k+1 from rfl,Nat.mul_succ]
  omega
 have hhi:j*k≤n+k:=by
  unfold j
  rw[Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
 refine⟨z^j,pow_ne_zero _ hz,fun x hx=> ?_⟩
 have hb:=awS h j
 rw[←pow_mul,←mul_assoc] at hb
 exact aw8 _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (auI h1 hlo hx))
end
section
theorem axy[Fintype σ](hw:∀j,j≠i→1≤w j)(a:σ →₀ ℕ):
  (a.erase i).degree≤Finsupp.weight w a:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 refine sum_le_sum fun j _=> ?_
 by_cases h:j=i
 · simp[h]
 rw[Finsupp.erase_ne h]
 exact Nat.mul_le_mul_left _ (hw _ h)
theorem axH[Fintype σ](hw:∀j,j≠i→1≤w j)
  (a:σ →₀ ℕ)(c:E)(ha:Finsupp.weight w a≤q)(hi:a i< m):
  φ (monomial a c)∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
 have h:φ (monomial (a.erase i) c)∈aw6 φ (fun _=>1) q:=by
  exact⟨_,abo.acJ ((totalDegree_monomial_le _ _).trans
   ((axy hw a).trans ha)),rfl⟩
 have hs:=awG (u:=φ (MvPolynomial.X i)) h hi
 rwa[←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
  Finsupp.single_add_erase] at hs
theorem axI[Fintype σ](hw:∀j,j≠i→1≤w j)
  (hx:x∈aw6 φ w q):
  ∃m,x∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
 obtain⟨p,hp,rfl⟩:=hx
 refine⟨(p.support.sup (fun a=>a i))+1,?_⟩
 change φ p∈_
 conv_rhs=>rw[as_sum p,map_sum]
 refine Submodule.sum_mem _ fun a ha=>axH hw a _ (hp a ha) ?_
 exact Nat.lt_succ_of_le (le_sup (f:=fun a=>a i) ha)
theorem axD{V W:Submodule E F} [FiniteDimensional E V]{u:F}
  (h:∀y∈V, ∃m,y∈awB u W m):
  ∃m,V≤awB u W m:=by
 obtain⟨v,hv,he⟩:=atz.basis (V:=V)
 choose m hm using fun j=>h (v j) (by rw[←he];exact Submodule.subset_span ⟨j,rfl⟩)
 refine⟨univ.sup m,?_⟩
 conv_lhs=>rw[←he]
 rw[Submodule.span_le]
 rintro _ ⟨j,rfl⟩
 exact awE _ _ (le_sup (f:=m) (mem_univ j)) (hm j)
theorem axJ[Fintype σ](hw:∀j,j≠i→1≤w j)
  {V:Submodule E F} [FiniteDimensional E V]
  (h:∀y∈V,x*y∈aw6 φ w q):
  ∃m, ∀y∈V,x*y∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
 have hc (z:F) (hz:z∈av2 x V):
   ∃m,z∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
  obtain⟨y,hy,rfl⟩:=av4.mp hz
  exact axI hw (h _ hy)
 obtain⟨m,hm⟩:=axD hc
 exact⟨m,fun _ hy=>hm (av6 _ hy)⟩
theorem axl[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(i:σ)(q m:ℕ):
  finrank E (awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q):=by
 refine(Submodule.finrank_mono ?_).trans (axk φ _)
 refine axE fun j hj x hx=> ?_
 have hx':φ (MvPolynomial.X i)^j∈aw6 φ (fun _=>1) j:=by
  rw[←map_pow]
  exact⟨_,((abo.var _).pow j).mono (by simp),rfl⟩
 exact aw8 _ _ (Nat.add_le_add_right hj.le _) (aw9 hx' hx)
end
end
section
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace atz
variable(h:atz E F L H)
variable{A B:Polynomial F}{u a b:H}
 {σ:Type} [Fintype σ]{i:σ}{w:σ→ℕ}
 {φ:MvPolynomial σ L →ₐ[L] H}{k D:ℕ}
include h in
theorem upper(h1:1∈avd E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L (φ (MvPolynomial.X i)) a)(h₂:Aff L (φ (MvPolynomial.X i)) b)
  (he:b*u=a)(hb':b≠0)
  (hw:∀j,j≠i→1≤w j)(hk:0<k)
  (hblock:∃z:H,z≠0∧ ∀(y:Fin k→Bool)(l:Fin k→ℕ),
   ajh φ.toRingHom w (k*D)
    (z * ∏i,(if y i then A.map (afd H) else B.map (afd H)).coeff (l i))):
  ∃l:ℕ, ∀n≥l,
   let q:=(n+1+k)*D
   q*finrank E ↥((avd E A B)^(n+1):Submodule E F) ≤
   MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
   q*finrank E ↥((avd E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.compare h1 hab ha hb hu h₁ h₂ he hb'
 let V:=Submodule.span L (afd H '' entries A B)
 have heV:V=aba L H (avd E A B):=(h.span _).symm
 have h1':1∈V:=by
  rw[heV]
  exact Submodule.subset_span ⟨1,h1,map_one _⟩
 obtain⟨z,hz,hz'⟩:=hblock
 have hh:∀x∈V^k,z*x∈aw6 φ w (k*D):=by
  apply awU
  intro y hy
  have hi (i:Fin k):∃t:Bool, ∃j:ℕ,
    y i=(if t then A.map (afd H) else B.map (afd H)).coeff j:=by
   obtain⟨x,hx,he⟩:=hy i
   rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
   · exact⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
   · exact⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
  choose t j hej using hi
  simp_rw [hej]
  exact hz' t j
 refine⟨l,fun n hn=> ?_⟩
 let q:=(n+1+k)*D
 have hfin:=awL E A B (n+1)
 have hfin':FiniteDimensional L ↥(V^(n+1):Submodule L H):=by
  unfold V
  rw[←h.power]
  exact h.finite (V:=((avd E A B)^(n+1):Submodule E F))
 obtain⟨r,hr,hr'⟩:=awT h1' hk hh hz (n+1)
 obtain⟨m,hm⟩:=axJ hw hr'
 exact(hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (axl _ _ _ _) _)
end atz
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial Filter abk.Geometry
open scoped Classical
variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}
variable{k D:ℕ}{b e:ℚ}
theorem awW(d k:ℕ)(b:ℚ):
  ∃P:ℚ[X],P.natDegree≤d∧P.coeff d≤b ∧
   ∀n:ℕ,P.eval (n:ℚ)=b*((n:ℚ)+(k:ℚ))^d:=by
 let P:=taylor (k:ℚ) (monomial d b)
 refine⟨P,?_,?_,fun n=> ?_⟩
 · unfold P
   rw[natDegree_taylor,natDegree_monomial]
   split<;>omega
 · by_cases hb:b=0
   · simp[P,hb]
   have he:=coeff_taylor_natDegree (k:ℚ) (monomial d b)
   rw[natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
   exact he.le
 · unfold P
   rw[taylor_eval,eval_monomial]
theorem awV(hD:0<D)
  (h:∃l:ℕ,∀n≥l,let m:=(n+1+k)*D
    m*V (n+1)≤F (m+m)+m*V n)
  (hf:Cap F (d+1) c)(he:c<e)
  (hb:e*2^(d+1)*(D:ℚ)^d≤((d+1:ℕ):ℚ)*b):
  Cap V (d+1) b:=by
 let U:=fun n=>V n-V (n-1)
 refine ie4.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
  (fun n=>by unfold U;rw[Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
 obtain⟨P,hP,hP',hp⟩:=awW d k (e*2^(d+1)*(D:ℚ)^d)
 refine⟨P,hP,hP',?_⟩
 obtain⟨l,hl⟩:=h
 obtain⟨a,ha⟩:=eventually_atTop.mp (hf.strict he)
 filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
 let m:=(n+k)*D
 have hm:n≤ m:=(show n≤n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
 have hm':0< m:=by omega
 have hc:m*U n≤F (m+m):=by
  have hh:=hl (n-1) (by omega)
  rw[Nat.sub_add_cancel (by omega:1≤n)] at hh
  change m*V n≤F (m+m)+m*V (n-1) at hh
  rw[show U n=V n-V (n-1) from rfl,Nat.mul_sub]
  omega
 rw[hp]
 apply le_of_mul_le_mul_left _ (show(0:ℚ)< m from by positivity)
 apply le_trans (show(m:ℚ)*U n≤F (m+m) from by exact_mod_cast hc)
 refine(ha _ (by omega:a≤ m+m)).le.trans (le_of_eq ?_)
 unfold m
 push_cast
 rw[show(n+k:ℚ)*D+(n+k)*D=2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
 ring
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
section
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
section
local notation "β₀" => algebraMap E H
theorem atz.axb(h:atz k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(afd H).comp (ρ.comp ι))
  (R:Polynomial K):
  κ (R.map (ρ.comp ι))=β₀ (eval 0 (translate ι (ν Polynomial.X) R)):=by
 have he:=awJ β₀ ι (ν Polynomial.X) R
 rw[h,map_X,hi,←Polynomial.map_map,awg] at he
 rw[←he]
 simpa only[map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0
theorem awO(p q r t:E)(a b z:H)
  (hm:∀c,z≠β₀ c)(hp:p*q-r*t≠0)(hb:b≠0)
  (he:β₀ p*a+β₀ t*b=z*(β₀ r*a+β₀ q*b)):
  ∃x y:H,Aff E z x∧Aff E z y∧y*(a/b)=x∧y≠0:=by
 refine⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
 · rw[map_neg];ring
 · rw[map_neg];ring
 · rw[←mul_div_assoc,div_eq_iff hb]
   linear_combination he
 · intro hy
   by_cases hr:r=0
   · rw[hr,map_zero,mul_zero,sub_zero] at hy
     have h:=(map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
     exact hp (by rw[h,hr,zero_mul,zero_mul,sub_zero])
   apply hm (p/r)
   rw[map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
   exact(sub_eq_zero.mp hy).symm
theorem afV.ratio(g:afV φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:avS θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.agu
 rw[av1] at hm
 unfold num den Duo.akS Duo.akT at hh
 simp only[map_add,map_mul,h.axb _ (h.const_map hc hi)] at hh
 exact awO _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).amb hg.ae6)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
section
def af9(k:Type)[Field k][Algebra k F](A B:Polynomial F)(n:ℕ):=
 Module.finrank k ↥((avd k A B)^n:Submodule k F)
variable{e a:ℚ}
theorem afV.rank[Infinite E](g:afV φ b ι (ν Polynomial.X) M d n r.x)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:avS θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((65000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈avd k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact awV (k:=l) (D:=65000*s) (by positivity) hi' hh he ha
end
end
section
open MvPolynomial
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
theorem axt(hg:G.IsPrime)(hp:G≤D)(hd:0<dim D)
  (h:dim G≤dim D):G=D:=by
 refine le_antisymm hp ?_
 intro a ha
 by_contra hn
 have h':G⊔Ideal.span {a}≤D:=
  sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
 have hd':dim D≤dim G-1:=
  (natDegree_affineHilbertPolynomial_le_of_le h').trans (an4 hg hn)
 omega
theorem axu(hg:G.IsPrime)(hr:R≠0)(hR:R∈G):dim G≤2:=by
 have he:dim (⊥ : Ideal (MvPolynomial Coord E))=3:=by
  rw[dim,natDegree_affineHilbertPolynomial_bot];simp
 have hp:(⊥ : Ideal (MvPolynomial Coord E)).IsPrime:=Ideal.isPrime_bot
 have hh:(⊥ : Ideal (MvPolynomial Coord E))⊔Ideal.span {R}≤G:=
  sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
 have hd:dim G≤dim (⊥ : Ideal (MvPolynomial Coord E))-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (an4 hp hr)
 omega
theorem axv(hr:Prime R)(hR:R∈G)
  (hs:S∉Ideal.span {R})(hS:S∈G):dim G≤1:=by
 have hp:=Ideal.isPrime_span_singleton_of_prime hr
 have hh:Ideal.span {R}⊔Ideal.span {S}≤G:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
   ((Ideal.span_singleton_le_iff_mem _).mpr hS)
 have hd:dim G≤dim (Ideal.span {R})-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (an4 hp hs)
 have he:=axu hp hr.ne_zero (Ideal.mem_span_singleton_self R)
 omega
end
end ie4
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace ie4
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
section
def aeU(k:Type)[Field k][Algebra (Polynomial k) E]
  (R:MvPolynomial Coord E):Prop:=
 ∃(S:MvPolynomial Coord (Polynomial k)) (N g:ℕ),
  avX Fin.val N g S∧g+N*106531<2130706433 ∧
  R=MvPolynomial.map (algebraMap (Polynomial k) E) S
def afO(k:Type)[Field k][Algebra (Polynomial k) E]
  (D:Ideal (MvPolynomial Coord E))(R:MvPolynomial Coord E)(m:ℕ):Prop:=
 ∀G:Ideal (MvPolynomial Coord E),G.IsPrime→G≤D →
  (∀S∈D,aeU k S→ S∈G)→R∈G→dim G≤ m+1
theorem awX(h:R∈D)(hR:aeU k R)(hr:R≠0):
  afO k D S 1:=fun _ hg _ h' _=>axu hg hr (h' _ h hR)
theorem af8{T:MvPolynomial Coord E}(h:R∈D)
  (hR:aeU k R)(hr:Prime R)(hs:S∉Ideal.span {R})(hS:S∈D)
  (h':aeU k S∨S=T):
  afO k D T 0:=by
 intro G _ _ hh ht
 refine axv hr (hh _ h hR) hs ?_
 rcases h' with h'|rfl
 · exact hh _ hS h'
 · exact ht
variable[Algebra k F][Algebra E H]
theorem avV.extend(h:avV k φ δ₀ P Q)(hf:atz k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:aeU k R):
  R∈RingHom.ker (awo E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end
section
variable[Algebra k F][Infinite E]
theorem afV.agG
  (g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hgap:r.x≤2*f.gap)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(agF d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)
  (hcut:afO k (RingHom.ker φ)
   ((agF d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((65000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=awo E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hgap
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,aeU k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (agF d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change awo E H _ _ (MvPolynomial.X 0)=_
  rw[awp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
end
section
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E][Finite σ]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
section
def anp(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I⊔afE x (n+1))).toLinearMap
def amR(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 Module.finrank E (anp I J x n)
theorem anq(g:MvPolynomial σ E)(hg:g∈J):
  Ideal.Quotient.mk (I⊔afE x (n+1)) g∈anp I J x n:=
 Submodule.mem_map.mpr ⟨g,hg,rfl⟩
theorem anw(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  amX I x n=amX (I⊔J) x n+amR I J x n:=by
 let h:I⊔afE x (n+1)≤I⊔J⊔afE x (n+1):=
  sup_le_sup_right le_sup_left _
 let f:=(Ideal.Quotient.factorₐ E h).toLinearMap
 have he:LinearMap.ker f=anp I J x n:=by
  ext y
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mk (I⊔J⊔afE x (n+1)) p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
  constructor
  · intro hp
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    rw[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
    exact anq _ hb
  · intro hp
    obtain⟨a,ha,he⟩:=Submodule.mem_map.mp hp
    change Ideal.Quotient.mk _ a=Ideal.Quotient.mk _ p at he
    have hh:=Ideal.Quotient.eq.mp he.symm
    exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
 have hr:=f.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
 exact hr.symm
theorem amS(h:I≤A)(hh:A≤I⊔J):
  amX I x n=amX A x n+amR I J x n-amR A J x n:=by
 have hi:A⊔J=I⊔J:=
  le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
 have h1:=anw I J x n
 have h2:=anw A J x n
 rw[hi] at h2
 omega
end
section
theorem aod(I J:Ideal (MvPolynomial σ E))(hg:g∈afE x q)(n:ℕ):
  amR I (Ideal.span {g}*J) x (n+q)≤amR I J x n:=by
 let L:=I⊔afE x (n+q+1)
 let B:=I⊔afE x (n+1)
 let f:(MvPolynomial σ E ⧸ B) →ₗ[MvPolynomial σ E] (MvPolynomial σ E ⧸ L):=
  Submodule.liftQ B
   ((Ideal.Quotient.mkₐ (MvPolynomial σ E) L).toLinearMap.comp
    (LinearMap.mulLeft (MvPolynomial σ E) g))
   (by
    intro p hp
    rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
     AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    rw[mul_add]
    refine Ideal.add_mem L (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
     (Ideal.mem_sup_right ?_)
    rw[show n+q+1=q+(n+1) by omega]
    exact al1 hg hb)
 let v:=(f.restrictScalars E).domRestrict (anp I J x n)
 have he:anp I (Ideal.span {g}*J) x (n+q)≤LinearMap.range v:=by
  intro y hy
  obtain⟨p,hp,rfl⟩:=Submodule.mem_map.mp hy
  obtain⟨a,ha,rfl⟩:=Ideal.mem_span_singleton_mul.mp hp
  exact⟨⟨_,anq _ ha⟩,rfl⟩
 exact(Submodule.finrank_mono he).trans v.finrank_range_le
theorem aog(I J:Ideal (MvPolynomial σ E))(hg:g∈afE x q)(n:ℕ):
  amR I J x (n+q) ≤
  amR (I⊔Ideal.span {g}*J) J x (n+q)+amR I J x n:=by
 have he:I⊔Ideal.span {g}*J⊔J=I⊔J:=by
  rw[sup_assoc,sup_eq_right.mpr (show Ideal.span {g}*J≤J from Ideal.mul_le_right)]
 have h1:=anw I J x (n+q)
 have h2:=anw I (Ideal.span {g}*J) x (n+q)
 have h3:=anw (I⊔Ideal.span {g}*J) J x (n+q)
 rw[he] at h3
 have h4:=aod I J hg n
 omega
end
section
def an1:List (MvPolynomial σ E)→Ideal (MvPolynomial σ E)
 | []=> ⊥
 | g::L=>Ideal.span {g}⊔an1 L
theorem aoe(hq:0<q)(L:List (MvPolynomial σ E))
  (hg:∀g∈L,g∈afE x q)
  (h:Cap (amR (I⊔an1 L*J) J x) 0 a):
  Cap (amR I J x) L.length
   (a/(q^L.length*(Nat.factorial L.length:ℚ))):=by
 induction L generalizing I with
 | nil=>
  simpa[an1] using h
 | cons g L ih=>
  rw[an1,Ideal.sup_mul,←sup_assoc] at h
  have hh:=ih (fun f hf=>hg f (List.mem_cons_of_mem _ hf)) h
  rw[List.length_cons]
  apply accumulate (aog I J (hg g (by simp))) _ hq (Nat.succ_pos _)
   (c:=a/(q^L.length*(Nat.factorial L.length:ℚ)))
  · rw[pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hp:(q:ℚ)≠0:=by positivity
    have hL:(L.length+1:ℕ)≠0:=Nat.succ_ne_zero _
    have hL':((L.length+1:ℕ):ℚ)≠0:=by exact_mod_cast hL
    have hv:(Nat.factorial L.length:ℚ)≠0:=by positivity
    apply le_of_eq
    field_simp
  · exact hh
theorem aof(hp:P.IsPrime)(hd:dim P=d)(hJ:¬ J≤P)(hd':0<d)
  (hq:0<q)(L:List (MvPolynomial σ E))(hl:L.length=d)
  (hg:∀g∈L,g∈afE x q)
  (h:Cap (amR (P⊔an1 L*J) J x) 0 a):
  Cap (amX P x) d (a/(q^d*(Nat.factorial d:ℚ))):=by
 obtain⟨g,hgJ,hgP⟩:=Set.not_subset.mp hJ
 have h':dim (P⊔J)<d:=by
  have ht:P⊔Ideal.span {g}≤P⊔J:=
   sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hgJ) P
  have hc:dim (P⊔J)≤dim P-1:=
   (natDegree_affineHilbertPolynomial_le_of_le ht).trans (an4 hp hgP)
  omega
 have hi:=aoe hq L hg h
 rw[hl] at hi
 refine Cap.plus (c:=0) (F:=amX (P⊔J) x) (G:=amR P J x)
  (fun n=>(anw P J x n).le) ?_ hi (by simp)
 refine amm (c:=(affineHilbertPolynomial (P⊔J)).leadingCoeff) ?_ h' (le_refl 0)
 refine⟨affineHilbertPolynomial (P⊔J),le_rfl,le_rfl,?_⟩
 filter_upwards [eventually_eval_affineHilbertPolynomial (P⊔J)] with n hn
 rw[hn]
 exact_mod_cast amZ (P⊔J) x n
end
section
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
section
def aoi(P J:Ideal (MvPolynomial σ E))(x:σ→E)(t:ℕ):=
 P⊔afE x t*J
def aoH(P J:Ideal (MvPolynomial σ E))(V:Submodule E (MvPolynomial σ E))
  (x:σ→E)(t:ℕ):=
 (Ideal.Quotient.mkₐ E (aoi P J x t)).toLinearMap.domRestrict V
def aoI(P J:Ideal (MvPolynomial σ E))(V:Submodule E (MvPolynomial σ E))
  (x:σ→E)(t:ℕ):=
 Module.finrank E (LinearMap.range (aoH P J V x t))
structure anO(P J:Ideal (MvPolynomial σ E))
  (V:Submodule E (MvPolynomial σ E))(T:Finset ι)(u:ι→σ→E)(t:ℕ):Prop where
 included:V≤J.restrictScalars E
 split:∀z∈T,∀p∈J,∃v∈V,p-v∈aoi P J (u z) t ∧
  ∀y∈T,y≠z→v∈aoi P J (u y) t
variable[FiniteDimensional E V]
theorem anO.total(h:anO P J V T u t):
  (∑z∈T,aoI P J V (u z) t)≤Module.finrank E V:=by
 let f (z:T):=aoH P J V (u z) t
 let F:=LinearMap.pi fun z=>(f z).rangeRestrict
 have hs:Function.Surjective F:=by
  intro a
  have he (z:T):∃v:V,(f z).rangeRestrict v=a z ∧
    ∀y:T,y≠z→(f y).rangeRestrict v=0:=by
   obtain⟨p,hp'⟩:=(a z).property
   have hp:(f z).rangeRestrict p=a z:=Subtype.ext hp'
   obtain⟨v,hv,hz,hy⟩:=h.split z z.property p (h.included p.property)
   refine⟨⟨v,hv⟩,?_,?_⟩
   · rw[←hp]
     exact Subtype.ext (Ideal.Quotient.eq.mpr hz).symm
   · intro y hn
     exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hy y y.property (fun hh=>hn (Subtype.ext hh))))
  choose v hv hw using he
  refine⟨∑z:T,v z,?_⟩
  funext z
  change (f z).rangeRestrict _=_
  rw[map_sum,sum_eq_single z]
  · exact hv _
  · exact fun y _ hn=>hw _ _ (Ne.symm hn)
  · simp
 let _:∀z:T,Module.Free E (LinearMap.range (f z)):=fun z=>inferInstance
 let _:∀z:T,Module.Finite E (LinearMap.range (f z)):=fun z=>inferInstance
 have hh:=LinearMap.finrank_le_finrank_of_surjective hs
 rw[Module.finrank_pi_fintype] at hh
 rw[←sum_coe_sort]
 exact hh
theorem anO.one(h:anO P J V T u t){z:ι}(hz:z∈T)
  (hi:aoi P J (u z) t≤I⊔afE (u z) (n+1)):
  amR I J (u z) n≤aoI P J V (u z) t:=by
 let A:=aoH P J V (u z) t
 let B:=(Ideal.Quotient.factorₐ E hi).toLinearMap.domRestrict (LinearMap.range A)
 have he:anp I J (u z) n≤LinearMap.range B:=by
  intro y hy
  obtain⟨p,hp,rfl⟩:=Submodule.mem_map.mp hy
  obtain⟨v,hv,he,_⟩:=h.split z hz p hp
  exact⟨A.rangeRestrict ⟨v,hv⟩,(Ideal.Quotient.eq.mpr (hi he)).symm⟩
 exact(Submodule.finrank_mono he).trans B.finrank_range_le
end
section
def anP(P:Ideal (MvPolynomial σ E))(x:σ→E)(d q t:ℕ):Prop:=
 ∃L:List (MvPolynomial σ E),L.length=d ∧
  (∀g∈L,g∈afE x q)∧ ∀n,afE x t≤P⊔an1 L⊔afE x (n+1)
theorem anS{a:ι→ℚ}(h:∀z∈T,Cap (amX P (u z)) d (a z)):
  Cap (load P T u (fun _=>1)) d (∑z∈T,a z):=by
 induction T using Finset.induction_on with
 | empty=>
  refine⟨0,by simp,by simp,?_⟩
  simp[load]
 | @insert z T hz ih=>
  rw[sum_insert hz]
  exact Cap.plus (fun n=>by simp[load,hz]) (h z (mem_insert_self ..))
   (ih fun y hy=>h y (mem_insert_of_mem hy)) le_rfl
variable[FiniteDimensional E V]
theorem anO.cost(h:anO P J V T u t)
  (hp:P.IsPrime)(hd:dim P=d)(hd':0<d)(hJ:¬ J≤P)(hq:0<q)
  (hs:∀z∈T,anP P (u z) d q t):
  Cap (load P T u (fun _=>1)) d
   (Module.finrank E V/((q:ℚ)^d*(Nat.factorial d:ℚ))):=by
 let c (z:ι):=(aoI P J V (u z) t:ℚ)/(q^d*(Nat.factorial d:ℚ))
 have hb:(∑z∈T,c z) ≤
   Module.finrank E V/((q:ℚ)^d*(Nat.factorial d:ℚ)):=by
  unfold c
  rw[←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.total
 refine af5 (anS ?_) (fun _=>le_rfl) hb
 intro z hz
 obtain⟨L,hl,hg,he⟩:=hs z hz
 apply aof hp hd hJ hd' hq L hl hg
 refine⟨Polynomial.C (aoI P J V (u z) t:ℚ),by simp,by simp,?_⟩
 filter_upwards with n
 rw[Polynomial.eval_C]
 apply Nat.cast_le.mpr
 apply h.one hz
 refine sup_le (le_sup_left.trans le_sup_left) ?_
 have hh:=Ideal.mul_mono (he n) (le_refl J)
 rw[Ideal.sup_mul,Ideal.sup_mul] at hh
 exact hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) Ideal.mul_le_left)
end
end
section
theorem an2{L:List (MvPolynomial σ E)}(h:0<L.length)(q:ℕ):
  an1 L^(L.length*q)≤an1 (L.map (fun g=>g^q)):=by
 induction L with
 | nil=>simp at h
 | cons g L ih=>
  rw[List.map_cons,List.length_cons,Nat.succ_mul,add_comm,an1,an1]
  by_cases h':L.length=0
  · have hL:=List.length_eq_zero_iff.mp h'
    subst L
    simp[an1,Ideal.span_singleton_pow]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih (by omega)))
  rw[Ideal.span_singleton_pow]
theorem aov(hA:A≤D)(h:D^(t+1)≤P⊔A*D^t⊔D^(t+2))(i:ℕ):
  D^(t+i)≤P⊔A^i⊔D^(t+i+1):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  have he:D^(t+i.succ)=D^(t+1)*D^i:=by rw[←pow_add];congr 1;omega
  rw[he]
  have hh:=Ideal.mul_mono h (le_refl (D^i))
  rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_add D t i,←pow_add D (t+2) i] at hh
  refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
   (le_sup_left.trans le_sup_left)) ?_) ?_)
  · have hu:=Ideal.mul_mono (le_refl A) ih
    rw[Ideal.mul_sup,Ideal.mul_sup,←pow_succ'] at hu
    refine hu.trans (sup_le (sup_le (Ideal.mul_le_right.trans
     (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_)
    exact(Ideal.mul_mono hA (le_refl (D^(t+i+1)))).trans (by
     rw[←pow_succ',show t+i+1+1=t+i.succ+1 by omega];exact le_sup_right)
  · rw[show t+2+i=t+i.succ+1 by omega];exact le_sup_right
theorem aoK(h:D^t≤A⊔D^(t+1))(i:ℕ):D^t≤A⊔D^i:=by
 by_cases hi:i≤t
 · exact(Ideal.pow_le_pow_right hi).trans le_sup_right
 suffices ∀j,D^t≤A⊔D^(t+j) from by simpa[Nat.add_sub_cancel' ((lt_of_not_ge hi).le)] using this (i-t)
 intro j
 induction j with
 | zero=>simp
 | succ j ih=>
  have hh:=Ideal.mul_mono h (le_refl (D^j))
  rw[Ideal.sup_mul,←pow_add,←pow_add] at hh
  refine ih.trans (sup_le le_sup_left (hh.trans ?_))
  rw[show t+1+j=t+j.succ by omega]
  exact sup_le_sup Ideal.mul_le_left le_rfl
end
section
def afW(P:Ideal (MvPolynomial σ E))(x:σ→E)(d t:ℕ):Prop:=
 ∃L:List (MvPolynomial σ E),L.length=d∧an1 L≤afE x 1 ∧
  (afE x 1)^(t+1)≤P⊔an1 L*(afE x 1)^t⊔(afE x 1)^(t+2)
theorem an3{L:List (MvPolynomial σ E)}(h:an1 L≤A)
  {g:MvPolynomial σ E}(hg:g∈L):g∈A:=by
 induction L with
 | nil=>simp at hg
 | cons g' L ih=>
  rw[an1,sup_le_iff] at h
  rcases List.mem_cons.mp hg with he|hh
  · subst g'
    exact h.1 (Ideal.mem_span_singleton_self _)
  · exact ih h.2 hh
theorem afW.aoD(h:afW P x d t)(hd:0<d)
  (q:ℕ){m:ℕ}(hm:t+d*q≤ m):anP P x d q m:=by
 obtain⟨L,rfl,hl,hred⟩:=h
 refine⟨L.map (fun g=>g^q),List.length_map _,?_,?_⟩
 · intro g hg
   obtain⟨f,hf,rfl⟩:=List.mem_map.mp hg
   exact aoJ x q (Ideal.pow_mem_pow (an3 hl hf) _)
 intro n
 have hh:=aov hl hred (L.length*q)
 rw[anC x m,anC x (n+1)]
 exact(Ideal.pow_le_pow_right hm).trans ((aoK hh (n+1)).trans
  (sup_le_sup (sup_le_sup le_rfl (an2 hd q)) le_rfl))
end
section
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
section
variable{F:Type} [AddCommGroup F][Module E F]{U:Submodule E F}
 [FiniteDimensional E U]{π:MvPolynomial σ E →ₗ[E] F}
theorem anO.smaller(h:anO P J V T u t)
  (hπ:LinearMap.ker π≤P.restrictScalars E)
  (hv:∀p∈V,π p∈U):
  ∃W:Submodule E (MvPolynomial σ E),FiniteDimensional E W ∧
   Module.finrank E W≤Module.finrank E U∧anO P J W T u t:=by
 let f:=π.domRestrict V
 let hU:LinearMap.range f≤U:=by
  rintro _ ⟨p,rfl⟩
  exact hv p p.property
 let _:=Submodule.finiteDimensional_of_le hU
 obtain⟨g,hg⟩:=f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
 let w:=V.subtype.comp g
 refine⟨LinearMap.range w,inferInstance,w.finrank_range_le.trans
  (Submodule.finrank_mono hU),?_,?_⟩
 · rintro _ ⟨p,rfl⟩
   exact h.included (g p).property
 intro z hz p hp
 obtain⟨v,hv,hz',hy⟩:=h.split z hz p hp
 let y:=f.rangeRestrict ⟨v,hv⟩
 have hw:v-w y∈P:=by
  apply hπ
  rw[LinearMap.mem_ker,map_sub,sub_eq_zero]
  have he:f.rangeRestrict (g y)=y:=DFunLike.congr_fun hg y
  exact congrArg Subtype.val he.symm
 refine⟨w y,LinearMap.mem_range_self _ _,?_,?_⟩
 · have hh:=Ideal.add_mem (aoi P J (u z) t) hz' (Ideal.mem_sup_left hw)
   rwa[sub_add_sub_cancel] at hh
 · intro z' hz' hn
   have hh:=Ideal.sub_mem (aoi P J (u z') t) (hy _ hz' hn) (Ideal.mem_sup_left hw)
   rwa[sub_sub_cancel] at hh
end
section
def anK(P:Ideal (MvPolynomial σ E))(T:Finset ι)(u:ι→σ→E)
  (F:ℕ→ℕ):Prop:=
 ∃l:ℕ,∀t n:ℕ,10*t+l≤n →
  ∃(J:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E)),
   ¬ J≤P∧FiniteDimensional E V∧Module.finrank E V≤F n∧anO P J V T u t
theorem anK.mass{F:ℕ→ℕ}(h:anK P T u F)
  (hp:P.IsPrime)(hd:dim P=d)(hd':0<d)
  (hs:∀z∈T,∃t,afW P (u z) d t)
  (hF:Cap F d a)(hb:a*((10*d+1:ℕ):ℚ)^d<b*(d.factorial:ℚ)):
  Cap (load P T u (fun _=>1)) d b:=by
 obtain⟨l,hl⟩:=h
 let r:=10*d+1
 let c:ℚ:=b*(d.factorial:ℚ)/(r:ℚ)^d
 have hr:0<r:=Nat.succ_pos _
 have hc:a<c:=(lt_div_iff₀ (by positivity:0<(r:ℚ)^d)).mpr hb
 obtain⟨N,hN⟩:=eventually_atTop.mp (hF.strict hc)
 choose! m hm using hs
 let L:=T.sup m
 let q:=10*L+l+N+1
 have hq:0<q:=Nat.succ_pos _
 have hq':N≤r*q:=(show N≤q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
 have hq'':10*(L+d*q)+l≤r*q:=by
  unfold r
  rw[add_mul,one_mul,mul_add,mul_assoc]
  unfold q
  omega
 obtain⟨J,V,hJ,hV,hw,hsep⟩:=hl _ _ hq''
 have hrank:=(hsep.cost hp hd hd' hJ hq (fun z hz=>
  (hm z hz).aoD hd' q (Nat.add_le_add_right (le_sup hz) _)))
 refine af5 hrank (fun _=>le_rfl) ?_
 rw[div_le_iff₀ (by positivity:0<(q:ℚ)^d*d.factorial)]
 refine(show(Module.finrank E V:ℚ)≤F (r*q) by exact_mod_cast hw).trans
  ((hN _ hq').le.trans (le_of_eq ?_))
 rw[Nat.cast_mul,mul_pow]
 unfold c
 have hR:(r:ℚ)^d≠0:=by positivity
 field_simp
end
end
section
def offset (x : σ → E) (i : σ) := MvPolynomial.X i - C (x i)
theorem apq(x:σ→E)(i:σ):offset x i∈afE x 1:=by
 rw[afF]
 simp[offset]
theorem agw(h:∀i,offset x i∈A):afE x 1≤A:=by
 have he (p:MvPolynomial σ E):p-C (eval x p)∈A:=by
  induction p using MvPolynomial.induction_on with
  | C c=>simp
  | add p q hp hq=>
   rw[map_add,map_add,add_sub_add_comm]
   exact Ideal.add_mem _ hp hq
  | mul_X p i hp=>
   rw[map_mul,eval_X,map_mul,show p*MvPolynomial.X i-C (eval x p)*C (x i) =
    (p-C (eval x p))*MvPolynomial.X i+C (eval x p)*offset x i by unfold offset;ring]
   exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h i))
 intro p hp
 rw[afF,aeval_eq_eval] at hp
 simpa[hp] using he p
theorem apg(j:σ)(h:∀i,i≠j→ offset x i∈A)
  (h₂:(afE x 1)^2≤A)(p:MvPolynomial σ E):
  p-C (eval x p)-C (eval x (pderiv j p))*offset x j∈A:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>
  rw[map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
   add_sub_add_comm]
  exact Ideal.add_mem _ hp hq
 | mul_X p i hp=>
  have hx:offset x j*offset x i∈A:=by
   apply h₂
   rw[sq]
   exact Ideal.mul_mem_mul (apq _ _) (apq _ _)
  have h':(p-C (eval x p))*MvPolynomial.X i -
    C (eval x (pderiv j p))*C (x i)*offset x j∈A:=by
   have hh:=Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X i) _ hp)
    (Ideal.mul_mem_left _ (C (eval x (pderiv j p))) hx)
   convert hh using 1
   unfold offset
   ring
  rw[map_mul,eval_X,map_mul,pderiv_mul]
  by_cases hi:i=j
  · subst i
    simpa only[pderiv_X_self,mul_one,map_add,map_mul,eval_X,
     add_mul,sub_mul] using (show
     p*MvPolynomial.X j-C (eval x p)*C (x j)-
      (C (eval x (pderiv j p))*C (x j)+C (eval x p))*offset x j∈A by
      convert h' using 1;unfold offset;ring)
  · rw[pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
    convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x p)) (h i hi)) using 1
    unfold offset
    ring
end
end
section
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
section
def awY(V:Submodule E (MvPolynomial σ E)):=Ideal.span (↑V:Set (MvPolynomial σ E))
theorem aw1(h:g∈V):g∈awY V:=Ideal.subset_span h
theorem awZ:awY V≤J↔V≤J.restrictScalars E:=
 Ideal.span_le
theorem aw2(h:V≤W):awY V≤awY W:=
 awZ.mpr fun _ hv=>aw1 (h hv)
theorem aw3(V W:Submodule E (MvPolynomial σ E)):
  awY (V*W)=awY V*awY W:=by
 refine le_antisymm (awZ.mpr ?_) ?_
 · intro p hp
   change p∈awY V*awY W
   exact Submodule.mul_induction_on hp
    (fun a ha b hb=>Ideal.mul_mem_mul (aw1 ha) (aw1 hb))
    (fun a b ha hb=>Ideal.add_mem _ ha hb)
 · change Submodule.span (MvPolynomial σ E) (↑V:Set (MvPolynomial σ E)) *
    Submodule.span (MvPolynomial σ E) (↑W:Set (MvPolynomial σ E))≤_
   rw[Submodule.span_mul_span]
   apply Submodule.span_le.mpr
   rintro _ ⟨a,ha,b,hb,rfl⟩
   exact aw1 (Submodule.mul_mem_mul ha hb)
theorem aw4(V:Submodule E (MvPolynomial σ E))(n:ℕ):
  awY (V^n)=awY V^n:=by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero,Ideal.one_eq_top]
  exact(Ideal.eq_top_iff_one _).mpr (aw1 (Submodule.one_le.mp le_rfl))
 | succ n ih=>rw[pow_succ,pow_succ,aw3,ih]
theorem aw0(x:σ→E)(h:g∈awY V):
  ∃v∈V,g-v∈afE x 1*awY V:=by
 induction h using Submodule.span_induction with
 | mem p hp=>exact⟨p,hp,by simp⟩
 | zero=>exact⟨0,zero_mem _,by simp⟩
 | add p q _ _ hp hq=>
  obtain⟨a,ha,hpa⟩:=hp
  obtain⟨b,hb,hqb⟩:=hq
  exact⟨a+b,add_mem ha hb,by rw[add_sub_add_comm];exact add_mem hpa hqb⟩
 | smul r p hp ih=>
  obtain⟨a,ha,he⟩:=ih
  refine⟨eval x r•a,V.smul_mem _ ha,?_⟩
  have hr:r-C (eval x r)∈afE x 1:=by rw[afF,aeval_eq_eval];simp
  rw[smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
   show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)
end
section
variable{A' B' C':Ideal (MvPolynomial σ E)}
structure awN(P D A J:Ideal (MvPolynomial σ E)):Prop where
 first:A≤P⊔J⊔D*A
 sub:J≤P⊔A
theorem awP(h:J≤P⊔A)(D:Ideal (MvPolynomial σ E)):
  D*J≤P⊔D*A:=by
 have hh:=Ideal.mul_mono (le_refl D) h
 rw[Ideal.mul_sup] at hh
 exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)
theorem awN.refl(P D A:Ideal (MvPolynomial σ E)):awN P D A A:=
 ⟨le_sup_right.trans le_sup_left,le_sup_right⟩
theorem awN.trans(h:awN P D A' B')(g:awN P D B' C'):
  awN P D A' C':=by
 refine⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
  (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
  g.sub.trans (sup_le le_sup_left h.sub)⟩
 exact(awP h.sub D).trans (sup_le_sup le_sup_left le_rfl)
theorem awN.left(h:awN P D A' B')(I:Ideal (MvPolynomial σ E)):
  awN P D (I*A') (I*B'):=by
 have hh:=Ideal.mul_mono (le_refl I) h.first
 rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
 exact⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
  awP h.sub I⟩
theorem awN.right(h:awN P D A' B')(I:Ideal (MvPolynomial σ E)):
  awN P D (A'*I) (B'*I):=by
 rw[mul_comm _ I,mul_comm _ I]
 exact h.left I
theorem awN.mul(h:awN P D A' B')(g:awN P D I J):
  awN P D (A'*I) (B'*J):=
 (h.right _).trans (g.left _)
theorem awN.pow(h:awN P D A' B')(r:ℕ):
  awN P D (A'^r) (B'^r):=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact awN.refl ..
 | succ r ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem awN.axa(h:awN P D (D*J^(l+1)) (A*J^l))
  (hn:l≤n)(r:ℕ):
  awN P D (D^r*J^(n+r)) (A^r*J^n):=by
 induction r with
 | zero=>simp;exact awN.refl ..
 | succ r ih=>
  have hr:=h.right (D^r*J^(n+r-l))
  have e₁:D*J^(l+1)*(D^r*J^(n+r-l))=D^(r+1)*J^(n+r.succ):=by
   rw[mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
  have e₂:A*J^l*(D^r*J^(n+r-l))=A*(D^r*J^(n+r)):=by
   rw[mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
  rw[e₁,e₂] at hr
  rw[pow_succ' A,mul_assoc A]
  exact hr.trans (ih.left A)
theorem awN.lift(h:awN P (afE x 1) A (awY W))(hg:g∈A):
  ∃v∈W,g-v∈P⊔afE x 1*A:=by
 obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp (h.first hg)
 obtain⟨p,hp,u,hu,rfl⟩:=Submodule.mem_sup.mp ha
 obtain⟨v,hv,he⟩:=aw0 x hu
 refine⟨v,hv,?_⟩
 rw[show p+u+b-v=p+(u-v)+b by ring]
 exact add_mem (add_mem (Ideal.mem_sup_left hp) (awP h.sub _ he))
  (Ideal.mem_sup_right hb)
end
section
variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}
section
theorem awR(h:I≤P⊔A')(h':J≤P⊔B'):
  I*J≤P⊔A'*B':=by
 refine(awP h' _).trans (sup_le le_sup_left ?_)
 rw[mul_comm I,mul_comm A']
 exact awP h _
theorem awQ(h:I≤P⊔A')(r:ℕ):I^r≤P⊔A'^r:=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact le_sup_right
 | succ r ih=>rw[pow_succ,pow_succ];exact awR ih h
structure awM(P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset ι)(u:ι→σ→E)(z:ι)(l:ℕ)
  (U B:Submodule E (MvPolynomial σ E)):Prop where
 small:U≤V
 aaS:B≤V^155610
 point:awN P (afE (u z) 1) (afE (u z) 1*awY V^(l+1)) (awY U*awY V^l)
 block:awN P (afE (u z) 1) (awY V^155610) (awY B)
 adu:∀y∈T,y≠z→awY B≤aoi P (awY V^155610) (u y) 17290
variable(h:awM P V T u z l U B)
include h
theorem awM.approx(hn:l+i+155610*k≤n):
  awN P (afE (u z) 1) (afE (u z) 1^i*awY V^n)
   (awY (U^i*V^(n-i-155610*k)*B^k)):=by
 have hh:=(h.point.axa (n:=n-i-155610*k) (by omega) i).mul (h.block.pow k)
 rw[←pow_mul,mul_assoc,←pow_add,show n-i-155610*k+i+155610*k=n by omega] at hh
 rw[aw3,aw3,aw4,aw4,aw4]
 exact hh
theorem awM.sub(hn:l+i+155610*k≤n):
  U^i*V^(n-i-155610*k)*B^k≤V^n:=by
 have hh:=mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-155610*k)))) (pow_le_pow_left' h.aaS k)
 rwa[←pow_mul,←pow_add,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
theorem awM.other(hn:l+i+155610*k≤n)(ht:t≤17290*k)
  (y:ι)(hy:y∈T)(h':y≠z):
  awY (U^i*V^(n-i-155610*k)*B^k)≤aoi P (awY V^n) (u y) t:=by
 have hb:=awQ (h.adu y hy h') k
 rw[mul_pow,←pow_mul,anC (u y),←pow_mul,←anC] at hb
 have hs:=aw2 (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-155610*k))))
 rw[←pow_add,aw4] at hs
 rw[aw3,aw4 B]
 have hh:=awR (hs.trans (le_sup_right (a:=P))) hb
 rw[mul_left_comm,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
 exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (al0 _ ht) le_rfl))
end
section
theorem awM.lift(h:awM P V T u z l U B)
  (hn:l+t+155610*k≤n)(ht:t≤17290*k)
  (j:ℕ)(hi:i+j=t)
  (hg:g∈afE (u z) 1^i*awY V^n):
  ∃p∈V^n,g-p∈aoi P (awY V^n) (u z) t ∧
   ∀y∈T,y≠z→p∈aoi P (awY V^n) (u y) t:=by
 induction j generalizing i g with
 | zero=>
  have he:i=t:=by omega
  rw[he,←anC] at hg
  exact⟨0,zero_mem _,by rw[sub_zero];exact Ideal.mem_sup_right hg,
   fun _ _ _=>zero_mem _⟩
 | succ j ih=>
  have hl:l+i+155610*k≤n:=by omega
  obtain⟨p,hp,he⟩:=(h.approx hl).lift hg
  rw[←mul_assoc,←pow_succ'] at he
  obtain⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp he
  obtain⟨w,hw,he',hy⟩:=ih (i:=i+1) (by omega) hb
  refine⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
  · rw[←sub_sub,←hab,add_sub_assoc]
    exact add_mem (Ideal.mem_sup_left ha) he'
  · intro y hyt hyz
    exact add_mem (h.other hl ht y hyt hyz (aw1 hp)) (hy y hyt hyz)
theorem awM.separate(h:∀z∈T,∃l U B,awM P V T u z l U B):
  ∃L:ℕ,∀t n:ℕ,10*t+L≤n→anO P (awY V^n) (V^n) T u t:=by
 choose! l U B h' using h
 let a:=T.sup l
 refine⟨a+155610,fun t n hn=>⟨awZ.mp (aw4 V n).le,?_⟩⟩
 intro z hz p hp
 let k:=t/17290+1
 have ht:t≤17290*k:=by unfold k;omega
 have hl:l z≤a:=le_sup hz
 have hk:l z+t+155610*k≤n:=by
  have hv:155610*k≤9*t+155610:=by
   unfold k
   rw[mul_add,mul_one]
   exact Nat.add_le_add_right ((show 155610*(t/17290)=9*(17290*(t/17290))
    by rw[←mul_assoc,show 9*17290=155610 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
  generalize (155610*k)=b at hv ⊢
  generalize (155610:ℕ)=c at hv hn
  omega
 have hh:p∈afE (u z) 1^0*awY V^n:=by simpa using hp
 exact(h' z hz).lift hk ht t (zero_add _) hh
end
section
variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}
section
theorem aw5(f:Set (MvPolynomial σ E)):
  awY (Submodule.span E f)=Ideal.span f:=by
 exact le_antisymm (awZ.mpr (Submodule.span_le.mpr Ideal.subset_span))
  (Ideal.span_le.mpr fun _ hp=>aw1 (Submodule.subset_span hp))
def ard(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 {p | ∃b⊆s,b.card=n∧(∏i∈b,F i)=p}
def axn(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 Submodule.span E (ard F s n)
theorem axq(hF:∀i,F i∈V)(s:Finset κ)(n:ℕ):
  axn F s n≤V^n:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨b,hb,rfl,rfl⟩
 clear hb
 induction b using Finset.induction_on with
 | empty=>simp[Submodule.one_le.mp (le_refl (1:Submodule E (MvPolynomial σ E)))]
 | @insert i b hi ih=>
  rw[prod_insert hi,card_insert_of_notMem hi,pow_succ']
  exact Submodule.mul_mem_mul (hF _) ih
theorem axp(he:e∈s)(n:ℕ):
  Ideal.span {F e}*awY (axn F (s.erase e) n)≤awY (axn F s (n+1)):=by
 rw[axn,aw5,axn,aw5]
 change Submodule.span (MvPolynomial σ E) {F e} *
  Submodule.span (MvPolynomial σ E) _≤_
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
 obtain rfl:=Set.mem_singleton_iff.mp ha
 have hn:e∉b:=fun h=>notMem_erase _ _ (hb h)
 exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
  card_insert_of_notMem hn,prod_insert hn⟩
theorem axm(F:κ→MvPolynomial σ E)(s:Finset κ):
  awY (axn F s 0)= ⊤ := by
 apply(Ideal.eq_top_iff_one _).mpr
 exact aw1 (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)
end
section
def axK(F:κ→MvPolynomial σ E)(s:Finset κ):=Ideal.span (F '' (s:Set κ))
theorem axL(h:∀e∈s,Ideal.span {F e}*J≤A):
  axK F s*J≤A:=by
 apply Ideal.mul_le.mpr
 intro a ha b hb
 induction ha using Submodule.span_induction with
 | mem p hp=>
  obtain⟨i,hi,rfl⟩:=hp
  exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
 | zero=>simp
 | add p q _ _ hp hq=>rw[add_mul];exact add_mem hp hq
 | smul r p _ hp=>rw[smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp
theorem axo(hF:∀i,F i∈V)
  (h:∀c⊆s,s.card<c.card+n→awY V≤P⊔axK F c⊔D*awY V):
  awN P D (awY V^n) (awY (axn F s n)):=by
 refine⟨?_,((aw2 (axq hF _ _)).trans (aw4 V n).le).trans le_sup_right⟩
 induction n generalizing s with
 | zero=>rw[axm];simp
 | succ n ih=>
  have hh:=Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (awY V^n))
  rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
  refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
   (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
  apply axL
  intro i hi
  have hs:∀c⊆s.erase i,(s.erase i).card<c.card+n →
    awY V≤P⊔axK F c⊔D*awY V:=by
   intro c hc hn
   rw[card_erase_of_mem hi] at hn
   exact h c (hc.trans (erase_subset ..)) (by omega)
  have hm:=Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
  rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
  refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (axp hi n)) ?_)
  rw[pow_succ']
  exact Ideal.mul_mono le_rfl (Ideal.mul_mono
   ((Ideal.span_singleton_le_iff_mem _).mpr (aw1 (hF i))) le_rfl)
end
section
theorem axx(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*awY V)
  (b:Finset κ):
  Ideal.span {∏i∈b,F i}≤P⊔D^(b ∩ c).card*awY V^b.card:=by
 induction b using Finset.induction_on with
 | empty=>simp
 | @insert i b hi ih=>
  rw[prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
  by_cases hic:i∈c
  · have hn:i∉b ∩ c:=fun h=>hi (mem_inter.mp h).1
    rw[insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (awY V),
     mul_mul_mul_comm]
    exact awR ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
  · rw[insert_inter_of_notMem hic,pow_succ',mul_left_comm]
    exact awR ((Ideal.span_singleton_le_iff_mem _).mpr
     (Ideal.mem_sup_right (aw1 (hF _)))) ih
theorem axr(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*awY V)
  (hb:∀b⊆s,b.card=n→t≤(b ∩ c).card):
  awY (axn F s n)≤P⊔D^t*awY V^n:=by
 rw[axn,aw5,Ideal.span_le]
 rintro _ ⟨b,hs,rfl,rfl⟩
 apply(Ideal.span_singleton_le_iff_mem _).mp
 exact(axx hF h b).trans (sup_le_sup le_rfl
  (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))
theorem axM(F:κ→MvPolynomial σ E)(s c:Finset κ):
  axK F (s ∪ c)=axK F s⊔axK F c:=by
 rw[axK,axK,axK,coe_union,Set.image_union,Ideal.span_union]
theorem axg(h:awY V≤P⊔axK F (s ∪ c)⊔D*awY V)
  (hc:∀i∈c,F i∈P⊔D*awY V):
  awY V≤P⊔axK F s⊔D*awY V:=by
 have hh:axK F c≤P⊔D*awY V:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact hc _ hi
 rw[axM,←sup_assoc] at h
 exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
  le_sup_right)
end
end
end
end
end
section
open ProximityPrize.Benchmark abk.Protocol MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
structure Sites(f:Family) (P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset K)(u:K→σ→E)(F:I→MvPolynomial σ E):Prop where
 aaR:T⊆f.aaR
 entry:∀i,F i∈V
 generate:∀z∈T,∀c:Finset I,106532≤c.card →
  awY V≤P⊔axK F c⊔afE (u z) 1*awY V
 axZ:∀z∈T,∀i∈f.akR z,F i∈P⊔afE (u z) 1*awY V
 point:∀z∈T,∃l U,U≤V ∧
  awN P (afE (u z) 1) (afE (u z) 1*awY V^(l+1)) (awY U*awY V^l)
theorem Family.ayg(hz:z∈f.aaR)(hy:y∈f.aaR)(hn:y≠z)
  (b:Finset I)(hb:b⊆f.akt z)(he:b.card=155610):
  17290≤(b ∩ f.akR y).card:=by
 have hu:b ∩ f.akt y⊆f.akt z ∩ f.akt y:=inter_subset_inter hb (Subset.refl _)
 have hh:=(card_le_card hu).trans (f.ayl hz hy hn.symm)
 have ha:=card_inter_add_card_sdiff b (f.akt y)
 rw[Family.akR,←sdiff_eq_inter_compl]
 omega
theorem Family.ax8(f:Family)(z:K)(c:Finset I)(hc:c⊆f.akt z)
  (hs:(f.akt z).card<c.card+155610):106532≤(c ∪ f.akR z).card:=by
 have hd:Disjoint c (f.akt z)ᶜ:=Finset.disjoint_left.mpr fun _ hi hi'=>
  mem_compl.mp hi' (hc hi)
 rw[Family.akR,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
 omega
theorem Sites.separate(h:Sites f P V T u F):
  ∃L:ℕ,∀t n:ℕ,10*t+L≤n→anO P (awY V^n) (V^n) T u t:=by
 apply awM.separate
 intro z hz
 obtain⟨l,U,hu,hg⟩:=h.point z hz
 obtain⟨n,hn⟩:∃n:ℕ,n=155610:=⟨_,rfl⟩
 obtain⟨t,ht⟩:∃t:ℕ,t=17290:=⟨_,rfl⟩
 refine⟨l,U,axn F (f.akt z) n,hu,?_,hg,?_,?_⟩
 · rw[←hn]
   exact axq h.entry (f.akt z) n
 · rw[←hn]
   exact axo (n:=n) (s:=f.akt z) h.entry fun c hc hs=>
    axg (h.generate z hz _ (f.ax8 _ _ hc (by rwa[←hn]))) (h.axZ z hz)
 · intro y hy h'
   rw[←hn,←ht,aoi,anC]
   exact axr (n:=n) (s:=f.akt z) (t:=t) h.entry (h.axZ y hy)
    (fun b hb he=>by
     rw[ht]
     exact Family.ayg (h.aaR hz) (h.aaR hy) h' b hb (he.trans hn))
end
section
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]
 {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
section
def axO (J C A «Z» : Ideal R) : Prop := ∃ r : ℕ,A^(r+1)*«Z» ≤ C*J^r
theorem axO.mono (h : axO J C A «Z») (hF : F ≤ «Z») : axO J C A F := by
 obtain⟨r,hr⟩:=h
 exact⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩
theorem ax7 (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
  (hF:A^(n+1)*F≤C*J^n)(m:ℕ):
  A^(n+1+m)*«Z» ≤ C*J^(n+m) ⊔ B^m*(A^(n+1)*«Z») := by
 induction m with
 | zero=>simp
 | succ m ih=>
  have hv : A^(n+1+m.succ)*«Z» = (A^(n+1+m))*(A*«Z») := by
   rw[show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
  rw[hv]
  have hh:=Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
  rw[Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
  have h1:A^(n+1+m)≤J^(n+m.succ):=by
   rw[show n+1+m=n+m.succ by omega]
   exact Ideal.pow_right_mono hA _
  refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
   ?_) ?_)
  · have h':=Ideal.mul_mono (le_refl B) ih
    rw[Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
    rw[show n+m.succ=n+m+1 by omega,pow_succ' J]
    exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
  · rw[pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
    have ht:=Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
    rw[mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
    have hu:=Ideal.mul_mono (le_refl J) ht
    rw[mul_left_comm J C,←pow_succ'] at hu
    exact hu.trans le_sup_left
theorem axO.add (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
  (hF : axO J C A F) (hb : axO J C B «Z») : axO J C A «Z» := by
 obtain⟨n,hn⟩:=hF
 obtain⟨m,hm⟩:=hb
 refine⟨n+(m+1),?_⟩
 rw[show n+(m+1)+1=n+1+(m+1) by omega]
 refine(ax7 hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
 have hh:=Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
 rw [mul_assoc,mul_comm «Z»,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
 exact hh
end
section
theorem axO.zero(J C A:Ideal R):axO J C A ⊥ :=
 ⟨0,by simp⟩
theorem axO.bot (J C «Z» : Ideal R) : axO J C ⊥ «Z» :=
 ⟨0,by simp⟩
theorem axO.row (hA : A ≤ J) (h : A*«Z» ≤ C ⊔ J*F) (hF : axO J C A F) :
  axO J C A «Z» :=
 axO.add hA (bot_le:(⊥ : Ideal R)≤J) (by simpa using h) hF (axO.bot ..)
theorem axO.ayk(hA:A≤J)(hB:B≤J)
  (h : A*«Z» ≤ C ⊔ B*«Z») (hb : axO J C B «Z») : axO J C A «Z» :=
 axO.add hA hB (by simpa using h) (axO.zero ..) hb
theorem axO.fold(hA:A≤J)(hB:B≤J)
  (h : axO J (C ⊔ B*«Z») A «Z») (hb : axO J C B «Z») : axO J C A «Z» := by
 obtain⟨r,hr⟩:=h
 have hA':A^(r+1)≤J^(r+1):=Ideal.pow_right_mono hA _
 have hB':B*J^r≤J^(r+1):=by rw[pow_succ'];exact Ideal.mul_mono hB le_rfl
 have hb' : axO (J^(r+1)) (C*J^r) (B*J^r) «Z» := by
  obtain⟨n,hn⟩:=hb
  refine⟨n,?_⟩
  rw[mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
  have hh:=Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
  rw[mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
   simp[mul_add,add_mul,add_comm,add_left_comm]] at hh
  exact hh
 rw[Ideal.sup_mul,mul_right_comm B] at hr
 obtain⟨n,hn⟩:=axO.ayk hA' hB' hr hb'
 rw[←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
 refine⟨r+(r+1)*n,?_⟩
 rw[show r+(r+1)*n+1=(r+1)*(n+1) by rw[mul_add,mul_one];omega]
 exact hn
end
end
end ie4
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]
 {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
section
def rows(q:ℕ→R)(n:ℕ):=Ideal.span (q '' (Set.Iio n))
theorem ayz(q:ℕ→R)(hi:i<n):q i∈rows q n:=
 Ideal.subset_span ⟨i,hi,rfl⟩
theorem ayC(hh:∀i,h i∈D)(n:ℕ):rows h n≤D:=by
 apply Ideal.span_le.mpr
 rintro _ ⟨i,_,rfl⟩
 exact hh i
theorem ayD(q:ℕ→R):rows q 0= ⊥ := by
 simp[rows]
def convolution(q h:ℕ→R)(n:ℕ):= ∑i∈range (n+1),q i*h (n-i)
theorem edge(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hc:convolution q h (i+j)∈C):
  q i*h j∈C⊔rows q i*D⊔J*rows h j:=by
 let A:=C⊔rows q i*D⊔J*rows h j
 have hs: ∑a∈(range (i+j+1)).erase i,q a*h (i+j-a)∈A:=by
  apply Submodule.sum_mem
  intro a ha
  obtain⟨hne,ha⟩:=mem_erase.mp ha
  have hm:=mem_range.mp ha
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_mul
     (ayz q hl) (hh _)))
  · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (ayz h (by omega)))
 have hu:convolution q h (i+j)∈A:=Ideal.mem_sup_left (Ideal.mem_sup_left hc)
 rw[convolution,←sum_erase_add _ _ (show i∈range (i+j+1) from mem_range.mpr (by omega)),
  Nat.add_sub_cancel_left] at hu
 exact(add_mem_cancel_left hs).mp hu
theorem ayA(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hc:convolution q h (i+j)∈C):
  rows q (i+1)*rows h (j+1)≤C⊔rows q i*D⊔J*rows h j:=by
 change Submodule.span R (q '' (Set.Iio _))*Submodule.span R (h '' (Set.Iio _))≤_
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
 change a< i+1 at ha
 change b<j+1 at hb
 by_cases h1:a=i
 · subst a
   by_cases h2:b=j
   · subst b
     exact edge hq hh hc
   · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (ayz h (by omega)))
 · exact Ideal.mem_sup_left (Ideal.mem_sup_right
    (Ideal.mul_mem_mul (ayz q (by omega)) (hh _)))
end
section
theorem axO.extend (hA : A ≤ J) (hD : D ≤ «Z» ⊔ F) (hF : J*F ≤ C)
  (h : axO J C A «Z») : axO J C A D := by
 obtain⟨r,hr⟩:=h
 refine⟨r,(Ideal.mul_mono le_rfl hD).trans ?_⟩
 rw[Ideal.mul_sup]
 refine sup_le hr ?_
 have hh:=Ideal.mul_mono (Ideal.pow_right_mono hA (r+1)) (le_refl F)
 rw[pow_succ' J,mul_right_comm J] at hh
 exact hh.trans (Ideal.mul_mono hF le_rfl)
theorem ayB(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hd:D≤rows h m⊔F)(hf:J*F≤C)
  (hc:∀i<n,∀j<m,convolution q h (i+j)∈C):
  axO J C (rows q n) D:=by
 induction n with
 | zero=>rw[ayD];exact axO.bot ..
 | succ n ih=>
  have hN:=ih (fun i hi=>hc i (by omega))
  apply axO.fold (ayC hq _) (ayC hq _) _ hN
  apply axO.extend (ayC hq _) hd (hf.trans le_sup_left)
  suffices ∀j≤ m,axO J (C⊔rows q n*D) (rows q (n+1)) (rows h j)
    from this m le_rfl
  intro j hj
  induction j with
  | zero=>rw[ayD];exact axO.zero ..
  | succ j ih=>
   exact axO.row (ayC hq _) (ayA hq hh (hc _ (by omega) _ hj))
    (ih (by omega))
end
end
section
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{Q H:ℕ→MvPolynomial σ E}
theorem axW(hq:∀i,Q i∈J)(hh:∀i,H i∈D)
  (hd:D≤rows H 4⊔(P⊔D^2))(hj:J≤P⊔rows Q n⊔D*J)
  (hi:I≤P⊔D*J)
  (hc:∀i<n,∀j<4,convolution Q H (i+j)∈P⊔I⊔D^2*J):
  ∃l:ℕ,awN P D (D*J^(l+1)) (I*J^l):=by
 have hf:J*(P⊔D^2)≤P⊔I⊔D^2*J:=by
  rw[Ideal.mul_sup,mul_comm J (D^2)]
  exact sup_le_sup (Ideal.mul_le_right.trans le_sup_left) le_rfl
 obtain⟨l,hl⟩:=ayB hq hh hd hf hc
 have hgen:awN P D J (rows Q n):=
  ⟨hj,(ayC hq _).trans le_sup_right⟩
 have he:=(hgen.pow (l+1)).left D
 rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc (D^2),←pow_succ',sq D,
  mul_assoc D,mul_comm _ D] at hl
 refine⟨l,?_,?_⟩
 · refine he.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
   exact hl.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) le_rfl)
 · have hv:=awP hi (J^l)
   rw[mul_comm _ I,mul_left_comm _ D,←pow_succ] at hv
   exact hv
end
section
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
section
theorem ax2(h:∀i,p.coeff i∈V)(c:E):
  eval (MvPolynomial.C c) p∈V:=by
 rw[eval_eq_sum_range]
 apply Submodule.sum_mem
 intro j _
 rw[←map_pow,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
 exact V.smul_mem _ (h _)
theorem ax1(h:∀i,p.coeff i∈J)(c:E):
  eval (MvPolynomial.C c) p∈J:=by
 rw[eval_eq_sum_range]
 exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ (h _)
theorem ax0{κ:Type}{a:κ→E}{s:Finset κ}
  (ha:Function.Injective a)(hs:p.natDegree<s.card)(i:ℕ):
  p.coeff i∈axK (fun j=>eval (MvPolynomial.C (a j)) p) s:=by
 let W:=(axK (fun j=>eval (MvPolynomial.C (a j)) p) s).restrictScalars E
 change p.coeff i∈W
 by_contra hi
 obtain⟨L,hL,hL'⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
 let Q:=ofFn s.card (fun j=>L (p.coeff j))
 have hQ:Q.natDegree<s.card:=ofFn_natDegree_lt (by omega) _
 have hco (j:ℕ) (hj:j<s.card):Q.coeff j=L (p.coeff j):=
  ofFn_coeff_eq_val_of_lt _ hj
 have hv (j:κ) (hj:j∈s):eval (a j) Q=0:=by
  have hx:eval (MvPolynomial.C (a j)) p∈W:=Ideal.subset_span ⟨j,hj,rfl⟩
  have he:L (eval (MvPolynomial.C (a j)) p)=0:=by
   rw[←Submodule.mem_bot (R:=E),←hL']
   exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
  rw[eval_eq_sum_range' hs,map_sum] at he
  rw[eval_eq_sum_range' hQ,←he]
  apply sum_congr rfl
  intro l hl
  rw[hco l (mem_range.mp hl),←map_pow,mul_comm (p.coeff _),
   ←MvPolynomial.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
 have hne:Q≠0:=by
  intro he
  apply hL
  have hi':i<s.card:=by
   by_contra! h
   exact hL (by rw[coeff_eq_zero_of_natDegree_lt (hs.trans_le h),map_zero])
  rw[←hco i hi',he,coeff_zero]
 exact hQ.not_ge (card_le_natDegree_of_injOn_of_eval_eq_zero hne ha.injOn hv)
theorem axX{R:Type} [CommRing R](P Q:Polynomial R)(i:ℕ):
  (P*Q).coeff i=convolution P.coeff Q.coeff i:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rfl
end
section
def ayn(p q:Polynomial (MvPolynomial σ E)):=
 Submodule.span E (Set.range p.coeff ∪ Set.range q.coeff)
def ayG(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):=
 p-q*w.map MvPolynomial.C
def ahN(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):=
 Submodule.span E (Set.range (ayG p q w).coeff)
theorem ayp(p q:Polynomial (MvPolynomial σ E))(i:ℕ):
  p.coeff i∈ayn p q:=Submodule.subset_span (Or.inl ⟨i,rfl⟩)
theorem ayr(p q:Polynomial (MvPolynomial σ E))(i:ℕ):
  q.coeff i∈ayn p q:=Submodule.subset_span (Or.inr ⟨i,rfl⟩)
theorem ayH(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E)(i:ℕ):
  (ayG p q w).coeff i∈ayn p q:=by
 rw[ayG,coeff_sub,coeff_mul]
 apply sub_mem (ayp _ _ _)
 apply Submodule.sum_mem
 intro a _
 rw[coeff_map,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
 exact(ayn p q).smul_mem _ (ayr _ _ _)
theorem ayI(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):
  ahN p q w≤ayn p q:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨i,rfl⟩
 exact ayH p q w i
theorem aym{w:Polynomial E}:
  awY (ahN p q w)≤J↔ ∀i,(ayG p q w).coeff i∈J:=by
 rw[ahN,aw5,Ideal.span_le,Set.range_subset_iff]
 rfl
theorem ayo(hp:∀i,(ayG p q w).coeff i∈J)
  (hq:∀i,q.coeff i∈A):awY (ayn p q)≤J⊔A:=by
 rw[ayn,aw5,Ideal.span_le,Set.union_subset_iff,Set.range_subset_iff,Set.range_subset_iff]
 refine⟨fun i=> ?_,fun i=>Ideal.mem_sup_right (hq i)⟩
 refine Submodule.mem_sup.mpr ⟨_,hp i,(q*w.map MvPolynomial.C).coeff i,?_,?_⟩
 · rw[coeff_mul]
   exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ (hq _)
 · rw[ayG,coeff_sub,sub_add_cancel]
theorem ayq(hp:∀i,(ayG p q w).coeff i∈P⊔D*awY (ayn p q))
  (hq:∀i,q.coeff i∈A):awY (ayn p q)≤P⊔A⊔D*awY (ayn p q):=by
 rw[sup_right_comm]
 exact ayo hp hq
end
section
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
structure axQ(P:Ideal (MvPolynomial σ E)) (x:σ→E)
  (p q:Polynomial (MvPolynomial σ E))(w:Polynomial E)
  (L:MvPolynomial σ E)(H:ℕ→MvPolynomial σ E)(n:ℕ):Prop where
 small:q.natDegree≤106531
 bound:(ayG p q w).natDegree<n
 long:106535≤n
 akE:MvPolynomial.eval x L≠0
 acv:∀i,H i∈afE x 1
 cover:afE x 1≤rows H 4⊔(P⊔(afE x 1)^2)
 clear:∀i<n,L*(ayG p q w).coeff i-convolution q.coeff H i∈P
theorem axS(hL:MvPolynomial.eval x L≠0)
  (hg:g∈J)(he:L*g∈P⊔afE x 1*J):
  g∈P⊔afE x 1*J:=by
 let c:MvPolynomial σ E:=MvPolynomial.C ((MvPolynomial.eval x L)⁻¹)
 have hc:1-c*L∈afE x 1:=by
  rw[afF,MvPolynomial.aeval_eq_eval]
  simp[c,hL]
 have hh:=add_mem (Ideal.mul_mem_left _ c he)
  (Ideal.mem_sup_right (Ideal.mul_mem_mul hc hg))
 rwa[sub_mul,one_mul,mul_assoc,add_comm,sub_add_cancel] at hh
section
variable(h:axQ P x p q w L H n)
include h
theorem axQ.inside(i:ℕ):
  (ayG p q w).coeff i∈P⊔afE x 1*awY (ayn p q):=by
 by_cases hi:i<n
 · apply axS h.akE (aw1 (ayH p q w i))
   have hc:convolution q.coeff H i∈afE x 1*awY (ayn p q):=by
    rw[mul_comm]
    exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_mul
     (aw1 (ayr p q j)) (h.acv _)
   exact Submodule.mem_sup.mpr ⟨_,h.clear i hi,_,hc,sub_add_cancel _ _⟩
 rw[coeff_eq_zero_of_natDegree_lt (h.bound.trans_le (le_of_not_gt hi))]
 exact zero_mem _
theorem axQ.point:
  ∃l U,U≤ayn p q∧awN P (afE x 1)
   (afE x 1*awY (ayn p q)^(l+1)) (awY U*awY (ayn p q)^l):=by
 have hr (i:ℕ):q.coeff i∈rows q.coeff 106532:=by
  by_cases hi:i<106532
  · exact ayz _ hi
  rw[coeff_eq_zero_of_natDegree_lt (by have:=h.small;omega)]
  exact zero_mem _
 have hh:=ayq h.inside hr
 obtain⟨l,hl⟩:=axW (fun i=>aw1 (ayr p q i))
  h.acv h.cover hh (aym.mpr h.inside)
  (fun i hi j hj=>by
   have ht:i+j<n:=by have:=h.long;omega
   apply Ideal.mem_sup_left
   have hm:(ayG p q w).coeff (i+j)∈awY (ahN p q w):=
    aw1 (Submodule.subset_span ⟨_,rfl⟩)
   have he:L*(ayG p q w).coeff (i+j)-(L*(ayG p q w).coeff (i+j)-convolution q.coeff H (i+j))∈P⊔awY (ahN p q w):=sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ L hm))
    (Ideal.mem_sup_left (h.clear _ ht))
   rwa[sub_sub_cancel] at he)
 exact⟨l,_,ayI p q w,hl⟩
end
variable{ρ:K →+* E}{v:E}
def ax3(ρ:K →+* E)(v:E)(q:Polynomial (MvPolynomial σ E))(i:I):=
 eval (MvPolynomial.C (ak0 ρ v i)) q
theorem aye
  (h:axQ P x p q (translate ρ v (f.g z)) L H n)
  (i:I)(hi:i∈f.akR z)
  (hc:ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  ax3 ρ v q i∈P⊔afE x 1*awY (ayn p q):=by
 let a:=ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
 have ha:a≠0:=sub_ne_zero.mpr fun h'=>
  f.ayh.mp hi (ρ.injective h'.symm)
 have he:=ax1 h.inside (ak0 ρ v i)
 rw[ayG,eval_sub,eval_mul,eval_map_apply,ak0,al3] at he
 have hh:ax3 ρ v q i*MvPolynomial.C a∈P⊔afE x 1*awY (ayn p q):=by
  have ht:=sub_mem he (Ideal.mem_sup_left hc)
  simp only[ax3,ak0] at ht ⊢
  unfold a
  rw[map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
  rwa[sub_sub_sub_cancel_left] at ht
 have hu:=Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
 rwa[mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem ayf(ht:T⊆f.aaR)
  (hh:∀z∈T,∃L H,axQ P (u z) p q (translate ρ v (f.g z)) L H n)
  (hc:∀i,ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  Sites f P (ayn p q) T u (ax3 ρ v q):=by
 refine⟨ht,fun i=>ax2 (ayr p q) _,?_,?_,?_⟩
 · intro z hz c hc
   obtain⟨L,H,h⟩:=hh z hz
   have hd:q.natDegree<c.card:=lt_of_le_of_lt h.small hc
   exact ayq h.inside (ax0 (ak1 ρ v) hd)
 · intro z hz i hi
   obtain⟨L,H,h⟩:=hh z hz
   exact aye h i hi (hc i)
 · intro z hz
   obtain⟨L,H,h⟩:=hh z hz
   exact h.point
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:aeH E σ}{d:Derivation ℤ E E}
def ayv(M:aeH E σ)(d:Derivation ℤ E E)(w:Polynomial E)
  (n i:ℕ):MvPolynomial σ E:=
 if i<n then M.D^(n-i)*M.flow d i-M.D^n*MvPolynomial.C (w.coeff i) else 0
theorem ayx(hw:∀i<n,
  MvPolynomial.eval x (M.flow d i)=(MvPolynomial.eval x M.D)^i*w.coeff i)
  (i:ℕ):ayv M d w n i∈afE x 1:=by
 unfold ayv
 split_ifs with hi
 · rw[afF,MvPolynomial.aeval_eq_eval,map_sub,map_mul,map_mul,map_pow,map_pow,
    MvPolynomial.eval_C,hw i hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,sub_self]
 · exact zero_mem _
theorem ayw(hd:π M.D≠0)(w:Polynomial E)
  (i:ℕ)(hi:i<n):
  π (ayv M d w n i)=(π M.D)^n *
   ((anG π M.D (M.flow d) n).coeff i-π (MvPolynomial.C (w.coeff i))):=by
 rw[ayv,ite_eq_left hi,map_sub,map_mul,map_pow,map_mul,map_pow,
  anH hd (M.flow d) _ hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,mul_sub]
theorem axT(hd:π M.D≠0)(w:Polynomial E)(i:ℕ)(hi:i<n)
  (h:π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i):
  M.D^n*(ayG p q w).coeff i -
   convolution q.coeff (ayv M d w n) i∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_pow,ayG,coeff_sub,map_sub,h,
  axX,axX,convolution,convolution,convolution,map_sum,map_sum,
  ←sum_sub_distrib,mul_sum]
 apply sum_congr rfl
 intro j hj
 rw[map_mul,map_mul,ayw hd w _ (by omega:i-j<n),coeff_map,coeff_map]
 ring
structure axN(P:Ideal (MvPolynomial σ E)) (x:σ→E)
  (M:aeH E σ)(d:Derivation ℤ E E)(w:Polynomial E)(n:ℕ):Prop where
 amB:afE x 1≤rows (ayv M d w n) 4⊔(P⊔(afE x 1)^2)
theorem axR(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:axN (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤242912)(hq:q.natDegree≤106531)(hw':w.natDegree≤136659)
  (hn:243190<n):
  axQ (RingHom.ker π) x p q w (M.D^n) (ayv M d w n) n:=by
 refine⟨hq,?_,by omega,?_,ayx hw,hc.amB,fun i hi=>
  axT hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤136659:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 3) E)}{g:MvPolynomial (Fin 3) E}
 {x:Fin 3→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 3→E}
 {V U:Submodule E (MvPolynomial (Fin 3) E)}{z y:K}{F:I→MvPolynomial (Fin 3) E}
variable{p q:Polynomial (MvPolynomial (Fin 3) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 3) E}{H:ℕ→MvPolynomial (Fin 3) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 3) E →+* G}
 {M:aeH E (Fin 3)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
section
variable{δ:Derivation ℤ G G}{a₀:Fin 3}
theorem Orbit.ayy(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(i:ℕ)(hi:i<n):
  δ^[i] (π (MvPolynomial.X M.value)) =
   (i.factorial:G)*(anG π M.D (M.flow d) n).coeff i:=by
 induction i with
 | zero=>
  rw[Function.iterate_zero_apply,coeff_zero_eq_eval_zero,anI _ _ _ hi,
   aeH.flow,Nat.factorial_zero,Nat.cast_one,one_mul]
 | succ i ih=>
  have hh:=atE.auO.mp (h.horizontal hc) i (by omega)
  rw[Function.iterate_succ_apply',ih (by omega),Derivation.leibniz,
   Derivation.map_natCast,hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
   smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  ring
theorem Orbit.ayj(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(hi:a₀.val<n)
  (ho:π (MvPolynomial.X a₀)=δ^[a₀.val] (π (MvPolynomial.X M.value)))
  (hx:x∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hu:MvPolynomial.eval x M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i):
  offset x a₀∈rows (ayv M d w n) 4⊔(RingHom.ker π⊔(afE x 1)^2):=by
 let c:=MvPolynomial.C (σ:=Fin 3) (a₀.val.factorial:E)
 let p:=M.D^n*MvPolynomial.X a₀-c*(M.D^(n-a₀.val)*M.flow d a₀.val)
 have hp:p∈RingHom.ker π:=by
  have he:π c=(a₀.val.factorial:G):=by
   unfold c
   rw[map_natCast,map_natCast]
  rw[RingHom.mem_ker]
  unfold p
  rw[map_sub,map_mul,map_pow,map_mul,he,map_mul,map_pow,
   anH h.denom (M.flow d) _ hi,←mul_assoc ((π M.D)^(n-a₀.val)),
   ←pow_add,Nat.sub_add_cancel hi.le,ho,h.ayy hc _ hi,sub_eq_zero]
  ring
 have hv:MvPolynomial.eval x p=0:=by
  rw[←MvPolynomial.aeval_eq_eval];exact hx p hp
 have he:x a₀=(a₀.val.factorial:E)*w.coeff a₀.val:=by
  unfold p c at hv
  rw[map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,MvPolynomial.eval_X,
   MvPolynomial.eval_C,hw _ hi,←mul_assoc ((MvPolynomial.eval x M.D)^(n-a₀.val)),
   ←pow_add,Nat.sub_add_cancel hi.le,mul_left_comm (a₀.val.factorial:E),sub_eq_zero] at hv
  exact mul_left_cancel₀ (pow_ne_zero _ hu) hv
 rw[←sup_assoc,sq]
 apply axS (L:=M.D^n) (by rw[map_pow];exact pow_ne_zero _ hu) (apq _ _)
 apply Ideal.mem_sup_left
 rw[show M.D^n*offset x a₀=c*ayv M d w n a₀.val+p by
  unfold offset p c;rw[ayv,ite_eq_left hi,he,map_mul];ring]
 exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (ayz _ (lt_trans a₀.isLt (by decide:3<4)))))
  (Ideal.mem_sup_right hp)
def afX(π:MvPolynomial (Fin 3) E →+* G)(M:aeH E (Fin 3))
  (δ:Derivation ℤ G G)(x:Fin 3→E):Prop:=
 ∀A:Ideal (MvPolynomial (Fin 3) E),RingHom.ker π≤A→(afE x 1)^2≤A →
  (∀i:Fin 3,π (MvPolynomial.X i)=δ^[i.val] (π (MvPolynomial.X M.value)) →
   offset x i∈A)→afE x 1≤A
theorem Orbit.covers(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(hn:4≤n)
  (hx:x∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hu:MvPolynomial.eval x M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hs:afX π M δ x):axN (RingHom.ker π) x M d w n:=
 ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
  (fun i hi=>h.ayj hc (i.isLt.trans_le (by omega)) hi hx hu hw)⟩
end
section
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
section
theorem Fractions.finite_set(h:Fractions π)(s:Finset G):
  ∃c:G,c≠0∧ ∀a∈s,∃p,π p=c*a:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_ne_zero,by simp⟩
 | @insert a s ha ih=>
  obtain⟨c,hc,hs⟩:=ih
  obtain⟨p,q,hq,hp⟩:=h a
  obtain⟨e,b,hb,he⟩:=h c
  refine⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact⟨e*p,by rw[map_mul,he,hp];ring⟩
  obtain⟨r,hr⟩:=hs x hx
  exact⟨b*r*q,by rw[map_mul,map_mul,hr];ring⟩
theorem ax9(h:∀a∈A₀.support.image A₀.coeff, ∃p,π p=c₀*a):
  ∃p:Polynomial (MvPolynomial (Fin 3) E),p.natDegree≤A₀.natDegree ∧
   p.map π=C c₀*A₀:=by
 choose! q hq using h
 let p:= ∑i∈A₀.support,monomial i (q (A₀.coeff i))
 refine⟨p,?_,?_⟩
 · unfold p
   apply natDegree_sum_le_of_forall_le
   exact fun i hi=>(natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
 ext i
 rw[coeff_map,coeff_C_mul]
 unfold p
 rw[finsetSum_coeff]
 by_cases hi:i∈A₀.support
 · rw[sum_eq_single_of_mem i hi]
   · rw[coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
   · exact fun j _ hj=>by rw[coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
 · rw[sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
   intro j hj
   rw[coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he:j=i=>hi (he ▸ hj))]
structure axP(π:MvPolynomial (Fin 3) E →+* G)
  (p q:Polynomial (MvPolynomial (Fin 3) E))(A B:Polynomial G)(c:G):Prop where
 unit:c≠0
 left:p.map π=C c*A
 right:q.map π=C c*B
 ayt:p.natDegree≤A.natDegree
 ayu:q.natDegree≤B.natDegree
theorem Fractions.ayd(h:Fractions π)(A B:Polynomial G):
  ∃p q c,axP π p q A B c:=by
 obtain⟨c,hc,he⟩:=h.finite_set (A.support.image A.coeff ∪ B.support.image B.coeff)
 obtain⟨p,hp,hp'⟩:=ax9 (A₀:=A) (fun _ hx=>he _ (mem_union_left _ hx))
 obtain⟨q,hq,hq'⟩:=ax9 (A₀:=B) (fun _ hx=>he _ (mem_union_right _ hx))
 exact⟨p,q,c,hc,hp',hq',hp,hq⟩
namespace afV
variable(r:afV π b ρ v M d n s)
def tp:=taylor (af4 π v) r.num
def tq:=taylor (af4 π v) r.den
theorem ayE:
  Polynomial.X^n∣r.tp-r.tq*anG π M.D (M.flow d) n:=by
 let U:=anG π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair.A+row π ρ v U b.R b.S*r.pair.B):=by
  simp only[tp,tq,num,den,Duo.akS,Duo.akT,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.adO _
theorem ayF(i:I):
  eval (af4 π (ak0 ρ v i)) r.tp =
   eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,ak0,map_sub,sub_add_cancel]
 change eval (((af4 π).comp ρ) (P1.node i)) _ =
  eval (((af4 π).comp ρ) (P1.node i)) _*((af4 π).comp ρ) (f.r i)
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem aya(h:axP π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.ayE i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem ayb(h:axP π p q r.tp r.tq c₀)(i:I):
  ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,ax3,ax3,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (af4 π (ak0 ρ v i)) r.tp -
  c₀*eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i))=0
 rw[r.ayF,mul_assoc,sub_self]
theorem agI{a₀:Fin 3}(h:axP π p q r.tp r.tq c₀)
  (hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤2*f.gap)(hn:243190<n):
  Sites f (RingHom.ker π) (ayn p q) T u (ax3 ρ v q):=by
 have hphy:=r.awu hjet.constant hjet.unit hjet.ae6 (by omega:0<n) hs
 have hp:p.natDegree≤242912:=h.ayt.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤106531:=h.ayu.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply ayf (n:=n) hjet.inside _ (r.ayb h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (aoQ hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤136659:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (f.anE (hjet.inside hz))
 exact⟨_,_,axR (hreg z hz) r.orbit.denom hw ho (r.aya h) hp hq hw' hn⟩
end afV
end
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{W:Submodule E G}
theorem axV(k E:Type)[Field k][Field E][Algebra k E]
  [Algebra k G][Algebra E G][IsScalarTower k E G](A B:Polynomial G)(n:ℕ):
  Module.finrank E ↥(avd E A B^n:Submodule E G)≤af9 k A B n:=by
 rw[af9,avd,avd,Submodule.span_pow,Submodule.span_pow]
 apply Submodule.finrank_span_le_finrank_span
 induction n with
 | zero=>rw[pow_zero];exact Set.finite_singleton _
 | succ n ih=>rw[pow_succ];exact ih.mul (aud A B)
theorem ays
  (θ:MvPolynomial (Fin 3) E →ₐ[E] G)(c:G)
  (h:∀p∈V,c*θ p∈W)(n:ℕ):
  ∀p∈V^n,c^n*θ p∈W^n:=by
 induction n with
 | zero=>
  intro p hp
  rw[pow_zero] at hp
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hp
  rw[pow_zero,pow_zero,one_mul,θ.commutes]
  exact Submodule.mem_one.mpr ⟨a,rfl⟩
 | succ n ih=>
  intro p hp
  rw[pow_succ] at hp
  refine Submodule.mul_induction_on hp (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
  · rw[pow_succ,pow_succ,map_mul,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (ih _ ha) (h _ hb)
  · rw[map_add,mul_add];exact add_mem ha hb
theorem ax5(h:∀i,A₀.coeff i∈W)
  (v:Polynomial E)(i:ℕ):
  ((v.map (algebraMap E G))*A₀).coeff i∈W:=by
 rw[coeff_mul]
 apply Submodule.sum_mem
 intro j _
 rw[coeff_map,←Algebra.smul_def]
 exact W.smul_mem _ (h _)
theorem ax6(h:∀i,A₀.coeff i∈W)(v:E)(i:ℕ):
  (taylor (algebraMap E G v) A₀).coeff i∈W:=by
 rw[taylor_coeff,eval_eq_sum_range]
 apply Submodule.sum_mem
 intro j _
 rw[hasseDeriv_coeff,←map_pow,mul_comm,←Algebra.smul_def]
 apply W.smul_mem
 rw[←map_natCast (algebraMap E G),←Algebra.smul_def]
 exact W.smul_mem _ (h _)
theorem ayi(A B:Polynomial G)(p q:Polynomial K)
  (ρ:K →+* E)(v:E)(i:ℕ):
  (taylor (algebraMap E G v)
   (p.map ((algebraMap E G).comp ρ)*A+q.map ((algebraMap E G).comp ρ)*B)).coeff i ∈
   avd E A B:=by
 apply ax6
 intro j
 rw[coeff_add,←Polynomial.map_map,←Polynomial.map_map]
 exact add_mem (ax5 (fun l=>Submodule.subset_span (Or.inl ⟨l,rfl⟩)) _ _)
  (ax5 (fun l=>Submodule.subset_span (Or.inr ⟨l,rfl⟩)) _ _)
end
section
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 3) E →ₐ[E] G}
 {a₀:Fin 3}
theorem Sites.cover(h:Sites f (RingHom.ker θ.toRingHom) V T u F)
  (h0:∃p∈V,θ p≠0)
  (hc:c₀≠0)(hw:∀p∈V,c₀*θ p∈avd E A₀ B₀):
  anK (RingHom.ker θ.toRingHom) T u (af9 k A₀ B₀):=by
 obtain⟨l,hl⟩:=h.separate
 refine⟨l,fun t n hn=> ?_⟩
 let L:=(LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
 have hk:LinearMap.ker L≤(RingHom.ker θ.toRingHom).restrictScalars E:=by
  intro p hp
  change c₀^n*θ p=0 at hp
  exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
 have hr:FiniteDimensional E ↥(avd E A₀ B₀^n:Submodule E G):=
  atz.awL _ _ _ _
 obtain⟨W,hW,hb,hh⟩:=(hl t n hn).smaller hk (ays θ c₀ hw n)
 refine⟨_,W,?_,hW,hb.trans (axV k E _ _ n),hh⟩
 obtain⟨p,hp,he⟩:=h0
 intro h'
 exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
  (h' (Ideal.pow_mem_pow (aw1 hp) _)))
namespace afV
variable(r:afV θ.toRingHom b ρ v M d n s)
theorem ayc(h:axP θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈ayn p q,c₀⁻¹*θ g∈avd E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change ayn p q≤(avd E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.akS,av1]
   exact ayi _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.akT,av1]
   exact ayi _ _ _ _ _ _ _
theorem axY(hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤2*f.gap)(hn:243190<n):
  anK (RingHom.ker θ.toRingHom) T u (af9 k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.ayd r.tp r.tq
 apply(r.agI h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.ayc h)
 refine⟨q.coeff 0,ayr p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.ae6 (by omega))
end afV
end
section
variable{a₀:Fin 3}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem afV.covered(r:afV π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,af4 π (κ c)=algebraMap k₀ G c)
  (hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤2*f.gap)(hn:243190<n):
  anK (RingHom.ker π) T u (af9 k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(af4 π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 3) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact afV.axY (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
end
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Fintype σ]{s v l k n p t:ℕ}
 {P:Ideal (MvPolynomial σ E)}{H F g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{B:Box σ}{c:ℚ}{r:ℕ}
 {D:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
structure af2(B:Box σ) (s v:ℕ) (g:MvPolynomial σ E) (k:ℕ):Prop where
 first:abo B.S (k*s) g
 second:abo B.T (k*v) g
omit [Fintype σ] in
theorem af2.mono(h:af2 B s v g k)(hn:k≤n):af2 B s v g n:=
 ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩
theorem af2.allowed(h:af2 B s v g k)(hl:0<l)
  (ha:l*s≤B.a)(hb:l*v≤B.b):
  anJ (B.aeX E) g ((k:ℚ)/l):=
 ⟨l,k,hl,B.power h.first h.second ha hb,by rw[mul_div_cancel₀ _ (by positivity)]⟩
theorem agO{W:σ→ℕ}(hw:∀i,W i≤k)(g:MvPolynomial σ E):
  abo W (g.totalDegree*k) g:=by
 have he:=(abo.acJ (le_refl g.totalDegree)).scale k
 rw[mul_comm]
 exact he.avs W (by simpa using hw)
structure afQ(B:Box σ) (P:Ideal (MvPolynomial σ E)) (T:Finset J) (u:J→σ→E)
  (s v l:ℕ)(c:ℚ)(r:ℕ):Prop where
 prime:P.IsPrime
 dim_eq:dim P=2
 agI:∀z∈T,u z∈zeroLocus E P
 scale:0<l
 left:l*s≤B.a
 right:l*v≤B.b
 pos:0≤c
 avr:aeR (B.aeX E) P T u (fun _=>1) 1 c
 agd:¬ Cap (load P T u (fun _=>1)) 2
  (c*((r:ℚ)/l)*coeff (B.aeX E) P 2)
namespace afQ
variable(h:afQ B P T u s v l c r)
include h
theorem contains(hg:af2 B s v g k)
  (ht:0<t)(hk:k≤t*r)(hv:∀z∈T,g∈afE (u z) t):
  g∈P:=by
 by_contra hm
 apply h.agd
 refine h.avr.uniform (d:=2) h.pos (by decide) le_rfl h.prime h.dim_eq hm
  (hg.allowed h.scale h.left h.right) (fun z hz=>Ideal.mem_sup_right (hv z hz)) ht ?_
 rw[mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
  (by positivity)) h.pos
theorem agJ(hg:af2 B s v g k)
  (ht:0<t)(hk:k+n≤t*r)(hv:∀z∈T,g∈afE (u z) t)
  (hd:∀z∈T,Tangent D (afE (u z) t))
  (hstep:∀{a f},af2 B s v f a→af2 B s v (D f) (a+1)):
  af1 D P n g:=by
 intro i hi
 have hi':af2 B s v (D^[i] g) (k+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>rw[Function.iterate_succ_apply'];exact hstep ih
 exact h.contains hi' ht (by omega) (fun z hz=>(hd z hz).agJ (hv z hz) n i hi)
end afQ
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ][Nonempty σ]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{B:Box σ}
theorem Box.ax4(hq:∀i,q*B.S i≤B.a)(hv:∀i,q*B.T i≤B.b)
  (n:ℕ)(P:Ideal (MvPolynomial σ E)):
  affineHilbertFunction P (n*q)≤affineHilbertFunction ((B.aeX E).pull P) n:=by
 let L:=((B.aeX E).factor P).toLinearMap.domRestrict
  (quotientDegreeLE ((B.aeX E).pull P) n)
 have he:quotientDegreeLE P (n*q)≤LinearMap.range L:=by
  intro p hp
  obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hp
  have hw (W:σ→ℕ) (c:ℕ) (h:∀i,q*W i≤c):
    abo W (c*n) g:=by
   let m:=univ.sup W
   apply(agO (k:=m) (fun i=>le_sup (f:=W) (mem_univ i)) g).mono
   have hm:q*m≤c:=by
    obtain⟨j,_,hj⟩:=Finset.exists_mem_eq_sup univ univ_nonempty W
    unfold m
    rw[hj]
    exact h j
   exact(Nat.mul_le_mul_right m hg).trans (by
    rw[mul_assoc,mul_comm n];exact Nat.mul_le_mul_right _ hm)
  obtain⟨Q,hQ,hh⟩:=B.lift (hw _ _ hq) (hw _ _ hv)
  exact⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,by
   change Ideal.Quotient.mk P ((B.aeX E).afH Q)=_
   rw[hh]⟩
 exact(Submodule.finrank_mono he).trans L.finrank_range_le
theorem Box.agk(hp:0<q)(hq:∀i,q*B.S i≤B.a)(hv:∀i,q*B.T i≤B.b)
  (hd:dim P=d):
  (affineHilbertPolynomial P).leadingCoeff*(q:ℚ)^d≤coeff (B.aeX E) P d:=by
 by_contra! ht
 obtain⟨c,hc,hc'⟩:=exists_between ht
 have hl:c/(q:ℚ)^d<(affineHilbertPolynomial P).coeff d:=by
  rw[div_lt_iff₀ (by positivity)]
  rwa[Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=d from hd] at hc'
 let U:=(B.aeX E).pull P
 have hh:Cap (affineHilbertFunction U) d (coeff (B.aeX E) P d):=
  ⟨_,((B.aeX E).dimension P).trans_le hd.le,le_rfl,
   (eventually_eval_affineHilbertPolynomial U).mono fun _ h=>h.ge⟩
 obtain⟨N,hN⟩:=eventually_atTop.mp (apk hd hl)
 obtain⟨n,hn,he⟩:=((eventually_ge_atTop N).and (hh.strict hc)).exists
 have h':=hN (n*q) (hn.trans (Nat.le_mul_of_pos_right n hp))
 rw[Nat.cast_mul,mul_pow,←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h'
 have hs:(affineHilbertFunction P (n*q):ℚ)≤affineHilbertFunction U n:=by
  exact_mod_cast Box.ax4 hq hv n P
 exact h'.not_ge (hs.trans he.le)
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable{E F:Type} [Field E][Field F]{k:Type} [Field k]
variable{P I J D A:Ideal (MvPolynomial (Fin 3) E)}
variable{R Q H G:MvPolynomial (Fin 3) E}{x:Fin 3→E}
variable{n m i l s v a w b e y:ℕ}{c:ℚ}
variable{f:Family}{ι:K →+* E}{u:E}{d:Derivation ℤ E E}{j:K→Fin 3→E}
variable{T S:Finset K}{B:Box (Fin 3)}{r:aeQ}{basis:f.Basis}
variable{φ:MvPolynomial (Fin 3) E →+* F}
section
theorem apB(hx:x∈zeroLocus E P)(hH:H∈P)
  (hs:eval x (pderiv 2 H)≠0)(hp:P≤A)(h₂:(afE x 1)^2≤A)
  (ha:∀i:Fin 2,offset x i.castSucc∈A):afE x 1≤A:=by
 have hv:eval x H=0:=by rw[←aeval_eq_eval];exact hx H hH
 have he (i:Fin 3) (hi:i≠2):offset x i∈A:=by
  have hi':i.val<2:=by omega
  exact ha ⟨i.val,hi'⟩
 apply agw
 intro i
 by_cases hi:i=2
 · subst i
   have hl:=apg 2 he h₂ H
   rw[hv,map_zero,sub_zero] at hl
   have hh:=Ideal.sub_mem _ (hp hH) hl
   rw[sub_sub_cancel] at hh
   have hd:=Ideal.mul_mem_left _ (C ((eval x (pderiv 2 H))⁻¹)) hh
   rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
 · exact he i hi
theorem ie9(hx:x∈zeroLocus E P)(hH:H∈P)
  (hs:eval x (pderiv 2 H)≠0):afW P x 2 0:=by
 let L:=[offset x 0,offset x 1]
 have hg:∀i:Fin 2,offset x i.castSucc∈an1 L:=by
  intro i
  apply an3 le_rfl
  fin_cases i<;>simp[L,Fin.castSucc]
 refine⟨L,rfl,?_,?_⟩
 · simp only[L,an1,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨apq _ _,apq _ _,bot_le⟩
 rw[pow_zero,mul_one,pow_one]
 exact apB hx hH hs (le_sup_left.trans le_sup_left) le_sup_right
  (fun i=>Ideal.mem_sup_left (Ideal.mem_sup_right (hg i)))
def axc(x:Fin 3→E):MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 3) E:=
 aeval (fun i:Fin 2=>offset x i.castSucc)
theorem axd(x:Fin 3→E)(i:Fin 2):
  axc x (MvPolynomial.X i)= offset x i.castSucc:=by simp[axc]
theorem axe(hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P):
  ∃p:MvPolynomial (Fin 2) E,p≠0∧p.coeff 0=0∧axc x p∈P:=by
 have he:=baw.baA.ie7 (axc x) hp
 have hn:¬ P.comap (axc x)≤ ⊥ := by
  intro h
  rw[bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
  simp[hd] at he
 have hb:∃p:MvPolynomial (Fin 2) E,p≠0∧axc x p∈P:=by
  by_contra! h
  apply hn
  intro p hm
  rw[Ideal.mem_bot]
  exact by_contra fun hn'=>h p hn' hm
 obtain⟨p,hp',hm⟩:=hb
 refine⟨p,hp',?_,hm⟩
 have hh:(aeval x).comp (axc x)=aeval (0:Fin 2→E):=by
  ext i
  simp[axc,offset]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
 exact hx _ hm
end
section
theorem dQo[Infinite E](hp:P.IsPrime)(hd:dim P=1)
  (hx:x∈zeroLocus E P)(hH:H∈P)
  (hs:eval x (pderiv 2 H)≠0):∃e,afW P x 1 e:=by
 obtain⟨p,hp',h0,hm⟩:=axe hp hd hx
 obtain⟨e,v,hv,hv',hl,hr⟩:=aaa.apb hp' h0 1
 let D:=afE x 1
 let z:=offset x 1*C ((v 1)⁻¹)
 have hz:z∈D:=Ideal.mul_mem_right _ _ (apq _ _)
 let w (i:Fin 2):=offset x i.castSucc-z*C (v i)
 let L:=[w 0]
 let B:=an1 L
 have hw (i:Fin 2):w i∈B:=by
  fin_cases i
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · have hh:w 1=0:=by
     change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1)=0
     rw[mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
    change w 1∈B
    rw[hh];exact Ideal.zero_mem _
 have hd' (i:Fin 2):w i∈D:=Ideal.sub_mem _ (apq _ _)
  (Ideal.mul_mem_right _ _ hz)
 refine⟨e,L,rfl,?_,?_⟩
 · simp only[L,an1,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨hd' _,bot_le⟩
 refine aaa.apD hz ?_ (aaa.ao7 (fun i=>by
  rw[axd];exact apq _ _) hm hz (fun i=>by
  rw[axd];exact hw i) hv' hl hr)
 apply apB hx hH hs (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
 intro i
 have hu:offset x i.castSucc∈B⊔Ideal.span {z}:=by
  exact Submodule.mem_sup.mpr ⟨_,hw i,_,
   Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
 exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right:B≤P⊔B) le_rfl) hu)
theorem ie8[Infinite E](hp:P.IsPrime)(hd:dim P=m+1)(hm:m≤1)
  (hx:x∈zeroLocus E P)(hH:H∈P)(hs:eval x (pderiv 2 H)≠0):
  ∃e,afW P x (m+1) e:=by
 rcases (show m=0∨m=1 by omega) with rfl|rfl
 · exact dQo hp hd hx hH hs
 exact⟨0,ie9 hx hH hs⟩
end
section
structure Active(P:Ideal (MvPolynomial (Fin 3) E)) (T:Finset K)
  (j:K→Fin 3→E)(m:ℕ):Prop where
 prime:P.IsPrime
 dimension:dim P=m+1
 range:m≤1
 data:∀z∈T,j z∈zeroLocus E P
 two:1<T.card
theorem Active.agu (h : Active (RingHom.ker φ) T j m)
    (hi : Set.InjOn (fun z => j z 0) (T : Set K)) :
    ∀ a, φ (MvPolynomial.X 0) ≠ af4 φ a := by
  intro a ha
  have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ha
  have he (z : K) (hz : z ∈ T) : j z 0 = a := by
    have h' := h.data z hz _ hx
    rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  exact h.two.not_ge (card_le_one.mpr fun z hz y hy => hi hz hy
    ((he z hz).trans (he y hy).symm))
theorem Active.agB(h:Active P T j m)
  (hj:afR f ι u d j T 2 n)
  (hreg:∀z∈T,(agF d R).Regular d (j z))
  (ht:Tangent ((agF d R).differential d) P)
  (hs:(agF d R).check d basis ι u n r.x∈P)
  (hx:basis.d<r.x)(hn:2*r.x≤n):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial (Fin 3) E →+* F),P=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d R) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.prime
 have hD:φ (agF d R).D≠0:=by
  obtain⟨z,hz⟩:=Finset.card_pos.mp (Nat.zero_lt_of_lt h.two)
  intro he
  apply(hreg z hz).unit
  rw[←aeval_eq_eval]
  exact h.data z hz _ (RingHom.mem_ker.mpr he)
 obtain⟨δ,hδ⟩:=Orbit.agf hh ht hD (by rw[agH,map_mul])
 have hm:=h.agu hj.values
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) hj.constant hj.unit
  hj.char hj.ae6 hm hx hn (RingHom.mem_ker.mp hs)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable{κ₀:K →+* k}
def ie6(m v:ℕ):ℚ:=if m=0 then 45 else 120000000*(v:ℚ)
theorem Active.closed(h:Active P T j m)
  (hj:afR f ι (ν Polynomial.X) d j T 2 n)
  (hreg:∀z∈T,(agF d R).Regular d (j z))
  (ht:Tangent ((agF d R).differential d) P)
  (hs:(agF d R).check d basis ι (ν Polynomial.X) n r.x∈P)
  (hx:basis.d<r.x)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid basis.d)(hgap:r.x≤2*f.gap)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v)(hW:(agF d R).Small Fin.val (2*v))
  (hR:R∈P)(hR':aeU k R)
  (hcut:afO k P ((agF d R).check d basis ι (ν Polynomial.X) n r.x) m):
  Cap (load P T j (fun _=>1)) (m+1)
   (ie6 m v*(MvPolynomial.affineHilbertPolynomial P).leadingCoeff):=by
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hj hreg ht hs hx (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hsee:∀z∈T,afX φ (agF d R) g.deriv (j z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hj rfl hreg hsee h.data hgap (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) (m+1) (4*L*(130000*v:ℚ)^m):=by
  refine g.agG hbase hι hd hj.ae6 hchar hr hgap hn hn' hW
   (fun i hi'=>by omega) (by omega) hR hR' hcut h.dimension
   (e:=2*L) (by change L<2*L;linarith) ?_
  rcases (show m=0∨m=1 by have:=h.range;omega) with rfl|rfl <;>
   push_cast<;>apply le_of_eq<;>ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j z) (m+1) t:=by
  apply ie8 h.prime h.dimension h.range (h.data z hz) hR
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j z) (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 refine hg.mass h.prime h.dimension (by omega) he hu ?_
 change _< ie6 m v*L*_
 rcases (show m=0∨m=1 by have:=h.range;omega) with rfl|rfl
 · norm_num[ie6,Nat.factorial];linarith only[hp]
 norm_num[ie6,Nat.factorial]
 linarith only[show 0<(v:ℚ)*L by positivity]
end
end ie4
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable{E F:Type} [Field E][Field F]{k:Type} [Field k]
variable{P I J D A:Ideal (MvPolynomial (Fin 3) E)}
variable{R Q H G:MvPolynomial (Fin 3) E}{x:Fin 3→E}
variable{n m i l s v a w b e y:ℕ}{c:ℚ}
variable{f:Family}{ι:K →+* E}{u:E}{d:Derivation ℤ E E}{j:K→Fin 3→E}
variable{T S:Finset K}{B:Box (Fin 3)}{r:aeQ}{basis:f.Basis}
variable{φ:MvPolynomial (Fin 3) E →+* F}
theorem ifq{τ:Type} [Finite τ]{L:Embedding E (Fin 3) τ}
  (hp:P.IsPrime)(hd:dim P=1)(hi:Set.InjOn j (T:Set K))
  (h:¬ Cap (load P T j (fun _=>1)) 1 (a*coeff L P 1))
  (he:L.lifts G s)(hl:s<a*l)(hv:∀z∈T,G∈afE (j z) l):
  G∈P:=by
 by_contra hn
 have heq:volume (L.pull P) (T.image (L.image ∘ j))=load P T j (fun _=>1):=by
  rw[aph hi,←Finset.image_image,L.volume_eq]
  congr 2
  exact Subsingleton.elim _ _
 obtain⟨n,hn'⟩:=aaa.am8 h l
 have hdim:=(L.dimension P).trans hd
 have hinj:Set.InjOn (L.image ∘ j) (T:Set K):=
  fun _ hz _ hy he=>hi hz hy (L.image_inj he)
 have hh:aaa.amf (L.pull P) T (L.image ∘ j) 1 a l n:=by
  refine⟨hp.comap L.afH,hdim,hinj,by decide,?_⟩
  rw[heq,aaa.amx,Polynomial.leadingCoeff,show
   (affineHilbertPolynomial (L.pull P)).natDegree=1 from hdim]
  simpa[coeff] using hn'
 obtain⟨U,hU,hU'⟩:=he
 have hx:U∉L.pull P:=by
  rw[Embedding.pull,Ideal.mem_comap,hU'];exact hn
 have hu (z:K) (hz:z∈T):U∈L.pull P⊔afE ((L.image ∘ j) z) (l*1):=by
  rw[mul_one,Function.comp_apply,L.anh,Embedding.pull,Ideal.mem_comap,hU']
  exact Ideal.mem_sup_right (hv z hz)
 have hc:=hh.normalized (ord:=fun _=>l) hx hu (fun _ _=>le_rfl) hU
 rw[←Finset.sum_mul,hh.total,one_mul] at hc
 exact(not_le_of_gt hl) (by exact_mod_cast hc)
theorem af2.lifts(h:af2 B B.a B.b G s):(B.aeX E).lifts G s:=
 B.lift (by rw[mul_comm];exact h.first) (by rw[mul_comm];exact h.second)
end
section
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
section
theorem ifM(f:L →ₐ[E] E)[Module.Finite E A][Module.Finite E B]
  (ha:1∈A)(h:∀x∈A, ∀y∈B,x*y∈A):
  finrank E B≤1:=by
 have hg:Function.Injective (f.toLinearMap.domRestrict B):=by
  apply(injective_iff_map_eq_zero _).mpr
  rintro ⟨x,hx⟩ hx₀
  change f x=0 at hx₀
  apply Subtype.ext
  change x=0
  by_contra hn
  let g:=LinearMap.mulLeft E x
  have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hn he
  have hl:A.map g≤A:=by
   rintro _ ⟨z,hz,rfl⟩
   change x*z∈A
   rw[mul_comm];exact h z hz x hx
  have he:=Submodule.eq_of_le_of_finrank_le hl
   (Submodule.equivMapOfInjective g hi A).finrank_eq.le
  obtain⟨u,_,hu⟩:=show(1:L)∈A.map g from he.symm ▸ ha
  change x*u=1 at hu
  have hh:=congrArg f hu
  rw[map_mul,hx₀,zero_mul,map_one] at hh
  exact zero_ne_one hh
 simpa using LinearMap.finrank_le_finrank_of_injective hg
theorem ifI(z:L)(hz:z≠0)[Module.Finite E A][Module.Finite E B]:
  finrank E ↥(A⊔B.map (LinearMap.mulLeft E z)) +
    finrank E ↥(B⊓A.comap (LinearMap.mulLeft E z))=finrank E A+finrank E B:=by
 let g:=LinearMap.mulLeft E z
 have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hz he
 have he:(B⊓A.comap g).map g=A⊓B.map g:=by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    exact⟨hy',_,hy,rfl⟩
  rintro ⟨hx,y,hy,rfl⟩
  exact⟨y,⟨hy,hx⟩,rfl⟩
 rw[(Submodule.equivMapOfInjective g hi (B⊓A.comap g)).finrank_eq,he,
  Submodule.finrank_sup_add_finrank_inf_eq,(Submodule.equivMapOfInjective g hi B).finrank_eq]
end
section
theorem ifF(f:L →ₐ[E] E)[Module.Finite E D]
  [Module.Finite E A][Module.Finite E B](ha:(1:L)∈A)(hb:(1:L)∈B)
  (h:∀x∈A, ∀y∈B,x*y∈D):
  finrank E A+finrank E B≤finrank E D+1:=by
 generalize hn:finrank E B=n
 induction n using Nat.strong_induction_on generalizing A B with
 | ind n ih=>
  have ht:A≤D:=fun x hx=>by simpa only[mul_one] using h x hx 1 hb
  by_cases he:∀x∈A, ∀y∈B,x*y∈A
  · rw[←hn]
    exact Nat.add_le_add (Submodule.finrank_mono ht) (ifM f ha he)
  push Not at he
  obtain⟨z,hz,b,hb',hzb⟩:=he
  have hz':z≠0:=by rintro rfl;simp at hzb
  let g:=LinearMap.mulLeft E z
  let U:=A⊔B.map g
  let V:=B⊓A.comap g
  have hv:V≤B:=inf_le_left
  have hs:finrank E V<n:=by
   rw[←hn]
   by_contra! hh
   have hx:b∈V:=(Submodule.eq_of_le_of_finrank_le hv hh).symm ▸ hb'
   exact hzb hx.2
  have hw:(1:L)∈U:=(show A≤U from le_sup_left) ha
  have hw':(1:L)∈V:=⟨hb,by change z*1∈A;simpa using hz⟩
  have hh (x) (hx:x∈U) (y) (hy:y∈V):x*y∈D:=by
   obtain⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
   change (p+z*q)*y∈D
   rw[add_mul,mul_right_comm z q y]
   exact D.add_mem (h p hp y hy.1) (h (z*y) hy.2 q hq)
  have h₁:=ih _ hs hw hw' hh rfl
  have h₂:finrank E U+finrank E V=finrank E A+finrank E B:=ifI z hz'
  omega
open MvPolynomial abk.Geometry Filter
variable{σ:Type} [Finite σ]{P:Ideal (MvPolynomial σ E)}{x:σ→E}
theorem ifs(hp:P.IsPrime)(hx:x∈zeroLocus E P)(n m:ℕ):
  affineHilbertFunction P n+affineHilbertFunction P m≤affineHilbertFunction P (n+m)+1:=by
 let f:=Ideal.Quotient.liftₐ P (aeval x) (fun _ h=>hx _ h)
 have hu (q:ℕ):(1:MvPolynomial σ E ⧸ P)∈quotientDegreeLE P q:=
  mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
 change finrank E (quotientDegreeLE P n)+finrank E (quotientDegreeLE P m) ≤
  finrank E (quotientDegreeLE P (n+m))+1
 apply ifF f (hu n) (hu m)
 intro a ha b hb
 obtain⟨a,ha',rfl⟩:=mem_quotientDegreeLE.mp ha
 obtain⟨b,hb',rfl⟩:=mem_quotientDegreeLE.mp hb
 rw[←map_mul]
 exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem dQs(hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P)(n:ℕ):
  (affineHilbertFunction P n:ℚ)≤n*(affineHilbertPolynomial P).leadingCoeff+1:=by
 obtain⟨q,hq⟩:=eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
 have h:(affineHilbertFunction P n:ℚ)+affineHilbertFunction P q ≤
   affineHilbertFunction P (n+q)+1:=by exact_mod_cast ifs hp hx n q
 have hd':(affineHilbertPolynomial P).natDegree=1:=hd
 have he (m:ℕ) (hm:q≤ m):
   (affineHilbertFunction P m:ℚ) =
    (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0:=by
  rw[←hq m hm,Polynomial.leadingCoeff,hd']
  conv_lhs=>rhs;rw[Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
 rw[he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
 linarith only[h]
end
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable{E F:Type} [Field E][Field F]{k:Type} [Field k]
variable{P I J D A:Ideal (MvPolynomial (Fin 3) E)}
variable{R Q H G:MvPolynomial (Fin 3) E}{x:Fin 3→E}
variable{n m i l s v a w b e y:ℕ}{c:ℚ}
variable{f:Family}{ι:K →+* E}{u:E}{d:Derivation ℤ E E}{j:K→Fin 3→E}
variable{T S:Finset K}{B:Box (Fin 3)}{r:aeQ}{basis:f.Basis}
variable{φ:MvPolynomial (Fin 3) E →+* F}
section
open Module
theorem hOZ(h:I≤P)
  (hc:affineHilbertFunction P n<affineHilbertFunction I n):
  ∃g:MvPolynomial (Fin 3) E,g∈P∧g∉I∧g.totalDegree≤n:=by
 let f:=((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
  (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   rw[LinearMap.domRestrict_apply,←hpx]
   exact mk_mem_quotientDegreeLE hp)
 have hn:¬ Function.Injective f:=
  fun hi=>(not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hn⟩:=hn
 obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
 exact fun hm=>hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem ifm(m:ℕ):
  (((m+3).choose 3:ℕ):ℚ)=((m:ℚ)+1)*(m+2)*(m+3)/6:=by
 have h:=congrArg (fun n:ℕ=>(n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
 norm_num[Nat.descFactorial,Nat.factorial] at h
 linarith only[h]
theorem ifK(hr:R≠0)(hb:R.totalDegree≤n):
  R.totalDegree*((n:ℚ)-R.totalDegree)^2/2≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 rw[affineHilbertFunction_span_singleton hr hb,Nat.card_fin,ifm,ifm,Nat.cast_sub hb]
 have hd:=Nat.cast_nonneg (α:=ℚ) R.totalDegree
 have hh:0≤(n:ℚ)-R.totalDegree:=sub_nonneg.mpr (by exact_mod_cast hb)
 linarith only[hd,mul_nonneg hd hh,mul_nonneg (sq_nonneg (R.totalDegree:ℚ)) hh,
  sq_nonneg (R.totalDegree:ℚ),pow_nonneg hd 3]
theorem ifh(hp:P.IsPrime)(hd:dim P=1)
  (hx:x∈zeroLocus E P)(hr:R≠0)(hm:R∈P)
  (hb:R.totalDegree≤n)
  (hn:(n:ℚ)*(affineHilbertPolynomial P).leadingCoeff+1 <
   R.totalDegree*((n:ℚ)-R.totalDegree)^2/2):
  ∃g:MvPolynomial (Fin 3) E,g∈P∧g∉Ideal.span {R}∧g.totalDegree≤n:=by
 apply hOZ ((Ideal.span_singleton_le_iff_mem _).mpr hm)
 exact_mod_cast (dQs hp hd hx n).trans_lt (hn.trans_le (ifK hr hb))
end
section
structure ifd(b v:ℕ) (e:ℚ) (n l s:ℕ):Prop where
 degree:b≤n
 agE:(n:ℚ)*e+1<b*((n:ℚ)-b)^2/2
 order:(n:ℚ)*b<l*e
 cost:n≤ s*v
 budget:s+l≤75184
theorem ifL{e:ℚ}(hb:1≤b)(hb':b≤204)(hv:1≤v)(hv':v≤40)
  (he:1≤e)(he':e≤33000*v*b):
  ∃n l s:ℕ,ifd b v e n l s:=by
 have hb₀:(1:ℚ)≤b:=by exact_mod_cast hb
 have hb₁:(b:ℚ)≤204:=by exact_mod_cast hb'
 have hv₀:(1:ℚ)≤v:=by exact_mod_cast hv
 have hv₁:(v:ℚ)≤40:=by exact_mod_cast hv'
 have hb₂:=Nat.cast_nonneg (α:=ℚ) b
 by_cases h:e≤10*b
 · refine⟨300,62000,300,⟨by omega,?_,?_,by omega,by decide⟩⟩<;>push_cast
   · have hh:96^2≤((300:ℚ)-b)^2:=sq_le_sq' (by linarith) (by linarith)
     linarith only[h,hb₀,mul_le_mul_of_nonneg_left hh hb₂]
   linarith only[he,hb₁]
 by_cases h':e≤500*b
 · refine⟨6800,681,6800,⟨by omega,?_,?_,by omega,by decide⟩⟩<;>push_cast
   · have hh:6500^2≤((6800:ℚ)-b)^2:=sq_le_sq' (by linarith) (by linarith)
     linarith only[h',hb₀,mul_le_mul_of_nonneg_left hh hb₂]
   linarith only[h,hb₀]
 refine⟨68000*v,5500,68000,⟨by omega,?_,?_,le_rfl,by decide⟩⟩<;>push_cast
 · have hh:(67700*(v:ℚ))^2≤(68000*(v:ℚ)-b)^2:=sq_le_sq' (by linarith) (by linarith)
   have hl:=one_le_mul_of_one_le_of_one_le hb₀ (one_le_pow₀ hv₀ (n:=2))
   linarith only[hl,mul_le_mul_of_nonneg_left hh hb₂,
    mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℚ) v)]
 linarith only[h',hb₀,mul_le_mul_of_nonneg_right hv₁ hb₂]
theorem ifr[Infinite E](hp:P.IsPrime)(hd:dim P=1):
  1≤(affineHilbertPolynomial P).leadingCoeff:=by
 have h:=baw.baA.ifC (K:=E) P
 have h₀:=affineDegree_pos hp.ne_top
 rw[←h,baw.baA.deg,baw.baA.mixed] at h₀
 have h₁:(1:ℚ)≤affineDegree P:=by
  rw[←h,baw.baA.deg,baw.baA.mixed]
  have hh:(0:ℤ)<baw.baA.symbol P (List.replicate (dim P) (baw.baA.standard Coord E)):=
   by exact_mod_cast h₀
  exact_mod_cast (show(1:ℤ)≤baw.baA.symbol P (List.replicate (dim P) (baw.baA.standard Coord E)) by omega)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from hd] at h₁
 simpa using h₁
end
section
def plain(E:Type)[Field E]:Embedding E (Fin 3) (Fin 3):=
 ⟨AlgHom.id E _,id,fun _=>rfl⟩
theorem ifE(hd:dim P=m):
  coeff (plain E) P m=(affineHilbertPolynomial P).leadingCoeff:=by
 have hh:(plain E).pull P=P:=by ext;rfl
 rw[coeff,hh,Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=m from hd]
theorem ifP[CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=1)(hm:R∈P)
  (hr:Prime R)(hs:dim (Ideal.span {R})=2)
  (hg:G∉Ideal.span {R})(he:G.totalDegree≤n)
  (ho:(n:ℚ)*R.totalDegree<l*(affineHilbertPolynomial P).leadingCoeff)
  (hl:l<2130706433)
  (ht:af1 ((agF d R).differential d) P l G):
  Tangent ((agF d R).differential d) P:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hr
 have h₁:Tangent ((agF d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[avK];exact Ideal.zero_mem _)
 have h₂:(Ideal.span {R}⊔Ideal.span {G}) ≤
   af1.ideal ((agF d R).differential d) P l:=
  sup_le (fun _ hx=>h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr hm) hx l)
   ((Ideal.span_singleton_le_iff_mem _).mpr ht)
 have h₃:dim (Ideal.span {R}⊔Ideal.span {G})≤1:=
  (an4 hi hg).trans_eq (by rw[hs])
 apply Tangent.apo (B:=plain E) hp hl h₃ h₂
 have ha:(plain E).lifts G n:=⟨G,he,rfl⟩
 refine(anW hi hs hg (apf ha)).trans_lt ?_
 have hh:=affineDegree_span_singleton hr.ne_zero
 rw[affineDegree,show(affineHilbertPolynomial (Ideal.span {R})).natDegree=2 from hs] at hh
 rw[ifE hs,ifE hd]
 norm_num[Nat.factorial] at hh ⊢
 rw[mul_assoc,hh]
 exact ho
end
section
structure ifb(B:Box (Fin 3)) (d:Derivation ℤ E E) (R:MvPolynomial (Fin 3) E)
  (v:ℕ):Prop where
 total:B.S=fun _=>1
 index:B.T=Fin.val
 height:B.b=2*v
 cap:2*v≤B.a
 pos:1≤v
 upper:v≤40
 degree:1≤R.totalDegree
 small:R.totalDegree≤204
 prime:Prime R
 dim_eq:dim (Ideal.span {R})=2
 agv:(agF d R).Small B.S B.a
 speed:(agF d R).Small B.T B.b
 area:2*coeff (B.aeX E) (Ideal.span {R}) 2≤6*R.totalDegree*(v:ℚ)^2
structure aEl(B:Box (Fin 3)) (d:Derivation ℤ E E) (R:MvPolynomial (Fin 3) E)
  (v:ℕ)(P:Ideal (MvPolynomial (Fin 3) E))(T:Finset K)
  (j:K→Fin 3→E)(a:ℕ):Prop extends Active P T j 0 where
 ifu:ifb B d R v
 mem:R∈P
 inj:Set.InjOn j (T:Set K)
 allowed:75184≤a
 regular:∀z∈T,(agF d R).Regular d (j z)
 agd:¬ Cap (load P T j (fun _=>1)) 1 (a*coeff (B.aeX E) P 1)
theorem ifb.asC(q:ifb B d R v)(hd:dim P=m):
  (affineHilbertPolynomial P).leadingCoeff*(v:ℚ)^m≤coeff (B.aeX E) P m:=by
 apply Box.agk q.pos _ _ hd
 · intro i;rw[q.total,mul_one];have:=q.cap;omega
 · intro i;rw[q.index,q.height,mul_comm];exact Nat.mul_le_mul_right v (by omega)
theorem ifb.fits(q:ifb B d R v)(hg:G.totalDegree≤ s*v):
  af2 B B.a B.b G s:=by
 constructor
 · rw[q.total]
   apply abo.acJ
   exact hg.trans (Nat.mul_le_mul_left s (by have:=q.cap;omega))
 · rw[q.index,q.height]
   refine(agO (W:=Fin.val) (k:=2) (fun i=>by omega) G).mono ?_
   rw[mul_comm 2,←mul_assoc]
   exact Nat.mul_le_mul_right _ hg
theorem ifb.step(q:ifb B d R v)(h:af2 B B.a B.b G s):
  af2 B B.a B.b ((agF d R).differential d G) (s+1):=
 ⟨q.agv.ai0 h.first,q.speed.ai0 h.second⟩
end
section
theorem aEl.agJ(h:aEl B d R v P T j a)(hg:af2 B B.a B.b G s)
  (hv:∀z∈T,G∈afE (j z) w)(hn:s+n≤a*w):
  af1 ((agF d R).differential d) P n G:=by
 intro i hi
 have hu:af2 B B.a B.b (((agF d R).differential d)^[i] G) (s+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>
   rw[Function.iterate_succ_apply']
   exact h.ifu.step ih
 apply ifq h.prime h.dimension h.inj h.agd hu.lifts (by omega:s+i<a*w)
 intro z hz
 exact(Tangent.agM (h.regular z hz).acz w).agJ (hv z hz) n i hi
theorem aEl.aux[CharP E 2130706433][Infinite E](h:aEl B d R v P T j a)
  (he:(affineHilbertPolynomial P).leadingCoeff≤33000*v*R.totalDegree):
  Tangent ((agF d R).differential d) P:=by
 have q:=h.ifu
 obtain⟨n,l,s,hq⟩:=ifL q.degree q.small q.pos q.upper (ifr h.prime h.dimension) he
 obtain⟨z,hz⟩:=card_pos.mp (Nat.zero_lt_of_lt h.two)
 obtain⟨g,hg,hg',hd⟩:=ifh h.prime h.dimension (h.data z hz) q.prime.ne_zero
  h.mem hq.degree hq.agE
 have hv (z:K) (hz:z∈T):g∈afE (j z) 1:=
  afF.mpr (h.data z hz _ hg)
 have hu:=h.agJ (q.fits (hd.trans hq.cost)) hv
  (n:=l) (by rw[mul_one];exact hq.budget.trans h.allowed)
 exact ifP h.prime h.dimension h.mem q.prime q.dim_eq hg' hd hq.order
  (by have:=hq.budget;omega) hu
theorem aEl.aaS[CharP E 2130706433](h:aEl B d R v P T j a)
  (he:33000*v*R.totalDegree<(affineHilbertPolynomial P).leadingCoeff)
  (hg:af2 B B.a B.b G s)(hx:G∉Ideal.span {R})(hs:s≤1761564840)
  (ht:af1 ((agF d R).differential d) P 330000 G):
  Tangent ((agF d R).differential d) P:=by
 have q:=h.ifu
 have hi:=Ideal.isPrime_span_singleton_of_prime q.prime
 have h₁:Tangent ((agF d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[avK];exact Ideal.zero_mem _)
 have h₂:(Ideal.span {R}⊔Ideal.span {G}) ≤
   af1.ideal ((agF d R).differential d) P 330000:=
  sup_le (fun _ hh=>h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr h.mem) hh _)
   ((Ideal.span_singleton_le_iff_mem _).mpr ht)
 have h₃:dim (Ideal.span {R}⊔Ideal.span {G})≤1:=
  (an4 hi hx).trans_eq (by rw[q.dim_eq])
 apply Tangent.apo (B:=B.aeX E) h.prime (by decide:330000<2130706433) h₃ h₂
 refine(anW hi q.dim_eq hx (apf hg.lifts)).trans_lt ?_
 have h₄:=q.asC h.dimension
 have h₅:=mul_lt_mul_of_pos_right he (by exact_mod_cast q.pos:(0:ℚ)<v)
 have h₆:=mul_le_mul (by exact_mod_cast hs:(s:ℚ)≤1761564840) q.area
  (mul_nonneg (by norm_num) (amq q.dim_eq.le)) (by norm_num)
 push_cast
 norm_num only[pow_one] at h₄
 linarith only[h₄,h₅,h₆,mul_nonneg (Nat.cast_nonneg (α:=ℚ) R.totalDegree) (sq_nonneg (v:ℚ))]
end
section
def width(f:Family):aeQ:=⟨min (2*f.gap) 41970⟩
def precision:ℕ:=1100000
def aj0(f:Family)(a:ℕ):=
 (f.gap=19030∧a=76142) ∨
 (f.gap=19263∧a=77074) ∨
 (f.gap=21126∧a=84528)
theorem aj0.allow(q:aj0 f a):75184≤a:=by rcases q with h|h|h<;>omega
theorem if3(b:f.Basis):b.d<(width f).x:=by
 have:=b.range
 have:=f.low
 have hi:=f.high
 simp only[width]
 omega
theorem aj0.ati(q:aj0 f a)(b:f.Basis):
  (width f).wt b.d+330000≤a*((width f).x-f.gap):=by
 rcases q with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩<;>norm_num[aeQ.wt,width,h]<;>omega
theorem if2(b:f.Basis):(width f).wt b.d≤1761564840:=by
 have hx:(width f).x≤41970:=by have:=f.high;simp only[width];omega
 have hh:=Nat.mul_le_mul hx hx
 unfold aeQ.wt
 omega
theorem if4(b:f.Basis):(width f).Valid b.d:=by
 have hx:(width f).x≤41970:=by have:=f.high;simp only[width];omega
 have hd:=b.range.trans f.high
 exact⟨hd,hx,by have:=if2 b;omega⟩
theorem if1(f:Family):2*(width f).x+1000000≤precision:=by
 simp only[precision,width]
 have:=f.high
 omega
def ifQ(b:f.Basis)(d:Derivation ℤ E E)(R:MvPolynomial (Fin 3) E)(ι:K →+* E)
  (u:E):=(agF d R).check d b ι u precision (width f).x
theorem ifb.if6(q:ifb B d R v)(b:f.Basis)(ι:K →+* E)(u:E):
  af2 B B.a B.b (ifQ b d R ι u) ((width f).wt b.d):=by
 have hn:2*(width f).x≤precision:=by have:=if1 f;omega
 exact⟨q.agv.check _ _ _ _ (if3 b).le hn,
  q.speed.check _ _ _ _ (if3 b).le hn⟩
theorem if5(b:f.Basis)(hj:afR f ι u d j T 2 precision)
  (hr:∀z∈T,(agF d R).Regular d (j z)):
  ∀z∈T,ifQ b d R ι u∈afE (j z) ((width f).x-f.gap):=by
 apply hj.check hr rfl b rfl
 · have:=f.high;simp only[width];omega
 have:=if1 f;omega
theorem aEl.invariant[CharP E 2130706433][Infinite E]
  (h:aEl B d R v P T j a)(w:aj0 f a)(b:f.Basis)
  (hj:afR f ι u d j T 2 precision)(hn:ifQ b d R ι u∉Ideal.span {R}):
  ifQ b d R ι u∈P∧Tangent ((agF d R).differential d) P:=by
 have ht:=h.ifu.if6 b ι u
 have hs:=h.agJ ht (if5 b hj h.regular) (w.ati b)
 refine⟨hs 0 (by decide),?_⟩
 rcases le_or_gt (affineHilbertPolynomial P).leadingCoeff (33000*v*R.totalDegree) with he|he
 · exact h.aux he
 exact h.aaS he ht hn (if2 b) hs
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable{κ₀:K →+* k}
variable[CharP E 2130706433]
section
structure ifc(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(j:K→Fin 3→E)(ι:K →+* E)(d:Derivation ℤ E E)
  (R:MvPolynomial (Fin 3) E)(T:Finset K):Prop where
 jets:afR f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 precision
 regular:∀z∈T,(agF d R).Regular d (j z)
 agI:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 lift:∃κ₀:K →+* k,ι=(afd E).comp κ₀
 natural:afS k d
 short:aeU k R
theorem ifc.sub(p:ifc k f j ι d R T)(hs:S⊆T):
  ifc k f j ι d R S:=
 ⟨p.jets.sub hs le_rfl,fun z hz=>p.regular z (hs hz),fun z hz=>p.agI z (hs hz),
  p.lift,p.natural,p.short⟩
theorem ifc.rank(p:ifc k f j ι d R T)(q:ifb B d R v)
  (h:Active P T j m)(hm:R∈P)
  (ht:Tangent ((agF d R).differential d) P)(b:f.Basis)
  (hs:ifQ b d R ι (ν Polynomial.X)∈P)
  (hc:afO k P (ifQ b d R ι (ν Polynomial.X)) m):
  Cap (load P T j (fun _=>1)) (m+1)
   (ie6 m v*(affineHilbertPolynomial P).leadingCoeff):=by
 obtain⟨κ₀,hι⟩:=p.lift
 have hh:∀i:ℕ,i+1<2130706433→(i+1:E)≠0:=by
  intro i hi
  rw[←Nat.cast_add_one]
  exact fun he=>Nat.not_dvd_of_pos_of_lt (by omega) hi ((CharP.cast_eq_zero_iff _ _ _).mp he)
 have hw:=q.speed
 rw[q.index,q.height] at hw
 exact h.closed p.jets p.regular ht hs (if3 b) hι p.natural hh (if4 b) (show(width f).x≤2*f.gap from min_le_left ..)
  (if1 f) (by decide) q.pos hw hm p.short hc
theorem ifc.acs(p:ifc k f j ι d R T)
  (w:aj0 f a)(b:f.Basis)
  (hn:ifQ b d R ι (ν Polynomial.X)∉Ideal.span {R})(h:aEl B d R v P T j a):False:=by
 obtain⟨hm,ht⟩:=h.invariant w b p.jets hn
 have hc:=p.rank h.ifu h.toActive h.mem ht b hm
  (af8 h.mem p.short h.ifu.prime hn hm (.inr rfl))
 apply h.agd
 refine af5 hc (fun _=>le_rfl) ?_
 have hg:=h.ifu.asC h.dimension
 have hv:1≤(v:ℚ):=by exact_mod_cast h.ifu.pos
 have hp:=ifr h.prime h.dimension
 have ha:(75184:ℚ)≤a:=by exact_mod_cast h.allowed
 have h₁:=mul_le_mul_of_nonneg_left hv (zero_le_one.trans hp)
 change (45:ℚ)*_≤_
 rw[show(0:ℕ)+1=1 from rfl,pow_one] at hg
 linarith only[h₁,hp,hg,mul_le_mul_of_nonneg_right ha
  (amq (B:=B.aeX E) (show dim P≤1 from h.dimension.le))]
end
section
theorem ifc.ifp(p:ifc k f j ι d R T)(q:ifb B d R v)
  (w:aj0 f a)(b:f.Basis)
  (hn:ifQ b d R ι (ν Polynomial.X)∉Ideal.span {R}):
  aeR (B.aeX E) (Ideal.span {R}) T j (fun _=>1) 1 ((a:ℚ)/(1:ℕ)):=by
 intro P hP hp hd
 rw[←agp P T j _,Nat.cast_one,div_one]
 have ha:=w.allow
 by_cases h₂:(agn P T j).card≤1
 · exact agq hd (by exact_mod_cast (show(agn P T j).card≤a by omega))
 by_contra ht
 have p':=p.sub (ago (P:=P) (u:=j))
 exact p'.acs w b hn ⟨⟨hp,hd,by decide,fun _ hz=>(agr.mp hz).2,
  by omega⟩,q,hP (Ideal.mem_span_singleton_self _),p'.jets.inj,ha,p'.regular,ht⟩
theorem ifc.ifO(p:ifc k f j ι d R T)(q:ifb B d R v)
  (w:aj0 f a)(b:f.Basis):
  Cap (load (Ideal.span {R}) T j (fun _=>1)) 2
   ((a:ℚ)*(a+1)*coeff (B.aeX E) (Ideal.span {R}) 2):=by
 have ha:=w.allow
 have ha':(75184:ℚ)≤a:=by exact_mod_cast ha
 have ha₂:(120000000:ℚ)≤(a:ℚ)*(a+1):=by nlinarith
 have hp:=Ideal.isPrime_span_singleton_of_prime q.prime
 by_cases hn:ifQ b d R ι (ν Polynomial.X)∈Ideal.span {R}
 · by_cases hc:T.card≤1
   · exact agq q.dim_eq (le_trans (show(T.card:ℚ)≤1 by exact_mod_cast hc) (by linarith only[ha₂]))
   have h:Active (Ideal.span {R}) T j 1:=⟨hp,q.dim_eq,by decide,p.agI,by omega⟩
   have hm:=Ideal.mem_span_singleton_self R
   have hr:=p.rank q h hm (Tangent.principal (by rw[avK];exact Ideal.zero_mem _))
    b hn (awX hm p.short q.prime.ne_zero)
   refine af5 hr (fun _=>le_rfl) ?_
   have hg:=q.asC q.dim_eq
   have hv:1≤(v:ℚ):=by exact_mod_cast q.pos
   have hp':0≤(affineHilbertPolynomial (Ideal.span {R})).leadingCoeff:=
    (leadingCoeff_affineHilbertPolynomial_pos hp.ne_top).le
   have h₀:=mul_le_mul_of_nonneg_left (show(v:ℚ)≤(v:ℚ)^2 by nlinarith) hp'
   change (120000000:ℚ)*(v:ℚ)*_≤_
   linarith only[h₀,hg,mul_le_mul_of_nonneg_right ha₂
    (amq (B:=B.aeX E) q.dim_eq.le)]
 · simpa only[Nat.cast_one,div_one] using (p.ifp q w b hn).agK
    (by omega) (by decide) _ le_rfl hp q.dim_eq
theorem ifc.count(p:ifc k f j ι d R T)(q:ifb B d R v)
  (w:aj0 f a)(b:f.Basis):
  (T.card:ℚ)≤(a:ℚ)*(a+1)*(2*coeff (B.aeX E) (Ideal.span {R}) 2):=by
 have hc:=aaa.apS (d:=2) (by simp) p.agI (p.ifO q w b)
 norm_num[Nat.factorial] at hc
 linarith only[hc]
end
end
section
open baw baw.baA
open baw.avW (fzd)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
section
theorem ifD(x:Fin 3 →₀ ℕ):
  Finsupp.weight (fun _=>(1:ℕ)) x=fsQ fzd x:=by
 rw[Finsupp.weight_eq_sum,Fin.sum_univ_three]
 change x 0•(1:ℕ)+x 1•(1:ℕ)+x 2•(1:ℕ)=x 0+x 1+x 2
 simp
theorem ifB(x:Fin 3 →₀ ℕ):
  Finsupp.weight Fin.val x=fsP fzd x:=by
 rw[Finsupp.weight_eq_sum,Fin.sum_univ_three]
 change x 0•(0:ℕ)+x 1•(1:ℕ)+x 2•(2:ℕ)=x 1+2*x 2
 simp[mul_comm]
def wedge(E:Type)[Field E](s v:ℕ):=ba8 fzd E (2*s) (2*v) zeroS
theorem gkA(hs:v≤ s)(n:ℕ)(x:Fin 3 →₀ ℕ):
  inside (fun _=>1) Fin.val (2*s) (2*v) n x↔x∈n•box fzd (2*s) (2*v) zeroS:=by
 rw[inside,ifD,ifB,ifl fzd (by omega:2*v≤2*s),
  mul_comm (2*s),mul_comm (2*v),mul_left_comm n 2 v]
 exact⟨fun h=>⟨h.1,h.2,fun i=>Fin.elim0 i⟩,fun h=>⟨h.1,h.2.1⟩⟩
def double(hv:1≤v)(hs:v≤ s):Box (Fin 3) where
 S:=fun _=>1
 T:=Fin.val
 a:=2*s
 b:=2*v
 positive:=fun _=>le_rfl
 first:=fun _=>by omega
 second:=fun i=>by omega
 split:=by
  intro n x h
  rw[gkA hs,succ_nsmul,Set.mem_add] at h
  obtain⟨u,hu,t,ht,rfl⟩:=h
  exact⟨u,t,rfl,(gkA hs _ _).mpr hu,(gkA hs _ _).mpr (by rwa[one_nsmul])⟩
theorem ifZ(hv:1≤v)(hs:v≤ s)(i:(double hv hs).anL 1):
  ((double hv hs).aeX E).afH (MvPolynomial.X i)∈wedge E s v:=by
 rw[Box.aoN,wedge,ba8,mem_restrictSupport_iff]
 have h:=(gkA hs 1 i.val).mp i.property
 rw[one_nsmul] at h
 intro y hy
 rwa[Finset.mem_singleton.mp (support_monomial_subset hy)]
theorem ifR{σ τ:Type}(M:Submodule E (MvPolynomial σ E))
  (π:MvPolynomial τ E →ₐ[E] MvPolynomial σ E)
  (hu:(1:MvPolynomial σ E)∈M)(hx:∀i,π (MvPolynomial.X i)∈M)
  {p:MvPolynomial τ E}(hp:p.totalDegree≤n):π p∈M^n:=by
 have h (d:τ →₀ ℕ) (a:E) (hd:d.degree≤n):
   π (monomial d a)∈M^n:=by
  have hc:π (C a)∈M^0:=by
   rw[pow_zero]
   exact Submodule.mem_one.mpr ⟨a,(π.commutes a).symm⟩
  clear hp
  induction n generalizing d with
  | zero=>
   rw[(Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hd),monomial_zero']
   exact hc
  | succ n ih=>
   by_cases he:d=0
   · rw[he,monomial_zero']
     exact ifG hu (Nat.zero_le _) hc
   obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr he
   have hl:Finsupp.single i 1≤d:=Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
   have hg:=congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
   rw[map_add,Finsupp.degree_single] at hg
   have hm:=Submodule.mul_mem_mul (ih (d-Finsupp.single i 1) (by omega)) (hx i)
   rw[pow_succ]
   rw[←map_mul,MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] at hm
   exact hm
 conv_rhs=>rw[as_sum p,map_sum]
 exact Submodule.sum_mem _ fun u hu=>h u _ (Finset.sup_le_iff.mp hp u hu)
theorem ifX(hv:1≤v)(hs:v≤ s)(h:R∈(wedge E s v)^n):
  ((double hv hs).aeX E).lifts R n:=by
 have hi:=dJ7 fzd h
 rw[ba8,mem_restrictSupport_iff] at hi
 apply Box.lift
 · intro x hx
   change Finsupp.weight (fun _=>(1:ℕ)) x≤(2*s)*n
   rw[ifD,mul_comm]
   exact(hi hx).1
 intro x hx
 change Finsupp.weight Fin.val x≤(2*v)*n
 rw[ifB,mul_comm]
 exact(hi hx).2.1
end
section
theorem ifY(hv:1≤v)(hs:v≤ s)(P:Ideal (MvPolynomial Coord E))(n:ℕ):
  (affineHilbertFunction (((double hv hs).aeX E).pull P) n:ℤ) =
  col P ((wedge E s v)^n):=by
 let G:=(double hv hs).aeX E
 let L:=(G.factor P).toLinearMap.domRestrict (quotientDegreeLE (G.pull P) n)
 have hi:Function.Injective L:=
  fun _ _ h=>Subtype.ext ((G.amF P).1 h)
 have he:LinearMap.range L=((wedge E s v)^n).map (Ideal.Quotient.mkₐ E P).toLinearMap:=by
  ext x
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hx
    exact⟨G.afH p,ifR _ _ (ifk fzd) (ifZ hv hs) hp,rfl⟩
  rintro ⟨p,hp,rfl⟩
  obtain⟨Q,hQ,he⟩:=ifX hv hs hp
  refine⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,?_⟩
  change Ideal.Quotient.mk P (((double hv hs).aeX E).afH Q)=_
  rw[he]
  rfl
 rw[baw.baA.col,←he,LinearMap.finrank_range_of_inj hi]
 rfl
theorem ifW(E:Type)[Field E](s v:ℕ):amg (wedge E s v):=
 fyC ..
theorem ifU(hv:1≤v)(hs:v≤ s):ifa (wedge E s v):=
 ifg (ifk fzd)
  (ifj fzd (fun i=>Fin.elim0 i) (by omega) (by omega))
theorem ftf[Infinite E](hv:1≤v)(hs:v≤ s)(hd:dim P≤2):
  mixed P [wedge E s v,wedge E s v] =
   2*coeff ((double hv hs).aeX E) P 2:=by
 have hh:=ifH P (ifW E s v) (ifU hv hs) hd
 let G:=(double hv hs).aeX E
 have hx:(affineHilbertPolynomial (G.pull P)).natDegree≤2:=(G.dimension P).trans_le hd
 have h:∀ᶠ m:ℕ in Filter.atTop,(affineHilbertPolynomial (G.pull P)).eval (m:ℚ) =
   ((col P ((wedge E s v)^m):ℤ):ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial (G.pull P)] with m hm
  rw[hm,←ifY hv hs,Int.cast_natCast]
 have ht:=ifn hx h hh
 rw[show Nat.factorial 2=2 from rfl,Nat.cast_ofNat] at ht
 exact ht
end
section
section Area
variable[Infinite E]{d:ℕ}{f:MvPolynomial (Fin 3) E}
local notation "botD" => (⊥ : Ideal (MvPolynomial (Fin 3) E))
theorem if0(hw:1≤w)(hd:w≤d):
  mixed botD [wedge E d w,wedge E d w,wedge E d w]=6*(w:ℚ)^2*(2*d-w):=by
 have hx:dim botD≤3:=by simp
 have hh:=ifH botD (ifW E d w) (ifU hw hd) hx
 have hv:=(ife.box (D:=2*d) (m:=w) zeroS (fun i=>Fin.elim0 i)
  (by omega) (by omega)).aGe
 simp only[Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
 have he:(fun i=>col botD ((wedge E d w)^i)) =
   fun i:ℕ=>(((i*(w)+1)^2*(i*(2*d-w)+1):ℕ):ℤ):=by
  funext i
  have:=((ifW E d w).pow i).2
  rw[ifo,wedge,ifi fzd E (m:=w) (by omega)]
  simp
 rw[he] at hh
 change (symbol botD (List.replicate 3 (wedge E d w)):ℚ)=_
 rw[←hv.unique hh,Int.cast_natCast]
 norm_num[Nat.cast_sub (show w≤2*d by omega),Nat.factorial]
 ring
theorem ifV(hw:1≤w)(hd:w≤d)(hf:f≠0)
  (he:f∈ba8 fzd E d w zeroS):
  mixed (Ideal.span {f}) [wedge E d w,wedge E d w]≤3*(w:ℚ)^2*(2*d-w):=by
 have hx:dim botD≤2+1:=by simp
 have hd':2*w≤2*d:=by omega
 have hs:=fyD fzd hd' zeroS hf
 change dWq (wedge E d w) _ _ at hs
 have hq:=hs.symbol (ifU hw hd) (ifW E d w) (fyP fzd f) hx
 have hu:(aDf fzd f)^2≤wedge E d w:=by
  rw[wedge]
  intro u h
  exact dJ7 fzd (pow_le_pow_left' (ifv fzd he) 2 h)
 have hl:=hEW.replicate (ifW E d w) 2
 have hm:=hJu hl hx ((fyP fzd f).pow 2) (ifW E d w) hu
 rw[hJv hl hx (fyP fzd f) 2] at hm
 have ha:=if0 (E:=E) hw hd
 change mixed botD (List.replicate 3 (wedge E d w))=_ at ha
 change _≤mixed botD (List.replicate 3 (wedge E d w)) at hm
 rw[ha,mixed,hq] at hm
 change (symbol (Ideal.span {f}) (List.replicate 2 (wedge E d w)):ℚ)≤_
 norm_num only[Nat.cast_ofNat] at hm
 linarith only[hm]
end Area
end
section
theorem ifT(R:MvPolynomial (Fin 3) E):
  wt (fsQ fzd) R=R.totalDegree:=by
 unfold wt MvPolynomial.totalDegree
 apply Finset.sup_congr rfl
 intro x _
 rw[←ifD]
 rw[Finsupp.weight_eq_sum,Finsupp.sum_fintype _ _ (fun _=>rfl)]
 simp
theorem ifA[Infinite E](hp:Prime R)(hv:1≤v)
  (hw:abo Fin.val v R):
  2*coeff ((double hv (le_max_right R.totalDegree v)).aeX E) (Ideal.span {R}) 2 ≤
   3*(v:ℚ)^2*(2*max (R.totalDegree:ℚ) v-v):=by
 have hd:=axu (Ideal.isPrime_span_singleton_of_prime hp)
  hp.ne_zero (Ideal.mem_span_singleton_self R)
 rw[←ftf hv (le_max_right ..) hd,←Nat.cast_max]
 apply ifV hv (le_max_right ..) hp.ne_zero
 rw[ba9,ifT]
 exact⟨le_max_left ..,Finset.sup_le fun x hx=>by rw[←ifB];exact hw _ hx,
  fun i=>Fin.elim0 i⟩
theorem ift[Infinite E](hp:Prime R)(hv:1≤v)(hc:v≤40)
  (hw:abo Fin.val v R)(ht:1≤R.totalDegree)
  (hm:R.totalDegree≤204)(hl:v≤2*R.totalDegree):
  ifb (double hv (le_max_right R.totalDegree v)) d R v:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
  (Ideal.isPrime_span_singleton_of_prime hp).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 refine⟨rfl,rfl,rfl,Nat.mul_le_mul_left _ (le_max_right ..),hv,hc,ht,hm,hp,Nat.succ.inj hd,
  ?_,?_,(ifA hp hv hw).trans ?_⟩
 · exact Implicit.small _ _ _ _ _ (adL 2) (abo.acJ (le_refl R.totalDegree))
    (by change 1≤2*max R.totalDegree v;omega)
    (by change 2*(R.totalDegree-1)+0≤2*max R.totalDegree v;omega)
 · exact Implicit.small _ _ _ _ _ (adK 2) hw (Nat.zero_le _)
    (by change 2*(v-2)+1≤2*v;omega)
 have hx:2*max (R.totalDegree:ℚ) v-v≤2*R.totalDegree:=by
  have hq:(v:ℚ)≤2*R.totalDegree:=by exact_mod_cast hl
  rcases le_total (R.totalDegree:ℚ) v with h|h
  · rw[max_eq_right h];linarith
  rw[max_eq_left h];linarith
 linarith only[mul_le_mul_of_nonneg_left hx (sq_nonneg (v:ℚ))]
end
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable{κ₀:K →+* k}
variable[CharP E 2130706433]
section
open ahk ahk.Geo ahk.Dual
theorem ifc.aav(p:ifc k f j ι d R T)(w:aj0 f a)
  (hp:Prime R)(hv:1≤v)(hc:v≤40)(hw:abo Fin.val v R)
  (ht:1≤R.totalDegree)(hm:R.totalDegree≤204)(hl:v≤2*R.totalDegree)
  (hi:ahk.gc6.jet θ R.totalDegree v≤c):
  (T.card:ℚ)≤(a:ℚ)*(a+1)*(4*c^3/V^2):=by
 obtain⟨b⟩:=f.basis
 have hh:=p.count (ift hp hv hc hw ht hm hl) w b
 refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
 have h:=baE.ifN ⟨by positivity,by exact_mod_cast hl⟩ hi
 rw[show(16:ℚ)*c^3/V^2=4*(4*c^3/V^2) by ring] at h
 linarith only[ifA hp hv hw,h]
end
section
open ProximityPrize.Benchmark
def aNd(P:Polynomial k)(i:Coord):=Polynomial.derivative^[i.val] P
def ajD(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (f:Family)(z:K)(i:Coord):=algebraMap (Polynomial k) E (aNd ((f.g z).map ρ) i)
theorem ifw(ρ:K →+* k)(hd:afS k d)(f:Family)(z:K):
  Aligned d (ajD E ρ f z) 2:=by
 intro i hi
 rw[ajD,hd]
 exact congrArg ν (Function.iterate_succ_apply' Polynomial.derivative _ _).symm
theorem bfe(ρ:K →+* k)(f:Family)(z:K):
  ajD E ρ f z 0 =
   (translate ((afd E).comp ρ) (ν Polynomial.X) (f.g z)).coeff 0:=by
 rw[translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,awg]
 rfl
theorem bff(ρ:K →+* k)(f:Family):
  Set.InjOn (fun z=>ajD E ρ f z 0) (f.aaR:Set K):=by
 intro x hx y hy he
 exact f.inj hx hy
  (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))
theorem bfd(ρ:K →+* k)(i:abk.Protocol.I):
  ak0 ((afd E).comp ρ) (ν Polynomial.X) i≠0:=by
 intro he
 exact Polynomial.X_ne_C (ρ (P1.node i))
  (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)
theorem bfc(n:ℕ)(hn:n+1<precision):(n+1:E)≠0:=by
 rw[←Nat.cast_add_one]
 exact fun he=>Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n)
  (hn.trans (by decide:precision<2130706433)) ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)
theorem aS3(ρ:K →+* k)(hd:afS k d)(f:Family):
  afR f ((afd E).comp ρ) (ν Polynomial.X) d (ajD E ρ f)
   f.aaR 2 precision:=
 ⟨fun c=>hd.constant (ρ c),hd.var,bfc (E:=E),bfd (E:=E) ρ,Subset.rfl,
  bff ρ f,fun z _=>bfe ρ f z,fun z _=>ifw ρ hd f z⟩
theorem ifJ(ρ:K →+* k)(hd:afS k d)(f:Family)(hs:T⊆f.aaR)
  (hh:aeU k R)(hz:∀z∈T,eval (ajD E ρ f z) R=0)
  (he:∀z∈T,eval (ajD E ρ f z) (pderiv 2 R)≠0):
  ifc k f (ajD E ρ f) ((afd E).comp ρ) d R T:=by
 refine⟨(aS3 ρ hd f).sub hs le_rfl,
  fun z h=>(ifw ρ hd f z).agj (hz z h) (he z h),?_,⟨ρ,rfl⟩,hd,hh⟩
 intro z h p hp
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
 rw[aeval_eq_eval,map_mul,hz z h,zero_mul]
end
end
end
end ie4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ie4.Raw
open MvPolynomial Finset abk.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den(k:Type) [Field k]:=
 (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem aEo:Function.Injective toE:=
 MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem ajp(h:H≠0):toE H≠0:=(map_ne_zero_iff _ aEo).mpr h
theorem ahK(H:MvPolynomial Coord (Polynomial k)):
  (toE H).support=H.support:=support_map_of_injective _ (IsFractionRing.injective ..)
theorem ajn(H:MvPolynomial Coord (Polynomial k)):
  (toE H).totalDegree=H.totalDegree:=by rw[totalDegree,totalDegree,ahK]
theorem disjoint(h:0<H.totalDegree):
  Disjoint (den k:Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨p,hp,rfl⟩ hh
 have hn:MvPolynomial.C p≠(0:MvPolynomial Coord (Polynomial k)):=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
 obtain⟨F,hF⟩:=Ideal.mem_span_singleton.mp hh
 have h':H*F≠0:=hF ▸ hn
 have he:=congrArg MvPolynomial.totalDegree hF
 rw[totalDegree_C,totalDegree_mul_of_isDomain
  (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
 omega
theorem aER(h:Prime H)(hd:0<H.totalDegree):Prime (toE H):=by
 have hp:=IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
 exact(Ideal.span_singleton_prime (ajp h.ne_zero)).mp hp
def flip:MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k):=
 eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i=>Polynomial.C (MvPolynomial.X i))
theorem aED(p:Polynomial k):
  flip (MvPolynomial.C p)=Polynomial.map MvPolynomial.C p:=
 eval₂Hom_C ..
theorem aEE(i:Coord):
  flip (MvPolynomial.X i:MvPolynomial Coord (Polynomial k)) =
   Polynomial.C (MvPolynomial.X i):=
 by rw[flip,MvPolynomial.eval₂Hom_X']
theorem aEF(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  ((flip F).coeff n).coeff a=(F.coeff a).coeff n:=by
 induction F using MvPolynomial.induction_on generalizing a with
 | C p=>
  rw[aED,Polynomial.coeff_map,coeff_C,coeff_C]
  split<;>simp
 | add F G ih ih'=>
  rw[map_add,Polynomial.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,ih',
   AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add]
 | mul_X F i ih=>
  rw[map_mul,aEE,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
  split<;>simp[ih]
theorem ifz(h:H≠0):flip H≠0:=by
 intro he
 apply h
 ext a n
 rw[←aEF,he]
 simp
theorem ifx:(flip H).natDegree≤n↔ ∀a,(H.coeff a).natDegree≤n:=by
 constructor
 · intro h a
   apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw[←aEF,Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)];rfl
 intro h
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 ext a
 rw[aEF,Polynomial.coeff_eq_zero_of_natDegree_lt ((h a).trans_lt hi)];rfl
theorem ify(h:F≠0)(hd:H∣F):
  (flip H).natDegree≤(flip F).natDegree:=
 Polynomial.natDegree_le_of_dvd (map_dvd flip hd) (ifz h)
end ie4.Raw
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace ie4
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable{E F:Type} [Field E][Field F]{k:Type} [Field k]
variable{P I J D A:Ideal (MvPolynomial (Fin 3) E)}
variable{R Q H G:MvPolynomial (Fin 3) E}{x:Fin 3→E}
variable{n m i l s v a w b e y:ℕ}{c:ℚ}
variable{f:Family}{ι:K →+* E}{u:E}{d:Derivation ℤ E E}{j:K→Fin 3→E}
variable{T S:Finset K}{B:Box (Fin 3)}{r:aeQ}{basis:f.Basis}
variable{φ:MvPolynomial (Fin 3) E →+* F}
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{ρ:K →+* k}{Z₁ Z₂:MvPolynomial (Fin 3) (Polynomial k)}
open Module
open Raw
theorem igi(hr:Prime R)(hf:Z₁≠0)(hd:R∣toE Z₁):
  ∃H,H∣Z₁∧Prime H∧R∣toE H:=by
 induction Z₁ using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hf rfl)
 | h₂ a ha=>exact False.elim (hr.not_isUnit (isUnit_of_dvd_unit hd (ha.map toE)))
 | h₃ a p ha hp ih=>
  rw[map_mul] at hd
  rcases hr.dvd_or_dvd hd with he | he
  · exact⟨p,dvd_mul_right ..,hp,he⟩
  obtain⟨Q,hQ,hq,hx⟩:=ih ha he
  exact⟨Q,hQ.trans (dvd_mul_left ..),hq,hx⟩
theorem ign(hF:(flip Z₁).natDegree≤600000000)
  (ht:Z₁.totalDegree≤500):aeU k (toE Z₁):=by
 refine⟨Z₁,1500,668329500,⟨?_,?_⟩,by decide,rfl⟩
 · intro m hm
   have h:=ifx.mp hF m
   have hd:m.degree≤500:=(le_totalDegree hm).trans ht
   omega
 · intro m hm
   have hd:m.degree≤500:=(le_totalDegree hm).trans ht
   rw[ifB]
   change m.degree+(m 1+2*m 2)≤1500
   rw[Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd ⊢
   omega
theorem igr(hr:Prime R)(hf:Z₁≠0)(hd:R∣toE Z₁)
  (hF:(flip Z₁).natDegree≤600000000)(ht:Z₁.totalDegree≤500):
  ∃a:E,a≠0∧aeU k (C a*R):=by
 obtain⟨H,hH,hp,hdiv⟩:=igi hr hf hd
 have hn:=ajp (E:=E) hp.ne_zero
 have hd':0<H.totalDegree:=by
  by_contra! he
  have h:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
  rw[h,map_C] at hn hdiv
  have hv:=(map_ne_zero_iff _ (C_injective ..)).mp hn
  exact hr.not_isUnit (isUnit_of_dvd_unit hdiv ((isUnit_iff_ne_zero.mpr hv).map C))
 have he:=hr.associated_of_dvd (aER hp hd') hdiv
 obtain⟨u,hu⟩:=hdiv
 have h₀:=(dvd_dvd_iff_associated.mpr he).2
 have h₁:u.totalDegree=0:=by
  obtain⟨t,h⟩:=h₀
  have hc:=congrArg MvPolynomial.totalDegree h
  rw[totalDegree_mul_of_isDomain hn (by intro hz;rw[hz,mul_zero] at h;exact hr.ne_zero h)] at hc
  have hu':=congrArg MvPolynomial.totalDegree hu
  rw[totalDegree_mul_of_isDomain hr.ne_zero (by intro hz;rw[hz,mul_zero] at hu;exact hn hu)] at hu'
  omega
 rw[totalDegree_eq_zero_iff_eq_C.mp h₁,mul_comm] at hu
 refine⟨u.coeff 0,fun hz=>hn (by rw[hu,hz,map_zero,zero_mul]),?_⟩
 rw[←hu]
 refine ign ((ify hf hH).trans hF) (le_trans ?_ ht)
 obtain⟨t,rfl⟩:=hH
 rw[totalDegree_mul_of_isDomain hp.ne_zero (right_ne_zero_of_mul hf)]
 omega
end
section
open Module
section
theorem igu(hr:R≠0)(ht:R.totalDegree≤204):
  affineHilbertFunction (Ideal.span {R}) 500≤16673702:=by
 have he:=affineHilbertFunction_span_singleton hr (ht.trans (by decide:204≤500))
 have hk:Nat.choose 299 3≤Nat.choose (500-R.totalDegree+3) 3:=
  Nat.choose_le_choose 3 (by omega)
 rw[Nat.card_fin,show 500+3=503 by decide,show Nat.choose 503 3=21084251 by
  rw[Nat.choose_eq_descFactorial_div_factorial];decide] at he
 rw[show Nat.choose 299 3=4410549 by rw[Nat.choose_eq_descFactorial_div_factorial];decide] at hk
 have hu:(4410549:ℚ)≤Nat.choose (500-R.totalDegree+3) 3:=by exact_mod_cast hk
 apply Nat.cast_le (α:=ℚ) |>.mp
 norm_num only[Nat.cast_ofNat] at he ⊢
 linarith only[he,hu]
theorem igw(hr:R≠0)(ht:R.totalDegree≤204)
  (he:∀z∈T,eval (j z) R=0):
  ∃(ι:Type) (_:Fintype ι) (z:ι→ ↥T),Fintype.card ι≤16673702 ∧
   ∀Q:MvPolynomial Coord E,Q.totalDegree≤500 →
   (∀i,eval (j (z i)) Q=0)→ ∀y∈T,eval (j y) Q=0:=by
 let I:=Ideal.span {R}
 let D:=quotientDegreeLE I 500
 have h₀ (z:T):∀p∈I,aeval (j z.val) p=0:=by
  intro p hp
  obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
  rw[aeval_eq_eval,map_mul,he _ z.property,zero_mul]
 let e (z:T):D →ₗ[E] E:=
  (Ideal.Quotient.liftₐ I (aeval (j z.val)) (h₀ z)).toLinearMap.domRestrict D
 obtain⟨ι,z,hz,hs,hi⟩:=exists_linearIndependent' E e
 let:=Fintype.ofInjective z hz
 refine⟨ι,inferInstance,z,?_,?_⟩
 · have h:=hi.fintype_card_le_finrank
   rw[Module.finrank_linearMap,Module.finrank_self,mul_one] at h
   exact h.trans (igu hr ht)
 intro Q hQ hz' y hy
 let x:D:=⟨Ideal.Quotient.mk I Q,mk_mem_quotientDegreeLE hQ⟩
 have he' (w:T):e w x=eval (j w.val) Q:=by rw[←aeval_eq_eval];rfl
 rw[←show e ⟨y,hy⟩ x=eval (j y) Q from he' _]
 have ha:e ⟨y,hy⟩∈Submodule.span E (Set.range (e ∘ z)):=by
  rw[hs];exact Submodule.subset_span (Set.mem_range_self _)
 refine Submodule.span_induction (p:=fun u _=>u x=0) ?_ rfl ?_ ?_ ha
 · rintro _ ⟨i,rfl⟩
   exact(he' _).trans (hz' i)
 · intro u v _ _ hu hv
   rw[LinearMap.add_apply,hu,hv,add_zero]
 intro a u _ hu
 rw[LinearMap.smul_apply,hu,smul_zero]
end
section
namespace dRn
abbrev Shape:=(Fin 3 →₀ ℕ)
abbrev ahI(k:Type) [Field k]:=MvPolynomial (Fin 3) (Polynomial k)
variable{x:Shape}
variable{S:Finset Shape}{g:Shape→ℕ}
abbrev Tape(k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ):=
 (x:S)→ Polynomial.degreeLT k (g x.val)
def pack(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Tape k S g →ₗ[k] ahI k where
 toFun v:= ∑x:S,monomial x.val (v x).val
 map_add' v w:=by
  simp only[Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
 map_smul' c v:=by
  simp only[Pi.smul_apply,Submodule.coe_smul_of_tower,
   RingHom.id_apply,Finset.smul_sum,smul_monomial]
theorem aGt(v:Tape k S g)(x:S):
  (pack k S g v).coeff x.val=(v x).val:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
 simp
theorem aGv(v:Tape k S g)(hx:x∉S):
  (pack k S g v).coeff x=0:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
 refine sum_eq_zero fun y _=> ?_
 split
 · next he=>exact False.elim (hx (he ▸ y.property))
 rfl
theorem aGu(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Function.Injective (pack k S g):=by
 intro x y he
 ext i:1
 exact Subtype.ext (by rw[←aGt,he,aGt])
instance aHi:Module.Finite k (Tape k S g):=by
 have(x:S):Module.Finite k (Polynomial.degreeLT k (g x.val)):=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
   (Polynomial.degreeLTEquiv k (g x.val)).injective
 unfold Tape
 infer_instance
theorem aHh(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  finrank k (Tape k S g)= ∑x∈S,g x:=by
 unfold Tape
 rw[Module.finrank_pi_fintype]
 simp only[(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
 exact Finset.sum_attach _ _
def igq(n:ℕ):=Finsupp.degreeLEFinset (Fin 3) n
abbrev Table(k:Type) [Field k] (n r:ℕ):=Tape k (igq n) (fun _=>r+1)
def expand(k:Type)[Field k](n r:ℕ):=pack k (igq n) (fun _=>r+1)
theorem igx(k:Type)[Field k](n r:ℕ):
  finrank k (Table k n r)=(n+3).choose 3*(r+1):=by
 have h:=aHh k (igq n) (fun _=>r+1)
 rw[igq] at h
 simp only[sum_const,smul_eq_mul,Finsupp.card_degreeLEFinset,Fintype.card_fin] at h
 exact h
theorem igm(u:Table k n m):
  (expand k n m u).totalDegree≤n∧(Raw.flip (expand k n m u)).natDegree≤ m:=by
 constructor
 · apply Finset.sup_le
   intro t ht
   have hx:t∈igq n:=by
    by_contra hn
    exact(mem_support_iff.mp ht) (aGv u hn)
   exact Finsupp.mem_degreeLEFinset.mp hx
 apply Raw.ifx.mpr
 intro t
 by_cases he:t∈igq n
 · have hp:(expand k n m u).coeff t=(u ⟨t,he⟩).val:=aGt u ⟨t,he⟩
   rw[hp]
   have hh:=(u ⟨t,he⟩).property
   rw[Polynomial.mem_degreeLT] at hh
   by_cases hz:(u ⟨t,he⟩).val=0
   · rw[hz,Polynomial.natDegree_zero];omega
   exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hh)
 rw[expand,aGv u he,Polynomial.natDegree_zero]
 omega
theorem igt(P:Polynomial k)(i:Coord):(aNd P i).natDegree≤P.natDegree:=by
 unfold aNd
 induction i.val with
 | zero=>exact le_rfl
 | succ n ih=>
  rw[Function.iterate_succ_apply']
  exact(Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)
theorem igv{P:Polynomial k}(hp:P.natDegree≤136659)(u:Table k n m):
  (eval (aNd P) (expand k n m u)).natDegree≤ m+136659*n:=by
 obtain⟨ht,h⟩:=igm u
 conv=>lhs;rw[(expand k n m u).as_sum,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro x hx
 rw[eval_monomial,Finsupp.prod]
 have h₁:x.degree≤n:=(le_totalDegree hx).trans ht
 have h₂:=Raw.ifx.mp h x
 refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (show
  ((expand k n m u).coeff x).natDegree+136659*x.degree≤ m+136659*n by omega))
 refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
 rw[Finsupp.degree_eq_sum,mul_sum]
 have hh (i:Coord):=Polynomial.natDegree_pow_le_of_le (x i) ((igt P i).trans hp)
 refine(sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
  (sum_le_sum fun i _=> ?_)
 simpa only[mul_comm] using hh i
end dRn
end
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{ρ:K →+* k}{Z₁ Z₂:MvPolynomial (Fin 3) (Polynomial k)}
open Module
section
namespace dRn
variable{U:Type} [Fintype U]
abbrev igj(k:Type) [Field k] (n m:ℕ):=Polynomial.degreeLT k (m+136659*n+1)
instance igy (k:Type) [Field k] (n m:ℕ):
  Module.Finite k (igj k n m):=
 Module.Finite.of_injective (Polynomial.degreeLTEquiv k _).toLinearMap
  (Polynomial.degreeLTEquiv k _).injective
theorem igz(k:Type)[Field k](U:Type)[Fintype U](n m:ℕ):
  finrank k (U→igj k n m)=Fintype.card U*(m+136659*n+1):=by
 rw[Module.finrank_pi_fintype]
 simp only[igj,(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,
  Fintype.card_fin,sum_const,smul_eq_mul,card_univ]
def read(P:Polynomial k)(hp:P.natDegree≤136659)(n m:ℕ):
  Table k n m →ₗ[k] igj k n m:=
 let L:=((aeval (aNd P)).toLinearMap.restrictScalars k).comp (expand k n m)
 L.codRestrict (igj k n m) (by
  intro u
  change aeval (aNd P) (expand k n m u)∈Polynomial.degreeLT k _
  rw[aeval_eq_eval,Polynomial.mem_degreeLT]
  by_cases h:eval (aNd P) (expand k n m u)=0
  · rw[h,Polynomial.degree_zero];exact WithBot.bot_lt_coe _
  exact(Polynomial.natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_of_le (igv hp u)))
theorem pick(x:U→ Polynomial k)(hx:∀i,(x i).natDegree≤136659)
  (h:Fintype.card U*(m+136659*n+1)<(n+3).choose 3*(m+1)):
  ∃G:MvPolynomial Coord (Polynomial k),G≠0∧G.totalDegree≤n ∧
   (Raw.flip G).natDegree≤ m∧ ∀i,eval (aNd (x i)) G=0:=by
 let L:=LinearMap.pi (fun i=>read (x i) (hx i) n m)
 have h':finrank k (U→igj k n m)<finrank k (Table k n m):=by
  rw[igz,igx];exact h
 obtain⟨u,hu,hn⟩:=(show ∃u,u∈LinearMap.ker L∧u≠0 from by
  by_contra! he
  exact LinearMap.ker_ne_bot_of_finrank_lt (f:=L) h'
   (eq_bot_iff.mpr (fun u hu=>(Submodule.mem_bot _).mpr (he u hu))))
 have hi:expand k n m u≠0:=fun e=>hn
  (aGu _ _ _ (e.trans (map_zero (expand k n m)).symm))
 refine⟨_,hi,(igm u).1,(igm u).2,?_⟩
 intro i
 rw[←aeval_eq_eval]
 exact congrArg (fun y:igj k n m=>y.val)
  (congrFun (LinearMap.mem_ker.mp hu) i)
end dRn
end
section
theorem igg(U:Type)[Fintype U](hu:Fintype.card U≤16673702):
  Fintype.card U*(600000000+136659*500+1)<(500+3).choose 3*(600000000+1):=by
 rw[Nat.choose_eq_descFactorial_div_factorial]
 exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (by decide)
theorem aEn(hr:R≠0)(ht:R.totalDegree≤204)
  (hs:T⊆f.aaR)(he:∀z∈T,eval (ajD E ρ f z) R=0):
  ∃G:MvPolynomial Coord (Polynomial k),G≠0∧G.totalDegree≤500 ∧
   (Raw.flip G).natDegree≤600000000 ∧
   ∀z∈T,eval (ajD E ρ f z) (toE G)=0:=by
 obtain⟨U,hU,z,hz,hh⟩:=igw hr ht he
 let y (i:U):=(f.g (z i)).map ρ
 have hy (i:U):(y i).natDegree≤136659:=by
  exact(Polynomial.natDegree_map_le ..).trans (f.anE (hs (z i).property))
 obtain⟨G,hG,hg,hc,hj⟩:=dRn.pick (n:=500) (m:=600000000) y hy (igg U hz)
 refine⟨_,hG,hg,hc,hh _ ?_ ?_⟩
 · rw[Raw.ajn];exact hg
 intro i
 change eval (ν ∘ aNd (y i)) (toE G)=0
 rw[←map_eval,hj i,map_zero]
def if7(R:MvPolynomial Coord E)(j:K→ Coord→E)(T:Finset K):=
 ∃Q, ¬ R∣Q∧Q.totalDegree≤500∧ ∀z∈T,eval (j z) Q=0
theorem igp(hr:Prime R)(ht:R.totalDegree≤204)
  (hs:T⊆f.aaR)(he:∀z∈T,eval (ajD E ρ f z) R=0):
  if7 R (ajD E ρ f) T∨ ∃a:E,a≠0∧aeU k (C a*R):=by
 obtain⟨G,hG,hg,hc,hj⟩:=aEn hr.ne_zero ht hs he
 by_cases hd:R∣toE G
 · exact .inr (igr hr hG hd hc hg)
 exact .inl ⟨toE G,hd,by rw[Raw.ajn];exact hg,hj⟩
end
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable{κ₀:K →+* k}
variable[CharP E 2130706433]
open ahk ahk.Dual
theorem igo(w:aj0 f a)(hp:Prime R)(hv:1≤v)(hc:v≤40)
  (hw:abo Fin.val v R)(ht:1≤R.totalDegree)(hm:R.totalDegree≤204)
  (hl:v≤2*R.totalDegree)(hi:ahk.gc6.jet θ R.totalDegree v≤c)
  (hs:T⊆f.aaR)(hz:∀z∈T,eval (ajD E κ₀ f z) R=0)
  (he:∀z∈T,eval (ajD E κ₀ f z) (pderiv 2 R)≠0):
  if7 R (ajD E κ₀ f) T ∨
   (T.card:ℚ)≤(a:ℚ)*(a+1)*(4*c^3/V^2):=by
 rcases igp hp hm hs hz with h|⟨t,ht',h'⟩
 · exact .inl h
 right
 obtain⟨δ,hδ⟩:=auD k E
 have hn:Prime (C t*R):=
  (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr ht').map C)).prime hp
 have hd:(C t*R).totalDegree=R.totalDegree:=by
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn.ne_zero) hp.ne_zero,totalDegree_C,zero_add]
 have hu:abo Fin.val v (C t*R):=by
  intro x hx
  rw[mem_support_iff,coeff_C_mul] at hx
  exact hw x (mem_support_iff.mpr (right_ne_zero_of_mul hx))
 have q:=ifJ κ₀ hδ f hs h' (fun z h=>by rw[map_mul,hz z h,mul_zero])
  (fun z h=>by rw[pderiv_C_mul,map_mul,eval_C];exact mul_ne_zero ht' (he z h))
 exact q.aav w hn hv hc hu (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
end
section
theorem igl{A B:Type} [CommRing A][CommRing B](π:A →+* B)
  {r:A}(hp:Prime (π r))(h:∀q:A,π r∣π q→ r∣q):Prime r:=by
 refine⟨fun he=>hp.ne_zero (by rw[he,map_zero]),fun hu=>hp.not_isUnit (hu.map π),?_⟩
 intro x y hm
 have hg:=map_dvd π hm
 rw[map_mul] at hg
 exact(hp.dvd_or_dvd hg).imp (h x) (h y)
section Dilation
variable{t u:E}
def stepSize(t:E)(i:Fin 3):=if i=2 then t else 1
def aQI(t:E):MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E:=aeval (fun i:Coord=>C (stepSize t i)*(MvPolynomial.X i:MvPolynomial Coord E))
theorem igf(t:E)(i:Coord):
  aQI t (MvPolynomial.X i)=C (stepSize t i)*MvPolynomial.X i:=aeval_X _ _
theorem igc(t a:E):
  aQI t (C a)=C a:=(aQI t).commutes a
theorem iga(h:t*u=1)(R:MvPolynomial Coord E):
  aQI u (aQI t R)=R:=by
 have he:(aQI u).comp (aQI t)=AlgHom.id E (MvPolynomial Coord E):=by
  ext i
  rw[AlgHom.comp_apply,igf,map_mul,igc,igf,←mul_assoc,←map_mul]
  have hh:stepSize t i*stepSize u i=1:=by unfold stepSize;split<;>simp[h]
  rw[hh,map_one,one_mul];rfl
 exact DFunLike.congr_fun he R
theorem igd(t:E)(R:MvPolynomial Coord E):
  (aQI t R).support⊆R.support:=by
 intro m hm
 by_contra hn
 have hu:=mem_support_iff.mp hm
 apply hu
 rw[as_sum R,map_sum,coeff_sum]
 refine sum_eq_zero fun n hn'=> ?_
 have he:n≠m:=fun e=>hn (e ▸ hn')
 rw[aQI,aeval_monomial]
 change (C _*_:MvPolynomial Coord E).coeff m=0
 simp only[Finsupp.prod,mul_pow,prod_mul_distrib,←map_pow,←map_prod,←mul_assoc,←map_mul]
 have hb:(∏i∈n.support,(MvPolynomial.X i:MvPolynomial Coord E)^n i)=monomial n 1:=by
  rw[monomial_eq,map_one,one_mul];rfl
 rw[hb,C_mul_monomial]
 simp[coeff_monomial,he]
end Dilation
variable{t u:E}
theorem igb(h:t*u=1)(hp:Prime R):Prime (aQI t R):=by
 apply igl (aQI u).toRingHom
 · change Prime (aQI u (aQI t R))
   rw[iga h];exact hp
 intro q hq
 have hh:=map_dvd (aQI t) hq
 change aQI t (aQI u _)∣aQI t (aQI u q) at hh
 rwa[iga ((mul_comm _ _).trans h),iga ((mul_comm _ _).trans h)] at hh
theorem ige(h:t*u=1)(R:MvPolynomial Coord E):
  (aQI t R).totalDegree=R.totalDegree:=by
 have he:(aQI t R).support=R.support:=by
  refine Subset.antisymm (igd t R) ?_
  exact(show(aQI u (aQI t R)).support=R.support by rw[iga h]) ▸
   igd u (aQI t R)
 rw[totalDegree,totalDegree,he]
theorem if9(t:E)(x:Coord→E)(R:MvPolynomial Coord E):
  eval x (aQI t R)=eval (fun i=>stepSize t i*x i) R:=by
 rw[←aeval_eq_eval,←aeval_eq_eval]
 have he:(aeval x).comp (aQI t)=aeval (fun i=>stepSize t i*x i):=by
  ext i
  rw[AlgHom.comp_apply,igf,map_mul,aeval_C,aeval_X,aeval_X]
  rfl
 exact DFunLike.congr_fun he R
theorem if8(t:E)(R:MvPolynomial Coord E):
  pderiv 2 (aQI t R)=C t*aQI t (pderiv 2 R):=by
 induction R using MvPolynomial.induction_on with
 | C a=>rw[igc,pderiv_C,map_zero,mul_zero]
 | add p q h₁ h₂=>rw[map_add,map_add,h₁,h₂,map_add,map_add,mul_add]
 | mul_X p i h=>
  rw[map_mul,pderiv_mul,h,igf,pderiv_C_mul,pderiv_mul,map_add,map_mul,map_mul,igf]
  by_cases he:i=2
  · subst i
    rw[pderiv_X_self,map_one,show stepSize t 2=t by simp[stepSize]];ring
  rw[pderiv_X_of_ne he,map_zero]
  ring
end
section
variable[Algebra E F]
local notation "φ₀" => algebraMap E F
local notation "expand₀" => MvPolynomial.map (σ:=Coord) (algebraMap E F)
variable{D₀:MvPolynomial (Fin 3) F}
def project(l:F →ₗ[E] E)(P:MvPolynomial Coord F):MvPolynomial Coord E:=
 ∑m∈P.support,monomial m (l (P.coeff m))
theorem ahR(l:F →ₗ[E] E)(P:MvPolynomial Coord F)(m:Coord →₀ ℕ):
  (project l P).coeff m=l (P.coeff m):=by
 rw[project,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
 · intro n _ h
   simp[coeff_monomial,h]
 · intro h
   simp[notMem_support_iff.mp h]
theorem aBK(l:F →ₗ[E] E)(D₀:MvPolynomial Coord F)(R:MvPolynomial Coord E):
  project l (D₀*expand₀ R)=project l D₀*R:=by
 ext m
 rw[ahR,coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro z _
 rw[coeff_map,ahR,mul_comm,mul_comm _ (R.coeff z.2),←Algebra.smul_def,map_smul,
  smul_eq_mul]
theorem igs(l:F →ₗ[E] E)(hl:l 1=1)(R:MvPolynomial Coord E):
  project l (expand₀ R)=R:=by
 ext m
 rw[ahR,coeff_map]
 have hh:=l.map_smul (R.coeff m) (1:F)
 rwa[Algebra.smul_def,mul_one,hl,smul_eq_mul,mul_one] at hh
theorem igk(h:expand₀ R∣expand₀ Q):R∣Q:=by
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero E (one_ne_zero:(1:F)≠0)
 let b:=(l 1)⁻¹•l
 have hb:b 1=1:=by rw[show b 1=(l 1)⁻¹*l 1 from rfl,inv_mul_cancel₀ hl]
 obtain⟨P,hP⟩:=h
 refine⟨project b P,?_⟩
 rw[←igs b hb Q,hP,mul_comm,aBK,mul_comm]
theorem igh(h:Prime (expand₀ R)):Prime R:=
 igl _ h (fun _=>igk)
theorem ahK(R:MvPolynomial Coord E):(expand₀ R).support=R.support:=
 support_map_of_injective _ (algebraMap E F).injective
theorem dZy(R:MvPolynomial Coord E):(expand₀ R).totalDegree=R.totalDegree:=by
 rw[totalDegree,totalDegree,ahK]
end
end ie4
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
namespace baw.rR3
open Polynomial MvPolynomial Finset
open K1 (I K node)
open a6C (L a7X)
open dZW (dZ0 kbG d0b)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH)
open dRo.mvx (mvJ mvO mvN toGeo5 mv7 mwc
 mvP mv1 mvA mvz mvy mvH mvI
 mvG mv3 mv4 mv5)
open bd8.dTf
open lEO (lEJ)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open dRo.mCk
section
abbrev rR4:ℕ:=178276
def rR0(k:ℕ):ℕ:=
 max (4*k) (2+(2*k*(mDk-rR4)+(rR4-k)-1)/(rR4-k))
theorem rR1{k:ℕ}(hk:k≤136659):rR0 k≤550802:=by
 unfold rR0
 apply max_le
 · omega
 have hd:0<rR4-k:=by unfold rR4;omega
 have hh:=(Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(mDk-rR4)+(rR4-k)-1 <
   550801*(rR4-k) by unfold rR4 mDk;omega)
 omega
structure rR2 where
 gfZ:ℕ
 word:I→K
structure Decode(M:rR2) (Γ:Finset K) where
 scalar:K→ Polynomial K
 distinct:Set.InjOn scalar (Γ:Set K)
 degree:∀z∈Γ,(scalar z).natDegree≤ mCn+M.gfZ
 akt:∀z∈Γ,rR4≤(univ.filter fun i:I=>(scalar z).eval (node i)=M.word i).card
def rSa(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),0]
lemma rSb (M : rR2) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (rSa M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [rSa, Matrix.cons_val_zero] at h0
  have hL : a7X (F.scalar a) = a7X (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) dVZ h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem rR5(M:rR2){Γ:Finset K}
  (_F:Decode M Γ){C:Ideal bdH}(hP:C.IsPrime)(hdim:mvy C 1)
  {c:mwh}(_hc:geX c.1){D:bdH}(hD:mwv D c)(hprop:D∉C)
  (pt:K→Fin 4→dVZ)(hinj:Set.InjOn pt (Γ:Set K))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤ mv4 (pt γ))
  (honD:∀γ∈Γ_C,MvPolynomial.eval (pt γ) D=0):
  (Γ_C.card:ℚ)≤ mxj C c:=by
 classical
 let cs:Fin 4→mwh:= ![c,myy,myy,myy]
 have hcov:mwi cs:=mxi (i:=1) (by simp[cs,mx4,mx3,myy,myx])
 have hdiv:=mxr hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
  (by simpa[cs] using hD) hprop Γ_C (fun γ=>mv4 (pt γ)) (fun _=>1)
  (fun a ha b hb heq=>hinj (hsub ha) (hsub hb) (mv5 heq))
  (fun γ hγ=>myh hP hdim (honC γ hγ) hprop (honD γ hγ))
 have hsum: ∑γ∈Γ_C,((1:ℕ):ℚ)*mya cs (mv4 (pt γ)) ∅ = (Γ_C.card:ℚ):=by
  simp[mye]
 rw[hsum] at hdiv
 simpa[cs,mxj] using hdiv
def rR7(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,ι sL.derivative,0,0]
lemma rR8 (M : rR2) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (rR7 M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [rR7, Matrix.cons_val_zero] at h0
  have hL : a7X (F.scalar a) = a7X (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) dVZ h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma rR6(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(γ:K){f:bdH}
  (hZ:mCj f)(hE:∀m∈f.support,m 2=0):
  MvPolynomial.eval (rR7 M F γ) f=MvPolynomial.eval (rSa M F γ) f:=by
 rw[MvPolynomial.eval_eq',MvPolynomial.eval_eq']
 refine Finset.sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · change rR7 M F γ 2^m 2=rSa M F γ 2^m 2
   rw[hE m hm,pow_zero,pow_zero]
 · change rR7 M F γ 3^m 3=rSa M F γ 3^m 3
   rw[hZ m hm,pow_zero,pow_zero]
theorem rSd(M:rR2){Γ:Finset K}
  (F:Decode M Γ){C:Ideal bdH}{c:dVZ}
  (hY:MvPolynomial.X 0-MvPolynomial.C c∈C)
  (pt:K→Fin 4→dVZ)
  (hpt0:∀γ∈Γ,pt γ 0=algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤ mv4 (pt γ)):
  Γ_C.card≤1:=by
 refine Finset.card_le_one.mpr fun a ha b hb=> ?_
 have h1:=RingHom.mem_ker.mp (honC a ha hY)
 have h2:=RingHom.mem_ker.mp (honC b hb hY)
 simp only[map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at h1 h2
 rw[hpt0 a (hsub ha)] at h1
 rw[hpt0 b (hsub hb)] at h2
 have hL:a7X (F.scalar a)=a7X (F.scalar b):=
  IsFractionRing.injective (Polynomial L) dVZ (h1.trans h2.symm)
 exact F.distinct (hsub ha) (hsub hb)
  (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem rSe (M : rR2) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 983 ≤ M.gfZ) (hhi : M.gfZ ≤ 5588)
    {C : Ideal bdH} (hP : C.IsPrime) (hdim : mvy C 1)
    {P : dTg} (hCh : geX P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : bdH} (hRcap : mwv R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : mDx h R ∉ C)
    (pt : K → Fin 4 → dVZ)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : bdH, mCj f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (rSa M F γ) f)
    (hdeg_pos : 1 ≤ mxj C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ mv4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (rR0 (mCn + M.gfZ) : ℚ) * mxj C (P, 0) := by
  classical
  set m := M.gfZ
  set k := mCn + m
  have hkT : k < rR4 := by dsimp only [k, m, mCn, rR4]; omega
  have hkp : k < bb9 := by dsimp only [k, m, mCn, bb9]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, mCn]; omega
  have hRZ : mCj R := mDa hRcap
  have hsepCap : mwv (mDx h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact mxR (mDi (by omega) (by omega) le_rfl (by omega) le_rfl) (mCY hRcap)
    · exact mxR (mDi (by omega) (by omega) (by omega) (by omega) le_rfl) (mCZ hRcap)
  have hsepZ : mCj (mDx h R) := mDe h hRZ
  have hsepE : h = 1 → ∀ m ∈ (mDx h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [mDx, ↓reduceIte]; exact mCi (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (mDx h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (mDx h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (mDx h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ mxj C (P, 0) :=
    rR5 M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.akt
  have hnn : 0 ≤ mxj C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (rR0 k : ℚ) := by
      have : 1 ≤ rR0 k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * mxj C (P, 0) := by simpa using hbad_le
      _ ≤ (rR0 k : ℚ) * mxj C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * mxj C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := mDz h R k (d0b i) (algebraMap K L (M.word i))
      have hQ_cap : mwv Q (myl (2 * k) (P, 0)) :=
        mC0 hCh h hh hact hRcap k hk3 _ _
      have hQZ : mCj Q := mDg h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (mCo 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : bdH).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : bdH).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (mDx 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : bdH) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold mCo at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, mCh (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q mDz at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → bdH),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (mDx 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : bdH) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (mDx h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) dVZ
                (Polynomial.C ((a7X (F.scalar γ)).eval (d0b i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (mDx h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (mDv (a7X (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [rSa, mDv] using this
        have hdegL : (a7X (F.scalar γ)).natDegree ≤ k := by
          rw [a7X, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [rSa, mDv, Q] using
          mCJ h hh hRZ hRE (by omega) hkp (d0b i) (algebraMap K L (M.word i))
            (a7X (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (mDx h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((a7X (F.scalar γ0)).eval (d0b i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) dVZ (by simpa using hdiff0)
        have hsub0 : (a7X (F.scalar γ0)).eval (d0b i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (a7X (F.scalar γ0)).eval (d0b i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [a7X, d0b, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := rR5 M F hP hdim (mxa hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (a7X (F.scalar γ)).eval (d0b i) = algebraMap K L (M.word i) := by
            rw [a7X, d0b, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (mxl hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * mxj C (P, 0)⌋₊
    have hinc := mC1 hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((rR4 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((mDk - rR4 : ℕ) : ℚ) * ((2 * k : ℚ) * mxj C (P, 0)) := by
      have h1 : (((rR4 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((mDk - rR4) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((rR4 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < rR4 - k by omega)
    have hceil_le : ((2 * k * (mDk - rR4) : ℕ) : ℚ) ≤
        (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * ((rR4 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (mDk - rR4) ≤
          (2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) * (rR4 - k) := by
        have hD : 0 < rR4 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (mDk - rR4) + (rR4 - k) - 1) (rR4 - k)
        have hmod := Nat.mod_lt (2 * k * (mDk - rR4) + (rR4 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) ≤
        (rR0 k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * mxj C (P, 0) := by
      have hmul : ((rR4 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((rR4 - k : ℕ) : ℚ) *
            ((((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * mxj C (P, 0)) := by
        calc ((rR4 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((mDk - rR4 : ℕ) : ℚ) * ((2 * k : ℚ) * mxj C (P, 0)) := hincQ
          _ = ((2 * k * (mDk - rR4) : ℕ) : ℚ) * mxj C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) *
                ((rR4 - k : ℕ) : ℚ)) * mxj C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ mxj C (P, 0) + mxj C (P, 0) +
            (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * mxj C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ)) * mxj C (P, 0) := by
          ring
      _ ≤ (rR0 k : ℚ) * mxj C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem rSc(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(hlo:983≤M.gfZ)(hhi:M.gfZ≤5588)
  {C:Ideal bdH}(hP:C.IsPrime)(hdim:mvy C 1)
  {P:dTg}(hCh:geX P)(h:ℕ)(hh:h=1∨h=2)
  (hact:(h=1→1≤P.2.1)∧(h=2→1≤P.2.2.1))
  {R:bdH}(hRcap:mwv R (P,0))(hRE:h=1→ ∀m∈R.support,m 2=0)
  (hRinC:R∈C)(hsep_nC:mDx h R∉C)
  (hdeg_pos:1≤ mxj C (P,0))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤ mv4 (rSa M F γ)):
  (Γ_C.card:ℚ)≤(rR0 (mCn+M.gfZ):ℚ)*mxj C (P,0):=
 rSe M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
  (rSa M F) (rSb M F) (fun _ _ _ _ _=>rfl) hdeg_pos hsub honC
lemma rR9(M:rR2){Γ:Finset K}
  (F:Decode M Γ){C:Ideal bdH}(hP:C.IsPrime)(hdim:mvy C 1)
  {P:dTg}(hCh:geX P)(hd:1≤P.1)
  (pt:K→Fin 4→dVZ)(hinj:Set.InjOn pt (Γ:Set K))
  {γ:K}(hγ:γ∈Γ)(honC:C≤ mv4 (pt γ))
  (hY:MvPolynomial.X 0-MvPolynomial.C (pt γ 0)∉C):
  1≤ mxj C (P,0):=by
 have hcap:mwv (MvPolynomial.X 0-MvPolynomial.C (pt γ 0)) (P,0):=
  mxV (mxR (mDi hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) mxM) (mxK _ _)
 have hc:=rR5 M F hP hdim hCh hcap hY pt hinj (Γ_C:={γ})
  (Finset.singleton_subset_iff.mpr hγ)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];exact honC)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];simp)
 simpa using hc
end
section
theorem rSg(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(hlo:983≤M.gfZ)(hhi:M.gfZ≤5588)
  {d:ℕ}(hd1:1≤d)(hdp:d<bb9)
  {R:bdH}(hirr:Irreducible R)
  (hRcap:mwv R ((d,d,0,d),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (rSa M F γ) R=0):
  (Γ_R.card:ℚ)≤(rR0 (mCn+M.gfZ):ℚ)*(d:ℚ)^2:=by
 classical
 set k:=mCn+M.gfZ
 have hRZ:mCj R:=mDa hRcap
 have hRE:∀m∈R.support,m 2=0:=fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1
 by_cases hsep0:MvPolynomial.pderiv 1 R=0
 ·
  have hZ0:∀m∈R.support,m 1=0:=by
   intro m hm
   by_contra hne
   have hpos:0< m 1:=Nat.pos_of_ne_zero hne
   have hlt:m 1<bb9:=by
    have hm_cap:=hRcap m hm
    simp only[gfj,Set.mem_ofPred_eq] at hm_cap
    omega
   let m':=m-Finsupp.single 1 1
   have hm_eq:m'+Finsupp.single 1 1=m:=by
    ext i;simp only[m',Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply]
    split_ifs with hi
    · subst hi;omega
    · omega
   have hc:=congrArg (fun p:bdH=>p.coeff m') hsep0
   rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero,hm_eq] at hc
   have hm'1:(m' 1+1:ℕ)=m 1:=by
    have:=congrFun (congrArg DFunLike.coe hm_eq) 1
    simp at this;omega
   change R.coeff m*((m' 1+1:ℕ):dVZ)=0 at hc
   rw[hm'1] at hc
   rcases mul_eq_zero.mp hc with h0 | h0
   · exact MvPolynomial.mem_support_iff.mp hm h0
   · exact mDl hpos hlt h0
  let r:Polynomial dVZ:= ∑m∈R.support,Polynomial.monomial (m 0) (R.coeff m)
  have hR_eq:R=Polynomial.aeval (MvPolynomial.X (0:Fin 4):bdH) r:=by
   rw[R.as_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
   rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Fin.prod_univ_four,hZ0 m hm,hRE m hm,hRZ m hm,pow_zero,pow_zero,pow_zero,
    mul_one,mul_one,mul_one]
  have hr_irr:Irreducible r:=by
   have hne:r≠0:=fun h0=>hirr.ne_zero (by rw[hR_eq,h0,map_zero])
   let ret:bdH →+* Polynomial dVZ:=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0,0,0]
   have hret:∀p:Polynomial dVZ,ret (Polynomial.aeval (MvPolynomial.X 0) p)=p:=by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n c=>simp[ret,Polynomial.C_mul_X_pow_eq_monomial]
   refine⟨fun hu=>hirr.not_isUnit (by rw[hR_eq];exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
    fun a b hab=> ?_⟩
   have hmul:R=Polynomial.aeval (MvPolynomial.X 0) a*Polynomial.aeval (MvPolynomial.X 0) b:=by
    rw[hR_eq,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)):=ha.map ret
     rwa[hret] at hu'
   · right
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)):=hb.map ret
     rwa[hret] at hu'
  have hcard1:Γ_R.card≤1:=by
   refine Finset.card_le_one.mpr fun a ha b hb=> ?_
   have hev:∀γ∈Γ_R,r.eval (rSa M F γ 0)=0:=by
    intro γ hγ
    have h0:=honR γ hγ
    rw[hR_eq] at h0
    have hcomp:∀p:Polynomial dVZ,
      MvPolynomial.eval (rSa M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
       p.eval (rSa M F γ 0):=by
     intro p
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>simp[map_add,hp,hq]
     | monomial n c=>simp[Polynomial.eval_monomial]
    rwa[hcomp] at h0
   obtain⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr (hev a ha)
   have hlin_nu:¬ IsUnit (Polynomial.X-Polynomial.C (rSa M F a 0)):=by
    intro hu
    have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_X_sub_C] at h0
    exact one_ne_zero h0
   have hq_u:IsUnit q:=(hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
   have hq_ne:q≠0:=hq_u.ne_zero
   have hq_C:q=Polynomial.C (q.coeff 0):=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
   have hq0_ne:q.coeff 0≠0:=fun h0=>hq_ne (by rw[hq_C,h0,map_zero])
   have hb0:=hev b hb
   rw[hq,hq_C,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C] at hb0
   have hab_eq:rSa M F a 0=rSa M F b 0:=
    (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
   exact rSb M F (hsub ha) (hsub hb) (by
    have hL:a7X (F.scalar a)=a7X (F.scalar b):=
     IsFractionRing.injective (Polynomial L) dVZ hab_eq
    have hs:F.scalar a=F.scalar b:=
     Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
    funext i;simp[rSa,hs])
  have hC1:1≤rR0 k:=le_trans (by dsimp only[k,mCn];omega:1≤4*k) (le_max_left _ _)
  have hd2:1≤d^2:=by nlinarith
  have hnat:Γ_R.card≤rR0 k*d^2:=hcard1.trans (Nat.mul_le_mul hC1 hd2)
  exact_mod_cast hnat
 ·
  let π:bdH →ₐ[dVZ] MvPolynomial (Fin 2) dVZ:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,0]
  let ι2:MvPolynomial (Fin 2) dVZ →ₐ[dVZ] bdH:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1]
  have hπι:∀p:MvPolynomial (Fin 2) dVZ,π (ι2 p)=p:=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>rw[map_add,map_add,hp,hq]
   | mul_X p i hp=>
    rw[map_mul,map_mul,hp]
    fin_cases i<;>simp[π,ι2]
  have hιπ_free:∀f:bdH,mCj f→(∀m∈f.support,m 2=0)→ι2 (π f)=f:=by
   intro f hfZ hfE
   rw[f.as_sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[MvPolynomial.monomial_eq,map_mul,map_mul,MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
   congr 1
   rw[Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four,
    hfE m hm,hfZ m hm,pow_zero,pow_zero,mul_one,mul_one]
   simp[π,ι2]
  have hR_irr2:Irreducible (π R):=by
   refine⟨fun hu=>hirr.not_isUnit (by rw[←hιπ_free R hRZ hRE];exact hu.map ι2.toRingHom),fun a b hab=> ?_⟩
   have hmul:R=ι2 a*ι2 b:=by rw[←hιπ_free R hRZ hRE,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left;simpa[hπι] using ha.map π.toRingHom
   · right;simpa[hπι] using hb.map π.toRingHom
  let C:Ideal bdH:=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R}
  have hker_sub:∀p:bdH,p-ι2 (π p)∈Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH):=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>
    rw[map_add,map_add,show p+q-(ι2 (π p)+ι2 (π q))=(p-ι2 (π p))+(q-ι2 (π q)) by ring]
    exact Ideal.add_mem _ hp hq
   | mul_X p i hp=>
    rw[map_mul,map_mul]
    have hid:p*MvPolynomial.X i-ι2 (π p)*ι2 (π (MvPolynomial.X i)) =
      (p-ι2 (π p))*MvPolynomial.X i+ι2 (π p)*(MvPolynomial.X i-ι2 (π (MvPolynomial.X i))):=by
     ring
    rw[hid]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    fin_cases i
    · simp[π,ι2]
    · simp[π,ι2]
    · change MvPolynomial.X 2-ι2 (π (MvPolynomial.X 2))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_two,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inr rfl)
    · change MvPolynomial.X 3-ι2 (π (MvPolynomial.X 3))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_three,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inl rfl)
  have hC_eq:C=(Ideal.span {π R}).comap π.toRingHom:=by
   apply le_antisymm
   · rw[Ideal.span_le]
     rintro f (rfl | rfl | rfl)
     · simp[π]
     · simp[π]
     · exact Ideal.subset_span rfl
   · intro f hf
     rw[Ideal.mem_comap,Ideal.mem_span_singleton] at hf
     obtain⟨q,hq⟩:=hf
     have hq':π f=π R*q:=hq
     have hspan_le:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)≤C:=
      Ideal.span_mono (by intro x hx;rcases hx with rfl | rfl<;>simp)
     have hιπ_mem:ι2 (π f)∈C:=by
      rw[hq',map_mul,hιπ_free R hRZ hRE]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
     have:=Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
     rwa[sub_add_cancel] at this
  have hC_prime:C.IsPrime:=by
   rw[hC_eq]
   have:(Ideal.span {π R}).IsPrime:=
    (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
   exact Ideal.IsPrime.comap π.toRingHom
  have hsep_nC:mDx 1 R∉C:=by
   intro hmem
   rw[hC_eq,Ideal.mem_comap,Ideal.mem_span_singleton] at hmem
   obtain⟨q,hq⟩:=hmem
   have hq':π (mDx 1 R)=π R*q:=hq
   have hd1:(π (mDx 1 R)).degreeOf 1<(π R).degreeOf 1:=by
    have hEq:π (mDx 1 R)=MvPolynomial.pderiv 1 (π R):=by
     rw[show mDx 1 R=MvPolynomial.pderiv 1 R by simp[mDx]]
     rw[R.as_sum,map_sum,map_sum,map_sum,map_sum]
     refine Finset.sum_congr rfl fun m hm=> ?_
     have hmon:MvPolynomial.monomial m (R.coeff m) =
       MvPolynomial.C (R.coeff m)*MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1:=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
       Fin.prod_univ_four,hRE m hm,hRZ m hm,pow_zero,pow_zero,mul_one,mul_one,mul_assoc]
     rw[hmon]
     simp[π,Derivation.leibniz,MvPolynomial.pderiv_X]
    rw[hEq]
    have hpos1:0<(π R).degreeOf 1:=by
     by_contra h0;push Not at h0
     have hz:MvPolynomial.pderiv 1 (π R)=0:=by
      ext e;rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero]
      have:e+Finsupp.single 1 1∉(π R).support:=by
       intro hmem'
       have:=MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
       simp at this;omega
      rw[MvPolynomial.notMem_support_iff.mp this];simp
     rw[←hEq] at hz
     have hsepZ:=mDe 1 hRZ
     have hsepE:∀m∈(mDx 1 R).support,m 2=0:=by
      simp only[mDx, ↓reduceIte];exact mCi hRE 1
     have:=hιπ_free (mDx 1 R) hsepZ hsepE
     rw[hz,map_zero] at this
     exact hsep0 (by simpa[mDx] using this.symm)
    rw[MvPolynomial.degreeOf_eq_sup,Finset.sup_lt_iff hpos1]
    intro e he
    rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at he
    have hne_c:(π R).coeff (e+Finsupp.single 1 1)≠0:=by
     intro h0;exact he (by simp[h0])
    have hle:=MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
    simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hle
    omega
   have hne_s:π (mDx 1 R)≠0:=by
    intro h0
    have hsepZ:=mDe 1 hRZ
    have hsepE:∀m∈(mDx 1 R).support,m 2=0:=by
     simp only[mDx, ↓reduceIte];exact mCi hRE 1
    have:=hιπ_free (mDx 1 R) hsepZ hsepE
    rw[h0,map_zero] at this
    exact hsep0 (by simpa[mDx] using this.symm)
   have hq_ne:q≠0:=fun h0=>hne_s (by rw[hq',h0,mul_zero])
   have hdeg_mul:=MvPolynomial.degreeOf_mul_eq (n:=1) hR_irr2.ne_zero hq_ne
   rw[←hq'] at hdeg_mul
   omega
  let cs:Fin 4→mwh:= ![((d,d,0,d),0),mwU,mwC,((d,d,0,d),0)]
  have hChD:geX (d,d,0,d):=by unfold geX;dsimp only;omega
  have hcov:mwi cs:=
   ⟨⟨2,by simp[cs,mwC]⟩,⟨2,by simp[cs,mwC]⟩,
    ⟨2,by simp[cs,mwC]⟩,⟨1,by simp[cs,mwU]⟩⟩
  have hP0_prime:(Ideal.span ({MvPolynomial.X 3}:Set bdH)).IsPrime:=
   (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
  have hX3_reg:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal bdH) (MvPolynomial.X 3)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
    simp[MvPolynomial.X_ne_zero]))
  have hdim3:mvy (Ideal.span ({MvPolynomial.X 3}:Set bdH)) 3:=by
   simpa using mvG hX3_reg mvH
  have hX2_nP0:MvPolynomial.X 2∉Ideal.span ({MvPolynomial.X 3}:Set bdH):=by
   rw[Ideal.mem_span_singleton]
   intro ⟨q,hq⟩
   have:=congrArg (MvPolynomial.eval ![0,0,1,0]) hq
   simp at this
  have hP1_prime:(Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)).IsPrime:=by
   let π32:bdH →+* MvPolynomial (Fin 2) dVZ:=π.toRingHom
   have heq:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)=RingHom.ker π32:=by
    apply le_antisymm
    · rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π32,π]
    · intro f hf
      have h0:π f=0:=RingHom.mem_ker.mp hf
      have hsub:=hker_sub f
      rw[h0,map_zero,sub_zero] at hsub
      exact hsub
   rw[heq];exact RingHom.ker_isPrime π32
  have hX2_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3}:Set bdH)) (MvPolynomial.X 2)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
  have hP1_eq:Ideal.span ({MvPolynomial.X 3}:Set bdH)⊔Ideal.span {MvPolynomial.X 2} =
    Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH):=by
   rw[←Ideal.span_union];congr 1
  have hdim2:mvy (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)) 2:=by
   rw[←hP1_eq];exact mvG hX2_reg hdim3
  have hR_nP1:R∉Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH):=by
   intro hmem
   have hker:π R=0:=by
    have hle:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)≤RingHom.ker π.toRingHom:=by
     rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π]
    exact RingHom.mem_ker.mp (hle hmem)
   exact hR_irr2.ne_zero hker
  have hR_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)) R):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
  have hC_sup:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)⊔Ideal.span {R}=C:=by
   dsimp only[C];rw[←Ideal.span_union];congr 1;ext x;simp[or_assoc,or_comm]
  have hdim1:mvy C 1:=by
   rw[←hC_sup];exact mvG hR_reg hdim2
  have hdegC_le:mxj C ((d,d,0,d),0)≤(d:ℚ)^2:=by
   have hstep0:=myi cs ⊥ ({0,2,3}:Finset (Fin 4)) 1 (by decide) (by simpa using mvH)
    (MvPolynomial.X 3) (by simpa[cs] using mxP) hX3_reg
   have hstep1:=myi cs (Ideal.span {MvPolynomial.X 3}) ({0,3}:Finset (Fin 4)) 2 (by decide)
    (by simpa using hdim3) (MvPolynomial.X 2) (by simpa[cs,mwC] using mxO) hX2_reg
   have hstep2:=myi cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) ({0}:Finset (Fin 4)) 3 (by decide)
    (by simpa using hdim2) R (by simpa[cs] using hRcap) hR_reg
   rw[bot_sup_eq] at hstep0
   rw[hP1_eq] at hstep1
   rw[hC_sup] at hstep2
   have hbot:=myb cs (fun i=>by fin_cases i<;>[exact hChD;exact mw7;exact mw6;exact hChD])
   have hfin:insert (1:Fin 4) ({0,2,3}:Finset (Fin 4))=Finset.univ:=by decide
   have hins1:insert (2:Fin 4) ({0,3}:Finset (Fin 4))=({0,2,3}:Finset (Fin 4)):=by decide
   have hins2:insert (3:Fin 4) ({0}:Finset (Fin 4))=({0,3}:Finset (Fin 4)):=by decide
   rw[hfin] at hstep0;rw[hins1] at hstep1;rw[hins2] at hstep2
   have hcur:=myc hdim1 (cs:=cs)
    (fun i=>by fin_cases i<;>[exact hChD;exact mw7;exact mw6;exact hChD])
    (by
     have h1:cs 1=mwU:=rfl
     have h2:cs 2=mwC:=rfl
     have h3:cs 3=((d,d,0,d),0):=rfl
     rw[h1,h2,h3]
     simp only[mx4,mx3,mwX,mwW,mwU,mwC,myy,myx]
     omega)
   have hI4:I4 (cs 0) (cs 1) (cs 2) (cs 3)=(d:ℤ)^2:=by
    simp only[cs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
     Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,I4,mwU,mwC,
     M4,M4Z,mw0]
    ring
   calc mxj C ((d,d,0,d),0)
     = mya cs C {0}:=hcur.symm
    _≤ mya cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) {0,3}:=hstep2
    _≤ mya cs (Ideal.span {MvPolynomial.X 3}) {0,2,3}:=hstep1
    _≤ mya cs ⊥ Finset.univ:=hstep0
    _=(I4 (cs 0) (cs 1) (cs 2) (cs 3):ℚ):=hbot
    _=(d:ℚ)^2:=by rw[hI4];push_cast;rfl
  have honC:∀γ∈Γ_R,C≤ mv4 (rR7 M F γ):=by
   intro γ hγ
   rw[show C=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R} from rfl,Ideal.span_le]
   rintro f (rfl | rfl | rfl)
   · simp[mv4,RingHom.mem_ker,rR7]
   · simp[mv4,RingHom.mem_ker,rR7]
   · rw[SetLike.mem_coe,mv4,RingHom.mem_ker,rR6 M F γ hRZ hRE]
     exact honR γ hγ
  by_cases hconstY:∃c:dVZ,MvPolynomial.X 0-MvPolynomial.C c∈C
  · obtain⟨c,hc⟩:=hconstY
    have hc1:=rSd M F hc (rR7 M F) (fun _ _=>rfl) hsub honC
    have hC1:1≤rR0 k:=le_trans (by dsimp only[k,mCn];omega:1≤4*k) (le_max_left _ _)
    have hd2:1≤d^2:=by nlinarith
    exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
  · push Not at hconstY
    rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0,hγ0⟩
    · simp;positivity
    · have hdeg1:=rR9 M F hC_prime hdim1 hChD hd1
       (rR7 M F) (rR8 M F) (hsub hγ0) (honC γ0 hγ0)
       (hconstY (rR7 M F γ0 0))
      have hcnt:=rSe M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
       ⟨fun _=>hd1,fun h=>by omega⟩ hRcap (fun _=>hRE)
       (Ideal.subset_span (by simp)) hsep_nC
       (rR7 M F) (rR8 M F)
       (fun γ _ f hfZ hfE=>rR6 M F γ hfZ (hfE rfl))
       hdeg1 hsub honC
      exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem rSf(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(hlo:983≤M.gfZ)(hhi:M.gfZ≤5588)
  {d0:ℕ}(hdp:d0<bb9)
  {R:bdH}(hRne:R≠0)(hRcap:mwv R ((d0,d0,0,d0),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (rSa M F γ) R=0):
  (Γ_R.card:ℚ)≤550802*(d0:ℚ)^2:=by
 classical
 set k:=mCn+M.gfZ
 have hC_le_cp:(rR0 k:ℚ)≤550802:=by exact_mod_cast rR1 (by unfold k mCn;omega)
 suffices hgen:∀(D:ℕ) (P:bdH) (Γ_P:Finset K),
   P≠0→ P.totalDegree≤D→D<bb9 →
   mCj P→(∀m∈P.support,m 2=0) →
   Γ_P⊆Γ→(∀γ∈Γ_P,MvPolynomial.eval (rSa M F γ) P=0) →
   (Γ_P.card:ℚ)≤(rR0 k:ℚ)*(P.totalDegree:ℚ)^2 by
  have htd_le:R.totalDegree≤d0:=by
   refine Finset.sup_le fun m hm=> ?_
   have hm_cap:=hRcap m hm
   simp only[gfj,Set.mem_ofPred_eq] at hm_cap
   rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_four];omega
  have hres:=hgen d0 R Γ_R hRne htd_le hdp (mDa hRcap)
   (fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
  have htdQ:(R.totalDegree:ℚ)≤(d0:ℚ):=by exact_mod_cast htd_le
  calc (Γ_R.card:ℚ)≤(rR0 k:ℚ)*(R.totalDegree:ℚ)^2:=hres
   _≤(550802:ℚ)*(d0:ℚ)^2:=
     mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
 intro D
 induction D using Nat.strong_induction_on with
 | ind D ih=>
  intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
  by_cases htd0:P.totalDegree=0
  ·
   have hP_C:P=MvPolynomial.C (P.coeff 0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
   have hc0:P.coeff 0≠0:=fun h0=>hPne (by rw[hP_C,h0,map_zero])
   have hempty:Γ_P= ∅ := by
    rw[Finset.eq_empty_iff_forall_notMem]
    intro γ hγ
    have h0:=honP γ hγ
    rw[hP_C,MvPolynomial.eval_C] at h0
    exact hc0 h0
   simp only[hempty,Finset.card_empty,Nat.cast_zero]
   positivity
  · by_cases hirr:Irreducible P
    · have hPcap:mwv P ((P.totalDegree,P.totalDegree,0,P.totalDegree),0):=by
       intro m hm
       have hdeg:m.degree≤P.totalDegree:=MvPolynomial.le_totalDegree hm
       rw[Finsupp.degree_eq_sum,Fin.sum_univ_four] at hdeg
       simp only[gfj,Set.mem_ofPred_eq]
       have h2:=hPE m hm;have h3:=hPZ m hm
       omega
      exact rSg M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
       hirr hPcap hPsub honP
    ·
     have hnu:¬ IsUnit P:=by
      intro hu
      obtain⟨u,hu⟩:=hu
      have h1:(P*(u⁻¹:bdHˣ)).totalDegree=0:=by
       rw[←hu,Units.mul_inv];simp
      rw[MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
      omega
     have hfac:∃A B:bdH,P=A*B∧ ¬ IsUnit A∧ ¬ IsUnit B:=by
      rw[irreducible_iff] at hirr
      push Not at hirr
      exact hirr hnu
     obtain⟨A,B,hAB,hAnu,hBnu⟩:=hfac
     have hAne:A≠0:=fun h0=>hPne (by rw[hAB,h0,zero_mul])
     have hBne:B≠0:=fun h0=>hPne (by rw[hAB,h0,mul_zero])
     have hAtd_pos:0<A.totalDegree:=by
      by_contra h0;push Not at h0
      have hAC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hAnu (by rw[hAC];exact(isUnit_iff_ne_zero.mpr (fun h=>hAne (by rw[hAC,h,map_zero]))).map MvPolynomial.C)
     have hBtd_pos:0<B.totalDegree:=by
      by_contra h0;push Not at h0
      have hBC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hBnu (by rw[hBC];exact(isUnit_iff_ne_zero.mpr (fun h=>hBne (by rw[hBC,h,map_zero]))).map MvPolynomial.C)
     have htd_add:P.totalDegree=A.totalDegree+B.totalDegree:=by
      rw[hAB];exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
     have hdeg_add_var:∀i:Fin 4,(A*B).degreeOf i=A.degreeOf i+B.degreeOf i:=
      fun i=>MvPolynomial.degreeOf_mul_eq hAne hBne
     have hP3:P.degreeOf 3=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPZ n hn))
     have hP2:P.degreeOf 2=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPE n hn))
     have hAZ:mCj A:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hBZ:mCj B:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hAE:∀m∈A.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     have hBE:∀m∈B.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     let Γ_A:=Γ_P.filter fun γ=>MvPolynomial.eval (rSa M F γ) A=0
     let Γ_B:=Γ_P.filter fun γ=>MvPolynomial.eval (rSa M F γ) B=0
     have hcov:Γ_P⊆Γ_A ∪ Γ_B:=by
      intro γ hγ
      have h0:=honP γ hγ
      rw[hAB,map_mul] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h2⟩)
     have hcard_le:Γ_P.card≤Γ_A.card+Γ_B.card:=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
     have hA_cnt:=ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     have hB_cnt:=ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     calc (Γ_P.card:ℚ)≤(Γ_A.card:ℚ)+(Γ_B.card:ℚ):=by exact_mod_cast hcard_le
      _≤(rR0 k:ℚ)*(A.totalDegree:ℚ)^2+(rR0 k:ℚ)*(B.totalDegree:ℚ)^2:=
        add_le_add hA_cnt hB_cnt
      _≤(rR0 k:ℚ)*((A.totalDegree:ℚ)+(B.totalDegree:ℚ))^2:=by
        have hnnC:(0:ℚ)≤(rR0 k:ℚ):=Nat.cast_nonneg _
        have hnnAB:(0:ℚ)≤2*(A.totalDegree:ℚ)*(B.totalDegree:ℚ):=by positivity
        nlinarith
      _=(rR0 k:ℚ)*(P.totalDegree:ℚ)^2:=by rw[htd_add];push_cast;rfl
end
end
end baw.rR3
end
section
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open dRo.dTh (bdH)
open dRo.mvx (mvJ mvL mvM)
open bd8.dTf (mwv gfj)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open baw.rR3
variable{Q:bdH}{H₀:Flow.Raw}
structure nku(h:ℕ):Prop where
 low:1097≤h
 high:h≤5588
theorem rYA(pk:baE.gip.Agreement g w₀ Γ h):
  ∃M:rR2, ∃D:Decode M Γ,M.gfZ=h∧D.scalar=g:=by
 obtain⟨r,B,V,F,a,hC,hR,he⟩:=pk
 have hd:∀z∈Γ,(g z).natDegree≤131071+h:=by
  intro z hz
  have hb:=hC.degree z hz
  omega
 exact⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem rYy(M:rR2)(D:Decode M Γ)(hd:D.scalar=g)
  (w₀ z:K)(hs:∀m∈Q.support,m 3=0):
  eval (rSa M D z) Q=eval (kfg g w₀ z) (rename Fin.castSucc Q):=by
 rw[rYx,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
 refine sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · rfl
 change _^m 3=_^m 3
 rw[hs m hm,pow_zero,pow_zero]
theorem nkH(pk:baE.gip.Agreement g w₀ Γ h)(ht:nku h)(hs:Γ'⊆Γ)
  (hn:F≠0)(hw:degreeOf 2 F=0)(hf:Fixed F)(hd:bbh F<bb9)
  (hz:∀z∈Γ',aeval (point g w₀ z) F=0):
  (Γ'.card:ℚ)≤550802*(bbh F:ℚ)^2:=by
 obtain⟨H,q⟩:=Flow.h5o hn
 obtain⟨Q,hQ⟩:=q.four hf.2
 have he:Q≠0:=by intro hh;rw[hh,map_zero] at hQ;exact q.akE hQ.symm
 have hc:=q.rYz hQ le_rfl hw hf.1
 obtain⟨M,D,hm,hD⟩:=rYA pk
 apply rSf M D (hm.symm ▸ (show 983≤h by have:=ht.low;omega)) (hm.symm ▸ ht.high) hd he hc hs
 intro z h'
 rw[rYy M D hD w₀ z (dRo.mCk.mDa hc),hQ]
 exact q.zeros _ _ _ (hz z h')
end ahk.Geo
end
end
section
noncomputable section
namespace ahk.Geo.baE.gip
set_option backward.isDefEq.respectTransparency false
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open baw.avW (fzd)
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
variable{H:Raw}{f:lI2}{g:a5j}{s:K}{t Γ:Finset K}
variable{J:Ideal lI2}{d w h:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
theorem pxD(hf:owe slots (pxe f)≤247000):f.totalDegree<bb9:=by
 have hh:=(pxF f).trans hf
 have hk:(f.totalDegree:ℚ)<2130706433:=by
  norm_num[gc6.c,θ] at hh
  linarith
 exact_mod_cast hk
theorem pxl(hw:0<degreeOf 2 f)(hd:f.totalDegree<bb9):
  pderiv 2 f∉Ideal.span {f}:=by
 have hn:pderiv 2 f≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (nmx hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
 rw[Ideal.mem_span_singleton]
 exact fun h=>(kfc hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
theorem pxi(hw:0<degreeOf 2 f):
  mixed (Ideal.span {f}) [d3a (extent f) (depth f),d3a (extent f) (depth f)] ≤
   16*owe slots (pxe f)^3/Dual.V^2:=by
 have hn:f≠0:=by rintro rfl;simp at hw
 apply(sjM (pxb hw) (le_max_right ..) hn (sjB f)).trans
 rw[Nat.cast_max,pw8]
 exact ifN (pw9 f) le_rfl
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical Pointwise
variable{H:Raw}{f e:lI2}{g:a5j}{s z:K}{t Γ Δ:Finset K}
variable{J:Ideal lI2}{d w h n a:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
variable{A B:MvPolynomial (Fin 3) dVZ}
variable{D:ie4.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap dVZ Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) dVZ
local notation "x₀" => (2:dVZ)⁻¹
section
abbrev sjA:=MvPolynomial (Fin 3) dVZ
def sjG(i:Fin 5):Fin 3:=if h:i.val<3 then ⟨i.val,h⟩ else 0
theorem retract(f:lI2):rename sjG (pxe f)=f:=by
 have he:sjG ∘ rqG slots=id:=by funext i;fin_cases i<;>rfl
 rw[pxe,rename_rename,he,rename_id];rfl
theorem pxg(hp:Prime (pxe f)):Prime f:=by
 apply ie4.igl pxe.toRingHom hp
 intro q hq
 have hh:rename sjG (pxe f)∣rename sjG (pxe q):=map_dvd _ hq
 rwa[retract,retract] at hh
theorem pxq(he:bb4 H=pxe f):∃A:sjA,wide₃ A=f:=by
 refine⟨rename sjG H,?_⟩
 rw[map_rename]
 change rename sjG (bb4 H)=_
 rw[he,retract]
def pj(g:a5j)(s z:K):Fin 3→dVZ:=kfg g s z ∘ rqG slots
theorem mny(A:sjA):
  aeval (jets g s z) (wide₃ A)=algebraMap dVZ Ω (eval (pj g s z) A):=by
 rw[aeval_eq_eval,map_eval]
 rfl
theorem pxI:(2:dVZ)≠0:=by
 exact fun h=>Nat.not_dvd_of_pos_of_lt (by decide:0<2) (by decide:2<2130706433)
  ((CharP.cast_eq_zero_iff dVZ 2130706433 2).mp (by simpa using h))
theorem sjD(hD:D.g=g)(s z:K):
  ie4.ajD dVZ ρ₀ D z=fun i=>ie4.stepSize 2 i*pj g s z i:=by
 subst g
 funext i
 fin_cases i
 · exact(one_mul _).symm
 · exact(one_mul _).symm
 change bX (a7X (D.g z)).derivative.derivative=2*bX (Polynomial.hasseDeriv 2 _)
 rw[←mDB,map_mul,map_ofNat]
theorem mVN(hD:D.g=g)(s z:K)(A:sjA):
  eval (ie4.ajD dVZ ρ₀ D z) (ie4.aQI x₀ A)=eval (pj g s z) A:=by
 rw[ie4.if9,sjD hD s z]
 have he:(fun i=>ie4.stepSize x₀ i*(ie4.stepSize 2 i*pj g s z i))=pj g s z:=by
  funext i
  rw[←mul_assoc]
  unfold ie4.stepSize
  split<;>simp[pxI]
 rw[he]
theorem pw7(hD:D.g=g)(hA:wide₃ A=f)
  (hz:aeval (jets g s z) f=0):
  eval (ie4.ajD dVZ ρ₀ D z) (ie4.aQI x₀ A)=0:=by
 rw[mVN hD s z]
 rwa[←hA,mny,map_eq_zero_iff _ (algebraMap dVZ Ω).injective] at hz
theorem pw6(hD:D.g=g)(hA:wide₃ A=f)
  (hz:aeval (jets g s z) (pderiv 2 f)≠0):
  eval (ie4.ajD dVZ ρ₀ D z) (pderiv 2 (ie4.aQI x₀ A))≠0:=by
 rw[ie4.if8,map_mul,eval_C,mVN hD s z]
 rw[←hA,pderiv_map,mny] at hz
 exact mul_ne_zero (inv_ne_zero pxI) (fun h=>hz (by rw[h,map_zero]))
theorem pxo(hD:D.g=g)(s:K)(hA:wide₃ A=f)
  (he:ie4.if7 (ie4.aQI x₀ A) (ie4.ajD dVZ ρ₀ D) Γ):
  ∃Q:lI2, ¬f∣Q∧Q.totalDegree≤500∧ ∀z∈Γ,aeval (jets g s z) Q=0:=by
 obtain⟨Q,hq,hd,hu⟩:=he
 refine⟨wide₃ (ie4.aQI 2 Q),?_,?_,?_⟩
 · rw[←hA]
   intro h
   have hh:=map_dvd (ie4.aQI x₀) (ie4.igk h)
   rw[ie4.iga (mul_inv_cancel₀ pxI)] at hh
   exact hq hh
 · rwa[ie4.dZy,ie4.ige (mul_inv_cancel₀ pxI)]
 intro z hz
 have hh:=hu z hz
 rw[sjD hD s z] at hh
 rw[mny,ie4.if9,hh,map_zero]
end
section
theorem sjK(hf:owe slots (pxe f)<11):
  f.totalDegree≤204∧depth f≤40:=by
 have h₁:=(pxF f).trans_lt hf
 rw[pw8] at hf
 have h₂:=((pw9 f).pxf Dual.slope).trans_lt hf
 norm_num[gc6.c,Plane.a,θ] at h₁ h₂
 have h₃:(f.totalDegree:ℚ)<205:=by linarith only[h₁]
 have h₄:(depth f:ℚ)<41:=by linarith only[h₂]
 have he:f.totalDegree<205:=by exact_mod_cast h₃
 have he':depth f<41:=by exact_mod_cast h₄
 omega
theorem pw5(hA:wide₃ A=f):
  abo Fin.val (depth f) (ie4.aQI x₀ A):=by
 intro x hx
 rw[ie4.ifB]
 exact le_sup (f:=fsP fzd)
  (show x∈f.support by rw[←hA,ie4.ahK];exact ie4.igd _ _ hx)
theorem sjI(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:bb4 H=pxe f)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)(hb:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)≠0):
  (∃Q:lI2, ¬f∣Q∧Q.totalDegree≤500∧ ∀z∈Γ,aeval (jets g s z) Q=0) ∨
  (Γ.card:ℚ)≤a*(a+1:ℚ)*(4*owe slots (pxe f)^3/V^2):=by
 obtain⟨A,hA⟩:=pxq he
 obtain⟨ht,hu⟩:=sjK hf
 have hq:Prime A:=ie4.igh (F:=Ω) (by rwa[hA])
 have hq':=ie4.igb (inv_mul_cancel₀ pxI) hq
 have hd:(ie4.aQI x₀ A).totalDegree=f.totalDegree:=by
  rw[ie4.ige (inv_mul_cancel₀ pxI),←hA,ie4.dZy]
 have h₁:1≤f.totalDegree:=hv.trans_le (degreeOf_le_totalDegree ..)
 have h₂:=pxa f
 letI:Infinite dVZ:=Infinite.of_injective bX (IsFractionRing.injective ..)
 have h₃:=ie4.igo hw hq' (pxb hv) hu (pw5 hA)
  (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (c:=owe slots (pxe f))
  (by rw[pw8,hd]) hs
  (fun z h=>pw7 hD hA (hz z h))
  (fun z h=>pw6 hD hA (hb z h))
 exact h₃.imp_left (pxo hD s hA)
end
section
variable{Q:lI2}
theorem sjN(hv:1≤w)(hd:w≤d)(hq:Q.totalDegree≤500):
  Q∈(d3a d w)^500:=by
 have hu (i:Fin 3):MvPolynomial.X i∈d3a d w:=by
  rw[sjL]
  exact ifj fzd (fun i=>Fin.elim0 i) (by omega) (by omega) _
 exact ie4.ifR (d3a d w) (AlgHom.id Ω lI2) (rTY d w).1 hu hq
theorem pxG(hp:Prime f):dim (Ideal.span {f})=2:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
  (Ideal.isPrime_span_singleton_of_prime hp).ne_top
 rw[Nat.card_fin] at hd
 exact Nat.succ.inj hd
theorem pxh(hz:∀z∈Γ,aeval (jets g s z) f=0):
  ∀z∈Γ,jets g s z∈zeroLocus Ω (Ideal.span {f}):=by
 intro z h p hp
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
 rw[map_mul,hz z h,zero_mul]
theorem pxJ(hp:Prime f)(hw:0<degreeOf 2 f)
  (he:bb4 H=pxe e)(hc:Bound H (extent f) (depth f) ![0,0])
  (hq:¬f∣Q)(hd:Q.totalDegree≤500)(hm:e=f∨e=Q)
  (hg:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)
  (ht:∀z∈Γ,aeval (jets g s z) Q=0)
  (hv:∀z∈Γ,ajR e (jets g s z)):
  (Γ.card:ℚ)≤66063*500*(16*owe slots (pxe f)^3/V^2):=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hp
 have hn:=pxG hp
 have hu:Q∉Ideal.span {f}:=fun he=>hq (Ideal.mem_span_singleton.mp he)
 obtain⟨L,hL⟩:=gds (n:=1) hi hu hn
 let M:=d3a (extent f) (depth f)
 have hgood:amg M:=rTY ..
 have hl:hEW [M]:=by simpa[hEW] using hgood
 have hw':=pxb hw
 have he':depth f≤extent f:=le_max_right ..
 have hc':∀I∈L,mass (jets g s) Γ 1 I≤66063*mixed I [M]:=by
  intro I h
  obtain⟨hi',hj,hq',hd'⟩:=hL.has I h
  apply rT5 hw' he' he hc hi' hd' _ hg hh hs hv
  rcases hm with rfl|rfl
  · exact hj (Ideal.mem_span_singleton_self _)
  exact hq'
 have hh':=rTP hL hl rfl (hgood.pow 500) (sjN hw' he' hd) hc' (by norm_num)
  (fun z h=>afF.mpr (ht z h))
 rw[Nat.cast_one,one_mul,hJv hl hn.le hgood,Nat.cast_ofNat] at hh'
 have hb:=rTN hi hn (pxh hz)
 have h₁:mixed (Ideal.span {f}) [M,M]≤16*owe slots (pxe f)^3/V^2:=
  pxi hw
 linarith only[h₁,hb,hh']
end
section
def nVi(a:ℕ):=((a:ℚ)*(a+1)+500000)*4/V^2
theorem pxy(hw:0<degreeOf 2 f):(1:ℚ)≤f.totalDegree:=by
 exact_mod_cast (show 1≤f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
theorem pxH{b x u v:ℚ}(ha:75184≤a)(hb:1≤b)
  (he:gc6.c θ*b≤x)
  (h:(u≤66063/4*(16*x^3/V^2)+b^2∧v≤a*(a+1:ℚ)*(4*x^3/V^2)) ∨
    (u≤550802*b^2∧v≤66063*500*(16*x^3/V^2))):
  u+v≤nVi a*x^3:=by
 have hh:=pow_le_pow_left₀ (mul_nonneg (gc6.hGw Dual.slope).le
  (zero_le_one.trans hb)) he 3
 have hx:b^2≤b^3:=by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
 have hy:(75184:ℚ)≤a:=by exact_mod_cast ha
 have hz:(5650000000:ℚ)≤a*(a+1:ℚ):=by nlinarith
 have hn:0≤x:=(mul_nonneg (gc6.hGw Dual.slope).le (zero_le_one.trans hb)).trans he
 have hr:=mul_le_mul_of_nonneg_right hz (pow_nonneg hn 3)
 norm_num[nVi,gc6.c,θ,V] at hh h ⊢
 rcases h with h | h<;>linarith only[h.1,h.2,hh,hx,sq_nonneg b,hr]
theorem pxp{x:ℚ}(ha:75184≤a)(hx:0≤x):
  66063*500*(16*x^3/V^2)≤a*(a+1:ℚ)*(4*x^3/V^2):=by
 have hy:(75184:ℚ)≤a:=by exact_mod_cast ha
 have hz:(66063*2000:ℚ)≤a*(a+1:ℚ):=by nlinarith
 have hh:=mul_le_mul_of_nonneg_right hz (show 0≤4*x^3/V^2 by positivity)
 exact le_trans (le_of_eq (by ring)) hh
theorem sjJ(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:bb4 H=pxe f)
  (hg:Agreement g s D.aaR h)(hh:h≤5588)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)(hb:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)≠0):
  (Γ.card:ℚ)≤a*(a+1:ℚ)*(4*owe slots (pxe f)^3/V^2):=by
 rcases sjI hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
 · have ht':∀z∈Γ,ajR f (jets g s z):=fun z h=>⟨1,hb z h⟩
   exact(pxJ hp hv he (pxA he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
    (pxp hw.allow (pvx ..))
 exact hu
end
section
theorem sjH(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:bb4 H=pxe f)(hg:Agreement g s D.aaR h)(hh:h≤5588)
  (hz:∀z∈Γ,aeval (jets g s z) f=0):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 let test z:=aeval (jets g s z) (pderiv 2 f)=0
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hw':=pxb hv
 have he':depth f≤extent f:=le_max_right ..
 have hc:=pxD (hf.le.trans (by norm_num))
 have hn:=pxl hv hc
 have hi:=Ideal.isPrime_span_singleton_of_prime hp
 have ht:∀z∈U,aeval (point g s z) (pderiv 2 (bb4 H))=0:=by
  intro z h
  rw[he,show pderiv 2 (pxe f)=pxe (pderiv 2 f) from pderiv_rename nsx 2 f,
   pxm]
  exact(mem_filter.mp h).2
 have hl₀:=pxx hw' he' he (pxA he) hi (pxG hp) rfl hn hc hg hh
  (hU.trans hs) (fun z h=>pxh hz z (hU h)) ht
 have hl₁:=sjJ hD (hW.trans hs) hw hf hp hv he hg hh
  (fun z h=>hz z (hW h)) (fun z h=>(mem_filter.mp h).2)
 have hm:=hl₀.trans (add_le_add_left
  (mul_le_mul_of_nonneg_left (pxi hv) (show(0:ℚ)≤66063/4 by norm_num)) _)
 refine le_trans (le_of_eq ?_) (pxH hw.allow (pxy hv) (pxF f)
  (Or.inl ⟨hm,hl₁⟩))
 exact_mod_cast (card_filter_add_card_filter_not test).symm
end
section
theorem pxn(hg:Agreement g s t h)(hh:nku h)(hs:Γ⊆t)
  (he:e≠0)(hw:degreeOf 2 e=0)(hd:e.totalDegree<bb9)
  (hz:∀z∈Γ,aeval (jets g s z) e=0):
  (Γ.card:ℚ)≤550802*(e.totalDegree:ℚ)^2:=by
 have hn:pxe e≠0:=(map_ne_zero_iff _ (rename_injective _ nsx)).mpr he
 have hw':degreeOf 2 (pxe e)=0:=by
  change degreeOf (rqG slots 2) (rename (rqG slots) e)=0
  rwa[degreeOf_rename_of_injective nsx]
 rw[←nkz e]
 exact nkH hg hh hs hn hw' (nkx e) (by rwa[nkz])
  (fun z h=>by rw[pxm];exact hz z h)
theorem sjF(he:e≠0)(hd:e.totalDegree<bb9):
  ∃i,khM e i≠0∧degreeOf 2 (khM e i)=0 ∧
   (khM e i).totalDegree≤e.totalDegree:=by
 induction heq₀:e.totalDegree using Nat.strong_induction_on generalizing e with
 | ind n ih=>
  by_cases hu:degreeOf 2 e=0
  · exact⟨0,he,hu,heq₀.le⟩
  have hn:pderiv 2 e≠0:=
   pderiv_ne_zero_of_natCast_ne_zero _ _
    (nmx (Nat.pos_of_ne_zero hu) ((degreeOf_le_totalDegree ..).trans_lt hd))
  have hp:=kfc hn
  obtain⟨i,hi,hj,hk⟩:=ih _ (hp.trans_eq heq₀) hn (hp.trans hd) rfl
  have heq (m:ℕ):khM e (m+1)=khM (pderiv 2 e) m:=by
   induction m with
   | zero=>rfl
   | succ m h=>exact congrArg (pderiv 2) h
  exact⟨i+1,by rw[heq];exact hi,by rw[heq];exact hj,
   by rw[heq];exact hk.trans (hp.trans_eq heq₀).le⟩
theorem pxj(hg:Agreement g s t h)(hh:nku h)(hs:Γ⊆t)
  (he:e≠0)(hd:e.totalDegree<bb9)
  (hz:∀z∈Γ,¬ ajR e (jets g s z)):
  (Γ.card:ℚ)≤550802*(e.totalDegree:ℚ)^2:=by
 obtain⟨i,hi,hj,hk⟩:=sjF he hd
 refine(pxn hg hh hs hi hj (hk.trans_lt hd) ?_).trans ?_
 · intro z h
   exact not_ne_iff.mp (fun hn=>hz z h ⟨i,hn⟩)
 gcongr
end
section
theorem pxd(l:Lift (pxe f) H):∃e:lI2,bb4 H=pxe e:=by
 have hv (i:Fin 5) (h:degreeOf i (pxe f)=0):degreeOf i (bb4 H)=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  exact fun m h'=>degreeOf_le_iff.mp h.le m (l.small h')
 have hh:Fixed (bb4 H):=⟨hv _ (nkx f).1,hv _ (nkx f).2⟩
 obtain⟨e,he⟩:=hh.pxk
 exact⟨e,he.symm⟩
theorem extract_size(l:Lift (pxe f) H)(he:bb4 H=pxe e):
  e.totalDegree≤f.totalDegree∧Bound H (extent f) (depth f) ![0,0]:=by
 have hm:pxe f∈ba8 slots Ω (extent f) (depth f) ![0,0]:=by
  rw[rTz];exact sjB f
 constructor
 · rw[←nkz,←nkz,←he]
   exact Finset.sup_mono l.small
 rw[qse,ba8,mem_restrictSupport_iff]
 rw[ba8,mem_restrictSupport_iff] at hm
 exact fun _ hx=>hm (l.small hx)
theorem extract_zero(l:Lift (pxe f) H)(he:bb4 H=pxe e)
  (hz:aeval (point g s z) (pxe f)=0):aeval (jets g s z) e=0:=by
 rw[←pxm,←he,h5A,l.zeros _ _ _ hz,map_zero]
theorem sjC(hg:Agreement g s t h)(hh:nku h)(hs:Γ⊆t)
  (hf:owe slots (pxe f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (l:Lift (pxe f) H)(he:bb4 H=pxe e)(hq:¬ f∣e)
  (hz:∀z∈Γ,aeval (point g s z) (pxe f)=0)(ha:75184≤a):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 let test z:= ¬ajR e (jets g s z)
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 obtain⟨hd,hc⟩:=extract_size l he
 have hn:e≠0:=fun h=>hq (h ▸ dvd_zero _)
 have hl₀:=pxj hg hh (hU.trans hs) hn
  (hd.trans_lt (pxD (hf.le.trans (by norm_num)))) (fun _ h=>(mem_filter.mp h).2)
 have hl₀':(U.card:ℚ)≤550802*(f.totalDegree:ℚ)^2:=hl₀.trans (by gcongr)
 have hl₁:=pxJ hp hv he hc hq (hd.trans ((sjK hf).1.trans (by decide)))
  (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h=>by rw[←pxm];exact hz z (hW h))
  (fun z h=>extract_zero l he (hz z (hW h))) (fun z h=>not_not.mp (mem_filter.mp h).2)
 refine le_trans (le_of_eq ?_) (pxH ha (pxy hv) (pxF f)
  (Or.inr ⟨hl₀',hl₁⟩))
 exact_mod_cast (card_filter_add_card_filter_not test).symm
end
section
theorem pxv{u:Ω}(hu:u≠0)(f:lI2):
  (C u*f).support=f.support:=by
 ext m
 rw[mem_support_iff,mem_support_iff,coeff_C_mul]
 exact⟨right_ne_zero_of_mul,fun h=>mul_ne_zero hu h⟩
theorem pxu{u:Ω}(hu:u≠0)(f:lI2):
  owe slots (pxe (C u*f))= owe slots (pxe f):=by
 rw[owe,owe,ggV,ggV,sjE,sjE]
 simp only[wt,pxv hu]
theorem sjO(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<11)(hp:Prime (pxe f))(hv:0<degreeOf 2 f)
  (hg:Agreement g s D.aaR h)(hh:nku h)
  (hz:∀z∈Γ,aeval (point g s z) (pxe f)=0):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 obtain⟨H,l⟩:=h5o hp.ne_zero
 obtain⟨e,he⟩:=pxd l
 by_cases hq:f∣e
 case neg=>exact sjC hg hh hs hf (pxg hp) hv l he hq hz hw.allow
 obtain⟨u,hu,hu'⟩:=l.dS9 (by rw[he];exact map_dvd pxe hq)
 have hq':Prime (C u*f):=
  (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (pxg hp)
 have he':bb4 H=pxe (C u*f):=by rw[map_mul,pxe,rename_C];exact hu'
 have hv':0<degreeOf 2 (C u*f):=by
  rw[degreeOf_eq_sup,pxv hu,←degreeOf_eq_sup];exact hv
 have hz':∀z∈Γ,aeval (jets g s z) (C u*f)=0:=by
  intro z h
  rw[map_mul,←pxm g s z f,hz z h,mul_zero]
 rw[←pxu hu]
 exact sjH hD hs hw (by rwa[pxu hu]) hq' hv' he' hg hh.high hz'
theorem rUw(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<11)(hp:Prime (pxe f))
  (hg:Agreement g s D.aaR h)(hh:nku h)
  (hz:∀z∈Γ,aeval (point g s z) (pxe f)=0):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
 case inr=>exact sjO hD hs hw hf hp hv hg hh hz
 have hq:=pxg hp
 have hm:1≤f.totalDegree:=by
  by_contra! ht
  obtain he:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
  have hn:f.coeff 0≠0:=fun h=>hq.ne_zero (he.trans (by rw[h,map_zero]))
  exact hq.not_isUnit (by rw[he];exact(isUnit_iff_ne_zero.mpr hn).map C)
 have ha:=pxn hg hh hs hq.ne_zero hv (pxD (hf.le.trans (by norm_num)))
  (fun z h=>by rw[←pxm];exact hz z h)
 have hn:0≤owe slots (pxe f):=pvx ..
 have hx:=pxH hw.allow (by exact_mod_cast hm) (pxF f)
  (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
 rwa[add_zero] at hx
end
section
open ahk.Certificate.Data
theorem pxB(p:Agreement g s t h)(ht:264940000000000000=t.card)
  (hw:(h≤1396∧a=76142)∨(h≤1861∧a=77074)∨(h≤5588∧a=84528)):
  ∃D:ie4.Family,D.g=g∧D.aaR=t∧ie4.aj0 D a:=by
 obtain⟨r,B,U,F,b,q,hm,hd⟩:=p
 let m:=if a=76142 then 19030 else if a=77074 then 19263 else 21126
 have hl:19030≤ m:=by unfold m;split_ifs<;>decide
 have hu:m≤21126:=by unfold m;split_ifs<;>decide
 have hf:∀{z},z∈t→(g z).natDegree≤94407+2*m:=by
  intro z hz
  refine(q.degree z hz).trans ?_
  unfold m
  split_ifs<;>omega
 have htight:∀{z},z∈t→(g z).natDegree≤136659:=by
  intro z hz
  exact(q.degree z hz).trans (by omega)
 refine⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
 change (m=19030∧a=76142)∨(m=19263∧a=77074)∨(m=21126∧a=84528)
 unfold m
 split_ifs<;>omega
theorem sjP(p:Agreement g s t h)(ht:264940000000000000=t.card)(hh:nku h)
  {F:R}(hp:Prime F)(hf:Fixed F)(hc:owe slots F<11)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) F=0):
  (Γ.card:ℚ)≤nVi 84528*owe slots F^3:=by
 obtain⟨D,hD,rfl,hw⟩:=pxB (a:=84528) p ht (.inr (.inr ⟨hh.high,rfl⟩))
 obtain⟨f,rfl⟩:=hf.pxk
 exact rUw hD hs hw hc hp p hh hz
end
end
end ahk.Geo.baE.gip
end
end
