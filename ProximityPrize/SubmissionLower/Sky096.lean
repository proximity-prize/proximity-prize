import ProximityPrize.SubmissionLower.JointSources
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
/- QuoinMix71 -/
section
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{x r y l u a c v t:ℚ}
theorem rHm(hx:0≤x)(hx':x≤80/1000)
  (hl:0≤l)(hl':l≤156/1000)
  (h:μ-x-l-(μ-y-((γ₀+x)*μ+r)-(Λ*l+u))≤κ₀*(μ-x-l-450/N₀)^2+ε₀):
  r+u<404/1000*x-y+2*κ₀*l*x:=by
 linarith only[h,hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem rGZ(hx:0≤x)(ha:0≤a)(ha':a≤156/1000)
  (hv:(136954/262144)*v≤(γ₀+x)*(a-v))(hc:c≤r+v-ρ*a):
  c≤r+203/1000*x:=by
 have hp:0<α₀+x:=by linarith
 apply(mul_le_mul_iff_right₀ hp).mp
 linarith only[hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
  mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem rHo(hx:0≤x)(hy:0≤y)
  (hr:r<404/1000*x-y)(ht:(γ₀+x)*(t-μ)≤r):t≤Λ:=by
 by_contra! hn
 linarith only[hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
  (by linarith:0≤γ₀+x)]
theorem rGY(hx:0≤x)(hx':x≤80/1000)(hy:0≤y)
  (hr:r<404/1000*x-y)(hm:μ≤t)(ht:(γ₀+x)*(t-μ)≤r)
  (hc:(1-t)*c≤α₀*r+((136954/262144)*ρ-(Λ-μ)*(γ₀+x))*(t-μ)):
  c≤r+203/1000*x:=by
 have h:t≤Λ:=rHo hx hy hr ht
 have hs:0<γ₀+x:=by linarith
 have h0:0≤r:=le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
 have h1:0≤(136954/262144)*ρ-(Λ-μ)*(γ₀+x):=by linarith
 have h2:(γ₀+x)*(1-t)*c≤ρ*(α₀+x)*r:=by
  linarith only[mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
 have h3:ρ*(α₀+x)≤3/2*((γ₀+x)*(1-t)):=by linarith only[hx,hy,hr,ht]
 have h4:c≤3/2*r:=by
  apply(mul_le_mul_iff_right₀ (mul_pos hs (by linarith:0<1-t))).mp
  linarith only[h2,mul_le_mul_of_nonneg_right h3 h0]
 linarith
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem rHi(h:mdH b≤229/1000)(hf:∀i∈b,0≤f i):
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
theorem rHk(h:mdH (hot p b)≤229/1000):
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
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
variable{x r y t:ℚ}
 (hs:s⊆b)(hc:mdH s=(136954/262144))(ho:mdH (b \ s)=γ₀+x)
 (hr:part (b \ s) (fun i=>p i-μ)=r)
 (hl:∀i∈s,p i≤t)(hh:∀i∈b \ s,t≤p i)
 (hx:0≤x)(hx':x≤80/1000)(hy:0≤y)(hr':r<404/1000*x-y)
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
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def Pass(w b:Finset ι)(p:ι→ℚ):Prop:=
 ∀s⊆b,s.card=136954→ ∀m⊆w \ b,
  mdH m-(part s p+part m p)≤κ₀*(mdH m-450/N₀)^2+ε₀
def score(w b:Finset ι)(p:ι→ℚ):=
 part b (fun i=>amv (p i))+part (w \ b) (fun i=>aDc (p i))
theorem dQ1(hw:w.card=262144)(hb:b⊆w)
  (hmin:178363≤b.card)(hmax:b.card≤199324)
  (ha:part w (fun i=>ajE (p i))≤156/1000)
  (hh:mdH (hot p w)≤229/1000)
  (hy:part w p≤μ)(htest:Pass w b p):
  score w b p<Λ*(μ-mdH (w \ b))-(μ-part w p):=by
 obtain⟨s,hs,hs',t,hl,hh'⟩:=rHh p (b:=b)
  (by norm_num:0<136954) (by omega)
 let x:=μ-mdH (w \ b)
 let y:=μ-part w p
 let r:=part (b \ s) (fun i=>p i-μ)
 have hw':mdH w=1:=by norm_num[mdH,hw]
 have hc:mdH s=(136954/262144):=by norm_num[mdH,hs']
 have hx:0≤x:=by
  unfold x
  rw[rG2 hb,hw']
  unfold mdH
  linarith [show(178363:ℚ)≤b.card by exact_mod_cast hmin]
 have hx':x≤80/1000:=by
  unfold x
  rw[rG2 hb,hw']
  unfold mdH
  linarith [show(b.card:ℚ)≤199324 by exact_mod_cast hmax]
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
   r+u<404/1000*x-y+2*κ₀*mdH d*x:=by
  have hm:=htest s hs hs' _ (sdiff_subset (t:=d))
  rw[rG2 hd,rHf hd,rHf hb] at hm
  rw[rHf hs] at hr
  apply rHm hx hx' (rG1 _) hd'
  rw[show μ-x=mdH (w \ b) by unfold x;ring,show μ-y=part w p by unfold y;ring]
  linarith only[hm,hr,hu]
 have hr':r<404/1000*x-y:=by
  have hr0:=he ∅ (empty_subset _) (by norm_num[mdH]) 0 (by simp[part,mdH])
  simpa[mdH] using hr0
 have hc':part b (fun i=>amv (p i))≤r+203/1000*x:=by
  rcases le_total t μ with ht|ht
  · exact rG6 hs hc ho (r:=r) rfl hl hh' hx ht
     ((part_subset hb (fun _ _=>le_max_right _ _)).trans ha)
  · exact rG3 hs hc ho (r:=r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
 have hhot:mdH (hot p (w \ b))≤229/1000:=by
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
 obtain⟨d,hd,hd',hu⟩:=rHk hhot
 have hr2:=he d hd hd' _ hu
 change part b _+part (w \ b) _<Λ*x-y
 linarith only[hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem second(hw:w.card=262144)
  (h2:47888/100000≤part w (fun i=>2*p i-(p i)^2))
  (a:ℚ):
  part w (fun i=>(p i-a)^2)≤(2-2*a)*part w p+a^2-47888/100000:=by
 have h:=rHa (s:=w) (f:=fun i=>(p i-a)^2)
  (g:=fun i=>(2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _=>by ring)
 rw[h,rHg,rG9,rHd,rHb,show mdH w=1 by norm_num[mdH,hw]]
 linarith
theorem kBC(hw:w.card=262144)(hy:part w p≤μ)
  (h2:47888/100000≤part w (fun i=>2*p i-(p i)^2)):
  part w (fun i=>ajE (p i))≤156/1000∧mdH (hot p w)≤229/1000:=by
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
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
 wt : «Z» → ℚ
 nonneg:∀z∈c,0≤wt z
 atom:∀z∈c,wt z≤1/2000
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
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure rGL (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
 size:w.card=262144
 contained:∀z∈c,b z⊆w
 many:∀z∈c,178363≤(b z).card
 few:∀z∈c,(b z).card≤199324
 pair:∀z∈c, ∀y∈c,y≠z→(b z ∩ b y).card≤136504
namespace rGL
variable(h:rGL c w b)(d:Law c)
include h
theorem mean:part w (d.am5 b)≤μ:=by
 rw[←d.count,←d.const μ]
 apply d.mono
 intro z hz
 unfold mdH
 rw[card_sdiff_of_subset (h.contained z hz),h.size]
 have hc:(262144-(b z).card:ℕ)≤83781:=by have:=h.many z hz;omega
 linarith [show(((262144-(b z).card:ℕ):ℚ))≤83781 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
  47888/100000≤ mdH (w \ b z)+part (b z) (d.am5 b):=by
 classical
 have h0:d.expect (fun y=>(125640/262144)-(if y=z then (125640/262144) else 0)) ≤
   d.expect (fun y=>mdH (w \ b z)+mdH (b z \ b y)):=by
  apply d.mono
  intro y hy
  split_ifs with e
  · linarith [rG1 (w \ b z),rG1 (b z \ b y)]
  · have hm:=card_sdiff_add_card_inter (b z) (b y)
    have hi:=h.pair z hz y hy e
    have ht:=h.contained z hz
    have he:125640≤(w \ b z).card+(b z \ b y).card:=by
     rw[card_sdiff_of_subset ht,h.size]
     omega
    have he':(125640:ℚ)≤((w \ b z).card:ℚ)+(b z \ b y).card:=by exact_mod_cast he
    unfold mdH
    linarith
 have he:d.expect (fun y=>if y=z then (125640/262144) else 0)=d.wt z*((125640/262144)):=by
  simp[Law.expect,mul_ite,hz]
 rw[d.sub,d.const,he,d.add,d.const,d.count] at h0
 linarith [d.atom z hz]
theorem rHp:47888/100000≤part w (fun i=>2*d.am5 b i-(d.am5 b i)^2):=by
 have he:d.expect (fun _=>47888/100000) ≤
   d.expect (fun z=>mdH (w \ b z)+part (b z) (d.am5 b)):=
  d.mono fun _ hz=>h.row d hz
 rw[d.const,d.add,d.count,d.rG4 b w h.contained,←rG9] at he
 apply he.trans
 apply rHc
 intro i _
 exact le_of_eq (by ring)
end rGL
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end abk.rGO
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.rGO
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force(h:rGL c w b)(d:Law c)
  (he:∀z∈c, ∀T⊆w, ∀e:ℕ,e+136954≤T.card→(T \ b z).card=e →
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
end abk.rGO
end
end
/- QuoinForce71 -/
section
noncomputable section
namespace abk.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open rGO
namespace Weights
variable(W:Weights c j w P L)
def rG5(hp:0<W.total)(ha:∀z∈c,2000*W.m z≤W.total):Law c where
 wt z:=W.m z/W.total
 nonneg z hz:=div_nonneg (W.pos z hz) hp.le
 atom z hz:=(div_le_iff₀ hp).mpr (by linarith [ha z hz])
 mass:=by
  simp only[div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ hp.ne'
theorem rGX(hp:0<W.total)(ha:∀z∈c,2000*W.m z≤W.total)
  {g:R}{n:ℕ}(hg:g∉P)(hc:abo w n g)
  (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ afE (j z) (t z)) :
  (W.rG5 hp ha).expect (fun z=>(t z:ℚ))*W.total≤n+1:=by
 rw[Law.expect,sum_mul]
 refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
 apply sum_congr rfl
 intro z _
 change W.m z/W.total*(t z:ℚ)*W.total=_
 field_simp
theorem rG0{a m n q:ℕ}{u M:ℚ}(ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (hq:q≤83781)(ht:262433*(a:ℚ)≤M)(hu:0≤u)
  (he:u*M≤ ↑(q*m+aj0.j4M (q-min q 450)*n)+1):
  u/262144≤49945/100000*((q:ℚ)/262144-450/262144)^2+1/81000:=by
 have ha':(1:ℚ)≤a:=by exact_mod_cast ha
 have hh:4*(q*m+aj0.j4M (q-min q 450)*n)≤4*(83781*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a):=by
  rw[mul_add,←mul_assoc 4 (aj0.j4M (q-min q 450)),mul_comm 4 (aj0.j4M (q-min q 450))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
   (Nat.mul_le_mul (aj0.span_le (q-min q 450)) hn)
 have hh':4*((q:ℚ)*m+aj0.j4M (q-min q 450)*(n:ℚ)) ≤
   4*(83781*(10*(a:ℚ)))+ ((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)*(2*a):=by exact_mod_cast hh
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
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open rGO aj0
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem Weights.rGR(W:Weights c j w P 262144)(h:rGL c S A)
  (ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (htot:262433*(a:ℚ)≤W.total)(ha':∀z∈c,2000*W.m z≤W.total)
  (v r:ι→k)(hv:Function.Injective v)(hv':∀i∈S,v i≠0)
  (hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (lAZ 136504 v r B G i)=0↔i∈A z)
  (hc:abo w n B)(hg:∀l≤136504,abo w (m+l*n) (G l)):False:=by
 have hp:0<W.total:=lt_of_lt_of_le (by positivity) htot
 let D:=W.rG5 hp ha'
 apply rGO.force h D
 intro z hz T ht e hs he'
 obtain⟨g,hg',hc',ho⟩:=rGN.rHn v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
 have hq:e≤83781:=by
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
 exact rG0 ha hm hn hq htot hd (W.rGX hp ha' hg' hc' t
  (fun y _=>(Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end abk.Geometry
end
end
end
/- QuoinScreen71 -/
section
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.rGP
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
theorem rG8(hg:Packet r g t a)(hd:a≤136504)
  {y:K}(hz:z∈t)(hy:y∈t)(hne:y≠z):
  (marks r (g z) ∩ marks r (g y)).card≤136504:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem rGW(hg:Packet r g t a)(hd:a≤136504):
  ∃y:K, ∀z∈t,z≠y→(marks r (g z)).card≤199324:=by
 by_cases h:∃y∈t,199324<(marks r (g y)).card
 · obtain⟨y,hy,hμ⟩:=h
   refine⟨y,fun z hz hne=> ?_⟩
   have hp:=rG8 hg hd hy hz hne
   have hs:=card_le_univ (marks r (g y) ∪ marks r (g z))
   rw[IRSProfile.card_index] at hs
   have ht:=card_union_add_card_inter (marks r (g y)) (marks r (g z))
   omega
 push Not at h
 exact⟨0,fun z hz _=>h z hz⟩
end abk.a5m.Orbit.rGP
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.rGP
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end abk.a5m.Orbit.rGP
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.rGP
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end abk.a5m.Orbit.rGP
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.rGP
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
abbrev rGQ:=Option (Fin (136504+1))
def rHq(m n:ℕ):rGQ→ℕ
 | none=>n
 | some l=>m+l.val*n
def rHl(l:ℕ):rGQ:=some ⟨min l 136504,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem rHj(m n:ℕ)(l:ℕ):rHq m n (rHl l)≤ m+l*n:=by
 simp only[rHl,rHq]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end abk.a5m.Orbit.rGP
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.rGP
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
open h4A
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
end abk.a5m.Orbit.rGP
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasGrades71 -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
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
section
variable{family:Family}
def uxn(ρ:Entry)(f:Family):Entry:={ρ with family:=f}
structure uwZ(P:Ideal R) (ρ:Entry):Prop where
 H:ρ.H≤1500
 J:ρ.J≤1500
 full:igA .full P→ρ.G≤413∧ρ.H≤525∧ρ.J≤525
 front:igA .front P→ρ.H≤525
 back:igA .back P→ρ.J≤525
 weak:igA .weak P→ρ.G≤831
def uw0(Q:aeH)(P:Ideal R)(x:ℚ):Prop:=
 0≤Q.A∧ ∀F:R,Prime F→Fixed F→ baF F→ owe slots F<Q.L→F∈P →
  x≤Q.A*owe slots F^3
theorem uw0.singleton{Q:aeH}(h:uw0 Q P x)(hx:0≤x):
  Lens.ido Q (univ (α:=Unit)) (fun _=>P) (fun _=>x):=by
 intro F hf hh hb ht I hi he
 by_cases h₁:()∈I
 · apply le_trans (sum_le_sum_of_subset_of_nonneg hi (f:=fun _=>x) (by intros;exact hx))
   simpa using h.2 F hf hh hb ht (he () h₁)
 have hi':I= ∅ := eq_empty_iff_forall_notMem.mpr (by rintro ⟨⟩;exact h₁)
 rw[hi',sum_empty]
 exact mul_nonneg h.1 (pow_nonneg (pvx ..) _)
theorem uwb.one(h:uwb N C E s P axis ρ):
  azl N C E s (univ (α:=Unit)) (fun _=>P) (fun _=>axis) (fun _=>ρ):=
 ⟨fun _ _=>h,fun _ _ _ _ _=>Subsingleton.elim ..⟩
theorem uwb.uw3(h:uwb N C E (val p.gap) P axis ρ)
  (ss:fAB N G C E p tab)(hd:uwK p)(hc:uw0 p.G P ρ.N):
  (ρ.family.gcc→ρ.G≤413)∧(ρ.family.gce→ρ.H≤525) ∧
   (ρ.family.gcf→ρ.J≤525)∧(ρ.family.gcl→ρ.G≤831):=by
 have r:=ss.kEH
 have hs:=hc.singleton h.basic.afs
 have hH:=kEz (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=kEz (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 refine⟨?_,?_,?_,?_⟩
 · intro hf
   have hh:=h.one.moment ss kEv r.G ss.base hs Family.gcc Entry.G rfl
    (fun _ _=>h.basic.degree) (fun _ _=>h.degree)
    (fun _ _=>h.kEE r.fg) (fun _ _=>h.kind.sG r)
   simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.gcc hh (fun _ _=>h.basic.ubV)
 · intro hf
   have hh:=h.one.moment ss kEw.lens (r.H kEw) ss.left hH Family.gce Entry.H rfl
    (fun _ _=>h.basic.height) (fun _ _=>h.height)
    (fun _ _=>h.kEF r.fh) (fun _ _=>h.kind.sH r)
   simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.gce hh (fun _ _=>h.basic.ubV)
 · intro hf
   have hh:=h.one.moment ss kEI.lens (r.H kEI) ss.right hH Family.gcf Entry.J rfl
    (fun _ _=>h.basic.reverse) (fun _ _=>h.reverse)
    (fun _ _=>h.kEG r.fh) (fun _ _=>h.kind.sJ r)
   simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.gce hh (fun _ _=>h.basic.ubV)
 intro hf
 have hh:=h.one.moment ss kEv r.g ss.base hg Family.gcl Entry.G rfl
  (fun _ _=>h.basic.degree) (fun _ _=>h.degree)
  (fun _ _=>h.kEE r.fg') (fun _ _=>h.kind.g r)
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
  hd.kBJ hh (fun _ _=>h.basic.ubV) (fun _ _=>h.basic.time)
theorem uwb.changed(h:uwb N C E s P axis ρ)(hp:P≠ ⊥)
  (he:uv9*ρ.H≤ρ.N∧uv8*ρ.J≤ρ.N)
  (hk:igA family P):uwb N C E s P axis (uxn ρ family):=
 ⟨⟨h.basic.time,h.basic.ubV,h.basic.afs,h.basic.charge,h.basic.degree,h.basic.height,
  h.basic.reverse⟩,fun hn=>(hp hn).elim,h.parent,h.a4b,h.degree,h.height,h.reverse,h.front,fun _=>he,hk⟩
theorem uwb.uw8(h:uwb N C E (val p.gap) P axis ρ)
  (ss:fAB N G C E p tab)(hd:uwK p)(hc:uw0 p.G P ρ.N)
  (hp:P≠ ⊥)(he:uv9*ρ.H≤ρ.N∧uv8*ρ.J≤ρ.N):uwZ P ρ:=by
 have hh:=fun f hf=>(h.changed (family:=f) hp he hf).uw3 ss hd hc
 refine⟨?_,?_,fun h'=>⟨(hh .full h').1 rfl,(hh .full h').2.1 rfl,(hh .full h').2.2.1 rfl⟩,
  fun h'=>(hh .front h').2.1 rfl,fun h'=>(hh .back h').2.2.1 rfl,
  fun h'=>(hh .weak h').2.2.2 rfl⟩
 · rw[h.height hp]
   exact ss.bm1 hd kEw ss.left (h.parent hp) (h.a4b hp) h.basic.time h.basic.ubV
 rw[h.reverse hp]
 exact ss.bm1 hd kEI ss.right (h.parent hp) (h.a4b hp) h.basic.time h.basic.ubV
end
/- AtlasHost71 -/
section
open Dual (ps8 Active Frame ps7 avX Curve)
variable{ι:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
structure Host(c:Phase) (E:ℚ) (P:Ideal R) (axis:Bool) (ρ:Entry)
  (g:a5j)(w₀:K)(Γ Γ':Finset K)(h:ℕ)
  {ι κ:Type}(I:Finset ι)(D:Finset κ)(sh:ι→avX)(cv:κ→ Curve):Prop where
 parent:Parent P axis
 aqR:Packet g w₀ Γ h
 oaM:ujQ c h
 frame:Frame c E
 agx:c.L≤72936
 high:E≤Dual.E₁
 aaR:On g w₀ P Γ'
 sample:Γ'⊆Γ
 number:ρ.N*aae.scale≤Γ'.card
 j4m:ps8 c ρ
 degree:ρ.G=akY axis E*a7k P
 height:ρ.H=kEw.a9j E axis P
 reverse:ρ.J=kEI.a9j E axis P
 uw8:uwZ P ρ
 alloc:ps7 c E ρ I D sh cv
 uxh:∀i∈I,val 820000<ρ.t→ ∃J Γ₀, ∃q:hEX J,
  Panel J c g w₀ Γ₀∧sh i=hF6 J q.size.le Γ₀.card∧P≤J ∧
  ∀r,Active ρ r→hFx J*r≤ρ.G
def uw1(c:Phase)(D₁:dQA)(P:Ideal R)(ρ:Entry):Prop:=
 ∃f,igA f P∧Dual.Local c D₁ (uxn ρ f)
theorem Host.plain(q:Host c E P axis ρ g w₀ Γ Γ' h I D sh cv):
  c.aEk ρ:=q.alloc.plain q.frame
theorem Host.uxa(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv):
  a7k P=ρ.G:=by rw[q.degree];exact(one_mul _).symm
theorem Host.uxb(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv):
  hDJ P=4*Dual.B*(ρ.H-ρ.G/2):=by
 rw[q.height,←q.uxa]
 change hDJ P=4*Dual.B*(1*(a7k P/2+hDJ P/(4*Dual.B))-a7k P/2)
 have:=Dual.hEi
 field_simp
 ring
theorem Host.uxc(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv):
  ggq P=4*Dual.A*(ρ.J-ρ.G/2):=by
 rw[q.reverse,←q.uxa]
 change ggq P=4*Dual.A*(1*(a7k P/2+ggq P/(4*Dual.A))-a7k P/2)
 have:=Dual.ulD
 field_simp
 ring
theorem Host.budget(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv)
  (hd:dim (ggH P)=3):uqE P ρ:=by
 refine⟨q.parent.prime,q.parent.size,q.parent.dGM,hd,q.uxa,?_,?_,
  q.uw8.J.trans (by norm_num),q.j4m.front⟩
 · rw[q.uxb]
   exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.j4m.degree (by norm_num)))
    (mul_pos (by norm_num) Dual.hEi).le
 rw[q.uxc]
 exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.j4m.degree (by norm_num)))
  (mul_pos (by norm_num) Dual.ulD).le
end
end
section
/- IrisGeoHost -/
section
open baw baw.baA abk.Geometry ahk.Height ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ J:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{axis:Bool}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
theorem d00(hz:ps8 c z):
  Flow.urP z.G+(z.I/gc6.c θ)^2≤aDc z:=by
 have h₀:=aae.p_pos
 have hi:=hz.urO
 have hj:=hz.srX
 have ha:=Dual.slope.ap
 have h₁:=hz.degree
 have h₂:=hz.height
 have h₃:=hz.reverse
 unfold aDc Flow.urP
 exact((le_add_of_nonneg_right (by positivity)).trans
  (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
theorem Host.uxo(q:Host c E Z₀ axis z g s t Γ h I D sh cv)(f:Family):
  Host c E Z₀ axis (uxn z f) g s t Γ h I D sh cv:=by
 have b:=q.j4m
 refine⟨q.parent,q.aqR,q.oaM,q.frame,q.agx,q.high,q.aaR,q.sample,q.number,
  ⟨⟨b.time,b.ubV,b.afs,b.charge,b.degree,b.height,b.reverse⟩,
   b.inside,b.front,b.sww,b.limit⟩,q.degree,q.height,q.reverse,?_,?_,q.uxh⟩
 · exact⟨q.uw8.H,q.uw8.J,q.uw8.full,q.uw8.front,q.uw8.back,q.uw8.weak⟩
 exact⟨q.alloc.ga9,q.alloc.curve,q.alloc.afs,q.alloc.charge⟩
theorem Host.uxd(q:Host c E Z₀ false z g s t Γ h I D sh cv):z.G≤3400:=by
 linarith only[q.j4m.front,q.uw8.H]
theorem Host.uw5(q:Host c E Z₀ false z g s t Γ h I D sh cv):
  hDJ Z₀≤19000∧ggq Z₀≤247000:=by
 rw[q.uxb,q.uxc]
 norm_num[Dual.A,Dual.B]
 exact⟨by linarith only[q.uw8.H,q.j4m.degree],by linarith only[q.uw8.J,q.j4m.degree]⟩
theorem Host.uw7(q:Host c E Z₀ false z g s t Γ h I D sh cv)(p:baC Z₀ F d):
  bbh F≤2000:=by
 by_cases hx:11≤bbh F
 · have hg:=(q.uw8.full (p.full (.inr (.inr hx)))).1
   have hu:=Flow.ggr p q.parent.size (q.uxa.le.trans hg)
   exact_mod_cast ((Flow.ggw q.parent.size p).trans hu).trans
    (show(413:ℚ)/θ≤2000 by norm_num[θ])
 omega
theorem Host.utM(q:Host c E Z₀ false z g s t Γ h I D sh cv)(p:baC Z₀ F d):
  (bbh F:ℚ)*ggq Z₀≤570000000:=by
 have hx:(bbh F:ℚ)≤2000:=by exact_mod_cast q.uw7 p
 exact(mul_le_mul hx q.uw5.2
  (q.j4m.srX.trans_eq (show z.R=ggq Z₀ from q.uxc.symm)) (by norm_num)).trans
   (by norm_num)
theorem Host.mhM(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hv:dim (ggH Z₀)=3)(p:baC Z₀ F d)(hb:1≤bbg F):
  0<hDJ Z₀:=by
 have h₁:0<(2*θ-θ^2):=by norm_num[θ]
 have h₂:(0:ℚ)<d:=by exact_mod_cast p.pos
 have h₃:(0:ℚ)<bbg F:=by exact_mod_cast hb
 exact(mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.aRU q.parent.prime q.parent.size hv)
theorem Host.uxe(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (p:baC Z₀ F d)(hx:1≤bbh F):val 15000000≤z.G:=by
 have hu:=(Flow.ggw q.parent.size p).trans
  (Flow.ggr p q.parent.size q.uxa.le)
 have hx':(1:ℚ)≤bbh F:=by exact_mod_cast hx
 norm_num[θ] at hu
 norm_num[val,unit,Certificate.rat]
 linarith only[hx',hu]
end
/- IrisGeoHostDirect -/
section
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ J:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F Q N D₀:R}{d:ℕ}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{family:Family}{top ρ:ℕ}
theorem Host.aNw(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)
  (hv:dim (ggH Z₀)=3)(p:baC Z₀ F d)
  (hx:1≤bbh F)(hb:1≤bbg F)(hn:ggn Z₀ F):
  ∃Γ',aEl c z Z₀ F d Γ':=by
 obtain⟨f,a,b,hf⟩:=m7s q.parent
 obtain⟨Γ',hs,hr,he⟩:=uwg q.parent hf (m7u hf p hb)
  (q.mhM hv p hb) q.uw5.1 q.aqR q.oaM q.sample
 have hh:=d00 q.j4m
 have hi:hDJ Z₀=z.I:=q.uxb
 have hj:ggq Z₀=z.R:=q.uxc
 rw[hi] at he
 have hJ:ggq Z₀≤300000:=q.uw5.2.trans (by norm_num)
 have ha:bbf F<bb9:=by
  exact_mod_cast (((q.budget hv).narrow p).1.trans_lt
   (show(1000000:ℚ)<bb9 by norm_num[bb9]))
 refine⟨Γ',q.parent,hv,p,hx,hb,q.uxa,hi,hj,hj.ge.trans hJ,.inr ?_,?_⟩
 · linarith only[hd,he,hh]
 intro k u l fare
 exact uwi p q.parent hv hx ha hb q.uxa q.uxd hJ (q.utM p) hn
  q.aqR q.oaM q.frame (hs.trans q.sample) (fun _ hm=>q.aaR _ (hs hm)) hr fare
theorem Host.uxf(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hv:dim (ggH Z₀)=3)(i:ι)(hi:i∈I)(ht:val 820000<z.t):
  ∃J Γ', ∃b:uqF Z₀ J c g s Γ' z,sh i=hF6 J b.ak5.size.le Γ'.card:=by
 obtain⟨J,Γ',_,p,he,hl,ha⟩:=q.uxh i hi ht
 exact⟨J,Γ',⟨q.budget hv,p,hl,ht,ha⟩,he⟩
theorem uqF.uxm(b:uqF Z₀ J c g s Γ z)(p:baC Z₀ F d)
  (a:pud Z₀ F Q N D₀):∀v∈Γ,MvPolynomial.aeval (point g s v) Q=0:=
 fun v hv=>a.eval p.free _ _ _ (b.ak5.afs v hv _ (b.agn p.mem))
theorem Host.uw4(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)
  (hv:dim (ggH Z₀)=3)(p:baC Z₀ F d)(hb:1≤bbg F)
  (hw:2≤bbi F∨(1≤bbi F∧6≤bbh F)∨11≤bbh F)
  (hn:ggn Z₀ F):uw1 c A₀ Z₀ z:=by
 have hy:=p.xy
 have hx:1≤bbh F:=by omega
 obtain⟨_,b⟩:=q.aNw hd hv p hx hb hn
 have hu:=q.uxo .full
 have hm:=q.uxe p hx
 have hp:0<z.G:=lt_of_lt_of_le (by norm_num[val,unit,Certificate.rat]) hm
 refine⟨.full,p.full hw,.linked hu.j4m hm
  (hu.alloc.ur3 hu.frame hu.j4m hp rfl (b.proper (by omega)) ?_)⟩
 intro i hi ht
 obtain⟨J,Γ',a,he⟩:=hu.uxf hv i hi ht
 rw[he]
 by_cases hy':bbi F=0
 · have hs:(11:ℚ)≤bbh F:=by exact_mod_cast (show 11≤bbh F by omega)
   have hg:=(ggw q.parent.size p).trans (ggr p q.parent.size q.uxa.le)
   norm_num[θ] at hg
   apply a.value p hy'
   change 1≤z.G
   linarith only[hg,hs]
 obtain⟨Q,N,D₀,H,hQ⟩:=hn (Nat.pos_of_ne_zero hy')
 exact a.high p H.polar hQ (a.uxm p H) (by omega)
theorem Host.uw6(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)
  (hv:dim (ggH Z₀)=3)(p:baC Z₀ F d)(hb:1≤bbg F)
  (hx:bbh F≤6)(hy:bbi F=1)(hn:ggn Z₀ F)
  (hf:igA family Z₀)(he:ulG family top ρ)
  (ht:z.N≤val top)(hr:val ρ*Dual.A*z.I≤Dual.B*z.R):uw1 c A₀ Z₀ z:=by
 have h₁:=hy.ge.trans p.xy
 obtain⟨_,b⟩:=q.aNw hd hv p h₁ hb hn
 have hu:=q.uxo family
 have hm:=q.uxe p h₁
 have hp:0<z.G:=lt_of_lt_of_le (by norm_num[val,unit,Certificate.rat]) hm
 refine⟨family,hf,.linked hu.j4m hm
  (hu.alloc.ur2 hu.frame hu.j4m hp he (b.low hx hy.le) ht hr ?_)⟩
 intro i hi ht'
 obtain⟨J,Γ',a,hh⟩:=hu.uxf hv i hi ht'
 rw[hh]
 obtain⟨Q,N,D₀,H,hQ⟩:=hn hy.ge
 exact a.low p H.polar hQ (a.uxm p H) hy hx
end
end
end ahk.Geo
end
noncomputable section
namespace ahk.Geo.baE
set_option backward.isDefEq.respectTransparency false
/- IrisRulingGerm -/
section
open abk.Geometry MvPolynomial Finset baw baw.baA Filter
open scoped Classical
variable{σ L:Type} [Field L]
local notation "A" => MvPolynomial σ L
variable{x:σ→ L}{P:Ideal (MvPolynomial σ L)}{g:MvPolynomial σ L}{t n:ℕ}
theorem kcf(x:σ→ L):(afE x 1).IsPrime:=by
 have he:afE x 1=RingHom.ker (aeval x:A →ₐ[L] L):=by
  ext f;rw[afF,RingHom.mem_ker]
 rw[he]
 exact RingHom.ker_isPrime _
theorem uxi(x:σ→ L):
  umJ (RingHom.id A) (around x).toRingHom (afE x 1) where
 cover f:=⟨f,1,by simp only[Represents,RingHom.id_apply,map_one,mul_one,afF];simp⟩
 fCz f:=by rw[uek];rfl
theorem uxk(x:σ→ L)(P:Ideal A):
  umY (RingHom.id A) (around x).toRingHom P=P.map (around x):=by
 rw[umY,Ideal.comap_id];rfl
theorem uxj(x:σ→ L):
  (afE x 1).map (around x)=afE 0 1:=by
 rw[uek]
 exact Ideal.map_comap_of_surjective (around x) (fun f=>⟨_,amj x f⟩) _
theorem uxp:
  afE (0:σ→ L) 1≤tangent (afE 0 1):=by
 rw[uek,pow_one,idealOfVars]
 apply Ideal.span_le.mpr
 rintro _ ⟨i,rfl⟩
 intro n
 rw[homogeneousComponent_of_mem (show MvPolynomial.X i∈homogeneousSubmodule σ L 1 from isHomogeneous_X _ _)]
 split
 · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i,rfl⟩)
 · exact Ideal.zero_mem _
variable[Finite σ]
def fAl(x:σ→ L):hJd σ L:=
 (uxi x).test (kcf x) 0 (by
  rw[uxk,uxj]
  exact(ptc uxp).trans ((upt σ L).le.trans (Nat.zero_le _)))
theorem kfw(h:g∈afE x t):(fAl x).order g t:=
 ⟨g,1,by simp only[Represents,RingHom.id_apply,map_one,mul_one,afF];simp,by rw[uek];exact h⟩
theorem kfv(x:σ→ L)(n:ℕ)(P:Ideal A):
  (fAl x).mass n P=cost (tangent (P.map (around x))) n:=by
 rw[←uxk];rfl
theorem kfu(hx:x∉zeroLocus L P):(fAl x).mass n P=0:=by
 apply hJd.away
 intro he
 refine hx (fun g hg=> ?_)
 exact afF.mp (show g∈afE x 1 from he hg)
variable[Infinite L]
theorem r5u(hp:P.IsPrime)(hd:dim P=n)(hx:x∈zeroLocus L P):
  1≤(fAl x).mass n P:=by
 have hm:P.map (around x)≤afE 0 1:=by
  rw[←uxj x]
  exact Ideal.map_mono (fun g hg=>afF.mpr (hx g hg))
 have hp':(P.map (around x)).IsPrime:=by
  refine Ideal.map_isPrime_of_surjective (fun f=>⟨_,amj x f⟩) ?_
  intro f hf
  rw[(map_eq_zero_iff _ (f2o x)).mp (RingHom.mem_ker.mp hf)]
  exact P.zero_mem
 have he:dim (tangent (P.map (around x)))=n:=by
  apply le_antisymm
  · rw[←uxk,←hd]
    exact(fAl x).dimension P
  · rw[←hd,←upA x P]
    exact upI hp' hm
 have hq:=affineDegree_pos (upe hm)
 rw[kfv,←he,t9h,←ifC]
 rw[←ifC] at hq
 unfold deg mixed at *
 exact_mod_cast Int.add_one_le_iff.mpr (show(0:ℤ)<_ by exact_mod_cast hq)
omit [Infinite L] in
theorem uxl:
  cost (tangent (afE (0:σ→ L) 1)) 0≤1:=by
 let J:=afE (0:σ→ L) 1
 let I:=tangent J
 have hI:dim I=0:=
  Nat.eq_zero_of_le_zero ((ptc uxp).trans (upt σ L).le)
 have hf:=natDegree_affineHilbertPolynomial_eq_zero_iff.mp hI
 have hs:Function.Surjective (Algebra.linearMap L (A ⧸ I)):=by
  intro y
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective y
  refine⟨aeval (0:σ→ L) f,?_⟩
  change Ideal.Quotient.mk I (C _)=Ideal.Quotient.mk I f
  rw[←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
  apply uxp
  rw[afF,map_sub,aeval_C];exact sub_self _
 have hm:=LinearMap.finrank_le_finrank_of_surjective hs
 rw[Module.finrank_self] at hm
 change cost I 0≤_
 rw[cost,affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero]
 simpa using (show(↑(Module.finrank L (A ⧸ I)):ℚ)≤1 by exact_mod_cast hm)
omit [Infinite L] in
theorem kfx(hp:P.IsPrime)(hd:dim P=0):(fAl x).mass 0 P≤1:=by
 by_cases hx:x∈zeroLocus L P
 · have hm:P≤afE x 1:=fun g hg=>afF.mpr (hx g hg)
   have he:P=afE x 1:=hm.eq_or_lt.resolve_right (fun h=>by
    have hp₀:(afE x 1).IsPrime:=kcf x
    have hz:=hHz hp h hp₀.ne_top
    omega)
   rw[kfv,he,uxj]
   exact uxl
 · rw[kfu hx];exact zero_le_one
end
/- IrisRulingScreen -/
section
open abk.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Polynomial Classical
open rGP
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
theorem hFF.screen(hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:hFF x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hB:abo v 2 B)(hG:∀l≤136504,abo v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (W:Weights u x v P 262144):W.total<262444:=by
 by_contra! hw
 obtain⟨r,U,V,F,a,H,hfull,hdeg,_⟩:=hg
 have hcap:131071+U.natDegree-a≤136504:=by omega
 obtain⟨y,hy⟩:=rGW H.toPacket hcap
 let c:=u.filter fun z=>z≠y
 have hu:c⊆u:=filter_subset _ _
 have h:abk.rGO.rGL c univ (fun z=>marks r (g z)):=by
  refine⟨by rw[card_univ,IRSProfile.card_index],fun _ _=>subset_univ _,
   fun z hz=>hfull _ (hs (hu hz)),fun z hz=>hy z (hs (hu hz)) (mem_filter.mp hz).2,
   fun z hz z' hz' hne=>rG8 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
 have hL (z:K):abo v 10 (MvPolynomial.X i-C (x z i)):=
  ((abo.var (w:=v) _).mono hi).sub ((abo.const _).mono (Nat.zero_le _))
 let D:=W.trim hu
 have ht:262433*(↑(1:ℕ):ℚ)≤D.total:=by
  have hq:=W.ank hu Dp (hv y) (hL y) (by
   intro z hz hu'
   have hzy:z=y:=by
    by_contra hne
    exact hu' (mem_filter.mpr ⟨hz,hne⟩)
   rw[map_sub,eval_X,eval_C,hzy,sub_self])
  change W.total-((↑(10:ℕ):ℚ)+1)≤D.total at hq
  norm_num at hq ⊢
  linarith only[hw,hq]
 have ha (z:K) (hz:z∈c):2000*D.m z≤D.total:=by
  have he:=D.atom Dp (hv z) (hL z) hz (by rw[map_sub,eval_X,eval_C,sub_self])
  norm_num at he ht
  linarith only[he,ht]
 refine D.rGR h Dp Dp Dp ht ha
  offset (embedK ∘ r) r5t (fun i _=>nsH i)
  (fun z hz=>hb _ (hu hz)) (fun q hq z hz=>hon _ hq _ (hu hz)) ?_ hB hG
 intro z hz i _
 rw[hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
  map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
 simp only[mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end
/- IrisRulingTariff -/
section
open abk.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
open rGP
variable{g:a5j}{t u:Finset K}{h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B U:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}{μ:K→ℚ}{b:ℚ}
def dZr(u:Finset K)(x:K→σ→Ω)(v:σ→ℕ)(P:Ideal (MvPolynomial σ Ω))
  (μ:K→ℚ)(b:ℚ):Prop:=
 ∀{f:MvPolynomial σ Ω} {n:ℕ},f∉P→abo v n f →
  ∀t:K→ℕ,(∀z∈u,t z≤262144)→(∀z∈u,f∈afE (x z) (t z)) →
   4*(∑z∈u,μ z*t z)≤(n:ℚ)*b
theorem hFF.alZ(hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:hFF x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hB:abo v 2 B)(hG:∀l≤136504,abo v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)(ha:dZr u x v P μ b):
  ∑z∈u,μ z≤65611*b:=by
 by_contra! hl
 let M:= ∑z∈u,μ z
 have hM:0<M:=(mul_nonneg (by norm_num) hn).trans_lt hl
 let W:Weights u x v P 262144:={
  m:=fun z=>262444/M*μ z
  pos:=fun z hz=>mul_nonneg (by positivity) (hm z hz)
  cut:=by
   intro f n hf hc t ht ho
   simp only[mul_assoc,←Finset.mul_sum]
   rw[div_mul_eq_mul_div,div_le_iff₀ hM]
   have h₀:65611*b≤M:=hl.le
   linarith only[mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
  }
 have hl':=hc.screen hg hd hs hb hB hG hon i hi hv W
 apply(lt_irrefl (262444:ℚ))
 apply lt_of_eq_of_lt _ hl'
 change 262444= ∑z∈u,262444/M*μ z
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
theorem r5q{l:ℕ}(hl:l≤136504):
  inputs U B G (some (rHl l))=G l:=by
 simp only[rHl,inputs,min_eq_left hl]
theorem hFF.recover(hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:hFF x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hon:∀z∈u,x z∈zeroLocus Ω P)(hv:∀y:Ω,U-C y∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)
  (ha:dZr u (fun z i=>eval (x z) (inputs U B G i)) ticket
   (P.comap (aeval (R:=Ω) (inputs U B G))) μ b):
  ∑z∈u,μ z≤65611*b:=by
 refine hFF.alZ (B:=MvPolynomial.X (some none)) (G:=fun l=>MvPolynomial.X (some (rHl l)))
  hg hd hs ?_ ?_ (abo.var (w:=ticket) (some none))
  (fun l _=>(abo.var (w:=ticket) _).mono (rHj 10 2 l)) ?_
  none Dp ?_ hm hn ha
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
/- IrisRulingMoment -/
section
open ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{t n d:ℕ}{g:MvPolynomial σ Ω}{b:ℚ}{u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}
variable{l:List (Submodule Ω (MvPolynomial σ Ω))}
def mass(x:K→σ→Ω)(u:Finset K)(n:ℕ)(P:Ideal A):ℚ:=
 ∑z∈u,(fAl (x z)).mass n P
theorem r5s(hp:P.IsPrime)(hd:dim P=0)(hi:Set.InjOn x ↑u):
  mass x u 0 P≤mixed P []:=by
 have hn:1≤mixed P []:=by
  have hh:=affineDegree_pos hp.ne_top
  rw[←ifC,deg,hd,List.replicate_zero,mixed] at hh
  unfold mixed
  exact_mod_cast Int.add_one_le_iff.mpr (show(0:ℤ)<_ by exact_mod_cast hh)
 apply le_trans _ hn
 by_cases he:∃z∈u,x z∈zeroLocus Ω P
 · obtain⟨z,hz,h⟩:=he
   rw[mass,Finset.sum_eq_single_of_mem z hz]
   · exact kfx hp hd
   intro y hy hyz
   apply kfu
   intro h'
   have hl:P≤afE (x z) 1:=fun f hf=>afF.mpr (h f hf)
   have ha:P=afE (x z) 1:=hl.eq_or_lt.resolve_right fun he=>
    (show ¬ dim (afE (x z) 1)<dim P by omega)
     (hHz hp he (kcf _).ne_top)
   apply hyz
   apply hi hy hz
   ext i
   have hu:MvPolynomial.X i-C (x z i)∈P:=by
    rw[ha,afF,map_sub,aeval_X,aeval_C];exact sub_self _
   have hm:=h' _ hu
   rw[map_sub,aeval_X,aeval_C] at hm
   exact sub_eq_zero.mp hm
 · push Not at he
   unfold mass
   rw[Finset.sum_eq_zero (fun z hz=>kfu (he z hz))]
   exact zero_le_one
theorem r5r(hp:P.IsPrime)(hd:dim P=n+1)
  (hl:hEW l)(hlen:l.length=n)(hD:amg D)
  (hg:g∉P)(hQ:g∈D^d)
  (ha:∀J:Ideal A,J.IsPrime→ P≤J→dim J=n →
   mass x u n J≤b*mixed J l) (hb:0≤b)
  (τ:K→ℕ)(hτ:∀z∈u,g∈afE (x z) (τ z)):
  ∑z∈u,(fAl (x z)).mass (n+1) P*τ z≤(d:ℚ)*(b*mixed P (D::l)):=by
 obtain⟨L,H⟩:=gds hp hg hd
 have hh: ∑z∈u,(L.map ((fAl (x z)).mass n)).sum ≤
   b*(L.map (fun J=>mixed J l)).sum:=by
  have hj:∀J∈L,J.IsPrime∧P≤J∧dim J=n:=
   fun J h=>⟨(H.has J h).1,(H.has J h).2.1,(H.has J h).2.2.2⟩
  clear H
  induction L with
  | nil=>simp
  | cons J L ih=>
   obtain⟨hp',hle,hj'⟩:=hj J (List.mem_cons_self ..)
   simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
   exact add_le_add (ha J hp' hle hj') (ih (fun _ h=>hj _ (List.mem_cons_of_mem _ h)))
 have hh':=H.ptj _ _ hl hlen (hD.pow d) hQ
 rw[hJv hl (by omega) hD] at hh'
 rw[mul_left_comm]
 refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
 refine Finset.sum_le_sum fun z hz=> ?_
 rw[mul_comm]
 exact H.kdA _ _ (kfw (hτ z hz))
end
/- IrisRulingLadder -/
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
  (hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:hFF x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n):
  mass x u n J≤65611^n*mixed J (List.replicate n D):=by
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
  have hpos:0≤65611^n*mixed J (D :: List.replicate n D):=
   mul_nonneg (by positivity) (gdM (hl.cons q.good) (by simp[hdim]))
  have hc':hFF x g v B G 136504:=fun z hz=>hc z (hu hz)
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
  (hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:hFF x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65611^n*mixed J (List.replicate n D):=by
 refine le_trans ?_ (q.rTM hg hd hs hc hb hi hp hle hdim)
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n J:=Finset.sum_le_sum (fun z hz=>r5u hp hdim (hon z hz))
end
/- IrisRulingTile -/
section
open scoped Classical
variable{σ ι α:Type}
local notation "A" => MvPolynomial σ Ω
variable{P:Ideal (MvPolynomial σ Ω)}{B U f q:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{c:Ω}{d w i j k:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
def afH(E:(Fin 3 ⊕ ι) ≃ σ)(d w:ℕ)(a:ι→ℕ)(n:ℕ):Submodule Ω A:=
 ba8 E Ω (n*d) (n*w) (fun i=>n*a i)
theorem uxq(h:i≤j):afH E d w a i≤afH E d w a j:=
 hJf E (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h) (fun _=>Nat.mul_le_mul_right _ h)
theorem r5x(hf:f∈afH E d w a i)(hq:q∈afH E d w a j):
  f*q∈afH E d w a (i+j):=by
 simp only[afH,add_mul]
 exact tSW E hf hq
theorem uxr(hf:f∈afH E d w a i)(j:ℕ):f^j∈afH E d w a (j*i):=by
 induction j with
 | zero=>rw[pow_zero];exact ifk _
 | succ j ih=>rw[pow_succ,Nat.succ_mul];exact r5x ih hf
theorem uxs{F:α→ A}{b:α→ℕ}(S:Finset α)(hf:∀t,F t∈afH E d w a (b t)):
  ∏t∈S,F t∈afH E d w a (∑t∈S,b t):=by
 induction S using Finset.induction_on with
 | empty=>rw[prod_empty];exact ifk _
 | @insert t S ht ih=>rw[prod_insert ht,sum_insert ht];exact r5x (hf t) ih
theorem r5y[Fintype α]{F:α→ A}{b v:α→ℕ}
  (h:∀t,v t=2*b t)(hf:∀t,F t∈afH E d w a (b t))
  {p:MvPolynomial α Ω}(hp:abo v (2*k) p):
  aeval (R:=Ω) F p∈afH E d w a k:=by
 rw[as_sum p,map_sum]
 apply Submodule.sum_mem
 intro m hm
 have hv:=hp m hm
 have he:Finsupp.weight v m=2*(∑i,m i*b i):=by
  rw[Finsupp.weight_eq_sum,mul_sum]
  exact sum_congr rfl fun i _=>by rw[h,smul_eq_mul];ring
 rw[he] at hv
 rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp),←Algebra.smul_def]
 apply Submodule.smul_mem
 exact uxq (Nat.le_of_mul_le_mul_left hv Dp)
  (uxs univ (fun i=>uxr (hf i) _))
def j4M:r5o→ℕ
 | none=>2
 | some none=>1
 | some (some i)=>5+i.val
theorem r5w(i:r5o):ticket i=2*j4M i:=by
 rcases i with _|(_|i)
 · rfl
 · rfl
 · simp only[ticket,abk.a5m.Orbit.rGP.rHq,j4M];omega
variable[Fintype σ]
theorem rRp(hw:w≤d)(hU:U∈afH E d w a 2)
  (hB:B∈afH E d w a 1)(hG:∀l≤136504,G l∈afH E d w a (5+l)):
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
/- IrisRulingBox -/
section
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
  (hB:B∈afH E d w a 1)(hG:∀l≤136504,G l∈afH E d w a (5+l)):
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
  (hB:B∈afH E d w a 1)(hG:∀l≤136504,G l∈afH E d w a (5+l))
  (hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:hFF x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65611^n*mixed J (List.replicate n (afH E d w a 2)):=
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
end
end
section
open abk.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) dVZ
/- IrisRulingMotor -/
section
structure bbU where
 B:Raw
 force:Raw
 ajE:Raw
namespace bbU
def aNz(M:bbU)(f:Raw):Raw:=M.B*move f-M.force*pderiv 2 f
def num(M:bbU):ℕ→Raw
 | 0=>v 0
 | i+1=>C (↑(i+1:ℕ):dVZ)⁻¹ *
   (M.aNz (M.num i)-(i:Raw)*M.ajE*M.num i)
def Regular(M:bbU):=M.aNz M.B=M.B*M.ajE
def Exact(M:bbU)(x:Fin 5→dVZ):=
 ∀f,eval x (M.aNz f)=eval x M.B*dX (eval x f)
variable(M:bbU){i:ℕ}{f:Raw}{y:Polynomial L}{c:L}{n:ℕ}
theorem sxW(f g:Raw):M.aNz (f*g)=M.aNz f*g+f*M.aNz g:=by
 simp only[aNz,uqR,Derivation.leibniz,smul_eq_mul]
 ring
theorem sxY(f g:Raw):M.aNz (f-g)=M.aNz f-M.aNz g:=by
 simp only[aNz,move,aaE,Flow.slope,uqV,map_sub]
 ring
theorem sxX(f:Raw)(i:ℕ):
  M.aNz (f^i)=(i:Raw)*f^(i-1)*M.aNz f:=by
 induction i with
 | zero=>
  have hh:=M.sxW 1 1
  simp only[one_mul,mul_one] at hh
  rw[pow_zero,show M.aNz 1=0 from by linear_combination -hh]
  norm_num
 | succ i ih=>
  rw[pow_succ,M.sxW,ih]
  cases i with
  | zero=>simp
  | succ j=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ]
   rw[pow_succ f j]
   ring
theorem uxt
  (he:eval (coords y c n) M.force+eval (coords y c n) M.B*dX (coords y c n 2)=0):
  M.Exact (coords y c n):=by
 intro f
 rw[aNz,map_sub,map_mul,map_mul,mCt,Fin.sum_univ_succ,Fin.sum_univ_four]
 change _=_*(_+(eval (coords y c n) (pderiv 0 f)*dX (coords y c n 0) +
  (eval (coords y c n) (pderiv 1 f)*dX (coords y c n 1) +
   eval (coords y c n) (pderiv 2 f)*dX (coords y c n 2) +
   eval (coords y c n) (pderiv 3 f)*dX (coords y c n 3) +
   eval (coords y c n) (pderiv 4 f)*dX (coords y c n 4))))
 rw[uqX,uqY,uqZ,uq0]
 simp only[move,Flow.slope,aaE,map_add,map_mul,map_ofNat,eval_X]
 linear_combination -eval (coords y c n) (pderiv 2 f)*he
theorem rRq(i:ℕ)(y:Polynomial L):
  dX (ι (Polynomial.hasseDeriv i y))=(↑(i+1:ℕ):dVZ)*ι (Polynomial.hasseDeriv (i+1) y):=by
 have hh:=DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R:=L) 1 i) y
 rw[LinearMap.comp_apply,Polynomial.hasseDeriv_one,LinearMap.smul_apply,Nat.choose_one_right,
  add_comm 1 i,nsmul_eq_mul] at hh
 rw[mCs,hh,map_mul,map_natCast]
theorem succ_ne(h:i+1≤136504):(↑(i+1:ℕ):dVZ)≠0:=by
 have hn:=nmx (n:=i+1) (by omega) (h.trans_lt Dp)
 intro he
 apply hn
 rw[←map_natCast (algebraMap dVZ Ω),he,map_zero]
theorem aLB{x:Fin 5→dVZ}(hx:x 0=ι y)(hM:M.Regular)
  (he:M.Exact x)(hb:eval x M.B≠0)(hi:i≤136504):
  eval x (M.num i)=eval x M.B^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x M.ajE=dX (eval x M.B):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←show M.aNz M.B=_ from hM,he]
 induction i with
 | zero=>rw[num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
   mCx,mCC,rRq]
  apply mul_left_cancel₀ (succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end bbU
end
/- IrisRulingImplicit -/
section
def rTA(H:Raw):bbU:={
 B:=(pderiv 2 H)^2
 force:=pderiv 2 H*move H
 ajE:=2*(pderiv 2 H*move (pderiv 2 H)-move H*pderiv 2 (pderiv 2 H)) }
def sr3(H:Raw):bbU:={
 B:=Flow.slope H
 force:=move (move H)
 ajE:=move (Flow.slope H) }
variable{H:Raw}{g:a5j}{y:Polynomial L}{c:L}{n:ℕ}{s z:K}{Γ:Finset K}
theorem rTD(H:Raw):(rTA H).Regular:=by
 simp only[bbU.Regular,bbU.aNz,rTA,sq,uqR,Derivation.leibniz,smul_eq_mul]
 ring
theorem sr4(h:degreeOf 2 H=0):(sr3 H).Regular:=by
 have he:pderiv 2 (pderiv 1 H)=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm
   (Nat.eq_zero_of_le_zero ((baw.baA.bb0 _ _ H).trans h.le)))
 simp only[bbU.Regular,bbU.aNz,sr3,Flow.slope,two_mul,map_add,he]
 ring
theorem uxg(H:Raw):
  eval (coords y c n) (move H)+eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) =
  dX (eval (coords y c n) H):=by
 rw[mCt,Fin.sum_univ_succ,Fin.sum_univ_four]
 change _=_+(eval (coords y c n) (pderiv 0 H)*dX (coords y c n 0) +
  (eval (coords y c n) (pderiv 1 H)*dX (coords y c n 1) +
   eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) +
   eval (coords y c n) (pderiv 3 H)*dX (coords y c n 3) +
   eval (coords y c n) (pderiv 4 H)*dX (coords y c n 4)))
 rw[uqX,uqY,uqZ,uq0]
 simp only[move,Flow.slope,aaE,map_add,map_mul,map_ofNat,eval_X]
 ring
theorem rTB(hz:eval (coords y c n) H=0):
  (rTA H).Exact (coords y c n):=by
 apply bbU.uxt
 have he:=uxg (y:=y) (c:=c) (n:=n) H
 rw[hz,mCD] at he
 simp only[rTA,map_mul,map_pow]
 linear_combination eval (coords y c n) (pderiv 2 H)*he
theorem qsd(hw:degreeOf 2 H=0):pderiv 2 (move H)=Flow.slope H:=by
 have hm:degreeOf 2 (kff H)=0:=Nat.eq_zero_of_le_zero
  (degreeOf_le_iff.mpr fun _ h=>degreeOf_le_iff.mp hw.le _ (kgD H h))
 have ha (F:Raw) (hf:degreeOf 2 F=0):pderiv 2 F=0:=
  pderiv_eq_zero_of_notMem_vars (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hf)
 have h₁ (i:Fin 5):pderiv 2 (pderiv i H)=0:=
  ha _ (Nat.eq_zero_of_le_zero ((baw.baA.bb0 _ _ H).trans hw.le))
 simp only[move,aaE,Flow.slope,two_mul,map_add,ha _ hm,Derivation.leibniz,smul_eq_mul,h₁,
  pderiv_X_self,pderiv_X_of_ne (by decide:(1:Fin 5)≠2)]
 ring
theorem uw2(hw:degreeOf 2 H=0)(hz:eval (coords y c n) H=0):
  (sr3 H).Exact (coords y c n):=by
 apply bbU.uxt
 have he:=uxg (y:=y) (c:=c) (n:=n) (move H)
 rw[uqH H hw,hz,mCD,mCD,qsd hw] at he
 exact he
theorem bbU.sample(M:bbU)(hm:M.Regular)
  (he:M.Exact (kfg g s z))
  (hb:eval (point g s z) (bb4 M.B)≠0){i:ℕ}(hi:i≤136504):
  eval (point g s z) (bb4 (M.num i))=eval (point g s z) (bb4 M.B)^i *
   embed (Polynomial.hasseDeriv i (g z)):=by
 rw[←aeval_eq_eval,h5A] at hb
 rw[←aeval_eq_eval,h5A,h5A]
 have hn:eval (kfg g s z) M.B≠0:=fun h=>hb (by rw[h,map_zero])
 rw[M.aLB (y:=a7X (g z)) rfl hm he hn hi,map_mul,map_pow,
  a7X,Polynomial.hasseDeriv_map]
 rfl
theorem uw9(hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0):
  hFF (point g s) g Γ (bb4 (rTA H).B)
   (fun i=>bb4 ((rTA H).num i)) 136504:=by
 intro z hm i hi
 refine bbU.sample _ (rTD _) ?_ (hb z hm) hi
 apply rTB (y:=a7X (g z)) (c:=algebraMap K L (z-s)) (n:=bb9)
 have he:=hz z hm
 rw[h5A,map_eq_zero_iff _ (algebraMap dVZ Ω).injective] at he
 exact he
end
end
/- IrisRulingRates -/
section
open abk.Geometry MvPolynomial Finset Flow baw
open baw.baA (rqz)
local notation "v" => MvPolynomial.X
variable{F G H:Raw}{d w m n:ℕ}{a b:Fin 2→ℕ}
def Bound(F:Raw)(d w:ℕ)(a:Fin 2→ℕ):Prop:=
 F∈ba8 slots dVZ d w a
theorem rRa:Bound F d w a↔
  ∀e∈F.support,e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧e 3≤a 0∧e 4≤a 1:=by
 rw[Bound,ba8,mem_restrictSupport_iff]
 constructor
 · exact fun h _ he=>⟨(h he).1,(h he).2.1,(h he).2.2 0,(h he).2.2 1⟩
 intro h e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h e he
 exact⟨h₁,h₂,fun i=>by fin_cases i<;>first | exact h₃ | exact h₄⟩
theorem qse:Bound F d w a↔bb4 F∈ba8 slots Ω d w a:=by
 rw[Bound,ba8,ba8,mem_restrictSupport_iff,mem_restrictSupport_iff,swn]
theorem Bound.mono(h:Bound F d w a)(hd:d≤ m)(hw:w≤n)(ha:∀i,a i≤b i):
  Bound F m n b:=hJf slots hd hw ha h
theorem Bound.sj8(h:Bound F d w a)(hw:w≤n):Bound F d n a:=
 h.mono le_rfl hw (fun _=>le_rfl)
theorem Bound.mul(h:Bound F d w a)(h':Bound G m n b):
  Bound (F*G) (d+m) (w+n) (fun i=>a i+b i):=tSW slots h h'
theorem Bound.add(h:Bound F d w a)(h':Bound G d w a):
  Bound (F+G) d w a:=(ba8 ..).add_mem h h'
theorem Bound.sub(h:Bound F d w a)(h':Bound G d w a):
  Bound (F-G) d w a:=(ba8 ..).sub_mem h h'
theorem Bound.const_mul(h:Bound F d w a)(c:dVZ):
  Bound (C c*F) d w a:=by
 rw[←smul_eq_C_mul];exact(ba8 ..).smul_mem _ h
theorem Bound.nat_mul(h:Bound F d w a)(k:ℕ):Bound ((k:Raw)*F) d w a:=by
 simpa using h.const_mul k
theorem Bound.two_mul(h:Bound F d w a):Bound (2*F) d w a:=by
 rw[_root_.two_mul];exact h.add h
theorem Bound.arP(h:Bound F d w a):Bound (pderiv 2 F) d (w-2) a:=by
 apply rRa.mpr
 intro e he
 have hh:=rRa.mp h _ (rqz he)
 simp at hh
 omega
theorem Bound.second(h:Bound F d w a):Bound (pderiv 1 F) d (w-1) a:=by
 apply rRa.mpr
 intro e he
 have hh:=rRa.mp h _ (rqz he)
 simp at hh
 omega
theorem Bound.hop(h:Bound F d w a)(i j:Fin 5)
  (hc:(i=0∧j=1)∨(i=1∧j=2)):Bound (v j*pderiv i F) d (w+1) a:=by
 apply rRa.mpr
 intro e he
 rw[support_X_mul] at he
 obtain⟨m,hm,rfl⟩:=Finset.mem_map.mp he
 have hh:=rRa.mp h _ (rqz hm)
 change (Finsupp.single j (1:ℕ)+m) 0+(Finsupp.single j (1:ℕ)+m) 1 +
  (Finsupp.single j (1:ℕ)+m) 2≤d∧(Finsupp.single j (1:ℕ)+m) 1 +
  2*(Finsupp.single j (1:ℕ)+m) 2≤w+1∧(Finsupp.single j (1:ℕ)+m) 3≤a 0 ∧
  (Finsupp.single j (1:ℕ)+m) 4≤a 1
 rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>simp at hh ⊢<;>omega
theorem Bound.move(h:Bound F d w a):Bound (Flow.move F) d (w+1) a:=by
 have he:Bound (kff F) d w a:=
  rRa.mpr fun _ he=>rRa.mp h _ (kgD F he)
 rw[Flow.move,aaE,Flow.slope,mul_left_comm (v 2) 2]
 exact((he.sj8 (Nat.le_succ _)).add (h.hop _ _ (.inl ⟨rfl,rfl⟩))).add
  (h.hop _ _ (.inr ⟨rfl,rfl⟩)).two_mul
end
end ahk.Geo.baE
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisRulingSpeed -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.baE
section
open MvPolynomial Finset Flow baw
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w m n:ℕ}{a b:Fin 2→ℕ}{M:bbU}
structure nPq(M:bbU) (d w:ℕ) (a:Fin 2→ℕ):Prop where
 positive:1≤w
 range:w≤d
 denominator:Bound M.B d (w-1) a
 force:Bound M.force d (w+2) a
 ajE:Bound M.ajE d w a
theorem nPq.num(q:nPq M d w a)(i:ℕ):
  Bound (M.num i) ((5+i)*d) ((5+i)*w) (fun j=>(5+i)*a j):=by
 have h₀:=q.positive
 have h₁:=q.range
 induction i with
 | zero=>
  rw[bbU.num]
  apply rRa.mpr
  intro e he
  rw[support_X,mem_singleton] at he
  subst e
  simp
  omega
 | succ i ih=>
  have h₂:2≤(5+i)*w:=by rw[add_mul];omega
  rw[bbU.num,bbU.aNz,←add_assoc]
  simp only[Nat.add_mul (5+i) 1,one_mul]
  apply Bound.const_mul
  apply Bound.sub
  · apply Bound.sub
    · exact(q.denominator.mul ih.move).mono (by omega) (by omega)
       (fun j=>by omega)
    exact(q.force.mul ih.arP).mono (by omega) (by omega)
     (fun j=>by omega)
  exact((q.ajE.nat_mul i).mul ih).mono (by omega) (by omega)
   (fun j=>by omega)
theorem nPq.rT1(q:nPq M d w a):bb4 M.B∈afH slots d w a 1:=by
 simp only[afH,one_mul]
 exact qse.mp (q.denominator.sj8 (Nat.sub_le ..))
theorem nPq.rT2(q:nPq M d w a)(i:ℕ):
  bb4 (M.num i)∈afH slots d w a (5+i):=qse.mp (q.num i)
theorem rTF(h:Bound H d w a)(hw:1≤w)(hd:w≤d):
  nPq (rTA H) (2*d) (2*w) (fun i=>2*a i):=by
 refine⟨by omega,by omega,?_,?_,?_⟩
 · simp only[rTA,sq]
   exact(h.arP.mul h.arP).mono (by omega) (by omega) (fun i=>by omega)
 · exact(h.arP.mul h.move).mono (by omega) (by omega) (fun i=>by omega)
 apply Bound.two_mul
 exact Bound.sub
  ((h.arP.mul h.arP.move).mono (by omega) (by omega) (fun i=>by omega))
  ((h.move.mul h.arP.arP).mono (by omega) (by omega) (fun i=>by omega))
theorem uxu(h:Bound H d w a)(hw:1≤w)(hd:w≤d):
  nPq (sr3 H) d w a:=by
 refine⟨hw,hd,h.second.two_mul,h.move.move,?_⟩
 exact h.second.two_mul.move.sj8 (by omega)
end
section
open abk.Geometry MvPolynomial Finset Flow baw
open baw.baA (mixed)
/- IrisRulingPrice -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{a:Fin 2→ℕ}{M:bbU}
variable{P:Ideal R}{g:a5j}{s:K}{t Γ:Finset K}
theorem nPq.agx(q:nPq M d w a)(hp:P.IsPrime)(hn:dim P=n)
  (ha:∀i,0<a i∨ ∃c:Ω,v (rqv slots i)-C c∈P)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hon:On g s P Γ)
  (hc:hFF (point g s) g Γ (bb4 M.B) (fun i=>bb4 (M.num i)) 136504)
  (hb:∀z∈Γ,eval (point g s z) (bb4 M.B)≠0):
  (Γ.card:ℚ)≤65611^n*mixed P (List.replicate n (afH slots d w a 2)):=
 (Coverage.rTS q.positive (q.positive.trans q.range) ha).agx q.range
  q.rT1 (fun i _=>q.rT2 i) hg hh hs hc hb (sv6 g s).injOn
  hp le_rfl hn hon
theorem rTE(z:K):
  eval (point g s z) (bb4 (rTA H).B)≠0↔
   aeval (point g s z) (pderiv 2 (bb4 H))≠0:=by
 simp only[rTA,map_pow,bb4,pderiv_map,aeval_eq_eval,ne_eq,
  pow_eq_zero_iff (by decide:(2:ℕ)≠0)]
theorem uxB(hw:1≤w)(hd:w≤d)
  (hF:bb4 H∈ba8 slots Ω d w a)(hp:P.IsPrime)(hn:dim P=n)
  (ha:∀i,0<a i∨ ∃c:Ω,v (rqv slots i)-C c∈P)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hon:On g s P Γ)
  (hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))≠0):
  (Γ.card:ℚ)≤65611^n *
   mixed P (List.replicate n (afH slots (2*d) (2*w) (fun i=>2*a i) 2)):=by
 have ha':∀i,0<2*a i∨ ∃c:Ω,v (rqv slots i)-C c∈P:=by
  intro i
  rcases ha i with h|h
  · exact .inl (by omega)
  · exact .inr h
 have he:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0:=
  fun z hz=>(rTE _).mpr (hb z hz)
 exact(rTF (qse.mpr hF) hw hd).agx hp hn ha' hg hh hs hon
  (uw9 hz he) he
end
/- IrisRulingJet -/
section
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{M:bbU}
variable{J:Ideal lI2}{g:a5j}{s:K}{t Γ:Finset K}{F:R}
def jets(g:a5j)(s z:K):Fin 3→Ω:=point g s z ∘ rqG slots
theorem rTL(hg:Geo.Packet g s t h)(hs:Γ⊆t):Set.InjOn (jets g s) ↑Γ:=by
 obtain⟨r,B,V,F,a,q,_⟩:=hg
 intro x hx y hy he
 apply q.inj (hs hx) (hs hy)
 exact embed_injective (congrFun he 0)
theorem rTK(g:a5j)(s z:K)(F:lI2):
  eval (jets g s z) F=eval (point g s z) (pxe F):=
 (eval_rename _ _ _).symm
theorem rTW(hf:F∈afH slots d w ![0,0] n):
  ∃f:lI2,f∈afH fzd d w (fun _=>0) n∧pxe f=F:=by
 have hh:(fun i=>n*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[afH,hh,←uu1] at hf
 obtain⟨f,hm,he⟩:=hf
 exact⟨f,by simp only[afH,mul_zero];exact hm,he⟩
theorem nPq.rTJ(q:nPq M d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hc:hFF (point g s) g Γ (bb4 M.B) (fun i=>bb4 (M.num i)) 136504)
  (hb:∀z∈Γ,eval (point g s z) (bb4 M.B)≠0):
  (Γ.card:ℚ)≤65611^n*mixed J (List.replicate n (afH fzd d w (fun _=>0) 2)):=by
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
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))≠0):
  (Γ.card:ℚ)≤65611^n *
   mixed J (List.replicate n (afH fzd (2*d) (2*w) (fun _=>0) 2)):=by
 have he:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0:=
  fun z hz=>(rTE _).mpr (hb z hz)
 have hq:=rTF (qse.mpr hF) hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 exact hq.rTJ hp hn hg hh hs hon (uw9 hz he) he
end
end
/- IrisRulingGraph -/
section
open abk.Geometry MvPolynomial Finset Flow
open baw.baA (bb0)
local notation "v" => MvPolynomial.X
variable{H:Raw}{d:ℕ}{P:Ideal R}{F R₀ D N Q:R}
theorem uxw(h:degreeOf 2 F=0)(h':degreeOf 2 Q=0):
  degreeOf 2 (F+Q)=0:=Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le h.le h'.le))
theorem kdp(h:degreeOf 2 F=0)(h':degreeOf 2 Q=0):
  degreeOf 2 (F*Q)=0:=Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw[h,h']))
theorem uxx(h:degreeOf 2 F=0)(n:ℕ):
  degreeOf 2 (F^n)=0:=Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by simp[h]))
theorem uxv(hq:Q=N+v 2*D)(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)(F:R):
  ∃(n:ℕ) (q f:R),degreeOf 2 f=0∧F*D^n=q*Q+f:=by
 induction F using MvPolynomial.induction_on with
 | C c=>exact⟨0,0,C c,degreeOf_C ..,by simp⟩
 | add g h hg hh=>
  obtain⟨m,q,f,hf,he⟩:=hg
  obtain⟨n,r,k,hk,hv⟩:=hh
  refine⟨m+n,q*D^n+r*D^m,f*D^n+k*D^m,
   uxw (kdp hf (uxx hd _)) (kdp hk (uxx hd _)),?_⟩
  rw[pow_add]
  linear_combination D^n*he+D^m*hv
 | mul_X g i hg=>
  obtain⟨m,q,f,hf,he⟩:=hg
  by_cases hi:i=2
  · subst i
    refine⟨m+1,q*v 2*D+f,-(f*N),by rw[degreeOf_neg];exact kdp hf hn,?_⟩
    rw[pow_succ]
    linear_combination v 2*D*he-f*hq
  refine⟨m,q*v i,f*v i,kdp hf (degreeOf_X_of_ne (Ne.symm hi)),?_⟩
  linear_combination v i*he
structure Graph(P:Ideal R) (H:Raw):Prop where
 prime:P.IsPrime
 free:degreeOf 2 H=0
 test:∀f:R,degreeOf 2 f=0→(f∈P↔bb4 H∣f)
 akE:bb4 (Flow.slope H)∉P
 law:bb4 (move H)∈P
theorem uxz(hp:P.IsPrime)(q:baC P F d)(l:Lift F H)
  (hy:0<bbi F)(hl:bbi F<bb9)
  (he:F∣bb4 H)(hz:bb4 (move H)∈P):Graph P H:=by
 obtain⟨a,ha,hα⟩:=l.dS9 he
 obtain⟨hw,hn⟩:=l.regular hy hl q.free he
 refine⟨hp,(l.fits q.free).free,?_,fun h=>hn ((q.test _ hw).mp h),hz⟩
 intro f hf
 rw[q.test f hf,hα]
 refine⟨fun h=>dvd_trans ?_ h,fun h=>dvd_trans (dvd_mul_left ..) h⟩
 exact⟨C a⁻¹,by rw[mul_right_comm,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]⟩
theorem Graph.main(q:Graph P H):bb4 H∈P:=
 (q.test _ ((bca _ _).trans q.free)).mpr dvd_rfl
theorem Graph.ab6(q:Graph P H)(hf:F∈P):
  ∃(n:ℕ) (A B:R),F*bb4 (Flow.slope H^n) =
   A*bb4 (move H)+B*bb4 H:=by
 have h₀:degreeOf 2 (kff H)=0:=Nat.eq_zero_of_le_zero
  (degreeOf_le_iff.mpr fun _ h=>degreeOf_le_iff.mp q.free.le _ (kgD H h))
 have h₁ (i:Fin 5):degreeOf 2 (pderiv i H)=0:=
  Nat.eq_zero_of_le_zero ((bb0 _ _ H).trans q.free.le)
 have hD:degreeOf 2 (bb4 (Flow.slope H))=0:=by
  rw[bca,Flow.slope,two_mul]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le (h₁ 1).le (h₁ 1).le))
 have hN:degreeOf 2 (bb4 (aaE H))=0:=by
  rw[aaE,map_add,map_mul,show bb4 (v 1)=v 1 from map_X ..]
  exact uxw ((bca ..).trans h₀)
   (kdp (degreeOf_X_of_ne (by decide)) ((bca ..).trans (h₁ 0)))
 have hQ:bb4 (move H)=bb4 (aaE H)+v 2*bb4 (Flow.slope H):=by
  rw[move,map_add,map_mul,show bb4 (v 2)=v 2 from map_X ..]
 obtain⟨n,A,f,hw,he⟩:=uxv hQ hD hN F
 have hm:f∈P:=by
  apply(P.add_mem_iff_right (P.mul_mem_left A q.law)).mp
  rw[←he];exact P.mul_mem_right _ hf
 obtain⟨B,hB⟩:=(q.test _ hw).mp hm
 exact⟨n,A,B,by rw[map_pow,he,hB,mul_comm _ B]⟩
end
section
open abk.Geometry MvPolynomial Flow
/- IrisRulingTangent -/
section
variable{H f g:Raw}{P:Ideal R}{F:R}{M:bbU}
theorem bbU.uxP(M:bbU)(f g:Raw):M.aNz (f+g)=M.aNz f+M.aNz g:=by
 simp only[bbU.aNz,move,aaE,Flow.slope,mDt,map_add]
 ring
theorem Graph.decompose(q:Graph P H)(hf:F∈P)(l:Ω →ₗ[dVZ] dVZ):
  ∃(n:ℕ) (A B:Raw),extract l F*(Flow.slope H)^n=A*move H+B*H:=by
 obtain⟨n,A,B,he⟩:=q.ab6 hf
 have hh:=congrArg (extract l) he
 rw[uqM,aDj,aDj,aDj] at hh
 exact⟨n,_,_,hh⟩
theorem Graph.contract(q:Graph P H)(hf:F∈P)(l:Lift F f):bb4 f∈P:=by
 obtain⟨L,rfl⟩:=l.source
 obtain⟨n,A,B,he⟩:=q.decompose hf L
 have hm:bb4 (extract L F)*bb4 (Flow.slope H)^n∈P:=by
  rw[←map_pow,←map_mul,he,map_add,map_mul,map_mul]
  exact P.add_mem (P.mul_mem_left _ q.law) (P.mul_mem_left _ q.main)
 exact(q.prime.mem_or_mem hm).resolve_right fun h=>q.akE (q.prime.mem_of_pow_mem n h)
theorem uxQ:∃l:Ω →ₗ[dVZ] dVZ,l 1=1:=by
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero dVZ (one_ne_zero:(1:Ω)≠0)
 exact⟨(l 1)⁻¹•l,by rw[LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hl]⟩
theorem Graph.uxE(q:Graph P H)(hf:bb4 f∈P):
  ∃(n:ℕ) (A B:Raw),f*(Flow.slope H)^n=A*move H+B*H:=by
 obtain⟨l,hl⟩:=uxQ
 have he:extract l (bb4 f)=f:=by
  have hh:=aDj l (C 1) f
  rw[uqL,hl,map_one,map_one,one_mul,one_mul] at hh
  exact hh
 rw[←he]
 exact q.decompose hf l
theorem Graph.tangent(q:Graph P H)(hf:f∈P.comap bb4):
  (sr3 H).aNz f∈P.comap bb4:=by
 let J:=P.comap bb4
 have hp:=q.prime.comap bb4
 have hm:H∈J:=q.main
 have hq:move H∈J:=q.law
 have h₁:(sr3 H).aNz H∈J:=by
  have hw:pderiv 2 H=0:=
   pderiv_eq_zero_of_notMem_vars (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h q.free)
  rw[bbU.aNz,hw,mul_zero,sub_zero];exact J.mul_mem_left _ hq
 have h₂:(sr3 H).aNz (move H)=0:=by
  simp only[bbU.aNz,sr3,qsd q.free];ring
 obtain⟨n,A,B,he⟩:=q.uxE (f:=f) hf
 have hh:(sr3 H).aNz (f*(Flow.slope H)^n)∈J:=by
  rw[he,bbU.uxP,bbU.sxW,bbU.sxW,h₂,mul_zero,add_zero]
  exact J.add_mem (J.mul_mem_left _ hq)
   (J.add_mem (J.mul_mem_left _ hm) (J.mul_mem_left _ h₁))
 rw[bbU.sxW] at hh
 have h₃:=(J.add_mem_iff_left (J.mul_mem_right _ hf)).mp hh
 exact(hp.mem_or_mem h₃).resolve_right fun h=>q.akE (hp.mem_of_pow_mem n h)
end
/- IrisRulingTransfer -/
section
variable{H f g:Raw}{P:Ideal R}{F:R}{M N:bbU}{J:Ideal Raw}
structure nVl(J:Ideal Raw) (M N:bbU):Prop where
 prime:J.IsPrime
 left:M.Regular
 right:N.Regular
 tangent:∀{f:Raw},f∈J→M.aNz f∈J
 akE:N.B∉J
 pair:∀v,N.B*M.aNz v-M.B*N.aNz v∈J
theorem nVl.denom(q:nVl J M N):M.aNz N.B-M.B*N.ajE∈J:=by
 have h:=q.pair N.B
 rw[show N.aNz N.B=_ from q.right,mul_left_comm M.B] at h
 refine(q.prime.mem_or_mem ?_).resolve_left q.akE
 rw[mul_sub]
 exact h
def gap(M N:bbU)(i:ℕ):Raw:=N.B^i*M.num i-M.B^i*N.num i
theorem ucI(h:M.Regular)(i:ℕ):
  gap M N (i+1)=C (↑(i+1:ℕ):dVZ)⁻¹ *
   (N.B*M.aNz (gap M N i) -
    (i:Raw)*(N.B*M.ajE+M.B*N.ajE)*gap M N i +
    M.B^i*(N.B*M.aNz (N.num i)-M.B*N.aNz (N.num i)) -
    (i:Raw)*N.B^i*M.num i*(M.aNz N.B-M.B*N.ajE)):=by
 rw[gap,gap,bbU.sxY,bbU.sxW,bbU.sxW,bbU.sxX,bbU.sxX,
  show M.aNz M.B=_ from h,bbU.num,bbU.num]
 cases i with
 | zero=>simp;ring
 | succ i=>
  simp only[Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
  ring
theorem nVl.uxy(q:nVl J M N)(i:ℕ):gap M N i∈J:=by
 induction i with
 | zero=>simp[gap,bbU.num]
 | succ i ih=>
  rw[ucI q.left]
  apply J.mul_mem_left
  exact J.sub_mem (J.add_mem (J.sub_mem (J.mul_mem_left _ (q.tangent ih)) (J.mul_mem_left _ ih))
   (J.mul_mem_left _ (q.pair _))) (J.mul_mem_left _ q.denom)
theorem Graph.a6O(q:Graph P H)(hf:bb4 f∈P)
  (hb:bb4 (pderiv 2 f)∉P):
  nVl (P.comap bb4) (sr3 H) (rTA f):=by
 let J:=P.comap bb4
 have hp:=q.prime.comap bb4
 refine⟨hp,sr4 q.free,rTD _,fun h=>q.tangent h,
  fun h=>hb (hp.mem_of_pow_mem 2 h),?_⟩
 intro v
 have hh:(sr3 H).aNz f∈J:=q.tangent hf
 have he:=J.mul_mem_left (pderiv 2 f*pderiv 2 v) hh
 convert he using 1
 simp only[rTA,bbU.aNz]
 ring
theorem Graph.recover(q:Graph P H)(hf:bb4 f∈P)
  (hb:bb4 (pderiv 2 f)∉P){x:Fin 5→Ω}(hx:x∈zeroLocus Ω P)
  (hi:eval x (bb4 (rTA f).B)≠0)(n:ℕ)(v:Ω)
  (h:eval x (bb4 ((rTA f).num n)) =
   eval x (bb4 (rTA f).B)^n*v):
  eval x (bb4 ((sr3 H).num n))=eval x (bb4 (sr3 H).B)^n*v:=by
 have he:=hx _ (show bb4 (gap (sr3 H) (rTA f) n)∈P from
  (q.a6O hf hb).uxy n)
 rw[aeval_eq_eval,gap] at he
 simp only[map_sub,map_mul,map_pow,h] at he
 exact mul_left_cancel₀ (pow_ne_zero n hi) ((sub_eq_zero.mp he).trans (mul_left_comm ..))
end
end
/- IrisRulingMoved -/
section
open abk.Geometry MvPolynomial Finset Flow baw
open baw.baA (mixed)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H f:Raw}{d w n h:ℕ}{a:Fin 2→ℕ}{M:bbU}
variable{P J:Ideal R}{g:a5j}{s:K}{t Γ Λ:Finset K}{x:K→Fin 5→Ω}
def sjm(x:K→Fin 5→Ω)(g:a5j)(s:K)(Γ:Finset K):Prop:=
 ∀z∈Γ,x z ∘ rqG slots=jets g s z
theorem sjm.inj(e:sjm x g s Γ)(hg:Geo.Packet g s t h)(hs:Γ⊆t):
  Set.InjOn x ↑Γ:=by
 intro z hz y hy he
 apply rTL hg hs hz hy
 rw[←e z hz,←e y hy,he]
theorem sjm.static(e:sjm x g s Γ){F:R}{i:ℕ}
  (ha:F∈afH slots d w ![0,0] i)(z:K)(hz:z∈Γ):
  eval (x z) F=eval (point g s z) F:=by
 obtain⟨b,_,rfl⟩:=rTW ha
 rw[pxe,eval_rename,e z hz]
 exact rTK g s z b
structure srI(f:Raw) (P:Ideal R) (d w:ℕ):Prop where
 speed:nPq (rTA f) d w ![0,0]
 main:bb4 f∈P
 akE:bb4 (pderiv 2 f)∉P
structure srY(f:Raw) (P:Ideal R) (x:K→Fin 5→Ω) (g:a5j) (s:K)
  (Γ:Finset K):Prop where
 mJW:sjm x g s Γ
 on:∀z∈Γ,x z∈zeroLocus Ω P
 static:∀z∈Γ,aeval (point g s z) (bb4 f)=0
 sep:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 f))≠0
theorem srY.weaken(q:srY f P x g s Γ)(hl:Λ⊆Γ):srY f P x g s Λ:=
 ⟨fun z hz=>q.mJW z (hl hz),fun z hz=>q.on z (hl hz),
  fun z hz=>q.static z (hl hz),fun z hz=>q.sep z (hl hz)⟩
theorem srY.akE(q:srY f P x g s Γ)(r:srI f P d w)(z:K)(hz:z∈Γ):
  eval (x z) (bb4 (rTA f).B)≠0:=by
 rw[q.mJW.static r.speed.rT1 z hz]
 exact(rTE _).mpr (q.sep z hz)
theorem srY.hHo(q:srY f P x g s Γ)(r:srI f P d w):
  hFF x g Γ (bb4 (rTA f).B)
   (fun i=>bb4 ((rTA f).num i)) 136504:=by
 have he:=uw9 q.static (fun z hz=>(rTE _).mpr (q.sep z hz))
 intro z hz i hi
 rw[q.mJW.static (r.speed.rT2 i) z hz,q.mJW.static r.speed.rT1 z hz]
 exact he z hz i hi
theorem srY.active(q:srY f P x g s Γ)(r:srI f P d w)(p:Graph P H):
  hFF x g Γ (bb4 (sr3 H).B)
   (fun i=>bb4 ((sr3 H).num i)) 136504:=
 fun z hz i hi=>p.recover r.main r.akE (q.on z hz) (q.akE r z hz) i _
  (q.hHo r z hz i hi)
theorem nPq.mass(q:nPq M d w a)
  (ha:∀i,0<a i∨ ∃c:Ω,v (rqv slots i)-C c∈J)
  (hp:J.IsPrime)(hn:dim J=n)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hi:Set.InjOn x ↑Γ)
  (hc:hFF x g Γ (bb4 M.B) (fun i=>bb4 (M.num i)) 136504)
  (hb:∀z∈Γ,eval (x z) (bb4 M.B)≠0):
  mass x Γ n J≤65611^n*mixed J (List.replicate n (afH slots d w a 2)):=
 ((Coverage.rTS q.positive (q.positive.trans q.range) ha).akA q.range
  q.rT1 (fun i _=>q.rT2 i)).rTM hg hh hs hc hb hi hp le_rfl hn
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol
open scoped Classical
/- IrisRulingCut -/
section
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{L:List (Ideal (MvPolynomial σ Ω))}{u:Finset K}
variable{t n d:ℕ}{g:MvPolynomial σ Ω}{b:ℚ}
variable{D:Submodule Ω (MvPolynomial σ Ω)}
variable{l:List (Submodule Ω (MvPolynomial σ Ω))}
theorem rTN(hp:P.IsPrime)(hd:dim P=n)(hz:∀z∈u,x z∈zeroLocus Ω P):
  (u.card:ℚ)≤ mass x u n P:=by
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n P:=Finset.sum_le_sum (fun z hx=>r5u hp hd (hz z hx))
theorem rTP(H:Divisor P g n L)(hl:hEW l)(hlen:l.length=n)
  (hD:amg D)(hQ:g∈D)
  (ha:∀J∈L,mass x u n J≤b*mixed J l)(hb:0≤b)
  (hτ:∀z∈u,g∈afE (x z) t):
  (t:ℚ)*mass x u (n+1) P≤b*mixed P (D::l):=by
 have hh: ∑z∈u,(L.map ((fAl (x z)).mass n)).sum ≤
   b*(L.map (fun J=>mixed J l)).sum:=by
  clear H
  induction L with
  | nil=>simp
  | cons J L ih=>
   simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
   exact add_le_add (ha J (List.mem_cons_self ..)) (ih (fun _ h=>ha _ (List.mem_cons_of_mem _ h)))
 have hh':=H.ptj _ _ hl hlen hD hQ
 refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
 rw[mass,Finset.mul_sum]
 exact Finset.sum_le_sum fun z hz=>H.kdA _ _ (kfw (hτ z hz))
theorem rTR(P:Ideal A)(x:K→σ→Ω)(u:Finset K)(n:ℕ)(p:K→ Prop):
  mass x u n P=mass x (u.filter p) n P+mass x (u.filter (fun z=> ¬p z)) n P:=
 (Finset.sum_filter_add_sum_filter_not u p _).symm
theorem rTQ(P:Ideal A)(x:K→σ→Ω)(u:Finset K)(n:ℕ):
  mass x u n P=mass x (u.filter fun z=>x z∈zeroLocus Ω P) n P:=
 (Finset.sum_subset (filter_subset _ _) (fun z hz hn=>
  kfu (fun h=>hn (mem_filter.mpr ⟨hz,h⟩)))).symm
theorem rTO(hp:P.IsPrime)(hd:dim P=1)(hi:Set.InjOn x ↑u)
  (hD:amg D)(hQ:g∈D)(hg:g∉P)
  (hz:∀z∈u,aeval (x z) g=0):mass x u 1 P≤mixed P [D]:=by
 obtain⟨L,H⟩:=gds (n:=0) hp hg hd
 have he:=rTP H (l:=[]) (by simp[hEW]) rfl hD hQ (b:=1)
  (fun J hj=>by rw[one_mul];exact r5s (H.has J hj).1 (H.has J hj).2.2.2 hi)
  zero_le_one (fun z hz'=>afF.mpr (hz z hz'))
 simpa using he
end
/- IrisRulingSlice -/
section
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{u:Finset K}{x:K→Fin 5→Ω}
variable{g:R}{D E:System}{c:Ω}
theorem sxc(c:Ω):v 3-C c∈S:=by
 apply S.sub_mem
 · rw[rOM,j4Q]
   exact Submodule.subset_span (by simp)
 exact Submodule.one_le.mpr geD.1 (Submodule.mem_one.mpr ⟨c,rfl⟩)
theorem ssB(L:List (Ideal R)):
  ∃bad:Finset Ω, ∀c∉bad, ∀J∈L,J.IsPrime→v 3-C c∉J:=by
 let pick (J:Ideal R):=if h:∃a:Ω,v 3-C a∈J then h.choose else 0
 refine⟨L.toFinset.image pick,?_⟩
 intro c hc J hj hp hv
 have he:∃a:Ω,v 3-C a∈J:=⟨c,hv⟩
 have hh:v 3-C (pick J)∈J:=by
  unfold pick;rw[dif_pos he];exact he.choose_spec
 have hz:C (pick J-c)∈J:=by
  rw[map_sub]
  convert J.sub_mem hv hh using 1
  ring
 have hu:pick J=c:=by
  by_contra hn
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz ((isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr hn)).map _))
 exact hc (Finset.mem_image.mpr ⟨J,List.mem_toFinset.mpr hj,hu⟩)
theorem sxb(hs:∀z∈u,x z 3=c)(z:K)(hz:z∈u):
  v 3-C c∈afE (x z) 1:=by
 rw[afF,map_sub,aeval_X,aeval_C,hs z hz];exact sub_self _
theorem uxK(hp:Parent P false)(hD:amg D)(hs:∀z∈u,x z 3=c)
  (hz:∀z∈u,x z∈zeroLocus Ω P)
  (h:∀J:Ideal R,J.IsPrime→dim J=2→mass x u 2 J≤65611^2*mixed J [D,D]):
  (u.card:ℚ)≤65611^2*mixed P [S,D,D]:=by
 obtain⟨L,H⟩:=gds (n:=2) hp.prime (geO hp.dGM c) hp.size
 have hl:hEW [D,D]:=by simpa[hEW] using hD
 have hh:=rTP H hl rfl geD (sxc c)
  (fun J hj=>h J (H.has J hj).1 (H.has J hj).2.2.2) (by norm_num) (sxb hs)
 rw[Nat.cast_one,one_mul] at hh
 exact(rTN hp.prime hp.size hz).trans hh
theorem uxJ(hp:Parent P false)(hD:amg D)(hE:amg E)
  (hs:∀z∈u,x z 3=c)(hz:∀z∈u,x z∈zeroLocus Ω P)
  (H:Divisor P (g^2) 2 L)(hq:g^2∈D)(hg:∀z∈u,eval (x z) g=0)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (h:∀J:Ideal R,J.IsPrime→dim J=1→mass x u 1 J≤65611*mixed J [E]):
  2*(u.card:ℚ)≤65611*mixed P [D,S,E]:=by
 have hl:hEW [E]:=by simpa[hEW] using hE
 have hh:∀J∈L,mass x u 2 J≤65611*mixed J [S,E]:=by
  intro J hj
  obtain⟨hj',_,_,hd⟩:=H.has J hj
  obtain⟨L',H'⟩:=gds (n:=1) hj' (he J hj hj') hd
  have ht:=rTP H' hl rfl geD (sxc c)
   (fun J' hj=>h J' (H'.has J' hj).1 (H'.has J' hj).2.2.2) (by norm_num) (sxb hs)
  simpa only[Nat.cast_one,one_mul] using ht
 have hτ (z:K) (hz:z∈u):g^2∈afE (x z) 2:=by
  rw[anC]
  exact Ideal.pow_mem_pow (afF.mpr (by rw[aeval_eq_eval];exact hg z hz)) _
 have hu:=rTP H (hl.cons geD) rfl hD hq hh (by norm_num) hτ
 rw[Nat.cast_ofNat] at hu
 exact(mul_le_mul_of_nonneg_left (rTN hp.prime hp.size hz) (by norm_num)).trans hu
end
end
/- IrisRulingCore -/
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow
open ProximityPrize.Benchmark abk.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{Γ t:Finset K}{x:K→Fin 5→Ω}
variable{g:abk.a5m.a5j}{s:K}{d w a b h k l:ℕ}
variable{H f:Raw}{M:bbU}{c:Ω}{e:Fin 2→ℕ}
theorem nPq.weaken(q:nPq M d w ![0,0]):nPq M d w ![1,1]:=by
 have ha:∀i,(![0,0]:Fin 2→ℕ) i≤(![1,1]: Fin 2→ℕ) i:=by
  intro i;fin_cases i<;>decide
 exact⟨q.positive,q.range,q.denominator.mono le_rfl le_rfl ha,
  q.force.mono le_rfl le_rfl ha,q.ajE.mono le_rfl le_rfl ha⟩
theorem nPq.square(q:nPq M d w e):bb4 M.B^2∈afH slots d w e 2:=by
 rw[sq];exact r5x q.rT1 q.rT1
theorem srY.main(q:srY f P x g s Γ)(hp:Parent P false)
  (r:srI f P d w)(p:Graph P H)
  (b₀:nPq (sr3 H) k l e)(ha:∀i,0<e i)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hn:∀z∈Γ,eval (x z) (bb4 (Flow.slope H))≠0):
  (Γ.card:ℚ)≤65611^2*mixed P [S,afH slots k l e 2,afH slots k l e 2]:=by
 apply uxK hp (fyC ..) hx q.on
 intro J hj hd
 exact b₀.mass (fun i=> .inl (ha i)) hj hd hg hh hs (q.mJW.inj hg hs) (q.active r p) hn
theorem srY.error(q:srY f P x g s Γ)(hp:Parent P false)
  (r:srI f P d w)(b₀:nPq (sr3 H) k l e)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (bb4 (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (hn:∀z∈Γ,eval (x z) (bb4 (Flow.slope H))=0):
  2*(Γ.card:ℚ)≤65611*mixed P [afH slots k l e 2,S,afH slots d w ![1,1] 2]:=by
 apply uxJ hp (fyC ..) (fyC ..) hx q.on hL b₀.square hn he
 intro J hj hd
 have ha:∀i,0<(![1,1]: Fin 2→ℕ) i:=by intro i;fin_cases i<;>decide
 have hc:=r.speed.weaken.mass (fun i=> .inl (ha i)) hj hd hg hh hs (q.mJW.inj hg hs)
  (q.hHo r) (q.akE r)
 rw[pow_one] at hc;exact hc
def Core(P:Ideal R)(d w k l:ℕ)(e:Fin 2→ℕ):=
 65611^2*mixed P [S,afH slots k l e 2,afH slots k l e 2] +
  65611/2*mixed P [afH slots k l e 2,S,afH slots d w ![1,1] 2]
theorem srY.core(q:srY f P x g s Γ)(hp:Parent P false)
  (r:srI f P d w)(p:Graph P H)
  (b₀:nPq (sr3 H) k l e)(ha:∀i,0<e i)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (bb4 (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J):
  (Γ.card:ℚ)≤Core P d w k l e:=by
 let u z:=eval (x z) (bb4 (Flow.slope H))=0
 let Λ:=Γ.filter u
 let Λ':=Γ.filter fun z=> ¬u z
 have hl:Λ⊆Γ:=filter_subset _ _
 have hl':Λ'⊆Γ:=filter_subset _ _
 have h₁:=(q.weaken hl').main hp r p b₀ ha hg hh (hl'.trans hs)
  (fun z hz=>hx z (hl' hz)) (fun _ hz=>(mem_filter.mp hz).2)
 have h₂:=(q.weaken hl).error hp r b₀ hg hh (hl.trans hs)
  (fun z hz=>hx z (hl hz)) hL he (fun _ hz=>(mem_filter.mp hz).2)
 have hc:(Λ.card:ℚ)+Λ'.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not u
 unfold Core
 linarith only[hc,h₁,h₂]
end
end ahk.Geo.baE
namespace baw.nUE
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n i:ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable{P:Ideal (MvPolynomial (Fin (n+1)) k)}{F:MvPolynomial (Fin (n+1)) k}
/- AtlasLast71 -/
section
def roll(k:Type)[Field k](n:ℕ):
  MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k):=
 (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem rPv(f:A):roll k n f=finSuccEquiv k n (rename (finRotate (n+1)) f):=rfl
theorem uxI(i:Fin n):finRotate (n+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
theorem uxG(f:A):(roll k n f).natDegree=degreeOf (Fin.last n) f:=by
 rw[rPv,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
  (finRotate (n+1)).injective]
theorem rPx(f:B):roll k n (rename Fin.castSucc f)=Polynomial.C f:=by
 let h:B →ₐ[k] Polynomial B:=(roll k n).toAlgHom.comp (rename Fin.castSucc)
 let h':B →ₐ[k] Polynomial B:=Polynomial.CAlgHom
 have he:h=h':=by
  ext i:1
  change roll k n (rename Fin.castSucc (MvPolynomial.X i))=Polynomial.C (MvPolynomial.X i)
  rw[rPv,rename_X,rename_X,uxI,finSuccEquiv_X_succ]
 exact AlgHom.congr_fun he f
theorem uxH(x:Fin n→k)(y:k)(f:A):
  eval (Fin.snoc (α:=fun _=>k) x y) f =
   Polynomial.eval y (Polynomial.map (eval x) (roll k n f)):=by
 rw[rPv,←eval_eq_eval_mv_eval',eval_rename,Fin.snoc_eq_cons_rotate]
 rfl
theorem swC{d:Fin n →₀ ℕ}
  (h:d∈((roll k n F).coeff i).support):
  ∃m∈F.support, ∀j:Fin n,d j=m j.castSucc:=by
 rw[rPv,mem_support_coeff_finSuccEquiv,support_rename_of_injective
  (finRotate (n+1)).injective] at h
 obtain⟨m,hm,he⟩:=mem_image.mp h
 refine⟨m,hm,fun j=> ?_⟩
 have hv:=Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
 rw[he,uxI,Finsupp.cons_succ] at hv
 exact hv
end
/- AtlasLastResult71 -/
section
theorem uxA[IsAlgClosed k]{I:Ideal (Polynomial k)}(h:(1:Polynomial k)∉I):
  ∃y:k, ∀f∈I,Polynomial.eval y f=0:=by
 let D:=Submodule.IsPrincipal.generator I
 have hs:Ideal.span {D}=I:=Ideal.span_singleton_generator I
 have hd:D.degree≠0:=by
  intro he
  have hn:D≠0:=fun he'=>by simp[he'] at he
  have hd:=Polynomial.eq_C_of_natDegree_eq_zero
   (show D.natDegree=0 by rw[Polynomial.natDegree,he];rfl)
  have hc:D.coeff 0≠0:=fun hz=>hn (by rw[hd,hz,map_zero])
  have hu:IsUnit D:=by exact hd.symm ▸ (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
  exact h (by rw[←hs,Ideal.mem_span_singleton];exact hu.dvd)
 obtain⟨y,hy⟩:=IsAlgClosed.exists_root D hd
 refine⟨y,?_⟩
 intro f hf
 rw[←hs,Ideal.mem_span_singleton] at hf
 obtain⟨g,rfl⟩:=hf
 rw[Polynomial.eval_mul,hy.eq_zero,zero_mul]
theorem ab6(hf:F∈P)(hg:0<degreeOf (Fin.last n) F){G:A}(h:G∈P):
  (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
   P.comap (rename Fin.castSucc:B →ₐ[k] A):=by
 have hn:(roll k n F).natDegree≠0:=by rw[uxG];exact hg.ne'
 obtain⟨p,q,_,_,he⟩:=Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
  le_rfl le_rfl (.inl hn)
 rw[←rPx] at he
 have he':=congrArg (roll k n).symm he
 rw[map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
  AlgEquiv.symm_apply_apply] at he'
 rw[Ideal.mem_comap,←he']
 exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
theorem nEp[IsAlgClosed k]{x:Fin n→k}
  (hx:∀f:B,rename Fin.castSucc f∈P→eval x f=0)
  (hf:F∈P)(hg:0<degreeOf (Fin.last n) F)
  (hc:eval x (roll k n F).leadingCoeff≠0):
  ∃y:k, ∀f∈P,eval (Fin.snoc (α:=fun _=>k) x y) f=0:=by
 let φ:=(Polynomial.mapRingHom (eval x)).comp (roll k n).toRingEquiv.toRingHom
 have hs:Function.Surjective φ:=
  (Polynomial.map_surjective _ (show Function.Surjective (eval x)
   from fun c=>⟨MvPolynomial.C c,eval_C _⟩)).comp (roll k n).surjective
 have hn:(1:Polynomial k)∉P.map φ:=by
  intro h
  obtain⟨G,hG,he⟩:=(Ideal.mem_map_iff_of_surjective φ hs).mp h
  have hr:=hx _ (ab6 hf hg hG)
  change Polynomial.map (eval x) (roll k n G)=1 at he
  rw[←Polynomial.resultant_map_map,he,←Polynomial.C_1,Polynomial.resultant_C_right,
   Polynomial.coeff_map,one_pow,mul_one] at hr
  exact pow_ne_zero _ hc hr
 obtain⟨y,hy⟩:=uxA hn
 refine⟨y,fun f h=> ?_⟩
 rw[uxH]
 exact hy (φ f) (Ideal.mem_map_of_mem φ h)
end
end baw.nUE
namespace ahk.Geo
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
open baw.nUE
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : lI2 →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable{ξ:Fin 5→Ω}{δ:Fin 4→Ω}{δ₀:Fin 3→Ω}{v₀:Ω}
/- AtlasLastImage71 -/
section
def uxL:Fin 3→Fin 4:= ![0,1,3]
theorem uxM:Function.Injective uxL:=by
 intro i j he;fin_cases i<;>fin_cases j<;>simp[uxL] at *
theorem baC.thin(q:baC P F d)(hb:1≤bbg F):
  (P.comap appendT).comap (rename uxL:lI2 →ₐ[Ω] FourJet)= ⊥ := by
 apply eq_bot_iff.mpr
 intro f hf
 let v:Fin 3→Fin 5:=Fin.castSucc ∘ uxL
 let G:R:=rename v f
 have h:G∈P:=by
  change rename Fin.castSucc (rename uxL f)∈P at hf
  rwa[MvPolynomial.rename_rename] at hf
 have he (i:Fin 5) (hi:∀j,v j≠i):degreeOf i G=0:=by
  by_contra hn
  obtain⟨j,_,hj⟩:=mem_vars_rename v f (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  exact hi j hj
 have hw:=he 2 (by intro j;fin_cases j<;>decide)
 have ht:=he 4 (by intro j;fin_cases j<;>decide)
 have hz:G=0:=by
  by_contra hn
  obtain⟨g,hg⟩:=(q.test G hw).mp h
  rw[hg] at hn ht
  rw[MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
  unfold bbg at hb
  omega
 rw[Ideal.mem_bot]
 exact MvPolynomial.rename_injective v (Fin.castSucc_injective 4 |>.comp uxM)
  (hz.trans (map_zero _).symm)
theorem baC.uxD(hp:Parent P false)(q:baC P F d)(hb:1≤bbg F):
  dim (P.comap appendT)=3:=by
 have hu:=ie7 appendT hp.prime
 have hl:=ie7 (rename uxL:lI2 →ₐ[Ω] FourJet) (hp.prime.comap appendT)
 rw[q.thin hb,pwB,Fintype.card_fin] at hl
 exact le_antisymm (hu.trans hp.size.le) hl
theorem uxC(f:lI2):appendT (appendS f)=pxe f:=by
 rw[MvPolynomial.rename_rename]
 have he:(Fin.castSucc ∘ Fin.castSucc:Fin 3→Fin 5)=rqG slots:=by
  funext i;fin_cases i<;>rfl
 rw[he]
theorem baC.cylinder(hp:Parent P false)(q:baC P F d)(hb:1≤bbg F)
  (hξ:∀f∈P,aeval ξ f=0)(hδ:∀i:Fin 3,δ i.castSucc=ξ (rqG slots i))
  (g:FourJet)(hg:appendT g∈P):eval δ g=0:=by
 obtain⟨u,a,b,hu⟩:=m7s hp
 obtain⟨v,hv,he⟩:=sjW hp.prime (Fin.castSucc_injective 4)
  (show dim (P.comap appendT)+1=Fintype.card (Fin 4) by rw[q.uxD hp hb,Fintype.card_fin])
 have h₀ (w:FourJet) (hw:appendT w∈P):v∣w:=by
  have ht:w∈P.comap appendT:=hw
  rw[he,Ideal.mem_span_singleton] at ht
  exact ht
 have hv':appendT v∣pxe u:=by
  rw[←uxC]
  exact map_dvd _ (h₀ _ (by rw[uxC];exact hu.mem))
 have hh:pxe u∣appendT g:=
  ((hu.prime.irreducible.dvd_iff.mp hv').resolve_left hv.not_isUnit).dvd.trans
   (map_dvd appendT (h₀ g hg))
 have hi':appendS u∣g:=by
  obtain⟨t,ht⟩:=hh
  rw[←uxC] at ht
  have hx:=congrArg (roll Ω 4) ht
  rw[map_mul,rPx,rPx] at hx
  have hm:=congrArg (Polynomial.eval 0) hx
  rw[Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C] at hm
  exact⟨_,hm⟩
 have hx:=hξ _ hu.mem
 rw[pxe,MvPolynomial.aeval_rename,←show δ ∘ Fin.castSucc=ξ ∘ rqG slots from funext hδ] at hx
 obtain⟨t,ht⟩:=hi'
 rw[ht,map_mul,MvPolynomial.eval_rename]
 change eval (δ ∘ Fin.castSucc) u=0 at hx
 rw[hx,zero_mul]
end
/- AtlasLastTop71 -/
section
def uxO(F:R):FourJet:=(roll Ω 4 F).leadingCoeff
def sxQ(F:R):lI2:=(roll Ω 3 (uxO F)).leadingCoeff
theorem uxN{m:Fin 3 →₀ ℕ}(h:m∈(sxQ F).support):
  ∃y∈F.support, ∀i:Fin 3,m i=y (rqG slots i):=by
 obtain⟨w,hw,he⟩:=swC (F:=uxO F) (i:=(roll Ω 3 (uxO F)).natDegree) h
 obtain⟨y,hy,hq⟩:=swC (F:=F) (i:=(roll Ω 4 F).natDegree) hw
 refine⟨y,hy,fun i=>(he i).trans ?_⟩
 have hh:i.castSucc.castSucc=rqG slots i:=by fin_cases i<;>rfl
 rw[←hh,hq]
theorem sxR(q:baC P F d):
  pxe (sxQ F)≠0∧degreeOf 2 (pxe (sxQ F))=0 ∧
  bbh (pxe (sxQ F))≤bbh F:=by
 have hx:uxO F≠0:=
  Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 4).injective).mpr q.prime.ne_zero)
 have hy:sxQ F≠0:=
  Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 3).injective).mpr hx)
 have hi:Function.Injective pxe:=MvPolynomial.rename_injective _ nsx
 refine⟨(map_ne_zero_iff _ hi).mpr hy,?_,?_⟩
 · change degreeOf (rqG slots 2) (pxe (sxQ F))=0
   rw[pxe,MvPolynomial.degreeOf_rename_of_injective nsx]
   apply Nat.eq_zero_of_le_zero
   apply MvPolynomial.degreeOf_le_iff.mpr
   intro m hm
   obtain⟨y,hy',h⟩:=uxN hm
   rw[h]
   exact MvPolynomial.degreeOf_le_iff.mp q.free.le _ hy'
 unfold bbh wt pxe
 rw[MvPolynomial.support_rename_of_injective nsx]
 apply Finset.sup_le
 intro m hm
 obtain⟨x,hx',rfl⟩:=mem_image.mp hm
 obtain⟨y,hy',he⟩:=uxN hx'
 apply le_trans _ (Finset.le_sup (f:=fsQ slots) hy')
 simp only[fsQ,Finsupp.mapDomain_apply_of_injective nsx,he,le_refl]
def gbv(ξ:Fin 5→Ω):Fin 3→Ω:=ξ ∘ rqG slots
def toSeed(ξ:Fin 5→Ω)(a:Ω):Fin 4→Ω:=
 Fin.snoc (α:=fun _=>Ω) (gbv ξ) a
def sxO(F:R)(ξ:Fin 5→Ω):=
 Polynomial.map (eval (gbv ξ)) (roll Ω 3 (uxO F))
theorem sxP(h:aeval ξ (pxe (sxQ F))≠0):sxO F ξ≠0:=by
 intro he
 have hh:=congrArg (fun f:Polynomial Ω=>f.coeff (roll Ω 3 (uxO F)).natDegree) he
 simp only[sxO,Polynomial.coeff_map,Polynomial.coeff_zero] at hh
 rw[pxe,MvPolynomial.aeval_rename] at h
 exact h hh
theorem baC.st2(hp:Parent P false)(q:baC P F d)(hb:1≤bbg F)
  (hξ:∀f∈P,aeval ξ f=0)(hv:Polynomial.eval v₀ (sxO F ξ)≠0):
  ∃y:Ω, ![ξ 0,ξ 1,ξ 2,v₀,y]∈MvPolynomial.zeroLocus Ω P:=by
 let δ:=toSeed ξ v₀
 have hh:=q.cylinder hp hb hξ (δ:=δ) (by
  intro i
  exact Fin.snoc_castSucc _ _ _)
 have hc:eval δ (roll Ω 4 F).leadingCoeff≠0:=by
  change eval (toSeed ξ v₀) (uxO F)≠0
  rw[toSeed,uxH]
  exact hv
 obtain⟨y,hy⟩:=nEp (n:=4) hh q.mem hb hc
 refine⟨y,?_⟩
 have he: ![ξ 0,ξ 1,ξ 2,v₀,y]=Fin.snoc (α:=fun _=>Ω) δ y:=by
  funext i
  fin_cases i<;>rfl
 rw[he,MvPolynomial.mem_zeroLocus_iff]
 exact hy
end
/- AtlasFixedLift71 -/
section
theorem lzI(hp:Parent P false)(_hd:dim (ggH P)=3)
  (q:baC P F d)(hb:1≤bbg F)(pk:Packet g w₀ Γ h)(ht:ujQ c h)
  (hs:Γ'⊆Γ)(hz:On g w₀ P Γ')(bad:Finset Ω):
  ∃a:Ω,a∉bad∧ ∃Λ:Finset K,Λ⊆Γ'∧Γ'.card≤Λ.card+546500*(bbh F)^2 ∧
   ∀z∈Λ, ∃b:Ω, ![point g w₀ z 0,point g w₀ z 1,point g w₀ z 2,a,b] ∈
    MvPolynomial.zeroLocus Ω P:=by
 by_cases hd:bbh F<bb9
 · let H:=pxe (sxQ F)
   let ok:=fun z=>aeval (point g w₀ z) H≠0
   let Λ:=Γ'.filter ok
   let holes:Finset Ω:=Λ.biUnion fun z=>(sxO F (point g w₀ z)).roots.toFinset
   obtain⟨a,ha⟩:=Infinite.exists_notMem_finset (bad ∪ holes)
   refine⟨a,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
   · obtain⟨hn,hw,hx⟩:=sxR q
     have hc:=uwr pk ht
      (show Γ'.filter (fun z=> ¬ok z)⊆Γ from (filter_subset ..).trans hs)
      hn hw (nkx _) (hx.trans_lt hd) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
     have hl:(Γ'.filter fun z=> ¬ok z).card≤546500*(bbh F)^2:=by
      exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
       (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
     exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
   intro z h
   obtain⟨hu,hm⟩:=mem_filter.mp h
   refine q.st2 hp hb (hz z hu) ?_
   intro he
   have ht':=(Polynomial.mem_roots (sxP (F:=F) (ξ:=point g w₀ z) hm)).mpr he
   exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
 obtain⟨a,ha⟩:=Infinite.exists_notMem_finset bad
 refine⟨a,ha,∅,empty_subset _,?_,fun z hz=>(notMem_empty z hz).elim⟩
 have hl:bb9≤bbh F:=le_of_not_gt hd
 have hh:=card_le_card hs
 obtain⟨_,_,_,_,_,_,_,_,hΓ,_⟩:=pk
 rw[←hΓ] at hh
 rw[card_empty,zero_add]
 exact hh.trans (le_trans (by decide:250500000000000000≤546500*bb9^2)
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)))
end
end ahk.Geo
namespace ahk.Geo.baE
open abk.Geometry MvPolynomial Finset baw baw.baA Flow
/- IrisRulingLift -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:a5j}{s:K}
variable{d w j h:ℕ}{H f:Raw}{c:Dual.Phase}
def lLg(F:R):Fin 2→ℕ:= ![bbf F+1,bbg F]
theorem suu(q:baC P F j)(l:Lift F H)(hy:1≤bbi F):
  nPq (sr3 H) (bbh F) (bbi F) (lLg F):=by
 apply uxu _ hy q.xy
 apply rRa.mpr
 intro m hm
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=l.fits q.free _ hm
 change _∧_∧m 3≤bbf F+1∧m 4≤bbg F
 omega
theorem uxF(hp:Parent P false)(hd:dim (ggH P)=3)
  (q:baC P F j)(hy:1≤bbi F)(hb:1≤bbg F)
  (p:Graph P H)(l:Lift F H)(r:srI f P d w)
  (hg:Geo.Packet g s t h)(ht:ujQ c h)
  (hs:Γ⊆t)(hz:On g s P Γ)
  (he:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 f))≠0):
  (Γ.card:ℚ)≤Core P d w (bbh F) (bbi F) (lLg F)+546500*(bbh F:ℚ)^2:=by
 have hn:bb4 (Flow.slope H)^2∉P:=fun h=>p.akE (hp.prime.mem_of_pow_mem 2 h)
 obtain⟨L,hL⟩:=gds (n:=2) hp.prime hn hp.size
 obtain⟨bad,hbad⟩:=ssB L
 obtain⟨a,ha,Λ,hl,hc,hx⟩:=lzI hp hd q hb hg ht hs hz bad
 choose! b hb' using hx
 let x (z:K):= ![point g s z 0,point g s z 1,point g s z 2,a,b z]
 have hq:srY f P x g s Λ:=by
  refine⟨?_,hb',fun z hm=>hz z (hl hm) _ r.main,fun z hm=>he z (hl hm)⟩
  intro z hm
  ext i
  fin_cases i<;>rfl
 have hu:∀i,0<lLg F i:=by
  intro i
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 have hl':=hq.core hp r p (suu q l hy) hu hg ht.high (hl.trans hs)
  (c:=a) (fun _ _=>rfl) hL (hbad a ha)
 refine le_trans ?_ (add_le_add hl' (le_refl _))
 exact_mod_cast hc
end
/- IrisRulingHigher -/
section
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
variable{H:Raw}{d w n h:ℕ}{M:bbU}
variable{J:Ideal lI2}{g:a5j}{s:K}{t Γ:Finset K}{f:lI2}
def d3a(d w:ℕ):=afH fzd (2*d) (2*w) (fun _=>0) 2
theorem rTY(d w:ℕ):amg (d3a d w):=fyC ..
def khM(f:lI2):ℕ→lI2
 | 0=>f
 | i+1=>pderiv 2 (khM f i)
def ajR(f:lI2)(y:Fin 3→Ω):= ∃i,aeval y (khM f i)≠0
theorem rTT(f:lI2)(i:ℕ):
  pderiv 2 (pxe (khM f i))=pxe (khM f (i+1)):=
 pderiv_rename nsx 2 (khM f i)
theorem rTV(hf:bb4 H=pxe f)(hq:Bound H d w ![0,0])(i:ℕ):
  ∃U:Raw,bb4 U=pxe (khM f i)∧Bound U d w ![0,0]:=by
 induction i with
 | zero=>exact⟨H,hf,hq⟩
 | succ i ih=>
  obtain⟨U,hu,hb⟩:=ih
  refine⟨pderiv 2 U,?_,hb.arP.sj8 (Nat.sub_le ..)⟩
  rw[←rTT,←hu,bb4,pderiv_map]
theorem rTU(hf:bb4 H=pxe f)(hq:Bound H d w ![0,0])(i:ℕ):
  khM f i∈d3a d w:=by
 obtain⟨U,hu,hb⟩:=rTV hf hq i
 have ht:=qse.mp hb
 rw[hu,rTz] at ht
 exact hJf fzd (by omega) (by omega) (fun i=>Fin.elim0 i) ht
theorem pxm(g:a5j)(s z:K)(f:lI2):
  aeval (point g s z) (pxe f)=aeval (jets g s z) f:=by
 rw[aeval_eq_eval,aeval_eq_eval,rTK]
theorem rTI(hw:1≤w)(hd:w≤d)(hF:Bound H d w ![0,0])
  (hp:J.IsPrime)(hn:dim J=1)(hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))≠0):
  mass (jets g s) Γ 1 J≤65611*mixed J [d3a d w]:=by
 have he:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0:=
  fun z hz=>(rTE _).mpr (hb z hz)
 have hc:=uw9 hz he
 have hq:=rTF hF hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 obtain⟨A,hA,ha⟩:=rTW hq.rT1
 choose G hG hg' using fun i=>rTW (hq.rT2 i)
 have hh':Coverage J fzd (2*d) (2*w) (fun _=>0):=
  Coverage.rTS hq.positive (hq.positive.trans hq.range) (fun i=>Fin.elim0 i)
 have hu:=hh'.akA hq.range hA (fun i _=>hG i)
 rw[←pow_one (65611:ℚ)]
 refine hu.rTM hg hh hs ?_ ?_ (rTL hg hs) hp le_rfl hn
 · intro z hz i hi
   rw[rTK,rTK,hg',ha];exact hc z hz i hi
 intro z hz
 rw[rTK,ha];exact he z hz
end
end ahk.Geo.baE
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisRulingVisible -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.baE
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
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hv:∀z∈Γ,ajR f (jets g s z)):
  mass (jets g s) Γ 1 J≤65612*mixed J [d3a d w]:=by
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
 have h₃:mass (jets g s) W 1 J≤65611*mixed J [d3a d w]:=by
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
  (hu:pderiv 2 f∉J)(hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hv:∀z∈Γ,ajR f (jets g s z))
  (he:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)=0):
  (Γ.card:ℚ)≤65612/4*mixed J [d3a d w,d3a d w]:=by
 obtain⟨L,hL⟩:=gds (n:=1) hp hu hn
 have hl:hEW [d3a d w]:=by simpa[hEW] using rTY d w
 have hc:∀I∈L,mass (jets g s) Γ 1 I≤65612*mixed I [d3a d w]:=by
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
/- IrisRulingInvisible -/
section
variable{f:lI2}{y:Fin 3→Ω}{a b:Ω}
theorem uyf(a b:Ω)(f:lI2):
  (uwl a b f).natDegree≤f.totalDegree:=by
 apply le_trans _ (degreeOf_le_totalDegree f 2)
 conv=>lhs;rw[as_sum f,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro m hm
 rw[uwl,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
 change (Polynomial.C _*(Polynomial.C a^m 0*Polynomial.C b^m 1 *
  Polynomial.X^m 2)).natDegree≤_
 rw[←map_pow,←map_pow,←map_mul]
 refine(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
 rw[Polynomial.natDegree_X_pow]
 exact degreeOf_le_iff.mp le_rfl _ hm
theorem uye(y:Fin 3→Ω)(f:lI2):
  Polynomial.aeval (y 2) (uwl (y 0) (y 1) f)=aeval y f:=by
 have hh:(Polynomial.aeval (y 2)).comp (uwl (y 0) (y 1))=aeval y:=by
  ext i
  rw[AlgHom.comp_apply,uwl,aeval_X,aeval_X]
  fin_cases i<;>simp
 exact DFunLike.congr_fun hh _
theorem ux2(hn:¬ ajR f y)(hd:f.totalDegree<bb9):
  uwl (y 0) (y 1) f=0:=by
 suffices ∀i,uwl (y 0) (y 1) (khM f i)=0 from this 0
 intro i
 have hu:∀j,aeval y (khM f j)=0:=not_exists_not.mp hn
 have hd' (j:ℕ):(khM f j).totalDegree≤f.totalDegree:=by
  induction j with
  | zero=>exact le_rfl
  | succ j ih=>
   rw[khM]
   by_cases h:pderiv 2 (khM f j)=0
   · rw[h,totalDegree_zero];exact Nat.zero_le _
   exact(kfc h).le.trans ih
 induction hi:(uwl (y 0) (y 1) (khM f i)).natDegree using Nat.strong_induction_on generalizing i with
 | ind n ih=>
  let p:=uwl (y 0) (y 1) (khM f i)
  have hp:p.natDegree=n:=hi
  by_cases he:n=0
  · have h₀:=(uye y (khM f i)).trans (hu i)
    rw[Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),Polynomial.aeval_C] at h₀
    rw[Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),show(uwl (y 0) (y 1) (khM f i)).coeff 0=0 from h₀,map_zero]
  have hh:=Polynomial.natDegree_derivative_lt (hp.trans_ne he)
  have hz:p.derivative=0:=by
   rw[show p.derivative=uwl (y 0) (y 1) (khM f (i+1)) from
    (uwn ..).symm]
   exact ih _ (by rw[khM,uwn];exact hh.trans_eq hp) _ rfl
  have hs:n<bb9:=hp.symm.trans_lt ((uyf ..).trans_lt ((hd' i).trans_lt hd))
  have hc:=Polynomial.coeff_derivative p (n-1)
  rw[hz,Polynomial.coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,show n-1+1=n by omega] at hc
  rw[←hp,Polynomial.coeff_natDegree] at hc
  exact Polynomial.leadingCoeff_eq_zero.mp
   ((mul_eq_zero.mp hc.symm).resolve_right (nmx (by omega) (hp.trans_lt hs)))
end
/- IrisRulingVertical -/
section
variable{f:lI2}{y:Fin 3→Ω}{g:a5j}{s:K}{t Γ:Finset K}
variable{J:Ideal lI2}{h:ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
def vertical(y:Fin 3→Ω):=RingHom.ker (uwl (y 0) (y 1))
theorem uyp(y:Fin 3→Ω):(vertical y).IsPrime:=RingHom.ker_isPrime _
theorem uyo(y:Fin 3→Ω):0<dim (vertical y):=by
 let q (c:Ω):Fin 3→Ω:= ![y 0,y 1,c]
 have hi:Function.Injective q:=fun _ _ h=>congrFun h 2
 have hs:Set.range q⊆zeroLocus Ω (vertical y):=by
  rintro _ ⟨c,rfl⟩ f hf
  rw[←uye]
  change Polynomial.aeval c (uwl (y 0) (y 1) f)=0
  rw[show uwl (y 0) (y 1) f=0 from hf,map_zero]
 exact Nat.pos_of_ne_zero (fun he=>(Set.infinite_range_of_injective hi).mono hs
  ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero _).mpr he))
theorem rT3{z:Fin 3→Ω}(h:vertical y=vertical z):y 0=z 0:=by
 have hh:v 0-C (y 0)∈vertical y:=by
  rw[vertical,RingHom.mem_ker,uwl,map_sub,aeval_X,aeval_C];exact sub_self _
 rw[h,vertical,RingHom.mem_ker,uwl,map_sub,aeval_X,aeval_C] at hh
 exact Polynomial.C_injective (sub_eq_zero.mp hh).symm
theorem rT4(hp:J.IsPrime)(hn:dim J=2)(he:J=Ideal.span {f})
  (hu:pderiv 2 f∉J)(hd:f.totalDegree<bb9)(hv:¬ajR f y)
  {L:List (Ideal lI2)}(hl:Divisor J (pderiv 2 f) 1 L):vertical y∈L:=by
 have hz:=ux2 hv hd
 have h₀:J≤vertical y:=by
  rw[he];exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
 have h₁:pderiv 2 f∈vertical y:=by
  rw[vertical,RingHom.mem_ker,uwn,hz,map_zero]
 have h₂:=hHz hp (lt_of_le_not_ge h₀ (fun h=>hu (h h₁))) (uyp y).ne_top
 have h₃:=uyo y
 exact hl.full _ (uyp y) h₀ h₁ (by omega)
theorem rTG(hp:J.IsPrime)(hn:dim J=2)(he:J=Ideal.span {f})
  (hu:pderiv 2 f∉J)(hd:f.totalDegree<bb9)
  (hg:Geo.Packet g s t h)(hs:Γ⊆t)(hv:∀z∈Γ, ¬ajR f (jets g s z)):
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
/- IrisRulingSingular -/
section
variable{H:Raw}{f:lI2}{g:a5j}{s:K}{t Γ:Finset K}
variable{J:Ideal lI2}{d w h:ℕ}
theorem pxx(hw:1≤w)(hd:w≤d)(hf:bb4 H=pxe f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)
  (he:J=Ideal.span {f})(hu:pderiv 2 f∉J)(hc:f.totalDegree<bb9)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (h₀:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))=0):
  (Γ.card:ℚ)≤65612/4*mixed J [d3a d w,d3a d w]+(f.totalDegree:ℚ)^2:=by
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
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
section
open baw.avW (fzd)
/- IrisRulingVolume -/
section
open scoped Classical
variable{d w:ℕ}{f:lI2}
local notation "botJ" => (⊥ : Ideal lI2)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem sjL(d w:ℕ):d3a d w=ba8 fzd Ω (4*d) (2*(2*w)) zeroS:=by
 rw[d3a,afH,show 2*(2*d)=4*d by omega]
theorem uyi(hw:1≤w)(hd:w≤d):ifa (d3a d w):=by
 rw[sjL]
 exact ifg (ifk fzd)
  (ifj fzd (fun i=>Fin.elim0 i) (by omega) (by omega))
theorem uyj(hw:1≤w)(hd:w≤d):
  mixed botJ [d3a d w,d3a d w,d3a d w]=96*(w:ℚ)^2*(2*d-w)/2:=by
 have hx:dim botJ≤3:=by simp
 have hh:=ifH botJ (rTY d w) (uyi hw hd) hx
 have hv:=(ife.box (D:=4*d) (m:=2*w) zeroS (fun i=>Fin.elim0 i)
  (by omega) (by omega)).aGe
 simp only[Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
 have he:(fun i=>col botJ ((d3a d w)^i)) =
   fun i:ℕ=>(((i*(2*w)+1)^2*(i*(4*d-2*w)+1):ℕ):ℤ):=by
  funext i
  have:=((rTY d w).pow i).2
  rw[ifo,sjL,ifi fzd Ω (m:=2*w) (by omega)]
  simp
 rw[he] at hh
 change (symbol botJ (List.replicate 3 (d3a d w)):ℚ)=_
 rw[←hv.unique hh,Int.cast_natCast]
 norm_num[Nat.cast_sub (show 2*w≤4*d by omega),Nat.factorial]
 ring
theorem sjM(hw:1≤w)(hd:w≤d)(hf:f≠0)
  (he:f∈ba8 fzd Ω d w zeroS):
  mixed (Ideal.span {f}) [d3a d w,d3a d w]≤12*(w:ℚ)^2*(2*d-w):=by
 have hx:dim botJ≤2+1:=by simp
 have hd':2*(2*w)≤4*d:=by omega
 have hs:=fyD fzd hd' zeroS hf
 rw[←sjL] at hs
 have hq:=hs.symbol (uyi hw hd) (rTY d w) (fyP fzd f) hx
 have hu:(aDf fzd f)^4≤d3a d w:=by
  rw[sjL,show 2*(2*w)=4*w by omega]
  intro u h
  exact dJ7 fzd (pow_le_pow_left' (ifv fzd he) 4 h)
 have hl:=hEW.replicate (rTY d w) 2
 have hm:=hJu hl hx ((fyP fzd f).pow 4) (rTY d w) hu
 rw[hJv hl hx (fyP fzd f) 4] at hm
 have ha:=uyj hw hd
 change mixed botJ (List.replicate 3 (d3a d w))=_ at ha
 change _≤mixed botJ (List.replicate 3 (d3a d w)) at hm
 rw[ha,mixed,hq] at hm
 change (symbol (Ideal.span {f}) (List.replicate 2 (d3a d w)):ℚ)≤_
 norm_num only[Nat.cast_ofNat] at hm
 linarith only[hm]
end
/- IrisRulingBalance -/
section
open ahk.gc6 ahk.Plane
open scoped Classical
variable{d w i j:ℕ}{f:lI2}{P:Ideal R}{x y I:ℚ}
theorem ifN(h:Index x y)(hi:gc6.jet θ x y≤I):
  12*y^2*(2*max x y-y)≤16*I^3/V^2:=by
 have hv:=hHe
 have ha:=h.ggD Dual.slope
 have hr:16*gc6.jet θ x y^3/V^2≤16*I^3/V^2:=by
  exact div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hi _) (by norm_num)) (sq_nonneg _)
 apply le_trans _ hr
 rcases le_total x y with he|he
 · rw[max_eq_right he]
   have hh:=h.pxf Dual.slope
   have hn:=mul_nonneg Dual.slope.ap.le h.pos
   have hm:=pow_le_pow_left₀ hn hh 3
   have hp:=pow_nonneg h.pos 3
   norm_num[V,θ,a] at hm ⊢
   linarith only[hm,hp]
 · rw[max_eq_left he]
   have hn:=h.pos
   have hx:=add_nonneg (div_nonneg (sub_nonneg.mpr h.cap)
    (show 0≤2-θ by norm_num[θ])) (div_nonneg (mul_nonneg (show(0:ℚ)≤8 by norm_num) hn) θ_pos.le)
   have hu:=mul_nonneg (sq_nonneg ((2*x-y)/(2-θ)-y/θ)) hx
   norm_num[V,θ,gc6.jet,c,a] at hu ⊢
   linarith only[hu]
def depth(f:lI2):=wt (fsP fzd) f
theorem pxa(f:lI2):depth f≤2*f.totalDegree:=by
 rw[←nkz f,bbh,ggV]
 apply Finset.sup_le
 intro m hm
 have hh:m 0+m 1+m 2≤wt (fsQ fzd) f:=Finset.le_sup (f:=fsQ fzd) hm
 change m 1+2*m 2≤_
 omega
theorem pxb(h:0<degreeOf 2 f):1≤depth f:=by
 rw[degreeOf_eq_sup] at h
 obtain hu|hu:=f.support.eq_empty_or_nonempty
 · simp[hu] at h
 obtain⟨m,hm,he⟩:=f.support.exists_mem_eq_sup hu (fun m=>m 2)
 rw[he] at h
 have hx:m 1+2*m 2≤depth f:=Finset.le_sup (f:=fsP fzd) hm
 omega
theorem pw9(f:lI2):Index f.totalDegree (depth f):=
 ⟨by positivity,by exact_mod_cast pxa f⟩
theorem sjB(f:lI2):f∈ba8 fzd Ω
  (max f.totalDegree (depth f)) (depth f) (fun _=>0):=by
 rw[ba9,←ggV,←show wt (fsQ slots) (pxe f)=_ from nkz f]
 exact⟨le_max_left ..,le_rfl,fun i=>Fin.elim0 i⟩
theorem pw8(f:lI2):
  owe slots (pxe f)=gc6.jet θ f.totalDegree (depth f):=by
 rw[owe,pvw,sjE,←nkz f,bbh]
 norm_num[depth,gc6.jet,θ,c,a]
 ring
theorem uxU(q:m7k P f i j)(hi:0<hDJ P):
  gc6.jet θ f.totalDegree (depth f)≤hDJ P:=by
 have hp:0< i:=by
  by_contra! hb
  rw[q.uu3,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
  exact lt_irrefl _ hi
 rw[q.uu3,pw8]
 exact le_mul_of_one_le_left ((pw9 f).ggD Dual.slope) (by exact_mod_cast hp)
theorem ss6(q:m7k P f i j)(hi:0<hDJ P)(hw:1≤depth f):
  mixed (psN P) [d3a (max f.totalDegree (depth f)) (depth f),
   d3a (max f.totalDegree (depth f)) (depth f)]≤16*hDJ P^3/V^2:=by
 rw[q.equation]
 apply(sjM hw (le_max_right ..) (by intro h;apply q.prime.ne_zero;rw[h,pxe,map_zero]) (sjB f)).trans
 rw[Nat.cast_max]
 exact ifN (pw9 f) (uxU q hi)
end
end
/- IrisRulingPair -/
section
open ahk.Height
open scoped Classical
variable{P:Ideal R}{D E:System}{d w:ℕ}{a:Fin 2→ℕ}{axis:Bool}
local notation "U" => gdh
local notation "M" => frame 2 2
def pair(P:Ideal R)(D E:System):=mixed P [D,E,S]
theorem rTm(hd:dim P=3)(hD:amg D)(hE:amg E):
  pair P D E=pair P E D:=sxL hd hD hE geD
theorem ux7(hd:dim P=3)(hD:amg D)(hE:amg E):
  0≤pair P D E:=gdM (((gdW geD).cons hE).cons hD) hd.le
theorem pair_zero(hp:Parent P axis)(Q:R):
  pair P (j4Q Ω Q) (j4Q Ω Q)=0:=by
 let π:MvPolynomial (Fin 2) Ω →ₐ[Ω] R:=aeval ![Q,MvPolynomial.X 3]
 let L i:=j4Q Ω (MvPolynomial.X i:MvPolynomial (Fin 2) Ω)
 have hL (i):amg (L i):=m6V _
 have hv (i):carry π (L i)=j4Q Ω (![Q,MvPolynomial.X 3] i):=by
  unfold carry L j4Q
  rw[Submodule.map_span]
  simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
  rw[show π (MvPolynomial.X i)=_ from aeval_X ![Q,MvPolynomial.X 3] i]
 have ht:dim (P.comap π)≤2:=by
  apply(ptc (bot_le: ⊥ ≤ P.comap π)).trans
  rw[pwB,Fintype.card_fin]
 have he:=sru hp.prime π [L 0,L 0,L 1]
  (((show hEW [L 1] by simpa[hEW] using hL 1).cons (hL 0)).cons (hL 0))
  hp.size.le (by simp;omega)
 simp only[List.map_cons,List.map_nil,hv] at he
 rw[pair,rOM]
 exact he
theorem rTo(hp:Parent P axis)(hE:amg E):
  pair P S E=0:=by
 have hh:=geJ hp.prime hp.size (geO hp.dGM) hE
 rw[geH,add_eq_right] at hh
 rw[rTm hp.size geD hE,pair]
 exact(mul_eq_zero.mp hh).resolve_left (by norm_num[bb9])
theorem rTn(hd:dim P=3)(hE:amg E):
  pair P T E=mixed P [E,S,T]:=rTt hd.le hGD hE geD
theorem uyl(d w:ℕ)(a:Fin 2→ℕ):afH slots d w a 2 =
  frame (2*d) (w*2)*S^(2*a 0)*T^(2*a 1):=by
 rw[afH,frame,S,T,rPy,rPy,←uti,←uti,mul_comm 2 w]
 congr 1
 funext i;fin_cases i
 · change 2*a 0=0+2*a 0*1+2*a 1*0
   ring
 · change 2*a 1=0+2*a 0*0+2*a 1*1
   ring
theorem ux9(hp:Parent P axis)(hE:amg E)(hw:w≤d)(a:Fin 2→ℕ):
  pair P (afH slots d w a 2) E =
  2*((d:ℚ)-w)*pair P U E+w*pair P M E+2*a 1*pair P T E:=by
 have h:=(gdW geD).cons hE
 have hd:w*2≤2*d:=by omega
 have hz:=rTo hp hE
 unfold pair at *
 rw[uyl,ptm h hp.size.le ((gdo ..).mul (geD.pow _)) (hGD.pow _),
  ptm h hp.size.le (gdo ..) (geD.pow _),hJv h hp.size.le geD,
  hJv h hp.size.le hGD,uqd h hp.size.le _ _ hd,hz,Nat.cast_sub hd]
 push_cast
 ring
theorem ux6(hd:dim P=3)(hE:amg E):
  pair P «Y» E = 59128*pair P U E+14448*pair P M E :=
 uqc ((gdW geD).cons hE) hd.le
theorem ux8(hd:dim P=3)(hE:amg E):2*pair P U E≤pair P M E:=by
 have h:=(gdW geD).cons hE
 exact(mul_le_mul_of_nonneg_left (hJu h hd.le gdi (gdo 1 1)
  (uo0.trans (ujY le_rfl (by decide)))) (by norm_num)).trans (geM h hd.le)
end
end
section
open abk.Geometry baw baw.baA Flow ahk.Dual
section
open ahk.Height
open scoped Classical
/- IrisRulingCross -/
section
variable{P:Ideal R}{D E:System}{x y d w:ℕ}{a:Fin 2→ℕ}{axis:Bool}{F:R}
variable{k l:ℚ}
theorem uyn(hp:Parent P axis)(hE:amg E)(hw:w≤d)
  (hu:(d:ℚ)≤k)(hv:(w:ℚ)≤θ*k)(a:Fin 2→ℕ):
  pair P (afH slots d w a 2) E ≤
  2*k/88024*pair P «Y» E + 2*a 1*pair P T E := by
 rw[ux9 hp hE hw,ux6 hp.size hE]
 have h₁:=mul_le_mul_of_nonneg_right hu (ux7 hp.size gdi hE)
 have h₂:=mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (ux8 hp.size hE))
 unfold θ at h₂
 linarith only[h₁,h₂]
theorem uym(hp:Parent P axis)(hw:w≤d)
  (hu:(d:ℚ)≤k)(hv:(w:ℚ)≤θ*k)
  (hy:y≤x)(h₁:(x:ℚ)≤l)(h₂:(y:ℚ)≤θ*l)(a:Fin 2→ℕ):
  mixed P [afH slots d w a 2,S,afH slots x y ![1,1] 2] ≤
   4*k*l*hDJ P+4*(k+a 1*l)*a7k P:=by
 have hD:amg (afH slots d w a 2):=fyC ..
 have hE:amg (afH slots x y ![1,1] 2):=fyC ..
 rw[sxL hp.size hD geD hE,rTt hp.size.le geD hD hE]
 have hk:=(Nat.cast_nonneg _).trans hu
 apply(uyn hp hE hw hu hv a).trans
 rw[rTm hp.size hDM hE,rTm hp.size hGD hE]
 have hA:=uyn hp hDM hy h₁ h₂ ![1,1]
 have hB:=uyn hp hGD hy h₁ h₂ ![1,1]
 rw[rTn hp.size hDM] at hA
 rw[rTm hp.size hDM hGD,rTn hp.size hDM,
  show pair P T T=0 by rw[ps9];exact pair_zero hp _] at hB
 apply(add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
  (mul_le_mul_of_nonneg_left hB (by positivity))).trans
 simp only[pair,hDJ,a7k,Matrix.cons_val_one,Matrix.cons_val_zero,Nat.cast_one]
 exact le_of_eq (by ring)
end
/- IrisRulingShape -/
section
variable{P:Ideal R}{D E:System}{d w:ℕ}{a:Fin 2→ℕ}{axis:Bool}{F:R}
local notation "U" => gdh
local notation "M" => frame 2 2
def uxS(P:Ideal R):=pair P M U
def uxT(P:Ideal R):=pair P M M/2-uxS P
theorem ssy(hd:dim P=3):0≤uxS P:=
 ux7 hd (gdo ..) gdi
theorem ssz(hd:dim P=3):0≤uxT P:=by
 have h:=ux8 hd (gdo 2 2)
 rw[rTm hd gdi (gdo ..)] at h
 unfold uxT uxS
 linarith only[h]
theorem ssx(hp:Parent P axis)(hv:dim (ggH P)=3)
  (q:baC P F d):2*(bbg F:ℚ)≤uxS P:=by
 have h:=geM ((gdW geD).cons gdi) hp.size.le
 rw[sxL hp.size (gdo 1 1) gdi geD,
  (rTq hp.prime hp.size hv).1,q.first] at h
 exact(mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
  (show(1:ℚ)≤d by exact_mod_cast q.pos)) (by norm_num)).trans h
theorem ssw(hp:Parent P axis):
  hDJ P=gc6.c θ*uxT P+Plane.a θ*uxS P:=by
 change pair P «Y» «Y» / 88024^2 = _
 rw[ux6 hp.size hDM,rTm hp.size gdi hDM,
  rTm hp.size (gdo 2 2) hDM,ux6 hp.size gdi,
  ux6 hp.size (gdo 2 2),rTm hp.size gdi (gdo 2 2),
  show pair P U U=0 from pair_zero hp _]
 unfold uxT uxS
 norm_num[gc6.c,Plane.a,θ]
 ring
theorem svS(hp:Parent P axis)(hw:w≤d)(a:Fin 2→ℕ):
  mixed P [S,afH slots d w a 2,afH slots d w a 2]/4 =
  (w:ℚ)^2/2*uxT P+((d:ℚ)*w-(w:ℚ)^2/2)*uxS P +
  2*a 1*(w*geE P+((d:ℚ)-w)*geF P):=by
 have hD:amg (afH slots d w a 2):=fyC ..
 rw[rTt hp.size.le geD hD hD]
 change pair P _ _/4=_
 rw[ux9 hp hD hw,rTm hp.size gdi hD,
  rTm hp.size (gdo 2 2) hD,rTm hp.size hGD hD,
  ux9 hp gdi hw,ux9 hp (gdo 2 2) hw,ux9 hp hGD hw,
  rTm hp.size gdi (gdo 2 2),rTm hp.size gdi hGD,
  rTm hp.size (gdo 2 2) hGD,
  show pair P U U=0 from pair_zero hp _,
  show pair P T T=0 by rw[ps9];exact pair_zero hp _,
  rTn hp.size gdi,rTn hp.size (gdo 2 2)]
 unfold geE geF uxT uxS
 ring
end
end
section
open ahk.Height ahk.Plane
open scoped Classical
/- IrisRulingDiagonal -/
section
variable{P:Ideal R}{d:ℕ}{axis:Bool}{F:R}{x y b m n g x₁ y₁:ℚ}
theorem uxV(hy:0≤y)(hx:y≤x)(hm:x≤ m)(hn:y≤n)
  (ho:n≤ m)(hb:2*b≤x₁)(hX:0≤x₁)(hY:0≤y₁):
  y^2/2*y₁+(x*y-y^2/2)*x₁+2*b*(y*m+(x-y)*n)≤n^2/2*y₁+3*(m*n-n^2/2)*x₁:=by
 have hp:=hy.trans hn
 have h₁:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hn 2) hY
 have he:x*y-y^2/2≤ m*n-n^2/2:=by
  linarith only[mul_le_mul_of_nonneg_right hm hy,
   mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho),sq_nonneg (n-y)]
 have hu:y*m+(x-y)*n≤2*m*n-n^2:=by
  linarith only[mul_le_mul_of_nonneg_right hm hp,
   mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho)]
 have h₂:=mul_le_mul hb hu (add_nonneg (mul_nonneg hy (hp.trans ho))
  (mul_nonneg (sub_nonneg.mpr hx) hp)) hX
 linarith only[h₁,h₂,mul_le_mul_of_nonneg_right he hX]
theorem uxW(hn:0≤n)(ho:n≤ m)(hg:fee θ m n=g)
  (hX:0≤x₁)(hY:0≤y₁):
  n^2/2*y₁+3*(m*n-n^2/2)*x₁ ≤
   3/4*(gc6.c θ*y₁+a θ*x₁)*(g/a θ)^2:=by
 have hs:=rP9 θ m n
 rw[hg,Plane.area] at hs
 have hl:=Dual.slope.gdq ho
 rw[hg] at hl
 have hn':n^2/2≤3/4*gc6.c θ*(g/a θ)^2:=by
  have hh:=pow_le_pow_left₀ hn hl 2
  norm_num[gc6.c,θ,a]
  linarith only[hh,sq_nonneg g]
 have hm:3*(m*n-n^2/2)≤3/4*a θ*(g/a θ)^2:=by
  norm_num[a,θ] at hs ⊢
  linarith only[hs]
 linarith only[mul_le_mul_of_nonneg_right hn' hY,mul_le_mul_of_nonneg_right hm hX]
theorem diagonal(hp:Parent P axis)(hv:dim (ggH P)=3)
  (q:baC P F d):
  mixed P [S,afH slots (bbh F) (bbi F) (lLg F) 2,
   afH slots (bbh F) (bbi F) (lLg F) 2]/4 ≤
   3/4*hDJ P*(a7k P/a θ)^2:=by
 rw[svS hp q.xy,ssw hp]
 have hx:=ssy hp.size
 have hy:=ssz hp.size
 have hn:=ggs q
 have ho:=ggu hp.size
 apply(uxV (Nat.cast_nonneg _) (Nat.cast_le.mpr q.xy)
  (ggw hp.size q) hn ho (ssx hp hv q) hx hy).trans
 exact uxW ((Nat.cast_nonneg _).trans hn) ho (ggy hp.size) hx hy
end
/- IrisRulingLimits -/
section
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:lI2}{axis:Bool}
def extent(f:lI2):=max f.totalDegree (depth f)
theorem uyk(q:m7k P f i j)(hi:0<hDJ P):
  ((2*extent f:ℕ):ℚ)≤2*hDJ P/gc6.c θ ∧
  ((2*depth f:ℕ):ℚ)≤θ*(2*hDJ P/gc6.c θ):=by
 have hs:=m7t q hi
 have hw:=((pw9 f).pxf Dual.slope).trans (uxU q hi)
 unfold extent
 rw[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
 have hc:(depth f:ℚ)≤hDJ P/gc6.c θ:=by
  norm_num[θ,a,gc6.c] at hw ⊢
  linarith only[hw,hi]
 have hn:=max_le hs hc
 refine⟨by rw[mul_div_assoc];exact mul_le_mul_of_nonneg_left hn (by norm_num),?_⟩
 norm_num[θ,a,gc6.c] at hw ⊢
 linarith only[hw,hi]
theorem sv3(hd:dim P=3)(p:baC P F d):
  (bbh F:ℚ)≤a7k P/θ∧(bbi F:ℚ)≤θ*(a7k P/θ):=by
 have h:=p.hJt hd
 have hu:=Dual.slope.gdq (Nat.cast_le.mpr p.xy:(bbi F:ℚ)≤bbh F)
 rw[mul_div_cancel₀ _ θ_pos.ne']
 refine⟨(le_div_iff₀ θ_pos).mpr ?_,hu.trans h⟩
 unfold Plane.fee at h
 linarith only[h,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (bbi F))]
theorem sv2(hp:Parent P axis)(hv:dim (ggH P)=3)
  (p:baC P F d):2*a θ*bbg F≤hDJ P:=by
 have hl:=le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (bbg F))
  (show(1:ℚ)≤d by exact_mod_cast p.pos)
 apply(mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) Dual.slope.ap.le)).trans
 rw[show 2*a θ=2*θ-θ^2 by unfold a;ring]
 exact p.aRU hp.prime hp.size hv
theorem swG(hp:Parent P axis)(hv:dim (ggH P)=3)
  (p:baC P F d)(q:m7k P f i j)(hi:0<hDJ P):
  mixed P [afH slots (bbh F) (bbi F) (lLg F) 2,S,
   afH slots (2*extent f) (2*depth f) ![1,1] 2] ≤
   8*a7k P*hDJ P^2*(1/(θ*gc6.c θ)+1/(2*a θ*gc6.c θ))+
   4*a7k P^2/θ:=by
 obtain⟨h₁,h₂⟩:=sv3 hp.size p
 obtain⟨h₃,h₄⟩:=uyk q hi
 have h₅:2*depth f≤2*extent f:=Nat.mul_le_mul_left _ (le_max_right ..)
 apply(uym hp p.xy h₁ h₂ h₅ h₃ h₄ (lLg F)).trans
 have hb:=sv2 hp hv p
 have hg:0≤a7k P:=((Nat.cast_nonneg _).trans
  (Dual.slope.gdq (Nat.cast_le.mpr p.xy))).trans (p.hJt hp.size)
 have hh:=mul_le_mul_of_nonneg_right hb (mul_nonneg hi.le hg)
 rw[show lLg F 1=bbg F from rfl]
 norm_num[a,gc6.c,θ] at hh ⊢
 linarith only[hh]
end
end
/- IrisRulingBill -/
section
open ahk.Height ahk.Plane ahk.gc6
open scoped Classical
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:lI2}{axis:Bool}
variable{g u:ℚ}
def uxZ(g u:ℚ):=
 inflate*(681/1000*(89/10)*aae.p*u*(g/a θ)^2 +
  400520*(u^3/V^2+u^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
theorem comparison(_hg:0≤g)(hu:1/2≤u):
  65611^2*(4*(3/4*u*(g/a θ)^2)) +
  65611/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
  65612/4*(16*u^3/V^2)≤uxZ g u:=by
 have hi:=(show(0:ℚ)≤1/2 by norm_num).trans hu
 have h₁:=mul_le_mul_of_nonneg_right hu (sq_nonneg g)
 have h₂:=mul_nonneg hi (sq_nonneg (u-g))
 have h₃:=mul_nonneg hi (sq_nonneg g)
 have h₄:=pow_nonneg hi 3
 norm_num[uxZ,inflate,aae.p,a,c,V,θ]
 linarith only[h₁,h₂,h₃,h₄,sq_nonneg g]
theorem ux1(hp:Parent P axis)(hv:dim (ggH P)=3)
  (p:baC P F d)(q:m7k P f i j)(hb:1≤bbg F)(hw:1≤depth f):
  Core P (2*extent f) (2*depth f) (bbh F) (bbi F) (lLg F) +
   65612/4*mixed (psN P) [d3a (extent f) (depth f),d3a (extent f) (depth f)] ≤
   uxZ (a7k P) (hDJ P):=by
 have h₀:=sv2 hp hv p
 have hu:1/2≤hDJ P:=by
  have hl:(1:ℚ)≤bbg F:=by exact_mod_cast hb
  norm_num[a,θ] at h₀
  linarith only[hl,h₀]
 have hi:0<hDJ P:=lt_of_lt_of_le (by norm_num) hu
 have hg:0≤a7k P:=((Nat.cast_nonneg _).trans
  (Dual.slope.gdq (Nat.cast_le.mpr p.xy))).trans (p.hJt hp.size)
 have hD:=diagonal hp hv p
 have hC:=swG hp hv p q hi
 have hS:=ss6 q hi hw
 unfold Core extent
 unfold extent at hC
 exact(add_le_add (add_le_add (mul_le_mul_of_nonneg_left
  ((div_le_iff₀' (show(0:ℚ)<4 by norm_num)).mp hD) (by norm_num))
  (mul_le_mul_of_nonneg_left hC (by norm_num)))
  (mul_le_mul_of_nonneg_left hS (by norm_num))).trans (comparison hg hu)
end
end
/- IrisRulingDescent -/
section
open abk.Geometry MvPolynomial Flow ahk.Dual
open scoped Classical
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:lI2}{H A:Raw}
theorem uyh(q:m7k P f i j){u:Ω}(hu:u≠0):
  m7k P (C u*f) i j:=by
 refine⟨?_,?_,q.first,q.second⟩
 · rw[map_mul,pxe,rename_C]
   exact(associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime q.prime
 rw[q.equation,Ideal.span_singleton_eq_span_singleton]
 exact associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)
theorem suk(hp:Parent P false)(p:Graph P H):
  ∃f i j A,m7k P f i j∧bb4 A=pxe f:=by
 obtain⟨f,i,j,q⟩:=m7s hp
 obtain⟨A,l⟩:=h5o q.prime.ne_zero
 have hm:=p.contract q.mem l
 have hs (i:Fin 5) (h:degreeOf i (pxe f)=0):
   degreeOf i (bb4 A)=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  exact fun m h'=>degreeOf_le_iff.mp h.le m (l.small h')
 have hh:=(q.test hp ⟨hs _ (nkx f).1,hs _ (nkx f).2⟩).mp hm
 obtain⟨u,hu,he⟩:=l.dS9 hh
 exact⟨_,_,_,A,uyh q hu,by rw[map_mul,pxe,rename_C];exact he⟩
theorem pxA(he:bb4 A=pxe f):Bound A (extent f) (depth f) ![0,0]:=by
 rw[qse,he,rTz]
 exact sjB f
theorem sxk(q:m7k P f i j)(hi:0<hDJ P)(hl:hDJ P≤19000):
  f.totalDegree<bb9:=by
 have hh:=m7t q hi
 apply Nat.cast_lt (α:=ℚ) |>.mp
 exact hh.trans_lt ((div_le_div_of_nonneg_right hl (gc6.hGw Dual.slope).le).trans_lt
  (by norm_num[θ,gc6.c,bb9]))
theorem sxn(q:m7k P f i j)(he:bb4 A=pxe f)
  (hw:1≤depth f)(hu:pderiv 2 f∉psN P):
  srI A P (2*extent f) (2*depth f):=by
 have hx:=rTF (pxA he) hw (show depth f≤extent f from le_max_right ..)
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hx
 refine⟨hx,by rw[he];exact q.mem,?_⟩
 rw[show bb4 (pderiv 2 A)=pderiv 2 (bb4 A) by rw[bb4,pderiv_map],
  he,show pderiv 2 (pxe f)=pxe (pderiv 2 f) from pderiv_rename nsx 2 f]
 exact hu
end
/- IrisRulingCount -/
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:a5j}{s:K}
variable{d w j h:ℕ}{H:Raw}{c:Phase}
theorem aCm(hp:Parent P false)(hd:dim (ggH P)=3)
  (q:baC P F j)(hy:1≤bbi F)(hb:1≤bbg F)
  (p:Graph P H)(l:Lift F H)(hi:0<hDJ P)(hl:hDJ P≤19000)
  (hg:Geo.Packet g s t h)(ht:ujQ c h)
  (hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤uxZ (a7k P) (hDJ P) +
   (Flow.urP (a7k P)+(hDJ P/gc6.c θ)^2):=by
 obtain⟨f,i,k,A,r,he⟩:=suk hp p
 have hx:=m7u r q hb
 have hw:=pxb hx
 have hc:=sxk r hi hl
 have hu:=(sxl r hx hc).1
 have ha:=sxn r he hw hu
 let test z:=aeval (point g s z) (pderiv 2 (bb4 A))=0
 let U:=Γ.filter test
 let V:=Γ.filter (fun z=> ¬test z)
 have hU:U⊆Γ:=filter_subset _ _
 have hV:V⊆Γ:=filter_subset _ _
 have hn:∀z∈U,jets g s z∈zeroLocus Ω (psN P):=by
  intro z h m hm
  rw[←pxm]
  exact hz z (hU h) _ hm
 have h₁:=pxx (J:=psN P) hw (show depth f≤extent f from le_max_right ..) he (pxA he)
  (hp.prime.comap pxe) (show dim (psN P)=2 from hp.jets)
  r.equation hu hc hg ht.high (hU.trans hs) hn (fun _ h=>(mem_filter.mp h).2)
 have h₂:=uxF hp hd q hy hb p l ha hg ht (hV.trans hs)
  (fun _ h=>hz _ (hV h)) (fun _ h=>(mem_filter.mp h).2)
 have h₃:=ux1 hp hd q r hb hw
 have h₄:=pow_le_pow_left₀ (Nat.cast_nonneg _) (m7t r hi) 2
 have h₅:=pow_le_pow_left₀ (Nat.cast_nonneg _) (sv3 hp.size q).1 2
 have h₆:(Γ.card:ℚ)=U.card+(V.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not test).symm
 rw[Flow.urP]
 linarith only[h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (bbh F:ℚ)]
end
end ahk.Geo.baE
/- IrisRulingHigh -/
section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
structure bay(P:Ideal R) (F:R) (H:Raw):Prop where
 lift:Lift F H
 graph:Graph P H
 dS9:F∣bb4 H
theorem baC.branch(p:baC P F d)(hp:P.IsPrime)(hl:bbi F<bb9):
  ggn P F∨ ∃H,bay P F H:=by
 by_cases hy:0<bbi F
 · obtain⟨H,l⟩:=h5o p.prime.ne_zero
   have hb:=l.fits p.free
   by_cases hd:F∣bb4 H
   · obtain⟨hw,hn⟩:=l.regular hy hl p.free hd
     by_cases hz:bb4 (move H)∈P
     · exact .inr ⟨H,l,uxz hp p l hy hl hd hz,hd⟩
     exact .inl (fun _=>⟨_,_,_,
      ⟨hb.polar p.xy hy,fun _ hm=>hn ((p.test _ hw).mp hm),H,l,.inr rfl⟩,hz⟩)
   have hw:=(bca 2 H).trans hb.free
   exact .inl (fun _=>⟨_,_,_,
    ⟨hb.direct p.xy hy,fun hm=>(hd ((p.test _ hw).mp hm)).elim,H,l,.inl rfl⟩,
    fun hm=>hd ((p.test _ hw).mp hm)⟩)
 exact .inl fun h=>(hy h).elim
theorem Host.ux0(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)
  (hv:dim (ggH P)=3)(p:baC P F d)(hb:1≤bbg F)
  (hy:1≤bbi F)(hf:igA .full P)(u:bay P F H):
  uw1 c A₀ P z:=by
 have h₁:=baE.aCm q.parent hv p hy hb u.graph u.lift (q.mhM hv p hb)
  q.uw5.1 q.aqR q.oaM q.sample q.aaR
 have hi:hDJ P=z.I:=q.uxb
 rw[q.uxa,hi] at h₁
 have hh:kYe z:=by
  change z.N*aae.scale≤uxZ z.G z.I
  linarith only[hd,h₁,d00 q.j4m]
 have hu:=q.uxo .full
 have hm:=q.uxe p (hy.trans p.xy)
 have hp:0<z.G:=lt_of_lt_of_le (by norm_num[val,unit,Certificate.rat]) hm
 refine⟨.full,hf,.linked hu.j4m hm (hu.alloc.ur1 hu.frame hu.j4m hp rfl hh ?_)⟩
 intro i hi ht
 obtain⟨J,Γ',b,he⟩:=hu.uxf hv i hi ht
 rw[he]
 exact b.invariant p ((u.lift.fits p.free).polar p.xy hy) u.graph.law u.graph.akE
theorem Host.uxR(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)
  (hv:dim (ggH P)=3)(p:baC P F d)(hb:1≤bbg F)
  (hw:2≤bbi F∨(1≤bbi F∧6≤bbh F)∨11≤bbh F):
  uw1 c A₀ P z:=by
 by_cases hy:0<bbi F
 · rcases p.branch q.parent.prime ((p.xy.trans (q.uw7 p)).trans_lt (by decide)) with h|⟨H,u⟩
   · exact q.uw4 hd hv p hb hw h
   exact q.ux0 hd hv p hb hy (p.full hw) u
 exact q.uw4 hd hv p hb hw (fun h=>(hy h).elim)
end ahk.Geo
end
namespace ahk.Geo.Pin
/- IrisPinAggregate -/
section
open abk.Geometry MvPolynomial Flow baE Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{L:List (Ideal R)}{l r:List System}{D:System}{k M:ℚ}
theorem ux5(L:List (Ideal R))(l r:List System)(k:ℚ):
  (L.map (fun J=>k*mixed J l+mixed J r)).sum =
  k*(L.map (fun J=>mixed J l)).sum+(L.map (fun J=>mixed J r)).sum:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
  rw[List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
  ring
theorem sw8(hp:P.IsPrime)(hd:dim P=i+1)(hF:F∉P)(hL:Divisor P F i L)
  (hD:amg D)(hf:F∈D)(hl:hEW l)(hl':l.length=i)
  (hr:hEW r)(hr':r.length=i)(hk:0≤k)(hM:mixed P (D::l)≤M)
  (hz:∀z∈Γ,x z∈zeroLocus Ω P)(he:∀z∈Γ,aeval (x z) F=0)
  (hh:∀J∈L,J.IsPrime→dim J=i→mixed J l≤M →
   ∀Λ:Finset K,Λ⊆Γ→(∀z∈Λ,x z∈zeroLocus Ω J) →
   (Λ.card:ℚ)≤k*mixed J l+mixed J r):
  (Γ.card:ℚ)≤k*mixed P (D::l)+mixed P (D::r):=by
 have h₁:=hL.ptj _ _ hl hl' hD hf
 have h₂:=hL.ptj _ _ hr hr' hD hf
 let part:=fun J:Ideal R=>Γ.filter fun z=>x z∈zeroLocus Ω J
 have hc (z) (h:z∈Γ):∃J∈L,z∈part J:=by
  let e:=MvPolynomial.aeval (R:=Ω) (x z)
  obtain⟨J,hJ,hu⟩:=stg hL hp hd hF (RingHom.ker_isPrime e)
   (fun _ h'=>hz _ h _ h') (he _ h)
  exact⟨J,hJ,mem_filter.mpr ⟨h,fun _ h'=>hu h'⟩⟩
 have hu:=su5 (agx:=fun J=>k*mixed J l+mixed J r) hc
  (by norm_num:(0:ℚ)≤1) (by
  intro J hj
  obtain⟨hp',_,_,hd'⟩:=hL.has J hj
  have hm:mixed J l≤M:=(qq3 (f:=fun J=>mixed J l) hj (by
   intro W hw
   exact gdM hl ((hL.has W hw).2.2.2.trans hl'.symm).le)).trans (h₁.trans hM)
  rw[one_mul]
  exact hh J hj hp' hd' hm (part J) (filter_subset ..) (fun _ h=>(mem_filter.mp h).2))
 rw[one_mul,ux5] at hu
 exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hk) h₂)
end
section
open abk.Geometry MvPolynomial Flow baE
section
open scoped Classical
/- IrisPinKernel -/
section
variable{σ:Raw →+* Ω}{Q:Raw}
def aCl(a:Fin 5→dVZ):Raw →ₐ[dVZ] Polynomial dVZ:=
 aeval (fun i=>if i=4 then Polynomial.X else Polynomial.C (a i))
def uyd:Polynomial dVZ →ₐ[dVZ] Raw:=
 Polynomial.aeval (MvPolynomial.X 4)
def mWl(a:Fin 5→dVZ):Raw →ₐ[dVZ] Raw:=uyd.comp (aCl a)
def Leibniz(D:Raw→Raw):Prop:=
 (∀f g,D (f+g)=D f+D g)∧(∀f g,D (f*g)=D f*g+f*D g)
theorem uyg(a:Fin 5→dVZ)(D E:Raw→Raw)
  (hd:Leibniz D)(he:Leibniz E)
  (hπ:∀f,σ (mWl a f)=σ f)
  (hD:∀f,σ (D (mWl a f))=σ (D f))
  (hE:∀f,σ (E (mWl a f))=σ (E f))
  (h:σ Q=0)(h₁:σ (D Q)=0)(h₂:σ (E Q)≠0):
  ∀f,σ f=0→σ (D f)=0:=by
 let I:=RingHom.ker (σ.comp uyd.toRingHom)
 let G:=Submodule.IsPrincipal.generator I
 have hi:Ideal.span {G}=I:=Ideal.span_singleton_generator I
 have hg:σ (uyd G)=0:=show G∈I by rw[←hi];exact Ideal.mem_span_singleton_self _
 have hm (f:Raw) (hf:σ f=0):∃k,mWl a f=uyd G*k:=by
  have hu:aCl a f∈I:=(hπ f).trans hf
  rw[←hi,Ideal.mem_span_singleton] at hu
  obtain⟨z,hz⟩:=hu
  exact⟨uyd z,by rw[mWl,AlgHom.comp_apply,hz,map_mul]⟩
 obtain⟨k,hk⟩:=hm Q h
 rw[←hD Q,hk,hd.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₁
 rw[←hE Q,hk,he.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₂
 have hc:=(mul_eq_zero.mp h₁).resolve_right (right_ne_zero_of_mul h₂)
 intro f hf
 obtain⟨v,hv⟩:=hm f hf
 rw[←hD f,hv,hd.2,map_add,map_mul,map_mul,hg,hc,zero_mul,zero_mul,add_zero]
theorem uya(a:Fin 5→dVZ)(b:dVZ):mWl a (C b)=C b:=
 (mWl a).commutes b
theorem uyc(a:Fin 5→dVZ)(i:Fin 5):
  mWl a (MvPolynomial.X i)=if i=4 then MvPolynomial.X i else C (a i):=by
 rw[mWl,AlgHom.comp_apply,aCl,aeval_X]
 split_ifs with h
 · rw[uyd,Polynomial.aeval_X,h]
 exact uyd.commutes _
theorem uyb(a:Fin 5→dVZ){D:Raw→Raw}
  (hd:Leibniz D)
  (h₀:∀i,i≠4→σ (C (a i))=σ (MvPolynomial.X i))
  (h₁:∀i,i≠4→σ (D (C (a i)))=σ (D (MvPolynomial.X i))):
  ∀f,σ (mWl a f)=σ f∧σ (D (mWl a f))=σ (D f):=by
 have ht (i:Fin 5):σ (mWl a (MvPolynomial.X i))=σ (MvPolynomial.X i) ∧
   σ (D (mWl a (MvPolynomial.X i)))=σ (D (MvPolynomial.X i)):=by
  rw[uyc]
  split_ifs with h
  · exact⟨rfl,rfl⟩
  exact⟨h₀ i h,h₁ i h⟩
 intro f
 induction f using MvPolynomial.induction_on with
 | C b=>rw[uya];exact⟨rfl,rfl⟩
 | add f g hf hg=>simp only[map_add,hd.1,hf.1,hg.1,hf.2,hg.2,and_self]
 | mul_X f i hf=>simp only[map_mul,hd.2,map_add,hf.1,hf.2,(ht i).1,(ht i).2,and_self]
end
/- IrisPinDerivative -/
section
variable{x:Fin 5→Ω}{a:Fin 5→dVZ}{H:Raw}
local notation "ι" => algebraMap dVZ Ω
local notation "v" => MvPolynomial.X
def read(x:Fin 5→Ω):Raw →+* Ω:=(eval x).comp bb4
def diff(a:Fin 5→dVZ)(f:Raw):Raw:=
 move f+C (dX (a 2))*pderiv 2 f
theorem shQ(x:Fin 5→Ω)(b:dVZ):read x (C b)=ι b:=by
 rw[read,RingHom.comp_apply,bb4,map_C,eval_C]
theorem shT(x:Fin 5→Ω)(i:Fin 5):read x (v i)=x i:=by
 rw[read,RingHom.comp_apply,bb4,map_X,eval_X]
theorem uxX(a:Fin 5→dVZ)(b:dVZ):diff a (C b)=C (dX b):=by
 simp only[diff,move,aaE,Flow.slope,mDr,pderiv_C,mul_zero,add_zero]
theorem uxY(a:Fin 5→dVZ):Leibniz (diff a):=by
 constructor
 · intro f g
   simp only[diff,move,aaE,Flow.slope,mDt,map_add]
   ring
 intro f g
 simp only[diff,uqR,Derivation.leibniz,smul_eq_mul]
 ring
theorem ux3:Leibniz (pderiv 4:Raw→Raw):=by
 refine⟨fun _ _=>map_add ..,?_⟩
 intro f g
 simp only[Derivation.leibniz,smul_eq_mul]
 ring
structure Input(x:Fin 5→Ω) (a:Fin 5→dVZ):Prop where
 lift:∀i,i≠4→ι (a i)=x i
 zero:dX (a 0)=a 1
 one:dX (a 1)=2*a 2
 three:dX (a 3)=0
theorem Input.compatible(u:Input x a)(i:Fin 5)(h:i≠4):
  read x (diff a (C (a i)))=read x (diff a (v i)):=by
 rw[uxX,shQ]
 have h₁:=u.lift 1 (by decide)
 have h₂:=u.lift 2 (by decide)
 fin_cases i<;>norm_num[diff,move,Flow.slope,aaE,mDs,pderiv_X,
  u.zero,u.one,u.three,shQ,shT,h₁,h₂] at *
 rw[map_ofNat,map_ofNat,mul_comm]
theorem Input.aAn(u:Input x a)(hw:degreeOf 2 H=0)
  (hf:read x H=0)(hm:read x (move H)=0)(hl:read x (pderiv 4 H)≠0):
  ∀f,read x f=0→ read x ((sr3 H).aNz f)=0:=by
 have hc (i:Fin 5) (h:i≠4):read x (C (a i))=read x (v i):=by
  rw[shQ,shT,u.lift i h]
 have h₀:=uyb a (uxY a) hc u.compatible
 have h₁:=uyb a ux3 hc (by
  intro i hi
  rw[pderiv_C,pderiv_X_of_ne hi])
 have hh:read x (diff a H)=0:=by
  have ht:pderiv 2 H=0:=pderiv_eq_zero_of_notMem_vars
   (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hw)
  rw[diff,ht,mul_zero,add_zero,hm]
 have hs:=uyg a _ _ (uxY a) ux3
  (fun f=>(h₀ f).1) (fun f=>(h₀ f).2) (fun f=>(h₁ f).2) hf hh hl
 have he:=hs _ hm
 rw[diff,qsd hw,map_add,map_mul] at he
 intro f h
 have hj:=hs f h
 rw[diff,map_add,map_mul] at hj
 simp only[bbU.aNz,sr3,map_sub,map_mul]
 linear_combination read x (Flow.slope H)*hj-read x (pderiv 2 f)*he
end
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical
variable{x:Fin 5→Ω}{a:Fin 5→dVZ}{H:Raw}{M:bbU}
variable{y:Polynomial L}{i:ℕ}{g:a5j}{s z:K}
local notation "ι" => algebraMap (Polynomial L) dVZ
local notation "j" => algebraMap dVZ Ω
/- IrisPinMotor -/
section
theorem sxV(M:bbU)(u:dVZ):M.aNz (C u)=M.B*C (dX u):=by
 simp only[bbU.aNz,move,aaE,Flow.slope,mDr,pderiv_C,mul_zero,add_zero,sub_zero]
theorem sample(hx:x 0=j (ι y))(hr:M.Regular)
  (hs:∀f,read x f=0→ read x (M.aNz f)=0)(hi:i≤136504):
  read x (M.num i)=read x M.B^i*j (ι (Polynomial.hasseDeriv i y)):=by
 induction i with
 | zero=>rw[bbU.num,shT,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  have hv:=ih (by omega)
  have he:=hs (M.num i-M.B^i*C (ι (Polynomial.hasseDeriv i y)))
   (by rw[map_sub,map_mul,map_pow,shQ,hv,sub_self])
  rw[M.sxY,M.sxW,M.sxX,show M.aNz M.B=_ from hr,
   sxV,bbU.rRq,map_sub,sub_eq_zero] at he
  rw[bbU.num,map_mul,shQ,map_sub,he]
  simp only[map_mul,map_add,map_pow,shQ,hv]
  have hv':j (↑(i+1:ℕ):dVZ)≠0:=fun h=>bbU.succ_ne hi ((j).injective (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hv'
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ (bbU.succ_ne hi),map_one,one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ,map_add,map_one,map_natCast]
   ring
end
/- IrisPinSample -/
section
def origin(g:a5j)(z:K)(u:dVZ):Fin 5→dVZ:=
 ![ι (a7X (g z)),ι (a7X (g z)).derivative,ι (Polynomial.hasseDeriv 2 (a7X (g z))),u,0]
def afd(g:a5j)(_s z:K)(u:dVZ)(b:Ω):=
 ![j (origin g z u 0),j (origin g z u 1),j (origin g z u 2),j u,b]
theorem suY{u:dVZ}(hu:dX u=0)(g:a5j)(s z:K)(b:Ω):
  Input (afd g s z u b) (origin g z u):=by
 refine⟨?_,mCs (a7X (g z)),?_,hu⟩
 · intro i hi
   fin_cases i<;>first | contradiction | rfl
 change dX (ι (a7X (g z)).derivative) =
  2*ι (Polynomial.hasseDeriv 2 (a7X (g z)))
 rw[mCs,←mDB,map_mul,map_ofNat]
theorem ux4{u:dVZ}{b:Ω}{P:Ideal R}
  (p:Graph P H)(hu:dX u=0)
  (hz:afd g s z u b∈zeroLocus Ω P)
  (ht:read (afd g s z u b) (pderiv 4 H)≠0)(hi:i≤136504):
  eval (afd g s z u b) (bb4 ((sr3 H).num i)) =
   eval (afd g s z u b) (bb4 (sr3 H).B)^i *
   embed (Polynomial.hasseDeriv i (g z)):=by
 have hh (A:Raw) (h:bb4 A∈P):read (afd g s z u b) A=0:=
  by rw[read,RingHom.comp_apply,←aeval_eq_eval];exact hz _ h
 have hs:=(suY hu g s z b).aAn p.free (hh _ p.main) (hh _ p.law) ht
 have hr:=sample (x:=afd g s z u b) (y:=a7X (g z)) rfl (sr4 p.free) hs hi
 rw[a7X,Polynomial.hasseDeriv_map] at hr
 exact hr
end
end
end
end ahk.Geo.Pin
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisPinLift -/
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Pin
section
open abk.Geometry MvPolynomial Flow baE Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{g:a5j}{s:K}{c:Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) dVZ
local notation "j" => algebraMap dVZ Ω
theorem uyt(p:ℕ)[CharP dVZ p][ExpChar dVZ p](bad:Finset Ω):
  ∃u:dVZ,dX u=0∧j u∉bad:=by
 let:Infinite dVZ:=Infinite.of_injective (algebraMap (Polynomial L) dVZ)
  (IsFractionRing.injective _ _)
 let f:dVZ→Ω:=fun b=>j (b^p)
 have hi:Function.Injective f:=(j).injective.comp (frobenius_inj dVZ p)
 obtain⟨b,hb⟩:=Infinite.exists_notMem_finset (bad.preimage f hi.injOn)
 exact⟨b^p,by rw[mCC,CharP.cast_eq_zero dVZ p,zero_mul,zero_mul],
  fun h=>hb (mem_preimage.mpr h)⟩
theorem constants(bad:Finset Ω):
  ∃u:dVZ,dX u=0∧j u∉bad:=uyt bb9 bad
private theorem uyz(g:a5j)(s z:K)(u:dVZ)(b:Ω)(n:ℕ):
  let y:Fin 5→Ω:=fun i=>j (coords (a7X (g z)) (algebraMap K L (z-s)) n i)
  afd g s z u b= ![y 0,y 1,y 2,j u,b]:=rfl
theorem su1(g:a5j)(s z:K)(u:dVZ)(b:Ω):
  afd g s z u b= ![point g s z 0,point g s z 1,point g s z 2,j u,b]:=
  uyz g s z u b bb9
theorem uyF(hp:Parent P false)(q:baC P F i)
  (hx:bbh F<bb9)(hb:1≤bbg F)(hg:Geo.Packet g s t h)
  (ht:ujQ c h)(hs:Γ⊆t)(hz:On g s P Γ)(bad:Finset Ω):
  ∃u:dVZ,dX u=0∧j u∉bad∧ ∃Λ:Finset K,Λ⊆Γ ∧
   Γ.card≤Λ.card+546500*(bbh F)^2 ∧
   ∀z∈Λ, ∃b:Ω,afd g s z u b∈zeroLocus Ω P:=by
 let ok:K→ Prop:=fun z=>aeval (point g s z) (pxe (sxQ F))≠0
 let Λ:=Γ.filter ok
 let holes:=Λ.biUnion fun z=>(sxO F (point g s z)).roots.toFinset
 obtain⟨u,hu,ha⟩:=constants (bad ∪ holes)
 refine⟨u,hu,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
 · obtain⟨hn,hw,hx'⟩:=sxR q
   have hc:=uwr hg ht
    (show Γ.filter (fun z=> ¬ok z)⊆t from (filter_subset ..).trans hs)
    hn hw (nkx _) (hx'.trans_lt hx) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
   have hl:(Γ.filter fun z=> ¬ok z).card≤546500*(bbh F)^2:=by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
   exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
 intro z h
 obtain⟨h',hm⟩:=mem_filter.mp h
 simp only[su1]
 refine q.st2 hp hb (hz z h') ?_
 intro he
 have ht':=(Polynomial.mem_roots (sxP (F:=F) (ξ:=point g s z) hm)).mpr he
 exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end
section
open abk.Geometry MvPolynomial Flow baE Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{g:a5j}{s:K}{c:Dual.Phase}{D:System}{M:ℚ}
local notation "B₁" => frame 1 1
/- IrisPinCurve -/
section
theorem svW(hx:sjm x g s Γ){z:K}(hz:z∈Γ)(f:rQ7):
  aeval (point g s z) (st3 f)=aeval (x z) (st3 f):=by
 have he:x z ∘ svR=point g s z ∘ svR:=by
  ext i
  fin_cases i
  · exact congrFun (hx z hz) 0
  exact congrFun (hx z hz) 1
 rw[st3,aeval_rename,aeval_rename,he]
theorem svK(hp:P.IsPrime)(hd:dim P=1)(hD:amg D)(ha:ifa D):
  1≤mixed P [D]:=by
 have hh:0<deg P D:=pta hp.ne_top hD ha
 rw[deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
 have hcast:(0:ℤ)<symbol P [D]:=by exact_mod_cast hh
 unfold mixed
 exact_mod_cast (show(1:ℤ)≤ symbol P [D] by omega)
theorem kuv(hp:P.IsPrime)(hd:dim P=1)(hD:amg D)(ha:ifa D)
  (hg:Geo.Packet g s t h)(ht:ujQ c h)(hs:Γ⊆t)
  (hx:sjm x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hm:mixed P [B₁]≤M)(hM:M<bb9):
  (Γ.card:ℚ)≤(546500*M)*mixed P [B₁]+mixed P [D]:=by
 have h₀:=svK hp hd hD ha
 have h₁:=gdM (gdW (gdo 1 1)) hd.le
 by_cases hu:gdy P 0
 · obtain⟨f,hf,he,hl⟩:=svU hp hd (Or.inl hu)
   have h₂:bbh (st3 f)<bb9:=Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
   have hh:=uwr hg ht hs hf (svV f 2 le_rfl)
    ⟨svV f 3 (by decide),svV f 4 (by decide)⟩ h₂ (fun z h=>by
     rw[svW hx h];exact hz z h _ he)
   apply hh.trans
   rw[mul_assoc 546500 M,sq]
   exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
    ((by norm_num:(0:ℚ)≤1).trans h₀)
 obtain⟨a,hv⟩:=not_forall_not.mp hu
 have he (z) (h:z∈Γ):point g s z 0=a:=by
  have hh:=hz z h _ hv
  rw[map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
  exact(show x z 0=point g s z 0 from congrFun (hx z h) 0).symm.trans hh
 obtain⟨r,B,V,Y₀,b,q,_⟩:=hg
 have hc:Γ.card≤1:=Finset.card_le_one.mpr fun z h y hy=>
  q.inj (hs h) (hs hy) (embed_injective ((he z h).trans (he y hy).symm))
 exact(show(Γ.card:ℚ)≤1 by exact_mod_cast hc).trans
  (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end
section
variable{L:List (Ideal R)}{A:System}{u:Ω}
/- IrisPinCuts -/
section
theorem uyy(hp:Parent P false)(hF:F∉P)(hL:Divisor P F 2 L)
  (hA:amg A)(hf:F∈A)(hD:amg D)(ha:ifa D)(hM:M<bb9)
  (hm:mixed P [A,S,B₁]≤M)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C u∉J)
  (hg:Geo.Packet g s t h)(ht:ujQ c h)(hs:Γ⊆t)
  (hx:sjm x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hu:∀z∈Γ,x z 3=u)(he:∀z∈Γ,aeval (x z) F=0):
  (Γ.card:ℚ)≤546500*M^2+mixed P [A,S,D]:=by
 have hl:=(gdW (gdo 1 1)).cons geD
 have hr:=(gdW hD).cons geD
 have hn:=(gdM (hl.cons hA) hp.size.le).trans hm
 have hb:0≤546500*M:=mul_nonneg (by norm_num) hn
 refine le_trans ?_ (add_le_add (show 546500*M*mixed P [A,S,B₁]≤546500*M^2 by
  rw[sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
 apply sw8 hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
 intro J hj hJ hd hm' Λ hs' hz'
 obtain⟨K',hk'⟩:=gds (n:=1) hJ (hk J hj hJ) hd
 have hv (z) (h:z∈Λ):aeval (x z) (MvPolynomial.X 3-C u)=0:=by
  rw[map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
 apply sw8 hJ hd (hk J hj hJ) hk' geD (sxc u)
  (gdW (gdo 1 1)) rfl (gdW hD) rfl hb hm' hz' hv
 intro W _ hw hd' hh Λ' hΛ' he'
 exact kuv hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
  (fun _ h=>hx _ (hs' (hΛ' h))) he' hh hM
end
section
variable{d:ℕ}{H:Raw}
/- IrisPinWeights -/
section
def sxB(F:R):=aBV (bbh F) (bbi F) (bbf F) (bbg F)
def screen(F:R):=afH slots (bbh F) (bbi F) (lLg F) 2
theorem shh(F:R):amg (sxB F):=gdZ ..
theorem swT(F:R):amg (screen F):=fyC ..
theorem swS(q:baC P F d)(hy:1≤bbi F)(hb:1≤bbg F):
  ifa (screen F):=by
 have hx:=hy.trans q.xy
 have hh:∀i,0<2*lLg F i:=by
  intro i
  fin_cases i
  · change 0<2*(bbf F+1)
    omega
  change 0<2*bbg F
  omega
 exact ifg (ifk slots) (ifj slots hh (by omega) (by omega))
theorem nmp(q:baC P F d):sxB F≤ screen F:=by
 have he:=uqz q.xy (le_refl _) (bbf F) (bbg F)
 apply he.trans
 rw[screen,uyl,budget,←mul_assoc]
 apply mul_le_mul' _ _
 · apply mul_le_mul' (ujY (by omega) (by omega))
   exact pow_le_pow_right' (Submodule.one_le.mpr geD.1) (show bbf F≤2*lLg F 0 by change _≤2*(bbf F+1);omega)
 exact pow_le_pow_right' (Submodule.one_le.mpr hGD.1) (show bbg F≤2*lLg F 1 by change _≤2*bbg F;omega)
theorem rHn(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(hd:d=1):
  mixed P [sxB F,S,B₁]=2*bbh F*(bbg F:ℚ):=by
 have hh:mixed P [S,B₁,S]=0:=rTo hp (gdo ..)
 have hu:mixed P [sxB F,S,B₁]=mixed P [sxB F,B₁,S]:=
  (rTt hp.size.le (shh F) geD (gdo ..)).trans
   (sxL hp.size geD (gdo ..) (shh F) |>.trans
    (rTt hp.size.le (shh F) (gdo ..) geD).symm)
 rw[hu,sxB,rQM ((gdW geD).cons (gdo 1 1)) hp.size.le q.xy,
  (rTq hp.prime hp.size hv).1,q.first,hh,
  rTt hp.size.le hGD (gdo 1 1) geD,q.total,hd,Nat.cast_one]
 ring
end
/- IrisPinPartial -/
section
theorem sxE(q:baC P F d)(l:Lift F H)(i:Fin 5):
  bb4 (pderiv i H)∈sxB F:=by
 refine ajh.occurs ?_
 intro m hm
 have hu:=l.fits q.free _ (rqz hm)
 simp only[Finsupp.add_apply] at hu
 omega
theorem sxF(q:baC P F d)(l:Lift F H):
  bb4 (Flow.slope H)∈sxB F:=by
 rw[Flow.slope,two_mul,map_add]
 exact(sxB F).add_mem (sxE q l 1) (sxE q l 1)
theorem swe(q:baC P F d)(v:bay P F H)
  (hb:0<bbg F)(hl:bbg F<bb9):bb4 (pderiv 4 H)∉P:=by
 obtain⟨a,ha,he⟩:=v.lift.dS9 v.dS9
 have h₁:degreeOf 4 (bb4 H)=bbg F:=by
  rw[he,degreeOf_mul_eq (by simpa using ha) q.prime.ne_zero,degreeOf_C,zero_add];rfl
 have h₀:pderiv 4 (bb4 H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[h₁];exact nmx hb hl)
 have hw:degreeOf 2 (pderiv 4 (bb4 H))=0:=
  Nat.eq_zero_of_le_zero ((bb0 _ _ _).trans ((bca 2 H).trans v.graph.free).le)
 rw[show bb4 (pderiv 4 H)=pderiv 4 (bb4 H) by rw[bb4,pderiv_map]]
 intro h
 have ht:=(syc 4 ((q.test _ hw).mp h) h₀).trans (degreeOf_pderiv_le_sub_one _ _)
 rw[h₁] at ht
 exact(Nat.sub_lt hb (by decide:0<1)).not_ge ht
theorem suq(hp:Parent P false)(q:baC P F d)
  (v:bay P F H)(hy:0<bbi F):d=1:=
 q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy) v.graph.law v.graph.akE
end
section
variable{r:dVZ}{b:K→Ω}{Q:R}
local notation "j" => algebraMap dVZ Ω
/- IrisPinRates -/
section
theorem mJW(g:a5j)(s:K)(r:dVZ)(b:K→Ω)(Γ:Finset K):
  sjm (fun z=>afd g s z r (b z)) g s Γ:=by
 intro z hz
 simp only[su1]
 ext i;fin_cases i<;>rfl
theorem uyC(hp:Parent P false)(q:baC P F d)(v:bay P F H)
  (hy:0<bbi F)(hb:0<bbg F)(hr:dX r=0)
  (hg:Geo.Packet g s t h)(ht:ujQ c h)(hs:Γ⊆t)
  (hz:∀z∈Γ,afd g s z r (b z)∈zeroLocus Ω P)
  (h₀:∀z∈Γ,read (afd g s z r (b z)) (pderiv 4 H)≠0)
  (h₁:∀z∈Γ,read (afd g s z r (b z)) (Flow.slope H)≠0):
  (Γ.card:ℚ)≤65611^2*mixed P [S,screen F,screen F]:=by
 have ha (i:Fin 2):0<lLg F i:=by
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 apply uxK hp (swT F) (c:=j r) (fun _ _=>rfl) hz
 intro J hJ hd
 exact(suu q v.lift hy).mass (fun i=> .inl (ha i)) hJ hd hg ht.high hs
  ((mJW g s r b Γ).inj hg hs) (fun z h i hi=>ux4 v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem uyx(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)(hy:0<bbi F)(hb:0<bbg F)
  (hM:2*bbh F*(bbg F:ℚ)<bb9)
  (hQ:Q∉P)(hL:Divisor P Q 2 L)(hf:Q∈sxB F)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C (j r)∉J)
  (hg:Geo.Packet g s t h)(ht:ujQ c h)(hs:Γ⊆t)
  (hz:∀z∈Γ,afd g s z r (b z)∈zeroLocus Ω P)
  (he:∀z∈Γ,aeval (afd g s z r (b z)) Q=0):
  (Γ.card:ℚ)≤546500*(2*bbh F*(bbg F:ℚ))^2+mixed P [S,screen F,screen F]:=by
 have hD:=swT F
 apply(uyy hp hQ hL (shh F) hf hD (swS q hy hb) hM
  (rHn hp hv q (suq hp q v hy)).le hk hg ht hs (mJW g s r b Γ) hz
  (fun _ _=>rfl) he).trans
 rw[sxL hp.size geD hD hD]
 exact add_le_add le_rfl (hJu ((gdW hD).cons geD) hp.size.le (shh F) hD (nmp q))
end
/- IrisPinPartition -/
section
def uyE(F:R)(P:Ideal R):=
 (65611^2+2)*mixed P [S,screen F,screen F]+2*546500*(2*bbh F*(bbg F:ℚ))^2
theorem uyO(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)(hy:0<bbi F)(hb:0<bbg F)
  (hM:2*bbh F*(bbg F:ℚ)<bb9)
  (hg:Geo.Packet g s t h)(ht:ujQ c h)(hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤uyE F P+546500*(bbh F:ℚ)^2:=by
 have hx:=hy.trans_le q.xy
 have h':2*bbh F*bbg F<bb9:=by exact_mod_cast hM
 have hl:=(Nat.le_mul_of_pos_left (bbg F) (show 0<2*bbh F by omega)).trans_lt h'
 have hl':=(Nat.le_mul_of_pos_right _ hb).trans_lt h'
 have hQ:=swe q v hb hl
 obtain⟨L₁,hL₁⟩:=gds (n:=2) hp.prime hQ hp.size
 obtain⟨L₂,hL₂⟩:=gds (n:=2) hp.prime v.graph.akE hp.size
 obtain⟨bad,hbad⟩:=ssB (L₁++L₂)
 obtain⟨u,hu,hu',Λ,hl₀,hc,hζ⟩:=uyF hp q (by omega) hb hg ht hs hz bad
 choose! b hb' using hζ
 let p z:=read (afd g s z u (b z)) (pderiv 4 H)=0
 let e z:=read (afd g s z u (b z)) (Flow.slope H)=0
 let Λ':=Λ.filter fun z=> ¬p z
 let E₁:=Λ.filter p
 let E₂:=Λ'.filter e
 let U:=Λ'.filter fun z=> ¬e z
 have ha:E₁⊆Λ:=filter_subset _ _
 have hk:Λ'⊆Λ:=filter_subset _ _
 have ha':E₂⊆Λ':=filter_subset _ _
 have he:U⊆Λ':=filter_subset _ _
 have hs':=hl₀.trans hs
 have hh₁:=uyx hp hv q v hy hb hM hQ hL₁ (sxE q v.lift 4)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_left L₂ hj))
  hg ht (ha.trans hs') (b:=b) (fun z h=>hb' z (ha h)) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hh₂:=uyx hp hv q v hy hb hM v.graph.akE hL₂ (sxF q v.lift)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_right L₁ hj))
  hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h=>hb' z (hk (ha' h))) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hm:=uyC hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
  (fun z h=>hb' z (hk (he h))) (fun _ h=>(mem_filter.mp (he h)).2) (fun _ h=>(mem_filter.mp h).2)
 have h₁:(Λ.card:ℚ)=E₁.card+(Λ'.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not p).symm
 have h₂:(Λ'.card:ℚ)=E₂.card+(U.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not e).symm
 have h₃:(Γ.card:ℚ)≤Λ.card+546500*(bbh F:ℚ)^2:=by exact_mod_cast hc
 unfold uyE
 linarith only[h₁,h₂,h₃,hh₁,hh₂,hm]
end
end
end
end
end
end ahk.Geo.Pin
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{axis:Bool}
/- IrisPinClear -/
section
theorem Host.uyR(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤val 6000000*z.H):uw1 c A₀ P z:=by
 refine⟨.base,.inl rfl,.small (.front rfl ?_) (q.uxo .base).plain⟩
 intro x _
 exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) q.j4m.height)
theorem Host.uyQ(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤val 3030000*z.J):uw1 c A₀ P z:=
 ⟨.base,.inl rfl,.small (.back rfl hu) (q.uxo .base).plain⟩
theorem Host.uyT(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤0):uw1 c A₀ P z:=
 q.uyR (hu.trans (mul_nonneg (gcn _) q.j4m.height))
theorem Host.uyD(q:Host c E P false z g s t Γ h I D sh cv)
  (hv:dim (ggH P)=3)(p:baC P F d)(hy:1≤bbi F):
  (bbg F:ℚ)≤15907:=by
 by_cases hb:18≤bbg F
 · have hl:=q.uw8.front (p.front hy (.inl ⟨hy.trans p.xy,hb⟩))
   have hu:=sv2 q.parent hv p
   rw[q.uxb] at hu
   norm_num[Plane.a,θ,Dual.B] at hu
   linarith only[hu,hl,q.j4m.degree]
 exact_mod_cast (show bbg F≤15907 by omega)
namespace Pin
theorem srR(hp:Parent P false)(q:baC P F d)(v:bay P F H)
  (hy:bbi F=1)(hx:bbh F≤5):a7k P≤297/100:=by
 have h₁:=q.rQn hp.prime hp.size hp.dGM
  ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.akE
 have hd:=suq hp q v hy.ge
 have hx':(bbh F:ℚ)≤5:=by exact_mod_cast hx
 rw[q.rQj hp.size]
 norm_num[Plane.gbc,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
 linarith only[h₁,hx']
theorem srQ(hp:Parent P false)(q:baC P F d)(v:bay P F H)
  (hy:bbi F=1)(hx:bbh F≤5):a7k P≤3:=
 (srR hp q v hy hx).trans (by norm_num)
theorem lLc(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)
  (hy:bbi F=1)(hx:bbh F≤5)(hb:(bbg F:ℚ)≤15907):
  uyE F P≤4200000000000*hDJ P:=by
 have hG:=srR hp q v hy hx
 have h₁:=sv2 hp hv q
  -- Here the graph has degree one. Keep the exact second depth in
  -- the diagonal identity to preserve its linear dependence on depthM.
 have hn:geF P=1:=by rw[ggv q,suq hp q v hy.ge,hy];norm_num
 have hm:geE P≤71/10:=by
  have he:=ggy hp.size
  rw[hn] at he
  norm_num[Plane.fee,θ] at he
  linarith only[he,hG]
 have ht:(bbh F:ℚ)≤5:=by exact_mod_cast hx
 have h₂:=svS hp q.xy (lLg F)
 rw[hy,hn,show lLg F 1=bbg F from rfl] at h₂
 have hi:=ssw hp
 have hX:=ssy hp.size
 have hY:=ssz hp.size
 have hbX:=ssx hp hv q
 have hw:=mul_le_mul_of_nonneg_right ht hX
 have hmB:=mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) (bbg F))
 have hxB:=mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℚ) (bbg F))
 have h₃:(2*bbh F*(bbg F:ℚ))^2≤100*(15907*bbg F):=by
  have hu:2*bbh F*(bbg F:ℚ)≤10*bbg F:=by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   exact_mod_cast (show 2*bbh F≤10 by omega)
  linarith only[pow_le_pow_left₀ (by positivity) hu 2,
   mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (bbg F))]
 unfold uyE screen
 rw[hy]
 norm_num[Plane.a,gc6.c,θ] at h₁ h₂ hi
 linarith only[h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB]
end Pin
end
/- IrisPinHost -/
section
theorem Host.uyB(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)(hv:dim (ggH P)=3)
  (p:baC P F d)(hx:bbh F≤5)(hy:bbi F=1)
  (hb:1≤bbg F)(v:bay P F H):uw1 c A₀ P z:=by
 have hu:=q.uyD hv p hy.ge
 have hx':(bbh F:ℚ)≤5:=by exact_mod_cast hx
 have hl:2*bbh F*(bbg F:ℚ)<bb9:=by
  exact(mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
   (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num[bb9])
 have hh:=Pin.uyO q.parent hv p v hy.ge hb hl q.aqR q.oaM q.sample q.aaR
 have hm:=Pin.lLc q.parent hv p v hy hx hu
 rw[q.uxb] at hm
 have h₁:=(sv3 q.parent.size p).1
 rw[q.uxa] at h₁
 have h₂:=pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
 have h₃:=(le_add_of_nonneg_right (sq_nonneg _)).trans (d00 q.j4m)
 unfold Flow.urP at h₃
 apply q.uyR
 norm_num[Dual.B] at hm
 norm_num[val,unit,Certificate.rat]
 unfold aae.scale at hd
 linarith only[q.j4m.height,q.j4m.degree,hd,hm,h₂,h₃,hh,sq_nonneg (bbh F:ℚ)]
theorem Host.uys(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)(hv:dim (ggH P)=3)
  (p:baC P F d)(hy:1≤bbi F)(hb:1≤bbg F)(v:bay P F H):
  uw1 c A₀ P z:=by
 by_cases hx:bbh F≤5∧bbi F=1
 · exact q.uyB hd hv p hx.1 hx.2 hb v
 exact q.ux0 hd hv p hb hy (p.full (by omega)) v
end
end ahk.Geo
end
end
/- IrisRadialAPI -/
section
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA baw.avW abk.Geometry MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def aAM(g:a5j)(w:K)(t:Finset K)(h A B i:ℕ):System:=
 sections slots ![A-1,B-1] (f2w g w t) (f2t (47294+h) (3*h)) (i+1)
def uyq:Prop:=
 ∀{g:a5j} {w:K} {t:Finset K} {h A B:ℕ},
 Packet g w t h→980≤h→h≤5433→0<A→ A<bb9→0<B→B<bb9 →
 ((57937429/100000000:ℚ)-95705696/(1000000*h) -
  (12956932/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (d20 h),(Module.finrank Ω (aAM g w t h A B i):ℚ)
def radius(h d m:ℕ):ℚ:=(9920+h)*d/((129/1000)*bb9*m:ℚ)
def cost(x:ℚ):ℚ:=max (89/10) (4/(1-x)^2+(4001/1000)/(1-x))
def uyr:Prop:=
 ∀{g:a5j} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 Packet g w t h→980≤h→h≤5433→Γ⊆t →
 0< m→ radius h d m<1→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈afE ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (radius h d m)*d*e+(e+(d:ℚ))*m
end ahk.Geo.ahm
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open MvPolynomial baw baw.baA abk.Geometry Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
/- IrisScalarFold -/
section
variable{F:R}{n:ℕ}
def uyG:Fin 2→Fin 5:= ![3,0]
theorem scalar_inj:Function.Injective uyG:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
theorem swL(hw:degreeOf 2 F=0)(hy:bbi F=0)(hb:bbg F=0):
  ∃f:MvPolynomial (Fin 2) Ω,rename uyG f=F:=by
 apply exists_rename_eq_of_vars_subset_range _ _ scalar_inj
 intro i hi
 have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · exact⟨1,rfl⟩
 · exact(hn hy).elim
 · exact(hn hw).elim
 · exact⟨0,rfl⟩
 · exact(hn hb).elim
theorem uyI(hf:F≠0)(hw:degreeOf 2 F=0)(hy:bbi F=0)
  (ha:bbf F<n):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0∧degreeOf 0 f≤bbf F+n*bbg F ∧
   degreeOf 1 f≤bbh F∧ ∀y:Fin 5→Ω,y 4=y 3^n→aeval y F=0 →
    f∈afE ![y 3,y 0] 1:=by
 obtain⟨f,he⟩:=swL
  (Nat.eq_zero_of_le_zero ((swf (by decide:(2:Fin 5)<3) F n).trans hw.le))
  (Nat.eq_zero_of_le_zero ((swf (by decide:(1:Fin 5)<3) F n).trans hy.le))
  (swg F n)
 refine⟨f,fun hh=>urD hf ha (he.symm.trans (by rw[hh,map_zero])),?_,?_,?_⟩
 · rw[←degreeOf_rename_of_injective scalar_inj,he]
   exact urC _ _
 · rw[←degreeOf_rename_of_injective scalar_inj,he]
   apply le_trans (swf (by decide:uyG 1<3) F n)
   apply degreeOf_le_iff.mpr
   intro m hm
   exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (show m 0+m 1+m 2≤bbh F from Finset.le_sup (f:=fsQ slots) hm)
 intro y hv hz
 have hm:(MvPolynomial.X 3:R)^n-MvPolynomial.X 4∈RingHom.ker (aeval y):=by
  rw[RingHom.mem_ker,map_sub,map_pow,aeval_X,aeval_X,hv,sub_self]
 have hu:=(swh hm F).mpr hz
 rw[RingHom.mem_ker,←he,aeval_rename] at hu
 have hδ:y ∘ uyG= ![y 3,y 0]:=by
  funext i;fin_cases i<;>rfl
 rw[afF,←hδ]
 exact hu
end
/- IrisScalarCost -/
section
variable{F:R}{n h d m e:ℕ}{x y:ℚ}{g:a5j}{s:K}{Γ t:Finset K}
theorem cost_mono(h:x≤y)(hy:y<1):cost x≤cost y:=by
 have h₁:=sub_le_sub_left h (1:ℚ)
 apply max_le_max le_rfl
 exact add_le_add (div_le_div_of_nonneg_left (by norm_num)
  (pow_pos (sub_pos.mpr hy) _) (pow_le_pow_left₀ (sub_nonneg.mpr hy.le) h₁ 2))
  (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hy) h₁)
theorem sd9(hh:h≤5433)(hd:d≤n*m)(hm:0< m):
  radius h d m≤radius 5433 n 1:=by
 have h₁:(9920+h:ℚ)≤9920+5433:=by exact_mod_cast Nat.add_le_add_left hh 9920
 have h₂:(d:ℚ)≤n*m:=by exact_mod_cast hd
 have hp:(0:ℚ)<bb9:=by norm_num[bb9]
 have h₃:(9920+h:ℚ)*d≤(9920+5433)*(n*m:ℚ):=
  mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
 have hm':(0:ℚ)< m:=by exact_mod_cast hm
 unfold radius
 norm_num[bb9]
 field_simp
 linarith only[h₃]
theorem uyv(hh:h≤5433)(hd:d≤451*m)(hm:0< m):
  radius h d m<1∧cost (radius h d m)≤10:=by
 have hx:=sd9 hh hd hm
 have hy:radius 5433 451 1<1:=by norm_num[radius,bb9]
 exact⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num[cost,radius,bb9])⟩
theorem uyu(hh:h≤5433)(hd:d≤1500*m)(hm:0< m):
  radius h d m<1∧cost (radius h d m)≤14:=by
 have hx:=sd9 hh hd hm
 have hy:radius 5433 1500 1<1:=by norm_num[radius,bb9]
 exact⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num[cost,radius,bb9])⟩
theorem uyS(r:uyr)(p:Packet g s t h)(hl:980≤h)
  (hh:h≤5433)(ht:Γ⊆t)
  (hr:radius h d 1<1∧cost (radius h d 1)≤x)
  (hf:F≠0)(hw:degreeOf 2 F=0)(hy:bbi F=0)
  (ha:bbf F<bb9)(hd:bbh F≤d)
  (he:bbf F+bb9*bbg F≤e)
  (hz:∀z∈Γ,aeval (point g s z) F=0):
  (Γ.card:ℚ)≤(x*d+1)*e+d:=by
 obtain⟨f,hf',h₁,h₂,h₃⟩:=uyI hf hw hy ha
 have hc:=r p hl hh ht zero_lt_one hr.1 hf' (h₁.trans he) (h₂.trans hd)
  (fun z hΓ=>h₃ (point g s z) (d0g g s z) (hz z hΓ))
 have hu:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 norm_num at hc
 linarith only[hu,hc]
end
end ahk.Geo.ahm
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{axis:Bool}
/- IrisScalarSupport -/
section
theorem uyw(hz:ps8 c z):
  100000000*(z.G+z.H+z.J)≤aDc z:=by
 have h₀:=aae.p_pos
 have hi:=hz.urO
 have hj:=hz.srX
 have ha:=Dual.slope.ap
 unfold aDc
 exact le_add_of_nonneg_left (by positivity)
theorem Host.uyM(q:Host c E P axis z g s t Γ h I D sh cv)
  (he:1≤akY axis E)
  (hv:dim (ggH P)=3)(p:baC P F d):
  (bbh F:ℚ)≤4*z.G∧(bbf F:ℚ)≤300*z.J∧(bbg F:ℚ)≤23*z.H:=by
 have h₁:=sv2 q.parent hv p
 have h₂:=(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (bbf F))
    (show(1:ℚ)≤d by exact_mod_cast p.pos))
  (show 0≤2*θ-θ^2 by norm_num[θ])).trans
   (p.h5y q.parent.prime q.parent.size hv)
 have h₃:=(sv3 q.parent.size p).1
 have hg:0≤a7k P:=by simpa using (le_div_iff₀ θ_pos).mp ((Nat.cast_nonneg _).trans h₃)
 have hi:0≤hDJ P:=
  (mul_nonneg (mul_nonneg (by norm_num) Dual.slope.ap.le) (Nat.cast_nonneg _)).trans h₁
 have hj:0≤ggq P:=
  (mul_nonneg (by norm_num[θ]) (Nat.cast_nonneg _)).trans h₂
 have h₄:a7k P≤z.G:=(le_mul_of_one_le_left hg he).trans_eq q.degree.symm
 have h₅:a7k P/2+hDJ P/(4*Dual.B)≤z.H:=
  (le_mul_of_one_le_left (by have:=Dual.hEi;positivity) he).trans_eq q.height.symm
 have h₆:a7k P/2+ggq P/(4*Dual.A)≤z.J:=
  (le_mul_of_one_le_left (by have:=Dual.ulD;positivity) he).trans_eq q.reverse.symm
 norm_num[Dual.A,Dual.B,θ,Plane.a] at h₁ h₂ h₃ h₅ h₆
 exact⟨by linarith only[h₃,h₄,hg],by linarith only[h₂,h₆,hg,hj],
  by linarith only[h₁,h₅,hg,hi]⟩
theorem Host.uyJ(q:Host c E P axis z g s t Γ h I D sh cv)
  (he:1≤akY axis E)
  (hv:dim (ggH P)=3)(p:baC P F d):bbf F<bb9:=by
 have h₁:=(q.uyM he hv p).2.1
 have h₂:=q.uw8.J
 exact_mod_cast ((h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans_lt
  (show(300:ℚ)*1500<bb9 by norm_num[bb9]))
end
/- IrisScalarPrice -/
section
theorem Host.uyN(q:Host c E P axis z g s t Γ h I D sh cv)
  (p:baC P F d){r:ℚ}(he:r≤akY axis E)(hr:0≤r)
  (hx:11≤bbh F):r*(bbh F:ℚ)≤1259:=by
 have h₁:=(sv3 q.parent.size p).1
 have h₂:=(q.uw8.full (p.full (.inr (.inr hx)))).1
 rw[q.degree] at h₂
 have h₃:=(le_div_iff₀ θ_pos).mp h₁
 have h₄:=(mul_le_mul he h₃ (by have:=θ_pos;positivity) (hr.trans he)).trans h₂
 norm_num[θ] at h₄
 linarith only[h₄]
theorem Host.uyK(q:Host c E P axis z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)
  (he:1≤akY axis E)
  (hv:dim (ggH P)=3)(p:baC P F d)(hy:bbi F=0)
  (hx:bbh F≤90)(r:ahm.uyr):uw1 c A₀ P z:=by
 obtain⟨hh,ha,hb⟩:=q.uyM he hv p
 have hu:=ahm.uyS r q.aqR q.oaM.low q.oaM.high q.sample
  (ahm.uyv q.oaM.high (show bbh F≤451*1 by omega) zero_lt_one)
  p.prime.ne_zero p.free hy (q.uyJ he hv p) le_rfl le_rfl
  (fun _ hm=>q.aaR _ hm _ p.mem)
 have h₁:10*(bbh F:ℚ)+1≤901:=by exact_mod_cast (show 10*bbh F+1≤901 by omega)
 have h₂:=mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (bbf F+bb9*bbg F))
 apply q.uyR
 norm_num[aae.scale] at hd
 norm_num[bb9] at hu h₂
 norm_num[val,unit,Certificate.rat]
 linarith only[q.j4m.height,q.j4m.degree,q.j4m.reverse,hd,hu,hh,ha,hb,h₂,
  uyw q.j4m]
theorem Host.uyL(q:Host c E P axis z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)
  (he:1≤akY axis E)
  (hv:dim (ggH P)=3)(p:baC P F d)(hy:bbi F=0)
  (hb:bbg F=0)(r:ahm.uyr):uw1 c A₀ P z:=by
 obtain⟨hh,ha,_⟩:=q.uyM he hv p
 have hx:bbh F≤1500:=by
  by_cases hl:11≤bbh F
  · have hu:=q.uyN p he zero_le_one hl
    rw[one_mul] at hu
    exact_mod_cast hu.trans (show(1259:ℚ)≤1500 by norm_num)
  omega
 have hu:=ahm.uyS r q.aqR q.oaM.low q.oaM.high q.sample
  (ahm.uyu q.oaM.high (show bbh F≤1500*1 by omega) zero_lt_one)
  p.prime.ne_zero p.free hy (q.uyJ he hv p) le_rfl
   (show bbf F+bb9*bbg F≤bbf F by rw[hb,mul_zero,add_zero])
  (fun _ hm=>q.aaR _ hm _ p.mem)
 have h₁:14*(bbh F:ℚ)+1≤21001:=by
  exact_mod_cast (show 14*bbh F+1≤21001 by omega)
 have h₂:=mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (bbf F))
 apply q.uyT
 norm_num[aae.scale] at hd
 linarith only[q.j4m.height,q.j4m.degree,q.j4m.reverse,hd,hu,hh,ha,h₂,
  uyw q.j4m]
theorem Host.uyH(q:Host c E P true z g s t Γ h I D sh cv)
  (hd:z.N*aae.scale+aDc z≤Γ.card)(he:14≤E)
  (hv:dim (ggH P)=3)(p:baC P F d)(hy:bbi F=0)
  (r:ahm.uyr):uw1 c A₀ P z:=by
 apply q.uyK hd (by change 1≤E;linarith only[he]) hv p hy _ r
 by_cases hl:11≤bbh F
 · have hu:=q.uyN p (r:=14) he (by norm_num) hl
   exact_mod_cast (show(bbh F:ℚ)≤90 by linarith only[hu])
 omega
end
end ahk.Geo
namespace ahk.Geo.Slope
open MvPolynomial baw baw.baA abk.Geometry Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{F Q:R}{n h d m e:ℕ}{g:a5j}{s:K}{Γ t:Finset K}
/- IrisSlopeLinear -/
section
def det(F Q:R):=(pderiv 1 F)*Q-F*pderiv 1 Q
theorem amA(hf:Prime F)(hy:bbi F=1)(hq:¬ F∣Q):
  det F Q≠0:=by
 have hn:pderiv 1 F≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by change (bbi F:Ω)≠0;rw[hy];simp)
 intro he
 have hh:=(hf.dvd_or_dvd (show F∣pderiv 1 F*Q by
  rw[sub_eq_zero.mp he];exact dvd_mul_right ..)).resolve_right hq
 have h:degreeOf 1 F≤degreeOf 1 F-1:=
  (syc 1 hh hn).trans (degreeOf_pderiv_le_sub_one _ _)
 change degreeOf 1 F=1 at hy
 omega
theorem uyA(hy:bbi F≤1):degreeOf 1 (pderiv 1 F)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_eq_zero_of_le hy).le)
theorem h5r(hy:bbi F≤1)(hq:bbi Q≤1):
  bbi (det F Q)=0:=by
 have h₁ (f:R) (h:degreeOf 1 f=0):pderiv 1 f=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 have he:pderiv 1 (det F Q)=0:=by
  rw[det,map_sub,pderiv_mul,pderiv_mul,h₁ _ (uyA hy),h₁ _ (uyA hq)]
  simp
 have h₂:degreeOf 1 (det F Q)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((degreeOf_mul_le ..).trans ?_))
  · rw[uyA hy,zero_add];exact hq
  rw[uyA hq,add_zero];exact hy
 by_contra hn
 change degreeOf 1 (det F Q)≠0 at hn
 exact pderiv_ne_zero_of_natCast_ne_zero _ _ (by
  rw[show degreeOf 1 (det F Q)=1 by omega];simp) he
theorem h5q(i:Fin 5):
  degreeOf i (det F Q)≤degreeOf i F+degreeOf i Q:=
 (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
  (Nat.add_le_add_right (bb0 ..) _)) ((degreeOf_mul_le ..).trans
  (Nat.add_le_add_left (bb0 ..) _)))
theorem uyP:
  bbh (pderiv 1 F)≤bbh F-1:=by
 apply Finset.sup_le
 intro a ha
 rw[mem_support_iff,coeff_pderiv] at ha
 have hh:=Finset.le_sup (f:=fsQ slots) (mem_support_iff.mpr (left_ne_zero_of_mul ha))
 rw[bcs] at hh
 have hi:fsQ slots (Finsupp.single 1 1)=1:=by
  change Finsupp.single 1 1 (0:Fin 5)+Finsupp.single 1 1 (1:Fin 5) +
   Finsupp.single 1 1 (2:Fin 5)=1
  simp
 rw[hi] at hh
 exact Nat.le_sub_one_of_lt hh
theorem h5s{x:ℕ}
  (hf:bbh F≤x)(hg:bbh Q≤x):
  bbh (det F Q)≤2*x-1:=by
 have h₁ {A:R} (hb:bbh A≤x):bbh (pderiv 1 A)≤x-1:=
  uyP.trans (Nat.sub_le_sub_right hb _)
 apply Finset.sup_le
 intro m hm
 rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h|h
 · exact(Finset.le_sup (f:=fsQ slots) h).trans
    ((uu0 (bcs slots) (h₁ hf) hg).trans (by omega))
 exact(Finset.le_sup (f:=fsQ slots) h).trans
  ((uu0 (bcs slots) hf (h₁ hg)).trans (by omega))
end
/- IrisSlopePrice -/
section
variable{P:Ideal R}{c:Dual.Phase}{H:Raw}{x a b:ℕ}
theorem pair(r:ahm.uyr)(p:Packet g s t h)(hh:ujQ c h)(ht:Γ⊆t)
  (q:baC P F d)(hy:bbi F=1)(hw:degreeOf 2 Q=0)
  (hv:bbi Q≤1)(hq:¬ F∣Q)
  (hx:bbh F≤x)(hu:bbh Q≤x)(hk:x≤226)
  (ha:bbf F+bbf Q≤a)(hb:bbg F+bbg Q≤b)(hl:a<bb9)
  (hf:On g s P Γ)(hz:∀z∈Γ,aeval (point g s z) Q=0):
  (Γ.card:ℚ)≤(10*((2*x-1:ℕ):ℚ)+1)*(a+(bb9:ℚ)*b)+((2*x-1:ℕ):ℚ):=by
 have hA:bbf (det F Q)≤a:=(h5q 3).trans ha
 have hB:bbg (det F Q)≤b:=(h5q 4).trans hb
 have hW:degreeOf 2 (det F Q)=0:=
  Nat.eq_zero_of_le_zero ((h5q 2).trans (by rw[q.free,hw]))
 have hY:=h5r hy.le hv
 have hX:=h5s hx hu
 have hn:=amA q.prime hy hq
 have he:=Nat.add_le_add hA (Nat.mul_le_mul_left bb9 hB)
 have hh':=ahm.uyS r p hh.low hh.high ht
  (ahm.uyv hh.high (show 2*x-1≤451*1 by omega) zero_lt_one)
  hn hW hY (hA.trans_lt hl) hX he (fun z hΓ=>by
   rw[det,map_sub,map_mul,map_mul,hz z hΓ,hf z hΓ _ q.mem,mul_zero,zero_mul,sub_self])
 push_cast at hh'
 exact hh'
theorem aJx(r:ahm.uyr)(p:Packet g s t h)(hh:ujQ c h)(ht:Γ⊆t)
  (q:baC P F d)(hy:bbi F=1)(hx:bbh F≤6)
  (ha:bbf F≤450000)(hb:bbg F≤30)
  (hf:On g s P Γ)(l:Lift F H)(h₀:¬ F∣bb4 H):
  Γ.card≤15000000000000:=by
 have hi (i:Fin 5):degreeOf i (bb4 H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hu:bbh (bb4 H)≤bbh F:=Finset.sup_mono l.small
 have hp:=pair r p hh ht q hy (Nat.eq_zero_of_le_zero ((hi 2).trans q.free.le))
  ((hi 1).trans hy.le) h₀ hx (hu.trans hx) (by decide)
  ((Nat.add_le_add ha ((hi 3).trans ha)).trans (show 450000+450000≤900000 by decide))
  ((Nat.add_le_add hb ((hi 4).trans hb)).trans (show 30+30≤60 by decide)) (by decide)
  hf (fun z hz=>by rw[h5A,l.zeros _ _ _ (hf z hz _ q.mem),map_zero])
 exact_mod_cast hp.trans (show(10*((2*6-1:ℕ):ℚ)+1)*(900000+(bb9:ℚ)*60)+
  ((2*6-1:ℕ):ℚ)≤15000000000000 by norm_num[bb9])
end
end ahk.Geo.Slope
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisGaussSlot -/
noncomputable section
namespace ahk.Gauss
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Finset
open scoped Polynomial Classical
section
variable{K:Type} [Field K]{V:ValuationSubring K}
variable{a b u w:K}{f g:K[X]}{i j k m n:ℕ}
section
def Within(V:ValuationSubring K)(f:K[X]):= ∀n,f.coeff n∈V
structure Normal(V:ValuationSubring K) (u a:K):Prop where
 nonzero:a≠0
 scale:a∈V
 anp:a*u∈V
 primitive:a=1∨a*u=1
theorem keX(V:ValuationSubring K)(u:K):∃a,Normal V u a:=by
 by_cases h:u∈V
 · exact⟨1,one_ne_zero,V.one_mem,by simpa using h,.inl rfl⟩
 have e:u≠0:=fun he=>h (he.symm ▸ V.zero_mem)
 have h':=(V.mem_or_inv_mem u).resolve_left h
 exact⟨u⁻¹,inv_ne_zero e,h',by rw[inv_mul_cancel₀ e];exact V.one_mem,
  .inr (inv_mul_cancel₀ e)⟩
theorem Normal.divide(h:Normal V u a)(hb:b∈V)(hb':b*u∈V):b/a∈V:=by
 rcases h.primitive with h'|h'
 · rwa[h',div_one]
 rw[div_eq_iff h.nonzero |>.mpr (show b=b*u*a by rw[mul_assoc,mul_comm u,h',mul_one])]
 exact hb'
def linear(u a:K):=C a*Polynomial.X-C (a*u)
theorem uBf(u a:K):linear u a=C a*(Polynomial.X-C u):=by
 rw[linear,mul_sub,←C_mul]
theorem uBe(u a:K)(f:K[X])(n:ℕ):
  (linear u a*f).coeff (n+1)=a*f.coeff n-a*u*f.coeff (n+1):=by
 rw[linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul]
theorem uBg(u a:K)(f:K[X]):
  (linear u a*f).coeff 0= -(a*u*f.coeff 0):=by
 rw[linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,zero_sub]
theorem Normal.cancel(h:Normal V u a)(hf:Within V (linear u a*f)):
  Within V f:=by
 intro n
 rcases h.primitive with h'|h'
 · have hn:n≤n+f.natDegree+1:=by omega
   refine Nat.decreasingInduction (motive:=fun k _=>f.coeff k∈V) ?_ ?_ hn
   · intro k _ ih
     have he:=hf (k+1)
     rw[uBe,h',one_mul] at he
     have hi:1*u∈V:=h' ▸ h.anp
     simpa only[sub_add_cancel] using add_mem he (mul_mem hi ih)
   · rw[coeff_eq_zero_of_natDegree_lt (by omega)];exact V.zero_mem
 induction n with
 | zero=>
  have he:=hf 0
  rw[uBg,h',one_mul] at he
  simpa using neg_mem he
 | succ k ih=>
  have he:=hf (k+1)
  rw[uBe,h',one_mul] at he
  simpa only[sub_sub_cancel] using sub_mem (mul_mem h.scale ih) he
theorem Normal.uA3(h:Normal V u a)(hf:Within V (linear u a^j*f)):
  Within V f:=by
 induction j with
 | zero=>simpa using hf
 | succ j ih=>
  rw[pow_succ',mul_assoc] at hf
  exact ih (h.cancel hf)
end
/- IrisGaussTrim -/
section
theorem Normal.fCI(h:Normal V u a)(hf:Within V f)(hn:f.natDegree≤n):
  a^n*f.eval u∈V:=by
 rw[eval_eq_sum_range,mul_sum]
 apply sum_mem
 intro i hi
 have hi':i≤n:=(Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn
 rw[show a^n*(f.coeff i*u^i)=a^(n-i)*f.coeff i*(a*u)^i from by
  rw[mul_pow]
  conv=>lhs;rw[←Nat.sub_add_cancel hi',pow_add]
  ring]
 exact mul_mem (mul_mem (pow_mem h.scale _) (hf _)) (pow_mem h.anp _)
theorem Normal.trim(h:Normal V u a)
  (hf:Within V ((Polynomial.X-C u)^j*g))(hn:g.natDegree≤j+n)
  (hb:b∈V)(hb':b*u∈V):b^n*g.eval u∈V:=by
 have ha:=h.nonzero
 let q:=C (a⁻¹^j)*g
 have hq:Within V q:=by
  apply h.uA3 (j:=j)
  rw[uBf,mul_pow,←C_pow,show q=_ from rfl]
  rw[show C (a^j)*(Polynomial.X-C u)^j*(C (a⁻¹^j)*g) =
    C (a^j*a⁻¹^j)*((Polynomial.X-C u)^j*g) by rw[map_mul];ring,
   ←mul_pow,mul_inv_cancel₀ ha,one_pow,map_one,one_mul]
  exact hf
 have h₀:q.natDegree≤j+n:=by
  unfold q
  simpa only[natDegree_C,zero_add] using (natDegree_mul_le (p:=C (a⁻¹^j)) (q:=g)).trans
   (add_le_add (le_refl _) hn)
 have hh:=mul_mem (pow_mem (h.divide hb hb') n) (h.fCI hq h₀)
 rw[show q.eval u=_ from eval_mul,eval_C] at hh
 convert hh using 1
 rw[pow_add,div_pow,inv_pow]
 field_simp
theorem trim(hf:Within V ((Polynomial.X-C u)^j*g))
  (hn:g.natDegree≤j+n)(hb:b∈V)(hb':b*u∈V):
  b^n*g.eval u∈V:=by
 obtain⟨a,h⟩:=keX V u
 exact h.trim hf hn hb hb'
end
/- IrisGaussDilate -/
section
def shrink(a:K):K[X] →ₐ[K] K[X]:=aeval (C a⁻¹*Polynomial.X)
theorem shrink_X(a:K):shrink a Polynomial.X=C a⁻¹*Polynomial.X:=by
 rw[shrink,aeval_X]
theorem uBv(a b:K):shrink a (C b)=C b:=
 (shrink a).commutes _
theorem sy4(a:K)(f:K[X])(i:ℕ):
  (shrink a f).coeff i=f.coeff i*a⁻¹^i:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,coeff_add,hf,hg,coeff_add,add_mul]
 | monomial n b=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,shrink_X,uBv,mul_pow,←C_pow,
   ←mul_assoc,←C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
   coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply]
  split
  · rename_i h;rw[h]
  simp
theorem sy8(a:K)(f:K[X]):(shrink a f).natDegree≤f.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[sy4,coeff_eq_zero_of_natDegree_lt hn,zero_mul]
theorem sy5(ha:a≠0)(f:K[X])(u:K):
  (shrink a f).eval (a*u)=f.eval u:=by
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le (sy8 a f)),eval_eq_sum_range]
 apply sum_congr rfl
 intro i hi
 rw[sy4,mul_assoc,←mul_pow,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem sy7(ha:a≠0)(u:K):
  shrink a (Polynomial.X-C u)=C a⁻¹*(Polynomial.X-C (a*u)):=by
 rw[map_sub,shrink_X,uBv,mul_sub,←C_mul,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem uBw(ha:a≠0)(hf:Within V (C w*shrink a ((Polynomial.X-C u)^j*g)))
  (hn:g.natDegree≤j+n)(hb:b∈V)(hb':b*(a*u)∈V):
  b^n*(w*a⁻¹^j*g.eval u)∈V:=by
 let r:=C (w*a⁻¹^j)*shrink a g
 have hr:r.natDegree≤j+n:=
  (natDegree_C_mul_le _ _).trans ((sy8 a g).trans hn)
 have he:Within V ((Polynomial.X-C (a*u))^j*r):=by
  rw[map_mul,map_pow,sy7 ha,mul_pow,←C_pow] at hf
  unfold r
  rw[map_mul C w (a⁻¹^j),show(Polynomial.X-C (a*u))^j*
   (C w*C (a⁻¹^j)*shrink a g)=C w *
   (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
  exact hf
 have hx:=trim he hr hb hb'
 unfold r at hx
 rwa[eval_mul,eval_C,sy5 ha] at hx
end
/- IrisGaussLocal -/
section
def uA1(V:ValuationSubring K)(t x:K):= ∃c∈V,x=t*c
def ajV(V:ValuationSubring K)(t x y:K):=uA1 V t (x-y)
def nFU(V:ValuationSubring K)(x:K):=x∉V.nonunits
variable{t x y z:K}
theorem uA1.zero(V:ValuationSubring K)(t:K):
  uA1 V t 0:=⟨0,V.zero_mem,(mul_zero t).symm⟩
theorem uA1.base(V:ValuationSubring K)(t:K):
  uA1 V t t:=⟨1,V.one_mem,(mul_one t).symm⟩
theorem uA1.sum(h:uA1 V t x)(h':uA1 V t y):
  uA1 V t (x+y):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a+b,add_mem ha hb,(mul_add _ _ _).symm⟩
theorem uA1.minus(h:uA1 V t x)(h':uA1 V t y):
  uA1 V t (x-y):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a-b,sub_mem ha hb,(mul_sub _ _ _).symm⟩
theorem uA1.right(h:uA1 V t x)(hy:y∈V):
  uA1 V t (x*y):=by
 obtain⟨a,ha,rfl⟩:=h
 exact⟨a*y,mul_mem ha hy,mul_assoc _ _ _⟩
theorem uA1.left(h:uA1 V t x)(hy:y∈V):
  uA1 V t (y*x):=by rw[mul_comm];exact h.right hy
theorem uA1.times(h:uA1 V t x)(h':uA1 V y z):
  uA1 V (t*y) (x*z):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a*b,mul_mem ha hb,by ring⟩
theorem uA1.bound(h:uA1 V t x)(ht:t∈V):x∈V:=by
 obtain⟨c,hc,rfl⟩:=h
 exact mul_mem ht hc
theorem uA1.acv(h:uA1 V t x)(ht:t∈V.nonunits):x∈V.nonunits:=by
 obtain⟨c,hc,rfl⟩:=h
 rw[V.mem_nonunits_iff,map_mul]
 exact(mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr hc)).trans_lt ht
theorem nFU.inv(h:nFU V x):x⁻¹∈V:=by
 by_contra hh
 exact h (V.mem_nonunits_iff_or.mpr (.inr hh))
theorem nFU.ne(h:nFU V x):x≠0:=fun hx=>h (hx.symm ▸ V.nonunits.zero_mem)
theorem nFU.mul(h:nFU V x)(h':nFU V y):nFU V (x*y):=by
 intro hh
 rcases V.mem_nonunits_iff_or.mp hh with h₀|h₀
 · exact mul_ne_zero h.ne h'.ne h₀
 rw[mul_inv] at h₀
 exact h₀ (mul_mem h.inv h'.inv)
theorem nFU.one(V:ValuationSubring K):nFU V 1:=by
 rw[nFU,V.mem_nonunits_iff,map_one]
 exact lt_irrefl _
theorem nFU.pow(h:nFU V x)(n:ℕ):nFU V (x^n):=by
 induction n with
 | zero=>rw[pow_zero];exact .one _
 | succ n ih=>rw[pow_succ];exact ih.mul h
theorem nFU.of_mul(h:nFU V (x*y))(hy:y∈V):nFU V x:=
 fun hx=>h (((uA1.base _ x).right hy).acv hx)
theorem nFU.cancel(h:nFU V x)(hy:uA1 V t (x*y)):uA1 V t y:=by
 simpa only[←mul_assoc,inv_mul_cancel₀ h.ne,one_mul] using hy.left h.inv
theorem nFU.sub(h:nFU V x)(hy:y∈V.nonunits):nFU V (x-y):=by
 intro h'
 apply h
 simpa using add_mem h' hy
theorem ajV.akE(h:ajV V t x y)(ht:t∈V.nonunits)(hy:nFU V y):nFU V x:=by
 intro hx
 apply hy
 have hh:=uA1.acv h ht
 simpa only[sub_sub_cancel] using sub_mem hx hh
end
section
variable{t x y z:K}
/- IrisGaussSimple -/
section
theorem Within.value(hf:Within V f)(hx:x∈V):f.eval x∈V:=by
 rw[eval_eq_sum_range]
 exact sum_mem fun n _=>mul_mem (hf _) (pow_mem hx _)
theorem Within.diff(hf:Within V f):Within V (derivative f):=by
 intro i
 rw[coeff_derivative]
 exact mul_mem (hf _) (add_mem (natCast_mem _ _) V.one_mem)
theorem Normal.simple(h:Normal V u a)
  (hf:Within V (linear u a*f))(hx:x∈V)
  (he:uA1 V t ((linear u a*f).eval x))
  (hu:nFU V ((derivative (linear u a*f)).eval x))
  (hn:(linear u a).eval x∈V.nonunits):
  ajV V t u x:=by
 have hf':=h.cancel hf
 rw[derivative_mul,eval_add,eval_mul,eval_mul] at hu
 have h₁:=hu.sub (((uA1.base _ _).right (hf'.diff.value hx)).acv hn)
 rw[add_sub_cancel_right,uBf,derivative_C_mul,derivative_X_sub_C,mul_one,eval_C] at h₁
 rw[eval_mul,uBf,eval_mul,eval_C,eval_sub,eval_X,eval_C,
  mul_right_comm] at he
 have hh:=h₁.cancel he
 have hz:=(uA1.zero V t).minus hh
 rw[zero_sub,neg_sub] at hz
 exact hz
open Finset
variable{ι:Type}{s:Finset ι}{p q:ι→K}
theorem uBt(h:∀i∈s,Normal V (p i) (q i))
  (hf:Within V ((∏i∈s,linear (p i) (q i))*f)):Within V f:=by
 induction s using Finset.induction_on with
 | empty=>simpa using hf
 | insert i s hi ih=>
  rw[prod_insert hi,mul_assoc] at hf
  exact ih (fun j hj=>h j (mem_insert_of_mem hj))
   ((h i (mem_insert_self ..)).cancel hf)
theorem nFU.prod(h:∀i∈s,nFU V (p i)):nFU V (∏i∈s,p i):=by
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty];exact .one _
 | insert i s hi ih=>
  rw[prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih (fun j hj=>h j (mem_insert_of_mem hj)))
end
section
variable{ι:Type}{s:Finset ι}{p q:ι→K}
/- IrisGaussBranch -/
section
theorem Within.mul(hf:Within V f)(hg:Within V g):Within V (f*g):=by
 intro n
 rw[coeff_mul]
 exact sum_mem fun _ _=>mul_mem (hf _) (hg _)
theorem Within.linear(h:Normal V u a):Within V (linear u a):=by
 intro n
 cases n with
 | zero=>
  rw[←mul_one (ahk.Gauss.linear u a),uBg,show(1:K[X]).coeff 0=1 by simp,mul_one]
  exact neg_mem h.anp
 | succ n=>
  rw[←mul_one (ahk.Gauss.linear u a),uBe,show(1:K[X]).coeff (n+1)=0 by simp[coeff_one],mul_zero,sub_zero]
  apply mul_mem h.scale
  simp only[coeff_one]
  split<;>first | exact V.zero_mem | exact V.one_mem
theorem Within.product(h:∀i∈s,Within V (ahk.Gauss.linear (p i) (q i))):
  Within V (∏i∈s,ahk.Gauss.linear (p i) (q i)):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[prod_empty]
  intro n
  simp only[coeff_one]
  split<;>first | exact V.zero_mem | exact V.one_mem
 | insert i s hi ih=>
  rw[prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem kf7(h:∀i∈s,Normal V (p i) (q i))
  (hf:Within V f)(hc:f=(∏i∈s,ahk.Gauss.linear (p i) (q i))*C b)
  (hx:x∈V)(ht:t∈V.nonunits)
  (he:uA1 V t (f.eval x))(hu:nFU V ((derivative f).eval x)):
  ∃i∈s,ajV V t (p i) x:=by
 obtain rfl:=hc
 have hm:=Within.product (fun i hi=>Within.linear (h i hi))
 have hb:nFU V b:=by
  have hu':=hu
  rw[derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_C,mul_comm] at hu'
  exact hu'.of_mul (hm.diff.value hx)
 have hi:∃i∈s,(linear (p i) (q i)).eval x∈V.nonunits:=by
  by_contra! hn
  rw[eval_mul,eval_C,eval_prod] at he
  exact((nFU.prod hn).mul hb) (he.acv ht)
 obtain⟨i,hi,hi'⟩:=hi
 rw[←mul_prod_erase s (fun i=>linear (p i) (q i)) hi,mul_assoc] at hf he hu
 exact⟨i,hi,(h i hi).simple hf hx he hu hi'⟩
end
section
variable{c:K}{H:ι→K}
/- IrisGaussProject -/
section
theorem kfz(h:∀i∈s,Normal V (p i) (q i))
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i))):
  f=(∏i∈s,linear (p i) (q i))*C (b / ∏i∈s,q i):=by
 have hq:(∏i∈s,q i)≠0:=prod_ne_zero_iff.mpr (fun i hi=>(h i hi).nonzero)
 simp only[uBf,prod_mul_distrib,←map_prod]
 rw[mul_right_comm,←C_mul,mul_div_cancel₀ _ hq]
 exact hf
theorem Normal.scalar(h:∀i∈s,Normal V (p i) (q i))
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))(hw:Within V f):
  b/(∏i∈s,q i)∈V:=by
 rw[kfz h hf] at hw
 simpa using uBt h hw 0
theorem uBm(h:∀i∈s,Normal V (p i) (q i)):
  b^m*(∏i∈s,H i) =
   (b / ∏i∈s,q i)^m*(∏i∈s,q i^m*H i):=by
 have hq:(∏i∈s,q i)≠0:=prod_ne_zero_iff.mpr (fun i hi=>(h i hi).nonzero)
 rw[prod_mul_distrib,prod_pow,←mul_assoc,←mul_pow,div_mul_cancel₀ _ hq]
theorem uBk(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hh:∀i∈s, ∀a,Normal V (p i) a→a^m*H i∈V):
  b^m*(∏i∈s,H i)∈V:=by
 choose q hq using fun i=>keX V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 rw[uBm h]
 exact mul_mem (pow_mem (Normal.scalar h hf hw) _)
  (prod_mem fun i hi=>hh i hi _ (h i hi))
theorem uBl(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hh:∀i∈s, ∀a,Normal V (p i) a→a^m*H i∈V)
  (hx:x∈V)(ht:t∈V.nonunits)
  (he:uA1 V t (f.eval x))(hu:nFU V ((derivative f).eval x))
  (h₀:∀i∈s,ajV V t (p i) x→uA1 V (t^n) (H i)):
  uA1 V (t^n) (b^m*(∏i∈s,H i)):=by
 choose q hq using fun i=>keX V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 obtain⟨i,hi,hp⟩:=kf7 h hw (kfz h hf) hx ht he hu
 rw[uBm h,←mul_prod_erase s (fun i=>q i^m*H i) hi]
 exact((((h₀ i hi hp).left (pow_mem (h i hi).scale _)).right
  (prod_mem fun j hj=>hh j (mem_of_mem_erase hj) _ (hq j))).left
  (pow_mem (Normal.scalar h hf hw) _))
end
/- IrisGaussScale -/
section
theorem uBd(ha:a≠0)(hn:s.card≤n)
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i))):
  C (c*a^n)*shrink a f =
   C (c*a^(n-s.card)*b) * ∏i∈s,(Polynomial.X-C (a*p i)):=by
 rw[hf,map_mul (shrink a),uBv,_root_.map_prod]
 simp only[sy7 ha,prod_mul_distrib,prod_const]
 rw[←C_pow,←mul_assoc,←mul_assoc,←C_mul,←C_mul]
 congr 2
 rw[inv_pow,←div_eq_mul_inv]
 apply(div_eq_iff (pow_ne_zero _ ha)).mpr
 conv=>lhs;rw[←Nat.sub_add_cancel hn,pow_add]
 ring
theorem lKY(ha:a≠0)(hn:s.card≤n)
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V (C (c*a^n)*shrink a f))
  (hh:∀i∈s, ∀q,Normal V (a*p i) q→w*q^m*H i∈V):
  (c*a^(n-s.card))^m*w^s.card*(b^m * ∏i∈s,H i)∈V:=by
 have h₁:=uBk (m:=m) (H:=fun i=>w*H i)
  (uBd ha hn hf) hw (fun i hi q hq=>by
   rw[←mul_assoc,mul_comm _ w];exact hh i hi q hq)
 rw[prod_mul_distrib,prod_const] at h₁
 convert h₁ using 1
 rw[mul_pow (c*_)]
 ring
end
end
end
end
end
/- IrisGaussIntegral -/
section
variable{A K L:Type} [CommRing A][Field K][Field L][Algebra A L]
variable[Algebra A K][Algebra K L][IsScalarTower A K L]
theorem uBc{x:L}(h:∀V:ValuationSubring L,(∀a:A,algebraMap A L a∈V) →
  x∈V):IsIntegral A x:=by
 let S:=(⊥ : Subalgebra A L)
 have hx:x∈ ⨅ V:{V:ValuationSubring L // (S.toSubring:Set L)⊆V.toSubring},
   V.1.toSubring:=by
  apply Subring.mem_iInf.mpr
  intro V
  exact h V.1 (fun a=>V.2 (S.algebraMap_mem a))
 rw[iInf_valuationSubring_superset,Subring.closure_eq] at hx
 have hx':IsIntegral S x:=(mem_integralClosure_iff S L).mp hx
 exact isIntegral_trans _ hx'
theorem uA5[IsFractionRing A K][IsIntegrallyClosed A]
  {x:K}(h:∀V:ValuationSubring L,(∀a:A,algebraMap A L a∈V) →
   algebraMap K L x∈V):∃a,algebraMap A K a=x:=
 IsIntegrallyClosed.algebraMap_eq_of_integral
  ((isIntegral_algebraMap_iff (B:=L)).mp (uBc h))
end
end
section
open MvPolynomial Finset abk.Geometry baw.baA
open scoped Polynomial Classical
variable{σ k:Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable{f:MvPolynomial σ k}{g:Polynomial (MvPolynomial σ k)}{i m n:ℕ}
/- IrisGaussTag -/
section
variable{w:(σ →₀ ℕ)→ℕ}{d:σ →₀ ℕ}
def tag(w:(σ →₀ ℕ)→ℕ)(f:R₀):R₁:=
 ∑d∈f.support,Polynomial.C (monomial d (f.coeff d))*Polynomial.X^(w d)
theorem sCa{ι:Type}(s:Finset ι)(p:ι→R₁)(n:ℕ):
  (∑i∈s,p i).coeff n= ∑i∈s,(p i).coeff n:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>rw[sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem uBu(w:(σ →₀ ℕ)→ℕ)(f:R₀)(hd:d∈f.support):
  ((tag w f).coeff (w d)).coeff d=f.coeff d:=by
 rw[tag,sCa,coeff_sum,sum_eq_single_of_mem d hd]
 · rw[Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
 intro x _ hx
 rw[Polynomial.coeff_C_mul_X_pow]
 split
 · rw[coeff_monomial,ite_eq_right hx]
 rfl
theorem bGN(hf:f≠0)(w:(σ →₀ ℕ)→ℕ):tag w f≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hf
 intro h
 apply mem_support_iff.mp hd
 rw[←uBu w _ hd,h,Polynomial.coeff_zero];rfl
theorem uBz(hh:Polynomial.X^m*g=tag w f):
  ∀d∈f.support,m≤w d:=by
 intro d hd
 by_contra hn
 apply mem_support_iff.mp hd
 rw[←uBu w _ hd,←hh,Polynomial.coeff_X_pow_mul',ite_eq_right hn];rfl
abbrev anchor(σ k:Type) [Field k]:MvPolynomial σ k →ₐ[k]
  FractionRing (Polynomial (MvPolynomial σ k)):=
 IsScalarTower.toAlgHom k (MvPolynomial σ k) _
abbrev anp(σ k:Type) [Field k]:FractionRing (Polynomial (MvPolynomial σ k)):=
 algebraMap (Polynomial (MvPolynomial σ k)) _ Polynomial.X
theorem uA2(f:R₀):
  anchor σ k f=algebraMap R₁ K₁ (Polynomial.C f):=
 IsScalarTower.algebraMap_apply R₀ R₁ K₁ f
theorem uBx(σ k:Type)[Field k]:anp σ k≠0:=
 (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
theorem uBy(w:(σ →₀ ℕ)→ℕ)(f:R₀):
  algebraMap R₁ K₁ (tag w f) =
   ∑d∈f.support,anchor σ k (monomial d (f.coeff d))*(anp σ k)^(w d):=by
 simp only[tag,map_sum,map_mul,map_pow,uA2,anp]
end
/- IrisGaussTouch -/
section
abbrev singleton(j:σ) (n:ℕ):σ →₀ ℕ:=Finsupp.single j n
def bk4(w:(σ →₀ ℕ) →+ ℕ)(s:K₁):R₀ →ₐ[k] K₁:=
 aeval (fun j=>anchor σ k (MvPolynomial.X j)*s^(w (singleton j 1)))
variable{w:(σ →₀ ℕ) →+ ℕ}
theorem uBp(w:(σ →₀ ℕ) →+ ℕ)(s:K₁)(d:σ →₀ ℕ)(c:k):
  bk4 w s (monomial d c)=anchor σ k (monomial d c)*s^(w d):=by
 induction d using Finsupp.induction with
 | zero=>
  rw[map_zero,pow_zero,mul_one,monomial_zero']
  exact((bk4 w s).commutes c).trans ((anchor σ k).commutes c).symm
 | single_add j n d _ _ ih=>
  have he:w (Finsupp.single j n)=w (singleton j 1)*n:=by
   have hl:Finsupp.single j n=n•singleton j 1:=by
    ext x;by_cases h:x=j
    · subst x;simp[singleton]
    simp[singleton,h]
   rw[hl,map_nsmul,smul_eq_mul,mul_comm]
  rw[add_comm (Finsupp.single j n),monomial_add_single,map_add,he,
   map_mul,map_pow,ih,map_mul,map_pow,bk4,aeval_X,pow_add,pow_mul,mul_pow]
  ring
theorem uBn(f:R₀)(w:(σ →₀ ℕ) →+ ℕ):
  bk4 w (anp σ k) f=algebraMap R₁ K₁ (tag w f):=by
 rw[uBy]
 conv=>lhs;rw[as_sum f,map_sum]
 exact sum_congr rfl (fun i _=>uBp ..)
theorem uBq(h:∀d∈f.support,w d≤n):
  anp σ k^n*bk4 w (anp σ k)⁻¹ f =
   algebraMap R₁ K₁ (tag (fun d=>n-w d) f):=by
 rw[uBy]
 conv=>lhs;rw[as_sum f,map_sum,mul_sum]
 apply sum_congr rfl
 intro d hd
 rw[uBp,mul_left_comm,inv_pow,←pow_sub₀ (anp σ k) (uBx σ k) (h d hd)]
theorem uBo(w:(σ →₀ ℕ) →+ ℕ):
  Function.Injective (bk4 w (anp σ k)):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 by_contra h
 rw[uBn] at hf
 exact((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (bGN h w)) hf
theorem uBr(w:(σ →₀ ℕ) →+ ℕ):
  Function.Injective (bk4 w (anp σ k)⁻¹):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 by_contra h
 have hs:=uBq (f:=f) (w:=w) (n:=f.support.sup w)
  (fun _ hd=>le_sup hd)
 rw[hf,mul_zero] at hs
 exact((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (bGN h _)) hs.symm
end
/- IrisGaussCharts -/
section
def aqL(i:σ):(σ →₀ ℕ) →+ ℕ where
 toFun d:=d i
 map_zero':=rfl
 map_add' _ _:=rfl
def infinity(k:Type)[Field k](i:σ):MvPolynomial σ k →ₐ[k] FractionRing (Polynomial (MvPolynomial σ k)):=
 bk4 (aqL i) (anp σ k)⁻¹
def germ(x:σ→k):R₀ →ₐ[k] K₁:=
 (bk4 Finsupp.degree (anp σ k)).comp (around x)
theorem uA9(i j:σ):
  infinity k i (MvPolynomial.X j) =
   anchor σ k (MvPolynomial.X j)*(if i=j then (anp σ k)⁻¹ else 1):=by
 rw[infinity,bk4,aeval_X]
 simp[aqL,singleton,Finsupp.single_apply,eq_comm]
theorem uA6(x:σ→k)(i:σ):
  germ x (MvPolynomial.X i)=algebraMap k K₁ (x i)+anchor σ k (MvPolynomial.X i)*anp σ k:=by
 simp[germ,around,bk4,singleton,add_comm]
theorem uBa(k:Type)[Field k](i:σ):
  Function.Injective (infinity k i):=uBr _
theorem uA7(x:σ→k):Function.Injective (germ x):=
 (uBo Finsupp.degree).comp (f2o x)
theorem uA8{x:σ→k}(h:algebraMap R₁ K₁ g=germ x f/anp σ k^n):
  f∈afE x n:=by
 have he:Polynomial.X^n*g=tag Finsupp.degree (around x f):=by
  apply IsFractionRing.injective R₁ K₁
  rw[map_mul,map_pow,h,←uBn]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (uBx σ k))
 change around x f∈idealOfVars σ k^n
 exact(mem_pow_idealOfVars_iff ..).mpr (uBz he)
theorem uBb{i:σ}(h:algebraMap R₁ K₁ g=anp σ k^n*infinity k i f):
  degreeOf i f≤n:=by
 let m:=degreeOf i f+n
 have hu:∀d∈f.support,aqL i d≤ m:=fun _ hd=>
  (degreeOf_le_iff.mp le_rfl _ hd).trans (Nat.le_add_right ..)
 have he:Polynomial.X^(degreeOf i f)*g=tag (fun d=>m-aqL i d) f:=by
  apply IsFractionRing.injective R₁ K₁
  rw[map_mul,map_pow,h,←uBq hu,←mul_assoc]
  exact congrArg (· * infinity k i f) (pow_add (anp σ k) _ _).symm
 apply degreeOf_le_iff.mpr
 intro d hd
 have hh:degreeOf i f≤degreeOf i f+n-d i:=uBz he d hd
 have h₁:=degreeOf_le_iff.mp (le_refl (degreeOf i f)) d hd
 omega
end
/- IrisGaussLift -/
section
theorem uA4(k A K B:Type)[Field B][IsAlgClosed B][Field k][CommRing A][Field K][Algebra K B][IsIntegrallyClosed A]
  [Algebra k A][Algebra k K][Algebra A K][IsFractionRing A K][IsScalarTower k A K]
  (x:K)(h:∀(L:Type)[Field L][Algebra k L][IsAlgClosed L]
   (φ:K →ₐ[k] L)(V:ValuationSubring L),(∀a:A,φ (algebraMap A K a)∈V) →
    φ x∈V):∃a,algebraMap A K a=x:=by
 let L:=B
 let:Algebra A L:=((algebraMap K L).comp (algebraMap A K)).toAlgebra
 let:IsScalarTower A K L:=IsScalarTower.of_algebraMap_eq (fun x=>rfl)
 let:Algebra k L:=((algebraMap K L).comp (algebraMap k K)).toAlgebra
 let:IsScalarTower k K L:=IsScalarTower.of_algebraMap_eq (fun x=>rfl)
 apply uA5 (L:=L)
 exact h L (IsScalarTower.toAlgHom k K L)
theorem descend(k A K:Type)[Field k][CommRing A][Field K][IsIntegrallyClosed A]
  [Algebra k A][Algebra k K][Algebra A K][IsFractionRing A K][IsScalarTower k A K]
  (x:K)(h:∀(L:Type)[Field L][Algebra k L][IsAlgClosed L]
   (φ:K →ₐ[k] L)(V:ValuationSubring L),(∀a:A,φ (algebraMap A K a)∈V) →
    φ x∈V):∃a,algebraMap A K a=x:=by
 exact uA4 k A K (AlgebraicClosure K) x h
abbrev Ground(σ k:Type) [Field k]:=FractionRing (MvPolynomial σ k)
abbrev khf(σ k:Type) [Field k]:=
 IsScalarTower.toAlgHom k (MvPolynomial σ k) (Ground σ k)
theorem uBA(f:R₀):khf σ k f=algebraMap R₀ (Ground σ k) f:=rfl
theorem transfer{L:Type} [Field L][Algebra k L](φ:K₁ →ₐ[k] L)
  {ψ:R₀ →ₐ[k] K₁}(hψ:Function.Injective ψ):
  ∃χ:Ground σ k →ₐ[k] L, ∀f:R₀,χ (khf σ k f)=φ (ψ f):=by
 let w:Ground σ k →ₐ[k] K₁:=IsFractionRing.liftAlgHom hψ
 refine⟨φ.comp w,fun f=> ?_⟩
 rw[AlgHom.comp_apply,uBA]
 unfold w
 rw[IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
 rfl
theorem uBC{L:Type} [Field L][Algebra k L]{φ:K₁ →ₐ[k] L}
  {V:ValuationSubring L}(h:∀a:R₁,φ (algebraMap R₁ K₁ a)∈V):
  (∀c:k,algebraMap k L c∈V)∧φ (anp σ k)∈V ∧
   (∀f:R₀,φ (anchor σ k f)∈V):=by
 refine⟨fun c=> ?_,h _,fun f=> ?_⟩
 · rw[←φ.commutes,IsScalarTower.algebraMap_apply k R₁ K₁]
   exact h _
 rw[uA2]
 exact h _
end
section
variable{L:Type} [Field L][Algebra k L]{V:ValuationSubring L}
variable[Fintype σ]{x:Ground σ k}{d:σ→ℕ}
/- IrisGaussMeasure -/
section
def coord(χ:Ground σ k →ₐ[k] L)(i:σ):=χ (khf σ k (MvPolynomial.X i))
def Bound(x:Ground σ k)(d:σ→ℕ):Prop:=
 ∀(L:Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ:Ground σ k →ₐ[k] L)
  (V:ValuationSubring L),(∀c:k,algebraMap k L c∈V) →
  ∀a:σ→ L,(∀i,a i≠0)→(∀i,a i∈V)→(∀i,a i*coord χ i∈V) →
   (∏i,a i^(d i))*χ x∈V
def Order(x:Ground σ k)(z:σ→k)(m:ℕ):Prop:=
 ∀(L:Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ:Ground σ k →ₐ[k] L)
  (V:ValuationSubring L),(∀c:k,algebraMap k L c∈V) →
  ∀t∈V.nonunits,(∀i,ajV V t (coord χ i) (algebraMap k L (z i))) →
   uA1 V (t^m) (χ x)
theorem Bound.polynomial(h:Bound x d):∃f,khf σ k f=x:=by
 apply descend k R₀ (Ground σ k)
 intro L _ _ _ χ V hv
 have hc (c:k):algebraMap k L c∈V:=by
  rw[←χ.commutes,IsScalarTower.algebraMap_apply k R₀ (Ground σ k)]
  exact hv _
 have hm:=h L χ V hc (fun _=>1) (fun _=>one_ne_zero) (fun _=>V.one_mem)
  (fun i=>by rw[one_mul];exact hv _)
 simpa using hm
theorem Bound.degree(h:Bound x d)(hf:khf σ k f=x)(i:σ):
  degreeOf i f≤d i:=by
 suffices ∃g:R₁,algebraMap R₁ K₁ g=anp σ k^(d i)*infinity k i f by
  obtain⟨g,hg⟩:=this
  exact uBb hg
 apply descend k R₁ K₁
 intro L _ _ _ φ V hv
 obtain⟨hc,ht,ha⟩:=uBC hv
 obtain⟨χ,hχ⟩:=transfer φ (uBa k i)
 let t:=φ (anp σ k)
 have ht':t≠0:=(map_ne_zero_iff _ φ.injective).mpr (uBx σ k)
 let a:σ→ L:=fun j=>if i=j then t else 1
 have h₁:∀j,a j≠0:=fun j=>by unfold a;split<;>first | exact ht' | exact one_ne_zero
 have h₂:∀j,a j∈V:=fun j=>by
  unfold a;split
  · exact ht
  exact V.one_mem
 have h₃ (j:σ):a j*coord χ j∈V:=by
  rw[coord,hχ,uA9,map_mul]
  unfold a
  by_cases hj:i=j
  · rw[ite_eq_left hj,ite_eq_left hj,map_inv₀,mul_left_comm,mul_inv_cancel₀ ht',mul_one]
    exact ha _
  rw[ite_eq_right hj,ite_eq_right hj,map_one,one_mul,mul_one]
  exact ha _
 have h₄:(∏j,a j^d j)=t^(d i):=by
  rw[prod_eq_single i]
  · simp[a]
  · intro j _ hj
    simp[a,Ne.symm hj]
  simp
 have hh:=h L χ V hc a h₁ h₂ h₃
 rw[h₄,←hf,hχ] at hh
 rw[map_mul,map_pow]
 exact hh
end
/- IrisGaussOrder -/
section
theorem Order.afE{z:σ→k}(h:Order x z m)(hf:khf σ k f=x):
  f∈abk.Geometry.afE z m:=by
 suffices ∃g:R₁,algebraMap R₁ K₁ g=germ z f/anp σ k^m by
  obtain⟨g,hg⟩:=this
  exact uA8 hg
 apply descend k R₁ K₁
 intro L _ _ _ φ V hv
 obtain⟨hc,ht,ha⟩:=uBC hv
 obtain⟨χ,hχ⟩:=transfer φ (uA7 z)
 let t:=φ (anp σ k)
 have ht':t≠0:=(map_ne_zero_iff _ φ.injective).mpr (uBx σ k)
 rw[map_div₀,map_pow]
 by_cases he:t∈V.nonunits
 · have h₁ (j:σ):ajV V t (coord χ j) (algebraMap k L (z j)):=by
    rw[ajV,coord,hχ,uA6,map_add,map_mul,φ.commutes,add_sub_cancel_left]
    exact(uA1.base _ _).left (ha _)
   obtain⟨a,ha',h₂⟩:=h L χ V hc t he h₁
   rw[←hf,hχ] at h₂
   rw[h₂,mul_div_cancel_left₀ _ (pow_ne_zero m ht')]
   exact ha'
 have hx:φ (germ z f)∈V:=by
  rw[germ,AlgHom.comp_apply,uBn]
  exact hv _
 rw[div_eq_mul_inv,←inv_pow]
 exact mul_mem hx (pow_mem (nFU.inv he) _)
theorem Bound.ab6(h:Bound x d)(hx:x≠0):
  ∃f:R₀,f≠0∧(∀i,degreeOf i f≤d i) ∧
   ∀z m,Order x z m→f∈afE z m:=by
 obtain⟨f,hf⟩:=h.polynomial
 exact⟨f,fun h₀=>hx (by rw[←hf,h₀,map_zero]),h.degree hf,
  fun _ _ hu=>hu.afE hf⟩
end
end
end
section
open Polynomial Finset
open scoped Polynomial Classical
/- IrisGaussNorm -/
section
variable{F K L:Type} [Field F][Field K][Field L]
variable{f g:K[X]}{x:AdjoinRoot f}{n:ℕ}
omit [Field L] in
theorem uBh{s:Multiset L}(h:s.card=n):
  ∃p:Fin n→ L,s= ↑(List.ofFn p):=by
 subst n
 induction s using Quotient.inductionOn with | _ l
 exact⟨l.get,by rw[List.ofFn_get];rfl⟩
omit [Field L] in
theorem uBs{R:Type} [CommMonoid R](p:Fin n→ L)(g:L→R):
  (Multiset.map g ↑(List.ofFn p)).prod= ∏i,g (p i):=by
 rw[Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
 rfl
def representative(f:K[X])(x:AdjoinRoot f):K[X]:=
 (AdjoinRoot.mk_surjective x).choose
theorem mk_rep(x:AdjoinRoot f):AdjoinRoot.mk f (representative f x)=x:=
 (AdjoinRoot.mk_surjective x).choose_spec
def uBi(f:K[X])(x:AdjoinRoot f):=
 f.resultant (representative f x)/f.leadingCoeff^(representative f x).natDegree
theorem uBj(hf:Irreducible f)(hx:x≠0):uBi f x≠0:=by
 have hg:¬ f∣representative f x:=fun h=>hx ((mk_rep _).symm.trans
  (AdjoinRoot.mk_eq_zero.mpr h))
 exact div_ne_zero (resultant_ne_zero _ _ ((hf.isCoprime_or_dvd _).resolve_right hg))
  (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero))
variable[Algebra F K][Algebra F L][IsAlgClosed L]
theorem keW(hf:f≠0)(χ:K →ₐ[F] L):
  ∃τ:Fin f.natDegree→(AdjoinRoot f →ₐ[F] L),
   (∀i c,τ i (AdjoinRoot.of f c)=χ c) ∧
   f.map χ.toRingHom=C (χ f.leadingCoeff) *
    ∏i,(Polynomial.X-C (τ i (AdjoinRoot.root f))) ∧
   ∀x:AdjoinRoot f,χ (uBi f x)= ∏i,τ i x:=by
 let u:=χ.toRingHom
 have hi:Function.Injective u:=χ.injective
 have hs:=IsAlgClosed.splits (f.map u)
 have hl:=hs.natDegree_eq_card_roots.symm.trans (natDegree_map_eq_of_injective hi _)
 obtain⟨p,hp⟩:=uBh hl
 have he (i:Fin f.natDegree):eval₂ u (p i) f=0:=by
  rw[eval₂_eq_eval_map]
  apply(mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hf)).mp
  rw[hp,Multiset.mem_coe]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩
 let τ (i:Fin f.natDegree):=AdjoinRoot.liftAlgHom f χ (p i) (he i)
 refine⟨τ,fun i c=>AdjoinRoot.liftAlgHom_of ..,?_,?_⟩
 · have hh:=hs.eq_prod_roots
   rw[leadingCoeff_map_of_injective hi,hp,uBs] at hh
   simp only[τ,AdjoinRoot.liftAlgHom_root]
   exact hh
 intro x
 let g:=representative f x
 have h₁:u (f.resultant g)=u f.leadingCoeff^g.natDegree *
   ∏i,(g.map u).eval (p i):=by
  have hq:=resultant_eq_prod_eval (f.map u) (g.map u) g.natDegree natDegree_map_le hs
  rw[natDegree_map_eq_of_injective hi f,resultant_map_map,hp,uBs,
   leadingCoeff_map_of_injective hi] at hq
  exact hq
 change u (f.resultant g/f.leadingCoeff^g.natDegree)=_
 rw[map_div₀,h₁,map_pow,mul_div_cancel_left₀ _
  (pow_ne_zero _ ((map_ne_zero_iff _ hi).mpr (leadingCoeff_ne_zero.mpr hf)))]
 apply prod_congr rfl
 intro i hi
 conv=>rhs;rw[←mk_rep x]
 exact(AdjoinRoot.liftAlgHom_mk f χ (p i) (he i) g).trans
  (eval₂_eq_eval_map u) |>.symm
end
section
variable{k L:Type} [Field k][Field L][Algebra k L]
local notation "R₀" => MvPolynomial (Fin 3) k
local notation "K₀" => Ground (Fin 3) k
variable{f:Polynomial (Ground (Fin 3) k)}{r:AdjoinRoot f}
variable{x y a b D A B m n:ℕ}
/- IrisGaussBounds -/
section
def cost(α:Fin 3→ L)(a b x:ℕ):=α 1^a*α 2^b*α 0^x
structure abn(χ:K₀ →ₐ[k] L) (V:ValuationSubring L) (α:Fin 3→ L):Prop where
 base:∀c:k,algebraMap k L c∈V
 nonzero:∀i,α i≠0
 bk3:∀i,α i∈V
 position:∀i,α i*coord χ i∈V
def f3k(f:Polynomial K₀)(a b x:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(α:Fin 3→ L),abn χ V α →
  Within V (C (cost α a b x)*shrink (α 0) (f.map χ.toRingHom))
def syq(f:Polynomial K₀)(r:AdjoinRoot f)(A B D m:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(α:Fin 3→ L),abn χ V α →
  ∀τ:AdjoinRoot f →ₐ[k] L,(∀c,τ (AdjoinRoot.of f c)=χ c) →
  ∀q,Normal V (α 0*τ (AdjoinRoot.root f)) q→cost α A B D*q^m*τ r∈V
def ai3(f:Polynomial K₀)(r:AdjoinRoot f)(m:ℕ):=
 f.leadingCoeff^m*uBi f r
theorem szm(m:ℕ)(hf:Irreducible f)(hr:r≠0):
  ai3 f r m≠0:=
 mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero)) (uBj hf hr)
def gxn(x y a b D m A B:ℕ):Fin 3→ℕ:=
 ![y*D+(x-y)*m,y*A+a*m,y*B+b*m]
theorem uBB(α:Fin 3→ L):
  (∏i,α i^(gxn x y a b D m A B i)) =
   cost α a b (x-y)^m*cost α A B D^y:=by
 simp[Fin.prod_univ_three,gxn,cost,pow_add,mul_pow]
 simp only[←pow_mul]
 ring
theorem szl(hf:f≠0)(hy:f.natDegree=y)(hx:y≤x)
  (hp:f3k f a b x)(hr:syq f r A B D m):
  Bound (ai3 f r m) (gxn x y a b D m A B):=by
 intro L _ _ _ χ V hc α h₁ h₂ h₃
 have h:abn χ V α:=⟨hc,h₁,h₂,h₃⟩
 obtain⟨τ,ht,he,hn⟩:=keW hf χ
 have hy': #(univ:Finset (Fin f.natDegree))=y:=by simp[hy]
 have hh:=lKY (a:=α 0) (h₁ 0) (hy'.le.trans hx)
  (m:=m) (w:=cost α A B D) (H:=fun i=>τ i r)
  (c:=α 1^a*α 2^b) he (hp L χ V α h)
  (fun i _ q hq=>hr L χ V α h _ (ht i) q hq)
 rw[hy'] at hh
 rw[uBB,ai3,map_mul,map_pow,hn]
 exact hh
end
/- IrisGaussVisit -/
section
variable{z:Fin 3→k}{χ:K₀ →ₐ[k] L}{V:ValuationSubring L}{t:L}
structure Chart(χ:K₀ →ₐ[k] L) (V:ValuationSubring L) (t:L) (z:Fin 3→k):
  Prop where
 base:∀c:k,algebraMap k L c∈V
 positive:t∈V.nonunits
 aN9:∀i,ajV V t (coord χ i) (algebraMap k L (z i))
theorem ajV.bound{x y:L}(hx:ajV V t x y)(ht:t∈V.nonunits)(hy:y∈V):
  x∈V:=by
 simpa only[sub_add_cancel] using add_mem (uA1.bound hx (V.nonunits_le ht)) hy
theorem kf6(g:L[X]):shrink 1 g=g:=by
 ext n
 simp only[sy4,inv_one,one_pow,mul_one]
theorem kcJ(a b x:ℕ):cost (1:Fin 3→ L) a b x=1:=by simp[cost]
def kbV(f:K₀[X])(r:AdjoinRoot f)(z:Fin 3→k)(u:k)(n:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(t:L),Chart χ V t z →
  uA1 V t ((f.map χ.toRingHom).eval (algebraMap k L u)) ∧
  nFU V ((derivative (f.map χ.toRingHom)).eval (algebraMap k L u)) ∧
  ∀τ:AdjoinRoot f →ₐ[k] L,(∀c,τ (AdjoinRoot.of f c)=χ c) →
   ajV V t (τ (AdjoinRoot.root f)) (algebraMap k L u)→uA1 V (t^n) (τ r)
theorem szn{u:k}(hf:f≠0)(hp:f3k f a b x)
  (hr:syq f r A B D m)(hv:kbV f r z u n):
  Order (ai3 f r m) z n:=by
 intro L _ _ _ χ V hc t ht hz
 have h:Chart χ V t z:=⟨hc,ht,hz⟩
 obtain⟨τ,hτ,he,hn⟩:=keW hf χ
 have hs:abn χ V (1:Fin 3→ L):=by
  refine⟨hc,fun _=>one_ne_zero,fun _=>V.one_mem,?_⟩
  intro i
  rw[Pi.one_apply,one_mul]
  exact(h.aN9 i).bound ht (hc _)
 have hw:=hp L χ V 1 hs
 rw[kcJ,Pi.one_apply,kf6,map_one,one_mul] at hw
 have h₁ (i:Fin f.natDegree) (_:i∈univ) (q:L)
   (hq:Normal V (τ i (AdjoinRoot.root f)) q):
   q^m*τ i r∈V:=by
  have hh:=hr L χ V 1 hs _ (hτ i) q
   (by rw[Pi.one_apply,one_mul];exact hq)
  rwa[kcJ,one_mul] at hh
 obtain⟨h₀,hu,h₂⟩:=hv L χ V t h
 rw[ai3,map_mul,map_pow,hn]
 exact uBl he hw h₁ (hc u) ht h₀ hu (fun i _=>h₂ _ (hτ i))
end
end
end
end ahk.Gauss
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisRadialRoot -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
section
open baw baw.baA Gauss
open MvPolynomial (degreeOf)
open scoped Polynomial Classical
section
variable{k:Type} [Field k]
abbrev Pair(k:Type) [Field k]:=MvPolynomial (Fin 2) k
def uBQ(k:Type)[Field k]:Polynomial k →ₐ[k] Pair k:=
 Polynomial.aeval (MvPolynomial.X 0)
def uCi(k:Type)[Field k]:Pair k →ₐ[k] Polynomial k:=
 MvPolynomial.aeval ![Polynomial.X,0]
theorem upG(f:Polynomial k):uCi k (uBQ k f)=f:=by
 have e:(uCi k).comp (uBQ k)=AlgHom.id k _:=by
  ext
  simp only[AlgHom.comp_apply,AlgHom.id_apply,uBQ,Polynomial.aeval_X,
   uCi,MvPolynomial.aeval_X];rfl
 exact DFunLike.congr_fun e f
theorem upc{F:Pair k}(hw:degreeOf 1 F=0):uBQ k (uCi k F)=F:=by
 let g:=(uBQ k).comp (uCi k)
 let i:=AlgHom.id k (Pair k)
 apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(g.commutes c).trans (i.commutes c).symm
 intro j hj _
 change uBQ k (uCi k (MvPolynomial.X j))=MvPolynomial.X j
 rw[uCi,MvPolynomial.aeval_X]
 fin_cases j
 · exact Polynomial.aeval_X (R:=k) _
 exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem uBR(f:Polynomial k):degreeOf 0 (uBQ k f)=f.natDegree:=by
 have e:MvPolynomial.finSuccEquiv k 1 (uBQ k f) =
   f.map (MvPolynomial.C (σ:=Fin 1)):=by
  induction f using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,hp,hq,Polynomial.map_add]
  | monomial n a=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,uBQ,
    Polynomial.aeval_X,Polynomial.aeval_C,map_mul,map_pow,
    AlgEquiv.commutes,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
   rfl
 rw[←MvPolynomial.natDegree_finSuccEquiv,e,
  Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]
theorem upH{F:Pair k}(hw:degreeOf 1 F=0)
  (hp:Prime F):Prime (uCi k F):=by
 constructor
 · intro hh
   exact hp.ne_zero ((upc hw).symm.trans (by rw[hh,map_zero]))
 constructor
 · intro hh
   exact hp.not_isUnit ((upc hw) ▸ hh.map (uBQ k))
 intro a b hab
 have ht:=map_dvd (uBQ k) hab
 rw[map_mul,upc hw] at ht
 rcases hp.dvd_or_dvd ht with h|h
 · left
   have he:=map_dvd (uCi k) h
   rwa[upG] at he
 right
 have he:=map_dvd (uCi k) h
 rwa[upG] at he
end
def uBI:(Fin 2 ⊕ Fin 3) ≃ Fin 5:=
 (finSumFinEquiv.trans (Equiv.swap 0 2)).trans (Equiv.swap 1 2)
abbrev Scalar:=Ground (Fin 3) Ω
def plane:R →ₐ[Ω] Polynomial Scalar:=
 ((uCi Scalar).restrictScalars Ω).comp (dIt uBI Ω)
variable{F G:R}
theorem uBJ(i:Fin 2)(F:R):
  degreeOf i (dIt uBI Ω F)=degreeOf (uBI (.inl i)) F:=by
 rw[MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup]
 exact uoY uBI (fun m=>m i) F
theorem uBK(h:degreeOf 2 F=0):
  degreeOf 1 (dIt uBI Ω F)=0:=by rw[uBJ];exact h
theorem mgy(h:degreeOf 2 F=0):(plane F).natDegree=bbi F:=by
 change (uCi Scalar (dIt uBI Ω F)).natDegree=_
 rw[←uBR,upc (uBK h),uBJ]
 rfl
theorem uB1(hw:degreeOf 2 F=0)(hy:0<bbi F):
  Ideal.span {dIt uBI Ω F}≠ ⊤ := by
 intro hh
 have hu:=(Ideal.span_singleton_eq_top.mp hh).map (uCi Scalar)
 exact(Nat.ne_of_gt hy) ((mgy hw).symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
theorem lX7(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<bbi F):
  Prime (plane F):=by
 have ht:=(usV uBI hp (uB1 hw hy)
  (Ideal.mem_span_singleton_self _)).1
 have hn:=(map_ne_zero_iff _ (fyV uBI Ω)).mpr hp.ne_zero
 exact upH (uBK hw) ((Ideal.span_singleton_prime hn).mp ht)
theorem uBY(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<bbi F)
  (hg:degreeOf 2 G=0)(he:plane F∣plane G):F∣G:=by
 apply fyX uBI hp (uB1 hw hy) (Ideal.mem_span_singleton_self _)
 have hh:=map_dvd (uBQ Scalar) he
 change uBQ Scalar (uCi Scalar (dIt uBI Ω F))∣uBQ Scalar (uCi Scalar (dIt uBI Ω G)) at hh
 rwa[upc (uBK hw),upc (uBK hg)] at hh
end
/- IrisRadialUnpack -/
section
open MvPolynomial Finset Gauss
open scoped Classical
variable{i:Fin 5}{F:R}{n:ℕ}{d:Fin 5 →₀ ℕ}
def unpack(i:Fin 5):R →ₐ[Ω] Polynomial R:=
 aeval (fun j=>if j=i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem uCl(hw:degreeOf i F=0):unpack i F=Polynomial.C F:=by
 apply MvPolynomial.hom_congr_vars (f₁:=(unpack i).toRingHom)
  (f₂:=(Polynomial.C:R →+* Polynomial R)) (p₁:=F) _ _ rfl
 · ext c:1
   exact(unpack i).commutes c
 intro j hj _
 have h:j≠i:=by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
 change unpack i (MvPolynomial.X j)=Polynomial.C (MvPolynomial.X j)
 rw[unpack,aeval_X,ite_eq_right h]
theorem khh(i:Fin 5)(F:R):
  (unpack i F).eval (MvPolynomial.X i)=F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[uCl (degreeOf_C _ _),Polynomial.eval_C]
 | add f g hf hg=>rw[map_add,Polynomial.eval_add,hf,hg]
 | mul_X f j hf=>
  rw[map_mul,Polynomial.eval_mul,hf,unpack,aeval_X]
  split
  · subst j;rw[Polynomial.eval_X]
  rw[Polynomial.eval_C]
theorem uCm(i:Fin 5)(d:Fin 5 →₀ ℕ)(c:Ω):
  unpack i (monomial d c) =
   Polynomial.C (monomial (d.erase i) c)*Polynomial.X^(d i):=by
 by_cases h:c=0
 · rw[h,map_zero,map_zero,map_zero,map_zero,zero_mul]
 have he:d=d.erase i+Finsupp.single i (d i):=by
  ext j;by_cases hj:j=i
  · subst j;simp
  simp[Finsupp.erase_ne hj,hj]
 have hw:degreeOf i (monomial (d.erase i) c)=0:=by
  rw[degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
 conv_lhs=>rw[he,monomial_add_single,map_mul,uCl hw,map_pow,unpack,aeval_X,ite_eq_left rfl]
theorem szu(h:d∈((unpack i F).coeff n).support):
  ∃e∈F.support,e i=n∧d=e.erase i:=by
 by_contra! hc
 apply mem_support_iff.mp h
 conv_lhs=>rw[as_sum F,map_sum,sCa,coeff_sum]
 refine sum_eq_zero (fun e he=> ?_)
 rw[uCm,Polynomial.coeff_C_mul_X_pow]
 split
 next h=>
  rw[coeff_monomial,ite_eq_right]
  exact(hc e he h.symm).symm
 rfl
theorem bcf(i:Fin 5)(F:R)(n:ℕ):
  degreeOf i ((unpack i F).coeff n)=0:=by
 rw[degreeOf_eq_sup]
 apply Nat.eq_zero_of_le_zero
 apply Finset.sup_le
 intro d hd
 obtain⟨e,_,_,rfl⟩:=szu hd
 exact Finsupp.erase_same.le
theorem bcg(i:Fin 5)(F:R):(unpack i F).natDegree≤degreeOf i F:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 by_contra hc
 obtain⟨d,hd⟩:=support_nonempty.mpr hc
 obtain⟨e,he,rfl,_⟩:=szu hd
 exact hn.not_ge (monomial_le_degreeOf i he)
end
/- IrisRadialQuotient -/
section
open baw.baA Gauss
open MvPolynomial (aeval degreeOf)
open scoped Classical Polynomial
variable{F G:R}
abbrev Root(F:R):=AdjoinRoot (plane F)
def residue(F:R):R →+* Root F:=
 (AdjoinRoot.mk (plane F)).comp plane.toRingHom
def vertical(F:R):R →+* Polynomial (Root F):=
 (Polynomial.mapRingHom (residue F)).comp (unpack 2).toRingHom
theorem aJ2(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<bbi F)
  (hg:degreeOf 2 G=0)(he:residue F G=0):F∣G:=
 uBY hp hw hy hg (AdjoinRoot.mk_eq_zero.mp he)
theorem bcm(F:R)(hw:degreeOf 2 G=0):
  vertical F G=Polynomial.C (residue F G):=by
 change (unpack 2 G).map _=_
 rw[uCl hw,Polynomial.map_C]
theorem bck(F G:R)(i:ℕ):
  (vertical F G).coeff i=residue F ((unpack 2 G).coeff i):=by
 change ((unpack 2 G).map _).coeff i=_
 rw[Polynomial.coeff_map]
theorem bcl(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<bbi F)
  (he:vertical F G=0):F∣G:=by
 have hd:Polynomial.C F∣unpack 2 G:=by
  apply(Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply aJ2 hp hw hy (bcf ..)
  rw[←bck,he,Polynomial.coeff_zero]
 have hv:=Polynomial.eval_dvd (x:=MvPolynomial.X 2) hd
 rwa[Polynomial.eval_C,khh] at hv
def initial(i:Fin 3):Scalar:=khf (Fin 3) Ω (MvPolynomial.X i)
theorem uB0(i:Fin 2):plane (MvPolynomial.X (uBI (.inl i))) =
  (![Polynomial.X,0]:Fin 2→ Polynomial Scalar) i:=by
 change uCi Scalar (dIt uBI Ω (MvPolynomial.X (uBI (.inl i))))=_
 rw[tTz,uCi,MvPolynomial.aeval_X]
theorem uBW(i:Fin 3):plane (MvPolynomial.X (uBI (.inr i))) =
  Polynomial.C (initial i):=by
 change uCi Scalar (dIt uBI Ω (swV uBI Ω i))=_
 rw[tTA,AlgHom.commutes];rfl
theorem kfh(i:Fin 5):plane (MvPolynomial.X i) =
  ![Polynomial.C (initial 0),Polynomial.X,0,Polynomial.C (initial 1),Polynomial.C (initial 2)] i:=by
 fin_cases i
 · exact uBW 0
 · exact uB0 0
 · exact uB0 1
 · exact uBW 1
 exact uBW 2
variable{L:Type} [Field L][Algebra Ω L]
def row(χ:Scalar →ₐ[Ω] L)(u w:L):Fin 5→ L:=
 ![Gauss.coord χ 0,u,w,Gauss.coord χ 1,Gauss.coord χ 2]
theorem uBZ(χ:Scalar →ₐ[Ω] L)(u:L)(G:R):
  ((plane G).map χ.toRingHom).eval u=aeval (row χ u 0) G:=by
 induction G using MvPolynomial.induction_on with
 | C c=>
  rw[MvPolynomial.aeval_C]
  change ((plane (algebraMap Ω R c)).map _).eval _=_
  rw[plane.commutes]
  change ((Polynomial.C (algebraMap Ω Scalar c)).map _).eval _=_
  rw[Polynomial.map_C,Polynomial.eval_C];exact χ.commutes c
 | add f g hf hg=>rw[map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg,map_add]
 | mul_X f i hf=>
  rw[map_mul,Polynomial.map_mul,Polynomial.eval_mul,hf,map_mul,MvPolynomial.aeval_X,kfh]
  fin_cases i<;>simp[row,initial,Gauss.coord]
theorem uCb(χ:Scalar →ₐ[Ω] L)(τ:Root F →ₐ[Ω] L)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)(G:R):
  τ (residue F G)=aeval (row χ (τ (AdjoinRoot.root (plane F))) 0) G:=by
 rw[←uBZ]
 change τ (AdjoinRoot.mk (plane F) (plane G))=_
 generalize plane G=f
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
   Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
   Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  congr 1;exact ht c
end
/- IrisRadialScale -/
section
open baw.baA Gauss MvPolynomial
open scoped Classical
variable{F:R}{d w a b i:ℕ}
def d4n(F:R)(d w a b:ℕ):Prop:=
 ∀e∈F.support,e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧e 3≤a∧e 4≤b
theorem kcS(hw:degreeOf 2 F=0):
  d4n F (bbh F) (bbi F) (bbf F) (bbg F):=by
 intro e he
 have h:e 2=0:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le e he)
 refine⟨Finset.le_sup (f:=fsQ slots) he,?_,monomial_le_degreeOf 3 he,monomial_le_degreeOf 4 he⟩
 rw[h,mul_zero,add_zero]
 exact monomial_le_degreeOf 1 he
theorem kcT{H:Flow.Raw}(hf:Flow.ajh H d w a b):
  d4n (Flow.bb4 H) d w a b:=by
 intro e he
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hf e (by rwa[Flow.swn] at he)
 exact⟨by omega,by omega,h₄,h₅⟩
theorem d4n.bound(h:d4n F d w a b):degreeOf 2 F≤w/2:=by
 rw[degreeOf_le_iff]
 intro e he
 have:=(h e he).2.1
 omega
theorem d4n.khg(h:d4n F d w a b):
  d4n ((unpack 1 F).coeff i) (d-i) (w-i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=szu he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠1),
  Finsupp.erase_ne (by decide:(2:Fin 5)≠1),Finsupp.erase_ne (by decide:(3:Fin 5)≠1),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠1)]
 exact⟨by omega,by omega,h₃,h₄⟩
theorem d4n.szt(h:d4n F d w a b):
  d4n ((unpack 2 F).coeff i) (d-i) (w-2*i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=szu he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(1:Fin 5)≠2),Finsupp.erase_ne (by decide:(3:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠2)]
 exact⟨by omega,by omega,h₃,h₄⟩
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{α:Fin 3→ L}{q v:L}
theorem d4n.scale(h:d4n F d w a b)(hc:abn χ V α)
  (hq:q∈V)(hv:q*(α 0*v)∈V):
  Gauss.cost α a b d*q^w*aeval (row χ v 0) F∈V:=by
 rw[as_sum F,map_sum,Finset.mul_sum]
 apply V.sum_mem
 intro e he
 obtain⟨h₀,h₁,h₂,h₃⟩:=h e he
 obtain⟨d',hd⟩:=Nat.exists_eq_add_of_le (by omega:e 0+e 1≤d)
 obtain⟨w',hw⟩:=Nat.exists_eq_add_of_le (by omega:e 1≤w)
 obtain⟨a',ha⟩:=Nat.exists_eq_add_of_le h₂
 obtain⟨b',hb⟩:=Nat.exists_eq_add_of_le h₃
 have hh:algebraMap Ω L (F.coeff e) *
   ((α 0*Gauss.coord χ 0)^e 0*(q*(α 0*v))^e 1*(0:L)^e 2 *
    (α 1*Gauss.coord χ 1)^e 3*(α 2*Gauss.coord χ 2)^e 4) *
   (α 0^d'*q^w'*α 1^a'*α 2^b')∈V:=by
  exact mul_mem (mul_mem (hc.base _) (mul_mem (mul_mem (mul_mem
   (mul_mem (pow_mem (hc.position 0) _) (pow_mem hv _)) (pow_mem V.zero_mem _))
   (pow_mem (hc.position 1) _)) (pow_mem (hc.position 2) _)))
   (mul_mem (mul_mem (mul_mem (pow_mem (hc.bk3 _) _) (pow_mem hq _))
    (pow_mem (hc.bk3 _) _)) (pow_mem (hc.bk3 _) _))
 rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_five]
 change Gauss.cost α a b d*q^w*(algebraMap Ω L (F.coeff e) *
  (Gauss.coord χ 0^e 0*v^e 1*(0:L)^e 2*Gauss.coord χ 1^e 3*Gauss.coord χ 2^e 4))∈V
 convert hh using 1
 simp only[Gauss.cost,hd,hw,ha,hb,pow_add,mul_pow]
 ring
end
section
open baw.baA Gauss
/- IrisRadialCaps -/
section
open MvPolynomial (aeval degreeOf)
open Polynomial (C)
open scoped Classical
variable{F Q:R}{d w a b i:ℕ}
variable{L:Type} [Field L]
theorem sy0{α:Fin 3→ L}{q:L}(hα:α 0≠0)(hq:q≠0)
  (hi:i≤d)(hj:2*i≤w):
  Gauss.cost α a b d*q^w*(α 0*q^2)⁻¹^i =
   Gauss.cost α a b (d-i)*q^(w-2*i):=by
 simp only[Gauss.cost,pow_sub₀ _ hα hi,pow_sub₀ _ hq hj,
  pow_mul,mul_inv,mul_pow,inv_pow]
 ring
variable[Algebra Ω L]{χ:Scalar →ₐ[Ω] L}{V:ValuationSubring L}
variable{α:Fin 3→ L}{q:L}{τ:Root F →ₐ[Ω] L}
theorem uB2(χ:Scalar →ₐ[Ω] L)(F:R):(plane F).map χ.toRingHom =
  (unpack 1 F).map (aeval (row χ 0 0)).toRingHom:=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[uCl (MvPolynomial.degreeOf_C _ _),Polynomial.map_C]
  change (plane (algebraMap Ω R c)).map _=C (aeval _ (algebraMap Ω R c))
  rw[plane.commutes,AlgHom.commutes]
  change (C (algebraMap Ω Scalar c)).map _=_
  rw[Polynomial.map_C];exact congrArg C (χ.commutes c)
 | add f g hf hg=>rw[map_add,map_add,Polynomial.map_add,Polynomial.map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,Polynomial.map_mul,Polynomial.map_mul,hf,kfh,
   unpack,MvPolynomial.aeval_X]
  congr 1
  fin_cases i<;>simp[row,initial,Gauss.coord]
theorem kfi(hw:degreeOf 2 F=0):
  f3k (plane F) (bbf F) (bbg F) (bbh F):=by
 intro L _ _ χ V α hc i
 rw[Polynomial.coeff_C_mul,sy4,uB2,Polynomial.coeff_map]
 by_cases hi:i≤bbh F
 · have h:=((kcS hw).khg (i:=i)).scale hc V.one_mem
    (v:=0) (by rw[mul_zero,mul_zero];exact V.zero_mem)
   rw[one_pow,mul_one,Gauss.cost,pow_sub₀ _ (hc.nonzero 0) hi] at h
   rw[Gauss.cost,inv_pow]
   change _*(aeval (row χ 0 0) _*_)∈V
   rw[mul_comm (aeval (row χ 0 0) _),←mul_assoc,mul_assoc (_*_) (α 0^_)]
   exact h
 have hh:degreeOf 1 F≤bbh F:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(kcS hw e he).1
  omega
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt
  (((bcg 1 F).trans hh).trans_lt (lt_of_not_ge hi)),map_zero,zero_mul,mul_zero]
 exact V.zero_mem
theorem d4n.mJ1(h:d4n Q d w a b)(hc:abn χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  Gauss.cost α a b d*q^w*τ (residue F Q)∈V:=by
 rw[uCb χ τ ht]
 exact h.scale hc hq.scale hq.anp
theorem d4n.uCd(h:d4n Q d w a b)(hc:abn χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  Within V (C (Gauss.cost α a b d*q^w) *
   shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)):=by
 intro i
 rw[Polynomial.coeff_C_mul,sy4,Polynomial.coeff_map,bck]
 by_cases he:(unpack 2 Q).coeff i=0
 · rw[he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
 obtain⟨e,he'⟩:=MvPolynomial.support_nonempty.mpr he
 obtain⟨g,hg,hgi,_⟩:=szu he'
 obtain⟨h₀,h₁,_⟩:=h g hg
 rw[mul_comm (τ.toRingHom _),←mul_assoc,
  sy0 (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
 exact(h.szt (i:=i)).mJ1 hc ht hq
end
/- IrisRadialTrim -/
section
open Polynomial (C)
open scoped Classical
variable{F Q D N:R}{d w A B x y a b j r:ℕ}
variable{L:Type} [Field L]
theorem sy3{α:Fin 3→ L}{q z u:L}
  (hx:0<x)(hy:0<y)(a b:ℕ):
  (Gauss.cost α a b (x-1)*q^(y-1)*z)*((α 0*q^2)*u) =
  Gauss.cost α a b x*q^(y+1)*(z*u):=by
 have h₀:α 0^x=α 0^(x-1)*α 0:=by rw[←pow_succ,Nat.sub_add_cancel hx]
 have h₁:q^(y+1)=q^(y-1)*q^2:=by rw[←pow_add,show y-1+2=y+1 by omega]
 rw[Gauss.cost,Gauss.cost,h₀,h₁]
 ring
theorem sy2(α:Fin 3→ L)(q z u:L)(A B d w a b x y r:ℕ):
  (Gauss.cost α a b x*q^y*z)^r*(Gauss.cost α A B d*q^w*u) =
  Gauss.cost α (A+a*r) (B+b*r) (d+x*r)*q^(w+y*r)*(z^r*u):=by
 simp only[Gauss.cost,pow_add,pow_mul,mul_pow]
 ring
structure Balance(F N D:R) (x y a b:ℕ) (G:Root F):Prop where
 positive:0<y
 ordered:y≤x
 top:d4n N x (y+1) a b
 aLs:d4n D (x-1) (y-1) a b
 equation:residue F D*G= -residue F N
variable{G:Root F}{Q':Polynomial (Root F)}
theorem Balance.cap(p:Balance F N D x y a b G)(h:d4n Q d w A B)
  (hf:vertical F Q=(Polynomial.X-C G)^j*Q')(hi:j≤d)(hj:2*j≤w)
  (hn:Q'.natDegree≤j+r):
  syq (plane F) (residue F D^r*Q'.eval G)
   (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r):=by
 intro L _ _ χ V α hc τ ht q hq
 have hb:=p.aLs.mJ1 hc ht hq
 have hb':(Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
   ((α 0*q^2)*τ G)∈V:=by
  rw[sy3 (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
   map_neg,mul_neg]
  exact neg_mem (p.top.mJ1 hc ht hq)
 have he:=h.uCd hc ht hq
 rw[hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
  Polynomial.map_X,Polynomial.map_C] at he
 have hu:=uBw (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
  he (Polynomial.natDegree_map_le.trans hn) hb hb'
 rw[sy0 (hc.nonzero 0) hq.nonzero hi hj,
  Polynomial.eval_map_apply,sy2] at hu
 rw[map_mul,map_pow]
 exact hu
end
end
end ahk.Geo.ahm
/- IrisRadialNear -/
section
namespace ahk.Gauss
open abk.Geometry MvPolynomial
open scoped Classical
variable{σ k L:Type} [Field k][Field L][Algebra k L]
variable{V:ValuationSubring L}{a b c d t:L}
theorem ajV.add(ha:ajV V t a b)(hc:ajV V t c d):ajV V t (a+c) (b+d):=by
 unfold ajV
 rw[add_sub_add_comm]
 exact uA1.sum ha hc
theorem ajV.mul(ha:ajV V t a b)(hc:ajV V t c d)(hb:b∈V)(h:c∈V):
  ajV V t (a*c) (b*d):=by
 unfold ajV
 rw[show a*c-b*d=(a-b)*c+b*(c-d) by ring]
 exact(uA1.right ha h).sum (uA1.left hc hb)
theorem uBS(h:∀c:k,algebraMap k L c∈V){x:k}(hx:x≠0):
  nFU V (algebraMap k L x):=by
 intro he
 rcases V.mem_nonunits_iff_or.mp he with he|he
 · exact hx ((map_eq_zero_iff _ (algebraMap k L).injective).mp he)
 exact he (by rw[←map_inv₀];exact h _)
structure Approx(V:ValuationSubring L) (t:L) (x:σ→ L) (z:σ→k):Prop where
 base:∀c:k,algebraMap k L c∈V
 positive:t∈V.nonunits
 aN9:∀i,ajV V t (x i) (algebraMap k L (z i))
variable{x:σ→ L}{z:σ→k}{F:MvPolynomial σ k}{n:ℕ}
theorem Approx.eval(h:Approx V t x z)(F:MvPolynomial σ k):
  ajV V t (aeval x F) (algebraMap k L (aeval z F)):=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[aeval_C,aeval_C,Algebra.algebraMap_self_apply,ajV,sub_self]
  exact uA1.zero _ _
 | add f g hf hg=>rw[map_add,map_add,map_add];exact hf.add hg
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,aeval_X,aeval_X]
  exact hf.mul (h.aN9 i) (h.base _) ((h.aN9 i).bound h.positive (h.base _))
theorem Approx.akE(h:Approx V t x z)(hf:aeval z F≠0):nFU V (aeval x F):=
 (h.eval F).akE h.positive (uBS h.base hf)
theorem Approx.low(h:Approx V t x z)(hf:aeval z F=0):uA1 V t (aeval x F):=by
 have h':=h.eval F
 rwa[ajV,hf,map_zero,sub_zero] at h'
theorem Approx.order(h:Approx V t x z)(hf:F∈afE z n):
  uA1 V (t^n) (aeval x F):=by
 induction n generalizing F with
 | zero=>
  rw[pow_zero]
  exact⟨_,(h.eval F).bound h.positive (h.base _),(one_mul _).symm⟩
 | succ n ih=>
  rw[anC,pow_succ,←anC] at hf
  rw[pow_succ]
  refine Submodule.mul_induction_on (C:=fun f=>uA1 V (t^n*t) (aeval x f)) hf
   (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
  · rw[map_mul];exact(ih ha).times (h.low (afF.mp hb))
  rw[map_add];exact ha.sum hb
end ahk.Gauss
end
/- IrisRadialBranch -/
section
namespace ahk.Geo.ahm
open baw.baA Gauss MvPolynomial
open scoped Classical
variable{F Q:R}{z:Fin 5→Ω}
theorem uBX(F:R):plane (pderiv 1 F)=(plane F).derivative:=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[pderiv_C,map_zero]
  change 0=(plane (algebraMap Ω R c)).derivative
  rw[plane.commutes]
  exact Polynomial.derivative_C.symm
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
   map_mul,Polynomial.derivative_mul]
  have hh:plane (pderiv 1 (MvPolynomial.X i))=(plane (MvPolynomial.X i)).derivative:=by
   fin_cases i<;>simp[pderiv_X,kfh]
  rw[hh];ring
theorem kcQ(hw:degreeOf 2 F=0)(i:Fin 5):degreeOf 2 (pderiv i F)=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[degreeOf_le_iff]
 intro e he
 have h:=degreeOf_le_iff.mp hw.le _ (rqz he)
 simp only[Finsupp.add_apply] at h
 omega
def d4o(z:Fin 5→Ω):Fin 3→Ω:= ![z 0,z 3,z 4]
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{t u w w':L}
theorem uCc(χ:Scalar →ₐ[Ω] L)(u w w':L)(hw:degreeOf 2 F=0):
  aeval (row χ u w) F=aeval (row χ u w') F:=by
 let f:=aeval (R:=Ω) (row χ u w)
 let g:=aeval (R:=Ω) (row χ u w')
 apply MvPolynomial.hom_congr_vars (f₁:=f.toRingHom) (f₂:=g.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(f.commutes c).trans (g.commutes c).symm
 intro i hi _
 change aeval (R:=Ω) (row χ u w) (MvPolynomial.X i) =
  aeval (R:=Ω) (row χ u w') (MvPolynomial.X i)
 rw[aeval_X,aeval_X]
 fin_cases i<;>first | rfl | exact(mem_vars_iff_degreeOf_ne_zero.mp hi hw).elim
theorem uBD(h:Chart χ V t (d4o z))
  (hu:ajV V t u (algebraMap Ω L (z 1)))(hw:ajV V t w (algebraMap Ω L (z 2))):
  Approx V t (row χ u w) z:=by
 refine⟨h.base,h.positive,?_⟩
 intro i
 fin_cases i
 · exact h.aN9 0
 · exact hu
 · exact hw
 · exact h.aN9 1
 exact h.aN9 2
theorem uB3(hw:degreeOf 2 F=0)(hz:aeval z F=0)
  (hd:aeval z (pderiv 1 F)≠0)(h:Chart χ V t (d4o z)):
  uA1 V t ((Polynomial.map χ.toRingHom (plane F)).eval (algebraMap Ω L (z 1))) ∧
  nFU V ((Polynomial.map χ.toRingHom (plane F)).derivative.eval (algebraMap Ω L (z 1))):=by
 have hp:=uBD (u:=algebraMap Ω L (z 1)) (w:=algebraMap Ω L (z 2)) h
  (by rw[ajV,sub_self];exact .zero _ _) (by rw[ajV,sub_self];exact .zero _ _)
 rw[uBZ,uCc _ _ _ (algebraMap Ω L (z 2)) hw,Polynomial.derivative_map,←uBX,
  uBZ,uCc _ _ _ (algebraMap Ω L (z 2)) (kcQ hw 1)]
 exact⟨hp.low hz,hp.akE hd⟩
end ahk.Geo.ahm
end
namespace ahk.Gauss
/- IrisRadialShift -/
section
open Polynomial Finset
open scoped Classical Polynomial
variable{R S:Type} [CommRing R][CommRing S]{D N:R}
variable{P:Polynomial R}{k:ℕ}
def shift(k:ℕ)(D N:R)(P:Polynomial R):=
 ∑i∈range (k+1),C (P.coeff i*D^(k-i))*(Polynomial.X-C N)^i
theorem uCe(D N:R)(h:P.natDegree≤k):
  (shift k D N P).comp (C D*Polynomial.X+C N)=C (D^k)*P:=by
 rw[shift,Polynomial.sum_comp]
 conv_rhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw[mul_comp,C_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
  mul_pow,←C_pow,←mul_assoc,←C_mul,mul_assoc,←pow_add,
  Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm (P.coeff i),
  map_mul,mul_assoc]
theorem uCf(D N u:R)(h:P.natDegree≤k):
  (shift k D N P).eval (D*u+N)=D^k*P.eval u:=by
 have hh:=congrArg (Polynomial.eval u) (uCe D N h)
 rwa[eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,eval_mul,eval_C] at hh
theorem alw(f:R →+* S)(D N:R)(k:ℕ)(P:Polynomial R):
  (shift k D N P).map f=shift k (f D) (f N) (P.map f):=by
 simp only[shift,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_sub,Polynomial.map_X,coeff_map,_root_.map_mul,_root_.map_pow]
variable{K:Type} [Field K]{b u d:K}{f g:Polynomial K}{j:ℕ}
theorem mWW(hd:d≠0)(hu:d*u= -b)(hf:f=(Polynomial.X-C u)^j*g)
  (hk:f.natDegree≤k):
  shift k d b f =
   Polynomial.X^j*(C (d^k*d⁻¹^j)*g.comp (C d⁻¹*Polynomial.X+C u)):=by
 let t:Polynomial K:=C d⁻¹*Polynomial.X+C u
 have ht:(C d*Polynomial.X+C b).comp t=Polynomial.X:=by
  rw[add_comp,mul_comp,C_comp,X_comp,C_comp]
  unfold t
  rw[mul_add,←mul_assoc,←C_mul,mul_inv_cancel₀ hd,map_one,one_mul,←C_mul,
   hu,map_neg,add_assoc,neg_add_cancel,add_zero]
 have hs:=congrArg (fun P:Polynomial K=>P.comp t) (uCe d b hk)
 simp only[comp_assoc,ht,comp_X] at hs
 rw[hs,hf,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
 unfold t
 rw[add_sub_cancel_right,mul_pow,←C_pow,map_mul]
 ring
end
/- IrisRadialDerive -/
section
open Finset
open scoped Classical
variable{k A L:Type} [CommRing k][CommRing A][CommRing L][Algebra k A]
variable{δ:Derivation k A A}{F J a:A}{j i:ℕ}{φ:A →+* L}
def uB5(δ:Derivation k A A):ℕ→(A →ₗ[k] A)
 | 0=>LinearMap.id
 | j+1=>(uB5 δ j).comp δ.toLinearMap
theorem uCa(δ:Derivation k A A)(j:ℕ)(a:A):
  uB5 δ (j+1) a=uB5 δ j (δ a):=by rfl
theorem uB6(h:δ F=0)(ha:F∣a)(j:ℕ):F∣uB5 δ j a:=by
 induction j generalizing a with
 | zero=>exact ha
 | succ j ih=>
  rw[uCa]
  apply ih
  obtain⟨b,rfl⟩:=ha
  rw[Derivation.leibniz,h,smul_eq_mul,smul_zero,add_zero]
  exact dvd_mul_right _ _
theorem uB7(δ:Derivation k A A)(h:φ J=0)(a:A)(j:ℕ):
  φ (uB5 δ j (a*J^j))=φ a*(j.factorial:L)*(φ (δ J))^j:=by
 induction j generalizing a with
 | zero=>simp[uB5]
 | succ j ih=>
  have e:δ (a*J^(j+1))=(a*((j+1:ℕ):A)*δ J+J*δ a)*J^j:=by
   rw[Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,nsmul_eq_mul,pow_succ]
   ring
  rw[uCa,e,ih,map_add,map_mul,map_mul,map_mul,map_natCast,h,zero_mul,
   add_zero,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring
theorem uB8(δ:Derivation k A A)(h:φ J=0)(a:A)(hl:j< i):
  φ (uB5 δ j (a*J^i))=0:=by
 rw[show a*J^i=a*J^(i-j)*J^j by rw[mul_assoc,←pow_add,Nat.sub_add_cancel hl.le],
  uB7 δ h,map_mul,map_pow,h,zero_pow (by omega:i-j≠0),mul_zero,zero_mul,zero_mul]
theorem uB9(h:φ J=0)(hf:φ F=0)(hd:δ F=0)
  {P:Polynomial A}(hl:∀i<j,F∣P.coeff i):
  φ (uB5 δ j (P.eval J))=φ (P.coeff j)*(j.factorial:L)*(φ (δ J))^j:=by
 rw[Polynomial.eval_eq_sum_range' (by omega:P.natDegree<P.natDegree+j+1),
  map_sum,map_sum,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
 · exact uB7 δ h _ _
 intro i _ hi
 rcases lt_or_gt_of_ne hi with hm|hm
 · have hh:=map_dvd φ (uB6 hd (dvd_mul_of_dvd_left (hl i hm) (J^i)) j)
   rwa[hf,zero_dvd_iff] at hh
 exact uB8 δ h _ hm
end
end ahk.Gauss
namespace ahk.Geo.ahm
section
open Gauss MvPolynomial
open scoped Classical
/- IrisRadialTangent -/
section
variable{D N F Q J:R}{k i j:ℕ}
theorem uCh{K:Type} [Field K]{b u d:K}
  {f g:Polynomial K}(hd:d≠0)(hu:d*u= -b)
  (hf:f=(Polynomial.X-Polynomial.C u)^j*g)
  (hk:f.natDegree≤k)(hj:j≤k):
  (∀i<j,(shift k d b f).coeff i=0) ∧
  (shift k d b f).coeff j=d^(k-j)*g.eval u:=by
 rw[mWW hd hu hf hk]
 constructor
 · intro i hi
   rw[Polynomial.coeff_X_pow_mul',ite_eq_right hi.not_ge]
 rw[Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
  Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
  Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_zero,
  zero_add,Polynomial.eval_C,inv_pow,←pow_sub₀ _ hd hj]
def uBG:R →+* R:=(Polynomial.evalRingHom 0).comp (unpack 2).toRingHom
theorem uBH(hw:degreeOf 2 F=0):uBG F=F:=by
 change (unpack 2 F).eval 0=_
 rw[uCl hw,Polynomial.eval_C]
theorem erased(F:R):degreeOf 2 (uBG F)=0:=by
 change degreeOf 2 ((unpack 2 F).eval 0)=0
 rw[←Polynomial.coeff_zero_eq_eval_zero,bcf]
theorem uCg(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)
  (k:ℕ)(Q:R)(i:ℕ):degreeOf 2 ((shift k D N (unpack 2 Q)).coeff i)=0:=by
 have hm:(unpack 2 Q).map uBG=unpack 2 Q:=by
  ext j
  rw[Polynomial.coeff_map,uBH (bcf ..)]
 have he:=erased ((shift k D N (unpack 2 Q)).coeff i)
 rwa[←Polynomial.coeff_map,alw,hm,uBH hd,uBH hn] at he
def tangent(F:R):Derivation Ω R R:=
 pderiv 3 F•pderiv 4-pderiv 4 F•pderiv 3
theorem srF(F Q:R):
  tangent F Q=pderiv 3 F*pderiv 4 Q-pderiv 4 F*pderiv 3 Q:=by
 simp only[tangent,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
theorem uCj(F:R):tangent F F=0:=by rw[srF,mul_comm,sub_self]
def uBL(F:R)(u:Root F):R →+* Root F:=
 (Polynomial.evalRingHom u).comp (vertical F)
theorem uBN(u:Root F)(hw:degreeOf 2 Q=0):uBL F u Q=residue F Q:=by
 change (vertical F Q).eval u=_
 rw[bcm _ hw,Polynomial.eval_C]
theorem uBO(u:Root F)(hw:degreeOf 2 F=0):uBL F u F=0:=by
 rw[uBN _ hw]
 exact AdjoinRoot.mk_self
theorem uBP{u:Root F}(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)
  (hu:residue F D*u= -residue F N)(he:J=D*MvPolynomial.X 2+N):
  uBL F u J=0:=by
 have hw:uBL F u (MvPolynomial.X 2)=u:=by
  change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval u=_
  rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
 rw[he,map_add,map_mul,uBN _ hd,uBN _ hn,hw,hu,neg_add_cancel]
end
/- IrisRadialLeading -/
section
variable{D N F Q J:R}{k i j:ℕ}{G:Root F}{Q':Polynomial (Root F)}
structure Law(F J N D:R) (G:Root F):Prop where
 prime:Prime F
 free:degreeOf 2 F=0
 shift:J=D*MvPolynomial.X 2+N
 uCk:degreeOf 2 N=0
 uBE:degreeOf 2 D=0
 kb8:residue F D≠0
 balance:Balance F N D (bbh F) (bbi F) (bbf F) (bbg F) G
theorem Law.dZ7(p:Law F J N D G):Irreducible (plane F):=
 (lX7 p.prime p.free p.balance.positive).irreducible
theorem Law.at_zero(p:Law F J N D G):uBL F G J=0:=
 uBP p.uBE p.uCk p.balance.equation p.shift
theorem Law.leading(p:Law F J N D G)(hk:degreeOf 2 Q≤k)
  (hf:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')(hj:j≤k):
  uBL F G (uB5 (tangent F) j (D^k*Q)) =
  residue F D^(k-j)*Q'.eval G*(j.factorial:Root F)*(uBL F G (tangent F J))^j:=by
 let _:Fact (Irreducible (plane F)):=⟨p.dZ7⟩
 let P:=Gauss.shift k D N (unpack 2 Q)
 have hn:=(bcg 2 Q).trans hk
 have hv:(vertical F Q).natDegree≤k:=Polynomial.natDegree_map_le.trans hn
 have hh:=uCh p.kb8 p.balance.equation hf hv hj
 have he (i:ℕ):residue F (P.coeff i) =
   (Gauss.shift k (residue F D) (residue F N) (vertical F Q)).coeff i:=by
  rw[←Polynomial.coeff_map]
  unfold P
  rw[alw];rfl
 have hl (i:ℕ) (hi:i<j):F∣P.coeff i:=by
  apply aJ2 p.prime p.free p.balance.positive (uCg p.uBE p.uCk ..)
  rw[he,hh.1 i hi]
 have hp:P.eval J=D^k*Q:=by
  rw[p.shift,uCf _ _ _ hn,khh]
 rw[←hp,uB9 p.at_zero (uBO _ p.free) (uCj F) hl,
  uBN _ (uCg p.uBE p.uCk ..),he,hh.2]
end
/- IrisRadialLift -/
section
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
structure Regular(F J D:R) (z:Fin 5→Ω):Prop where
 first:aeval z F=0
 second:aeval z J=0
 active:aeval z D≠0
 slope:aeval z (pderiv 1 F)≠0
 det:aeval z (tangent F J)≠0
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{t:L}{τ:Root F →ₐ[Ω] L}
theorem uBM(G:Root F):uBL F G (MvPolynomial.X 2)=G:=by
 change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval G=_
 rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
theorem mLC(G:Root F)(ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)(Q:R):
  τ (uBL F G Q)=aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) Q:=by
 have he (f:R) (hw:degreeOf 2 f=0):
   τ (uBL F G f)=aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) f:=by
  rw[uBN _ hw,uCb χ τ ht,uCc _ _ _ _ hw]
 induction Q using MvPolynomial.induction_on with
 | C c=>exact he _ (degreeOf_C ..)
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,hf]
  by_cases hi:i=2
  · subst i;rw[uBM,aeval_X];rfl
  rw[he _ (degreeOf_X_of_ne (Ne.symm hi))]
theorem Law.branch(p:Law F J N D G)(hz:Regular F J D z)(h:Chart χ V t (d4o z))
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hn:ajV V t (τ (AdjoinRoot.root (plane F))) (algebraMap Ω L (z 1))):
  Approx V t (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) z:=by
 let u:=τ (AdjoinRoot.root (plane F))
 let w:=algebraMap Ω L (z 2)
 have h':Approx V t (row χ u w) z:=uBD h hn
  (by rw[show w=algebraMap Ω L (z 2) from rfl,ajV,sub_self];exact .zero _ _)
 have hj:=h'.low hz.second
 have he:aeval (row χ u (τ G)) J=0:=(mLC G ht J).symm.trans
  (by rw[p.at_zero,map_zero])
 rw[p.shift,map_add,map_mul,aeval_X] at hj he
 rw[uCc _ _ _ w p.uBE,uCc _ _ _ w p.uCk] at he
 change aeval (row χ u w) D*τ G+aeval (row χ u w) N=0 at he
 change uA1 V t (aeval (row χ u w) D*w+aeval (row χ u w) N) at hj
 apply uBD h hn
 apply(h'.akE hz.active).cancel
 rw[mul_sub,eq_neg_of_add_eq_zero_left he,show -(aeval (row χ u w) N) -
  aeval (row χ u w) D*w=0-(aeval (row χ u w) D*w+aeval (row χ u w) N) by ring]
 exact(uA1.zero _ _).minus hj
end
end
/- IrisRadialVisit -/
section
open Gauss MvPolynomial abk.Geometry
open scoped Classical
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
variable{Q':Polynomial (Root F)}{j k m:ℕ}
theorem Law.visit(p:Law F J N D G)(hz:Regular F J D z)
  (hk:degreeOf 2 Q≤k)(hf:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')
  (hj:j≤k)(hfact:(j.factorial:Ω)≠0)
  (hw:uB5 (tangent F) j (D^k*Q)∈afE z m)(r:ℕ):
  kbV (plane F) (residue F D^r*Q'.eval G) (d4o z) (z 1) m:=by
 intro L _ _ χ V t h
 obtain⟨h₁,h₂⟩:=uB3 p.free hz.first hz.slope h
 refine⟨h₁,h₂,?_⟩
 intro τ ht hn
 have hb:=p.branch hz h ht hn
 have hc:=hb.order hw
 have hd:=hb.akE hz.active
 have hd':=(hb.eval D).bound hb.positive (hb.base _)
 have hj':=hb.akE hz.det
 rw[←mLC G ht,p.leading hk hf hj,map_mul,map_mul,map_mul,map_pow,map_pow,
  map_natCast] at hc
 rw[←mLC G ht,uBN _ p.uBE] at hd hd'
 rw[←mLC G ht] at hj'
 have hl:nFU V (j.factorial:L):=by
  rw[←map_natCast (algebraMap Ω L)];exact uBS h.base hfact
 rw[map_mul,map_pow]
 apply uA1.left _ (pow_mem hd' _)
 apply((hd.pow (k-j)).mul (hl.mul (hj'.pow j))).cancel
 convert hc using 1
 ring
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW
open scoped Classical
/- IrisRadialLoad -/
section
variable{D F Q J:R}{z:Fin 5→Ω}
variable{i j k m u s n:ℕ}
local notation "ordW" => dZ2 (f2t u s) z
theorem Regular.f2u(hz:Regular F J D z)(hf:F≠0)(u s:ℕ):
  baw.baA.f2u (f2t u s) (around z F)≤ s:=by
 by_contra! hh
 have h:dZ2 (f2t u s) z F (s+1):=(dZ2.f2s hf).mpr hh
 have he (a:Fin 5) (ha:f2t u s a=s):aeval z (pderiv a F)=0:=
  (h.partial a).acv (by rw[ha];omega)
 apply hz.det
 rw[srF,map_sub,map_mul,map_mul,he 3 rfl,he 4 rfl,zero_mul,zero_mul,sub_zero]
theorem Regular.remove(hz:Regular F J D z)(hf:F≠0)(h:ordW (F*Q) n):
  ordW Q (n-s):=by
 by_cases hq:Q=0
 · subst Q;exact dZ2.zero _ _ _
 rw[dZ2.f2s (mul_ne_zero hf hq),map_mul,
  baw.baA.f2v _ ((map_ne_zero_iff _ (f2o z)).mpr hf)
   ((map_ne_zero_iff _ (f2o z)).mpr hq)] at h
 rw[dZ2.f2s hq]
 have:=hz.f2u hf u s
 omega
theorem Regular.uB4(hz:Regular F J D z)(hf:F≠0)(h:ordW (F^i*Q) n):
  ordW Q (n-s*i):=by
 induction i generalizing n with
 | zero=>simpa using h
 | succ i ih=>
  rw[pow_succ',mul_assoc] at h
  exact(ih (hz.remove hf h)).lower (by rw[Nat.mul_succ];omega)
theorem ke4(A:R)(h:ordW Q n):ordW (A*Q) n:=
 (dZ2.mul (f:=A) (t:=0) (fun _ _=>Nat.zero_le _) h).lower (by omega)
theorem uBV(F:R)(h:ordW Q n):ordW (tangent F Q) (n-s):=by
 rw[srF,sub_eq_add_neg,←neg_mul]
 exact(ke4 _ (h.partial 4)).add (ke4 _ (h.partial 3))
theorem ke8(F:R)(h:ordW Q n)(j:ℕ):
  ordW (uB5 (tangent F) j Q) (n-s*j):=by
 induction j generalizing n Q with
 | zero=>simpa[uB5] using h
 | succ j ih=>
  rw[uCa]
  exact(ih (uBV F h)).lower (by rw[Nat.mul_succ];omega)
theorem uBT(hu:s≤u)(d:Fin 5 →₀ ℕ):
  Finsupp.weight (f2t u s) d≤u*Finsupp.degree d:=by
 rw[f2C]
 have hh:Finsupp.degree d=f2r d+tailSize d:=by
  simp[Finsupp.degree_eq_sum,Fin.sum_univ_five,f2r,tailSize,add_assoc]
 rw[hh,mul_add]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
theorem keg(hu:s≤u)(h:ordW Q n)(hm:u*(m-1)<n):
  Q∈afE z m:=by
 rw[aku]
 intro d hd
 by_contra he
 have hl:=(h d (mem_support_iff.mpr he)).trans (uBT hu d)
 exact hm.not_ge (hl.trans (Nat.mul_le_mul_left _ (by omega)))
theorem Regular.order(hz:Regular F J D z)(hf:F≠0)(hu:s≤u)
  (h:ordW (F^i*Q) n)(hm:s*(i+j)+u*(m-1)<n)(k:ℕ):
  uB5 (tangent F) j (D^k*Q)∈afE z m:=by
 apply keg hu (ke8 F (ke4 _ (hz.uB4 hf h)) j)
 rw[Nat.mul_add] at hm
 omega
end
/- IrisRadialSweep -/
section
variable{D N F Q J:R}{G:Root F}
variable{i j k m n s u A B d w:ℕ}
def aas(w j:ℕ):=w/2-2*j
def aEO(x y a b d w A B j:ℕ):=
 gxn x y a b (d-j+(x-1)*aas w j) (w-2*j+(y-1)*aas w j)
  (A+a*aas w j) (B+b*aas w j)
theorem d4K(hj:j<bb9):(j.factorial:Ω)≠0:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[Nat.factorial_succ,Nat.cast_mul]
  exact mul_ne_zero (Flow.nmx (Nat.succ_pos _) hj) (ih (Nat.lt_of_succ_lt hj))
theorem nps{K:Type} [Field K]{f:Polynomial K}{v:K}(hn:f≠0)
  (hk:f.natDegree≤k)(hj:f.rootMultiplicity v=j):
  ∃g:Polynomial K,f=(Polynomial.X-Polynomial.C v)^j*g ∧
   g.eval v≠0∧j+g.natDegree≤k:=by
 subst j
 obtain⟨g,hg,hn'⟩:=f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn v
 refine⟨g,hg,fun h=>hn' (Polynomial.dvd_iff_isRoot.mpr h),?_⟩
 have he:=hn
 rw[hg] at he
 conv at hk=>lhs;rw[hg,Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
  Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 exact hk
theorem Law.ai3(p:Law F J N D G)(h:d4n Q d w A B)(hn:¬F∣Q)
  (hsmall:w/2<bb9)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤aEO (bbh F) (bbi F) (bbf F) (bbg F) d w A B j l) ∧
   ∀z,Regular F J D z→dZ2 (f2t u s) z (F^i*Q) n →
    f∈afE (d4o z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.dZ7⟩
 have hv:vertical F Q≠0:=fun h=>hn (bcl p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((bcg 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=nps hv hk hj
 have hr:=p.balance.cap h hq (by omega) (by omega)
  (show q.natDegree≤j+aas w j by unfold aas;omega)
 have hc:=szl p.dZ7.ne_zero (mgy p.free) p.balance.ordered (kfi p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.ab6 (szm _ p.dZ7
  (mul_ne_zero (pow_ne_zero _ p.kb8) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (szn p.dZ7.ne_zero (kfi p.free) hr
  (p.visit hz h.bound hq (by omega) (d4K (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end
end
/- IrisRadialCollapse -/
section
open MvPolynomial abk.Geometry Flow
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
variable{p m:ℕ}{f:MvPolynomial (Fin 3) Ω}{z:Fin 5→Ω}
def kb3:Fin 3→Fin 5:= ![0,3,4]
theorem aEo:Function.Injective kb3:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
def collapse(p:ℕ):V₃ →ₐ[Ω] V₂:=
 aeval ![MvPolynomial.X 1,MvPolynomial.X 0,MvPolynomial.X 0^p]
theorem uBF(p:ℕ)(f:V₃):
  rename uyG (collapse p f)=put Ω p (rename kb3 f):=by
 have he:(rename (R:=Ω) uyG).comp (collapse p) =
   (put Ω p).comp (rename kb3):=by
  ext i:1
  rw[AlgHom.comp_apply,AlgHom.comp_apply,collapse,aeval_X,rename_X,uq6]
  fin_cases i<;>simp[kb3,uyG]
 exact DFunLike.congr_fun he f
theorem kcx(hf:f≠0)(ha:degreeOf 1 f<p):
  collapse p f≠0∧degreeOf 0 (collapse p f)≤degreeOf 1 f+p*degreeOf 2 f ∧
   degreeOf 1 (collapse p f)≤degreeOf 0 f:=by
 have h₀:=degreeOf_rename_of_injective (p:=f) aEo 0
 have h₁:=degreeOf_rename_of_injective (p:=f) aEo 1
 have h₂:=degreeOf_rename_of_injective (p:=f) aEo 2
 have hn:=(map_ne_zero_iff _ (rename_injective _ aEo)).mpr hf
 refine⟨?_,?_,?_⟩
 · intro hh
   exact urD hn (h₁.trans_lt ha) ((uBF p f).symm.trans (by rw[hh,map_zero]))
 · rw[←degreeOf_rename_of_injective scalar_inj,uBF,←h₁,←h₂]
   exact urC _ _
 rw[←degreeOf_rename_of_injective scalar_inj,uBF,←h₀]
 exact swf (by decide:uyG 1<3) _ _
theorem kcy(h:z 4=z 3^p)(f:V₃):
  aeval ![z 3,z 0] (collapse p f)=aeval (d4o z) f:=by
 have he:(aeval (R:=Ω) ![z 3,z 0]).comp (collapse p)=aeval (d4o z):=by
  ext i:1
  rw[AlgHom.comp_apply,collapse,aeval_X,aeval_X]
  fin_cases i<;>simp[d4o,h]
 exact DFunLike.congr_fun he f
theorem kcz(h:z 4=z 3^p)(hf:f∈afE (d4o z) m):
  collapse p f∈afE ![z 3,z 0] m:=by
 have h₁:(afE (d4o z) 1).map (collapse p)≤afE ![z 3,z 0] 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro g hg
  rw[Ideal.mem_comap,afF,kcy h]
  exact afF.mp hg
 have h₂:(afE (d4o z) m).map (collapse p)≤afE ![z 3,z 0] m:=by
  rw[anC,anC ![z 3,z 0],Ideal.map_pow]
  exact Ideal.pow_right_mono (n:=m) h₁
 exact h₂ (Ideal.mem_map_of_mem _ hf)
end
end ahk.Geo.ahm
namespace ahk.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable{K:Type} [Field K]{V:ValuationSubring K}
/- IrisGaussCompar -/
section
variable{a u x y t:K}{g:Polynomial K}{m i:ℕ}
variable{ι:Type}{s:Finset ι}{p q:ι→K}
theorem ajV.pow(h:ajV V t u x)(hu:u∈V)(hx:x∈V)(i:ℕ):
  ajV V t (u^i) (x^i):=by
 induction i with
 | zero=>rw[pow_zero,pow_zero,ajV,sub_self];exact .zero _ _
 | succ i ih=>
  rw[pow_succ,pow_succ]
  exact ih.mul h (pow_mem hx _) hu
theorem ajV.scale(h:ajV V t u x)(ha:a∈V):ajV V t (a*u) (a*x):=by
 rw[ajV,←mul_sub]
 exact uA1.left h ha
theorem ajV.total(h:∀i∈s,ajV V t (p i) (q i)):
  ajV V t (∑i∈s,p i) (∑i∈s,q i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty,sum_empty,ajV,sub_self];exact .zero _ _
 | insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem ajV.product(h:∀i∈s,ajV V t (p i) (q i))(hp:∀i∈s,p i∈V)
  (hq:∀i∈s,q i∈V):
  ajV V t (∏i∈s,p i) (∏i∈s,q i):=by
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,ajV,sub_self];exact .zero _ _
 | insert i s hi ih=>
  rw[prod_insert hi,prod_insert hi]
  have hh:=ih (fun j hj=>h j (mem_insert_of_mem hj))
   (fun j hj=>hp j (mem_insert_of_mem hj)) (fun j hj=>hq j (mem_insert_of_mem hj))
  exact(h i (mem_insert_self ..)).mul hh (hq i (mem_insert_self ..))
   (prod_mem fun j hj=>hp j (mem_insert_of_mem hj))
theorem Normal.compare(h:Normal V u a)(hx:x∈V)(hg:Within V g)
  (hm:g.natDegree≤ m):
  ajV V ((linear u a).eval x) (a^m*g.eval u) (a^m*g.eval x):=by
 have hn:ajV V ((linear u a).eval x) (a*u) (a*x):=by
  refine⟨-1,neg_mem V.one_mem,?_⟩
  rw[linear,eval_sub,eval_mul,eval_C,eval_X,eval_C];ring
 rw[eval_eq_sum_range (p:=g) u,eval_eq_sum_range (p:=g) x,mul_sum,mul_sum]
 apply ajV.total
 intro i hi
 have hl:i≤ m:=(Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hm
 have he (v:K):a^m*(g.coeff i*v^i)=a^(m-i)*g.coeff i*(a*v)^i:=by
  rw[mul_pow]
  conv_lhs=>rw[←Nat.sub_add_cancel hl,pow_add]
  ring
 rw[he,he]
 exact(hn.pow h.anp (mul_mem h.scale hx) i).scale (mul_mem (pow_mem h.scale _) (hg i))
theorem Normal.aKr(h:Normal V u a)(hx:x∈V)(hg:Within V g)
  (hm:g.natDegree≤ m)(he:uA1 V t (g.eval x)):
  ∃c∈V,ajV V t (a^m*g.eval u) ((linear u a).eval x*c):=by
 obtain⟨c,hc,hc'⟩:=h.compare hx hg hm
 refine⟨c,hc,?_⟩
 rw[ajV,←hc',sub_sub_cancel]
 exact he.left (pow_mem h.scale _)
end
/- IrisGaussMeet -/
section
variable{b x t:K}{f g:Polynomial K}{m:ℕ}
variable{ι:Type}{s:Finset ι}{p:ι→K}
theorem uBU(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hg:Within V g)(hd:g.natDegree≤ m)(hm:0< m)
  (hx:x∈V)(he:uA1 V t (f.eval x))(he':uA1 V t (g.eval x)):
  uA1 V t (b^m*(∏i∈s,g.eval (p i))):=by
 choose q hq using fun i=>keX V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 choose c hc hn using fun i=>(hq i).aKr hx hg hd he'
 have hp:=ajV.product (s:=s) (fun i _=>hn i)
  (fun i _=>(hq i).fCI hg hd)
  (fun i _=>mul_mem ((Within.linear (hq i)).value hx) (hc i))
 let r:=b / ∏i∈s,q i
 have hr:r∈V:=Normal.scalar h hf hw
 rw[uBm (H:=fun i=>g.eval (p i)) h]
 have hl:=hp.scale (pow_mem hr m)
 rw[ajV,prod_mul_distrib (f:=fun i=>(linear (p i) (q i)).eval x)] at hl
 rw[kfz h hf,eval_mul,eval_prod,eval_C] at he
 have he₁:=(he.right (pow_mem hr (m-1))).right (prod_mem (fun i (_:i∈s)=>hc i))
 have e:r^m*((∏i∈s,(linear (p i) (q i)).eval x) * ∏i∈s,c i) =
   (∏i∈s,(linear (p i) (q i)).eval x)*r*r^(m-1) * ∏i∈s,c i:=by
  rw[show r^m=r^(m-1)*r by rw[←pow_succ,Nat.sub_add_cancel hm]]
  ring
 rw[e] at hl
 simpa only[r,sub_add_cancel] using hl.sum he₁
end
end ahk.Gauss
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisRadialMeet -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
section
open MvPolynomial abk.Geometry Gauss
open scoped Classical
variable{F E:R}{z:Fin 5→Ω}{m d a b:ℕ}
theorem uCQ(hf:F≠0)(hw:degreeOf 2 F=0)(he:degreeOf 2 E=0)
  (hz:aeval z F=0)(hz':aeval z E=0)
  (hm:0< m)(hE:bbi E≤ m)(hy:0<bbi F):
  Order (ai3 (plane F) (residue F E) m) (d4o z) 1:=by
 intro L _ _ _ χ V hc t ht hn
 have h:Chart χ V t (d4o z):=⟨hc,ht,hn⟩
 have hs:abn χ V (1:Fin 3→ L):=by
  refine⟨hc,fun _=>one_ne_zero,fun _=>V.one_mem,?_⟩
  intro i
  rw[Pi.one_apply,one_mul]
  exact(h.aN9 i).bound ht (hc _)
 let u:=algebraMap Ω L (z 1)
 let w:=algebraMap Ω L (z 2)
 have hp:Approx V t (row χ u w) z:=uBD h
  (by rw[show u=_ from rfl];exact(show ajV V t u u by rw[ajV,sub_self];exact .zero _ _))
  (show ajV V t w w by rw[ajV,sub_self];exact .zero _ _)
 have hw₀ (Q:R) (hq:degreeOf 2 Q=0):Within V ((plane Q).map χ.toRingHom):=by
  have hh:=kfi hq L χ V 1 hs
  rwa[kcJ,Pi.one_apply,kf6,map_one,one_mul] at hh
 have hm₀ (Q:R) (hq:degreeOf 2 Q=0) (hu:aeval z Q=0):
   uA1 V t (((plane Q).map χ.toRingHom).eval u):=by
  rw[uBZ,uCc _ _ _ w hq];exact hp.low hu
 have hnz:plane F≠0:=by
  intro he'
  rw[←mgy hw,he',Polynomial.natDegree_zero] at hy
  exact Nat.lt_irrefl 0 hy
 obtain⟨τ,hτ,h₁,h₂⟩:=keW hnz χ
 have h₃ (i:Fin (plane F).natDegree):τ i (residue F E) =
   ((plane E).map χ.toRingHom).eval (τ i (AdjoinRoot.root (plane F))):=
  (uCb χ _ (hτ i) E).trans (uBZ ..).symm
 rw[ai3,map_mul,map_pow,h₂,pow_one]
 simp only[h₃]
 exact uBU h₁ (hw₀ F hw) (hw₀ E he) (Polynomial.natDegree_map_le.trans
  ((mgy he).le.trans hE)) hm (hc _) (hm₀ F hw hz) (hm₀ E he hz')
theorem kep(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<bbi F)
  (hx:bbi F≤bbh F)(he:degreeOf 2 E=0)(hn:¬F∣E)
  (h:d4n E d m a b)(hm:0< m):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤gxn (bbh F) (bbi F) (bbf F) (bbg F) d m a b l) ∧
   ∀z,aeval z F=0→aeval z E=0→f∈afE (d4o z) 1:=by
 have hi:=(lX7 hp hw hy).irreducible
 have hr:residue F E≠0:=fun h=>hn (aJ2 hp hw hy he h)
 have hu:syq (plane F) (residue F E) a b d m:=
  fun _ _ _ _ _ _ hc _ ht _ hq=>h.mJ1 hc ht hq
 have hc:=szl hi.ne_zero (mgy hw) hx (kfi hw) hu
 obtain⟨f,hf,hd,ho⟩:=hc.ab6 (szm _ hi hr)
 refine⟨f,hf,hd,fun _ hz hz'=>ho _ _ (uCQ hp.ne_zero hw he hz hz' hm ?_ hy)⟩
 exact degreeOf_le_iff.mpr fun e he=>(Nat.le_add_right _ _).trans (h e he).2.1
end
section
open MvPolynomial Flow baE
open scoped Classical
/- IrisRadialDet -/
section
variable{P:Ideal R}{F g b:R}{H:Raw}
theorem uDe(h:tangent b g∈P):tangent g b∈P:=by
 rw[srF] at h ⊢
 rw[mul_comm (pderiv 3 g),mul_comm (pderiv 4 g),←neg_sub]
 exact P.neg_mem h
theorem aAn(p:bay P F H)(hg:g∈P)(hf:tangent b F∈P)
  (hj:tangent b (bb4 (move H))∈P):tangent b g∈P:=by
 obtain⟨n,A,B,he⟩:=p.graph.ab6 hg
 have h₀:tangent b (bb4 H)∈P:=by
  obtain⟨c,_,hc⟩:=p.lift.dS9 p.dS9
  rw[hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
   show tangent b (C c)=0 by rw[srF,pderiv_C,pderiv_C,mul_zero,mul_zero,sub_zero],
   mul_zero,add_zero]
  exact P.mul_mem_left _ hf
 have hm:tangent b (g*bb4 (Flow.slope H^n))∈P:=by
  rw[he,map_add,Derivation.leibniz,Derivation.leibniz]
  simp only[smul_eq_mul]
  exact P.add_mem (P.add_mem (P.mul_mem_left _ hj) (P.mul_mem_right _ p.graph.law))
   (P.add_mem (P.mul_mem_left _ h₀) (P.mul_mem_right _ p.graph.main))
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_pow] at hm
 have h₁:=(P.add_mem_iff_right (P.mul_mem_right _ hg)).mp hm
 exact(p.graph.prime.mem_or_mem h₁).resolve_left fun h=>
  p.graph.akE (p.graph.prime.mem_of_pow_mem n h)
theorem sqZ(h:dQI P)(p:bay P F H):
  tangent F (bb4 (move H))∉P:=by
 intro he
 obtain⟨g,hg,b,hb,hne⟩:=h
 apply hne
 rw[←srF]
 apply aAn p hb
 · apply uDe
   exact aAn p hg (by rw[uCj];exact P.zero_mem) he
 apply uDe
 exact aAn p hg (uDe he) (by rw[uCj];exact P.zero_mem)
end
/- IrisRadialLaw -/
section
variable{P:Ideal R}{F J N D:R}{H:Raw}{d:ℕ}{z:Fin 5→Ω}
def d0l(H:Raw):=bb4 (aaE H)
def dZ5(H:Raw):=bb4 (Flow.slope H)
def dZ8(H:Raw):=bb4 (move H)
theorem uCG(H:Raw):dZ8 H=dZ5 H*MvPolynomial.X 2+d0l H:=by
 rw[dZ8,move,map_add,map_mul,show bb4 (MvPolynomial.X 2)=MvPolynomial.X 2 from map_X ..,
  add_comm,mul_comm];rfl
theorem uCF(p:bay P F H)(hw:degreeOf 2 F=0):
  d4n (dZ5 H) (bbh F-1) (bbi F-1) (bbf F) (bbg F):=by
 have h:=kcT (p.lift.fits hw).vertical
 intro e he
 rw[dZ5,Flow.slope,two_mul,map_add] at he
 exact h e ((Finset.mem_union.mp (support_add he)).elim id id)
theorem qsd(p:bay P F H)(h:aeval z (dZ5 H)≠0):
  aeval z (pderiv 1 F)≠0:=by
 obtain⟨c,_,hc⟩:=p.lift.dS9 p.dS9
 have he:dZ5 H=2*pderiv 1 (bb4 H):=by
  rw[dZ5,Flow.slope,map_mul,map_ofNat,bb4,pderiv_map]
 intro hz
 apply h
 rw[he,hc,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,map_mul,hz,mul_zero,mul_zero]
theorem bbb(q:baC P F d)(p:bay P F H)(hy:0<bbi F):
  ∃G,Law F (dZ8 H) (d0l H) (dZ5 H) G:=by
 let _:Fact (Irreducible (plane F)):=⟨(lX7 q.prime q.free hy).irreducible⟩
 have h:=p.lift.fits q.free
 have ht:degreeOf 2 (d0l H)=0:=(bca ..).trans h.aaE.free
 have hb:degreeOf 2 (dZ5 H)=0:=by
  rw[dZ5,Flow.slope,two_mul,map_add]
  exact uxw ((bca ..).trans h.vertical.free) ((bca ..).trans h.vertical.free)
 have hn:residue F (dZ5 H)≠0:=fun he=>p.graph.akE ((q.test _ hb).mpr
  (aJ2 q.prime q.free hy hb he))
 refine⟨-residue F (d0l H)/residue F (dZ5 H),
  q.prime,q.free,uCG H,ht,hb,hn,hy,q.xy,?_,uCF p q.free,?_⟩
 · intro e he
   obtain⟨h₁,h₂,h₃⟩:=kcT h.aaE e he
   exact⟨h₁,h₂.trans (min_le_right ..),h₃⟩
 rw[mul_comm,div_mul_cancel₀ _ hn]
end
end
/- IrisRadialShape -/
section
open MvPolynomial baw.baA
open scoped Classical
variable{D N J F Q:R}{x y a b d w c e:ℕ}{G:Root F}
theorem d4n.bld(h:d4n F x y a b)(hx:x≤d)(hy:y≤w)
  (ha:a≤c)(hb:b≤e):d4n F d w c e:=by
 intro m hm
 obtain⟨h₁,h₂,h₃,h₄⟩:=h m hm
 exact⟨h₁.trans hx,h₂.trans hy,h₃.trans ha,h₄.trans hb⟩
theorem d4n.sub(h:d4n F x y a b)(g:d4n Q x y a b):d4n (F-Q) x y a b:=by
 intro m hm
 exact(Finset.mem_union.mp (support_sub _ _ _ hm)).elim (h m) (g m)
theorem d4n.mul(h:d4n F x y a b)(g:d4n Q d w c e):
  d4n (F*Q) (x+d) (y+w) (a+c) (b+e):=by
 intro m hm
 obtain⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hm)
 obtain⟨h₁,h₂,h₃,h₄⟩:=h i hi
 obtain⟨g₁,g₂,g₃,g₄⟩:=g j hj
 simp only[Finsupp.add_apply]
 omega
theorem d4n.partial(h:d4n F x y a b)(i:Fin 5):
  d4n (pderiv i F) x y a b:=by
 intro m hm
 have hh:=h _ (rqz hm)
 simp only[Finsupp.add_apply] at hh
 omega
theorem d4n.det(h:d4n F x y a b)(g:d4n Q d w c e):
  d4n (tangent F Q) (x+d) (y+w) (a+c) (b+e):=by
 rw[srF]
 exact((h.partial 3).mul (g.partial 4)).sub ((h.partial 4).mul (g.partial 3))
theorem d4n.first(h:d4n F x y a b):degreeOf 3 F≤a:=
 degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.1
theorem d4n.second(h:d4n F x y a b):degreeOf 4 F≤b:=
 degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.2
theorem Law.seed(p:Law F J N D G)(h:tangent F J≠0):
  0<bbf F∧0<bbg F:=by
 have he (i:Fin 5) (hf:degreeOf i F=0) (h₁:degreeOf i D≤degreeOf i F)
   (h₂:degreeOf i N≤degreeOf i F)(hi:i≠2):
   pderiv i F=0∧pderiv i J=0:=by
  have hu (Q:R) (hQ:degreeOf i Q≤degreeOf i F):pderiv i Q=0:=
   pderiv_eq_zero_of_notMem_vars (fun hl=>mem_vars_iff_degreeOf_ne_zero.mp hl
    (Nat.eq_zero_of_le_zero (hQ.trans hf.le)))
  refine⟨hu _ le_rfl,?_⟩
  rw[p.shift,map_add,pderiv_mul,hu _ h₁,hu _ h₂,pderiv_X_of_ne (Ne.symm hi),
   zero_mul,mul_zero,add_zero,add_zero]
 rw[srF] at h
 constructor
 · by_contra! hz
   obtain⟨h₁,h₂⟩:=he 3 (Nat.eq_zero_of_le_zero hz) p.balance.aLs.first
    p.balance.top.first (by decide)
   rw[h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
 by_contra! hz
 obtain⟨h₁,h₂⟩:=he 4 (Nat.eq_zero_of_le_zero hz) p.balance.aLs.second
  p.balance.top.second (by decide)
 rw[h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
def kc8(F N D:R):=D*tangent F N-N*tangent F D
theorem Law.kc9(p:Law F J N D G):
  d4n (kc8 F N D) (3*bbh F-1) (3*bbi F) (3*bbf F) (3*bbg F):=by
 have h:=kcS p.free
 have hy:=p.balance.positive
 have hx:=p.balance.ordered
 exact((p.balance.aLs.mul (h.det p.balance.top)).bld (by omega) (by omega)
  (by omega) (by omega)).sub ((p.balance.top.mul (h.det p.balance.aLs)).bld
    (by omega) (by omega) (by omega) (by omega))
end
/- IrisRadialBad -/
section
open MvPolynomial Flow baE abk.Geometry
open scoped Classical
variable{P:Ideal R}{D N J F Q:R}{G:Root F}{H:Raw}
variable{z:Fin 5→Ω}{d:ℕ}
theorem uDd(hw:degreeOf 2 F=0)(hq:degreeOf 2 Q=0):
  degreeOf 2 (tangent F Q)=0:=by
 rw[srF]
 exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
  (kdp (kcQ hw 3) (kcQ hq 4)).le
  (kdp (kcQ hw 4) (kcQ hq 3)).le))
theorem Law.kda(p:Law F J N D G):degreeOf 2 (kc8 F N D)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
  (kdp p.uBE (uDd p.free p.uCk)).le
  (kdp p.uCk (uDd p.free p.uBE)).le))
theorem Law.uCz(p:Law F J N D G):
  kc8 F N D=D*tangent F J-J*tangent F D:=by
 have ht:tangent F (MvPolynomial.X 2)=0:=by
  rw[srF,pderiv_X_of_ne (by decide:(2:Fin 5)≠4),
   pderiv_X_of_ne (by decide:(2:Fin 5)≠3),mul_zero,mul_zero,sub_zero]
 rw[p.shift,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ht,kc8]
 ring
theorem kdb(q:baC P F d)(p:bay P F H)(h:dQI P)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G):
  ¬F∣kc8 F (d0l H) (dZ5 H):=by
 intro hd
 have hm:=(q.test _ l.kda).mpr hd
 rw[l.uCz] at hm
 have he:=P.add_mem hm (P.mul_mem_right (tangent F (dZ5 H)) (show dZ8 H∈P from p.graph.law))
 rw[sub_add_cancel] at he
 exact sqZ h p ((p.graph.prime.mem_or_mem he).resolve_left p.graph.akE)
theorem kdc(p:bay P F H)(l:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hf:aeval z F=0)(hj:aeval z (dZ8 H)=0)
  (hz:¬Regular F (dZ8 H) (dZ5 H) z):aeval z (kc8 F (d0l H) (dZ5 H))=0:=by
 rw[l.uCz,map_sub,map_mul,map_mul,hj,zero_mul,sub_zero]
 by_contra he
 exact hz ⟨hf,hj,left_ne_zero_of_mul he,qsd p (left_ne_zero_of_mul he),
  right_ne_zero_of_mul he⟩
def nk5(x y:ℕ):=y*(3*x-1)+(x-y)*(3*y)
def nk6(y a b:ℕ):=6*y*(a+bb9*b)
theorem nld(q:baC P F d)(p:bay P F H)(h:dQI P)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (ha:6*bbi F*bbf F<bb9):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤nk6 (bbi F) (bbf F) (bbg F) ∧
   degreeOf 1 f≤nk5 (bbh F) (bbi F) ∧
   ∀z:Fin 5→Ω,z 4=z 3^bb9→aeval z F=0→aeval z (dZ8 H)=0 →
    ¬Regular F (dZ8 H) (dZ5 H) z→f∈afE ![z 3,z 0] 1:=by
 obtain⟨f,hf,hd,ho⟩:=kep l.prime l.free l.balance.positive l.balance.ordered
  l.kda (kdb q p h l) l.kc9
  (Nat.mul_pos (by decide) l.balance.positive)
 have h₁:degreeOf 1 f≤6*bbi F*bbf F:=(hd 1).trans_eq (by
  simp only[Gauss.gxn,Matrix.cons_val_one,Matrix.cons_val_zero];ring)
 have h₂:degreeOf 2 f≤6*bbi F*bbg F:=(hd 2).trans_eq (by
  simp[Gauss.gxn];ring)
 obtain⟨hn,hh,hy⟩:=kcx hf (h₁.trans_lt ha)
 refine⟨_,hn,hh.trans ?_,hy.trans (hd 0),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by rw[nk6];ring)
 intro z hz hx hj he
 exact kcz hz (ho z hx (kdc p l hx hj he))
end
end ahk.Geo.ahm
namespace baw.baA.External
open Finset Module abk.Geometry
open scoped Classical Pointwise
section
variable{K ι τ σ κ:Type} [Field K]
variable{A A' D:Submodule K (ι→K)}{B B' E:Submodule K (τ→K)}
variable{n m k j:ℕ}
/- AtlasOuter71 -/
section
def a6O(K:Type)[Field K](p:σ→ι):(ι→K) →ₐ[K] (σ→K):=
 AlgHom.pi (fun z=>Pi.evalAlgHom K _ (p z))
def fuK(A:Submodule K (ι→K))(B:Submodule K (τ→K)):Submodule K (ι×τ→K):=
 A.map (a6O K Prod.fst).toLinearMap*B.map (a6O K Prod.snd).toLinearMap
theorem t9x(ha:A≤A')(hb:B≤B'):fuK A B≤fuK A' B':=
 mul_le_mul' (Submodule.map_mono ha) (Submodule.map_mono hb)
theorem independent[Fintype σ][Fintype κ]{a:σ→ι→K}{b:κ→τ→K}
  (ha:LinearIndependent K a)(hb:LinearIndependent K b):
  LinearIndependent K (fun i:σ×κ=>fun x:ι×τ=>a i.1 x.1*b i.2 x.2):=by
 rw[Fintype.linearIndependent_iff]
 intro g h u
 rw[Fintype.sum_prod_type] at h
 refine Fintype.linearIndependent_iff.mp hb (fun j=>g (u.1,j)) ?_ u.2
 ext y
 have hh: ∑i,(∑j,g (i,j)*b j y)•a i=0:=by
  ext x
  have hy:=congrFun h (x,y)
  simpa only[Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
   Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hy
 simpa only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
  Fintype.linearIndependent_iff.mp ha _ hh u.1
theorem uC1(a:σ→ι→K)(b:κ→τ→K):
  fuK (Submodule.span K (Set.range a)) (Submodule.span K (Set.range b)) =
   Submodule.span K (Set.range (fun i:σ×κ=>fun x:ι×τ=>a i.1 x.1*b i.2 x.2)):=by
 rw[fuK,Submodule.map_span,Submodule.map_span,Submodule.span_mul_span]
 congr 1
 ext f
 constructor
 · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
   exact⟨(i,j),rfl⟩
 · rintro ⟨⟨i,j⟩,rfl⟩
   exact⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
theorem uCU(A:Submodule K (ι→K))[Module.Finite K A]:
  ∃a:Fin (finrank K A)→ι→K,LinearIndependent K a∧Submodule.span K (Set.range a)=A:=by
 let b:=finBasis K A
 refine⟨A.subtype ∘ b,b.linearIndependent.map' _ A.ker_subtype,?_⟩
 rw[Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,A.range_subtype]
theorem t9z(A:Submodule K (ι→K))(B:Submodule K (τ→K))
  [Module.Finite K A][Module.Finite K B]:finrank K (fuK A B)=finrank K A*finrank K B:=by
 obtain⟨a,ha,h⟩:=uCU A
 obtain⟨b,hb,h'⟩:=uCU B
 have he:=uC1 a b
 rw[h,h'] at he
 rw[he,finrank_span_eq_card (independent ha hb),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
instance t9s (A:Submodule K (ι→K)) (B:Submodule K (τ→K))
  [Module.Finite K A][Module.Finite K B]:Module.Finite K (fuK A B):=by
 unfold fuK
 exact Module.Finite.iff_fg.mpr (Submodule.FG.of_finite.mul Submodule.FG.of_finite)
theorem uC0{f:ι×τ→K}(h:f∈fuK A B)(y:τ):
  (fun x=>f (x,y))∈A:=by
 apply Submodule.mul_induction_on (M:=A.map (a6O K (Prod.fst:ι×τ→ι)).toLinearMap)
  (N:=B.map (a6O K Prod.snd).toLinearMap) (C:=fun f=>(fun x=>f (x,y))∈A) h
 · intro x hx z hz
   obtain⟨a,ha,rfl⟩:=hx
   obtain⟨b,hb,rfl⟩:=hz
   change (fun x=>a x*b y)∈A
   simpa only[Pi.smul_def,smul_eq_mul,mul_comm] using A.smul_mem (b y) ha
 · intro x z hx hz;exact A.add_mem hx hz
theorem uCY(h:Disjoint A A'):Disjoint (fuK A B) (fuK A' B'):=by
 rw[Submodule.disjoint_def]
 intro f hf hg
 ext ⟨x,y⟩
 exact congrFun (Submodule.disjoint_def.mp h _ (uC0 hf y) (uC0 hg y)) x
theorem uCZ(A A':Submodule K (ι→K))(B:Submodule K (τ→K)):
  fuK (A⊔A') B=fuK A B⊔fuK A' B:=by rw[fuK,Submodule.map_sup,Submodule.sup_mul];rfl
theorem part(h:A≤A'):∃U,Disjoint A U∧A'=A⊔U:=by
 obtain⟨U,hU⟩:=Submodule.exists_isCompl A
 refine⟨U⊓A',hU.disjoint.mono_right inf_le_left,?_⟩
 rw[←sup_inf_assoc_of_le U h,hU.sup_eq_top,top_inf_eq]
theorem corner{T:Submodule K (ι×τ→K)}(h:A≤A')(h₁:fuK A B≤T)
  (h₂:T≤fuK A B'):
  fuK A' B⊓T=fuK A B:=by
 obtain⟨U,hu,rfl⟩:=part h
 have hh:=(uCY (B:=B') (B':=B) hu).mono_left h₂
 rw[uCZ,sup_inf_assoc_of_le _ h₁,inf_comm (fuK U B),hh.eq_bot,sup_bot_eq]
theorem uCp{T:Submodule K (ι×τ→K)}
  [Module.Finite K A][Module.Finite K A'][Module.Finite K B][Module.Finite K T]
  (h:A≤A')(h₁:fuK A B≤T)(h₂:T≤fuK A B'):
  (finrank K ↥(fuK A' B⊔T):ℤ)=(finrank K A'-(finrank K A:ℤ))*finrank K B+finrank K T:=by
 have he:=Submodule.finrank_sup_add_finrank_inf_eq (fuK A' B) T
 rw[corner h h₁ h₂,t9z,t9z] at he
 have hs:=congrArg (fun x:ℕ=>(x:ℤ)) he
 push_cast at hs
 rw[sub_mul]
 omega
end
/- AtlasSplice71 -/
section
abbrev Seq:=ℕ→ℤ
def tail(g:Seq):Seq:=fun n=>g (n+1)
def gkL(f g:Seq):Seq
 | 0=>f 0*g 0
 | n+1=>diff f n*g 0+gkL f (tail g) n
theorem uCA(c:ℤ)(g:Seq)(n:ℕ):gkL (fun _=>c) g n=c*g n:=by
 induction n generalizing g with
 | zero=>rw[gkL]
 | succ n ih=>rw[gkL,ih];simp[diff,tail]
theorem uCD(f g u:Seq):
  gkL (fun i=>f i-g i) u=fun i=>gkL f u i-gkL g u i:=by
 ext n
 induction n generalizing u with
 | zero=>simp[gkL,sub_mul]
 | succ n ih=>rw[gkL,gkL,gkL,ih];unfold diff;ring
theorem uCE(f g u:Seq):
  gkL u (fun i=>f i-g i)=fun i=>gkL u f i-gkL u g i:=by
 ext n
 induction n generalizing f g with
 | zero=>simp[gkL,mul_sub]
 | succ n ih=>
  rw[gkL,gkL,gkL,show tail (fun i=>f i-g i) =
   fun i=>tail f i-tail g i from rfl,ih];ring
theorem uCC(f g:Seq):
  diff (gkL f g)=fun n=>gkL (diff f) g n+f 0*diff g n:=by
 ext n
 induction n generalizing g with
 | zero=>
  simp only[diff,gkL,tail]
  ring
 | succ n ih=>
  have he:gkL f (tail g) (n+1)-gkL f (tail g) n =
    gkL (diff f) (tail g) n+f 0*diff g (n+1):=ih (tail g)
  change gkL f g (n+1+1)-gkL f g (n+1)=_
  have aux (t:Seq) (k:ℕ):gkL t g (k+1)=diff t k*g 0+gkL t (tail g) k:=rfl
  rw[aux f,aux f,aux (diff f)]
  unfold diff at he ⊢
  linear_combination he
theorem uCu(f g:Seq)(m:ℕ)(c:ℤ):
  diff^[m] (fun i=>f i+c*g i)=fun i=>diff^[m] f i+c*diff^[m] g i:=by
 induction m with
 | zero=>rfl
 | succ m ih=>
  simp only[Function.iterate_succ_apply',ih]
  ext i
  unfold diff;ring
theorem uCv{g:Seq}{c:ℤ}(hg:diff^[m] g=fun _=>c)(k:ℕ):
  diff^[k+m] (diff g)=fun _=>0:=by
 rw[←Function.iterate_succ_apply, ←Nat.add_succ,Function.iterate_add_apply,
  Function.iterate_succ_apply',hg]
 have hz:diff (fun _=>c)=(fun _=>0):=by ext;simp[diff]
 simp only[hz]
 exact Function.iterate_fixed (show diff (fun _=>0)=(fun _=>0) from by ext;simp[diff]) _
theorem uCB{f g:Seq}{a b:ℤ}(hf:diff^[n] f=fun _=>a)
  (hg:diff^[m] g=fun _=>b):
  diff^[n+m] (gkL f g)=fun _=>a*b:=by
 induction n generalizing f with
 | zero=>
  rw[Function.iterate_zero_apply] at hf
  rw[zero_add,hf,show gkL (fun _=>a) g=_ from funext (uCA a g)]
  have ht:=uCu (fun _=>0) g m a
  rw[hg,Function.iterate_fixed (show diff (fun _=>0)=(fun _=>0)
   from by ext;simp[diff])] at ht
  simpa using ht
 | succ n ih=>
  rw[Function.iterate_succ_apply] at hf
  rw[Nat.succ_add,Function.iterate_succ_apply,uCC,uCu,ih hf,uCv hg]
  simp
end
/- AtlasStair71 -/
section
variable{U:Submodule K (ι×τ→K)}
def left(τ:Type)(A:Submodule K (ι→K)):=
 A.map (a6O K (Prod.fst:ι×τ→ι)).toLinearMap
def right(ι:Type)(B:Submodule K (τ→K)):=
 B.map (a6O K (Prod.snd:ι×τ→τ)).toLinearMap
def aS6(D:Submodule K (ι→K))(E:Submodule K (τ→K))
  (A:Submodule K (ι→K))(B:Submodule K (τ→K))(n:ℕ):=
 (left τ D⊔right ι E)^n*fuK A B
theorem uDa(D:Submodule K (ι→K))(E:Submodule K (τ→K))
  (A:Submodule K (ι→K))(B:Submodule K (τ→K))(n:ℕ):
  right ι E*aS6 D E A B n=aS6 D E A (E*B) n:=by
 rw[aS6,mul_left_comm,aS6,fuK,fuK,right,Submodule.map_mul,mul_left_comm _ (A.map _)]
theorem uC8(n:ℕ):
  fuK (D^n*A) B≤aS6 D E A B n:=by
 rw[aS6,fuK,fuK,Submodule.map_mul,Submodule.map_pow,mul_assoc]
 exact mul_le_mul' (pow_le_pow_left' (show left τ D≤_ from le_sup_left) n) le_rfl
theorem uDc(hD:amg D)(hE:amg E)(n:ℕ):
  aS6 D E A B n≤fuK (D^n*A) (E^n*B):=by
 rw[aS6,fuK,fuK,Submodule.map_mul,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,
  mul_mul_mul_comm]
 have h₁:(1:ι×τ→K)∈left τ D:=⟨1,hD.1,rfl⟩
 have h₂:(1:ι×τ→K)∈right ι E:=⟨1,hE.1,rfl⟩
 rw[←mul_pow]
 refine mul_le_mul' (pow_le_pow_left' ?_ n) le_rfl
 refine sup_le (fun x hx=> ?_) (fun x hx=> ?_)
 · simpa[left,right] using Submodule.mul_mem_mul hx h₂
 · simpa[left,right] using Submodule.mul_mem_mul h₁ hx
theorem uCJ{R:Type} [CommRing R][Algebra K R](C F:Submodule K R)(n:ℕ):
  (C⊔F)^(n+1)=C^(n+1)⊔F*(C⊔F)^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  apply le_antisymm
  · rw[pow_succ',Submodule.sup_mul]
    apply sup_le _ le_sup_right
    rw[ih,Submodule.mul_sup,←pow_succ',mul_left_comm C F]
    exact sup_le_sup le_rfl (mul_le_mul' le_rfl (by
     rw[←ih,pow_succ']
     exact mul_le_mul' le_sup_left le_rfl))
  apply sup_le (pow_le_pow_left' le_sup_left _)
  rw[pow_succ' _ (n+1)]
  exact mul_le_mul' le_sup_right le_rfl
theorem uDb(n:ℕ):aS6 D E A B (n+1) =
  fuK (D^(n+1)*A) B⊔aS6 D E A (E*B) n:=by
 rw[←uDa,aS6,uCJ,Submodule.sup_mul,mul_assoc (right ι E),aS6]
 rw[fuK,fuK,Submodule.map_mul,Submodule.map_pow,mul_assoc]
 rfl
theorem uC7(hD:amg D)(hE:amg E)(ha:amg A)(hb:amg B)(n:ℕ):
  amg (aS6 D E A B n):=by
 have:=hD.2
 have:=hE.2
 have:=ha.2
 have:=hb.2
 have hu:amg (left τ D⊔right ι E):=
  ⟨Submodule.mem_sup_left ⟨1,hD.1,rfl⟩,by unfold left right;infer_instance⟩
 exact(hu.pow _).mul ⟨by
  simpa[fuK,left,right] using Submodule.mul_mem_mul (show(1:ι×τ→K)∈left τ A from ⟨1,ha.1,rfl⟩)
   (show(1:ι×τ→K)∈right ι B from ⟨1,hb.1,rfl⟩),inferInstance⟩
def a6o(D A:Submodule K (ι→K))(n:ℕ):ℤ:=finrank K ↥(D^n*A)
theorem uC9(hD:amg D)(hE:amg E)(ha:amg A)(hb:amg B)(n:ℕ):
  (finrank K (aS6 D E A B n):ℤ)=gkL (a6o D A) (a6o E B) n:=by
 induction n generalizing B with
 | zero=>
  have:=ha.2
  have:=hb.2
  rw[aS6,gkL,a6o,a6o,pow_zero,pow_zero,pow_zero,one_mul,one_mul,one_mul,t9z,Nat.cast_mul]
 | succ n ih=>
  have h₁:D^n*A≤D^(n+1)*A:=by
   rw[pow_succ']
   exact mul_le_mul' (by simpa using mul_le_mul' (Submodule.one_le.mpr hD.1) (le_refl (D^n))) le_rfl
  have h₂:fuK (D^n*A) B≤aS6 D E A (E*B) n:=
   le_trans (t9x le_rfl (by simpa using mul_le_mul' (Submodule.one_le.mpr hE.1) (le_refl B))) (uC8 _)
  have hm:a6o E (E*B)=tail (a6o E B):=by
   ext i;rw[tail,a6o,a6o,pow_succ,mul_assoc]
  have:=((hD.pow n).mul ha).2
  have:=((hD.pow (n+1)).mul ha).2
  have:=hb.2
  have:=(uC7 hD hE ha (hE.mul hb) n).2
  rw[uDb,uCp h₁ h₂ (uDc hD hE n),ih (hE.mul hb),hm,gkL]
  have hz:a6o E B 0=finrank K B:=by rw[a6o,pow_zero,one_mul]
  rw[hz];rfl
end
end
section
open MvPolynomial
variable{K ι τ σ κ:Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable{A D:Submodule K (MvPolynomial ι K)}{B E:Submodule K (MvPolynomial τ K)}
variable{P:Ideal (MvPolynomial ι K)}{Q:Ideal (MvPolynomial τ K)}
variable{l:List (Submodule K (MvPolynomial ι K))}{r:List (Submodule K (MvPolynomial τ K))}
variable{n m k j:ℕ}
/- AtlasProductSet71 -/
section
abbrev pts(P:Ideal L):= ↥(zeroLocus K P)
def a9j(P:Ideal L):L →ₐ[K] (pts P→K):=
 AlgHom.pi (fun x=>aeval x.val)
def aE3(P:Ideal L)(Q:Ideal R):Z →ₐ[K] (pts P×pts Q→K):=
 AlgHom.pi (fun x=>aeval (Sum.elim x.1.val x.2.val))
def outer(P:Ideal L)(Q:Ideal R):=RingHom.ker (aE3 P Q)
variable(K ι τ) in
def lmap:L →ₐ[K] Z:=rename Sum.inl
variable(K ι τ) in
def rmap:R →ₐ[K] Z:=rename Sum.inr
def m5w(τ:Type)(A:Submodule K L):=carry (lmap K ι τ) A
def m5v(ι:Type)(B:Submodule K R):=carry (rmap K ι τ) B
def both(D:Submodule K L)(E:Submodule K R):=m5w τ D⊔m5v ι E
def dual(A:Submodule K L)(B:Submodule K R):=m5w τ A*m5v ι B
theorem uCW(P:Ideal L)(Q:Ideal R)(f:L):
  aE3 P Q (lmap K ι τ f)=a6O K Prod.fst (a9j P f):=by
 ext ⟨x,y⟩
 change aeval (Sum.elim x.val y.val) (rename Sum.inl f)=aeval x.val f
 rw[aeval_rename];rfl
theorem uCV(P:Ideal L)(Q:Ideal R)(f:R):
  aE3 P Q (rmap K ι τ f)=a6O K Prod.snd (a9j Q f):=by
 ext ⟨x,y⟩
 change aeval (Sum.elim x.val y.val) (rename Sum.inr f)=aeval y.val f
 rw[aeval_rename];rfl
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem uCn(hp:P.IsPrime):RingHom.ker (a9j P)=P:=by
 ext f
 rw[RingHom.mem_ker]
 constructor
 · intro h
   rw[←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
   exact fun x hx=>congrFun h ⟨x,hx⟩
 intro h
 ext x
 exact x.property f h
theorem acv(hp:P.IsPrime){f:L}:
  (∀x:pts P,aeval x.val f=0)↔f∈P:=by
 conv=>rhs;rw[←uCn hp]
 rw[RingHom.mem_ker]
 exact⟨fun h=>funext h,fun h x=>congrFun h x⟩
theorem find(hp:P.IsPrime){f:L}(hf:f∉P):
  ∃x:pts P,aeval x.val f≠0:=not_forall.mp (mt (acv hp).mp hf)
end
/- AtlasOuterPrime71 -/
section
theorem uC6(x:ι→K)(f:Z):
  ∃g:R, ∀y:τ→K,aeval y g=aeval (Sum.elim x y) f:=by
 refine⟨aeval (Sum.elim (C ∘ x) MvPolynomial.X) f,?_⟩
 intro y
 have he:(aeval y).comp (aeval (Sum.elim (C ∘ x) MvPolynomial.X))=aeval (Sum.elim x y):=by
  ext i
  cases i<;>simp
 exact DFunLike.congr_fun he f
theorem uC5(y:τ→K)(f:Z):
  ∃g:L, ∀x:ι→K,aeval x g=aeval (Sum.elim x y) f:=by
 refine⟨aeval (Sum.elim MvPolynomial.X (C ∘ y)) f,?_⟩
 intro x
 have he:(aeval x).comp (aeval (Sum.elim MvPolynomial.X (C ∘ y)))=aeval (Sum.elim x y):=by
  ext i
  cases i<;>simp
 exact DFunLike.congr_fun he f
theorem svO{f:Z}:f∈outer P Q↔
  ∀x:pts P, ∀y:pts Q,aeval (Sum.elim x.val y.val) f=0:=by
 rw[outer,RingHom.mem_ker]
 exact⟨fun h x y=>congrFun h (x,y),fun h=>funext (fun x=>h x.1 x.2)⟩
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem svQ(hp:P.IsPrime)(hq:Q.IsPrime):(outer P Q).IsPrime:=by
 constructor
 · intro he
   obtain⟨x,hx⟩:=find hp hp.one_notMem
   obtain⟨y,hy⟩:=find hq hq.one_notMem
   have ht:(1:Z)∈outer P Q:=by rw[he];trivial
   exact one_ne_zero (by simpa only[map_one] using (svO.mp ht x y))
 intro f g h
 rw[svO] at h ⊢
 rw[svO]
 by_contra! hh
 obtain⟨⟨x,y,hf⟩,⟨x',y',hg⟩⟩:=hh
 obtain⟨q,h₁⟩:=uC6 x.val f
 obtain⟨r,h₂⟩:=uC6 x'.val g
 have hq₁:q∉Q:=fun ht=>hf ((h₁ y.val).symm.trans (y.property _ ht))
 have hq₂:r∉Q:=fun ht=>hg ((h₂ y'.val).symm.trans (y'.property _ ht))
 obtain⟨z,hz⟩:=find hq (fun h:q*r∈Q=>(hq.mem_or_mem h).elim hq₁ hq₂)
 rw[map_mul,h₁,h₂] at hz
 obtain⟨a,ha⟩:=uC5 z.val f
 obtain⟨b,hb⟩:=uC5 z.val g
 have ht:a*b∈P:=by
  rw[←acv hp]
  intro t
  rw[map_mul,ha,hb,←map_mul]
  exact h t z
 rcases hp.mem_or_mem ht with h|h
 · exact left_ne_zero_of_mul hz ((ha x.val).symm.trans (x.property _ h))
 · exact right_ne_zero_of_mul hz ((hb x'.val).symm.trans (x'.property _ h))
end
/- AtlasOuterCol71 -/
section
section
variable{M N:Type} [CommRing M][CommRing N][Algebra K M][Algebra K N]
  {W:Submodule K M}
theorem uDf(h:amg W)(φ:M →ₐ[K] N):amg (W.map φ.toLinearMap):=by
 have:=h.2
 exact⟨⟨1,h.1,map_one φ⟩,inferInstance⟩
theorem col_map(h:amg W)(φ:M →ₐ[K] N):
  col (RingHom.ker φ) W=finrank K (W.map φ.toLinearMap):=by
 have:=h.2
 have he:LinearMap.ker φ.toLinearMap=(RingHom.ker φ).restrictScalars K:=by ext;rfl
 have hi:=dUF W φ.toLinearMap
 rw[he] at hi
 rw[ucz];omega
end
theorem syj(τ:Type)(ha:amg A):amg (m5w τ A):=uDf ha _
theorem stp(ι:Type)(hb:amg B):amg (m5v ι B):=uDf hb _
theorem sto(ha:amg A)(hb:amg B):amg (dual A B):=
 (syj τ ha).mul (stp ι hb)
theorem ssl(hD:amg D)(hE:amg E):amg (both D E):=by
 have:=(syj τ hD).2
 have:=(stp ι hE).2
 exact⟨Submodule.mem_sup_left (syj τ hD).1,by unfold both;infer_instance⟩
theorem uCP(P:Ideal L)(Q:Ideal R)(A:Submodule K L):
  (m5w τ A).map (aE3 P Q).toLinearMap =
   left (pts Q) (A.map (a9j P).toLinearMap):=by
 rw[m5w,carry,left,←Submodule.map_comp,←Submodule.map_comp]
 exact congrArg (fun g=>A.map g) (LinearMap.ext (uCW P Q))
theorem uCN(P:Ideal L)(Q:Ideal R)(B:Submodule K R):
  (m5v ι B).map (aE3 P Q).toLinearMap =
   right (pts P) (B.map (a9j Q).toLinearMap):=by
 rw[m5v,carry,right,←Submodule.map_comp,←Submodule.map_comp]
 exact congrArg (fun g=>B.map g) (LinearMap.ext (uCV P Q))
def aFJ(P:Ideal L)(D A:Submodule K L):Seq:=fun i=>col P (D^i*A)
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem uCo(hp:P.IsPrime)(hD:amg D)(ha:amg A):
  aFJ P D A=a6o (D.map (a9j P).toLinearMap) (A.map (a9j P).toLinearMap):=by
 ext i
 rw[aFJ,a6o,←Submodule.map_pow,←Submodule.map_mul,
  ←col_map ((hD.pow i).mul ha),uCn hp]
theorem uCS(hp:P.IsPrime)(hq:Q.IsPrime)(hD:amg D)(hE:amg E)
  (ha:amg A)(hb:amg B):
  aFJ (outer P Q) (both D E) (dual A B)=gkL (aFJ P D A) (aFJ Q E B):=by
 ext i
 rw[uCo hp hD ha,uCo hq hE hb,←uC9
  (uDf hD _) (uDf hE _) (uDf ha _) (uDf hb _)]
 rw[aFJ,outer,col_map (((ssl hD hE).pow _).mul (sto ha hb)),
  Submodule.map_mul,Submodule.map_pow,both,dual,Submodule.map_mul,Submodule.map_sup,
  uCN,uCP,uCN,uCP]
 rfl
end
/- AtlasOuterChanges71 -/
section
def changes(P:Ideal L)(D A:Submodule K L)(l:List (Submodule K L)):Seq:=
 fun i=>aIu l (col P) (D^i*A)
def separate(l:List (Submodule K L))(r:List (Submodule K R)):=
 l.map (m5w τ) ++ r.map (m5v ι)
theorem uCr(P:Ideal L)(D A F:Submodule K L)(l:List (Submodule K L)):
  changes P D A (F::l)=fun i=>changes P D (A*F) l i-changes P D A l i:=by
 ext i
 rw[changes,changes,changes,udP,mul_assoc]
theorem uCs(P:Ideal L)(D A:Submodule K L)(l:List (Submodule K L))(n t:ℕ):
  diff^[n] (changes P D A l) t=changes P D A (List.replicate n D ++ l) t:=by
 induction n generalizing t with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih,List.replicate_succ,List.cons_append]
  unfold changes
  rw[udP,pow_succ,mul_right_comm _ D A]
theorem uDg(τ:Type)(A D:Submodule K L):
  m5w τ (A*D)=m5w τ A*m5w τ D:=Submodule.map_mul _ _ _
theorem uCy(ι:Type)(B E:Submodule K R):
  m5v ι (B*E)=m5v ι B*m5v ι E:=Submodule.map_mul _ _ _
theorem uCx(A D:Submodule K L)(B:Submodule K R):
  dual A B*m5w τ D=dual (A*D) B:=by rw[dual,dual,uDg,mul_right_comm]
theorem uCw(A:Submodule K L)(B E:Submodule K R):
  dual A B*m5v ι E=dual A (B*E):=by rw[dual,dual,uCy,mul_assoc]
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem uCR(hp:P.IsPrime)(hq:Q.IsPrime)(hD:amg D)(hE:amg E)
  (ha:amg A)(hb:amg B)(hl:hEW l)(hr:hEW r):
  changes (outer P Q) (both D E) (dual A B) (separate l r) =
   gkL (changes P D A l) (changes Q E B r):=by
 induction l generalizing A with
 | nil=>
  induction r generalizing B with
  | nil=>exact uCS hp hq hD hE ha hb
  | cons a r ih=>
   have hg:=hr _ (List.mem_cons_self ..)
   rw[show separate ([]:List (Submodule K L)) (a::r) =
    m5v ι a :: separate ([]:List (Submodule K L)) r from rfl,uCr,uCw,
    ih (hb.mul hg) hr.tail,ih hb hr.tail,uCr Q,uCE]
 | cons a l ih=>
  have hg:=hl _ (List.mem_cons_self ..)
  rw[show separate (a::l) r=m5w τ a :: separate l r from rfl,uCr,
   uCx,ih (ha.mul hg) hl.tail,ih ha hl.tail,uCr P,uCD]
end
/- AtlasAxisTrace71 -/
section
variable{α β:Type} [Fintype α][Fintype β]
variable{U:α→ Submodule K (MvPolynomial ι K)}{W:β→ Submodule K (MvPolynomial τ K)}
def sets(D:Submodule K L)(l:List (Submodule K L)):=canon (D::l)
theorem uC4[Finite ι](hD:amg D)(hl:hEW l):Valid (sets D l):=
 sso (hl.cons hD)
theorem uC2(D:Submodule K L)(l:List (Submodule K L)):
  ∃i,sets D l i=D:=ssn (List.mem_cons_self ..)
theorem uC3{A:Submodule K L}(D:Submodule K L)(ha:A∈l):
  ∃i,sets D l i=A:=ssn (List.mem_cons_of_mem D ha)
theorem uCq[Finite ι][Infinite K](hD:amg D)(hl:hEW l)
  (hd:dim P≤n+l.length):
  ∃t, ∀j≥t,diff^[n] (changes P D (product (sets D l)^j) l) =
   fun _=>symbol P (List.replicate n D ++ l):=by
 let u:=sets D l
 have hm:∀y∈List.replicate n D ++ l, ∃i,u i=y:=by
  intro y hy
  rcases List.mem_append.mp hy with h|h
  · rw[(List.mem_replicate.mp h).2]
    exact uC2 _ _
  exact uC3 _ h
 obtain⟨a,ha⟩:=(sxv (uC4 hD hl) hm (I:=P) (by simpa)).uniform
 obtain⟨k,hk⟩:=uC2 D l
 refine⟨a,fun j hj=>funext fun i=> ?_⟩
 have hx:=ha (i•dVs k+fun _=>j) (by intro r;exact hj.trans (Nat.le_add_left ..))
 rw[uCs,changes]
 rw[ucY,←product_pow] at hx
 have ht:d4m u (i•dVs k)=D^i:=by
  rw[d4m,prod_eq_single k]
  · simp[u,hk,dVs]
  · intro r _ hr;simp[dVs,hr]
  · simp
 change d4m (sets D l) (i•dVs k)=D^i at ht
 rwa[ht] at hx
def combine(U:α→ Submodule K L)(W:β→ Submodule K R):=
 Sum.elim (m5w τ ∘ U) (m5v ι ∘ W)
theorem uCO{M N:Type} [CommRing M][CommRing N][Algebra K M][Algebra K N]
  (φ:M →ₐ[K] N)(f:α→ Submodule K M)(s:Finset α):
  (∏i∈s,f i).map φ.toLinearMap= ∏i∈s,(f i).map φ.toLinearMap:=by
 induction s using Finset.induction_on with
 | empty=>simp[Submodule.map_one]
 | @insert i s hi ih=>rw[prod_insert hi,Submodule.map_mul,prod_insert hi,ih]
theorem uCt(U:α→ Submodule K L)(W:β→ Submodule K R):
  product (combine U W)=dual (product U) (product W):=by
 simp only[product,d4m,pow_one,Fintype.prod_sum_type,combine,Sum.elim_inl,Sum.elim_inr,
  Function.comp_apply,dual,m5w,m5v,carry,uCO]
def linked(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R)):=
 extend (combine (sets D l) (sets E r)) (both D E)
theorem uCM[Finite ι][Finite τ](hD:amg D)(hE:amg E)
  (hl:hEW l)(hr:hEW r):Valid (linked D E l r):=by
 have hg:∀i,amg (linked D E l r i):=by
  rintro (_|(_|_))
  · exact ssl hD hE
  · exact syj _ ((uC4 hD hl).1 _)
  · exact stp _ ((uC4 hE hr).1 _)
 have hu:=fun i=>(hg i).1
 refine⟨hg,ifg (ud2 hu) ?_⟩
 rintro (i|i)
 · apply ud1 hu (some (.inl none))
   exact⟨MvPolynomial.X i,show MvPolynomial.X i∈restrictTotalDegree ι K 1 from by simp[mem_restrictTotalDegree],
    rename_X _ _⟩
 · apply ud1 hu (some (.inr none))
   exact⟨MvPolynomial.X i,show MvPolynomial.X i∈restrictTotalDegree τ K 1 from by simp[mem_restrictTotalDegree],
    rename_X _ _⟩
theorem uCK(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R))(n:ℕ):
  ∀y∈List.replicate n (both D E) ++ separate l r, ∃i,linked D E l r i=y:=by
 intro y hy
 rcases List.mem_append.mp hy with h|h
 · exact⟨none,(List.mem_replicate.mp h).2.symm⟩
 rcases List.mem_append.mp h with h|h
 · obtain⟨a,ha,rfl⟩:=List.mem_map.mp h
   obtain⟨i,hi⟩:=uC3 D ha
   exact⟨some (.inl i),congrArg (m5w τ) hi⟩
 obtain⟨a,ha,rfl⟩:=List.mem_map.mp h
 obtain⟨i,hi⟩:=uC3 E ha
 exact⟨some (.inr i),congrArg (m5v ι) hi⟩
end
/- AtlasOuterSymbol71 -/
section
theorem uCL(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R))(n:ℕ):
  product (linked D E l r)^n=(both D E)^n *
   dual (product (sets D l)^n) (product (sets E r)^n):=by
 have he:product (linked D E l r) =
   product (combine (sets D l) (sets E r))*both D E:=by
  rw[linked,product,udW,pow_one];rfl
 rw[he,uCt,mul_pow,mul_comm,dual,dual,mul_pow]
 simp only[m5w,m5v,carry,Submodule.map_pow]
variable[Finite ι][Finite τ][IsAlgClosed K][Infinite K]
theorem uCT(hp:P.IsPrime)(hq:Q.IsPrime)(hD:amg D)(hE:amg E)
  (hl:hEW l)(hr:hEW r)(hP:dim P≤n+l.length)
  (hQ:dim Q≤ m+r.length)(hd:dim (outer P Q)≤n+m+l.length+r.length):
  symbol (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
   symbol P (List.replicate n D ++ l)*symbol Q (List.replicate m E ++ r):=by
 have ht:dim (outer P Q)≤(List.replicate (n+m) (both D E) ++ separate l r).length:=by
  simpa only[separate,List.length_append,List.length_replicate,List.length_map,add_assoc] using hd
 obtain⟨a,ha⟩:=(sxv (uCM hD hE hl hr)
  (uCK D E l r (n+m)) ht).uniform
 obtain⟨b,hb⟩:=uCq hD hl hP
 obtain⟨c,hc⟩:=uCq hE hr hQ
 let t:=a+b+c
 have he:=ha (fun _=>t) (fun _=>show a≤t from by unfold t;omega)
 rw[←product_pow,uCL] at he
 have hx:=uCB (hb t (by unfold t;omega)) (hc t (by unfold t;omega))
 rw[←uCR hp hq hD hE ((uC4 hD hl).ud0.pow t)
  ((uC4 hE hr).ud0.pow t) hl hr] at hx
 have hi:=congrFun hx t
 rw[uCs,changes] at hi
 exact he.symm.trans hi
theorem svP(hp:P.IsPrime)(hq:Q.IsPrime)(hD:amg D)(hE:amg E)
  (hl:hEW l)(hr:hEW r)(hP:dim P≤n+l.length)
  (hQ:dim Q≤ m+r.length)(hd:dim (outer P Q)≤n+m+l.length+r.length):
  mixed (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
   mixed P (List.replicate n D ++ l)*mixed Q (List.replicate m E ++ r):=by
 rw[mixed,uCT hp hq hD hE hl hr hP hQ hd,Int.cast_mul];rfl
end
/- AtlasOuterDim71 -/
section
variable[Finite ι][Finite τ][IsAlgClosed K][Infinite K]
theorem qs1(hp:P.IsPrime)(hq:Q.IsPrime)(hD:amg D)(hE:amg E)
  (hP:dim P≤n)(hQ:dim Q≤ m)(hd:dim (outer P Q)≤n+m):
  mixed (outer P Q) (List.replicate (n+m) (both D E)) =
   mixed P (List.replicate n D)*mixed Q (List.replicate m E):=by
 have hh:=svP (l:=[]) (r:=[]) hp hq hD hE
  (by simp[hEW]) (by simp[hEW]) hP hQ hd
 simpa only[separate,List.map_nil,List.nil_append,List.append_nil] using hh
theorem svN(hp:P.IsPrime)(hq:Q.IsPrime):
  dim (outer P Q)=dim P+dim Q:=by
 have ha:=ptD ι K
 have hb:=ptD τ K
 have hh:=ssl ha hb
 let D:=both (standard ι K) (standard τ K)
 have hm:ifa D:=by
  apply ifg hh.1
  rintro (i|i)
  · exact Submodule.mem_sup_left ⟨MvPolynomial.X i,by simp[standard,mem_restrictTotalDegree],rename_X _ _⟩
  · exact Submodule.mem_sup_right ⟨MvPolynomial.X i,by simp[standard,mem_restrictTotalDegree],rename_X _ _⟩
 rcases lt_trichotomy (dim (outer P Q)) (dim P+dim Q) with hl|he|hl
 · have ht:=qs1 hp hq ha hb le_rfl le_rfl hl.le
   rw[udL (hEW.replicate hh _) (by simpa using hl)] at ht
   exact((mul_pos (pta hp.ne_top ha (ptC _ _))
    (pta hq.ne_top hb (ptC _ _))).ne ht).elim
 · exact he
 let a:=dim (outer P Q)-dim Q
 have e:dim (outer P Q)=a+dim Q:=by unfold a;omega
 have ht:=pta (svQ hp hq).ne_top hh hm
 rw[deg,e,qs1 hp hq ha hb (by omega) le_rfl e.le,
  udL (hEW.replicate ha _) (by simp;omega),zero_mul] at ht
 exact(lt_irrefl _ ht).elim
end
/- AtlasJoinPower71 -/
section
section
variable{M:Type} [CommRing M][Algebra K M]
 {U V W:Submodule K M}
theorem uCI(h:∀i j:ℕ,i+j=n→U^i*V^j≤W):
  (U⊔V)^n≤W:=by
 induction n generalizing W with
 | zero=>simpa using h 0 0 rfl
 | succ n ih=>
  rw[uCJ]
  refine sup_le (by simpa using h (n+1) 0 rfl) ?_
  have hq:∀i j:ℕ,i+j=n→U^i*V^j ≤
    ⨆ k∈range (n+1),U^k*V^(n-k):=by
   intro i j e
   rw[show j=n-i by omega]
   exact le_iSup₂_of_le i (mem_range.mpr (by omega)) le_rfl
  refine le_trans (mul_le_mul' (le_refl V) (ih hq)) ?_
  rw[Submodule.mul_iSup]
  refine iSup_le fun i=> ?_
  rw[Submodule.mul_iSup]
  refine iSup_le fun hi=> ?_
  rw[mul_left_comm,←pow_succ']
  have:=mem_range.mp hi
  exact h _ _ (by omega)
theorem uCH(hu:U^n≤W)(hv:V^n≤W):
  (U⊔V)^(n+n)≤W*(U⊔V)^n:=by
 apply uCI
 intro i j h
 rcases le_total n i with he|he
 · obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le he
   rw[pow_add,mul_assoc]
   refine mul_le_mul' hu ?_
   rw[show n=k+j by omega]
   rw[pow_add]
   exact mul_le_mul' (pow_le_pow_left' le_sup_left _) (pow_le_pow_left' le_sup_right _)
 have hj:n≤j:=by omega
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
 rw[mul_comm,pow_add,mul_assoc]
 refine mul_le_mul' hv ?_
 rw[show n=k+i by omega,pow_add]
 exact mul_le_mul' (pow_le_pow_left' le_sup_right _) (pow_le_pow_left' le_sup_left _)
theorem uCX(hu:amg U)(hv:amg V)(hw:amg W)(h:U^n≤W)(h':V^n≤W)
  (k:ℕ):(U⊔V)^(k*n)≤W^(k+1):=by
 induction k with
 | zero=>simpa using Submodule.one_le.mpr hw.1
 | succ k ih=>
  cases k with
  | zero=>
   rw[Nat.zero_add,one_mul,pow_succ W,pow_one]
   apply uCI
   intro i j hij
   exact mul_le_mul' ((ifG hu.1 (show i≤n by omega)).trans h)
    ((ifG hv.1 (show j≤n by omega)).trans h')
  | succ k=>
   rw[show(k+1+1)*n=n+n+k*n by ring,pow_add]
   refine le_trans (mul_le_mul' (uCH h h') le_rfl) ?_
   rw[mul_assoc,←pow_add,show n+k*n=(k+1)*n by ring,pow_succ' W]
   exact mul_le_mul' le_rfl ih
end
variable[Finite ι][Infinite K]
theorem aha(hl:hEW l)(hd:dim P≤l.length+1)
  (ha:amg A)(hb:amg D)(h:∀i:ℕ,A^(i*n)≤D^(i+1)):
  n*mixed P (A::l)≤mixed P (D::l):=by
 by_contra! h₀
 obtain⟨i,hi⟩:=exists_nat_gt (mixed P (D::l)/(n*mixed P (A::l)-mixed P (D::l)))
 rw[div_lt_iff₀ (sub_pos.mpr h₀)] at hi
 have ht:=hJu hl hd (ha.pow _) (hb.pow _) (h i)
 rw[hJv hl hd ha,hJv hl hd hb] at ht
 push_cast at ht
 linarith only[ht,hi]
theorem ss9{x y:L}{U V:Submodule K L}
  (hl:hEW l)(hd:dim P≤l.length+1)
  (ha:amg U)(hb:amg V)(hw:amg D)(hx:x∈U)(hy:y∈V)
  (h:U^n≤D)(h':V^n≤D):
  n*mixed P (j4Q K (x-y)::l)≤mixed P (D::l):=by
 have hg:j4Q K (x-y)≤U⊔V:=by
  apply Submodule.span_le.mpr
  rintro _ (rfl|hr)
  · exact Submodule.mem_sup_left ha.1
  rw[Set.mem_singleton_iff] at hr
  rw[hr];exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
 exact aha hl hd (m6V _) hw fun k=>
  (pow_le_pow_left' hg _).trans (uCX ha hb hw h h' k)
end
/- AtlasThrough71 -/
section
open ahk.Geo.baE
variable{f:MvPolynomial ι K}{x:ι→K}
variable{S:List (Ideal (MvPolynomial ι K))}{l₀:List (MvPolynomial ι K)}
variable[Finite ι][Infinite K]
theorem aCG(hp:P.IsPrime)(hd:dim P=n+1)(h:Divisor P f n S)
  (hx:x∈zeroLocus K P)(hz:aeval x f=0):
  ∃J∈S,x∈zeroLocus K J:=by
 have hh:=h.kdA _ _ (kfw (afF.mpr hz))
 by_contra! hn
 have he:(S.map ((fAl x).mass n)).sum=0:=by
  apply List.sum_eq_zero
  intro t ht
  obtain⟨J,hj,rfl⟩:=List.mem_map.mp ht
  exact kfu (hn J hj)
 rw[he,Nat.cast_one,one_mul] at hh
 exact not_le.mpr zero_lt_one ((r5u hp hd hx).trans hh)
structure n5E(P:Ideal L) (n:ℕ) (l₀:List L) (S:List (Ideal L)):Prop where
 has:∀J∈S,J.IsPrime∧P≤J∧dim J=n∧ ∀f∈l₀,f∈J
 covers:∀x∈zeroLocus K P,(∀f∈l₀,aeval x f=0) →
  (∃J∈S,x∈zeroLocus K J) ∨
  ∃J:Ideal L,J.IsPrime∧P≤J∧n<dim J∧(∀f∈l₀,f∈J)∧x∈zeroLocus K J
 bound:∀r:List (Submodule K L),hEW r→ r.length=n →
  (S.map (fun J=>mixed J r)).sum≤mixed P (l₀.map (j4Q K) ++ r)
theorem swd(l:List L):hEW (l.map (j4Q K)):=by
 intro D h
 obtain⟨x,_,rfl⟩:=List.mem_map.mp h
 exact m6V _
theorem swb{l r:List (Submodule K L)}(hl:hEW l)(hr:hEW r):
  hEW (l++r):=fun _ h=>(List.mem_append.mp h).elim (hl _) (hr _)
theorem stV{T:Type}(S:List T)(f:T→ List T)(g:T→ℚ):
  ((S.flatMap f).map g).sum=(S.map (fun i=>((f i).map g).sum)).sum:=by
 induction S with
 | nil=>rfl
 | cons a l ih=>simp only[List.flatMap_cons,List.map_append,List.sum_append,ih,
   List.map_cons,List.sum_cons]
end
end
end baw.baA.External
end
end
end
