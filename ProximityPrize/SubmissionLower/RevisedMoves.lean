import ProximityPrize.SubmissionLower.LinesPhysical7112
import ProximityPrize.SubmissionLower.Sky049
import ProximityPrize.SubmissionLower.Sky056
import ProximityPrize.SubmissionLower.RevisedNorth055
import ProximityPrize.SubmissionLower.RevisedQuartzFinish
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
/- QuoinMix71 -/
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit(p:ℚ):=
 if p≤μ then ρ*(p-μ) else if p≤Λ then ρ*(p-μ)/(1-p) else p-μ
def debit(p:ℚ):=η₀*max (p-Λ) 0
def loss(p:ℚ):=max (μ-p) 0
theorem average{p:ℚ}(hl:0≤p)(hp:p≤1):
  ρ*(p-μ)≤(1-p)*credit p+p*debit p:=by
 unfold credit debit
 split_ifs with h h'
 · rw[max_eq_right (by linarith:p-Λ≤0)]
   nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
 · rw[max_eq_right (by linarith:p-Λ≤0),mul_div_cancel₀ _ (by linarith:1-p≠0)]
   linarith
 · rw[max_eq_left (by linarith:0≤p-Λ)]
   nlinarith [mul_nonneg (by linarith:0≤p-Λ) (by linarith:0≤η₀*p-(p-μ))]
theorem credit_low{p:ℚ}(h:p≤μ):credit p= -ρ*loss p:=by
 rw[credit,ite_eq_left h,loss,max_eq_left (by linarith:0≤μ-p)]
 ring
theorem credit_bound(p:ℚ):credit p≤p-μ+Λ*loss p:=by
 by_cases h:p≤μ
 · rw[credit_low h,loss,max_eq_left (by linarith:0≤μ-p)]
   linarith
 rw[loss,max_eq_right (by linarith:μ-p≤0),mul_zero,add_zero,credit,ite_eq_right h]
 split_ifs with h'
 · rw[div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤p-μ) (by linarith:0≤Λ-p)]
 · exact le_rfl
theorem credit_l{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:p≤t):
  (1-t)*credit p≤ρ*(t-μ):=by
 unfold credit
 split_ifs with h h'
 · have hn:=mul_nonpos_of_nonneg_of_nonpos (by linarith:0≤1-t)
    (by linarith:ρ*(p-μ)≤0)
   linarith
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   linarith
 · linarith
theorem credit_r{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:t≤p):
  (1-t)*credit p≤α₀*(p-μ)-(Λ-μ)*(t-μ):=by
 unfold credit
 split_ifs with h h'
 · have:p=μ:=by linarith
   have:t=μ:=by linarith
   subst p t
   norm_num
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤Λ-p) (by linarith:0≤p-t)]
 · nlinarith [mul_nonneg (by linarith:0≤t-μ) (by linarith:0≤p-Λ)]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{x r y l u a c v t:ℚ}
theorem test_bound(hx:0≤x)(hx':x≤804/10000)
  (hl:0≤l)(hl':l≤155/1000)
  (h:μ-x-l-(μ-y-((γ₀+x)*μ+r)-(Λ*l+u))≤κ₀*(μ-x-l-450/N₀)^2+ε₀):
  r+u<404/1000*x-y+2*κ₀*l*x:=by
 linarith only[h,hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low(hx:0≤x)(ha:0≤a)(ha':a≤155/1000)
  (hv:(137047/262144)*v≤(γ₀+x)*(a-v))(hc:c≤r+v-ρ*a):
  c≤r+202/1000*x:=by
 have hp:0<α₀+x:=by linarith
 apply(mul_le_mul_iff_right₀ hp).mp
 linarith only[hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
  mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small(hx:0≤x)(hy:0≤y)
  (hr:r<404/1000*x-y)(ht:(γ₀+x)*(t-μ)≤r):t≤Λ:=by
 by_contra! hn
 linarith only[hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
  (by linarith:0≤γ₀+x)]
theorem extra_high(hx:0≤x)(hx':x≤804/10000)(hy:0≤y)
  (hr:r<404/1000*x-y)(hm:μ≤t)(ht:(γ₀+x)*(t-μ)≤r)
  (hc:(1-t)*c≤α₀*r+((137047/262144)*ρ-(Λ-μ)*(γ₀+x))*(t-μ)):
  c≤r+202/1000*x:=by
 have h:t≤Λ:=threshold_small hx hy hr ht
 have hs:0<γ₀+x:=by linarith
 have h0:0≤r:=le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
 have h1:0≤(137047/262144)*ρ-(Λ-μ)*(γ₀+x):=by linarith
 have h2:(γ₀+x)*(1-t)*c≤ρ*(α₀+x)*r:=by
  linarith only[mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
 have h3:ρ*(α₀+x)≤3/2*((γ₀+x)*(1-t)):=by linarith only[hx,hy,hr,ht]
 have h4:c≤3/2*r:=by
  apply(mul_le_mul_iff_right₀ (mul_pos hs (by linarith:0<1-t))).mp
  linarith only[h2,mul_le_mul_of_nonneg_right h3 h0]
 linarith
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def frac(s:Finset ι):ℚ:=s.card/N₀
def part(s:Finset ι)(f:ι→ℚ):ℚ:=(∑i∈s,f i)/N₀
theorem frac_nonneg(s:Finset ι):0≤frac s:=by unfold frac;positivity
theorem frac_sdiff(h:s⊆b):frac (b \ s)=frac b-frac s:=by
 unfold frac
 rw[card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff(h:s⊆b)(f:ι→ℚ):part (b \ s) f=part b f-part s f:=by
 unfold part
 rw[sum_sdiff_eq_sub h,sub_div]
theorem part_const(s:Finset ι)(q:ℚ):part s (fun _=>q)=frac s*q:=by
 unfold part frac
 rw[sum_const,nsmul_eq_mul]
 ring
theorem part_add(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i+g i)=part s f+part s g:=by
 unfold part
 rw[sum_add_distrib,add_div]
theorem part_sub(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i-g i)=part s f-part s g:=by
 unfold part
 rw[sum_sub_distrib,sub_div]
theorem part_mul(s:Finset ι)(q:ℚ)(f:ι→ℚ):
  part s (fun i=>q*f i)=q*part s f:=by
 unfold part
 rw[←mul_sum,mul_div_assoc]
theorem part_mono(h:∀i∈s,f i≤g i):part s f≤part s g:=
 div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset(h:s⊆b)(hf:∀i∈b,0≤f i):part s f≤part b f:=
 div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _=>hf i hi) (by norm_num)
theorem part_pos(h:∀i∈s,0≤f i):0≤part s f:=
 div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr(h:∀i∈s,f i=g i):part s f=part s g:=by
 unfold part
 rw[sum_congr rfl h]
theorem pick_bottom(p:ι→ℚ){k:ℕ}(hk:0<k)(h:k≤b.card):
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
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem pick_top(h:frac b≤227/1000)(hf:∀i∈b,0≤f i):
  ∃s⊆b,frac s≤155/1000∧η₀*part b f≤part s f:=by
 by_cases hb:b.card=0
 · rw[card_eq_zero.mp hb] at *
   exact⟨∅,Subset.rfl,by norm_num[frac],by simp[part]⟩
 let k:=(681*b.card+999)/1000
 have hk:0<k:=by unfold k;omega
 obtain⟨s,hs,hc,t,hs',ho'⟩:=pick_bottom (fun i=> -f i) hk (b:=b) (by unfold k;omega)
 have hs1:681*b.card≤1000*s.card:=by unfold k at hc;omega
 have hs2:1000*s.card≤681*b.card+999:=by unfold k at hc;omega
 have hs3:681*(b.card:ℚ)≤1000*s.card:=by exact_mod_cast hs1
 have hs4:1000*(s.card:ℚ)≤681*b.card+999:=by exact_mod_cast hs2
 have hq:η₀*frac b≤frac s:=by unfold frac;linarith
 refine⟨s,hs,by unfold frac at *;linarith,?_⟩
 let r:=max (-t) 0
 have h1:part s (fun _=>r)≤part s f:=part_mono fun i hi=>
  max_le (by linarith [hs' i hi]) (hf i (hs hi))
 have h2:part (b \ s) f≤part (b \ s) (fun _=>r):=part_mono fun i hi=>
  le_max_of_le_left (by linarith [ho' i hi])
 rw[part_const] at h1
 rw[part_const,part_sdiff hs,frac_sdiff hs] at h2
 linarith only[h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _:0≤r)]
def hot(p:ι→ℚ)(b:Finset ι):=b.filter fun i=>Λ<p i
theorem remove_hot(h:frac (hot p b)≤227/1000):
  ∃s⊆b,frac s≤155/1000∧Λ*frac s+part b (fun i=>debit (p i))≤part s p:=by
 let f (i:ι):=p i-Λ
 have hh:∀i∈hot p b,0≤f i:=
  fun i hi=>sub_nonneg.mpr (mem_filter.mp hi).2.le
 obtain⟨s,hs,hs',hf⟩:=pick_top h hh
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
 rw[part_sub,part_const] at hf
 unfold debit
 rw[part_mul]
 linarith
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
variable{x r y t:ℚ}
 (hs:s⊆b)(hc:frac s=(137047/262144))(ho:frac (b \ s)=γ₀+x)
 (hr:part (b \ s) (fun i=>p i-μ)=r)
 (hl:∀i∈s,p i≤t)(hh:∀i∈b \ s,t≤p i)
 (hx:0≤x)(hx':x≤804/10000)(hy:0≤y)(hr':r<404/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit(ht:t≤μ)(ha:part b (fun i=>loss (p i))≤155/1000):
  part b (fun i=>credit (p i))≤r+202/1000*x:=by
 let L i:=loss (p i)
 let C i:=credit (p i)
 have h1:part s (fun _=>μ-t)≤part s L:=
  part_mono fun i hi=>le_max_of_le_left (by linarith [hl i hi])
 have h2:part (b \ s) L≤part (b \ s) (fun _=>μ-t):=
  part_mono fun i hi=>max_le (by linarith [hh i hi]) (by linarith)
 rw[part_const,hc] at h1
 rw[part_const,ho] at h2
 have he:part s C=part s (fun i=> -ρ*L i):=
  part_congr fun i hi=>credit_low ((hl i hi).trans ht)
 rw[part_mul] at he
 have hg:part (b \ s) C≤part (b \ s) (fun i=>p i-μ+Λ*L i):=
  part_mono fun i _=>credit_bound _
 rw[part_add,hr,part_mul,part_sdiff hs C] at hg
 apply extra_low (a:=part b L) (v:=part (b \ s) L) hx
  (part_pos fun _ _=>le_max_right _ _) ha
 · linarith only[part_sdiff hs L,h2,mul_le_mul_of_nonneg_left h1
    (by linarith:0≤γ₀+x),congrArg (fun q=>(γ₀+x)*q) (part_sdiff hs L)]
 · change part b C≤_
   linarith only[he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit(ht:μ≤t):
  part b (fun i=>credit (p i))≤r+202/1000*x:=by
 have hm:part (b \ s) (fun _=>t-μ)≤part (b \ s) (fun i=>p i-μ):=
  part_mono fun i hi=>sub_le_sub (hh i hi) le_rfl
 rw[part_const,ho,hr] at hm
 have h:=threshold_small hx hy hr' hm
 have h1:part s (fun i=>(1-t)*credit (p i))≤part s (fun _=>ρ*(t-μ)):=
  part_mono fun i hi=>credit_l ht h (hl i hi)
 have h2:part (b \ s) (fun i=>(1-t)*credit (p i)) ≤
   part (b \ s) (fun i=>α₀*(p i-μ)-(Λ-μ)*(t-μ)):=
  part_mono fun i hi=>credit_r ht h (hh i hi)
 rw[part_mul,part_const,hc] at h1
 rw[part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
 apply extra_high hx hx' hy hr' ht hm
 linarith only[h1,h2]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def Pass(w b:Finset ι)(p:ι→ℚ):Prop:=
 ∀s⊆b,s.card=137047→ ∀m⊆w \ b,
  frac m-(part s p+part m p)≤κ₀*(frac m-450/N₀)^2+ε₀
def score(w b:Finset ι)(p:ι→ℚ):=
 part b (fun i=>credit (p i))+part (w \ b) (fun i=>debit (p i))
theorem label_bound(hw:w.card=262144)(hb:b⊆w)
  (hmin:178305≤b.card)(hmax:b.card≤199370)
  (ha:part w (fun i=>loss (p i))≤155/1000)
  (hh:frac (hot p w)≤227/1000)
  (hy:part w p≤μ)(htest:Pass w b p):
  score w b p<Λ*(μ-frac (w \ b))-(μ-part w p):=by
 obtain⟨s,hs,hs',t,hl,hh'⟩:=pick_bottom p (b:=b)
  (by norm_num:0<137047) (by omega)
 let x:=μ-frac (w \ b)
 let y:=μ-part w p
 let r:=part (b \ s) (fun i=>p i-μ)
 have hw':frac w=1:=by norm_num[frac,hw]
 have hc:frac s=(137047/262144):=by norm_num[frac,hs']
 have hx:0≤x:=by
  unfold x
  rw[frac_sdiff hb,hw']
  unfold frac
  linarith [show(178305:ℚ)≤b.card by exact_mod_cast hmin]
 have hx':x≤804/10000:=by
  unfold x
  rw[frac_sdiff hb,hw']
  unfold frac
  linarith [show(b.card:ℚ)≤199370 by exact_mod_cast hmax]
 have ho:frac (b \ s)=γ₀+x:=by
  unfold x
  rw[frac_sdiff hb,hw',frac_sdiff hs,hc]
  ring
 have hr:part (b \ s) p=(γ₀+x)*μ+r:=by
  unfold r
  rw[part_sub,part_const,ho]
  ring
 have he (d:Finset ι) (hd:d⊆w \ b) (hd':frac d≤155/1000)
   (u:ℚ)(hu:Λ*frac d+u≤part d p):
   r+u<404/1000*x-y+2*κ₀*frac d*x:=by
  have hm:=htest s hs hs' _ (sdiff_subset (t:=d))
  rw[frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
  rw[part_sdiff hs] at hr
  apply test_bound hx hx' (frac_nonneg _) hd'
  rw[show μ-x=frac (w \ b) by unfold x;ring,show μ-y=part w p by unfold y;ring]
  linarith only[hm,hr,hu]
 have hr':r<404/1000*x-y:=by
  have hr0:=he ∅ (empty_subset _) (by norm_num[frac]) 0 (by simp[part,frac])
  simpa[frac] using hr0
 have hc':part b (fun i=>credit (p i))≤r+202/1000*x:=by
  rcases le_total t μ with ht|ht
  · exact low_hit hs hc ho (r:=r) rfl hl hh' hx ht
     ((part_subset hb (fun _ _=>le_max_right _ _)).trans ha)
  · exact high_hit hs hc ho (r:=r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
 have hhot:frac (hot p (w \ b))≤227/1000:=by
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
 obtain⟨d,hd,hd',hu⟩:=remove_hot hhot
 have hr2:=he d hd hd' _ hu
 change part b _+part (w \ b) _<Λ*x-y
 linarith only[hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem second(hw:w.card=262144)
  (h2:47889/100000≤part w (fun i=>2*p i-(p i)^2))
  (a:ℚ):
  part w (fun i=>(p i-a)^2)≤(2-2*a)*part w p+a^2-47889/100000:=by
 have h:=part_congr (s:=w) (f:=fun i=>(p i-a)^2)
  (g:=fun i=>(2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _=>by ring)
 rw[h,part_sub,part_add,part_mul,part_const,show frac w=1 by norm_num[frac,hw]]
 linarith
theorem moments(hw:w.card=262144)(hy:part w p≤μ)
  (h2:47889/100000≤part w (fun i=>2*p i-(p i)^2)):
  part w (fun i=>loss (p i))≤155/1000∧frac (hot p w)≤227/1000:=by
 constructor
 · have h:part w (fun i=>(8/10)*loss (p i))≤part w (fun i=>(p i-(μ+1/5))^2):=by
    apply part_mono
    intro i _
    unfold loss
    rcases le_total 0 (μ-p i) with hi|hi
    · rw[max_eq_left hi]
      linarith only[sq_nonneg (p i-μ+1/5)]
    · rw[max_eq_right hi,mul_zero]
      exact sq_nonneg _
   rw[part_mul] at h
   linarith only[hy,h,second hw h2 (μ+1/5)]
 · have h:part (hot p w) (fun _=>(Λ-21/100)^2)≤part w (fun i=>(p i-21/100)^2):=by
    apply le_trans _ (part_subset (filter_subset (fun i=>Λ<p i) w) (fun _ _=>sq_nonneg _))
    apply part_mono
    intro i hi
    exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
   rw[part_const] at h
   linarith only[hy,h,second hw h2 (21/100)]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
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
def miss(i:ι):=d.expect (fun z=>if i∈b z then 0 else 1)
theorem domain(i:ι):0≤d.miss b i∧d.miss b i≤1:=by
 unfold miss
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
  d.expect (fun z=>part (s \ b z) f)=part s (fun i=>d.miss b i*f i):=by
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
 apply part_congr
 intro i _
 unfold F miss
 rw[d.mul,mul_comm]
theorem count(s:Finset ι):
  d.expect (fun z=>frac (s \ b z))=part s (d.miss b):=by
 simpa only[part_const,mul_one] using d.missing b s (fun _=>1)
theorem hitting(s:Finset ι)(h:∀z∈c,b z⊆s)(f:ι→ℚ):
  d.expect (fun z=>part (b z) f)=part s (fun i=>(1-d.miss b i)*f i):=by
 have he:d.expect (fun z=>part (b z) f) =
   d.expect (fun z=>part s f-part (s \ b z) f):=by
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw[part_sdiff (h i hi)]
  ring
 rw[he,d.sub,d.const,d.missing,←part_sub]
 apply part_congr
 intro i _
 ring
end Law
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
 size:w.card=262144
 contained:∀z∈c,b z⊆w
 many:∀z∈c,178305≤(b z).card
 few:∀z∈c,(b z).card≤199370
 pair:∀z∈c, ∀y∈c,y≠z→(b z ∩ b y).card≤136597
namespace Codes
variable(h:Codes c w b)(d:Law c)
include h
theorem mean:part w (d.miss b)≤μ:=by
 rw[←d.count,←d.const μ]
 apply d.mono
 intro z hz
 unfold frac
 rw[card_sdiff_of_subset (h.contained z hz),h.size]
 have hc:(262144-(b z).card:ℕ)≤83839:=by have:=h.many z hz;omega
 linarith [show(((262144-(b z).card:ℕ):ℚ))≤83839 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
  47889/100000≤frac (w \ b z)+part (b z) (d.miss b):=by
 classical
 have h0:d.expect (fun y=>(125547/262144)-(if y=z then (125547/262144) else 0)) ≤
   d.expect (fun y=>frac (w \ b z)+frac (b z \ b y)):=by
  apply d.mono
  intro y hy
  split_ifs with e
  · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
  · have hm:=card_sdiff_add_card_inter (b z) (b y)
    have hi:=h.pair z hz y hy e
    have ht:=h.contained z hz
    have he:125547≤(w \ b z).card+(b z \ b y).card:=by
     rw[card_sdiff_of_subset ht,h.size]
     omega
    have he':(125547:ℚ)≤((w \ b z).card:ℚ)+(b z \ b y).card:=by exact_mod_cast he
    unfold frac
    linarith
 have he:d.expect (fun y=>if y=z then (125547/262144) else 0)=d.wt z*((125547/262144)):=by
  simp[Law.expect,mul_ite,hz]
 rw[d.sub,d.const,he,d.add,d.const,d.count] at h0
 linarith [d.atom z hz]
theorem union_bound:47889/100000≤part w (fun i=>2*d.miss b i-(d.miss b i)^2):=by
 have he:d.expect (fun _=>47889/100000) ≤
   d.expect (fun z=>frac (w \ b z)+part (b z) (d.miss b)):=
  d.mono fun _ hz=>h.row d hz
 rw[d.const,d.add,d.count,d.hitting b w h.contained,←part_add] at he
 apply he.trans
 apply part_mono
 intro i _
 exact le_of_eq (by ring)
end Codes
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible(h:Codes c w b)(d:Law c)(test:∀z∈c,Pass w (b z) (d.miss b)):False:=by
 obtain⟨ha,hh⟩:=moments h.size (h.mean d) (h.union_bound d)
 have he:d.expect (fun z=>score w (b z) (d.miss b)) <
   d.expect (fun z=>Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))):=
  d.strict fun z hz=>label_bound h.size (h.contained z hz) (h.many z hz)
   (h.few z hz) ha hh (h.mean d) (test z hz)
 unfold score at he
 rw[d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
  d.count,←part_add] at he
 have hl:part w (fun i=>ρ*(d.miss b i-μ)) ≤
   part w (fun i=>(1-d.miss b i)*credit (d.miss b i)+d.miss b i*debit (d.miss b i)):=
  part_mono fun i _=>average (d.domain b i).1 (d.domain b i).2
 rw[part_mul,part_sub,part_const,show frac w=1 by norm_num[frac,h.size]] at hl
 linarith only[he,hl]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263561 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force(h:Codes c w b)(d:Law c)
  (he:∀z∈c, ∀T⊆w, ∀e:ℕ,e+137047≤T.card→(T \ b z).card=e →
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
 unfold frac at he'
 simp only[div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
 have hpart:part (s ∪ m) (d.miss b)=part s (d.miss b)+part m (d.miss b):=by
  unfold part
  rw[sum_union hd,add_div]
 rw[sub_div,←hpart,←he']
 unfold frac
 exact le_of_eq (by ring)
end Koala73.Quoin72
end
end

/- QuoinForce71 -/
section
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Quoin72
namespace Weights
variable(W:Weights c j w P L)
def n2FE(hp:0<W.total)(ha:∀z∈c,20000*W.m z≤W.total):Law c where
 wt z:=W.m z/W.total
 nonneg z hz:=div_nonneg (W.pos z hz) hp.le
 atom z hz:=(div_le_iff₀ hp).mpr (by linarith [ha z hz])
 mass:=by
  simp only[div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ hp.ne'
theorem n2hE(hp:0<W.total)(ha:∀z∈c,20000*W.m z≤W.total)
  {g:R}{n:ℕ}(hg:g∉P)(hc:WeightCap w n g)
  (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
  (W.n2FE hp ha).expect (fun z=>(t z:ℚ))*W.total≤n+1:=by
 rw[Law.expect,sum_mul]
 refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
 apply sum_congr rfl
 intro z _
 change W.m z/W.total*(t z:ℚ)*W.total=_
 field_simp
theorem n2hL{a m n q:ℕ}{u M:ℚ}(ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (hq:q≤83839)(ht:263561*(a:ℚ)≤M)(hu:0≤u)
  (he:u*M≤ ↑(q*m+Window.spanCost (q-min q 450)*n)+1):
  u/262144≤131072/263561*((q:ℚ)/262144-450/262144)^2+1/81000:=by
 have ha':(1:ℚ)≤a:=by exact_mod_cast ha
 have hh:4*(q*m+Window.spanCost (q-min q 450)*n)≤4*(83839*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a):=by
  rw[mul_add,←mul_assoc 4 (Window.spanCost (q-min q 450)),mul_comm 4 (Window.spanCost (q-min q 450))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
   (Nat.mul_le_mul (Window.span_le (q-min q 450)) hn)
 have hh':4*((q:ℚ)*m+Window.spanCost (q-min q 450)*(n:ℚ)) ≤
   4*(83839*(10*(a:ℚ)))+ ((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)*(2*a):=by exact_mod_cast hh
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
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Quoin72 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem Weights.n0KW(W:Weights c j w P 262144)(h:Codes c S A)
  (ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (htot:263561*(a:ℚ)≤W.total)(ha':∀z∈c,20000*W.m z≤W.total)
  (v r:ι→k)(hv:Function.Injective v)(hv':∀i∈S,v i≠0)
  (hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (tests 136597 v r B G i)=0↔i∈A z)
  (hc:WeightCap w n B)(hg:∀l≤136597,WeightCap w (m+l*n) (G l)):False:=by
 have hp:0<W.total:=lt_of_lt_of_le (by positivity) htot
 let D:=W.n2FE hp ha'
 apply Quoin72.force h D
 intro z hz T ht e hs he'
 obtain⟨g,hg',hc',ho⟩:=Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
 have hq:e≤83839:=by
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
 exact n2hL ha hm hn hq htot hd (W.n2hE hp ha' hg' hc' t
  (fun y _=>(Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end
end

/- QuoinScreen72 -/
section
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
theorem pair_bound71(hg:Packet r g t a)(hd:a≤136597)
  {y:K}(hz:z∈t)(hy:y∈t)(hne:y≠z):
  (marks r (g z) ∩ marks r (g y)).card≤136597:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71(hg:Packet r g t a)(hd:a≤136597):
  ∃y:K, ∀z∈t,z≠y→(marks r (g z)).card≤199370:=by
 by_cases h:∃y∈t,199370<(marks r (g y)).card
 · obtain⟨y,hy,hμ⟩:=h
   refine⟨y,fun z hz hne=> ?_⟩
   have hp:=pair_bound71 hg hd hy hz hne
   have hs:=card_le_univ (marks r (g y) ∪ marks r (g z))
   rw[IRSProfile.card_index] at hs
   have ht:=card_union_add_card_inter (marks r (g y)) (marks r (g z))
   omega
 push Not at h
 exact⟨0,fun z hz _=>h z hz⟩
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
abbrev Slots71:=Option (Fin (136597+1))
def width71(m n:ℕ):Slots71→ℕ
 | none=>n
 | some l=>m+l.val*n
def slot71(l:ℕ):Slots71:=some ⟨min l 136597,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem price_slot71(m n:ℕ)(l:ℕ):width71 m n (slot71 l)≤ m+l*n:=by
 simp only[slot71,width71]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
end Koala73.Slices.Orbit.QuoinScreen72
end
end
end
end
section
/- IrisRulingScreen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
section
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open QuoinScreen72
def Agreement(g:Decoders)(s:K)(t:Finset K)(h:ℕ):Prop:=
 ∃(r:I→K) (U V:Polynomial K) (F:Decoders) (a:ℕ),
  Chord r g t U V F a s∧(∀z∈t,178305≤(marks r (g z)).card) ∧
  (a+968≤U.natDegree∧968≤U.natDegree+a)∧h≤U.natDegree+a∧U.natDegree≤a+h
def embed:Polynomial K →+* Ω:=
 (algebraMap BaseField Ω).comp ((algebraMap (Polynomial K1_14.L) BaseField).comp
  (Polynomial.mapRingHom (algebraMap K K1_14.L)))
theorem embed_injective:Function.Injective embed:=
 (algebraMap BaseField Ω).injective.comp ((IsFractionRing.injective _ _).comp
  (Polynomial.map_injective _ (algebraMap K K1_14.L).injective))
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
abbrev embedK:K →+* Ω:=embed.comp Polynomial.C
def offset (i:I):Ω:=embedK (P1.node i)-embed Polynomial.X
theorem offset_inj:Function.Injective offset:=
 fun _ _ he↦P1.node.injective (embedK.injective (sub_left_inj.mp he))
theorem offset_ne(i:I):offset i≠0:=
 sub_ne_zero.mpr (fun h↦Polynomial.X_ne_C _ (embed_injective h.symm))
def Reads(x:K→σ→Ω)(g:Decoders)(u:Finset K)
  (B:MvPolynomial σ Ω)(G:ℕ→MvPolynomial σ Ω)(d:ℕ):=
 ∀z∈u, ∀l≤d,eval (x z) (G l)=eval (x z) B^l*embed (Polynomial.hasseDeriv l (g z))
theorem Reads.test(q:Reads x g u B G d)(hz:z∈u)(hd:(g z).natDegree≤d)(i:I):
  eval (x z) (tests d offset (embedK ∘ r) B G i) =
   eval (x z) B^d*embedK (Polynomial.eval (P1.node i) (g z)-r i):=by
 have hh:=congrArg embed (read_taylor (g z) (P1.node i) d hd)
 simp only[map_sum,map_mul,map_pow,map_sub] at hh
 rw[tests,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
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
theorem Reads.screen(hg:Agreement g s t h)(hd:h≤5526)(hs:u⊆t)
  (hc:Reads x g u B G 136597)(hb:∀z∈u,eval (x z) B≠0)
  (hB:WeightCap v 2 B)(hG:∀l≤136597,WeightCap v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (W:Weights u x v P 262144):W.total<263572:=by
 by_contra! hw
 obtain⟨r,U,V,F,a,H,hfull,hdeg⟩:=hg
 have hcap:131071+U.natDegree-a≤136597:=by omega
 obtain⟨y,hy⟩:=except_one71 H.toPacket hcap
 let c:=u.filter fun z=>z≠y
 have hu:c⊆u:=filter_subset _ _
 have h:Koala73.Quoin72.Codes c univ (fun z=>marks r (g z)):=by
  refine⟨by rw[card_univ,IRSProfile.card_index],fun _ _=>subset_univ _,
   fun z hz=>hfull _ (hs (hu hz)),fun z hz=>hy z (hs (hu hz)) (mem_filter.mp hz).2,
   fun z hz z' hz' hne=>pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
 have hL (z:K):WeightCap v 10 (MvPolynomial.X i-C (x z i)):=
  ((WeightCap.var (w:=v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
 let D:=W.trim hu
 have ht:263561*(↑(1:ℕ):ℚ)≤D.total:=by
  have hq:=W.retain hu (by decide) (hv y) (hL y) (by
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
 refine D.n0KW h (by decide) (by decide) (by decide) ht ha
  offset (embedK ∘ r) offset_inj (fun i _=>offset_ne i)
  (fun z hz=>hb _ (hu hz)) (fun q hq z hz=>hon _ hq _ (hu hz)) ?_ hB hG
 intro z hz i _
 rw[hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
  map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
 simp only[mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end

/- IrisRulingTariff -/
section
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open QuoinScreen72
variable{g:Decoders}{t u:Finset K}{h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B U:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}{μ:K→ℚ}{b:ℚ}
def Allowance(u:Finset K)(x:K→σ→Ω)(v:σ→ℕ)(P:Ideal (MvPolynomial σ Ω))
  (μ:K→ℚ)(b:ℚ):Prop:=
 ∀{f:MvPolynomial σ Ω} {n:ℕ},f∉P→ WeightCap v n f →
  ∀t:K→ℕ,(∀z∈u,t z≤262144)→(∀z∈u,f∈thick (x z) (t z)) →
   4*(∑z∈u,μ z*t z)≤(n:ℚ)*b
theorem Reads.tariff(hg:Agreement g s t h)(hd:h≤5526)(hs:u⊆t)
  (hc:Reads x g u B G 136597)(hb:∀z∈u,eval (x z) B≠0)
  (hB:WeightCap v 2 B)(hG:∀l≤136597,WeightCap v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)(ha:Allowance u x v P μ b):
  ∑z∈u,μ z≤65893*b:=by
 by_contra! hl
 let M:= ∑z∈u,μ z
 have hM:0<M:=(mul_nonneg (by norm_num) hn).trans_lt hl
 let W:Weights u x v P 262144:={
  m:=fun z=>263572/M*μ z
  pos:=fun z hz=>mul_nonneg (by positivity) (hm z hz)
  cut:=by
   intro f n hf hc t ht ho
   simp only[mul_assoc,←Finset.mul_sum]
   rw[div_mul_eq_mul_div,div_le_iff₀ hM]
   have h₀:65893*b≤M:=hl.le
   linarith only[mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
  }
 have hl':=hc.screen hg hd hs hb hB hG hon i hi hv W
 apply(lt_irrefl (263572:ℚ))
 apply lt_of_eq_of_lt _ hl'
 change 263572= ∑z∈u,263572/M*μ z
 rw[←Finset.mul_sum]
 exact(div_mul_cancel₀ _ hM.ne').symm
abbrev Sensors:=Option Slots71
def ticket:Sensors→ℕ
 | none=>4
 | some i=>width71 10 2 i
def inputs(U B:MvPolynomial σ Ω)(G:ℕ→MvPolynomial σ Ω):Sensors→MvPolynomial σ Ω
 | none=>U
 | some none=>B
 | some (some i)=>G i.val
theorem input_slot{l:ℕ}(hl:l≤136597):
  inputs U B G (some (slot71 l))=G l:=by
 simp only[slot71,inputs,min_eq_left hl]
theorem Reads.recover(hg:Agreement g s t h)(hd:h≤5526)(hs:u⊆t)
  (hc:Reads x g u B G 136597)(hb:∀z∈u,eval (x z) B≠0)
  (hon:∀z∈u,x z∈zeroLocus Ω P)(hv:∀y:Ω,U-C y∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)
  (ha:Allowance u (fun z i=>eval (x z) (inputs U B G i)) ticket
   (P.comap (aeval (R:=Ω) (inputs U B G))) μ b):
  ∑z∈u,μ z≤65893*b:=by
 refine Reads.tariff (B:=MvPolynomial.X (some none)) (G:=fun l=>MvPolynomial.X (some (slot71 l)))
  hg hd hs ?_ ?_ (WeightCap.var (w:=ticket) (some none))
  (fun l _=>(WeightCap.var (w:=ticket) _).mono (price_slot71 10 2 l)) ?_
  none (by decide) ?_ hm hn ha
 · intro z hz l hl
   simp only[eval_X,input_slot hl]
   exact hc z hz _ hl
 · intro z hz
   rw[eval_X]
   exact hb z hz
 · intro f hf z hz
   rw[←mapped_eval (F:=inputs U B G) (x:=x z) (fun _=>rfl),←aeval_eq_eval]
   exact hon z hz _ hf
 · intro z he
   rw[Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
   exact hv _ he
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi

/- IrisRulingLadder -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{n h:ℕ}{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}{t u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}{s:K}{g:Decoders}
def Fits(D:Submodule Ω A)(U B:A)(G:ℕ→ A):Prop:=
 ∀{f:MvPolynomial Sensors Ω} {k:ℕ},WeightCap ticket k f →
  (aeval (R:=Ω) (inputs U B G) f)^4∈D^k
structure Ladder(P:Ideal A) (D:Submodule Ω A) (B:A) (G:ℕ→ A):Prop where
 good:Good D
 moves:∀J:Ideal A,J.IsPrime→ P≤J→0<dim J →
  ∃U:A,(∀y:Ω,U-C y∉J)∧Fits D U B G
theorem thick_four{f:A}{y:σ→Ω}(h:f∈thick y n):f^4∈thick y (4*n):=by
 rw[thick_eq_pow,mul_comm,pow_mul,←thick_eq_pow]
 exact Ideal.pow_mem_pow h _
theorem Ladder.mass_bound(q:Ladder P D B G)
  (hg:Agreement g s t h)(hd:h≤5526)(hs:u⊆t)
  (hc:Reads x g u B G 136597)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n):
  mass x u n J≤65893^n*mixed J (List.replicate n D):=by
 induction n generalizing J u with
 | zero=>
  rw[pow_zero,one_mul,List.replicate_zero]
  exact mass_zero hp hdim hi
 | succ n ih=>
  obtain⟨U,hv,hfit⟩:=q.moves J hp hle (by omega)
  let m z:=(probe (x z)).mass (n+1) J
  let v:=u.filter (fun z=>x z∈zeroLocus Ω J)
  have hu:v⊆u:=filter_subset _ _
  have hon:∀z∈v,x z∈zeroLocus Ω J:=fun _ hz=>(mem_filter.mp hz).2
  have he:mass x u (n+1) J= ∑z∈v,m z:=by
   symm
   refine Finset.sum_subset hu ?_
   intro z hz hn
   exact probe_away (fun h=>hn (mem_filter.mpr ⟨hz,h⟩))
  have hm:∀z∈v,0≤ m z:=fun _ _=>JetTest.nonneg _ hdim.le
  have hl:ProperList (List.replicate n D):=ProperList.replicate q.good n
  have hpos:0≤65893^n*mixed J (D :: List.replicate n D):=
   mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp[hdim]))
  have hc':Reads x g v B G 136597:=fun z hz=>hc z (hu hz)
  rw[he,List.replicate_succ,pow_succ',mul_assoc]
  refine hc'.recover hg hd (hu.trans hs) (fun z hz=>hb z (hu hz)) hon hv hm hpos ?_
  intro f k hf hf' τ _ hτ
  let a:=aeval (R:=Ω) (inputs U B G) f
  have ha:a∉J:=hf
  have ha':a^4∉J:=fun h=>ha (hp.mem_of_pow_mem 4 h)
  have hτ':∀z∈v,a^4∈thick (x z) (4*τ z):=
   fun z hz=>thick_four (mapped_thick (F:=inputs U B G) (fun _=>rfl) (hτ z hz))
  have H:=mass_charge hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
   (fun J' hp' hj' hd'=>ih (u:=v) (J:=J') (hu.trans hs) hc'
    (fun z hz=>hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
   (by positivity) (fun z=>4*τ z) hτ'
  refine le_trans (le_of_eq ?_) H
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _=>by dsimp[m];push_cast;ring
theorem Ladder.total(q:Ladder P D B G)
  (hg:Agreement g s t h)(hd:h≤5526)(hs:u⊆t)
  (hc:Reads x g u B G 136597)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65893^n*mixed J (List.replicate n D):=by
 refine le_trans ?_ (q.mass_bound hg hd hs hc hb hi hp hle hdim)
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n J:=Finset.sum_le_sum (fun z hz=>probe_lower hp hdim (hon z hz))
end

/- IrisRulingTile -/
section
open scoped Classical
variable{σ ι α:Type}
local notation "A" => MvPolynomial σ Ω
variable{P:Ideal (MvPolynomial σ Ω)}{B U f q:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{c:Ω}{d w i j k:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
def spanCost:Sensors→ℕ
 | none=>2
 | some none=>1
 | some (some i)=>5+i.val
theorem ticket_eq(i:Sensors):ticket i=2*spanCost i:=by
 rcases i with _|(_|i)
 · rfl
 · rfl
 · simp only[ticket,Koala73.Slices.Orbit.QuoinScreen72.width71,spanCost];omega
variable[Fintype σ]
theorem fits_box(hw:w≤d)(hU:U∈tile E d w a 2)
  (hB:B∈tile E d w a 1)(hG:∀l≤136597,G l∈tile E d w a (5+l)):
  Fits (tile E d w a 2) U B G:=by
 have hh:∀i,inputs U B G i∈tile E d w a (spanCost i):=by
  rintro (_|(_|i))
  · exact hU
  · exact hB
  · exact hG i.val (Nat.le_of_lt_succ i.isLt)
 intro f k hf
 have hs:=tile_subst ticket_eq hh (hf.pow 2)
 rw[map_pow] at hs
 have ht:=tile_mul hs hs
 rw[←pow_add] at ht
 rw[tile,box_power_eq E (Nat.mul_le_mul_left 2 hw)]
 simp only[tile,add_mul] at ht
 simpa only[←Nat.two_mul,←mul_assoc,mul_comm k 2] using ht
end
end
end Iris71.Geo.Ruling.Tuned
end
end
end
/- IrisRulingBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{σ ι:Type} [Fintype σ][Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable{P J:Ideal (MvPolynomial σ Ω)}{B U:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{d w n h:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
variable{x:K→σ→Ω}{t u:Finset K}{s:K}{g:Decoders}
def Coverage(P:Ideal A)(E:(Fin 3 ⊕ ι) ≃ σ)(d w:ℕ)(a:ι→ℕ):Prop:=
 ∀i:σ,MvPolynomial.X i∈tile E d w a 2∨ ∃c:Ω,MvPolynomial.X i-C c∈P
theorem Coverage.ladder(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈tile E d w a 1)(hG:∀l≤136597,G l∈tile E d w a (5+l)):
  Ladder P (tile E d w a 2) B G:=by
 refine⟨box_good ..,?_⟩
 intro J hp hj hd
 by_contra! h'
 have h:∀i:σ, ∃c:Ω,MvPolynomial.X i-C c∈J:=by
  intro i
  rcases q i with h|⟨c,hc⟩
  · by_contra! hn
    exact h' _ hn (fits_box hw h hB hG)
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
theorem Coverage.price(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈tile E d w a 1)(hG:∀l≤136597,G l∈tile E d w a (5+l))
  (hg:Agreement g s t h)(hd:h≤5526)(hs:u⊆t)
  (hc:Reads x g u B G 136597)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65893^n*mixed J (List.replicate n (tile E d w a 2)):=
 (q.ladder hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.of_coordinates(hw:1≤w)(hd:1≤d)
  (ha:∀i,0<a i∨ ∃c:Ω,MvPolynomial.X (seedSlot E i)-C c∈P):
  Coverage P E d w a:=by
 intro i
 obtain⟨i,rfl⟩:=E.surjective i
 rcases i with i|i
 · left
   rw[tile,boxSpace,mem_restrictSupport_iff]
   intro m hm
   rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
   subst m
   simp only[box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
    Sum.inl.injEq,reduceCtorEq,ite_false]
   fin_cases i<;>norm_num<;>omega
 · rcases ha i with h|h
   case inr=>exact Or.inr h
   left
   rw[tile,boxSpace,mem_restrictSupport_iff]
   intro m hm
   rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
   subst m
   simp only[box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
    Sum.inr.injEq,reduceCtorEq,ite_false]
   refine⟨by omega,by omega,?_⟩
   intro j
   split_ifs with h'
   · subst j;omega
   · omega
end Iris71.Geo.Ruling.Tuned
end
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField

/- IrisRulingMotor -/
section
namespace Motor
variable{M:Motor}{i:ℕ}{y:Polynomial L}
theorem n41B(h:i+1≤136597):(↑(i+1:ℕ):BaseField)≠0:=by
 have hn:=nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
 intro he
 apply hn
 rw[←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct72{x:Fin 5→BaseField}(hx:x 0=ι y)(hM:M.Regular)
  (he:M.Exact x)(hb:eval x M.B≠0)(hi:i≤136597):
  eval x (M.num i)=eval x M.B^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x M.loss=dX (eval x M.B):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←show M.turn M.B=_ from hM,he]
 induction i with
 | zero=>rw[num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
   dX_mul,dX_pow,hasse_step]
  apply mul_left_cancel₀ (n41B hi)
  rw[←mul_assoc,mul_inv_cancel₀ (n41B hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end Motor
end

/- IrisRulingImplicit -/
section
variable{g:Decoders}{s z:K}{Γ:Finset K}{H:Raw}
theorem Motor.sample72(M:Motor)(hm:M.Regular)
  (he:M.Exact (physicalPoint g s z))
  (hb:eval (point g s z) (includeRaw M.B)≠0){i:ℕ}(hi:i≤136597):
  eval (point g s z) (includeRaw (M.num i))=eval (point g s z) (includeRaw M.B)^i *
   embed (Polynomial.hasseDeriv i (g z)):=by
 rw[←aeval_eq_eval,raw_eval] at hb
 rw[←aeval_eq_eval,raw_eval,raw_eval]
 have hn:eval (physicalPoint g s z) M.B≠0:=fun h=>hb (by rw[h,map_zero])
 rw[M.correct72 (y:=liftPoly (g z)) rfl hm he hn hi,map_mul,map_pow,
  liftPoly,Polynomial.hasseDeriv_map]
 rfl
theorem implicit_reads72(hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0):
  Tuned.Reads (point g s) g Γ (includeRaw (implicitMotor H).B)
   (fun i=>includeRaw ((implicitMotor H).num i)) 136597:=by
 intro z hm i hi
 refine Motor.sample72 _ (implicit_regular _) ?_ (hb z hm) hi
 apply implicit_exact (y:=liftPoly (g z)) (c:=algebraMap K L (z-s)) (n:=p7000)
 have he:=hz z hm
 rw[raw_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
 exact he
end
end Iris71.Geo.Ruling
namespace Iris71.Geo.Ruling.Tuned

/- IrisRulingJet -/
section
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{M:Motor}
variable{J:Ideal JetRing}{g:Decoders}{s:K}{t Γ:Finset K}{F:R}
theorem jets_inj(hg:Agreement g s t h)(hs:Γ⊆t):Set.InjOn (jets g s) ↑Γ:=by
 obtain⟨r,B,V,F,a,q,_⟩:=hg
 intro x hx y hy he
 apply q.inj (hs hx) (hs hy)
 exact embed_injective (congrFun he 0)
theorem jet_price(q:Speed M d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤5526)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hc:Reads (point g s) g Γ (includeRaw M.B) (fun i=>includeRaw (M.num i)) 136597)
  (hb:∀z∈Γ,eval (point g s z) (includeRaw M.B)≠0):
  (Γ.card:ℚ)≤65893^n*mixed J (List.replicate n (tile threeSlots d w (fun _=>0) 2)):=by
 obtain⟨A,hA,ha⟩:=pull_jet q.tile_B
 choose G hG hg' using fun i=>pull_jet (q.tile_G i)
 have he:Coverage J threeSlots d w (fun _=>0):=
  Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i=>Fin.elim0 i)
 refine he.price q.range hA (fun i _=>hG i) hg hh hs ?_ ?_
  (jets_inj hg hs) hp le_rfl hn hon
 · intro z hz i hi
   rw[jets_eval,jets_eval,hg',ha];exact hc z hz i hi
 intro z hz
 rw[jets_eval,ha];exact hb z hz
theorem static_price(hw:1≤w)(hd:w≤d)
  (hF:includeRaw H∈boxSpace slots Ω d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤5526)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))≠0):
  (Γ.card:ℚ)≤65893^n *
   mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _=>0) 2)):=by
 have he:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0:=
  fun z hz=>(implicit_sep _).mpr (hb z hz)
 have hq:=implicit_speed (bound_raw.mpr hF) hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 exact jet_price hq hp hn hg hh hs hon (implicit_reads72 hz he) he
theorem jet_mass(hw:1≤w)(hd:w≤d)(hF:Bound H d w ![0,0])
  (hp:J.IsPrime)(hn:dim J=1)(hg:Agreement g s t h)(hh:h≤5526)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))≠0):
  mass (jets g s) Γ 1 J≤65893*mixed J [stage d w]:=by
 have he:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0:=
  fun z hz=>(implicit_sep _).mpr (hb z hz)
 have hc:=implicit_reads72 hz he
 have hq:=implicit_speed hF hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 obtain⟨A,hA,ha⟩:=pull_jet hq.tile_B
 choose G hG hg' using fun i=>pull_jet (hq.tile_G i)
 have hh':Coverage J threeSlots (2*d) (2*w) (fun _=>0):=
  Coverage.of_coordinates hq.positive (hq.positive.trans hq.range) (fun i=>Fin.elim0 i)
 have hu:=hh'.ladder hq.range hA (fun i _=>hG i)
 rw[←pow_one (65893:ℚ)]
 refine hu.mass_bound hg hh hs ?_ ?_ (jets_inj hg hs) hp le_rfl hn
 · intro z hz i hi
   rw[jets_eval,jets_eval,hg',ha];exact hc z hz i hi
 intro z hz
 rw[jets_eval,ha];exact he z hz
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
/- IrisRulingVisible -/
section
variable{H:Raw}{d w h:ℕ}{J:Ideal JetRing}
variable{g:Decoders}{s:K}{t Γ:Finset K}{f:JetRing}
theorem first_partial(hf:f∈J){y:Fin 3→Ω}(hy:y∈zeroLocus Ω J)
  (hv:visible f y):∃i,partials f i∈J∧partials f (i+1)∉J:=by
 by_contra! hn
 have he (i:ℕ):partials f i∈J:=by
  induction i with
  | zero=>exact hf
  | succ i ih=>exact hn i ih
 obtain⟨i,hi⟩:=hv
 exact hi (hy _ (he i))
theorem visible_curve(hw:1≤w)(hd:w≤d)(hf:includeRaw H=fromJet f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=1)(hm:f∈J)
  (hg:Agreement g s t h)(hh:h≤5526)(hs:Γ⊆t)
  (hv:∀z∈Γ,visible f (jets g s z)):
  mass (jets g s) Γ 1 J≤65894*mixed J [stage d w]:=by
 let U:=Γ.filter fun z=>jets g s z∈zeroLocus Ω J
 have hu:U⊆Γ:=filter_subset _ _
 have hu' (z:K) (hz:z∈U):jets g s z∈zeroLocus Ω J:=(mem_filter.mp hz).2
 rw[mass_filter]
 change mass _ U _ _≤_
 have hd':ProperList [stage d w]:=by simpa[ProperList] using stage_good d w
 rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
 · rw[he,mass,sum_empty]
   exact mul_nonneg (by norm_num) (mixed_nonneg hd' hn.le)
 obtain⟨i,hi,hi'⟩:=first_partial hm (hu' z hz) (hv z (hu hz))
 let p z:=aeval (jets g s z) (partials f (i+1))=0
 let V:=U.filter p
 let W:=U.filter fun z=> ¬p z
 have h₀:V⊆U:=filter_subset _ _
 have h₁:W⊆U:=filter_subset _ _
 have h₂:mass (jets g s) V 1 J≤ mixed J [stage d w]:=
  mass_curve hp hn (jets_inj hg (h₀.trans (hu.trans hs))) (stage_good d w)
   (partials_mem hf hq (i+1)) hi' (fun _ hz=>(mem_filter.mp hz).2)
 obtain⟨F,hF,hb⟩:=partials_raw hf hq i
 have h₃:mass (jets g s) W 1 J≤65893*mixed J [stage d w]:=by
  refine jet_mass hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
  · intro z hz
    rw[hF,partials_eval];exact hu' z (h₁ hz) _ hi
  intro z hz
  rw[hF,partials_from,partials_eval];exact(mem_filter.mp hz).2
 rw[mass_subdivide J _ U 1 p]
 change mass (jets g s) V 1 J+mass (jets g s) W 1 J≤_
 linarith only[h₂,h₃]
theorem visible_singular(hw:1≤w)(hd:w≤d)(hf:includeRaw H=fromJet f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)(hm:f∈J)
  (hu:pderiv 2 f∉J)(hg:Agreement g s t h)(hh:h≤5526)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hv:∀z∈Γ,visible f (jets g s z))
  (he:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)=0):
  (Γ.card:ℚ)≤65894/4*mixed J [stage d w,stage d w]:=by
 obtain⟨L,hL⟩:=proper_cut (n:=1) hp hu hn
 have hl:ProperList [stage d w]:=by simpa[ProperList] using stage_good d w
 have hc:∀I∈L,mass (jets g s) Γ 1 I≤65894*mixed I [stage d w]:=by
  intro I hi
  obtain⟨hi',hj,_,hd'⟩:=hL.has I hi
  exact visible_curve hw hd hf hq hi' hd' (hj hm) hg hh hs hv
 obtain⟨H₁,he₁,hb₁⟩:=partials_raw hf hq 1
 have h₁:=bound_raw.mp hb₁
 rw[he₁,fromJet_mem] at h₁
 have ha:=box_good Atlas71.Physical.threeSlots Ω d w (fun _=>0)
 have hi:(boxSpace Atlas71.Physical.threeSlots Ω d w (fun _=>0))^4≤ stage d w:=by
  unfold stage tile
  rw[show 2*(2*d)=4*d by omega,show 2*(2*w)=4*w by omega]
  intro u h
  exact box_pow Atlas71.Physical.threeSlots h
 have hu':=mixed_mono hl hn.le (ha.pow 4) (stage_good d w) hi
 rw[mixed_pow hl hn.le ha 4,Nat.cast_ofNat] at hu'
 have ht:=mass_cut hL hl rfl ha h₁ hc (by norm_num)
  (fun z hz=>thick_one.mpr (he z hz))
 rw[Nat.cast_one,one_mul] at ht
 linarith only[hu',ht,mass_card hp hn hz]
end

/- IrisRulingVertical -/
section
variable{f:JetRing}{y:Fin 3→Ω}{g:Decoders}{s:K}{t Γ:Finset K}
variable{J:Ideal JetRing}{h:ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
theorem invisible_count(hp:J.IsPrime)(hn:dim J=2)(he:J=Ideal.span {f})
  (hu:pderiv 2 f∉J)(hd:f.totalDegree<p7000)
  (hg:Agreement g s t h)(hs:Γ⊆t)(hv:∀z∈Γ, ¬visible f (jets g s z)):
  (Γ.card:ℚ)≤(f.totalDegree:ℚ)^2:=by
 obtain⟨L,hl⟩:=proper_cut (n:=1) hp hu hn
 have hi:Γ.card≤L.toFinset.card:=by
  apply Finset.card_le_card_of_injOn (fun z=>vertical (jets g s z))
  · exact fun z hz=>List.mem_toFinset.mpr (vertical_member hp hn he hu hd (hv z hz) hl)
  obtain⟨r,A,B,F,a,q,_⟩:=hg
  intro z hz z' hz' h
  exact q.inj (hs hz) (hs hz') (embed_injective (vertical_anchor h))
 have hv':ProperList [std]:=by simpa[ProperList] using standard_good (Fin 3) Ω
 have hs':(L.length:ℚ)≤(L.map (fun I=>mixed I [std])).sum:=by
  have hh:=hl.has
  clear hi hl
  induction L with
  | nil=>simp
  | cons I L ih=>
   obtain⟨hI,_,_,hd'⟩:=hh I (List.mem_cons_self ..)
   simp only[List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
   linarith only[jet_line_pos hI hd',ih (fun _ hi=>hh _ (List.mem_cons_of_mem _ hi))]
 have hm:pderiv 2 f∈std^f.totalDegree:=by
  rw[standard_pow,mem_restrictTotalDegree]
  exact(partial_smaller (fun h=>hu (h.symm ▸ J.zero_mem))).le
 have ht:=hl.globals [std] _ hv' rfl ((standard_good ..).pow _) hm
 have hf:f≠0:=fun h=>hu (by rw[h,map_zero];exact J.zero_mem)
 have h₁:=ordinary_deg J
 rw[deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
  affineDegree_span_singleton hf] at h₁
 rw[mixed_pow hv' hn.le (standard_good ..),he,h₁,←sq] at ht
 exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end

/- IrisRulingSingular -/
section
variable{H:Raw}{f:JetRing}{g:Decoders}{s:K}{t Γ:Finset K}
variable{J:Ideal JetRing}{d w h:ℕ}
theorem singular_price(hw:1≤w)(hd:w≤d)(hf:includeRaw H=fromJet f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)
  (he:J=Ideal.span {f})(hu:pderiv 2 f∉J)(hc:f.totalDegree<p7000)
  (hg:Agreement g s t h)(hh:h≤5526)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (h₀:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))=0):
  (Γ.card:ℚ)≤65894/4*mixed J [stage d w,stage d w]+(f.totalDegree:ℚ)^2:=by
 let p z:=visible f (jets g s z)
 let U:=Γ.filter p
 let W:=Γ.filter fun z=> ¬p z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hF:f∈J:=by rw[he];exact Ideal.mem_span_singleton_self _
 have hu':∀z∈U,aeval (jets g s z) (pderiv 2 f)=0:=by
  intro z hz
  have hm:=h₀ z (hU hz)
  rw[hf,show pderiv 2 (fromJet f)=fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
   partials_eval] at hm
  exact hm
 have h₁:=visible_singular hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
  (fun z h=>hz z (hU h)) (fun z h=>(mem_filter.mp h).2) hu'
 have h₂:=invisible_count hp hn he hu hc hg (hW.trans hs) (fun z h=>(mem_filter.mp h).2)
 refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
 exact_mod_cast (card_filter_add_card_filter_not p).symm
end
end
end Iris71.Geo.Ruling.Tuned
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasQuillSeries71 -/
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
set_option backward.isDefEq.respectTransparency false
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable{M N:Raw}{i:ℕ}{x:Fin 5→BaseField}{y:Polynomial L}
variable{Γ Δ:Finset K}{g:Decoders}{s z:K}{h:ℕ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Still (chain)
def den(M:Raw):=M^2
def force(M N:Raw):=M*N
def loss(M N:Raw):=2*(M*pderivX M -
 N*pderiv 0 M)
def turn(M N F:Raw):=den M*pderivX F-force M N*pderiv 0 F
def num(M N:Raw):ℕ→Raw
 | 0=>v 0
 | i+1=>C (↑(i+1:ℕ):BaseField)⁻¹ *
   (turn M N (num M N i)-(i:Raw)*loss M N*num M N i)
theorem regular(M N:Raw):turn M N (den M)=den M*loss M N:=by
 simp only[turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
 ring
theorem exact_eval(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x N+eval x M*dX (x 0)=0)(F:Raw):
  eval x (turn M N F)=eval x (den M)*dX (eval x F):=by
 rw[chain hx F]
 simp only[turn,den,force,map_sub,map_mul,map_pow]
 linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem succ_ne(h:i+1≤136597):(↑(i+1:ℕ):BaseField)≠0:=by
 have hn:=nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
 intro he
 apply hn
 rw[←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x N+eval x M*dX (x 0)=0)
  (hy:x 0=ι y)(hb:eval x (den M)≠0)(hi:i≤136597):
  eval x (num M N i)=eval x (den M)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (loss M N)=dX (eval x (den M)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,exact_eval hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   dX_mul,dX_pow,Motor.hasse_step]
  apply mul_left_cancel₀ (succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end

/- AtlasQuillBound71 -/
section
open Still (u_bound x_bound pair_bound)
variable{d:ℕ}{a:Fin 2→ℕ}
theorem den_bound(h:Bound M d 0 a):
  Bound (den M) (2*d) 0 (fun i=>2*a i):=by
 rw[den,pow_two]
 exact pair_bound h h
theorem loss_bound(h:Bound M d 0 a)(k:Bound N d 0 a):
  Bound (loss M N) (2*d) 0 (fun i=>2*a i):=
 ((pair_bound h (x_bound h)).sub
  (pair_bound k (u_bound h))).two_mul
theorem num_bound(h:Bound M d 0 a)(k:Bound N d 0 a)(hd:1≤d)(n:ℕ):
  Bound (num M N n) ((5+n)*(2*d)) 0 (fun j=>(5+n)*(2*a j)):=by
 induction n with
 | zero=>
  rw[num]
  apply bound_iff.mpr
  intro e he
  rw[support_X,mem_singleton] at he
  subst e
  simp
  omega
 | succ i ih=>
  have hh:Bound (force M N) (2*d) 0 (fun i=>2*a i):=
   pair_bound h k
  rw[num,turn,←add_assoc]
  simp only[Nat.add_mul (5+i) 1,one_mul]
  apply Bound.const_mul
  apply Bound.sub
  · apply Bound.sub
    · exact((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i=>by omega)
    exact(hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i=>by omega)
  exact(((loss_bound h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i=>by omega)
theorem den_tile(h:Bound M d 0 a):
  includeRaw (den M)∈tile slots (2*d) 0 (fun i=>2*a i) 1:=by
 simp only[tile,one_mul]
 exact bound_raw.mp (den_bound h)
theorem num_tile(h:Bound M d 0 a)(k:Bound N d 0 a)(hd:1≤d)(n:ℕ):
  includeRaw (num M N n)∈tile slots (2*d) 0 (fun i=>2*a i) (5+n):=by
 simp only[tile,mul_zero]
 exact bound_raw.mp (num_bound h k hd n)
end

/- AtlasQuillPair71 -/
section
open Still (down panel panel_good coord_moves panel_coord pair short short_zero short_eval)
variable{d a:ℕ}
variable{U B:R}{G:ℕ→R}
theorem descend_fit(q:Fits (tile slots (2*d) 0
  (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2) U B G):
  Fits (panel d a) (down U) (down B) (fun i=>down (G i)):=by
 intro f k hf
 let D:=tile slots (2*d) 0 (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2
 have he:down.comp (aeval (R:=Ω) (inputs U B G)) =
   aeval (R:=Ω) (inputs (down U) (down B) (fun i=>down (G i))):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,aeval_X]
  rcases i with _|(_|i)<;>rfl
 change _∈(D.map down.toLinearMap)^k
 rw[←he,AlgHom.comp_apply,←Submodule.map_pow]
 exact⟨_,q hf,map_pow down _ _⟩
theorem ladder(h:Bound M d 0 ![a,0])(k:Bound N d 0 ![a,0])(hd:1≤d)(ha:1≤a):
  Ladder ⊥ (panel d a) (down (includeRaw (den M)))
   (fun i=>down (includeRaw (num M N i))):=by
 refine⟨panel_good ..,?_⟩
 intro J _ _ hj
 obtain⟨i,hi⟩:=coord_moves hj
 obtain⟨U,he,hU⟩:=panel_coord hd ha i
 refine⟨down U,by rw[he];exact hi,?_⟩
 exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _=>num_tile h k hd i))
theorem senses(hz:∀z∈Γ,eval (short g s z) N+eval (short g s z) M*dX (short g s z 0)=0)
  (hb:∀z∈Γ,eval (Still.pair g s z) (down (includeRaw (den M)))≠0):
  Reads (Still.pair g s) g Γ (down (includeRaw (den M))) (fun i=>down (includeRaw (num M N i))) 136597:=by
 intro z hm i hi
 have he:=hz z hm
 have hn:=hb z hm
 rw[short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
 rw[short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
  liftPoly,Polynomial.hasseDeriv_map]
 rfl
end

/- AtlasQuillCost71 -/
section
open Still (down panel panel_good panel_le short short_eval)
theorem panel_cost:
  mixed (⊥ : Ideal PairRing) [panel 5 325,panel 5 325]≤52000:=by
 have hh:dim (⊥ : Ideal PairRing)≤1+1:=by simp
 have hl:ProperList ([]:List (Submodule Ω PairRing)):=by simp[ProperList]
 have hp:=panel_good 5 325
 have hc:=cube_good Ω ![4*325,4*5]
 refine(mixed_mono (hl.cons hp) hh hp hc (panel_le 5 325)).trans ?_
 rw[mixed_perm (I:=(⊥ : Ideal PairRing)) ((hl.cons hp).cons hc) hh
  (List.Perm.swap (panel 5 325) (cube Ω ![4*325,4*5]) [])]
 refine(mixed_mono (hl.cons hc) hh hp hc (panel_le 5 325)).trans ?_
 rw[Radial.mixed_cube]
 norm_num
theorem cost(pk:Agreement g s Γ h)(hh:h≤5526)(hs:Δ⊆Γ)
  (hm:Bound M 5 0 ![325,0])(hn:Bound N 5 0 ![325,0])
  (hz:∀z∈Δ,eval (short g 0 z) N+eval (short g 0 z) M*dX (short g 0 z 0)=0)
  (hb:∀z∈Δ,eval (short g 0 z) M≠0):
  Δ.card≤225778147348000:=by
 have hd:∀z∈Δ,eval (Still.pair g 0 z) (down (includeRaw (den M)))≠0:=by
  intro z he
  rw[short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective,den,map_pow]
  exact pow_ne_zero _ (hb z he)
 have h₁:=(ladder hm hn (by decide) (by decide)).total pk hh hs (senses hz hd)
  hd (Still.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
  (by simp) (fun z _=>by simp)
 change (Δ.card:ℚ)≤65893^2*mixed ⊥ [panel 5 325,panel 5 325] at h₁
 have hu:(Δ.card:ℚ)≤225778147348000:=by linarith only[h₁,panel_cost]
 exact_mod_cast hu
end
section
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable{G:Law}{j:Fin 4}

/- AtlasQuillTransport71 -/
section
def bring(G:Law):Raw:=
 rename planeVar (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem bring_raw(G:Law):includeRaw (bring G)=Slope.embed G:=by
 rw[bring,includeRaw,map_rename,MvPolynomial.map_map]
 rfl
theorem bring_eval(g:Decoders)(z:K)(G:Law):
  eval (physicalPoint g 0 z) (bring G)=Slope.coeffEquiv (eval (Quartz72.point g z) G):=by
 have h:Slope.moveSeeds 0=0:=by
  funext i
  fin_cases i<;>simp[Slope.moveSeeds,Quartz71.seed]
 apply(algebraMap BaseField Ω).injective
 rw[←raw_eval,bring_raw,Slope.embed_apply,aeval_rename,Slope.embed_at,h,sub_zero,
  aeval_eq_eval,eval_map,←eval₂_comp]
 rfl
theorem bring_degree(G:Law)(i:Fin 4):
  degreeOf (planeVar i) (bring G)=degreeOf i G:=by
 rw[bring,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
  support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem bring_free(G:Law):degreeOf 2 (bring G)=0:=by
 unfold bring
 by_contra h
 obtain⟨i,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 exact Fin.succAbove_ne _ _ he
theorem bring_bound(hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=0)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G=0):
  Bound (bring G) 5 0 ![325,0]:=by
 apply bound_iff.mpr
 intro e he
 have h₀:e 0≤5:=(le_degreeOf_of_mem_support (planeVar 0) he).trans ((bring_degree G 0).le.trans hu)
 have h₁:e 1≤0:=(le_degreeOf_of_mem_support (planeVar 1) he).trans ((bring_degree G 1).le.trans hv.le)
 have h₂:e 2≤0:=(le_degreeOf_of_mem_support 2 he).trans (bring_free G).le
 have h₃:e 3≤325:=(le_degreeOf_of_mem_support (planeVar 2) he).trans ((bring_degree G 2).le.trans ha)
 have h₄:e 4≤0:=(le_degreeOf_of_mem_support (planeVar 3) he).trans ((bring_degree G 3).le.trans hb.le)
 exact⟨by omega,by omega,h₃,h₄⟩
theorem bring_at(x:Fin 5→BaseField)(hv:degreeOf 1 G=0)(hb:degreeOf 3 G=0):
  eval ![x 0,0,0,x 3,0] (bring G)=eval x (bring G):=by
 refine eval₂Hom_congr' rfl ?_ rfl
 intro i hi _
 have h:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · rfl
 · exact(h ((bring_degree G 1).trans hv)).elim
 · exact(h (bring_free G)).elim
 · rfl
 · exact(h ((bring_degree G 3).trans hb)).elim
theorem bring_short(g:Decoders)(z:K)(hv:degreeOf 1 G=0)(hb:degreeOf 3 G=0):
  eval (short g 0 z) (bring G)=Slope.coeffEquiv (eval (Quartz72.point g z) G):=by
 rw[←bring_eval]
 exact bring_at (physicalPoint g 0 z) hv hb
end

/- AtlasQuillSlope71 -/
section
def slopeQ(G:Law):=pderiv 1 G
def biasQ(G:Law):=G-v 1*slopeQ G
theorem slope_low(hv:degreeOf 1 G≤1):degreeOf 1 (slopeQ G)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem slope_ne(hv:degreeOf 1 G=1):slopeQ G≠0:=by
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[hv,Nat.cast_one]
 exact one_ne_zero
theorem slope_cap(j:Fin 4)(G:Law):degreeOf j (slopeQ G)≤degreeOf j G:=
 degreeOf_pderiv_le ..
theorem bias_low(hv:degreeOf 1 G≤1):degreeOf 1 (biasQ G)=0:=by
 have he:degreeOf 1 (biasQ G)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
  rw[slope_low hv,degreeOf_X_self]
 by_contra hn
 apply slope_ne (show degreeOf 1 (biasQ G)=1 by omega)
 rw[slopeQ,biasQ,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
 simp[slopeQ]
theorem bias_cap(hj:j≠1)(G:Law):degreeOf j (biasQ G)≤degreeOf j G:=by
 refine(degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
 rw[degreeOf_X_of_ne hj,zero_add]
 exact degreeOf_pderiv_le ..
theorem speed(g:Decoders)(z:K):
  dX (short g 0 z 0)=Slope.coeffEquiv (Quartz72.point g z 1):=by
 apply(algebraMap BaseField Ω).injective
 have h₁:=congrFun (Slope.embed_at g 0 z) 1
 change point g 0 z 1=Slope.coeffIn (Quartz72.point g z 1-0) at h₁
 rw[sub_zero] at h₁
 change algebraMap BaseField Ω (dX (ι (liftPoly (g z))))=Slope.coeffIn (Quartz72.point g z 1)
 rw[dX_algebraMap]
 exact h₁
theorem solve(hv:degreeOf 1 G=1)(hb:degreeOf 3 G=0)
  (hz:eval (Quartz72.point g z) G=0):
  eval (short g 0 z) (bring (biasQ G))+eval (short g 0 z) (bring (slopeQ G)) *
   dX (short g 0 z 0)=0:=by
 rw[bring_short g z (bias_low hv.le) (Nat.eq_zero_of_le_zero
   ((bias_cap (show(3:Fin 4)≠1 by decide) G).trans hb.le)),
  bring_short g z (slope_low hv.le) (Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)),
  speed,biasQ,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
 ring
end

/- AtlasQuillSplit71 -/
section
variable{r:I→K}{B₁ V₁:Polynomial K}{J:Decoders}{a:ℕ}
theorem capture(hv:degreeOf 1 G=1):
  ∃H:Law,H∣G∧Irreducible H∧degreeOf 1 H=1:=by
 induction G using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>simp at hv
 | h₂ c hc=>
  obtain⟨q,_,he⟩:=isUnit_iff_eq_C_of_isReduced.mp hc
  rw[he,degreeOf_C] at hv
  contradiction
 | h₃ f q hf hq ih=>
  rw[degreeOf_mul_eq hq.ne_zero hf] at hv
  by_cases he:degreeOf 1 q=1
  · exact⟨q,dvd_mul_right ..,hq.irreducible,he⟩
  obtain⟨H,hd,hi,hv⟩:=ih (by omega)
  exact⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar(q:Input r g Γ B₁ V₁ J a s)(hs:Δ⊆Γ)(hn:G≠0)
  (hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=0)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G≤7)(hc:Counts g Δ G):
  Δ.card≤550000000000:=by
 have he:Quartz72.seedDegree G≤14914945356:=by
  unfold Quartz72.seedDegree Soft.Twist.p
  omega
 have ht:=q.value_small hs hn hu hv (ha.trans_lt (by decide)) he (by decide) (by decide) hc
 omega
theorem active(q:Input r g Γ B₁ V₁ J a s)(pk:Agreement g s Γ h)(hh:h≤5526)
  (hs:Δ⊆Γ)(hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=1)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G=0)(hc:Counts g Δ G):
  Δ.card≤226328147348000:=by
 let A:=Δ.filter (fun z=>eval (Quartz72.point g z) (slopeQ G)=0)
 let U:=Δ.filter (fun z=> ¬ eval (Quartz72.point g z) (slopeQ G)=0)
 have hm:degreeOf 3 (slopeQ G)=0:=Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)
 have ht:A.card≤550000000000:=
  scalar q ((filter_subset ..).trans hs) (slope_ne hv) ((slope_cap 0 G).trans hu) (slope_low hv.le)
   ((slope_cap 2 G).trans ha) (hm.le.trans (by decide)) (fun _ hz=>(mem_filter.mp hz).2)
 have hU:U.card≤225778147348000:=by
  refine cost pk hh ((filter_subset ..).trans hs)
   (bring_bound ((slope_cap 0 G).trans hu) (slope_low hv.le) ((slope_cap 2 G).trans ha) hm)
   (bring_bound ((bias_cap (by decide) G).trans hu) (bias_low hv.le) ((bias_cap (by decide) G).trans ha)
    (Nat.eq_zero_of_le_zero ((bias_cap (by decide) G).trans hb.le)))
   (fun z hz=>solve hv hb (hc z (mem_filter.mp hz).1)) ?_
  intro z hz
  rw[bring_short g z (slope_low hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
  exact(mem_filter.mp hz).2
 have hsum:A.card+U.card=Δ.card:=card_filter_add_card_filter_not _
 omega
end
end
end Iris71.Geo.Ruling.Tuned.Quill
end
end
section
set_option Elab.async false
section

/-!
Three polynomials of different degrees below the characteristic have independent
jets of orders 0, 1 and 2 at a transcendental point.  The factor of two in the
leading coefficient calculation is only used as a multiplier.
-/
namespace KoalaJetKernel

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable{k E:Type*} [Field k][Field E]

private def det3{R:Type*} [CommRing R](a b c d e f g h i:R):R:=
 a*e*i+b*f*g+c*d*h-a*f*h-b*d*i-c*e*g

private theorem det3_zero{a b c d e f g h i u v w:E}
  (hn:u≠0∨v≠0∨w≠0)
  (h₁:u*a+v*b+w*c=0)(h₂:u*d+v*e+w*f=0)
  (h₃:u*g+v*h+w*i=0):
  det3 a b c d e f g h i=0:=by
 unfold det3
 rcases hn with hu | hv | hw
 · apply(mul_eq_zero.mp (show u*_=0 from ?_)).resolve_left hu
   linear_combination (e*i-f*h)*h₁+(c*h-b*i)*h₂+(b*f-c*e)*h₃
 · apply(mul_eq_zero.mp (show v*_=0 from ?_)).resolve_left hv
   linear_combination (f*g-d*i)*h₁+(a*i-c*g)*h₂+(c*d-a*f)*h₃
 · apply(mul_eq_zero.mp (show w*_=0 from ?_)).resolve_left hw
   linear_combination (d*h-e*g)*h₁+(b*g-a*h)*h₂+(a*e-b*d)*h₃

private noncomputable def weighted(n:ℕ)(f:k[X]):k[X]:=Polynomial.X^n*hasseDeriv n f

private theorem weighted_coeff(n:ℕ)(f:k[X])(m:ℕ):
  (weighted n f).coeff m=(m.choose n:k)*f.coeff m:=by
 rw[weighted,coeff_X_pow_mul']
 split_ifs with h
 · rw[hasseDeriv_coeff,Nat.sub_add_cancel h]
 · simp[Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

private theorem weighted_degree(n:ℕ)(f:k[X]):
  (weighted n f).natDegree≤f.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm=> ?_
 rw[weighted_coeff,coeff_eq_zero_of_natDegree_lt hm,mul_zero]

private theorem triple_coeff(f g h:k[X])(a b c:ℕ):
  (weighted a f*weighted b g*weighted c h).coeff
   (f.natDegree+g.natDegree+h.natDegree) =
  ((f.natDegree.choose a:k)*f.leadingCoeff) *
   ((g.natDegree.choose b:k)*g.leadingCoeff) *
   ((h.natDegree.choose c:k)*h.leadingCoeff):=by
 have hab:=natDegree_mul_le.trans
  (Nat.add_le_add (weighted_degree a f) (weighted_degree b g))
 rw[coeff_mul_add_eq_of_natDegree_le hab (weighted_degree c h),
   coeff_mul_add_eq_of_natDegree_le (weighted_degree a f) (weighted_degree b g)]
 simp only[weighted_coeff,coeff_natDegree]

private theorem twice_choose(n:ℕ):2*(n.choose 2:k)=(n:k)^2-(n:k):=by
 cases n with
 | zero=>simp
 | succ n=>
  have h:2*(n+1).choose 2=(n+1)*n:=by
   simpa[Nat.mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm
  have h':2*((n+1).choose 2:k)=((n:k)+1)*n:=by
   simpa only[Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    congrArg (Nat.cast:ℕ→k) h
  rw[h',Nat.cast_succ]
  ring

private noncomputable def wr(f g h:k[X]):k[X]:=
 det3 (weighted 0 f) (weighted 1 f) (weighted 2 f)
    (weighted 0 g) (weighted 1 g) (weighted 2 g)
    (weighted 0 h) (weighted 1 h) (weighted 2 h)

private theorem wr_coeff(f g h:k[X]):
  2*(wr f g h).coeff (f.natDegree+g.natDegree+h.natDegree) =
  f.leadingCoeff*g.leadingCoeff*h.leadingCoeff *
   ((g.natDegree:k)-f.natDegree) *
   ((h.natDegree:k)-f.natDegree) *
   ((h.natDegree:k)-g.natDegree):=by
 simp only[wr,det3,coeff_sub,coeff_add,triple_coeff,
  Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one,one_mul]
 let t:=f.leadingCoeff*g.leadingCoeff*h.leadingCoeff
 linear_combination
  t*((h.natDegree:k)-g.natDegree)*(twice_choose (k:=k) f.natDegree) +
  t*((f.natDegree:k)-h.natDegree)*(twice_choose (k:=k) g.natDegree) +
  t*((g.natDegree:k)-f.natDegree)*(twice_choose (k:=k) h.natDegree)

private theorem wr_zero(j:k[X] →+* E)(hj:Function.Injective j)
  {u v w:E}(hn:u≠0∨v≠0∨w≠0){f g h:k[X]}
  (hf:u*j f+v*j (derivative f)+w*j (hasseDeriv 2 f)=0)
  (hg:u*j g+v*j (derivative g)+w*j (hasseDeriv 2 g)=0)
  (hh:u*j h+v*j (derivative h)+w*j (hasseDeriv 2 h)=0):
  wr f g h=0:=by
 have H:=det3_zero hn hf hg hh
 apply hj
 rw[map_zero]
 simp only[wr,det3,weighted,hasseDeriv_zero,hasseDeriv_one,
  LinearMap.id_apply,map_mul,map_add,map_sub,map_pow,pow_zero,pow_one,one_mul]
 unfold det3 at H
 linear_combination (j Polynomial.X)^3*H

private theorem pick(S:Submodule k k[X])(hs:2<Module.finrank k S)(a b:ℕ):
  ∃f∈S,f≠0∧f.natDegree≠a∧f.natDegree≠b:=by
 let L:S →ₗ[k] k×k:=((lcoeff k a).prod (lcoeff k b)).comp S.subtype
 have hL:LinearMap.ker L≠ ⊥ := by
  intro he
  have hr:=LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
  exact hs.not_ge (by simpa[Module.finrank_prod] using hr)
 obtain⟨f,hf,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hL
 have hfn:(f:k[X])≠0:=fun e=>hn (Subtype.ext e)
 have hc:((f:k[X]).coeff a,(f:k[X]).coeff b)=(0,0):=hf
 have ha:=congrArg Prod.fst hc
 have hb:=congrArg Prod.snd hc
 refine⟨f,f.property,hfn, ?_, ?_⟩
 · intro e
   exact(leadingCoeff_ne_zero.mpr hfn) (by rw[leadingCoeff,e];exact ha)
 · intro e
   exact(leadingCoeff_ne_zero.mpr hfn) (by rw[leadingCoeff,e];exact hb)

/-- A nonzero linear relation on the first three jets at a transcendental point
cuts the space of polynomials of degree less than the characteristic down to
dimension at most two. -/
theorem finrank_le_two{p d:ℕ} [CharP k p](j:k[X] →+* E)
  (hj:Function.Injective j)(hd:d<p)
  {u v w:E}(huvw:u≠0∨v≠0∨w≠0)
  (S:Submodule k k[X])(hdeg:∀f∈S,f.natDegree≤d)
  (hvan:∀f∈S,u*j f+v*j (derivative f)+w*j (hasseDeriv 2 f)=0):
  Module.finrank k S≤2:=by
 by_contra! hs
 obtain⟨f,hf,hf₀, -, -⟩:=pick S hs 0 0
 obtain⟨g,hg,hg₀,hgf, -⟩:=pick S hs f.natDegree f.natDegree
 obtain⟨h,hh,hh₀,hhf,hhg⟩:=pick S hs f.natDegree g.natDegree
 have hcast (a b:k[X]) (ha:a∈S) (hb:b∈S) (hne:a.natDegree≠b.natDegree):
   (a.natDegree:k)-b.natDegree≠0:=by
  exact sub_ne_zero.mpr fun e=>hne (CharP.natCast_injOn_Iio k p
   ((hdeg a ha).trans_lt hd) ((hdeg b hb).trans_lt hd) e)
 have hdet:=wr_coeff f g h
 rw[wr_zero j hj huvw (hvan f hf) (hvan g hg) (hvan h hh),coeff_zero,mul_zero] at hdet
 exact(mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (leadingCoeff_ne_zero.mpr hf₀) (leadingCoeff_ne_zero.mpr hg₀))
  (leadingCoeff_ne_zero.mpr hh₀)) (hcast g f hg hf hgf)) (hcast h f hh hf hhf))
  (hcast h g hh hg hhg)) hdet.symm

end KoalaJetKernel

end
section

/-! Common denominators for parameter-dependent linear systems at finitely many points. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace KoalaCramer

open Matrix MvPolynomial

variable{k V W ι:Type*} [Field k][Fintype V]

/-- If a family of rows has trivial common kernel, a square submatrix is invertible.
The original row index need not be finite. -/
private theorem square[DecidableEq V](A:W→V→k)
  (h:∀y:V→k,(∀w,A w ⬝ᵥ y=0)→y=0):
  ∃f:V→ W,(Matrix.of (fun i j=>A (f i) j)).det≠0:=by
 classical
 obtain⟨κ,f,_,hspan,hli⟩:=exists_linearIndependent' k A
 letI:Finite κ:=hli.finite
 letI:Fintype κ:=Fintype.ofFinite κ
 let B:Matrix κ V k:=Matrix.of (A ∘ f)
 have hker:LinearMap.ker B.mulVecLin= ⊥ := by
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro y hy
  apply h y
  intro w
  have hw:A w∈Submodule.span k (Set.range (A ∘ f)):=by
   rw[hspan]
   exact Submodule.subset_span (Set.mem_range_self w)
  generalize A w=t at hw ⊢
  induction hw using Submodule.span_induction with
  | mem a ha=>
   obtain⟨i,rfl⟩:=ha
   exact congrFun hy i
  | zero=>simp
  | add a b _ _ ha hb=>rw[add_dotProduct,ha,hb,add_zero]
  | smul c a _ ha=>rw[smul_dotProduct,ha,smul_zero]
 have hc:LinearIndependent k B.col:=
  Matrix.mulVec_injective_iff.mp (LinearMap.ker_eq_bot.mp hker)
 have hn:Fintype.card V=Fintype.card κ:=by
  apply Nat.le_antisymm
  · simpa only[Module.finrank_pi] using hc.fintype_card_le_finrank
  · simpa only[Module.finrank_pi] using hli.fintype_card_le_finrank
 let e:V ≃ κ:=Fintype.equivOfCardEq hn
 refine⟨f ∘ e,Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp ?_)⟩
 exact hli.comp e e.injective

private theorem degree_det[DecidableEq V](A:Matrix V V (MvPolynomial (Fin 2) k))
  (i:Fin 2)(d:ℕ)(ha:∀v w,(A v w).degreeOf i≤d):
  A.det.degreeOf i≤Fintype.card V*d:=by
 classical
 rw[Matrix.det_apply]
 apply(degreeOf_sum_le _ _ _).trans
 apply Finset.sup_le
 intro σ _
 have hp:degreeOf i (∏v,A (σ v) v)≤Fintype.card V*d:=by
  apply(degreeOf_prod_le _ _ _).trans
  calc
   _≤ ∑_v:V,d:=Finset.sum_le_sum (fun v _=>ha (σ v) v)
   _=_:=by simp
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
  simpa[h,Units.smul_def,degreeOf_neg] using hp

/-- Cramer's identity holds at every evaluation, even at points where the chosen
minor vanishes. -/
private theorem cramer_eval[DecidableEq V]
  (A:Matrix V V (MvPolynomial (Fin 2) k))(b:V→MvPolynomial (Fin 2) k)
  (t:Fin 2→k)(x:V→k)(v:V)
  (h:∀i, ∑j,eval t (A i j)*x j=eval t (b i)):
  eval t (A.updateCol v b).det=x v*eval t A.det:=by
 have he:A.map (eval t) *ᵥ x=eval t ∘ b:=funext h
 rw[RingHom.map_det,RingHom.map_det]
 change ((A.updateCol v b).map (eval t)).det=x v*(A.map (eval t)).det
 rw[Matrix.map_updateCol, ←Matrix.cramer_apply, ←he,Matrix.cramer_eq_adjugate_mulVec,
  Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
  Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Combine the candidate solutions by constant linear combinations. At each step,
there is at most one forbidden coefficient for each point with nonzero second
denominator. -/
private theorem glue[Infinite k](s:Finset ι)(u:ι→Fin 2→k)
  (good:MvPolynomial (Fin 2) k→(V→MvPolynomial (Fin 2) k)→ Prop)
  (hzero:good 0 0)
  (hadd:∀R P T Q c,good R P→ good T Q →
   good (R+C c*T) (fun v=>P v+C c*Q v))
  (hloc:∀z∈s, ∃R P,good R P∧eval (u z) R≠0):
  ∃R P,good R P∧ ∀z∈s,eval (u z) R≠0:=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact⟨0,0,hzero,by simp⟩
 | @insert z t _ ih=>
  obtain⟨R,P,hR,hr⟩:=ih (fun w hw=>hloc w (Finset.mem_insert_of_mem hw))
  obtain⟨T,Q,hT,ht⟩:=hloc z (Finset.mem_insert_self ..)
  let bad (w:ι):k:= -eval (u w) R/eval (u w) T
  obtain⟨c,hc⟩:=Infinite.exists_notMem_finset ((insert z t).image bad)
  refine⟨_,_,hadd R P T Q c hR hT, ?_⟩
  intro w hw hf
  rw[map_add,map_mul,eval_C] at hf
  by_cases hw':eval (u w) T=0
  · rw[hw',mul_zero,add_zero] at hf
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact ht hw'
    · exact hr w h hf
  · apply hc
    refine Finset.mem_image.mpr ⟨w,hw, ?_⟩
    exact((eq_div_iff hw').mpr (eq_neg_of_add_eq_zero_right hf)).symm

/-- A single common denominator for a family of uniquely solvable parameterized
linear systems. The coefficient and right-hand side bounds hold separately in
each variable. -/
theorem common[Infinite k](s:Finset ι)(u:ι→Fin 2→k)
  (M:V→ W→MvPolynomial (Fin 2) k)(h:W→MvPolynomial (Fin 2) k)
  (x:ι→V→k)(d:Fin 2→ℕ)
  (hM:∀v w i,(M v w).degreeOf i≤d i)
  (hh:∀w i,(h w).degreeOf i≤d i)
  (hx:∀z∈s, ∀w, ∑v,eval (u z) (M v w)*x z v=eval (u z) (h w))
  (hu:∀z∈s, ∀y:V→k,
   (∀w, ∑v,eval (u z) (M v w)*y v=eval (u z) (h w))→y=x z):
  ∃R:MvPolynomial (Fin 2) k, ∃P:V→MvPolynomial (Fin 2) k,
   (∀i,R.degreeOf i≤Fintype.card V*d i) ∧
   (∀v i,(P v).degreeOf i≤Fintype.card V*d i) ∧
   (∀z∈s,eval (u z) R≠0) ∧
   ∀z∈s, ∀v,eval (u z) (P v)=x z v*eval (u z) R
  := by
 classical
 let good (R:MvPolynomial (Fin 2) k) (P:V→MvPolynomial (Fin 2) k):=
  (∀i,R.degreeOf i≤Fintype.card V*d i) ∧
  (∀v i,(P v).degreeOf i≤Fintype.card V*d i) ∧
  ∀z∈s, ∀v,eval (u z) (P v)=x z v*eval (u z) R
 have hz:good 0 0:=by simp[good]
 have hmix:∀R P T Q c,good R P→ good T Q →
   good (R+C c*T) (fun v=>P v+C c*Q v):=by
  rintro R P T Q c ⟨hr,hp,ha⟩ ⟨ht,hq,hb⟩
  refine⟨fun i=>(degreeOf_add_le ..).trans
   (max_le (hr i) ((degreeOf_C_mul_le ..).trans (ht i))),
   fun v i=>(degreeOf_add_le ..).trans
   (max_le (hp v i) ((degreeOf_C_mul_le ..).trans (hq v i))), ?_⟩
  intro z hzs v
  simp only[map_add,map_mul,ha z hzs v,hb z hzs v]
  ring
 have hloc:∀z∈s, ∃R P,good R P∧eval (u z) R≠0:=by
  intro z hzs
  let A (w:W) (v:V):=eval (u z) (M v w)
  have hk:∀y,(∀w,A w ⬝ᵥ y=0)→y=0:=by
   intro y hy
   have hxy:x z+y=x z:=by
    apply hu z hzs
    intro w
    change A w ⬝ᵥ (x z+y)=_
    rw[dotProduct_add,hy,add_zero]
    exact hx z hzs w
   exact add_left_cancel (hxy.trans (add_zero (x z)).symm)
  obtain⟨f,hf⟩:=square A hk
  let B:Matrix V V (MvPolynomial (Fin 2) k):=Matrix.of (fun i j=>M j (f i))
  let b (i:V):=h (f i)
  refine⟨B.det,fun v=>(B.updateCol v b).det,⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun i=>degree_det B i (d i) (fun v w=>hM w (f v) i)
  · intro v i
    apply degree_det
    intro a c
    rw[Matrix.updateCol_apply]
    split
    · exact hh (f a) i
    · exact hM c (f a) i
  · exact fun w hw v=>cramer_eval B b (u w) (x w) v (fun i=>hx w hw (f i))
  · rw[RingHom.map_det]
    exact hf
 obtain⟨R,P,⟨hr,hp,ha⟩,he⟩:=glue s u good hz hmix hloc
 exact⟨R,P,hr,hp,he,ha⟩

end KoalaCramer
end

end
namespace KoalaCramer
open MvPolynomial
variable{k E V W ι σ:Type*} [Field k][Field E][Algebra k E][Fintype V]
/-- Apply a linear functional to the coefficients. -/
private noncomputable def project(φ:E →ₗ[k] k)(p:MvPolynomial σ E):
  MvPolynomial σ k:=
 ∑m∈p.support,monomial m (φ (p.coeff m))

private theorem project_degree(φ:E →ₗ[k] k)(p:MvPolynomial σ E)(i:σ):
  (project φ p).degreeOf i≤p.degreeOf i:=by
 refine(degreeOf_sum_le i _ _).trans (Finset.sup_le ?_)
 intro m hm
 by_cases h:φ (p.coeff m)=0
 · simp[h]
 · rw[degreeOf_monomial_eq _ _ h]
   exact monomial_le_degreeOf i hm

private theorem project_mul(φ:E →ₗ[k] k)(a:E)(b:k):
  φ (a*algebraMap k E b)=φ a*b:=by
 rw[mul_comm a, ←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

private theorem project_eval(φ:E →ₗ[k] k)(p:MvPolynomial σ E)(u:σ→k):
  eval u (project φ p)=φ (eval (algebraMap k E ∘ u) p):=by
 rw[project,map_sum,eval_eq _ p,map_sum]
 refine Finset.sum_congr rfl fun m _↦ ?_
 rw[eval_monomial,Finsupp.prod, ←project_mul]
 simp only[map_prod,map_pow,Function.comp_apply]

/-- The full algebraic dual separates vectors in any vector space over a field. -/
private theorem project_eq_iff(u:σ→k)(m:V→MvPolynomial σ E)
  (b:MvPolynomial σ E)(y:V→k):
  (∀φ:E →ₗ[k] k, ∑v,eval u (project φ (m v))*y v=eval u (project φ b))↔
   ∑v,eval (algebraMap k E ∘ u) (m v)*algebraMap k E (y v) =
    eval (algebraMap k E ∘ u) b:=by
 simp_rw [project_eval, ←project_mul, ←map_sum]
 constructor
 · intro h
   apply Module.eval_apply_injective k
   exact LinearMap.ext h
 · exact fun h φ↦congrArg φ h

/-- Common Cramer denominators over the base field for equations with extension
coefficients and base-field unknowns. No finiteness is required of the extension. -/
theorem «over» [Infinite k] (s : Finset ι) (u : ι → Fin 2 → k)
  (M:V→ W→MvPolynomial (Fin 2) E)(h:W→MvPolynomial (Fin 2) E)
  (x:ι→V→k)(d:Fin 2→ℕ)
  (hM:∀v w i,(M v w).degreeOf i≤d i)
  (hh:∀w i,(h w).degreeOf i≤d i)
  (hx:∀z∈s, ∀w, ∑v,eval (algebraMap k E ∘ u z) (M v w)*algebraMap k E (x z v) =
   eval (algebraMap k E ∘ u z) (h w))
  (hu:∀z∈s, ∀y:V→k,
   (∀w, ∑v,eval (algebraMap k E ∘ u z) (M v w)*algebraMap k E (y v) =
    eval (algebraMap k E ∘ u z) (h w))→y=x z):
  ∃R:MvPolynomial (Fin 2) k, ∃P:V→MvPolynomial (Fin 2) k,
   (∀i,R.degreeOf i≤Fintype.card V*d i) ∧
   (∀v i,(P v).degreeOf i≤Fintype.card V*d i) ∧
   (∀z∈s,eval (u z) R≠0) ∧
   ∀z∈s, ∀v,eval (u z) (P v)=x z v*eval (u z) R:=by
 refine common (W:=W×(E →ₗ[k] k)) s u
  (fun v w↦project w.2 (M v w.1)) (fun w↦project w.2 (h w.1)) x d
  (fun v w i↦(project_degree _ _ i).trans (hM v w.1 i))
  (fun w i↦(project_degree _ _ i).trans (hh w.1 i)) ?_ ?_
 · rintro z hz ⟨w,φ⟩
   exact(project_eq_iff (u z) (fun v↦M v w) (h w) (x z)).mpr (hx z hz w) φ
 · intro z hz y hy
   refine hu z hz y fun w↦ ?_
   exact(project_eq_iff (u z) (fun v↦M v w) (h w) y).mp fun φ↦hy (w,φ)

end KoalaCramer
noncomputable section
namespace Koala29.Decode
set_option Elab.async false
set_option autoImplicit false
open MvPolynomial
open scoped Classical
variable{E:Type} [Field E]{a b:ℕ}
set_option maxHeartbeats 800000
private def seedPart(m:Fin 5 →₀ ℕ):Fin 2 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm ![m 3,m 4]

private def piece(F:MvPolynomial (Fin 5) E)(p:(Fin 5 →₀ ℕ)→ Prop):
  MvPolynomial (Fin 2) E:=
 ∑m∈F.support,if p m then monomial (seedPart m) (F.coeff m) else 0

private theorem piece_bound(F:MvPolynomial (Fin 5) E)(p:(Fin 5 →₀ ℕ)→ Prop)
  (ha:degreeOf 3 F≤a)(hb:degreeOf 4 F≤b):
  degreeOf 0 (piece F p)≤a∧degreeOf 1 (piece F p)≤b:=by
 have bound (i:Fin 2) (d:ℕ) (h:∀m∈F.support,seedPart m i≤d):
   degreeOf i (piece F p)≤d:=by
  unfold piece
  refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro m hm
  by_cases hp:p m
  · rw[ite_eq_left hp,degreeOf_monomial_eq _ _ (mem_support_iff.mp hm)]
    exact h m hm
  · simp[hp]
 exact⟨bound 0 a (degreeOf_le_iff.mp ha),bound 1 b (degreeOf_le_iff.mp hb)⟩

private theorem piece_ne_zero(F:MvPolynomial (Fin 5) E)
  (hx:∀m∈F.support,m 0+m 1+m 2≤1)
  (hw:∃m∈F.support,1< m 1+2*m 2):
  piece F (fun m=>m 2=1)≠0:=by
 obtain⟨m,hm,hw⟩:=hw
 have hm':=hx m hm
 have hm2:m 2=1:=by omega
 have hc:(piece F (fun m=>m 2=1)).coeff (seedPart m)=F.coeff m:=by
  unfold piece
  rw[coeff_sum,Finset.sum_eq_single_of_mem m hm]
  · simp[hm2]
  intro n hn hnm
  by_cases hn2:n 2=1
  · have hn':=hx n hn
    have hd:seedPart n≠seedPart m:=by
     intro he
     have h3:n 3=m 3:=congrArg (fun t:Fin 2 →₀ ℕ=>t 0) he
     have h4:n 4=m 4:=congrArg (fun t:Fin 2 →₀ ℕ=>t 1) he
     apply hnm
     ext i
     fin_cases i<;>simp<;>omega
    simp[hn2,hd]
  · simp[hn2]
 intro h
 exact mem_support_iff.mp hm (by simpa[h] using hc.symm)

/-- Split an affine polynomial into its three linear coefficients and its constant
part. The weighted support witness forces the third coefficient to be nonzero. -/
theorem linearize(F:MvPolynomial (Fin 5) E)
  (hx:∀m∈F.support,m 0+m 1+m 2≤1)
  (ha:degreeOf 3 F≤a)(hb:degreeOf 4 F≤b)
  (hw:∃m∈F.support,1< m 1+2*m 2):
  ∃P Q R S:MvPolynomial (Fin 2) E,
   (degreeOf 0 P≤a∧degreeOf 1 P≤b) ∧
   (degreeOf 0 Q≤a∧degreeOf 1 Q≤b) ∧
   (degreeOf 0 R≤a∧degreeOf 1 R≤b) ∧
   (degreeOf 0 S≤a∧degreeOf 1 S≤b)∧R≠0 ∧
   ∀x:Fin 5→E,eval x F=eval ![x 3,x 4] P*x 0 +
    eval ![x 3,x 4] Q*x 1+eval ![x 3,x 4] R*x 2+eval ![x 3,x 4] S:=by
 refine⟨piece F (fun m=>m 0=1),piece F (fun m=>m 1=1),
  piece F (fun m=>m 2=1),piece F (fun m=>m 0+m 1+m 2=0),
  piece_bound F _ ha hb,piece_bound F _ ha hb,piece_bound F _ ha hb,
  piece_bound F _ ha hb,piece_ne_zero F hx hw, ?_⟩
 intro x
 rw[eval_eq' x F]
 simp only[piece,map_sum,Finset.sum_mul, ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl ?_
 intro m hm
 have hm':=hx m hm
 have hcases:
   (m 0=1∧m 1=0∧m 2=0)∨(m 0=0∧m 1=1∧m 2=0) ∨
   (m 0=0∧m 1=0∧m 2=1)∨(m 0=0∧m 1=0∧m 2=0):=by omega
 rw[Fin.prod_univ_five]
 rcases hcases with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ <;>
  simp[h0,h1,h2,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,seedPart] <;>
  ring

private def weight(q:ℕ)(m:Fin 2 →₀ ℕ):ℕ:=m 0+q*m 1

private def along(q:ℕ)(R:MvPolynomial (Fin 2) E):Polynomial E:=
 ∑m∈R.support,Polynomial.monomial (weight q m) (R.coeff m)

private theorem weight_injective{q:ℕ}{m n:Fin 2 →₀ ℕ}(hm:m 0<q)
  (hn:n 0<q)(h:weight q n=weight q m):n=m:=by
 unfold weight at h
 have he:n 0=m 0:=by
  have t:=congrArg (fun v=>v%q) h
  simpa[Nat.add_mod,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] using t
 have hf:n 1=m 1:=Nat.eq_of_mul_eq_mul_left (by omega:0<q)
  (Nat.add_left_cancel (he ▸ h:m 0+q*n 1=m 0+q*m 1))
 ext i
 fin_cases i<;>assumption

private theorem along_ne_zero{q:ℕ}(R:MvPolynomial (Fin 2) E)(hR:R≠0)
  (ha:degreeOf 0 R<q):along q R≠0:=by
 obtain⟨m,hm⟩:=support_nonempty.mpr hR
 have hc:(along q R).coeff (weight q m)=R.coeff m:=by
  unfold along
  rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem m hm]
  · simp
  intro n hn hnm
  have hd:weight q n≠weight q m:=fun he=>hnm
   (weight_injective ((monomial_le_degreeOf 0 hm).trans_lt ha)
    ((monomial_le_degreeOf 0 hn).trans_lt ha) he)
  simp[Polynomial.coeff_monomial,Ne.symm hd]
 intro h
 exact mem_support_iff.mp hm (by rw[←hc,h,Polynomial.coeff_zero])

private theorem along_eval(q:ℕ)(R:MvPolynomial (Fin 2) E)
  (x:Fin 2→E)(hx:x 1=x 0^q):(along q R).eval (x 0)=eval x R:=by
 rw[along,Polynomial.eval_finsetSum,eval_eq']
 refine Finset.sum_congr rfl ?_
 intro m _
 rw[Polynomial.eval_monomial,weight,pow_add,pow_mul,Fin.prod_univ_two,hx]

private theorem along_degree(q:ℕ)(R:MvPolynomial (Fin 2) E)
  (ha:degreeOf 0 R≤a)(hb:degreeOf 1 R≤b):
  (along q R).natDegree≤a+q*b:=by
 unfold along
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro m hm
 exact(Polynomial.natDegree_monomial_le _).trans
  (Nat.add_le_add (degreeOf_le_iff.mp ha m hm) (Nat.mul_le_mul_left q (degreeOf_le_iff.mp hb m hm)))

/-- Root bound on the graph of the power map for distinct first coordinates. -/
theorem seed_zeros_general{ι:Type}{q:ℕ}(T:Finset ι)(u:ι→Fin 2→E)
  (hu:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hp:∀z∈T,u z 1=(u z 0)^q)
  (R:MvPolynomial (Fin 2) E)(hR:R≠0)
  (ha:degreeOf 0 R≤a)(hb:degreeOf 1 R≤b)(haq:a<q):
  (T.filter fun z=>eval (u z) R=0).card≤a+q*b:=by
 have hn:=along_ne_zero R hR (ha.trans_lt haq)
 refine le_trans ?_ (along_degree q R ha hb)
 refine le_trans ?_ (Polynomial.card_roots' (along q R))
 refine le_trans ?_ (Multiset.toFinset_card_le _)
 refine Finset.card_le_card_of_injOn (fun z=>u z 0) ?_ ?_
 · intro z hz
   obtain⟨hz,hzero⟩:=Finset.mem_filter.mp hz
   exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr
    ((along_eval q R (u z) (hp z hz)).trans hzero))
 · exact hu.mono fun _ hz=>(Finset.mem_filter.mp hz).1

theorem seed_zeros{ι:Type}(T:Finset ι)(u:ι→Fin 2→E)
  (hu:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hp:∀z∈T,u z 1=(u z 0)^2130706433)
  (R:MvPolynomial (Fin 2) E)(hR:R≠0)
  (ha:degreeOf 0 R≤a)(hb:degreeOf 1 R≤b)(hab:a+11*b≤42):
  (T.filter fun z=>eval (u z) R=0).card≤7000000000:=by
 exact(seed_zeros_general T u hu hp R hR ha hb (by omega)).trans (by omega)

end Koala29.Decode
end
namespace Koala29
open Finset Polynomial
variable{k I ι:Type} [Field k][Fintype I]
private noncomputable def cutAt(V:Submodule k (Polynomial k))(x:k):Submodule k (Polynomial k):=
 V⊓LinearMap.ker (Polynomial.aeval x).toLinearMap

private theorem finiteOfDegree{V:Submodule k (Polynomial k)}{D:ℕ}
  (hd:∀f∈V,f.natDegree≤D):Module.Finite k V:=by
 have hle:V≤Polynomial.degreeLT k (D+1):=by
  intro f hf
  exact Polynomial.mem_degreeLT.mpr
   (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hd f hf))))
 exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem oneHit(grid:I→k)(hinj:Function.Injective grid)
  (hc:Fintype.card I=262144)(T:Finset ι)(hits:ι→Finset I)
  (hh:∀z∈T,178180≤(hits z).card)(U:ι→ Submodule k (Polynomial k))
  {d:ℕ}(hr:∀z∈T,Module.finrank k (U z)≤d+1)
  (hd:∀z∈T, ∀f∈U z,f.natDegree≤136864):
  ∃i:I, ∃s:Finset ι,s⊆T∧20*T.card≤127*s.card ∧
   (∀z∈s,i∈hits z) ∧
   (∀z∈s,Module.finrank k (cutAt (U z) (grid i))≤d):=by
 classical
 let G (z:ι) (i:I):=i∈hits z∧Module.finrank k (cutAt (U z) (grid i))≤d
 have many:∀z∈T,41316≤((univ:Finset I).bipartiteAbove G z).card:=by
  intro z hz
  have mass:=hh z hz
  by_cases h0:U z= ⊥
  · have sub:hits z⊆(univ:Finset I).bipartiteAbove G z:=by
     intro i hi
     refine mem_filter.mpr ⟨mem_univ _,hi, ?_⟩
     rw[h0,cutAt,bot_inf_eq,finrank_bot]
     exact Nat.zero_le d
    exact le_trans (by omega:41316≤(hits z).card) (card_le_card sub)
  obtain⟨f,hf,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h0
  have:Module.Finite k (U z):=finiteOfDegree (hd z hz)
  let bad:=(hits z).filter fun i=>f.eval (grid i)=0
  have hb:bad.card≤136864:=by
   rw[←card_image_of_injective bad hinj]
   refine le_trans (Polynomial.card_le_degree_of_subset_roots (p:=f) ?_) (hd z hz f hf)
   intro x hx
   obtain⟨i,hi,rfl⟩:=mem_image.mp hx
   exact(Polynomial.mem_roots hne).mpr (mem_filter.mp hi).2
  have sub:((hits z).filter fun i=> ¬ f.eval (grid i)=0) ⊆
    (univ:Finset I).bipartiteAbove G z:=by
   intro i hi
   obtain⟨hmem,hnot⟩:=mem_filter.mp hi
   refine mem_filter.mpr ⟨mem_univ _,hmem, ?_⟩
   have strict:cutAt (U z) (grid i)<U z:=by
    refine lt_of_le_not_ge inf_le_left ?_
    intro he
    exact hnot (LinearMap.mem_ker.mp (he hf).2)
   exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt strict).trans_le (hr z hz))
  apply le_trans _ (card_le_card sub)
  have he:=Finset.card_filter_add_card_filter_not (s:=hits z) (fun i=>f.eval (grid i)=0)
  unfold bad at hb
  omega
 have hn:(univ:Finset I).Nonempty:=by
  rw[←card_pos,card_univ,hc]
  decide
 obtain⟨i,_,hmax⟩:=exists_max_image univ (fun i=>(T.bipartiteBelow G i).card) hn
 have hcount:=Finset.card_mul_le_card_mul G many hmax
 rw[card_univ,hc] at hcount
 refine⟨i,T.bipartiteBelow G i,filter_subset _ _, ?_, ?_, ?_⟩
 · omega
 · exact fun z hz=>(mem_filter.mp hz).2.1
 · exact fun z hz=>(mem_filter.mp hz).2.2

theorem twoHits(grid:I→k)(hinj:Function.Injective grid)
  (hc:Fintype.card I=262144)(T:Finset ι)(hits:ι→Finset I)
  (hh:∀z∈T,178180≤(hits z).card)(U:ι→ Submodule k (Polynomial k))
  (hr:∀z∈T,Module.finrank k (U z)≤2)
  (hd:∀z∈T, ∀f∈U z,f.natDegree≤136864):
  ∃i j:I, ∃s:Finset ι,s⊆T∧400*T.card≤16129*s.card ∧
   (∀z∈s,i∈hits z∧j∈hits z) ∧
   (∀z∈s, ∀f∈U z,f.eval (grid i)=0→f.eval (grid j)=0→f=0):=by
 obtain⟨i,t,ht,ct,hi,hr'⟩:=oneHit (d:=1) grid hinj hc T hits hh U hr hd
 let V:=fun z=>cutAt (U z) (grid i)
 have hd':∀z∈t, ∀f∈V z,f.natDegree≤136864:=
  fun z hz f hf=>hd z (ht hz) f hf.1
 obtain⟨j,s,hs,cs,hj,hr''⟩:=oneHit (d:=0) grid hinj hc t hits
  (fun z hz=>hh z (ht hz)) V hr' hd'
 refine⟨i,j,s,hs.trans ht,by omega,fun z hz=>⟨hi z (hs hz),hj z hz⟩,?_⟩
 intro z hz f hf hfi hfj
 have:Module.Finite k (cutAt (V z) (grid j)):=
  finiteOfDegree (D:=136864) (fun g hg=>hd' z (hs hz) g hg.1)
 have hzero:cutAt (V z) (grid j)= ⊥ :=
  Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hr'' z hz))
 have hmem:f∈cutAt (V z) (grid j):=
  ⟨⟨hf,LinearMap.mem_ker.mpr hfi⟩,LinearMap.mem_ker.mpr hfj⟩
 rwa[hzero,Submodule.mem_bot] at hmem

end Koala29
section

/-!
A bidegree Bézout bound for evaluations at points with distinct first coordinates.
We compare the rank of evaluation on a rectangle of monomials with the rank
of the multiples of the two equations inside that rectangle.
-/

noncomputable section
namespace Aster71
open MvPolynomial Module
namespace BiBezout

abbrev Poly(k:Type*) [Field k]:=MvPolynomial (Fin 2) k

def indices(a b:ℕ):Set (Fin 2 →₀ ℕ):={m | m 0≤a∧m 1≤b}

def indicesEquiv(a b:ℕ):indices a b ≃ Fin (a+1)×Fin (b+1) where
 toFun m:=(⟨m.val 0,Nat.lt_succ_of_le m.property.1⟩,⟨m.val 1,Nat.lt_succ_of_le m.property.2⟩)
 invFun ij:=⟨Finsupp.equivFunOnFinite.symm ![ij.1.val,ij.2.val],by
  simpa[indices] using And.intro (Nat.le_of_lt_succ ij.1.isLt) (Nat.le_of_lt_succ ij.2.isLt)⟩
 left_inv m:=by
  apply Subtype.ext
  ext i
  fin_cases i<;>simp
 right_inv ij:=by
  ext<;>simp

instance indicesFinite (a b:ℕ):Fintype (indices a b):=
 Fintype.ofEquiv _ (indicesEquiv a b).symm

variable{k ι:Type*} [Field k]

def rect(k:Type*)[Field k](a b:ℕ):Submodule k (Poly k):=
 restrictSupport k (indices a b)

instance rectFinite (a b:ℕ):Module.Finite k (rect k a b):=
 Module.Finite.of_basis (basisRestrictSupport k (indices a b))

theorem dim_rect(a b:ℕ):finrank k (rect k a b)=(a+1)*(b+1):=by
 rw[rect,Module.finrank_eq_card_basis (basisRestrictSupport k (indices a b)),
  Fintype.card_congr (indicesEquiv a b)]
 simp

theorem mem_rect{a b:ℕ}{F:Poly k}:
  F∈rect k a b↔F.degreeOf 0≤a∧F.degreeOf 1≤b:=by
 rw[rect,mem_restrictSupport_iff,degreeOf_le_iff,degreeOf_le_iff]
 exact⟨fun h=>⟨fun _ hm=>(h hm).1,fun _ hm=>(h hm).2⟩,
  fun h _ hm=>⟨h.1 _ hm,h.2 _ hm⟩⟩

def times(F:Poly k){a b:ℕ}(ha:F.degreeOf 0≤a)(hb:F.degreeOf 1≤b)
  (c d:ℕ):rect k c d →ₗ[k] rect k (a+c) (b+d):=
 ((LinearMap.mulLeft k F).comp (rect k c d).subtype).codRestrict _ (fun P=>
  mem_rect.mpr ⟨(degreeOf_mul_le 0 F P.val).trans (Nat.add_le_add ha (mem_rect.mp P.property).1),
   (degreeOf_mul_le 1 F P.val).trans (Nat.add_le_add hb (mem_rect.mp P.property).2)⟩)

def evalMap(T:Finset ι)(J:ι→Fin 2→k)(a b:ℕ):
  rect k a b →ₗ[k] (T→k):=
 LinearMap.pi fun i=>(aeval (J i.val)).toLinearMap.comp (rect k a b).subtype

theorem evalMap_apply{T:Finset ι}{J:ι→Fin 2→k}{a b:ℕ}
  (P:rect k a b)(i:T):
  evalMap T J a b P i=eval (J i.val) P.val:=by
 change aeval (J i.val) P.val=_
 rw[aeval_eq_eval]

theorem eval_surjective{T:Finset ι}{J:ι→Fin 2→k}
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  {a b:ℕ}(ha:T.card≤a)(hb:T.card≤b):
  Function.Surjective (evalMap T J a b):=by
 classical
 let ξ:T→k:=fun i=>J i.val 0
 have hξ:Function.Injective ξ:=by
  intro i j hij
  exact Subtype.ext (hinj i.property j.property hij)
 let L:T→T→ Poly k:=fun i j=>C ((ξ i-ξ j)⁻¹)*(MvPolynomial.X 0-C (ξ j))
 let P:T→ Poly k:=fun i=> ∏j∈Finset.univ.erase i,L i j
 have deg (i:T) (r:Fin 2):(P i).degreeOf r≤T.card:=by
  refine(degreeOf_prod_le r (Finset.univ.erase i) (L i)).trans ?_
  calc
   _≤ ∑_j∈Finset.univ.erase i,1:=by
    apply Finset.sum_le_sum
    intro j _
    refine(degreeOf_mul_le r _ _).trans ?_
    rw[degreeOf_C,zero_add]
    refine(degreeOf_sub_le r _ _).trans ?_
    simp[degreeOf_C,degreeOf_X]
    split<;>decide
   _≤T.card:=by simp[Finset.card_erase_of_mem]
 have at_self (i:T):eval (J i.val) (P i)=1:=by
  unfold P
  rw[map_prod]
  refine Finset.prod_eq_one ?_
  intro j hj
  have ne:=sub_ne_zero.mpr (hξ.ne (Finset.ne_of_mem_erase hj).symm)
  simp only[L,map_mul,map_sub,eval_C,eval_X]
  exact inv_mul_cancel₀ ne
 have at_other (i j:T) (h:i≠j):eval (J j.val) (P i)=0:=by
  unfold P
  rw[map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ j⟩) ?_
  simp[L,ξ]
 intro w
 refine⟨⟨∑i,C (w i)*P i, ?_⟩, ?_⟩
 · apply Submodule.sum_mem
   intro i _
   exact mem_rect.mpr ⟨(degreeOf_C_mul_le _ _ _).trans ((deg i 0).trans ha),
    (degreeOf_C_mul_le _ _ _).trans ((deg i 1).trans hb)⟩
 · funext j
   rw[evalMap_apply]
   simp only[map_sum,map_mul,eval_C]
   rw[Finset.sum_eq_single j]
   · rw[at_self,mul_one]
   · intro i _ hij
     rw[at_other i j hij,mul_zero]
   · simp

def within(F:Poly k){c d A B:ℕ}
  (ha:F.degreeOf 0+c≤A)(hb:F.degreeOf 1+d≤B):
  rect k c d →ₗ[k] rect k A B:=
 ((LinearMap.mulLeft k F).comp (rect k c d).subtype).codRestrict _ (fun P=>
  mem_rect.mpr ⟨(degreeOf_mul_le 0 F P.val).trans
   ((Nat.add_le_add_left (mem_rect.mp P.property).1 _).trans ha),
   (degreeOf_mul_le 1 F P.val).trans
   ((Nat.add_le_add_left (mem_rect.mp P.property).2 _).trans hb)⟩)

theorem cancel_mem{F W:Poly k}(hF:F≠0){t:ℕ}
  (h:F*W∈rect k (F.degreeOf 0+t) (F.degreeOf 1+t)):
  W∈rect k t t:=by
 by_cases hw:W=0
 · rw[hw]
   exact Submodule.zero_mem _
 rw[mem_rect,degreeOf_mul_eq hF hw,degreeOf_mul_eq hF hw] at h
 exact mem_rect.mpr ⟨Nat.le_of_add_le_add_left h.1,Nat.le_of_add_le_add_left h.2⟩

theorem count{U V W D:Type*}
  [AddCommGroup U][AddCommGroup V][AddCommGroup W][AddCommGroup D]
  [Module k U][Module k V][Module k W][Module k D]
  [Module.Finite k U][Module.Finite k V][Module.Finite k W]
  (ψ:U →ₗ[k] V)(φ:V →ₗ[k] W)(ε:W →ₗ[k] D)
  (hψ:LinearMap.ker φ≤LinearMap.range ψ)
  (hφ:LinearMap.range φ≤LinearMap.ker ε)
  (hε:Function.Surjective ε):
  finrank k D+finrank k V≤finrank k W+finrank k U:=by
 have h₁:=(Submodule.finrank_mono hψ).trans ψ.finrank_range_le
 have h₂:=Submodule.finrank_mono hφ
 have h₃:=φ.finrank_range_add_finrank_ker
 have h₄:=ε.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hε,finrank_top] at h₄
 omega

theorem arith(a b c d t:ℕ)
  (h:t+((c+t+1)*(d+t+1)+(a+t+1)*(b+t+1)) ≤
   (a+c+t+1)*(b+d+t+1)+(t+1)*(t+1)):
  t≤a*d+b*c:=by
 rw[show(a+c+t+1)*(b+d+t+1)+(t+1)*(t+1) =
  a*d+b*c+((c+t+1)*(d+t+1)+(a+t+1)*(b+t+1)) by ring] at h
 exact Nat.le_of_add_le_add_right h

theorem sharp{F G:Poly k}{T:Finset ι}{J:ι→Fin 2→k}
  (hF:F≠0)(hcop:IsRelPrime F G)
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  (hf:∀i∈T,eval (J i) F=0)(hg:∀i∈T,eval (J i) G=0):
  T.card≤F.degreeOf 0*G.degreeOf 1+F.degreeOf 1*G.degreeOf 0:=by
 let a:=F.degreeOf 0
 let b:=F.degreeOf 1
 let c:=G.degreeOf 0
 let d:=G.degreeOf 1
 let t:=T.card
 let ψ:rect k t t →ₗ[k] rect k (c+t) (d+t)×rect k (a+t) (b+t):=
  (times G le_rfl le_rfl t t).prod (times F le_rfl le_rfl t t)
 let f:rect k (c+t) (d+t) →ₗ[k] rect k (a+c+t) (b+d+t):=
  within F (by dsimp[a];omega) (by dsimp[b];omega)
 let g:rect k (a+t) (b+t) →ₗ[k] rect k (a+c+t) (b+d+t):=
  within G (by dsimp[c];omega) (by dsimp[d];omega)
 let φ:(rect k (c+t) (d+t)×rect k (a+t) (b+t)) →ₗ[k] rect k (a+c+t) (b+d+t):=
  f.comp (LinearMap.fst k _ _)-g.comp (LinearMap.snd k _ _)
 let ε:=evalMap T J (a+c+t) (b+d+t)
 have hφ:LinearMap.range φ≤LinearMap.ker ε:=by
  rintro _ ⟨⟨U,V⟩,rfl⟩
  rw[LinearMap.mem_ker]
  funext i
  unfold ε
  rw[evalMap_apply]
  change eval (J i.val) (F*U.val-G*V.val)=0
  rw[map_sub,map_mul,map_mul,hf _ i.property,hg _ i.property,zero_mul,zero_mul,sub_zero]
 have hψ:LinearMap.ker φ≤LinearMap.range ψ:=by
  rintro ⟨U,V⟩ h
  rw[LinearMap.mem_ker] at h
  have eq:F*U.val=G*V.val:=by
   apply sub_eq_zero.mp
   exact congrArg Subtype.val h
  obtain⟨W,hW⟩:=hcop.dvd_of_dvd_mul_left (show F∣G*V.val from ⟨U.val,eq.symm⟩)
  have hw:W∈rect k t t:=cancel_mem hF (by rw[←hW];exact V.property)
  refine⟨⟨W,hw⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change G*W=U.val
    apply mul_left_cancel₀ hF
    rw[eq,hW,mul_left_comm F G]
  · exact hW.symm
 have hε:Function.Surjective ε:=eval_surjective hinj (by unfold t;omega) (by unfold t;omega)
 have h:=count ψ φ ε hψ hφ hε
 rw[finrank_pi,Fintype.card_coe,finrank_prod,dim_rect,dim_rect,dim_rect,dim_rect] at h
 exact arith a b c d t h

end BiBezout

variable{k ι:Type*} [Field k]{F G:MvPolynomial (Fin 2) k}
  {a b c d:ℕ}{T:Finset ι}{J:ι→Fin 2→k}

/-- At most `a*d+b*c` points with distinct first coordinates can be common zeros
of relatively prime polynomials of bidegrees bounded by `(a,b)` and `(c,d)`. -/
theorem biBezout(hF:F≠0)(_hG:G≠0)(hcop:IsRelPrime F G)
  (ha:F.degreeOf 0≤a)(hb:F.degreeOf 1≤b)
  (hc:G.degreeOf 0≤c)(hd:G.degreeOf 1≤d)
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  (hf:∀i∈T,eval (J i) F=0)(hg:∀i∈T,eval (J i) G=0):
  T.card≤a*d+b*c:=
 (BiBezout.sharp hF hcop hinj hf hg).trans
  (Nat.add_le_add (Nat.mul_le_mul ha hd) (Nat.mul_le_mul hb hc))

/-- The same estimate expressed by excluding a common prime divisor. -/
theorem biBezout_prime(hF:F≠0)(hG:G≠0)
  (hcop:∀P,Prime P→ P∣F→ P∣G→False)
  (ha:F.degreeOf 0≤a)(hb:F.degreeOf 1≤b)
  (hc:G.degreeOf 0≤c)(hd:G.degreeOf 1≤d)
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  (hf:∀i∈T,eval (J i) F=0)(hg:∀i∈T,eval (J i) G=0):
  T.card≤a*d+b*c:=
 biBezout hF hG ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hF).mpr
  (fun P hP hQ hp=>hcop P hp hP hQ)) ha hb hc hd hinj hf hg

end Aster71
end

end
namespace Aster71
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
section
namespace BiHits

variable{k ι I:Type*} [Field k][Fintype I]

/-- Discard indices that vanish on a whole set and find a dense remaining row. -/
theorem dense(S:Finset ι)(R:ι→I→ Prop)(bad:I→ Prop)
  (hn:Fintype.card I=262144)
  (hp:∀x∈S, ∀y∈S,x≠y →
   (univ.filter fun i=>R x i∧R y i).card≤136864)
  (hh:∀x∈S,178180≤(univ.filter fun i=>R x i).card)
  (hb:∀i,bad i→ ∀x∈S,R x i)
  (hs:1<S.card):
  ∃i, ¬ bad i∧20*S.card≤61*(S.filter fun x=>R x i).card:=by
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp hs
 have he:(univ.filter bad).card≤136864:=by
  refine le_trans (card_le_card ?_) (hp x hx y hy hxy)
  exact fun i hi=>mem_filter.mpr ⟨mem_univ _,
   hb i (mem_filter.mp hi).2 x hx,hb i (mem_filter.mp hi).2 y hy⟩
 let f (i:I):=(S.filter fun x=>R x i).card
 have lower:S.card*178180≤ ∑i,f i:=by
  calc
   S.card*178180= ∑_x∈S,(178180:ℕ):=by rw[sum_const,smul_eq_mul]
   _≤ ∑x∈S,(univ.filter fun i=>R x i).card:=sum_le_sum hh
   _= ∑i,f i:=by simp only[f,card_filter];rw[sum_comm]
 by_contra! h
 have upper (i:I):61*f i≤20*S.card+(if bad i then 41*S.card else 0):=by
  by_cases hi:bad i
  · rw[if_pos hi]
    have hle:f i≤S.card:=card_filter_le _ _
    omega
  · rw[if_neg hi,add_zero]
    exact(h i hi).le
 have cost:61*(∑i,f i)≤262144*(20*S.card)+136864*(41*S.card):=by
  rw[mul_sum]
  refine(sum_le_sum (s:=univ) (fun i _=>upper i)).trans ?_
  rw[sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,hn,smul_eq_mul,smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
 omega

/-- Every prime polynomial spends a positive unit of the bidegree budget. -/
theorem positive{P:MvPolynomial (Fin 2) k}{A B:ℕ}
  (hA:1≤A)(hB:1≤B)(hp:Prime P):
  1≤P.degreeOf 0*B+P.degreeOf 1*A:=by
 have nz:P.vars.Nonempty:=by
  by_contra hn
  have he:P=C (P.coeff 0):=vars_eq_empty_iff_eq_C.mp (not_nonempty_iff_eq_empty.mp hn)
  have h0:P.coeff 0≠0:=by
   intro h
   exact hp.ne_zero (he.trans (by rw[h,map_zero]))
  exact hp.not_unit (he.symm ▸ (isUnit_iff_ne_zero.mpr h0).map C)
 obtain⟨i,hi⟩:=nz
 have hd:0<P.degreeOf i:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
 fin_cases i
 · exact le_trans (Nat.mul_pos hd hB) (Nat.le_add_right ..)
 · exact le_trans (Nat.mul_pos hd hA) (Nat.le_add_left ..)

end BiHits
end
section
namespace BiHits
variable{k ι I:Type*} [Field k][Fintype I]

def Bezout(k ι:Type*)[Field k]:Prop:=
 ∀{F G:MvPolynomial (Fin 2) k} {a b c d:ℕ} {T:Finset ι} {J:ι→Fin 2→k},
  F≠0→G≠0→(∀P,Prime P→ P∣F→ P∣G→False) →
  F.degreeOf 0≤a→F.degreeOf 1≤b→G.degreeOf 0≤c→G.degreeOf 1≤d →
  Set.InjOn (fun i=>J i 0) (↑T:Set ι) →
  (∀i∈T,eval (J i) F=0)→(∀i∈T,eval (J i) G=0) →
  T.card≤a*d+b*c

variable(T:Finset ι)(J:ι→Fin 2→k)(H:I→MvPolynomial (Fin 2) k)
  {A B:ℕ}(hA:1≤A)(hB:1≤B)
  (hn:Fintype.card I=262144)
  (hinj:Set.InjOn (fun x=>J x 0) (↑T:Set ι))
  (hdeg:∀i,degreeOf 0 (H i)≤A∧degreeOf 1 (H i)≤B)
  (hpair:∀x∈T, ∀y∈T,x≠y →
   (univ.filter fun i=>eval (J x) (H i)=0∧eval (J y) (H i)=0).card≤136864)
  (hhit:∀x∈T,178180≤(univ.filter fun i=>eval (J x) (H i)=0).card)

include hA hB hn hinj hdeg hpair hhit

/-- For a prime curve, select an equation not containing it and apply Bézout. -/
theorem onPrime(bez:Bezout k ι){P:MvPolynomial (Fin 2) k}(hp:Prime P)
  {S:Finset ι}(hs:S⊆T)(hz:∀x∈S,eval (J x) P=0):
  20*S.card≤61*(P.degreeOf 0*B+P.degreeOf 1*A):=by
 by_cases h:1<S.card
 · obtain⟨i,hi,hm⟩:=dense S (fun x i=>eval (J x) (H i)=0) (fun i=>P∣H i)
    hn (fun x hx y hy=>hpair x (hs hx) y (hs hy)) (fun x hx=>hhit x (hs hx))
    (fun i hd x hx=>by
     have hq:=map_dvd (eval (J x)) hd
     rw[hz x hx,zero_dvd_iff] at hq
     exact hq) h
   let U:=S.filter fun x=>eval (J x) (H i)=0
   have hU:U⊆S:=filter_subset _ _
   have hg:H i≠0:=by
    intro e
    exact hi (e.symm ▸ dvd_zero P)
   have hc (Q:MvPolynomial (Fin 2) k) (hq:Prime Q) (h1:Q∣P) (h2:Q∣H i):False:=
    hi ((hq.irreducible.dvd_symm hp.irreducible h1).trans h2)
   have hb:U.card≤P.degreeOf 0*B+P.degreeOf 1*A:=
    bez (T:=U) (J:=J) hp.ne_zero hg hc le_rfl le_rfl (hdeg i).1 (hdeg i).2
     (hinj.mono (show(↑U:Set ι) ⊆ ↑T from fun _ hu=>hs (hU hu)))
     (fun x hx=>hz x (hU hx)) (fun _ hx=>(mem_filter.mp hx).2)
   exact hm.trans (Nat.mul_le_mul_left 61 hb)
 have hp':=positive hA hB hp
 omega

/-- Factor a nonzero equation and pay separately for its prime components. -/
theorem onPolynomial(bez:Bezout k ι)(F:MvPolynomial (Fin 2) k)(hf:F≠0):
  20*(T.filter fun x=>eval (J x) F=0).card ≤
   61*(F.degreeOf 0*B+F.degreeOf 1*A):=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hf rfl).elim
 | h₂ u hu=>
  have he:(T.filter fun x=>eval (J x) u=0)= ∅ :=
   eq_empty_of_forall_notMem fun x hx=>(hu.map (eval (J x))).ne_zero (mem_filter.mp hx).2
  rw[he,card_empty,mul_zero]
  exact Nat.zero_le _
 | h₃ f p hf' hp ih=>
  let U:=T.filter fun x=>eval (J x) p=0
  let V:=T.filter fun x=>eval (J x) f=0
  have hu:20*U.card≤61*(p.degreeOf 0*B+p.degreeOf 1*A):=
   onPrime T J H hA hB hn hinj hdeg hpair hhit bez hp (filter_subset _ _)
    (fun _ hx=>(mem_filter.mp hx).2)
  have hv:20*V.card≤61*(f.degreeOf 0*B+f.degreeOf 1*A):=ih hf'
  have sub:(T.filter fun x=>eval (J x) (p*f)=0)⊆U ∪ V:=by
   intro x hx
   obtain⟨hx,hz⟩:=mem_filter.mp hx
   rw[map_mul,mul_eq_zero] at hz
   exact mem_union.mpr (hz.imp (fun h=>mem_filter.mpr ⟨hx,h⟩) (fun h=>mem_filter.mpr ⟨hx,h⟩))
  have hc:=(card_le_card sub).trans (card_union_le U V)
  rw[degreeOf_mul_eq hp.ne_zero hf',degreeOf_mul_eq hp.ne_zero hf',add_mul,add_mul]
  omega

theorem bound(bez:Bezout k ι):400*T.card≤7442*A*B:=by
 by_cases h:1<T.card
 · obtain⟨i,hi,hm⟩:=dense T (fun x i=>eval (J x) (H i)=0) (fun i=>H i=0)
    hn hpair hhit (fun i he x _=>by rw[he,map_zero]) h
   have ht:=onPolynomial T J H hA hB hn hinj hdeg hpair hhit bez (H i) hi
   have h0:=Nat.mul_le_mul_right B (hdeg i).1
   have h1:=Nat.mul_le_mul_right A (hdeg i).2
   rw[Nat.mul_comm B A] at h1
   rw[Nat.mul_assoc 7442]
   omega
 have hp:1≤A*B:=Nat.mul_pos hA hB
 rw[Nat.mul_assoc 7442]
 omega

end BiHits
end
section
/-- An incidence bound for a bivariate family with bounded pairwise overlap. -/
theorem biHits{k ι I:Type*} [Field k][Fintype I]
  (T:Finset ι)(J:ι→Fin 2→k)(H:I→MvPolynomial (Fin 2) k)
  {A B:ℕ}(hA:1≤A)(hB:1≤B)
  (hn:Fintype.card I=262144)
  (hinj:Set.InjOn (fun x=>J x 0) (↑T:Set ι))
  (hdeg:∀i,degreeOf 0 (H i)≤A∧degreeOf 1 (H i)≤B)
  (hpair:∀x∈T, ∀y∈T,x≠y →
   (univ.filter fun i=>eval (J x) (H i)=0∧eval (J y) (H i)=0).card≤136864)
  (hhit:∀x∈T,178180≤(univ.filter fun i=>eval (J x) (H i)=0).card):
  400*T.card≤7442*A*B:=by
 apply BiHits.bound T J H hA hB hn hinj hdeg hpair hhit
 intro F G a b c d U K
 exact biBezout_prime (F:=F) (G:=G) (a:=a) (b:=b) (c:=c) (d:=d) (T:=U) (J:=K)

end
end Aster71
section
/- A differential equation linear in three successive jets. -/
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace Koala29.LinearJet
open Finset MvPolynomial
open scoped Classical Polynomial
variable{k E I ι:Type} [Field k][Field E][Algebra k E]
variable{n:ℕ}
local notation "Bi" => MvPolynomial (Fin 2)
local notation "atSeed" => MvPolynomial.eval

def unpack(k:Type)[Field k](n:ℕ):(Fin n→k) →ₗ[k] Polynomial k:=
 (Polynomial.degreeLT k n).subtype.comp (Polynomial.degreeLTEquiv k n).symm.toLinearMap

theorem unpack_inj:Function.Injective (unpack k n):=by
 intro x y h
 apply(Polynomial.degreeLTEquiv k n).symm.injective
 exact Subtype.ext h

theorem unpack_mem(y:Fin n→k):unpack k n y∈Polynomial.degreeLT k n:=
 ((Polynomial.degreeLTEquiv k n).symm y).property

theorem unpack_eq{f:Polynomial k}(hf:f∈Polynomial.degreeLT k n):
  unpack k n (Polynomial.degreeLTEquiv k n ⟨f,hf⟩)=f:=by
 simp[unpack]

theorem coord_sum(T:Polynomial k →ₗ[k] E)(x:Fin n→k):
  ∑v,T (unpack k n (Pi.single v 1))*algebraMap k E (x v)=T (unpack k n x):=by
 have hv:(∑v,x v•(Pi.single v 1:Fin n→k))=x:=by
  ext i
  simp[Finset.sum_apply,Pi.single_apply,apply_ite,mul_ite]
 calc
  _=T (unpack k n (∑v,x v•(Pi.single v 1:Fin n→k))):=by
   rw[map_sum,map_sum]
   exact Finset.sum_congr rfl fun v hv=>by
    rw[map_smul,map_smul,Algebra.smul_def,mul_comm]
  _=T (unpack k n x):=by rw[hv]

def op(j:Polynomial k →ₐ[k] E)(a b c:E):Polynomial k →ₗ[k] E:=
 a•j.toLinearMap+b•(j.toLinearMap.comp Polynomial.derivative) +
  c•(j.toLinearMap.comp (Polynomial.hasseDeriv 2))

theorem op_apply(j:Polynomial k →ₐ[k] E)(a b c:E)(f:Polynomial k):
  op j a b c f =
   a*j f+b*j (Polynomial.derivative f)+c*j (Polynomial.hasseDeriv 2 f):=
 rfl

def mult(P Q R:Bi E)(j:Polynomial k →ₐ[k] E)(f:Polynomial k):=
 P*C (j f)+Q*C (j (Polynomial.derivative f))+R*C (j (Polynomial.hasseDeriv 2 f))

theorem mult_deg(P Q R:Bi E)(j:Polynomial k →ₐ[k] E)(f:Polynomial k)
  {i:Fin 2}{m:ℕ}(p:P.degreeOf i≤ m)(q:Q.degreeOf i≤ m)(r:R.degreeOf i≤ m):
  (mult P Q R j f).degreeOf i≤ m:=
 (degreeOf_add_le _ _ _).trans (max_le
  ((degreeOf_add_le _ _ _).trans (max_le
   ((degreeOf_mul_C_le _ _ _).trans p) ((degreeOf_mul_C_le _ _ _).trans q)))
  ((degreeOf_mul_C_le _ _ _).trans r))

theorem sampled[Infinite k](s:Finset ι)(u:ι→Fin 2→k)
  (j:Polynomial k →ₐ[k] E)(P Q R S:Bi E)
  (c r:Bool→k)(f:ι→ Polynomial k)(d:Fin 2→ℕ)
  (hp:∀i,degreeOf i P≤d i)(hq:∀i,degreeOf i Q≤d i)
  (hr:∀i,degreeOf i R≤d i)(hs:∀i,degreeOf i S≤d i)
  (hz:∀z∈s,f z∈Polynomial.degreeLT k n)
  (law:ι→ Polynomial k →ₗ[k] E)
  (he:∀z∈s,law z= op j (atSeed (algebraMap k E ∘ u z) P)
    (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R))
  (hl:∀z∈s,law z (f z)= -atSeed (algebraMap k E ∘ u z) S)
  (hits:∀z∈s, ∀i,(f z).eval (c i)=r i)
  (uniq:∀z∈s, ∀p∈Polynomial.degreeLT k n,law z p=0 →
   (∀i,p.eval (c i)=0)→p=0):
  ∃D:Bi k, ∃A:Fin n→Bi k,
   (∀i,D.degreeOf i≤n*d i) ∧
   (∀v i,(A v).degreeOf i≤n*d i) ∧
   (∀z∈s,atSeed (u z) D≠0) ∧
   ∀z∈s, ∀t:k, ∑v:Fin n,atSeed (u z) (A v)*t^v.val =
    (f z).eval t*atSeed (u z) D:=by
 let x (z:ι):Fin n→k:=
  if h:f z∈Polynomial.degreeLT k n then Polynomial.degreeLTEquiv k n ⟨f z,h⟩ else 0
 have hx (z) (h:z∈s):unpack k n (x z)=f z:=by
  simp only[x,dif_pos (hz z h),unpack_eq]
 let M (v:Fin n):Option Bool→Bi E
  | none=>mult P Q R j (unpack k n (Pi.single v 1))
  | some i=>C (algebraMap k E ((c i)^v.val))
 let rhs:Option Bool→Bi E
  | none=> -S
  | some i=>C (algebraMap k E (r i))
 have hM (v w i):degreeOf i (M v w)≤d i:=by
  cases w with
  | none=>exact mult_deg _ _ _ _ _ (hp i) (hq i) (hr i)
  | some t=>simp only[M,degreeOf_C,Nat.zero_le]
 have hrhs (w i):degreeOf i (rhs w)≤d i:=by
  cases w<;>simp[rhs,hs i]
 have equations (z) (hw:z∈s) (y:Fin n→k):
   (∀w:Option Bool, ∑v,atSeed (algebraMap k E ∘ u z) (M v w)*algebraMap k E (y v) =
    atSeed (algebraMap k E ∘ u z) (rhs w))↔
   law z (unpack k n y)= -atSeed (algebraMap k E ∘ u z) S ∧
    ∀i,(unpack k n y).eval (c i)=r i:=by
  have hnone:
    ∑v,atSeed (algebraMap k E ∘ u z) (M v none)*algebraMap k E (y v) =
     law z (unpack k n y):=by
   rw[←coord_sum (law z) y]
   apply Finset.sum_congr rfl
   intro v hv
   rw[he z hw]
   simp only[M,mult,map_add,map_mul,eval_C,op_apply]
  have hsome (i):
    ∑v,atSeed (algebraMap k E ∘ u z) (M v (some i))*algebraMap k E (y v) =
     algebraMap k E ((unpack k n y).eval (c i)):=by
   rw[Polynomial.eval_eq_sum_degreeLTEquiv (unpack_mem y),map_sum]
   have hd:Polynomial.degreeLTEquiv k n ⟨unpack k n y,unpack_mem y⟩=y:=
    (Polynomial.degreeLTEquiv k n).apply_symm_apply _
   rw[hd]
   exact Finset.sum_congr rfl fun v hv=>by simp[M,mul_comm]
  constructor
  · intro hall
    refine⟨?_,fun i=> ?_⟩
    · simpa only[hnone,rhs,map_neg] using hall none
    · apply(algebraMap k E).injective
      simpa only[hsome,rhs,eval_C] using hall (some i)
  · rintro ⟨h1,h2⟩ (_ | i)
    · rw[hnone,h1];simp[rhs]
    · rw[hsome,h2];simp[rhs]
 have sol (z) (hw:z∈s):=(equations z hw (x z)).mpr (by
  rw[hx z hw];exact⟨hl z hw,hits z hw⟩)
 obtain⟨D,A,hD,hA,hne,hpoint⟩:=KoalaCramer.over s u M rhs x d hM hrhs sol
  (by
   intro z hw y h
   obtain⟨h1,h2⟩:=(equations z hw y).mp h
   apply unpack_inj
   rw[hx z hw]
   apply sub_eq_zero.mp
   refine uniq z hw _ ((Polynomial.degreeLT k n).sub_mem (unpack_mem _) (hz _ hw)) ?_ ?_
   · rw[map_sub,h1,hl z hw,sub_self]
   · intro i
     rw[Polynomial.eval_sub,h2,hits z hw,sub_self])
 refine⟨D,A,by simpa using hD,by simpa using hA,hne,?_⟩
 intro z hw t
 rw[Polynomial.eval_eq_sum_degreeLTEquiv (hz z hw),Finset.sum_mul]
 exact sum_congr rfl fun v hv=>by
  rw[hpoint z hw v]
  simp only[x,dif_pos (hz z hw)]
  ring

theorem product_cap{a b:ℕ}(hab:a+11*b≤42):max 1 a*max 1 b≤42:=by
 have:b≤3:=by omega
 interval_cases b<;>norm_num<;>omega

variable[Fintype I]

theorem pair_hits(f:ι→ Polynomial k)(grid word:I→k)
  (hg:Function.Injective grid){z w:ι}
  (hd:(f z).natDegree≤136864)(hd':(f w).natDegree≤136864)
  (hn:f z≠f w):
  (univ.filter (fun i=>(f z).eval (grid i)=word i ∧
   (f w).eval (grid i)=word i)).card≤136864:=by
 let S:=univ.filter fun i=>(f z).eval (grid i)=word i∧(f w).eval (grid i)=word i
 have hs:(S.image grid).val⊆(f z-f w).roots:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=mem_image.mp (show x∈S.image grid from hx)
  obtain⟨_,h₀,h₁⟩:=mem_filter.mp hi
  rw[Polynomial.mem_roots (sub_ne_zero.mpr hn),Polynomial.IsRoot.def,
   Polynomial.eval_sub,h₀,h₁,sub_self]
 change S.card≤_
 rw[←card_image_of_injective _ hg]
 exact(Polynomial.card_le_degree_of_subset_roots hs).trans
  ((Polynomial.natDegree_sub_le _ _).trans (max_le hd hd'))

theorem sparse(t:Finset ι)(u:ι→Fin 2→k)
  (f:ι→ Polynomial k)(grid word:I→k)
  (D:Bi k)(A:Fin 136865→Bi k)
  (hinj:Function.Injective grid)(hc:Fintype.card I=262144)
  (hU:Set.InjOn (fun z=>u z 0) (↑t:Set ι))
  (hf:Set.InjOn f (↑t:Set ι))
  (hd:∀z∈t,(f z).natDegree≤136864)
  (hh:∀z∈t,178180≤(univ.filter fun i=>(f z).eval (grid i)=word i).card)
  (a b:ℕ)(hab:a+11*b≤42)
  (hD:∀i,D.degreeOf i≤136865 * ![a,b] i)
  (hA:∀v i,(A v).degreeOf i≤136865 * ![a,b] i)
  (hne:∀z∈t,atSeed (u z) D≠0)
  (hsum:∀z∈t, ∀x:k, ∑v:Fin 136865,atSeed (u z) (A v)*x^v.val =
    (f z).eval x*atSeed (u z) D):
  400*t.card≤7442*136865*136865*42:=by
 let H:=fun i=>(∑v:Fin 136865,A v*C (grid i^v.val))-D*C (word i)
 have hdeg (i:I) (j:Fin 2):degreeOf j (H i)≤136865*max 1 (![a,b] j):=by
  apply le_trans _ (Nat.mul_le_mul_left 136865 (le_max_right 1 _))
  apply(degreeOf_sub_le j _ _).trans
  refine max_le ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
   ((degreeOf_mul_C_le _ _ _).trans (hD _))
  exact fun v _=>(degreeOf_mul_C_le _ _ _).trans (hA v _)

 have he (z) (hz:z∈t) (i:I):
   atSeed (u z) (H i)=0↔(f z).eval (grid i)=word i:=by
  simp only[H,map_sub,map_sum,map_mul,eval_C,hsum z hz,sub_eq_zero]
  rw[mul_comm (atSeed (u z) D),mul_left_inj' (hne z hz)]
 have hbase:=Aster71.biHits t u H (A:=136865*max 1 a) (B:=136865*max 1 b)
  (by have:=le_max_left 1 a;omega) (by have:=le_max_left 1 b;omega)
  hc hU (fun i=>⟨hdeg i 0,hdeg i 1⟩)
  (by
   intro z hz w hw hzw
   have hwz:f z≠f w:=fun h=>hzw (hf hz hw h)
   simpa only[he z hz,he w hw] using pair_hits f grid word hinj (hd z hz) (hd w hw) hwz)
  (fun z hz=>by simpa only[he z hz] using hh z hz)
 refine hbase.trans ?_
 calc
  _=7442*136865*136865*(max 1 a*max 1 b):=by ring
  _≤_:=Nat.mul_le_mul_left _ (product_cap hab)


theorem enough[Infinite k][CharP k 2130706433]
  (grid word:I→k)(hinj:Function.Injective grid)(hc:Fintype.card I=262144)
  (T:Finset ι)(u:ι→Fin 2→k)(f:ι→ Polynomial k)
  (hU:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hf:Set.InjOn f (↑T:Set ι))
  (hd:∀z∈T,(f z).natDegree≤136864)
  (hh:∀z∈T,178180≤(univ.filter fun i=>(f z).eval (grid i)=word i).card)
  (j:Polynomial k →ₐ[k] E)(hj:Function.Injective j)
  (P Q R S:Bi E)(a b:ℕ)(hab:a+11*b≤42)
  (hp:degreeOf 0 P≤a∧degreeOf 1 P≤b)
  (hq:degreeOf 0 Q≤a∧degreeOf 1 Q≤b)
  (hr:degreeOf 0 R≤a∧degreeOf 1 R≤b)
  (hs:degreeOf 0 S≤a∧degreeOf 1 S≤b)
  (hn:∀z∈T,atSeed (algebraMap k E ∘ u z) R≠0)
  (hl:∀z∈T,op j (atSeed (algebraMap k E ∘ u z) P)
    (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)
    (f z)= -atSeed (algebraMap k E ∘ u z) S):
  T.card≤616993000000000:=by
 let law:=fun z=>op j (atSeed (algebraMap k E ∘ u z) P)
  (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)

 let W:=fun z=>Polynomial.degreeLT k 136865⊓LinearMap.ker (law z)
 have hdeg (z) (_:z∈T) (p) (hp:p∈W z):p.natDegree≤136864:=by
  have ha:=Polynomial.mem_degreeLT.mp hp.1
  by_cases h:p=0
  · simp[h]
  exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h).mpr ha)
 have hfin (z) (hz:z∈T):Module.finrank k (W z)≤2:=by
  exact KoalaJetKernel.finrank_le_two j.toRingHom hj (by decide:136864<2130706433)
   (u:=atSeed (algebraMap k E ∘ u z) P) (v:=atSeed (algebraMap k E ∘ u z) Q)
   (Or.inr (Or.inr (hn z hz))) (W z) (hdeg z hz)
   (fun p hp=>LinearMap.mem_ker.mp hp.2)
 let hits:=fun z=>univ.filter fun i=>(f z).eval (grid i)=word i
 obtain⟨i,l,s,sub,cnt,hhl,hu⟩:=Koala29.twoHits grid hinj hc T hits hh W hfin hdeg

 let c:=fun w:Bool=>if w then grid i else grid l
 let r:=fun w:Bool=>if w then word i else word l
 have di (F:Bi E) (h:degreeOf 0 F≤a∧degreeOf 1 F≤b):
   ∀v,degreeOf v F≤ ![a,b] v:=by
  intro v
  fin_cases v
  · exact h.1
  · exact h.2
 obtain⟨D,A,hD,hA,hne,hsum⟩:=sampled (n:=136865) s u j P Q R S c r f ![a,b]
  (di _ hp) (di _ hq) (di _ hr) (di _ hs)
  (fun z hz=>Polynomial.mem_degreeLT.mpr
   (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hd _ (sub hz))))))
  law (fun _ _=>rfl) (fun z hz=>hl z (sub hz))
  (by
   intro z hz w
   cases w
   · exact(mem_filter.mp (hhl z hz).2).2
   · exact(mem_filter.mp (hhl z hz).1).2)
  (fun z hz p hp hv hm=>
   hu z hz p ⟨hp,LinearMap.mem_ker.mpr hv⟩ (hm true) (hm false))
 have hsp:=sparse s u f grid word D A hinj hc
  (fun _ hz _ hw=>hU (sub hz) (sub hw))
  (fun _ hz _ hw=>hf (sub hz) (sub hw))
  (fun _ hz=>hd _ (sub hz)) (fun _ hz=>hh _ (sub hz))
  a b hab hD hA hne hsum
 omega


theorem bound[Infinite k][CharP k 2130706433]
  (grid word:I→k)(hinj:Function.Injective grid)(hc:Fintype.card I=262144)
  (T:Finset ι)(u:ι→Fin 2→k)(f:ι→ Polynomial k)
  (hU:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hFrob:∀z∈T,u z 1=(u z 0)^2130706433)
  (hf:Set.InjOn f (↑T:Set ι))
  (hd:∀z∈T,(f z).natDegree≤136864)
  (hh:∀z∈T,178180≤(univ.filter fun i=>(f z).eval (grid i)=word i).card)
  (j:Polynomial k →ₐ[k] E)(hj:Function.Injective j)
  (F:MvPolynomial (Fin 5) E)
  (hx:∀m∈F.support,m 0+m 1+m 2≤1)
  (hab:degreeOf 3 F+11*degreeOf 4 F≤42)
  (hw:∃m∈F.support,1< m 1+2*m 2)
  (hv:∀z∈T,MvPolynomial.eval
   ![j (f z),j (Polynomial.derivative (f z)),j (Polynomial.hasseDeriv 2 (f z)),
    algebraMap k E (u z 0),algebraMap k E (u z 1)] F=0):
  T.card≤617000000000000:=by
 obtain⟨P,Q,R,S,hp,hq,hr,hs,hn,he⟩:=Koala29.Decode.linearize F hx le_rfl le_rfl hw
 let e:=fun z=>algebraMap k E ∘ u z
 have he₀:Set.InjOn (fun z=>e z 0) (↑T:Set ι):=
  fun _ hz _ hw eq=>hU hz hw ((algebraMap k E).injective eq)

 have he₁ (z) (hz:z∈T):e z 1=(e z 0)^2130706433:=by
  simp only[e,Function.comp_apply,hFrob z hz,map_pow]
 have bad:=Koala29.Decode.seed_zeros T e he₀ he₁ R hn hr.1 hr.2 hab
 let U:=T.filter fun z=>atSeed (e z) R≠0
 have sub:U⊆T:=filter_subset _ _
 have good:=enough grid word hinj hc U u f
  (fun _ hz _ hw=>hU (sub hz) (sub hw))
  (fun _ hz _ hw=>hf (sub hz) (sub hw))
  (fun _ hz=>hd _ (sub hz)) (fun _ hz=>hh _ (sub hz))
  j hj P Q R S _ _ hab hp hq hr hs (fun _ hz=>(mem_filter.mp hz).2) (by
   intro z hz
   have hg: ![algebraMap k E (u z 0),algebraMap k E (u z 1)]=algebraMap k E ∘ u z:=by
    funext i
    fin_cases i<;>rfl
   have hvz:=hv z (sub hz)
   rw[he] at hvz
   let v:= ![algebraMap k E (u z 0),algebraMap k E (u z 1)]
   change op j (atSeed v P) (atSeed v Q) (atSeed v R) (f z)+atSeed v S=0 at hvz
   dsimp only[v] at hvz
   rw[hg] at hvz
   exact eq_neg_of_add_eq_zero_left hvz)
 have heq:(T.filter fun z=>atSeed (e z) R=0).card+U.card=T.card:=
  card_filter_add_card_filter_not (s:=T) (fun z=>atSeed (e z) R=0)
 omega


end Koala29.LinearJet
end
end
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasQuillFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable{M N:Raw}{i:ℕ}{x:Fin 5→BaseField}{y:Polynomial L}
variable{Γ Δ:Finset K}{g:Decoders}{s z:K}{h:ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable{G:Law}{j:Fin 4}
variable{r:I→K}{B₁ V₁:Polynomial K}{J:Decoders}{a:ℕ}
/-- Any nonconstant slope occupies at least one unit of the total degree. -/
theorem slope_degree(H:Law):degreeOf 1 H≤jetDegree H:=
 degreeOf_le_iff.mpr fun e he=>(Nat.le_add_left _ _).trans (Quartz72.jet_index he)

theorem quartic_rest(q:Input r g Γ B₁ V₁ J a s)
  (pk:Agreement g s Γ h)(hh:h≤5526)(hs:Δ⊆Γ)(hn:G≠0)
  (hx₅:jetDegree G≤5)(hz₀:4<jetDegree G→degreeOf 3 G=0)
  (hv:degreeOf 1 G≤1)(ha:degreeOf 2 G≤325)(hb:degreeOf 3 G≤7)
  (hc:Counts g Δ G)(b:ℕ)(hb₀:4≤b)(hd:degreeOf 3 G≤b):
  Δ.card≤392000*(Soft.Twist.p*b+30100)+296000000000:=by
 by_cases hl:degreeOf 1 G=0
 · have hu:=scalar q hs hn ((Quartz72.degree0_jetDegree G).trans hx₅) hl ha hb hc
   exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
    (by norm_num[Soft.Twist.p]) (by gcongr))
 by_cases hg0:degreeOf 3 G=0
 · have hu:=active q pk hh hs ((Quartz72.degree0_jetDegree G).trans hx₅)
    (show degreeOf 1 G=1 by omega) ha hg0 hc
   exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
    (by norm_num[Soft.Twist.p]) (by gcongr))
 have hx:jetDegree G≤4:=le_of_not_gt (fun h=>hg0 (hz₀ h))
 obtain⟨H,⟨W,rfl⟩,hi,hv'⟩:=capture (show degreeOf 1 G=1 by omega)
 have hw:=right_ne_zero_of_mul hn
 have he:jetDegree (H*W)=jetDegree H+jetDegree W:=
  weightedTotalDegree_mul _ H W hi.ne_zero hw
 rw[he] at hx
 rw[degreeOf_mul_eq hi.ne_zero hw] at hv ha hb hd
 let A:=Δ.filter (fun z=>eval (Quartz72.point g z) W=0)
 let U:=Δ.filter (fun z=> ¬ eval (Quartz72.point g z) W=0)
 have hA:A.card≤296000000000:=by
  have h₃:=slope_degree H
  have hE:Quartz72.seedDegree W≤14914945356:=by
   unfold Quartz72.seedDegree Soft.Twist.p
   omega
  have h₀:=q.value_small ((filter_subset ..).trans hs) hw
   ((Quartz72.degree0_jetDegree W).trans (show jetDegree W≤3 by omega))
   (by omega) (by unfold Soft.Twist.p;omega) hE Dp Dp
   (fun _ hz=>(mem_filter.mp hz).2) (Γ:=A)
  omega
 have hc':Counts g U H:=by
  intro z hz
  have hz':=hc z (mem_filter.mp hz).1
  rw[map_mul] at hz'
  exact(mul_eq_zero.mp hz').resolve_right (mem_filter.mp hz).2
 have hT:U.card≤392000*(Soft.Twist.p*b+30100):=by
  have hsub:U⊆Γ:=(filter_subset ..).trans hs
  by_cases hg:degreeOf 3 H=0
  · refine(active q pk hh hsub ((Quartz72.degree0_jetDegree H).trans (by omega))
     hv' (by omega) hg hc').trans ?_
    unfold Soft.Twist.p
    omega
  exact q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg) (by omega) hc'
 have hsum:A.card+U.card=Δ.card:=card_filter_add_card_filter_not _
 omega
end Iris71.Geo.Ruling.Tuned.Quill
end
/- AtlasDivOffset71 -/
section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
namespace DivisorBox
variable{u v α β m:ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{w a₀ b₀:ℕ}
variable{D:ℕ}{t:ℚ}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
variable{V₀:Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable{Δ:Finset K}{z₀:K}
open Slope Flow
open Quartz72 (Law jetDegree Counts)
theorem extract_narrow(hn:F≠0)(hs:Slim F)
  (hy₀:wt (idxF slots) F≤1)
  (hz:∀z∈Δ,aeval (point g w₀ z) F=0):
  ∃G:Law,G≠0∧jetDegree G≤wt (jetF slots) F ∧
   degreeOf 1 G≤wt (idxF slots) F∧degreeOf 2 G≤wt (seedF slots 0) F ∧
   degreeOf 3 G≤wt (seedF slots 1) F∧Counts g Δ G:=by
 obtain⟨H,l⟩:=choose_lift hn
 have hd (i:Fin 5):degreeOf i (includeRaw H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hv:degreeOf 1 F≤wt (idxF slots) F:=by
  apply degreeOf_le_iff.mpr
  intro m hm
  exact(Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
 have hw:degreeOf 2 H=0:=by
  rw[←raw_var]
  apply Nat.eq_zero_of_le_zero
  apply(hd 2).trans
  apply degreeOf_le_iff.mpr
  intro m hm
  have he:m 1+2*m 2≤1:=(Finset.le_sup (f:=idxF slots) hm).trans hy₀
  omega
 obtain⟨G,hG⟩:=physical_pre hw
 have hg:G≠0:=by
  intro hh
  exact l.ne (by rw[←hG,hh,map_zero])
 refine⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
  ?_,?_,?_,?_,?_⟩
 · change Quartz71.jetDegree (offset (moveSeeds w₀) G)≤_
   rw[offset_width,←embed_width,hG]
   exact Finset.sup_mono l.small
 · rw[offset_degree,←embed_degree,hG]
   exact(hd 1).trans hv
 · rw[offset_degree,←embed_degree,hG,seed_wt]
   exact hd 3
 · rw[offset_degree,←embed_degree,hG,seed_wt]
   exact hd 4
 intro z hz'
 change eval (Quartz71.point g z) (offset (moveSeeds w₀) G)=0
 apply coeffIn.injective
 rw[←embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end
end


noncomputable section
namespace Iris71.Geo.DivisorBox
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
def movingFee(F:R):ℚ:=
 444/100*staticFee slots F+635/10000*wt (seedF slots 1) F

theorem movingFee_nonneg(F:R):0≤ movingFee F:=
 add_nonneg (mul_nonneg (by norm_num) (area_pos _ _)) (by positivity)

def fourBill(b:ℕ):=392000*(Soft.Twist.p*b+30100)+296000000000

structure Available(F:R) (pay loss:ℚ):Prop where
 nonneg:0≤pay
 tiny:617000000000000≤loss
 fourth:(fourBill 4:ℚ)≤pay*(2055/1000)+loss
 fifth:(fourBill 5:ℚ)≤pay*(2373/1000)+loss
 sixth:4≤wt (jetF slots) F→1≤wt (idxF slots) F→6≤wt (seedF slots 1) F→(fourBill 6:ℚ)≤pay*(2435/1000)+loss
 seventh:4≤wt (jetF slots) F→1≤wt (idxF slots) F→7≤wt (seedF slots 1) F→(fourBill 7:ℚ)≤pay*(2499/1000)+loss


private theorem point_eq_aux{k T E:Type} [Field k][Field T][Field E]
  (b:Polynomial k →+* T)(c:T →+* E)(x:k)(p:ℕ)(f:Polynomial k):
  ![c (b f),c (b (Polynomial.derivative f)),c (b (Polynomial.hasseDeriv 2 f)),
   c (b (Polynomial.C x)),c (b (Polynomial.C (x^p)))] =
   fun i=>c (![b f,b (Polynomial.derivative f),b (Polynomial.hasseDeriv 2 f),
    b (Polynomial.C x),b (Polynomial.C x)^p] i):=by
 funext i
 fin_cases i
 · rfl
 · rfl
 · rfl
 · rfl
 · change c (b (Polynomial.C (x^p)))=c (b (Polynomial.C x)^p)
   rw[map_pow,map_pow]


set_option maxRecDepth 120000 in

open K1_14 (L liftPoly) in
theorem second_order_bound{g J:Decoders}{w:K}{Γ Δ:Finset K}{r:I→K}
  {B V:Polynomial K}{a:ℕ}{F:R}
  (u:Quartz72.Input r g Γ B V J a w)(hs:Δ⊆Γ)
  (ht:Slim F)(hy:1<wt (idxF slots) F)
  (hz:∀z∈Δ,aeval (point g w z) F=0):
  Δ.card≤617000000000000:=by
 have hxy:=ht.second hy
 have bounded:degreeOf 3 F+11*degreeOf 4 F≤42:=by
  have h₂:=hxy.2
  rw[seed_wt,seed_wt] at h₂
  exact h₂
 have support:∀m∈F.support,m 0+m 1+m 2≤1:=
  fun m hm=>(Finset.le_sup (f:=jetF slots) hm).trans hxy.1
 have witness:∃m∈F.support,1< m 1+2*m 2:=by
  by_contra! h
  exact hy.not_ge (Finset.sup_le (f:=idxF slots) h)
 let grid:I→ L:=fun i=>algebraMap K L (P1.node i)
 let word:I→ L:=fun i=>algebraMap K L (r i)
 let f:=fun z=>liftPoly (g z)
 let seed:K→Fin 2→ L:=fun z=>
  ![algebraMap K L (z-w),(algebraMap K L (z-w))^p7000]
 have hseed:Set.InjOn (fun z=>seed z 0) (↑Δ:Set K):=by
  intro z hz y hy he
  exact sub_left_inj.mp ((algebraMap K L).injective he)

 have hinj:Set.InjOn f (↑Δ:Set K):=fun z hz y hy he=>
  u.inj (hs hz) (hs hy)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective he)
 have deg (z) (hz:z∈Δ):(f z).natDegree≤136864:=by
  rw[show f z=liftPoly (g z) from rfl,liftPoly,Polynomial.natDegree_map]
  exact(u.degree71 (hs hz)).trans Dp
 have hits (z) (hz:z∈Δ):
   178180≤(univ.filter (fun i=>(f z).eval (grid i)=word i)).card:=by
  refine le_trans (le_trans Dp (u.hits z (hs hz))) (card_le_card ?_)
  intro i hi
  have hi':=(mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  dsimp only[f,liftPoly,grid,word]
  rw[Polynomial.eval_map_apply,hi']
 let j₀:=algebraMap (Polynomial L) BaseField
 let j₁:=algebraMap BaseField Ω
 let v:=(j₁.comp j₀).comp Polynomial.C
 letI:Algebra L Ω:=v.toAlgebra
 let j:Polynomial L →ₐ[L] Ω:={ j₁.comp j₀ with commutes':=fun x=>rfl }
 have ij:Function.Injective j:=
  j₁.injective.comp (IsFractionRing.injective (Polynomial L) BaseField)

 letI:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 refine Koala29.LinearJet.bound grid word
  ((algebraMap K L).injective.comp P1.node.injective)
  (Fintype.card_fin _) Δ seed f hseed (fun _ _=>rfl) hinj deg hits j ij F
  support bounded witness ?_
 intro z h
 have h₀:=hz z h
 rw[MvPolynomial.aeval_eq_eval] at h₀
 have he: ![j (f z),j (Polynomial.derivative (f z)),j (Polynomial.hasseDeriv 2 (f z)),
    algebraMap L Ω (seed z 0),algebraMap L Ω (seed z 1)]=point g w z:=by
  exact point_eq_aux j₀ j₁ (algebraMap K L (z-w)) p7000 (f z)
 rw[he]
 exact h₀


theorem Available.bound{g J:Decoders}{w:K}{Γ Δ:Finset K}{r:I→K}
  {B V:Polynomial K}{a:ℕ}{F:R}{pay loss:ℚ}(h:Available F pay loss)
  (u:Quartz72.Input r g Γ B V J a w)(hs:Δ⊆Γ)(hn:F≠0)
  (ht:Slim F)(hz:∀z∈Δ,aeval (point g w z) F=0):
  (Δ.card:ℚ)≤pay*movingFee F+loss:=by
 have small:Δ.card≤617000000000000→(Δ.card:ℚ)≤pay*movingFee F+loss:=by
  intro h₁
  have h₂:(Δ.card:ℚ)≤617000000000000:=by exact_mod_cast h₁
  exact h₂.trans (h.tiny.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg (movingFee_nonneg F))))
 by_cases hy₀:wt (idxF slots) F≤1
 case neg=>
  exact small (second_order_bound u hs ht (lt_of_not_ge hy₀) hz)
 obtain⟨q,hq,hx,hy,ha,hb,hc⟩:=extract_narrow hn ht hy₀ hz
 have hu:=ha.trans ht.a
 have hv:=hb.trans ht.b
 by_cases h₀:wt (idxF slots) F=0
 · have hE:Quartz72.seedDegree q≤72500000000:=by unfold Quartz72.seedDegree Soft.Twist.p;omega
   have h₁:=u.value_small hs hq ((Quartz72.degree0_jetDegree q).trans (hx.trans ht.x))
    (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt Dp) hE
    Dp Dp hc
   apply small
   omega
 by_cases h3:wt (jetF slots) F≤3
 · apply small
   refine(u.general_cubic hs (E:=63921230000) Dp hq
    (hu.trans_lt Dp) (hx.trans h3) (hy.trans hy₀) ?_ hc).trans Dp
   unfold Quartz72.seedDegree Soft.Twist.p
   omega
 obtain⟨hx',hb',ha',hz'⟩:=(ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
 have hx₁:(4:ℚ)≤wt (jetF slots) F:=by exact_mod_cast (show 4≤wt (jetF slots) F by omega)
 have hx₂:(1:ℚ)≤wt (idxF slots) F:=by exact_mod_cast (show 1≤wt (idxF slots) F by omega)
 have pk:Ruling.Tuned.Agreement g w Γ (B.natDegree-a):=
  ⟨r,B,V,J,a,u.toChord,u.hits,by have:=u.lower;omega⟩
 have t:=Ruling.Tuned.Quill.quartic_rest u pk (by have:=u.upper;omega) hs hq (hx.trans hx')
  (fun h=>Nat.eq_zero_of_le_zero (hb.trans (hz' (h.trans_le hx)).le))
  (hy.trans hy₀) (ha.trans ha') (hb.trans hb') hc
 have payAt (b:ℕ) (s:ℚ) (hl:4≤b) (hd:degreeOf 3 q≤b)
   (hp:(fourBill b:ℚ)≤pay*s+loss)(hf:s≤ movingFee F):
   (Δ.card:ℚ)≤pay*movingFee F+loss:=by
  have ht:Δ.card≤fourBill b:=t b hl hd
  exact(Nat.cast_le.mpr ht).trans (hp.trans
   (add_le_add (mul_le_mul_of_nonneg_left hf h.nonneg) le_rfl))
 by_cases h₇:7≤wt (seedF slots 1) F
 · apply payAt 7 _ Dp (by omega) (h.seventh (by omega) (by omega) h₇)
   have hi:(7:ℚ)≤wt (seedF slots 1) F:=by exact_mod_cast h₇
   rw[movingFee,staticFee,area_formula]
   linarith only[hx₁,hx₂,hi]
 by_cases h₆:6≤wt (seedF slots 1) F
 · apply payAt 6 _ Dp (by omega) (h.sixth (by omega) (by omega) h₆)
   have hi:(6:ℚ)≤wt (seedF slots 1) F:=by exact_mod_cast h₆
   rw[movingFee,staticFee,area_formula]
   linarith only[hx₁,hx₂,hi]
 by_cases h₅:5≤wt (seedF slots 1) F
 · apply payAt 5 _ Dp (by omega) h.fifth
   have hi:(5:ℚ)≤wt (seedF slots 1) F:=by exact_mod_cast h₅
   rw[movingFee,staticFee,area_formula]
   linarith only[hx₁,hx₂,hi]
 apply payAt 4 _ Dp (by omega) h.fourth
 rw[movingFee,staticFee,area_formula]
 linarith only[hx₁,hx₂,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
end Iris71.Geo.DivisorBox
end
end
