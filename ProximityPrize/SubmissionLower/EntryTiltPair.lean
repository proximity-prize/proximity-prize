import ProximityPrize.SubmissionLower.EntryTiltShared
import ProximityPrize.SubmissionLower.EntryZipShared
import ProximityPrize.SubmissionLower.EntryDualCut
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000
def unlev(mode:ℕ)(h k c z d q:ℚ)(γ p:ℕ)(κ σ:ℚ):Prop:=
 if mode=0 then Valid h (k+c/p) 0 z d 144500 292 0 κ σ
 else ∃B:ℚ,
  (if mode=1 then Valid h (k+p*c) 0 z d 144500 292 0 κ B
   else SharedValid h (k+p*c) z d q γ 144500 292 κ B) ∧
  B+((gross h z (k+c) 144500-gross h z (k+p*c) 144500)/c -
   ↑(p-1:ℕ)*premium h z (k+p*c) 144500)≤σ

end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
variable{S:Finset K}{B:Box Coord}{κ ε τ:ℚ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def tiltFee:ℚ:=6160000000

structure TiltTarget(b u:ℕ) (κ:ℚ):Prop where
 cheap:(occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum
 hu:3≤u
 htop:u≤102
 hb:b≤292
 cap:ThincostM b u 5920 b u≤κ
 pos:0<ThincostH b u 5920

theorem TiltTarget.gauge(h:TiltTarget b u κ):
  ∃B:Box Coord,∃l,ThinGauge B b u l 5920:=by
 exact Thingauge (l:=1) (j:=5920) h.hu h.hb (by norm_num[ThinvRate]) le_rfl
  (by decide) (by decide) (by norm_num)

structure TiltWindow(b u n:ℕ) (κ ε:ℚ):Prop extends TiltTarget b u κ where
 hε:0<ε
 margin:194000*ThincostM b u 5920 144503 63003*(63003/123)*
  min (density tiltFee n+κ/2) (2*density tiltFee n+κ/6)≤ε^2*tiltFee

theorem TiltWindow.fit(h:TiltWindow b u n κ ε)(hg:ThinGauge B b u l 5920):
  ThinMargin B b u l 144500 63000 n tiltFee κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨h.hε,63003/123,by norm_num,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have H:=hg.hor
   push_cast
   linarith
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   norm_num[ThinvRate]
 rw[hg.mixed_eq]
 exact h.margin

theorem Leading.tilt_tested(a:Leading ρ f E F H c)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)
  (hq:TiltTarget H.totalDegree (Raw.index H) κ)
  (hg:ThinGauge B H.totalDegree (Raw.index H) l 5920)
  (hS:S⊆hits f jets H)(hS₀:S.Nonempty):
  ∃e,ThinTested B (toE H) H.totalDegree (Raw.index H) l S jets e tiltFee κ:=by
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have ha:=a.strip_access g fit hc
 have hh:∀x∈S,eval (jets x) (toE H)=0:=fun x hx=>h.vanishes x (hS hx)
 have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ _) h.toTypeCap hd (h.coprime (by simp))
  (by decide) hq.cheap
 choose e he using fun x=>Exact.of_ne (jets x) h.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hh x hx)
 have hw:0 < ∑x∈S,e x:=sum_pos hv hS₀
 have ho:∀x∈S,toE H∈thick (jets x) (e x):=fun x _=>(he x).contact
 have hu:=hq.htop
 refine⟨e,h.toTypeCap.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num[tiltFee],
  ?_,fun x _=>he x,hv,(hg.mixed_eq _ _).le.trans hq.cap⟩
 unfold tiltFee
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset h.inside
 have ht:ThinClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=a.dual_empty g
 have hi:=a.active
 have hb:=a.degree
 have hR:=a.box
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 296 123:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.thin_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hg.enlarged (ht hg) hmodel.law hi hb (by omega) h.prime hR le_rfl
    ⟨V,hV,hdeg.trans (by decide),hfw,hsf,hv⟩).sub hS
 · exact(hj.thin_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS



theorem pure_budget{B:Box Coord}{H:MvPolynomial Coord E}
  {e:K→ℕ}(h:ThinTested B H b u l T jets e tiltFee κ)(hS:S⊆T):
  density tiltFee S.card*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
 have hle: ∑x∈S,((e x:ℚ)-1)*e x≤(tiltFee/720)*κ:=by
  refine le_trans ?_ h.singular
  rw[Nat.cast_sum]
  exact le_trans (sum_le_sum fun x hx=>by
   rw[Nat.cast_mul,Nat.cast_sub (h.positive x (hS hx)),Nat.cast_one])
   (sum_le_sum_of_subset_of_nonneg hS fun x _ _=>by positivity)
 have hf:0<tiltFee:=by norm_num[tiltFee]
 refine le_trans (mul_le_mul_of_nonneg_left hle (by unfold density;positivity)) ?_
 unfold density
 apply le_of_eq
 field_simp

end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{J:Type}{S:Finset J}{e:J→ℕ}
  {mode γ p:ℕ}{h k c z d q κ σ x y:ℚ}
  {h₁ k₁ c₁ z₁ d₁ κ₁ σ₁ h₂ k₂ c₂ z₂ d₂ κ₂ σ₂:ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
def TiltValue(mode:ℕ)(h k c z d q:ℚ)(γ p:ℕ)(κ σ:ℚ):Prop:=
 ∀{J:Type} (S:Finset J) (e:J→ℕ),S.Nonempty →
  (∀x∈S,1≤e x∧e x≤292) →
  d*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ →
  (if mode=0 then meanBill h (k+c/p) 0 z d 144500 S e
   else if mode=1 then tiltBill h k c z d p 144500 S e
   else tiltSharedBill h k c z d q γ p 144500 S e)<σ

theorem unlev.toValue(hu:unlev mode h k c z d q γ p κ σ)
  (hh:0<h)(hk:0<k)(hc:0<c)(hd:0<d)(hq:0≤q)(hp:1≤p):
  TiltValue mode h k c z d q γ p κ σ:=by
 intro J S e hS he hκ
 unfold unlev at hu
 by_cases h₀:mode=0
 · rw[if_pos h₀] at hu ⊢
   simpa only[zero_add] using hu S e hS he hκ
 rw[if_neg h₀] at hu ⊢
 obtain⟨B,hB,hs⟩:=hu
 by_cases h₁:mode=1
 · rw[if_pos h₁] at hB ⊢
   have ht:=tiltBill_le (z:=z) (N:=144500) (e:=e) hh hk hc hd hp hS
   have hr:=hB S e hS he hκ
   linarith only[ht,hr,hs]
 rw[if_neg h₁] at hB ⊢
 have ht:=tiltSharedBill_le (z:=z) (N:=144500) (e:=e) (γ:=γ) hh hk hc hd hq hp hS
 have hr:=hB S e hS he hκ
 linarith only[ht,hr,hs]

private def tiltWeight(mode p i j:ℕ):ℚ:=
 if mode=0 then (i:ℚ)/p else ↑(min j (p*i))

private def tiltDebit(mode γ i j:ℕ)(q:ℚ):ℚ:=
 if mode=0∨mode=1 then 0 else q*↑(j-i*(γ+1):ℕ)

private def tiltSum(mode:ℕ)(h k c z d q:ℚ)(γ p:ℕ)(S:Finset J)(e:J→ℕ):=
 ∑i∈range 144500, ∑j∈range 144500,scaled h
  (z-i*k-tiltWeight mode p i (i+j+1)*c-tiltDebit mode γ i (i+j+1) q-d*meanDebt S e i (i+j+1))

private theorem tiltSum_eq(mode:ℕ)(h k c z d q:ℚ)(γ p:ℕ)(S:Finset J)(e:J→ℕ):
  tiltSum mode h k c z d q γ p S e =
   (if mode=0 then meanBill h (k+c/p) 0 z d 144500 S e
    else if mode=1 then tiltBill h k c z d p 144500 S e
    else tiltSharedBill h k c z d q γ p 144500 S e):=by
 by_cases h₀:mode=0
 · rw[if_pos h₀]
   unfold tiltSum meanBill
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
   simp only[tiltWeight,tiltDebit,meanCell,h₀,if_true,true_or,mul_zero,sub_zero]
   congr 1
   ring
 rw[if_neg h₀]
 by_cases h₁:mode=1
 · simp only[tiltSum,tiltWeight,tiltDebit,h₀,h₁,if_true,if_false,false_or,Nat.one_ne_zero,or_true,tiltBill,tiltCell,sub_zero]
 simp only[tiltSum,tiltWeight,tiltDebit,h₀,h₁,if_false,false_or,tiltSharedBill,tiltSharedCell,sharedMeanBill,sharedMeanCell,sharedCenter]

private theorem tilt_budget{r a:ℚ}(hd:0<d)(ha:0<d₁)
  (hs:κ/d≤κ₁/d₁)(hr:0≤r)(he:d*a≤r*κ):
  d₁*a≤r*κ₁:=by
 have hs':=(div_le_div_iff₀ hd ha).mp hs
 apply le_of_mul_le_mul_left _ hd
 linarith only[mul_le_mul_of_nonneg_left he ha.le,mul_le_mul_of_nonneg_left hs' hr]

theorem TiltValue.blend(h₁':TiltValue mode h₁ k₁ c₁ z₁ d₁ q γ p κ₁ σ₁)
  (h₂':TiltValue mode h₂ k₂ c₂ z₂ d₂ q γ p κ₂ σ₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=x*h₁+y*h₂)(ek:x*k₁+y*k₂≤k)
  (ec:x*c₁+y*c₂≤c)(ez:z≤x*z₁+y*z₂)
  (eσ:x*σ₁+y*σ₂≤σ)
  (hd:0<d)(hd₁:0<d₁)(hd₂:0<d₂)
  (ed:x*d₁+y*d₂≤d)(hκ₁:κ/d≤κ₁/d₁)(hκ₂:κ/d≤κ₂/d₂):
  TiltValue mode h k c z d q γ p κ σ:=by
 intro J T w hT hw hc
 have h₁v:=h₁' T w hT hw (tilt_budget hd hd₁ hκ₁ (by positivity) hc)
 have h₂v:=h₂' T w hT hw (tilt_budget hd hd₂ hκ₂ (by positivity) hc)
 rw[←tiltSum_eq] at h₁v h₂v ⊢
 refine lt_of_le_of_lt (b:=x*tiltSum mode h₁ k₁ c₁ z₁ d₁ q γ p T w +
   y*tiltSum mode h₂ k₂ c₂ z₂ d₂ q γ p T w) ?_ ?_
 · unfold tiltSum
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun i _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun j _=>le_trans ?_ (scaled_chord hx hy hh ha hb eh rfl)
   unfold scaled
   apply div_le_div_of_nonneg_right _ (by positivity)
   apply cube_mono
   have hn:0≤tiltWeight mode p i (i+j+1):=by
    unfold tiltWeight
    split<;>positivity
   have hr:0≤ meanDebt T w i (i+j+1):=by
    unfold meanDebt debt
    positivity
   have hq:=congrArg (fun a:ℚ=>a*tiltDebit mode γ i (i+j+1) q) hs
   linarith only[hq,ez,mul_le_mul_of_nonneg_left ek (Nat.cast_nonneg (α:=ℚ) i),
    mul_le_mul_of_nonneg_left ec hn,mul_le_mul_of_nonneg_right ed hr]
 apply lt_of_lt_of_le _ eσ
 rcases hx.eq_or_lt with ht|ht
 · rw[←ht] at hs ⊢
   rw[zero_add] at hs
   rw[hs];simpa using h₂v
 exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁v ht) (mul_le_mul_of_nonneg_left h₂v.le hy)

end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
variable{S:Finset K}{B:Box Coord}{κ ε τ:ℚ}
variable{mode γ p:ℕ}{σ:ℚ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
structure TiltLicensed(mode b u r t n m γ p:ℕ) (κ ε σ:ℚ):Prop extends TiltWindow b u (n+m) κ ε where
 cost:TiltValue mode (ThincostH b u 5920) (ThincostM b u 5920 b u)
  (ThincostM b u 5920 r t) (ThincostM b u 5920 144503 63003+ε)
  (density tiltFee n) (density tiltFee m) γ p κ σ

end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Tests
set_option backward.isDefEq.respectTransparency false
open Layers Finset
variable{mode h k c z n m γ p κ σ d f g:ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000
section
private theorem mean_scale_lev{p:ℚ}(hp:0<p)(h k z d:ℚ)(N:ℕ)
  {J:Type}(S:Finset J)(w:J→ℕ):
  meanBill h (p*k) 0 (p*z) (p*d) N S w=p^3*meanBill h k 0 z d N S w:=by
 unfold meanBill
 rw[mul_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[mul_sum]
 refine sum_congr rfl fun j _=> ?_
 unfold meanCell scaled
 rw[show p*z-i*(p*k)-↑(i+j+1:ℕ)*0-p*d*meanDebt S w i (i+j+1)=
  p*(z-i*k-↑(i+j+1:ℕ)*0-d*meanDebt S w i (i+j+1)) by ring,
  cube_smul hp.le]
 ring

private theorem contract_lev{p:ℚ}(hp:0<p){h k z d κ σ:ℚ}{N m:ℕ}
  (h₀:Valid h (p*k) 0 (p*z) (p*d) N m 0 (p*κ) (p^3*σ)):
  Valid h k 0 z d N m 0 κ σ:=by
 intro J S w hS hw hbudget
 have hc:p*d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*(p*κ):=by
  rw[mul_assoc,mul_left_comm (S.card:ℚ) p]
  exact mul_le_mul_of_nonneg_left hbudget hp.le
 have hs:=h₀ S w hS hw hc
 rw[mean_scale_lev hp,zero_add] at hs
 rw[zero_add]
 exact lt_of_mul_lt_mul_left hs (by positivity)

theorem unlev_scaled(hh:0<h)(hk:0<k)(hp:0<p)(hd:0<d)(hf:0<f)
  (hv:portCenteredI 0 h (p*k+c) 0 (p*z) (d*p) f (κ*p) n (σ*p^3)):
  Valid h ((k:ℚ)+(c:ℚ)/p) 0 z ((d:ℚ)/f) n m 0 κ σ:=by
 have hp':(0:ℚ)<p:=Nat.cast_pos.mpr hp
 have hv':Valid h (↑(p*k+c:ℕ)) 0 (↑(p*z:ℕ)) ((↑(d*p:ℕ):ℚ)/f) n m 0 ↑(κ*p:ℕ) ↑(σ*p^3:ℕ):=hv.sound hh (by positivity) (by positivity) hf m
 push_cast at hv'
 apply contract_lev hp'
 rw[mul_add,mul_div_cancel₀ _ hp'.ne', ←mul_div_assoc,mul_comm (p:ℚ) d,
  mul_comm (p:ℚ) κ,mul_comm ((p:ℚ)^3) σ]
 exact hv'

theorem unlev_premium(hh:0<h)(hg:0<g)(z n:ℕ):
  ((premI h z g n-1:ℕ):ℚ)≤premium h z g n:=by
 have he:=(band_div (z*powerI z g n 3-powerI z g n 4)
  (show 0<6*720*g*h^2 by positivity)).1
 rw[premI,Nat.add_sub_cancel]
 refine he.trans ?_
 rw[premium,←powerI_score hg (Or.inl rfl),←powerI_score hg (Or.inr rfl),
  cast_pospart,Nat.cast_mul]
 simp only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have hp:=premium_pos (Nat.cast_pos.mpr hg:(0:ℚ)<g) z h n
 rw[premium,←powerI_score hg (Or.inl rfl),←powerI_score hg (Or.inr rfl)] at hp
 rw[max_eq_right ((le_div_iff₀ (by positivity:(0:ℚ)<6*720*g*h^2)).mp hp |>
  (fun a=>by simpa only[zero_mul] using a))]

def tiltCorrI(h k c z p n:ℕ):=
 let g:=k+p*c
 powerI z (k+c) n 4/(normI h*c)+1 -
  powerI z g n 4/(normI h*c)-(p-1)*(premI h z g n-1)

theorem tiltCorrI.sound(hh:0<h)(hk:0<k)(hc:0<c)(z p n:ℕ):
  (gross h z ((k:ℚ)+c) n-gross h z ((k:ℚ)+p*c) n)/c -
   ↑(p-1:ℕ)*premium h z ((k:ℚ)+p*c) n≤(tiltCorrI h k c z p n:ℚ):=by
 let g:=k+p*c
 have hg:0<g:=by unfold g;omega
 have b:=band_div (powerI z (k+c) n 4) (Nat.mul_pos (normI_pos hh) hc)
 have d:=band_div (powerI z g n 4) (Nat.mul_pos (normI_pos hh) hc)
 have hl:=mul_le_mul_of_nonneg_left (unlev_premium hh hg z n)
  (Nat.cast_nonneg (p-1):(0:ℚ)≤ ↑(p-1:ℕ))
 rw[←Nat.cast_add,←Nat.cast_mul,←Nat.cast_add,sub_div,gross_score (by omega:0<k+c),
  gross_score hg,div_div,div_div,←Nat.cast_mul]
 let x:=powerI z (k+c) n 4/(normI h*c)
 let y:=powerI z g n 4/(normI h*c)
 let v:=(p-1)*(premI h z g n-1)
 have hn:x+1≤tiltCorrI h k c z p n+y+v:=by
  dsimp only[tiltCorrI,x,y,v,g]
  omega
 have hl':(x:ℚ)+1≤(tiltCorrI h k c z p n:ℚ) + ↑y +
   ↑(p-1:ℕ) * ↑(premI h z g n-1:ℕ):=by exact_mod_cast hn
 dsimp only[x,y] at hl'
 linarith only[hl',b.2,d.1,hl]

end
section
def tiltShiftI(h z k f d γ N:ℕ):=
 rawI h (z*f) (k*f+γ*d) 1 (d*f^3) N

private theorem scaled_gross(hf:0<f)(h z k d γ N:ℕ):
  gross h (↑(z*f:ℕ)) (↑(k*f+γ*d:ℕ)) N =
   gross h z ((k:ℚ)+γ*((d:ℚ)/f)) N*(f:ℚ)^4:=by
 have hf':(0:ℚ)<f:=Nat.cast_pos.mpr hf
 have he:powers (↑(z*f:ℕ)) (↑(k*f+γ*d:ℕ)) N 4 =
   powers z ((k:ℚ)+γ*((d:ℚ)/f)) N 4*(f:ℚ)^4:=by
  unfold powers
  rw[sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw[←mul_pow,max_mul_of_nonneg _ _ hf'.le,zero_mul]
  push_cast
  congr 2
  field_simp
 <;>ring
 rw[gross,gross,he]
 ring

theorem tiltShiftI_ok(hh:0<h)(hk:0<k)(hd:0<d)(hf:0<f)(z γ N:ℕ):
  (tiltShiftI h z k f d γ N:ℚ)≤gross h z ((k:ℚ)+γ*((d:ℚ)/f)) N/((d:ℚ)/f):=by
 refine(rawI_ok hh (by positivity:0<k*f+γ*d) (by decide:0<1)
  (by positivity:0<d*f^3) (z*f) N).1.trans_eq ?_
 rw[scaled_gross hf]
 push_cast
 field_simp

def tiltDiscountI(h z k f d γ N n m:ℕ):=
 min (rawI h z k f d N/4) (tiltShiftI h z k f d γ N*m/(n+m))

def tiltSharedI(h g z n m γ κ σ:ℕ):=
 let d:=720*n
 let a:=rawI h z g 6160000000 d 144500
 let b:=σ+tiltDiscountI h z g 6160000000 d γ 144500 n m
 a+2≤b∧premI h z g 144500^2≤2*a*portPay 0 a κ d 6160000000 b

instance:Decidable (tiltSharedI h g z n m γ κ σ):=by
 unfold tiltSharedI;dsimp only;infer_instance

theorem tiltDensity(f n:ℕ):((720*n:ℕ):ℚ)/f=density (f:ℚ) n:=by
 simp only[density,Nat.cast_mul,Nat.cast_ofNat]
 ring

private theorem ratio_mul(hn:0<n)(hf:0<f){x:ℚ}{a:ℕ}
  (hx:(a:ℚ)≤x/density f n)(m:ℕ):
  ((a*m/(n+m):ℕ):ℚ)≤density f m*x/(density f n*(density f n+density f m)):=by
 have he:=(band_div (a*m) (by omega:0<n+m)).1
 rw[Nat.cast_mul,Nat.cast_add] at he
 refine he.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m))
  (show(0:ℚ)≤n+m by positivity)).trans_eq ?_)
 unfold density
 field_simp
<;>ring

private theorem finite_premium{a t:ℕ}{x:ℚ}(hh:0<h)(hg:0<g)
  (hp:premI h z g n^2≤2*a*t)(ha:(a:ℚ)≤x):
  premium h z g n^2≤2*x*t:=by
 have hu:(premI h z g n:ℚ)^2≤2*(a:ℚ)*t:=by exact_mod_cast hp
 have hx:=premium_pos (Nat.cast_pos.mpr hg:(0:ℚ)<g) z h n
 exact(pow_le_pow_left₀ hx (premI_ok hh hg z n) 2).trans (hu.trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) (Nat.cast_nonneg _)))

theorem tiltSharedI.sound(hv:tiltSharedI h g z n m γ κ σ)
  (hh:0<h)(hg:0<g)(hn:0<n):
  SharedValid h g z (density 6160000000 n) (density 6160000000 m) γ 144500 292 κ σ:=by
 let f:=6160000000
 let d:=720*n
 let a:=rawI h z g f d 144500
 let r:=tiltShiftI h z g f d γ 144500
 let Δ:=tiltDiscountI h z g f d γ 144500 n m
 let t:=portPay 0 a κ d f (σ+Δ)
 have hf:0<f:=by decide
 have hd:0<d:=by unfold d;positivity
 have hb:Step a (gross h z g 144500/((d:ℚ)/f)):=rawI_ok hh hg hf hd _ _
 have hb':(a:ℚ)≤gross h z g 144500/density f n:=by
  rw[←tiltDensity]
  exact hb.1
 have hq:(r:ℚ)≤gross h z ((g:ℚ)+γ*density f n) 144500/density f n:=by
  rw[←tiltDensity]
  exact tiltShiftI_ok hh hg hd hf z γ 144500
 obtain⟨ha,hp⟩:a+2≤σ+Δ∧premI h z g 144500^2≤2*a*t:=hv
 have hΔ:(Δ:ℚ)≤(gross h z g 144500/density f n)/4:=
  (Nat.cast_le.mpr (show Δ≤a/4 from min_le_left ..)).trans
   ((band_div a (by decide:0<4)).1.trans (div_le_div_of_nonneg_right hb' (by positivity)))
 have hdisc:=(Nat.cast_le.mpr (show Δ≤r*m/(n+m) from min_le_right ..):
  (Δ:ℚ)≤ ↑(r*m/(n+m):ℕ)).trans (ratio_mul hn hf hq m)
 have hd':0<density f n:=by unfold density;positivity
 have hq':0≤density f m:=by unfold density;positivity
 have hpay:=portPay_ok hd hf (show 0+a+2≤σ+Δ by omega) hb κ
 simp only[d,tiltDensity,Nat.cast_add,Nat.cast_zero,zero_add] at hpay
 change SharedValid h g z (density (f:ℚ) n) (density (f:ℚ) m) γ 144500 292 κ σ
 refine shared_valid (by positivity) (by positivity) hd' hq' (Nat.cast_nonneg t)
  hΔ hdisc (fun _=>finite_premium hh hg hp hb') ?_
 rw[sub_add_eq_add_sub,sub_lt_iff_lt_add]
 exact hpay

end
section
def unlevI(mode h k c z n m γ p κ σ:ℕ):=
 0<h∧0<k∧0<c∧0<n∧0<p ∧
 (if mode=0 then portCenteredI 0 h (p*k+c) 0 (p*z) (720*n*p) 6160000000 (κ*p) 144500 (σ*p^3)
  else
   let r:=tiltCorrI h k c z p 144500
   r≤σ ∧
   (if mode=1 then portCenteredI 0 h (k+p*c) 0 z (720*n) 6160000000 κ 144500 (σ-r)
   else tiltSharedI h (k+p*c) z n m γ κ (σ-r)))

instance:Decidable (unlevI mode h k c z n m γ p κ σ):=by
 unfold unlevI;dsimp only;infer_instance

theorem unlevI.sound(hv:unlevI mode h k c z n m γ p κ σ):
  unlev mode h k c z (density 6160000000 n) (density 6160000000 m) γ p κ σ:=by
 obtain⟨hh,hk,hc,hn,hp,hv⟩:=hv
 have hd:0<720*n:=by positivity
 have hf:0<(6160000000:ℕ):=by decide
 have hf':((720*n:ℕ):ℚ)/↑(6160000000:ℕ)=density 6160000000 n:=by
  norm_cast
  exact tiltDensity 6160000000 n
 unfold unlev
 by_cases h₀:mode=0
 · rw[if_pos h₀] at hv ⊢
   rw[←hf']
   exact unlev_scaled hh hk hp hd hf hv
 rw[if_neg h₀] at hv ⊢
 let r:=tiltCorrI h k c z p 144500
 obtain⟨hr,hu⟩:=hv
 refine⟨↑(σ-r:ℕ),?_,?_⟩
 · rw[←Nat.cast_mul,←Nat.cast_add]
   by_cases h₁:mode=1
   · rw[if_pos h₁] at hu ⊢
     rw[←hf']
     exact hu.sound hh (by omega) hd hf 292
   rw[if_neg h₁] at hu ⊢
   exact hu.sound hh (by omega) hn
 refine(add_le_add le_rfl (tiltCorrI.sound hh hk hc z p 144500)).trans ?_
 rw[←Nat.cast_add,Nat.sub_add_cancel hr]

end
end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
section
open Aster71.Layers Aster71.Tests Aster71.Census
variable{mode lo hi b u r t n m γ p κ ε σ:ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000
def tiltStopI(mode b u r t n m γ p κ ε σ:ℕ):=
 let k:=Thinmv b u 5920 b u
 let c:=Thinmv b u 5920 r t
 let y:=Thinmv b u 5920 144503 63003
 k≤κ ∧
 194000*y*63003*min (6*(720*(n+m))+3*κ*6160000000) (12*(720*(n+m))+κ*6160000000) ≤
  ε^2*6160000000*(123*6*6160000000) ∧
 unlevI mode (Thinhv b u 5920) k c (y+ε) n m γ p κ σ

instance:Decidable (tiltStopI mode b u r t n m γ p κ ε σ):=by
 unfold tiltStopI;dsimp only;infer_instance

def tiltWindowI(mode lo hi u r t n m γ p κ ε σ:ℕ):=
 3≤u∧u≤102∧hi≤292∧0<ε∧coupledLight lo u 0 0 0 ∧
 tiltStopI mode lo u r t n m γ p κ ε σ∧tiltStopI mode hi u r t n m γ p κ ε σ

instance:Decidable (tiltWindowI mode lo hi u r t n m γ p κ ε σ):=by
 unfold tiltWindowI;infer_instance

theorem tiltStopI.sound(hv:tiltStopI mode b u r t n m γ p κ ε σ)
  (hu:3≤u)(hu':u≤102)(hb:b≤292)(he:0<ε)
  (hc:coupledLight lo u 0 0 0)(hl:lo≤b):
  TiltLicensed mode b u r t n m γ p κ ε σ:=by
 obtain⟨hk,hm,hw⟩:=hv
 have hs:33*ThinvRate u≤5920:=by norm_num[ThinvRate]
 obtain⟨hh,hk',hc',hn,hp,_⟩:=id hw
 have hH:=Thinhv_eq hs b
 have hK:=Thinmv_eq hs b b u
 have hC:=Thinmv_eq hs b r t
 have hY:=Thinmv_eq hs b 144503 63003
 norm_num only[Nat.cast_ofNat] at hH hK hC hY
 have h₀:0<ThincostH b u 5920:=hH ▸ Nat.cast_pos.mpr hh
 refine⟨⟨⟨hc.sound hl,hu,hu',hb,?_,h₀⟩,Nat.cast_pos.mpr he,?_⟩,?_⟩
 · rw[←hK]
   exact Nat.cast_le.mpr hk
 · rw[←hY]
   simpa only[tiltFee,Nat.cast_ofNat] using
    thinMargin (by decide:0<(6160000000:ℕ)) (by decide:0<(123:ℕ)) hm
 rw[←hH,←hK,←hC,←hY,←Nat.cast_add]
 exact hw.sound.toValue (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hk')
  (Nat.cast_pos.mpr hc') (by unfold density;positivity) (by unfold density;positivity) hp

theorem tiltWindowI.sound(hv:tiltWindowI mode lo hi u r t n m γ p κ ε σ)
  (hl:lo≤b)(hr:b≤hi):
  TiltLicensed mode b u r t n m γ p κ ε σ:=by
 obtain⟨hu,hu',hb,he,hc,h₁,h₂⟩:=hv
 have a:=h₁.sound hu hu' ((hl.trans hr).trans hb) he hc le_rfl
 have d:=h₂.sound hu hu' hb he hc (hl.trans hr)
 obtain⟨x,y,_,_,hx,hy,hs,hm,_⟩:=coupled_bracket (s₁:=5920) (s₂:=5920) hl hr hb
 have h₀:=ThincostH_blend hs hm (blend_const hs 5920) u
 have hk:=Thinself_blend hs hm (blend_const hs 5920) u
 have hz:=ThincostM_blend hs hm (blend_const hs 5920) u 144503 63003
 have hpos:=blend_pos a.pos d.pos hx hy hs h₀
 have hn:0<n:=h₁.2.2.2.2.2.1
 have hd:0<density tiltFee n:=by unfold density tiltFee;positivity
 refine⟨⟨⟨hc.sound hl,hu,hu',hr.trans hb,
  blend_le a.cap d.cap hx hy hk (blend_const hs _),hpos⟩,a.hε,?_⟩,?_⟩
 · refine blend_le a.margin d.margin hx hy ?_ (blend_const hs _)
   rw[hz]
   ring
 refine TiltValue.blend a.cost d.cost hx hy hs hpos a.pos d.pos h₀ hk.ge
  (ThincostM_blend hs hm (blend_const hs 5920) u r t).ge ?_
  (blend_const hs _).ge hd hd hd (blend_const hs _).ge le_rfl le_rfl
 rw[hz]
 exact le_of_eq (by linear_combination -(ε:ℚ)*hs)

end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
variable{S:Finset K}{B:Box Coord}{κ ε τ:ℚ}
variable{mode γ p c':ℕ}{σ κ':ℚ}{O:Finset K}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def TiltShare(mode m γ p:ℕ)(κ κ':ℚ):Prop:=
 (mode=1∧m=0) ∨
 (mode=2∧0< m∧ ∃l₀:ℕ,0<l₀∧l₀≤γ ∧
  (κ+(p:ℚ)*κ')*tiltFee≤(l₀:ℚ)*(2*(γ:ℚ)+2-((p:ℚ)+1)*(l₀+1))*720*m)

theorem tilt_order{H:MvPolynomial Coord E}{e:K→ℕ}
  (h:ThinTested B H b u l T jets e tiltFee κ)
  (hg:ThinGauge B b u l 5920)(hb:b≤292)(hS:S⊆T):
  ∀x∈S,1≤e x∧e x≤292:=by
 intro x hx
 refine⟨h.positive x (hS hx),(h.orders x (hS hx)).upper.trans (le_trans ?_ hb)⟩
 have hd:=h.model.degree
 rw[hg.first,one_weight] at hd
 exact hd.le


theorem Leading.tilt_secondary(a:Leading ρ f E F H c)(h:Leading ρ f E F D c')
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)
  (hn:0<n)(h₁:n≤(sites f jets D H).card)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hπ:0<p)(hcost:TiltLicensed 0 H.totalDegree (Raw.index H) r t n 0 γ p κ ε σ):
  (g.supply.unevenY (toE D) (toE H) p:ℚ)<σ:=by
 obtain⟨S,hss,hs⟩:=exists_subset_card_eq h₁
 subst n
 have hS:=hss.trans (sites_subset ..)
 have hS₀:=card_pos.mp hn
 have hv:∀x∈S,eval (jets x) (toE D)≠0:=
  fun _ hx=>(site_mem.mp (hss hx)).1.2
 obtain⟨B,l,hB⟩:=hcost.gauge
 have hh:0<strength B l H.totalDegree (Raw.index H):=hB.volume_eq.symm ▸ hcost.pos

 have hu:S⊆S:=Finset.Subset.refl _
 obtain⟨e,he⟩:=a.tilt_tested g fit hc hcost.toTiltTarget hB hS hS₀
 have hval:=g.supply.uneven_secondary hπ le_rfl he (hcost.fit hB)
  (hS.trans a.incidence.inside) hS₀ hv h.incidence.toTypeCap hr ht hh

 have hbill:=hcost.cost S e hS₀ (tilt_order he hB hcost.hb hu) (pure_budget he hu)
 simp only[hB.volume_eq,hB.mixed_eq] at hval
 apply lt_of_le_of_lt hval
 simpa only[if_pos,if_neg,if_false,if_true,show(1:ℕ)≠0 by decide,show(2:ℕ)≠1 by decide,
  show(2:ℕ)≠0 by decide] using hbill

theorem Leading.tilt_primary(a:Leading ρ f E F H c)(h:Leading ρ f E F D c')
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)
  (hn:0<n)(h₁:n≤(sites f jets D H).card)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hπ:0<p)(hcost:TiltLicensed 1 H.totalDegree (Raw.index H) r t n 0 γ p κ ε σ):
  (g.supply.unevenX (toE H) (toE D) p:ℚ)<σ:=by
 obtain⟨S,hss,hs⟩:=exists_subset_card_eq h₁
 subst n
 have hS:=hss.trans (sites_subset ..)
 have hS₀:=card_pos.mp hn
 have hv:∀x∈S,eval (jets x) (toE D)≠0:=
  fun _ hx=>(site_mem.mp (hss hx)).1.2
 obtain⟨B,l,hB⟩:=hcost.gauge
 have hh:0<strength B l H.totalDegree (Raw.index H):=hB.volume_eq.symm ▸ hcost.pos

 have hu:S⊆S:=Finset.Subset.refl _
 obtain⟨e,he⟩:=a.tilt_tested g fit hc hcost.toTiltTarget hB hS hS₀
 have hval:=g.supply.uneven_primary hπ le_rfl he (hcost.fit hB)
  (hS.trans a.incidence.inside) hS₀ hv h.incidence.toTypeCap hr ht hh

 have hbill:=hcost.cost S e hS₀ (tilt_order he hB hcost.hb hu) (pure_budget he hu)
 simp only[hB.volume_eq,hB.mixed_eq] at hval
 apply lt_of_le_of_lt hval
 simpa only[if_pos,if_neg,if_false,if_true,show(1:ℕ)≠0 by decide,show(2:ℕ)≠1 by decide,
  show(2:ℕ)≠0 by decide] using hbill

theorem Leading.tilt_shared(a:Leading ρ f E F H c)(h:Leading ρ f E F D c')
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)
  (hn:0<n)(h₁:n≤(sites f jets D H).card)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hπ:0<p)(hc':1035≤c')(hκ':TiltTarget D.totalDegree (Raw.index D) κ')
  (hm:0< m)(hO:m≤(hits f jets H ∩ hits f jets D).card)
  {l₀:ℕ}(hl:0<l₀)(hg:l₀≤γ)
  (hκ:(κ+(p:ℚ)*κ')*tiltFee≤(l₀:ℚ)*(2*(γ:ℚ)+2-((p:ℚ)+1)*(l₀+1))*720*m)
  (hcost:TiltLicensed 2 H.totalDegree (Raw.index H) r t n m γ p κ ε σ):
  (g.supply.unevenX (toE H) (toE D) p:ℚ)<σ:=by
 obtain⟨S,hss,hs⟩:=exists_subset_card_eq h₁
 subst n
 have hS:=hss.trans (sites_subset ..)
 have hS₀:=card_pos.mp hn
 have hv:∀x∈S,eval (jets x) (toE D)≠0:=
  fun _ hx=>(site_mem.mp (hss hx)).1.2
 obtain⟨B,l,hB⟩:=hcost.gauge
 have hh:0<strength B l H.totalDegree (Raw.index H):=hB.volume_eq.symm ▸ hcost.pos

 obtain⟨O,hO',ho⟩:=exists_subset_card_eq hO
 subst m
 have hO₀:=card_pos.mp hm
 have hOH:O⊆hits f jets H:=fun x hx=>(mem_inter.mp (hO' hx)).1
 have hOD:O⊆hits f jets D:=fun x hx=>(mem_inter.mp (hO' hx)).2
 have hdis:Disjoint S O:=disjoint_left.mpr fun x hx ho=>
  hv x hx (h.incidence.vanishes x (hOD ho))
 have hSO:=union_subset hS hOH
 have hu:S⊆S ∪ O:=subset_union_left
 obtain⟨e,he⟩:=a.tilt_tested g fit hc hcost.toTiltTarget hB hSO (hS₀.mono hu)
 obtain⟨B',l',hB'⟩:=hκ'.gauge
 obtain⟨e',he'⟩:=h.tilt_tested g fit hc' hκ' hB' hOD hO₀
 have h₂:ThinTested B' (toE D) D.totalDegree (Raw.index D) l' ((∅ : Finset K) ∪ O)
   jets e' tiltFee κ':=by simpa using he'
 have hf:=hcost.fit hB
 rw[←card_union_of_disjoint hdis] at hf
 have hval:=g.supply.uneven_shared hπ le_rfl he h₂ hf
  (hSO.trans a.incidence.inside) hS₀ hv hdis hl hg hκ hr ht hh

 have hbill:=hcost.cost S e hS₀ (tilt_order he hB hcost.hb hu) (pure_budget he hu)
 simp only[hB.volume_eq,hB.mixed_eq] at hval
 apply lt_of_le_of_lt hval
 simpa only[if_pos,if_neg,if_false,if_true,show(1:ℕ)≠0 by decide,show(2:ℕ)≠1 by decide,
  show(2:ℕ)≠0 by decide] using hbill

end
end Aster71.Contact.Entry
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
variable{L U u R S t n n' m j γ p κ κ' ε ε' σ σ':ℕ}
def tiltCharge(j γ p m κ κ':ℕ):=
 0<j∧j≤γ ∧
 (κ+p*κ')*6160000000+j*((p+1)*(j+1))*720*m≤j*(2*γ+2)*720*m

instance:Decidable (tiltCharge j γ p m κ κ'):=by
 unfold tiltCharge;infer_instance

theorem tiltCharge.sound(h:tiltCharge j γ p m κ κ'):
  ((κ:ℚ)+(p:ℚ)*κ')*tiltFee ≤
   (j:ℚ)*(2*(γ:ℚ)+2-((p:ℚ)+1)*(j+1))*720*m:=by
 have hx:((κ:ℚ)+(p:ℚ)*κ')*6160000000+j*((p+1:ℚ)*(j+1))*720*m ≤
   (j:ℚ)*(2*(γ:ℚ)+2)*720*m:=by exact_mod_cast h.2.2
 unfold tiltFee
 linarith only[hx]

def tiltTotal(b v σ σ':ℕ):=
 0<b∧0<v ∧
 (occI 144500 63000 b v 0 0 0+σ+σ')*46180≤35251999523953530187297928

instance {b v:ℕ}:Decidable (tiltTotal b v σ σ'):=by
 unfold tiltTotal;infer_instance

theorem tiltTotal.sound{b v:ℕ}(h:tiltTotal b v σ σ'):
  (occupancy 144500 63000 b v 0 0 0 144500:ℚ)+σ+σ'≤ midLongSum:=by
 obtain⟨hb,hv,h⟩:=h
 rw[occI_eq hb hv (by simp) (by simp) 0 0] at h
 rw[midLongSum,longSum,le_div_iff₀ (by norm_num)]
 exact_mod_cast h

structure TiltRate where
 p:ℕ
 j:ℕ
 γ:ℕ
 κ:ℕ
 ε:ℕ
 σ:ℕ
 κ':ℕ
 ε':ℕ
 σ':ℕ

def TiltRate.ready(q:TiltRate)(L U u R S t n n' m:ℕ):=
 0<q.p∧0<n∧0<n' ∧
 tiltWindowI (if m=0 then 1 else 2) L U u R t n m q.γ q.p q.κ q.ε q.σ ∧
 tiltWindowI 0 R S t L u n' 0 0 q.p q.κ' q.ε' q.σ' ∧
 (m=0∨tiltCharge q.j q.γ q.p m q.κ q.κ') ∧
 tiltTotal (L+R) (u+t) q.σ q.σ'

instance {q:TiltRate}:Decidable (q.ready L U u R S t n n' m):=by
 unfold TiltRate.ready;infer_instance

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H D:Form k}{c c':ℕ}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f


end Aster71.Contact.Entry
end
