import ProximityPrize.SubmissionLower.FlexibleHalt
import ProximityPrize.SubmissionLower.Reserve107
import ProximityPrize.SubmissionLower.SimpleGuard107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.SlopeTrim
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a b w y g t l:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] L}{H:MvPolynomial (Fin 4) E}
theorem widen_plain{A:FrameBounds}:
  roof φ l A Banner.scale t≤Banner.roof φ l A.degree A.index t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine Banner.tail_mem.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,ht⟩

theorem plain_ord(x:Shape):Finsupp.weight Banner.scale x≤Contact.ord x:=by
 change Banner.tail x≤Contact.ord x
 rw[Banner.tail_eq,Contact.ord_eq]
 omega

namespace FiveOrder
theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-5≤a-b)(hy':y+g-5≤a-b-(w-5))(hY':2*(y+g-5)≤w-5)
  (hw:5≤w)(hd:b≤a)(hg:5≤y+g)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=5)(hZ:Clipped.endWeight H≤5)
  (hP:Bevel.topPair H≤5)(hS:Bevel.topSlope H=b+g)(hT:Banner.width H=5):
  (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) Banner.scale 5):=by
 have hm:=row_order (ω:=Banner.scale) hp hh hf
 change ∀t,(row _ _ (Banner.width H) t).card≤_ at hm
 have hs:a+w-y-(b+g)=a-b+(w-5)-(y+g-5):=by omega
 simp only[FrameBounds.residual,hdg,hind,hS,hT,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY'
  (Nat.sub_le_sub_left hZ w) (Nat.sub_le_sub_left hP w) hm
end FiveOrder
end Aster71.SlopeTrim
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
abbrev data14(H:Form k) (r fam gap parity:ℕ):Info:=
 ⟨H.totalDegree,Raw.index H,r,fam,gap,parity⟩

theorem Means.standard(hh:PrimeCase fam jets R H)(he:f.gap=0):
  Means ρ fam E H f:=by
 refine⟨?_,by omega⟩
 simpa only[Info.lane,he,show(2:ℕ)≠0 by decide,Affine.lane,Affine.budget,
  if_neg (show(0:ℕ)≠2 by decide),show(31:ℕ)%2=1 by decide,if_true,
  show(30:ℕ)≤31 by decide] using hh.large

theorem priceSpare14(hb:14≤b)(ht:b≤15):
  567500000000000*firstCost (↑(b-1:ℕ)) 5+discard b 7≤((250219999999999998:ℕ):ℚ):=by
 have h:567500000000000*180*(6*(b-1)*5^2)+Tests.fee b 7 b 7 ≤
   720*250219999999999998+567500000000000*180*(3*5^3):=by
  interval_cases b<;>decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num at hh ⊢
 exact hh

theorem smallSpare14(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:250219999999999998<(hits fam jets H).card)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.graph_countC_five table (hh.toAtom.short g.seed)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using priceSpare14 hb ht))

theorem Trace.plain14{gap p:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:620<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.check (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.terms hc
 let f:=data14 H r 0 gap p
 change sheet.simple f j=true at htest
 rw[Aster71.Step14.Sheet.simple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.basic (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.basic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  intro heq
  by_cases hi:Raw.index H=5
  · exact hh.mixed hi
  unfold simpleIndex at heq
  split at heq
  next hχ=>
   have hc:250219999999999998<(hits fam jets H).card:=by
    have h:Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam jets H).card:=hm.money
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact smallSpare14 g hh hr.1 hr.2.1 hχ.2 hc ht hz
  exact(hi heq).elim
 by_cases hcut5:f.u=5∧0<sheet.cut
 · rw[if_pos hcut5,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=5:=hcut5.1
   have hwidth:Banner.width (toE H)=5:=
    le_antisymm (hq.trans hi.le) (Plane.mixed_width (hh.mixed hi))
   have hZ:Clipped.endWeight (toE H)≤5:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤5:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=5:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw5:5≤ sheet.w:=hi.ge.trans hu
   have hw5':sheet.w-5≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.FiveOrder.direct hw₁ hy₂ hY₂ hw5' hy₃ hY₃ hw5 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS hwidth
   have charge:=Nodes.bound hand (by decide:0<5) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     Banner.scale (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
    unfold A
    rw[hz,hp,hwidth]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.weighted_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.plain_ord
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
    (π:=S.swap sheet.l) (fun P hv=>Bevel.stable_axis S P hv)
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hwide:y∈Banner.roof φ sheet.l sheet.a sheet.w (n+1):=
    SlopeTrim.widen_plain (φ:=φ) (l:=sheet.l) (A:=A) (t:=n+1) hroof
   exact rejectSExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hpermit ht' hmix hcase hφ hff ρ h₀ hwide page (Affine.simpleOffer he hq hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hcut5] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6⟩:=hrest
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have hw':Banner.width (toE H)=3∨Banner.width (toE H)=4 ∨
    Banner.width (toE H)=5∨Banner.width (toE H)=6:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   exact⟨0,2,by omega,by omega⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by clear * - hw;omega
  refine Nodes.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  have hu7:f.u=7:=by
   change Raw.index H=7
   clear * - hcase hq hw'
   omega
  rw[hw']
  rw[if_pos hu7] at h6
  exact h6
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.full_vault hh.toAtom τ.positive
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 exact rejectSExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (Affine.simpleOffer he hq hn hchain)
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
