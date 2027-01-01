import ProximityPrize.SubmissionLower.FlexibleHalt
import ProximityPrize.SubmissionLower.Reserve107
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.LinearMotion107
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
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
theorem nv4J(hb:14≤b)(ht:b≤15):
  568500000000000*firstCost (↑(b-1:ℕ)) 5+discard b 7≤((264939999999999998:ℕ):ℚ):=by
 have h:568500000000000*180*(6*(b-1)*5^2)+Tests.fee b 7 b 7 ≤
   720*264939999999999998+568500000000000*180*(3*5^3):=by
  interval_cases b<;>decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num at hh ⊢
 exact hh
theorem nB1m(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:264939999999999998<(hits fam jets H).card)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.graph_countC_five table (hh.toAtom.short g.seed)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using nv4J hb ht))
theorem Trace.nu1L{gap p:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:600<D.natDegree)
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
   have hc:264939999999999998<(hits fam jets H).card:=by
    have h:Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam jets H).card:=hm.money
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact nB1m g hh hr.1 hr.2.1 hχ.2 hc ht hz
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
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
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
open Bevel.Tilt Bevel.Tilt.Four
theorem ndA3(he:Clipped.endWeight H=2)(hi:Raw.index H≤7):topTag H=4:=by
 have hu:topTag H≤4:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Contact.ord x≤Raw.index H:=le_sup (f:=Finsupp.weight Fin.val) hx
  rw[tag4_eq]
  rw[Contact.ord_eq] at ht
  omega
 have hl:Clipped.endWeight H≤topTag H/2:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight tag4 x≤topTag H:=le_sup (f:=Finsupp.weight tag4) hx
  rw[Clipped.tag_eq]
  rw[tag4_eq] at ht
  omega
 omega
theorem ne8c(he:Clipped.endWeight H=2)(hi:Raw.index H≤7)
  (hp:Bevel.topPair H≤3):
  Banner.width (toE H)=6∨Banner.width (toE H)=7∧Raw.index H=7∧Bevel.topPair H=3:=by
 have hu:=(Banner.width_bound (toE H)).trans (base_index H).le
 have hl:Clipped.endWeight (toE H)≤Banner.width (toE H)/3:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Banner.tail x≤Banner.width (toE H):=highest Banner.scale _ _ hx
  rw[Clipped.tag_eq]
  rw[Banner.tail_eq] at ht
  omega
 have hx:Banner.width (toE H)≤3*Bevel.topPair (toE H):=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight DoubleCut.tag x≤Bevel.topPair (toE H):=highest DoubleCut.tag _ _ hx
  change Banner.tail x≤_
  rw[Banner.tail_eq]
  rw[DoubleCut.tag_eq] at ht
  omega
 rw[SlopeTrim.base_pair] at hx
 rw[Clipped.base_top] at hl
 omega
theorem nfh2{σ:Affine.Scheme}(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=6)(htop:Clipped.endWeight H=2)
  (hl:8≤H.totalDegree)(hr:H.totalDegree≤17){gap offset:ℕ}
  (hσ:σ.1.1=(if gap=2 then (if offset=3 then 24 else 20) else 10))
  (hbudget:Affine.budget (Affine.lane (if gap=2 then 30 else 31))
   H.totalDegree (Raw.index H)<(hits fam jets H).card):
  ∃A:Finset K,A⊆hits fam jets H∧Affine.budget σ H.totalDegree (Raw.index H)<A.card ∧
   ∀z∈A,eval (jets z) (pderiv 3 (pderiv 3 (toE H)))≠0:=by
 let A:=hits fam jets H
 obtain⟨table⟩:=g.table
 let F:=pderiv 3 (pderiv 3 H)
 have hn:F≠0:=second_ne htop
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 let bad:=fun z:K=>eval (jets z) (toE F)=0
 let B:=A.filter bad
 have hbad:B.card≤170000000000000:=by
  by_cases hnB:B.Nonempty
  case neg=>
   rw[not_nonempty_iff_eq_empty.mp hnB,card_empty]
   exact Nat.zero_le _
  have hv:toE F∈flat.frame E 15 0:=by
   rw[flat_mem,base_degree,base_index]
   exact⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
  have hd:¬toE H∣toE F:=by
   intro hd
   have h:=(local_dvd hh.prime hh.degree_pos).mp hd
   have hx:=Raw.index_factor hn h
   omega
  have hh':=hh.full.restrict (show B⊆A from filter_subset ..) hnB
  have hroot:=hh'.intersection table.toSetup hv hd (fun z hz=>(mem_filter.mp hz).2)
  rw[hu] at hroot
  have Hpay:Below H.totalDegree 6 15 0 170000000000000:=by
   generalize H.totalDegree=b at hl hr ⊢
   interval_cases b<;>decide
  exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
 refine⟨A.filter (fun z=> ¬bad z),filter_subset ..,?_,fun z hz=> ?_⟩
 · have hsum:B.card+(A.filter (fun z=> ¬bad z)).card=A.card:=
    card_filter_add_card_filter_not bad
   have hn':170000000000000≤ income H.totalDegree (Raw.index H):=by
    rw[hu]
    generalize H.totalDegree=b at hl hr ⊢
    interval_cases b<;>decide
   change Affine.budget (Affine.lane (if gap=2 then 30 else 31))
    H.totalDegree (Raw.index H)<A.card at hbudget
   rw[Affine.budget,Affine.amount,hσ]
   clear * - hsum hn' hbudget hbad
   by_cases he:gap=2
   · by_cases hj:offset=3<;>simp[hj,he,Affine.lane,Affine.budget] at hbudget ⊢<;>omega
   simp[he,Affine.lane,Affine.budget] at hbudget ⊢
   omega
 rw[pderiv_map,pderiv_map]
 exact(mem_filter.mp hz).2
theorem sampleSeven{σ:Affine.Scheme}(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=7)(htop:Clipped.endWeight H=2)
  (hl:9≤H.totalDegree)(hr:H.totalDegree≤17){gap:ℕ}
  (hσ:σ.1.1=(if gap=2 then 20 else 10))
  (hbudget:Affine.budget (Affine.lane (if gap=2 then 30 else 31))
   H.totalDegree (Raw.index H)<(hits fam jets H).card):
  ∃A:Finset K,A⊆hits fam jets H∧Affine.budget σ H.totalDegree (Raw.index H)<A.card ∧
   ∀z∈A,eval (jets z) (pderiv 3 (pderiv 3 (toE H)))≠0:=by
 let A:=hits fam jets H
 obtain⟨table⟩:=g.table
 let F:=pderiv 3 (pderiv 3 H)
 have hn:F≠0:=second_ne htop
 have hw:Raw.index F≤1:=index_lo 3 (index_lo 3 hu.le)
 let bad:=fun z:K=>eval (jets z) (toE F)=0
 let B:=A.filter bad
 have hbad:B.card≤170000000000000:=by
  by_cases hnB:B.Nonempty
  case neg=>
   rw[not_nonempty_iff_eq_empty.mp hnB,card_empty]
   exact Nat.zero_le _
  have hv:toE F∈flat.frame E 15 1:=by
   rw[flat_mem,base_degree,base_index]
   exact⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
  have hd:¬toE H∣toE F:=by
   intro hd
   have h:=(local_dvd hh.prime hh.degree_pos).mp hd
   have hx:=Raw.index_factor hn h
   omega
  have hh':=hh.full.restrict (show B⊆A from filter_subset ..) hnB
  have hroot:=hh'.intersection table.toSetup hv hd (fun z hz=>(mem_filter.mp hz).2)
  rw[hu] at hroot
  have Hpay:Below H.totalDegree 7 15 1 170000000000000:=by
   generalize H.totalDegree=b at hl hr ⊢
   interval_cases b<;>decide
  exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
 refine⟨A.filter (fun z=> ¬bad z),filter_subset ..,?_,fun z hz=> ?_⟩
 · have hsum:B.card+(A.filter (fun z=> ¬bad z)).card=A.card:=
    card_filter_add_card_filter_not bad
   have hn':170000000000000≤ income H.totalDegree (Raw.index H):=by
    rw[hu]
    generalize H.totalDegree=b at hl hr ⊢
    interval_cases b<;>decide
   change Affine.budget (Affine.lane (if gap=2 then 30 else 31))
    H.totalDegree (Raw.index H)<A.card at hbudget
   rw[Affine.budget,Affine.amount,hσ]
   clear * - hsum hn' hbudget hbad
   by_cases he:gap=2
   · simp[he,Affine.lane,Affine.budget] at hbudget ⊢
     omega
   simp[he,Affine.lane,Affine.budget] at hbudget ⊢
   omega
 rw[pderiv_map,pderiv_map]
 exact(mem_filter.mp hz).2
theorem pick14{offset:ℕ}{s:Aster71.Step14.Sheet}(h:s.quadBase f offset=true)
  (hw:q=6∨q=7∧f.u=7∧f.r=3)
  (fast cut:Bool):
  ∃(N:Nodes) (v:ℕ),
   let σ:=if f.quick then f.prefix offset fast cut else Affine.lane f.lane
   Affine.stride σ=radius v∧s.quadVisit f offset N v q=true∧s.quadPage f σ N=true:=by
 simp only[Aster71.Step14.Sheet.quadBase,Bool.and_eq_true] at h
 obtain⟨⟨⟨_,h6⟩,h7⟩,hp⟩:=h
 have hh:s.quadVisit f offset s.fast 6 q=true:=by
  rcases hw with rfl|⟨rfl,hu,hr⟩
  · exact h6
  rw[if_pos ⟨hu,hr⟩] at h7
  exact h7
 by_cases hf:f.quick=true
 · rw[if_pos hf] at hp
   simp only[Bool.and_eq_true] at hp
   have hi:=hf
   rw[Info.quick,decide_eq_true_eq] at hi
   cases fast
   · have hq:q=6:=hw.resolve_right (by have:=hi.1;omega)
     subst q
     refine⟨s.slow,5,?_⟩
     rw[if_pos hf]
     have hstride:Affine.stride (f.prefix offset false cut)=radius 5:=by
      by_cases he:f.gap=2<;>by_cases hj:offset=3 <;>
       simp[Info.prefix,Affine.stride,he,hj,radius]
     exact⟨hstride,hp.2,by simpa[Info.prefix] using hp.1.2⟩
   refine⟨s.fast,6,?_⟩
   rw[if_pos hf]
   exact⟨rfl,hh,by cases cut;exact hp.1.1.1;exact hp.1.1.2⟩
 rw[if_neg hf] at hp
 refine⟨s.fast,6,?_⟩
 rw[if_neg hf]
 exact⟨Affine.laneStride _,hh,hp⟩
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
variable{χ:Vault}{ξ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
variable{Lmax:ℕ}
local notation "AB" => FourthTrim.FrameBounds.mk a w z q₀ J₀ Lmax
theorem interpolateTrim(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hjt:topTag H=J₁)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hL:L₀≤Lmax)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   FourthTrim.increment AB (FourthTrim.FrameBounds.residual AB (toE H)) Banner.scale
    (weightedTotalDegree Banner.scale (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈FourthMotion.roof φ l ⟨a,w,z,q₀,J₀⟩ Banner.scale (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topTag H≤J₁∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FourthTrim.FrameBounds.allows AB (toE H):=by
  unfold FourthTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,SlopeTrim.base_slope,hZ,hQ,hjt]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth,hS.trans (hM.meter.sloped.trans hL)⟩
 have hr (t:ℕ):=FourthTrim.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=Banner.scale)
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
  (FourthTrim.roof_start φ l AB Banner.scale) (FourthTrim.roof_mono φ l AB Banner.scale)
  (fun _=>FourthTrim.roof_finite) (fun t _=>hr t)
  (fun P hP=>FourthTrim.into_roof φ (palette_mono le_rfl stock_le (store_le hP)) hL) ht h₁
 refine⟨t,hw,y,?_,FourthTrim.relax hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.Bevel.Tilt.Four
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
open Bevel.Tilt Bevel.Tilt.Four
theorem Trace.quadSeven{gap:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:600<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hpair:Bevel.topPair H=r)(hr₃:r≤3)(hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 2 gap 0))
  (hc:sheet.check (data14 H r 2 gap 0) j x=true)
  (hnew:sheet.quadSeven (data14 H r 2 gap 0)=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 2 gap 0
 obtain⟨htest,_,_,hwin⟩:=Aster71.Step14.Sheet.terms hc
 have hwin':x.quad (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p sheet.R
   r sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.quad_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:Banner.width (toE H)=6∨Banner.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=ne8c (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=ndA3 ht hu
 change sheet.quadSeven f=true at hnew
 simp only[Aster71.Step14.Sheet.quadSeven,Bool.and_eq_true,decide_eq_true_eq] at hnew
 obtain⟨⟨⟨⟨⟨⟨⟨hinfo,hzones⟩,hlane⟩,hfast⟩,hslow⟩,h6⟩,h7s⟩,h7f⟩:=hnew
 obtain⟨hu₇,hr₃',hb₉,hb₁⟩:=hinfo
 change Raw.index H=7 at hu₇
 change 9≤H.totalDegree at hb₉
 change H.totalDegree≤17 at hb₁
 have pick:∃(fast:Bool) (δ':Derivation ℤ L L),
   Banner.width (toE H)=7→ Affine.Path (f.seven fast) φ δ' table.d (toE H) H.totalDegree:=by
  by_cases h7:Banner.width (toE H)=7
  case neg=>exact⟨false,0,fun h=>(h7 h).elim⟩
  have hfull:=hh.full
  rw[hu₇] at hfull
  have he:(toE H).degreeOf 3=2:=(Clipped.endWeight_eq _).symm.trans
   ((Clipped.base_top H).trans ht)
  have hn:pderiv 3 (pderiv 3 (toE H))≠0:=by
   rw[pderiv_map,pderiv_map]
   exact base_ne (second_ne ht)
  obtain⟨fast,δ',hpath⟩:=Affine.choice7 (if gap=2 then 20 else 10) (by split<;>decide)
   h7 hfull table hφ hff he hn (by omega) hb₁
  exact⟨fast,δ',fun _=>hpath⟩
 obtain⟨fast,δ',hpath⟩:=pick
 let σ:=if Banner.width (toE H)=7 then f.seven fast else Affine.lane f.lane
 have get:∃(N:Nodes) (v:ℕ),Affine.stride σ=radius v ∧
   sheet.quadPrice f N v (Banner.width (toE H))=true∧sheet.quadPage f σ N=true:=by
  by_cases h:Banner.width (toE H)=7
  · have hσ:σ=f.seven fast:=if_pos h
    rw[hσ,h]
    cases fast
    · refine⟨sheet.fast,5,?_,h7s,hslow⟩
      by_cases he:f.gap=2<;>simp[Info.seven,Affine.stride,he,radius]
    exact⟨sheet.slow,6,rfl,h7f,hfast⟩
  have hσ:σ=Affine.lane f.lane:=if_neg h
  have he:Banner.width (toE H)=6:=by clear * - hw h;omega
  rw[hσ,he]
  exact⟨sheet.fast,6,Affine.laneStride _,h6,hlane⟩
 obtain⟨N,v,hstride,hcost,hpage⟩:=get
 obtain⟨page,hchain⟩:=Affine.page_basic hpage
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hpos:0<Banner.width (toE H):=by clear * - hw;omega
 let A:FourthMotion.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R⟩
 have hA:A.allows (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  dsimp only[A]
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄]
  exact⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
 have charge: ∑t∈range (sheet.w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
   (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t≤ sheet.c:=by
  have ho:=FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
  change ∀t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card≤_ at ho
  simp only[FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
   SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄] at ho ⊢
  exact Nodes.bound (FourthMotion.sound hzones.1 hzones.2 ho) hpos hcost
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
  (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 have ho:Affine.Mixed σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d
   (Banner.width (toE H)) n (N.cost v (Banner.width (toE H)) n):=by
  have he:=Affine.bdr_mix page.positive hq hn hchain
  rw[hstride] at he
  exact he
 have hp:Affine.Basics σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=page
 have hi:Raw.index H≤12:=hu.trans (by decide)
 by_cases hf:Banner.width (toE H)=7
 · specialize hpath hf
   have hσ:σ=f.seven fast:=if_pos hf
   rw[hσ] at ho hp
   have hw':Banner.width (toE H)=Raw.index H:=hf.trans hu₇.symm
   have ho':Affine.Mixed (f.seven fast) H.totalDegree (Raw.index H) sheet.a sheet.w
     sheet.l sheet.d (Raw.index H) n (N.cost v (Banner.width (toE H)) n):=by
    conv=>arg 8;rw[←hw']
    exact ho
   obtain⟨I₀,hI,hcard,hsecond⟩:=sampleSeven (σ:=f.seven fast) g hh hu₇ ht hb₉ hb₁ (gap:=gap) rfl hm.money
   have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
   apply Affine.rejectSeven hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
    ρ h₀ (FourthMotion.ordinary hroof) hw' hu₇ hp ho' τ.tight hstep
   intro z hz i j h₁ h₂
   obtain⟨hz',hr⟩:=mem_filter.mp hz
   exact τ.further hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
 have hσ:σ=Affine.lane f.lane:=if_neg hf
 rw[hσ] at ho hp
 exact rejectBExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof) hp ho τ.tight hstep
  (fun z hz i j h₁ h₂=>τ.further hh hi hμ hφ hallow hy hz h₁ h₂)
theorem Trace.quad14{gap:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:600<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hpair:Bevel.topPair H=r)(hr₃:r≤3)(hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 2 gap 0))
  (hc:sheet.check (data14 H r 2 gap 0) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 2 gap 0
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.terms hc
 change sheet.quad f j=true at htest
 rw[Aster71.Step14.Sheet.quad] at htest
 split at htest
 · exact τ.quadSeven g hh hd hgate hu ht hpair hr₃ hs hm hc htest hl hr
 have hwin':x.quad (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p sheet.R
   r sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.quad_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:Banner.width (toE H)=6∨Banner.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=ne8c (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=ndA3 ht hu
 have pick:∃(fast cut:Bool) (δ':Derivation ℤ L L),
   f.quick=true→ Affine.Path (f.prefix j fast cut) φ δ' table.d (toE H) H.totalDegree:=by
  by_cases hf:f.quick=true
  case neg=>exact⟨false,false,0,fun h=>(hf h).elim⟩
  rw[Info.quick,decide_eq_true_eq] at hf
  obtain⟨hu₆,hb₈,hb₁⟩:=hf
  change Raw.index H=6 at hu₆
  have hfull:=hh.full
  rw[hu₆] at hfull
  have he:(toE H).degreeOf 3=2:=(Clipped.endWeight_eq _).symm.trans
   ((Clipped.base_top H).trans ht)
  have hn:pderiv 3 (pderiv 3 (toE H))≠0:=by
   rw[pderiv_map,pderiv_map]
   exact base_ne (second_ne ht)
  obtain⟨fast,cut,δ',hpath⟩:=Affine.choice (if gap=2 then (if j=3 then 24 else 20) else 10) (by split_ifs<;>decide) ((DoubleCut.base_pair H).trans hpair)
   hfull table hφ hff he hn hb₈ hb₁
   (by
    intro _ he hb
    apply Koala73.Loom.cap_equiv.mp
    change Bevel.topSlope (toE H)≤15
    rw[SlopeTrim.base_slope,hs]
    split_ifs at he<;>omega)
   (by
    intro _ he hb
    apply Koala73.Loom.cap_equiv.mp
    change Bevel.topSlope (toE H)≤16
    rw[SlopeTrim.base_slope,hs]
    split_ifs at he<;>omega)
  exact⟨fast,cut,δ',fun _=>hpath⟩
 obtain⟨fast,cut,δ',hpath⟩:=pick
 obtain⟨N,v,hstride,hcost,hpage⟩:=pick14 htest hw fast cut
 let σ:=if f.quick then f.prefix j fast cut else Affine.lane f.lane
 obtain⟨page,hchain⟩:=Affine.page_basic hpage
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hpos:0<Banner.width (toE H):=by clear * - hw;omega
 by_cases hzero:sheet.cut=0
 · rw[Aster71.Step14.Sheet.quadVisit,if_pos hzero] at hcost
   let A:FourthMotion.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R⟩
   have hA:A.allows (toE H):=by
    unfold FourthMotion.FrameBounds.allows
    dsimp only[A]
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄]
    exact⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
   have charge: ∑t∈range (sheet.w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
     (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t≤ sheet.c:=by
    have ho:=FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
    change ∀t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card≤_ at ho
    simp only[FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
     SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄] at ho ⊢
    simp only[Aster71.Step14.Sheet.quadBase,Bool.and_eq_true,decide_eq_true_eq] at htest
    exact Nodes.bound (FourthMotion.sound htest.1.1.1.1 htest.1.1.1.2 ho) hpos hcost
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
    (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
    (fun P hv=>Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
   have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
    funext i
    simp[payAt,Sprig.supplement]
   rw[hoff] at hy
   have ho:Affine.Mixed σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d
     (Banner.width (toE H)) n (N.cost v (Banner.width (toE H)) n):=by
    have he:=Affine.bdr_mix page.positive hq hn hchain
    rw[hstride] at he
    exact he
   have hp:Affine.Basics σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=page
   have hi:Raw.index H≤12:=hu.trans (by decide)
   by_cases hf:f.quick=true
   · specialize hpath hf
     have hσ:σ=f.prefix j fast cut:=if_pos hf
     rw[hσ] at ho hp
     rw[Info.quick,decide_eq_true_eq] at hf
     obtain⟨hu₆,hb₈,hb₁⟩:=hf
     change Raw.index H=6 at hu₆
     have hw':Banner.width (toE H)=Raw.index H:=by clear * - hu₆ hw hq;omega
     have hW:DoubleCut.spanIndex 3 (toE H)=2*3:=by
      change Banner.width (toE H)=6
      exact hw'.trans hu₆
     have ho':Affine.Mixed (f.prefix j fast cut) H.totalDegree (Raw.index H) sheet.a sheet.w
       sheet.l sheet.d (Raw.index H) n (N.cost v (Banner.width (toE H)) n):=by
      conv=>arg 8;rw[←hw']
      exact ho
     obtain⟨I₀,hI,hcard,hsecond⟩:=nfh2 (σ:=f.prefix j fast cut) g hh hu₆ ht hb₈ hb₁ (gap:=gap) (offset:=j) rfl hm.money
     have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
     apply Affine.rejectWide hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
      ρ h₀ (FourthMotion.widen hroof) hW hu₆ hp (Or.inr rfl) ho' τ.tight hstep
     intro z hz i j h₁ h₂
     obtain⟨hz',hr⟩:=mem_filter.mp hz
     exact τ.further hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
   have hσ:σ=Affine.lane f.lane:=if_neg hf
   rw[hσ] at ho hp
   exact rejectBExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof) hp ho τ.tight hstep
    (fun z hz i j h₁ h₂=>τ.further hh hi hμ hφ hallow hy hz h₁ h₂)
 rw[Aster71.Step14.Sheet.quadVisit,if_neg hzero,Bool.and_eq_true,decide_eq_true_eq] at hcost
 obtain⟨⟨hroom,hroom',hyg⟩,hcost⟩:=hcost
 have hL:sheet.a+sheet.w-x.trim≤ sheet.a+sheet.w-sheet.cut:=
  Nat.sub_le_sub_left hcut _
 let A:FourthTrim.FrameBounds:=
  ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R,sheet.a+sheet.w-sheet.cut⟩
 have hA:A.allows (toE H):=by
  unfold FourthTrim.FrameBounds.allows
  dsimp only[A]
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,
   SlopeTrim.base_slope,ht,hpair,ht₄,hs]
  exact⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,
   plan.meter.fourth,plan.meter.sloped.trans hL⟩
 have charge: ∑t∈range (sheet.w+1),FourthTrim.increment A (A.residual (toE H)) Banner.scale
   (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t≤ sheet.c:=by
  have ho:=FourthTrim.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
  change ∀t,(FourthTrim.row _ _ (Banner.width (toE H)) t).card≤_ at ho
  have hres:sheet.a+sheet.w-sheet.cut-(H.totalDegree+j) =
    sheet.a-H.totalDegree+(sheet.w-Raw.index H)-(sheet.cut+j-Raw.index H):=by
   change Raw.index H≤sheet.cut+j at hyg
   have hs₀:=plan.meter.size
   have hw₀:=plan.meter.width
   clear * - hyg hs₀ hw₀
   omega
  simp only[FourthTrim.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
   SlopeTrim.base_pair,FourthMotion.base_tag,SlopeTrim.base_slope,ht,hpair,ht₄,hs,hres] at ho ⊢
  simp only[Aster71.Step14.Sheet.quadBase,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact Nodes.bound (FourthTrim.sound htest.1.1.1.1 htest.1.1.1.2 hroom hroom' ho) hpos hcost
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.interpolateTrim hh.toAtom τ.positive ht hpair ht₄ hs.le
  (Or.inl hs) hL (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 have ho:Affine.Mixed σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d
   (Banner.width (toE H)) n (N.cost v (Banner.width (toE H)) n):=by
  have he:=Affine.bdr_mix page.positive hq hn hchain
  rw[hstride] at he
  exact he
 have hp:Affine.Basics σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=page
 have hi:Raw.index H≤12:=hu.trans (by decide)
 by_cases hf:f.quick=true
 · specialize hpath hf
   have hσ:σ=f.prefix j fast cut:=if_pos hf
   rw[hσ] at ho hp
   rw[Info.quick,decide_eq_true_eq] at hf
   obtain⟨hu₆,hb₈,hb₁⟩:=hf
   change Raw.index H=6 at hu₆
   have hw':Banner.width (toE H)=Raw.index H:=by clear * - hu₆ hw hq;omega
   have hW:DoubleCut.spanIndex 3 (toE H)=2*3:=by
    change Banner.width (toE H)=6
    exact hw'.trans hu₆
   have ho':Affine.Mixed (f.prefix j fast cut) H.totalDegree (Raw.index H) sheet.a sheet.w
     sheet.l sheet.d (Raw.index H) n (N.cost v (Banner.width (toE H)) n):=by
    conv=>arg 8;rw[←hw']
    exact ho
   obtain⟨I₀,hI,hcard,hsecond⟩:=nfh2 (σ:=f.prefix j fast cut) g hh hu₆ ht hb₈ hb₁ (gap:=gap) (offset:=j) rfl hm.money
   have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
   apply Affine.rejectWide hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
    ρ h₀ (FourthMotion.widen hroof) hW hu₆ hp (Or.inr rfl) ho' τ.tight hstep
   intro z hz i j h₁ h₂
   obtain⟨hz',hr⟩:=mem_filter.mp hz
   exact τ.further hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
 have hσ:σ=Affine.lane f.lane:=if_neg hf
 rw[hσ] at ho hp
 exact rejectBExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof) hp ho τ.tight hstep
  (fun z hz i j h₁ h₂=>τ.further hh hi hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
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
theorem nes9{F:MvPolynomial Coord E}(hm:pderiv 2 (pderiv 3 F)≠0):
  1≤Clipped.endWeight F∧2≤Bevel.topPair F:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hm)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 2).mp hi
 have hh:ν+Finsupp.single 3 1∈F.support:=by
  rw[MvPolynomial.mem_support_iff] at hν ⊢
  rw[coeff_pderiv] at hν
  exact left_ne_zero_of_mul hν
 have ht:=Koala73.Loom.highest Clipped.tag F _ hh
 have ht':=Koala73.Loom.highest DoubleCut.tag F _ hh
 change _≤Clipped.endWeight F at ht
 change _≤Bevel.topPair F at ht'
 rw[Clipped.tag_eq] at ht
 rw[DoubleCut.tag_eq] at ht'
 simp[Finsupp.single_apply] at ht ht'
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem Trace.lin14{gap parity:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:600<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hpair:Bevel.topPair H=r)(hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 1 gap parity))
  (hE:parity=1→H.totalDegree≤13∧summit H%2=0)
  (hO:parity=2→H.totalDegree≤13∧summit H%2=1)
  (hc:sheet.check (data14 H r 1 gap parity) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 1 gap parity
 have htop:Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans ht
 have hz:Clipped.endWeight (toE H)=1:=le_antisymm htop (nes9 hmix).1
 have hz':Clipped.endWeight H=1:=(Clipped.base_top (E:=E) _).symm.trans hz
 obtain⟨htest,hcut,hpad,hwin⟩:=Aster71.Step14.Sheet.terms hc
 change sheet.line f j=true at htest
 rw[Aster71.Step14.Sheet.line,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,hb₁,hw₁,hj⟩,hpage⟩,hrest⟩:=htest
 obtain⟨page,permit,hchain⟩:=Affine.linearPage_basic hpage
 have hwin':x.basic (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.basic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 have hq:Banner.widthLin (toE H)≤3:=by
  refine Koala73.Loom.cap_equiv.mpr fun x hx=> ?_
  have h₁:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu.le)
  have h₂:Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
  rw[Clipped.tag_eq] at h₂
  rw[Contact.ord_eq] at h₁
  change Banner.tailLin x≤3
  rw[Banner.tail_eqLin]
  omega
 have hw:=le_antisymm hq (Plane.mixed_widthLin hmix)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (fun _=>hpair) (fun _=>⟨hu,ht⟩) (by intro h;cases h) hE hO hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 have ht₀:Clipped.endWeight H≤sheet.tip f ∧
   (Clipped.endWeight H=sheet.tip f∨sheet.w-Raw.index H≤sheet.z-sheet.tip f) ∧
   Bevel.topPair H≤sheet.edge f ∧
   (Bevel.topPair H=sheet.edge f∨sheet.w-Raw.index H≤sheet.p-sheet.edge f):=by
  unfold Aster71.Step14.Sheet.tip Aster71.Step14.Sheet.edge
  by_cases he:sheet.z=sheet.w
  · rw[if_pos he,if_pos he,he,hpad he]
    exact⟨(Bevel.index_caps H).1,Or.inr le_rfl,(Bevel.index_caps H).2,Or.inr le_rfl⟩
  rw[if_neg he,if_neg he]
  exact⟨ht,Or.inl hz',hpair.le,Or.inl hpair⟩
 obtain⟨ht₀,hz₀,hp₀,hp₁⟩:=ht₀
 have allowed (d:ℕ) (hd:d≤x.trim):
   SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-d⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
  exact⟨plan.meter.size,plan.meter.width,ht₀.trans plan.meter.cap,hp₀.trans plan.meter.joint,
   plan.meter.sloped.trans (Nat.sub_le_sub_left hd _)⟩
 have hp':Bevel.topPair (toE H)=r:=(SlopeTrim.base_pair _).trans hpair
 have hs':Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
 have hi':idx (toE H)=6:=(base_index _).trans hu
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 obtain⟨table⟩:=g.table
 have hpage':Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  hu.symm ▸ page
 have hpermit:LinearPermit H.totalDegree (Raw.index H) sheet.a sheet.w sheet.alt:=hu.symm ▸ permit
 by_cases hzero:sheet.cut=0
 · rw[if_pos hzero] at hrest
   rw[Aster71.Step14.Sheet.bare,Bool.and_eq_true,decide_eq_true_eq] at hrest
   have hA:SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w⟩ (toE H):=
    allowed 0 (Nat.zero_le _)
   have hand:=SlopeTrim.Bare.direct hrest.1.1 hrest.1.2 hw₁ hb₁ hj hφ
    (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp' hs' hw
   have charge:=Nodes.double_bound hand (by decide:0<9) hrest.2
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
    (Nat.sub_le _ _) SlopeTrim.linear_ord (bdr:=sheet.fast.cost 5 9) (π:=S.swap sheet.l)
    (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
   rw[hoff] at hy
   have ho:Affine.MixedLin f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
     (sheet.fast.cost 5 9 n):=by
    rw[hu]
    have hk:3*n/4≤6*sheet.w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
    obtain⟨s,y,hs,hy,hO⟩:=Affine.line_march page.positive hk hchain
    rw[Nodes.cost,bdr,show 6*radius 5=12 by decide,show 9*n/12=3*n/4 by omega]
    exact⟨s,y,by omega,hy,hO⟩
   exact rejectMExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hpermit htop hmix hw hφ hff ρ h₀ (SlopeTrim.widen_linear hroof) hpage' ho
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hzero] at hrest
 simp only[Aster71.Step14.Sheet.paired,Bool.and_eq_true,decide_eq_true_eq] at hrest
 obtain⟨⟨hr₂,hz₂,hp₂,hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
 have hA:=allowed sheet.cut hcut
 rw[hz₂,hp₂] at hA
 have hp₂':Bevel.topPair (toE H)=2:=hp'.trans hr₂
 have hand:=SlopeTrim.PairOrder.direct page.large hy₂ hY₂ page.residual hy₃ hY₃ hw₁ hb₁ hg
  hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp₂' hs'
 have charge:=Nodes.bound hand (by decide:0<6) hnodes
 let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
 have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H)) DoubleCut.tag
   (Bevel.topPair (toE H)) t*sheet.fast.cost 6 6 t≤ sheet.c:=by
  unfold A
  rw[hz₂,hp₂]
  exact charge
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
  (Nat.sub_le_sub_left hcut _) SlopeTrim.tag_ord (bdr:=sheet.fast.cost 6 6) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge'
 rw[hoff] at hy
 rw[hz₂,hp₂] at hroof
 have ho:Affine.MixedPair f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
   (sheet.fast.cost 6 6 n):=by
  rw[hu]
  have hk:6*n/(6*radius 6)≤6*sheet.w/(6*radius 6):=
   Nat.div_le_div_right (Nat.mul_le_mul_left 6 hn)
  obtain⟨s,y,hs,hy,hO⟩:=Affine.line_march page.positive hk hchain
  rw[show 6*radius 6=6 by decide] at hs
  exact⟨s,y,by omega,hy,hO⟩
 have hW:DoubleCut.spanIndex 2 (toE H)=4:=(SlopeTrim.span_two _).trans (by rw[hp₂'])
 exact rejectPairExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hpermit htop hmix hW hφ hff ρ h₀ (SlopeTrim.widen_tag hroof) hpage' ho
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
