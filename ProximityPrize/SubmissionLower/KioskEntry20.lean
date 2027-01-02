import ProximityPrize.SubmissionLower.Kiosk20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 35000000
set_option maxRecDepth 60000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
/-- Physical bounds for the non-axial near prices. The last coefficient is the
    near second-axis width, independent of the distant nominal width. -/
structure hG9(Γ:Finset K) (P:Ideal R) (r:Entry):Prop where
 back:r.G/2≤r.J
 lastH:r.H≤750
 lastJ:r.J≤750
 second:ggq P≤4*(4000000/88024)*(r.J-r.G/2)
 high:Dual.val 6000000*r.H<r.N
 wide:Dual.val 3030000*r.J<r.N
 aK5:r.N*f8Q.scale+586300000000*r.H+41700000000*r.J≤Γ.card
end ahk.Certificate.a9e.Section
end
section
/-! Echo.Data20 widens the horizontal allowance. The cross-term bound still uses
    exactly the old degree product. The separate bound on G is unnecessary. -/
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
structure vun(P:Ideal R) (F:R):Prop where
 host:Parent P false
 base:dim (nUE.base P)=2
 plane:dim (ggH P)=3
 law:baC P F 1
 first:1≤bbf F
 second:bbg F=0
 slope:1≤bbi F
 small:bbh F≤4600
 budget:(bbh F:ℚ)*ggq P≤570000000
variable{J M:Ideal R}
theorem vun.proper(e:vun P F)(hm:M.IsPrime)(hl:P⊔image twist P≤M)
  (hs:dim M=2):geN∉M:=
 azp e.host e.base e.plane e.law e.first e.second e.budget hm (sup_le_iff.mp hl).1
  ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) hs
theorem vun.horizontal(e:vun P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:geN∈J):
  (∃M,M.IsPrime∧gdy M 3∧Branch M F∧M≤J) ∧
   gdJ J≤Plane.area (bbh F) (bbi F)∧gdJ J<bb9:=by
 obtain⟨L,hL⟩:=gds e.host.prime (ggA e.host.dGM)
  (show dim P=2+1 from e.host.size)
 obtain⟨M,hm,h₀⟩:=stg hL e.host.prime e.host.size (ggA e.host.dGM) hj
  (sup_le_iff.mp hl).1 he
 obtain⟨hp,hu,hg,hs⟩:=hL.has M hm
 obtain⟨b,h⟩:=swo e.host e.base hp hu hs hg e.law e.second
 have hn:twist F∉M:=fun hz=>
  azp e.host e.base e.plane e.law e.first e.second e.budget hp hu hz hs hg
 have hh:=su3 e.host e.law hL hm hj hd h₀
  ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) h hn
 refine⟨⟨M,hp,h,b,h₀⟩,hh,hh.trans_lt ?_⟩
 have hx:(bbh F:ℚ)≤4600:=by exact_mod_cast e.small
 have hy:(bbi F:ℚ)≤4600:=by exact_mod_cast e.law.xy.trans e.small
 norm_num[bb9,Plane.area]
 linarith only[sq_nonneg (bbi F:ℚ),mul_le_mul hx hy (Nat.cast_nonneg _) (by norm_num)]
theorem vun.agx(e:vun P F):Plane.fee θ (bbh F) (bbi F)≤a7k P:=by
 simpa only[Plane.fee,Nat.cast_one,one_mul] using e.law.svg e.host.size
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
theorem vun.one(e:vun P F):1≤a7k P:=e.law.one_le e.host.size e.slope
theorem vun.agE(e:vun P F){n:ℚ}(hn:n≤Plane.area (bbh F) (bbi F)):
  Plane.Room θ (bbh F) (bbi F) n ((Plane.fee θ (bbh F) (bbi F))/Plane.a θ):=by
 have hx:=Nat.cast_nonneg (α:=ℚ) (bbh F)
 have hy:=Nat.cast_nonneg (α:=ℚ) (bbi F)
 have hv:(bbi F:ℚ)≤bbh F:=by exact_mod_cast e.law.xy
 have hf:=hy.trans (Dual.slope.gdq hv)
 have hp:=Dual.slope.ap
 have hd:(Plane.fee θ (bbh F) (bbi F))≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*Plane.a θ:=le_of_eq (div_mul_cancel₀ _ hp.ne').symm
 refine⟨Dual.slope.horizontal hx hy hd,Dual.slope.vertical hv hy hd,?_,?_⟩
 · apply le_of_mul_le_mul_right _ hp
   linarith only[Plane.rP9 θ (bbh F) (bbi F),
    mul_le_mul_of_nonneg_right hd hf,mul_le_mul_of_nonneg_right hn hp.le,
    mul_nonneg hx hp.le,mul_nonneg hy hp.le]
 intro _
 apply le_of_mul_le_mul_right _ hp
 linarith only[Dual.slope.sr7 hx hy,mul_le_mul_of_nonneg_right hd hx,
  mul_le_mul_of_nonneg_right hn hp.le,mul_nonneg hx hp.le]
theorem vun.allowed(e:vun P F):1≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ:=by
 rw[le_div_iff₀ Dual.slope.ap,one_mul]
 have hh:(1:ℚ)≤bbi F:=by exact_mod_cast e.slope
 have hx:(bbi F:ℚ)≤bbh F:=by exact_mod_cast e.law.xy
 exact Dual.slope.rP7.trans (Dual.slope.lt.le.trans (hh.trans (Dual.slope.gdq hx)))
theorem vun.rate(e:vun P F){c:Phase}(hl:(c.L:ℚ)≤c.L₂*Plane.a θ):
  a5d (c.L₂*a7k P)≤a5d (c.L*((Plane.fee θ (bbh F) (bbi F))/Plane.a θ)):=by
 apply m7e
 rw[←mul_div_assoc,div_le_iff₀ Dual.slope.ap]
 have ht:=mul_le_mul_of_nonneg_left e.agx (Nat.cast_nonneg (α:=ℚ) c.L)
 linarith only[ht,mul_le_mul_of_nonneg_right hl ((by norm_num:(0:ℚ)≤1).trans e.one)]
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
open Module
variable{J:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem vun.line(e:vun P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:geN∈J)
  (hs:gdy J 3)(hu:gdy J 0)
  (hz:On g s J Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ):
  a5d (c.L₂*a7k P)*Γ.card≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J:=by
 obtain⟨⟨M,hm,h₀,b,h₁⟩,hn,hp⟩:=e.horizontal hj hd hl he
 obtain⟨A,hA,hy,hx,ha⟩:=b.over hm h₀
 apply gd4 hj hd hs
 intro E _ _ _ _ _ f hf
 apply gd4 (show(apx true J).IsPrime from hj.comap _)
  (gdT hj hd hs true) (gdV hs true)
 intro E' _ _ _ _ _ f' hf'
 have hr:Plane.Room θ (Plane.total A) A.natDegree (finrank (Generic 1) E')
   ((Plane.fee θ (bbh F) (bbi F))/Plane.a θ):=by
  rw[hx,hy,←hf'.degree]
  exact e.agE ((gdK hj hd hs true).trans hn)
 obtain⟨l,w,hL,hW,hfit⟩:=hr.span hA (hf'.mMP (h₁ b.mem) b.free ha)
  (by rw[hy];exact e.slope) (hf'.m7E he)
 have htop:afd f' (max 1 l) w= ⊤ :=
  top_unique (hfit.ge.trans ((m7M f').trans (qq2 (le_max_right _ _) le_rfl)))
 refine(mul_le_mul_of_nonneg_right (e.rate hw) (Nat.cast_nonneg _)).trans
  (hf.rQm hd.le hu hz pk ht hΓ hp (le_max_left _ _) ?_ ?_ hf' htop)
 · rw[Nat.cast_max,Nat.cast_one]
   exact max_le e.allowed hL
 norm_num[θ] at hW ⊢
 linarith only[hW]
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
theorem vuo(e:vun P F):∃f:lI2,pxe f∉P ∧
  pxe f∈aBV (bbh F) (bbh F) 0 0 ∧
  ∀J:Ideal R,F∈J→nUE.cyl (psN J)=nUE.base J→f∈psN J:=by
 obtain⟨w,rfl⟩:=sxN e.second
 have hn:w≠0:=fun h=>e.law.prime.ne_zero (by rw[h,map_zero])
 have hh:nUE.roll Ω 3 w≠0:=
  (map_ne_zero_iff _ (nUE.roll Ω 3).injective).mpr hn
 let i:=(nUE.roll Ω 3 w).natDegree
 let f:=(nUE.roll Ω 3 w).coeff i
 have hf:f≠0:=Polynomial.leadingCoeff_ne_zero.mpr hh
 have h₀:pxe f≠0:=(map_ne_zero_iff _ (rename_injective _ nsx)).mpr hf
 obtain⟨hu,hx⟩:=sr6 w i e.law.free
 refine⟨f,?_,?_,?_⟩
 · intro h
   have ht:=syc 3 ((e.law.test _ hu).mp h) h₀
   rw[(nkx f).1] at ht
   exact(not_le_of_gt e.first) ht
 · have hv:bbi (pxe f)≤bbh (pxe f):=by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact(show m 1≤ m 0+m 1+m 2 by omega).trans (Finset.le_sup (f:=fsQ slots) hm)
   exact sw6 hx (hv.trans hx) hu (nkx f).1.le (nkx f).2.le
 intro J hj hJ
 have he:w∈nUE.base J:=hj
 rw[←hJ,nUE.rO3] at he
 exact he i
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
open Finset
open scoped Classical
variable{J M:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem vun.dUv(e:vun P F)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t):
  ((srO.dUv P g s Γ).card:ℚ)≤(bbh F:ℚ)^2:=by
 obtain⟨f,hf,hc,hu⟩:=vuo e
 obtain⟨L,hL⟩:=gds e.host.prime hf (show dim P=2+1 from e.host.size)
 have hh:=hL.ptj [S,T] _ (hDS geD hGD) rfl (gdZ ..) hc
 rw[rQM (hDS geD hGD) e.host.size.le le_rfl,e.law.total] at hh
 have hm:((srO.dUv P g s Γ).card:ℚ)≤(L.map (fun M=>mixed M [S,T])).sum:=by
  rw[←one_mul (((srO.dUv P g s Γ).card:ℚ))]
  refine su5 (f:=aAN g s Γ) ?_ zero_le_one ?_
  · intro z hz
    obtain⟨hz,J,hj,hd,hl,hg,hs,hv,ha⟩:=mem_filter.mp hz
    obtain⟨hp,hn,hr,he,h₀,h₁⟩:=sxM e.host e.base hj hl hd hg hv hs
    have hw:pxe f∈nUE.cyl (nUE.base J):=by
     change f∈psN (nUE.cyl (nUE.base J))
     rw[←twice,nUE.rO0,twice]
     exact hu J (hl e.law.mem) (stP hj hd hg hv).1
    refine⟨_,hL.full _ hp hn hw he,?_⟩
    rw[aAN,ite_eq_left ⟨h₀,h₁⟩]
    exact mem_filter.mpr ⟨hz,fun _ h=>ha _ (hr h)⟩
  intro M hm
  rw[one_mul]
  exact sw5 (hL.has _ hm).2.2.2 pk ht hΓ
 norm_num at hh
 linarith only[hh,hm]
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable{J M:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem vun.curve(e:vun P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:geN∈J)
  (hz:On g s J Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*Γ.card≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J:=by
 have hh (hx:(Γ.card:ℚ)≤7*hGH J):
   a5d (c.L₂*a7k P)*Γ.card≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J:=by
  have hu:=hGJ hd.le
  linarith only[hx,hu,mul_le_mul_of_nonneg_right e.allowed hu,
   mul_le_mul_of_nonneg_right (m7R (c.L₂*a7k P)) (Nat.cast_nonneg (α:=ℚ) Γ.card)]
 by_cases hs:gdy J 3
 · by_cases hu:gdy J 0
   · exact e.line hj hd hl he hs hu hz pk ht hΓ hw
   apply hh
   rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
   · rw[h,Finset.card_empty,Nat.cast_zero]
     exact mul_nonneg (by norm_num) (hGJ hd.le)
   exact sye hj hd hz (m7G hz hu pk ht hΓ)
    (h₀ z hz' J hj hd (sup_le_iff.mp hl).1 he hs (hz z hz'))
 exact hh (vertical hj hd he hs hz)
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable{J M:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem vun.agK(e:vun P F)(hm:M.IsPrime)(hd:dim M=2)
  (hl:P⊔image twist P≤M)
  (hz:On g s M Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*Γ.card ≤
   (Plane.fee θ (bbh F) (bbi F))/Plane.a θ*(aae.p*hFY M+hF3 M):=by
 have hp:=e.proper hm hl hd
 obtain⟨L,hL⟩:=gds hm hp (show dim M=1+1 from hd)
 have he (l:List (Ideal R)):
   (l.map (fun J=>(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J)).sum =
    (Plane.fee θ (bbh F) (bbi F)) / Plane.a θ * ((l.map (fun J => mixed J [«Y»])).sum/88024) := by
  induction l with
  | nil=>simp
  | cons a l ih=>
   simp only[List.map_cons,List.sum_cons,ih]
   unfold hGH
   ring
 apply le_trans (ggx hL hm hd hp hz (fun z _=>ggG g s z)
  (m7S _) (agx:=fun J=>(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J) ?_)
 · rw[he]
   apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one e.allowed)
   unfold hFY hF3
   rw[←rQs,←mul_div_assoc,←add_div]
   exact div_le_div_of_nonneg_right (sun hL hd hDM) (by norm_num)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hj₁,hj₂,hj₃⟩:=hL.has J hj
 exact e.curve hJ hj₃ (hl.trans hj₁) hj₂ h' pk ht (hsub.trans hΓ) hw
  (fun z hz=>h₀ z (hsub hz))
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable{J M:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
open Finset
theorem vup{C:Finset (Ideal R)}
  (has:∀J∈C,J.IsPrime∧P≤J∧image twist P≤J∧dim J=1)
  (hN:(∑J∈C,gdJ J)≤a7k P*ggq P/gc6.c θ)
  (hR:(∑J∈C,hGL J)≤a7k P*ggq P/gc6.c θ)
  (hY : (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*ggq P*ggq P / gc6.c θ)
  (hj:a7k P*ggq P≤668*(142*(1460-668/2)))(hr:0≤ggq P)
  (g:a5j)(s:K)(Γ:Finset K):
  (∑J∈C,((sxz g s Γ J).card:ℚ)) ≤
   (aae.p+1)*a7k P*ggq P/gc6.c θ+7*ggq P^2/gc6.c θ:=by
 have h₀:a7k P*ggq P/gc6.c θ<aae.p:=by
  have hu:=hj
  norm_num[gc6.c,θ,aae.p]
  linarith only[hu]
 have h (J:Ideal R) (h:J∈C):((sxz g s Γ J).card:ℚ) ≤
   aae.p*gdJ J+hGL J+7*hGH J:=by
  obtain⟨hp,_,_,hd⟩:=has J h
  exact cross hp hd ((single_le_sum (f:=hGL)
   (fun j h'=>svL (has j h').2.2.2) h).trans_lt (hR.trans_lt h₀))
   (gic g s Γ J)
 apply(sum_le_sum h).trans
 simp only[sum_add_distrib,←mul_sum,hGH,←sum_div]
 apply(add_le_add (add_le_add (mul_le_mul_of_nonneg_left hN
  (show 0≤aae.p by norm_num[aae.p])) hR)
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY
   (show(0:ℚ)≤88024 by norm_num)) (show(0:ℚ)≤7 by norm_num))).trans
 exact le_of_eq (by ring)
theorem vun.sw2{U:Finset (Ideal R)}(e:vun P F)
  (b:dRW P (image twist P) a U)
  (pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*(∑M∈U,((sxz g s Γ M).card:ℚ)) ≤
   (aae.p+1)*a7k P*(Plane.fee θ (bbh F) (bbi F))*a/Plane.a θ:=by
 rw[mul_sum]
 have h (M:Ideal R) (hm:M∈U):
   a5d (c.L₂*a7k P)*(sxz g s Γ M).card ≤
    (Plane.fee θ (bbh F) (bbi F))/Plane.a θ*(aae.p*hFY M+hF3 M):=by
  obtain⟨hM,h₁,h₂⟩:=b.has M hm
  exact e.agK hM h₂ h₁ (gic g s Γ M) pk ht ((gie ..).trans hΓ) hw
   (fun z hz=>h₀ z (gie _ _ _ _ hz))
 apply(sum_le_sum h).trans
 rw[←mul_sum,sum_add_distrib,←mul_sum]
 have h':=add_le_add (mul_le_mul_of_nonneg_left b.left
  (show 0≤aae.p by norm_num[aae.p])) b.right
 apply(mul_le_mul_of_nonneg_left h' (zero_le_one.trans e.allowed)).trans
 exact le_of_eq (by ring)
end ahk.Geo.srO
end
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable{J M:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
open Finset
open scoped Classical
theorem vun.aPw(e:vun P F)(hi:hDJ P=0)
  {f:lI2}{b:ℕ}(j:m7k P f b a)
  (hj:a7k P*ggq P≤668*(142*(1460-668/2)))(hr:0≤ggq P)
  (hz:On g s P Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*((Γ.card:ℚ) -
   ((aae.p+1)*a7k P*ggq P/gc6.c θ+7*ggq P^2/gc6.c θ)) ≤
   (aae.p+1)*a7k P*(Plane.fee θ (bbh F) (bbi F))*a/Plane.a θ:=by
 have hp:=e.host
 obtain⟨U,hU⟩:=d4M hp e.base hi j
 have hq:=parent hp
 obtain⟨C,hC,covers,hN,hR,hY⟩:=Pairing.aPw hp hq hi ((ss5 hp.size).trans hi)
 rw[ss4 hp.size] at hN hY
 rw[ss3 hp.size] at hR
 have hd:=vup hC hN hR hY hj hr g s Γ
 apply le_trans _ (e.sw2 hU pk ht hΓ hw h₀)
 apply mul_le_mul_of_nonneg_left _ (m7S _)
 have hs:=afs hp e.base pk ht hΓ hz
 have hu:Γ⊆C.biUnion (sxz g s Γ) ∪ U.biUnion (sxz g s Γ):=by
  intro z hzg
  rcases covers (point g s z) (mem_zeroLocus_iff.mpr (hz z hzg))
   (mem_zeroLocus_iff.mpr (hs z hzg)) with ⟨J,hj,hj'⟩|⟨M,h₁,h₂,h₃,h₄,h₅⟩
  · exact mem_union_left _ (mem_biUnion.mpr ⟨J,hj,mem_filter.mpr
     ⟨hzg,mem_zeroLocus_iff.mp hj'⟩⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨M,hU.all M ⟨h₁,sup_le h₂ h₃,h₄⟩,
   mem_filter.mpr ⟨hzg,mem_zeroLocus_iff.mp h₅⟩⟩)
 have hcard:(Γ.card:ℚ)≤(∑J∈C,((sxz g s Γ J).card:ℚ)) +
   (∑M∈U,((sxz g s Γ M).card:ℚ)):=by
  exact_mod_cast (card_le_card hu).trans
   ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
 linarith only[hd,hcard]
theorem vun.charge(e:vun P F)(hi:hDJ P=0)
  {f:lI2}{b:ℕ}(j:m7k P f b a)
  (hj:a7k P*ggq P≤668*(142*(1460-668/2)))(hr:0≤ggq P)
  (hz:On g s P Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ):
  a5d (c.L₂*a7k P)*((Γ.card:ℚ)-(bbh F:ℚ)^2 -
   ((aae.p+1)*a7k P*ggq P/gc6.c θ+7*ggq P^2/gc6.c θ)) ≤
   (aae.p+1)*a7k P*(Plane.fee θ (bbh F) (bbi F))*a/Plane.a θ:=by
 let Λ:=srO.dUv P g s Γ
 have hs:Γ \ Λ⊆Γ:=sdiff_subset
 apply le_trans _ (e.aPw hi j hj hr (fun z hx=>hz z (hs hx)) pk ht (hs.trans hΓ) hw ?_)
 · apply mul_le_mul_of_nonneg_left _ (m7S _)
   refine sub_le_sub ?_ le_rfl
   have hh:(Γ.card:ℚ)≤((Γ \ Λ).card:ℚ)+Λ.card:=by
    exact_mod_cast (card_le_card (show Γ⊆(Γ \ Λ) ∪ Λ by
     intro z hz;by_cases hu:z∈Λ<;>simp[hu,hz])).trans (card_union_le _ _)
   exact sub_le_iff_le_add.mpr (hh.trans (add_le_add_right (e.dUv pk ht hΓ) _))
 intro z hz J hj hd hl he hn hu hst
 exact(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,J,hj,hd,hl,he,hn,hst,hu⟩)
end ahk.Geo.srO
end
end
section
/-! Narrow k=14 graphs use G ≤ 2.97 and the 76142 trim on v < 11.
    Eliminate v by a quartic inequality uniform for 1 ≤ G ≤ 2.97. -/
noncomputable section
namespace ahk.Geo.srO.kRF
open ahk.Dual
def agx(v:ℚ):=7188/1000000*v+2906/100000
def cap(g v:ℚ):=g*agx v
def agd(g v:ℚ):=
 303/10000*g/2*cap g v-1271/1000000*v^3*(cap g v-303/10000*v)
theorem quartic{v:ℚ}(hv:0≤v):0≤agd (297/100) v:=by
 rw[show agd (297/100) v =
  (v-339/50)^2*(284438361/25000000000000*v^2+
   6965882001/156250000000000*v+5095003088943/62500000000000000)+
   26008002247743/1562500000000000000*v+
   21270995812456497/156250000000000000000 by unfold agd cap agx;ring]
 positivity
theorem balance{g v:ℚ}(hg:g≤297/100)(hv:0≤v):0≤agd g v:=by
 have hp:0≤agx v:=by unfold agx;positivity
 rcases le_total v (21/5) with h|h
 · have hh:v^2*agx v≤(21/5)^2*agx (21/5):=by
    exact mul_le_mul (pow_le_pow_left₀ hv h 2) (by unfold agx;linarith only[h]) hp (sq_nonneg _)
   have hh':0≤303/10000-1271/1000000*v^2*agx v/(2*(303/10000)):=by
    norm_num[agx] at hh ⊢;linarith only[hh]
   rw[show agd g v =
    303/10000/2*agx v*(g-1271/1000000*v^3/(303/10000))^2 +
    1271/1000000*v^4*(303/10000-1271/1000000*v^2*agx v/(2*(303/10000))) by
     unfold agd cap;ring]
   positivity
 have h₀:0≤1271/1000000*v^3-303/10000/2*(g+297/100):=by
  linarith only[hg,pow_le_pow_left₀ (by norm_num:(0:ℚ)≤21/5) h 3]
 have h₁:=mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hg)) h₀
 have h₂:=quartic hv
 unfold agd cap at h₂ ⊢
 linarith only[h₁,h₂]
theorem aid{g v n z:ℚ}(h₀:1≤g)(hg:g≤297/100)(hv:0≤v)
  (hn:0≤n)(hz:0≤z)(hc:v<11→n≤1271/1000000*v^3)
  (hu:n*v≤cap g v*z):n≤303/10000*(z+g/2):=by
 have hpos:=zero_lt_one.trans_le h₀
 have hp:0<cap g v:=by unfold cap agx;positivity
 rcases le_or_gt 11 v with hv'|hv'
 · have hcap:cap g v≤303/10000*v:=by
    have h:0≤agx v:=by unfold agx;positivity
    unfold cap
    apply le_trans (mul_le_mul_of_nonneg_right hg h)
    unfold agx;linarith only[hv']
   apply le_of_mul_le_mul_right _ (by linarith only[hv']:0<v)
   linarith only[hu,mul_le_mul_of_nonneg_right hcap hz,mul_nonneg hpos.le hv]
 by_contra! hgt
 have h₄:303/10000*g/2*cap g v<n*(cap g v-303/10000*v):=by
  linarith only[hu,mul_lt_mul_of_pos_right hgt hp]
 have h₅:0≤cap g v-303/10000*v:=by
  by_contra! h₆
  exact(not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn h₆.le))
   ((show 0<303/10000*g/2*cap g v by positivity).trans h₄)
 have hh:=balance hg hv
 unfold agd at hh
 linarith only[h₄,mul_le_mul_of_nonneg_right (hc hv') h₅,hh]
end ahk.Geo.srO.kRF
end
end
section
/-! Reverse charges with the physical cap A=4000000/88024.  The old
    DormantBill72 is applied to an auxiliary entry having the actual index. -/
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.kRF
open ahk.Dual ahk.Geo ahk.Geo.baE ahk.aae ahk.Plane ahk.gc6
open Section.h5m
def vuM:=4*(4000000/88024:ℚ)
def shadow(r:Entry)(J:ℚ):Entry:={r with J:=r.G/2+J/(4*hDi.A)}
variable{r:Entry}{J z:ℚ}{law:af2}
theorem vuC(r:Entry)(J:ℚ):(shadow r J).swv=J:=by
 norm_num[Entry.swv,shadow,hDi.A]
<;>ring
structure Reverse(r:Entry) (J:ℚ):Prop where
 degree:0≤r.G
 afs:0≤r.N
 abu:r.G/2≤r.J
 pos:0≤J
 upper:J≤vuM*(r.J-r.G/2)
theorem Reverse.kDm(q:Reverse r J):srU (shadow r J):=by
 refine⟨q.degree,q.afs,?_⟩
 exact le_add_of_nonneg_right (div_nonneg q.pos (by norm_num[hDi.A]))
theorem vuE.linear(h:vuE law)(hg:0≤r.G)(hu:J≤vuM*z)
  (hz:0≤z):(aae.p+1)*J*r.G/c θ≤val law.tax.d₁*r.G*z*scale:=by
 have hi:(aae.p+1)*vuM/c θ≤val law.tax.d₁*scale:=by
  exact le_trans (by norm_num[aae.p,vuM,c,θ,val,unit,rat,scale])
   (mul_le_mul_of_nonneg_right (val_le.mpr h.2.1) gj8.le)
 have ht:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu
  (show 0≤aae.p+1 by norm_num[aae.p])) (gc6.hGw Dual.slope).le
 simp only[div_eq_mul_inv] at hi ht ⊢
 linarith only[mul_le_mul_of_nonneg_right hi (mul_nonneg hg hz),
  mul_le_mul_of_nonneg_right ht hg]
theorem vuE.quartic(h:vuE law)(g:ℚ)(hu:J≤vuM*z)
  (hj:0≤J)(hz:0≤z):
  gip.sxi 65000*((aae.p+1)*g^2*J/a θ)^3 ≤
   (val law.tax.d₂*scale)^4*(g^2*z)^3:=by
 have hi:gip.sxi 65000*((aae.p+1)*vuM/a θ)^3≤(val law.tax.d₂*scale)^4:=by
  apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (gcn _) gj8.le)
   (mul_le_mul_of_nonneg_right (val_le.mpr h.2.2) gj8.le) 4)
  norm_num[gip.sxi,V,aae.p,vuM,a,θ,val,unit,rat,scale]
 have h₀:0≤(aae.p+1)*g^2:=mul_nonneg (by norm_num[aae.p]) (sq_nonneg _)
 have hc:0≤gip.sxi 65000:=by norm_num[gip.sxi,V]
 apply(mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (div_nonneg (mul_nonneg h₀ hj) Dual.slope.ap.le)
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu h₀) Dual.slope.ap.le) 3) hc).trans
 simp only[div_eq_mul_inv] at hi ⊢
 linarith only[mul_le_mul_of_nonneg_right hi (pow_nonneg (mul_nonneg (sq_nonneg g) hz) 3)]
theorem vuE.pay(cost:vuE law)(hc:Reverse r J)
  (h:srM 65000 phase (shadow r J)):law.gaZ r:=by
 obtain⟨M,hm,hN,hM⟩:=h
 rw[vuC] at hN hM
 change r.N*scale≤(aae.p+1)*J*r.G/c θ+M at hN
 change M^4*a5d (phase.L₂*r.G)^3≤gip.sxi 65000*((aae.p+1)*r.G^2*J/a θ)^3 at hM
 intro x hx y hy hu v hv hv'
 have h₀:=sub_nonneg.mpr hc.abu
 have hx':=hc.degree.trans hx
 have hy':=h₀.trans hy
 have h₁:=mul_le_mul hx hy h₀ hx'
 have h₂:=mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
 have h₃:=hM.trans (cost.quartic r.G hc.upper hc.pos h₀)
 have h₄:=m7e (mul_le_mul
  (show(phase.L₂:ℚ)≤law.tax.L₂ from Nat.cast_le.mpr cost.1) hx hc.degree (Nat.cast_nonneg _))
 have h₅:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
 have h₆:=h₅.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
 rw[div_pow] at hv'
 have h₇:=(div_le_iff₀ (pow_pos hu 3)).mp hv'
 have hv₀:=gcn law.tax.d₂
 have hs:=gj8
 have h₈:M≤val law.tax.d₂*v*scale:=by
  by_contra! hlt
  have h₉:=pow_lt_pow_left₀ hlt (by positivity) (show 4≠(0:ℕ) by decide)
  linarith only[h₆,mul_le_mul_of_nonneg_left h₇ (show 0≤(val law.tax.d₂*scale)^4 by positivity),
   mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
 apply le_of_mul_le_mul_right _ hs
 linarith only[hN,cost.linear hc.degree hc.upper h₀,h₈,
  mul_le_mul_of_nonneg_left h₁ (mul_nonneg (gcn law.tax.d₁) hs.le)]
theorem Reverse.low(q:Reverse r J){u v f:ℚ}
  (b:srO.srN 65000 phase (shadow r J) u v f)
  (trim:v<11→ r.N≤1271/1000000*v^3)
  (h₁:1≤r.G)(hg:r.G≤297/100)(hr:f≤1+4*θ):r.N≤val 3030000*r.J:=by
 have hi:a5d (phase.L₂*r.G)=10/89:=by
  apply le_antisymm (min_le_left _ _)
  apply le_trans _ (m7e (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg phase.L₂)))
  norm_num[phase,a5d,min_def,max_def]
 have h₂:=mul_le_mul_of_nonneg_right b.aPw b.static
 rw[div_mul_eq_mul_div,mul_assoc _ u v,←b.product,vuC] at h₂
 simp only[shadow,hi] at h₂
 have hz:=sub_nonneg.mpr q.abu
 have h₃:r.N*v≤ srO.kRF.cap r.G v*(r.J-r.G/2):=by
  have h₄:=mul_le_mul_of_nonneg_left q.upper q.degree
  have h₅:=mul_le_mul_of_nonneg_right h₄ b.static
  have h₆:=mul_le_mul_of_nonneg_right hr (mul_nonneg q.degree q.pos)
  norm_num[aae.scale,aae.p,vuM,θ,gc6.c,Plane.a,srO.kRF.cap,srO.kRF.agx] at h₂ h₄ h₆ ⊢
  unfold vuM at h₅
  linarith only[h₂,h₄,h₅,h₆,mul_nonneg q.degree hz,mul_nonneg (mul_nonneg q.degree b.static) hz]
 have h₄:=srO.kRF.aid h₁ hg b.static q.afs hz trim h₃
 rw[sub_add_cancel] at h₄
 exact h₄.trans_eq (by norm_num[val,unit,rat])
end ahk.Certificate.a9e.a9c.aAy.kRF
end
end
section
/-! Echo estimates in the new physical width. No rounded upper bound on H
    occurs in the incidence step. Only J and its reserved sample budget enter. -/
noncomputable section
namespace ahk.Geo.baE.gip
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Height
variable{g:a5j}{s:K}{t Γ:Finset K}{h:ℕ}
theorem vuB(p:Agreement g s t h)(ht:264940000000000000=t.card)
  (hh:nku h)(h₁:h≤1144)
  {F:R}(hp:Prime F)(hf:Fixed F)(hc:owe slots F<11)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) F=0):
  (Γ.card:ℚ)≤nVi 76142*owe slots F^3:=by
 obtain⟨D,hD,rfl,hw⟩:=pxB (a:=76142) p ht (.inl ⟨by omega,rfl⟩)
 obtain⟨f,rfl⟩:=hf.pxk
 exact rUw hD hs hw hc hp p hh hz
end ahk.Geo.baE.gip
namespace ahk.Certificate.a9e.Section.h5m
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
open ahk.Height aAy.kRF
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}{H:Raw}
structure nyM(r:Entry) (P:Ideal R) (Γ:Finset K):Prop where
 abu:r.G/2≤r.J
 last:r.J≤750
 upper:ggq P≤4*(4000000/88024)*(r.J-r.G/2)
 aK5:r.N*f8Q.scale+4000000000*r.J≤Γ.card
variable(q:h5m g w t Γ h P r ρ)
include q
theorem vuz(hk:nyM r P Γ)
  (hv:dim (ggH P)=3)(p:baC P F 1)(ha:1≤bbf F)
  (hb:bbg F=0)(hy:1≤bbi F)(v:bay P F H):
  srO.vun P F∧aAy.kRF.Reverse r (ggq P) ∧
  a7k P*ggq P≤668*(142*(1460-668/2)):=by
 have hg:0≤r.G:=(hDI q.parent).trans q.size.le
 have hn:0≤ggq P:=by
  apply le_trans _ (p.h5y q.parent.prime q.parent.size hv)
  norm_num[θ]
 have hj:a7k P*ggq P≤668*(142*(1460-668/2)):=by
  rw[q.size]
  have hm:=mul_le_mul_of_nonneg_left hk.upper hg
  linarith only[hm,mul_le_mul_of_nonneg_left hk.last hg,sq_nonneg (r.G-750)]
 have hx:(bbh F:ℚ)≤61/20*a7k P:=by
  have he:=p.hJt q.parent.size
  norm_num[Plane.fee,θ] at he
  linarith only[he,Nat.cast_nonneg (α:=ℚ) (bbi F),hDI q.parent]
 have hx':(bbh F:ℚ)≤4600:=by linarith only[hx,q.size,hk.last,hk.abu]
 exact⟨⟨q.parent,srO.aoV q.parent p v hb,hv,p,ha,hb,hy,by exact_mod_cast hx',
  by linarith only[mul_le_mul_of_nonneg_right hx hn,hj]⟩,
  ⟨hg,q.nonneg,hk.abu,hn,hk.upper⟩,hj⟩
theorem vuA(total:264940000000000000=t.card)
  (hl:1097≤h)(hh:h≤1144)(hk:nyM r P Γ)
  (e:srO.vun P F)(v:bay P F H)
  (hjg:a7k P*ggq P≤668*(142*(1460-668/2))):
  ∃i j,srO.srN 65000 phase (shadow r (ggq P)) i j (Plane.fee θ (bbh F) (bbi F)) ∧
   (j<11→ r.N≤1271/1000000*j^3):=by
 have hi:hDJ P=0:=by
  have h₀:=e.law.nkV e.host
  rw[e.second,Nat.cast_zero,zero_mul] at h₀
  exact(mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt e.first))
 have hr:0<ggq P:=(mul_pos (show 0<2*θ-θ^2 by norm_num[θ])
  (mul_pos (show(0:ℚ)<(↑(1:ℕ):ℚ) by norm_num)
   (show(0:ℚ)<bbf F by exact_mod_cast e.first))).trans_le (e.law.h5y e.host.prime e.host.size e.plane)
 have hg:=(hDI q.parent).trans q.size.le
 have hg':r.G≤1500:=by linarith only[hk.abu,hk.last]
 have hJ:0≤r.J:=by linarith only[hg,hk.abu]
 have hm:ggq P≤182*r.J:=by linarith only[hk.upper,hg,hJ]
 have hj:ggq P≤136500:=by linarith only[hm,hk.last]
 have count:r.N*f8Q.scale≤Γ.card:=by linarith only[hk.aK5,hJ]
 have span:nku h:=⟨hl,by omega⟩
 obtain⟨f,i,j,A,k,he⟩:=suk e.host v.graph
 have hs:0≤owe slots (pxe f):=pvx ..
 have h₁:1≤j:=by
  by_contra! h'
  rw[k.ssY,show j=0 by omega,Nat.cast_zero,zero_mul] at hr
  exact lt_irrefl _ hr
 have h₂:owe slots (pxe f)≤247000:=by
  rw[k.ssY] at hj
  exact((le_mul_of_one_le_left hs (show 1≤(j:ℚ) by exact_mod_cast h₁)).trans hj).trans (by norm_num)
 have trim (hsmall:owe slots (pxe f)<11):
   r.N≤1271/1000000*owe slots (pxe f)^3:=by
  have h₀:=gip.vuB q.data total span hh k.prime (nkx _) hsmall q.subset
   (fun z hz=>q.cover z hz _ k.mem)
  have hb:gip.nVi 76142≤1271/1000000*aae.scale:=by
   norm_num[gip.nVi,V,aae.scale]
  have h₁:=(count.trans h₀).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3))
  apply le_of_mul_le_mul_right _ aae.gj8
  rw[mul_right_comm (1271/1000000:ℚ)]
  exact h₁
 refine⟨j,_,⟨e.agx.trans q.size.le,hs,Nat.cast_nonneg _,
  (vuC r _).trans k.ssY,?_,?_,?_⟩,trim⟩
 · exact count.trans (gip.suS (.inr ⟨rfl,by omega⟩) e.host k he (nkU k e.law e.first) h₂
    q.data span.high q.subset q.cover)
 · intro hsmall
   exact(trim hsmall).trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hs _))
 have ha:=e.charge hi k hjg hr.le q.cover q.data (arY hl hh) q.subset
  (by norm_num[phase,Plane.a,θ])
 rw[q.size] at ha
 rw[vuC]
 simp only[shadow]
 apply le_trans _ ha
 apply mul_le_mul_of_nonneg_left _ (m7S _)
 have hx:(bbh F:ℚ)≤61/20*r.G:=by
  have h:=e.agx.trans q.size.le
  norm_num[Plane.fee,θ] at h
  linarith only[h,Nat.cast_nonneg (α:=ℚ) (bbi F),hg]
 have hx':=mul_le_mul hx (hx.trans (mul_le_mul_of_nonneg_left hg' (by norm_num)))
  (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hg)
 have hj':=mul_le_mul hm hj hr.le (hr.le.trans hm)
 have hres:=hk.aK5
 norm_num[gc6.c,θ,f8Q.scale,aae.scale] at hres ⊢
 linarith only[hx',hj',hres,hk.abu,hJ]
end ahk.Certificate.a9e.Section.h5m
end
end
section
/-! k=13 and k=14 routing using the unrounded geometric indices.
    The k=13 narrow exception is kept separate from the graph estimate. -/
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.Flow ahk.Dual a9c
open scoped Classical
namespace a9c.aAy.kRF
structure hJL(law:af2) (P:Ideal R) (r:Entry) (k:ℕ):Prop where
 gbX:Profile law r k
 full:m8z .full P
 minimum:2≤r.G
 fixed:rP4 P
 size:a7k P=r.G
variable{C:ℕ}{N:Net Ω (Fin 5)}{i j:Bin}{ak5:f8P}
 {E ρ:ℚ}{g:a5j}{w:K}{t:Finset K}
 {e:Entry}{c:Children N C i j}{k:ℕ}
 {u:Batch c g w t E e}{P:Ideal R}{sc:gil.Score}{s:Script}
theorem hJL.nks(z:hJL ak5.ag9.law P e k)
  (v:hGj u ak5 P ρ):m8A ak5.ag9.law e:=
 v.aaS z.fixed z.size
theorem hJL.kRt(z:hJL ak5.ag9.law P e k)(hw:kSb ak5.ag9 sc k s)
  (h:gil.f8O ak5.ag9 e)(hc:Section.idn ak5 (Section.hEJ e .full))
  (v:hGj u ak5 P ρ):gil.gij sc (Section.hEJ e .full) e.G:=
 kRF.kRt h z.gbX hc (z.nks v) z.minimum hw
end a9c.aAy.kRF
namespace Section.h5m
open ahk.Geo.baE aAy.kRF
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}{H:Raw}
variable{b:ℕ}{law:af2}
variable(q:h5m g w t Γ h P r ρ)
include q
theorem vuI{k:ℕ}(hprof:aAy.kRF.Profile law r k)
  (p:baC P F d)(hy:1≤bbi F)(v:bay P F H)
  (hmajor:¬ (bbi F=1∧bbh F≤5)):
  aAy.kRF.hJL law P r k:=by
 have hfull:2≤bbi F∨(1≤bbi F∧6≤bbh F):=by omega
 have hmin:2≤r.G:=by
  have hfee:=(p.hJt q.parent.size).trans q.size.le
  rcases hfull with hy'|⟨hy',hx⟩
  · exact(show(2:ℚ)≤bbi F by exact_mod_cast hy').trans
     ((Dual.slope.gdq (by exact_mod_cast p.xy)).trans hfee)
  have hy'':(1:ℚ)≤bbi F:=by exact_mod_cast hy'
  have hx':(6:ℚ)≤bbh F:=by exact_mod_cast hx
  norm_num[Plane.fee,θ] at hfee
  linarith only[hfee,hx',hy'']
 exact⟨hprof,p.full (by omega),hmin,
  ⟨F,_,_,_,d,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.akE⟩,q.size⟩
theorem vur(pc:vuq b law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hy:1≤bbi F)(v:bay P F H)
  (hl:1097≤h)(hh:h≤1144)
  (hmajor:¬ (bbi F=1∧bbh F≤5))
  (hJ:ggq P≤4*(4000000/88024)*(1200-r.G/2)):
  aAy.kRF.hJL law P r 13:=by
 obtain⟨hi,hu,hg,_,_,he⟩:=q.uaq hv p hb hJ
 have hx₀:bbh F<bb9:=by
  have hx:=(ggw q.parent.size p).trans
   (ggr p q.parent.size (q.size.le.trans hg))
  exact_mod_cast hx.trans_lt (show(3400:ℚ)/θ<bb9 by norm_num[θ,bb9])
 have h₀:1/2≤hDJ P:=by
  have ht:=sv2 q.parent hv p
  have h₁:(1:ℚ)≤bbg F:=by exact_mod_cast hb
  norm_num[Plane.a,θ] at ht
  linarith only[ht,h₁]
 have hc:=vuw (by omega) hx₀ q.parent hv p hy hb v.graph v.lift hi hu
  q.data ⟨hl,by omega⟩ q.subset q.cover
 rw[q.size] at hc
 have hrate:=pc.pay hρ (zero_lt_one.trans_le ((p.one_le q.parent.size hy).trans q.size.le))
  q.front h₀ q.first (by linarith only[he,hc])
 exact q.vuI ⟨Or.inl rfl,fun _=>hrate,by intro;omega⟩ p hy v hmajor
theorem nkJ(pc:vuE law)(total:264940000000000000=t.card)
  (hv:dim (ggH P)=3)(p:baC P F d)(ha:1≤bbf F)
  (hb:bbg F=0)(hy:1≤bbi F)(v:bay P F H)
  (hl:1097≤h)(hh:h≤1144)(hk:nyM r P Γ)(wide:val 3030000*r.J<r.N):
  aAy.kRF.hJL law P r 14:=by
 obtain rfl:=Pin.suq q.parent p v hy
 obtain⟨e,hrev,hprod⟩:=q.vuz hk hv p ha hb hy v
 obtain⟨i,j,hdues,trim⟩:=q.vuA total hl hh hk e v hprod
 have hmajor:¬ (bbi F=1∧bbh F≤5):=by
  rintro ⟨hy',hx⟩
  have hd:=(e.one.trans q.size.le)
  have hg:=q.size.ge.trans (Pin.srR q.parent p v hy' hx)
  have hx':(bbh F:ℚ)≤5:=by exact_mod_cast hx
  refine not_lt_of_ge (hrev.low hdues trim hd hg ?_) wide
  norm_num[Plane.fee,θ,hy']
  linarith only[hx']
 exact q.vuI ⟨Or.inr rfl,by intro;omega,fun _=>pc.pay hrev (hdues.aav hrev.kDm)⟩
  p hy v hmajor
end Section.h5m
end ahk.Certificate.a9e
end
end
section
/-! Proper affine cuts for a finite list of components.  The stated price
    is their total ordinary degree, counting the list multiplicities. -/
noncomputable section
namespace ahk.Geo.Pin.vuh
open baw baw.baA abk.Geometry Finset baE Flow MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "std" => standard (Fin 5) Ω
local notation "v" => MvPolynomial.X
variable{L:List (Ideal R)}{P:Ideal R}{f:R}{n d:ℕ}{Γ:Finset K}
def pure(L:List (Ideal R))(n:ℕ):= ∀J∈L,J.IsPrime∧dim J=n
def weight(L:List (Ideal R))(n:ℕ):=
 (L.map (fun J=>mixed J (List.replicate n std))).sum
def kuN(L:List (Ideal R))(x:Fin 5→Ω):=
 ∃J∈L,x∈zeroLocus Ω J
theorem vum(hp:pure L (n+1))(ha:∀J∈L,J.IsPrime→f∉J)
  (hd:f.totalDegree≤d):
  ∃V,pure V n∧weight V n≤(d:ℚ)*weight L (n+1) ∧
   ∀x,kuN L x→aeval x f=0→kuN V x:=by
 induction L with
 | nil=>exact⟨[],by simp[pure],by simp[weight],by simp[kuN]⟩
 | cons J L ih=>
  obtain⟨hj,hj'⟩:=hp J (.head _)
  have hn:=ha J (.head _) hj
  obtain⟨A,hA⟩:=gds hj hn hj'
  obtain⟨B,hB,hc,hx⟩:=ih (fun I hi=>hp I (.tail _ hi)) (fun I hi=>ha I (.tail _ hi))
  refine⟨A++B,?_,?_,?_⟩
  · intro I hi
    rcases List.mem_append.mp hi with hi|hi
    · exact⟨(hA.has I hi).1,(hA.has I hi).2.2.2⟩
    exact hB I hi
  · have hstd:=ptD (Fin 5) Ω
    have hrep:=hEW.replicate hstd n
    have hn':=List.length_replicate (α:=System) (n:=n) (a:=std)
    have hh:=hA.ptj _ _ hrep hn' (hstd.pow d) (by rwa[rPD,mem_restrictTotalDegree])
    rw[hJv hrep (by rw[hn'];exact hj'.le) hstd] at hh
    simp only[weight,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (by rw[List.replicate_succ];exact hh) hc
  · rintro x ⟨I,hI,hi⟩ he
    rcases List.mem_cons.mp hI with rfl|hm
    · obtain⟨W,hW,hW'⟩:=stg hA hj hj' hn (RingHom.ker_isPrime (aeval x))
       (fun _ h=>hi _ h) he
      exact⟨W,List.mem_append_left B hW,fun _ h=>hW' h⟩
    obtain⟨W,hW,hW'⟩:=hx x ⟨I,hm,hi⟩ he
    exact⟨W,List.mem_append_right A hW,hW'⟩
theorem coordinate(hp:pure L (n+1)){i:Fin 5}{a:Ω}
  (ha:∀J∈L,J.IsPrime→v i-C a∉J):
  ∃V,pure V n∧weight V n≤weight L (n+1) ∧
   ∀x,kuN L x→x i=a→kuN V x:=by
 have hd:(v i-C a:R).totalDegree≤1:=
  (totalDegree_sub _ _).trans (by simp)
 obtain⟨V,hV,hs,ht⟩:=vum hp ha hd
 exact⟨V,hV,by simpa using hs,fun x hx he=>
  ht x hx (by rw[map_sub,aeval_X,aeval_C,he];exact sub_self a)⟩
theorem ugn(hp:pure L (n+1))(i:Fin 5):
  ∃a:Ω, ∃V,pure V n∧weight V n≤weight L (n+1) ∧
   ∀x,kuN L x→x i=a→kuN V x:=by
 let pick (J:Ideal R):=if h:∃a:Ω,v i-C a∈J then h.choose else 0
 obtain⟨a,ha⟩:=Infinite.exists_notMem_finset (L.toFinset.image pick)
 refine⟨a,coordinate hp ?_⟩
 intro J hj hJ hv
 have he:∃c:Ω,v i-C c∈J:=⟨a,hv⟩
 have hh:v i-C (pick J)∈J:=by unfold pick;rw[dif_pos he];exact he.choose_spec
 have hz:C (pick J-a)∈J:=by
  rw[map_sub]
  convert J.sub_mem hv hh using 1
  ring
 have hu:pick J=a:=by
  by_contra hn
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ hz ((isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr hn)).map _))
 exact ha (Finset.mem_image.mpr ⟨J,List.mem_toFinset.mpr hj,hu⟩)
theorem aid(hp:pure L 0){x:K→Fin 5→Ω}(hi:Set.InjOn x ↑Γ)
  (hm:∀z∈Γ,kuN L (x z)):(Γ.card:ℚ)≤weight L 0:=by
 let part:=fun J:Ideal R=>Γ.filter fun z=>x z∈zeroLocus Ω J
 have hc (z) (h:z∈Γ):∃J∈L,z∈part J:=by
  obtain⟨J,hJ,h₀⟩:=hm z h
  exact⟨J,hJ,mem_filter.mpr ⟨h,h₀⟩⟩
 have hh:(1:ℚ)*Γ.card≤weight L 0:=by
  apply su5 hc (by norm_num:(0:ℚ)≤1)
  intro J hJ
  rw[one_mul]
  obtain⟨p,h⟩:=hp J hJ
  have hs:part J⊆Γ:=filter_subset _ _
  exact(rTN (x:=x) p h (fun _ hz=>(mem_filter.mp hz).2)).trans
   (r5s p h (hi.mono hs))
 simpa using hh
theorem vul{F:R}(h:Prime F):dim (Ideal.span {F})=4:=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h
 have h₀:dim (⊥ : Ideal R)=4+1:=by rw[pwB,Fintype.card_fin]
 have hn:F∉(⊥ : Ideal R):=h.ne_zero
 have ht:dim (Ideal.span {F})≤4:=by
  simpa using (NZ.bot h.ne_zero).aFO (n:=4) h₀.le
 obtain⟨A,hA⟩:=gds (inferInstance:(⊥ : Ideal R).IsPrime) hn h₀
 obtain⟨J,hJ,hJ'⟩:=stg hA (by infer_instance) h₀ hn hp bot_le (Ideal.mem_span_singleton_self _)
 obtain⟨h₁,_,h₂,h₃⟩:=hA.has J hJ
 rw[hJX hp h₁.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h₂))
  (ht.trans h₃.ge)]
 exact h₃
theorem pair{F D:R}(hf:Prime F)(hd:¬F∣D):
  ∃L,pure L 3∧weight L 3≤(D.totalDegree:ℚ)*F.totalDegree ∧
   ∀x,aeval x F=0→aeval x D=0→kuN L x:=by
 let J:=Ideal.span {F}
 have hj:dim J=4:=vul hf
 have hL:pure [J] (3+1):=by
  intro I hi
  obtain rfl:=List.mem_singleton.mp hi
  exact⟨Ideal.isPrime_span_singleton_of_prime hf,hj⟩
 have ha:∀I∈[J],I.IsPrime→D∉I:=by
  intro I hi _
  rw[List.mem_singleton.mp hi]
  exact fun h=>hd (Ideal.mem_span_singleton.mp h)
 obtain⟨L,hl,hb,hx⟩:=vum hL ha (le_refl _)
 have hw:weight [J] (3+1)=F.totalDegree:=by
  have h:=ifC J
  rw[deg,hj,show J=_ from rfl,affineDegree_span_singleton hf.ne_zero] at h
  simpa[weight,J] using h
 rw[hw] at hb
 refine⟨L,hl,hb,fun x h h'=>hx x ⟨J,.head _,?_⟩ h'⟩
 intro f hu
 obtain⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hu
 rw[map_mul,h,zero_mul]
end ahk.Geo.Pin.vuh
end
end
section
/-! Proper affine cuts for a finite list of components.  The stated price
    is their total ordinary degree, counting the list multiplicities. -/
noncomputable section
namespace ahk.Geo.Pin.vuh
open baw baw.baA abk.Geometry Finset baE Flow MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "std" => standard (Fin 5) Ω
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{F:R}{d:ℕ}{H:Raw}{Γ:Finset K}
theorem vui(F:R):F.totalDegree≤bbh F+bbf F+bbg F:=by
 rw[totalDegree]
 apply Finset.sup_le
 intro a ha
 rw[Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_five]
 have hh:a 0+a 1+a 2≤bbh F:=Finset.le_sup (f:=fsQ slots) ha
 exact Nat.add_le_add (Nat.add_le_add hh (monomial_le_degreeOf 3 ha))
  (monomial_le_degreeOf 4 ha)
theorem derivative(hy:bbi F=1):pderiv 1 F≠0∧ ¬ F∣pderiv 1 F:=by
 change degreeOf 1 F=1 at hy
 have hn:pderiv 1 F≠0:=pderiv_ne_zero_of_natCast_ne_zero 1 F (by rw[hy];simp)
 refine⟨hn,fun h=> ?_⟩
 have hh:=(syc 1 h hn).trans (degreeOf_pderiv_le_sub_one _ _)
 omega
private theorem dK9{a:Fin 5 →₀ ℕ}(c:Ω)
  (h1:a 1≤1)(h2:a 2=0){x y:Fin 5→Ω}
  (h₀:y 0=x 0)(h₃:y 3=x 3)(h₄:y 4=x 4):
  let t:=monomial a c
  aeval y t=aeval x t+(y 1-x 1)*aeval x (pderiv 1 t) ∧
  aeval y (pderiv 1 t)=aeval x (pderiv 1 t):=by
 dsimp only
 rw[pderiv_monomial]
 simp[aeval_monomial,Fin.prod_univ_five,
  Finsupp.tsub_apply,Finsupp.single_apply,h₀,h₃,h₄,h2]
 rcases (show a 1=0∨a 1=1 by omega) with h|h<;>norm_num[h]<;>ring
theorem parallel(p:baC P F d)(hy:bbi F=1){x y:Fin 5→Ω}
  (h₀:y 0=x 0)(h₃:y 3=x 3)(h₄:y 4=x 4)
  (hx:aeval x F=0)(hd:aeval x (pderiv 1 F)=0):
  aeval y F=0∧aeval y (pderiv 1 F)=0:=by
 have h (a) (ha:a∈F.support):=dK9 (F.coeff a)
  ((monomial_le_degreeOf 1 ha).trans hy.le)
  (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 ha).trans p.free.le)) h₀ h₃ h₄
 constructor
 · suffices aeval y F=aeval x F+(y 1-x 1)*aeval x (pderiv 1 F) by
    rwa[hx,hd,mul_zero,add_zero] at this
   rw[F.as_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum,←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun a ha=>(h a ha).1
 · rw[←hd,F.as_sum,map_sum,map_sum,map_sum]
   exact Finset.sum_congr rfl fun a ha=>(h a ha).2
theorem scy(w:bay P F H){x:Fin 5→Ω}
  (he:aeval x (bb4 (Flow.slope H))=0):aeval x (pderiv 1 F)=0:=by
 obtain⟨c,hc,h⟩:=w.lift.dS9 w.dS9
 have heq:bb4 (Flow.slope H)=2*pderiv 1 (bb4 H):=by
  rw[Flow.slope,map_mul,map_ofNat,bb4,pderiv_map]
 rw[heq,h,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,map_mul,map_ofNat,aeval_C] at he
 have hn:(2:Ω)≠0:=by
  simpa using (nmx (n:=2) (by decide) (by decide))
 exact(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).resolve_left hc
end ahk.Geo.Pin.vuh
end
end
section
/-! Proper affine cuts for a finite list of components.  The stated price
    is their total ordinary degree, counting the list multiplicities. -/
noncomputable section
namespace ahk.Geo.Pin.vuh
open baw baw.baA abk.Geometry Finset baE Flow MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "std" => standard (Fin 5) Ω
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{F:R}{d:ℕ}{H:Raw}{Γ:Finset K}
theorem agx(p:baC P F d)(w:bay P F H)
  (hy:bbi F=1):
  ∃bad:Finset Ω, ∀c∉bad, ∀{Γ:Finset K} (x:K→Fin 5→Ω),
   Set.InjOn (fun z=>x z 0) (↑Γ) →
   (∀z∈Γ,x z 3=c)→(∀z∈Γ,x z∈zeroLocus Ω P) →
   (∀z∈Γ,aeval (x z) (bb4 (Flow.slope H))=0) →
   (Γ.card:ℚ)≤(F.totalDegree:ℚ)^2:=by
 obtain⟨hn,hnd⟩:=derivative hy
 obtain⟨L,hL,hb,hit⟩:=pair p.prime hnd
 obtain⟨bad,hbad⟩:=ssB L
 refine⟨bad,fun c hc Γ x hi hx hz he=> ?_⟩
 obtain⟨V,hV,hv,hv'⟩:=coordinate hL (hbad c hc)
 obtain⟨a,W,hW,hw,hw'⟩:=ugn hV 1
 obtain⟨b,U,hU,hu,hu'⟩:=ugn hW 2
 let y (z:K) (i:Fin 5):=if i=1 then a else if i=2 then b else x z i
 have hm:∀z∈Γ,kuN U (y z):=by
  intro z h
  have hf:F∈P:=(p.test F p.free).mpr dvd_rfl
  obtain⟨h₀,h₁⟩:=parallel (x:=x z) (y:=y z) p hy rfl rfl rfl
   (show aeval (x z) F=0 from hz z h _ hf) (scy w (he z h))
  exact hu' _ (hw' _ (hv' _ (hit _ h₀ h₁) (hx z h)) rfl) rfl
 have hin:Set.InjOn y ↑Γ:=fun _ h _ h' e=>hi h h' (congrFun e 0)
 apply(aid hU hin hm).trans (hu.trans (hw.trans (hv.trans (hb.trans _))))
 rw[pow_two]
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast (kfc hn).le)
   (Nat.cast_nonneg _)
end ahk.Geo.Pin.vuh
end
end
section
/-! The Y-linear branch of Pin.slice_price72 uses two free coordinates. -/
noncomputable section
namespace ahk.Geo.Pin
open abk.Geometry MvPolynomial Flow baE Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{g:a5j}{s:K}{c:Dual.Phase}{D:System}{M:ℚ}
local notation "B₁" => frame 1 1
variable{L:List (Ideal R)}{A:System}{u:Ω}
variable{d:ℕ}{H:Raw}
variable{r:dVZ}{b:K→Ω}{Q:R}
local notation "j" => algebraMap dVZ Ω
def vuD(F:R)(P:Ideal R):=
 (66062^2+1)*mixed P [S,screen F,screen F]+550802*(2*bbh F*(bbg F:ℚ))^2+(F.totalDegree:ℚ)^2
theorem vut(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)(hye:bbi F=1)(hb:0<bbg F)
  (hM:2*bbh F*(bbg F:ℚ)<bb9)
  (hg:Geo.gc8 g s t h)(ht:nku h)(hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤vuD F P+550802*(bbh F:ℚ)^2:=by
 have hy:0<bbi F:=by omega
 have hx:=hy.trans_le q.xy
 have h':2*bbh F*bbg F<bb9:=by exact_mod_cast hM
 have hl:=(Nat.le_mul_of_pos_left (bbg F) (show 0<2*bbh F by omega)).trans_lt h'
 have hl':=(Nat.le_mul_of_pos_right _ hb).trans_lt h'
 have hQ:=swe q v hb hl
 obtain⟨L₁,hL₁⟩:=gds (n:=2) hp.prime hQ hp.size
 obtain⟨bad,hbad⟩:=ssB L₁
 obtain⟨ban,hban⟩:=vuh.agx q v hye
 obtain⟨u,hu,hu',Λ,hl₀,hc,hζ⟩:=sv0 hp q (by omega) hb hg ht hs hz (bad ∪ ban)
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
 have hh₁:=stG hp hv q v hy hb hM hQ hL₁ (sxE q v.lift 4)
  (fun J hj=>hbad (j u) (fun h=>hu' (mem_union_left _ h)) J hj)
  hg ht (ha.trans hs') (b:=b) (fun z h=>hb' z (ha h)) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hh₂:(E₂.card:ℚ)≤(F.totalDegree:ℚ)^2:=by
  apply hban (j u) (fun h=>hu' (mem_union_right _ h)) (fun z=>afd g s z u (b z))
  · have hsub:=ha'.trans (hk.trans hs')
    obtain⟨r,B,V,Y₀,b',q',_⟩:=hg
    exact fun z h y hy heq=>q'.inj (hsub h) (hsub hy) (gip.embed_injective heq)
  · exact fun _ _=>rfl
  · exact fun z h=>hb' z (hk (ha' h))
  · intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2
 have hm:=svi hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
  (fun z h=>hb' z (hk (he h))) (fun _ h=>(mem_filter.mp (he h)).2) (fun _ h=>(mem_filter.mp h).2)
 have h₁:(Λ.card:ℚ)=E₁.card+(Λ'.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not p).symm
 have h₂:(Λ'.card:ℚ)=E₂.card+(U.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not e).symm
 have h₃:(Γ.card:ℚ)≤Λ.card+550802*(bbh F:ℚ)^2:=by exact_mod_cast hc
 unfold vuD
 linarith only[h₁,h₂,h₃,hh₁,hh₂,hm]
end ahk.Geo.Pin
end
end
section
/-! Numerical bound for the refined linear-slope slice from Pin.pin_cap72. -/
noncomputable section
namespace ahk.Geo.Pin
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{axis:Bool}
theorem vus(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)
  (hy:bbi F=1)(hx:bbh F≤5)(hb:(bbg F:ℚ)≤22000)
  (hd:F.totalDegree≤430000)(hl:1/2≤hDJ P):
  vuD F P≤3740000000000*hDJ P:=by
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
 have h₃:(2*bbh F*(bbg F:ℚ))^2≤100*(22000*bbg F):=by
  have hu:2*bbh F*(bbg F:ℚ)≤10*bbg F:=by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   exact_mod_cast (show 2*bbh F≤10 by omega)
  linarith only[pow_le_pow_left₀ (by positivity) hu 2,
   mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (bbg F))]
 have ht₂:(F.totalDegree:ℚ)^2≤430000^2:=
  pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
 unfold vuD screen
 rw[hy]
 norm_num[Plane.a,gc6.c,θ] at h₁ h₂ hi
 linarith only[h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB,ht₂,hl]
end ahk.Geo.Pin
end
end
section
/-! The linear exceptional graph has at most 0.05984 H mass. -/
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.Flow ahk.Dual a9c
open scoped Classical
namespace Section.h5m
open ahk.Geo.baE aAy.kRF
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}{H:Raw}
variable{b:ℕ}{law:af2}
variable(q:h5m g w t Γ h P r ρ)
include q
theorem vuu(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(v:bay P F H)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)
  (hH:r.H≤750)
  (hJ:ggq P≤4*(4000000/88024)*(1200-r.G/2)):
  r.N≤val 5984000*r.H:=by
 have hg:=(p.one_le q.parent.size hy.ge).trans q.size.le
 have hi:hDJ P≤16*r.H:=by
  linarith only[q.first,hg,mul_le_mul_of_nonneg_right q.base (sub_nonneg.mpr q.front)]
 have h₁:=sv2 q.parent hv p
 norm_num[Plane.a,θ] at h₁
 have hb₀:(1:ℚ)≤bbg F:=by exact_mod_cast hb
 have h₀:1/2≤hDJ P:=by linarith only[h₁,hb₀]
 have hbl:(bbg F:ℚ)≤22000:=by linarith only[h₁,hi,hH]
 have hbn:bbg F≤22000:=by exact_mod_cast hbl
 have ha:(bbf F:ℚ)≤405000:=by
  have hp:=p.h5y q.parent.prime q.parent.size hv
  have ha:(bbf F:ℚ)≤(d:ℚ)*bbf F:=le_mul_of_one_le_left
   (Nat.cast_nonneg _) (by exact_mod_cast p.pos)
  norm_num[θ] at hp
  linarith only[ha,hp,hJ,hg]
 have han:bbf F≤405000:=by exact_mod_cast ha
 have hd:=(Pin.vuh.vui F).trans (show bbh F+bbf F+bbg F≤430000 by omega)
 have hm:2*bbh F*(bbg F:ℚ)<bb9:=
  lt_of_le_of_lt (mul_le_mul (show 2*(bbh F:ℚ)≤10 by
   exact_mod_cast (show 2*bbh F≤10 by omega)) hbl (Nat.cast_nonneg _) (by norm_num))
   (by norm_num[bb9])
 have hcap:=Pin.vus q.parent hv p v hy hx hbl hd h₀
 have hcount:=Pin.vut q.parent hv p v hy hb hm q.data ⟨hl,by omega⟩ q.subset q.cover
 have hx':=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℚ) (bbh F))
  (show(bbh F:ℚ)≤5 by exact_mod_cast hx) 2
 have hres:=q.aK5
 norm_num[Dual.val,unit,rat,f8Q.scale] at hres ⊢
 linarith only[hg,q.front,hi,hcap,hcount,hx',hres]
theorem nkK(pc:vuq b law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hy:1≤bbi F)(v:bay P F H)
  (hl:1097≤h)(hh:h≤1144)(hH:r.H≤750)(high:val 6000000*r.H<r.N)
  (hJ:ggq P≤4*(4000000/88024)*(1200-r.G/2)):
  aAy.kRF.hJL law P r 13:=by
 apply q.vur pc hρ hv p hb hy v hl hh _ hJ
 rintro ⟨hy',hx⟩
 have hn:0≤r.H:=(div_nonneg ((hDI q.parent).trans q.size.le)
  (by norm_num:(0:ℚ)≤2)).trans q.front
 exact high.not_ge ((q.vuu hv p hb v hl hh hy' hx hH hJ).trans
  (mul_le_mul_of_nonneg_right (val_le.mpr (by decide)) hn))
end Section.h5m
end ahk.Certificate.a9e
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section.hG8
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual
open MvPolynomial (degreeOf aeval)
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{r:Entry}{ρ:ℚ}{F:R}{d:ℕ}
variable(q:hG8 g w t Γ h P r ρ)(lim:hG9 Γ P r)
include q lim
theorem nkD:0≤r.G∧0≤r.H∧0≤r.J:=by
 have hg:0≤r.G:=(hDI q.bnd.parent).trans_eq q.bnd.size
 exact⟨hg,(div_nonneg hg (by norm_num)).trans q.bnd.front,
  (div_nonneg hg (by norm_num)).trans lim.back⟩
theorem nkB:hDJ P≤16*(r.H-r.G/2):=by
 have ha:=mul_le_mul_of_nonneg_left q.bnd.base (by norm_num:(0:ℚ)≤4)
 exact q.bnd.first.trans (mul_le_mul_of_nonneg_right (ha.trans_eq (by norm_num))
  (sub_nonneg.mpr q.bnd.front))
theorem nkA(total:264940000000000000=t.card):r.N≤265:=by
 have hv:Γ.card≤264940000000000000:=(card_le_card q.bnd.subset).trans_eq total.symm
 have hh:=q.count.trans (Nat.cast_le (α:=ℚ).mpr hv)
 norm_num[f8Q.scale] at hh
 linarith only[hh]
private theorem nkw(hm:F∈P)(hn:F≠0)(hf:degreeOf 2 F=0)
  (hs:Fixed F)(hx:(bbh F:ℚ)≤300*r.H):False:=by
 have hu:=hx.trans (mul_le_mul_of_nonneg_left lim.lastH (by norm_num))
 have hl:bbh F<bb9:=by
  exact_mod_cast hu.trans_lt (show(300:ℚ)*750<bb9 by norm_num[bb9])
 have hon:=nkH q.bnd.data (show nku h from ⟨q.low,by have:=q.high;omega⟩)
  q.bnd.subset hn hf hs hl (fun z hz=>q.bnd.cover z hz _ hm)
 have hc:=q.count.trans hon
 have hp:=mul_le_mul hx hu (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (q.nkD lim).2.1)
 have hi:=lim.high
 norm_num[Dual.val,Dual.unit,rat,f8Q.scale] at hi hc
 linarith only[hi,hc,hp,(q.nkD lim).2.1]
private theorem nkv(hm:F∈P)(hn:Prime F)(hf:degreeOf 2 F=0)
  (hy:bbi F=0)(hb:bbg F=0)(hx:(bbh F:ℚ)≤22000)
  (ha:(bbf F:ℚ)≤1200*r.J):False:=by
 have hl:bbh F<bb9:=by
  exact_mod_cast hx.trans_lt (show(22000:ℚ)<bb9 by norm_num[bb9])
 have hon:=nkt.nkG q.bnd.parent hn hm hf hy hb hl q.bnd.data
  (q.high.trans (by decide)) q.bnd.subset q.bnd.cover
 have hc:=q.count.trans hon
 have hp:=mul_le_mul ha hx (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (q.nkD lim).2.2)
 have hi:=lim.wide
 norm_num[Dual.val,Dual.unit,rat,f8Q.scale] at hi hc
 linarith only[hi,hc,hp,(q.nkD lim).2.2]
/-- The dimension-two possibility of the plane projection is excluded using
    the actual first and second widths. -/
theorem nko:dim (ggH P)=3∧ ∃F d,baC P F d:=by
 rcases q.bnd.parent.projection with hv|h
 · exfalso
   obtain⟨F,d,p,hy,hf⟩:=nkt.nkI q.bnd.parent hv
   have hs:=nkt.nkF q.bnd.parent hv p
   by_cases hb:bbg F=0
   · have hx:=(nkt.ggZ q.bnd.parent p).trans q.bnd.size.le
     have ha:=hs.2.trans lim.second
     norm_num[θ] at hx ha
     obtain⟨hg,_,hj⟩:=q.nkD lim
     exact q.nkv lim hf p.prime p.free hy hb
      (by linarith only[hx,q.bnd.front,lim.lastH]) (by linarith only[ha,hg,hj])
   have hi:0<hDJ P:=
    (mul_pos (show 0<θ/2 by norm_num[θ]) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).trans_le hs.1
   obtain⟨f,i,j,b⟩:=m7s q.bnd.parent
   have hw:=nkt.nky q.bnd.parent hv b
   have hu:=m7t b hi
   rw[←nkz] at hu
   have hh:=q.nkB lim
   norm_num[gc6.c,θ] at hu hh
   exact q.nkw lim b.mem b.prime.ne_zero hw (nkx f)
    (by linarith only[hu,hh,(q.nkD lim).1,(q.nkD lim).2.1])
 · exact h
theorem nkE(hv:dim (ggH P)=3)(p:baC P F d):
  (bbh F:ℚ)≤4*r.G∧(bbf F:ℚ)≤335*(r.J-r.G/2) ∧
  (bbg F:ℚ)≤30*(r.H-r.G/2) ∧
  (1≤bbg F∨(1≤bbf F∧1≤bbi F)):=by
 have hd:(1:ℚ)≤d:=by exact_mod_cast p.pos
 have hp:0≤2*θ-θ^2:=by norm_num[θ]
 have hu:=(p.hJt q.bnd.parent.size).trans q.bnd.size.le
 have hi:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbg F)) hd) hp).trans
   ((p.aRU q.bnd.parent.prime q.bnd.parent.size hv).trans (q.nkB lim))
 have hj:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbf F)) hd) hp).trans
   ((p.h5y q.bnd.parent.prime q.bnd.parent.size hv).trans lim.second)
 norm_num[θ,Plane.fee] at hu hi hj
 obtain⟨hg,hh,hJ⟩:=q.nkD lim
 have hx:(bbh F:ℚ)≤4*r.G:=by
  linarith only[hu,Nat.cast_nonneg (α:=ℚ) (bbi F),hg]
 have ha:(bbf F:ℚ)≤335*(r.J-r.G/2):=by linarith only[hj,lim.back]
 have hb:(bbg F:ℚ)≤30*(r.H-r.G/2):=by linarith only[hi,q.bnd.front]
 refine⟨hx,ha,hb,?_⟩
 by_cases he:bbg F=0
 · by_cases h₀:bbf F=0
   · exact(q.nkw lim p.mem p.prime.ne_zero p.free ⟨h₀,he⟩
      (by linarith only[hx,q.bnd.front,hh])).elim
   by_cases hy:bbi F=0
   · exact(q.nkv lim p.mem p.prime p.free hy he
      (by linarith only[hx,q.bnd.front,lim.lastH]) (by linarith only[ha,hg,hJ])).elim
   exact Or.inr ⟨by omega,by omega⟩
 exact Or.inl (by omega)
theorem nkC(hv:dim (ggH P)=3)(p:baC P F d)
  (hy:bbi F=0):11≤bbh F:=by
 by_contra! hx
 obtain⟨_,ha,hb,h⟩:=q.nkE lim hv p
 obtain⟨hg,hH,hJ⟩:=q.nkD lim
 have h₀:1≤bbg F:=h.resolve_right (fun k=>by omega)
 have h₁:(1:ℚ)≤bbg F:=by exact_mod_cast h₀
 have ha':bbf F<bb9:=by
  have ha₀:(bbf F:ℚ)≤300000:=by linarith only[ha,hg,lim.lastJ]
  exact_mod_cast ha₀.trans_lt (show(300000:ℚ)<bb9 by norm_num[bb9])
 have he:=q.h5C (D:=10) (fun z hz=>q.bnd.cover z hz _ p.mem) p.prime.ne_zero
  p.free hy ha' (by omega) (by decide) (by decide)
 have hv':=Nat.cast_le (α:=ℚ).mpr he
 have hhigh:=lim.high
 have hwide:=lim.wide
 have hcount:=q.count
 push_cast at hv'
 norm_num[bb9,Dual.val,Dual.unit,rat,f8Q.scale] at hv' hhigh hwide hcount
 linarith only[h₁,ha,hb,hv',hhigh,hwide,hcount,hg,hH,hJ]
theorem nkn:1≤r.G:=by
 obtain⟨hv,F,d,p⟩:=q.nko lim
 by_cases hy:1≤bbi F
 · exact(p.one_le q.bnd.parent.size hy).trans q.bnd.size.le
 have hy₀:bbi F=0:=by omega
 have hx:(11:ℚ)≤bbh F:=by exact_mod_cast q.nkC lim hv p hy₀
 have hh:=(p.hJt q.bnd.parent.size).trans q.bnd.size.le
 norm_num[Plane.fee,θ,hy₀] at hh
 linarith only[hh,hx]
end ahk.Certificate.a9e.Section.hG8
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section.hG8
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{r:Entry}{ρ:ℚ}{F:R}{d:ℕ}
variable(q:hG8 g w t Γ h P r ρ)(lim:hG9 Γ P r)
include q lim
private theorem nkW(hv:dim (ggH P)=3)(p:baC P F d)
  (ha:1≤bbf F)(hb:bbg F=0)(hy:1≤bbi F)
  (hn:ggn P F):
  ∃Γ',nkO h5m.phase (h5m.aqL r P) P F d Γ':=by
 let hp:=q.bnd.parent
 have ht:=h5m.arY q.low q.high
 have hi:hDJ P=0:=by
  have h₀:=p.nkV hp
  rw[hb,Nat.cast_zero,zero_mul] at h₀
  exact(mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (by omega))
 have hv':0<ggq P:=(mul_pos (show 0<2*θ-θ^2 by norm_num[θ])
  (mul_pos (show(0:ℚ)<d by exact_mod_cast p.pos)
   (show(0:ℚ)<bbf F by exact_mod_cast ha))).trans_le (p.h5y hp.prime hp.size hv)
 obtain⟨hg,hH,hJ⟩:=q.nkD lim
 have hg':r.G≤1500:=by linarith only[q.bnd.front,lim.lastH]
 have hsecond:=lim.second
 norm_num at hsecond
 have hm:ggq P≤182*r.J:=by linarith only[hsecond,hg,hJ]
 have h₁:ggq P≤136500:=by linarith only[hm,lim.lastJ]
 have h₂:(bbh F:ℚ)*ggq P≤570000000:=by
  have hx:=(ggw hp.size p).trans (ggr p hp.size q.bnd.size.le)
  have hp':=mul_le_mul hx hsecond hv'.le (div_nonneg hg (by norm_num[θ]))
  have hj:=mul_le_mul_of_nonneg_left lim.lastJ hg
  norm_num[θ] at hp'
  nlinarith only[hp',hj,sq_nonneg (r.G-750)]
 have hd:bbf F<bb9:=by
  have H:=(q.nkE lim hv p).2.1
  have hA:(bbf F:ℚ)≤260000:=by linarith only[H,lim.lastJ,hg]
  exact_mod_cast hA.trans_lt (show(260000:ℚ)<bb9 by norm_num[bb9])
 obtain⟨f,a,l,hf⟩:=m7s hp
 have data:gc8 g w t h:=q.bnd.data
 obtain⟨Γ',hs,hr,hc⟩:=nkP hp hf (nkU hf p ha) hv'
  (h₁.trans (by norm_num)) data ht q.bnd.subset
 refine⟨Γ',hp,hv,p,hy.trans p.xy,hb,q.bnd.size,hi,(h5m.m7x r P).symm,
  ((h5m.m7x r P).le.trans h₁).trans (by norm_num),.inr ?_,?_⟩
 · change r.N*f8Q.scale+Flow.m7n r.G≤Γ'.card
   have hs':=mul_le_mul h₁ hm hv'.le (show(0:ℚ)≤136500 by decide)
   have he:=mul_le_mul hg' (show r.G≤2*r.H by linarith only[q.bnd.front]) hg
    (show(0:ℚ)≤1500 by decide)
   norm_num[Flow.m7n,gc6.c,θ] at hc ⊢
   linarith only[lim.aK5,hc,he,hs',hH,hJ]
 intro k u l fare
 exact nkQ p hp hv (hy.trans p.xy) hd ha q.bnd.size (hg'.trans (by norm_num))
  (h₁.trans (by norm_num)) h₂ hn data ht h5m.balance (hs.trans q.bnd.subset)
  (fun _ hm=>q.bnd.cover _ (hs hm)) hr fare
/-- A moving plane with no second seed cannot meet the near reverse sample
    threshold. The bill uses the actual index through `LowBand20.mark`. -/
theorem nkM(hv:dim (ggH P)=3)(p:baC P F d)
  (ha:1≤bbf F)(hb:bbg F=0)(hy:1≤bbi F)
  (hn:ggn P F):False:=by
 obtain⟨Γ',u⟩:=q.nkW lim hv p ha hb hy hn
 have hm:=ggw q.bnd.parent.size p
 have hh:=ggs p
 have he:=(ggy q.bnd.parent.size).trans q.bnd.size
 have hi:=ggz q.bnd.parent.size
 have hv₀:1≤geF P:=le_trans (by exact_mod_cast hy) hh
 obtain⟨M,hM⟩:=ggt q.bnd.parent.size
 obtain⟨N,hN⟩:=depth_nat' p
 have hu:=u.aav (.high hv₀ M N hM hN) (gc6.nkT Dual.slope _).le
  (nkS hi hm hh (ggu q.bnd.parent.size) hv₀ he.le)
 rw[h5m.m7x] at hu
 change a5d (h5m.phase.L₂*r.G)*r.N*aae.scale ≤
  ggq P*gc6.high θ r.G at hu
 obtain⟨hg,hH,hJ⟩:=q.nkD lim
 have hg':r.G≤1500:=by linarith only[q.bnd.front,lim.lastH]
 have hk:(1:ℚ)/500≤a5d (h5m.phase.L₂*r.G):=by
  apply le_trans _ (m7e (mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg _)))
  norm_num[h5m.phase,a5d,max_def,min_def]
 have hpos:0≤ggq P:=by
  exact(mul_nonneg (show 0≤2*θ-θ^2 by norm_num[θ]) (by positivity)).trans
   (p.h5y q.bnd.parent.prime q.bnd.parent.size hv)
 have hwide:=lim.wide
 have hsecond:=lim.second
 norm_num at hsecond
 have hj:ggq P≤182*r.J:=by linarith only[hsecond,hg,hJ]
 have hbill:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk q.bnd.nonneg)
  aae.gj8.le).trans ((hu.trans (mul_le_mul_of_nonneg_left (nkR hg hg') hpos)).trans
   (mul_le_mul_of_nonneg_right hj (by norm_num[ga1,max_def,Dual.val,Dual.unit,rat])))
 norm_num[aae.scale,ga1,max_def,Dual.val,unit,rat] at hbill hwide
 linarith only[hbill,hwide,hJ]
end ahk.Certificate.a9e.Section.hG8
end
end
section
end
section
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo a9c f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A:Ideal R}{E:ℚ}
open ahk.Dual
variable{b:f8P}{r:Entry}{P:Ideal R}
/-- The observed last-seat bound supplies the near reverse index. -/
theorem Regular.nhQ{d8m:List Bin}(pick:Ideal R→Family)
  (q:Regular N C i j g w Γ Δ cut)(s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (pk:gc8 g w Γ h)(lo:1097≤h)(hi:h≤1144)
  (good:hD3 b.ag9.law E)(hM:5411000≤M)
  (hl:b.ag9.law.hi=i.hi)
  (ht:(hFn N C i E Δ cut pick P).J≤750)
  (hax:hGo P=false)(hv:dim (ggH P)=3)
  (hg:0<(hFn N C i E Δ cut pick P).G)(v:Family):
  hGj (((q.hE3 pick s hp).hFf v).old s.hFy.scale.aaS) b P hD6.B:=by
 have reg:=q.hGt E pick s.hFQ.gap
 have hh:=(reg.hGm hp hn s.hFy.scale.aaS).2.1
 have par:=(q.hFr hp hn).1
 rw[hax] at par
 have hpG:=hDI par
 have scr:=((q.hE3 pick s hp).hFf v).screen pk lo hi good s hM hl hg hh
 refine⟨scr.proj,q.hE6 pick s hp hn v,par,hv,q.hFz pick s hp v,hg,hh,?_,?_,?_,?_⟩
 · simp[hEJ,hFn,hn,hax,akY]
 · simp only[hEJ,hFn,ite_eq_right hn,hax,akY,Bool.false_eq_true,
    if_false,hGk.a9j,hGk.H,one_mul]
   change hDJ P≤4*hD6.B*(a7k P/2+hDJ P/(4*hD6.B))
   have hb:0<4*hD6.B:=mul_pos (by norm_num) hD6.hEi
   rw[mul_add,mul_div_cancel₀ _ hb.ne']
   exact le_add_of_nonneg_left (mul_nonneg hb.le (div_nonneg hpG (by norm_num)))
 · have hz:=ht.trans (show(750:ℚ)≤1490 by norm_num)
   rw[reg.second P hp hn,hax] at hz
   have hx:a7k P/2+ggq P/(4*(4000000/88024))≤1490:=by
    change 1*(a7k P/2+ggq P/(4*(((4000000:ℕ):ℚ)/88024)))≤1490 at hz
    norm_num at hz ⊢
    exact hz
   have hi':=(div_le_iff₀ (by norm_num:(0:ℚ)<4*(4000000/88024))).mp
    ((le_add_of_nonneg_left (div_nonneg hpG (by norm_num))).trans hx)
   exact hi'.trans (by norm_num)
 · unfold hD6.B
   have hb:(275000:ℚ)≤bpB.b:=by exact_mod_cast bpB.range.1
   linarith only[hb]
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section.hG8
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual a9c
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
variable{b:ℕ}{c:aAy.gil.Config}{law:af2}
variable(q:hG8 g w t Γ h P r ρ)(lim:hG9 Γ P r)
include q lim
private theorem nkL(pc:aAy.kRC.aEg b law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)(hb:1≤bbg F)
  (hn:ggn P F)(hmajor:¬ (bbi F=1∧bbh F≤5)):
  aAy.kRC.hJL law P r:=by
 have hzero:=q.nkC lim hv p
 have hproper:1≤bbi F∨2≤bbh F:=by omega
 have hfull:2≤bbi F∨(1≤bbi F∧6≤bbh F)∨11≤bbh F:=by omega
 have hmin:2≤r.G:=by
  have hfee:=(p.hJt q.bnd.parent.size).trans q.bnd.size.le
  rcases hfull with hy|⟨hy,hx⟩|hx
  · exact(show(2:ℚ)≤bbi F by exact_mod_cast hy).trans
     ((Dual.slope.gdq (by exact_mod_cast p.xy)).trans hfee)
  · have hy':(1:ℚ)≤bbi F:=by exact_mod_cast hy
    have hx':(6:ℚ)≤bbh F:=by exact_mod_cast hx
    norm_num[Plane.fee,θ] at hfee
    linarith only[hfee,hx',hy']
  have hx':(11:ℚ)≤bbh F:=by exact_mod_cast hx
  norm_num[Plane.fee,θ] at hfee
  linarith only[hfee,hx',Nat.cast_nonneg (α:=ℚ) (bbi F)]
 refine⟨q.bnd.nkN pc hρ hv p hb hn q.low q.high hproper q.a9j,
  p.full hfull,hmin,F,d,p,?_⟩
 rcases Nat.eq_zero_or_pos (bbi F) with hy|hy
 · exact .inl ⟨hy,by linarith only[hmin]⟩
 exact .inr ⟨hn,hy,by omega⟩
/-- Classify the ordinary parent using the exact near axes and the independent
    checks for the three families of auction tickets. -/
theorem nkq(total:264940000000000000=t.card)
  (low:c.aEg b law)(high:aAy.kRC.aEg b law)
  (upper:aAy.kRF.aEg b law)(hρ:ρ≤(b:ℚ)/88024):
  (∃k,aAy.gil.hJL c law P r k ∧
   ∃F d,baC P F d∧ggn P F∧bbi F=1∧bbh F≤5) ∨
   aAy.kRC.hJL law P r ∨
   (aAy.kRF.hJL law P r 13∨aAy.kRF.hJL law P r 14):=by
 obtain⟨hv,F,d,p⟩:=q.nko lim
 have hgeom:=q.nkE lim hv p
 have hx₀:bbh F<bb9:=by
  have hG:r.G≤1500:=by linarith only[q.bnd.front,lim.lastH]
  exact_mod_cast (hgeom.1.trans (mul_le_mul_of_nonneg_left hG (by norm_num))).trans_lt
   (show(4:ℚ)*1500<bb9 by norm_num[bb9])
 have branch:=p.branch q.bnd.parent.prime (p.xy.trans_lt hx₀)
 have plain (hb:1≤bbg F) (hn:ggn P F):
   (∃k,aAy.gil.hJL c law P r k ∧
    ∃F d,baC P F d∧ggn P F∧bbi F=1∧bbh F≤5) ∨
   aAy.kRC.hJL law P r:=by
  by_cases hminor:bbi F=1∧bbh F≤5
  · obtain⟨k,hk⟩:=q.m8B low hρ hv p hb hn hminor.1 hminor.2 (q.nkA lim total)
    exact .inl ⟨k,hk,F,d,p,hn,hminor.1,hminor.2⟩
  exact .inr (q.nkL lim high hρ hv p hb hn hminor)
 by_cases hb:1≤bbg F
 · by_cases hy:0<bbi F
   · rcases branch with hn|⟨H,v⟩
     · rcases plain hb hn with hm|hm
       · exact .inl hm
       exact .inr (.inl hm)
     exact .inr (.inr (.inl (q.bnd.nkK upper.1 hρ hv p hb hy v q.low q.high
      lim.lastH lim.high q.a9j)))
   rcases plain hb (fun hpos=>(hy hpos).elim) with hm|hm
   · exact .inl hm
   exact .inr (.inl hm)
 have hzero:bbg F=0:=by omega
 obtain⟨ha,hy⟩:=hgeom.2.2.2.resolve_left hb
 rcases branch with hn|⟨H,v⟩
 · exact(q.nkM lim hv p ha hzero hy hn).elim
 have reserves:r.N*f8Q.scale+4000000000*r.J≤Γ.card:=by
  obtain⟨_,hH,hJ⟩:=q.nkD lim
  linarith only[lim.aK5,hH,hJ]
 exact .inr (.inr (.inr (q.bnd.nkJ upper.2 total hv p ha hzero hy v q.low q.high
  ⟨lim.back,lim.lastJ,lim.second,reserves⟩ lim.wide)))
end ahk.Certificate.a9e.Section.hG8
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual a9c
open scoped Classical
variable[bpB]
variable{P:Ideal R}{r:Entry}{ak5:f8P}{cfg:aAy.gil.Config}
private theorem nkp(kio:kQ9 ak5 P r){k:ℕ}
  (z:aAy.gil.hJL cfg ak5.ag9.law P r k):
  idn ak5 (aAy.gil.source r k):=by
 by_cases hn:k=9
 · subst k
   exact(kio.bio .base trivial).idu (by simp[hEJ])
 by_cases hw:k=10
 · subst k
   exact(kio.bio .weak (z.weak rfl)).idu (by simp[hEJ])
 have hz:k=11∨k=15:=by
  have ht:=z.gbX.kind
  unfold aAy.gil.allowed at ht
  omega
 obtain⟨hp,hq⟩:=z.front hz
 have hs:aAy.gil.source r k=hEJ r .front:=by
  simp[aAy.gil.source,aAy.gil.grade,hEJ,hw,hn]
 rw[hs]
 exact kio.kRl hp hq
private theorem nkr(r:Entry):hEJ r r.family=r:=by
 cases r
 rfl
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{t Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{d8m:List Bin}
variable{a a':Certificate.Interval.gio E}{sc:aAy.gil.Score}
/-- Redeem the routed non-axial row with the measured caps and the applicable
    near-window script. -/
theorem Regular.kSf(q:Regular N C i j g w t Δ cut)
  (s:hD7 N G C E L f d8m i j)(pick:Ideal R→Family)
  (pk:gc8 g w t h)(lo:1097≤h)(hi:h≤1144)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)(info:kQ7 ak5 i)
  (good:hD3 ak5.ag9.law E)(hM:5411000≤M)
  (τ:kRb a a')
  (total:264940000000000000=t.card)(hax:hGo P=false)
  (kio:kQ9 ak5 P (hFn N C i E Δ cut pick P))
  (minor:hG8 g w t (fiber Δ (aSG N C i cut) P) h P
   (hFn N C i E Δ cut pick P) hD6.B)
  (fence:hG9 (fiber Δ (aSG N C i cut) P) P (hFn N C i E Δ cut pick P))
  (checkedLow:cfg.aEg bpB.b ak5.ag9.law)
  (checked12:aAy.kRC.aEg bpB.b ak5.ag9.law)
  (checkedUpper:aAy.kRF.aEg bpB.b ak5.ag9.law)
  (gWy:aAy.gil.kRD cfg ak5.ag9 sc)
  (works12:∃u,aAy.kRC.kSb ak5.ag9 sc u)
  (works13:∃u,aAy.kRF.kSb ak5.ag9 sc 13 u)
  (works14:∃u,aAy.kRF.kRH ak5.ag9 sc 14 u 100000000=true):
  ∃(v:Family) (z:ℚ),
   let e:=hEJ (hFn N C i E Δ cut pick P) v
   hEI a P e z∧aAy.gil.gij sc e z:=by
 let e:=hFn N C i E Δ cut pick P
 have hv:=(minor.nko fence).1
 have hg:1≤e.G:=minor.nkn fence
 have hpG:0<e.G:=zero_lt_one.trans_le hg
 have cost:3/100*e.G≤e.N∧303/10000*e.H≤e.N:=q.kRk s pick hp hn kio.openRow
 have ob:aAy.gil.f8O ak5.ag9 e:=by
  have hobs:=kio.low hg e.family
  change aAy.gil.f8O ak5.ag9 (hEJ e e.family) at hobs
  rwa[nkr] at hobs
 have it:=q.nhQ (b:=ak5) pick s hp hn pk lo hi good hM info.level
  (kio.last info).2 hax hv hpG e.family
 have capsFull (hf:kRa .full P):idn ak5 (hEJ e .full):=
  (kio.bio .full hf).idu (by simp[hEJ])
 have useFull (hf:kRa .full P):hEI a P (hEJ e .full) e.G:=by
  have d:kRU a P .full true:=⟨.inl hf,by intro h;contradiction,
   fun _=> .inl (by decide)⟩
  exact kRU.use (e:=hEJ e .full) d τ hn cost
 rcases minor.nkq fence total checkedLow checked12 checkedUpper le_rfl with hl|hh|hu
 · obtain⟨k,z,F,d,p,fAl,hy,hx⟩:=hl
   obtain⟨Q,U,D,c,hc⟩:=fAl hy.ge
   have proj:aAy.gil.m8A ak5.ag9.law e:=by
    have hproj:=it.low p c hc hy (hx.trans (by decide))
    change aAy.gil.m8A ak5.ag9.law (hEJ e e.family) at hproj
    rwa[nkr] at hproj
   exact⟨aAy.gil.grade k,aAy.gil.extra e k,ndL z τ hn cost,
    gWy.kRt ob z (nkp kio z) proj⟩
 · obtain⟨u,hPt⟩:=works12
   exact⟨.full,e.G,useFull hh.full,hh.kRt hPt ob (capsFull hh.full) it⟩
 · rcases hu with hh|hh
   · obtain⟨u,hPt⟩:=works13
     exact⟨.full,e.G,useFull hh.full,hh.kRt hPt ob (capsFull hh.full) it⟩
   · obtain⟨u,hPt⟩:=works14
     exact⟨.full,e.G,useFull hh.full,aAy.kRF.nkm ob hh.gbX
      (aAy.kRF.gUz (capsFull hh.full)) (hh.nks it)
      (by norm_num[Dual.val,Dual.unit,rat];exact hg) hPt⟩
end ahk.Certificate.a9e.Section
end
end
end
