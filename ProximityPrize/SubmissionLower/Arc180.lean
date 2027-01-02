import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.FourthLaunch
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace aaa.aap
open aaf Gauge abm Finset Module MvPolynomial abk.Geometry abk.agR
open aeP Raw aae adI aab aaq bgm adH
open ProximityPrize.Benchmark abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section EdgeSelect
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {a b c d e i j k l m n p q r s t u v w:ℕ}
 {f g h:Polynomial Φ}{x y z:Φ}
 {μ τ κ:ℚ}{φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {family:Family}{J:K→ Coord→E}{I₀:Finset K}
 {B₁:Box Coord}{u₁:ℕ}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
theorem fWK(hp:fWZ b u₁):
  2≤b∧b≤39∧5≤u₁∧u₁≤12 ∧
  0<vertical u₁∧vertical u₁<horizontal b u₁ ∧
  b-1≤horizontal b u₁∧u₁-3+1≤vertical u₁∧horizontal b u₁≤76 ∧
  (u₁≠5→2*(b-1)≤horizontal b u₁∧2*(u₁-3)+1≤vertical u₁∧7≤vertical u₁):=by
 rcases hp with ⟨rfl,rfl|rfl⟩<;>decide
theorem fXb(hp:fWZ b u₁)(a w:ℕ):
  agx b u₁ a w≤1000000*(aav b u₁ a w:ℚ):=by
 have he:=aaM (fWK hp).2.2.2.2.2.1.le a w
 have hh:(aaL b u₁ a w:ℚ)≤36000000*(aav b u₁ a w:ℚ):=by
  exact_mod_cast (show aaL b u₁ a w≤36000000*aav b u₁ a w by unfold aav;omega)
 linarith only[he,hh]
private theorem fXp(hp:fWZ b u₁):
  13700000000000*(vertical u₁)^2*b≤1000000*(a4T b u₁+18):=by
 rcases hp with ⟨rfl,rfl|rfl⟩<;>decide
theorem fXg(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hp:fWZ b u₁)(hx:Tile B₁ (horizontal b u₁) (vertical u₁))
  (ht₀:1<I₀.card)(ht:13700000000000*(vertical u₁)^2*b<I₀.card)(hr:aeU k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.aeS H I₀ J (fun _=>1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117765/(6:ℚ)):=by
 obtain⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩:=fWK hp
 have hu:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
 obtain⟨h₃,h₄,h₅⟩:=hg hu
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈afE (J z) 1:=fun z hz=>by
  rw[afF,aeval_eq_eval];exact h.afN z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hB:aB3 B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.aj4] at hj
 rw[rate,ite_eq_right hu]
 exact hB.aCF g.afn Dp hj h₁ h₂ (by positivity)
  (hB.a4M g.afn g.properties hj ht₀ ht hr h.afN he hb h₅ hv.le hw)
theorem fXc(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:fWZ b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
   aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117765/6):=by
 have hs:aeZ H J I₀⊆I₀:=filter_subset _ _
 have ht':1000000*(a4T b u₁+18)<(aeZ H J I₀).card:=by
  exact_mod_cast (ae0 h g hn hx).1
 have ht:=(fXp hp).trans_lt ht'
 have ht₀:1<(aeZ H J I₀).card:=by
  have h₀:=(ae0 h g hn hx).2.1
  omega
 have hh:=h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
 have he:∀z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=fWK hp
 obtain⟨B,hB⟩:=afH hv hs'
 have hT:=fXg hh g hp hB ht₀ ht hr he
 obtain⟨v,hv⟩:=afa (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem aal.fXh(hp:fWZ b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:aal (a4T b u) (both b u a w l) (aaE b u l) k μ τ):
  aaf.shared l k μ τ (agx b u a w) (agx b u (b-1) (u-2)) ≤
   1000000*((a4T b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hD:0<D:=mul_pos (mul_pos hμ hτ) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*agx b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both;push_cast
  linarith only[mul_le_mul_of_nonneg_left (fXb hp a w) (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*agx b u (b-1) (u-2)≤1000000*x*(aaE b u l:ℚ):=by
  unfold aaE aaw;push_cast
  linarith only[mul_le_mul_of_nonneg_left (fXb hp (b-1) (u-2)) (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(aaE b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ):=by
  field_simp<;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem aam.fXh(hp:fWZ b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:aam (a4T b u) (both b u a w l) (aaE b u l) k μ τ):
  aaf.aa6 l k μ τ (agx b u a w) (agx b u (b-1) (u-2)) ≤
   1000000*((a4T b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.aa7 μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hD:0<D:=mul_pos (mul_pos hμ (Gauge.aa8 μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*agx b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both;push_cast
  linarith only[mul_le_mul_of_nonneg_left (fXb hp a w) (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*agx b u (b-1) (u-2)≤1000000*x*(aaE b u l:ℚ):=by
  unfold aaE aaw;push_cast
  linarith only[mul_le_mul_of_nonneg_left (fXb hp (b-1) (u-2)) (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(aaE b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ):=by
  field_simp<;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem fXf(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:fWZ b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=fXc hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  have hne:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
  rw[radius,if_neg hne]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=fWK hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem fXe(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:fWZ b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=fXc hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  have hne:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
  rw[radius,if_neg hne]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=fWK hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem fXd(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:fWZ b u₁)(hr:aeU k₀ H)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:Mixed b u₁ a w l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.fXh hp page.bound hμ hk).not_gt
    (fXf hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.fXh hp page.bound hμ hk₀ hk).not_gt
    (fXe hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end EdgeSelect
section EdgeHalt
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}
 {a b c d e h i j l m n p q r s t u v w:ℕ}{μ:I→ℕ}
 {E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
theorem Trace.fW4(τ:Trace ρ fam D S)
  (hu:Raw.index H≤12)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈ajy φ (aSW ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈aeZ (toE H) jets (akt fam jets H))
  (h₁:47205*j+D.natDegree*i≤r)(h₂:aaN (Raw.index H)*j≤e):
  y∈aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (aK2.mp hv) (mt aK2.mpr hr)
 have hε:aaN (Raw.index H)=1∧Raw.index H≤5∨aaN (Raw.index H)=2:=by
  unfold aaN;split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (aJv (aSW ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.agI i) τ.clean (τ.residue z hl)
    (τ.a5q ha hc a) h₁ h₂ hy
 rw[aaN,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.a5K hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.agI i) τ.clean (τ.residue z hl)
  (τ.a5q ha hc a) h₁ h₂ hy
theorem Trace.fW5(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hr:Rich fam jets R H (aaP H.totalDegree (Raw.index H)))
  (hecore:fWZ H.totalDegree (Raw.index H))
  (hp:bhT H.totalDegree (Raw.index H)):False:=by
 have hu:Raw.index H≤12:=by rcases hecore with ⟨hu,_⟩;omega
 have hhigh:slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
   aaP H.totalDegree (Raw.index H):=by
  rcases hecore with ⟨hu',hb'|hb'⟩<;>rw[hu',hb']<;>decide+kernel
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hhigh.not_ge (bgO.aTt hr g he.le hd τ.fits).le
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=adH.bhZ hfund
  τ.short (aFu d hr.prime.ne_zero) hL H rfl rfl
 have hfw:start (Raw.index H)≤aab.width (toE H):=by
  rcases hecore with ⟨hu',_⟩
  rw[hu']
  exact Plane.aPF hr.full.derivative
 have hq:=(aab.ahg (toE H)).trans hr.full.index.le
 obtain⟨r,hr',hs⟩:=p.abd _ hfw hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hr.full.prime
 choose μ hμ using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh8 hr.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr'
 obtain⟨table⟩:=g.table
 exact fXd hr.full table hr.aaS hecore (hr.toAtom.short g.seed) hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.fW4 hu hμ hφ hallow hy hz h₁ h₂)
-- begin ordinary ext_12_27
private def fW6:List aap.Node:=[⟨10,5309559⟩,⟨20,5313854⟩,⟨30,5318154⟩,⟨41,5322888⟩,⟨51,5327195⟩,⟨61,5331507⟩,⟨71,5335822⟩,⟨82,5340574⟩,⟨92,5344898⟩,⟨102,5349225⟩,⟨112,5353557⟩,⟨123,5358326⟩,⟨133,5362666⟩,⟨143,5367010⟩,⟨154,5371793⟩,⟨155,5371793⟩,⟨1176,5448240⟩,⟨2198,5673902⟩,⟨3219,6030520⟩,⟨4241,6500995⟩,⟨5262,7288648⟩,⟨6284,8112161⟩,⟨7305,8957148⟩,⟨8327,9817826⟩,⟨9348,10687978⟩,⟨10370,11566411⟩,⟨11391,12449483⟩,⟨12413,13337604⟩,⟨13434,14228102⟩,⟨14456,15122043⟩,⟨15477,16017174⟩,⟨16499,16914868⟩,⟨17520,17813075⟩,⟨18542,18713324⟩,⟨19563,19613673⟩,⟨20585,20515738⟩,⟨21606,21417636⟩,⟨22628,22321037⟩,⟨23649,23224091⟩,⟨24671,24128501⟩,⟨25692,25032440⟩,⟨26714,25937632⟩,⟨27735,26842264⟩,⟨28757,27748073⟩,⟨29778,28653257⟩,⟨30800,29559563⟩]
private theorem fWL:aap.Card 27 12 38000 15400 75000 275 122751639193093253278:=by
 have hp:aap.aa1 27 12 38000 15400 75000 275 0 5305267 fW6=true:=by decide+kernel
 refine aap.fW8 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem fWN:adH.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 122751639193093253278 3538917 4417622 0 12:=
 adH.agree (xs:=[⟨34827,325,3730609,92435272063509643,0⟩,⟨35064,322,3896549,94405076962090854,0⟩,⟨35166,313,4067519,96430904453549215,0⟩,⟨35247,310,4153658,97457044381822680,0⟩,⟨35327,307,4240897,98491443774837988,0⟩,⟨35405,304,4328682,99539126584770565,0⟩,⟨35482,301,4417621,100599611040431029,0⟩]) Kq
private theorem fWT:adH.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 122751639193093253278 4417622 5154713 0 12:=
 adH.agree (xs:=[⟨35557,298,4507152,101663473969763889,0⟩,⟨35708,298,4597214,102722531825267982,0⟩,⟨35728,293,4688333,103822070830588012,0⟩,⟨35825,291,4780010,104910723783005752,0⟩,⟨35921,289,4872336,106004776889712233,0⟩,⟨35989,286,4966013,107123525196450786,0⟩,⟨36083,284,5060013,108241728715314506,0⟩,⟨36176,282,5154712,109361856426627145,0⟩]) Kq
private theorem fWO:adH.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 122751639193093253278 5154713 5931492 0 12:=
 adH.agree (xs:=[⟨36268,280,5250123,110498054986057420,0⟩,⟨36329,277,5346420,111649765903165713,0⟩,⟨36419,275,5443657,112804431761299010,0⟩,⟨36570,275,5541224,113941448732354352,0⟩,⟨36721,275,5638791,115086554510147524,0⟩,⟨36872,275,5736358,116239300035035421,0⟩,⟨37023,275,5833924,117396759984121665,0⟩,⟨37174,275,5931491,118558893559728014,0⟩]) Kq
private theorem fWP:adH.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 122751639193093253278 5931492 6595722 0 12:=
 adH.agree (xs:=[⟨37326,275,6029058,119733401059178414,0⟩,⟨37477,275,6126625,120904785056990161,0⟩,⟨37628,275,6224192,122083577905395844,0⟩,⟨37779,275,6321758,123270477126318087,0⟩,⟨37930,275,6419325,124461864049916411,0⟩,⟨38081,275,6516892,125657690448194683,0⟩,⟨38203,275,6595721,126627063477172484,0⟩]) Kq
private theorem fWQ:adH.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 122751639193093253278 6595722 6885191 0 12:=
 adH.agree (xs:=[⟨38264,275,6635135,127112816324108674,0⟩,⟨38386,275,6713964,128086437763854540,0⟩,⟨38447,275,6753378,128574299490403856,0⟩,⟨38508,275,6792793,129065428084022139,0⟩,⟨38569,275,6832207,129557389754553174,0⟩,⟨38630,275,6871621,130050046825067366,0⟩,⟨38651,275,6885190,130219810334748370,0⟩]) Kq
private theorem fWR:adH.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 122751639193093253278 6885191 6952765 0 12:=
 adH.agree (xs:=[⟨38672,275,6898759,130389655684519081,0⟩,⟨38714,275,6925897,130729591308407424,0⟩,⟨38735,275,6939466,130899681283348451,0⟩,⟨38756,275,6952764,131069852500025975,0⟩]) Kq
private theorem fWS:adH.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 122751639193093253278 6952765 6952765 0 12:=
 adH.agree (xs:=[]) Kq
theorem fW9:adH.bhT 27 12:=⟨38000,15400,75000,275,122751639193093253278,fWL,((((((fWN.join fWT).join fWO).join fWP).join fWQ).join fWR).join fWS)⟩
-- end ordinary ext_12_27
-- begin ordinary ext_12_28
private def fW7:List aap.Node:=[⟨14,7962770⟩,⟨29,7969208⟩,⟨44,7975651⟩,⟨59,7982101⟩,⟨74,7988556⟩,⟨89,7995018⟩,⟨104,8001485⟩,⟨119,8007958⟩,⟨134,8014437⟩,⟨149,8020922⟩,⟨164,8027413⟩,⟨179,8033910⟩,⟨194,8040413⟩,⟨209,8046921⟩,⟨224,8053436⟩,⟨225,8053870⟩,⟨1710,8727995⟩,⟨3196,8727995⟩,⟨4682,8985299⟩,⟨6168,9816912⟩,⟨7654,10942100⟩,⟨9140,12123277⟩,⟨10625,13339677⟩,⟨12111,14581135⟩,⟨13597,15839543⟩,⟨15083,17110199⟩,⟨16569,18389963⟩,⟨18055,19676665⟩,⟨19540,20967896⟩,⟨21026,22264274⟩,⟨22512,23564098⟩,⟨23998,24866734⟩,⟨25484,26171696⟩,⟨26970,27478601⟩,⟨28455,28786265⟩,⟨29941,30096205⟩,⟨31427,31407345⟩,⟨32913,32719520⟩,⟨34399,34032597⟩,⟨35885,35346464⟩,⟨37370,36660140⟩,⟨38856,37975317⟩,⟨40342,39291040⟩,⟨41828,40607251⟩,⟨43314,41923900⟩,⟨44800,43240943⟩]
private theorem fWM:aap.Card 28 12 55000 22400 112000 395 563709026189756916322:=by
 have hp:aap.aa1 28 12 55000 22400 112000 395 0 7956767 fW7=true:=by decide+kernel
 refine aap.fW8 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem fWU:adH.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 563709026189756916322 3669988 4769505 0 12:=
 adH.agree (xs:=[⟨50891,469,3925877,420162285785691555,0⟩,⟨50924,457,4042826,426299022961005105,0⟩,⟨51225,457,4160028,432494287630297146,0⟩,⟨51384,451,4278610,438739905151052803,0⟩,⟨51466,442,4399504,445114686858701647,0⟩,⟨51692,439,4521422,451540018580240964,0⟩,⟨51839,433,4644987,458063182242886908,0⟩,⟨52061,430,4769504,464628090735794780,0⟩]) Kq
private theorem fWY:adH.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 563709026189756916322 4769505 5814445 0 12:=
 adH.agree (xs:=[⟨52199,424,4895412,471285467867404510,0⟩,⟨52416,421,5022252,477963517922132410,0⟩,⟨52546,415,5151099,484777478299574809,0⟩,⟨52731,411,5281213,491655388435037577,0⟩,⟨52912,407,5412567,498598822178774434,0⟩,⟨53090,403,5545198,505598510200028929,0⟩,⟨53265,399,5679143,512658219498252753,0⟩,⟨53437,395,5814444,519789724729043879,0⟩]) Kq
private theorem fWV:adH.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 563709026189756916322 5814445 6696208 0 12:=
 adH.agree (xs:=[⟨53738,395,5949996,526921815530288590,0⟩,⟨54039,395,6085548,534101262173086969,0⟩,⟨54340,395,6221100,541319628920852601,0⟩,⟨54641,395,6356651,548576415478680054,0⟩,⟨54942,395,6492203,555890660070202480,0⟩,⟨55093,395,6560204,559584591200456952,0⟩,⟨55244,395,6628206,563287929005065620,0⟩,⟨55395,395,6696207,567000602041503035,0⟩]) Kq
private theorem fWW:adH.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 563709026189756916322 6696208 7078095 0 12:=
 adH.agree (xs:=[⟨55546,395,6764208,570722537632517649,0⟩,⟨55697,395,6832209,574453661866127371,0⟩,⟨55849,395,6900210,578218699589291688,0⟩,⟨56000,395,6968211,581968034024330883,0⟩,⟨56122,395,7023152,585013590191657433,0⟩,⟨56183,395,7050623,586542179286404748,0⟩,⟨56244,395,7078094,588072227864452210,0⟩]) Kq
private theorem fWX:adH.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 563709026189756916322 7078095 7131041 0 12:=
 adH.agree (xs:=[⟨56305,395,7105564,589603730599406929,0⟩,⟨56367,395,7131040,591161824523115168,0⟩]) Kq
theorem fXa:adH.bhT 28 12:=⟨55000,22400,112000,395,563709026189756916322,fWM,((((fWU.join fWY).join fWV).join fWW).join fWX)⟩
-- end ordinary ext_12_28
theorem fXk:adI.aVN 27 12 162900000000000000 196 82:=
 Biv.aWd.sound (xs:=[⟨4294582,4503,1980,3755,18,170,1,1,147602,39616974416440⟩,⟨5218937,3980,2069,3390,16,170,1,1,142789,36796025319883⟩,⟨6479632,3980,2069,3449,15,182,1,1,132414,39976751971094⟩,⟨6952764,4503,1980,4007,18,186,1,1,105650,42376027727270⟩]) Kq
theorem fXl:adI.aVN 28 12 162900000000000000 196 82:=
 Biv.aWd.sound (xs:=[⟨4466855,4074,1955,3404,16,170,1,1,130586,33309339457509⟩,⟨5507812,3835,1993,3272,15,174,1,1,120281,32506269839133⟩,⟨6812836,3835,1993,3366,15,182,1,1,105633,33772048407459⟩,⟨7131040,4345,1911,3906,18,186,1,1,74168,34987902802341⟩]) Kq
theorem a6h(τ:Trace ρ fam D S)(src:Source ρ fam R E)
  (fit:adI.ajh fam 131961)(hr:Rich fam jets R H (primary.agx (Raw.index H)))
  (hecore:fWZ H.totalDegree (Raw.index H)):False:=by
 obtain⟨q⟩:=src.table
 have h0:Rich fam jets R H 104700000000000000:=by
  refine⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀=> ?_⟩
  have hre:fW0.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:fW0.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:aPe H.totalDegree (Raw.index H) (primary.agx (Raw.index H)) fW0.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:104700000000000000+251+fW0.agx (109-Raw.index H)<target:=by
   rcases hecore with ⟨hu,_⟩;rw[hu];decide+kernel
  have hd:=hr.aK5 q.toSetup hre hte hah.sound
  obtain⟨G,hG⟩:=src.seed.retry (W:=fW0) q.toSetup hr.divides
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q src.seed fWI.valid hd
  exact hg.aPM q src.seed (aPt (fW2 (hg.possible src.seed hk)))
 have h1:Rich fam jets R H 162900000000000000:=by
  refine⟨h0.toAtom,h0.full,lt_of_not_ge fun hn₀=> ?_⟩
  have hre:fW1.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:fW1.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:aPe H.totalDegree (Raw.index H) 104700000000000000 fW1.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:162900000000000000+251+fW1.agx (109-Raw.index H)<target:=by
   rcases hecore with ⟨hu,_⟩;rw[hu];decide+kernel
  have hd:=h0.aK5 q.toSetup hre hte hah.sound
  obtain⟨G,hG⟩:=src.seed.retry (W:=fW1) q.toSetup h0.divides
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q src.seed fWJ.valid hd
  exact hg.aPM q src.seed (aPt (fW3 (hg.possible src.seed hk)))
 have h2:Rich fam jets R H (aaP H.totalDegree (Raw.index H)):=by
  refine⟨h1.toAtom,h1.full,lt_of_not_ge fun hn₀=> ?_⟩
  have htw:adI.aVN H.totalDegree (Raw.index H) 162900000000000000 196 82:=by
   rcases hecore with ⟨hu,hb|hb⟩
   · rw[hu,hb];exact fXk
   · rw[hu,hb];exact fXl
  obtain⟨F,hF,_,huF⟩:=htw.seed src h1 fit
  have hnF:=right_ne_zero_of_mul hF.ne
  have hy:Raw.index (H*F)≤82+Raw.index H:=by
   rw[aGc h1.prime.ne_zero hnF,add_comm];exact Nat.add_le_add_right huF _
  have h':Rich fam jets (H*F) H 162900000000000000:=
   ⟨⟨h1.prime,dvd_mul_right ..,h1.positive⟩,h1.full,h1.aaS⟩
  have hre:fW1.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:fW1.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:aPe H.totalDegree (Raw.index H) 162900000000000000 fW1.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:aaP H.totalDegree (Raw.index H)+251+fW1.agx 82<target:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  obtain⟨G,hG⟩:=hF.aXB (W:=fW1) q.toSetup h'.divides hy
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q hF fWJ.valid (h'.aK5 q.toSetup hre hte hah.sound)
  exact hg.aPM q hF (aPt (fW3 (hg.possible hF hk)))
 have hplan:bhT H.totalDegree (Raw.index H):=by
  rcases hecore with ⟨hu,hb|hb⟩
  · rw[hu,hb];exact fW9
  · rw[hu,hb];exact fXa
 exact τ.fW5 ⟨src.seed,fit,src.table⟩ h2 hecore hplan
end EdgeHalt
end aaa.aap
namespace aaa.Biv
theorem fXo:adI.aVN 25 7 16520000000000000 145 61:=
 aWd.sound (xs:=[⟨4827839,1525,884,1372,9,145,2,1,6981,609740375013⟩,⟨5704832,1798,862,1473,5,135,1,1,19379,1141376296063⟩]) Kq
theorem fXm:adI.aVN 8 12 28320000000000000 151 63:=
 aWd.sound (xs:=[⟨1847866,1318,500,1080,10,145,4,1,197,94492525505⟩,⟨2239743,1543,586,1265,10,145,3,1,689,197070618874⟩,⟨2532825,1543,586,1265,9,155,3,1,753,208217830856⟩,⟨2812027,1543,586,1265,8,145,2,1,1324,235043715273⟩,⟨3219912,1490,611,1222,7,165,3,1,1106,237235989722⟩,⟨3565520,1490,611,1222,6,165,3,1,1279,249566982644⟩]) Kq
theorem fXn:adI.aVN 9 12 28320000000000000 151 63:=
 aWd.sound (xs:=[⟨2007378,1516,575,1182,6,135,2,1,1785,214566437493⟩,⟨2331217,1463,599,1200,9,145,3,1,863,191549301507⟩,⟨2722820,1463,599,1200,8,155,3,1,929,203889521677⟩,⟨3159269,1463,599,1200,7,165,3,1,1007,218412886327⟩,⟨3676924,1207,530,989,5,155,2,1,945,136533099414⟩,⟨3743796,1516,575,1182,3,155,2,1,1887,261333255309⟩]) Kq
theorem fXi:adI.aVN 10 12 28320000000000000 151 63:=
 aWd.sound (xs:=[⟨2143907,1490,565,1221,10,155,4,1,421,163730083212⟩,⟨2448713,1490,565,1221,9,165,4,1,468,171764606489⟩,⟨2727333,1490,565,1221,8,155,3,1,752,186417361590⟩,⟨3103893,1437,588,1178,7,165,3,1,909,201175185886⟩,⟨3413302,1437,588,1178,6,145,2,1,1685,228824820092⟩,⟨3922072,1327,636,1088,5,155,2,1,1976,253209651882⟩]) Kq
theorem fXj:adI.aVN 11 12 28320000000000000 151 63:=
 aWd.sound (xs:=[⟨2388874,1411,577,1157,8,145,3,1,854,170778897032⟩,⟨2691046,1464,555,1201,8,155,3,1,679,172731539841⟩,⟨3019829,1411,577,1157,7,165,3,1,821,185401737705⟩,⟨3381970,1204,493,987,5,145,2,1,827,112513206612⟩,⟨4100348,1052,557,862,4,155,2,1,1030,123823046736⟩]) Kq
end aaa.Biv
end
end
section
set_option maxHeartbeats 12000000
noncomputable section
namespace aaa.adI
open aeP aaq Raw Biv
private def fXq(b u:ℕ):Prop:=
 Below b u (251+b) (109+u) (primary.agx u) ∧
 (aTf 131961 b u (primary.agx u) ∨
  (∃(W:aEl)(_:W.aEg)(_:∀{e v},possible W e v→aPo e v (W.agx v) true)(n:ℕ),
   W.r≤b∧W.t≤u∧aPe b u (primary.agx u) W.z ∧
   n+251+W.agx (109-u)<target∧aTf 131961 b u n) ∨
  aap.fWZ b u)
private theorem fY8{b:ℕ}(h₃:3≤3*b)(h₄:aSA.limit 3<b)(h₅:b<a6b 3):fXq b 3:=by
 unfold fXq
 rw[show aSA.limit 3=45 by decide+kernel] at h₄
 rw[show a6b 3=51 by decide+kernel] at h₅
 have hl:46≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fYy⟩
 · exact⟨by decide+kernel,Or.inl fYC⟩
 · exact⟨by decide+kernel,Or.inl fYF⟩
 · exact⟨by decide+kernel,Or.inl fYI⟩
 · exact⟨by decide+kernel,Or.inl fYK⟩
private theorem fY9{b:ℕ}(h₃:4≤3*b)(h₄:aSA.limit 4<b)(h₅:b<a6b 4):fXq b 4:=by
 unfold fXq
 rw[show aSA.limit 4=42 by decide+kernel] at h₄
 rw[show a6b 4=50 by decide+kernel] at h₅
 have hl:43≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fYn⟩
 · exact⟨by decide+kernel,Or.inl fYr⟩
 · exact⟨by decide+kernel,Or.inl fYv⟩
 · exact⟨by decide+kernel,Or.inl fYz⟩
 · exact⟨by decide+kernel,Or.inl fYD⟩
 · exact⟨by decide+kernel,Or.inl fYG⟩
 · exact⟨by decide+kernel,Or.inl fYJ⟩
private theorem fZa{b:ℕ}(h₃:5≤3*b)(h₄:aSA.limit 5<b)(h₅:b<a6b 5):fXq b 5:=by
 unfold fXq
 rw[show aSA.limit 5=40 by decide+kernel] at h₄
 rw[show a6b 5=49 by decide+kernel] at h₅
 have hl:41≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fYg⟩
 · exact⟨by decide+kernel,Or.inl fYk⟩
 · exact⟨by decide+kernel,Or.inl fYo⟩
 · exact⟨by decide+kernel,Or.inl fYs⟩
 · exact⟨by decide+kernel,Or.inl fYw⟩
 · exact⟨by decide+kernel,Or.inl fYA⟩
 · exact⟨by decide+kernel,Or.inl fYE⟩
 · exact⟨by decide+kernel,Or.inl fYH⟩
private theorem fZb{b:ℕ}(h₃:6≤3*b)(h₄:aSA.limit 6<b)(h₅:b<a6b 6):fXq b 6:=by
 unfold fXq
 rw[show aSA.limit 6=38 by decide+kernel] at h₄
 rw[show a6b 6=47 by decide+kernel] at h₅
 have hl:39≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fX9⟩
 · exact⟨by decide+kernel,Or.inl fYd⟩
 · exact⟨by decide+kernel,Or.inl fYh⟩
 · exact⟨by decide+kernel,Or.inl fYl⟩
 · exact⟨by decide+kernel,Or.inl fYp⟩
 · exact⟨by decide+kernel,Or.inl fYt⟩
 · exact⟨by decide+kernel,Or.inl fYx⟩
 · exact⟨by decide+kernel,Or.inl fYB⟩
private theorem fZc{b:ℕ}(h₃:7≤3*b)(h₄:aSA.limit 7<b)(h₅:b<a6b 7):fXq b 7:=by
 unfold fXq
 rw[show aSA.limit 7=36 by decide+kernel] at h₄
 rw[show a6b 7=45 by decide+kernel] at h₅
 have hl:37≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fX3⟩
 · exact⟨by decide+kernel,Or.inl fX6⟩
 · exact⟨by decide+kernel,Or.inl fYa⟩
 · exact⟨by decide+kernel,Or.inl fYe⟩
 · exact⟨by decide+kernel,Or.inl fYi⟩
 · exact⟨by decide+kernel,Or.inl fYm⟩
 · exact⟨by decide+kernel,Or.inl fYq⟩
 · exact⟨by decide+kernel,Or.inl fYu⟩
private theorem fZd{b:ℕ}(h₃:8≤3*b)(h₄:aSA.limit 8<b)(h₅:b<a6b 8):fXq b 8:=by
 unfold fXq
 rw[show aSA.limit 8=33 by decide+kernel] at h₄
 rw[show a6b 8=42 by decide+kernel] at h₅
 have hl:34≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fXW⟩
 · exact⟨by decide+kernel,Or.inl fXY⟩
 · exact⟨by decide+kernel,Or.inl fX1⟩
 · exact⟨by decide+kernel,Or.inl fX4⟩
 · exact⟨by decide+kernel,Or.inl fX7⟩
 · exact⟨by decide+kernel,Or.inl fYb⟩
 · exact⟨by decide+kernel,Or.inl fYf⟩
 · exact⟨by decide+kernel,Or.inl fYj⟩
private theorem fZe{b:ℕ}(h₃:9≤3*b)(h₄:aSA.limit 9<b)(h₅:b<a6b 9):fXq b 9:=by
 unfold fXq
 rw[show aSA.limit 9=30 by decide+kernel] at h₄
 rw[show a6b 9=40 by decide+kernel] at h₅
 have hl:31≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fXR⟩
 · exact⟨by decide+kernel,Or.inl fXT⟩
 · exact⟨by decide+kernel,Or.inl fXV⟩
 · exact⟨by decide+kernel,Or.inl fXX⟩
 · exact⟨by decide+kernel,Or.inl fXZ⟩
 · exact⟨by decide+kernel,Or.inl fX2⟩
 · exact⟨by decide+kernel,Or.inl fX5⟩
 · exact⟨by decide+kernel,Or.inl fX8⟩
 · exact⟨by decide+kernel,Or.inl fYc⟩
private theorem fY2{b:ℕ}(h₃:10≤3*b)(h₄:aSA.limit 10<b)(h₅:b<a6b 10):fXq b 10:=by
 unfold fXq
 rw[show aSA.limit 10=35 by decide+kernel] at h₄
 rw[show a6b 10=37 by decide+kernel] at h₅
 have hl:36≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fX0⟩
private theorem fY3{b:ℕ}(h₃:11≤3*b)(h₄:aSA.limit 11<b)(h₅:b<a6b 11):fXq b 11:=by
 unfold fXq
 rw[show aSA.limit 11=31 by decide+kernel] at h₄
 rw[show a6b 11=34 by decide+kernel] at h₅
 have hl:32≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fXt,fXr.valid,fun h=>fY0 h,93400000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXS⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fXt,fXr.valid,fun h=>fY0 h,93400000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXU⟩)⟩
private theorem fY4{b:ℕ}(h₃:12≤3*b)(h₄:aSA.limit 12<b)(h₅:b<a6b 12):fXq b 12:=by
 unfold fXq
 rw[show aSA.limit 12=26 by decide+kernel] at h₄
 rw[show a6b 12=29 by decide+kernel] at h₅
 have hl:27≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩)⟩
private theorem fY5{b:ℕ}(h₃:13≤3*b)(h₄:aSA.limit 13<b)(h₅:b<a6b 13):fXq b 13:=by
 unfold fXq
 rw[show aSA.limit 13=0 by decide+kernel] at h₄
 rw[show a6b 13=24 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fYL⟩
 · exact⟨by decide+kernel,Or.inl fYO⟩
 · exact⟨by decide+kernel,Or.inl fYR⟩
 · exact⟨by decide+kernel,Or.inl fYU⟩
 · exact⟨by decide+kernel,Or.inl fYX⟩
 · exact⟨by decide+kernel,Or.inl fXv⟩
 · exact⟨by decide+kernel,Or.inl fXy⟩
 · exact⟨by decide+kernel,Or.inl fXA⟩
 · exact⟨by decide+kernel,Or.inl fXC⟩
 · exact⟨by decide+kernel,Or.inl fXE⟩
 · exact⟨by decide+kernel,Or.inl fXG⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fW0,fWI.valid,fun h=>fW2 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXI⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fW0,fWI.valid,fun h=>fW2 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXK⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fW0,fWI.valid,fun h=>fW2 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXL⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fW0,fWI.valid,fun h=>fW2 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXM⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fW0,fWI.valid,fun h=>fW2 h,60000000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXN⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fXu,fXs.valid,fun h=>fY1 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXO⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fXu,fXs.valid,fun h=>fY1 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXP⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨fXu,fXs.valid,fun h=>fY1 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,fXQ⟩)⟩
private theorem fY6{b:ℕ}(h₃:14≤3*b)(h₄:aSA.limit 14<b)(h₅:b<a6b 14):fXq b 14:=by
 unfold fXq
 rw[show aSA.limit 14=0 by decide+kernel] at h₄
 rw[show a6b 14=17 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fYM⟩
 · exact⟨by decide+kernel,Or.inl fYP⟩
 · exact⟨by decide+kernel,Or.inl fYS⟩
 · exact⟨by decide+kernel,Or.inl fYV⟩
 · exact⟨by decide+kernel,Or.inl fYY⟩
 · exact⟨by decide+kernel,Or.inl fXw⟩
 · exact⟨by decide+kernel,Or.inl fXz⟩
 · exact⟨by decide+kernel,Or.inl fXB⟩
 · exact⟨by decide+kernel,Or.inl fXD⟩
 · exact⟨by decide+kernel,Or.inl fXF⟩
 · exact⟨by decide+kernel,Or.inl fXH⟩
 · exact⟨by decide+kernel,Or.inl fXJ⟩
private theorem fY7{b:ℕ}(h₃:15≤3*b)(h₄:aSA.limit 15<b)(h₅:b<a6b 15):fXq b 15:=by
 unfold fXq
 rw[show aSA.limit 15=0 by decide+kernel] at h₄
 rw[show a6b 15=11 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl fYN⟩
 · exact⟨by decide+kernel,Or.inl fYQ⟩
 · exact⟨by decide+kernel,Or.inl fYT⟩
 · exact⟨by decide+kernel,Or.inl fYW⟩
 · exact⟨by decide+kernel,Or.inl fYZ⟩
 · exact⟨by decide+kernel,Or.inl fXx⟩
theorem a6c{b u:ℕ}(h:Edge b u):
  Below b u (251+b) (109+u) (primary.agx u) ∧
  (aTf 131961 b u (primary.agx u) ∨
   (∃(W:aEl)(_:W.aEg)(_:∀{e v},possible W e v→aPo e v (W.agx v) true)(n:ℕ),
    W.r≤b∧W.t≤u∧aPe b u (primary.agx u) W.z ∧
    n+251+W.agx (109-u)<target∧aTf 131961 b u n) ∨
   aap.fWZ b u):=by
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=h
 interval_cases u
 · exact fY8 h₃ h₄ h₅
 · exact fY9 h₃ h₄ h₅
 · exact fZa h₃ h₄ h₅
 · exact fZb h₃ h₄ h₅
 · exact fZc h₃ h₄ h₅
 · exact fZd h₃ h₄ h₅
 · exact fZe h₃ h₄ h₅
 · exact fY2 h₃ h₄ h₅
 · exact fY3 h₃ h₄ h₅
 · exact fY4 h₃ h₄ h₅
 · exact fY5 h₃ h₄ h₅
 · exact fY6 h₃ h₄ h₅
 · exact fY7 h₃ h₄ h₅
end aaa.adI
end
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{D:Polynomial k}{S:aab.ajz k}
theorem a6d:aEO aSA (fun b u=>
  decide (Below b u (251+b) (109+u) (primary.agx u)))=true:=by decide+kernel
def a6i:aEl:=⟨0,0,0,0,[8,11,13,16,19,22,24,27,30,28,23,16,10]⟩
theorem a6j:aEO a6i (fun b u=>
  decide (Below b u (251+b) (109+u) (a6m b u)))=true:=by decide+kernel
private theorem a6k{b u:ℕ}(h:3≤u)(hd:u≤3*b)
  (hc:(u≤12∧b≤aSA.limit u)∨Edge b u)
  (hn:a6m b u<primary.agx u):possible a6i b u:=by
 have hi:u≤15:=hc.elim (fun a=>a.1.trans (by decide)) (fun a=>a.2.1)
 have hl:137*b<380*u:=by
  change (1980*max u (3*b-644)+137*b)*1000000000000<2360*u*1000000000000 at hn
  omega
 refine⟨h,by omega,hd,?_⟩
 have aux:check (fun i=>
   let v:=i+3
   decide (min (max (aSA.limit v) (a6b v-1)) ((380*v-1)/137)≤a6i.limit v))
   13=true:=by decide+kernel
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 have bound:=of_decide_eq_true (checked aux (show i<13 by omega))
 refine le_trans ?_ bound
 apply le_min
 · rcases hc with he|he
   · exact he.2.trans (le_max_left ..)
   · exact(Nat.le_sub_one_of_lt he.2.2.2.2).trans (le_max_right ..)
 · omega
def a6a(ρ:K →+* k)(f:Family)(R:ahI k)(E:Type)[Field E]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]:Prop:=
 ∃H,aPg f (ajD E ρ f) R 1 H primary ∧
  (Raw.index H≤12∧H.totalDegree≤aSA.limit (Raw.index H))
def a5Z(ρ:K →+* k)(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Prop:=
 ∀{f:Family} {R H:ahI k} {D:Polynomial k} {S:aab.ajz k},
  aap.Trace ρ f D S→ Source ρ f R E→ajh f 131961 →
  Rich f (ajD E ρ f) R H (a6m H.totalDegree (Raw.index H)) →
  possible a6i H.totalDegree (Raw.index H) →
  (akt f (ajD E ρ f) H).card≤primary.agx (Raw.index H)→a6a ρ f R E
theorem a6e(ρ:K →+* k)(fam:Family)(fit:ajh fam 131961)
  (hc:fam.aaR.card=264940000000000000)(τ:aap.Trace ρ fam D S)
  (move:a5Z ρ E):
  ∃R:ahI k,Source ρ fam R E∧a6a ρ fam R E:=by
 obtain⟨q⟩:=aS1 (E:=E) Biv.sources ρ fam (fun {_} hz=>fit _ hz)
 obtain⟨F,h,mode⟩:=a6g ρ fam fit q
 obtain⟨H,hH,cap,aaS⟩:=h.a6f hc fit q mode
 have hf:Seed fam (ajD E ρ fam) F:=⟨h.ne,h.low,h.thin,h.higher,h.afN,hc.symm⟩
 have hx:aPg fam (ajD E ρ fam) F 1 H aSE:=by
  refine⟨hH,by simpa using hH.divides,?_⟩
  rw[aPT]
  refine lt_of_le_of_lt ?_ aaS
  have hd:=aGb H
  change 2000*Raw.index H*1000000000000 ≤
   (1980*max (Raw.index H) (3*H.totalDegree-644)+137*H.totalDegree)*1000000000000
  omega
 obtain⟨active,_⟩:=hx.focus q hf aSv.valid (asc.one _ _ _ rfl rfl)
 obtain⟨R,hR,ha⟩:=a6l (E:=E) ρ fam (fun {_} hz=>fit _ hz) hc.symm
 have src:Source ρ fam R E:=⟨hR,ha,⟨q⟩⟩
 refine⟨R,src,?_⟩
 by_cases high:primary.agx (Raw.index H)<(akt fam (ajD E ρ fam) H).card
 case neg=>
  have bound:=le_of_not_gt high
  have band:=a6k active.full.low (aGb H) cap (aaS.trans_le bound)
  have safe:=of_decide_eq_true (aP7 a6j band)
  have asH:Rich fam (ajD E ρ fam) F H (a6m H.totalDegree (Raw.index H)):=
   ⟨hH,active.full,aaS⟩
  have div:=a6n hR q.toSetup asH safe
  exact move τ src fit ⟨⟨hH.prime,div,hH.positive⟩,active.full,aaS⟩ band bound
 have apE:Rich fam (ajD E ρ fam) F H (primary.agx (Raw.index H)):=⟨hH,active.full,high⟩
 have first:aPg fam (ajD E ρ fam) F 1 H primary:=
  ⟨hH,hx.joint,by rw[aPT];exact high⟩
 rcases cap with cap | cap
 · have safe:=of_decide_eq_true (aP7 a6d (apE.possible (W:=aSA) hf cap.2))
   exact⟨H,first.a4F hR (one_dvd _) q.toSetup apE safe,cap⟩
 obtain⟨safe,aXv⟩:=a6c cap
 have hr:Rich fam (ajD E ρ fam) R H (primary.agx (Raw.index H)):=
  ⟨(first.a4F hR (one_dvd _) q.toSetup apE safe).toAtom,apE.full,apE.aaS⟩
 exfalso
 rcases aXv with hc | ⟨W,hW,hsmall,n,he,hj,ho,hb,hc⟩ | hecore
 · exact aTm src hr hc le_rfl fit
 · apply aTm src _ hc le_rfl fit
   refine⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀=> ?_⟩
   have hd:=hr.aK5 q.toSetup he hj ho.sound
   obtain⟨G,hG⟩:=hR.retry (W:=W) q.toSetup hr.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hb)
   obtain⟨hg,hk⟩:=hG.focus q hR hW hd
   exact hg.aPM q hR (aPt (hsmall (hg.possible hR hk)))
 · exact aap.a6h τ src fit hr hecore
end aaa.adI
end
end
