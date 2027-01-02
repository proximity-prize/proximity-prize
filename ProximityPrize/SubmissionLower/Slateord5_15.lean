import ProximityPrize.SubmissionLower.Coupon18
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
theorem bek(hp:h∈aab.bem φ l a b (n+1)):
  agT E h≤ag9 φ aab.ben aab.ben n n:=by
 refine agU.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(aab.ag5.mp hp).2 i
 have hv:abo aab.ben n P:=fun x hx=>
  Nat.le_of_lt_succ (aab.beo.mp (aab.bes.mp hP x hx)).2.2
 exact⟨P,hv,hv,he⟩
theorem bel(hn:pderiv 2 (pderiv 3 H)≠0):3≤aab.bet H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (acX hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 2).mp hi
 have hh:ν+Finsupp.single 3 1∈H.support:=by
  rw[MvPolynomial.mem_support_iff] at hν ⊢
  rw[coeff_pderiv] at hν
  exact left_ne_zero_of_mul hν
 have ht:aab.bep (ν+Finsupp.single 3 1)≤aab.bet H:=
  abk.agR.agZ aab.ben H _ hh
 rw[aab.ber] at ht
 simp[Finsupp.single_apply] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem bei(hr:h∈aab.bem φ r a b (n+1)):
  h∈aab.afq φ r a b (b+1):=by
 refine(aab.afg le_rfl (Submodule.map_mono ?_)) hr
 intro F hF
 refine aab.afC.mpr fun x hx=> ?_
 obtain⟨h1,h2,_⟩:=aab.beo.mp (aab.bes.mp hF x hx)
 refine aab.afA.mpr ⟨h1,h2,?_⟩
 rw[aab.aen]
 rw[adI.ad8] at h2
 omega
theorem bej[CharP Φ p](hp:aab.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ l)(hu:aab.bet H*n<2*l*(k+1))
  (hh:h≠0)(hr:h∈aab.bem φ r a b (n+1)):agQ E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 refine agV hp hφ hn hd hv (ag7 hφ hh hf (bei hr) i) (agX hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have hc:Cut φ 2 aab.ben (aab.bet H):=
  ag4 (by decide) (by decide) (by decide) (abk.agR.agS.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.ahg hφ (ag6 hφ hh hf (bek hr) i) (ahd hx hi)
 change l*agW h f*(1*2)≤_ at hw
 rw[show l*agW h f*(1*2)=2*l*agW h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (2*l) hk).trans hw)
end aaa.Plane
end
end
end
section
section
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
open aaa.bgm
theorem m5k(h:abo tag 0 Q):active Q 2:=by
 have he:tag=mask 2:=by funext j;fin_cases j<;>rfl
 rw[he] at h
 exact aca.mp h
theorem m5n(h:abo tag 1 Q)(hd:pderiv 3 Q=0):active Q 2:=by
 intro i hi
 by_contra hn
 have h₃:i=3:=by fin_cases i<;>first | rfl | contradiction
 subst i
 obtain⟨x,hx,hx'⟩:=an0 hi
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=h _ hx
 rw[aem,Finsupp.add_apply,Finsupp.single_eq_same] at he
 have ht:y 3=0:=by omega
 apply mem_support_iff.mp hx
 have hc:=congrArg (fun f:MvPolynomial Coord E=>f.coeff y) hd
 simp[coeff_pderiv,ht] at hc
 exact hc
theorem kgs(h:bgp Q≤1):
  active (pderiv 3 Q) 2∧active (Q-pderiv 3 Q*MvPolynomial.X 3) 2:=by
 have hQ:abo tag 1 Q:=Finset.sup_le_iff.mp h
 have hA:abo tag 0 (pderiv 3 Q):=hQ.pd 3
 have ha:=m5k hA
 refine⟨ha,m5n (hQ.sub (hA.mul (abo.var 3))) ?_⟩
 rw[map_sub,pderiv_mul,ha.silent (by decide)]
 simp
theorem f22(h:Law Q 3 b (v+2))(hv:0<v)(ht:bgp Q≤1)(hm:pderiv 2 (pderiv 3 Q)=0)
  (hs:v≤ s)(hb:b≤ s+1):
  ∃G:Graph E,G.law=Q∧G.Bounded s v:=by
 let A:=pderiv 3 Q
 let C₀:=Q-A*MvPolynomial.X 3
 have hi:abo Fin.val (v-1) A:=by
  have h':=h.index.pd 3
  change abo Fin.val (v+2-3) A at h'
  exact h'.mono (by omega)
 have hA:active A 2:=(kgs ht).1
 have hA':active (pderiv 2 A) 0:=by
  unfold A
  rw[hm]
  exact aca.mp abo.zero
 have he:abo Fin.val (v+2) C₀:=
  h.index.sub ((hi.mul (abo.var 3)).mono (show v-1+3≤v+2 by omega))
 have hd:active C₀ 2:=(kgs ht).2
 have ho:A.totalDegree≤ s:=
  acP (((abo.acJ h.agv).pd 3).mono (show b-1≤ s by omega))
 have hc:C₀.totalDegree≤ s+1:=
  acP (((abo.acJ h.agv).mono hb).sub
   ((abo.acJ ho).mul (abo.var 3)))
 let G:Graph E:=⟨A,C₀,hA,hd,hA'⟩
 exact⟨G,add_sub_cancel _ _,hv,hs,ho,hc,hi,he⟩
end aaa
end
end
section
noncomputable section
section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem m5j[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.aeS R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤17)(hv:0<v₀)(hv':v₀≤4)(ht:bgm.bgp R≤1)(hmix:pderiv 2 (pderiv 3 R)=0)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:aeU k R)
  (h₁:aBn s v₀≤e):
  (T.card:ℚ)≤570000000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=f22 hm.law hv ht hmix hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[afF,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.azc]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→aBR s v₀≤e:=by
  rw[G.azc] at hmix
  exact fun h _=>(h hmix).elim
 have hg:=Graph.aBQ hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans (by decide)) hv' hh ha hshort h₁ hh'
 have hc:=hm.aCb hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end aae.Model
end aaa
end
section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
theorem m5j(g:Concrete k f y)(hF:aeU k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤4)(ht:bgm.bgp H≤1)(hmix:pderiv 2 (pderiv 3 H)=0)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:aBn m v≤A):
  (T.card:ℚ)≤570000000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 rw[discard,←hg.convert]
 exact(h.model hg.toRoom).m5j g.properties (g.afc h.inside)
  g.afn (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁
end Full
end aaa.aeP
namespace aaa.aaq
open aeP Raw aae
theorem m5o{b:ℕ}(hl:2≤b)(hu:b≤15):
  570000000000000*aBn (↑(max 4 (b-1):ℕ)) 4+discard b 6≤aaP b 6:=by
 have h:570000000000000*180*(6*(max 4 (b-1))*4^2)+fee b 6 b 6 ≤
   720*aaP b 6+570000000000000*180*(3*4^3):=by
  interval_cases b<;>decide+kernel
 have hh:=aPs h
 push_cast at hh
 unfold aBn
 norm_num
 exact hh
end aaa.aaq
end
section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G:Graph E}
theorem m5m(hp:aab.principal φ H)(ht:bgm.bgp H≤1)
  (hn:φ (pderiv 3 H)≠0):axis φ 3∈aPO φ:=by
 have hh:=(hp H).mpr (dvd_refl _)
 have he:axis φ 3= -φ (H-pderiv 3 H*MvPolynomial.X 3)/φ (pderiv 3 H):=by
  rw[eq_div_iff hn,axis,map_sub,map_mul,hh,zero_sub,neg_neg,mul_comm]
 rw[he]
 exact div_mem (neg_mem (floor_le (acF φ (kgs ht).2)))
  (floor_le (acF φ (kgs ht).1))
theorem m5l(hp:aab.principal φ H)(htop:bgm.bgp H≤1)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(z:Φ):z∈aPO φ:=by
 have hi (i:Coord):axis φ i∈aPO φ:=by
  by_cases h:i=3
  · subst i
    exact m5m hp htop hn
  exact floor_le (acG φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈aPO φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (acF φ (aca.mp (abo.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
theorem bmA(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)(htop:bgm.bgp H≤1)
  (hm:pderiv 2 (pderiv 3 H)≠0):Multiplicity φ δ 2:=by
 obtain⟨D,hD,hf⟩:=ae9 hd hn
 have hx:Transcendental (base φ 2) (axis φ 2):=acT (independent hp hn) 2
 refine double (fun z hz ht h=> ?_)
 have hh:=aPG hx ht h (m5l hp htop hφ hn z) hD.polynomial (hf z hz)
 rw[hD.next 2 (by decide)] at hh
 exact aPL hp hm hh
end aaa.Plane
end
end
end
end
section
-- SixSurface
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
noncomputable section
namespace aaa.afP
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
theorem m5a(hj:afR family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 6)
  (htop:bgm.bgp H≤1)
  (hs:af0 B₁ l s 4)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(kgs htop).1
 have hx:=fun z hz=>aPQ (hj.aeW z hz) (hh z hz) (he z hz) (hv.silent (by decide))
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact aPR (abo.acJ hm.agv) (adL 3) hb hs.agv
 have h₂:(simple H d₀).Small B₁.T 4:=by
  rw[hs.second]
  exact aPR hm.index (adK 3) (by decide) (by decide)
 have hc:=(simple H d₀).afe hx hj.init hj.constant hj.unit hj.char hj.ae6
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.all hr hn hl ?_
 simpa only[aeH.flow,simple,eval_X] using hj.values
end aaa.afP
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem uEq(hm:Model B₁ H b 6)
  (htop:bgm.bgp H≤1)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 4)(hb:b-1≤s)
  (ht:I₀⊆family.aaR)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117765/(6:ℚ)) ∧
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117765^2/(6:ℚ)^2):=by
 have h₁:=g.afn.aay.2.2.2.1
 have h₂:=g.afn.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=afP.m5a (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.afn
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117765:=by exact_mod_cast g.afn.aay.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117765:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.agK (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end aaa.aap
end
end
end
section
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
theorem m5d(h:pderiv 3 (pderiv 3 R)=0)(d:Derivation ℤ E E):
  Normal d (simple R d):=by
 change Implicit.delta d (after 3) R 3 (pderiv 3 R)=pderiv 3 R*dr d 1 (after 3) (pderiv 3 R)
 rw[Implicit.agb,h,mul_zero,sub_zero]
theorem m5e(d:Derivation ℤ E E)(R:MvPolynomial Coord E)
  (I:Ideal (MvPolynomial Coord E)):Parallel d I (simple R d) (agF d R):=by
 intro F
 rw[sub_eq_zero.mpr (show _=_ from ?_)]
 · exact I.zero_mem
 simp only[simple,agF,Implicit.agt,aeH.differential,aeJ,mul_sum,mul_add,mul_assoc]
structure afY(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:aeQ)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) r.agK
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T 7
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.Basis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}
theorem afY.agB(h:afY P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.agK):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P₀ h.agl.prime
 have hD:φ (agF d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.agK:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
theorem m5f(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  60000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(540000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=540000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem afY.closed(h:afY D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:4≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*7*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq Dp he hu
  (b:=60000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(4:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply m5f _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
variable{steps extra agx:ℕ}
theorem m5b(hr:r.Valid b.d)(hb:b₀≤28)(hs:s≤54):
  ∃extra steps,a4I r b.d b₀ s (a4K b₀ s) extra steps ∧
   63000≤r.agK+extra:=by
 obtain⟨extra,steps,h⟩:=a4O hr hb hs
 by_cases hh:63000≤r.agK+extra
 · exact⟨extra,steps,h,hh⟩
 have hc:r.c+1≤117765:=hr.aay.2.2.2.2.1
 have he:r.agK+(63000-r.agK)=63000:=by omega
 refine⟨63000-r.agK,steps,⟨?_,?_,h.size,h.positive,h.tangent⟩,he.ge⟩
 · rw[he]
   exact(Nat.mul_le_mul_right _ hc).trans ((by decide:117765*63000≤88051^2).trans (Nat.pow_le_pow_left (a4L _ _) 2))
 · exact h.agE.trans (Nat.mul_le_mul_left _ (by omega))
theorem afQ.m5c[CharP E 2130706433]
  (spec:a4I r b.d b₀ s agx extra steps)
  (h:afQ B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j₀ T 3 n)
  (hm:∀z∈T,(simple R d).Regular d (j₀ z))
  (ad3:63000≤r.agK+extra)
  (hs:af0 B₀ l s v₀)(h₁:(simple R d).Small B₀.S s)
  (h₂:(simple R d).Small B₀.T v₀)
  (hv:4≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤28)
  (hsep:pderiv 3 R∉D)
  (hf:(simple R d).check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((simple R d).differential d) D∧(simple R d).check d b ι u n r.x∈D:=by
 let M₀:=simple R d
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18836<r.x:=by omega
 have he:=spec.agE
 generalize hδ:(18836:ℕ)=δ₁ at hw he
 have hc:=aeH.aga h₁ h₂ hm
 have hQ:af1 (M₀.differential d) D steps Q:=h.agJ hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) hc.deriv
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.an5];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤83000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤83000:=by exact_mod_cast hF'.trans hl
   have ht':af2 B₀ s v₀ F 62250:=by
    constructor
    · rw[hs.first]
      exact(abo.acJ hh).mono (by omega)
    rw[hs.second]
    exact(agO (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.agJ ht' (t:=1) Dp (by omega)
    (fun z hz=>afF.mpr (h.agI z hz _ hF)) hc.afs hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤(37236*37236+2*37236)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:=hr.aay.2.2.1
  have hw':r.wt b.d≤37236*37236+2*37236:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(acP ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*83000:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
end aaa
end
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
theorem afR.a5e[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ 6 s 4)
  (hdeg:Law R 3 b₀ 6)(htop:bgm.bgp R≤1)(hmax:b₀≤28)
  (hb₀:b₀-1≤ s)(hs':4≤ s)(hmax':s≤54):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((a4K b₀ s:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(agF d R).Small Fin.val 7:=hdeg.second Dp
 have hf:=h.af3 hb hr ⟨ht,Or.inl Dp⟩ hq (hdeg.agv.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact aPR (abo.acJ hdeg.agv) (adL 3) hb₀ hs.agv
 have h₂:(simple R d).Small B₀.T 4:=by
  rw[hs.second]
  exact aPR hdeg.index (adK 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(kgs htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have ht':=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hcurve:=m5a h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,ad3⟩:=m5b hr hmax hmax'
 refine aeR.mono ?_ (spec.ags (l:=6))
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s 4 6 ((r.c+1:ℚ)/6) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.aay;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).check d b ι (ν Polynomial.X) n r.x∈P↔
   (agF d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  (m5e d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (m5d h₃ d) (agH d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.an5];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>aPQ (h.aeW z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.m5c spec hr (by omega) (h.sub hu (le_refl 3))
  hr' ad3 hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.agv hmax hsep haux
 have hI:afY D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 4 R:=
  ⟨hH.agN,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(m5e d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (af8 hD' hR hq hf hI.singular (Or.inr rfl))
end aaa
end
end
section
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
structure uIx(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:aeQ)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) r.agK
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T 9
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.Basis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}
theorem uIx.agB(h:uIx P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.agK):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P₀ h.agl.prime
 have hD:φ (agF d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.agK:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
theorem uLo(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  100000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(900000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=900000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem uIx.closed(h:uIx D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:3≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*9*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide) h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq (by decide) he hu
  (b:=100000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(3:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply uLo _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
variable{steps extra agx:ℕ}
theorem afQ.uIy[CharP E 2130706433]
  (spec:a4I r b.d 25 48 agx extra steps)
  (h:afQ B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j₀ T 3 n)
  (hm:∀z∈T,(simple R d).Regular d (j₀ z))
  (ad3:63000≤r.agK+extra)
  (hs:af0 B₀ l s v₀)(h₁:(simple R d).Small B₀.S s)
  (h₂:(simple R d).Small B₀.T v₀)
  (hv:3≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀=15)(hsize:s=14)
  (hsep:pderiv 3 R∉D)
  (hf:(simple R d).check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((simple R d).differential d) D∧(simple R d).check d b ι u n r.x∈D:=by
 let M₀:=simple R d
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18836<r.x:=by omega
 have he:=spec.agE
 generalize hδ:(18836:ℕ)=δ₁ at hw he
 have hc:=aeH.aga h₁ h₂ hm
 have hQ:af1 (M₀.differential d) D steps Q:=h.agJ hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) hc.deriv
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.an5];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤62000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) (by decide) (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤62000:=by exact_mod_cast hF'.trans hl
   have ht':af2 B₀ s v₀ F 62250:=by
    constructor
    · rw[hs.first]
      exact(abo.acJ hh).mono (by omega)
    rw[hs.second]
    exact(agO (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.agJ ht' (t:=1) (by decide) (by omega)
    (fun z hz=>afF.mpr (h.agI z hz _ hF)) hc.afs hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤(37236*37236+2*37236)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:=hr.aay.2.2.1
  have hw':r.wt b.d≤37236*37236+2*37236:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(acP ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*62000:=by
  have hw:=spec.tangent
  have hp:b₀*((37236*37236+2*37236)*s)≤ steps*62000:=by
   rw[hbnd,hsize]
   omega
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans hp
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
end aaa
end
end
section
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
noncomputable section
namespace aaa.afP
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
theorem uIz(hj:afR family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 5)
  (htop:bgm.bgp H≤1)
  (hs:af0 B₁ l s 3)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(kgs htop).1
 have hx:=fun z hz=>aPQ (hj.aeW z hz) (hh z hz) (he z hz) (hv.silent Dp)
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact aPR (abo.acJ hm.agv) (adL 3) hb hs.agv
 have h₂:(simple H d₀).Small B₁.T 3:=by
  rw[hs.second]
  exact aPR hm.index (adK 3) Dp Dp
 have hc:=(simple H d₀).afe hx hj.init hj.constant hj.unit hj.char hj.ae6
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.all hr hn hl ?_
 simpa only[aeH.flow,simple,eval_X] using hj.values
end aaa.afP
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem uaC(hm:Model B₁ H b 5)
  (htop:bgm.bgp H≤1)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 3)(hb:b-1≤s)
  (ht:I₀⊆family.aaR)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117765/(6:ℚ)) ∧
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117765^2/(6:ℚ)^2):=by
 have h₁:=g.afn.aay.2.2.2.1
 have h₂:=g.afn.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=afP.uIz (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.afn
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117765:=by exact_mod_cast g.afn.aay.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117765:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.agK (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end aaa.aap
end
end
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
theorem afR.uaE[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ 6 s 3)
  (hdeg:Law R 3 b₀ 5)(htop:bgm.bgp R≤1)(hmax:b₀≤28)(hb₁:b₀=15)(hs₀:s=14)
  (hb₀:b₀-1≤ s)(hs':3≤ s)(hmax':s≤54):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((a4K 25 48:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(agF d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.af3 hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.agv.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact aPR (abo.acJ hdeg.agv) (adL 3) hb₀ hs.agv
 have h₂:(simple R d).Small B₀.T 3:=by
  rw[hs.second]
  exact aPR hdeg.index (adK 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(kgs htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have ht':=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hcurve:=uIz h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,ad3⟩:=m5b hr (by decide:25≤28) (by decide:48≤54)
 refine aeR.mono ?_ (spec.ags (l:=6))
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s 3 6 ((r.c+1:ℚ)/6) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.aay;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).check d b ι (ν Polynomial.X) n r.x∈P↔
   (agF d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  (m5e d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (m5d h₃ d) (agH d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.an5];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>aPQ (h.aeW z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.uIy spec hr (by omega) (h.sub hu (le_refl 3))
  hr' ad3 hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.agv hb₁ hs₀ hsep haux
 have hI:uIx D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 3 R:=
  ⟨hH.agN,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(m5e d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (af8 hD' hR hq hf hI.singular (Or.inr rfl))
end aaa
end
end
section
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
noncomputable section
namespace aaa.afP
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
theorem uIA(hj:afR family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 7)
  (htop:bgm.bgp H≤1)
  (hs:af0 B₁ l s 5)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(kgs htop).1
 have hx:=fun z hz=>aPQ (hj.aeW z hz) (hh z hz) (he z hz) (hv.silent Dp)
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact aPR (abo.acJ hm.agv) (adL 3) hb hs.agv
 have h₂:(simple H d₀).Small B₁.T 5:=by
  rw[hs.second]
  exact aPR hm.index (adK 3) Dp Dp
 have hc:=(simple H d₀).afe hx hj.init hj.constant hj.unit hj.char hj.ae6
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.all hr hn hl ?_
 simpa only[aeH.flow,simple,eval_X] using hj.values
end aaa.afP
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem f0k(hm:Model B₁ H b 7)
  (htop:bgm.bgp H≤1)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 5)(hb:b-1≤s)
  (ht:I₀⊆family.aaR)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117765/(6:ℚ)) ∧
  aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117765^2/(6:ℚ)^2):=by
 have h₁:=g.afn.aay.2.2.2.1
 have h₂:=g.afn.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=afP.uIA (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.afn
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117765:=by exact_mod_cast g.afn.aay.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117765:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.agK (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end aaa.aap
end
end
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
theorem afR.f0A[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ 6 s 5)
  (hdeg:Law R 3 b₀ 7)(htop:bgm.bgp R≤1)(hmax:b₀≤28)
  (hb₀:b₀-1≤ s)(hs':5≤ s)(hmax':s≤54):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((a4K b₀ s:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(agF d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.af3 hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.agv.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact aPR (abo.acJ hdeg.agv) (adL 3) hb₀ hs.agv
 have h₂:(simple R d).Small B₀.T 5:=by
  rw[hs.second]
  exact aPR hdeg.index (adK 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(kgs htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have ht':=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hcurve:=uIA h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,ad3⟩:=m5b hr hmax hmax'
 refine aeR.mono ?_ (spec.ags (l:=6))
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s 5 6 ((r.c+1:ℚ)/6) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.aay;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).check d b ι (ν Polynomial.X) n r.x∈P↔
   (agF d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  (m5e d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (m5d h₃ d) (agH d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.an5];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>aPQ (h.aeW z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.m5c spec hr (by omega) (h.sub hu (le_refl 3))
  hr' ad3 hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.agv hmax hsep haux
 have hI:uIx D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 5 R:=
  ⟨hH.agN,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(m5e d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (af8 hD' hR hq hf hI.singular (Or.inr rfl))
end aaa
end
end
section
-- SixLinearCost
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:abn Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
open abk.Protocol
open aeP aae
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {family:Family} {J:K→ Coord→E} {I₀:Finset K} {ξ:K →+* E}
    {B₁:Box Coord} {u₀:E} {b₀ u₁:ℕ} {r₁:aeQ} {basis:family.Basis}
open aaq
variable {k₀:Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
def uEr (b:ℕ):=max 5 (b-1)
def uEp (b u a w:ℕ):ℕ :=
  (rate b u)^2*4*((6*u*a+6*w*b)*4+12*u*w*uEr b-11*u*w*4)
def bmw (b u a w z:ℕ) :=
  u=6∧uEp b u a w≤aaL b u z 0 ∧
    uEp b u (b-1) (u-2)≤aaL b u (b-1) (u-2)
instance {z:ℕ}:Decidable (bmw b u₁ a w z):=by unfold bmw;infer_instance
theorem bmy {s t:ℕ} (hp:core b u₁) (hx:Tile B₁ (uEr b) 4)
    (hg:uEp b u₁ a w≤aaL b u₁ s t) :
    ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w≤agx b u₁ s t:=by
  have h:11*u₁*w*4≤(6*u₁*a+6*w*b)*4+12*u₁*w*uEr b:=by
    have hv:4≤uEr b:=by unfold uEr;omega
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx':(uEp b u₁ a w:ℚ)=36*ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w:=by
    unfold uEp
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket aaa.aeP.charge
    rw [hx.x,hx.y]
    unfold aae.mixed
    push_cast
    ring
  have hy:=aaM (aay hp).2.2.2.2.2.1.le s t
  have hh:(uEp b u₁ a w:ℚ)≤aaL b u₁ s t:=by exact_mod_cast hg
  linarith only [hx',hy,hh]
theorem bmz (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:aaP b u₁<I₀.card) (hx:aaI u₁≤a4T b u₁)
    (hp:core b u₁) (hR:aeU k₀ H)
    (hu:u₁=6) (htop:bgm.bgp H≤1)
    (hφ:aab.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ (uEr b) 4 ∧
      aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117765/6):=by
  subst u₁
  have hs:aeZ H J I₀⊆I₀:=filter_subset _ _
  have ht:=(ae0 h g hn hx).2
  have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
  have he : ∀ z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩:=afH (by decide:0<4) (show 4<uEr b by unfold uEr;omega)
  have hb:b≤28:=by unfold core narrow at hp; omega
  have hn:uEr b≤54:=by unfold uEr;omega
  have hv:4≤uEr b:=by unfold uEr;omega
  have hj:=g.jets.sub hh.inside (le_refl 3)
  rw [g.aj4] at hj
  have hz:=hj.a5e g.properties g.afn ht.1 hh.prime hR hh.afN he
    hB.speed (hh.model hB.toRoom).law htop hb (le_max_right ..) hv hn
  have hrate:a4K b (uEr b)≤rate b 6:=by
    have hb₀:=(aay hp).1
    interval_cases b <;> decide
  have ad3:((a4K b (uEr b):ℚ)^2/(6:ℚ)^2)≤(rate b 6:ℚ)^2/(6:ℚ)^2:=by
    gcongr
  have hT:B.aeS H (aeZ H J I₀) J (fun _ => 1) ((rate b 6:ℚ)^2/(6:ℚ)^2)
      (117765/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [afF,aeval_eq_eval];exact hh.afN z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono ad3,
      (uEq (hh.model hB.toRoom) htop g hB (le_max_right ..) hh.inside hh.afN he).1,
      by have:0<rate b 6:=by
           unfold rate
           rw [if_neg (by decide:6≠5)]
           exact (by decide:0<88051).trans_le (a4L _ _)
         positivity,by positivity⟩
  obtain ⟨v,hv⟩:=afa (A₀:=((rate b 6:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
end aaa.aap
end
end
end
