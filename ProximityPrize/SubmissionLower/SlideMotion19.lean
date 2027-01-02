import ProximityPrize.SubmissionLower.SlideNode19
import ProximityPrize.SubmissionLower.SlimDeck19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
section
/-! Adaptation of SiftJet18. The moving polynomial keeps the common ceil cutoff. -/
section SlideFacetToll
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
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
private theorem sCW{τ₀ q r v:ℚ}
  (hp:0<τ₀)(hle:τ₀≤τ)(hq:τ₀≤q)(hr:r≤τ)(hr₀:0≤r)
  (hv:min q r*r≤v):r*r/(τ*τ)≤v/(τ₀*τ₀):=by
 have ht:=hp.trans_le hle
 have h₁:r*τ₀≤ min q r*τ:=by
  rcases le_total q r with h | h
  · rw[min_eq_left h,mul_comm q]
    exact mul_le_mul hr hq hp.le ht.le
  rw[min_eq_right h]
  exact mul_le_mul_of_nonneg_left hle hr₀
 have h₂:=mul_le_mul_of_nonneg_left hle hr₀
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only[mul_le_mul h₁ h₂ (by positivity) ((show 0≤r*τ₀ by positivity).trans h₁),
  mul_le_mul_of_nonneg_right hv (show 0≤τ*τ by positivity)]
theorem Local.uHA{τ₀:ℚ}(hτ₀:0<τ₀)(hcut:τ₀≤τ)(hv:Local v φ.toRingHom u)(hd:aNF v δ)(hc:δ z=0)
  (hz:aMy v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:∀f∈parts h,ab0 δ f=0→a<agW h f→f.eval z≠0→lift v μ z f≤0)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:afy φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (agu δ h l ⌈τ₀⌉₊)≤y →
   collision h l≠0→agu δ h l ⌈τ₀⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*bnX μ τ a*(τ-a))+y/(τ₀*τ₀):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (bnY μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₂':0<τ₀*τ₀:=by positivity
 have h₃:=hv.aOt hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(ktZ ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂'.le)
 let F:=(parts h).filter (fun f=>0<lift v μ z f)
 have ha':∃f∈F,a<agW h f:=by
  unfold free at ht'
  push Not at ht'
  obtain⟨f,hf,hg,hb⟩:=ht'
  exact⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
 obtain⟨g,hg,hb⟩:=ha'
 obtain⟨f,hf,hmax⟩:=exists_max_image F (agW h) ⟨g,hg⟩
 have hb':=hb.trans_le (hmax g hg)
 obtain⟨hf,hg⟩:=mem_filter.mp hf
 have hfree:free v μ z h (agW h f):=fun j hj pos=>
  hmax j (mem_filter.mpr ⟨hj,pos⟩)
 have hd':ab0 δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hm f hf hd₀ hb' he')
 have hm':=(f8F (a:=⌈τ₀⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ₀≤(⌈τ₀⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(agW h f:ℚ)≤τ
 · have hv₀:=sCW hτ₀ hcut hcast ht'' (Nat.cast_nonneg _) hm'
   have hr:=(ktZ hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=kt2 hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤agW h f) ht''
   have hz₂:(τ*τ-(agW h f:ℚ)*agW h f)/(τ*τ)≤x/(μ*bnX μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ hv₀)
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=hcut.trans (le_of_not_ge ht'')
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂').mpr
  ((mul_le_mul (le_min hcast hh') hh' hτ₀.le (hτ₀.le.trans (le_min hcast hh'))).trans hm'))
end aaa.Gauge
end
end SlideFacetToll
section SlideFacetDeck
noncomputable section
namespace aaa.aaf
open aap.cfA
open Gauge
open abm
open Finset Polynomial Module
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
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→abn Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open aeP
variable{d₀:Derivation ℤ E E}
theorem aeT.uHA[CharP Φ 2130706433]
  (hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:aeO φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈aab.afq φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  {Q₀:Polynomial E}(hq:Q₀≠0)
  (hguard:∀z∈I₀,Q₀.eval (ζ z)≠0→ ∀ν:ℚ,0<ν→ ∀f∈parts h,ab0 δ f=0 →
   k<agW h f→f.eval (algebraMap E Φ (ζ z))≠0 →
   lift (v₀ z) ν (algebraMap E Φ (ζ z)) f≤0)
  (hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧σ≤l ∧
   bGG μ τ k≤bGG ν σ k∧afy φ (j₀ z) ν σ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤(Q₀.natDegree:ℚ)+bnW l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=aOZ hb.aCF.standard hp
 have hlen:=(aab.ag5.mp hp).1
 let J₁:=I₀.filter fun z=>Q₀.eval (ζ z)=0
 let I₁:=I₀.filter fun z=>Q₀.eval (ζ z)≠0
 have ht₁:J₁.card≤Q₀.natDegree:=
  Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq hi.injOn (fun z hz=>(mem_filter.mp hz).2)
 have hsplit₁:J₁.card+I₁.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
 rw[←hsplit₁,Nat.cast_add]
 refine add_le_add (Nat.cast_le.mpr ht₁) ?_
 let I:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=(filter_subset _ I₁).trans (filter_subset ..)
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₁.card:=
  card_filter_add_card_filter_not (s:=I₁) _
 have hg:=hd.ai0 hb.aCF.standard hb.model.law hs ht hcap
 have he:=aMJ hh (hlen.trans_lt hl) l
 have he':=aM3 hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.dSq ((aOO hf hh hcap).pow (2*l))
  (aMK E hh hlen) he hsI
 have hy:=hb.dSq (aO0 hf hh hlen ⌈τ⌉₊ hcap hg)
  (aM4 E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[aCZ,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=agu δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*bnX μ τ k*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hz₀,hne⟩:=mem_filter.mp hI
  obtain⟨hZ,hgood⟩:=mem_filter.mp hz₀
  have hv:=hb.points z hZ
  have hh₀:=hb.aCF.orders z hZ
  rw[afF,aeval_eq_eval] at hh₀
  obtain⟨ν,σ,hν,hτσ,hσ,hprice,hsl⟩:=hslant z hZ
  have ht₀:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
  have hpos:0<bGG μ τ k:=
   mul_pos (mul_pos hμ (bnY μ ht₀ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
  have hx₀:0≤x z:=le_max_left ..
  have ht':=hk.trans_le hτσ
  have hs₀:=hv.uHA ht₀ hτσ (hv.aOz hf hd (aO6 (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hν hh (hv.afq hh hp) hlen hne
   (hguard z hZ hgood ν hν) ht'.le hσ hsl (x z) (y z)
   hx₀ (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ ht'
  exact hs₀.trans (add_le_add (div_le_div_of_nonneg_left hx₀ hpos hprice) le_rfl)
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=bnY μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,bnW,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end aaa.aaf
end
end SlideFacetDeck
end
section
/- DirectSelect18 with the actual contact deficit supplied once per regular label. -/
set_option backward.isDefEq.respectTransparency false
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
open Plane
namespace ai6
open ai8
variable{row:ai8}{ρ:K →+* k₀}
theorem cfF
  (hh:Full family J H b u₁ I₀)(g:bGa k₀ family J)
  (run:bGe H g.d J I₀ row.s row.t)(ok:ai8.anJ b u₁ row)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:aeU k₀ H)
  (hd:aeO φ H g.d δ)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈aab.afq φ l a w (w+1))(h₀:h≠0)(hg:agQ E δ h k)
  (he':0<e)(hl:l<4000000)
  (hnode:cfA.cfE row b u₁ a w l e p k n=true)(hd':d≤1096)
  (hsl:∀z∈I₀,∃Δ:ℕ,∀i' j':ℕ,
   (47205+row.aaN*Δ)*j'+d*i'≤n+e*Δ→h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=dSg hh g hφ hf ok.positive ok.bn4 he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,hμ,hk₀,hk',hτ,hangle,htoll⟩:=cfA.dSa hnode he' hl ok
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧σ≤l ∧
   cfA.bGG μ τ k≤cfA.bGG ν σ k∧afy φ (J z) ν σ (algebraMap E Φ (ζ z)) h:=by
  intro z hz
  obtain⟨Δ,hΔ⟩:=hsl z hz
  obtain⟨ν,σ,hν,hτσ,hσ,h₁,h₂,h₃⟩:=hangle Δ
  refine⟨ν,σ,hν,hτσ,hσ,h₃,?_⟩
  intro i' j' hij
  have hσ':0<σ:=(lt_of_le_of_lt (Nat.cast_nonneg _) hk').trans_le hτσ
  have h₄:=cfA.threshold hν hσ' h₁ h₂ (by exact_mod_cast hd':(d:ℚ)≤1096) hij
  exact hΔ i' j' (by exact_mod_cast h₄)
 have hsum:=hSet.uHA hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ ν hν f hfx hder hcopies hne=>
   (hSet.points z hzi).aOa (isAlgebraic_algebraMap _) hν (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[ai8.bn5 row hB,ai8.bn5 row hB,Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
 exact ad3.not_ge (hsum.trans htoll)
end ai6
end aaa.aap
end
end
section
/-! At a fixed label take the actual contact deficit in the slope and budget.
    Adapted from Arc025, BevelTotals, MidLiftOne18, LiftFive18 and MoveTrace18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
private theorem uHM(L θ γ u N h b s x y:ℕ)
  (hs:s+θ=L+γ)(hδ:δ≤θ)(hb:b+e*(L+γ)=m*N+h*a)
  (hv:m*N≤y+e*s)(hf:h*(a-i)+y≤x)
  (ht:x+r<b+(g+u*δ)*j)(hj:(g+u*δ)*j+h*i≤r+e*δ):False:=by
 rw[←hs,mul_add] at hb
 have h₁:=Nat.mul_le_mul_left e hδ
 have h₂:h*a≤h*(a-i)+h*i:=by
  rw[←mul_add]
  exact Nat.mul_le_mul_left h (by omega)
 omega
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem bGx(hl:Lift P Z₀ (akH pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:(g+ε*δ)*x.degree+D.natDegree*i≤r+e*δ):
  (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x=0:=by
 by_contra he
 have ht:=aMq hl.depth hx
  (hl.aLP ctx.degree ctx.aL8 (by rw[akI,ctx.count])) hhp z i he
 have hg:=aLQ hp z i
 have hv:=aL4 hl.depth hx hc hr (aLE hz _ _ _ _) hp i
 have hu (j) (hj:j∈J):aGn (pin j)^(m-e*(μ j+η j)) ∣
   (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact aMp hl.depth hx
   (aLD (ctx.akt j hj) (ctx.zero j hj) (aLV hj) A Q) hG
 let ϑ:=δ+(t-∑i∈J,η i)
 have hx₀:(∑i∈J,(μ i+η i))+ϑ=altitude d H+t+γ:=by
  have hh:=ctx.mass
  rw[sum_add_distrib]
  unfold ϑ
  omega
 exact uHM _ _ _ _ _ _ _ _ _ _ hx₀ (show δ≤ϑ by unfold ϑ;omega) hb
  (aLp J (fun i=>μ i+η i) e m)
  (aMt hd ctx.inj hs he hu hv) ht h₁
theorem ubb(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤1)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:(g+1*δ)*j+D.natDegree*i≤r+e*δ):
  project k φ T∈afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[aNu,aMX,aMU]
 obtain⟨A,Q,hl⟩:=ctx.nbX hh j
 refine hl.aM0 hz ctx.regular (φ:=φ.toRingHom) hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.bGx hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left (g+1*δ) hu) _).trans h₁)
theorem uHL(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤5)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:(g+2*δ)*j+D.natDegree*i≤r+e*δ):
  project k φ T∈afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[aNu,aMX,aMU]
 obtain⟨A,Q,hl⟩:=ctx.mVi hh j
 refine hl.aM0 hz ctx.regular (φ:=φ.toRingHom) hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.bGx hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left (g+2*δ) hu) _).trans h₁)
end Hit
end aaa.aeV
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
namespace bF8
variable{χ:I→ℕ}{T:Finset K}(τ:bF6 ρ fam D S)
include τ
variable{G:ahI k}{η:I→ℕ}{V:Submodule k (ahJ k)}
variable{ε:ℕ}
theorem bGx
  (hh:(ε=1∧H.degreeOf 3≤1)∨(ε=2∧H.degreeOf 3≤5))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hη:bF2.bF5 ρ fam T χ n)
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e)
  (hb:b=ajr (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
  (hV:V≤aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+t*χ i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r))
  (hz:z∈T)(h₀:z∈akt fam jets H)(hr:eval (jets z) (pderiv 3 (toE H))≠0):
  ∃δ:ℕ, ∀i j:ℕ,(47205+ε*δ)*j+D.natDegree*i≤r+e*δ →
  y∈aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1):=by
 obtain⟨hl,hv⟩:=mem_filter.mp h₀
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,hcap,ctx⟩:=neX τ hη hz hl hμ (aK2.mp hv) (mt aK2.mpr hr)
 refine⟨δ,?_⟩
 intro i j h₁
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (aJv (aSW ρ) J) τ.nonzero
 have hm:(∑i∈J,t*χ i)≤t*n:=by
  rw[←mul_sum]
  exact Nat.mul_le_mul_left t hcap
 have he:b+e*(altitude (131071+D.natDegree) H+t*n+
   (178276-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold ajr
  have:=ha.fee
  omega
 apply(show aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r) ≤
  aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.ubb hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
 exact ctx.uHL hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
end bF8
end aaa.aap
end
end
section
/-! Tier18 with a common motion cutoff and label-dependent angles. -/
noncomputable section
namespace aaa.aap.aiH
set_option backward.isDefEq.respectTransparency false
open Finset
variable{o:aiH}{row:ai8}{b u a w l e p ajE q n:ℕ}
private def uHK(row:ai8)(b u a w l e p ajE k y:ℕ):Bool:=
 decide (ajE=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
  (2130706433+1)*l≤ajE*(k+1))) &&
 cfA.cfE row b u a w l e p k y
/-- A stored threshold K keeps the original stop rule. Its corresponding
multiplicity index is K / row.mult. Only attainable widths need a cap check. -/
def dcB(o:aiH)(row:ai8)(b u a w l e p ajE:ℕ):Bool:=
 decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult) &&
 (valid o.z o.levels &&
  aaq.check (fun q=>decide ((Biv.aiJ a w-Biv.aiJ (a-b) (w-u))*o.z ≤
   o.cap+fui a w b u o.z (q+3) o.levels)) (min u row.q-2)) &&
 uHK row b u a w l e p ajE (row.q*w/(6*row.mult)) o.z &&
 o.levels.all (fun t=>
  let k:=t.1/row.mult
  decide (t.1+1≤row.mult*(k+1)) && uHK row b u a w l e p ajE k t.2)
theorem jXV(hp:o.dcB row b u a w l e p ajE=true):
  0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult:=by
 simp only[dcB,Bool.and_eq_true,decide_eq_true_eq] at hp
 exact hp.1.1.1
theorem jXX(hp:o.dcB row b u a w l e p ajE=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)(hn:n≤w):
  ∃k:ℕ,q*n<6*row.mult*(k+1) ∧
   (ajE=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
    (2130706433+1)*l≤ajE*(k+1))) ∧
   cfA.cfE row b u a w l e p k (o.aQg w u q n)=true:=by
 simp only[dcB,uHK,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,_,_,_,_,_,hm⟩,_⟩,hz⟩,ht⟩:=hp
 unfold aQg
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  refine⟨row.q*w/(6*row.mult),?_,hz⟩
  exact(Nat.mul_le_mul hqr hn).trans_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) hm))
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw[j9c]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    refine⟨t.1/row.mult,?_,ht.1.2⟩
    rw[Nat.mul_assoc]
    exact(show q*n<6*(t.1+1) by omega).trans_le (Nat.mul_le_mul_left 6 ht.1.1)
  exact ih ht.2
theorem jXW(hp:o.dcB row b u a w l e p ajE=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)
  (hf:∀t,(aab.row (a-b) (w-u) q t).card≤(aab.row a w 0 t).card):
  (∑t∈range (w+1),aab.increment a w b u q t*o.aQg w u q t)≤o.cap:=by
 simp only[dcB,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,ha,hu,hr,_⟩,hv,hc⟩,_⟩,_⟩:=hp
 have hs:=bg3 hf ha hr h3 hqu hu hv
 have ht:=of_decide_eq_true (aaq.checked hc (show q-3< min u row.q-2 by omega))
 rw[Nat.sub_add_cancel h3] at ht
 exact Nat.le_of_add_le_add_right (hs.trans ht)
end aaa.aap.aiH
end
end
section
/-! Generic motion contradiction. The width ceiling and multiplicity are independent inputs.
    The selection and admissibility arguments follow MovePlain18 and MoveFlow18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable {I₀:Finset K} {row:ai8} {ajE:ℕ} {o:aiH}
open bF8
namespace cfA
open Plane
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
theorem neO {χ:I→ℕ} {fee:a4v}
  (τ:bF6 ρ fam D S)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets) (hR:aeU k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdeg:(row.aaN=1∧(toE H).degreeOf 3≤1)∨(row.aaN=2∧(toE H).degreeOf 3≤5))
  (hguard:Multiplicity φ δ₀ row.mult∨(row.mult=2∧Plane.bnF.cfr φ δ₀ (width (toE H))))
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.dcB row H.totalDegree (Raw.index H) a w l e p 0=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 have h₁:(toE H).totalDegree≤a:=(ajn _).le.trans hf₀.aay.1
 have h₂:idx (toE H)≤w:=(ajo _).le.trans hf₀.aay.2.1
 have h₄ (t:ℕ):=(ah7 hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [ajn,ajo] at h₄
 have hsav:=aiH.jXW hp ((ahg (toE H)).trans h.index.le) hQ
  (Plane.aPF h.derivative) h₄
 have hv:=ajm hA τ.positive (S.aAn (l:=l)) hμ IRSProfile.card_index hχ hf₀
 have hr (i:ℕ):=ahV hφ (ajp hA.prime.ne_zero) h₁ h₂ l i
 simp_rw [ajn,ajo] at hr
 obtain⟨v,hv',y,hy,hy',hny⟩:=sieve (ajw hφ hA) ajl (ahX φ l a w)
  (ahW φ l a w) (fun _=>ahU) (fun i _=>hr i)
  (fun P hP=>ahQ φ (ajv (ajl hP))) hsav hv
 obtain⟨he',ha,_,_,_,hs',hl,_⟩:=aiH.jXV hp
 obtain⟨i,hw,_,hnode⟩:=aiH.jXX hp
  ((ahg (toE H)).trans h.index.le) hQ (Plane.aPF h.derivative) hv'
 have hg:Gauge.agQ E δ₀ y i:=by
  rcases hguard with hm|⟨h₂,hg⟩
  · exact Plane.ae8 hφ hf hsep hd hb (by rwa[ajn]) hm hw hny hy'
  rw[h₂] at hw
  exact hg ((hf₀.aay.2.2.2.2).trans hl.le) hw hny hy'
 refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3
  ((ahW φ l a w (Nat.succ_le_succ hv')) hy') hny hg he' hl hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact bGx τ hdeg hμ hη hφ hf₀.allowed rfl le_rfl hy hz (hs hz) (he _ hz)
-- For a window without marked weights, allow an interpolation after a slope cut.
def uHB (b u a w l m e L h c:ℕ):Prop:=
 a≤l∧Biv.allowed (131071+h) L m e ∧
 ∀g≤u, ∃y δ,c6Y.aji b u g y L h l a w m e δ c
theorem uHC {χ:I→ℕ} {fee:a4v}
  (τ:bF6 ρ fam D S)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets) (hR:aeU k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdeg:(row.aaN=1∧(toE H).degreeOf 3≤1)∨(row.aaN=2∧(toE H).degreeOf 3≤5))
  (hguard:Multiplicity φ δ₀ row.mult∨(row.mult=2∧Plane.bnF.cfr φ δ₀ (width (toE H))))
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.dcB row H.totalDegree (Raw.index H) a w l e p 0=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee ∨
   uHB H.totalDegree (Raw.index H) a w l m e (altitude (131071+D.natDegree) H)
    D.natDegree o.cap):False:=by
 rcases hf₀ with hf₀ | ⟨hal,allow,hall⟩
 · exact neO τ hA h g hR hφ hf hs he ht₀ ht hd hrun hdeg hguard hQ ok ad3 hp
    hμ hχ hη hf₀
 obtain⟨cut,abe,hcut⟩:=hall _ (c6Y.c6Z H)
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 have h₁:(toE H).totalDegree≤a:=(ajn _).le.trans hcut.aay.1
 have h₂:idx (toE H)≤w:=(ajo _).le.trans hcut.aay.2
 have h₄ (t:ℕ):=(ah7 hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [ajn,ajo] at h₄
 have hsav:=aiH.jXW hp ((ahg (toE H)).trans h.index.le) hQ
  (Plane.aPF h.derivative) h₄
 obtain⟨v,hv',y,hy,hy',hny⟩:=c6Y.interpolate hA τ.positive S hμ
  IRSProfile.card_index hφ hcut hsav
 obtain⟨he',ha,_,_,_,hs',hl,_⟩:=aiH.jXV hp
 obtain⟨i,hw,_,hnode⟩:=aiH.jXX hp
  ((ahg (toE H)).trans h.index.le) hQ (Plane.aPF h.derivative) hv'
 have hg:Gauge.agQ E δ₀ y i:=by
  rcases hguard with hm|⟨h₂,hg⟩
  · exact Plane.ae8 hφ hf hsep hd hb (by rwa[ajn]) hm hw hny hy'
  rw[h₂] at hw
  exact hg ((hal).trans hl.le) hw hny hy'
 refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3
  ((ahW φ l a w (Nat.succ_le_succ hv')) hy') hny hg he' hl hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 refine bGx (t:=0) (m:=m) (e:=e) τ hdeg hμ hη hφ ?_ ?_ ?_ hy hz (hs hz) (he _ hz)
 · simpa only[Nat.zero_mul,Nat.add_zero] using allow
 · simp only[Nat.zero_mul,Nat.add_zero]
 · simp only[Nat.zero_mul,Nat.add_zero]
   exact le_rfl
def c6x (b u L h n s U r p:ℕ) (row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  o.dcB row b u a w l e p 0=true ∧
  (aji b u a w l m e r t L h n o.cap s U fee∨uHB b u a w l m e L h o.cap)
def a5l (d mult top b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) 0 ∧
  c6x b u L h n s U r p row ∧
  row.q=top∧row.mult=mult∧row.aaN=(if d=2 then 2 else 1) ∧
  (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem c6Q
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdeg:(toE H).degreeOf 3≤(if d=2 then 5 else 1))
  (hw:width (toE H)≤top)
  (hguard:Multiplicity φ δ₀ mult∨(mult=2∧Plane.bnF.cfr φ δ₀ (width (toE H))))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:a5l d mult top H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hm,hz,hs',ht'⟩:=hplans
 have hv:=hc'.regular hh.full g.toMidSetup hh.aaS
 have hs:active⊆akt fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have hweight:abo Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:bGe (toE H) g.d jets T row.s row.t:=by
  by_cases hd₂:d=2
  · simp only[hd₂,ite_true] at hs' ht'
    exact bGe.agv (g.afc h'.inside) h'.afN he hl
     (hok.positive.trans hok.bn4) hs' ht'
  simp only[hd₂,ite_false] at hs' ht' hdeg
  have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
   pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
  exact bGe.linear (g.afc h'.inside) h'.afN he hl
   (hok.positive.trans hok.bn4) hs' ht' h₃
 rw[zero_add] at hv'
 refine uHC τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun ?_ ?_ (by rwa[hq]) hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
 · by_cases hd₂:d=2
   · exact .inr ⟨by simpa only[hd₂,ite_true] using hz,by simpa only[hd₂,ite_true] using hdeg⟩
   exact .inl ⟨by simpa only[hd₂,ite_false] using hz,by simpa only[hd₂,ite_false] using hdeg⟩
 rw[hm]
 exact hguard
end cfA
end aaa.aap
end
end
