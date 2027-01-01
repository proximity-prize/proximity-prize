import ProximityPrize.SubmissionLower.SlideAngle19
import ProximityPrize.SubmissionLower.SiftJet18
import ProximityPrize.SubmissionLower.AngularTier18
import ProximityPrize.SubmissionLower.BrVault19
import ProximityPrize.SubmissionLower.BrDeep19
import ProximityPrize.SubmissionLower.MidRoles18
import ProximityPrize.SubmissionLower.LedgerDeck19
import ProximityPrize.SubmissionLower.WideRows
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
/-!
The auction on the last coefficient extends beyond the degree of the
moving polynomial.  The term 2*l*score₀ in JetFacet.single_base pays for
the part of the contact above l.  The underlying single-factor and moving
estimates are those of JetFacet and JointToll.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{h:Polynomial Φ}
 {a l:ℕ}{z:Φ}{v:Scale Φ}{μ τ σ α β:ℚ}
def ridge(μ σ L k:ℚ):=
 μ*auctionWidth μ (min σ L) k*(min σ L-k)+2*L*μ*(σ-min σ L)
theorem ridge_pos(hμ:0<μ)(hk:0<α)(ha:α< min σ τ):
  0<ridge μ σ τ α:=by
 have ht:=hk.trans ha
 have hl:=ht.trans_le (min_le_right σ τ)
 exact add_pos_of_pos_of_nonneg
  (mul_pos (mul_pos hμ (auctionWidth_pos _ ht hk)) (sub_pos.mpr ha))
  (mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left σ τ)))
theorem ridge_price(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/40)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤min σ l)(hs:μ*σ≤score v μ (taylor z h)):
  Holds v (collision h l) (ridge μ σ l a):=by
 rcases le_total σ (l:ℚ) with ht₀|ht₀
 · rw[min_eq_left ht₀] at ha
   simpa only[ridge,min_eq_left ht₀,sub_self,mul_zero,add_zero] using
    auctionRetained ht hz hμ hh hl hu ha ht₀ hs
 refine(single_base ht hz hμ hc hh hl).mono ?_
 rw[min_eq_right ht₀] at ha
 rw[ridge,min_eq_right ht₀,auctionWidth,if_pos hc,discreteWidth]
 have h₁:μ*σ≤ score v 0 h+μ*lift v μ z h:=by
  rw[gain_eq hμ,gain,add_sub_cancel];exact hs
 have h₂:μ*lift v μ z h≤μ*l:=by
  rw[gain_eq hμ]
  exact(gain_le hz hμ.le hh).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hμ.le)
 linarith only[mul_le_mul_of_nonneg_left h₁ (show 0≤(l:ℚ) by positivity),
  mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ha),
  mul_nonneg hμ.le (sq_nonneg (lift v μ z h-l))]
theorem ridge_ratio(hμ:0<μ)(hk:0<α)(ha:α≤β)(hb:β≤min σ τ):
  (min σ τ*min σ τ-β*β)*ridge μ σ τ α ≤
   ridge μ σ τ β*(min σ τ*min σ τ):=by
 have ht:=(hk.trans_le (ha.trans hb)).trans_le (min_le_right σ τ)
 have hp:=mul_nonneg (show 0≤2*τ*μ by positivity)
  (sub_nonneg.mpr (min_le_left σ τ))
 unfold ridge
 linarith only[auction_ratio hμ hk ha hb,mul_nonneg (sq_nonneg β) hp]
end Aster71.Gauge
end
end
section
/-! Extends the local and deck arguments in middle_check’s SlideJet19 and SiftJet18. The moving polynomial keeps the common ceil cutoff. -/
section RidgeFacetToll
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
private theorem moving_ratio{τ₀ q r v:ℚ}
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
theorem Local.siftedRidge19{τ₀:ℚ}(hτ₀:0<τ₀)(hcut:τ₀≤ min τ l)(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:∀f∈parts h,coeffDer δ f=0→a<copies h f→f.eval z≠0→lift v μ z f≤0)(hcμ:μ≤1/40)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ₀⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ₀⌉₊ ≠ 0 →
   0<a→(a:ℚ)< min τ l→1≤x/(ridge μ τ l a)+y/(τ₀*τ₀):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 let t:=min τ (l:ℚ)
 have h₁:=ridge_pos hμ (by exact_mod_cast ha₀:(0:ℚ)<a) hlt
 have h₂:0<t*t:=mul_pos ht ht
 have h₂':0<τ₀*τ₀:=by positivity
 have h₃:=hv.sloped hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(ridge_price ht' hz hμ hcμ hh hl hu hlt.le h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂'.le)
 let F:=(parts h).filter (fun f=>0<lift v μ z f)
 have ha':∃f∈F,a<copies h f:=by
  unfold free at ht'
  push Not at ht'
  obtain⟨f,hf,hg,hb⟩:=ht'
  exact⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
 obtain⟨g,hg,hb⟩:=ha'
 obtain⟨f,hf,hmax⟩:=exists_max_image F (copies h) ⟨g,hg⟩
 have hb':=hb.trans_le (hmax g hg)
 obtain⟨hf,hg⟩:=mem_filter.mp hf
 have hfree:free v μ z h (copies h f):=fun j hj pos=>
  hmax j (mem_filter.mpr ⟨hj,pos⟩)
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hm f hf hd₀ hb' he')
 have hm':=(moving_gain_capped (a:=⌈τ₀⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ₀≤(⌈τ₀⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(copies h f:ℚ)≤min τ l
 · have hv₀:=moving_ratio hτ₀ hcut hcast ht'' (Nat.cast_nonneg _) hm'
   have hr:=(ridge_price hfree hz hμ hcμ hh hl hu ht'' h₃ hn₁).trans hxy
   have hq:=ridge_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤copies h f) ht''
   have hz₂:(t*t-(copies h f:ℚ)*copies h f)/(t*t)≤x/(ridge μ τ l a):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ hv₀)
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=hcut.trans (le_of_not_ge ht'')
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂').mpr
  ((mul_le_mul (le_min hcast hh') hh' hτ₀.le (hτ₀.le.trans (le_min hcast hh'))).trans hm'))
end Aster71.Gauge
end
end RidgeFacetToll
section RidgeFacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Swell.Slide19
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
variable{d₀:Derivation ℤ E E}
theorem Setting.siftedRidge19[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  {Q₀:Polynomial E}(hq:Q₀≠0)
  (hguard:∀z∈I₀,Q₀.eval (ζ z)≠0→ ∀ν:ℚ,0<ν→ ∀f∈parts h,coeffDer δ f=0 →
   k<copies h f→f.eval (algebraMap E Φ (ζ z))≠0 →
   lift (v₀ z) ν (algebraMap E Φ (ζ z)) f≤0)
  (hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧ν≤1/40 ∧
   Price μ τ k≤ridge ν σ l k∧slanted φ (j₀ z) ν σ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤(Q₀.natDegree:ℚ)+auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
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
 have hg:=hd.growth hb.scene.standard hb.model.law hs ht hcap
 have he:=collision_ne hh (hlen.trans_lt hl) l
 have he':=moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
  (collision_space E hh hlen) he hsI
 have hy:=hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
  (moving_space E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[charge_add,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=moving δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*auctionWidth μ τ k*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hz₀,hne⟩:=mem_filter.mp hI
  obtain⟨hZ,hgood⟩:=mem_filter.mp hz₀
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  obtain⟨ν,σ,hν,hτσ,hσ,hprice,hsl⟩:=hslant z hZ
  have ht₀:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
  have hpos:0<Price μ τ k:=
   mul_pos (mul_pos hμ (auctionWidth_pos μ ht₀ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
  have hx₀:0≤x z:=le_max_left ..
  have hcut:=le_min hτσ hτ
  have ht':=hk.trans_le hcut
  have hs₀:=hv.siftedRidge19 ht₀ hcut (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hν hh (hv.roof hh hp) hlen hne
   (hguard z hZ hgood ν hν) hσ hsl (x z) (y z)
   hx₀ (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ ht'
  exact hs₀.trans (add_le_add (div_le_div_of_nonneg_left hx₀ hpos hprice) le_rfl)
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=auctionWidth_pos μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,auctionCost,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end Aster71.Deck
end
end RidgeFacetDeck
end
section
/-! A quadratic lower bound on the contact below the degree, continued
with the contribution of the leading coefficient beyond the degree. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Ridge19
open Gauge Slide19
def quad(K x:ℚ):=(38*x+40*K)*(x-K)
def roof(K L x:ℚ):=quad K (min x L)+78*L*(x-min x L)
variable{y K L P ε z R B:ℚ}
theorem on_line(hP:0<P)(hR:0<R)(hz:0≤z)
  (h₀:B≤R*quad K y)
  (h₁:ε*B≤R*P*(76*y+2*K) ∨
   (ε*B-R*P*(76*y+2*K))^2≤152*R*P^2*(R*quad K y-B)):
  B+ε*B*z≤R*quad K (y+P*z):=by
 have hh:0≤R*quad K y-B:=sub_nonneg.mpr h₀
 have he:0≤R*quad K y-B+38*R*P^2*z^2-(ε*B-R*P*(76*y+2*K))*z:=by
  rcases h₁ with h|h
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
     (sub_nonpos.mpr h) hz).trans (add_nonneg hh (by positivity)))
  apply nonneg_of_mul_nonneg_right _ (show 0<152*R*P^2 by positivity)
  linarith only[h,sq_nonneg (76*R*P^2*z-(ε*B-R*P*(76*y+2*K)))]
 unfold quad at he ⊢
 linarith only[he]
theorem on_roof(hP:0<P)(hR:0<R)(hz:0≤z)(hy:y≤L)
  (h₀:B≤R*quad K y)(hl:ε*B≤R*P*(78*L))
  (h₁:ε*B≤R*P*(76*y+2*K) ∨
   (ε*B-R*P*(76*y+2*K))^2≤152*R*P^2*(R*quad K y-B)):
  B+ε*B*z≤R*roof K L (y+P*z):=by
 unfold roof
 rcases le_total (y+P*z) L with h|h
 · rw[min_eq_left h,sub_self,mul_zero,add_zero]
   exact on_line hP hR hz h₀ h₁
 let t:=(L-y)/P
 have ht:0≤t:=div_nonneg (sub_nonneg.mpr hy) hP.le
 have hx:y+P*t=L:=by rw[show P*t=L-y from mul_div_cancel₀ _ hP.ne'];ring
 have hz':t≤z:=le_of_mul_le_mul_left (by linarith only[hx,h]:P*t≤P*z) hP
 have h₂:=on_line hP hR ht h₀ h₁
 rw[hx] at h₂
 rw[min_eq_right h]
 linarith only[h₂,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hz'),
  congrArg (fun a:ℚ=>R*(78*L)*a) hx]
theorem roof_project(μ S k l:ℚ)(hc:μ≤1/40):
  ridge μ (S/1107) l k=μ*roof (1107*k) (1107*l) S/(39*1107^2):=by
 rw[ridge,auctionWidth,if_pos hc,discreteWidth]
 have h:min (S/1107) l=min S (1107*l)/1107:=by
  rcases le_total S (1107*l) with h|h
  · rw[min_eq_left h,min_eq_left (show S/1107≤l by linarith)]
  rw[min_eq_right h,min_eq_right (show l≤S/1107 by linarith)]
  ring
 rw[h]
 unfold roof quad
 ring
theorem price_project(μ y k:ℚ)(hc:μ≤1/40):
  Price μ (y/1107) k=μ*quad (1107*k) y/(39*1107^2):=by
 rw[Price,auctionWidth,if_pos hc,discreteWidth,quad];ring
end Aster71.Swell.Ridge19
end
end
section
/-! Contact with excess evaluated on the full line and its continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Ridge19
open Gauge Slide19
variable{k l y ε e:ℕ}{μ R B:ℚ}
def Angle(k l e ε y:ℕ)(μ τ:ℚ):Prop:=
 ∀δ:ℕ, ∃ν σ:ℚ,0<ν∧τ≤σ∧ν≤1/40 ∧
  (47215+(ε:ℚ)*δ)*(ν*σ)≤y+(e:ℚ)*δ ∧
  1107*σ≤y+(e:ℚ)*δ∧Price μ τ k≤ridge ν σ l k
theorem angle(he:0<e)(hR:0<R)(hy:(y:ℚ)≤1107*l)(hμ:μ≤1/40)
  (hpay:μ*quad (1107*k) y=1107*B/(47215*R))
  (h₀:B≤R*quad (1107*k) y)
  (hl:ε*B≤R*(47215*e)*(78*(1107*l)))
  (h₁:ε*B≤R*(47215*e)*(76*y+2*(1107*k)) ∨
   (ε*B-R*(47215*e)*(76*y+2*(1107*k)))^2≤
    152*R*(47215*e)^2*(R*quad (1107*k) y-B)):
  Angle k l e ε y μ (y/1107):=by
 intro δ
 let S:=(y:ℚ)+(e:ℚ)*δ
 let ν:=1107/(47215+(ε:ℚ)*δ)
 have hp:0<47215+(ε:ℚ)*δ:=by positivity
 have hν:0<ν:=div_pos (by decide) hp
 have hc:ν≤1/40:=(div_le_iff₀ hp).mpr (by
  linarith only[show 0≤(ε:ℚ)*δ by positivity])
 refine⟨ν,S/1107,hν,div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
  (by decide),hc,?_,?_,?_⟩
 · unfold ν S
   apply le_of_eq
   field_simp
 · unfold S
   linarith
 have h:=on_roof (show(0:ℚ)<47215*e by positivity) hR
  (show(0:ℚ)≤δ/47215 by positivity) hy h₀ hl h₁
 rw[show(y:ℚ)+47215*e*(δ/47215)=S by unfold S;ring] at h
 rw[price_project _ _ _ hμ,roof_project _ _ _ _ hc,hpay]
 apply div_le_div_of_nonneg_right _ (by positivity)
 unfold ν
 field_simp
<;>linarith only[h]
theorem toll_real{m n p y:ℚ}
  (hy:0<y)(hR:0<R)(hB:0<B)(hμ:μ≤1/40)
  (hpay:μ*quad (1107*k) y=1107*B/(47215*R))
  (hr:R=p*y*y-1107*(1107*(m+n)+n*y))
  (hb:B=39*1107*m*47215*y*y+1):
  (m+n)/((y/1107)*(y/1107))+n/(y/1107)+m/Price μ (y/1107) k<p:=by
 rw[price_project _ _ _ hμ,hpay]
 have hh:m/(1107*B/(47215*R)/(39*1107^2))<R/(y*y):=by
  field_simp
 <;>linarith only[hb]
 refine(add_lt_add_right hh _).trans_le ?_
 field_simp
<;>linarith only[hr]
end Aster71.Swell.Ridge19
end
end
section
/-! Gross billing and toll from middle_check’s SlideNode19 and Bill18. The new cut uses a quadratic on the full line. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell.Ridge19
set_option backward.isDefEq.respectTransparency false
open Lane18
open Deck Gauge Koala73.Geometry
variable{row:Lane18}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
private theorem gross_eq(ok:Lane18.Allowed b u row)(a w:ℕ):
  (Lane18.gross row b u a w:ℚ)=36*Lane18.pairPrice row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.spacing.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold Lane18.gross Lane18.pairPrice
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring
private theorem pairPrice_le(ok:Lane18.Allowed b u row)(a w:ℕ):
  Lane18.pairPrice row b u a w≤1000000*(Lane18.bill row b u a w:ℚ):=by
 have he:=gross_eq ok a w
 have hh:(Lane18.gross row b u a w:ℚ)≤36000000*(Lane18.bill row b u a w:ℚ):=by
  exact_mod_cast (show Lane18.gross row b u a w≤36000000*Lane18.bill row b u a w by unfold Lane18.bill;omega)
 linarith only[he,hh]
private def Slash(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.auctionWidth μ τ k*(τ-k))<p
private theorem toll(ok:Lane18.Allowed b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:Slash p (Lane18.both row b u a w l) (Lane18.drift row b u l) k μ τ):
  Deck.auctionCost l k μ τ (Lane18.pairPrice row b u a w) (Lane18.pairPrice row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.auctionWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*Lane18.pairPrice row b u a w≤1000000*(Lane18.both row b u a w l:ℚ):=by
  unfold Lane18.both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*Lane18.pairPrice row b u (b-1) (u-2)≤1000000*x*(Lane18.drift row b u l:ℚ):=by
  unfold Lane18.drift
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (Lane18.drift row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(Lane18.both row b u a w l:ℚ)+1000000*(τ+1)*(Lane18.drift row b u l:ℚ))/(τ*τ) =
   1000000*(((Lane18.both row b u a w l:ℚ)+Lane18.drift row b u l)/(τ*τ)+(Lane18.drift row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((Lane18.both row b u a w l:ℚ)+Lane18.drift row b u l)/(τ*τ)+(Lane18.drift row b u l:ℚ)/τ+
  (Lane18.both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def quota(p m n k y l e ε:ℕ):Bool:=
 let R:=p*y*y-1107*(1107*(m+n)+n*y)
 let B:=39*1107*m*47215*y*y+1
 let P:=47215*e
 let W:=(38*y+40*(1107*k))*(y-1107*k)
 decide (B≤R*W∧ε*B≤R*P*(78*(1107*l)) ∧
  (ε*B-R*P*(76*y+2*(1107*k)))^2≤152*R*P^2*(R*W-B))
def nodeTest19(row:Lane18)(b u a w l e p k y:ℕ):Bool:=
 decide (0<k∧1107*k<y∧y≤1107*l) &&
  quota p (Lane18.both row b u a w l) (Lane18.drift row b u l) k y l e row.hazard
private theorem quota_sound{ε:ℕ}(ha:1107*k<y)(hb:y≤1107*l)
  (he:0<e)(ht:quota p m n k y l e ε=true):
  ∃μ:ℚ,0<μ∧Angle k l e ε y μ (y/1107)∧Slash p m n k μ (y/1107):=by
 let R:=p*y*y-1107*(1107*(m+n)+n*y)
 let B:=39*1107*m*47215*y*y+1
 let P:=47215*e
 let W:=(38*y+40*(1107*k))*(y-1107*k)
 have hall:B≤R*W∧ε*B≤R*P*(78*(1107*l)) ∧
   (ε*B-R*P*(76*y+2*(1107*k)))^2≤152*R*P^2*(R*W-B):=
  of_decide_eq_true ht
 obtain⟨h₀,hl,h₁⟩:=hall
 have hB:0<B:=Nat.succ_pos _
 have hRW:0<R*W:=hB.trans_le h₀
 have hR:=Nat.pos_of_mul_pos_right hRW
 have hW:=Nat.pos_of_mul_pos_left hRW
 have h₀':(B:ℚ)≤R*W:=by exact_mod_cast h₀
 have h₁':(ε:ℚ)*B≤R*P*(76*y+2*(1107*k)) ∨
   ((ε:ℚ)*B-R*P*(76*y+2*(1107*k)))^2≤152*R*(P:ℚ)^2*(R*W-B):=by
  rcases le_total (ε*B) (R*P*(76*y+2*(1107*k))) with hh|hh
  · exact Or.inl (by exact_mod_cast hh)
  right
  have hh':=(Nat.cast_le (α:=ℚ)).mpr h₁
  rw[Nat.cast_pow,Nat.cast_sub hh,Nat.cast_mul _ (R*W-B),Nat.cast_sub h₀] at hh'
  push_cast at hh'
  exact hh'
 have heq:(W:ℚ)=quad (1107*k) y:=by
  unfold W quad
  rw[Nat.cast_mul,Nat.cast_sub ha.le]
  push_cast
  rfl
 let μ:=(1107:ℚ)*B/(47215*R*W)
 have hw:0<(W:ℚ):=by exact_mod_cast hW
 have hr:0<(R:ℚ):=by exact_mod_cast hR
 have hμ:0<μ:=by unfold μ;positivity
 have hsmall:μ≤1/40:=by
  apply(div_le_iff₀ (show 0<(47215:ℚ)*R*W by positivity)).mpr
  linarith only[h₀',(show 0≤(B:ℚ) by positivity)]
 have hpay:μ*quad (1107*k) y=1107*(B:ℚ)/(47215*R):=by
  rw[←heq];unfold μ;field_simp
 refine⟨μ,hμ,angle he hr (by exact_mod_cast hb) hsmall hpay ?_ ?_ ?_,?_⟩
 · rw[←heq];exact h₀'
 · unfold P at hl
   exact_mod_cast hl
 · rw[←heq]
   unfold P at h₁'
   push_cast at h₁'
   exact h₁'
 have ht:0<(y:ℚ):=by exact_mod_cast ((Nat.zero_le _).trans_lt ha)
 refine toll_real ht hr (by exact_mod_cast hB) hsmall hpay ?_ ?_
 · unfold R at hR ⊢
   rw[Nat.cast_sub (show 1107*(1107*(m+n)+n*y)≤p*y*y by omega)]
   push_cast
   rfl
 · unfold B;push_cast;ring
theorem node_sound19(h:nodeTest19 row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:Lane18.Allowed b u row):
  ∃μ τ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧Angle k l e row.hazard y μ τ ∧
   Deck.auctionCost l k μ τ (Lane18.pairPrice row b u a w) (Lane18.pairPrice row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hk,ha,hb⟩,h⟩:=h
 have hτ:(k:ℚ)<y/1107:=by
  have ha':(1107:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 have hb':(y:ℚ)≤1107*l:=by exact_mod_cast hb
 obtain⟨μ,hμ,hall,hq⟩:=quota_sound ha hb he h
 exact⟨μ,y/1107,hμ,hk,hτ,by linarith,hall,toll ok hl hμ hk hτ hq⟩
end Aster71.Swell.Ridge19
end
end
section
/- Based on middle_check’s SlideSelect19 and DirectSelect18 with the extended degree estimate. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
namespace Direct18
open Lane18
variable{row:Lane18}{ρ:K →+* k₀}
theorem nbb7
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (run:Runs18 H g.d J I₀ row.s row.t)(ok:Lane18.Allowed b u₁ row)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (hd:Follows φ H g.d δ)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈Banner.roof φ l a w (w+1))(h₀:h≠0)(hg:Guarded E δ h k)
  (he':0<e)(hl:l<4000000)
  (hnode:Ridge19.nodeTest19 row b u₁ a w l e p k n=true)(hd':d≤1107)
  (hsl:∀z∈I₀,∃Δ:ℕ,∀i' j':ℕ,
   (47215+row.hazard*Δ)*j'+d*i'≤n+e*Δ→h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=nby8 hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,hμ,hk₀,hk',hτ,hangle,htoll⟩:=Ridge19.node_sound19 hnode he' hl ok
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧ν≤1/40 ∧
   Slide19.Price μ τ k≤ridge ν σ l k∧slanted φ (J z) ν σ (algebraMap E Φ (ζ z)) h:=by
  intro z hz
  obtain⟨Δ,hΔ⟩:=hsl z hz
  obtain⟨ν,σ,hν,hτσ,hσ,h₁,h₂,h₃⟩:=hangle Δ
  refine⟨ν,σ,hν,hτσ,hσ,h₃,?_⟩
  intro i' j' hij
  have hσ':0<σ:=(lt_of_le_of_lt (Nat.cast_nonneg _) hk').trans_le hτσ
  have h₄:=Slide19.threshold hν hσ' h₁ h₂ (by exact_mod_cast hd':(d:ℚ)≤1107) hij
  exact hΔ i' j' (by exact_mod_cast h₄)
 have hsum:=hSet.siftedRidge19 hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ ν hν f hfx hder hcopies hne=>
   (hSet.points z hzi).no_gain (isAlgebraic_algebraMap _) hν (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[Lane18.ticket_pair row hB,Lane18.ticket_pair row hB,Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
 exact hcost.not_ge (hsum.trans htoll)
end Direct18
end Aster71.Swell
end
end
section
/-! Adapts BrVault19 using the extended leading coefficient estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.RidgeLedger19
open Contact Banner
variable {b u g p i j:ℕ} {row:Lane18}
def test (dep:ℕ) (o:Tiers) (row:Lane18) (b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Ridge19.nodeTest19 row b u a w l e p)
  (fun k=>(l-k)*Brunn18.na78 b u a w (k+1) dep)
  (Direct18.initial a w b u l) l (Angular18.last 6 row.q u w)
end Aster71.Swell.RidgeLedger19
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 RidgeLedger19
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ} {f h:Polynomial Φ} {V:Submodule E (Polynomial Φ)}
 {o:Tiers} {row:Lane18}
variable {q trim:ℕ}
variable {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
 {R H:Form k} {D:Polynomial k} {ι:Type} [Fintype ι] {pin msg:ι→k} {μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k} {δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {χ:ι→ℕ} {r t:ℕ} {fee:Bill}
variable {dep:ℕ}
theorem ridge_interpolate {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:Axis k) (hlarge:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3) (hdeep:Brunn18.naq5 φ δ₀ dep) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=ledger_forbid hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.bounds.1
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.bounds.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have htest:Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine Flux18.trimmed (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
   have hh':=Brunn18.nbh8 hφ hr hn hd hg hdeep hx hse
    (by rwa[base_degree]) (by rwa[base_index])
    hlarge h₂ h₃ hi hl hsm hs hbad
   rwa[base_degree,base_index] at hh'
 intro h h₀ hz
 by_contra hbad
 rw[mul_assoc] at hsm
 have hv₀:=Divisor18.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
 exact Angular18.endpoint (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
  (by simpa only[Angular18.many,lt_self_iff_false,false_and,ite_false] using hv₀)
end Aster71.Swell.MarkMove18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace MarkMove18
open RidgeLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
theorem ridge_forbid {χ:I→ℕ} {fee:Bill}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets) (hR:ShortEq k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:3≤(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hhz:row.hazard=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,hlarge,hsmall,_⟩:=hf₀.bounds
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=ridge_interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.vanishes _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.nbb7 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end MarkMove18
end Aster71.Swell
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace MarkMove18
open RidgeLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
def RidgeBurn (dep b u L h n s U r p:ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  RidgeLedger19.test dep o row b u a w l e p=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def RidgePlan (dep b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:Lane18),Lane18.Allowed b u row ∧
  Grant18 b u N p 0∧Grant18 b u N (p+1) 0 ∧
  RidgeBurn dep b u L h n s U r p row ∧
  row.q=u∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem ridge_solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:3≤(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:RidgePlan dep H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
 have hv:=hc'.regular hh.full g.toMidSetup hh.large
 have hs:active⊆hits fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.large.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have hweight:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:Runs18 (toE H) g.d jets T row.s row.t:=by
  exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
   (hok.positive.trans hok.spacing) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (width_bound _).trans hh.full.index.le
 exact ridge_forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end MarkMove18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
/-- Remove every denominator in a principal equation, without changing its line. -/
theorem Fundamental19.nob6(k:Type)[Field k][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](hP:Fundamental19 φ f P r):
  ∃(L:Form k) (c:E),c≠0∧Prime L∧0<L.totalDegree ∧
   lastPoly E (MvPolynomial.map (algebraMap (Polynomial k) E) L)=C (MvPolynomial.C c)*P:=by
 let J:Form k →+* Polynomial (Three E):=
  (lastPoly E).toAlgHom.toRingHom.comp (MvPolynomial.map (algebraMap (Polynomial k) E))
 obtain⟨⟨A,⟨D,hd⟩⟩,ha⟩:=IsLocalization.surj (den k) ((lastPoly E).symm P)
 obtain⟨q,hq,rfl⟩:=hd
 let a:=algebraMap (Polynomial k) E q
 have h₀:a≠0:=(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
 have h₁:J A=P*C (MvPolynomial.C a):=by
  change (lastPoly E).symm P*(algebraMap (Form k) (Four E)) (MvPolynomial.C q) =
   (algebraMap (Form k) (Four E)) A at ha
  rw[MvPolynomial.algebraMap_def,MvPolynomial.map_C] at ha
  change lastPoly E (MvPolynomial.map (algebraMap (Polynomial k) E) A)=_
  rw[←ha,map_mul,AlgEquiv.apply_symm_apply]
  exact congrArg (P * ·) ((lastPoly E).commutes a)
 have hu:J A≠0:=h₁ ▸ mul_ne_zero hP.prime.ne_zero (C_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr h₀))
 have hz:(rootEval φ f).comp J A=0:=(hP.vanishes _).mpr ⟨_,h₁⟩
 obtain⟨L,hL,⟨B,hb⟩,hl⟩:=prime_vanishing _ A (ne_of_apply_ne J (by rwa[map_zero])) hz
 obtain⟨V,hv⟩:=(hP.vanishes (J L)).mp hl
 have hx:V*J B=C (MvPolynomial.C a):=by
  rw[hb,map_mul,hv,mul_assoc] at h₁
  exact mul_left_cancel₀ hP.prime.ne_zero h₁
 let W₀:=(lastPoly E).symm V
 have he:W₀*MvPolynomial.map (algebraMap (Polynomial k) E) B=MvPolynomial.C a:=by
  apply(lastPoly E).injective
  rw[map_mul,show lastPoly E W₀=V from (lastPoly E).apply_symm_apply V]
  exact hx.trans ((lastPoly E).commutes a).symm
 have hn:W₀*MvPolynomial.map (algebraMap (Polynomial k) E) B≠0:=he.symm ▸ MvPolynomial.C_ne_zero.mpr h₀
 have hy:W₀.totalDegree=0:=by
  have ht:=congrArg MvPolynomial.totalDegree he
  rw[MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn)
   (right_ne_zero_of_mul hn),MvPolynomial.totalDegree_C] at ht
  omega
 have hy':=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hy
 have hc:W₀.coeff 0≠0:=
  MvPolynomial.C_ne_zero.mp (hy' ▸ left_ne_zero_of_mul hn)
 have hL':lastPoly E (MvPolynomial.map (algebraMap (Polynomial k) E) L) =
   C (MvPolynomial.C (W₀.coeff 0))*P:=by
  have he':V=C (MvPolynomial.C (W₀.coeff 0)):=
   ((lastPoly E).apply_symm_apply V).symm.trans
    ((congrArg (lastPoly E) hy').trans ((lastPoly E).commutes _))
  exact hv.trans (by rw[he',mul_comm])
 refine⟨L,W₀.coeff 0,hc,hL,?_,hL'⟩
 have hpos:=((Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower)
 have hb':=MvPolynomial.degreeOf_le_totalDegree L 3
 have hv':=congrArg Polynomial.natDegree hL'
 rw[lastDegree,MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective ..),
  natDegree_mul (C_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr hc)) hP.prime.ne_zero,natDegree_C,zero_add] at hv'
 omega
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- First three jet coordinates are projected to Φ. The final coordinate stays free. -/
def sheet19(k:Type)[Field k][Algebra (Polynomial k) E](φ:Four E →ₐ[E] Φ):
  Form k →+* Polynomial Φ:=
 (Polynomial.mapRingHom (atFirst φ)).comp
  ((lastPoly E).toAlgHom.toRingHom.comp (MvPolynomial.map (algebraMap (Polynomial k) E)))
theorem nb5L(Q:Form k):
  sheet19 k φ Q=(lastPoly E (toE Q)).map (atFirst φ):=rfl
variable[CharP Φ 2130706433]
theorem Fundamental19.neo5(hP:Fundamental19 φ f P r)(hu:P.natDegree<2130706433):
  ¬ f∣derivative (P.map (atFirst φ)):=by
 have hp:=(Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower
 have hn:derivative P≠0:=by
  intro h
  have h₀:=congrArg (fun p:Polynomial (Three E)=>p.coeff (P.natDegree-1)) h
  change (derivative P).coeff (P.natDegree-1)=(0:Polynomial (Three E)).coeff (P.natDegree-1) at h₀
  rw[coeff_derivative,←Nat.cast_succ,Nat.sub_add_cancel hp,coeff_natDegree,coeff_zero] at h₀
  have hh:=(mul_eq_zero.mp h₀).resolve_left (leadingCoeff_ne_zero.mpr hP.prime.ne_zero)
  have hz:=congrArg (atFirst φ) hh
  rw[map_natCast,map_zero,CharP.cast_eq_zero_iff Φ 2130706433] at hz
  rw[Nat.succ_eq_add_one,Nat.sub_add_cancel hp] at hz
  exact Nat.not_dvd_of_pos_of_lt hp hu hz
 rw[derivative_map,←rootEval_iff,hP.vanishes]
 exact fun h=>(natDegree_derivative_lt hp.ne').not_ge (natDegree_le_of_dvd h hn)
/-- Multiplicity is preserved upon contraction to the primitive integral equation. -/
theorem Fundamental19.nu8D(hP:Fundamental19 φ f P r)(hu:P.natDegree<2130706433)
  {L:Form k}{c:E}(hc:c≠0)(hl:Prime L)(ht:0<L.totalDegree)
  (he:lastPoly E (toE L)=C (MvPolynomial.C c)*P)
  (hz:f^m∣sheet19 k φ R):L^m∣R:=by
 have hu':IsUnit (C (MvPolynomial.C c):Polynomial (Three E)):=
  ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C).map Polynomial.C
 have hiff (Q:Form k):f∣sheet19 k φ Q↔L∣Q:=by
  rw[nb5L,←rootEval_iff,hP.vanishes,←local_dvd (E:=E) hl ht,
   ←map_dvd_iff (lastPoly E),he,(associated_unit_mul_left P _ hu').dvd_iff_dvd_left]
 obtain⟨U,hU⟩:=(hiff L).mpr (dvd_refl _)
 have hn:¬ f∣U:=by
  intro hu₀
  have hda:f∣derivative (sheet19 k φ L):=by
   rw[hU,derivative_mul]
   exact dvd_add (dvd_mul_of_dvd_right hu₀ _) (dvd_mul_right _ _)
  rw[nb5L,he,Polynomial.map_mul,Polynomial.map_C,derivative_C_mul] at hda
  have hn₀:=hu'.map (Polynomial.mapRingHom (atFirst φ))
  change IsUnit (Polynomial.map (atFirst φ) (C (MvPolynomial.C c))) at hn₀
  rw[Polynomial.map_C] at hn₀
  apply hP.neo5 hu
  exact(associated_unit_mul_left _ _ hn₀).dvd_iff_dvd_right.mp hda
 induction m generalizing R with
 | zero=>simp
 | succ m ih=>
  obtain⟨Q,rfl⟩:=(hiff R).mp (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero m)) hz)
  rw[map_mul,hU,mul_assoc,pow_succ',mul_dvd_mul_iff_left (Fact.out:Irreducible f).ne_zero] at hz
  rw[pow_succ']
  exact mul_dvd_mul_left _
   (ih ((Fact.out:Irreducible f).prime.pow_dvd_of_dvd_mul_left m hn hz))
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
/-- Exchange the last jet variable with the exterior label. -/
def naF6(k:Type)[Field k]:Form k →+* Labels k:=
 MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
  (fun i=>if i=3 then Polynomial.X else C (fx i))
def naF5(k:Type)[Field k]:Labels k →+* Labels k:=
 Polynomial.eval₂RingHom (naF6 k) (C (fx 3))
theorem nbf0(a:Polynomial k):naF6 k (fc a)=C (fc a):=
 MvPolynomial.eval₂Hom_C ..
theorem na9b(i:Coord):naF6 k (fx i)=if i=3 then Polynomial.X else C (fx i):=by
 rw[naF6,MvPolynomial.eval₂Hom_X']
theorem na89(F:Form k):naF5 k (C F)=naF6 k F:=by
 change Polynomial.eval₂ _ _ (C F)=_
 rw[eval₂_C]
theorem nc0c(k:Type)[Field k]:naF5 k Polynomial.X=C (fx 3):=by
 change Polynomial.eval₂ _ _ Polynomial.X=_
 rw[eval₂_X]
theorem nc0d(F:Form k):naF5 k (naF6 k F)=C F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[nbf0,na89,nbf0]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,na9b]
  by_cases h:i=3
  · subst i;rw[if_pos rfl,nc0c,map_mul]
  rw[if_neg h,na89,na9b,if_neg h,map_mul]
theorem nb6a(p:Labels k):naF5 k (naF5 k p)=p:=by
 have he:(naF5 k).comp (naF5 k)=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  · intro x
    change naF5 k (naF5 k (C x))=C x
    rw[na89,nc0d]
  · change naF5 k (naF5 k Polynomial.X)=Polynomial.X
    rw[nc0c,na89,na9b,if_pos rfl]
 exact DFunLike.congr_fun he p
def nC5B(k:Type)[Field k]:Labels k ≃+* Labels k:=
 { toFun:=naF5 k
   invFun:=naF5 k
   left_inv:=nb6a
   right_inv:=nb6a
   map_add':=map_add _
   map_mul':=map_mul _ }
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem neo3(Q:Form k):
  sheet19 k φ Q=Banner.project k φ (naF6 k Q):=by
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[nb5L,MvPolynomial.map_C]
  have hc:lastPoly E (MvPolynomial.C (algebraMap (Polynomial k) E c)) =
    Polynomial.C (MvPolynomial.C (algebraMap (Polynomial k) E c)):=(lastPoly E).commutes _
  rw[hc,Polynomial.map_C,nbf0]
  change _=Polynomial.map (castJet k φ) _
  rw[Polynomial.map_C]
  simp[castJet,atFirst,Projection.lower]
 | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_mul,map_mul,hp]
  apply congrArg (_ * ·)
  rw[nb5L,MvPolynomial.map_X,na9b]
  change _=Polynomial.map (castJet k φ) _
  by_cases hi:i=3
  · subst i;rw[lastPolyX,Polynomial.map_X,if_pos rfl,Polynomial.map_X]
  let j:Fin 3:=⟨i.val,by omega⟩
  rw[if_neg hi,show i=j.castSucc from Fin.ext rfl,firstPolyX,Polynomial.map_C,Polynomial.map_C]
  simp[castJet,atFirst,Projection.lower]
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
section
variable{S W:Type} [CommRing S][IsDomain S][CommRing W]
 {F G:Polynomial S}
/-- The cofactor expansion for the constant column gives an integral Bézout combination. -/
theorem nc0b(σ:Polynomial S →+* W){q:W}(hf:F.natDegree≤r)
  (hg:G.natDegree≤e)(hr:0<r)(hF:q∣σ F)(hG:q∣σ G):
  q∣σ (C (syl F G e r).det):=by
 let M:=syl F G e r
 let z:Fin (e+r):=⟨0,by omega⟩
 have he:C M.det= ∑i,C (M.adjugate z i)*shifted F G e r i:=by
  ext j
  rw[finsetSum_coeff,coeff_C]
  simp only[coeff_C_mul]
  by_cases hj:j<e+r
  · let t:Fin (e+r):=⟨j,hj⟩
    change _=∑i,M.adjugate z i*M i t
    rw[←Matrix.mul_apply,Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,
     smul_eq_mul]
    by_cases h:j=0
    · subst j;simp[z,t]
    · rw[if_neg h,if_neg (by intro he;exact h (congrArg Fin.val he.symm)),mul_zero]
  rw[if_neg (by omega)]
  exact(Finset.sum_eq_zero fun i _=>by
   rw[coeff_eq_zero_of_natDegree_lt
    ((degree_shifted hf hg i).trans_le (not_lt.mp hj)),mul_zero]).symm
 change q∣σ (C M.det)
 rw[he,map_sum]
 apply Finset.dvd_sum
 intro i _
 rw[map_mul]
 apply dvd_mul_of_dvd_right
 induction i using Fin.addCases with
 | left i=>rw[shifted_left,map_mul];exact dvd_mul_of_dvd_right hF _
 | right i=>rw[shifted_right,map_mul];exact dvd_mul_of_dvd_right hG _
end
theorem nbr1(F:Form k):(Raw.flip F).natDegree≤n↔altitude 0 F≤n:=by
 rw[altitude_iff,natDegree_le_iff_coeff_eq_zero]
 constructor
 · intro h a ha
   simpa only[zero_mul,add_zero] using (natDegree_le_iff_coeff_eq_zero.mpr
    (show ∀j,n<j→(F.coeff a).coeff j=0 from fun j hj=>by
     rw[←Raw.flip_coeff,h j hj];simp))
 intro h j hj
 ext a
 rw[Raw.flip_coeff]
 simp only[MvPolynomial.coeff_zero,Finsupp.zero_apply]
 by_cases ha:a∈F.support
 · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    (by simpa only[zero_mul,add_zero] using h a ha) hj)
 rw[MvPolynomial.notMem_support_iff.mp ha,coeff_zero]
theorem nCz4{F G:Labels k}(hf:∀i,altitude 0 (F.coeff i)≤a)
  (hg:∀i,altitude 0 (G.coeff i)≤n)(e r:ℕ):
  altitude 0 (syl F G e r).det≤r*n+e*a:=by
 let v:Fin (e+r)→ℕ:=Fin.addCases (fun _:Fin e=>a) (fun _:Fin r=>n)
 have hb (i j:Fin (e+r)):(Raw.flip (syl F G e r i j)).natDegree≤v i:=by
  change (Raw.flip ((shifted F G e r i).coeff j.val)).natDegree≤_
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,coeff_X_pow_mul']
   simp only[v,Fin.addCases_left]
   split
   · exact(nbr1 _).mpr (hf _)
   simp
  | right i=>
   rw[shifted_right,coeff_X_pow_mul']
   simp only[v,Fin.addCases_right]
   split
   · exact(nbr1 _).mpr (hg _)
   simp
 apply(nbr1 _).mp
 rw[Matrix.det_apply',map_sum]
 apply natDegree_sum_le_of_forall_le
 intro σ _
 rw[map_mul,map_intCast,map_prod]
 apply natDegree_mul_le.trans
 rw[natDegree_intCast,zero_add]
 refine(natDegree_prod_le _ _).trans ((sum_le_sum fun i _=>hb (σ i) i).trans ?_)
 rw[Equiv.sum_comp,Fin.sum_univ_add]
 simp[v,Fin.addCases_left,Fin.addCases_right,add_comm]
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
theorem nc0i(F:Form k)(x:Shape)(j:ℕ):
  ((naF6 k F).coeff j).coeff x =
   if x 3=0 then F.coeff (x+Finsupp.single 3 j) else 0:=by
 induction F using MvPolynomial.induction_on generalizing x j with
 | C c=>
  rw[nbf0,coeff_C]
  by_cases h:j=0
  · subst j
    by_cases hx:x 3=0
    · simp[hx]
    have hn:0≠x:=by rintro rfl;exact hx rfl
    simp[hx,MvPolynomial.coeff_C,hn]
  have hn:0≠x+Finsupp.single 3 j:=by
   intro he
   have:=congrArg (fun y:Shape=>y 3) he
   simp at this
   omega
  simp[h,hn,MvPolynomial.coeff_C]
 | add p q hp hq=>
  rw[map_add,coeff_add,MvPolynomial.coeff_add,hp,hq,MvPolynomial.coeff_add]
  split<;>simp
 | mul_X p i hp=>
  rw[map_mul,na9b]
  by_cases hi:i=3
  · subst i
    rw[if_pos rfl]
    cases j with
    | zero=>
     rw[coeff_mul_X_zero]
     by_cases hx:x 3=0
     · simp[MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff,hx]
     simp[hx]
    | succ j=>
     rw[coeff_mul_X,hp,Finsupp.single_add,←add_assoc,MvPolynomial.coeff_mul_X]
  rw[if_neg hi,coeff_mul_C,MvPolynomial.coeff_mul_X',MvPolynomial.coeff_mul_X']
  have he:x+Finsupp.single 3 j-Finsupp.single i 1 =
    (x-Finsupp.single i 1)+Finsupp.single 3 j:=by
   ext y
   by_cases hy:y=i
   · subst y
     simp[Finsupp.tsub_apply,Finsupp.single_eq_of_ne hi]
   simp[Finsupp.tsub_apply,Finsupp.single_eq_of_ne hy]
  simp only[he,Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_eq_of_ne hi,
   add_zero,hp,Finsupp.tsub_apply,Finsupp.single_eq_of_ne (Ne.symm hi),tsub_zero]
  split<;>split<;>simp_all
theorem nc0j(F:Form k):(naF6 k F).natDegree=F.degreeOf 3:=by
 apply le_antisymm
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro j hj
   ext x
   rw[nc0i]
   have hx:x+Finsupp.single 3 j∉F.support:=by
    intro hx
    have hd:(x+Finsupp.single 3 j:Shape) 3≤F.degreeOf 3:=
     MvPolynomial.degreeOf_le_iff.mp le_rfl _ hx
    rw[Finsupp.add_apply,Finsupp.single_eq_same] at hd
    omega
   simp[MvPolynomial.notMem_support_iff.mp hx]
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro x hx
 apply le_natDegree_of_ne_zero
 intro he
 have hz:=nc0i F (x.erase 3) (x 3)
 rw[he,if_pos Finsupp.erase_same,Finsupp.erase_add_single] at hz
 exact MvPolynomial.mem_support_iff.mp hx hz.symm
theorem nc0k(F:Form k)(j d:ℕ):
  altitude 0 ((naF6 k F).coeff j)≤altitude d F:=by
 apply altitude_iff.mpr
 intro x hx
 rw[zero_mul,add_zero,nc0i]
 split
 · by_cases h:x+Finsupp.single 3 j∈F.support
   · exact(Nat.le_add_right _ _).trans (Raw.ceiling d F _ h)
   rw[MvPolynomial.notMem_support_iff.mp h,natDegree_zero]
   exact Nat.zero_le _
 simp
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
theorem nCH3(hh:h∈physically k l a w d n):
  (naF5 k h).natDegree≤w/3∧ ∀j,altitude 0 ((naF5 k h).coeff j)≤n:=by
 obtain⟨hl,ha⟩:=mem_palette.mp hh
 have hp (i:ℕ):(h.coeff i).degreeOf 3≤w/3∧altitude 0 (h.coeff i)≤n:=by
  constructor
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro x hx
    have hw:=(entry.mp (phys_mem.mp (ha i) x hx).1).2.1
    rw[ord_eq] at hw
    omega
  apply altitude_iff.mpr
  intro x hx
  rw[zero_mul,add_zero]
  exact(Nat.le_add_right _ _).trans ((phys_mem.mp (ha i) x hx).2.le)
 rw[h.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hl),map_sum]
 simp only[map_mul,na89,map_pow (naF5 k),nc0c,←map_pow (Polynomial.C (R:=Form k))]
 constructor
 · apply natDegree_sum_le_of_forall_le
   intro i _
   apply(natDegree_mul_C_le _ _).trans
   rw[nc0j]
   exact(hp i).1
 intro j
 apply(nbr1 _).mp
 rw[finsetSum_coeff,map_sum]
 apply natDegree_sum_le_of_forall_le
 intro i _
 rw[coeff_mul_C,map_mul,map_pow,Raw.flip_X,←map_pow]
 exact(natDegree_mul_C_le _ _).trans
  ((nbr1 _).mpr ((nc0k (h.coeff i) j 0).trans (hp i).2))
theorem nw6r(hh:Atom R H)(hr:0<H.degreeOf 3)
  (hg:(naF5 k h).natDegree≤e)(hnd:¬ C H∣h):
  (syl (naF6 k H) (naF5 k h) e (H.degreeOf 3)).det≠0:=by
 refine det_nonzero ?_ ?_ (nc0j _) hg hr
 · rw[←na89]
   exact(MulEquiv.prime_iff (nC5B k)).mpr (prime_C_iff.mpr hh.prime)
 intro hd
 have hd':=map_dvd (naF5 k) hd
 rw[nc0d,nb6a] at hd'
 exact hnd hd'
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem nw6q(hp:Banner.principal φ (toE H))(hr:0<H.degreeOf 3)
  (hg:(naF5 k h).natDegree≤e)(hz:f^m∣Banner.project k φ h):
  f^m∣sheet19 k φ (syl (naF6 k H) (naF5 k h) e (H.degreeOf 3)).det:=by
 rw[neo3,←na89]
 apply nc0b ((Banner.project k φ).comp (naF5 k))
  (nc0j _).le hg hr
 · rw[RingHom.comp_apply,nc0d]
   have he:Banner.project k φ (C H)=0:=by
    change Polynomial.map (castJet k φ) (C H)=0
    rw[Polynomial.map_C,show castJet k φ H=0 from (hp _).mpr (dvd_refl _),map_zero]
   rw[he]
   exact dvd_zero _
 rw[RingHom.comp_apply,nb6a]
 exact hz
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem nu8C(hl:H≠0)(m d:ℕ):
  altitude d (H^m)=m*altitude d H:=by
 induction m with
 | zero=>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply altitude_iff.mpr
  intro x hx
  simp at hx
  subst x
  simp
 | succ m ih=>
  rw[pow_succ,altitude_mul (pow_ne_zero _ hl) hl,ih,Nat.succ_mul]
variable[CharP Φ 2130706433]
/-- The multiplicity-weighted physical height of the primitive equation
is bounded by the two column contributions of the Sylvester determinant. -/
theorem Fundamental19.nuB6(hP:Fundamental19 φ f P r)(hh:Raw.Atom R H)
  (hp:Banner.principal φ (toE H))(hr:0<H.degreeOf 3)
  (hu:P.natDegree<2130706433)(hhx:h∈physically k l a w d n)
  (hz:Banner.project k φ h≠0)(hdv:f^m∣Banner.project k φ h)(hm:0<m):
  ∃(P':Form k) (c:E),c≠0∧lastPoly E (toE P')=C (MvPolynomial.C c)*P ∧
   altitude 0 P'≤(H.degreeOf 3*n+(w/3)*altitude d H)/m:=by
 obtain⟨L,c,hc,hl,ht,he⟩:=hP.nob6 k
 refine⟨L,c,hc,he,?_⟩
 obtain⟨htg,hg⟩:=nCH3 hhx
 have hnd:¬ C H∣h:=mt (project_zero hp hh).mpr hz
 have hne:=nw6r hh hr htg hnd
 have hd:=hP.nu8D hu hc hl ht he (nw6q hp hr htg hdv)
 have hb:=altitude_factors 0 hne hd
 rw[nu8C hl.ne_zero] at hb
 rw[Nat.le_div_iff_mul_le hm,mul_comm]
 exact hb.trans (nCz4 (fun i=>nc0k H i d) hg _ _)
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
section
variable{S:Type} [CommRing S][IsDomain S]
 {F G V:Polynomial S}
theorem nu8A[WfDvdMonoid (Polynomial S)][DecompositionMonoid (Polynomial S)]
  (hf:F≠0)(hv:V≠0)(hd:F∣V*G)
  (hc:∀Q:Polynomial S,Prime Q→0<Q.natDegree→Q∣F→ ¬ Q∣G):
  F.natDegree≤V.natDegree:=by
 induction F using WfDvdMonoid.induction_on_irreducible generalizing V with
 | zero=>exact absurd rfl hf
 | unit a ha=>rw[natDegree_eq_zero_of_isUnit ha];exact Nat.zero_le _
 | mul a i ha hi ih=>
  have ha' (Q:Polynomial S) (hq:Prime Q) (hu:0<Q.natDegree) (hqa:Q∣a):=
   hc Q hq hu (dvd_mul_of_dvd_right hqa _)
  rw[natDegree_mul hi.ne_zero ha]
  by_cases h:0< i.natDegree
  · have hn:=hc i hi.prime h (dvd_mul_right _ _)
    obtain⟨W,rfl⟩:=(hi.prime.dvd_or_dvd ((dvd_mul_right i a).trans hd)).resolve_right hn
    rw[mul_assoc,mul_dvd_mul_iff_left hi.ne_zero] at hd
    rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hv)]
    exact Nat.add_le_add_left (ih ha (right_ne_zero_of_mul hv) hd ha') _
  rw[Nat.eq_zero_of_le_zero (le_of_not_gt h),zero_add]
  exact ih ha hv ((dvd_mul_left a i).trans hd) ha'
private def na7K{n:ℕ}(a:Fin n→ S):=
 ∑i:Fin n,C (a i)*Polynomial.X^i.val
private theorem nd8A{n:ℕ}(a:Fin n→ S)(j:Fin n):
  (na7K a).coeff j.val=a j:=by
 simp[na7K,finsetSum_coeff,coeff_C_mul,coeff_X_pow,←Fin.ext_iff]
/-- A vanishing Sylvester determinant yields a shared positive-degree prime,
even over a coefficient domain where a scalar need not be invertible. -/
theorem nCz3[WfDvdMonoid (Polynomial S)][DecompositionMonoid (Polynomial S)]
  (hf:F.natDegree=r)(hg:G.natDegree≤e)(hr:0<r)
  (hz:(syl F G e r).det=0):
  ∃Q:Polynomial S,Prime Q∧0<Q.natDegree∧Q∣F∧Q∣G:=by
 by_contra! hn
 have hne:F≠0:=by intro h;rw[h,natDegree_zero] at hf;omega
 apply absurd hz
 change (syl F G e r).det≠0
 rw[←Matrix.nonsingular_iff_det_ne_zero,←Matrix.linearIndependent_row_iff,
  Fintype.linearIndependent_iff]
 intro g hrow
 let a:=fun i:Fin e=>g (Fin.castAdd r i)
 let b:=fun i:Fin r=>g (Fin.natAdd e i)
 have hw: ∑i:Fin (e+r),C (g i)*shifted F G e r i=0:=by
  ext j
  rw[finsetSum_coeff,coeff_zero]
  by_cases hj:j<e+r
  · have hz':=congrFun hrow (⟨j,hj⟩:Fin (e+r))
    simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hz'
    simp only[coeff_C_mul]
    exact hz'
  exact Finset.sum_eq_zero fun i _=>by
   rw[coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (degree_shifted hf.le hg i) (le_of_not_gt hj)),mul_zero]
 have he:na7K a*F+na7K b*G=0:=by
  rw[Fin.sum_univ_add] at hw
  simpa only[shifted_left,shifted_right,na7K,Finset.sum_mul,mul_assoc,a,b] using hw
 have hb:na7K b=0:=by
  by_contra h
  have hd:F∣na7K b*G:=by
   rw[eq_neg_of_add_eq_zero_right he]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  have hl:=nu8A hne h hd hn
  have hl':(na7K b).natDegree≤r-1:=by
   refine natDegree_sum_le_of_forall_le _ _ fun i _=>natDegree_mul_le.trans ?_
   rw[natDegree_X_pow,natDegree_C];omega
  omega
 rw[hb,zero_mul,add_zero] at he
 have ha:=(mul_eq_zero.mp he).resolve_right hne
 intro i
 induction i using Fin.addCases with
 | left i=>change a i=0;rw[←nd8A a i,ha,coeff_zero]
 | right i=>change b i=0;rw[←nd8A b i,hb,coeff_zero]
end
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{P Q G:Polynomial (Polynomial k)}
def dx19(P:Polynomial (Polynomial k)):=
 Bivariate.swap (derivative (Bivariate.swap P))
theorem nc5G(P:Polynomial (Polynomial k))(i:ℕ):
  (dx19 P).coeff i=derivative (P.coeff i):=by
 ext n
 rw[dx19,Koala73.Square.transpose,coeff_derivative,coeff_derivative]
 simp only[mul_add,mul_one,coeff_add,coeff_mul_natCast,Koala73.Square.transpose]
theorem nk1V(P:Polynomial (Polynomial k)):(dx19 P).natDegree≤P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[nc5G,coeff_eq_zero_of_natDegree_lt hi,map_zero]
theorem nk1X(P Q:Polynomial (Polynomial k)):
  dx19 (P*Q)=dx19 P*Q+P*dx19 Q:=by
 simp only[dx19,map_mul,derivative_mul,map_add,Bivariate.swap_swap_apply]
variable[CharP k 2130706433][IsAlgClosed k]
theorem nl2U(hq:0<Q.natDegree)
  (hb:(Bivariate.swap Q).natDegree<2130706433)
  (hd:Q∣dx19 Q):∃t:k,Q.eval (C t)=0:=by
 have hx:Bivariate.swap Q∣derivative (Bivariate.swap Q):=by
  simpa only[dx19,Bivariate.swap_swap_apply] using map_dvd Bivariate.swap hd
 have hf:Q≠0:=by intro h;rw[h,natDegree_zero] at hq;omega
 have hf':=(map_ne_zero_iff _ Bivariate.swap.injective).mpr hf
 have he:(Bivariate.swap Q).natDegree=0:=by
  by_contra hn
  have ht:=natDegree_derivative_lt hn
  have hz:derivative (Bivariate.swap Q)=0:=by
   by_contra h
   exact ht.not_ge (natDegree_le_of_dvd hx h)
  let n:=(Bivariate.swap Q).natDegree
  have hu:1≤n:=Nat.pos_of_ne_zero hn
  have h₀:(derivative (Bivariate.swap Q)).coeff (n-1)=0:=by rw[hz,coeff_zero]
  rw[coeff_derivative,Nat.sub_add_cancel hu,←Nat.cast_succ,Nat.succ_eq_add_one,
   Nat.sub_add_cancel hu] at h₀
  have hl:(Bivariate.swap Q).coeff n≠0:=leadingCoeff_ne_zero.mpr hf'
  have hh:=(mul_eq_zero.mp h₀).resolve_left hl
  rw[CharP.cast_eq_zero_iff (Polynomial k) 2130706433] at hh
  exact Nat.not_dvd_of_pos_of_lt hu hb hh
 let g:=(Bivariate.swap Q).coeff 0
 have he':Q=g.map Polynomial.C:=by
  conv_lhs=>rw[←Bivariate.swap_swap_apply Q,eq_C_of_natDegree_eq_zero he,Bivariate.swap_C]
 have hp:g.degree≠0:=by
  rw[he'] at hq
  have hpos:=hq.trans_le natDegree_map_le
  exact ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos)
 obtain⟨t,ht⟩:=IsAlgClosed.exists_root g hp
 refine⟨t,?_⟩
 rw[he',eval_map,eval₂_at_apply,show Polynomial.eval t g=0 from ht,map_zero]
theorem nCH5(hp:P.natDegree=r)(hr:0<r)(hd:r-1≤d)(hg:G.natDegree≤e)
  (hX:∀i,(P.coeff i).natDegree<2130706433)
  (hreg:(syl P (derivative P) d r).det≠0)(hgood:(syl P G e r).det≠0)
  (hlock:(syl P (dx19 P) r r).det=0):
  ∃t:k,P.eval (C t)=0∧(derivative P).eval (C t)≠0∧G.eval (C t)≠0:=by
 have hne:P≠0:=by intro h;rw[h,natDegree_zero] at hp;omega
 have hdn:(derivative P).natDegree≤d:=(natDegree_derivative_le P).trans (hp ▸ hd)
 obtain⟨Q,hq,hn,hpQ,hdQ⟩:=
  nCz3 hp ((nk1V P).trans hp.le) hr hlock
 have hx:¬ Q∣derivative P:=by
  intro hv
  have hc:Q∣ C (syl P (derivative P) d r).det:=
   nc0b (RingHom.id _) hp.le hdn hr hpQ hv
  have hdz:=natDegree_le_of_dvd hc (C_ne_zero.mpr hreg)
  rw[natDegree_C] at hdz
  omega
 have he:Q∣dx19 Q:=by
  obtain⟨V,he⟩:=hpQ
  rw[he,nk1X] at hdQ
  have h₁:=(dvd_add_left (dvd_mul_right Q (dx19 V))).mp hdQ
  apply(hq.dvd_or_dvd h₁).resolve_right
  intro hv
  apply hx
  rw[he,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_right _ _)
 have hb:(Bivariate.swap P).natDegree≤2130706432:=
  Koala73.Square.narrow_iff.mp fun i=>Nat.le_of_lt_succ (hX i)
 have hb':=(natDegree_le_of_dvd (map_dvd Bivariate.swap hpQ)
  ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hne)).trans hb
 obtain⟨t,ht⟩:=nl2U hn (Nat.lt_succ_of_le hb') he
 have hz:P.eval (C t)=0:=by
  obtain⟨V,rfl⟩:=hpQ
  rw[eval_mul,ht,zero_mul]
 exact⟨t,hz,fun h=>hreg (det_zero hp.le hdn hr _ hz h),
  fun h=>hgood (det_zero hp.le hg hr _ hz h)⟩
end Aster71.Plane.BM18
end
end
section
/- StemMotion19 -/
set_option autoImplicit false
section
/-! Motion with the last coordinate held constant.
The motion and tangent-space checks here specialize the implicit derivative from
Arc004 and the observation argument of Arc014 to the second derivative. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Koala73.Geometry Koala73.Protocol MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{P:MvPolynomial Coord E}{x:Coord→E}
 {a b s t n:ℕ}{W:Coord→ℕ}
def motion(P:MvPolynomial Coord E)(d:Derivation ℤ E E):Motion E Coord where
 D:=pderiv 2 P
 R:=dr d 1 (after 2) (pderiv 2 P)
 v:=Implicit.W d (after 2) P 2
 value:=0
def wall:Coord→ℕ:= ![0,1,2,0]
theorem small (hcap : WeightCap W b P)
    (hnext : ∀ i,WeightCap W (W i+t) (after 2 i : MvPolynomial Coord E))
    (hs : b-W 2+t≤s) (h₀ : W 0≤s) : (motion P d).Small W s := by
 refine⟨(hcap.pd 2).mono (by omega),?_,fun i=> ?_,h₀⟩
 · exact(dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) hnext (hcap.pd 2)).mono hs
 exact(Implicit.weight_W d _ _ _ hnext hcap i).mono (Nat.add_le_add_left hs _)
theorem small_total(hdeg:P.totalDegree≤ s+1)(hs:0<s):
  (motion P d).Small (fun _=>1) s:=
 small (WeightCap.of_total hdeg) (after_one 2) (by omega) hs
theorem small_wall(hw:WeightCap wall 2 P):(motion P d).Small wall 1:=by
 refine small (t:=1) hw ?_ Dp Dp
 intro i
 unfold after
 split
 · rename_i h
   exact(WeightCap.var _).mono (by fin_cases i<;>first | exact le_rfl | contradiction)
 exact WeightCap.zero
theorem normal(hp:pderiv 2 (pderiv 2 P)=0):Normal d (motion P d):=by
 change Implicit.delta d (after 2) P 2 (pderiv 2 P)=_
 rw[Implicit.delta_formula,hp,mul_zero,sub_zero]
 rfl
theorem frozen(P:MvPolynomial Coord E)(d:Derivation ℤ E E):
  (motion P d).differential d P=0:=
 Implicit.delta_Q d (after 2) P 2
theorem regular(ha:Aligned d x 2)(ht:d (x 3)=0)
  (he:eval x P=0)(hn:eval x (pderiv 2 P)≠0)
  (hv:pderiv 2 (pderiv 2 P)=0):(motion P d).Regular d x:=by
 have hg (j:Coord) (hj:j≠2):
   eval x (after 2 j:MvPolynomial Coord E)=d (x j):=by
  by_cases h:j<2
  · rw[after,dif_pos h,eval_X,ha j h]
  rw[after,dif_neg h,map_zero,show j=3 by omega,ht]
 have hw (i:Coord):eval x (Implicit.W d (after 2) P 2 i)=eval x (pderiv 2 P)*d (x i):=by
  by_cases h:i=2
  · subst i
    rw[Implicit.W,if_pos rfl,eval_sub,eval_mul,Implicit.correction d _ _ _ x hg he]
    ring
  rw[Implicit.W,if_neg h,sub_zero,eval_mul,hg _ h]
 refine⟨hn,?_,hw⟩
 have hh:=dr_eval d _ _ x hw (pderiv 2 P)
 change eval x (Implicit.delta d (after 2) P 2 (pderiv 2 P))=_ at hh
 rw[Implicit.delta_formula,hv,mul_zero,sub_zero,eval_mul] at hh
 exact mul_left_cancel₀ hn hh
theorem orbit_step(h:Orbit φ (motion P d) d δ){i:Coord}(hi:i≠2):
  φ (after (E:=E) 2 i)=δ (φ (MvPolynomial.X i)):=by
 have h₀:=h.coeff (MvPolynomial.X i)
 rw[Motion.differential,dr_X] at h₀
 change φ (Implicit.W d (after 2) P 2 i)=φ (pderiv 2 P)*_ at h₀
 rw[Implicit.W,if_neg hi,sub_zero,map_mul] at h₀
 exact mul_left_cancel₀ h.denom h₀
theorem orbit_frozen(h:Orbit φ (motion P d) d δ):δ (φ (MvPolynomial.X 3))=0:=by
 rw[←orbit_step h (i:=3) Dp,after,dif_neg Dp,map_zero]
theorem lower(h:Orbit φ (motion P d) d δ)(i:Coord)(hi:i<3):
  φ (MvPolynomial.X i)=δ^[i.val] (φ (MvPolynomial.X 0)):=by
 have h₀:φ (MvPolynomial.X 1)=δ (φ (MvPolynomial.X 0)):=orbit_step h (i:=0) Dp
 have h₁:φ (MvPolynomial.X 2)=δ (φ (MvPolynomial.X 1)):=orbit_step h (i:=1) Dp
 fin_cases i
 · rfl
 · exact h₀
 · exact h₁.trans (congrArg δ h₀)
 · contradiction
theorem sees(h:Orbit φ (motion P d) d δ)(he:φ P=0)
  (hx:x∈zeroLocus E (RingHom.ker φ))(hu:eval x (pderiv 3 P)≠0):
  Sees φ (motion P d) δ x:=by
 intro L hL hv hh
 refine regular_point hx (H:=P) he hu hL hv ?_
 intro i
 exact hh _ (lower h i.castSucc (show i.val<3 from i.isLt))
end Aster71.Stem19
end
end
/- StemFresh19 -/
section
/-! The independent-center construction of Arc011 with the last coordinate fixed. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]
 {k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
 {N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
 {R:MvPolynomial Coord E}
def center(E H:Type)[Field E][Field H][Algebra (Polynomial F) H][Algebra E H]
  (P Q:Polynomial F)(t:F):MvPolynomial Coord E →ₐ[E] H:=
 MvPolynomial.aeval (fun i:Coord=>if i=3 then lifted H t else newJet H P Q i)
structure Old(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,baseMap φ (lifted E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,i<3→φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))
 last:δ₀ (φ (MvPolynomial.X 3))=0
variable[Algebra E H][Algebra k F]
variable(h:Old k φ δ₀ P Q)(hf:Fresh k F E H)
theorem center_var(P Q:Polynomial F)(t:F)(i:Coord):
  center E H P Q t (MvPolynomial.X i)=if i=3 then lifted H t else newJet H P Q i:=by
 rw[center,MvPolynomial.aeval_X]
include h hf in
theorem Old.specialize:
  RingHom.ker (center E H P Q (φ (MvPolynomial.X 3))).toRingHom≤RingHom.ker φ:=by
 refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change Same _ _ (center E H P Q _ (MvPolynomial.C a))
   rw[show center E H P Q (φ (MvPolynomial.X 3)) (MvPolynomial.C a)=algebraMap E H a from
    (center E H P Q _).commutes _]
   exact hf.same (baseMap φ) h.scale a
 · change Same _ _ (center E H P Q _ (MvPolynomial.X i))
   rw[center_var]
   by_cases hi:i=3
   · subst i
     rw[if_pos rfl]
     exact⟨Polynomial.C (φ (MvPolynomial.X 3)),1,by simp,by simp,by simp[lifted]⟩
   rw[h.jets i (by omega),if_neg hi]
   exact h.old.same_jet i
include h hf in
theorem Old.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:Sheet Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*102332,(i+1:F)≠0):
  center E H P Q (φ (MvPolynomial.X 3)) (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.live (by rw[hh,eval_zero])
 refine Cleared.continue_value (clear_terms (φ:=φ)
  (ψ:=(center E H P Q (φ (MvPolynomial.X 3))).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,same_map (baseMap φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((center E H P Q _).commutes _).symm
 · intro j
   change Cleared _ _ _ _ _ _ (center E H P Q _ (MvPolynomial.X j))
   rw[center_var]
   by_cases hj:j=3
   · subst j
     rw[if_pos rfl]
     refine Cleared.pad (n:=0) ?_ (by omega) h.old.right h.old.den
     exact⟨Polynomial.C (φ (MvPolynomial.X 3)),by rw[coeffDer_C,h.last,map_zero],by simp,
      by simp,by simp[lifted]⟩
   rw[h.jets j (by omega),if_neg hj]
   exact h.old.jet_cleared _
include h hf in
theorem Old.extend(hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:ShortEq k R):
  R∈RingHom.ker (center E H P Q (φ (MvPolynomial.X 3))).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end Aster71.Stem19
end
end
/- StemOrbit19 -/
section
/-! The independent-center construction of Arc011 with the last coordinate fixed. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]
 {k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
 {N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
 {R:MvPolynomial Coord E}
open MvPolynomial
theorem second_velocity(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (R:MvPolynomial Coord E):
  ψ (M.differential d R)-ψ M.D*δ (ψ R) =
   (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R):=by
 induction R using MvPolynomial.induction_on with
 | C c=>rw[Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
 | add p q hp hq=>
  simp only[map_add]
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:ψ (M.differential d (MvPolynomial.X i))-ψ M.D*δ (ψ (MvPolynomial.X i)) =
    (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)):=by
   rw[Motion.differential,dr_X]
   by_cases he:i=2
   · subst i;rw[pderiv_X_self,map_one,mul_one]
   rw[pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
  simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul]
  linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp
theorem orbit_second(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (hq:ψ R=0)(hp:ψ (pderiv 2 R)≠0)(hM:M.differential d R=0)
  (hD:ψ M.D≠0)(hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
 have hh:=second_velocity hd hv R
 rw[hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
 have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
 have h (p:MvPolynomial Coord E):=second_velocity hd hv p
 have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
  apply sub_eq_zero.mp
  rw[h,he,zero_mul]
 refine⟨ha,hD,mul_left_cancel₀ hD ?_⟩
 rw[←ha,hr,map_mul]
variable[Algebra E H][Algebra k F]
theorem Old.orbit(h:Old k φ δ₀ P Q)
  (hf:Fresh k F E H)(he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hR:center E H P Q (φ (MvPolynomial.X 3)) R=0)(hs:φ (pderiv 2 R)≠0)
  (hn:pderiv 2 (pderiv 2 R)=0):
  Orbit (center E H P Q (φ (MvPolynomial.X 3))).toRingHom (motion R d) d δ:=by
 let g:=center E H P Q (φ (MvPolynomial.X 3))
 have hp:g (pderiv 2 R)≠0:=fun h'=>hs (h.specialize hf h')
 refine orbit_second ?_ ?_ hR hp (frozen ..) hp (normal hn)
 · intro c
   change δ (g (MvPolynomial.C c))=g (MvPolynomial.C (d c))
   have hc (a:E):g (MvPolynomial.C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g (Implicit.W d (after 2) R 2 i)=g (pderiv 2 R)*δ (g (MvPolynomial.X i))
   rw[Implicit.W,if_neg hi,sub_zero,map_mul]
   congr 1
   unfold g
   by_cases hj:i<2
   · have h₁:(⟨i.val+1,by omega⟩:Coord)≠3:=by intro ht;have he:=congrArg Fin.val ht;change i.val+1=3 at he;omega
     rw[after,dif_pos hj,center_var,center_var,if_neg h₁,if_neg (show i≠3 by omega),
      h.old.new_value hd,h.old.new_value hd]
     exact Function.iterate_succ_apply' _ _ _
   rw[after,dif_neg hj,map_zero,center_var,if_pos (show i=3 by omega),hd.constant]
end Aster71.Stem19
end
end
/- StemRank19 -/
section
/-! The coefficient bound of EntryGraph with the independent center from StemFresh19. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
section
section
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
open Stem19
theorem MidReconstruction.stem_old(g:MidReconstruction φ b ι (ν Polynomial.X)
  (motion R d) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37207):
  Stem19.Old k φ g.deriv g.num g.den:=by
 refine⟨g.physical hc' he.var hf hn hs,hc,?_,Stem19.lower g.orbit,orbit_frozen g.orbit⟩
 intro c
 have hd:g.deriv (baseMap φ (lifted E c)) =
   baseMap φ (d (lifted E c)):=g.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
theorem MidReconstruction.stem_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (motion R d) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(motion R d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)(hlin:MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 R)=0)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   R∈I→(motion R d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=Stem19.center E H g.num g.den (φ (MvPolynomial.X 3))
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.stem_old hd hc hι hf hp hr.bounds.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=ho.specialize h
 have hgen:θ R=0:=ho.extend h hchar hR hR'
 have hor:Orbit θ.toRingHom (motion R d) d δ:=
  ho.orbit h hd hδ hgen g.orbit.denom hlin
 have hθ:θ (MvPolynomial.X (motion R d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change Stem19.center E H g.num g.den (φ (MvPolynomial.X 3)) (MvPolynomial.X 0)=_
  rw[center_var,if_neg Dp]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 exact hgen
end Aster71
end
end
end
end
/- StemTangent19 -/
section
/-! The tangent test from MidTangent18 for the weights on the three lower jets. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{price extra steps limit:ℕ}
namespace Stem19
structure Speeds19(B:Box Coord) (l s v:ℕ):Prop where
 first:B.S=fun _=>1
 second:B.T=wall
 pos:0<l
 ordinary:0<s
 index:0<v
 horizontal:l*s≤B.a
 vertical:l*v≤B.b
end Stem19
theorem Heavy.nv5k[CharP E 2130706433]
  (spec:Reserve18 r b.d b₀ s v₀ price extra steps limit)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 2 n)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hs:Stem19.Speeds19 B₀ l s v₀)(h₁:M.Small B₀.S s)
  (h₂:M.Small B₀.T v₀)
  (hv:M.value=0)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤99)
  (hsep:pderiv 3 R∉D)(hzero:Tangent (M.differential d) (Ideal.span {R}))
  (hf:M.mid_check d b ι u n r.x∉Ideal.span {R}):
  Tangent (M.differential d) D∧M.mid_check d b ι u n r.x∈D:=by
 let M₀:=M
 let Q:=M₀.mid_check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hw:18875<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18875:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.mid_check hm hv b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨?_,hQ 0 spec.ticket.positive⟩
 have hvert:=spec.ticket.vertical
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤limit
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤limit:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 49200:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by fin_cases i<;>decide) _).mono (by omega)
   exact h.still ht' (t:=1) Dp (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.ticket.small
 have hd:Q.totalDegree≤(37207*37207+2*37207)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:r.x≤37207:=hr.bounds.2.2.1.trans Dp
  have hw':r.wt b.d≤37207*37207+2*37207:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*limit:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.ticket.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.ticket.positive))
end Aster71
end
end
/- StemSingular19 -/
section
/-! Bounding a singular surface by the coefficient space as in MidSteady18. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{price extra steps limit:ℕ}
namespace Stem19
theorem singular_aux{L:ℚ}(hL:0<L)(hs:s≤96)(hc:95000≤r.c)
  (hv:49584≤r.surface)(hb:L≤e):
  12000000*(s:ℚ)*L≤((r.c+1:ℚ)/2)*((r.surface:ℚ)/2)*e:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity:0≤(r.c+1:ℚ)/2*(r.surface/2:ℚ)))
 apply mul_le_mul_of_nonneg_right _ hL.le
 have h₁:(95000:ℚ)≤r.c:=by exact_mod_cast hc
 have h₂:(49584:ℚ)≤r.surface:=by exact_mod_cast hv
 have h₃:(s:ℚ)≤96:=by exact_mod_cast hs
 nlinarith only[h₁,h₂,h₃,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
theorem singular_bound
  (hb:PhysicalBase k d ι n)
  (g:MidReconstruction φ b ι (ν Polynomial.X) (motion R d) d n r.x)
  (h:JetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(motion R d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hs:0<s)(hs':s≤96)(hSize:R.totalDegree≤ s+1)
  (hG:R∈RingHom.ker φ)(hG':ShortEq k R)(hlin:pderiv 2 (pderiv 2 R)=0)
  (hsep:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hz:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   R∈I→(motion R d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤1+1)
  (hm:dim (RingHom.ker φ)=2):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) 2
   (((r.c+1:ℚ)/2)*((r.surface:ℚ)/2)*coeff (B₀.chart E) (RingHom.ker φ) 2):=by
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (motion R d) g.deriv (j₀ z):=
  fun z hZ=>sees g.orbit hG (hz z hZ) (hsep z hZ)
 have hn:=hb.length
 have hx':=hr.bounds.2.2.1
 have hg:=g.covered (lifted E) hbase h rfl hreg hseen hz hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hk:Cap (coeffRank k g.A g.B) 2 (104000*(s:ℚ)*L):=by
  refine g.stem_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
   (small_total hSize hs) (fun _ _=>le_rfl) hs hG hG' hlin hcut hm
   (e:=101/100*L) (by change L<101/100*L;linarith) ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) s) hl.le]
 have he (z:K) (hZ:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=
  regular_two hp hm (hz z hZ) hG (hsep z hZ)
 have hh:=hg.mass hp hm Dp he hk (b:=12000000*(s:ℚ)*L) (by
  norm_num[Nat.factorial]
  linarith only[mul_pos (show 0<(s:ℚ) by positivity) hl])
 apply cap_mono hh (fun _=>le_rfl)
 apply singular_aux hl hs' hr.bounds.2.2.2.1 hr.bounds.2.2.2.2.2.1
 simpa[L] using (Box.grow_coeff (B:=B₀) (q:=1) Dp
  (fun i=>by rw[one_mul];exact B₀.first i)
  (fun i=>by rw[one_mul];exact B₀.second i) hm)
end Stem19
end Aster71
end
end
/- StemSurface19 -/
section
/-! A surface rate on the graph of a horizontal parameter, following MidDirected18. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{price extra steps limit:ℕ}
namespace Stem19
theorem surface[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 2 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 2 R)≠0)
  (ht:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hc:∀z∈T,d (j₀ z 3)=0)
  (hs:Speeds19 B₀ 2 s 1)(hs':s≤96)
  (hSize:R.totalDegree≤s+1)(hw:WeightCap wall 2 R)
  (hlin:pderiv 2 (pderiv 2 R)=0)
  (hf:(motion R d).mid_check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R})
  (ticket:Ticket18 (s+1) s 1 price extra steps limit):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((price:ℕ):ℚ)^2/(2:ℚ)^2):=by
 have hn:=hb.length
 have hx:=hr.bounds.2.2.1
 have htβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc':=hr.bounds.2.2.2.1
 have hsurf:=hr.bounds.2.2.2.2.2.1
 have h₁:(motion R d).Small B₀.S s:=by rw[hs.first];exact small_total hSize hs.ordinary
 have h₂:(motion R d).Small B₀.T 1:=by rw[hs.second];exact small_wall hw
 have hreg (z:K) (hz:z∈T):=regular (h.aligned z hz) (hc z hz) (hv z hz) (ha z hz) hlin
 have hcurve:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/2):=by
  have hv':=(motion R d).onCurve hreg h.init h.constant h.unit h.char h.fresh
   h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
  refine hv'.mid_all hr (by omega) (by omega) ?_
  simpa only[Motion.flow,motion,eval_X] using h.values
 have spec:=ticket.reserve hr
 refine RateCap.mono ?_ (spec.money (l:=2))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 by_contra hh
 have hH:Heavy B₀ D U j₀ s 1 2 ((r.c+1:ℚ)/2) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hu':1<U.card:=by
  by_contra! he
  apply hh
  refine load_unit hd (le_trans (b:=1) (by exact_mod_cast he) ?_)
  push_cast
  nlinarith only[show(95000:ℚ)≤r.c by exact_mod_cast hc',
   show(49584:ℚ)≤r.surface by exact_mod_cast hsurf,
   mul_nonneg (Nat.cast_nonneg (α:=ℚ) r.c) (Nat.cast_nonneg (α:=ℚ) r.surface),
   Nat.cast_nonneg (α:=ℚ) extra,
   mul_nonneg (Nat.cast_nonneg (α:=ℚ) r.c) (Nat.cast_nonneg (α:=ℚ) extra)]
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
  exact fun h'=>ht z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')
 have hzero:Tangent ((motion R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[frozen];exact Ideal.zero_mem _)
 have hnorm:(motion R d).differential d (motion R d).D-(motion R d).D*(motion R d).R∈D:=by
  rw[show _=_ from normal hlin,sub_self];exact Ideal.zero_mem _
 have hr':=fun z hz=>hreg z (hu hz)
 have hj:=h.sub hu (le_refl 2)
 obtain⟨htan,hsing⟩:=hH.nv5k spec hr (by omega) hj hr' hs h₁ h₂ rfl
  hs.ordinary hD' hq hSize (by omega) hsep hzero hf
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hj.mid_assemble (M:=motion R d) rfl hr' hr (by omega)
  hp hu' hsites htan hnorm hsing
 apply hH.mid_weakerFresh.excess
 exact singular_bound hb g hj hr' hr hs.ordinary hs' hSize hD' hR hlin
  (fun z hz=>ht z (hu hz)) hsites (fun I _ _ hI hF=>prime_second hq hI hf hF) hd
end Stem19
end Aster71
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
/-- Substitute the first three ordinary derivatives and leave the last variable free. -/
def naL1(A:Polynomial k):Form k →+* Polynomial (Polynomial k):=
 (Polynomial.mapRingHom (MvPolynomial.eval (state A))).comp (naF6 k)
theorem neq0(A c:Polynomial k):naL1 A (fc c)=C c:=by
 change (naF6 k _).map _=_
 rw[nbf0,Polynomial.map_C,MvPolynomial.eval_C]
theorem ncZ8(A:Polynomial k)(i:Coord):
  naL1 A (fx i)=if i=3 then Polynomial.X else C (state A i):=by
 change (naF6 k _).map _=_
 rw[na9b]
 split<;>simp
theorem nCx8(A:Polynomial k)(F:Form k):
  derivative (naL1 A F)=naL1 A (MvPolynomial.pderiv 3 F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[neq0,derivative_C,MvPolynomial.pderiv_C,map_zero]
 | add p q hp hq=>rw[map_add,derivative_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  have h:derivative (naL1 A (fx i))=naL1 A (MvPolynomial.pderiv 3 (fx i)):=by
   by_cases h:i=3
   · subst i;simp[ncZ8,MvPolynomial.pderiv_X]
   simp[ncZ8,MvPolynomial.pderiv_X,h]
  rw[map_mul,derivative_mul,hp,h,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
theorem nCx4{A:Polynomial k}(ha:A.natDegree≤d)(F:Form k):
  (MvPolynomial.eval (state A) F).natDegree≤altitude d F:=by
 conv_lhs=>rw[F.as_sum,map_sum]
 apply natDegree_sum_le_of_forall_le
 intro x hx
 have ht (i:Coord):(state A i^x i).natDegree≤d*x i:=by
  rw[mul_comm]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (state_deg ha i))
 have hb:=Raw.ceiling d F x hx
 rw[deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at hb
 rw[mono_eq]
 simp only[map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X]
 apply le_trans _ hb
 exact natDegree_mul_le.trans (Nat.add_le_add
  (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add le_rfl (ht 0))) (ht 1))) (ht 2))) (ht 3))
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
variable{d₀:Derivation ℤ E E}
def na2c(x:Coord→E):Four E →ₐ[E] E:=MvPolynomial.aeval x
theorem nbt5(x:Coord→E)(Q:Four E):
  na2c x Q=MvPolynomial.eval x Q:=by
 rw[na2c,MvPolynomial.aeval_eq_eval]
theorem nu8w(hd:NaturalDeriv k d₀)(A:Polynomial k):
  Flow (na2c (point E A)) d₀ d₀:=by
 refine⟨fun _=>rfl,?_⟩
 intro i hi
 rw[axis,axis,nbt5,nbt5,MvPolynomial.eval_X,MvPolynomial.eval_X]
 exact point_aligned hd A i hi
theorem na88(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E](A:Polynomial k)(F:Form k):
  Polynomial.map (algebraMap (Polynomial k) E) (naL1 A F) =
   (lastPoly E (MvPolynomial.map (algebraMap (Polynomial k) E) F)).map
    (atFirst (na2c (point E A))):=by
 change _=sheet19 k (na2c (point E A)) F
 rw[neo3]
 ext i
 rw[coeff_map,project_coeff,nbt5]
 change algebraMap (Polynomial k) E (((naF6 k F).map (MvPolynomial.eval (state A))).coeff i)=_
 rw[coeff_map]
 generalize (naF6 k F).coeff i=Q
 induction Q using MvPolynomial.induction_on with
 | C c=>rw[MvPolynomial.eval_C,MvPolynomial.map_C,MvPolynomial.eval_C]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.eval_X,
   MvPolynomial.eval_X]
  rfl
theorem nk1W(hd:NaturalDeriv k d₀)(A:Polynomial (Polynomial k)):
  (dx19 A).map ν=coeffDer d₀ (A.map ν):=by
 ext j
 rw[coeffDer_coeff,coeff_map,coeff_map,nc5G,hd]
theorem nCy2(hd:NaturalDeriv k d₀)(A:Polynomial k)(F:Form k):
  (dx19 (naL1 A F)).map ν =
   (moving d₀ (lastPoly E (toE F))).map (na2c (point E A)).toRingHom:=by
 rw[moving_map (nu8w hd A),nk1W hd,na88]
theorem nCy0(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E](A:Polynomial k)(F:Form k):
  Polynomial.map (algebraMap (Polynomial k) E) (naL1 A F) =
   (expand3 (lastPoly E (MvPolynomial.map (algebraMap (Polynomial k) E) F))).map
    (na2c (point E A)).toRingHom:=by
 rw[expand3_map,na88]
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
theorem ndP1(Q:Three E):partialX (C Q)=C (MvPolynomial.pderiv 2 Q):=by
 ext i
 rw[partialX_coeff,coeff_C,coeff_C]
 split<;>simp
theorem ntg1(E:Type)[Field E]:
  partialX (Polynomial.X:Polynomial (Three E))=0:=by
 ext i
 rw[partialX_coeff,coeff_X,coeff_zero]
 split<;>simp
theorem ndP2(Q:Four E):
  lastPoly E (MvPolynomial.pderiv 2 Q)=partialX (lastPoly E Q):=by
 induction Q using MvPolynomial.induction_on with
 | C c=>
  have hc:lastPoly E (MvPolynomial.C c)=C (MvPolynomial.C c):=(lastPoly E).commutes _
  rw[MvPolynomial.pderiv_C,map_zero,hc,ndP1,MvPolynomial.pderiv_C,map_zero]
 | add p q hp hq=>
  rw[map_add,map_add,hp,hq,map_add]
  exact(map_add _ _ _).symm
 | mul_X p i hp=>
  have hi:lastPoly E (MvPolynomial.pderiv 2 (fx i))=partialX (lastPoly E (fx i)):=by
   by_cases h:i=3
   · subst i;rw[lastPolyX,ntg1];simp[MvPolynomial.pderiv_X]
   let j:Fin 3:=⟨i.val,by omega⟩
   rw[show i=j.castSucc from Fin.ext rfl,firstPolyX,ndP1]
   have hj:j.castSucc=(2:Coord)↔j=2:=(by decide:∀j:Fin 3,j.castSucc=(2:Coord)↔j=2) j
   simp[MvPolynomial.pderiv_X,Pi.single_apply,hj]
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hi,hp,map_mul]
  unfold partialX
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
theorem nCx9(A:Polynomial k)(F:Form k)(t:E):
  Polynomial.eval t ((naL1 A F).map ν) =
   MvPolynomial.eval (Function.update (point E A) 3 t) (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[neq0,Polynomial.map_C,eval_C,MvPolynomial.map_C,MvPolynomial.eval_C]
 | add p q hp hq=>
  rw[map_add,Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,Polynomial.map_mul,eval_mul,hp,map_mul,map_mul,MvPolynomial.map_X,
   MvPolynomial.eval_X,ncZ8]
  by_cases hi:i=3
  · subst i;simp
  rw[if_neg hi,Polynomial.map_C,eval_C,Function.update_of_ne hi]
  rfl
theorem ncZ9(A:Polynomial k)(F:Form k)(t:k):
  ν ((naL1 A F).eval (C t)) =
   MvPolynomial.eval (Function.update (point E A) 3 (ν (C t))) (toE F):=by
 rw[←nCx9,eval_map,eval₂_at_apply]
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
variable{F:Form k}{A:Polynomial k}
open Koala73.Geometry Koala73.Loom
theorem nCx7(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](F:Form k)(i:ℕ):
  MvPolynomial.map (algebraMap (Polynomial k) E) ((naF6 k F).coeff i) =
  Projection.lower E ((lastPoly E (MvPolynomial.map (algebraMap (Polynomial k) E) F)).coeff i):=by
 let S:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
 have he:Polynomial.map S (naF6 k F)=(lastPoly E (S F)).map
   (Projection.lower E).toRingHom:=by
  induction F using MvPolynomial.induction_on with
  | C c=>
   rw[nbf0,Polynomial.map_C]
   unfold S
   rw[MvPolynomial.map_C]
   have hc:lastPoly E (fc (algebraMap (Polynomial k) E c)) =
     C (MvPolynomial.C (algebraMap (Polynomial k) E c)):=(lastPoly E).commutes _
   rw[hc,Polynomial.map_C]
   simp[Projection.lower]
  | add p q hp hq=>
   rw[map_add,Polynomial.map_add,hp,hq,map_add,map_add,Polynomial.map_add]
  | mul_X p j hp=>
   rw[map_mul,Polynomial.map_mul,hp,map_mul,map_mul,Polynomial.map_mul]
   apply congrArg (_ * ·)
   unfold S
   rw[MvPolynomial.map_X,na9b]
   by_cases h:j=3
   · subst j;rw[lastPolyX,Polynomial.map_X,if_pos rfl,Polynomial.map_X]
   let q:Fin 3:=⟨j.val,by omega⟩
   rw[if_neg h,show j=q.castSucc from Fin.ext rfl,firstPolyX,Polynomial.map_C,Polynomial.map_C]
   simp[Projection.lower]
 have hco:=congrArg (fun p:Polynomial (Four E)=>p.coeff i) he
 change ((naF6 k _).map S).coeff i=((lastPoly E _).map _).coeff i at hco
 rw[coeff_map,coeff_map] at hco
 exact hco
theorem nv98{Q:Form k}(d:ℕ):
  altitude d Q≤altitude 0 Q+d*Q.totalDegree:=by
 apply altitude_iff.mpr
 intro x hx
 have hl:=Raw.ceiling 0 Q x hx
 rw[zero_mul,add_zero] at hl
 have hb:x.degree≤Q.totalDegree:=by
  exact Finset.le_sup (f:=fun v:Shape=>v.sum fun _ n=>n) hx
 exact Nat.add_le_add hl (Nat.mul_le_mul_left _ hb)
theorem nCy3(he:lastPoly E (toE F)=P)(hb:∀i,(P.coeff i).totalDegree≤d)
  (A:Polynomial k)(i:ℕ):
  ((naL1 A F).coeff i).natDegree≤altitude 0 F+d*A.natDegree:=by
 change (((naF6 k F).map (MvPolynomial.eval (state A))).coeff i).natDegree≤_
 rw[coeff_map]
 refine(nCx4 (A:=A) le_rfl _).trans ((nv98 _).trans ?_)
 have ht:((naF6 k F).coeff i).totalDegree≤d:=by
  rw[←Raw.base_degree (E:=E),nCx7 E F i,he]
  exact(MvPolynomial.totalDegree_rename_le ..).trans (hb i)
 rw[mul_comm d]
 exact Nat.add_le_add (nc0k F i 0) (Nat.mul_le_mul_left _ ht)
theorem nCy1(he:lastPoly E (toE F)=P)
  (h:atFirst (na2c (point E A)) P.leadingCoeff≠0):
  (naL1 A F).natDegree=P.natDegree:=by
 rw[←natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k) E),na88,he]
 apply natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le
 rw[coeff_map]
 exact h
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
variable{F:Form k}{A:Polynomial k}{d₀:Derivation ℤ E E}
def veil19(P:Polynomial (Three E)):Three E:=
 P.leadingCoeff*(syl P (derivative P) P.natDegree P.natDegree).det *
  (syl P (partialX P) P.natDegree P.natDegree).det
def na8Z(P:Polynomial (Three E)):Four E:=Projection.lower E (veil19 P)
def drift19(d₀:Derivation ℤ E E)(P:Polynomial (Three E)):Four E:=
 (syl (expand3 P) (moving d₀ P) P.natDegree P.natDegree).det
variable[CharP k 2130706433][IsAlgClosed k]
/-- An ordinary specialization with nonzero leading coefficient, discriminant
and spatial resultant admits a constant last coordinate. -/
theorem nl2B(hd:NaturalDeriv k d₀)(he:lastPoly E (toE F)=P)
  (hb:∀i,(P.coeff i).totalDegree≤d)(hr:0<P.natDegree)
  (hcap:altitude 0 F+d*A.natDegree<2130706433)
  (hreg:MvPolynomial.eval (point E A) (na8Z P)≠0)
  (hlock:MvPolynomial.eval (point E A) (drift19 d₀ P)=0):
  ∃t:k,let x:=Function.update (point E A) 3 (ν (C t))
       MvPolynomial.eval x (toE F)=0 ∧
       MvPolynomial.eval x (MvPolynomial.pderiv 3 (toE F))≠0 ∧
       MvPolynomial.eval x (MvPolynomial.pderiv 2 (toE F))≠0:=by
 let ψ:=na2c (point E A)
 have hh:atFirst ψ (veil19 P)≠0:=by
  change na2c (point E A) (na8Z P)≠0
  rwa[nbt5]
 rw[veil19,map_mul,map_mul] at hh
 have ht:=left_ne_zero_of_mul (left_ne_zero_of_mul hh)
 have heq:=nCy1 (A:=A) he ht
 have h₁:(syl (naL1 A F) (derivative (naL1 A F)) P.natDegree P.natDegree).det≠0:=by
  apply(map_ne_zero_iff ν (IsFractionRing.injective ..)).mp
  rw[det_map,←derivative_map,na88,he,derivative_map,←det_map]
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hh)
 have h₂:(syl (naL1 A F) (naL1 A (MvPolynomial.pderiv 2 F)) P.natDegree P.natDegree).det≠0:=by
  apply(map_ne_zero_iff ν (IsFractionRing.injective ..)).mp
  rw[det_map,na88,na88,←MvPolynomial.pderiv_map,ndP2,he,←det_map]
  exact right_ne_zero_of_mul hh
 have h₃:(syl (naL1 A F) (dx19 (naL1 A F)) P.natDegree P.natDegree).det=0:=by
  apply IsFractionRing.injective (Polynomial k) E
  rw[det_map,nCy0,nCy2 hd,he,←det_map,map_zero]
  change na2c (point E A) (drift19 d₀ P)=0
  exact(nbt5 ..).trans hlock
 have hdeg:(naL1 A (MvPolynomial.pderiv 2 F)).natDegree≤P.natDegree:=by
  rw[←natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k) E),
   na88,←MvPolynomial.pderiv_map,ndP2,he]
  exact natDegree_map_le.trans (liftDer_le _ P)
 obtain⟨t,h₄,h₅,h₆⟩:=nCH5 heq hr (Nat.sub_le _ _) hdeg
  (fun i=>(nCy3 he hb A i).trans_lt hcap) h₁ h₂ h₃
 refine⟨t,?_⟩
 dsimp only
 rw[MvPolynomial.pderiv_map,MvPolynomial.pderiv_map,←ncZ9,←ncZ9,←ncZ9,
   ←nCx8,h₄,map_zero]
 exact⟨rfl,(map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr h₅,
   (map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr h₆⟩
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Koala73.Geometry Koala73.Loom
theorem neq6{W:Fin 3→ℕ}{Q:Polynomial (Three E)}
  (hp:∀i,WeightCap W d (P.coeff i))(hq:∀i,WeightCap W d (Q.coeff i)):
  WeightCap W ((m+n)*d) (syl P Q m n).det:=by
 have hm (i j:Fin (m+n)):WeightCap W d (syl P Q m n i j):=by
  change WeightCap W d ((shifted P Q m n i).coeff j.val)
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,coeff_X_pow_mul']
   split
   · apply hp
   exact WeightCap.zero
  | right i=>
   rw[shifted_right,coeff_X_pow_mul']
   split
   · apply hq
   exact WeightCap.zero
 rw[Matrix.det_apply']
 apply WeightCap.sum
 intro σ _
 have he:(((Equiv.Perm.sign σ:ℤ):Three E)) =
   MvPolynomial.C ((Equiv.Perm.sign σ:ℤ):E):=by simp
 rw[he]
 apply WeightCap.scal
 have he':(∑_i:Fin (m+n),d)=(m+n)*d:=by simp
 rw[←he']
 exact WeightCap.prod fun i _=>hm (σ i) i
theorem neZ1{W:Fin 3→ℕ}(hp:∀i,WeightCap W d (P.coeff i)):
  WeightCap W ((4*P.natDegree+1)*d) (veil19 P):=by
 have ht (i:ℕ):WeightCap W d ((derivative P).coeff i):=by
  have he:(i:Three E)+1=MvPolynomial.C ((i:E)+1):=by simp
  rw[coeff_derivative,he,mul_comm]
  exact(hp _).scal _
 have hx (i:ℕ):WeightCap W d ((partialX P).coeff i):=by
  rw[partialX_coeff]
  exact((hp _).pd 2).mono (Nat.sub_le _ _)
 rw[veil19,show(4*P.natDegree+1)*d =
    d+(P.natDegree+P.natDegree)*d+(P.natDegree+P.natDegree)*d by ring]
 exact((hp P.natDegree).mul (neq6 hp ht)).mul (neq6 hp hx)
theorem nBw4(hb:∀i,(P.coeff i).totalDegree≤d)
  (hw:∀i,MvPolynomial.weightedTotalDegree Fin.val (P.coeff i)≤w):
  (na8Z P).totalDegree≤(4*P.natDegree+1)*d ∧
  MvPolynomial.weightedTotalDegree Fin.val (na8Z P)≤(4*P.natDegree+1)*w:=by
 rw[na8Z,Projection.lower,
  MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)]
 exact⟨(MvPolynomial.totalDegree_rename_le ..).trans
      (total_of_cap (neZ1 fun i=>WeightCap.of_total (hb i))),
     cap_equiv.mpr (neZ1 (W:=Fin.val) fun i=>cap_equiv.mp (hw i))⟩
theorem nkR8(Q:Three E)(hw:MvPolynomial.weightedTotalDegree Fin.val Q≤2):
  Q.degreeOf 2≤1:=by
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro x hx
 have h:=cap_equiv.mp hw _ hx
 rw[Finsupp.weight_eq_sum] at h
 simp[Fin.sum_univ_succ,smul_eq_mul] at h
 omega
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial Banner Raw Contact
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:Form k}{h:Labels k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open MvPolynomial Koala73.Geometry
variable{H₀:Four E}{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}{i:ℕ}
theorem Fundamental19.nk1R(hP:Fundamental19 φ f P r)
  (hn:φ (pderiv 3 H₀)≠0)(hd:Deck.Follows φ H₀ d₀ δ)(hs:coeffDer δ f=0):
  φ (drift19 d₀ P)=0:=by
 change φ.toRingHom (drift19 d₀ P)=0
 rw[drift19,det_map]
 have h₁:=nc5z hn hd hs hP
 have h₂:f∣(expand3 P).map φ.toRingHom:=by
  rw[expand3_map,←rootEval_iff,hP.vanishes]
 have ht:((moving d₀ P).map φ.toRingHom).natDegree≤P.natDegree:=
  natDegree_map_le.trans ((liftDer_le ..).trans natDegree_map_le)
 have he:((expand3 P).map φ.toRingHom).natDegree≤P.natDegree:=
  natDegree_map_le.trans natDegree_map_le
 have hfp:=(Fact.out:Irreducible f).natDegree_pos
 have hr:=hfp.trans_le hP.lower
 have hx:=nc0b (RingHom.id _) he ht hr h₂ h₁
 by_contra h
 have hz:=natDegree_le_of_dvd hx (C_ne_zero.mpr h)
 rw[RingHom.id_apply,natDegree_C] at hz
 omega
variable[CharP Φ 2130706433]
theorem Fundamental19.nBw5(hP:Fundamental19 φ f P r)
  (hp:Banner.principal φ H₀)(hn:φ (pderiv 3 H₀)≠0)
  (hm:f.Monic)(hi:Transcendental (base φ 2) (f.coeff i))
  (hu:P.natDegree<2130706433)
  (hw:∀i,weightedTotalDegree Fin.val (P.coeff i)≤2):
  φ (na8Z P)≠0:=by
 have hx:¬ P∣partialX P:=by
  rw[←hP.vanishes]
  exact ndP0 hp hn (root_transcendental hm hi) hP
   (fun j=>nkR8 _ (hw j))
 have ht:¬ P∣derivative P:=by
  intro hh
  apply hP.neo5 hu
  rw[derivative_map,←rootEval_iff,hP.vanishes]
  exact hh
 have hpos:=(Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower
 have htd:(derivative P).natDegree≤P.natDegree:=
  (natDegree_derivative_le P).trans (Nat.sub_le _ _)
 have hxd:(partialX P).natDegree≤P.natDegree:=liftDer_le _ _
 change atFirst φ (veil19 P)≠0
 exact(map_ne_zero_iff (atFirst φ) (atFirst_inj hp hn)).mpr
  (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP.prime.ne_zero)
    (det_nonzero hP.prime ht rfl htd hpos))
    (det_nonzero hP.prime hx rfl hxd hpos))
variable[IsAlgClosed k][CharP k 2130706433]
local notation "ν" => algebraMap (Polynomial k) E
variable{F:Form k}
theorem Fundamental19.nv7J(hP:Fundamental19 φ f P r)
  (he:lastPoly E (toE F)=P)
  (hp:Banner.principal φ H₀)(hn:φ (pderiv 3 H₀)≠0)
  (hd:Deck.Follows φ H₀ d₀ δ)(hs:coeffDer δ f=0)
  (hd₀:NaturalDeriv k d₀)(hm:f.Monic)(hi:Transcendental (base φ 2) (f.coeff i))
  (hu:P.natDegree<2130706433)(hb:∀i,(P.coeff i).totalDegree≤d)
  (hw:∀i,weightedTotalDegree Fin.val (P.coeff i)≤2):
  ∃Q:Four E,φ Q≠0∧Q.totalDegree≤(4*P.natDegree+1)*d ∧
   weightedTotalDegree Fin.val Q≤(4*P.natDegree+1)*2 ∧
   ∀A:Polynomial k,altitude 0 F+d*A.natDegree<2130706433 →
    MvPolynomial.eval (point E A) H₀=0→MvPolynomial.eval (point E A) Q≠0 →
    ∃t:k,let x:=Function.update (point E A) 3 (ν (Polynomial.C t))
         MvPolynomial.eval x (toE F)=0 ∧
         MvPolynomial.eval x (pderiv 3 (toE F))≠0 ∧
         MvPolynomial.eval x (pderiv 2 (toE F))≠0:=by
 obtain⟨ha,hb'⟩:=nBw4 hb hw
 refine⟨na8Z P,hP.nBw5 hp hn hm hi hu hw,ha,hb',?_⟩
 intro A hcap h₀ h₁
 apply nl2B hd₀ he hb ((Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower)
  hcap h₁
 obtain⟨U,hU⟩:=(hp _).mp (hP.nk1R hn hd hs)
 rw[hU,map_mul,h₀,zero_mul]
end Aster71.Plane.BM18
end
end
section
/- StemBox19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem pack (hs : 0 < s) : can_pack (2*s) 2 1 0 := by
  intro a b c d n h h'
  rw [Nat.mul_succ,one_mul] at h
  rw [Nat.mul_succ,zero_mul] at h'
  have hn : 2*n ≤ 2*s*n := Nat.mul_le_mul_right _ (by omega)
  by_cases hc : 0 < c
  · let q := min a (2*s-1)
    let k := min d (2*s-1-q)
    refine ⟨q,0,1,k,?_⟩
    simp only [one_mul,zero_mul]
    unfold k q
    omega
  · let r := min b 2
    let q := min a (2*s-r)
    let k := min d (2*s-r-q)
    refine ⟨q,r,0,k,?_⟩
    simp only [one_mul,zero_mul]
    unfold k q r
    omega

def slab (s : ℕ) (hs : 0 < s) : Box Coord :=
  jetBox (2*s) 2 1 0 (pack hs) (by decide) (by omega) (by decide) (by decide)

theorem slab_spec (hs : 0 < s) : Speeds19 (slab s hs) 2 s 1 := by
  refine ⟨?_,rfl,by decide,hs,by decide,le_rfl,le_rfl⟩
  funext i
  change four 1 i = 1
  fin_cases i <;> rfl

abbrev chain (a b : ℕ) :=
  Σ k : Fin (b/2+1), Σ j : Fin (b-2*k.val+1),
    Σ r : Fin (a-(k.val+j.val)+1), Fin (a+1-(k.val+j.val+r.val))

def read (hS : B.S = four 1) (hT : B.T = three 0) (x : B.region a b) : chain a b := by
  have h := x.property
  change Finsupp.weight B.S x.val ≤ a ∧ Finsupp.weight B.T x.val ≤ b at h
  rw [hS,hT,four_fee,three_fee,one_mul,zero_mul] at h
  exact ⟨⟨x.val 2,by omega⟩,⟨x.val 1,by dsimp only;omega⟩,
    ⟨x.val 3,by dsimp only;omega⟩,⟨x.val 0,by dsimp only;omega⟩⟩

def make (hS : B.S = four 1) (hT : B.T = three 0) (y : chain a b) : B.region a b := by
  obtain ⟨k,j,r,i⟩ := y
  refine ⟨vec i.val j.val k.val r.val,?_⟩
  change Finsupp.weight B.S _ ≤ a ∧ Finsupp.weight B.T _ ≤ b
  rw [hS,hT,four_fee,three_fee,one_mul,zero_mul]
  change i.val+j.val+k.val+r.val ≤ a ∧ j.val+2*k.val+0 ≤ b
  omega

def chainEquiv (hS : B.S = four 1) (hT : B.T = three 0) (a b : ℕ) :
    B.region a b ≃ chain a b where
  toFun := read hS hT
  invFun := make hS hT
  left_inv := by
    intro x
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv := by rintro ⟨r,k,j,i⟩;rfl

def raw (a b : ℕ) :=
  ∑ k ∈ range (b/2+1), ∑ j ∈ range (b-2*k+1),
    ∑ r ∈ range (a-(k+j)+1), (a+1-(k+j+r))

theorem count_raw (hS : B.S = four 1) (hT : B.T = three 0)
    (a b : ℕ) : B.count a b = raw a b := by
  rw [Box.count,Fintype.card_congr (chainEquiv hS hT a b)]
  simp only [chain,Fintype.card_sigma,Fintype.card_fin,raw]
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
end Aster71.Stem19
end
end

/- StemCount19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
def tri (a : ℚ) := (a+2)*(a+1)/2

def line (a b : ℚ) := ((a+3)*(a+2)*(a+1) - (a-b+2)*(a-b+1)*(a-b))/6

def full (a b : ℚ) (r : ℕ) :=
  ((b+2)^2*(24*a^2-24*a*b+72*a+7*b^2-32*b+48)
    -3*r*(8*a^2-8*a*b+24*a+2*b^2-12*b+15))/192

theorem triangle (j : ℕ) :
    (∑ i∈range (j+1), ((j+1-i:ℕ):ℚ)) = tri j := by
  induction j with
  | zero => norm_num [tri]
  | succ j ih =>
    rw [sum_range_succ',show (fun i : ℕ => ((j.succ+1-(i+1):ℕ):ℚ)) =
      (fun i : ℕ => ((j+1-i:ℕ):ℚ)) from by ext i;rw [show j.succ+1-(i+1)=j+1-i by omega],ih]
    unfold tri
    rw [Nat.sub_zero]
    push_cast
    ring

theorem rows (a b : ℕ) :
    (∑ j∈range (b+1),tri ((a:ℚ)-j))=line a b := by
  induction b with
  | zero => norm_num [sum_range_one,Nat.cast_zero,sub_zero,tri,line];ring
  | succ b ih =>
    rw [sum_range_succ,ih]
    unfold tri line
    push_cast
    ring

theorem planes (a b : ℕ) (hw₀ : b≤a) :
    (∑ i∈range (b/2+1),line ((a:ℚ)-i) ((b:ℚ)-2*i))=full a b (b%2) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hw : b<2
    · interval_cases b <;> norm_num [full,line] <;> ring
    have hb : 2≤b := by omega
    have he := ih (b-2) (by omega) (a-1) (by omega)
    rw [show b/2+1=((b-2)/2+1)+1 by omega,sum_range_succ']
    have hg : (∑ i∈range ((b-2)/2+1),line ((a:ℚ)-(↑(i+1:ℕ))) ((b:ℚ)-2*(↑(i+1:ℕ)))) =
        full (↑(a-1:ℕ)) (↑(b-2:ℕ)) ((b-2)%2) := by
      rw [←he]
      refine sum_congr rfl (fun i hi => ?_)
      rw [Nat.cast_sub (by omega : 1≤a),Nat.cast_sub hb]
      push_cast
      congr 1 <;> ring
    rw [hg,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub hb,show (b-2)%2=b%2 by omega]
    unfold full line
    push_cast
    ring

theorem count (hS : B.S = four 1) (hT : B.T = three 0) (hb : b≤a) :
    (B.count a b:ℚ) = full a b (b%2) := by
  rw [count_raw hS hT,raw,←planes a b hb]
  simp only [Nat.cast_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  have h : line (↑a-i) (↑b-2*i) =
      ∑ j∈range (b-2*i+1),tri ((↑(a-i:ℕ):ℚ)-j) := by
    rw [rows,Nat.cast_sub (by omega : i≤a),Nat.cast_sub (by omega : 2*i≤b)];push_cast;rfl
  rw [h]
  refine sum_congr rfl (fun j hj => ?_)
  rw [mem_range] at hj
  rw [show (↑(a-i:ℕ):ℚ)-j=↑(a-(i+j):ℕ) by rw [←Nat.cast_sub (by omega : j≤a-i),Nat.sub_sub],←triangle]
  exact sum_congr rfl (fun r _ => by rw [show a+1-(i+j+r)=a-(i+j)+1-r by omega])
end Aster71.Stem19
end
end

/- StemCubic19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
open Census Koala73.Loom
def cube (x b : ℚ) := b*x-b+x^2-3*x+7/3
def mix (x b a w : ℚ) := (2*b+4*x-6)*a+(2*b*x-3*b+x^2-6*x+7)*w
def quad (x b : ℚ) := (-b^2+5*b+x^2+4*x-8)/2
def baseTerm (b a w : ℚ) (r : ℕ) := full a w r - full (a-b) (w-2) r
def smallTerm (x b a w : ℚ) (r : ℕ) :=
  full (x+a) (2+w) r - full (x+a-b) w r - cube x b - mix x b a w/2 - quad x b - baseTerm b a w r

theorem expand (x b a w n : ℚ) (r : ℕ) :
    full (x*n+a) (2*n+w) r - full (x*n+a-b) (2*n+w-2) r =
    cube x b*n^3+(mix x b a w/2+quad x b)*n^2+(smallTerm x b a w r*n+baseTerm b a w r) := by
  unfold smallTerm baseTerm cube mix quad full
  ring

variable {E : Type} [Field E] {R : MvPolynomial Coord E}
theorem cubic (hp : Prime R) (hS : B.S = four 1) (hT : B.T = three 0)
    (ha : 4≤B.a) (hw : B.b=2)
    (hd : weightedTotalDegree B.S R = b) (he : weightedTotalDegree B.T R=2) (a w : ℕ) :
    Cubic (fun n => (B.size (Ideal.span {R}) (B.a*n+a) (B.b*n+w):ℚ))
      (cube B.a b) (mix B.a b a w/2+quad B.a b) := by
  refine ⟨smallTerm B.a b a w (w%2),baseTerm b a w (w%2),?_⟩
  filter_upwards [eventually_ge_atTop (a+w+b+2)] with n hn
  have hn' := Nat.mul_le_mul_right n ha
  rw [hw]
  have hb : b ≤ B.a*n+a := by omega
  have hu : 2 ≤ 2*n+w := by omega
  have hs := B.size_principal hp.ne_zero hd he (B.a*n+a-b) (2*n+w-2)
  rw [Nat.add_sub_of_le hb,Nat.add_sub_of_le hu] at hs
  have h : (B.size (Ideal.span {R}) (B.a*n+a) (2*n+w):ℚ) =
      (B.count (B.a*n+a) (2*n+w):ℚ) - B.count (B.a*n+a-b) (2*n+w-2) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hs
  rw [h,count hS hT (by omega),count hS hT (by omega),show (2*n+w)%2=w%2 by omega,
    show (2*n+w-2)%2=w%2 by omega,Nat.cast_sub hb,Nat.cast_sub hu]
  push_cast
  exact expand B.a b a w n (w%2)

theorem cost (hp : Prime R) (hS : B.S = four 1) (hT : B.T = three 0)
    (ha : 4≤B.a) (hw : B.b=2)
    (hd : weightedTotalDegree B.S R = b) (he : weightedTotalDegree B.T R=2) (a w : ℕ) :
    Box.Mixed B (Ideal.span {R}) a w (mix B.a b a w/2) := by
  intro n
  have h := (cubic hp hS hT ha hw hd he (n*a) (n*w)).diff (cubic hp hS hT ha hw hd he 0 0)
  have hi : mix B.a b (↑(n*a)) (↑(n*w))/2 + quad B.a b -
      (mix B.a b (↑(0:ℕ)) (↑(0:ℕ))/2 + quad B.a b) = n*(mix B.a b a w /2) := by
    unfold mix
    push_cast
    ring
  rw [hi] at h
  exact h.replace (by simp [Box.rise])
end Aster71.Stem19
end
end

/- StemRate19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
open Census Koala73.Loom
variable {E J : Type} [Field E] {R F : MvPolynomial Coord E} {price : ℕ}
  {T : Finset J} {j₀ : J → Coord → E} {v₀ : J → ℕ}

theorem city (h₂ : pderiv 2 R ≠ 0) (hne : WeightCap wall 2 R) :
    weightedTotalDegree wall R = 2 := by
  refine le_antisymm (cap_equiv.mpr hne) ?_
  obtain ⟨x,hx,hx'⟩ := coord_term (show 2 ∈ R.vars from
    by by_contra h; exact h₂ (pderiv_eq_zero_of_notMem_vars h))
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := (highest wall R) _ hx
  rw [map_add,Finsupp.weight_single,one_smul,show wall 2=2 by rfl] at he
  omega

theorem proper {A M : ℚ} (hp : Prime R) (hc : 0≤A)
    (hR : RateCap (B.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 A)
    (ho : ∀ z∈T,eval (j₀ z) R=0)
    (hn : F ∉ Ideal.span {R}) (hF : F ∈ B.frame E a w)
    (hm : Box.Mixed B (Ideal.span {R}) a w M)
    (hv : ∀ z ∈ T,F ∈ Ideal.span {R} ⊔ thick (j₀ z) (v₀ z)) :
    ((∑ z ∈ T,v₀ z:ℕ):ℚ) ≤ 2*A*M := by
  have hI := Ideal.isPrime_span_singleton_of_prime hp
  have hD := hyper_dim hp
  have hd : dim (Ideal.span {R} ⊔ Ideal.span {F}) ≤ 2 :=
    (cut_drop hI hn).trans_eq (by rw [hD])
  have h := hR.bound hc (by decide) le_sup_left hd
    (mul_le_mul_of_nonneg_left (hm.price hI hD hn hF) hc)
  have hl := load_cut hv (d:=3) (b:=A*M/3) (by decide) h (by norm_num;linarith)
  have ho' (z : J) (hz : z ∈ T) : R ∈ thick (j₀ z) 1 := thick_one.mpr (ho z hz)
  have hh := cap_order (by simp) ho' hl
  norm_num [Nat.factorial] at hh ⊢
  linarith only [hh]

def rate (s price a w : ℕ) : ℚ :=
  (price:ℚ)^2/4*((10*(s:ℚ)-4)*a+(8*(s:ℚ)^2-11*s+4)*w)

theorem total (hs : 2≤s) (hp : Prime R) (h₂ : pderiv 2 R ≠ 0)
    (hdeg : R.totalDegree ≤ s+1) (hne : WeightCap wall 2 R)
    (hR : RateCap ((slab s (by omega)).chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2
      ((price:ℚ)^2/(2:ℚ)^2))
    (ho : ∀ z∈T,eval (j₀ z) R=0)
    (hn : F ∉ Ideal.span {R}) (ha : F.totalDegree ≤ a) (hw : WeightCap wall w F)
    (hv : ∀ z ∈ T,F ∈ Ideal.span {R} ⊔ thick (j₀ z) (v₀ z)) :
    ((∑ z ∈ T,v₀ z:ℕ):ℚ) ≤ rate s price a w := by
  have hs' : 0<s := by omega
  have ht := slab_spec hs'
  have hd : weightedTotalDegree (slab s hs').S R = R.totalDegree := by
    rw [ht.first,one_weight]
  have he : weightedTotalDegree (slab s hs').T R = 2 := city h₂ hne
  have hm := cost hp rfl rfl (by change 4≤2*s;omega) rfl hd he a w
  have hF : F ∈ (slab s hs').frame E a w := by
    rw [Box.mem_frame,ht.first]
    exact ⟨WeightCap.of_total ha,hw⟩
  refine (proper hp (by positivity) hR ho hn hF hm hv).trans ?_
  rw [show (slab s hs').a = 2*s by rfl]
  unfold rate mix
  push_cast
  have hd' : (0:ℚ)≤s+1-(R.totalDegree:ℚ) := sub_nonneg.mpr (by exact_mod_cast hdeg)
  have hs'' : (0:ℚ)≤4*s-3 := by
    have h' : (2:ℚ)≤s := by exact_mod_cast hs
    linarith
  have h' : (0:ℚ) ≤ (price:ℚ)^2/4*(s+1-(R.totalDegree:ℚ))*(2*a+(4*s-3)*w) :=
    by positivity
  linarith only [h']
end Aster71.Stem19
end
end

/- StemPull19 -/
section
/-! Clearing a denominator in the third derivative, following Arc014 Graph.merged. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
open Koala73.Loom
variable {E L : Type} [Field E] [CommRing L] {R F A N : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {φ ψ : MvPolynomial Coord E →+* L}

def num (d : Derivation ℤ E E) (R : MvPolynomial Coord E) := -(dr d 1 (after 2) R)

theorem afterWall (i : Coord) : WeightCap wall (wall i+1) (after 2 i : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (WeightCap.var _).mono (by fin_cases i <;> first | exact le_rfl | contradiction)
  exact WeightCap.zero

theorem num_caps (hd : R.totalDegree ≤ s+1) (hw : WeightCap wall 2 R) :
    WeightCap (fun _ => 1) (s+1) (num d₀ R) ∧ WeightCap wall 3 (num d₀ R) := by
  refine ⟨?_,?_⟩
  · exact ((dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) (after_one 2)
      (WeightCap.of_total hd)).neg).mono (by omega)
  exact (dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) afterWall hw).neg

def term (A N : MvPolynomial Coord E) (k : ℕ) (x : Coord →₀ ℕ) (c : E) :=
  monomial (x.erase 3) c * N^(x 3) * A^(k-x 3)
def pull (A N : MvPolynomial Coord E) (k : ℕ) (F : MvPolynomial Coord E) :=
  ∑ x ∈ F.support,term A N k x (F.coeff x)

theorem fees (x : Coord →₀ ℕ) : Finsupp.weight Fin.val x = x 1 + 2*x 2 + 3*x 3 := by
  rw [show (Fin.val:Coord → ℕ) = three 3 by funext i; fin_cases i <;> rfl,three_fee]

theorem term_caps (hA : WeightCap (fun _ => 1) s A) (hA' : WeightCap wall 0 A)
    (hN : WeightCap (fun _ => 1) (s+1) N) (hN' : WeightCap wall 3 N)
    {x : Coord →₀ ℕ} (ha : Finsupp.weight (fun _ => 1) x ≤ a)
    (hw : Finsupp.weight Fin.val x ≤ w) (c : E) :
    WeightCap (fun _ => 1) (a+w/3*s) (term A N (w/3) x c) ∧
    WeightCap wall w (term A N (w/3) x c) := by
  have ht : (fun _ : Coord => (1:ℕ)) = four 1 := by funext i;fin_cases i <;> rfl
  rw [ht,four_fee,one_mul] at ha
  rw [fees] at hw
  have hh : x 3 ≤ w/3 := by omega
  have h₀ : WeightCap (fun _ => 1) (x 0 + x 1 + x 2)
      (monomial (x.erase 3) c : MvPolynomial Coord E) := by
    intro i hi
    have hh' := mem_singleton.mp (support_monomial_subset hi)
    subst i
    rw [ht,four_fee];simp
  have h₁ : WeightCap wall (x 1 + 2*x 2)
      (monomial (x.erase 3) c : MvPolynomial Coord E) := by
    intro i hi
    have hh' := mem_singleton.mp (support_monomial_subset hi)
    subst i
    rw [show wall = three 0 from rfl,three_fee];simp
  constructor
  · apply ((h₀.mul (hN.pow (x 3))).mul (hA.pow (w/3-x 3))).mono
    have hle := Nat.mul_le_mul_right s hh
    rw [Nat.sub_mul,Nat.mul_succ];omega
  apply ((h₁.mul (hN'.pow (x 3))).mul (hA'.pow (w/3-x 3))).mono
  omega

theorem pull_caps (hd : R.totalDegree ≤ s+1) (hh : WeightCap wall 2 R)
    (ha : WeightCap (fun _ => 1) a F) (hw : WeightCap Fin.val w F) :
    (pull (pderiv 2 R) (num d₀ R) (w/3) F).totalDegree ≤ a+w/3*s ∧
    WeightCap wall w (pull (pderiv 2 R) (num d₀ R) (w/3) F) := by
  obtain ⟨hN,hN'⟩ := num_caps (d₀:=d₀) hd hh
  have hA := ((WeightCap.of_total hd).pd 2).mono (by omega : s+1-1≤s)
  have hA' : WeightCap wall 0 (pderiv 2 R) := hh.pd 2
  have h (x) (hx : x ∈ F.support) := term_caps hA hA' hN hN' (ha x hx) (hw x hx) (F.coeff x)
  exact ⟨total_of_cap (WeightCap.sum fun x hx => (h x hx).1),WeightCap.sum fun x hx => (h x hx).2⟩

structure Connection (A N : MvPolynomial Coord E) (φ ψ : MvPolynomial Coord E →+* L) : Prop where
  base : ∀ c, ψ (C c) = φ (C c)
  axis : ∀ i : Coord, i≠3 → ψ (MvPolynomial.X i) = φ (MvPolynomial.X i)
  last : ψ N = φ (MvPolynomial.X 3) * ψ A

theorem Connection.term_eq (h : Connection A N φ ψ) (x : Coord →₀ ℕ) (c : E) (hx : x 3≤k) :
    ψ (term A N k x c) = φ (monomial x c) * ψ A ^ k := by
  have he : ψ (monomial (x.erase 3) c)=φ (monomial (x.erase 3) c) := by
    rw [monomial_eq,Finsupp.prod,map_mul,map_prod,map_mul,map_prod,h.base]
    refine congrArg (_*·) (prod_congr rfl fun j hj => ?_)
    rw [Finsupp.support_erase] at hj
    rw [map_pow,map_pow,h.axis j (mem_erase.mp hj).1]
  have ha : monomial x c = monomial (x.erase 3) c * MvPolynomial.X 3 ^ (x 3) := by
    rw [←monomial_add_single]
    apply congrArg (fun y : Coord →₀ ℕ => monomial y c)
    ext j
    by_cases hj : j = 3 <;> simp [hj]
  rw [term,map_mul,map_mul,he,map_pow,map_pow,h.last,mul_pow,ha,map_mul,map_pow,
    ←mul_assoc,mul_assoc _ (ψ A ^ _),←pow_add,Nat.add_sub_of_le hx]

theorem Connection.eq (h : Connection A N φ ψ) (hw : WeightCap Fin.val w F) :
    ψ (pull A N (w/3) F) = φ F * ψ A^(w/3) := by
  unfold pull
  conv_rhs => rw [as_sum F,map_sum,sum_mul]
  rw [map_sum]
  refine sum_congr rfl fun x hx => h.term_eq x _ ?_
  have he := hw x hx
  rw [fees] at he
  omega
end Aster71.Stem19
end
end

/- StemLocal19 -/
section
/-! Clearing denominators preserves all truncated local orders at ordinary sites. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71 Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
variable {E : Type} [Field E] {R H F A N V : MvPolynomial Coord E}
   {x y : Coord → E} {D : Ideal (MvPolynomial Coord E)}
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)

theorem local_inv (hA : eval y A ≠ 0) (n : ℕ) :
    ∃ V, eval y A * eval y V = 1 ∧ 1 - A*V ∈ thick y n := by
  let K := MvPolynomial.C (σ:=Coord) ((eval y A)⁻¹)
  let B := 1 - A*K
  let V := K*(∑ i∈range (n+1), B^i)
  have hB : eval y B=0 := by
    rw [show B = 1 - A*C ((eval y A)⁻¹) from rfl,map_sub,map_one,map_mul,eval_C,
      mul_inv_cancel₀ hA,sub_self]
  have hV : 1-A*V = B^(n+1) := by
    unfold V
    rw [←mul_assoc,show A*K=1-B from by unfold B;ring,mul_neg_geom_sum,sub_sub_cancel]
  refine ⟨V,?_,?_⟩
  · apply sub_eq_zero.mp
    have h := congrArg (eval y) hV
    rw [map_sub,map_one,map_mul,map_pow,hB,zero_pow (by omega)] at h
    exact (sub_eq_zero.mp h).symm ▸ by ring
  rw [hV,pow_succ']
  exact Ideal.mul_mem_left _ _ (thick_pow y n (Ideal.pow_mem_pow (thick_one.mpr hB) n))

def adapt (N V : MvPolynomial Coord E) : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E :=
  aeval (fun i => if i=3 then N*V else Y i)

theorem adapt_eval (hc : Connection A N (eval x) (eval y)) (he : eval y A * eval y V = 1)
    (F : MvPolynomial Coord E) : eval y (adapt N V F) = eval x F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [adapt,aeval_C,algebraMap_eq,hc.base]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    unfold adapt
    rw [aeval_X]
    by_cases hi : i=3
    · rw [if_pos hi,map_mul,hc.last,mul_assoc,he,mul_one,hi]
    rw [if_neg hi,hc.axis i hi]

theorem adapt_thick (hc : Connection A N (eval x) (eval y)) (he : eval y A * eval y V = 1)
    (n : ℕ) : thick x n ≤ (thick y n).comap (adapt N V) := by
  have hi : (thick x 1).map (adapt N V) ≤ thick y 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    change adapt N V P ∈ thick y 1
    rw [thick_one,aeval_eq_eval,adapt_eval hc he]
    exact thick_one.mp hP
  rw [←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow y,Ideal.map_pow]
  exact Ideal.pow_right_mono hi _

theorem adapt_connect (hi : 1-A*V ∈ D) :
    Connection A N ((Ideal.Quotient.mk D).comp (adapt N V).toRingHom) (Ideal.Quotient.mk D) ∧
    IsUnit ((Ideal.Quotient.mk D) A) := by
  let π := Ideal.Quotient.mk D
  have hv : π A * π V = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hi
    rw [map_sub,map_one,map_mul,sub_eq_zero] at h
    exact h.symm
  refine ⟨⟨fun c => ?_,fun i h => ?_,?_⟩,isUnit_of_dvd_one ⟨π V,hv.symm⟩⟩
  · change π (C c)=π (adapt N V (C c))
    rw [adapt,aeval_C,algebraMap_eq]
  · change π (Y i)=π (adapt N V (Y i))
    rw [adapt,aeval_X,if_neg h]
  change π N=π (adapt N V (Y 3))*π A
  rw [adapt,aeval_X,if_pos rfl,map_mul,mul_assoc,mul_comm (π V),hv,mul_one]

theorem pull_local (hc : Connection A N (eval x) (eval y)) (hA : eval y A ≠ 0)
    (hH : pull A N (weightedTotalDegree Fin.val H / 3) H ∈ Ideal.span {R})
    (hw : WeightCap Fin.val w F) (hv : F ∈ Ideal.span {H} ⊔ thick x n) :
    pull A N (w/3) F ∈ Ideal.span {R} ⊔ thick y n := by
  let D := Ideal.span {R} ⊔ thick y n
  let π := Ideal.Quotient.mk D
  obtain ⟨V,he,hi⟩ := local_inv hA n
  obtain ⟨hpc,hu⟩ := adapt_connect (N:=N) (D:=D) (Ideal.mem_sup_right hi)
  have hp : adapt N V H ∈ D := by
    have hh : π (pull A N (weightedTotalDegree Fin.val H / 3) H)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hH)
    unfold π at hh
    rw [hpc.eq (highest Fin.val H),(hu.pow _).mul_left_eq_zero] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh
  have hm : Ideal.span {H} ⊔ thick x n ≤ D.comap (adapt N V) := by
    refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)) ?_
    exact (adapt_thick hc he n).trans (Ideal.comap_mono (show thick y n ≤ D from le_sup_right))
  have hf : π (adapt N V F)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hm hv)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [hpc.eq hw]
  exact mul_eq_zero_of_left hf _
end Aster71.Stem19
end
end

/- StemSheet19 -/
section
/-! Uniform charge for sheets and their asymptotic closures, following Arc028 and JointDeck. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71 Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
open Gauge Deck
open scoped Pointwise
variable {E Φ L J : Type} [Field E] [Field Φ] [Field L] [Algebra E Φ]
  {H R : MvPolynomial Coord E} {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {ψ : MvPolynomial Coord E →+* L} {ι : Φ →+* L}
  {T I : Finset J} {V : J → Scale Φ} {x : Φ} {S : Submodule E Φ}
  {j₀ j₁ : J → Coord → E} {d₀ : Derivation ℤ E E}
  {price : ℕ}

def charge (s p a w : ℕ) : ℚ :=
  (p:ℚ)^2/12*((30*(s:ℚ)-12)*a+(34*(s:ℚ)^2-37*s+12)*w)

theorem rate_le_charge (hs : 2≤s) : rate s p (a+w/3*s) w ≤ charge s p a w := by
  have hs' : (2:ℚ)≤s := by exact_mod_cast hs
  have hw' : (0:ℚ) ≤ w-3*↑(w/3:ℕ) := sub_nonneg.mpr (by exact_mod_cast show 3*(w/3)≤w by omega)
  have ht : (0:ℚ) ≤ 10*s-4 := by linarith
  have h : (0:ℚ) ≤ (p:ℚ)^2/12*(10*s-4)*s*(w-3*↑(w/3:ℕ)) := by positivity
  unfold rate charge
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [h]

theorem charge_add : charge s p (a+b) (w+k) = charge s p a w + charge s p b k := by
  unfold charge
  push_cast
  ring
theorem charge_mul : charge s p (n*a) (n*w) = n*charge s p a w := by
  unfold charge
  push_cast
  ring

def Mint (φ : MvPolynomial Coord E →ₐ[E] Φ) (T : Finset J) (V : J → Scale Φ)
    (s price : ℕ) : Prop :=
  ∀ ⦃a w : ℕ⦄ ⦃x : Φ⦄, x∈sheet φ (fun _ => 1) Fin.val a w → x≠0 →
    ∀ ⦃I : Finset J⦄, I ⊆ T → (∑ z∈I,(V z).val x) ≤ charge s price a w

theorem mint (hs : 2≤s) (hp : Prime R) (hd : R.totalDegree≤s+1) (hh : WeightCap wall 2 R)
    (hR : RateCap ((slab s (by omega)).chart E) (Ideal.span {R}) T j₁ (fun _ => 1) 2
      ((price:ℚ)^2/(2:ℚ)^2))
    (ho : ∀ z∈T,eval (j₁ z) R=0)
    (hc : ∀ z∈T,Connection (pderiv 2 R) (num d₀ R) (eval (j₀ z)) (eval (j₁ z)))
    (hA : ∀ z∈T,eval (j₁ z) (pderiv 2 R) ≠ 0)
    (hφ : RingHom.ker φ.toRingHom = Ideal.span {H})
    (hψ : ∀ F,ψ F=0 ↔ F∈Ideal.span {R}) (hm : ψ (pderiv 2 R)≠0)
    (hg : Connection (pderiv 2 R) (num d₀ R) (ι.comp φ.toRingHom) ψ)
    (hl : ∀ z∈T,Local (V z) φ.toRingHom (j₀ z)) :
    Mint φ T V s price := by
  intro a w x hx hne I hI
  obtain ⟨F,ha,hw,rfl⟩ := hx
  have hs₀ : pderiv 2 R≠0 := fun h => hm (by rw [h,map_zero])
  let P := pull (pderiv 2 R) (num d₀ R) (w/3) F
  have hn : P ∉ Ideal.span {R} := by
    rw [←hψ]
    unfold P
    rw [hg.eq hw]
    exact mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hne) (pow_ne_zero _ hm)
  have hr : pull (pderiv 2 R) (num d₀ R) (weightedTotalDegree Fin.val H/3) H ∈ Ideal.span {R} := by
    rw [←hψ,hg.eq (highest Fin.val H),RingHom.comp_apply]
    have hz : φ.toRingHom H=0 := RingHom.mem_ker.mp (hφ.symm ▸ Ideal.mem_span_singleton_self H)
    rw [hz,map_zero,zero_mul]
  have hh' := fun z (hz : z∈T) => (hl z hz).order (show φ.toRingHom F≠0 from hne)
  choose! m hval hnear using hh'
  unfold Near at hnear
  rw [hφ] at hnear
  obtain ⟨hft,hfw⟩ := pull_caps (d₀:=d₀) hd hh ha hw
  have ht := total hs hp hs₀ hd hh hR ho hn hft hfw
    (fun z hz => pull_local (hc z hz) (hA z hz) hr hw (hnear z hz))
  rw [Nat.cast_sum] at ht
  refine le_trans ?_ (ht.trans (rate_le_charge hs))
  refine le_trans (b:=∑ z∈I,(m z:ℚ)) (le_of_eq (sum_congr rfl (fun z hz => hval z (hI hz)))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)

theorem Mint.totalOrder (h : Mint φ T V s price) (hb : B.Standard)
    (hp : Asymptotic φ B.S B.T a w S) (hm : x∈S) (hx : x≠0)
    (hi : I⊆T) : (∑ z∈I,(V z).val x) ≤ charge s price a w := by
  rw [hb.first,hb.second] at hp
  obtain ⟨y,c,hy,hp⟩ := hp
  refine coefficient_le (c:=∑ z∈I,(V z).val y) (d:=charge s price c c) ?_
  intro n
  have hn := mul_ne_zero hy (pow_ne_zero n hx)
  have hu := h (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hi
  rw [charge_add,charge_mul] at hu
  have hv' : (∑ z∈I,((V z).val y+n*(V z).val x)) ≤ ∑ z∈I,(V z).val (y*x^n) :=
    Finset.sum_le_sum fun z hz => ((Holds.self _ _).mul ((Holds.self (V z) x).pow n)) hn
  rw [sum_add_distrib,←mul_sum] at hv'
  linarith only [hu,hv']

theorem Mint.sumPlus (h : Mint φ T V s price) (hb : B.Standard)
    (hp : Asymptotic φ B.S B.T a w S) (hm : x∈S) (hx : x≠0)
    (hi : I⊆T) : (∑ z∈I,max 0 ((V z).val x)) ≤ charge s price a w := by
  have ht := h.totalOrder hb hp hm hx ((filter_subset (fun z => 0 ≤ (V z).val x) I).trans hi)
  rw [sum_filter] at ht
  simpa only [max_def] using ht
end Aster71.Stem19
end
end

/- StemField19 -/
section
/-! A derivation on the stationary root field and its two systems of jet coordinates. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open Plane Plane.BM18 MvPolynomial Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {H R : MvPolynomial Coord E} {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {d : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
  {r : ℕ} {f : Polynomial Φ} [Fact (Irreducible f)]
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)
local notation "ρ" => algebraMap Φ (AdjoinRoot f)

theorem lift_coeff (hs : coeffDer δ f = 0) :
    ∃ Δ : Derivation ℤ (AdjoinRoot f) (AdjoinRoot f),
      (∀ x,Δ (ρ x) = ρ (δ x)) ∧ Δ (AdjoinRoot.root f)=0 := by
  have hi : Fractions (AdjoinRoot.mk f) := by
    intro x
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨a,1,by simp,by simp⟩
  have ht : Tangent (coeffDer δ) (RingHom.ker (AdjoinRoot.mk f)) := by
    intro g hg
    rw [RingHom.mem_ker,AdjoinRoot.mk_eq_zero] at hg ⊢
    obtain ⟨q,rfl⟩ := hg
    rw [Derivation.leibniz,hs,smul_zero,add_zero,smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨Δ,hΔ⟩ := hi.extend ht
  refine ⟨Δ,fun x => ?_,?_⟩
  · rw [AdjoinRoot.algebraMap_eq,←AdjoinRoot.mk_C,hΔ,coeffDer_C,AdjoinRoot.mk_C]
  have hz : coeffDer δ Polynomial.X = 0 := by
    ext i
    rw [coeffDer_coeff,Polynomial.coeff_X,Polynomial.coeff_zero]
    split <;> simp
  rw [←AdjoinRoot.mk_X,hΔ,hz,map_zero]

theorem lift_flow (hd : Deck.Follows φ H d δ) (hn : φ (pderiv 3 H) ≠ 0)
    (hs : coeffDer δ f = 0) :
    ∃ Δ : Derivation ℤ (AdjoinRoot f) (AdjoinRoot f),
      (∀ c, Δ (ρ (φ (C c)))=ρ (φ (C (d c)))) ∧
      (∀ i : Coord, ∀ h : i<3,Δ (ρ (φ (Y i))) = ρ (φ (Y ⟨i.val+1,by omega⟩))) ∧
      Δ (AdjoinRoot.root f)=0 := by
  obtain ⟨D,h,hkill⟩ := has_flow hd hn
  have hs' : coeffDer D f = 0 := by
    ext j
    rw [coeffDer_coeff,Polynomial.coeff_zero]
    apply hkill
    rw [←coeffDer_coeff,hs,Polynomial.coeff_zero]
  obtain ⟨Δ,he,hz⟩ := lift_coeff hs'
  refine ⟨Δ,fun c => ?_,fun i hi => ?_,hz⟩
  · rw [he,algHom_C,algHom_C,h.start]
  rw [he]
  exact congrArg ρ (h.next i hi)

def fieldMap (φ : Four E →ₐ[E] Φ) (f : Polynomial Φ) [Fact (Irreducible f)] :
    Four E →+* AdjoinRoot f := (rootEval φ f).comp (lastPoly E).toRingEquiv.toRingHom

theorem field_const (φ : Four E →ₐ[E] Φ) (f : Polynomial Φ) [Fact (Irreducible f)] (c : E) :
    fieldMap φ f (C c) = algebraMap Φ (AdjoinRoot f) (φ (C c)) := by
  change rootEval φ f (lastPoly E (C c)) = _
  have hc : lastPoly E (C c)=Polynomial.C (C c) := (lastPoly E).commutes c
  rw [hc,rootEval_apply,Polynomial.map_C,Polynomial.eval_C,embed3,RingHom.comp_apply,atFirst_eq]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,algHom_C]

theorem field_axis (φ : Four E →ₐ[E] Φ) (f : Polynomial Φ) [Fact (Irreducible f)] (i : Coord)
    (hi : i ≠ 3) : fieldMap φ f (Y i) = algebraMap Φ (AdjoinRoot f) (φ (Y i)) := by
  let j : Fin 3 := ⟨i.val,by omega⟩
  have hi' : i=j.castSucc := rfl
  change rootEval φ f (lastPoly E (Y i)) = _
  rw [hi',firstPolyX,rootEval_apply,Polynomial.map_C,Polynomial.eval_C,embed3,
    RingHom.comp_apply,atFirst_eq]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
  rfl

theorem field_root (φ : Four E →ₐ[E] Φ) (f : Polynomial Φ) [Fact (Irreducible f)] :
    fieldMap φ f (Y 3) = AdjoinRoot.root f := by
  change rootEval φ f (lastPoly E (Y 3)) = _
  rw [lastPolyX,rootEval_apply,Polynomial.map_X,Polynomial.eval_X]

theorem field_ker (hP : Fundamental19 φ f (lastPoly E R) r) (Q : Four E) :
    fieldMap φ f Q = 0 ↔ Q ∈ Ideal.span {R} := by
  change rootEval φ f (lastPoly E Q) = _ ↔ _
  rw [hP.vanishes,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨(lastPoly E).symm S,(lastPoly E).injective (by rw [map_mul,AlgEquiv.apply_symm_apply,hS])⟩
  exact fun h => map_dvd (lastPoly E) h

theorem field_prime (hP : Fundamental19 φ f (lastPoly E R) r) : Prime R :=
  (MulEquiv.prime_iff (lastPoly E)).mp hP.prime
end Aster71.Stem19
end
end

/- StemConcord19 -/
section
/-! Comparing motions in two charts extends the coincidence test from
FourthCompare and ClusterTangent19 to maps with a common base and observable. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Stem19
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] {d : Derivation ℤ E E} {δ : Derivation ℤ L L}
  {φ ψ : MvPolynomial Coord E →+* L} {M N : Motion E Coord}
  {f : Family} {n y : ℕ}

theorem concord (h : Orbit φ M d δ) (g : Orbit ψ N d δ)
    (hv : φ (MvPolynomial.X M.value) = ψ (MvPolynomial.X N.value))
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) :
    unwind φ M.D (M.flow d) n = unwind ψ N.D (N.flow d) n := by
  ext i
  by_cases hi : i < n
  · have hm := Horizontal.recurrence.mp (h.horizontal hc)
    have hn := Horizontal.recurrence.mp (g.horizontal hc)
    induction i with
    | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
      rw [unwind_value _ _ _ hi,unwind_value _ _ _ hi,Motion.flow,Motion.flow,hv]
    | succ i ih =>
      have hh : (i+1:L) ≠ 0 := by
        simpa using (map_ne_zero_iff (φ.comp MvPolynomial.C) (RingHom.injective _)).mpr (hc i hi)
      apply mul_left_cancel₀ hh
      rw [← hm i (by omega),← hn i (by omega),ih (by omega)]
  simp only [unwind,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]

open Polynomial in
theorem mid_equiv (h : Orbit φ M d δ) (g : Orbit ψ N d δ)
    (hv : φ (MvPolynomial.X M.value) = ψ (MvPolynomial.X N.value))
    (he : ∀ c,φ (MvPolynomial.C c) = ψ (MvPolynomial.C c))
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (b : f.MidBasis) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) (hn : 2*y ≤ n) :
    φ (M.mid_check d b ι u n y) = 0 ↔ ψ (N.mid_check d b ι u n y) = 0 := by
  have hh (π : MvPolynomial Coord E →+* L) (A : Motion E Coord) (hz : Orbit π A d δ) :
      Presents π A.D (b.sourceL ι u A.D (A.flow d) n) (b.sourceR ι u A.D (A.flow d) n)
        ((translate ι u b.P).map (baseMap π) -
          (translate ι u b.Q).map (baseMap π) * unwind π A.D (A.flow d) n)
        ((translate ι u b.R).map (baseMap π) -
          (translate ι u b.S).map (baseMap π) * unwind π A.D (A.flow d) n) n :=
    ⟨hz.denom,defect_eval (fun _ => rfl) (unwind_coeff hz.denom (A.flow d)) _ _,
      defect_eval (fun _ => rfl) (unwind_coeff hz.denom (A.flow d)) _ _⟩
  have ht : y+b.d+(y-b.d) ≤ n := by omega
  have hb : baseMap φ=baseMap ψ := RingHom.ext he
  unfold Motion.mid_check
  rw [(hh φ M h).square_zero ht,(hh ψ N g).square_zero ht,concord h g hv hc,hb]

theorem original (hd : ∀ c,δ (φ (C c)) = φ (C (d c)))
    (hstep : ∀ i : Coord, ∀ h : i<3,δ (φ (MvPolynomial.X i))=φ (MvPolynomial.X ⟨i.val+1,by omega⟩))
    {H : MvPolynomial Coord E} (hv : φ H = 0) (hn : φ (pderiv 3 H)≠0) :
    Orbit φ (scalarMotion d H) d δ := by
  refine orbit_last hd ?_ hv hn (scalar_fixed ..) ?_ (Aster71.scalar_rate ..)
  · intro i hi
    rw [scalar_next d H i hi,map_mul,hstep i hi]
  change φ (pderiv 3 H * pderiv 3 H) ≠ 0
  rw [map_mul]
  exact mul_ne_zero hn hn

theorem graphic (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hstep : ∀ i : Coord, ∀ h : i<2,δ (ψ (MvPolynomial.X i))=ψ (MvPolynomial.X ⟨i.val+1,by omega⟩))
    (hlast : δ (ψ (MvPolynomial.X 3))=0)
    {R : MvPolynomial Coord E} (hv : ψ R = 0) (hn : ψ (pderiv 2 R)≠0)
    (hl : pderiv 2 (pderiv 2 R)=0) : Orbit ψ (motion R d) d δ := by
  refine orbit_second hd ?_ hv hn (frozen ..) hn (normal hl)
  intro i hi
  change ψ (Implicit.W d (after 2) R 2 i) = ψ (pderiv 2 R)*_
  rw [Implicit.W,if_neg hi,sub_zero,map_mul,after]
  by_cases hh : i<2
  · rw [dif_pos hh,hstep i hh]
  rw [dif_neg hh,map_zero,show i=3 by omega,hlast]

theorem connect {R : MvPolynomial Coord E} (h : Orbit ψ (motion R d) d δ)
    (hd : ∀ c,ψ (C c) = φ (C c))
    (ha : ∀ i : Coord,i≠3 → ψ (MvPolynomial.X i)=φ (MvPolynomial.X i))
    (hx : δ (φ (MvPolynomial.X 2)) = φ (MvPolynomial.X 3)) :
    Connection (pderiv 2 R) (num d R) φ ψ := by
  refine ⟨hd,ha,?_⟩
  have hv := h.coeff (MvPolynomial.X 2)
  rw [Motion.differential,dr_X,ha 2 (by decide),hx] at hv
  change ψ (Implicit.W d (after 2) R 2 2) = ψ (pderiv 2 R)*_ at hv
  rw [Implicit.W,if_pos rfl,after,dif_neg (by decide),mul_zero,zero_sub,mul_comm (ψ (pderiv 2 R))] at hv
  exact hv
end Aster71.Stem19
end
end

/- StemCover19 -/
section
/-! The graph ambient check is inherited from the original hypersurface. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Stem19
open Plane Plane.BM18 MvPolynomial Koala73.Geometry Koala73.Protocol Finset
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {H R : MvPolynomial Coord E} {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {d : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
  {q n y : ℕ} {f : Polynomial Φ} [Fact (Irreducible f)]
  {g : Family} {b : g.MidBasis} {ι : K →+* E} {u : E}
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)
local notation "ρ" => algebraMap Φ (AdjoinRoot f)

theorem cover (hd : Deck.Follows φ H d δ) (hn : φ (pderiv 3 H) ≠ 0)
    (hφ : RingHom.ker φ.toRingHom = Ideal.span {H}) (hs : coeffDer δ f = 0)
    (hP : Fundamental19 φ f (lastPoly E R) q) (h₂ : pderiv 2 R ≠ 0) (hl : pderiv 2 (pderiv 2 R)=0)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (hy : b.d ≤ y) (ht : 2*y ≤ n)
    (hf : (scalarMotion d H).mid_check d b ι u n y ∉ Ideal.span {H}) :
    fieldMap φ f (pderiv 2 R) ≠ 0 ∧
    Connection (pderiv 2 R) (num d R) ((ρ).comp φ.toRingHom) (fieldMap φ f) ∧
    (motion R d).mid_check d b ι u n y ∉ Ideal.span {R} := by
  obtain ⟨Δ,hc₀,hx,hz⟩ := lift_flow hd hn hs
  have hH : φ.toRingHom H=0 := RingHom.mem_ker.mp (hφ.symm ▸ Ideal.mem_span_singleton_self H)
  have ho : Orbit ((ρ).comp φ.toRingHom) (scalarMotion d H) d Δ := by
    refine original hc₀ hx ?_ ?_
    · rw [RingHom.comp_apply,hH,map_zero]
    exact (map_ne_zero_iff ρ (ρ).injective).mpr hn
  have ha : fieldMap φ f (pderiv 2 R) ≠ 0 := mt (field_ker hP _).mp (partial_out h₂)
  have hR : fieldMap φ f R = 0 := (field_ker hP _).mpr (Ideal.mem_span_singleton_self _)
  have hg : Orbit (fieldMap φ f) (motion R d) d Δ := by
    refine graphic ?_ ?_ ?_ hR ha hl
    · intro c
      rw [field_const,field_const,hc₀]
    · intro i hi
      rw [field_axis φ f i (by omega),field_axis φ f _ (by
        intro h0;have hh0:=congrArg Fin.val h0;change i.val+1=3 at hh0;omega)]
      exact hx i (by omega)
    rw [field_root,hz]
  refine ⟨ha,connect hg (field_const φ f) (field_axis φ f) (hx 2 (by decide)),?_⟩
  have htest := mid_equiv hg ho (field_axis φ f 0 (by decide)) (field_const φ f) hc b ι u hy ht
  intro he
  have h := htest.mp ((field_ker hP _).mpr he)
  rw [RingHom.comp_apply,map_eq_zero_iff ρ (ρ).injective] at h
  exact hf (hφ ▸ RingHom.mem_ker.mpr h)

variable {T : Finset K} {j₀ j₁ : K → Coord → E}
theorem promoted (h : JetData g ι u d j₀ T 3 n)
    (hpre : ∀ z∈T,∀ i:Coord,i≠3 → j₁ z i=j₀ z i) : JetData g ι u d j₁ T 2 n := by
  refine ⟨h.constant,h.unit,h.char,h.fresh,h.inside,?_,?_,?_⟩
  · intro z hz w hw he
    change j₁ z 0=j₁ w 0 at he
    rw [hpre z hz 0 (by decide),hpre w hw 0 (by decide)] at he
    exact h.values hz hw he
  · intro z hz
    rw [hpre z hz 0 (by decide),h.init z hz]
  intro z hz i hi
  rw [hpre z hz i (by omega),hpre z hz _ (by intro h0;have hh0:=congrArg Fin.val h0;change i.val+1=3 at hh0;omega)]
  exact h.aligned _ hz i (by omega)

theorem site (h : JetData g ι u d j₀ T 3 n)
    (hpre : ∀ z∈T,∀ i:Coord,i≠3 → j₁ z i=j₀ z i)
    (hc : ∀ z∈T,d (j₁ z 3)=0)
    (hv : ∀ z∈T,eval (j₁ z) R = 0)
    (ha : ∀ z∈T,eval (j₁ z) (pderiv 2 R)≠0)
    (hl : pderiv 2 (pderiv 2 R)=0) (z : K) (hz : z∈T) :
    Connection (pderiv 2 R) (num d R) (eval (j₀ z)) (eval (j₁ z)) := by
  have hg : Orbit (eval (j₁ z)) (motion R d) d d := by
    refine graphic ?_ ?_ ?_ (hv z hz) (ha z hz) hl
    · intro c;rw [eval_C,eval_C]
    · intro i hi
      rw [eval_X,eval_X]
      exact (promoted h hpre).aligned z hz i hi
    rw [eval_X,hc z hz]
  refine connect hg (fun c => by rw [eval_C,eval_C]) ?_ ?_
  · intro i hi;rw [eval_X,eval_X,hpre z hz i hi]
  rw [eval_X,eval_X]
  exact h.aligned z hz 2 (by decide)
end Aster71.Stem19
end
end

/- StemDegree19 -/
section
/-! From a primitive polynomial over three axes to the weighted equation of the graph. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3300000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Stem19
open Plane Plane.BM18 MvPolynomial Koala73.Geometry Koala73.Loom Finset
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {H R : Four E} {φ : Four E →ₐ[E] Φ} {P : Polynomial (Three E)}
  {D m q n i y : ℕ} {f : Polynomial Φ} [Fact (Irreducible f)]
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)

theorem scale (hP : Fundamental19 φ f P q) {c : E} (hc : c ≠ 0)
    (he : lastPoly E R = Polynomial.C (C c)*P)
    (hb : ∀ j,(P.coeff j).totalDegree ≤ D) (hw : ∀ j,weightedTotalDegree Fin.val (P.coeff j) ≤ 2) :
    Fundamental19 φ f (lastPoly E R) q ∧ (lastPoly E R).natDegree=P.natDegree ∧
    (∀ j,((lastPoly E R).coeff j).totalDegree ≤ D) ∧
    (∀ j,weightedTotalDegree Fin.val ((lastPoly E R).coeff j) ≤ 2) := by
  have hu : IsUnit (C (σ:=Fin 3) c) := (isUnit_iff_ne_zero.mpr hc).map C
  have ha := associated_unit_mul_left P _ (Polynomial.isUnit_C.mpr hu)
  rw [he]
  have hn := Polynomial.natDegree_C_mul (p:=P) hu.ne_zero
  refine ⟨⟨ha.prime_iff.mpr hP.prime,hn.symm ▸ hP.lower,by rw [hn];exact hP.upper,fun Q => ?_⟩,
    hn,fun j => ?_,fun j => ?_⟩
  · rw [hP.vanishes]
    exact ⟨ha.dvd.trans,ha.symm.dvd.trans⟩
  · rw [Polynomial.coeff_C_mul]
    exact total_of_cap ((WeightCap.of_total (hb j)).scal c)
  rw [Polynomial.coeff_C_mul]
  exact cap_equiv.mpr ((cap_equiv.mp (hw j)).scal c)

theorem lower_eq (Q : Three E) : lastPoly E (Projection.lower E Q) = Polynomial.C Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [algHom_C,algebraMap_eq]
    exact (lastPoly E).commutes c
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,Projection.lower,rename_X,firstPolyX]

theorem decompose (R : Four E) :
    R = ∑ i∈(lastPoly E R).support,
          Projection.lower E ((lastPoly E R).coeff i) * (Y 3)^i := by
  apply (lastPoly E).injective
  rw [map_sum]
  simp only [map_mul,map_pow,lower_eq,lastPolyX]
  exact (lastPoly E R).as_sum_support_C_mul_X_pow

theorem chart_caps (hb : ∀ j,((lastPoly E R).coeff j).totalDegree ≤ D)
    (hw : ∀ j,weightedTotalDegree Fin.val ((lastPoly E R).coeff j) ≤ 2) :
    R.totalDegree ≤ D+(lastPoly E R).natDegree ∧ WeightCap wall 2 R := by
  constructor
  · have hm : WeightCap (fun _ => 1) (D+(lastPoly E R).natDegree) R := by
      conv_rhs => rw [decompose R]
      refine WeightCap.sum fun i hi => ?_
      have hb' := (totalDegree_rename_le (Fin.castSucc) ((lastPoly E R).coeff i)).trans (hb i)
      have hi' := Polynomial.le_natDegree_of_mem_supp i hi
      exact ((WeightCap.of_total hb').mul ((WeightCap.var 3).pow i)).mono (by simpa)
    exact total_of_cap hm
  conv_rhs => rw [decompose R]
  refine WeightCap.sum fun i _ => ?_
  have hh : WeightCap wall 2 (Projection.lower E ((lastPoly E R).coeff i)) := by
    rw [←cap_equiv,Projection.lower,weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)]
    rw [show (wall ∘ Fin.castSucc : Fin 3 → ℕ) = Fin.val by funext j; fin_cases j <;> rfl]
    exact hw _
  apply (hh.mul ((WeightCap.var 3).pow i)).mono
  simp only [show wall 3=0 by rfl,mul_zero,add_zero,le_refl]

theorem linear (hw : WeightCap wall 2 R) : pderiv 2 (pderiv 2 R)=0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨x,hx,hx'⟩ := coord_term h
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := hw.pd 2 _ hx
  rw [map_add,Finsupp.weight_single,one_smul,show wall 2=2 by rfl] at he
  omega

theorem from_carry {K : Type} [Field K] [Algebra E K] {t : K} (ht : Transcendental E t)
    (hw : weightedTotalDegree Fin.val (carry t P) ≤ 2) :
    ∀ i,weightedTotalDegree Fin.val (P.coeff i) ≤ 2 :=
  fun i => (Finset.sup_mono (carry_support ht i)).trans hw
end Aster71.Stem19
end
end

/- StemBuild19 -/
section
/-! The exceptional polynomial is independent of the later choice of sample subset. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Stem19
open Plane Plane.BM18 MvPolynomial Koala73.Geometry Koala73.Loom Finset
open Koala73.Protocol ProximityPrize.Benchmark Layers Census Raw Contact Banner Gauge Deck
open scoped Classical
local notation "Coord" => Fin 4
variable {k E Φ : Type} [Field k] [Field E] [Field Φ] [Algebra E Φ]
   [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
   {φ : Four E →ₐ[E] Φ} {P : Polynomial (Three E)}
   {s price extra steps limit q b u : ℕ} {δ : Derivation ℤ Φ Φ}
   {ρ : K →+* k} {fam : Family} {H : Four E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

def Small (k : Type) [Field k] [Algebra (Polynomial k) E]
    (φ : Four E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ) (s : ℕ) : Prop :=
  ∃ (f : Polynomial Φ) (_ : Fact (Irreducible f)) (F : Form k) (D q i : ℕ),
    let P := lastPoly E (MvPolynomial.map (algebraMap (Polynomial k) E) F)
    Fundamental19 φ f P q ∧ f.Monic ∧ coeffDer δ f=0 ∧
    Transcendental (base φ 2) (f.coeff i) ∧
    (∀ j,(P.coeff j).totalDegree ≤ D) ∧
    (∀ j,weightedTotalDegree Fin.val (P.coeff j) ≤ 2) ∧
    D+P.natDegree ≤ s+1 ∧ altitude 0 F ≤ 1100000000

variable [CharP k 2130706433] [CharP E 2130706433] [CharP Φ 2130706433]
  [IsAlgClosed k] [Infinite E]
theorem exposed (hc : Small k φ δ s) (g : MidConcrete k fam jets)
    (fit : Contact.Fits fam 132178) (hp : principal φ H)
    (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H g.d δ)
    (hs : 2≤s) (hs' : s≤96)
    (ticket : Ticket18 (s+1) s 1 price extra steps limit) :
    ∃ Q : Four E, φ Q ≠ 0 ∧ Q.totalDegree ≤ (s+2)^2 ∧
      weightedTotalDegree Fin.val Q ≤ 8*(s+1)+2 ∧
      ∀ {T : Finset K} {b u : ℕ}, Full fam jets H b u T →
        (∀ z∈T,eval (jets z) Q≠0) → (∀ z∈T,eval (jets z) (pderiv 3 H)≠0) →
        1<T.card → 2379734000000*(2*(u-3)+1)^2*b<T.card → ShortEq k H →
        ∀ V : K → Scale Φ, (∀ z∈T,Local (V z) φ.toRingHom (jets z)) → Mint φ T V s price := by
  obtain ⟨f,hi,F,D,q,i,hP,hm,hf,hi',hb,hw,hD,hheight⟩ := hc
  letI : Fact (Irreducible f) := hi
  let R := toE F
  let P := lastPoly E R
  change D+P.natDegree≤s+1 at hD
  have hp' : P.natDegree < 2130706433 := by omega
  obtain ⟨Q,hQ,hQ₀,hQ₁,hget⟩ := hP.nv7J (F:=F) rfl hp hn hd hf g.properties.deriv
    hm hi' hp' hb hw
  have hcap : (4*P.natDegree+1)*D ≤ (s+2)^2 := by
    have h := Nat.pow_le_pow_left hD 2
    nlinarith [sq_nonneg ((D:ℤ)-(P.natDegree:ℤ))]
  refine ⟨Q,hQ,hQ₀.trans hcap,hQ₁.trans ?_,?_⟩
  · change (4*P.natDegree+1)*2≤_
    omega
  intro T b u h ho he hcard hsum hH V hV
  have hj := g.jets_at h.inside
  have hx (z : K) (hz : z∈T) :
      ∃ t:k, let x := Function.update (jets z) 3 (ν (Polynomial.C t))
             eval x R=0 ∧ eval x (pderiv 3 R)≠0 ∧ eval x (pderiv 2 R)≠0 := by
    refine hget ((fam.g z).map ρ) ?_ (h.vanishes z hz) (ho z hz)
    have ha := Polynomial.natDegree_map_le (p:=fam.g z) (f:=ρ)
    have hd' := Nat.mul_le_mul (show D≤97 by omega) (ha.trans (fit z (h.inside hz)))
    omega
  choose! t ht using hx
  let J := fun z => Function.update (jets z) 3 (ν (Polynomial.C (t z)))
  have hv (z : K) (hz : z ∈ T) : eval (J z) R=0 := (ht z hz).1
  have ha (z : K) (hz : z ∈ T) : eval (J z) (pderiv 2 R)≠0 := (ht z hz).2.2
  have ht' (z : K) (hz : z ∈ T) : eval (J z) (pderiv 3 R)≠0 := (ht z hz).2.1
  have hpre (z : K) (hz : z∈T) (i : Coord) (hi : i≠3) : J z i=jets z i :=
    Function.update_of_ne hi _ _
  have hconst (z : K) (hz : z∈T) : g.d (J z 3)=0 := by
    rw [show J z 3 = ν (Polynomial.C (t z)) from Function.update_self ..,g.properties.deriv,
      Polynomial.derivative_C,map_zero]
  have hW : Law H 3 b u :=
    ⟨h.degree.le,Finset.sup_le_iff.mp h.index.le,fun i _ => by omega⟩
  have ha₀ := hsum
  rw [←h.degree] at ha₀
  have hbase := hj.mid_ambientFreshWide g.properties g.rates hcard ha₀ h.prime hH h.vanishes he
    (hW.second le_rfl) (by omega)
  have hlin : pderiv 2 (pderiv 2 R) = 0 := linear (chart_caps hb hw).2
  obtain ⟨z,hz⟩ := h.nonempty
  have h₂ : pderiv 2 R ≠ 0 := fun ha' => ha z hz (by rw [ha',map_zero])
  have hm₀ := ker_span hp
  obtain ⟨hψ,hconn,hfresh⟩ := cover hd hn hm₀ hf hP h₂ hlin hj.char
    (by have := g.rates.bounds; omega) (by have := g.rates.bounds;omega) hbase
  have hsize : R.totalDegree≤s+1 := (chart_caps hb hw).1.trans hD
  have hshort : ShortEq k R := (polyBox_map (E:=E) (altitude_iff.mp hheight)).short
    le_rfl (hsize.trans (by omega))
  have hwt := (chart_caps hb hw).2
  have hsurface := surface (promoted hj hpre) g.properties g.rates (field_prime hP) hshort
    hv ha ht' hconst (slab_spec (by omega : 0<s)) hs' hsize hwt hlin hfresh ticket
  exact mint hs (field_prime hP) hsize hwt hsurface hv (site hj hpre hconst hv ha hlin) ha
    hm₀ (field_ker hP) hψ hconn hV
end Aster71.Stem19
end
end
end
section
/-! The BrInvoice19 window argument with RidgeLedger19 nodes. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace RidgePass19
open SlideBounds19
variable {dep : ℕ}
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Window (dep b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => RidgePlan dep b u N L h x s U r)

def check (dep b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  RidgeLedger19.test dep pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
    pack.v.nEE9 b u i j m n r pack.o.cap z

theorem buy (h : Slide19.Info 2 1 u b u N p row) (pack : Bundle)
    (ht : check dep b u r i j m n p row z pack=true) : Window dep b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [check,nEH4,Bool.and_eq_true] at ht
  have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
  exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.1,he.2.2⟩

theorem Window.joinL (h₁ : Window dep b u N r i k m n z) (h₂ : Window dep b u N r (k+1) j m n z) :
    Window dep b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window dep b u N r i j m k z) (h₂ : Window dep b u N r i j (k+1) n z) :
    Window dep b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock (dep : ℕ) {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    RidgePlan dep b u W L h n s (∑ i, χ i) r

def Low (dep b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u → 
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock dep ρ fam b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low dep b u W i L) (hr : Low dep b u W (L+1) j) : Low dep b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem naked (p : Window dep b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low dep b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (contact_bound ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact altitude_degree _ ha.prime.ne_zero
  simp [Rule.Holds,hsum]

def Item (dep b u q j : ℕ) : Prop :=
  ∀ {k E Φ : Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
    [CharP k 2130706433] [CharP E 2130706433] [CharP Φ 2130706433]
    {ρ : K →+* k} {fam : Family} {F H : Form k} {D : Polynomial k} {S : Axis k}
    {φ : MvPolynomial (Fin 4) E →ₐ[E] Φ} {δ : Derivation ℤ Φ Φ},
    let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
    JetTrace18 ρ fam D S → Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) →
    (g : MidConcrete k fam (fieldJet E ρ fam)) → principal φ P → Fractions φ.toRingHom →
    Follows φ P g.d δ → H.totalDegree=b → Raw.index H=u → Fits fam 132178 →
    altitude (131071+D.natDegree) H ≤ j →
    ¬ Multiplicity φ δ 2 → ¬ Plane.Flux18.Safe φ δ (width P) → 3 ≤ P.degreeOf 3 → Brunn18.naq5 φ δ dep → False

theorem conclude (hu₁ : u≤17) (hb₁ : b≤42)
    (cost : j≤1100000000)
    (hcert : Low dep b u (1000000000000*q) (131995*b) j) : Item dep b u q j := by
  intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ hs hdeg hdep
  subst b u
  choose μ hh using fun i => precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ hr.toAtom.prime.ne_zero)
  obtain ⟨r,n,χ,hχ,hmark,hp⟩ := hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.tight hi hj
  have ub : P.degreeOf 3 ≤ 5 := by
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord x ≤ Raw.index H := hc x hx
    rw [Contact.ord_eq] at h₀
    omega
  exact ridge_solo τ hr g hφ hf hd hdeg ub hdep hb₁ (by have := hr.full.low;omega)
    hh hχ hmark hp cost hj

theorem Item.discharge (x : Item dep b u q j)
    (h : (u/3+u/3)*(dep-1)<b) : ResidualFrom 3 b u q j := by
  intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj hm hs hdeg
  refine x τ hr g hφ hf hd hb hu fit hj hm hs hdeg ?_
  have hn : φ (pderiv 3 P)≠0 := fun hv =>
    partial_out hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp hv))
  have hdg : P.degreeOf 3 ≤ u/3 := by
    refine degreeOf_le_iff.mpr fun a ha => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord a ≤ Raw.index H := hc a ha
    rw [Contact.ord_eq] at h₀
    omega
  intro f _ i τ₀ F₀ h₀ h₁ h₂ h₃ h₄ h₅
  refine Brunn18.na9w (d:=dep) hφ hf hn hd (by omega : 0 < P.degreeOf 3) ?_ h₀ h₁ h₂ h₃ h₄ h₅
  change (P.degreeOf 3+P.degreeOf 3)*(dep-1)<P.totalDegree
  have he : P.totalDegree = b := hr.full.degree.trans hb
  rw [he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add hdg hdg)) h

variable {f : Fare}
def audit (dep b u j : ℕ) (f : Fare) : ℕ → Strip → Bool
  | _, [] => false
  | i, t :: rest =>
    check dep b u 0 i t.1 0 0 f.p (f.wideRow 2 1 u b u) (revenue b u) t.2 &&
      if rest.isEmpty then decide (t.1=j) else audit dep b u j f (t.1+1) rest

theorem cover {xs : Strip} (h : f.wideOk 2 1 u b u N=true)
    (hx : audit dep b u j f i xs=true) :
    Window dep b u N 0 i j 0 0 (revenue b u) := by
  induction xs generalizing i with
  | nil => simp [audit] at hx
  | cons t rest ih =>
    rw [audit,Bool.and_eq_true] at hx
    have ht := buy (Fare.wideInfo h) t.2 hx.1
    split at hx
    · have he : t.1=j := of_decide_eq_true hx.2
      rwa [←he]
    exact ht.joinL (ih hx.2)

theorem low (f : Fare) (xs : Strip) (h : f.wideOk 2 1 u b u N=true)
    (hx : audit dep b u j f i xs=true) : Low dep b u N i j :=
  naked (cover h hx)


end RidgePass19
end Aster71.Contact
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section SingleLift19
set_option linter.unusedSectionVars false
/-! Following LiftFive18, lift the sixth-order contact equation after rescaling the linear coefficient. -/
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ γ:ℕ}
variable{P₃ P₄ P₅ P₆:Form k}
-- Treat the residual V as a separate variable so its powers stay unexpanded.
private theorem nBw7(F G H P₃ P₄ P₅ P₆ Q V:Form k)
  (hv:F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5+P₆*Q^6=V):
  F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3+P₄*(Q-V)^4+P₅*(Q-V)^5+P₆*(Q-V)^6 =
    V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)
     -P₆*(6*Q^5-15*Q^4*V+20*Q^3*V^2-15*Q^2*V^3+6*Q*V^4-V^5)):=by
 linear_combination hv
theorem nh0w(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(hZ:Slope g (L+L) P₃)
  (hW:Slope g (L+L+L) P₄)(hX:Slope g (L+L+L+L) P₅)(hY:Slope g (L+L+L+L+L) P₆)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope g (-L) Q∧Deep (n+1) (F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5+P₆*Q^6):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5+P₆*Q^6
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  have hVs:Slope g (-L) V:=by
   refine((((hF.quad hG hH hQ).add ?_).add ?_).add ?_).add ?_
   · rw[show P₃*Q^3=P₃*Q*Q*Q by ring]
     exact(((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
   · rw[show P₄*Q^4=P₄*Q*Q*Q*Q by ring]
     exact((((hW.mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
   · rw[show P₅*Q^5=P₅*Q*Q*Q*Q*Q by ring]
     exact(((((hX.mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
   rw[show P₆*Q^6=P₆*Q*Q*Q*Q*Q*Q by ring]
   exact((((((hY.mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
  have hx:Deep 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)
     -P₆*(6*Q^5-15*Q^4*V+20*Q^3*V^2-15*Q^2*V^3+6*Q*V^4-V^5)):=by
   rw[deep_one]
   simp[hq,hg,hv]
  rw[nBw7 F G H P₃ P₄ P₅ P₆ Q V rfl]
  exact h.mul hx
theorem nB38(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (hZ:Slope g ((γ:ℤ)+γ+δ) P₃)(hW:Slope g ((γ:ℤ)+γ+γ+δ) P₄)
  (hX:Slope g ((γ:ℤ)+γ+γ+γ+δ) P₅)
  (hY:Slope g ((γ:ℤ)+γ+γ+γ+γ+δ) P₆)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope (g+2*δ) (-(γ:ℤ)) Q ∧
   Deep (n+1) (dial (A^2) F+dial (A^2) G*Q+dial (A^2) H*Q^2+dial (A^2) P₃*Q^3+dial (A^2) P₄*Q^4+
    dial (A^2) P₅*Q^5+dial (A^2) P₆*Q^6):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ origin_bound hG
 let L':ℤ:=γ+δ
 let U:=shave A 2 2 F
 have hu:constantCoeff U=0:=(shave_origin ..).trans hf
 have hU:Slope (g+2*δ) (-L') U:=by
  have hx:=shave_rate ha hF (le_rfl:2≤2) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=normalize_linear hG (show 1≤2 by decide)
 rw[←hA] at hy
 have hz:=slope_nat.mpr (TiltBound.const ha (g+2*δ))
 have hZ':Slope (g+2*δ) (L'+L') (cc A*dial (A^2) P₃):=
  (hz.mul (dial_rate ha hZ 2)).mono (by unfold L';omega)
 have hW':Slope (g+2*δ) (L'+L'+L') (cc A*cc A*dial (A^2) P₄):=
  ((hz.mul hz).mul (dial_rate ha hW 2)).mono (by unfold L';omega)
 have hX':Slope (g+2*δ) (L'+L'+L'+L') (cc A*cc A*cc A*dial (A^2) P₅):=
  (((hz.mul hz).mul hz).mul (dial_rate ha hX 2)).mono (by unfold L';omega)
 have hY':Slope (g+2*δ) (L'+L'+L'+L'+L') (cc A*cc A*cc A*cc A*dial (A^2) P₆):=
  ((((hz.mul hz).mul hz).mul hz).mul (dial_rate ha hY 2)).mono (by unfold L';omega)
 obtain⟨Q,hq,hQ,h⟩:=nh0w hu hv hU hV (dial_rate ha hH 2) hZ' hW' hX' hY' n
 refine⟨cc A*Q,by rw[map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
 rw[shave_eq A (le_rfl:2≤2) (Or.inr hf),hy]
 convert h.left (cc (A^2)) using 1
 unfold U
 rw[map_pow]
 ring
theorem Slope.six19(h:Slope g L F):Slope g L (6*F):=by
 rw[show(6:Form k)*F=5*F+F by ring]
 exact h.five18.add h
theorem Slope.nCI7(h:Slope g L F):Slope g L (30*F):=by
 rw[show(30:Form k)*F=6*(5*F) by ring]
 exact h.five18.six19
theorem Slope.nob4(h:Slope g L F):Slope g L (120*F):=by
 rw[show(120:Form k)*F=6*(20*F) by ring]
 exact h.neY3.six19
theorem Slope.nb59(h:Slope g L F):Slope g L (360*F):=by
 rw[show(360:Form k)*F=6*(60*F) by ring]
 exact h.nbz0.six19
theorem neY8[CharP k 2130706433]{M:Type} [CommRing M](φ:Polynomial k →+* M):IsUnit (720:M):=by
 have hh:(720:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 720).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem nC5t(hF:pderiv 3 F=0)
  (v:Coord→Form k)(Q:Form k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤6):
  720*aeval (raise v Q) (F*xx 3^i)=720*aeval v (F*xx 3^i)+
   (720*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   360*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
   120*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3+
   30*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))*Q^4+
   6*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))))*Q^5+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))))*Q^6:=by
 have top (n:ℕ):pderiv 3 (F*xx 3^n)=(n:Form k)*(F*xx 3^(n-1)):=by
  rw[pderiv_mul,hF,pderiv_pow,pderiv_X_self]
  ring
 have down (n:ℕ) (G:Form k):pderiv 3 ((n:Form k)*G)=(n:Form k)*pderiv 3 G:=by
  rw[pderiv_mul,Derivation.map_natCast]
  ring
 simp only[top,down,map_mul,map_natCast]
 simp[raise] at hf
 interval_cases i<;>norm_num[raise,hf]<;>ring
theorem np8Y(x:Shape)(P:Polynomial k)(v:Coord→Form k)(Q:Form k)
  (hi:x 3≤6):
  720*aeval (raise v Q) (monomial x P)=720*aeval v (monomial x P)+
   (720*aeval v (pderiv 3 (monomial x P)))*Q+
   360*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
   120*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3+
   30*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))*Q^4+
   6*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))))*Q^5+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))))*Q^6:=by
 rw[mono_eq]
 exact nC5t (bottom_der x P) v Q (bottom_fix x P v Q) hi
theorem nBr0(hh:H.degreeOf 3≤6)(v:Coord→Form k)(Q:Form k):
  720*aeval (raise v Q) H=720*aeval v H+
   (720*aeval v (pderiv 3 H))*Q+
   360*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
   120*aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3+
   30*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))*Q^4+
   6*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))*Q^5+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))))*Q^6:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>np8Y x _ v Q ?_
 exact(le_degreeOf_of_mem_support 3 hx).trans hh
theorem nhY0(hh:H.degreeOf 3≤6)
  {Z₀:Polynomial k}
  (hf:cc B*F=2*aeval (perturb P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
  (hz:cc B*P₃=cc (W^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
  (hw:cc B*P₄=cc (W^4)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))
  (hx:cc B*P₅=cc (W^5)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))))
  (hy:cc B*P₆=cc (W^6)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))))
  (A:Polynomial k)(Q:Form k):
  720*aeval (corrected P Z₀ A W Q) H =
   cc B*(dial A (360*F)+dial A (360*G)*Q+dial A (360*R)*Q^2+dial A (120*P₃)*Q^3+dial A (30*P₄)*Q^4+
    dial A (6*P₅)*Q^5+dial A P₆*Q^6):=by
 have h₁:=congrArg (dial A) hf
 have h₂:=congrArg (dial A) hg
 have h₃:=congrArg (dial A) hr
 have h₄:=congrArg (dial A) hz
 have h₅:=congrArg (dial A) hw
 have h₆:=congrArg (dial A) hx
 have h₇:=congrArg (dial A) hy
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
 rw[corrected,nBr0 hh]
 simp only[motion_eval,map_mul,map_ofNat]
 linear_combination -360*h₁-360*Q*h₂-360*Q^2*h₃-120*Q^3*h₄-30*Q^4*h₅-6*Q^5*h₆-Q^6*h₇
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem nBC4:∃P₆:Form k,cc (bundle pin J μ)*P₆=
  cc ((locator pin J)^6)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))) ∧
  Slope g ((γ:ℤ)+γ+γ+γ+γ+δ) P₆:=by
 have hp (i:ι):lineX (pin i)^(μ i-6)∣tube (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))):=by
  have hx:=partial_drop (partial_drop (partial_drop (partial_drop (partial_drop (partial_drop (ctx.contact i).divides)))))
  rw[Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₆,hw,hW,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=second_cost hh d
  have h₂:=second_cost (F:=pderiv 3 (pderiv 3 H)) (fun he=>hh (by rw[he,map_zero,map_zero])) d
  have h₃:=second_cost (F:=H) (fun he=>hh (by rw[he,map_zero,map_zero,map_zero,map_zero])) d
  omega)
 exact⟨P₆,hw,hW.mono (by push_cast;omega)⟩
/-- The linear normalization still costs 2δ for degree six in the last variable. -/
theorem no0e(hh:H.degreeOf 3≤6)(n:ℕ):
  ∃A Q,Lift P Z₀ (locator pin J) H γ g (2*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,_⟩:=ctx.high
 obtain⟨P₃,hz,hZ⟩:=ctx.third
 obtain⟨P₄,hw,hW⟩:=ctx.fourth
 obtain⟨P₅,hx,hX⟩:=ctx.nc6w
 obtain⟨P₆,hy,hY⟩:=ctx.nBC4
 obtain⟨Q,hq,hQ,h⟩:=nB38 hF.nb59 (by rw[map_mul,hf₀,mul_zero]) hG.nb59 hR.nb59
  hZ.nob4 hW.nCI7 hX.six19 hY rfl n
 have h₃:(360:Polynomial k)≠0:=
  (isUnit_of_dvd_unit (show(360:Polynomial k)∣720 from ⟨2,by norm_num⟩)
    (neY8 (RingHom.id (Polynomial k)))).ne_zero
 have hn:constantCoeff (360*G)≠0:=by rw[map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
 refine⟨constantCoeff (360*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (origin_bound hG.nb59)
 obtain⟨u,hu⟩:=(neY8 (cc)).exists_left_inv
 have hv:=h.left (cc (bundle pin J μ))
 rw[←nhY0 hh hf hg hr hz hw hx hy] at hv
 have hx:=hv.left u
 rwa[←mul_assoc,hu,one_mul] at hx
end Hit
end Aster71.Sprig
end
end SingleLift19
end
section
/-! Extend the trace in SlideTrace19 to degree six. The ordinary branch below
uses the same physical and rank checks as RidgeVault19 and RidgeInvoice19. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
open Banner
variable {v₀:Coord→Form k} {T:Labels k} {S:Axis k} {z:k}
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {Φ:Type} [Field Φ] [Algebra E Φ] {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ} {y₀:Coord→E} {ζ:Φ}
variable {η:ι→ℕ} {t:ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem np6R (hz:Z₀≠0) (hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤6)
  (hd:D≠0) (hz':D∣Z₀) (hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant) (hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:(g+2*δ)*j+D.natDegree*i≤r+e*δ):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 obtain⟨A,Q,hl⟩:=ctx.no0e hh j
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.stair_slide19 hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left (g+2*δ) hu) _).trans h₁)
end Hit
end Aster71.Sprig
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
namespace MarkMove18
variable {χ:I→ℕ} {T:Finset K} (τ:JetTrace18 ρ fam D S)
include τ
variable {G:Form k} {η:I→ℕ} {V:Submodule k (Labels k)}
variable {ε:ℕ}
theorem nB6G
  (hh:(ε=1∧H.degreeOf 3≤1)∨(ε=2∧H.degreeOf 3≤6))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hη:DiscMark18.IsMark ρ fam T χ n)
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
  (hV:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+t*χ i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
  (hz:z∈T) (h₀:z∈hits fam jets H) (hr:eval (jets z) (pderiv 3 (toE H))≠0):
  ∃δ:ℕ, ∀i j:ℕ,(47215+ε*δ)*j+D.natDegree*i≤r+e*δ →
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hl,hv⟩:=mem_filter.mp h₀
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,hcap,ctx⟩:=hit_mark τ hη hz hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 refine⟨δ,?_⟩
 intro i j h₁
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 have hm:(∑i∈J,t*χ i)≤t*n:=by
  rw[←mul_sum]
  exact Nat.mul_le_mul_left t hcap
 have he:b+e*(altitude (131071+D.natDegree) H+t*n+
   (178286-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.neY2 hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
 exact ctx.np6R hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
end MarkMove18
end Aster71.Swell
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace MarkMove18
open RidgeLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
theorem nBB3 {χ:I→ℕ} {fee:Bill}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets) (hR:ShortEq k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤6)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hhz:row.hazard=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,hlarge,hsmall,_⟩:=hf₀.bounds
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=ridge_interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.vanishes _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.nbb7 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact nB6G τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end MarkMove18
end Aster71.Swell
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace MarkMove18
open RidgeLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem nep0
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤6)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:RidgePlan dep H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
 have hv:=hc'.regular hh.full g.toMidSetup hh.large
 have hs:active⊆hits fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.large.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have hweight:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:Runs18 (toE H) g.d jets T row.s row.t:=by
  exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
   (hok.positive.trans hok.spacing) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (width_bound _).trans hh.full.index.le
 exact nBB3 τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end MarkMove18
end Aster71.Swell
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace RidgePass19
open SlideBounds19
variable {dep:ℕ}
variable {a b d e h i j k l m n p q r s u v w x y N U L W:ℕ} {z:Rule} {row:Lane18}
theorem ncZ3 (hu:u≤20) (hb:b≤42) (hdp:(u/3+u/3)*(dep-1)<b)
  (cost:BoxMotion19.High b u (1000000000000*q) j)
  (hcert:Low dep b u (1000000000000*q) (131995*b) j):naa5 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit chord he he'
 subst b u
 by_contra! hn
 obtain⟨_,_,_,_,_,ch,h₁,h₂⟩:=chord
 obtain⟨D,S,τ⟩:=na2a ρ ch h₁ h₂
 have hsub:T⊆hits fam (fieldJet E ρ fam) H:=
  fun z hz=>mem_filter.mpr ⟨ht.inside hz,ht.vanishes z hz⟩
 have hr:Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q):=
  ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
   fun _ hz=>(mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (altitude_mono (by have:=τ.tight;omega:131071+D.natDegree≤132178) H).trans
  (Nat.le_of_lt_succ (High19.upper ha ht g hH fit hn cost.tall hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131995≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (altitude_degree _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=Swell.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hdeg:0<P.degreeOf 3:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hr.full.active)
 have hsep:φ (pderiv 3 P)≠0:=fun hv=>
  partial_out hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp hv))
 have hdg:P.degreeOf 3≤Raw.index H/3:=by
  refine degreeOf_le_iff.mpr fun a ha=> ?_
  have hc:WeightCap Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:Contact.ord a≤Raw.index H:=hc a ha
  rw[Contact.ord_eq] at h₀
  omega
 have hdep:Brunn18.naq5 φ δ₀ dep:=by
  intro f _ i τ₀ F₀ h₀ h₁ h₂ h₃ h₄ h₅
  refine Brunn18.na9w (d:=dep) hφ hf hsep hd hdeg ?_ h₀ h₁ h₂ h₃ h₄ h₅
  change (P.degreeOf 3+P.degreeOf 3)*(dep-1)<P.totalDegree
  have he:P.totalDegree=H.totalDegree:=hr.full.degree
  rw[he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add hdg hdg)) hdp
 choose μ hh using fun i=>precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.tight hi hj
 exact nep0 τ hr g hφ hf hd hdeg (show P.degreeOf 3≤6 by omega) hdep hb
  (by have:=hr.full.low;omega) hh hχ hmark hp cost.bound hj
end RidgePass19
end Aster71.Contact
end
end
section
/-! Separate a physical prefix, a moving middle interval, and a physical suffix.
The prefix uses the same node predicate as MinorPhysical19. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.High19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
def nbt6(b u n bound:ℕ):ℕ→ List Biv.Step→Bool
 | i,[]=>decide (bound< i)
 | i,x::xs=>stepTest b u n i x && nbt6 b u n bound (x.high+1) xs
theorem nv3L{b u n bound i L:ℕ}{xs:List Biv.Step}(h:nbt6 b u n bound i xs=true)
  (hi:i≤L)(hl:L≤bound):
  ∃a w m e δ,Meter b u a w m e δ∧Gain 132178 L b u a w m e δ∧Price b u n a w m:=by
 induction xs generalizing i with
 | nil=>rw[nbt6,decide_eq_true_eq] at h;omega
 | cons x xs ih=>
  rw[nbt6,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · have hs:=h.1
    simp only[stepTest,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain⟨⟨⟨⟨hr,hp⟩,h₁⟩,h₂⟩,hm⟩:=hs
    exact⟨_,_,_,_,_,Biv.meter_sound hm,
     Biv.interpolate (Biv.end_sound h₁) (Biv.end_sound h₂) ⟨by decide,hr⟩ hi hx,hp⟩
  exact ih h.2 (by omega)
end Aster71.Contact.High19
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace RidgePass19
open SlideBounds19
variable{dep:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:Lane18}
theorem neo9(hu:u≤20)(hb:b≤42)(hdp:(u/3+u/3)*(dep-1)<b)
  (cost:BoxMotion19.High b u (1000000000000*q) j)
  (hmargin:i+183*b≤(b+u)*178286)(xs:List Biv.Step)
  (hpre:nbt6 b u (1000000000000*q+1) (i+183*b-1) (132178*b) xs=true)
  (hcert:Low dep b u (1000000000000*q) i j):naa5 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit chord he he'
 subst b u
 by_contra! hn
 obtain⟨_,_,_,_,_,ch,h₁,h₂⟩:=chord
 obtain⟨D,S,τ⟩:=na2a ρ ch h₁ h₂
 have hsub:T⊆hits fam (fieldJet E ρ fam) H:=
  fun z hz=>mem_filter.mpr ⟨ht.inside hz,ht.vanishes z hz⟩
 have hr:Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q):=
  ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
   fun _ hz=>(mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (altitude_mono (by have:=τ.tight;omega:131071+D.natDegree≤132178) H).trans
  (Nat.le_of_lt_succ (High19.upper ha ht g hH fit hn cost.tall hs))
 have hi:i≤altitude (131071+D.natDegree) H:=by
  by_contra! hsmall
  have hgap:altitude 132178 H≤altitude (131071+D.natDegree) H+183*H.totalDegree:=by
   apply altitude_iff.mpr
   intro x hx
   have hx':=Raw.ceiling 131995 H x hx
   have hg:=Nat.mul_le_mul_left 183 (show x.degree≤H.totalDegree from le_totalDegree hx)
   have hD:=altitude_mono (show 131995≤131071+D.natDegree by have:=τ.floor;omega) H
   omega
  have hx:altitude 132178 H≤ i+183*H.totalDegree-1:=by omega
  obtain⟨a,w,m,e,δ,hm,hg,hp⟩:=nv3L hpre (altitude_degree _ ha.prime.ne_zero) hx
  have hk:altitude 132178 H≤(H.totalDegree+Raw.index H)*178286:=by omega
  exact(not_lt_of_ge (Nat.cast_le.mpr hn:(↑(1000000000000*q+1:ℕ):ℚ)≤T.card))
   (quote_meter ha ht g hH fit hk hm hg hp)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=Swell.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hdeg:0<P.degreeOf 3:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hr.full.active)
 have hsep:φ (pderiv 3 P)≠0:=fun hv=>
  partial_out hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp hv))
 have hdg:P.degreeOf 3≤Raw.index H/3:=by
  refine degreeOf_le_iff.mpr fun a ha=> ?_
  have hc:WeightCap Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:Contact.ord a≤Raw.index H:=hc a ha
  rw[Contact.ord_eq] at h₀
  omega
 have hdep:Brunn18.naq5 φ δ₀ dep:=by
  intro f _ i τ₀ F₀ h₀ h₁ h₂ h₃ h₄ h₅
  refine Brunn18.na9w (d:=dep) hφ hf hsep hd hdeg ?_ h₀ h₁ h₂ h₃ h₄ h₅
  change (P.degreeOf 3+P.degreeOf 3)*(dep-1)<P.totalDegree
  have he:P.totalDegree=H.totalDegree:=hr.full.degree
  rw[he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add hdg hdg)) hdp
 choose μ hh using fun i=>precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.tight hi hj
 exact nep0 τ hr g hφ hf hd hdeg (show P.degreeOf 3≤6 by omega) hdep hb
  (by have:=hr.full.low;omega) hh hχ hmark hp cost.bound hj
end RidgePass19
end Aster71.Contact
end
end
