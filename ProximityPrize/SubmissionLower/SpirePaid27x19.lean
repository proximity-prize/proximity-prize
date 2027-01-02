import ProximityPrize.SubmissionLower.RackBasis19
import ProximityPrize.SubmissionLower.BoxClips20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 90000000
set_option maxRecDepth 80000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
/-! Using the graph charge for both order bounds. Adapted from RidgeJet19. -/
set_option backward.isDefEq.respectTransparency false
section StemFacetDeck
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
theorem aeT.dSk{g agx:ℕ} [CharP Φ 2130706433]
  (hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (him:bGg.bGb φ I₀ v₀ g agx)
  (hf:Fractions φ.toRingHom)(hd:aeO φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈aab.afq φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  {Q₀:Polynomial E}(hq:Q₀≠0)
  (hguard:∀z∈I₀,Q₀.eval (ζ z)≠0→ ∀ν:ℚ,0<ν→ ∀f∈parts h,ab0 δ f=0 →
   k<agW h f→f.eval (algebraMap E Φ (ζ z))≠0 →
   lift (v₀ z) ν (algebraMap E Φ (ζ z)) f≤0)
  (hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧ν≤1/40 ∧
   bGG μ τ k≤arf ν σ l k∧afy φ (j₀ z) ν σ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤(Q₀.natDegree:ℚ)+bnW l k μ τ (bGg.charge g agx a b) (bGg.charge g agx s t):=by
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
 have hx:=him.dSq hb.aCF.standard ((aOO hf hh hcap).pow (2*l))
  (aMK E hh hlen) he hsI
 have hy:=him.dSq hb.aCF.standard (aO0 hf hh hlen ⌈τ⌉₊ hcap hg)
  (aM4 E hh δ l ⌈τ⌉₊) he' hsI
 rw[bGg.charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[bGg.aCZ,bGg.charge_mul,bGg.charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=agu δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*bGg.charge g agx a b:=by
  unfold x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*bGg.charge g agx a b +
   (⌈τ⌉₊:ℚ)*l*bGg.charge g agx s t:=by
  unfold y R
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
  have hcut:=le_min hτσ hτ
  have ht':=hk.trans_le hcut
  have hs₀:=hv.dSj ht₀ hcut (hv.aOz hf hd (aO6 (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hν hh (hv.afq hh hp) hlen hne
   (hguard z hZ hgood ν hν) hσ hsl (x z) (y z)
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
end StemFacetDeck
end
section
/-! Gross billing and toll from middle_check’s SlideNode19 and Bill18. The new cut uses a quadratic on the full line. -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.dRY
open dRX
open ai8
open aaf Gauge abk.Geometry
variable{row:ai8}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
variable{s agx:ℕ}
def dR7(s agx a w:ℕ):=
 agx^2*((30*s-12)*a+(34*s^2+12-37*s)*w)
def dR1(s agx a w:ℕ):=
 (dR7 s agx a w+11999999)/12000000
def dR2(s agx a w l:ℕ):=2*l*dR1 s agx a w
def dR3(s agx b u l:ℕ):=l*dR1 s agx (b-1) (u-2)
private theorem bn1(ok:2≤s)(agx a w:ℕ):
  (dR7 s agx a w:ℚ)=12*bGg.charge s agx a w:=by
 have ha:12≤30*s:=by omega
 have hb:37*s≤34*s^2+12:=by nlinarith
 unfold dR7 bGg.charge
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb]
 push_cast
 ring
private theorem bn3(ok:2≤s)(a w:ℕ):
  bGg.charge s agx a w≤1000000*(dR1 s agx a w:ℚ):=by
 have he:=bn1 ok agx a w
 have hh:(dR7 s agx a w:ℚ)≤12000000*(dR1 s agx a w:ℚ):=by
  exact_mod_cast (show dR7 s agx a w≤12000000*dR1 s agx a w by unfold dR1;omega)
 linarith only[he,hh]
private def aal(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.bnX μ τ k*(τ-k))<p
private theorem abe(ok:2≤s)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:aal p (dR2 s agx a w l) (dR3 s agx b u l) k μ τ):
  aaf.bnW l k μ τ (bGg.charge s agx a w) (bGg.charge s agx (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.bnX μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.bnY μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*bGg.charge s agx a w≤1000000*(dR2 s agx a w l:ℚ):=by
  unfold dR2
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 (agx:=agx) ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*bGg.charge s agx (b-1) (u-2)≤1000000*x*(dR3 s agx b u l:ℚ):=by
  unfold dR3
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 (agx:=agx) ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (dR3 s agx b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(dR2 s agx a w l:ℚ)+1000000*(τ+1)*(dR3 s agx b u l:ℚ))/(τ*τ) =
   1000000*(((dR2 s agx a w l:ℚ)+dR3 s agx b u l)/(τ*τ)+(dR3 s agx b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((dR2 s agx a w l:ℚ)+dR3 s agx b u l)/(τ*τ)+(dR3 s agx b u l:ℚ)/τ+
  (dR2 s agx a w l:ℚ)/D<_ at hh
 linarith only[hh]
def cfE(s agx:ℕ)(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 decide (0<k∧1096*k<y∧y≤1096*l) &&
  aNg p (dR2 s agx a w l) (dR3 s agx b u l) k y l e row.aaN
private theorem dSe{ε:ℕ}(ha:1096*k<y)(hb:y≤1096*l)
  (he:0<e)(ht:aNg p m n k y l e ε=true):
  ∃μ:ℚ,0<μ∧Angle k l e ε y μ (y/1096)∧aal p m n k μ (y/1096):=by
 let R:=p*y*y-1096*(1096*(m+n)+n*y)
 let B:=39*1096*m*47205*y*y+1
 let P:=47205*e
 let W:=(38*y+40*(1096*k))*(y-1096*k)
 have hall:B≤R*W∧ε*B≤R*P*(78*(1096*l)) ∧
   (ε*B-R*P*(76*y+2*(1096*k)))^2≤152*R*P^2*(R*W-B):=
  of_decide_eq_true ht
 obtain⟨h₀,hl,h₁⟩:=hall
 have hB:0<B:=Nat.succ_pos _
 have hRW:0<R*W:=hB.trans_le h₀
 have hR:=Nat.pos_of_mul_pos_right hRW
 have hW:=Nat.pos_of_mul_pos_left hRW
 have h₀':(B:ℚ)≤R*W:=by exact_mod_cast h₀
 have h₁':(ε:ℚ)*B≤R*P*(76*y+2*(1096*k)) ∨
   ((ε:ℚ)*B-R*P*(76*y+2*(1096*k)))^2≤152*R*(P:ℚ)^2*(R*W-B):=by
  rcases le_total (ε*B) (R*P*(76*y+2*(1096*k))) with hh|hh
  · exact Or.inl (by exact_mod_cast hh)
  right
  have hh':=(Nat.cast_le (α:=ℚ)).mpr h₁
  rw[Nat.cast_pow,Nat.cast_sub hh,Nat.cast_mul _ (R*W-B),Nat.cast_sub h₀] at hh'
  push_cast at hh'
  exact hh'
 have heq:(W:ℚ)=aL6 (1096*k) y:=by
  unfold W aL6
  rw[Nat.cast_mul,Nat.cast_sub ha.le]
  push_cast
  rfl
 let μ:=(1096:ℚ)*B/(47205*R*W)
 have hw:0<(W:ℚ):=by exact_mod_cast hW
 have hr:0<(R:ℚ):=by exact_mod_cast hR
 have hμ:0<μ:=by unfold μ;positivity
 have hsmall:μ≤1/40:=by
  apply(div_le_iff₀ (show 0<(47205:ℚ)*R*W by positivity)).mpr
  linarith only[h₀',(show 0≤(B:ℚ) by positivity)]
 have hpay:μ*aL6 (1096*k) y=1096*(B:ℚ)/(47205*R):=by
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
 refine dSv ht hr (by exact_mod_cast hB) hsmall hpay ?_ ?_
 · unfold R at hR ⊢
   rw[Nat.cast_sub (show 1096*(1096*(m+n)+n*y)≤p*y*y by omega)]
   push_cast
   rfl
 · unfold B;push_cast;ring
theorem dSa(h:cfE s agx row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:2≤s):
  ∃μ τ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧Angle k l e row.aaN y μ τ ∧
   aaf.bnW l k μ τ (bGg.charge s agx a w) (bGg.charge s agx (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[cfE,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hk,ha,hb⟩,h⟩:=h
 have hτ:(k:ℚ)<y/1096:=by
  have ha':(1096:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 have hb':(y:ℚ)≤1096*l:=by exact_mod_cast hb
 obtain⟨μ,hμ,hall,hq⟩:=dSe ha hb he h
 exact⟨μ,y/1096,hμ,hk,hτ,by linarith,hall,abe ok hl hμ hk hτ hq⟩
end aaa.aap.dRY
end
end
end
section
/- Based on middle_check’s SlideSelect19 and DirectSelect18 with the extended degree estimate. -/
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
theorem bGv{s₀ agx:ℕ}(hs₀:2≤s₀)
  (hm:∀v:K→abn Φ,(∀z∈I₀,Local (v z) φ.toRingHom (J z))→ bGg.bGb φ I₀ v s₀ agx)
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
  (hnode:dRY.cfE s₀ agx row b u₁ a w l e p k n=true)(hd':d≤1096)
  (hsl:∀z∈I₀,∃Δ:ℕ,∀i' j':ℕ,
   (47205+row.aaN*Δ)*j'+d*i'≤n+e*Δ→h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=dSg hh g hφ hf ok.positive ok.bn4 he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,hμ,hk₀,hk',hτ,hangle,htoll⟩:=dRY.dSa hnode he' hl hs₀
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧ν≤1/40 ∧
   cfA.bGG μ τ k≤arf ν σ l k∧afy φ (J z) ν σ (algebraMap E Φ (ζ z)) h:=by
  intro z hz
  obtain⟨Δ,hΔ⟩:=hsl z hz
  obtain⟨ν,σ,hν,hτσ,hσ,h₁,h₂,h₃⟩:=hangle Δ
  refine⟨ν,σ,hν,hτσ,hσ,h₃,?_⟩
  intro i' j' hij
  have hσ':0<σ:=(lt_of_le_of_lt (Nat.cast_nonneg _) hk').trans_le hτσ
  have h₄:=cfA.threshold hν hσ' h₁ h₂ (by exact_mod_cast hd':(d:ℚ)≤1096) hij
  exact hΔ i' j' (by exact_mod_cast h₄)
 have hsum:=hSet.dSk (hm v hSet.points) hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans Dp) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ ν hν f hfx hder hcopies hne=>
   (hSet.points z hzi).aOa (isAlgebraic_algebraMap _) hν (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
 exact ad3.not_ge (hsum.trans htoll)
end ai6
end aaa.aap
end
end
section
/-! Adapts BrVault19 using the extended leading coefficient estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
noncomputable section
namespace aaa.aap.bGi
open adI aab
variable{b u g p i j:ℕ}{row:ai8}
def test(dep σ agx:ℕ)(o:aiH)(row:ai8)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (dRY.cfE σ agx row b u a w l e p)
  (fun k=>(l-k)*bFZ.deO b u a w (k+1) dep)
  (ai6.initial a w b u l) l (ai5.last 6 row.q u w)
end aaa.aap.bGi
end
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 bGi
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:aiH}{row:ai8}
variable{q trim:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:ahI k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:ahJ k →ₗ[k] ahJ k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{χ:ι→ℕ}{r t:ℕ}{fee:a4v}
variable{dep σ agx:ℕ}
theorem bGy{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:ajz k)(abw:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3)(hdeep:bFZ.bF0 φ δ₀ dep)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)(hcheck:test dep σ agx o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,dRY.cfE σ agx row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=cfD hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.aay.1
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.aay.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 have htest:dRY.cfE σ agx row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  simp only[dRY.cfE,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine bnF.trimmed (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[dRY.cfE,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
   have hh':=bFZ.deN hφ hr hn hd hg hdeep hx hse
    (by rwa[ajn]) (by rwa[ajo])
    abw h₂ h₃ hi hl hsm hs hbad
   rwa[ajn,ajo] at hh'
 intro h h₀ hz
 by_contra hbad
 rw[mul_assoc] at hsm
 have hv₀:=ai7.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
 exact ai5.ajb (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
  (by simpa only[ai5.many,lt_self_iff_false,false_and,ite_false] using hv₀)
end aaa.aap.bF8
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
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
namespace bF8
open bGi
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
variable{dep σ agx:ℕ}
theorem dSn{χ:I→ℕ}{fee:a4v}
  (τ:bF6 ρ fam D S)
  (hσ:2≤σ)
  (hmint:∀v:K→Gauge.abn Φ,(∀z∈I₀,Gauge.Local (v z) φ.toRingHom (jets z)) →
   bGg.bGb φ I₀ v σ agx)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets)(hR:aeU k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdg:3≤(toE H).degreeOf 3)(hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep)(hhz:row.aaN=2)
  (hbh:H.totalDegree≤42)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep σ agx o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt Dp)
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=bGy hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.afN _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.bGv (ρ:=ρ) hσ hmint h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact bGx τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end bF8
end aaa.aap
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
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
namespace bF8
open bGi
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
variable{dep σ agx:ℕ}
def dRZ(dep σ agx b u L h n s U r p:ℕ)(row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  bGi.test dep σ agx o row b u a w l e p=true ∧
  aji b u a w l m e r t L h n o.cap s U fee
def dSh(b u σ:ℕ):=
 (118040^2*aaq.mv b u (ajL b u) ((σ+2)^2) (8*(σ+1)+2)+719)/720
theorem dSi(b u σ:ℕ):
  ajI b u ((σ+2)^2) (8*(σ+1)+2)≤(dSh b u σ:ℚ):=by
 let q:=aaq.mv b u (ajL b u) ((σ+2)^2) (8*(σ+1)+2)
 have h:118040^2*(q:ℚ)≤720*(dSh b u σ:ℚ):=by
  exact_mod_cast (show 118040^2*q≤720*dSh b u σ by unfold dSh q;omega)
 unfold q at h
 rw[aaq.ajK (show 33*ajQ u≤ajL b u from le_max_left ..)] at h
 unfold ajI
 linarith only[h]
theorem bGw{P Q:MvPolynomial Coord E}{b u m:ℕ}
  (h:Full fam jets P b u I₀)(g:bGa k fam jets)
  (hn:¬P∣Q)(hQ₀:Q.totalDegree≤(σ+2)^2)
  (hQ₁:weightedTotalDegree Fin.val Q≤8*(σ+1)+2)
  (hh:dSh b u σ+m<(aeZ P jets I₀).card):
  m<(ajR P Q jets I₀).card:=by
 let U:=(aeZ P jets I₀).filter fun z=>eval (jets z) Q=0
 have hu:U.card≤dSh b u σ:=by
  by_cases he:U.Nonempty
  · have hi:U⊆I₀:=(filter_subset ..).trans (filter_subset ..)
    apply(Nat.cast_le (α:=ℚ)).mp
    refine le_trans ?_ (dSi b u σ)
    exact(h.restrict hi he).ajG g.toMidSetup (aCi.mpr ⟨hQ₀,hQ₁⟩)
     hn (fun z hz=>(mem_filter.mp hz).2)
  rw[not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _
 have hv:U.card+(ajR P Q jets I₀).card=(aeZ P jets I₀).card:=
  card_filter_add_card_filter_not (s:=aeZ P jets I₀) (fun z=>eval (jets z) Q=0)
 omega
def bGj(dep σ agx b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) (dSh b u σ) ∧
  dRZ dep σ agx b u L h n s U r p row ∧
  row.q=u∧row.aaN=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable{mult top:ℕ}
variable{χ:I→ℕ}{N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem dSp[IsAlgClosed k][CharP Φ 2130706433]{extra steps limit:ℕ}
  (hσ:2≤σ)(hσ₀:σ≤96)(ticket:bGk (σ+1) σ 1 agx extra steps limit)
  (hsmall:bGg.Small k φ δ₀ σ)(fit:adI.ajh fam 132167)
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N)(g:bGa k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:3≤(toE H).degreeOf 3)(hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep)(hbh:H.totalDegree≤42)(hu:0<Raw.index H)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r)(hmark:bF7 ρ fam χ n)
  (hplans:bGj dep σ agx H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 obtain⟨Q,hQ,hQ₀,hQ₁,hmint⟩:=bGg.bGn hsmall g fit hφ hsep hd hσ hσ₀ ticket
 have hv:=bGw hh.full g (mt (hφ Q).mpr hQ) hQ₀ hQ₁
  (hc'.regular hh.full g.toMidSetup hh.aaS)
 have hs:ajR (toE H) Q jets (akt fam jets H)⊆akt fam jets H:=
  (filter_subset ..).trans (filter_subset ..)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  by rw[zero_add];exact(Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans Dp ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hweight:abo Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:bGe (toE H) g.d jets T row.s row.t:=by
  exact bGe.agv (g.afc h'.inside) h'.afN he hl
   (hok.positive.trans hok.bn4) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 have hms:=hmint h' (fun z hz=>(mem_filter.mp (hT hz)).2) he
  ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hR
 exact dSn τ hσ hms hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
end
section
/-! Three geometric prices when no small graph is available. The branch
at weight three uses the auxiliary dimensions from BrDeep19 scaled by 3/2. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
variable{a b u w m l d j r σ k:ℕ}
def dSu(u w m:ℕ):=max 1 (u*(u*(w+3)-9*m))
def dSr(b u a w m d:ℕ):=
 max (dSu u w m+1) (u^2*(a+3)+9*b*m-(3+3*d)*u*m)
def dSt(b u a w m d:ℕ):=
 let A:=dSr b u a w m d
 let W:=dSu u w m
 (slope b u A W (a+3) (w+3)-m*aaK d 3 A W)^3/(216*volume b u A W^2)
theorem Limit.dSs(h:Limit b u d 3 m a w r)(hu:0<u):
  r≤dSt b u a w m d:=by
 let W:=dSu u w m
 let A:=dSr b u a w m d
 have hw:0<W:=lt_of_lt_of_le (by decide:0<1) (le_max_left _ _)
 have ha:W<A:=Nat.lt_of_succ_le (le_max_left _ _)
 have h₁:11*u*W^3<18*u*A*W^2:=by
  rw[pow_succ W 2]
  have hx:=Nat.mul_lt_mul_of_pos_right ha (show 0<11*u*W^2 by positivity)
  have hy:=Nat.mul_le_mul_right (u*A*W^2) (by decide:11≤18)
  nlinarith only[hx,hy]
 have hv:0<volume b u A W:=Nat.sub_pos_of_lt (h₁.trans_le (Nat.le_add_right _ _))
 apply(Nat.le_div_iff_mul_le (show 0<216*volume b u A W^2 by positivity)).mpr
 convert h A W hw ha using 1
 ring
def aQI(σ d u r:ℕ):=max d (σ+2-u/3*r)
def dR8(σ d u:ℕ):=(σ+1-d)/(u/3)+1
def dSc(F:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>max (dSc F n) (F (n+1))
theorem dSd(F:ℕ→ℕ)(h:0<r)(h₁:r≤k):F r≤dSc F k:=by
 induction k with
 | zero=>omega
 | succ k ih=>
  rw[dSc]
  rcases h₁.eq_or_lt with h₂|h₂
  · rw[h₂];exact le_max_right _ _
  exact le_max_of_le_left (ih (by omega))
def lookup(b u a w m l d σ r:ℕ):=
 (l+1-r*m)*deQ b u a w m (aQI σ d u r) 2
def dSm(b u a w m l d σ:ℕ):=
 max ((l+1-m)*max (dSt b u a w m d) (deJ b u a w m))
  (dSc (lookup b u a w m l d σ) (dR8 σ d u))
theorem shrink(hu:3≤u)(rd:d≤j)(hj:σ+2≤j+u/3*r):
  aQI σ d u (min r (dR8 σ d u))≤j:=by
 unfold aQI dR8
 refine max_le rd ?_
 by_cases h:r≤(σ+1-d)/(u/3)+1
 · rw[min_eq_left h];omega
 rw[min_eq_right (by omega)]
 have hh:σ+1-d<u/3*((σ+1-d)/(u/3)+1):=
  (Nat.div_lt_iff_lt_mul (by omega:0<u/3)).mp (Nat.lt_succ_self _) |>.trans_eq (mul_comm ..)
 omega
end aaa.aab.bFZ
end
end
section
/-! A common stationary divisor supplies a short graph unless
the principal equation pays one of the three prices in StemLimit19. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7 Raw adI
open aae abk.Geometry abk.agR Plane Plane.bcB abm Gauge aaf
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][CharP Φ 2130706433]
  {φ:Four E →ₐ[E] Φ}{H R:ahI k}{x:Coord→E}
  {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
  {f:Φ[X]}{P:Polynomial (Three E)}
  {a b u w m l d j r σ k₀ i h n:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable[Fact (Irreducible f)]
theorem dR0(hsmall:¬ bGg.Small k φ δ σ)(hs:σ≤96)
  (hh:Atom R H)(hp:principal φ (toE H))(hr:0<H.degreeOf 3)
  (hu:H.degreeOf 3≤u/3)
  (hm:f.Monic)(hz:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hP:de0 φ f P (H.degreeOf 3))
  (hw:MvPolynomial.weightedTotalDegree Fin.val (carry (bcW E f) P)≤2)
  (hpay:H.degreeOf 3*n+(w/3)*altitude h H≤1100000000*m)(hpos:0<m)
  (hdiv:∃g∈aGB k l a w h n,project k φ g≠0∧f^m∣project k φ g):
  σ+2≤(carry (bcW E f) P).totalDegree+u/3*f.natDegree:=by
 by_contra! h
 have hsize:=hP.upper.trans (Nat.mul_le_mul_right f.natDegree hu)
 have hx:P.natDegree<2130706433:=by omega
 obtain⟨g,hg,hg₀,hg₁⟩:=hdiv
 obtain⟨F,c,hc,he,hF⟩:=hP.dSb hh hp hr hx hg hg₀ hg₁ hpos
 have ht:=bcY hm hi
 obtain⟨hF',hd,hD,hW⟩:=bGg.scale hP hc he
  (fun j=>bcO (P:=P) ht j) (bGg.dR6 ht hw)
 refine hsmall ⟨f,inferInstance,F,_,_,_,hF',hm,hz,hi,hD,hW,by omega,hF.trans ?_⟩
 exact Nat.div_le_of_le_mul (by rwa[mul_comm m 1100000000])
theorem dSo
  (hsmall:¬ bGg.Small k φ δ σ)(hσ:σ≤96)
  (hh:Atom R H)(hp:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 (toE H))≠0)
  (hdeep:bF0 φ δ d)
  (hx:MvPolynomial.eval x (toE H)=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 (toE H))≠0)
  (hu:3≤Raw.index H)(hr:0<H.degreeOf 3)
  (hub:H.degreeOf 3≤Raw.index H/3)
  (hm:f.Monic)(hz:ab0 δ f=0)(hi:Transcendental (base φ 2) (f.coeff i))
  (hpay:H.degreeOf 3*n+(w/3)*altitude h H≤1100000000*m)(hpos:0<m)
  (hdiv:∃g∈aGB k l a w h n,project k φ g≠0∧f^m∣project k φ g):
  (l+1-f.natDegree*m)*rows φ (f^m) a w ≤
    dSm H.totalDegree (Raw.index H) a w m l d σ:=by
 have hdeg:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[MvPolynomial.degreeOf,MvPolynomial.degreeOf,
   MvPolynomial.degrees_map_of_injective _ (IsFractionRing.injective ..)]
 obtain⟨P,hP⟩:=de7 hp hf hn hdeg hr hm
 let τ:=MvPolynomial.aeval (R:=bcD E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 have ht':=bcY hm hi
 let F:=carry (bcW E f) P
 have hF:F≠0∧ ∀Q,τ Q=0↔F∣Q:=de1 hτ ht' hP
 have he:1≤F.degreeOf 2:=by
  by_contra! hx'
  apply hP.prime.ne_zero
  apply bdn hp hn (bcZ hm hi) ((hP.afN _).mpr (dvd_refl _))
  intro j
  apply Nat.eq_zero_of_le_zero
  exact(bcI (P:=P) ht' j 2).trans (by change F.degreeOf 2≤0;omega)
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (bcZ hm hi)
 have hh':(toE H)≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=c6S F
 have hu':0<Raw.index H:=by omega
 have hn':=(Fact.out:Irreducible f).natDegree_pos
 have hmul:l+1-f.natDegree*m≤l+1-m:=Nat.sub_le_sub_left
  (Nat.le_mul_of_pos_left m hn') _
 have hrole (d' j':ℕ) (hd':d'≤F.totalDegree)
   (hj':j'≤MvPolynomial.weightedTotalDegree Fin.val F):
   Limit H.totalDegree (Raw.index H) d' j' m a w (rows φ (f^m) a w):=by
  rw[←ajn (E:=E),←ajo (E:=E)]
  exact c6M hp hh' hf hx hs ht hτ hF.1 hF.2 hd' hj'
 unfold dSm
 by_cases hg':F.degreeOf 2=1
 · rcases hdeep hm hz hi hτ hF hg' with h₁|h₁
   · by_cases h₃:3≤MvPolynomial.weightedTotalDegree Fin.val F
     · refine le_max_of_le_left (Nat.mul_le_mul hmul (le_max_of_le_left ?_))
       exact(hrole d 3 h₁ h₃).dSs hu'
     let t:=min f.natDegree (dR8 σ d (Raw.index H))
     have ht₀:0<t:=lt_min hn' (Nat.succ_pos _)
     have hcut:=dR0 hsmall hσ hh hp hr hub hm hz hi hP
      (show MvPolynomial.weightedTotalDegree Fin.val F≤2 by omega) hpay hpos hdiv
     have ha:=shrink hu h₁ hcut
     apply le_max_of_le_right
     refine le_trans ?_ (dSd _ ht₀ (min_le_right ..))
     exact Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_right m (min_le_left ..)) _)
      ((hrole _ 2 ha (by omega)).deP hu')
   refine le_max_of_le_left (Nat.mul_le_mul hmul (le_max_of_le_right ?_))
   exact(hrole 2 4 h₁.1 h₁.2).deI hu'
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 refine le_max_of_le_left (Nat.mul_le_mul hmul (le_max_of_le_right ?_))
 exact(hrole 2 4 (by omega) (by omega)).deI hu'
end aaa.aab.bFZ
end
end
section
/-! Retain an actual coefficient lift in FluxClear18 before applying the
common divisor estimate in BrDeep19. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7 Raw adI
open aae abk.Geometry abk.agR Plane Plane.bcB abm Gauge aaf
open scoped Classical
local notation "Coord" => Fin 4
variable{K E Φ:Type} [Field K][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial K) E][IsFractionRing (Polynomial K) E]
  {φ:Four E →ₐ[E] Φ}{H R:ahI K}{x:Coord→E}
  {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
  {V:Submodule E (Polynomial Φ)}
  {a b u w m l d j r σ k i h n:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial K) E)
def Witness(K:Type)[Field K][Algebra (Polynomial K) E](φ:Four E →ₐ[E] Φ)
  (l a w h n:ℕ)(V:Submodule E (Polynomial Φ)):Prop:=
 (∃P∈V,P≠0)→ ∃g∈aGB K l a w h n,project K φ g∈V∧project K φ g≠0
def dSl(b u a w l k d σ:ℕ):=
 if 5*(357679*a)+(w/3)*10000000≤1100000000*(k+1)
  then dSm b u a w (k+1) l d σ
  else (l-k)*deO b u a w (k+1) d
theorem dR9[Infinite E][CharP Φ 2130706433]
  (hsmall:¬ bGg.Small K φ δ σ)(hσ:σ≤96)
  (hh:Atom R H)(hp:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ)
  (hdeep:bF0 φ δ d)(hx:MvPolynomial.eval x (toE H)=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42)(hu:3≤Raw.index H)(hu':Raw.index H≤17)
  (hr:0<H.degreeOf 3)(hub:H.degreeOf 3≤Raw.index H/3)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:Raw.index H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hcap:n≤357679*a)(hL:altitude h H≤10000000)
  (hv:V≤afq φ l a w (w+1))(hwit:Witness K φ l a w h n V)
  (hbad:∀P∈V,P≠0→ ¬Gauge.agQ E δ P k):
  finrank E V≤dSl H.totalDegree (Raw.index H) a w l k d σ:=by
 have hb₀:=ajn (E:=E) H
 have hu₀:=ajo (E:=E) H
 unfold dSl
 split
 case isFalse=>
  have hg:0<(toE H).degreeOf 3:=by
   rwa[MvPolynomial.degreeOf,MvPolynomial.degrees_map_of_injective _ (IsFractionRing.injective ..)]
  have h₁:=deN hp hf hn hd hg hdeep hx hs
   (by rwa[hb₀]) (by rw[hu₀];omega) ha (by rwa[hb₀]) (by rwa[hu₀]) hk hl
   (by rwa[hb₀]) hv hbad
  rwa[hb₀,hu₀] at h₁
 rename_i hpay
 have hcharge:H.degreeOf 3*n+(w/3)*altitude h H≤1100000000*(k+1):=
  (Nat.add_le_add (Nat.mul_le_mul (by omega:H.degreeOf 3≤5) hcap)
   (Nat.mul_le_mul_left _ hL)).trans hpay
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 have hl' (P) (hP:P∈V):natDegree P≤l:=(ag5.mp (hv hP)).1
 by_cases hv':∃P∈V,P≠0
 · obtain⟨P,hP,hz,hdiv⟩:=common hk (show l<2130706433 by omega) hl' hv'
   have hu₁:=hbad P hP hz
   unfold agQ at hu₁
   push Not at hu₁
   obtain⟨f,hf',he,hm,i,hi⟩:=hu₁
   obtain⟨hir,hm',_⟩:=good hz hf'
   letI:Fact (Irreducible f):=⟨hir⟩
   have hd':δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
   have ht':Transcendental (base φ 2) (f.coeff i):=fun ha'=>
    hi (agV hp hf hn hd (by rw[hb₀];omega)
     (ag7 hf hz hf' (hv hP) i) (agX hf') (by rw[hb₀];nlinarith) ha' hd')
   have ht₂:f.natDegree*(k+1)-1<(f^(k+1)).natDegree:=by
    rw[natDegree_pow,mul_comm (k+1)]
    have h₀:=Irreducible.natDegree_pos hir
    exact Nat.sub_lt (by positivity) Dp
   have hleader:=c6L (Q:=face φ a w) ht₂ hl' (hdiv f hf' hm)
    (fun P hP=>(ag5.mp (hv hP)).2)
   obtain⟨g,hg,hv₀,hg₀⟩:=hwit hv'
   rw[show l-(f.natDegree*(k+1)-1)=l+1-f.natDegree*(k+1) by
    have h₀:=Irreducible.natDegree_pos hir
    have h₁:0<f.natDegree*(k+1):=by positivity
    omega] at hleader
   exact hleader.trans (dSo hsmall hσ hh hp hf hn hdeep hx hs hu hr hub hm' he ht'
    hcharge (Nat.succ_pos _) ⟨g,hg,hg₀,hdiv f hf' hm _ hv₀⟩)
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end aaa.aab.bFZ
end
namespace aaa.aap.bnF
open Finset Module adI aab Biv Raw aaf
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:ahI k}{D:Polynomial k}
  {π:ahJ k →ₗ[k] ahJ k}{pin msg:ι→k}{μ:ι→ℕ}
  {o:aiH}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
  {a w b l t d n y:ℕ}
set_option backward.isDefEq.respectTransparency false
theorem dSw
  (hr:finrank E (afq φ l a w (w+1))≤b)
  (htest:ai9.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤afq φ l a w (w+1) →
    bFZ.Witness k φ l a w d n U→(∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈afq φ l a w (w+1),h≠0→ P t h)
  (hp:c6Y.dRW φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈ajy φ pin msg μ H D π l a w d n y,
   h∈afq φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>ajy φ pin msg μ H D π l a w d n r
 have hw:Antitone W:=by
  intro i j hij
  exact aLn hij
 have hle (r:ℕ):W r≤afq φ l a w (w+1):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact ahQ φ (ajv (ajl hh.1))
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[ai9.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,ad3⟩:=htest
 by_contra! hbad
 have hwitness (r:ℕ):bFZ.Witness k φ l a w d n (W r):=by
  rintro ⟨P,hP,hz⟩
  by_contra! he
  apply hz
  have hle':W r≤ ⊥ := by
   refine Submodule.span_le.mpr ?_
   rintro _ ⟨g,hg,rfl⟩
   exact(he _ (ajl hg.1) (aKv hg))
  exact(hle' hP)
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (hwitness y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(ai9.integrate hfin hw hi hpath hc).2.trans ad3
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ _
   letI:=hfin r
   exact Submodule.finrank_mono hu
 intro h hh h₀
 by_contra hn
 exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)
end aaa.aap.bnF
end
section
/-! Adapts BrVault19 using the extended leading coefficient estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
noncomputable section
namespace aaa.aap.bGh
open adI aab
variable{b u g p i j:ℕ}{row:ai8}
def test(dep σ:ℕ)(o:aiH)(row:ai8)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (dRX.cfE row b u a w l e p)
  (fun k=>bFZ.dSl b u a w l k dep σ)
  (ai6.initial a w b u l) l (ai5.last 6 row.q u w)
end aaa.aap.bGh
end
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 bGh
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:aiH}{row:ai8}
variable{q trim:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:ahI k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:ahJ k →ₗ[k] ahJ k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{χ:ι→ℕ}{r t:ℕ}{fee:a4v}
variable{dep σ:ℕ}
theorem bGo{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hσ:σ≤96)(hsmall₀:¬ bGg.Small k φ δ₀ σ)(hmA:m≤2*a)
  (hlimit:altitude (131071+D.natDegree) H≤10000000)
  (hτ:D.natDegree≤1096)(hu₀:3≤Raw.index H)(hu₁:Raw.index H≤17)
  (S:ajz k)(abw:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3)(hdeep:bFZ.bF0 φ δ₀ dep)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)(hcheck:test dep σ o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,dRX.cfE row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=cfD hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.aay.1
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.aay.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 have htest:dRX.cfE row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  simp only[dRX.cfE,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine bnF.dSw (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
 · intro i y hnode S hs hwit hbad
   have hi:0< i:=by
    simp only[dRX.cfE,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
   have hr₀:0<H.degreeOf 3:=by
    rwa[degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hg
   have hu₂:H.degreeOf 3≤Raw.index H/3:=by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro t ht
    have h₀:adI.ord t≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) ht
    rw[adI.ad8] at h₀
    omega
   refine bFZ.dR9 hsmall₀ hσ hh hφ hr hn hd hdeep hx hse hb' hu₀ hu₁ hr₀ hu₂
    abw hM.aay.1 hM.aay.2.1 hi hl hc' ?_ hlimit hs hwit hbad
   unfold ajr
   have h₀:=Nat.mul_le_mul_right 178276 hmA
   have h₁:=Nat.mul_le_mul_right a hτ
   omega
 intro h h₀ hz
 by_contra hbad
 rw[mul_assoc] at hsm
 have hv₀:=ai7.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
 exact ai5.ajb (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
  (by simpa only[ai5.many,lt_self_iff_false,false_and,ite_false] using hv₀)
end aaa.aap.bF8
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
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
namespace bF8
open bGh
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
variable{dep σ:ℕ}
theorem dR4{χ:I→ℕ}{fee:a4v}
  (τ:bF6 ρ fam D S)
  (hσ:σ≤96)(hsmall₀:¬ bGg.Small k φ δ₀ σ)(hmA:m≤2*a)
  (hlimit:altitude (131071+D.natDegree) H≤10000000)
  (hu₁:Raw.index H≤17)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets)(hR:aeU k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdg:3≤(toE H).degreeOf 3)(hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep)(hhz:row.aaN=2)
  (hbh:H.totalDegree≤42)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep σ o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt Dp)
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=bGo hA τ.positive hσ hsmall₀ hmA hlimit τ.anE h.low hu₁ S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.afN _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.bGu (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact bGx τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end bF8
end aaa.aap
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
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
namespace bF8
open bGh
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
variable{dep σ:ℕ}
def dRV(dep σ b u L h n s U r p:ℕ)(row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  bGh.test dep σ o row b u a w l e p=true∧m≤2*a ∧
  aji b u a w l m e r t L h n o.cap s U fee
def bF3(dep σ b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) 0 ∧
  dRV dep σ b u L h n s U r p row ∧
  row.q=u∧row.aaN=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable{mult top:ℕ}
variable{χ:I→ℕ}{N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem dR5
    (hσ : σ≤96) (hsmall₀ : ¬ bGg.Small k φ δ₀ σ) (hu₁ : Raw.index H ≤17)
    (τ : bF6 ρ fam D S)
    (hh : Raw.Rich fam jets R H N) (g : bGa k fam jets)
    (hφ : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hd : aeO φ (toE H) g.d δ₀)
    (hdg : 3 ≤ (toE H).degreeOf 3) (hub : (toE H).degreeOf 3 ≤ 5)
    (hdeep : bFZ.bF0 φ δ₀ dep) (hbh : H.totalDegree≤42) (hu : 0 < Raw.index H)
    (hμ : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (hχ : ∀ i,χ i≤r) (hmark : bF7 ρ fam χ n)
    (hplans : bF3 dep σ H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
      D.natDegree n (∑ i,μ i) (∑ i,χ i) r)
    (hj : j≤10000000)
    (hh₁ : altitude (131071+D.natDegree) H ≤ j) : False := by
  obtain ⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hmA,hfund⟩,hq,hz,hs',ht'⟩ := hplans
  have hv := hc'.regular hh.full g.toMidSetup hh.aaS
  have hs : active ⊆ akt fam jets H := filter_subset ..
  obtain ⟨T,hT,hcard,hmark'⟩ := hmark _ (hs.trans hh.full.inside) _ hv
  have hv' : 0+1000000*(p+4)<T.card :=
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide : 0<1000000)) 0).trans_le hcard
  have ht := hc.aaS.trans_lt hv'
  have h' := hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans Dp ht))
  have hR : aeU k (toE H) :=
    (aze (E:=E) (aFw.mp hh₁)).short (hj.trans Dp) ((ajn H).le.trans hh.full.small)
  have he : ∀ z∈T,eval (jets z) (pderiv 3 (toE H))≠0 :=
    fun _ hz => (mem_filter.mp (hT hz)).2
  have hweight : abo Fin.val (Raw.index H) (toE H) := Finset.sup_le_iff.mp h'.index.le
  have hl : Law (toE H) 3 H.totalDegree (Raw.index H) :=
    ⟨h'.degree.le,hweight,fun i _ => by omega⟩
  have hrun : bGe (toE H) g.d jets T row.s row.t := by
    exact bGe.agv (g.afc h'.inside) h'.afN he hl
      (hok.positive.trans hok.bn4) hs' ht'
  rw [zero_add] at hv'
  have hQ : width (toE H) ≤ row.q := hq.symm ▸ (ahg _).trans hh.full.index.le
  exact dR4 τ hσ hsmall₀ hmA (hh₁.trans hj) hu₁ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide : 1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa [zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
    hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
end
section
/-! The BrInvoice19 window argument with RidgeLedger19 nodes. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bCJ
open bGf
variable{dep σ agx:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
def bGd(dep σ agx b u N L h n s U r:ℕ):=
 if agx=0 then bF3 dep σ b u N L h n s U r else bGj dep σ agx b u N L h n s U r
def aj0(dep σ agx b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>bGd dep σ agx b u N L h x s U r)
def check(dep σ agx b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 (if agx=0 then bGh.test dep σ pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
   decide (pack.v.m≤2*pack.v.a)
  else bGi.test dep σ agx pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p) &&
  pack.v.check b u i j m n r pack.o.cap z
def dFM(σ agx b u N p:ℕ):=
 agx≠0→720*(dSh b u σ+1000000*(p+1+4))+ajM b u≤720*N
instance:Decidable (dFM σ agx b u N p):=by unfold dFM;infer_instance
theorem buy(h:cfA.Info 2 1 u b u N p row)(hg₀:dFM σ agx b u N p)(pack:Bundle)
  (ht:check dep σ agx b u r i j m n p row z pack=true):aj0 dep σ agx b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[check,Bool.and_eq_true] at ht
 have hv:=cff.cfu ht.2 hf hh hl hr hm hn hd hg
 have h₃:=ht.1
 unfold bGd
 split
 · rename_i hpr
   rw[if_pos hpr,Bool.and_eq_true,decide_eq_true_eq] at h₃
   exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,h₃.1,h₃.2,hv⟩,he.1,he.2.2⟩
 rename_i hpr
 rw[if_neg hpr] at h₃
 have hl:ajA b u N (p+1) (dSh b u σ):=by
  have hle:=Nat.add_le_add_right (Nat.zero_le (dSh b u σ)) (1000000*(p+1+4))
  exact⟨hg₀ hpr,h₂.aaS.trans hle,h₂.smooth.trans hle,h₂.limit⟩
 exact⟨p,row,ok,h₁,hl,⟨_,_,_,_,_,_,_,_,h₃,hv⟩,he.1,he.2.2⟩
theorem aj0.bHP(h₁:aj0 dep σ agx b u N r i k m n z)(h₂:aj0 dep σ agx b u N r (k+1) j m n z):
  aj0 dep σ agx b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem aj0.b4F(h₁:aj0 dep σ agx b u N r i j m k z)(h₂:aj0 dep σ agx b u N r i j (k+1) n z):
  aj0 dep σ agx b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
def cfs(dep σ agx:ℕ){k:Type} [Field k](ρ:K →+* k)(fam:Family)(b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  bGd dep σ agx b u W L h n s (∑i,χ i) r
def Low(dep σ agx b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs dep σ agx ρ fam b u W (altitude (131071+h) H) h (∑i,μ i)
theorem Low.glue(hl:Low dep σ agx b u W i L)(hr:Low dep σ agx b u W (L+1) j):Low dep σ agx b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem cfv(p:aj0 dep σ agx b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low dep σ agx b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have hsum: ∑r,μ r≤262144*(b+u):=by
  calc
   _≤ ∑_r:I,(b+u):=sum_le_sum fun r _=>
    (aHV ha (hm r).divides).trans (by omega)
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 refine⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,?_⟩
 apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact aFu _ ha.prime.ne_zero
 simp[Rule.aMy,hsum]
theorem bIM(hu₁:u≤17)(hb₁:b≤42)
  (cost:j≤10000000)(hs:2≤σ)(hs':σ≤96)(hp:agx≠0)
  {extra steps limit:ℕ}(ticket:bGk (σ+1) σ 1 agx extra steps limit)
  (hc:Low dep σ agx b u (1000000000000*q) (131962*b) j)
  (hf₀:Low dep σ 0 b u (1000000000000*q) (131962*b) j):
  bCH.cfp dep b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ _ hdeg hdep
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 have ub:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 by_cases he:bGg.Small k φ δ σ
 · obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hc k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.anE hi hj
   rw[bGd,if_neg hp] at hpay
   exact dSp hs hs' ticket he fit τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
    hh hχ hmark hpay (cost.trans Dp) hj
 obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hf₀ k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.anE hi hj
 rw[bGd,if_pos rfl] at hpay
 exact dR5 hs' he hu₁ τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
  hh hχ hmark hpay cost hj
variable{f:dFG}
def dLS(dep σ agx b u j:ℕ)(f:dFG):ℕ→dFH→Bool
 | _,[]=>false
 | i,t :: adu=>
  check dep σ agx b u 0 i t.1 0 0 f.p (f.dFX 2 1 u b u) (dSf b u) t.2 &&
   if adu.isEmpty then decide (t.1=j) else dLS dep σ agx b u j f (t.1+1) adu
theorem cover{xs:dFH}(h:f.dFW 2 1 u b u N=true)
  (hg:dFM σ agx b u N f.p)(hx:dLS dep σ agx b u j f i xs=true):
  aj0 dep σ agx b u N 0 i j 0 0 (dSf b u):=by
 induction xs generalizing i with
 | nil=>simp[dLS] at hx
 | cons t adu ih=>
  rw[dLS,Bool.and_eq_true] at hx
  have ht:=buy (dFG.dFV h) hg t.2 hx.1
  split at hx
  · have he:t.1=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ht.bHP (ih hx.2)
theorem low(f:dFG)(xs:dFH)(h:f.dFW 2 1 u b u N=true)
  (hg:dFM σ agx b u N f.p)(hx:dLS dep σ agx b u j f i xs=true):Low dep σ agx b u N i j:=
 cfv (cover h hg hx)
end bCJ
end aaa.adI
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bF1.bGQ
open c5K ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
def qsg(P:Biv k):Prop:=Squarefree P∧2≤P.natDegree ∧
  ∀Q:Biv k,Q∣P→Irreducible Q→2≤Q.natDegree
theorem qsg.ne_zero(hp:qsg P):P≠0:=hp.1.ne_zero
theorem qsg.two(hp:qsg P):2≤P.natDegree:=hp.2.1
end aaa.bF1.bGQ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bF1.bGQ
open c5K ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
namespace qsg
theorem primitive(hp:qsg P):P.IsPrimitive:=by
 apply isPrimitive_iff_isUnit_of_C_dvd.mpr
 intro x hx
 by_contra h
 have h₀:(C x:Biv k)≠0:=ne_zero_of_dvd_ne_zero hp.ne_zero hx
 obtain⟨q,hq,hdiv⟩:=WfDvdMonoid.exists_irreducible_factor (isUnit_C.not.mpr h) h₀
 have hh:=hp.2.2 q (hdiv.trans hx) hq
 have he:=natDegree_le_of_dvd hdiv h₀
 rw[natDegree_C] at he
 omega
theorem gxv(hp:qsg P)(α β:k):
  level α β 4 P≤P.natDegree ∧
   (level α β 4 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0):=by
 have hn:∃i, ¬ (Polynomial.X-C α)∣(taylor (C β) P).coeff i:=by
  by_contra! h
  obtain⟨R,hR⟩:=(C_dvd_iff_dvd_coeff ..).mpr h
  have hx:C (Polynomial.X-C α)∣P:=by
   refine⟨taylor (-C β) R,?_⟩
   have ht:=congrArg (taylor (-C β)) hR
   rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
  have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp hp.primitive) _ hx)
  rw[natDegree_X_sub_C] at hh
  omega
 obtain⟨i,hi⟩:=hn
 have he:(taylor (C β) P).coeff i≠0:=fun h=>hi (by rw[h];exact dvd_zero _)
 have hl:i≤P.natDegree:=by
  rw[←natDegree_taylor P (C β)]
  exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
 have hz:rootMultiplicity α ((taylor (C β) P).coeff i)=0:=by
  by_contra! hn
  have hh:=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rw[pow_one] at hh
  exact hi hh
 have hv:=db3 he α 4
 refine⟨by omega,fun h=> ?_⟩
 have hq:(taylor (C β) P).coeff i=P.leadingCoeff:=by
  rw[show i=P.natDegree by omega,←natDegree_taylor P (C β),coeff_natDegree,leadingCoeff_taylor]
 rwa[hq] at hz
theorem cap(hp:qsg P)(α β:k):level α β 4 P≤P.natDegree:=
 (hp.gxv α β).1
theorem qsi(hp:qsg P)(α β:k):
  level α β 4 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0:=
 (hp.gxv α β).2
include K in
theorem factors(hp:qsg P)(h:Q∣P):
  (∀x:K,eval x (Q.map φ)≠0) ∧
  (P.natDegree<2130706433→(Q.map φ).Separable):=by
 induction Q using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact(hp.ne_zero (zero_dvd_iff.mp h)).elim
 | unit u hu=>
  have hv:IsUnit (u.map φ):=hu.map (Polynomial.mapRingHom φ)
  refine⟨fun x=>(hv.map (Polynomial.evalRingHom x)).ne_zero,fun _=> ?_⟩
  obtain⟨v,he⟩:=hv.exists_left_inv
  exact(Polynomial.separable_def _).mpr ⟨v,0,by rw[zero_mul,add_zero,he]⟩
 | mul R S _ hS ih=>
  have hd:S∣P:=(dvd_mul_right ..).trans h
  have hv:=hp.2.2 _ hd hS
  have hs:=prim hS (by omega)
  have hm:=(hs.irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hS
  have hi:Function.Injective φ:=IsFractionRing.injective _ _
  obtain⟨nr,reg⟩:=ih ((dvd_mul_left ..).trans h)
  rw[Polynomial.map_mul]
  constructor
  · intro x
    rw[eval_mul]
    apply mul_ne_zero _ (nr x)
    intro hz
    have hr:=roots_eq_zero_of_irreducible_of_natDegree_ne_one hm (by
     rw[natDegree_map_eq_of_injective hi];omega)
    have hh:=(mem_roots hm.ne_zero).mpr hz
    rw[hr] at hh
    exact(Multiset.notMem_zero _ hh)
  intro hu
  have hx:=aaa.abm.aMP hm (by
   rw[natDegree_map_eq_of_injective hi]
   exact(natDegree_le_of_dvd hd hp.ne_zero).trans_lt hu)
  refine((Polynomial.separable_def _).mpr hx).mul (reg hu) (hm.coprime_iff_not_dvd.mpr ?_)
  intro hm'
  have hsr:S∣R:=hs.dvd_of_fraction_map_dvd_fraction_map hm'
  exact hS.not_isUnit (hp.1 _ ((mul_dvd_mul_left S hsr).trans h))
include K in
theorem qsh(hp:qsg P)(x:K):eval x (P.map φ)≠0:=
 (hp.factors K dvd_rfl).1 x
include K in
theorem fQ0(hp:qsg P)(hu:P.natDegree<2130706433):
  res P P.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hn:P.map φ≠0:=by
  intro hz
  exact hp.qsh K 0 (by rw[hz,eval_zero])
 have hc:=(Polynomial.separable_def _).mp ((hp.factors K dvd_rfl).2 hu)
 intro he
 have hx:=aaa.abm.aNi hn (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])
end qsg
end aaa.bF1.bGQ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bF1.bGQ
open c5K ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
namespace qsg
theorem qsj(hp:qsg P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^(load α β P+rootMultiplicity α P.leadingCoeff)∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let t:=level α β 3 P
 let s:=narrow α β P
 let z:=level α β 4 P
 let a:=4*x-s
 let b:=3*s-4*q
 let c:=2*q-3*y
 let f:=3*y-2*t
 let g:=4*t-3*z
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=qso hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=dbR hp.ne_zero α β
 have hk:x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=
  shape hp.ne_zero α β
 have hz:z≤d:=hp.cap α β
 have ha:a+s=4*x:=by unfold a;omega
 have hb:b+4*q=3*s:=by unfold b;omega
 have hc:c+3*y=2*q:=by unfold c;omega
 have hf:f+2*t=3*y:=by unfold f;omega
 have hg:g+3*z=4*t:=by unfold g;omega
 have step (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   mix (a-i) (b-i) (c-i) (f-i) (g-i) (z-i)
    ≤12*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have:=db3 h α 1
  have:=db3 h α 2
  have:=qsn h α
  have:=qsr h α
  have:=db3 h α 3
  have:=db3 h α 4
  apply trimmed<;>omega
 let U i:=mix (row d a i) (row d b i) (row d c i) (row d f i) (row d g i) (row d z i)
 let V j:=mix (col d a j) (col d b j) (col d c j) (col d f j) (col d g j) (col d z j)
 let A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
 have agv (i j) (hn:A i j≠0):
   U i≤V j+12*rootMultiplicity α (A i j):=by
  unfold A sylvester at hn ⊢
  rw[Matrix.of_apply] at hn ⊢
  unfold U V row col
  induction j using Fin.addCases with
  | left j=>
   simp only[Fin.addCases_left] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    rw[coeff_derivative] at hn ⊢
    have h:=step _ (left_ne_zero_of_mul hn)
    have ht:=(le_rootMultiplicity_iff hn).mpr
     (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
    have hw:=qsq a b c f g z 1 i.val j.val hj.1 h
    simp only[Nat.add_sub_cancel] at hw
    exact hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
   exact(hn rfl).elim
  | right j=>
   simp only[Fin.addCases_right] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    exact qsq a b c f g z 0 i.val j.val hj.1 (step _ hn)
   exact(hn rfl).elim
 let w (i:Fin (d+(d-1))):=if i=fSu hd then 12*rootMultiplicity α P.leadingCoeff else 0
 rw[←ce2.ce0.move (P:=P) rfl (C β)]
 refine qss (A:=A) (fun i=>U i+w i) V ?_ ?_
 · intro i j hn
   have ho:=agv i j hn
   unfold w
   split
   next hi=>
    subst i
    by_cases he:z=d
    · rw[hp.qsi α β he,mul_zero,add_zero]
      exact ho
    have hu:U (fSu hd)=0:=
     qsp a b c f g z hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm:(taylor (C β) P).natDegree=d:=natDegree_taylor ..
    have ht:=qsu hm hd j
    rw[leadingCoeff_taylor] at ht
    have he':=(le_rootMultiplicity_iff (a:=α) hn).mpr ((pow_rootMultiplicity_dvd ..).trans ht)
    rw[hu,zero_add]
    exact(Nat.mul_le_mul_left _ he').trans (Nat.le_add_left ..)
   rw[add_zero]
   exact ho
 have ht: ∑i,w i=12*rootMultiplicity α P.leadingCoeff:=by simp[w]
 conv_rhs=>rw[sum_add_distrib,ht]
 unfold U V mix
 simp only[sum_add_distrib,←mul_sum]
 rw[slope (by omega:a≤d),slope (by omega:b≤d),slope (by omega:c≤d),
  slope (by omega:f≤d),slope (by omega:g≤d),slope hz]
 have he:3*(a*(a-1))+b*(b-1)+2*(c*(c-1))+2*(f*(f-1))+g*(g-1)+3*(z*(z-1))=
   12*load α β P:=qsk hs.1 hv.1 hv.2.1 hv.2.2 hk.1 hk.2.1 hk.2.2.1
  hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 a b c f g z rfl rfl rfl rfl rfl rfl
 omega
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem qst(hi:Function.Injective pin)(hp:qsg P)
  (hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=hp.fQ0 K hu
 have hd:0<P.natDegree:=lt_of_lt_of_le (by decide:0<2) hp.two
 have h:=qsl hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=qsm P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=qsj hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((ce2.ce0.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end qsg
end aaa.bF1.bGQ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bF1.bGQ
open c5K ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
namespace qsg
variable{D e f:ℕ}{α β:k}
theorem qsw(hp:qsg P)(h:level α β 4 P=P.natDegree):
  Polynomial.X-C α∣tip P-C β*fQO P:=by
 have hd:=hp.two
 have he:(Polynomial.X-C α)^1∣(taylor (C β) P).coeff (P.natDegree-1):=by
  by_cases hq:(taylor (C β) P).coeff (P.natDegree-1)=0
  · rw[hq];exact dvd_zero _
  have hz:=db3 hq α 4
  exact(le_rootMultiplicity_iff hq).mp (by omega)
 rw[fQR (by omega),pow_one] at he
 rw[show tip P-C β*fQO P= -tr P (C β) by unfold tip tr fQO;ring]
 exact dvd_neg.mpr he
theorem qsv(he:height D P=D*P.natDegree+e):
  (tip P).natDegree≤D+e∧(fQO P).natDegree≤e:=by
 have hh:=height_le.mp he.le
 constructor
 · rw[tip,natDegree_neg]
   by_cases hn:P.coeff (P.natDegree-1)=0
   · rw[hn,natDegree_zero];omega
   have ht:=hh _ hn
   rw[Nat.mul_sub,mul_one] at ht
   omega
 · by_cases hn:P.leadingCoeff=0
   · rw[fQO,hn,mul_zero,natDegree_zero];omega
   have hz:=hh P.natDegree (by rwa[coeff_natDegree])
   rw[coeff_natDegree] at hz
   rw[fQO]
   apply natDegree_mul_le.trans
   rw[natDegree_natCast]
   omega
/-- Evaluation with the denominators cleared, keeping the tested polynomial's entire degree. -/
def qsx(Q:Biv k)(a b:Polynomial k):=
 ∑i∈range (Q.natDegree+1),Q.coeff i*a^i*b^(Q.natDegree-i)
include K in
theorem qsA{a b:Polynomial k}(hb:φ b≠0):
  φ (qsx Q a b)=eval (φ a/φ b) (Q.map φ)*(φ b)^Q.natDegree:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 rw[qsx,map_sum,eval_eq_sum_range,natDegree_map_eq_of_injective hi,sum_mul]
 apply sum_congr rfl
 intro i hi'
 rw[coeff_map,map_mul,map_mul,map_pow,map_pow,div_pow]
 have ht:Q.natDegree=i+(Q.natDegree-i):=by have:=mem_range.mp hi';omega
 conv_rhs=>rhs;rw[ht,pow_add]
 field_simp
include K in
theorem qsC{a b:Polynomial k}(hb:φ b≠0)(v:Polynomial k):
  qsx Q a b=qsx (taylor v Q) (a-v*b) b:=by
 apply(IsFractionRing.injective (Polynomial k) K)
 rw[qsA K hb,qsA K hb,natDegree_taylor,map_taylor,taylor_eval,map_sub,map_mul]
 rw[show(φ a-φ v*φ b)/φ b+φ v=φ a/φ b by field_simp;ring]
theorem qsy(he:height D P=D*P.natDegree+e)(hf:height D Q=D*Q.natDegree+f):
  (qsx Q (tip P) (fQO P)).natDegree≤Q.natDegree*(D+e)+f:=by
 obtain⟨ht,hh⟩:=qsv he
 apply natDegree_sum_le_of_forall_le
 intro i hi
 have hi':i≤Q.natDegree:=Nat.le_of_lt_succ (mem_range.mp hi)
 by_cases hn:Q.coeff i=0
 · simp[hn]
 have hw:=height_le.mp hf.le i hn
 refine natDegree_mul_le.trans ?_
 refine(Nat.add_le_add_right natDegree_mul_le _).trans ?_
 rw[natDegree_pow,natDegree_pow]
 have hx:=Nat.mul_le_mul_left i ht
 have hy:=Nat.mul_le_mul_left (Q.natDegree-i) hh
 have hz:i*e+(Q.natDegree-i)*e=Q.natDegree*e:=by
  rw[←Nat.add_mul,Nat.add_sub_of_le hi']
 rw[mul_add,mul_comm i D] at hx
 rw[mul_add,mul_comm Q.natDegree D]
 omega
include K in
theorem qsB(hp:qsg P)(hq:qsg Q)(hu:P.natDegree<2130706433):
  qsx Q (tip P) (fQO P)≠0:=by
 have hn:=fQP K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu
 intro hz
 have he:=qsA (Q:=Q) (a:=tip P) K hn
 rw[hz,map_zero] at he
 exact(mul_ne_zero (hq.qsh K _) (pow_ne_zero _ hn)) he.symm
include K in
theorem qsz(hp:qsg P)(hu:P.natDegree<2130706433)
  (h:level α β 4 P=P.natDegree):
  (Polynomial.X-C α)^level α β 1 Q∣qsx Q (tip P) (fQO P):=by
 have hn:=fQP K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu
 rw[qsC K hn (C β)]
 apply dvd_sum
 intro i _
 apply dvd_mul_of_dvd_left
 have h₁:(Polynomial.X-C α)^(level α β 1 Q-i)∣(taylor (C β) Q).coeff i:=
  fQQ (Nat.zero_le _) le_rfl (by omega)
 refine(pow_dvd_pow _ (show level α β 1 Q≤level α β 1 Q-i+i by omega)).trans ?_
 rw[pow_add]
 exact mul_dvd_mul h₁ (pow_dvd_pow_of_dvd (hp.qsw h) _)
include K in
theorem lML(hi:Function.Injective pin)(hp:qsg P)(hq:qsg Q)
  (hu:P.natDegree<2130706433){D e f:ℕ}
  (he:height D P=D*P.natDegree+e)(hf:height D Q=D*Q.natDegree+f)(msg:ι→k):
  (∑i,if level (pin i) (msg i) 4 P=P.natDegree then level (pin i) (msg i) 1 Q else 0) ≤
   Q.natDegree*(D+e)+f:=by
 have hn:=hp.qsB K hq hu
 apply le_trans _ ((ce2.ce0.total hi hn).trans (qsy he hf))
 apply sum_le_sum
 intro i _
 split
 next h=>exact(le_rootMultiplicity_iff hn).mpr (hp.qsz K hu h)
 exact Nat.zero_le _
end qsg
end aaa.bF1.bGQ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bF1.bGQ
open c5K ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
namespace qsg
include K in
theorem nuM(hp:qsg P)(hu:P.natDegree<2130706433):
  abZ P (tip P)≠0:=by
 have hn:=fQP K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu
 intro hz
 have he:=fQL K hn (tip P)
 rw[hz,map_zero,zero_mul] at he
 exact(mul_ne_zero (hp.qsh K _) (pow_ne_zero _ hn)) he.symm
include K in
theorem fQK(hp:qsg P)(hu:P.natDegree<2130706433)(α β:k):
  (Polynomial.X-C α)^fQH α β P∣abZ P (tip P):=by
 unfold fQH
 split
 case isFalse=>rw[pow_zero];exact one_dvd _
 next h=>
  have ht:=hp.qsw h
  rw[fQN K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu,abZ,natDegree_taylor]
  apply dvd_add
  · apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have h₁:(Polynomial.X-C α)^(level α β 1 P-i)∣(taylor (C β) P).coeff i:=
     fQQ (Nat.zero_le _) le_rfl (by omega)
    exact(pow_dvd_pow _ (by omega:level α β 1 P≤level α β 1 P-i+i)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (pow_dvd_pow_of_dvd ht _))
  · have hs:=dbR hp.ne_zero α β
    have hx:=shape hp.ne_zero α β
    exact(pow_dvd_pow _ (show level α β 1 P≤P.natDegree by omega)).trans (pow_dvd_pow_of_dvd ht _)
include K in
theorem fQI(hi:Function.Injective pin)(hp:qsg P)
  (hu:P.natDegree<2130706433){D e:ℕ}
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,fQH (pin i) (msg i) P)≤P.natDegree*(D+e):=by
 have hn:=hp.nuM K hu
 have hs:=sum_le_sum (s:=univ) fun i _=>(le_rootMultiplicity_iff hn).mpr
  (hp.fQK K hu (pin i) (msg i))
 exact hs.trans ((ce2.ce0.total hi hn).trans (fQJ hp.two he))
end qsg
end aaa.bF1.bGQ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.dgT
open aaa.bF1 bGQ ce2.ce0 Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}{U V:Finset (Biv k)}
 {L:List (Finset (Biv k))}
def Base(P:Biv k):Prop:=Irreducible P∧2≤P.natDegree∧normalize P=P
def Valid(U:Finset (Biv k)):Prop:= ∀P∈U,Base P
def joint(U:Finset (Biv k)):= ∏P∈U,P
theorem Valid.square(h:Valid U):Squarefree (joint U):=by
 induction U using Finset.induction_on with
 | empty=>simpa[joint] using (squarefree_one:Squarefree (1:Biv k))
 | @insert a U ha ih=>
  have hh:Valid U:=fun P hp=>h P (mem_insert_of_mem hp)
  obtain⟨hp,_,hn⟩:=h a (mem_insert_self ..)
  rw[joint,prod_insert ha,squarefree_mul_iff]
  refine⟨hp.isRelPrime_iff_not_dvd.mpr ?_,hp.squarefree,ih hh⟩
  intro hd
  obtain⟨q,hq,hdq⟩:=(hp.prime.dvd_finsetProd_iff (fun p=>p)).mp hd
  have hr:=hp.associated_of_dvd (hh q hq).1 hdq
  have he:=normalize_eq_normalize hr.dvd hr.symm.dvd
  rw[hn,(hh q hq).2.2] at he
  exact ha (he ▸ hq)
theorem Valid.pure(h:Valid U)(hu:U.Nonempty):qsg (joint U):=by
 refine⟨h.square,?_,?_⟩
 · obtain⟨p,hp⟩:=hu
   exact(h p hp).2.1.trans (natDegree_le_of_dvd (dvd_prod_of_mem (fun p=>p) hp)
    h.square.ne_zero)
 · intro q hd hi
   obtain⟨p,hp,hdp⟩:=(hi.prime.dvd_finsetProd_iff (fun p=>p)).mp hd
   exact(h p hp).2.1.trans (natDegree_le_of_dvd
    (hi.associated_of_dvd (h p hp).1 hdp).symm.dvd hi.ne_zero)
structure Chain(L:List (Finset (Biv k))):Prop where
 sets:∀U∈L,Valid U∧U.Nonempty
 order:L.Pairwise (fun U V=>V⊆U)
theorem Chain.empty:Chain ([]:List (Finset (Biv k))):=⟨by simp,by simp⟩
theorem Chain.tail(h:Chain (U :: L)):Chain L:=
 ⟨fun V hv=>h.sets V (List.mem_cons_of_mem _ hv),(List.pairwise_cons.mp h.order).2⟩
theorem Chain.aMV(h:Chain (U :: L)):qsg (joint U):=
 let hh:=h.sets U (List.mem_cons_self ..)
 hh.1.pure hh.2
theorem Chain.step(h:Chain (U :: V :: L))(hne:U≠V):
  ∃R:Biv k,qsg R∧joint U=R*joint V:=by
 have hv:V⊆U:=(List.pairwise_cons.mp h.order).1 V (List.mem_cons_self ..)
 have hs:Valid (U \ V):=fun P hp=>
  (h.sets U (List.mem_cons_self ..)).1 P (mem_sdiff.mp hp).1
 have ht:(U \ V).Nonempty:=by
  by_contra he
  apply hne
  exact Subset.antisymm (fun p hp=>by
   by_contra hn
   exact he ⟨p,mem_sdiff.mpr ⟨hp,hn⟩⟩) hv
 exact⟨joint (U \ V),hs.pure ht,(prod_sdiff hv).symm⟩
theorem Chain.asC(h:Chain L)(hp:Base P):
  ∃L':List (Finset (Biv k)),Chain L' ∧
   (L'.map joint).prod=P*(L.map joint).prod ∧
   ∀T:Finset (Biv k),P∈T→(∀U∈L,U⊆T)→ ∀U∈L',U⊆T:=by
 induction L with
 | nil=>
  refine⟨[{P}],⟨?_,by simp⟩,by simp[joint],?_⟩
  · intro setX hx
    obtain rfl:setX={P}:=by simpa using hx
    exact⟨by simpa[Valid] using hp,singleton_nonempty P⟩
  · intro T ht _ U hu
    obtain rfl:U={P}:=by simpa using hu
    exact singleton_subset_iff.mpr ht
 | cons U L ih=>
  have hs:=h.sets U (List.mem_cons_self ..)
  have hsub:=(List.pairwise_cons.mp h.order).1
  by_cases ht:P∈U
  · obtain⟨L',hL,hprod,hkeep⟩:=ih h.tail
    refine⟨U :: L',⟨?_,List.pairwise_cons.mpr ⟨hkeep U ht hsub,hL.order⟩⟩,?_,?_⟩
    · intro setZ hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hs
      · exact hL.sets setZ hz
    · simp only[List.map_cons,List.prod_cons,hprod]
      rw[mul_left_comm]
    · intro T ht' hz J hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hz J (List.mem_cons_self ..)
      · exact hkeep T ht' (fun G hg=>hz G (List.mem_cons_of_mem _ hg)) J hj
  · refine⟨(insert P U) :: L,⟨?_,List.pairwise_cons.mpr ⟨?_,h.tail.order⟩⟩,?_,?_⟩
    · intro setZ hz
      rcases List.mem_cons.mp hz with he|hz
      · subst setZ
        refine⟨?_,insert_nonempty ..⟩
        intro W hw
        rcases mem_insert.mp hw with rfl|hw
        · exact hp
        · exact hs.1 W hw
      · exact h.tail.sets setZ hz
    · intro setZ hz
      exact Subset.trans (hsub setZ hz) (subset_insert ..)
    · simp[joint,prod_insert ht,mul_assoc]
    · intro T hp' hsub' setZ hz
      rcases List.mem_cons.mp hz with he|hz
      · subst setZ
        exact insert_subset hp' (hsub' U (List.mem_cons_self ..))
      · exact hsub' setZ (List.mem_cons_of_mem _ hz)
inductive Simple:Biv k→ Prop where
| scalar {P:Biv k}:P≠0→ P.natDegree=0→ Simple P
| one {P:Biv k}:Irreducible P→ P.natDegree=1→ Simple P
| mul {P Q:Biv k}:Simple P→ Simple Q→ Simple (P*Q)
theorem Simple.ne_zero(h:Simple P):P≠0:=by
 induction h with
 | scalar hn _=>exact hn
 | one hp _=>exact hp.ne_zero
 | mul _ _ ih ij=>exact mul_ne_zero ih ij
theorem rHz(hp:P≠0):
  ∃(R:Biv k) (L:List (Finset (Biv k))),
   Simple R∧Chain L∧P=R*(L.map joint).prod:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit V hv=>
  exact⟨V,[],.scalar hv.ne_zero (natDegree_eq_zero_of_isUnit hv),.empty,by simp⟩
 | mul F p hf hi ih=>
  obtain⟨R,L,hr,hl,rfl⟩:=ih hf
  by_cases hd:2≤p.natDegree
  · have hn:=(associated_normalize p).irreducible hi
    have hh:2≤(normalize p).natDegree:=
     hd.trans (natDegree_le_of_dvd (associated_normalize p).dvd hn.ne_zero)
    obtain⟨L',hl',he,_⟩:=hl.asC (P:=normalize p) ⟨hn,hh,normalize_idem _⟩
    obtain⟨u,hu⟩:=normalize_associated p
    refine⟨u.val*R,L',.mul (.scalar u.isUnit.ne_zero (natDegree_eq_zero_of_isUnit u.isUnit))
     hr,hl',?_⟩
    rw[←hu,he]
    rw[mul_assoc,mul_assoc,mul_left_comm (normalize p),mul_left_comm (normalize p)]
  · have h:Simple p:=by
     rcases show p.natDegree=0∨p.natDegree=1 by omega with h|h
     · exact .scalar hi.ne_zero h
     · exact .one hi h
    exact⟨p*R,L,.mul h hr,hl,(mul_assoc ..).symm⟩
end aaa.adI.dgT
end
end
section
noncomputable section
namespace aaa.adI.dgT
open aaa.bF1 bGQ ce2.ce0 Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}{U V:Finset (Biv k)}
 {L:List (Finset (Biv k))}
abbrev Row:=ℕ×ℕ
abbrev Rows:=List Row
def combine(aAM:Bool)(d j:ℕ):List ℕ→Rows
 | []=>[(d,j)]
 | e :: l=>
  if d=e then combine aAM e (j+1) l
  else if aAM then (d,j) :: combine aAM e 1 l
  else (d-e,j) :: combine aAM e (j+1) l
def collect(aAM:Bool):List ℕ→Rows
 | []=>[]
 | d :: l=>combine aAM d 1 l
inductive cfr:List ℕ→ Prop where
| nil:cfr []
| one {d:ℕ}:2≤d→cfr [d]
| cons {d e:ℕ} {l:List ℕ}:(d=e∨e+2≤d)→cfr (e::l)→cfr (d::e::l)
inductive Covers:Rows→Biv k→ Prop where
| nil:Covers [] 1
| step {R F:Biv k} {l:Rows} {j:ℕ}:
  qsg R→ Covers l F→ Covers ((R.natDegree,j)::l) (R^j*F)
theorem Covers.single(hp:qsg P)(j:ℕ):Covers [(P.natDegree,j)] (P^j):=by
 simpa only[mul_one] using Covers.step (j:=j) hp Covers.nil
theorem Chain.rIb(h:Chain (U :: L))(j:ℕ)(aAM:Bool):
  cfr ((joint U).natDegree :: L.map (fun V=>(joint V).natDegree)) ∧
  Covers (combine aAM (joint U).natDegree j (L.map (fun V=>(joint V).natDegree)))
    ((joint U)^j*(L.map joint).prod):=by
 induction L generalizing U j with
 | nil=>
  simp only[List.map_nil,List.prod_nil,mul_one,combine]
  exact⟨.one h.aMV.two,Covers.single h.aMV j⟩
 | cons V L ih=>
  simp only[List.map_cons,List.prod_cons,combine]
  by_cases he:U=V
  · subst U
    obtain⟨hs,hp⟩:=ih h.tail (j+1)
    refine⟨.cons (Or.inl rfl) hs,?_⟩
    rw[if_pos rfl,←mul_assoc,←pow_succ]
    exact hp
  obtain⟨F,hF,hp⟩:=h.step he
  have hd:(joint U).natDegree=F.natDegree+(joint V).natDegree:=by
   rw[hp,natDegree_mul hF.ne_zero h.tail.aMV.ne_zero]
  have hf:=hF.two
  refine⟨.cons (Or.inr (by omega)) (ih h.tail 1).1,?_⟩
  rw[if_neg (by omega:(joint U).natDegree≠(joint V).natDegree)]
  split
  · have ht:=(ih h.tail 1).2
    rw[pow_one] at ht
    exact .step h.aMV ht
  · have hr:=(ih h.tail (j+1)).2
    rw[show(joint U).natDegree-(joint V).natDegree=F.natDegree by omega]
    rw[hp,mul_pow,mul_assoc,←mul_assoc ((joint V)^j),←pow_succ]
    exact .step hF hr
theorem Chain.awY(h:Chain L):
  cfr (L.map (fun V=>(joint V).natDegree)) ∧
  ∀aAM,Covers (collect aAM (L.map (fun V=>(joint V).natDegree))) (L.map joint).prod:=by
 cases L with
 | nil=>exact⟨.nil,fun _=> .nil⟩
 | cons U L=>
  refine⟨(h.rIb 1 true).1,fun aAM=> ?_⟩
  simpa only[List.map_cons,List.prod_cons,collect,pow_one] using (h.rIb 1 aAM).2
end aaa.adI.dgT
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.dgT
open aaa.bF1 bGQ c5K ce2.ce0 Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}{ι:Type} [Fintype ι]
 {pin msg:ι→k}{t a d j m:ℕ}
def clip(t a x y:ℕ):ℕ:=(178286-a)*x+a*min y (x+t)
theorem rHC{x y u v:ℕ}(hx:x≤u)(hy:y≤v):
  clip t a x y≤clip t a u v:=
 Nat.add_le_add (Nat.mul_le_mul_left _ hx)
  (Nat.mul_le_mul_left _ (min_le_min hy (Nat.add_le_add_right hx _)))
theorem rHI{x y u v:ℕ}(hx:x≤y)(hy:u≤v):
  clip t a (x+u) (y+v)≤clip t a x y+clip t a u v:=by
 have hl:min (y+v) (x+u+t)≤ min y (x+t)+min v (u+t):=by omega
 have hh:=Nat.mul_le_mul_left a hl
 rw[mul_add] at hh
 unfold clip
 rw[mul_add]
 omega
def aav(pin msg:ι→k)(t a:ℕ)(P:Biv k):=
 ∑i,clip t a (level (pin i) (msg i) 1 P) (level (pin i) (msg i) 2 P)
theorem rHG(hp:P≠0)(hq:Q≠0):
  aav pin msg t a (P*Q)≤aav pin msg t a P+aav pin msg t a Q:=by
 unfold aav
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 exact(rHC (dPW hp hq _ _ 1) (dPW hp hq _ _ 2)).trans
  (rHI (dbR hp _ _).1 (dbR hq _ _).1)
theorem rHE(hp:P≠0)(hj:0<j)(α β:k)(v:ℕ):
  level α β v (P^j)≤j*level α β v P:=by
 induction j with
 | zero=>omega
 | succ j ih=>
  by_cases he:j=0
  · subst j
    simp
  rw[pow_succ,Nat.succ_mul]
  exact(dPW (pow_ne_zero _ hp) hp _ _ _).trans (Nat.add_le_add_right (ih (by omega)) _)
theorem rHD(hp:P≠0)(j D:ℕ):j*height D P≤height D (P^j):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[pow_succ,Nat.succ_mul]
  exact(Nat.add_le_add_right ih _).trans (fQX (pow_ne_zero _ hp) hp _)
theorem rHJ{x y n:ℕ}(ha:a≤178286)(hx:n≤t+x)(hy:n≤y):
  178286*n≤clip t a x y+(178286-a)*t:=by
 have h:=Nat.add_le_add (Nat.mul_le_mul_left (178286-a) hx)
  (Nat.mul_le_mul_left a (le_min hy (by omega:n≤x+t)))
 rw[←add_mul,Nat.sub_add_cancel ha,mul_add] at h
 unfold clip
 omega
theorem rHH(hc:Fintype.card ι=262144)(ha:a≤178286)
  {μ:ι→ℕ}(h:∀i,μ i≤t+level (pin i) (msg i) 1 P∧μ i≤level (pin i) (msg i) 2 P):
  178286*(∑i,μ i)≤aav pin msg t a P+(178286-a)*t*262144:=by
 have hd:=sum_le_sum (s:=univ) (fun i _=>rHJ ha (h i).1 (h i).2)
 rw[←mul_sum,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,mul_comm 262144] at hd
 exact hd
theorem rHF(hi:Function.Injective pin)(hp:P≠0)
  (hd:P.natDegree=0)(ha:a≤83858):
  aav pin msg t a P≤262144*height 132178 P:=by
 refine le_trans ?_ (fRm (a:=178286-a) (b:=a) hi hp hd (by omega) 132178 msg)
 apply sum_le_sum
 intro i _
 exact Nat.add_le_add_left (Nat.mul_le_mul_left a (min_le_left ..)) _
theorem Simple.mrO(hi:Function.Injective pin)(ha:a≤83858)
  (hl:∀V:Biv k,Irreducible V→V.natDegree=1 →
   178286*(∑i,level (pin i) (msg i) 2 V)≤262144*(height 132178 V+m))
  (hp:Simple P):
  aav pin msg t a P≤262144*(height 132178 P+m*P.natDegree):=by
 induction hp with
 | scalar hn hd=>
  rw[hd,mul_zero,add_zero]
  exact rHF hi hn hd ha
 | @one V hv hd=>
  rw[hd,mul_one]
  refine le_trans ?_ (hl V hv hd)
  rw[mul_sum]
  apply sum_le_sum
  intro i _
  have hy:=(dbR hv.ne_zero (pin i) (msg i)).1
  have hh:=rHC (t:=t) (a:=a) hy (le_refl (level (pin i) (msg i) 2 V))
  refine hh.trans ?_
  unfold clip
  rw[min_eq_left (by omega),←add_mul,Nat.sub_add_cancel (by omega)]
 | @mul P Q hp hq ih ij=>
  refine(rHG hp.ne_zero hq.ne_zero).trans ((Nat.add_le_add ih ij).trans ?_)
  rw[←mul_add,natDegree_mul hp.ne_zero hq.ne_zero,mul_add m]
  exact Nat.mul_le_mul_left _ (by have:=fQX hp.ne_zero hq.ne_zero 132178;omega)
end aaa.adI.dgT
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.dgT
open aaa.bF1 bGQ c5K ce2.ce0 Finset Polynomial
open scoped Classical
structure Tag where
 u:ℕ
 v:ℕ
 w:ℕ
 z:ℕ
 cost:ℕ
deriving Inhabited
def rHA(t a d j:ℕ)(p:Tag):Prop:=
 0<p.z∧p.u*(2*d-2)+p.v*d≤p.z*(262144*j) ∧
 p.u*(132178*d*(d-1))+p.v*(d*132178)+262144*p.w≤p.z*p.cost ∧
 ∀x∈range (d+1), ∀y∈Icc x (min (2*x) d),
  p.z*clip t a (j*x) (j*y) ≤
   p.u*(x*(x-1)+(y-x)^2)+p.v*(if y=d then x else 0)+p.w
instance (t a d j:ℕ) (p:Tag):Decidable (rHA t a d j p):=by
 unfold rHA
 infer_instance
variable{k:Type} [Field k]{P Q:Biv k}{ι:Type} [Fintype ι]
 {pin msg:ι→k}{t a d j m:ℕ}{p:Tag}
theorem rHA.rHB(h:rHA t a P.natDegree j p)(hp:qsg P)(hj:0<j)
  (α β:k):
  p.z*clip t a (level α β 1 (P^j)) (level α β 2 (P^j)) ≤
   p.u*bGQ.load α β P+p.v*bGQ.fQH α β P+p.w:=by
 have hs:=dbR hp.ne_zero α β
 have ht:=shape hp.ne_zero α β
 have he:=hp.cap α β
 have hy:level α β 1 P*(level α β 1 P-1) +
   (level α β 2 P-level α β 1 P)^2≤bGQ.load α β P:=by
  unfold bGQ.load bGQ.density c5K.density
  omega
 have hv:(if level α β 2 P=P.natDegree then level α β 1 P else 0) ≤
   bGQ.fQH α β P:=by
  unfold bGQ.fQH
  split<;>split<;>omega
 have hz:=h.2.2.2 (level α β 1 P) (mem_range.mpr (by omega)) (level α β 2 P)
  (mem_Icc.mpr (by omega))
 exact(Nat.mul_le_mul_left _ (rHC (rHE hp.ne_zero hj α β 1)
  (rHE hp.ne_zero hj α β 2))).trans (hz.trans
   (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left p.u hy)
    (Nat.mul_le_mul_left p.v hv)) _))
variable(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP E 2130706433]
include E in
theorem rHA.bound(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:qsg P)(hd:P.natDegree<2130706433)(hj:0<j)
  (h:rHA t a P.natDegree j p)(msg:ι→k):
  aav pin msg t a (P^j)+262144*(132178*(P.natDegree*j)) ≤
   262144*height 132178 (P^j)+p.cost:=by
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (cfV hp.ne_zero 132178)
 have budget:=sum_le_sum (s:=univ) (fun i _=>h.rHB hp hj (pin i) (msg i))
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,
  smul_eq_mul] at budget
 have hl:aav pin msg t a (P^j)≤262144*j*e+p.cost:=by
  apply le_of_mul_le_mul_left _ h.1
  have hv:=Nat.mul_le_mul_left p.u (hp.qst E hi hd he msg)
  rw[mul_add,←mul_assoc p.u (2*P.natDegree-2)] at hv
  have hh:=Nat.mul_le_mul_left p.v (hp.fQI E hi hd he msg)
  rw[mul_add,mul_add,←mul_assoc p.v P.natDegree e] at hh
  have hw:=Nat.mul_le_mul_right e h.2.1
  rw[add_mul] at hw
  rw[mul_add,←mul_assoc p.z (262144*j)]
  have hc':=h.2.2.1
  unfold aav
  omega
 have hh:=rHD hp.ne_zero j 132178
 rw[he,mul_add,mul_left_comm j,mul_comm j P.natDegree] at hh
 rw[mul_assoc 262144 j] at hl
 omega
end aaa.adI.dgT
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.dgT
open aaa.bF1 bGQ ce2.ce0 Finset Polynomial
structure dRW where
 a:ℕ
 data:List (List Tag)
def dRW.rH1(s:dRW)(d j:ℕ):=((s.data[d-2]?).getD [])[j-1]?.getD default
def dRW.check(s:dRW)(t:ℕ):Prop:=
 s.a≤83858∧ ∀d∈Icc 2 22, ∀j∈Icc 1 (22/d),rHA t s.a d j (s.rH1 d j)
instance (s:dRW) (t:ℕ):Decidable (s.check t):=by
 unfold dRW.check
 infer_instance
def adG(r:Row):=2≤r.1∧r.1≤22∧1≤r.2∧r.2≤22/r.1
instance (r:Row):Decidable (adG r):=by unfold adG;infer_instance
def aas(s:dRW)(A:Rows):ℕ:=(A.map fun p=>(s.rH1 p.1 p.2).cost).sum
variable{k:Type} [Field k]{P Q:Biv k}{ι:Type} [Fintype ι]
 {pin msg:ι→k}{t a d j m:ℕ}{s:dRW}{A:Rows}
 {L:List (Finset (Biv k))}
theorem Chain.degree(h:Chain L):
  (L.map joint).prod≠0 ∧
   (L.map joint).prod.natDegree=(L.map (fun U=>(joint U).natDegree)).sum:=by
 induction L with
 | nil=>simp
 | cons U L ih=>
  obtain⟨hn,he⟩:=ih h.tail
  rw[List.map_cons,List.prod_cons,natDegree_mul h.aMV.ne_zero hn,he]
  exact⟨mul_ne_zero h.aMV.ne_zero hn,by simp⟩
theorem Covers.nz(h:Covers A P):P≠0:=by
 induction h with
 | nil=>exact one_ne_zero
 | step hp _ ih=>exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) ih
variable(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP E 2130706433]
include E in
theorem Covers.bound(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hv:Covers A P)(hs:s.check t)(hr:∀p∈A,adG p)(msg:ι→k):
  aav pin msg t s.a P+262144*(132178*P.natDegree)≤262144*height 132178 P+aas s A:=by
 induction hv with
 | nil=>
  simp only[aas,List.map_nil,List.sum_nil,natDegree_one,mul_zero,add_zero]
  exact rHF hi one_ne_zero natDegree_one hs.1
 | @step R F l j hp hF ih=>
  obtain⟨hd,hd',hj,hj'⟩:=hr _ (List.mem_cons_self ..)
  change 1≤j at hj
  have ht:=hs.2 R.natDegree (mem_Icc.mpr ⟨hd,hd'⟩) j (mem_Icc.mpr ⟨hj,hj'⟩)
  have ha:=ht.bound E hi hc hp (hd'.trans_lt (by decide)) hj msg
  have hb:=ih (fun p h=>hr p (List.mem_cons_of_mem _ h))
  have hx:=rHG (pin:=pin) (msg:=msg) (a:=s.a) (t:=t)
   (pow_ne_zero j hp.ne_zero) hF.nz
  have hy:=fQX (pow_ne_zero j hp.ne_zero) hF.nz 132178
  rw[natDegree_mul (pow_ne_zero j hp.ne_zero) hF.nz,natDegree_pow,mul_comm j R.natDegree]
  change _≤_+((s.rH1 R.natDegree j).cost+aas s l)
  omega
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
def fits(d:ℕ)(l:List ℕ):Bool:=
 decide (2≤d) && match l with
  | []=>true
  | e :: _=>decide (d=e∨e+2≤d)
theorem cfr.two{l:List ℕ}(h:cfr l):∀d∈l,2≤d:=by
 induction h with
 | nil=>simp
 | one hd=>simpa
 | @cons d e l he hs ih=>
  have ht:=ih e (List.mem_cons_self ..)
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · omega
  · exact ih a ha
theorem cfr.rIu{l:List ℕ}{d:ℕ}(h:cfr (d :: l)):fits d l=true:=by
 cases h with
 | one hd=>simp[fits,hd]
 | @cons d e l he hs=>
  have ht:2≤e:=hs.two _ (List.mem_cons_self ..)
  have hd:2≤d:=by omega
  simp[fits,hd,he]
theorem cfr.drop{A L:List ℕ}(h:cfr (A++L)):cfr L:=by
 induction A with
 | nil=>exact h
 | cons a A ih=>
  apply ih
  rw[List.cons_append] at h
  generalize A++L=G at h ⊢
  cases h with
  | one=>exact .nil
  | cons _ ht=>exact ht
theorem cfr.size{l:List ℕ}(h:cfr l):2*l.length≤l.sum:=by
 induction h with
 | nil=>simp
 | one hd=>simpa
 | @cons d e l _ hs ih=>
  have h:=(cfr.rIu (d:=d) (l:=e::l) (cfr.cons (by assumption) hs))
  simp only[fits,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[List.length_cons,List.sum_cons]
  omega
def traverse(f:List ℕ→Bool):ℕ→ℕ→ List ℕ→Bool
 | 0,_,l=>f l
 | r+1,b,l=>f l && aaq.check (fun d=>
   if fits d l then traverse f r (b-d) (d::l) else true) (b+1)
theorem oaL{f:List ℕ→Bool}{r b:ℕ}{l:List ℕ}
  (ht:traverse f r b l=true)(A:List ℕ)(hl:A.length≤r)
  (hb:A.sum≤b)(hs:cfr (A++l)):f (A++l)=true:=by
 induction A using List.reverseRecOn generalizing r b l with
 | nil=>
  cases r with
  | zero=>exact ht
  | succ r=>rw[traverse,Bool.and_eq_true] at ht;exact ht.1
 | append_singleton A d ih=>
  simp only[List.length_append,List.length_cons,List.length_nil,List.sum_append,
   List.sum_cons,List.sum_nil,add_zero] at hl hb
  simp only[List.append_assoc,List.singleton_append] at hs ⊢
  cases r with
  | zero=>omega
  | succ r=>
   rw[traverse,Bool.and_eq_true] at ht
   have hh:fits d l=true:=cfr.rIu (cfr.drop hs)
   have hu:=aaq.checked ht.2 (i:=d) (by omega)
   simp only[hh,if_true] at hu
   exact ih hu (by omega) (by omega) hs
def ready(t d g:ℕ)(s:dRW)(A:Rows):Prop:=
 (∀p∈A,adG p) ∧
  262144*g+(178286-s.a)*t*262144+aas s A≤262144*(132178*(d+t)+56108)
instance (t d g:ℕ) (s:dRW) (A:Rows):Decidable (ready t d g s A):=by
 unfold ready
 infer_instance
def select(t:ℕ)(g:ℕ→ℕ)(M:List dRW)(l:List ℕ):Bool:=
 let d:=l.sum
 M.any fun s=>[true,false].any fun axa=>decide (ready t d (g d) s (collect axa l))
theorem ahE{t:ℕ}{g:ℕ→ℕ}{M:List dRW}{l:List ℕ}
  (h:traverse (select t g M) 11 22 []=true)
  (hs:cfr l)(hd:l.sum≤22):
  ∃s∈M, ∃axa:Bool,ready t l.sum (g l.sum) s (collect axa l):=by
 have hh:=hs.size
 have hz:=oaL h l (by omega) hd (by simpa)
 rw[List.append_nil] at hz
 simp only[select,List.any_eq_true,decide_eq_true_eq] at hz
 obtain⟨s,hmem,axa,_,hp⟩:=hz
 exact⟨s,hmem,axa,hp⟩
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
def rHR:dRW:=⟨83858,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨4199919,6285840,62914566,200,111580233148⟩,⟨8399839,12571680,125829126,200,223160462397⟩,⟨12599759,18857520,188743686,200,334740691646⟩,⟨26862639,11726080,231532326,200,433242494301⟩,⟨41125520,4594639,274320963,200,531744295007⟩,⟨267429,0,1604574,1,632718828828⟩,⟨624001,0,3744006,2,738171966966⟩],
 [⟨6295200,3492133,69200401,200,149859229449⟩,⟨6295200,3492133,69200401,100,299718458897⟩,⟨94428,52382,1038006,1,449577687056⟩,⟨15281657,3291914,122253259,100,580272190695⟩,⟨41798057,2838914,284069659,200,711327637628⟩],
 [⟨2971433,0,41071571,100,186218273298⟩,⟨11885733,0,164286271,200,372436542773⟩,⟨17828599,0,246429413,200,558654816070⟩,⟨11885733,0,155900471,100,722890213994⟩],
 [⟨1239609,118518,23735184,50,224630001196⟩,⟨89143,0,2029149,2,442705769538⟩,⟨267429,0,6087447,4,664058654307⟩],
 [⟨2184533,0,53485808,100,261483661731⟩,⟨178286,0,6008874,5,512988143199⟩,⟨267429,0,9013311,5,769482214798⟩],
 [⟨3565719,0,126251954,200,297447650822⟩,⟨178286,0,6008874,5,578971506541⟩],
 [⟨16384,0,682314,1,334788034560⟩,⟨2971433,0,138600381,100,646118393942⟩],
 [⟨2912711,0,151366939,200,371648015838⟩,⟨5590533,0,292351082,200,715715872093⟩],
 [⟨1273471,0,85010585,100,408007482765⟩,⟨1018777,0,63039380,40,783449623110⟩],
 [⟨89143,0,7628601,8,444389264559⟩],
 [⟨2184533,0,194282427,200,479872680960⟩],
 [⟨396191,0,42154451,40,514536599765⟩],
 [⟨1782859,0,230383779,200,549406100558⟩],
 [⟨1620781,0,249671079,200,584326785889⟩],
 [⟨1620781,0,249671079,200,618603840452⟩],
 [⟨371429,0,67178815,50,652670288843⟩],
 [⟨137143,0,28757247,20,686903603342⟩],
 [⟨1273471,0,306282651,200,721268011011⟩],
 [⟨1273471,0,306282651,200,754932980979⟩],
 [⟨1188573,0,324875323,200,788728979969⟩]]⟩
theorem rHN:rHR.check 3:=by decide+kernel
def rHQ:dRW:=⟨53486,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨7844559,1426320,55625286,200,106843440326⟩,⟨15689119,2852640,111250566,200,213686876752⟩,⟨23533679,4278960,166875846,200,320530313179⟩,⟨178286,0,1069716,1,421812552552⟩,⟨445715,0,2674290,2,527265690690⟩,⟨267429,0,1604574,1,632718828828⟩,⟨624001,0,3744006,2,738171966966⟩],
 [⟨8178399,839600,57901207,200,142972068397⟩,⟨16356799,1679200,115802407,200,285944135549⟩,⟨24535199,2518800,173703607,200,428916202701⟩,⟨160458,0,1176684,1,562968860784⟩,⟨160458,0,1711542,1,703178676336⟩],
 [⟨2971433,0,38034371,100,178256435730⟩,⟨11885733,0,152137471,200,356512867637⟩,⟨89143,0,1141031,1,534769299544⟩,⟨11885733,0,146788871,100,699004701290⟩],
 [⟨4457149,0,95383071,200,213391054900⟩,⟨8914299,0,190766121,200,426782102101⟩,⟨13371449,0,286149171,200,640173149302⟩],
 [⟨3565733,0,114102808,200,248532238362⟩,⟨7131439,0,228206191,200,497064480938⟩,⟨10697159,0,342309271,200,745596714969⟩],
 [⟨3565719,0,114103154,200,281523975686⟩,⟨7131439,0,228206191,200,563047835028⟩],
 [⟨2971433,0,134308882,200,317434243402⟩,⟨2971433,0,132525981,100,630194718806⟩],
 [⟨2912711,0,137010094,200,352830211959⟩,⟨1018777,0,60311631,40,698243094111⟩],
 [⟨1273471,0,76917740,100,386792575168⟩,⟨1018777,0,60311631,40,765573047264⟩],
 [⟨1114287,0,86468788,100,421087919369⟩],
 [⟨2139439,0,179711841,200,456125583387⟩],
 [⟨396191,0,38509811,40,490651087061⟩],
 [⟨1782859,0,212160579,200,525520587854⟩],
 [⟨1620781,0,231447879,200,560441273185⟩],
 [⟨1620781,0,231447879,200,594718327748⟩],
 [⟨371429,0,62623015,50,628784776139⟩],
 [⟨137143,0,26934927,20,663018090638⟩],
 [⟨1273471,0,288059451,200,697382498307⟩],
 [⟨1273471,0,288059451,200,731047468275⟩],
 [⟨1188573,0,306652123,200,764843467265⟩]]⟩
theorem rHM:rHQ.check 3:=by decide+kernel
def rHO(d:ℕ):ℕ:=([169358,200000,165532,140247,126402,119881,105530,97122,83446,81845,68180,54336,40491,39070,36666,20929,28370,17204,15379,13479,15872,9754,12147][d]?).getD 0
def rHK:=[rHR,rHQ]
theorem rHL:∀s∈rHK,s.check 3:=by
 simp[rHK,rHN,rHM]
theorem rHP:traverse (select 3 rHO rHK) 11 22 []=true:=by decide+kernel
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
def rHY:dRW:=⟨59429,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨7131400,2377199,57051603,200,107770303902⟩,⟨14262800,4754399,114103203,200,215540605854⟩,⟨21394200,7131599,171154803,200,323310907806⟩,⟨28525600,9508799,228206403,200,431081209758⟩,⟨42788479,2377360,270995046,200,529583014363⟩,⟨267429,0,1604574,1,632718828828⟩,⟨624001,0,3744006,2,738171966966⟩],
 [⟨7838800,1348999,59938803,200,144296162049⟩,⟨15677600,2697999,119877603,200,288592322809⟩,⟨23516400,4046999,179816403,200,432888483569⟩,⟨31355200,5395999,239755203,200,577184644329⟩,⟨42589942,1651085,279318351,200,708240092506⟩],
 [⟨2971433,0,38628671,100,179814357522⟩,⟨11885733,0,154514671,200,359628711221⟩,⟨89143,0,1158860,1,539443064920⟩,⟨11885733,0,154514671,100,719257422442⟩],
 [⟨89143,0,1931433,4,214948968993⟩,⟨89143,0,1931433,2,429897937986⟩,⟨267429,0,5794299,4,644846906979⟩],
 [⟨3961933,0,106971208,200,250182181566⟩,⟨3961933,0,106971208,100,500364363131⟩,⟨10697159,0,345875071,200,750270480345⟩],
 [⟨3565719,0,116480354,200,284639819270⟩,⟨7131439,0,232960674,200,569279630986⟩],
 [⟨2971433,0,136686082,200,320550086986⟩,⟨2971433,0,136686082,100,641100173972⟩],
 [⟨2912711,0,139387294,200,355946055543⟩,⟨2912711,0,139387294,100,711892111086⟩],
 [⟨1273471,0,78106340,100,389908418752⟩,⟨1018777,0,62485060,40,779816831558⟩],
 [⟨89143,0,7042305,8,425177517231⟩],
 [⟨2184533,0,179625027,200,460660933632⟩],
 [⟨396191,0,39222971,40,495324852437⟩],
 [⟨1782859,0,215726379,200,530194353230⟩],
 [⟨1697971,0,225828054,200,565318639945⟩],
 [⟨1620781,0,235554012,200,600100318394⟩],
 [⟨371429,0,63885912,50,635405993562⟩],
 [⟨137143,0,27520086,20,670687886683⟩],
 [⟨137143,0,27520086,20,705129732846⟩],
 [⟨1273471,0,294596754,200,739616042063⟩],
 [⟨1188573,0,313783712,200,774190983599⟩]]⟩
theorem rHU:rHY.check 4:=by decide+kernel
def rHZ:dRW:=⟨83858,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨4199919,6285840,62914566,200,111580233148⟩,⟨8399839,12571680,125829126,200,223160462397⟩,⟨12599759,18857520,188743686,200,334740691646⟩,⟨16799679,25143360,251658246,200,446320920895⟩,⟨31062559,18011920,294446886,200,544822723550⟩,⟨45325439,10880480,337235526,200,643324526205⟩,⟨59588320,3749039,380024163,200,741826326911⟩],
 [⟨6295200,3492133,69200401,200,149859229449⟩,⟨6295200,3492133,69200401,100,299718458897⟩,⟨94428,52382,1038006,1,449577687056⟩,⟨25180800,13968533,276801601,200,599436916505⟩,⟨37006171,10026742,312820977,200,730011105282⟩],
 [⟨2971433,0,41071571,100,186218273298⟩,⟨11885733,0,164286271,200,372436542773⟩,⟨17828599,0,246429413,200,558654816070⟩,⟨11885733,0,164286271,100,744873085546⟩],
 [⟨1239609,118518,23735184,50,224630001196⟩,⟨9916872,948145,189881468,200,449260001114⟩,⟨267429,0,6087447,4,664058654307⟩],
 [⟨2184533,0,53485808,100,261483661731⟩,⟨8738133,0,213943208,200,522967319762⟩,⟨267429,0,9013311,5,769482214798⟩],
 [⟨3565719,0,126251954,200,297447650822⟩,⟨7131439,0,252503874,200,594895294090⟩],
 [⟨16384,0,682314,1,334788034560⟩,⟨2971433,0,146457682,100,666715837076⟩],
 [⟨2912711,0,151366939,200,371648015838⟩,⟨2912711,0,149158894,100,737507774190⟩],
 [⟨1273471,0,85010585,100,408007482765⟩,⟨1018777,0,66393700,40,805432494662⟩],
 [⟨2383127,0,180758856,200,444822241737⟩],
 [⟨2184533,0,195762296,200,481812374855⟩],
 [⟨396191,0,42735434,40,518344129954⟩],
 [⟨1872457,0,225177958,200,555017755524⟩],
 [⟨873813,0,119557362,100,590609702355⟩],
 [⟨1620781,0,255097212,200,625715981498⟩],
 [⟨371429,0,68771712,50,661021656666⟩],
 [⟨137143,0,29474406,20,696303549787⟩],
 [⟨137143,0,29474406,20,730745395950⟩],
 [⟨1273471,0,314139954,200,765231705167⟩],
 [⟨1188573,0,333326912,200,799806646703⟩]]⟩
theorem rHV:rHZ.check 4:=by decide+kernel
def rHW(d:ℕ):ℕ:=([207108,200000,203282,177997,164152,157631,143280,134872,121196,119595,105930,92086,78241,76639,62637,49130,35285,33683,29411,15066,9202,10989,5377][d]?).getD 0
def rHS:=[rHY,rHZ]
theorem rHT:∀s∈rHS,s.check 4:=by
 simp[rHS,rHU,rHV]
theorem rHX:traverse (select 4 rHW rHS) 11 22 []=true:=by decide+kernel
end aaa.adI.dgT
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.dgT
open aaa.bF1 bGQ ce2.ce0 Finset Polynomial
open abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
def aCM(b t m δ γ:ℕ)(g:ℕ→ℕ):Prop:=
 ∀d∈range (b-t+1),m*(b-t-d)+δ+10000≤g d+γ
instance (b t m δ γ:ℕ) (g:ℕ→ℕ):Decidable (aCM b t m δ γ g):=by
 unfold aCM
 infer_instance
def rIt(b m δ γ:ℕ):Prop:=aCM b 3 m δ γ rHO∧aCM b 4 m δ γ rHW
instance (b m δ γ:ℕ):Decidable (rIt b m δ γ):=by
 unfold rIt
 infer_instance
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{μ:I→ℕ}
 {P:Biv k}{b t m δ γ L:ℕ}{g:ℕ→ℕ}{aru:List dRW}
theorem aK5(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP E 2130706433]
  (hcheck:∀s∈aru,s.check t)
  (hscan:traverse (select t g aru) 11 22 []=true)
  (hmar:aCM b t m δ γ g)
  (hb:b≤25)(ht:3≤t)(hp:P≠0)(hd:P.natDegree+t≤b)
  (hf:height 132178 P+132178*t≤L)
  (hl:Linear ρ fam m)
  (hlo:∀i,μ i≤t+ce2.ce0.level (aSW ρ i) (word ρ fam i) 1 P ∧
   μ i≤ce2.ce0.level (aSW ρ i) (word ρ fam i) 2 P):
  178286*(∑i,μ i)+262144*δ≤262144*(L+46108+γ):=by
 obtain⟨R,A,hr,hA,rfl⟩:=rHz hp
 obtain⟨hz,hdeg⟩:=hA.degree
 rw[natDegree_mul hr.ne_zero hz] at hd
 obtain⟨hshape,hforms⟩:=hA.awY
 obtain⟨s,hs,axa,hcert⟩:=ahE hscan hshape (by omega)
 have hok:=hcheck s hs
 have hbil:=rHH IRSProfile.card_index (a:=s.a) (hok.1.trans (by decide)) hlo
 change 178286*(∑i,μ i)≤_ at hbil
 have htab:=(hforms axa).bound E (aTl ρ) IRSProfile.card_index hok hcert.1 (word ρ fam)
 have hrem:=hr.mrO (t:=t) (aTl ρ) hok.1 hl
 have hsplit:=rHG (pin:=aSW ρ) (msg:=word ρ fam) (t:=t) (a:=s.a) hr.ne_zero hz
 have hspl:=fQX hr.ne_zero hz 132178
 have hm:=hmar (A.map (fun U=>(joint U).natDegree)).sum (mem_range.mpr (by omega))
 have hw:=Nat.mul_le_mul_left m (show R.natDegree≤b-t-(A.map (fun U=>
  (joint U).natDegree)).sum by omega)
 have hc:=hcert.2
 omega
end aaa.adI.dgT
end
section
namespace aaa.adI.c2Q.rH2
open fzj.Corner dFm
def checked(v:Tri)(n z w:ℕ)(f:ℕ→ℤ):Bool:=
 dFm.ai3 9 fun x=>
  if 9≤wt x+z∧(wt x=9→n≤size x) then
   decide (m9y x (dFm.read w f)%2130706433=if x=v then 1 else 0)
  else true
def ayy(v:Tri)(n z w:ℕ):Prop:=
 ∃f:Tri→ℤ,(∀y,w<wt y→f y=0) ∧
  ∀x,wt x≤9→9≤wt x+z→(wt x=9→n≤size x) →
   (moment x f:ZMod 2130706433)=if x=v then 1 else 0
theorem dUn{v:Tri}{n z w:ℕ}(f:ℕ→ℤ)(h:checked v n z w f=true):
  ayy v n z w:=by
 refine⟨dFm.read w f,fun y hy=>if_neg (not_le.mpr hy),?_⟩
 intro x hx hw hn
 have hh:=m9F h hx
 simp only[if_pos (And.intro hw hn),decide_eq_true_eq,m9z] at hh
 rw[←ZMod.intCast_mod]
 change ((_%(2130706433:ℤ):ℤ):ZMod 2130706433)=_
 rw[hh]
 split<;>simp
def qYV:ℕ→ℤ
 | 0=> -204
 | 1=> -99
 | 2=> -36
 | 3=> -8
 | 5=> -1065353216
 | 32=> -36
 | 33=> -13
 | 34=>1065353214
 | 512=> -36
 | 513=> -13
 | 514=>1065353214
 | _=>0
def qYW:ℕ→ℤ
 | 0=> -162
 | 1=>1065353191
 | 2=>6
 | 3=>6
 | 4=>2
 | 5=> -532676608
 | 32=> -36
 | 33=> -2
 | 34=>532676610
 | 35=> -1065353216
 | 64=> -5
 | 512=>1065353193
 | 513=> -1065353216
 | 514=> -532676607
 | 544=>1065353214
 | _=>0
theorem rH7(v:Tri)(hv:wt v=9)(hn:size v=6):
  ayy v 6 1 5:=by
 have he:v=(3,3,0)∨v=(4,1,1):=by
  rcases v with ⟨i,j,r⟩
  change i+2*j+3*r=9 at hv
  change i+j+r=6 at hn
  simp only[Prod.mk.injEq]
  omega
 rcases he with rfl|rfl
 · exact dUn qYV Kq
 · exact dUn qYW Kq
def q7R:ℕ→ℤ
 | 0=>204
 | 1=>105
 | 2=>42
 | 3=>7
 | 4=> -8
 | 5=>1065353206
 | 6=> -7
 | 7=>1065353214
 | 32=>105
 | 33=>47
 | 34=> -1065353202
 | 36=>1065353213
 | 37=> -2
 | 64=>47
 | 65=> -1065353199
 | 66=>4
 | 96=>16
 | 97=>4
 | 512=>87
 | 513=>37
 | 514=> -1065353206
 | 516=>1065353215
 | 544=>35
 | 545=> -1065353205
 | 546=>2
 | 576=>8
 | 1024=>23
 | 1025=> -1065353211
 | _=>0
def q7S:ℕ→ℤ
 | 0=>162
 | 1=> -1065353080
 | 2=>105
 | 3=> -1065353143
 | 4=>46
 | 5=>532676633
 | 6=> -1065353206
 | 7=>532676611
 | 32=> -1065353122
 | 33=>71
 | 34=> -532676561
 | 35=>27
 | 36=> -532676596
 | 37=> -1065353213
 | 64=> -1065353173
 | 65=>532676635
 | 66=>13
 | 67=>4
 | 96=>12
 | 97=>4
 | 512=>81
 | 513=> -1065353158
 | 514=> -532676572
 | 515=>18
 | 516=>532676614
 | 544=> -1065353183
 | 545=> -532676590
 | 546=> -1065353210
 | 576=>6
 | 1024=> -1065353193
 | 1025=>532676618
 | _=>0
theorem rH8(v:Tri)(hv:wt v=9)(hn:size v=6):
  ayy v 6 3 7:=by
 have he:v=(3,3,0)∨v=(4,1,1):=by
  rcases v with ⟨i,j,r⟩
  change i+2*j+3*r=9 at hv
  change i+j+r=6 at hn
  simp only[Prod.mk.injEq]
  omega
 rcases he with rfl|rfl
 · exact dUn q7R Kq
 · exact dUn q7S Kq
def rH5:ℕ→ℤ
 | 0=>168
 | 1=>42
 | 3=> -7
 | 4=> -4
 | 5=> -1
 | 32=>42
 | 33=>5
 | 34=> -2
 | 35=> -1
 | 64=>6
 | 512=>42
 | 513=>5
 | 514=> -2
 | 515=> -1
 | 544=>6
 | 1024=>6
 | _=>0
def rH6:ℕ→ℤ
 | 0=>1065353185
 | 1=> -532676624
 | 2=>532676603
 | 4=> -1065353215
 | 5=> -266338303
 | 6=> -799014912
 | 32=>1065353206
 | 33=> -4
 | 34=> -799014913
 | 35=> -799014912
 | 36=> -532676608
 | 64=>266338302
 | 65=>1065353216
 | 512=>532676599
 | 513=> -3
 | 514=>266338304
 | 515=> -799014912
 | 544=> -799014914
 | 545=>532676608
 | 1024=>266338303
 | _=>0
theorem rH9(v:Tri)(hv:wt v=9)(hn:size v=7):
  ayy v 7 2 6:=by
 have he:v=(5,2,0)∨v=(6,0,1):=by
  rcases v with ⟨i,j,r⟩
  change i+2*j+3*r=9 at hv
  change i+j+r=7 at hn
  simp only[Prod.mk.injEq]
  omega
 rcases he with rfl|rfl
 · exact dUn rH5 Kq
 · exact dUn rH6 Kq
def arh(n z:ℕ):ℕ:=
 if n=6∧z=1 then 4 else if n=6∧z=3 then 2 else if n=7∧z=2 then 3
 else fzM 9 n z
theorem restore[Fact (Nat.Prime 2130706433)]{n:ℕ}{v:Tri}(hv:wt v=9)(hn:size v=n)(hu:n≤9)(z:ℕ):
  ayy v n z (9-arh n z):=by
 unfold arh
 split
 next h=>obtain⟨rfl,rfl⟩:=h;exact rH7 v hv hn
 split
 next h=>obtain⟨rfl,rfl⟩:=h;exact rH8 v hv hn
 split
 next h=>obtain⟨rfl,rfl⟩:=h;exact rH9 v hv hn
 exact fAu (show(2:ZMod 2130706433)≠0 by decide) z hv hu
end aaa.adI.c2Q.rH2
end
section
/- The lifting argument specializes Harvest.lift_single from CrossJetToll19 to the three extra moment identities. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.rH2
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n:ℕ}
open fzj.Corner
theorem rH3[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=9)(hH:Raw.index H=9)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (heq:size (pos ν)=n)(hn:n≤9)(hmin:∀x∈H.support,ord x=9→n≤size (pos x))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+arh n z≤ν.degree+z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=9:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+9)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 letI:Fact (Nat.Prime 2130706433):=CharP.char_is_prime_of_pos k 2130706433
 obtain⟨f,hf,hf'⟩:=restore h₀ heq hn z
 have hv:∀x,wt x≤9→9≤wt x+z→(wt x=9→n≤size x) →
   (moment x f:Polynomial k)=if x=pos ν then 1 else 0:=by
  intro x hx he hn
  have hq:=congrArg (ZMod.castHom (dvd_refl 2130706433) (Polynomial k)) (hf' x hx he hn)
  simpa only[map_intCast,apply_ite,map_one,map_zero] using hq
 have h₁:=fAj hν h₀ he' hg hG hv hmin β j
 have h₂:m+9<(size (pos ν)+j)+(9-arh n z)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (fAn (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+arh n z≤ν.degree+z+j
 have hx:arh n z≤9:=by
  unfold arh fzM
  split_ifs<;>first | omega | (unfold aaK;omega)
 omega
def second(n:ℕ):=if n≤6 then 4 else 5
def arP(n:ℕ):=if n=5 then 5 else if n≤7 then 6 else 7
theorem rH4(hn:5≤n)(hu:n≤9)(z:ℕ):
  second n≤arh n z+z∧arP n≤2*arh n z+z∧arP n≤arh n z+2*z:=by
 by_cases hx:z≤9
 · interval_cases n<;>interval_cases z<;>decide
 unfold second arP
 split_ifs<;>omega
open ce2.ce0 bF1 bF1.c5K bF1.bGQ
theorem up[CharP k 2130706433](hν:ν 0=0)(hw:ord ν=9)(hH:Raw.index H=9)
  (hf:fiber H ν≠0)(hn:5≤ν.degree)(hu:ν.degree≤9)
  (hmin:∀x∈H.support,ord x=9→ν.degree≤size (pos x))(hm:ajj α β H m):
  m+second ν.degree≤ν.degree+level α β 2 (fiber H ν) ∧
  2*m+arP ν.degree≤2*ν.degree+mid α β (fiber H ν) ∧
  m+arP ν.degree≤ν.degree+level α β 3 (fiber H ν):=by
 have hx:size (pos ν)=ν.degree:=by rw[c6o ν,hν,zero_add]
 have hslot:=fun j=>rH3 (j:=j) hν hw hH (c2W H ν) hx hu hmin hm
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,he⟩:=c5L hf α β 2
   rw[he]
   have h₁:=hslot j hj
   have h₂:=rH4 hn hu
    (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) (fiber H ν)).coeff j))
   omega
 · obtain⟨j,hj,he⟩:=c5O hf α β
   rw[he]
   have h₁:=hslot j hj
   have h₂:=rH4 hn hu
    (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) (fiber H ν)).coeff j))
   omega
 · obtain⟨j,hj,he⟩:=c5L hf α β 3
   rw[he]
   have h₁:=hslot j hj
   have h₂:=rH4 hn hu
    (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) (fiber H ν)).coeff j))
   omega
end aaa.adI.c2Q.rH2
end
end
end
section
section
namespace aaa.adI.dgT
open Finset bF1 bGQ
def Triple(d a r p w c u t v z:ℕ):Prop:=
 0<z∧u*(2*d-2)+t*d≤z*w ∧
 u*(132178*d*(d-1))+t*(d*132178)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  ∀q∈Icc (x+y) (min (3*x) (2*y)),
  z*(a*x+r*y+p*q)≤u*c5K.density x y q+t*(if y=d then x else 0)+v
instance (d a r p w c u t v z:ℕ):Decidable (Triple d a r p w c u t v z):=by
 unfold Triple
 infer_instance
theorem Triple.dcw{d a r p w c u t v z:ℕ}(h:Triple d a r p w c u t v z):
  c2O 132178 d a r p 0 0 0 w c u t v z:=by
 refine⟨h.1,h.2.1,h.2.2.1,?_⟩
 intro x hx y hy hxy hyx q hq j hj s _ l hl
 have hs:c5K.density x y q≤bGQ.density x y q j s l:=by
  unfold bGQ.density
  omega
 have ht:(if y=d then x else 0)≤(if l=d then x else 0):=by
  have:=(mem_Icc.mp hj).1
  have ht:=(mem_Icc.mp hl)
  split<;>split<;>omega
 simp only[zero_mul,add_zero]
 exact(h.2.2.2 x hx y hy hxy hyx q hq).trans
  (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left u hs)
   (Nat.mul_le_mul_left t ht)) _)
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
open bF1
theorem rH0:bGQ.Net 132178 18 3778769 462018 963002 964649 0 0 10485760 1443658467872:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨65525713,0,154206174,20,by decide+kernel⟩
 · exact⟨36637084,8632973,289136577,25,by decide+kernel⟩
 · exact⟨156418543,27516184,1200920742,100,by decide+kernel⟩
 · exact⟨106581328,18414007,1632329608,100,by decide+kernel⟩
 · exact⟨86814813,0,1991061214,100,by decide+kernel⟩
 · exact⟨74544971,0,2276329725,100,by decide+kernel⟩
 · exact⟨66147273,0,2537943445,100,by decide+kernel⟩
 · exact⟨27720074,3418729,1456346419,50,by decide+kernel⟩
 · exact⟨54995955,5864879,2981846907,100,by decide+kernel⟩
 · exact⟨48657293,0,3359098734,100,by decide+kernel⟩
 · exact⟨20993089,0,1907036508,50,by decide+kernel⟩
 · exact⟨18049239,2448340,2143859106,50,by decide+kernel⟩
 · exact⟨33874189,6259071,4557222001,100,by decide+kernel⟩
 · exact⟨32656513,0,4802811727,100,by decide+kernel⟩
 · exact⟨30107253,0,5168035062,100,by decide+kernel⟩
 · exact⟨27843759,0,5543398970,100,by decide+kernel⟩
 · exact⟨26552939,0,5815934697,100,by decide+kernel⟩
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
open bF1
theorem rHx:bGQ.Net 132178 18 3026630 1381933 1157790 407297 0 0 10485760 1475115746532:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨303424327,0,819439346,100,by decide+kernel⟩
 · exact⟨5788954,3671451,61339736,5,by decide+kernel⟩
 · exact⟨139480587,51740549,1302548478,100,by decide+kernel⟩
 · exact⟨57397991,0,827956626,50,by decide+kernel⟩
 · exact⟨48002315,836043,959496090,50,by decide+kernel⟩
 · exact⟨868263,0,21002455,1,by decide+kernel⟩
 · exact⟨713144,0,24880430,1,by decide+kernel⟩
 · exact⟨14789876,0,729173578,25,by decide+kernel⟩
 · exact⟨13774852,0,781680946,25,by decide+kernel⟩
 · exact⟨12225002,0,869409118,25,by decide+kernel⟩
 · exact⟨10775661,0,970941048,25,by decide+kernel⟩
 · exact⟨19240509,0,2144204172,50,by decide+kernel⟩
 · exact⟨18205197,0,2268331330,50,by decide+kernel⟩
 · exact⟨33767569,0,4865166030,100,by decide+kernel⟩
 · exact⟨31132081,0,5236017688,100,by decide+kernel⟩
 · exact⟨292085,0,55602275,1,by decide+kernel⟩
 · exact⟨275856,0,58726040,1,by decide+kernel⟩
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
open bF1
theorem rId:bGQ.Net 132178 16 2218913 2055680 0 207814 883011 0 10485760 1486613930828:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨73644314,0,209283372,25,by decide+kernel⟩
 · exact⟨25979039,21686236,313925058,25,by decide+kernel⟩
 · exact⟨132831137,60606483,1342445178,100,by decide+kernel⟩
 · exact⟨28444693,0,422025616,25,by decide+kernel⟩
 · exact⟨22694454,0,507357986,25,by decide+kernel⟩
 · exact⟨41670403,0,1102381122,50,by decide+kernel⟩
 · exact⟨35291129,0,1271902956,50,by decide+kernel⟩
 · exact⟨62930117,0,2819282988,100,by decide+kernel⟩
 · exact⟨57947959,0,3041319873,100,by decide+kernel⟩
 · exact⟨50938857,0,3412802281,100,by decide+kernel⟩
 · exact⟨46328731,0,3721680723,100,by decide+kernel⟩
 · exact⟨8485827,0,806975610,20,by decide+kernel⟩
 · exact⟨7728741,0,878624812,20,by decide+kernel⟩
 · exact⟨17484751,0,2401845972,50,by decide+kernel⟩
 · exact⟨6515969,0,1026199987,20,by decide+kernel⟩
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
open bF1
theorem rIa:bGQ.Net 132178 14 1473370 885257 0 526874 1415313 0 10485760 1498726317544:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨2852576,0,8557728,1,by decide+kernel⟩
 · exact⟨142628799,0,1283659206,100,by decide+kernel⟩
 · exact⟨71258559,0,712278287,50,by decide+kernel⟩
 · exact⟨56939887,0,855093195,50,by decide+kernel⟩
 · exact⟨94248179,0,2004660315,100,by decide+kernel⟩
 · exact⟨85477461,0,2191857414,100,by decide+kernel⟩
 · exact⟨71314399,0,2560097036,100,by decide+kernel⟩
 · exact⟨29714333,0,1493991716,50,by decide+kernel⟩
 · exact⟨13323552,0,824677694,25,by decide+kernel⟩
 · exact⟨4746419,0,365634707,10,by decide+kernel⟩
 · exact⟨43310901,0,3977984211,100,by decide+kernel⟩
 · exact⟨9985141,0,1072672760,25,by decide+kernel⟩
 · exact⟨18542561,0,2300419446,50,by decide+kernel⟩
end aaa.adI.dgT
end
section
namespace aaa.adI.dgT
open bF1
theorem rIe:bGQ.Net 132178 18 1784369 1361567 1992752 0 0 0 10485760 1540651745363:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨63249708,0,230072584,25,Triple.dcw Kq⟩
 · exact⟨99637600,3722757,574501636,50,Triple.dcw Kq⟩
 · exact⟨6633753,0,53895540,4,Triple.dcw Kq⟩
 · exact⟨57299141,0,891453576,50,Triple.dcw Kq⟩
 · exact⟨1048576,0,19401358,1,Triple.dcw Kq⟩
 · exact⟨42099407,0,1165444325,50,Triple.dcw Kq⟩
 · exact⟨16555717,0,707952304,25,Triple.dcw Kq⟩
 · exact⟨11776851,0,630337427,20,Triple.dcw Kq⟩
 · exact⟨13506211,0,856371920,25,Triple.dcw Kq⟩
 · exact⟨2383167,0,191061382,5,Triple.dcw Kq⟩
 · exact⟨41782511,0,4271628665,100,Triple.dcw Kq⟩
 · exact⟨19561671,0,2281442513,50,Triple.dcw Kq⟩
 · exact⟨9071763,0,1224495555,25,Triple.dcw Kq⟩
 · exact⟨8316082,0,1323363230,25,Triple.dcw Kq⟩
 · exact⟨31155187,0,5633222172,100,Triple.dcw Kq⟩
 · exact⟨14584733,0,2995290872,50,Triple.dcw Kq⟩
 · exact⟨13654237,0,3182681461,50,Triple.dcw Kq⟩
end aaa.adI.dgT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.dgT
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open c2Q.rH2 c2Q
open cdo (norm)
open scoped Classical Pointwise
def Tail(b n m L S:ℕ):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  b≤d+n→w*132178≤c→norm a r p o f g*262144≤178286*w →
  norm a r p o f g*262144*(132178+m)≤178286*c →
  norm a r p o f g*S +
   (r*rH2.second n+p*rH2.arP n+o*rH2.arP n+f*fzB 9 n 3 1+g*fzB 9 n 1 3)*262144+
   w*(132178*b)≤w*L+norm a r p o f g*n*262144+c*(b-n)
def rIc(b m δ γ:ℕ):Prop:=
 (m≤5500∧δ≤γ+1900+(23-b)*3800) ∨
 (m≤8500∧δ+3700≤γ+(23-b)*8500) ∨
 (m≤14750∧δ+64700≤γ+(23-b)*14750)
instance (b m δ γ:ℕ):Decidable (rIc b m δ γ):=by
 unfold rIc
 infer_instance
def rIv(b m δ γ:ℕ):Prop:=rIt b m δ γ∧rIc b m δ γ
instance (b m δ γ:ℕ):Decidable (rIv b m δ γ):=by
 unfold rIv
 infer_instance
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{μ:I→ℕ}{ν:Shape}
 {b n m δ γ L S:ℕ}
theorem Tail.raise(h:Tail b n m L S){j:ℕ}(hm:m≤j):Tail b n j L S:=by
 intro d a r p o f g w c hnet hb hc hw hm'
 exact h hnet hb hc hw ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)).trans hm')
theorem rIw(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hν:ν 0=0)(hw:ord ν=9)(hH:Raw.index H=9)
  (hf:fiber H ν≠0)(hn:5≤ν.degree)(hu:ν.degree≤9)
  (hmin:∀x∈H.support,ord x=9→ν.degree≤size (pos x))
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m):
  Tail H.totalDegree ν.degree m (altitude 132178 H) (∑i,μ i):=by
 have hx (i:I):=fzC hν hw hH (c2W H ν) hf hu hmin (hm i)
 have hy (i:I):=up hν hw hH hf hn hu hmin (hm i)
 have he:(3*rH2.second ν.degree+2)/3=rH2.second ν.degree:=by omega
 have hr:c2R (aSW ρ) (word ρ fam) μ H ν (3*rH2.second ν.degree):=by
  intro i
  rw[he]
  exact⟨(hx i).1,(hy i).1⟩
 intro d a r p o f g w c hnet hd hc hw' hp
 have h:=bGQ.c2U E (aTl ρ) IRSProfile.card_index hnet hf hd
  (hl.line _ hw' hp) hc hr (fun i=>(hy i).2.1) (fun i=>(hy i).2.2)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 rw[he] at h
 exact h
end aaa.adI.dgT
end
end
section
namespace aaa.adI.dgT
variable{b L S m δ γ n:ℕ}
theorem rIh(hb:b≤23)(h:Tail b 5 5500 L S):
  7131440*S+3011071705088+10485760*(132178*b) ≤
   10485760*L+9347321036800+1443658467872*(b-5):=by
 exact h rH0 (by omega) Dp Dp Dp
theorem rIi(hb:b≤23)(h:Tail b 6 5500 L S):
  7131440*S+3516393848832+10485760*(132178*b) ≤
   10485760*L+11216785244160+1443658467872*(b-6):=by
 exact h rH0 (by omega) Dp Dp Dp
theorem rIf(hb:b≤23)(h:Tail b 5 8500 L S):
  7131440*S+3500452610048+10485760*(132178*b) ≤
   10485760*L+9347321036800+1475115746532*(b-5):=by
 exact h rHx (by omega) Dp Dp Dp
theorem rIg(hb:b≤23)(h:Tail b 6 8500 L S):
  7131440*S+3910730776576+10485760*(132178*b) ≤
   10485760*L+11216785244160+1475115746532*(b-6):=by
 exact h rHx (by omega) Dp Dp Dp
theorem rIk(hb:b≤23)(h:Tail b 7 8500 L S):
  7131440*S+4641616297984+10485760*(132178*b) ≤
   10485760*L+13086249451520+1486613930828*(b-7):=by
 exact h rId (by omega) Dp Dp Dp
theorem rIl(hb:b≤23)(h:Tail b 8 8500 L S):
  7131440*S+4927569526784+10485760*(132178*b) ≤
   10485760*L+14955713658880+1486613930828*(b-8):=by
 exact h rId (by omega) Dp Dp Dp
theorem rIj(hb:b≤23)(h:Tail b 9 8500 L S):
  7131440*S+5466284359680+10485760*(132178*b) ≤
   10485760*L+16825177866240+1498726317544*(b-9):=by
 exact h rIa (by omega) Dp Dp Dp
theorem rIm(hb:b≤23)(h:Tail b 5 14750 L S):
  7131440*S+4039646380032+10485760*(132178*b) ≤
   10485760*L+9347321036800+1540651745363*(b-5):=by
 exact h rIe (by omega) Dp Dp Dp
theorem rIo(hb:b≤23)(h:Tail b 6 14750 L S):
  7131440*S+4562034360320+10485760*(132178*b) ≤
   10485760*L+11216785244160+1540651745363*(b-6):=by
 exact h rIe (by omega) Dp Dp Dp
theorem rIp(hb:b≤23)(h:Tail b 7 14750 L S):
  7131440*S+4918960979968+10485760*(132178*b) ≤
   10485760*L+13086249451520+1540651745363*(b-7):=by
 exact h rIe (by omega) Dp Dp Dp
theorem rIq(hb:b≤23)(h:Tail b 8 14750 L S):
  7131440*S+5441348960256+10485760*(132178*b) ≤
   10485760*L+14955713658880+1540651745363*(b-8):=by
 exact h rIe (by omega) Dp Dp Dp
theorem rIr(hb:b≤23)(h:Tail b 9 14750 L S):
  7131440*S+5441348960256+10485760*(132178*b) ≤
   10485760*L+16825177866240+1540651745363*(b-9):=by
 exact h rIe (by omega) Dp Dp Dp
theorem rIs(hb:20≤b∧b≤23)(hn:5≤n)(ht:n≤9)
  (h:Tail b n m L S)(hp:rIc b m δ γ):
  178286*S+262144*δ≤262144*(L+46108+γ):=by
 rcases hp with ⟨hm,hd⟩|⟨hm,hd⟩|⟨hm,hd⟩
 · interval_cases n
   · have:=rIh hb.2 (h.raise (by omega))
     omega
   · have:=rIi hb.2 (h.raise (by omega))
     omega
   · have:=rIk hb.2 (h.raise (by omega))
     omega
   · have:=rIl hb.2 (h.raise (by omega))
     omega
   · have:=rIj hb.2 (h.raise (by omega))
     omega
 · interval_cases n
   · have:=rIf hb.2 (h.raise (by omega))
     omega
   · have:=rIg hb.2 (h.raise (by omega))
     omega
   · have:=rIk hb.2 (h.raise (by omega))
     omega
   · have:=rIl hb.2 (h.raise (by omega))
     omega
   · have:=rIj hb.2 (h.raise (by omega))
     omega
 · interval_cases n
   · have:=rIm hb.2 (h.raise (by omega))
     omega
   · have:=rIo hb.2 (h.raise (by omega))
     omega
   · have:=rIp hb.2 (h.raise (by omega))
     omega
   · have:=rIq hb.2 (h.raise (by omega))
     omega
   · have:=rIr hb.2 (h.raise (by omega))
     omega
end aaa.adI.dgT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cfm
open ce2.ce0 bF2
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
theorem cfY{P:ce2.ce0.Biv k}
  {a b w c d:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
  (h:¬cfL pin msg d a b w c P):
  ∃Q:ce2.ce0.Biv k,Irreducible Q∧Q.natDegree=1 ∧
   w*height d Q+c<(a+b)*(∑i,agree pin msg Q i)+w*d:=by
 unfold cfL at h
 push Not at h
 obtain⟨Q,_,hp,hd,ht⟩:=h
 refine⟨Q,hp,hd,ht.trans_le (Nat.add_le_add_right ?_ _)⟩
 rw[mul_sum]
 apply sum_le_sum
 intro i _
 rw[add_mul]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (dbR hp.ne_zero _ _).1) _
theorem cfP{ι:Type} [Fintype ι]{P:ce2.ce0.Biv k}
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k):(∑i,agree pin msg P i)≤262144:=by
 refine(sum_le_sum (s:=univ) (fun i _=>cfO hp hd pin msg i)).trans ?_
 rw[sum_const,card_univ,hc,smul_eq_mul,mul_one]
theorem cfZ(H:ahI k)(hh:h≤1107):
  altitude 132178 H+h*H.totalDegree≤altitude (131071+h) H+1107*H.totalDegree:=by
 have hd:altitude 132178 H≤altitude (131071+h) H+(1107-h)*H.totalDegree:=by
  refine aFw.mpr fun x hx=> ?_
  have h₀:=Nat.add_le_add (Raw.af6 (131071+h) H x hx)
   (Nat.mul_le_mul_left (1107-h) (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
  rw[add_assoc,←add_mul,show 131071+h+(1107-h)=132178 by omega] at h₀
  exact h₀
 have hc:=Nat.add_le_add_right hd (h*H.totalDegree)
 rw[add_assoc,←add_mul,Nat.sub_add_cancel hh] at hc
 exact hc
end cfm
end aaa.adI
end
end
section
/-! The six local estimates at all weights. No degree condition
on the last coordinate is needed. A 'Goal' is an arbitrary payment condition
indexed by (L,h,x,s,U,r) where x is the height of an optional linear mark.
The unmarked case is available directly through upper. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cfm.fzA
open ce2.ce0 bF2
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
structure af2 where
 dim:ℕ
 a:ℕ
 r:ℕ
 p:ℕ
 o:ℕ
 f:ℕ
 g:ℕ
 w:ℕ
 c:ℕ
namespace af2
variable{v:af2}
structure Valid(b n:ℕ) (v:af2):Prop where
 net:bGQ.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
 fits:b≤v.dim+n
 scale:cdo.norm v.a v.r v.p v.o v.f v.g=10000
 height:v.w*132178≤v.c
def Cap(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)(v:af2):Prop:=
 cfL (aSW ρ) (word ρ fam) 132178 0 10000 v.w v.c P
def base(b u n:ℕ)(v:af2):=bar b u n v.a v.r v.p v.o v.f v.g v.w v.c
def rule(b u n c w:ℕ)(v:af2):Rule:=
 ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩
def bGG(b u n L h s:ℕ)(v:af2):Prop:=
 10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
  (v.base b u n).g+(v.base b u n).f*(L+1107*b)
theorem c6l(hv:v.Valid b n):(v.base b u n).c=10000:=by
 exact hv.scale
theorem cfQ{ν:Shape}{μ:I→ℕ}(ad3:cfK ρ fam H μ u ν)
  (hh:h≤1107)(hv:v.Valid H.totalDegree ν.degree)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.bGG H.totalDegree u ν.degree (altitude (131071+h) H) h (∑i,μ i):=by
 have hline:bGQ.Line (aSW ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold bGQ.Line
  change cfL _ _ _ 0 (cdo.norm _ _ _ _ _ _) _ _ _
  rw[hv.scale]
  exact hc
 have hu:(v.base H.totalDegree u ν.degree).cfM (altitude 132178 H) (∑i,μ i):=
  ad3 hv.net hv.fits hline hv.height
 unfold cfI.cfM at hu
 rw[c6l hv] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (cfZ H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold bGG
 rw[Nat.mul_add _ (altitude _ _)]
 omega
end af2
variable{v v':af2}
def cfJ(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:af2,v.Valid b n→v.Cap ρ fam P→v.bGG b u n L h s
theorem upper{E:Type} [Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  {μ:I→ℕ}(hh:H≠0)(hx:Raw.index H=u)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(ht:h≤1107):
  ∃n:ℕ,(u+2)/3≤n∧n≤u∧n≤H.totalDegree ∧
   ∃P:ce2.ce0.Biv k,cfJ ρ fam P H.totalDegree u n
     (altitude (131071+h) H) h (∑i,μ i):=by
 obtain⟨ν,hn,hn',h₀,hc⟩:=basis (E:=E) hh hx hm
 exact⟨_,hn,hn',h₀,fiber H ν,fun _ hv hl=>af2.cfQ hc ht hv hl⟩
end cfm.fzA
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cfm.fzA
open ce2.ce0 bF2
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
-- Witnesses from CrossLight21v10n0x19, entry 5.
private theorem rNi:bGQ.Net 132178 16 3130 3280 1372 846 0 0 16344 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4502,0,10996,1,by decide+kernel⟩
 · exact⟨1372,2063,17256,1,by decide+kernel⟩
 · exact⟨13506,11992,188964,9,by decide+kernel⟩
 · exact⟨4116,1382,77682,3,by decide+kernel⟩
 · exact⟨16194,2974,289956,11,by decide+kernel⟩
 · exact⟨1250,0,31118,1,by decide+kernel⟩
 · exact⟨5498,0,174390,5,by decide+kernel⟩
 · exact⟨1000,0,37866,1,by decide+kernel⟩
 · exact⟨54078,152,2898170,65,by decide+kernel⟩
 · exact⟨16282,212,998522,21,by decide+kernel⟩
 · exact⟨31616,922,2336036,45,by decide+kernel⟩
 · exact⟨4258,208,412714,7,by decide+kernel⟩
 · exact⟨10467,529,1108989,18,by decide+kernel⟩
 · exact⟨20385,1307,2519026,38,by decide+kernel⟩
 · exact⟨90694,6920,13834414,189,by decide+kernel⟩
private def rNm:af2:=⟨16,3130,3280,1372,846,0,0,16344,2160460000⟩
-- Witnesses from BoxTop20v9n0x19, entry 1.
private theorem rNj:bGQ.Net 132178 15 2373 3250 645 852 745 0 16344 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4508,0,10984,1,by decide+kernel⟩
 · exact⟨1390,2051,17220,1,by decide+kernel⟩
 · exact⟨13524,11968,188856,9,by decide+kernel⟩
 · exact⟨4170,1322,77286,3,by decide+kernel⟩
 · exact⟨16212,2944,289656,11,by decide+kernel⟩
 · exact⟨1250,0,31124,1,by decide+kernel⟩
 · exact⟨5492,0,174570,5,by decide+kernel⟩
 · exact⟨1000,0,37866,1,by decide+kernel⟩
 · exact⟨54036,224,2899850,65,by decide+kernel⟩
 · exact⟨16240,236,1000706,21,by decide+kernel⟩
 · exact⟨31592,964,2339115,45,by decide+kernel⟩
 · exact⟨72332,3632,7035689,119,by decide+kernel⟩
 · exact⟨5220,272,557127,9,by decide+kernel⟩
 · exact⟨10185,667,1263990,19,by decide+kernel⟩
private def rNn:af2:=⟨15,2373,3250,645,852,745,0,16344,2160460000⟩
-- Witnesses from BoxCut22v8n6x19, entry 0.
private theorem rNk:bGQ.Net 132178 16 1487 2597 0 447 1694 387 16346 2160581588:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4875,0,10250,1,by decide+kernel⟩
 · exact⟨3388,3431,33224,2,by decide+kernel⟩
 · exact⟨5082,3224,60129,3,by decide+kernel⟩
 · exact⟨5082,43,69801,3,by decide+kernel⟩
 · exact⟨8173,0,121076,5,by decide+kernel⟩
 · exact⟨1250,0,31138,1,by decide+kernel⟩
 · exact⟨1025,0,36988,1,by decide+kernel⟩
 · exact⟨1000,0,37763,1,by decide+kernel⟩
 · exact⟨54162,8,2898953,65,by decide+kernel⟩
 · exact⟨30037,713,2136085,42,by decide+kernel⟩
 · exact⟨31664,838,2325120,45,by decide+kernel⟩
 · exact⟨72494,3344,6998116,119,by decide+kernel⟩
 · exact⟨15246,808,1702836,27,by decide+kernel⟩
 · exact⟨82494,4631,10068912,153,by decide+kernel⟩
 · exact⟨75058,4337,9568808,142,by decide+kernel⟩
private def rNo:af2:=⟨16,1487,2597,0,447,1694,387,16346,2160581588⟩
-- Witnesses from JointTrail22v17n0x19, entry 0.
private theorem rNl:bGQ.Net 132178 16 2138 4564 458 0 794 0 15817 2185894064:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4184,0,11632,1,by decide+kernel⟩
 · exact⟨1252,2282,17496,1,by decide+kernel⟩
 · exact⟨12552,13264,194688,9,by decide+kernel⟩
 · exact⟨3756,2060,81156,3,by decide+kernel⟩
 · exact⟨28372,10709,639116,22,by decide+kernel⟩
 · exact⟨1250,0,31634,1,by decide+kernel⟩
 · exact⟨15817,0,487290,14,by decide+kernel⟩
 · exact⟨15817,0,626520,16,by decide+kernel⟩
 · exact⟨2500,0,136100,3,by decide+kernel⟩
 · exact⟨15817,0,957180,20,by decide+kernel⟩
 · exact⟨5000,0,367170,7,by decide+kernel⟩
 · exact⟨5816,0,517406,9,by decide+kernel⟩
 · exact⟨15817,0,1583393,26,by decide+kernel⟩
 · exact⟨5000,0,595134,9,by decide+kernel⟩
 · exact⟨15817,0,2083684,30,by decide+kernel⟩
private def rNp:af2:=⟨16,2138,4564,458,0,794,0,15817,2185894064⟩
/-- The only special envelope, at b=20 and u=10. The caller supplies
the affine data at the new agreement count for the enlarged degree bound. -/
theorem rNq{E:Type} [Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  {μ:I→ℕ}(hh:H≠0)(hb:H.totalDegree=20)(hx:Raw.index H=10)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(ht:h≤1096)
  (ha:dej (aSW ρ) (word ρ fam) 132178 178276):
  10000*(∑i,μ i)+(3919986488+16346*(h*20))≤16346*(altitude (131071+h) H+1096*20):=by
 obtain⟨n,hn,hu,_,P,hp⟩:=upper (E:=E) hh hx hm (show h≤1107 by omega)
 rw[hb] at hp
 have aKV (v:af2) (hv:v.Valid 20 n) (hw:10000≤v.w) (hc:2160460000≤v.c):
   v.bGG 20 10 n (altitude (131071+h) H) h (∑i,μ i):=
  hp v hv (ha.ce5 (aTl ρ) IRSProfile.card_index (by omega) (by omega) P)
 have hd:=aFu (131071+h) hh
 rw[hb] at hd
 norm_num at hn
 interval_cases n
 · have h₀:=aKV rNm ⟨rNi,by decide,by decide,by decide⟩ Dp Dp
   change 10000*(∑i,μ i)+(48971415488+16344*(h*20))≤45053120000+16344*(altitude (131071+h) H+1107*20) at h₀
   omega
 · have h₀:=aKV rNn ⟨rNj,by decide,by decide,by decide⟩ Dp Dp
   change 10000*(∑i,μ i)+(49552850880+16344*(h*20))≤45514100000+16344*(altitude (131071+h) H+1107*20) at h₀
   omega
 · have h₀:=aKV rNo ⟨rNk,by decide,by decide,by decide⟩ Dp Dp
   change 10000*(∑i,μ i)+(49910983824+16346*(h*20))≤45976782232+16346*(altitude (131071+h) H+1107*20) at h₀
   omega
 · have h₀:=aKV rNp ⟨rNl,by decide,by decide,by decide⟩ Dp Dp
   change 10000*(∑i,μ i)+(49972682664+15817*(h*20))≤46766702832+15817*(altitude (131071+h) H+1107*20) at h₀
   omega
 · have h₀:=aKV rNp ⟨rNl,by decide,by decide,by decide⟩ Dp Dp
   change 10000*(∑i,μ i)+(50300886952+15817*(h*20))≤47202248768+15817*(altitude (131071+h) H+1107*20) at h₀
   omega
 · have h₀:=aKV rNp ⟨rNl,by decide,by decide,by decide⟩ Dp Dp
   change 10000*(∑i,μ i)+(50509029288+15817*(h*20))≤47637794704+15817*(altitude (131071+h) H+1107*20) at h₀
   omega
 · have h₀:=aKV rNp ⟨rNl,by decide,by decide,by decide⟩ Dp Dp
   change 10000*(∑i,μ i)+(52033658792+15817*(h*20))≤48073340640+15817*(altitude (131071+h) H+1107*20) at h₀
   omega
end cfm.fzA
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.dgT
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open c2Q
theorem rNx{b n m L S δ γ:ℕ}(hb:b≤23)(hlo:9≤b)(hn:5≤n)(ht:n≤9)
  (h:Tail b n m L S)(hm:m≤5500)(hp:δ≤γ+1900+(23-b)*3800):
  178286*S+262144*δ≤262144*(L+46108+γ):=by
 interval_cases n
 · have:=rIh hb (h.raise (by omega))
   omega
 · have:=rIi hb (h.raise (by omega))
   omega
 · have:=rIk hb (h.raise (by omega))
   omega
 · have:=rIl hb (h.raise (by omega))
   omega
 · have:=rIj hb (h.raise (by omega))
   omega
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{μ:I→ℕ}
 {m δ γ:ℕ}
theorem rNt(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hh:H≠0)(hb:H.totalDegree≤23)(hlo:9≤H.totalDegree)(hu:Raw.index H=9)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m)
  (hprice:rIt H.totalDegree m δ γ)
  (hmx:m≤5500)(hp:δ≤γ+1900+(23-H.totalDegree)*3800):
  178286*(∑i,μ i)+262144*δ≤262144*(altitude 132178 H+46108+γ):=by
 obtain⟨ν,hν,hw,hf,hn,hn',_,hmin⟩:=cfm.Jet.exists_minimal hh hu
 by_cases htop:5≤ν.degree
 · have ht:Tail H.totalDegree ν.degree m (altitude 132178 H) (∑i,μ i):=rIw E hν hw hu hf htop hn' hmin hm hl
   exact rNx hb hlo htop hn' ht hmx hp
 have hs:ν.degree=3∨ν.degree=4:=by omega
 have he:fzB 9 ν.degree 1 1=ν.degree:=by
  rcases hs with h|h<;>rw[h]<;>decide
 have hlocal (i:I):
   μ i≤ν.degree+ce2.ce0.level (aSW ρ i) (word ρ fam i) 1 (fiber H ν) ∧
   μ i≤ce2.ce0.level (aSW ρ i) (word ρ fam i) 2 (fiber H ν):=by
  have hx:=fzC hν hw hu (c2W H ν) hf hn' hmin (hm i)
  have hh':=hx.2.1
  rw[he] at hh'
  exact⟨hx.1,by omega⟩
 have hd:=dem hf
 have hheight:=fQ4 hf 132178
 rcases hs with h|h
 · rw[h] at hd hheight hlocal
   exact aK5 E rHL rHP hprice.1 (by omega) (by decide) hf hd hheight hl hlocal
 · rw[h] at hd hheight hlocal
   exact aK5 E rHT rHX hprice.2 (by omega) (by decide) hf hd hheight hl hlocal
theorem rNr(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  {h b:ℕ}(hh:H≠0)(hb:H.totalDegree=b)(hu:Raw.index H=9)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m)
  (hprice:rIt b m δ 0)(hb₀:b≤23)(hlo:9≤b)(hh₀:h≤1096)
  (hmx:m≤5500)(hp:δ≤1900+(23-b)*3800):
  178286*(∑i,μ i)+(262144*(132178+δ)+262144*(h*b)) ≤
   262144*(178286+11*b)+262144*(altitude (131071+h) H+1096*b):=by
 subst b
 have h₁:=rNt E hh hb₀ hlo hu hm hl hprice hmx (by omega)
 have h₂:=cfm.cfZ H (show h≤1107 by omega)
 omega
theorem dgW:rIt 11 5500 17850 0 :=Kq
theorem dhD:rIt 12 5500 17850 0 :=Kq
theorem djl:rIt 14 5500 17850 0 :=Kq
theorem dj5:rIt 15 5500 17850 0 :=Kq
theorem dkR:rIt 16 5500 17850 0 :=Kq
theorem dlG:rIt 17 5500 17850 0 :=Kq
theorem dmz:rIt 18 5500 10900 0 :=Kq
theorem dnw:rIt 19 2380 8549 0 :=Kq
theorem dou:rIt 20 2100 6729 0 :=Kq
theorem dpq:rIt 21 2100 4629 0 :=Kq
theorem dqr:rIt 22 1700 3479 0 :=Kq
theorem drx:rIt 23 1700 1779 0 :=Kq
open aap aap.bF8 ce2.ce0 bF2
open scoped Classical
/-- The internal reference gain 178286 is a dichotomy parameter.
The bound 178276 on the agreement set is not used here. -/
theorem rNw(hs:¬ Linear ρ fam m)(fit:ajh fam 132178):
  ∃(n:ℕ) (χ:I→ℕ),(∀i,χ i≤1)∧bF7 ρ fam χ n ∧
   132178≤n∧n≤178286-m ∧
   262144*(132167+m)+262144*n≤178286*(∑i,χ i)+262144*132167:=by
 unfold Linear at hs
 push Not at hs
 obtain⟨Q,hQ,hq,hfee⟩:=hs
 let χ:=agree (aSW ρ) (word ρ fam) Q
 have hc:∀i,χ i≤1:=cfO hQ hq _ _
 have hlim: ∑i,χ i≤262144:=by
  have h₀:=sum_le_sum (s:=univ) fun i _=>hc i
  rwa[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,mul_one] at h₀
 have hmark:bF7 ρ fam χ (height 132178 Q):=
  fun _ hT _ hm=>fRa hQ hq fit ρ hT hm
 have ho:132178≤height 132178 Q:=by
  simpa only[hq,mul_one] using cfV hQ.ne_zero 132178
 change 262144*(height 132178 Q+m)<178286*(∑i,χ i) at hfee
 refine⟨_,χ,hc,hmark,ho,by omega,?_⟩
 exact le_trans (by ring_nf;exact le_rfl:
   262144*(132167+m)+262144*height 132178 Q ≤
   262144*(height 132178 Q+m)+262144*132167)
   (Nat.add_le_add_right hfee.le _)
theorem rNs{h:ℕ}(H:ahI k)(hh:h≤1096):
  altitude 132167 H+h*H.totalDegree≤altitude (131071+h) H+1096*H.totalDegree:=by
 have hd:altitude 132167 H≤altitude (131071+h) H+(1096-h)*H.totalDegree:=by
  refine aFw.mpr fun x hx=> ?_
  have h₀:=Nat.add_le_add (Raw.af6 (131071+h) H x hx)
   (Nat.mul_le_mul_left (1096-h) (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
  rw[add_assoc,←add_mul,show 131071+h+(1096-h)=132167 by omega] at h₀
  exact h₀
 have hc:=Nat.add_le_add_right hd (h*H.totalDegree)
 rw[add_assoc,←add_mul,Nat.sub_add_cancel hh] at hc
 exact hc
private theorem rNu{j t x y z w:ℕ}
  (h₁:j+132167*t≤x+262144*t)(h₂:j+262144*w+2*132167*t≤2*x+262144*t)
  (h₃:x+y≤z):
  132167*j+(262144*(129977*w)+262144*y)≤262144*z:=by omega
theorem rNv{h b u w:ℕ}(hh:H≠0)(hb:H.totalDegree=b)
  (hu:Raw.index H=u)(hg:h≤1096)(hr:dcu u w)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  132167*(∑i,μ i)+(262144*(129977*w)+262144*(h*b)) ≤
   262144*(altitude (131071+h) H+1096*b):=by
 subst b
 obtain⟨t,_,_,h₁,h₂⟩:=nba hr hu hh (aTl ρ) IRSProfile.card_index hm 132167
 exact rNu h₁ h₂ (rNs H hg)
end aaa.adI.dgT
end
section
/-! Common interface to Pad, Ridge and Stem window payments. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.dfC
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
open dgT c2Q
abbrev Goal:=ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ Prop
variable{G:Goal}{b u h i j a m n w L r δ:ℕ}{z:Rule}
/-- Matches Range after the physical height change. The larger internal
height in Rack19.Linear remains 132178. -/
def aj0(G:Goal)(b i j r m n:ℕ)(z:Rule):Prop:=
 ∀L h x s U:ℕ,891≤h→h≤1096→i≤L→L≤j→m≤x→x≤n→(131071+h)*b≤L→
  (z.den*s+(z.fix+z.slope*(h*b))≤z.a4T+z.slope*(L+1096*b) ∧
   z.base+z.arh*x≤z.den*U+z.arh*132167)→G L h x s U r
theorem aj0.join(hp:aj0 G b i a r m n z)(hq:aj0 G b (a+1) j r m n z):
  aj0 G b i j r m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤a
 · exact hp L h x s U hf hh hl h₀ hm hn hd hg
 exact hq L h x s U hf hh (by omega) hr hm hn hd hg
def cfs{k:Type} [Field k](ρ:K →+* k)(fam:Family)(G:Goal)(L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  G L h n s (∑i,χ i) r
def Low(G:Goal)(b u i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132178→H.totalDegree=b→Raw.index H=u →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs ρ fam G (altitude (131071+h) H) h (∑i,μ i)
theorem Low.join(hl:Low G b u i L)(hr:Low G b u (L+1) j):Low G b u i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem plain(p:aj0 G b i j 0 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low G b u i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have hsum: ∑r,μ r≤262144*(b+u):=by
  calc
   _≤ ∑_r:I,(b+u):=sum_le_sum fun r _=>
    (aHV ha (hm r).divides).trans (by omega)
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 refine⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,?_⟩
 apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact aFu _ ha.prime.ne_zero
 simp[hsum]
theorem mean(hr:dcu u w)
  (p:aj0 G b i j 0 0 0 ⟨132167,262144*(129977*w),262144,0,0,0⟩):
  Low G b u i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 refine⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,?_⟩
 apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact aFu _ ha.prime.ne_zero
 refine⟨?_,by simp⟩
 simpa only[Nat.zero_add] using rNv ha.prime.ne_zero hb hu ht hr hm
private theorem rNy{s U:ℕ}
  (p:aj0 G b i j 0 0 0 ⟨178286,262144*(132178+δ),262144,262144*(178286+11*b),0,0⟩)
  (hs:891≤h)(ht:h≤1096)(hi:i≤L)(hj:L≤j)(hd:(131071+h)*b≤L)
  (fx:178286*s+(262144*(132178+δ)+262144*(h*b)) ≤
     262144*(178286+11*b)+262144*(L+1096*b)):G L h 0 s U 0:=by
 exact p L h 0 s U hs ht hi hj le_rfl le_rfl hd ⟨fx,by simp⟩
private theorem rNz{s U:ℕ}
  (q:aj0 G b i j 1 132178 (178286-m)
    ⟨178286,0,0,178286*(262144*(b+9)),262144*(132167+m),262144⟩)
  (hs:891≤h)(ht:h≤1096)(hi:i≤L)(hj:L≤j)
  (hlo:132178≤n)(hhi:n≤178286-m)(hd:(131071+h)*b≤L)
  (hsum:s≤262144*(b+9))
  (hfee:262144*(132167+m)+262144*n≤178286*U+262144*132167):
  G L h n s U 1:=by
 refine q L h n s U hs ht hi hj hlo hhi hd ⟨?_,hfee⟩
 simpa only[Nat.zero_mul,Nat.zero_add,Nat.add_zero] using (Nat.mul_le_mul_left 178286 hsum)
theorem aE3(hpr:rIt b m δ 0)(hbl:9≤b)(hbu:b≤23)
  (hmx:m≤5500)(hdx:δ≤1900+(23-b)*3800)
  (p:aj0 G b i j 0 0 0 ⟨178286,262144*(132178+δ),262144,262144*(178286+11*b),0,0⟩)
  (q:aj0 G b i j 1 132178 (178286-m)
    ⟨178286,0,0,178286*(262144*(b+9)),262144*(132167+m),262144⟩):
  Low G b 9 i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have hd:(131071+h)*b≤altitude (131071+h) H:=by
  rw[←hb]
  exact aFu _ ha.prime.ne_zero
 by_cases hlin:Linear ρ fam m
 · refine⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,?_⟩
   exact rNy p hs ht hi hj hd (rNr E ha.prime.ne_zero hb hu hm hlin hpr hbu hbl ht hmx hdx)
 obtain⟨n,χ,hχ,hmk,hlo,hhi,hfee⟩:=rNw hlin fit
 refine⟨1,n,χ,hχ,hmk,?_⟩
 have hsum: ∑r,μ r≤262144*(b+9):=by
  calc
   _≤ ∑_r:I,(b+9):=sum_le_sum fun r _=>
    (aHV ha (hm r).divides).trans (by omega)
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 exact rNz q hs ht hi hj hlo hhi hd hsum hfee
theorem net(p:aj0 G 20 i j 0 0 0 ⟨10000,3919986488,16346,0,0,0⟩):
  Low G 20 10 i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have had:dej (aSW ρ) (word ρ fam) 132178 178276:=by
  have occ (z:K) (hz:z∈fam.aaR):
    178276≤(∑i,if ((fam.g z).map ρ).eval (aSW ρ i)=word ρ fam i then 1 else 0:ℕ):=by
   obtain⟨s,hs,hh⟩:=aTj ρ fam hz
   calc
    _≤ s.card:=by omega
    _= ∑i∈s,(1:ℕ):=by simp
    _≤ ∑i∈s,if ((fam.g z).map ρ).eval (aSW ρ i)=word ρ fam i then 1 else 0:=
     sum_le_sum fun i hi=>by rw[if_pos (hh i hi)]
    _≤_:=sum_le_sum_of_subset (subset_univ _)
  obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp fam.many
  exact dej.dex (fun he=>hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective he)))
   ((Polynomial.natDegree_map_le ..).trans (fit x hx)) ((Polynomial.natDegree_map_le ..).trans (fit y hy))
   (occ x hx) (occ y hy)
 refine⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,?_⟩
 apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact aFu _ ha.prime.ne_zero
 refine⟨?_,by simp⟩
 simpa only[Nat.zero_add] using cfm.fzA.rNq (E:=E) ha.prime.ne_zero hb hu hm ht had
end aaa.adI.dfC
end
end
end
section
/-! A common interval ledger for the quadratic and higher-degree branches.
The physical rule uses the 1096 endpoint. The shared motion ledger expresses
that rule relative to its 1107 baseline via Rule.actual20. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.dfC
open abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 bGf
variable{G:Goal}{b u N i j m n r d σ agx p m₀:ℕ}{z:Rule}{f:dFG}
theorem dFJ(hp:Range b i j m n (z.dFI b)
  (fun L h x s U=>G L h x s U r)):aj0 G b i j r m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 apply hp L h x s U hf hh hl hr hm hn hd
 rw[Rule.dFN]
 exact hg
def dFK(chk:ℕ→ℕ→Bundle→Bool)(j:ℕ):ℕ→dFH→Bool
 | _,[]=>false
 | i,a :: adu=>
  chk i a.1 a.2 && if adu.isEmpty then decide (a.1=j) else dFK chk j (a.1+1) adu
theorem dFL{xs:dFH}{chk:ℕ→ℕ→Bundle→Bool}
  (buy:∀(l h:ℕ)(p:Bundle),chk l h p=true→aj0 G b l h r m n z)
  (hx:dFK chk j i xs=true):aj0 G b i j r m n z:=by
 induction xs generalizing i with
 | nil=>simp[dFK] at hx
 | cons a adu ih=>
  rw[dFK,Bool.and_eq_true] at hx
  have ha:=buy i a.1 a.2 hx.1
  split at hx
  · have he:a.1=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ha.join (ih hx.2)
def dFR(b u:ℕ)(f:dFG):ai8:=
 ⟨u,2*max (max b 8) (min 42 (u-2))-4,2*max u 7-10,1,2,f.agx⟩
def dFQ(b u N m₀:ℕ)(f:dFG):Bool:=
 let h:=dFR b u f
 decide (0<h.t∧h.t<h.s∧b≤42∧2*(u-3)+1≤7*h.t ∧
  0<f.steps∧f.steps<2130706433 ∧
  b*((37212*37212+2*37212)*h.s)≤f.steps*f.limit∧3*f.limit≤49200*h.t ∧
  ((f.extra≤1240∧f.steps*1240≤f.extra*21000000) ∨
   (1240≤f.extra∧f.steps≤21000000+(f.extra-1240)*12128)) ∧
  ((1≤f.extra∧7770000000+118040*(f.extra-1)≤h.agx^2) ∨
   (1240≤f.extra∧89000^2+118040*(f.extra-1240)≤h.agx^2)) ∧
  720*(0+1000000*(f.p+4))+ajM b u≤720*m₀ ∧
  10000000000000000≤0+1000000*(f.p+4) ∧
  2379734000000*(2*(u-3)+1)^2*b≤0+1000000*(f.p+4)∧u≤19 ∧
  720*(0+1000000*(f.p+1+4))+ajM b u≤720*m₀ ∧
  720*m₀+ai5.ajO b u≤720*N)
theorem dFP(h:dFQ b u N m₀ f=true):
  cfm.Pad.dcj b u N m₀ f.p (dFR b u f):=by
 simp only[dFQ,decide_eq_true_eq] at h
 obtain⟨ht,hs,hb,hu,hp,hq,hτ,hv,hr,hc,h₀,h₁,h₂,h₃,h₄,h₅⟩:=h
 have hm:0+1000000*(f.p+4)≤0+1000000*(f.p+1+4):=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_succ _) _)) _
 exact⟨⟨ht,hs,hb,hu,f.extra,f.steps,f.limit,hp,hq,hτ,hv,hr,hc⟩,
  ⟨h₀,h₁,h₂,h₃⟩,⟨h₄,h₁.trans hm,h₂.trans hm,h₃⟩,h₅,rfl,rfl,rfl,rfl⟩
theorem dFO(m₀:ℕ)(f:dFG)(xs:dFH)
  (h:dFQ b u N m₀ f=true)
  (hx:dFK (fun l h=>cfm.Pad.check b u r l h m n f.p
   (dFR b u f) (z.dFI b)) j i xs=true):
  aj0 (dck b u N) b i j r m n z:=by
 refine dFL ?_ hx
 intro l h₀ v ht
 exact dFJ (cfm.Pad.buy (dFP h) v ht)
theorem dFT(f:dFG)(xs:dFH)
  (h:f.dFW 2 1 u b u N=true)
  (hx:dFK (fun l h=>bCH.check d b u r l h m n f.p
   (f.dFX 2 1 u b u) (z.dFI b)) j i xs=true):
  aj0 (dfE d b u N) b i j r m n z:=by
 refine dFL ?_ hx
 intro l h₀ v ht
 exact dFJ (bCH.buy (dFG.dFV h) v ht)
theorem dFU(f:dFG)(xs:dFH)
  (h:f.dFW 2 1 u b u N=true)
  (he:bCJ.dFM σ agx b u N f.p)
  (hx:dFK (fun l h=>bCJ.check d σ agx b u r l h m n f.p
   (f.dFX 2 1 u b u) (z.dFI b)) j i xs=true):
  aj0 (bCJ.bGd d σ agx b u N) b i j r m n z:=by
 refine dFL ?_ hx
 intro l h₀ v ht
 exact dFJ (bCJ.buy (dFG.dFV h) he v ht)
private theorem dFS{fam:Family}(hf:ajh fam 132167):ajh fam 132178:=
 fun a ha=>(hf a ha).trans (by decide)
theorem dfF(hp:Low (dck b u N) b u i j):
  cfm.Pad.Low b u N i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha hf hb hu _ hm hs ht hi hj
 exact hp k E ρ fam F H h μ ha (dFS hf) hb hu hm hs ht hi hj
theorem dfG(hp:Low (dfE d b u N) b u i j):
  bCH.Low d b u N i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha hf hb hu hm hs ht hi hj
 exact hp k E ρ fam F H h μ ha (dFS hf) hb hu hm hs ht hi hj
theorem dio(hp:Low (bCJ.bGd d σ agx b u N) b u i j):
  bCJ.Low d σ agx b u N i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha hf hb hu hm hs ht hi hj
 exact hp k E ρ fam F H h μ ha (dFS hf) hb hu hm hs ht hi hj
end aaa.adI.dfC
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace jXQ
open bGf
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open aap.bQN (cf4)
structure Pack where
 v:cf4
 o:aiH
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
def aj0(dep b u gc N r i j m n:ℕ)(cost:ℕ→ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>bQN.dfE dep b u gc N L h x s U r cost)
def check(dep b u gc r i j m n p:ℕ)(cost:ℕ→ℕ)(row:ai8)(z:Rule)(pack:Pack):Bool:=
 decide (gc=pack.v.g) && jXP.test dep pack.o row b u gc pack.v.cut pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.check b u i j m n r pack.o.cap cost z
theorem buy(h:cfA.Info 2 1 u b u N p row)(pack:Pack)
  (ht:check dep b u gc r i j m n p cost row z pack=true):aj0 dep b u gc N r i j m n cost z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨heq,hpay⟩,ht⟩:=ht
 subst gc
 have hv:=cf4.cfu ht hf hh hl hr hm hn hd hg
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,_,hpay,hv⟩,he.1,he.2.2⟩
theorem aj0.bHP(h₁:aj0 dep b u gc N r i k m n cost z)(h₂:aj0 dep b u gc N r (k+1) j m n cost z):
  aj0 dep b u gc N r i j m n cost z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem aj0.b4F(h₁:aj0 dep b u gc N r i j m k cost z)(h₂:aj0 dep b u gc N r i j (k+1) n cost z):
  aj0 dep b u gc N r i j m n cost z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
def cfs(dep:ℕ){k:Type} [Field k](ρ:K →+* k)(fam:Family)(b u W L h gc:ℕ)(μ:I→ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  ( (∃cost:ℕ→ℕ,bQN.dfE dep b u gc W L h n (∑i,cost (μ i)) (∑i,χ i) r cost) ∨
   dfE dep b u W L h n (∑i,μ i) (∑i,χ i) r )
def Low(dep b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs dep ρ fam b u W (altitude (131071+h) H) h (c6Y.agd H) μ
theorem Low.glue(hl:Low dep b u W i L)(hr:Low dep b u W (L+1) j):Low dep b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem jXR(h:bCH.Low dep b u W i j):Low dep b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H y μ ha fit hb hu hm hs ht hi hj
 obtain⟨r,n,χ,hχ,hp,aXv⟩:=h k E ρ fam F H y μ ha fit hb hu hm hs ht hi hj
 exact⟨r,n,χ,hχ,hp,Or.inr aXv⟩
theorem bIM(hu₁:u≤17)(hb₁:b≤42)
  (cost:j≤1100000000)
  (hcert:Low dep b u (1000000000000*q) (131962*b) j):bCH.cfp dep b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ hs hdeg hdep
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.anE hi hj
 have ub:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 rcases hp with ⟨c₀,hp⟩|hp
 · exact bQN.jXS τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
    hh hχ hmark hp cost hj
 exact bF8.jXS τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
  hh hχ hmark hp cost hj
end jXQ
end aaa.adI
end
end
section
/-! Combining the angular ledger with physical trimming. -/
namespace aaa.aap.bQN
open Finset Module adI aab Biv Raw aaf
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:ahI k}{D:Polynomial k}
  {π:ahJ k →ₗ[k] ahJ k}{pin msg:ι→k}{μ:ι→ℕ}
  {o:aiH}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
  {a w b l t d n y:ℕ}
set_option backward.isDefEq.respectTransparency false
theorem uKs(hy:0<y)
  (hr:∀U:Submodule E (Polynomial Φ),U≤aab.ahN l (c6Y.clipped φ a w (a+w-y))→finrank E U≤b)
  (htest:ai9.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤afq φ l a w (w+1) →
    bFZ.Witness k φ l a w d n U→(∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈afq φ l a w (w+1),h≠0→ P t h)
  (hp:c6Y.dRW φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈ajy φ pin msg μ H D π l a w d n y,
   h∈afq φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>ajy φ pin msg μ H D π l a w d n r⊓aab.ahN l (c6Y.clipped φ a w (a+w-y))
 have hw:Antitone W:=by
  intro i j hij
  exact inf_le_inf_right _ (aLn hij)
 let V:=fun r=>ajy φ pin msg μ H D π l a w d n r
 have hle (r:ℕ):V r≤afq φ l a w (w+1):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact ahQ φ (ajv (ajl hh.1))
 have sub (r:ℕ):W r≤V r:=inf_le_left
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le ((sub r).trans (hle r))
 simp only[ai9.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,ad3⟩:=htest
 by_contra! hbad
 have hwitness (r:ℕ):bFZ.Witness k φ l a w d n (V r):=by
  rintro ⟨P,hP,hz⟩
  by_contra! he
  apply hz
  have hle':V r≤ ⊥ := by
   refine Submodule.span_le.mpr ?_
   rintro _ ⟨g,hg,rfl⟩
   exact(he _ (ajl hg.1) (aKv hg))
  exact(hle' hP)
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=by
  intro i y h
  haveI:Module.Finite E (V y):=Submodule.finiteDimensional_of_le (hle y)
  exact(Submodule.finrank_mono (sub y)).trans
   (hbound i y h _ (hle y) (hwitness y) (fun v hv he=>hbad i y h v hv (hle _ hv) he))
 have hi:=hr (W 0) inf_le_right
 have hsum:=(ai9.integrate hfin hw hi hpath hc).2.trans ad3
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ hx
   letI:=hfin r
   exact Submodule.finrank_mono (show U≤W r from le_inf hu (hx hy))
 intro h hh h₀
 by_contra hn
 exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)
end aaa.aap.bQN
end
section
noncomputable section
namespace aaa.aap.uKp
open adI aab
variable {b u g p i j:ℕ} {row:ai8}
def test (dep:ℕ) (o:aiH) (row:ai8) (b u g y a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (dRX.cfE row b u a w l e p)
  (fun k=>bFZ.dSl b u a w l k dep 15)
  ((l+1)*c6Y.effective b u g y a w) l (ai5.last 6 row.q u w)
end aaa.aap.uKp
end
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bQN
open bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 uKp
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ} {f h:Polynomial Φ} {V:Submodule E (Polynomial Φ)}
 {o:aiH} {row:ai8}
variable {q trim:ℕ}
variable {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
 {R H:ahI k} {D:Polynomial k} {ι:Type} [Fintype ι] {pin msg:ι→k} {μ:ι→ℕ}
 {π:ahJ k →ₗ[k] ahJ k} {δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {χ:ι→ℕ} {r t:ℕ} {fee:bGG}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
theorem uKv {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (hsmall₀:¬ bGg.Small k φ δ₀ 15) (hmA:m≤2*a)
  (hlimit:altitude (131071+D.natDegree) H≤10000000)
  (hτ:D.natDegree≤1096) (hu₀:3≤Raw.index H) (hu₁:Raw.index H≤17)
  (S:ajz k) (abw:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3) (hdeep:bFZ.bF0 φ δ₀ dep) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test dep o row H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l e p=true)
  (hM:a5k H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,cost (μ i)) (∑i,χ i) cost fee):
  ∃i y,dRX.cfE row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=cfD hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.aay.1
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.aay.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 have htest:dRX.cfE row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  simp only[dRX.cfE,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine uKs hM.aay.2.2.2.2.2.1 (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · intro V hV
   exact c6Y.jX2 hφ hh.prime.ne_zero hM.aay.1 hM.aay.2.1 hM.aay.2.2.2.2.2.2 hM.root hM.adu hV
 · intro i y hnode S hs hwit hbad
   have hi:0< i:=by
    simp only[dRX.cfE,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
   have hr₀:0<H.degreeOf 3:=by
    rwa[degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hg
   have hu₂:H.degreeOf 3≤Raw.index H/3:=by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro t ht
    have h₀:adI.ord t≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) ht
    rw[adI.ad8] at h₀
    omega
   refine bFZ.dR9 hsmall₀ (by decide) hh hφ hr hn hd hdeep hx hse hb' hu₀ hu₁ hr₀ hu₂
    abw hM.aay.1 hM.aay.2.1 hi hl hc' ?_ hlimit hs hwit hbad
   unfold ajr
   have h₀:=Nat.mul_le_mul_right 178276 hmA
   have h₁:=Nat.mul_le_mul_right a hτ
   omega
 intro h h₀ hz
 by_contra hbad
 rw[mul_assoc] at hsm
 have hv₀:=ai7.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
 exact ai5.ajb (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
  (by simpa only[ai5.many,lt_self_iff_false,false_and,ite_false] using hv₀)
end aaa.aap.bQN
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
namespace bQN
open bF8
open uKp
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
theorem uKu {χ:I→ℕ} {fee:bGG}
  (τ:bF6 ρ fam D S)
  (hsmall₀:¬ bGg.Small k φ δ₀ 15) (hmA:m≤2*a)
  (hlimit:altitude (131071+D.natDegree) H≤10000000)
  (hu₁:Raw.index H≤17)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets) (hR:aeU k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hhz:row.aaN=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep o row H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:a5k H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,cost (μ i)) (∑i,χ i) cost fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=uKv hA τ.positive hsmall₀ hmA hlimit τ.anE h.low hu₁ S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.afN _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.bGu (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact bGx τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end bQN
end aaa.aap
end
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
namespace bQN
open bF8
open uKp
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
def uKt (dep b u gc L h n s U r p:ℕ) (cost:ℕ→ℕ) (row:ai8):Prop:=
 ∃(a w l m e t y₀:ℕ) (o:aiH) (fee:bGG),
  uKp.test dep o row b u gc y₀ a w l e p=true∧m≤2*a ∧
  a5k b u gc y₀ a w l m e r t L h n o.cap s U cost fee
def uKq (dep b u gc N L h n s U r:ℕ) (cost:ℕ→ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) 0 ∧
  uKt dep b u gc L h n s U r p cost row ∧
  row.q=u∧row.aaN=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem uKr
  (hsmall₀:¬ bGg.Small k φ δ₀ 15) (hu₁:Raw.index H ≤17)
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:uKq dep H.totalDegree (Raw.index H) (c6Y.agd H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,cost (μ i)) (∑i,χ i) r cost)
  (hj:j≤10000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,y₀,o,fee,hcheck,hmA,hfund⟩,hq,hz,hs',ht'⟩:=hplans
 have hv:=hc'.regular hh.full g.toMidSetup hh.aaS
 have hs:active⊆akt fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short (hj.trans (by decide)) ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have hweight:abo Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:bGe (toE H) g.d jets T row.s row.t:=by
  exact bGe.agv (g.afc h'.inside) h'.afN he hl
   (hok.positive.trans hok.bn4) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 exact uKu τ hsmall₀ hmA (hh₁.trans hj) hu₁ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bQN
end aaa.aap
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bCI
open bGf
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open aap.bQN (cf4)
structure Pack where
 v:cf4
 o:aiH
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
def aj0(dep b u gc N r i j m n:ℕ)(cost:ℕ→ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>bQN.uKq dep b u gc N L h x s U r cost)
def check(dep b u gc r i j m n p:ℕ)(cost:ℕ→ℕ)(row:ai8)(z:Rule)(pack:Pack):Bool:=
 decide (gc=pack.v.g∧pack.v.m≤2*pack.v.a) && uKp.test dep pack.o row b u gc pack.v.cut pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.check b u i j m n r pack.o.cap cost z
theorem buy(h:cfA.Info 2 1 u b u N p row)(pack:Pack)
  (ht:check dep b u gc r i j m n p cost row z pack=true):aj0 dep b u gc N r i j m n cost z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨heq,hm₀⟩,hpay⟩,ht⟩:=ht
 subst gc
 have hv:=cf4.cfu ht hf hh hl hr hm hn hd hg
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,_,hpay,hm₀,hv⟩,he.1,he.2.2⟩
theorem aj0.bHP(h₁:aj0 dep b u gc N r i k m n cost z)(h₂:aj0 dep b u gc N r (k+1) j m n cost z):
  aj0 dep b u gc N r i j m n cost z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
def cfs(dep:ℕ){k:Type} [Field k](ρ:K →+* k)(fam:Family)(b u W L h s g₀:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  bQN.uKq dep b u g₀ W L h n s (∑i,χ i) r id
def Low(dep b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs dep ρ fam b u W (altitude (131071+h) H) h (∑i,μ i) (c6Y.agd H)
theorem cfv(p:∀gc≤u,aj0 dep b u gc W 0 i j 0 0 id ⟨1,0,0,262144*(b+u),0,0⟩):
  Low dep b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have hsum: ∑r,μ r≤262144*(b+u):=by
  calc
   _≤ ∑_r:I,(b+u):=sum_le_sum fun r _=>
    (aHV ha (hm r).divides).trans (by omega)
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 refine⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,?_⟩
 apply p _ ((c6Y.c6Z H).trans_eq hu) _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact aFu _ ha.prime.ne_zero
 simp[Rule.aMy,hsum]
theorem bIM{agx:ℕ}(hu₁:u≤17)(hb₁:b≤42)
  (cost:j≤10000000)(hs:2≤15)(hs':15≤96)(hp:agx≠0)
  {extra steps limit:ℕ}(ticket:bGk (15+1) 15 1 agx extra steps limit)
  (hc:bCJ.Low dep 15 agx b u (1000000000000*q) (131962*b) j)
  (hf₀:Low dep b u (1000000000000*q) (131962*b) j):
  bCH.cfp dep b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ _ hdeg hdep
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 have ub:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 by_cases he:bGg.Small k φ δ 15
 · obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hc k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.anE hi hj
   rw[bCJ.bGd,if_neg hp] at hpay
   exact dSp hs hs' ticket he fit τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
    hh hχ hmark hpay (cost.trans (by decide)) hj
 obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hf₀ k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.anE hi hj
 exact bQN.uKr (cost:=id) he hu₁ τ hr g hφ hf hd (Nat.lt_of_lt_of_le (by decide:0<3) hdeg) ub hdep hb₁ (by have:=hr.full.low;omega)
  hh hχ hmark hpay cost hj
variable{f:dFG}
end bCI
end aaa.adI
end
end
section
section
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
namespace bF8
open bGi
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep σ agx:ℕ}
theorem bGr {χ:I→ℕ} {fee:a4v}
  (τ:bF6 ρ fam D S)
  (hσ:2≤σ)
  (hmint:∀v:K→Gauge.abn Φ,(∀z∈I₀,Gauge.Local (v z) φ.toRingHom (jets z)) →
   bGg.bGb φ I₀ v σ agx)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets) (hR:aeU k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hhz:row.aaN=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep σ agx o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=bGy hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.afN _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.bGv (ρ:=ρ) hσ hmint h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact bGx τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end bF8
end aaa.aap
end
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
namespace bF8
open bGi
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep σ agx:ℕ}
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem bGs [IsAlgClosed k] [CharP Φ 2130706433] {extra steps limit:ℕ}
  (hσ:2≤σ) (hσ₀:σ≤96) (ticket:bGk (σ+1) σ 1 agx extra steps limit)
  (hsmall:bGg.Small k φ δ₀ σ) (fit:adI.ajh fam 132167)
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:bGj dep σ agx H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 obtain⟨Q,hQ,hQ₀,hQ₁,hmint⟩:=bGg.bGn hsmall g fit hφ hsep hd hσ hσ₀ ticket
 have hv:=bGw hh.full g (mt (hφ Q).mpr hQ) hQ₀ hQ₁
  (hc'.regular hh.full g.toMidSetup hh.aaS)
 have hs:ajR (toE H) Q jets (akt fam jets H)⊆akt fam jets H:=
  (filter_subset ..).trans (filter_subset ..)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  by rw[zero_add];exact(Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hweight:abo Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:bGe (toE H) g.d jets T row.s row.t:=by
  exact bGe.agv (g.afc h'.inside) h'.afN he hl
   (hok.positive.trans hok.bn4) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 have hms:=hmint h' (fun z hz=>(mem_filter.mp (hT hz)).2) he
  ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hR
 exact bGr τ hσ hms hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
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
namespace bF8
open bGh
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep σ:ℕ}
theorem bGp {χ:I→ℕ} {fee:a4v}
  (τ:bF6 ρ fam D S)
  (hσ:σ≤96) (hsmall₀:¬ bGg.Small k φ δ₀ σ) (hmA:m≤2*a)
  (hlimit:altitude (131071+D.natDegree) H≤10000000)
  (hu₁:Raw.index H≤17)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets) (hR:aeU k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hhz:row.aaN=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep σ o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=bGo hA τ.positive hσ hsmall₀ hmA hlimit τ.anE h.low hu₁ S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.afN _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.bGu (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact bGx τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end bF8
end aaa.aap
end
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
namespace bF8
open bGh
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep σ:ℕ}
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem bGq
  (hσ:σ≤96) (hsmall₀:¬ bGg.Small k φ δ₀ σ) (hu₁:Raw.index H ≤17)
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:bF3 dep σ H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤10000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hmA,hfund⟩,hq,hz,hs',ht'⟩:=hplans
 have hv:=hc'.regular hh.full g.toMidSetup hh.aaS
 have hs:active⊆akt fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short (hj.trans (by decide)) ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have hweight:abo Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:bGe (toE H) g.d jets T row.s row.t:=by
  exact bGe.agv (g.afc h'.inside) h'.afN he hl
   (hok.positive.trans hok.bn4) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 exact bGp τ hσ hsmall₀ hmA (hh₁.trans hj) hu₁ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bCJ
open bGf
variable {dep σ agx:ℕ}
variable {a b d e h i j k l m n p q r s u v w x y N U L W:ℕ} {z:Rule} {row:ai8}
theorem bCK (hu₁:u≤17) (hb₁:b≤42)
  (hdp:(u/3+u/3)*(dep-1)<b) (high:bF4.bFX b u q j)
  (cost:j≤10000000) (hs:2≤σ) (hs':σ≤96) (hp:agx≠0)
  {extra steps limit:ℕ} (ticket:bGk (σ+1) σ 1 agx extra steps limit)
  (hc:Low dep σ agx b u (1000000000000*q) (131962*b) j)
  (hf₀:Low dep σ 0 b u (1000000000000*q) (131962*b) j):
  bGc b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit bGl he he'
 subst b u
 by_contra! hn
 obtain⟨_,_,_,_,_,ch,h₁,h₂⟩:=bGl
 obtain⟨D,S,τ⟩:=bGt ρ ch h₁ h₂
 have hsub:T⊆akt fam (ajD E ρ fam) H:=
  fun z hz=>mem_filter.mpr ⟨ht.inside hz,ht.afN z hz⟩
 have hr:Raw.Rich fam (ajD E ρ fam) F H (1000000000000*q):=
  ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
   fun _ hz=>(mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
 obtain⟨sched,hsched⟩:=high.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF4.bF9.bGA ha ht g hH fit hn hsched))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=aap.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=afb hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hdeg:0<P.degreeOf 3:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hr.full.active)
 have hsep:φ (pderiv 3 P)≠0:=fun hv=>
  afh hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp hv))
 have hdg:P.degreeOf 3≤Raw.index H/3:=by
  refine degreeOf_le_iff.mpr fun a ha=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord a≤Raw.index H:=hc a ha
  rw[adI.ad8] at h₀
  omega
 have hdep:bFZ.bF0 φ δ₀ dep:=by
  intro f _ i τ₀ F₀ h₀ h₁ h₂ h₃ h₄ h₅
  refine bFZ.bGm (d:=dep) hφ hf hsep hd hdeg ?_ h₀ h₁ h₂ h₃ h₄ h₅
  change (P.degreeOf 3+P.degreeOf 3)*(dep-1)<P.totalDegree
  have he:P.totalDegree=H.totalDegree:=hr.full.degree
  rw[he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add hdg hdg)) hdp
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have ub:P.degreeOf 3≤5:=by omega
 by_cases he:bGg.Small k φ δ₀ σ
 · obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hc k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.anE hi hj
   rw[bGd,if_neg hp] at hpay
   exact bGs hs hs' ticket he fit τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
    hh hχ hmark hpay (cost.trans (by decide)) hj
 obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hf₀ k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.anE hi hj
 rw[bGd,if_pos rfl] at hpay
 exact bGq hs' he hu₁ τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
  hh hχ hmark hpay cost hj
end bCJ
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKb:aj0 4 27 12 0 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1680786,730774,2890037,1565161,15291,0,226782,0,⟨0x570f1b637ae4424c76e7,0,0⟩⟩,⟨0x1c9cab4ea18dccd96558e06,1648420507,[(85973,415297523),(171946,443964352),(257920,489482093),(343893,547807460),(429867,615347495),(515840,689377440),(601813,767989766),(687787,849885541),(773760,934178360),(859734,1020260923),(945707,1107703964),(1031680,1196202849),(1117654,1285535663),(1203627,1375534604),(1289601,1466076431),(1375574,1557062724)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1676539,751795,2870780,1582299,15331,0,233631,0,⟨0x5e8d45e49eb4d399053c,0,0⟩⟩,⟨0x1eb5962a9672ada7e6a2c26,1693797047,[(88446,418307177),(176892,448448335),(265339,496125677),(353785,556996433),(442232,627264352),(530678,704095345),(619125,785531663),(707571,870249756),(796018,957358701),(884464,1046244823),(972911,1136482828),(1061357,1227765934),(1149804,1319874388),(1238250,1412641526),(1326697,1505945144),(1415143,1599687720)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1624084,760581,2822049,1555790,15026,0,245480,0,⟨0x5dba9d521fd6830696a4,0,0⟩⟩,⟨0x1e78457df266a787889bd94,1711756836,[(89480,415036742),(178960,446143337),(268440,495172939),(357920,557559493),(447400,629369915),(536880,707712739),(626360,790611157),(715840,876743581),(805321,965224103),(894801,1055445989),(984281,1146989277),(1073761,1239554554),(1163241,1332924327),(1252721,1426937473),(1342201,1521472453),(1431681,1616436067)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1672324,811693,2835884,1615790,15227,0,254654,0,⟨0x74d8835b9f13c4f2fbca,0,0⟩⟩,⟨0x2847217d166b911211e91ea,1823596490,[(231912,483636356),(347868,558874948),(463824,650856067),(695736,862748969),(927649,1093281392)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKc:aj0 4 27 12 1 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1671365,727300,2972727,1556597,15215,0,232469,1,⟨0x55456b4e8a9070e64c57,0,0⟩⟩,⟨0x1c45d9b73def3b3b8e45eac,1642127464,[(85564,420021265),(171129,448076895),(256694,492752025),(299476,520099060),(342258,550156327),(385040,582506802),(427823,616788981),(513388,689963901),(598952,767779503),(684517,848933022),(770082,932530865),(898429,1061211424),(1069558,1236950536)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1676693,752369,2862409,1582481,15334,0,236270,1,⟨0x5eb91dbc4787c4a4d94c,0,0⟩⟩,⟨0x1e902a0029c01fb97c0aa17,1694913073,[(88514,417837617),(177028,448061084),(221285,470035529),(265542,495851364),(309799,524957999),(354056,556846714),(398313,591068181),(442570,627237792),(531084,704187354),(619598,785734933),(708112,870559288),(796626,957768487),(929397,1091769975),(1106425,1274463300)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1697638,784971,2829633,1622940,15569,0,247080,1,⟨0x6d080d8658fe893e18c2,0,0⟩⟩,⟨0x22c434397158d10fc9b1745,1765488879,[(92349,423022291),(184699,455546020),(277048,506686110),(369398,571611544),(461747,646202041),(554097,727460148),(646446,813349445),(738796,902519244),(831145,994063673),(923495,1087370176),(1015844,1182009913),(1108194,1277681824),(1200543,1374163928),(1292893,1471295552),(1385242,1568951910),(1477592,1667041089)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1649627,798225,3004518,1596237,15114,0,255468,1,⟨0x6df63db57d11ca8e48a9,0,0⟩⟩,⟨0x2502a5ad25480c1f5dc08ff,1796753198,[(145131,452037726),(290263,526184634),(435395,633043099),(580527,758950366),(725659,895788471),(870790,1039153473),(1015922,1186629543),(1161054,1336826285),(1306186,1488903779),(1451318,1642329869)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKg:aj0 4 27 12 2 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1686538,738673,3073782,1572048,15414,0,243210,2,⟨0x59941f27f13b19f2cb22,0,0⟩⟩,⟨0x1dad39fbf3fbfeb985a8063,1668596974,[(59093,425072522),(118187,438005882),(177281,459761762),(236375,489229808),(295469,525169037),(354563,566378463),(413656,611800685),(472750,660563401),(531844,711969728),(590938,765476196),(650032,820662167),(709126,877202435),(768219,934843701),(827313,993390914),(886407,1052688085),(945501,1112612177),(1004595,1173064682),(1063689,1233966036),(1122782,1295250391),(1181876,1356866602),(1240970,1418769592),(1300064,1480922643),(1359158,1543294935),(1418252,1605860424)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1701123,755606,2893819,1603111,15451,0,234790,2,⟨0x62510fc239b8cb64ef93,0,0⟩⟩,⟨0x1f377d9fc7a9807eca2249f,1702638607,[(60448,416239941),(120896,430128193),(181345,453359051),(241793,484659906),(302242,522638742),(362690,565977273),(423139,613545184),(483587,664425005),(544036,717902360),(604484,773425197),(664933,830574888),(725381,889027861),(785830,948538566),(846278,1008913134),(906727,1070003396),(967175,1131688702),(1027624,1193876468),(1088072,1256488456),(1148521,1319464847),(1208969,1382752847),(1269418,1446312664),(1329866,1510107332),(1390315,1574109738),(1450763,1638293103)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1597284,736439,2592140,1526553,14630,0,229437,2,⟨0x54f536f002c62b42068b,0,0⟩⟩,⟨0x1ad85cf35e8b09cfbea85aa,1655374638,[(86639,392430892),(173279,423299168),(259919,471731917),(346559,533094310),(433199,603472633),(519839,680041729),(606479,760897980),(693119,844782364),(779758,930855499),(866398,1018550922),(953038,1107473590),(1039678,1197344062),(1126318,1287959818),(1212958,1379171090),(1299598,1470865062)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1673960,816922,2890357,1618312,15279,0,257573,2,⟨0x76ab11ba85a16a458d5c,0,0⟩⟩,⟨0x2799d9eda5bb0ec8a6a45b9,1835848301,[(148531,449435937),(297062,527394950),(445593,638819029),(594125,769305457),(742656,910563591),(891187,1058195662),(1039718,1209818452),(1188250,1364074714),(1336781,1520145560),(1485312,1677516299)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKh:aj0 4 27 12 3 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1684191,729899,2937417,1567319,15275,0,232596,3,⟨0x57370faf0a5d8ae63ea8,0,0⟩⟩,⟨0x1c54d45bdffd5643889cd3e,1647308746,[(58391,413586509),(116783,426589783),(175175,448419581),(233567,477933159),(291959,513862426),(350351,554990254),(408743,600254753),(467135,648784455),(525527,699889765),(583919,753035350),(642311,807808783),(700703,863892405),(759094,921039514),(817486,979060698),(875878,1037804696),(934270,1097152427),(992662,1157008678),(1051054,1217296636),(1109446,1277953791),(1167838,1338928853),(1226230,1400179403),(1284622,1461670100),(1343014,1523371291),(1401406,1585257933)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1684483,750442,2991711,1587957,15323,0,234938,3,⟨0x5f1c0a141e9d4b9abea2,0,0⟩⟩,⟨0x1e8e3ddbda9238dc8aaaa6a,1692849626,[(60035,421663524),(120070,435156125),(180106,457783768),(240141,488345704),(270158,506186595),(300176,525515454),(330194,546176546),(360212,568025714),(390229,590930467),(420247,614773542),(450264,639447279),(480282,664859279),(510300,690925790),(570335,744738792),(630370,800405274),(690406,857556115),(750441,915904394),(810477,975231209),(900530,1065686303),(1020601,1188387894),(1170689,1344186157)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1696193,780393,2944538,1619856,15485,0,239189,3,⟨0x6b95e1549cb842e9706a,0,0⟩⟩,⟨0x2274b36abf0528183bd1cd7,1757338244,[(91810,430293112),(183621,461872088),(229526,484810375),(275432,511741656),(321337,542086277),(367243,575312642),(413148,610949979),(459054,648599186),(550865,728648169),(642676,813427866),(734487,901573521),(826298,992166059),(964014,1131321846),(1147636,1320985566)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1641997,776134,3029221,1580861,14729,0,229905,3,⟨0x66de198b31a132c8706f,0,0⟩⟩,⟨0x225962b584ea34dc86321e4,1749006637,[(141115,448030451),(282230,518843467),(423345,621443147),(564461,742821630),(705576,875084885),(846691,1013890280),(987806,1156830736),(1128922,1302516130),(1270037,1450100348),(1411152,1599048341)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKi:aj0 4 27 12 4 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1682501,726681,2769300,1564914,15221,0,237470,4,⟨0x5645042e19548ff79afe,0,0⟩⟩,⟨0x1b749ecd9e4abad7fe4c64b,1637584673,[(58134,400801143),(116268,414142051),(174403,436460278),(232537,466534885),(290672,503030028),(348806,544679990),(406941,590399103),(465075,639305600),(523210,690712709),(581344,744089381),(639479,799032900),(697613,855231773),(755748,912449690),(813882,970499905),(872017,1029239800),(930151,1088553093),(988286,1148350671),(1046420,1208557084),(1104555,1269114771),(1162689,1329972786),(1220824,1391092858),(1278958,1452439288),(1337093,1513986021),(1395227,1575707170)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1681249,745906,2668529,1583869,15248,0,228021,4,⟨0x5d9a84078402f22be75d,0,0⟩⟩,⟨0x1cbd1fb3e735524a4c42d7d,1677779340,[(38251,394542056),(76503,400125522),(114754,409925590),(153006,423663288),(191257,440990125),(229509,461522167),(267761,484866438),(306012,510645202),(344264,538513667),(382515,568162991),(420767,599328155),(459019,631780981),(497270,665328593),(535522,699811681),(573773,735093717),(612025,771063910),(650277,807627076),(688528,844703158),(726780,882227550),(765031,920142091),(803283,958401109),(841534,996962027),(879786,1035792168),(918038,1074860732),(956289,1114140998),(994541,1153612775),(1032792,1193254661),(1071044,1233051852),(1109296,1272988531),(1147547,1313050651),(1185799,1353228842),(1224050,1393510857),(1262302,1433889792),(1300554,1474356568),(1338805,1514902957)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1702064,806957,3058756,1629589,15710,0,261710,4,⟨0x740279d45c9205a269d8,0,0⟩⟩,⟨0x25342d92a4ecd4ff06bb005,1816996735,[(62073,438177439),(103455,446333132),(144838,458831823),(165529,466610974),(186220,475349337),(206912,484998449),(227603,495506875),(248294,506823915),(268985,518898599),(289676,531680828),(310367,545121949),(331059,559175898),(351750,573796781),(372441,588943170),(393132,604575540),(413824,620657769),(434515,637153991),(455206,654033196),(475897,671266049),(496588,688825529),(517279,706686799),(537971,724827943),(558662,743226298),(579353,761863575),(600044,780722222),(620736,799787089),(641427,819041608),(662118,838473203),(682809,858069505),(724191,897711790),(765574,937889391),(806956,978532737),(848339,1019586446),(889721,1060999733),(951795,1123707158),(1013868,1187015618),(1075942,1250833515),(1158707,1336585719),(1282854,1466356336)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1668464,785007,2855949,1604733,14903,0,230560,4,⟨0x6ca0941c24f18c827f9a,0,0⟩⟩,⟨0x2368caefc0c529c912f25d0,1765778145,[(142728,439139896),(285457,512909821),(428185,618845971),(570914,743339011),(713642,878410595),(856371,1019776520),(999099,1165094590),(1141828,1313026679),(1284556,1462762361),(1427285,1613792311)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKj:aj0 4 27 12 5 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1671882,724907,2736767,1555792,15160,0,243647,5,⟨0x54c7a6d9a0410421b5d8,0,0⟩⟩,⟨0x1aec0f525d607b6c37e5d35,1633122927,[(57992,397735708),(115985,411121455),(173977,433498538),(231970,463634152),(260966,481188342),(289962,500179117),(318958,520451480),(347955,541863157),(376951,564282827),(405947,587594813),(434943,611695756),(492936,661911881),(550929,714327829),(608921,768482021),(666914,824024748),(724906,880684700),(782899,938255937),(869888,1025974819),(985873,1144876330),(1130854,1295746349)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1690081,748285,2748904,1591617,15303,0,252530,5,⟨0x5f2a4f565f8d26d41343,0,0⟩⟩,⟨0x1d3f23be37f376c6f3e54fd,1684307413,[(57560,403504730),(95933,411131412),(134307,422811065),(172680,438236485),(191867,447243278),(211054,457049600),(230241,467607262),(249428,478868307),(268615,490785668),(287801,503313039),(306988,516407932),(326175,530028058),(345362,544134102),(364548,558688428),(383735,573658171),(402922,589010658),(422109,604716357),(441296,620748032),(460483,637080623),(479669,653690241),(498856,670557509),(518043,687662227),(537230,704986683),(556416,722513744),(575603,740230396),(613977,776176547),(652351,812728663),(690724,849805459),(729098,887341178),(767471,925276619),(805845,963565161),(863405,1021568222),(920966,1080157078),(997713,1159027150),(1074460,1238603232),(1208767,1379184271)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1712431,805266,2936802,1640605,15851,0,270885,5,⟨0x74e6ab89b4a6e9d0c771,0,0⟩⟩,⟨0x24d09e36d619e652698d58c,1811467593,[(61943,429292375),(103239,437604486),(144534,450319651),(185830,467098424),(206478,476888814),(227126,487543576),(247774,499009630),(268421,511233644),(289069,524165165),(309717,537753647),(330365,551951232),(351013,566712496),(371661,581994646),(392308,597756859),(412956,613963375),(433604,630578884),(454252,647571472),(474900,664911750),(495548,682572718),(516196,700529614),(536844,718759757),(557491,737241490),(578139,755957619),(619435,794022439),(660731,832831500),(702026,872281842),(743322,912289790),(784618,952782360),(825913,993697705),(867209,1034986203),(929152,1097521383),(991096,1160674968),(1053040,1224348118),(1135631,1309918800),(1259518,1439434597)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1654955,789699,3136791,1595004,14911,0,228535,5,⟨0x6c4aebf9b54b0c08505e,0,0⟩⟩,⟨0x240d9a31e0fc1d035a7b314,1780315071,[(143581,459040976),(215372,489783853),(287163,530616565),(358953,579473558),(430744,634523665),(502535,694286957),(574326,757631706),(717908,891911536),(861489,1032919949),(1076862,1251947958)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKk:aj0 4 27 12 6 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1704314,735374,2695455,1584699,15395,0,254496,6,⟨0x5aa79c8d93b02b6b0432,0,0⟩⟩,⟨0x1c4ef1a30395ae0491cc1c1,1655458748,[(58829,397794101),(117659,411588466),(176489,434605646),(205904,449174337),(235319,465547829),(264734,483548839),(294149,503006563),(323564,523760718),(352979,545663988),(382394,568583155),(411809,592399223),(441224,617006873),(470639,642313497),(500054,668238021),(558884,721666732),(617714,776828910),(676544,833371624),(735373,891024235),(794203,949581112),(882448,1038767009),(1000108,1159605855),(1147183,1312873590)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1707973,755430,2815008,1608147,15451,0,229224,6,⟨0x63184e4bc277442fa3a7,0,0⟩⟩,⟨0x1e6b6b32698832a557d8d6e,1701042095,[(40469,408280824),(67448,411801679),(94428,417382927),(107918,420922396),(121408,424945842),(134898,429440443),(148387,434392061),(161877,439786900),(175367,445609447),(188857,451844068),(202347,458474800),(215837,465485493),(229326,472859386),(242816,480581435),(256306,488635141),(269796,497004806),(283286,505675082),(296776,514631032),(310265,523857496),(323755,533341886),(337245,543070114),(350735,553029325),(364225,563207237),(377715,573592149),(391204,584172139),(404694,594938215),(418184,605879595),(431674,616986812),(445163,628250081),(458653,639662631),(472143,651215671),(485633,662901698),(499123,674713648),(512613,686644868),(526102,698688200),(539592,710839543),(553082,723092465),(566572,735441756),(580062,747882512),(593552,760410121),(607041,773019305),(620531,785707849),(634021,798470977),(647511,811305069),(661001,824206715),(674491,837172702),(687980,850199034),(701470,863284787),(714960,876426305),(741940,902866609),(768919,929500270),(795899,956312577),(822878,983286614),(849858,1010410997),(876838,1037672705),(903817,1065059902),(944287,1106358330),(984756,1147889557),(1025226,1189630558),(1079185,1245571785),(1146634,1315900490),(1254553,1429197163)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1687214,786614,2888640,1613038,15476,0,222444,6,⟨0x6c4c7def08082f66da30,0,0⟩⟩,⟨0x21a6bdbb40091b89e1dcc65,1769926148,[(28093,418046357),(49162,419800921),(63209,421666784),(77256,424080948),(91303,427034214),(105349,430515608),(119396,434513538),(133442,439014118),(147489,444003598),(161536,449466374),(175583,455386406),(189629,461746612),(203676,468530883),(210699,472076232),(217722,475720988),(224746,479463518),(231769,483300587),(238793,487231123),(245816,491251854),(252840,495361784),(259863,499557619),(266886,503837836),(273909,508200353),(280933,512643753),(287956,517164743),(294979,521761951),(302002,526433409),(309026,531177863),(316049,535992063),(323073,540875513),(330096,545824995),(337120,550840127),(344143,555917728),(351166,561056793),(358189,566255648),(365213,571513408),(372236,576826980),(379260,582196319),(386283,587618377),(393307,593093218),(400330,598617844),(407353,604191626),(414376,609813202),(421400,615482052),(428423,621195274),(435446,626952416),(442469,632752259),(449493,638594455),(456516,644476190),(463540,650398022),(470563,656357182),(477587,662354316),(484610,668386694),(491633,674454178),(498656,680555809),(505680,686691530),(512703,692858691),(519726,699057288),(526749,705286471),(533773,711546310),(540796,717834225),(554843,730494780),(568890,743262221),(582936,756130072),(596983,769094939),(611029,782150068),(625076,795292702),(639123,808517573),(653170,821820599),(667216,835196984),(681263,848645018),(695309,862159385),(709356,875738802),(723403,889379292),(737450,903078006),(751496,916831280),(765543,930638540),(779590,944496417),(793637,958402654),(807683,972354124),(821730,986350795),(835776,1000388770),(856847,1021523129),(877917,1042741937),(898987,1064040946),(920056,1085414295),(941127,1106860552),(962197,1128372526),(990290,1157152024),(1018383,1186035017),(1046477,1215014980),(1081593,1251362900),(1123734,1295149164),(1172897,1346438736),(1229083,1405297705),(1320387,1501420023)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1668787,801272,2622553,1609385,15077,0,255346,6,⟨0x7163ad6507cdd8486eb4,0,0⟩⟩,⟨0x237066f66bae844e84128dd,1797528003,[(94267,410153199),(188534,445141262),(282801,499607960),(377069,568111027),(471336,646206317),(565603,730784652),(659871,819801512),(754138,911925867),(848405,1006284742),(942672,1102290982),(1036940,1199541304),(1131207,1297748339),(1225474,1396707113),(1319742,1496266782)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKl:aj0 4 27 12 7 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1675069,722806,2940833,1557338,15123,0,261694,7,⟨0x549a33b1599dcf6f9d68,0,0⟩⟩,⟨0x1b4a9e73a9840aaeac8fc04,1631873519,[(57824,412068809),(115648,424858759),(173473,446347541),(202385,460012783),(231297,475420498),(260209,492413592),(289122,510839101),(318034,530549405),(346946,551408627),(375858,573291589),(404771,596085797),(433683,619688156),(462595,644009165),(491507,668968980),(520420,694498139),(549332,720533022),(578244,747020193),(636069,801167473),(693893,856622111),(751718,913141301),(809542,970532304),(896279,1057936995),(983016,1146592641),(1127577,1296417113)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1689790,751277,2664875,1591882,15324,0,273059,7,⟨0x5fe9ebc1e74e2199ba97,0,0⟩⟩,⟨0x1ce38ed38132c50e466822f,1689469188,[(20304,394416511),(30456,394922579),(40609,395740270),(45685,396265228),(50761,396867183),(55837,397545764),(60914,398300724),(65990,399131327),(71066,400037243),(76142,401017970),(81219,402073188),(86295,403201917),(91371,404403764),(96447,405678109),(101523,407024303),(106599,408441671),(111675,409929516),(116751,411487116),(121828,413114054),(126904,414808924),(131980,416571256),(137056,418400248),(142133,420295460),(147209,422255312),(152285,424279320),(157361,426366624),(162438,428516780),(167514,430728056),(172590,432999979),(177666,435331646),(182743,437722630),(187819,440171074),(192895,442676529),(197971,445238076),(203047,447854794),(208123,450525761),(213199,453250056),(218275,456026759),(223352,458855516),(228428,461734298),(233504,464662747),(238580,467639957),(243657,470665630),(248733,473737681),(253809,476855815),(258885,480019155),(263962,483227468),(269038,486478628),(274114,489772413),(279190,493107981),(284266,496484502),(289342,499901156),(294418,503357134),(299494,506851638),(304571,510384583),(309647,513953803),(314723,517559229),(319799,521200111),(324876,524876440),(329952,528586043),(335028,532328931),(340104,536104403),(345181,539912527),(350257,543751129),(355333,547620296),(360409,551519380),(365486,555448522),(370562,559405552),(375638,563390631),(380714,567403162),(385790,571442559),(390866,575508249),(395942,579599671),(401018,583716276),(406095,587858346),(411171,592023722),(416247,596212706),(421323,600424792),(426400,604660327),(431476,608917162),(436552,613195658),(441628,617495356),(446705,621816660),(451781,626157430),(456857,630518086),(461933,634898210),(467010,639298259),(472086,643716103),(477162,648152214),(482238,652606212),(487314,657077723),(492390,661566385),(497466,666071842),(502542,670593746),(507619,675132655),(512695,679686450),(517771,684255699),(522847,688840087),(527924,693440214),(533000,698053966),(538076,702681955),(543152,707323892),(548229,711980416),(553305,716649420),(558381,721331551),(563457,726026549),(568533,730734159),(573609,735454132),(578685,740186224),(583761,744930198),(588838,749686761),(593914,754453812),(598990,759232065),(604066,764021304),(609143,768822265),(614219,773632850),(619295,778453802),(624371,783284924),(629448,788126978),(634524,792977870),(639600,797838367),(644676,802708291),(649753,807588428),(654829,812476685),(659905,817373853),(664981,822279769),(670057,827194274),(675133,832117209),(680209,837048424),(685285,841987767),(690362,846936067),(695438,851891234),(700514,856854099),(705590,861824528),(710667,866803366),(715743,871788523),(720819,876780849),(725895,881780220),(730972,886787500),(736048,891800597),(741124,896820378),(746200,901846730),(751277,906880532),(756353,911919691),(761429,916965090),(766505,922016624),(771581,927074189),(776657,932137686),(781733,937207015),(786809,942282080),(791886,947363787),(796962,952450041),(802038,957541753),(807114,962638832),(812191,967742199),(817267,972849757),(822343,977962426),(827419,983080126),(832496,988203785),(842648,998463624),(852800,1008742338),(862952,1019039343),(873105,1029355092),(883257,1039687011),(893410,1050036615),(903562,1060401366),(913715,1070782824),(923867,1081178480),(934020,1091589937),(944172,1102014715),(954324,1112453425),(964476,1122905670),(974629,1133372096),(984781,1143850274),(994934,1154341910),(1005086,1164844594),(1015239,1175360064),(1030467,1191153051),(1045695,1206970724),(1060924,1222813145),(1076153,1238678346),(1091381,1254564400),(1111686,1275779463),(1131991,1297030089),(1152295,1318313472),(1177677,1344964842),(1208134,1377007166),(1248743,1419827690),(1309658,1484249562)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1717947,777734,3175850,1635488,15470,0,249320,7,⟨0x6d88d9d8493fd94ad73b,0,0⟩⟩,⟨0x22331060582d851540b0769,1755401279,[(21019,437842517),(31529,438310810),(39411,438859285),(47294,439576115),(55176,440460200),(63059,441510695),(68314,442302773),(73569,443167825),(78824,444105428),(84079,445115135),(89334,446196470),(94589,447348933),(99844,448572000),(105099,449865123),(110354,451227732),(115609,452659234),(120864,454159016),(126119,455726444),(131373,457360550),(136628,459061285),(141883,460827656),(147138,462658960),(152393,464554479),(157648,466513479),(162903,468535215),(168158,470618929),(173413,472763851),(178668,474969204),(183923,477234198),(189178,479558039),(194433,481939923),(199688,484379041),(204943,486874579),(210198,489425720),(215453,492031640),(220708,494691518),(225963,497404526),(231218,500169841),(236473,502986635),(241728,505854084),(246983,508771366),(252238,511737659),(257492,514751568),(262747,517813427),(268002,520921857),(273257,524076056),(278512,527275223),(283767,530518566),(286394,532156246),(289022,533805301),(291649,535464379),(294277,537134647),(296904,538814738),(299532,540505834),(302159,542206555),(304787,543918099),(307414,545639070),(310042,547370686),(312669,549111534),(315297,550862849),(317924,552623205),(320552,554393850),(323179,556173348),(325807,557962962),(328434,559761241),(331062,561569465),(333689,563386169),(336317,565212650),(338944,567047429),(341572,568891817),(344199,570744325),(346827,572606278),(349454,574476175),(352082,576355354),(354709,578242302),(357337,580138374),(359964,582042045),(362592,583954682),(365219,585874750),(367847,587803630),(370474,589739774),(373102,591684579),(375729,593636486),(378357,595596903),(380984,597564263),(383611,599539234),(386238,601521740),(388866,603512466),(391493,605509823),(394121,607515258),(396748,609527172),(399376,611547024),(402003,613573208),(404631,615607193),(407258,617647362),(409886,619695200),(412513,621749079),(415141,623810494),(417768,625877809),(420396,627952532),(423023,630033017),(425651,632120783),(428278,634214176),(430906,636314725),(433533,638420769),(436161,640533848),(438788,642652291),(444043,646908245),(449298,651188145),(454553,655491515),(459808,659817888),(465063,664166807),(470318,668537823),(475573,672930499),(480828,677344405),(486083,681779121),(491338,686234234),(496593,690709343),(501848,695204052),(507103,699717976),(512357,704249873),(517612,708801098),(522867,713370429),(528122,717957512),(533377,722562001),(538632,727183558),(543887,731821850),(549142,736476554),(554397,741147353),(559652,745833936),(564907,750536001),(570162,755253250),(575417,759985393),(580672,764732147),(585927,769493233),(591182,774268380),(596437,779057323),(601692,783859801),(606947,788675561),(612202,793504354),(617457,798345936),(622712,803200071),(627967,808066524),(633222,812945069),(638476,817834552),(643731,822736615),(648986,827650117),(654241,832574848),(659496,837510606),(664751,842457190),(670006,847414405),(675261,852382062),(680516,857359971),(685771,862347952),(691026,867345825),(696281,872353414),(701536,877370549),(706791,882397063),(712046,887432790),(717301,892477570),(722556,897531247),(727811,902593665),(733066,907664676),(738321,912744130),(743576,917831884),(748831,922927797),(754086,928031730),(759341,933143547),(764596,938263117),(769851,943390308),(775106,948524994),(780361,953667049),(785615,958815373),(790870,963971804),(796125,969135246),(801380,974305584),(806635,979482707),(811890,984666504),(817145,989856866),(822400,995053689),(830283,1002861306),(838165,1010681894),(846048,1018517105),(853930,1026364632),(861813,1034226153),(869695,1042099371),(877578,1049985991),(885460,1057883726),(893343,1065794304),(901225,1073715448),(909107,1081647899),(916989,1089591405),(924872,1097546727),(935382,1108169551),(945892,1118810615),(956402,1129469388),(966912,1140145362),(977422,1150838044),(987932,1161546961),(998442,1172271656),(1008952,1183011688),(1019462,1193766632),(1032599,1207230148),(1045736,1220715554),(1058873,1234222115),(1072011,1247750156),(1085148,1261296945),(1100913,1277578907),(1116678,1293887354),(1132443,1310221272),(1150836,1329308940),(1169227,1348426438),(1190247,1370314107),(1213895,1394983548),(1240170,1422446710),(1271700,1455472070),(1313739,1499614472),(1376799,1566042612)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1684404,806521,2921941,1626346,15293,0,246738,7,⟨0x7512f4db3b33ad1e5d09,0,0⟩⟩,⟨0x25612336fbebbff0fc4e162,1813767589,[(94884,433841120),(189769,467313868),(237211,491546644),(284654,519931927),(332096,551843945),(379539,586714776),(426981,624046747),(474424,663421827),(569308,746968117),(664193,835265181),(759078,926923795),(853963,1021016626),(996290,1165395749),(1186059,1361977661)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKm:aj0 4 27 12 8 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1705677,735590,2827002,1585314,15377,0,296134,8,⟨0x5ad53e8e5f3edae694b0,0,0⟩⟩,⟨0x1cd6267e4176618de93697a,1658063846,[(58847,407521928),(117694,420960186),(176541,443453880),(205964,457721911),(235388,473781896),(264812,491464069),(294236,510604183),(323659,531046320),(353083,552648268),(382506,575277864),(411930,598819199),(441353,623166145),(500200,673921731),(559048,726933380),(617895,781729876),(676742,837952918),(735589,895326716),(794436,953638096),(882708,1042511092),(1000402,1163010976),(1147520,1315952085)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1668959,736975,2711252,1570636,15064,0,258017,8,⟨0x5a085589dd7c10392162,0,0⟩⟩,⟨0x1b4310a1cedd0265fed019c,1658943976,[(12448,394409143),(18673,394533553),(23652,394717819),(27387,394905393),(31121,395135111),(34856,395407002),(38591,395720908),(42325,396076612),(44815,396337024),(47305,396615963),(49795,396913387),(52284,397229122),(54774,397563375),(57264,397915976),(59754,398286876),(62243,398675862),(64733,399083193),(67223,399508663),(69713,399952212),(72202,400413594),(74692,400893118),(77182,401390539),(79672,401905793),(82161,402438596),(84651,402989309),(87141,403557651),(89631,404143552),(92121,404746937),(94611,405367734),(97101,406005865),(99591,406661255),(102080,407333549),(104570,408023208),(107060,408729883),(109550,409453492),(112039,410193648),(114529,410950862),(117019,411724752),(119509,412515229),(121998,413321877),(124488,414145254),(126978,414984946),(128223,415410881),(129468,415840860),(130712,416274522),(131957,416712551),(133202,417154588),(134447,417600622),(135692,418050640),(136937,418504631),(138182,418962582),(139427,419424481),(140671,419889941),(141916,420359696),(143161,420833363),(144406,421310929),(145651,421792381),(146896,422277706),(148141,422766894),(149386,423259929),(150630,423756400),(151875,424257093),(153120,424761595),(154365,425269896),(155610,425781981),(156855,426297839),(158100,426817456),(159345,427340819),(160589,427867491),(161834,428398305),(163079,428932827),(164324,429471042),(165569,430012939),(166814,430558504),(168059,431107723),(169304,431660584),(170549,432217074),(171794,432777179),(173039,433340885),(174284,433908180),(175529,434479051),(176774,435053483),(178019,435631464),(179264,436212979),(180508,436797546),(181753,437386089),(182998,437978127),(184243,438573646),(185488,439172633),(186733,439775075),(187978,440380958),(189223,440990268),(190467,441602499),(191712,442218621),(192957,442838129),(194202,443461011),(195447,444087253),(196692,444716841),(197937,445349761),(199182,445986001),(200426,446625031),(201671,447267866),(202916,447913979),(204161,448563356),(205406,449215985),(206651,449871852),(207896,450530942),(209141,451193244),(210385,451858206),(211630,452526885),(212875,453198734),(214120,453873739),(215365,454551887),(216610,455233164),(217855,455917557),(219100,456605053),(220344,457295081),(221589,457988738),(222834,458685457),(224079,459385224),(225324,460088026),(226569,460793850),(227814,461502682),(229059,462214508),(230303,462928741),(231548,463646514),(232793,464367242),(234038,465090912),(235283,465817509),(236528,466547022),(237773,467279435),(239018,468014738),(240262,468752321),(241507,469493357),(242752,470237243),(243997,470983964),(245242,471733508),(246487,472485861),(247732,473241010),(248977,473998942),(250222,474759645),(251467,475523106),(252712,476289310),(253957,477058246),(255202,477829901),(256447,478604261),(257692,479381314),(258937,480161047),(260181,480942818),(261426,481727871),(262671,482515566),(263916,483305890),(265161,484098830),(266406,484894375),(267651,485692511),(268896,486493225),(270140,487295860),(271385,488101693),(272630,488910068),(273875,489720971),(275120,490534392),(276365,491350317),(277610,492168734),(278855,492989631),(280099,493812333),(281344,494638151),(282589,495466413),(283834,496297106),(285079,497130219),(286324,497965739),(287569,498803654),(288814,499643953),(290058,500485945),(291303,501330974),(292548,502178350),(293793,503028062),(295038,503880099),(296283,504734449),(297528,505591099),(298773,506450040),(300017,507310566),(301262,508174049),(302507,509039787),(303752,509907769),(304997,510777984),(306242,511650419),(307487,512525064),(308732,513401907),(309976,514280231),(311221,515161436),(312466,516044806),(313711,516930330),(314956,517817997),(316201,518707796),(317446,519599716),(318691,520493746),(319935,521389155),(321180,522287371),(322425,523187665),(323670,524090027),(324915,524994444),(326160,525900907),(327405,526809406),(328650,527719929),(329895,528632467),(331140,529547008),(332385,530463543),(333630,531382061),(334875,532302552),(336120,533225005),(337365,534149411),(338610,535075759),(339854,536003292),(341099,536933493),(342344,537865605),(343589,538799620),(344834,539735527),(346079,540673316),(347324,541612978),(348569,542554502),(349813,543497120),(351058,544442339),(352303,545389392),(353548,546338269),(354793,547288960),(356038,548241455),(357283,549195747),(358528,550151824),(359772,551108908),(361017,552068529),(362262,553029907),(363507,553993034),(364752,554957901),(365997,555924498),(367242,556892817),(368487,557862848),(369731,558833801),(370976,559807229),(372221,560782342),(373466,561759132),(374711,562737589),(375956,563717706),(377201,564699473),(378446,565682881),(379690,566667131),(380935,567653795),(382180,568642075),(383425,569631963),(384670,570623449),(385915,571616526),(387160,572611184),(388405,573607417),(389649,574604412),(390894,575603766),(392139,576604668),(393384,577607111),(394629,578611087),(395874,579616587),(397119,580623604),(398364,581632129),(399608,582641343),(400853,583652860),(402098,584665862),(403343,585680341),(404588,586696289),(405833,587713699),(407078,588732562),(408323,589752871),(409568,590774619),(410813,591797797),(412058,592822399),(413303,593848417),(414548,594875843),(415793,595904670),(417038,596934890),(418283,597966497),(419527,598998652),(420772,600033009),(422017,601068730),(423262,602105808),(424507,603144236),(425752,604184008),(426997,605225115),(428242,606267552),(429486,607310471),(430731,608355544),(431976,609401925),(433221,610449607),(434466,611498584),(435711,612548849),(436956,613600394),(438201,614653214),(439445,615706454),(440690,616761802),(441935,617818404),(443180,618876253),(444425,619935345),(445670,620995670),(446915,622057225),(448160,623120001),(449404,624183138),(450649,625248338),(451894,626314741),(453139,627382341),(454384,628451131),(455629,629521105),(456874,630592258),(458119,631664582),(459363,632737210),(460608,633811859),(461853,634887663),(463098,635964613),(464343,637042706),(465588,638121935),(466833,639202294),(468078,640283777),(469322,641365508),(470567,642449221),(471812,643534041),(473057,644619962),(474302,645706978),(475547,646795084),(476792,647884274),(478037,648974543),(479281,650065008),(480526,651157417),(481771,652250887),(483016,653345414),(484261,654440992),(485506,655537616),(486751,656635280),(487996,657733979),(489241,658833708),(490486,659934461),(491731,661036233),(492976,662139019),(494221,663242814),(495466,664347613),(496711,665453410),(497956,666560201),(499200,667667089),(500445,668775850),(501690,669885590),(502935,670996303),(504180,672107984),(505425,673220628),(506670,674334232),(507915,675448788),(509159,676563398),(510404,677679846),(511649,678797234),(512894,679915557),(514139,681034809),(515384,682154987),(516629,683276085),(517874,684398098),(519118,685520121),(520363,686643951),(521608,687768684),(522853,688894314),(524098,690020837),(525343,691148248),(526588,692276543),(527833,693405718),(529077,694534861),(530322,695665781),(531567,696797567),(532812,697930216),(534057,699063723),(535302,700198083),(536547,701333292),(537792,702469346),(539036,703605328),(540281,704743059),(541526,705881623),(542771,707021015),(544016,708161231),(545261,709302268),(546506,710444120),(547751,711586785),(548995,712729339),(550240,713873615),(551485,715018691),(552730,716164563),(553975,717311228),(555220,718458681),(556465,719606918),(557710,720755936),(558954,721904807),(560199,723055374),(561444,724206710),(562689,725358812),(563934,726511675),(565179,727665296),(566424,728819672),(567669,729974798),(568914,731130670),(570159,732287287),(571404,733444642),(572649,734602734),(573894,735761559),(575139,736921112),(576384,738081390),(577629,739242391),(578873,740403176),(580118,741565610),(581363,742728754),(582608,743892607),(583853,745057164),(585098,746222423),(586343,747388379),(587588,748555030),(588832,749721434),(590077,750889464),(591322,752058178),(592567,753227573),(593812,754397646),(595057,755568394),(596302,756739813),(597547,757911901),(598791,759083712),(600036,760257126),(601281,761431200),(602526,762605929),(603771,763781310),(605016,764957341),(606261,766134019),(607506,767311340),(608750,768488354),(609995,769666952),(611240,770846184),(612485,772026048),(613730,773206540),(614975,774387657),(616220,775569397),(617465,776751756),(618709,777933781),(619954,779117370),(621199,780301570),(622444,781486378),(623689,782671791),(624934,783857806),(626179,785044421),(627424,786231632),(629913,788606879),(632403,790985434),(634893,793366320),(637383,795749517),(639872,798134045),(642362,800521798),(644852,802911798),(647342,805304025),(649832,807698458),(652322,810095078),(654812,812493863),(657302,814894795),(659791,817296889),(662281,819702055),(664771,822109310),(667261,824518634),(669750,826929041),(672240,829342449),(674730,831757872),(677220,834175292),(679709,836593718),(682199,839015077),(684689,841438379),(687179,843863609),(689668,846289772),(692158,848718803),(694648,851149710),(697138,853582476),(699627,856016108),(702117,858452544),(704607,860890791),(707097,863330833),(709586,865771674),(712076,868215260),(714566,870660595),(717056,873107663),(719545,875555467),(722035,878005958),(724525,880458138),(727015,882911994),(729505,885367510),(731995,887824672),(734485,890283468),(736975,892743881),(739464,895204911),(741954,897668520),(744444,900133707),(746934,902600459),(749423,905067771),(751913,907537612),(754403,910008978),(756893,912481857),(759382,914955243),(761872,917431109),(764362,919908451),(766852,922387256),(769341,924866516),(771831,927348210),(774321,929831332),(776811,932315869),(779300,934800811),(781790,937288144),(784280,939776858),(786770,942266942),(789259,944757383),(791749,947250173),(794239,949744299),(796729,952239751),(799218,954735515),(801708,957233587),(804198,959732953),(806688,962233602),(809177,964734520),(811667,967237706),(815402,970994832),(819136,974753738),(822871,978516404),(826606,982281791),(830341,986049866),(834076,989820600),(837810,993592949),(841545,997368904),(845280,1001147425),(849014,1004927470),(852749,1008711033),(856484,1012497073),(860218,1016284549),(863953,1020075460),(867687,1023867749),(871422,1027663420),(875157,1031461431),(878891,1035260737),(882626,1039063348),(886361,1042868221),(890095,1046674310),(893830,1050483630),(897564,1054294115),(901299,1058107784),(905034,1061923591),(908769,1065741513),(912504,1069561528),(916239,1073383611),(919973,1077206716),(923708,1081032870),(927442,1084860000),(931177,1088690135),(934912,1092522230),(939891,1097633673),(944871,1102749540),(949850,1107867726),(954830,1112990241),(959809,1118114981),(964789,1123243958),(969768,1128375068),(974748,1133510329),(979727,1138647634),(984707,1143789004),(989687,1148933367),(994667,1154080682),(999646,1159229873),(1004626,1164382970),(1009605,1169537864),(1015830,1175986701),(1022054,1182438795),(1028278,1188895109),(1034503,1195356612),(1040727,1201821160),(1046951,1208289722),(1053176,1214763275),(1059400,1221239673),(1066870,1229017640),(1074340,1236801007),(1081809,1244588628),(1089278,1252381442),(1097992,1261479665),(1106706,1270584672),(1115421,1279697361),(1124135,1288815495),(1134094,1299244140),(1144053,1309680879),(1155258,1321432821),(1166461,1333192391),(1178910,1346270954),(1192604,1360670566),(1208787,1377704522),(1227461,1397382617),(1249869,1421025460),(1278501,1451280415),(1323318,1498732428)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1629052,743060,2483686,1553448,14777,0,241486,8,⟨0x59f6604c91af154ebcf7,0,0⟩⟩,⟨0x1a713e8a41631d4839ac200,1668279853,[(15061,376976676),(22592,377222218),(30123,377647883),(35144,378031371),(40165,378494288),(45185,379036191),(50206,379656928),(55227,380355996),(60248,381132952),(65268,381987138),(70289,382918381),(75309,383925758),(80330,385009088),(85350,386167324),(90371,387400280),(92881,388044353),(95392,388707055),(97902,389387767),(100413,390086943),(102923,390803931),(105433,391538914),(107943,392291795),(110454,393062788),(112964,393851179),(115475,394657498),(117985,395481000),(120496,396322238),(123006,397180438),(125516,398055826),(128026,398948295),(130537,399858105),(133047,400784419),(135557,401727489),(138067,402687202),(140578,403663839),(143088,404656509),(145598,405665484),(148108,406690650),(150619,407732308),(153129,408789513),(155640,409862990),(158150,410951767),(160661,412056593),(163171,413176470),(165681,414311714),(168191,415462207),(170702,416628296),(173212,417808931),(175723,419004932),(178233,420215226),(180744,421440654),(183254,422680121),(185764,423933988),(188274,425202135),(190785,426484952),(193295,427781296),(195806,429092077),(198316,430416131),(200827,431754388),(203337,433105662),(205847,434470362),(208357,435848364),(210868,437240106),(213378,438644356),(215888,440061546),(218398,441491555),(220909,442934840),(223419,444390132),(225929,445857882),(228439,447337972),(230950,448830880),(233460,450335299),(235971,451852308),(238481,453380583),(240992,454921224),(243502,456472888),(246012,458036070),(248522,459610654),(251033,461197162),(253543,462794214),(256054,464402970),(258564,466022036),(261075,467652591),(263585,469293223),(266095,470944470),(268605,472606222),(271116,474279038),(273626,475961477),(276136,477654096),(278646,479356788),(281157,481070131),(283667,482792656),(286177,484524938),(288687,486266873),(291198,488019060),(293708,489779999),(296219,491550993),(298729,493330531),(301240,495119932),(303750,496917671),(306260,498724361),(308770,500539907),(311281,502364939),(313791,504197910),(316302,506040186),(318812,507890206),(321323,509749350),(323833,511616048),(326343,513490947),(328853,515373956),(331364,517265742),(333874,519164710),(336384,521071524),(338894,522986098),(341405,524909114),(343915,526838955),(346425,528776302),(348935,530721072),(351446,532673962),(353956,534633335),(356467,536600672),(358977,538574327),(361488,540555793),(363998,542543415),(366508,544537903),(369018,546539181),(371529,548547974),(374039,550562610),(376550,552584618),(379060,554612316),(381571,556647248),(384081,558687720),(386591,560734473),(389101,562787436),(391612,564847362),(394122,566912542),(396633,568984554),(399143,571061683),(401654,573145516),(404164,575234329),(406674,577328887),(409184,579429126),(411695,581535824),(414205,583647240),(416715,585764151),(419225,587886496),(421736,590015065),(424246,592148103),(426756,594286399),(429266,596429893),(431777,598579387),(434287,600733111),(436798,602892727),(439308,605056459),(441819,607225977),(444329,609399499),(446839,611577835),(449349,613760932),(451860,615949611),(454370,618142078),(456881,620340030),(459391,622541664),(461902,624748688),(464412,626959293),(466922,629174309),(469432,631393690),(471943,633618275),(474453,635846245),(476963,638078440),(479473,640314815),(481984,642556218),(484494,644800819),(487004,647049467),(489514,649302120),(492025,651559633),(494535,653820166),(497046,656085481),(499556,658353730),(502067,660626681),(504577,662902483),(507087,665182001),(509597,667465197),(512108,669752943),(514618,672043378),(517129,674338291),(519639,676635816),(522150,678937747),(524660,681242215),(527170,683550099),(529680,685861363),(532191,688176897),(534701,690494820),(537211,692816021),(539721,695140465),(542232,697469047),(544742,699799880),(547252,702133857),(549762,704470947),(552273,706812051),(554783,709155273),(557294,711502448),(559804,713851677),(562315,716204801),(564825,718559917),(567335,720917931),(569845,723278814),(572356,725643479),(574866,728010015),(577377,730380280),(579887,732752357),(582398,735128109),(584908,737505617),(587418,739885799),(589928,742268630),(592439,744655033),(594949,747043083),(597460,749434656),(599970,751827823),(602481,754224465),(604991,756622649),(607501,759023305),(610011,761426408),(612522,763832893),(615032,766240821),(617542,768651125),(620052,771063784),(622563,773479737),(625073,775897037),(627583,778316624),(630093,780738476),(632604,783163537),(635114,785589855),(637625,788019342),(640135,790450042),(642646,792883871),(645156,795318870),(647666,797755988),(650176,800195205),(652687,802637474),(655197,805080831),(657708,807527203),(660218,809974623),(662729,812425022),(665239,814876429),(667749,817329802),(670259,819785123),(672770,822243353),(675280,824702516),(677790,827163574),(680300,829626509),(682811,832092286),(685321,834558924),(687831,837027389),(690341,839497664),(692852,841970717),(695362,844444562),(697873,846921156),(700383,849398508),(702894,851878578),(707914,856841871),(712935,861812890),(717956,866790527),(722977,871774665),(727997,876764198),(733018,881761000),(738039,886763969),(743060,891772999),(748080,896786987),(753101,901807827),(758121,906833420),(763142,911865670),(768162,916902478),(773183,921945756),(778204,926994410),(783225,932048350),(788245,937106481),(793266,942170731),(798287,947240009),(803308,952314234),(808328,957392311),(813349,962476186),(818369,967563755),(823390,972656971),(828410,977753729),(833431,982855988),(838452,987962662),(843473,993073680),(851003,1000746675),(858535,1008431105),(866066,1016123693),(873597,1023825245),(881127,1031534533),(888658,1039253402),(896189,1046980638),(903721,1054717078),(911251,1062459457),(918783,1070211710),(926314,1077970578),(933845,1085736921),(941376,1093510578),(948907,1101291389),(958948,1111676322),(968989,1122073346),(979031,1132483158),(989072,1142903356),(999114,1153335698),(1009155,1163777802),(1019196,1174230412),(1031747,1187310255),(1044300,1200407623),(1056851,1213517832),(1071913,1229269937),(1086975,1245042030),(1104548,1263467748),(1122120,1281917431),(1142203,1303032773),(1167306,1329467799),(1197430,1361247694),(1242616,1409026033)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1647540,775800,3117435,1584327,14705,0,217521,8,⟨0x6783835b521b9bdc9c24,0,0⟩⟩,⟨0x216979b0cc9e0a68d571b37,1749714318,[(91270,439885597),(136905,452632211),(182541,470375814),(228176,492606711),(273811,518775135),(319446,548335130),(365082,580778346),(410717,615649692),(456352,652558339),(501987,691173671),(547623,731221208),(593258,772471631),(638894,814739373),(730164,901732511),(821435,991264719),(958340,1128963056),(1140882,1316867188)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKn:aj0 4 27 12 9 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4132725) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3907157) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1696305,735666,2745404,1577238,15322,0,333186,9,⟨0x59d78bd501fa7b15f4f6,0,0⟩⟩,⟨0x1ccdd2ce1dd7ea38982017f,1656842758,[(86548,406507085),(173097,436220448),(216371,457808095),(259646,483157334),(302920,511723459),(346195,543006777),(389469,576564338),(432744,612020553),(519293,687418268),(605842,767284905),(692391,850332913),(778940,935694576),(908763,1066827251),(1081861,1245571763)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1655875,733584,2630181,1549180,14960,0,286022,9,⟨0x5681094f6191438165a8,0,0⟩⟩,⟨0x1a96c096096cc23e3683d97,1650171920,[(11832,387263083),(23664,387590073),(35496,388349287),(47328,389537569),(59160,391150628),(70992,393183089),(82824,395628548),(94656,398479640),(106488,401728119),(118320,405364935),(130152,409380329),(141984,413763925),(153816,418504823),(165648,423591704),(177480,429012920),(189312,434756590),(201144,440810692),(212976,447163144),(224808,453801885),(236640,460714946),(248472,467890513),(260304,475316980),(272136,482983002),(283968,490877528),(295800,498989838),(307632,507309565),(319464,515826718),(331296,524531688),(343128,533415262),(354960,542468624),(366792,551683351),(378624,561051415),(390456,570565173),(402288,580217357),(414120,590001067),(425952,599909754),(437784,609937212),(449616,620077564),(461448,630325242),(473280,640674981),(485112,651121801),(496944,661660990),(508776,672288096),(520608,682998910),(532440,693789452),(544272,704655963),(556104,715594888),(567936,726602866),(579768,737676719),(591600,748813445),(603432,760010200),(615264,771264296),(627096,782573189),(638928,793934472),(650760,805345862),(662592,816805201),(674424,828310442),(686256,839859644),(698088,851450968),(709920,863082669),(721752,874753090),(733584,886460660),(745416,898203886),(757248,909981348),(769080,921791698),(780912,933633655),(792744,945505997),(804576,957407564),(816408,969337251),(828240,981294005),(840072,993276823),(851904,1005284747),(863736,1017316866),(875568,1029372309),(887400,1041450247),(899232,1053549885),(911064,1065670465),(922896,1077811264),(934728,1089971590),(946560,1102150779),(958392,1114348200),(970224,1126563244),(982056,1138795332),(993888,1151043907),(1005720,1163308437),(1017552,1175588410),(1029384,1187883337),(1041216,1200192747),(1053048,1212516190),(1064880,1224853232),(1076712,1237203458),(1088544,1249566468),(1100376,1261941878),(1112208,1274329320),(1124040,1286728437),(1135872,1299138890),(1147704,1311560350),(1159536,1323992499),(1171368,1336435035),(1183200,1348887663),(1195032,1361350101),(1206864,1373822077),(1218696,1386303328),(1230528,1398793601),(1242360,1411292652),(1254192,1423800245),(1266024,1436316153),(1277856,1448840157),(1289688,1461372043),(1301520,1473911609),(1313352,1486458654),(1325184,1499012989)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1655875,733584,2630181,1558645,14960,0,286022,9,⟨0x57ceecc242783388646a,0,0⟩⟩,⟨0x1a96c096096cc23e3683d97,1650171920,[(11832,387263083),(23664,387590073),(35496,388349287),(47328,389537569),(59160,391150628),(70992,393183089),(82824,395628548),(94656,398479640),(106488,401728119),(118320,405364935),(130152,409380329),(141984,413763925),(153816,418504823),(165648,423591704),(177480,429012920),(189312,434756590),(201144,440810692),(212976,447163144),(224808,453801885),(236640,460714946),(248472,467890513),(260304,475316980),(272136,482983002),(283968,490877528),(295800,498989838),(307632,507309565),(319464,515826718),(331296,524531688),(343128,533415262),(354960,542468624),(366792,551683351),(378624,561051415),(390456,570565173),(402288,580217357),(414120,590001067),(425952,599909754),(437784,609937212),(449616,620077564),(461448,630325242),(473280,640674981),(485112,651121801),(496944,661660990),(508776,672288096),(520608,682998910),(532440,693789452),(544272,704655963),(556104,715594888),(567936,726602866),(579768,737676719),(591600,748813445),(603432,760010200),(615264,771264296),(627096,782573189),(638928,793934472),(650760,805345862),(662592,816805201),(674424,828310442),(686256,839859644),(698088,851450968),(709920,863082669),(721752,874753090),(733584,886460660),(745416,898203886),(757248,909981348),(769080,921791698),(780912,933633655),(792744,945505997),(804576,957407564),(816408,969337251),(828240,981294005),(840072,993276823),(851904,1005284747),(863736,1017316866),(875568,1029372309),(887400,1041450247),(899232,1053549885),(911064,1065670465),(922896,1077811264),(934728,1089971590),(946560,1102150779),(958392,1114348200),(970224,1126563244),(982056,1138795332),(993888,1151043907),(1005720,1163308437),(1017552,1175588410),(1029384,1187883337),(1041216,1200192747),(1053048,1212516190),(1064880,1224853232),(1076712,1237203458),(1088544,1249566468),(1100376,1261941878),(1112208,1274329320),(1124040,1286728437),(1135872,1299138890),(1147704,1311560350),(1159536,1323992499),(1171368,1336435035),(1183200,1348887663),(1195032,1361350101),(1206864,1373822077),(1218696,1386303328),(1230528,1398793601),(1242360,1411292652),(1254192,1423800245),(1266024,1436316153),(1277856,1448840157),(1289688,1461372043),(1301520,1473911609),(1313352,1486458654),(1325184,1499012989)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1671487,755401,2902958,1581322,15034,0,251732,9,⟨0x606419b77c4c6899a383,0,0⟩⟩,⟨0x203675a92b984083d4426a2,1702117923,[(137345,435252606),(274691,504309802),(412036,604301732),(549382,722541129),(686728,851347798),(824073,986500822),(961419,1125665588),(1098765,1267491359),(1236110,1411158380),(1373456,1556148851)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1611452,739871,3379907,1530879,14377,0,231684,9,⟨0x57492c5ca6e398993eef,0,0⟩⟩,⟨0x204a891b71b56ef663e8126,1675459788,[(211391,492262401),(422783,631459358),(634175,814999844),(845566,1018927460),(1056958,1232962141),(1268350,1452547513)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1649660,784694,3120604,1587940,14786,0,275174,9,⟨0x6a3420a2ed1368f31d41,0,0⟩⟩,⟨0x21bb8bd9eb179af897f53e7,1769129917,[(40240,434103430),(80481,439665964),(100601,444057055),(120722,449483669),(140842,455910373),(160962,463298346),(181082,471605196),(201203,480786550),(221323,490795050),(241444,501584457),(261564,513106427),(281685,525315433),(301805,538164739),(321925,551610994),(342045,565612163),(362166,580129078),(382286,595122674),(402407,610559162),(422527,626404093),(442647,642627630),(462767,659201433),(482888,676100162),(503008,693297990),(523129,710774395),(543249,728507202),(563370,746479396),(583490,764671949),(603610,783069925),(623730,801658797),(643851,820426168),(663971,839357928),(684092,858444708),(704212,877674273),(724332,897038057),(744452,916527306),(764573,936134937),(784693,955851566),(824934,995588818),(865175,1035690215),(905415,1076112934),(945656,1116823049),(1006017,1178358042),(1066378,1240380854),(1146860,1323716082),(1267582,1449822757)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKd:aj0 4 27 12 10 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4132725) (aj0.bHP (k:=4019941) (aj0.bHP (k:=3794373) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1674847,733527,2929346,1556399,15087,0,366751,10,⟨0x5710e4da74c963a2d2b7,0,0⟩⟩,⟨0x1cfe4620965a4f32dee581e,1654993580,[(86297,418463224),(172594,447121952),(258891,492658271),(345189,551048275),(431486,618700856),(517783,692888905),(604081,771697308),(690378,853816652),(776675,938356928),(862972,1024703875),(949270,1112427431),(1035567,1201217033),(1121864,1290848524),(1208162,1381155539),(1294459,1472009340),(1380756,1563313633)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1686346,747258,2476824,1586727,15209,0,329443,10,⟨0x5e77bf3c3735955f98f3,0,0⟩⟩,⟨0x1bbee5b9078f0a9e521b084,1677682702,[(15147,378936850),(22720,379184034),(30294,379612520),(35343,379998473),(40392,380464343),(45441,381009801),(50490,381634477),(55539,382337964),(60588,383119815),(65637,383979547),(70686,384916641),(75735,385930543),(80784,387020665),(83308,387594000),(85833,388186386),(88357,388797270),(90882,389427053),(93406,390075149),(95931,390741984),(98455,391426939),(100980,392130467),(103504,392851916),(106029,393591764),(108553,394349328),(111078,395125109),(113602,395918395),(116127,396729713),(118651,397558318),(121176,398404762),(123700,399268270),(126225,400149421),(128749,401047409),(131274,401962836),(133798,402894868),(136323,403844132),(138848,404810151),(141373,405792811),(143897,406791600),(146422,407807195),(148946,408838674),(151471,409886741),(153995,410950446),(156520,412030516),(159044,413125975),(161569,414237575),(164093,415364313),(166618,416506963),(169142,417664500),(171667,418837719),(174191,420025570),(176716,421228872),(179240,422446550),(181765,423679447),(184289,424926464),(186814,426188466),(189338,427464330),(191863,428754946),(194387,430059167),(196912,431377903),(199436,432709989),(201961,434056355),(204485,435415814),(207010,436789319),(209534,438175660),(212059,439575813),(214583,440988547),(217108,442414860),(219632,443853501),(222157,445305487),(224681,446769549),(227206,448246726),(229730,449735727),(232255,451237614),(234779,452751076),(237304,454277195),(239828,455814644),(242353,457364522),(244877,458925487),(247402,460498657),(249926,462082670),(252451,463678668),(254975,465285270),(257500,466903635),(260025,468533017),(262550,470173301),(265074,471823721),(267599,473485472),(270123,475157128),(272648,476839903),(275172,478532356),(277697,480235719),(280221,481948536),(282746,483672056),(285270,485404810),(287795,487148065),(290319,488900335),(292844,490662906),(295368,492434280),(297893,494215757),(300417,496005827),(302942,497805806),(305466,499614171),(307991,501432256),(310515,503258523),(313040,505094323),(315564,506938106),(318089,508791238),(320613,510652157),(323138,512522245),(325662,514399928),(328187,516286603),(330711,518180684),(333236,520083584),(335760,521993706),(338285,523912475),(340809,525838286),(343334,527772578),(345858,529713733),(348383,531663206),(350907,533619368),(353432,535583688),(355956,537554528),(358481,539533369),(361005,541518562),(363530,543511603),(366054,545510833),(368579,547517761),(371103,549530719),(373628,551551227),(376152,553577610),(378677,555611399),(381202,557651719),(383727,559698498),(386251,561750849),(388776,563810329),(391300,565875236),(393825,567947136),(396349,570024320),(398874,572108367),(401398,574197559),(403923,576293485),(406447,578394420),(408972,580501963),(411496,582614382),(414021,584733288),(416545,586856939),(419070,588986957),(421594,591121594),(424119,593262481),(426643,595407863),(429168,597559381),(431692,599715272),(434217,601877188),(436741,604043360),(439266,606215448),(441790,608391676),(444315,610573715),(446839,612759780),(449364,614951552),(451888,617147242),(454413,619348537),(456937,621553643),(459462,623764255),(461986,625978572),(464511,628198301),(467035,630421632),(469560,632650280),(472084,634882432),(474609,637119808),(477133,639360591),(479658,641606509),(482182,643855738),(484707,646110016),(487231,648367512),(489756,650629971),(492280,652895558),(494805,655166026),(497329,657439533),(499854,659717839),(502379,662000003),(504904,664285984),(507428,666574834),(509953,668868327),(512477,671164608),(515002,673465456),(517526,675769012),(520051,678077062),(522575,680387740),(525100,682702842),(527624,685020497),(530149,687342504),(532673,689666990),(535198,691995761),(537722,694326937),(540247,696662332),(542771,699000061),(545296,701341944),(547820,703686093),(550345,706034332),(552869,708384769),(555394,710739235),(557918,713095833),(560443,715456399),(562967,717819033),(565492,720185576),(568016,722554125),(570541,724926525),(573065,727300870),(575590,729679011),(578114,732059035),(580639,734442802),(583163,736828393),(585688,739217674),(588212,741608722),(590737,744003407),(593261,746399805),(595786,748799788),(598310,751201430),(600835,753606607),(603359,756013390),(605884,758423660),(608408,760835485),(610933,763250749),(613457,765667516),(615982,768087678),(618506,770509293),(621031,772934257),(623556,775361588),(626081,777791263),(628605,780222297),(631130,782656593),(633654,785092201),(636179,787531029),(638703,789971124),(641228,792414399),(643752,794858897),(646277,797306534),(648801,799755351),(651326,802207269),(653850,804660325),(656375,807116443),(658899,809573659),(661424,812033899),(663948,814495197),(666473,816959483),(668997,819424787),(671522,821893044),(674046,824362281),(676571,826834436),(679095,829307533),(681620,831783515),(684144,834260403),(686669,836740141),(689193,839220750),(691718,841704178),(694242,844188440),(696767,846675490),(699291,849163340),(701816,851653947),(704340,854145321),(706865,856639421),(709389,859134256),(711914,861631787),(714438,864130021),(716963,866630922),(719487,869132495),(722012,871636707),(724536,874141560),(727061,876649024),(729585,879157100),(732110,881667760),(734634,884179002),(737159,886692802),(742208,891724040),(747258,896762366),(752307,901805679),(757356,906854875),(762405,911909852),(767454,916970513),(772503,922036761),(777552,927108502),(782601,932185645),(787650,937268098),(792699,942355775),(797748,947448589),(802797,952546454),(807846,957649288),(812895,962757011),(817944,967869542),(822993,972986805),(828042,978108722),(833091,983235219),(838140,988366223),(843189,993501662),(848238,998641467),(853287,1003785569),(858336,1008933899),(863385,1014086392),(868434,1019242984),(876007,1026984906),(883581,1034736721),(891155,1042497204),(898729,1050266159),(906302,1058042367),(913876,1065827695),(921449,1073619909),(929023,1081420890),(936596,1089228408),(944170,1097044361),(951743,1104866522),(959317,1112696803),(966890,1120532982),(974464,1128376983),(984562,1138845267),(994660,1149325030),(1004758,1159815953),(1014857,1170318770),(1024955,1180831104),(1035053,1191353710),(1045151,1201886312),(1057773,1215065195),(1070396,1228259826),(1083018,1241467636),(1098165,1257335768),(1113312,1273222968),(1130985,1291782754),(1151181,1313021335),(1173901,1336949630),(1201671,1366244592),(1239538,1406270528)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1688814,758906,2973920,1595773,15107,0,292785,10,⟨0x6341c7c9968254e1cc89,0,0⟩⟩,⟨0x21316b80ddd02a6ddc9552b,1711005736,[(137982,441487062),(275965,510240071),(413948,610057062),(551931,728327891),(689914,857340612),(827897,992826235),(965880,1132409998),(1103863,1274716108),(1241846,1418908520),(1379829,1564455670)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1636684,745374,3031628,1553233,14535,0,269256,10,⟨0x5b5247482aba93c849aa,0,0⟩⟩,⟨0x202db49bef3ae94a8f8ad0b,1682092520,[(212964,473814334),(319446,538798241),(532410,710605633),(745374,911010918),(958338,1124555710)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1686754,799823,2679767,1622899,15089,0,282857,10,⟨0x7358cad1cbe91587a826,0,0⟩⟩,⟨0x22864ba798fdd8477ee93cd,1795387045,[(20508,404339081),(41016,405648890),(61524,408190500),(82033,411940180),(102541,416865446),(123049,422927094),(143557,430079627),(164066,438273050),(184574,447452501),(205082,457561919),(225590,468543706),(246099,480340783),(266607,492895190),(287115,506152314),(307623,520059220),(328132,534566364),(348640,549625005),(369149,565192387),(389657,581225916),(410165,597688380),(430673,614544840),(451182,631764089),(471690,649315111),(492198,667171940),(512706,685310132),(533215,703708315),(553723,722344403),(574231,741200807),(594739,760260701),(615248,779509696),(635756,798931942),(656265,818516590),(676773,838250099),(697281,858122799),(717789,878124976),(738298,898248725),(758806,918483939),(779314,938824128),(799822,959262433),(820331,979793552),(840839,1000409680),(861347,1021106470),(881855,1041878990),(902364,1062723705),(922872,1083634369),(943380,1104608101),(963888,1125641288),(984397,1146731610),(1004905,1167873897),(1025414,1189067318),(1045922,1210307114),(1066430,1231591809),(1086938,1252919063),(1127955,1295693699),(1168971,1338613116),(1230496,1403236839),(1312530,1489796818)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKe:aj0 4 27 12 11 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4132725) (aj0.bHP (k:=4019941) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1673711,736775,2828912,1574084,15062,0,368375,11,⟨0x5a6b8f1a68b028ac0c10,0,0⟩⟩,⟨0x1c2987ffebf6dc9612e8b81,1660433281,[(56674,406546141),(94458,413860714),(132241,425086513),(170024,439940656),(188916,448625688),(207808,458090422),(226700,468289694),(245591,479177779),(264483,490711351),(283374,502845876),(302266,515540894),(321158,528755905),(340050,542453121),(358941,556596202),(377833,571153338),(396724,586091949),(415616,601384803),(434508,617004457),(453400,632926302),(472291,649126807),(491183,665586841),(510074,682285514),(528966,699207016),(547858,716334342),(585641,751147589),(623424,786621882),(661208,822670359),(698991,859216984),(736774,896199963),(774558,933567009),(812341,971270731),(869016,1028376466),(925691,1086046864),(1001258,1163670717),(1076824,1241980711),(1190174,1360469852)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1696365,762064,3049589,1602590,15161,0,300718,11,⟨0x64fdcf54add1b03a3172,0,0⟩⟩,⟨0x22041ec0cbf4b4cc3883baf,1719141109,[(138557,447621510),(277114,516032260),(415671,615616703),(554228,733853068),(692785,863002675),(831342,998749749),(969899,1138682162),(1108456,1281398343),(1247013,1426044976),(1385570,1572078828)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1623133,747914,2874394,1541609,14466,0,304710,11,⟨0x5a78289c7c635455741e,0,0⟩⟩,⟨0x1e62e8d02ff31997ce996be,1685013682,[(135984,429973819),(271968,498484702),(407953,597629716),(543937,714813477),(679921,842431954),(815906,976314358),(951890,1114151269),(1087874,1254611663),(1223859,1396889040),(1359843,1540468657)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1691961,789801,2745809,1625027,15022,0,228065,11,⟨0x7119fd0be8465b675494,0,0⟩⟩,⟨0x21e58a82e386eef0fedbeae,1774637798,[(40502,408983990),(81005,415045522),(101256,419800214),(121507,425657683),(141758,432575532),(162010,440507070),(182261,449400852),(202513,459204689),(222764,469863257),(243015,481322389),(263266,493528059),(283518,506428246),(303769,519970924),(324020,534108332),(344271,548794746),(364523,563988037),(384774,579646723),(405026,595735271),(425277,612217853),(445528,629063746),(465779,646244032),(486031,663733096),(506282,681504990),(526534,699539340),(546785,717814168),(567036,736311927),(587287,755015800),(607539,773911378),(627790,792982785),(648041,812218153),(668292,831605788),(688544,851135960),(708795,870796948),(729047,890581722),(769549,930485499),(810052,970791150),(850554,1011447502),(891057,1052414754),(951811,1114369497),(1012565,1176842432),(1093570,1260809200),(1235329,1409200662)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKf:aj0 4 27 12 12 68730000000000000 0 3562974 4476076 0 0 id ⟨1,0,0,262144*(27+12),0,0⟩:=
 (aj0.bHP (k:=4245509) (aj0.bHP (k:=4132725) (aj0.bHP (k:=4019941) (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1681958,740793,2861591,1580467,15076,0,370384,12,⟨0x5c54417684f7d53aaf8e,0,0⟩⟩,⟨0x1ddb8b4683ba3eac7ab2818,1669759031,[(87152,415473878),(174304,444933358),(261456,491598235),(348608,551258299),(435760,620208261),(522912,695668208),(610064,775705772),(697216,859012723),(784369,944703934),(871521,1032169110),(958673,1120983659),(1045825,1210843738),(1132977,1301528002),(1220129,1392872107),(1307281,1484751869),(1394433,1577071926)]⟩⟩ Kq)
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1722700,772135,2749097,1624906,15287,0,355293,12,⟨0x6adcf2712386ab676770,0,0⟩⟩,⟨0x22c2dd5a73f8ec005e79d37,1736441649,[(140388,430155728),(280776,503012106),(421164,607500456),(561552,730175874),(701940,863197900),(842329,1002368131),(982717,1145395971),(1123105,1290973240),(1263493,1438310807),(1403881,1586909618)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1648436,759869,3097195,1566520,14728,0,209295,12,⟨0x606a682497b7d9fbe0f3,0,0⟩⟩,⟨0x20fcfa517f02bdfbf7f2c83,1714749921,[(138158,448745549),(276316,516601922),(414474,615531933),(552632,733129902),(690790,861682095),(828948,996868348),(967106,1136267686),(1105264,1278471110),(1243422,1422619898),(1381580,1568167016)]⟩⟩ Kq))
  (buy (dFG.dFV (f:=⟨67747302225,88394,369,6239633,311600⟩) Kq)
  ⟨⟨1690513,798763,2564146,1626170,15109,0,223159,12,⟨0x739c7910c8bbb48217e1,0,0⟩⟩,⟨0x21c6c86629b0d2ccb1173ee,1791279830,[(17829,395151096),(28527,395611889),(39224,396418604),(46356,397147473),(53488,398028107),(60619,399059292),(67751,400240128),(74883,401569163),(82015,403044955),(89147,404665943),(96279,406430454),(103411,408336710),(110543,410382830),(117674,412566525),(124806,414886350),(131938,417339866),(135504,418616070),(139070,419924862),(142636,421265956),(146201,422638671),(149767,424043484),(153333,425479718),(156899,426947072),(160465,428445245),(164031,429973930),(167597,431532820),(171163,433121606),(174728,434739519),(178294,436387153),(181860,438063743),(185426,439768975),(188992,441502532),(192558,443264096),(196124,445053348),(199690,446869971),(203256,448713645),(206822,450584052),(210388,452480872),(213954,454403787),(217520,456352479),(221086,458326631),(224652,460325925),(228218,462350045),(231783,464398100),(235349,466470925),(238915,468567636),(242481,470687923),(246047,472831475),(249613,474997987),(253179,477187152),(256745,479398667),(260310,481631600),(263876,483886905),(267442,486163661),(271008,488461573),(274574,490780348),(278140,493119697),(281706,495479331),(285272,497858966),(288837,500257643),(292403,502676429),(295969,505114376),(299535,507571212),(303101,510046663),(306667,512540463),(310233,515052345),(313799,517582048),(317365,520129312),(320931,522693880),(324497,525275499),(328063,527873919),(331629,530488893),(335195,533120176),(338761,535767528),(342327,538430710),(345892,541108735),(349458,543802872),(353024,546512145),(356590,549236328),(360156,551975198),(363722,554728535),(367288,557496125),(370854,560277752),(374419,563072422),(377985,565881495),(381551,568703984),(385117,571539688),(388683,574388410),(392249,577249953),(395815,580124125),(399381,583010738),(402946,585908788),(406512,588819719),(410078,591742539),(413644,594677068),(417210,597623132),(420776,600580557),(424342,603549174),(427908,606528816),(431474,609519317),(435040,612520515),(438606,615532251),(442172,618554368),(445738,621586712),(449304,624629129),(452870,627681471),(456436,630743590),(460001,633814479),(463567,636895718),(467133,639986307),(470699,643086108),(474265,646194985),(477831,649312806),(481397,652439438),(484963,655574752),(488528,658717740),(492094,661870039),(495660,665030645),(499226,668199439),(502792,671376301),(506358,674561115),(509924,677753765),(513490,680954138),(517055,684161223),(520621,687376709),(524187,690599591),(527753,693829762),(531319,697067119),(534885,700311559),(538451,703562982),(542017,706821289),(545583,710086382),(549149,713358166),(552715,716636546),(556281,719921430),(559847,723212728),(563413,726510348),(566979,729814204),(570545,733124209),(574110,736439346),(577676,739761393),(581242,743089336),(584808,746423096),(588374,749762592),(591940,753107745),(595506,756458480),(599072,759814720),(602637,763175446),(606203,766542471),(609769,769914781),(613335,773292304),(616901,776674971),(620467,780062712),(624033,783455460),(627599,786853148),(631164,790254757),(634730,793662129),(638296,797074248),(641862,800491052),(648994,807338468),(656126,814203897),(663258,821086876),(670390,827986953),(677522,834903693),(684654,841836673),(691785,848784510),(698917,855748754),(706049,862728050),(713181,869722024),(720312,876729331),(727444,883751586),(734576,890787470),(741708,897836652),(748839,904897821),(755971,911972650),(763103,919059846),(770235,926159120),(777367,933270187),(784499,940392774),(791631,947526612),(798763,954671444),(805894,961826013),(813026,968992083),(820158,976168412),(827290,983354771),(834421,990549925),(841553,997755675),(848685,1004970802),(855817,1012195099),(862948,1019427352),(870080,1026669394),(877212,1033920023),(884344,1041179055),(891476,1048446311),(898608,1055721616),(909306,1066649299),(920003,1077593137),(930701,1088554645),(941399,1099532292),(952096,1110524559),(962794,1121533029),(977057,1136232786),(991321,1150958725),(1005585,1165708839),(1019849,1180482203),(1034112,1195276896),(1051942,1213801738),(1069771,1232357630),(1087600,1250944150),(1108996,1273287729),(1130392,1295671218),(1155353,1321831920),(1187446,1355538184),(1226671,1396835114),(1283726,1457081925)]⟩⟩ Kq))
end aaa.adI.bCI
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.f5f
theorem f5g:bCJ.Low 4 15 88945 27 12 68730000000000000 3562974 4476076:=
 bCJ.low ⟨57136619532,88394,369,6239633,311600⟩ [
(4019941,⟨⟨1664563,695163,3999159,1559413,14672,0,⟨0x4fb727d88448b3f41eda,0,0⟩⟩,⟨0x16720f43f72d0730b0ca28b,1532681283,[(18293,171339489),(36587,174367818),(51832,178594443),(67077,184258734),(79272,189741236),(91468,195995451),(103664,202950854),(115860,210538712),(134154,222964250),(152448,236464914),(161594,243561875),(170741,250864891),(179888,258355520),(189035,266017639),(198182,273836585),(207329,281799042),(216476,289892939),(225623,298107342),(234769,306431429),(243916,314858054),(253063,323378188),(262210,331984471),(271357,340670225),(280504,349429393),(289651,358256469),(298798,367146448),(307944,376093790),(317091,385096299),(326238,394149207),(335385,403249049),(344532,412392655),(353679,421577121),(371973,440058187),(390266,458672391),(408560,477405796),(420756,489953584),(432952,502544271),(445148,515174662),(457344,527841859),(469539,540542193),(481735,553275356),(493931,566038132),(506127,578828535),(518323,591644746),(530519,604485103),(542714,617347023),(554910,630231213),(567106,643135328),(579302,656058177),(591498,668998663),(603694,681955770),(615889,694927492),(628085,707915086),(640281,720916679),(652477,733931521),(664673,746958910),(676869,759998196),(689064,773047699),(701260,786108993),(713456,799180477),(725652,812261655),(737848,825352061),(750044,838451260),(765288,854835926),(780533,871234021),(795778,887643781),(811023,904064566),(826268,920495781),(841513,936936872),(856757,953386246),(872002,969845580),(887247,986313349),(902492,1002789134),(917736,1019271462),(932981,1035762129),(951275,1055560027),(969569,1075367331),(987862,1095182442),(1006156,1115007050),(1024450,1134839628),(1042744,1154679764),(1064086,1177834544),(1085429,1200999604),(1106772,1224173335),(1128115,1247355250),(1152506,1273857227),(1176898,1300369774),(1204339,1330207013),(1231780,1360054787),(1265318,1396547626),(1298857,1433055145),(1344591,1482857117)]⟩⟩),
(4245509,⟨⟨1720709,754252,3999159,1631170,15167,0,⟨0x676231e99d2b8819979b,0,0⟩⟩,⟨0x1f7afd8c38c02d7e94026a5,1662150413,[(59157,187212171),(118314,217297317),(207049,285414131),(295785,367178000),(384520,455188271),(473256,546390496),(561991,639400242),(621148,702053259),(680305,765073626),(798619,891901759),(916933,1019450491),(1064826,1179541879),(1242297,1372273457)]⟩⟩),
(4476076,⟨⟨1720709,790759,3999159,1650361,15167,0,⟨0x7541494856bf6b8665a2,0,0⟩⟩,⟨0x2554296f5aff4f8bba6f2a0,1742123558,[(131793,229074691),(263586,338416495),(395379,467563703),(527172,603780689),(658965,743144771),(746827,837020299),(834690,931395141),(1010414,1121130136),(1230069,1359435212)]⟩⟩)]
  (by decide+kernel) (by decide+kernel) (by decide+kernel)
theorem f5h:bCJ.Low 4 15 88945 27 12 68730000000000000 3562974 4476076:=
 f5g
theorem f5i:bF4.bFX 27 12 68730 4476076:=
 ⟨by decide,[
⟨3038,1528,2940,27,4520175,6520822843219,0,false⟩,
⟨2907,1479,2823,26,4572646,5623347135378,0,false⟩,
⟨2275,1179,2209,20,4681630,2205574292492,0,false⟩,
⟨938,493,912,8,4883123,65433840744,0,false⟩,
⟨612,347,596,5,5260482,14003296607,0,false⟩,
⟨514,312,512,4,6254487,8645958190,0,false⟩,
⟨773,521,798,6,6952764,62163773689,0,false⟩],by decide+kernel⟩
end aaa.adI.f5f
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bCI
open bGf
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open aap.bQN (cf4)
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
theorem uKo{agx:ℕ}(hu₁:u≤17)(hb₁:b≤42)
  (hdp:(u/3+u/3)*(dep-1)<b)(high:bF4.bFX b u q j)
  (cost:j≤10000000)(hs:2≤15)(hs':15≤96)(hp:agx≠0)
  {extra steps limit:ℕ}(ticket:bGk (15+1) 15 1 agx extra steps limit)
  (hc:bCJ.Low dep 15 agx b u (1000000000000*q) (131962*b) j)
  (hf₀:Low dep b u (1000000000000*q) (131962*b) j):
  bGc b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit bGl he he'
 subst b u
 by_contra! hn
 obtain⟨_,_,_,_,_,ch,h₁,h₂⟩:=bGl
 obtain⟨D,S,τ⟩:=bGt ρ ch h₁ h₂
 have hsub:T⊆akt fam (ajD E ρ fam) H:=
  fun z hz=>mem_filter.mpr ⟨ht.inside hz,ht.afN z hz⟩
 have hr:Raw.Rich fam (ajD E ρ fam) F H (1000000000000*q):=
  ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
   fun _ hz=>(mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
 obtain⟨sched,hsched⟩:=high.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF4.bF9.bGA ha ht g hH fit hn hsched))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=aap.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=afb hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hdeg:0<P.degreeOf 3:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hr.full.active)
 have hsep:φ (pderiv 3 P)≠0:=fun hv=>
  afh hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp hv))
 have hdg:P.degreeOf 3≤Raw.index H/3:=by
  refine degreeOf_le_iff.mpr fun a ha=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord a≤Raw.index H:=hc a ha
  rw[adI.ad8] at h₀
  omega
 have hdep:bFZ.bF0 φ δ₀ dep:=by
  intro f _ i τ₀ F₀ h₀ h₁ h₂ h₃ h₄ h₅
  refine bFZ.bGm (d:=dep) hφ hf hsep hd hdeg ?_ h₀ h₁ h₂ h₃ h₄ h₅
  change (P.degreeOf 3+P.degreeOf 3)*(dep-1)<P.totalDegree
  have he:P.totalDegree=H.totalDegree:=hr.full.degree
  rw[he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add hdg hdg)) hdp
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have ub:P.degreeOf 3≤5:=by omega
 by_cases he:bGg.Small k φ δ₀ 15
 · obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hc k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.anE hi hj
   rw[bCJ.bGd,if_neg hp] at hpay
   exact bGs hs hs' ticket he fit τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
    hh hχ hmark hpay (cost.trans (by decide)) hj
 obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hf₀ k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.anE hi hj
 exact bQN.uKr (cost:=id) he hu₁ τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
  hh hχ hmark hpay cost hj
end bCI
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bCI
open bGf
theorem uKa:Low 4 27 12 68730000000000000 3562974 4476076:=by
 apply cfv
 intro g hg
 interval_cases g
 · exact uKb
 · exact uKc
 · exact uKg
 · exact uKh
 · exact uKi
 · exact uKj
 · exact uKk
 · exact uKl
 · exact uKm
 · exact uKn
 · exact uKd
 · exact uKe
 · exact uKf
theorem bFT:bGc 27 12 68730:=
 uKo (dep:=4) (agx:=88945) (extra:=1197) (steps:=20265474) (limit:=16400)
  Dp Dp Dp f5f.f5i
  Dp Dp Dp Dp
  ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  f5f.f5h
  uKa
end aaa.adI.bCI
end
end
