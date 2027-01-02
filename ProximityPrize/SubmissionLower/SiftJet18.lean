import ProximityPrize.SubmissionLower.Twist18
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
section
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
theorem f8D(hf:f≠0){x:Φ}(hs:score v 0 f<v.val x):
  score v 0 f+1≤v.val x:=by
 obtain⟨j,_,he,_⟩:=v.first 0 hf
 rw[zero_mul,add_zero] at he
 rw[←he] at hs ⊢
 exact v.aMW hs
theorem f8C(hz:aMy v z 0)(hμ:0<μ)(hf:f≠0)
  (he:0≤η)(ht:η*lift v μ z f≤1):
  aND v η (taylor z f) f.natDegree (score v 0 f) (lift v μ z f):=by
 have hp:=ak9 hz hμ hf
 refine⟨hp.low,hp.high,hp.plain,fun i hi=> ?_⟩
 rcases le_or_gt (lift v μ z f) (i:ℚ) with h|h
 · linarith only[hp.plain i hi,mul_le_mul_of_nonneg_left h he]
 have hj:=f8D hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[hp.aOD i hi,mul_lt_mul_of_pos_left h hμ])
 linarith only[hj,ht,mul_nonneg he (Nat.cast_nonneg (α:=ℚ) i)]
theorem f8F(hv:aNF v δ)(hz:aMy v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (ha:0<lift v μ z f)(he:ab0 δ f≠0):
  aMy v (agu δ h l a) (((min a (agW h f):ℕ):ℚ)*agW h f):=by
 have step (g) (hg:g∈parts h):
   aMy v (aNw δ h g l^aNg δ h a g)
    (l*(agW h g*score v 0 g)+(if g=f then ((min a (agW h f):ℕ):ℚ)*agW h f else 0)):=by
  by_cases hgf:g=f
  · subst g
    rw[aNg,ite_eq_left he,ite_eq_left rfl]
    refine((aOA hv hz hc hμ hu hh hf hl ha).pow (min a (agW h f))).mono ?_
    have h₁:((min a (agW h f):ℕ):ℚ)≤agW h f:=Nat.cast_le.mpr (min_le_right ..)
    have h₃:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
     (aN7 v (good hh hf).2.1)
    have h₄:=mul_le_mul_of_nonpos_right h₁ h₃
    linarith only[h₄]
  rw[ite_eq_right hgf,add_zero]
  refine((aNL hv hu g l).pow (aNg δ h a g)).mono ?_
  have h₁:(aNg δ h a g:ℚ)≤agW h g:=by exact_mod_cast (aNh δ h a g).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (aN7 v (good hh hg).2.1)
  rw[mul_left_comm (l:ℚ)]
  exact mul_le_mul_of_nonpos_right h₁ h₂
 have hs:=aMy.prod step
 rw[sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
 refine(((aMy.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[aOq _ hh] at h₁
 linarith only[h₁]
/-- The integral valuation upgrades any positive lift to a matching order of
the derivation resultant.  Below the unit threshold we rescale the tilt. -/
theorem kFd(hv:aNF v δ)(hz:aMy v z 0)(hc:δ z=0)(hμ:0<μ)
  (hf:f≠0)(ha:0<lift v μ z f):
  aMy v (resultant f (ab0 δ f) f.natDegree f.natDegree)
   (2*f.natDegree*score v 0 f+lift v μ z f):=by
 rw[←aNl f (show(ab0 δ f).natDegree≤f.natDegree from aNB δ 1 _) z,
  aOr hc]
 have aux {r:ℚ} (hp:aND v r (taylor z f) f.natDegree (score v 0 f) (lift v μ z f))
   (hr:0≤r)(h:1≤r*lift v μ z f):
   aMy v (resultant (taylor z f) (ab0 δ (taylor z f)) f.natDegree f.natDegree)
    (2*f.natDegree*score v 0 f+lift v μ z f):=by
  refine(aOn hp (hp.aOz hv) hr).mono ?_
  linarith only[mul_le_mul_of_nonneg_right h ha.le]
 rcases le_total 1 (μ*lift v μ z f) with he|_
 · exact aux (ak9 hz hμ hf) hμ.le he
 have hi:=inv_mul_cancel₀ ha.ne'
 exact aux (f8C hz hμ hf (inv_nonneg.mpr ha.le) hi.le) (inv_nonneg.mpr ha.le) hi.ge
theorem kFe(hv:aNF v δ)(hz:aMy v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l):
  aMy v (aNw δ h f l) (l*score v 0 f+agW h f*lift v μ z f):=by
 rcases (aN5 hz hμ (good hh hf).1.ne_zero).eq_or_lt with he|ha
 · rw[←he,mul_zero,add_zero]
   exact aNL hv hu f l
 have h₁:=kFd hv hz hc hμ (good hh hf).1.ne_zero ha
 rw[aNx hh hf hl]
 refine((((aMy.nat v _).pow _).mul (h₁.pow _)).mul (aOs _ _ _)).mono ?_
 obtain⟨hd,hs⟩:=aOm v hh hf
 rw[hd,hs]
 have h₂:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
 have h₃:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aN7 v (good hh hf).2.1)
 linarith only[h₂,h₃]
theorem kFf(hv:aNF v δ)(hz:aMy v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hl:h.natDegree≤l)(a:ℕ):
  aMy v (agu δ h l a)
   (∑f∈parts h,(aNg δ h a f:ℚ)*(agW h f*lift v μ z f)):=by
 have step (f) (hf:f∈parts h):
   aMy v (aNw δ h f l^aNg δ h a f)
    (l*(agW h f*score v 0 f)+(aNg δ h a f:ℚ)*(agW h f*lift v μ z f)):=by
  refine((kFe hv hz hc hμ hu hh hf hl).pow (aNg δ h a f)).mono ?_
  have h₁:(aNg δ h a f:ℚ)≤agW h f:=by exact_mod_cast (aNh δ h a f).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (aN7 v (good hh hf).2.1)
  linarith only[mul_le_mul_of_nonpos_right h₁ h₂]
 have hs:=aMy.prod step
 rw[sum_add_distrib,←mul_sum] at hs
 refine(((aMy.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[aOq _ hh] at h₁
 linarith only[h₁]
theorem kFc(hz:aMy v z 0)(hμ:0<μ)(hh:h≠0)(hl:h.natDegree≤l):
  aMy v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-
   ∑f∈parts h,(agW h f:ℚ)*(agW h f*lift v μ z f))):=by
 have hp:aMy v (cluster h)
   (∑f∈parts h,∑g∈parts h,((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g):=by
  unfold cluster
  refine aMy.prod fun f hf=>aMy.prod fun g hg=> ?_
  exact(aOd hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
 rw[aOF _ _ _ hh] at hp
 refine(((aMy.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aOE v hh)
 push_cast
 linarith only[h₂]
theorem kFb(hμ:0<μ)(ha:0≤α)(ht:α<τ)
  (hy:τ*β≤τ*α*γ+(τ-α)*η)
  (hx:2*κ*ω+μ*(γ^2-β)≤q₀)
  (hs:μ*τ*(τ-α)≤2*κ*ω+μ*(γ^2-α*γ)):
  1≤q₀/(μ*τ*(τ-α))+η/(τ*τ):=by
 have ht':=ha.trans_lt ht
 have hp:=sub_pos.mpr ht
 have hc:τ*μ*τ*(τ-α)≤τ*q₀+μ*(τ-α)*η:=by
  linarith only[mul_le_mul_of_nonneg_left hy hμ.le,
   mul_le_mul_of_nonneg_left hx ht'.le,mul_le_mul_of_nonneg_left hs ht'.le]
 field_simp
<;>linarith only[hc]
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Local.ae1(hv:Local v φ.toRingHom u)(hd:aNF v δ)(hc:δ z=0)
  (hz:aMy v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:agQ E δ h a)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:afy φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (agu δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→agu δ h l ⌈τ⌉₊ ≠ 0 →
   (a:ℚ)<τ→1≤x/(μ*τ*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
 have h₂:=mul_pos ht ht
 by_cases hy':τ*τ≤y
 · exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr hy')
 have h₃:=hv.aOt hz hh hu hs
 let A:= ⌈τ⌉₊
 have hA:τ≤(A:ℚ):=Nat.le_ceil _
 have hy₀:=(kFf hd hz hc hμ hu hh hl A hn₂).trans hyx
 have hx₀:=(kFc hz hμ hh hl hn₁).trans hxy
 have hsup:=aOB hu hμ.le (Nat.cast_nonneg _) ha hl' (β:=lift v μ z h)
  (by rw[aNY hμ,aaK,add_sub_cancel];exact h₃)
 apply kFb hμ (Nat.cast_nonneg _) hlt _ hx₀ hsup
 refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₀ (sub_nonneg.mpr hlt.le)))
 rw[lift_sum _ _ _ hh,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun f hf=> ?_
 have hg:=aN5 hz hμ (good hh hf).1.ne_zero
 rcases hg.eq_or_lt with hz₀|hp
 · simp[←hz₀]
 have hpos:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) (agW h f)) hp.le
 rcases le_or_gt (agW h f) a with hba|hb
 · have hb':=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba:(agW h f:ℚ)≤a) ht.le
   have hq:=mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg
    (Nat.cast_nonneg (α:=ℚ) (aNg δ h A f)) hpos)
   linarith only[mul_le_mul_of_nonneg_right hb' hpos,hq]
 have hd':ab0 δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hp.not_ge (hv.aOa hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
 have hb':(agW h f:ℚ)≤τ:=by
  by_contra! hbig
  have hm':=(f8F (a:=A) hd hz hc hμ hu hh hf hl hp hd' hn₂).trans hyx
  rw[Nat.cast_min] at hm'
  exact hy' ((mul_le_mul (le_min hA hbig.le) hbig.le ht.le
   (ht.le.trans (le_min hA hbig.le))).trans hm')
 rw[aNg,ite_eq_left hd',Nat.cast_min,min_eq_right (hb'.trans hA)]
 have hq:=mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℚ) a)
 linarith only[mul_le_mul_of_nonneg_right hq hpos]
end aaa.Gauge
end
end
section
noncomputable section
namespace aaa.aaf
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
theorem aeT.dS1(hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hp:Asymptotic φ B₀.S B₀.T a b S)(hm:x∈S)(hx:x≠0)
  (hs:I₁⊆I₀):
  (∑z∈I₁,(v₀ z).val x)≤A₀/720*charge B₀ l₀ b₀ u₀ a b:=by
 obtain⟨y,c,hy,hp⟩:=hp
 refine aOR (c:=∑z∈I₁,(v₀ z).val y) (d:=A₀/720*charge B₀ l₀ b₀ u₀ c c) ?_
 intro n
 have hn:=mul_ne_zero hy (pow_ne_zero n hx)
 have hu:=hb.aO3 (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hs
 rw[aCZ,charge_mul] at hu
 have hv':(∑z∈I₁,((v₀ z).val y+n*(v₀ z).val x))≤ ∑z∈I₁,(v₀ z).val (y*x^n):=
  Finset.sum_le_sum fun z hz=>((aMy.self _ _).mul ((aMy.self (v₀ z) x).pow n)) hn
 rw[sum_add_distrib,←mul_sum] at hv'
 linarith only[hu,hv']
theorem aeT.dSq(hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hp:Asymptotic φ B₀.S B₀.T a b S)(hm:x∈S)(hx:x≠0)
  (hs:I₁⊆I₀):
  (∑z∈I₁,max 0 ((v₀ z).val x))≤A₀/720*charge B₀ l₀ b₀ u₀ a b:=by
 have ht:=hb.dS1 hp hm hx
  ((filter_subset (fun z=>0≤(v₀ z).val x) I₁).trans hs)
 rw[sum_filter] at ht
 simpa only[max_def] using ht
def shared(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)
variable{d₀:Derivation ℤ E E}
theorem aeT.ae1[CharP Φ 2130706433]
  (hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:aeO φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈aab.afq φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hguard:agQ E δ h k)
  (hslant:∀z∈I₀,afy φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=aOZ hb.aCF.standard hp
 have hlen:=(aab.ag5.mp hp).1
 let I:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=filter_subset ..
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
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
 have h₃:∀z∈I,1≤x z/(μ*τ*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ,hne⟩:=mem_filter.mp hI
  have hv:=hb.points z hZ
  have hh₀:=hb.aCF.orders z hZ
  rw[afF,aeval_eq_eval] at hh₀
  exact hv.ae1 (hv.aOz hf hd (aO6 (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.afq hh hp) hlen hne
   hguard hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 rw[←hsplit,Nat.cast_add,shared,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end aaa.aaf
end
end
section
section Facet
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {f g h:Polynomial Φ} {a b c j k l m n:ℕ} {z:Φ}
variable {v:abn Φ} {q₀ q₁ μ α β τ:ℚ}
-- A fixed row break at one keeps the two lowest terms of the diagonal resultant.
theorem f8p (hf:aND v μ f m q₀ α) (hg:aND v μ g n q₁ β)
  (hμ:0≤μ) (c:ℕ)
  (hc:τ≤aOu (c+β) (m+n)-aOu c m-aOu (β-(α-c)) n):
  aMy v (resultant f g m n) (n*q₀+m*q₁+μ*τ):=by
 let R:=fun i:Fin (m+n)=>μ*aOe (c+β) i
 let D:Fin (m+n)→ℚ:=fun j:Fin (m+n)=>j.addCases
  (fun u:Fin m=>q₁-μ*aOe c u) (fun u:Fin n=>q₀-μ*aOe (β-(α-c)) u)
 have h (i j:Fin (m+n)):aMy v (sylvester f g m n i j) (R i+D j):=by
  unfold sylvester R D
  rw[Matrix.of_apply]
  induction j using Fin.addCases with
  | left j=>
   rw[Fin.addCases_left,Fin.addCases_left]
   split
   next hj=>rw[add_comm (c:ℚ) β];exact hg.column hμ c hj.1
   exact aMy.zero _ _
  | right j=>
   rw[Fin.addCases_right,Fin.addCases_right]
   split
   next hj=>
    rw[show(c:ℚ)+β=α+(β-(α-c)) by ring]
    exact hf.column hμ _ hj.1
   exact aMy.zero _ _
 refine(aNQ _ R D h).mono ?_
 unfold R D
 rw[aOo,Fin.sum_univ_add]
 simp only[Fin.addCases_left,Fin.addCases_right,aNO]
 linarith only[mul_le_mul_of_nonneg_left hc hμ]
theorem f8n (hz:aMy v z 0) (hμ:0<μ) (hf:f≠0)
  (hL:1≤lift v μ z f):
  aMy v (aNd f f)
   (f.natDegree*score v 0 f+f.natDegree*score v 0 f+μ*(2*(lift v μ z f-1))):=by
 have h₁:=ak9 hz hμ hf
 have h₂:=h₁.aNP hμ
 rw[max_eq_right (sub_nonneg.mpr hL)] at h₂
 rw[aNd,←aNl f (aM8 f f) z,aM7,ite_eq_left rfl,taylor_derivative]
 refine f8p h₁ h₂ hμ.le 1 ?_
 have hn:1≤f.natDegree:=by exact_mod_cast hL.trans h₁.high
 have hc:=aOx (lift v μ z f) (Nat.add_le_add hn hn)
 have he:aOu 0 f.natDegree=0:=by
  simpa[aOu] using (aOv (m:=0) (Nat.zero_le f.natDegree)).symm
 have hOne:aOu 1 f.natDegree=1:=by
  have h:=(aOv hn).symm
  norm_num[aOu,sum_range_succ,aOe] at h
  exact h
 norm_num only[hOne,Nat.cast_one,sub_self,he,show(1:ℚ)+(lift v μ z f-1)=lift v μ z f by ring]
 norm_num[aOu,sum_range_succ,aOe,max_eq_right h₁.low,
  max_eq_right (sub_nonneg.mpr hL)] at hc ⊢
 linarith only[hc]
theorem f8o (hz:aMy v z 0) (hμ:0<μ) (hf:f≠0):
  aMy v (aNd f f) (f.natDegree*score v 0 f+f.natDegree*score v 0 f):=by
 have h₁:=ak9 hz hμ hf
 rw[aNd,←aNl f (aM8 f f) z,aM7,ite_eq_left rfl,taylor_derivative]
 refine(aOn h₁ (h₁.aNP hμ) hμ.le).mono ?_
 exact le_add_of_nonneg_right (mul_nonneg hμ.le (mul_nonneg h₁.low (le_max_left ..)))
-- The upper bound on what the diagonal can subtract is superadditive.
def f8r (q x:ℚ):=min (x^2) (q^2+(x-q)^2)
theorem f8s {q x y:ℚ} (_hq:0≤q) (hx:0≤x) (hy:0≤y):
  f8r q x+f8r q y≤f8r q (x+y):=by
 unfold f8r
 apply le_min
 · exact(add_le_add (min_le_left ..) (min_le_left ..)).trans
    (by nlinarith only[mul_nonneg hx hy])
 rcases le_total q x with h|h
 · exact(add_le_add (min_le_right ..) (min_le_left ..)).trans
    (by nlinarith only[mul_nonneg (sub_nonneg.mpr h) hy])
 rcases le_total q y with h'|h'
 · exact(add_le_add (min_le_left ..) (min_le_right ..)).trans
    (by nlinarith only[mul_nonneg hx (sub_nonneg.mpr h')])
 exact(add_le_add (min_le_left ..) (min_le_left ..)).trans
  (by nlinarith only[mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])
theorem f8t {ι:Type} (I:Finset ι) (w:ι→ℚ) (q:ℚ) (hq:0≤q)
  (hw:∀i∈I,0≤w i):
  ∑i∈I,f8r q (w i)≤f8r q (∑i∈I,w i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp[f8r,sq_nonneg]
 | @insert i I hi ih=>
  have ht:∀j∈I,0≤w j:=fun j hj=>hw _ (mem_insert_of_mem hj)
  rw[sum_insert hi,sum_insert hi]
  exact(add_le_add le_rfl (ih ht)).trans
   (f8s hq (hw _ (mem_insert_self ..)) (sum_nonneg ht))
end aaa.Gauge
end
end Facet
section FacetPrice
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {f g h:Polynomial Φ} {a b c j k l m n:ℕ} {z:Φ}
variable {v:abn Φ} {q₀ q₁ μ α β τ:ℚ}
-- Keep the ordinary product of pairwise resultants, but strengthen its diagonal.
theorem f8m (hz:aMy v z 0) (hμ:0<μ) (hf:f≠0)
  (hc:0<lift v μ z f→m≤a):
  aMy v (aNd f f^(m*m))
   (((m*m:ℕ):ℚ)*agx v μ z f f+μ*((m:ℚ)*(m*lift v μ z f)-f8r a (m*lift v μ z f))):=by
 let x:=(m:ℚ)*lift v μ z f
 have ha:(0:ℚ)≤a:=Nat.cast_nonneg _
 have hl:=aN5 hz hμ hf
 have hn:=Nat.cast_nonneg (α:=ℚ) m
 rcases le_total x (a:ℚ) with h|h
 · have hc':f8r a x=x^2:=min_eq_left (by nlinarith only[mul_nonneg ha (sub_nonneg.mpr h)])
   refine((f8o hz hμ hf).pow (m*m)).mono ?_
   rw[show f8r a (m*lift v μ z f)=_ from hc',agx,ite_eq_left rfl]
   unfold x
   push_cast
   exact le_of_eq (by ring)
 rcases hl.eq_or_lt with h₀|h₀
 · refine((aOd hz hμ hf hf).pow (m*m)).mono ?_
   rw[←h₀,mul_zero,mul_zero,f8r]
   simp
 have hm:(m:ℚ)≤a:=by exact_mod_cast hc h₀
 have hc':f8r a x=(a:ℚ)^2+(x-a)^2:=
  min_eq_right (by nlinarith only[mul_nonneg ha (sub_nonneg.mpr h)])
 rcases le_total ((a:ℚ)+m) x with hx|hx
 · refine((aOd hz hμ hf hf).pow (m*m)).mono (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr ?_)))
   rw[show f8r a (m*lift v μ z f)=_ from hc']
   change (m:ℚ)*x≤_
   nlinarith only[mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
    mul_nonneg ha (sub_nonneg.mpr hm)]
 by_cases he:m=0
 · subst m
   refine((aOd hz hμ hf hf).pow (0*0)).mono ?_
   simp[f8r]
 have hL:1≤lift v μ z f:=by
  apply le_of_mul_le_mul_left _ (show(0:ℚ)<m by positivity)
  rw[mul_one]
  exact hm.trans h
 refine((f8n hz hμ hf hL).pow (m*m)).mono ?_
 rw[show f8r a (m*lift v μ z f)=_ from hc',agx,ite_eq_left rfl]
 have hd:=mul_nonneg hμ.le (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx))
 unfold x at hd ⊢
 push_cast
 linarith only[hd]
theorem f8l (ht:free v μ z h a) (hz:aMy v z 0) (hμ:0<μ) (hh:h≠0)
  (hl:h.natDegree≤l):
  aMy v (collision h l)
   (2*l*score v 0 h+μ*(2*a*(lift v μ z h-a))):=by
 let wgt:=fun f=>(agW h f:ℚ)*lift v μ z f
 let adjFee:=fun f=>μ*(agW h f*wgt f-f8r a (wgt f))
 have hp:aMy v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g+
    (if g=f then adjFee f else 0))):=by
  unfold cluster
  refine aMy.prod fun f hf=>aMy.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    exact f8m hz hμ (good hh hf).1.ne_zero (ht f hf)
  rw[ite_eq_right he,add_zero]
  exact(aOd hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
 have hdiag (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then adjFee f else 0)=adjFee f:=by rw[sum_ite_eq',ite_eq_left hf]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hdiag,aOF _ _ _ hh] at hp
 refine(((aMy.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hx:(∑f∈parts h,wgt f)=lift v μ z h:=(lift_sum v μ z hh).symm
 have hd:=f8t (parts h) wgt a (Nat.cast_nonneg _)
  (fun f hf=>mul_nonneg (Nat.cast_nonneg _) (aN5 hz hμ (good hh hf).1.ne_zero))
 rw[hx] at hd
 have h₁:=mul_le_mul_of_nonneg_left (hd.trans (min_le_right ..)) hμ.le
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aOE v hh)
 unfold adjFee wgt
 unfold wgt at h₁
 rw[←mul_sum,sum_sub_distrib]
 push_cast
 linarith only[h₁,h₂]
theorem f8q (ht:free v μ z h a) (hz:aMy v z 0) (hμ:0<μ) (hh:h≠0)
  (hl:h.natDegree≤l) (hu:0≤score v 0 h) (ha:(a:ℚ)≤τ) (hl':τ≤l)
  (hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*(2*a)*(τ-a)):=by
 refine(f8l ht hz hμ hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[aNY hμ,aaK,add_sub_cancel];exact hs
 have h₁:=mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) a)
 have h₂:=mul_le_mul_of_nonneg_right (ha.trans hl') hu
 linarith only[h₁,h₂]
end aaa.Gauge
end
end FacetPrice
end
section
section DiscretePulse
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
private theorem f8G(f g:Polynomial Φ)(z:Φ):
  aNd f g=resultant (taylor z f) (taylor z (if f=g then derivative g else g))
   f.natDegree g.natDegree:=
 (aNl f (aM8 f g) z).symm
theorem f8E(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/46)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (aOC z hf)
 have he':=aNY hμ v z f
 rw[aaK,←he] at he'
 have hv:=(ak9 hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=f8D hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
def f8J(x:ℚ):ℚ:=if x≤1 then x else 0
theorem f8K(hx:0≤α):
  0≤f8J α∧f8J α≤α∧f8J α≤1:=by
 unfold f8J
 split<;>exact⟨by linarith,by linarith,by linarith⟩
theorem f8A(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/46)
  (hf:f≠0):
  aMy v (aNd f f)
   (agx v μ z f f+μ*(f8J (lift v μ z f)*f8J (lift v μ z f)) +
    μ*(lift v μ z f-2*(f8J (lift v μ z f))^2 -
     (lift v μ z f-f8J (lift v μ z f))^2/40)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(f8o hz hμ hf).mono ?_
   rw[f8J,ite_eq_left h,agx,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[f8J,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 40 with ht|ht
 · have hl:=f8E hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=f8C hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.aNP (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[f8G f f z,ite_eq_left rfl,taylor_derivative]
   refine(aOn hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[agx,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl]
 refine(aOd hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem f8B(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/46)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  aMy v (aNd f g)
   (agx v μ z f g+μ*(f8J (lift v μ z f)*f8J (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=f8C hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=f8C hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[f8G f g z,ite_eq_right (Ne.symm hne)]
     refine(aOn hp hq zero_le_one).mono ?_
     rw[agx,ite_eq_right hne,f8J,ite_eq_left hx,f8J,ite_eq_left hy]
     have hn:=mul_nonneg (aN5 hz hμ hf) (aN5 hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[f8J,ite_eq_right hy,mul_zero,add_zero] using aOd hz hμ hf hg
 simpa only[f8J,ite_eq_right hx,zero_mul,mul_zero,add_zero] using aOd hz hμ hf hg
end aaa.Gauge
end
end DiscretePulse
section DiscreteLoss
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
theorem f8L{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/39:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/40):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/40 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/39
 nlinarith only[hs,sq_nonneg (40*(U-q)+V)]
theorem f8z(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/46)(hh:h≠0)(hl:h.natDegree≤l):
  aMy v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/39)):=by
 let liftSum:=fun f=>(agW h f:ℚ)*lift v μ z f
 let S:=fun f=>(agW h f:ℚ)*f8J (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/40
 let D:=fun f=>(agW h f:ℚ)*liftSum f-T f
 have hp:aMy v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine aMy.prod fun f hf=>aMy.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((f8A hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((f8B hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,aOF _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(agW h f:ℚ)*(agW h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(agW h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((aMy.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/39:=by
  rw[lift_sum v μ z hh]
  apply f8L (parts h) liftSum S a
  intro f hf
  have hx:=aN5 hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=f8K hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,f8J,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(agW h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (agW h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aOE v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def aaD(τ k:ℚ):=(38*τ+40*k)/39
theorem f8y(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/46)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*aaD τ a*(τ-a)):=by
 refine(f8z ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[aNY hμ,aaK,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤76*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 76*τ+2*a≤78*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold aaD
 linarith only[h₁,h₂,h₃]
end aaa.Gauge
end
end DiscreteLoss
section FacetToll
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
def aa7(μ τ k:ℚ):=
 if μ≤1/46 then aaD τ k else 2*k
theorem aa8(μ:ℚ)(ht:0<τ)(ha:0<α):
  0<aa7 μ τ α:=by
 unfold aa7 aaD
 split<;>positivity
theorem f8I(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*aa7 μ τ a*(τ-a)):=by
 unfold aa7
 split
 next hc=>exact f8y ht hz hμ hc hh hl hu ha hl' hs
 exact f8q ht hz hμ hh hl hu ha hl' hs
/-- The local retention ratio dominates the difference of the two squared multiplicities. -/
theorem f8M(hμ:0<μ)(hk:0<α)(ha:α≤β)(hb:β≤τ):
  (τ*τ-β*β)*(μ*aa7 μ τ α*(τ-α)) ≤
   μ*aa7 μ τ β*(τ-β)*(τ*τ):=by
 have hτ:=hk.trans_le (ha.trans hb)
 have hw:(τ+β)*aa7 μ τ α≤aa7 μ τ β*(τ+α):=by
  unfold aa7 aaD
  split<;>nlinarith only[mul_le_mul_of_nonneg_left ha hτ.le]
 have h:=mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha.trans hb))
 have h':(τ+α)*(τ-α)≤τ*τ:=by nlinarith only[sq_nonneg α]
 have hc:=mul_le_mul_of_nonneg_left h' (aa8 μ hτ (hk.trans_le ha)).le
 rw[mul_assoc (aa7 μ τ β)] at h
 have hh:=mul_le_mul_of_nonneg_left (h.trans hc) (sub_nonneg.mpr hb)
 linarith only[mul_le_mul_of_nonneg_left hh hμ.le]
theorem Local.ae3(hv:Local v φ.toRingHom u)(hd:aNF v δ)(hc:δ z=0)
  (hz:aMy v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:agQ E δ h a)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:afy φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (agu δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→agu δ h l ⌈τ⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*aa7 μ τ a*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (aa8 μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₃:=hv.aOt hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(f8I ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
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
  exact hg.not_ge (hv.aOa hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb'))
 have hm':=(f8F (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ≤(⌈τ⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(agW h f:ℚ)≤τ
 · rw[min_eq_right (ht''.trans hcast)] at hm'
   have hr:=(f8I hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=f8M hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤agW h f) ht''
   have hz₂:(τ*τ-(agW h f:ℚ)*agW h f)/(τ*τ)≤x/(μ*aa7 μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=le_of_not_ge ht''
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
  ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))
end aaa.Gauge
end
end FacetToll
section FacetDeck
noncomputable section
namespace aaa.aaf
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
def aa6(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*aa7 μ τ k*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)
variable{d₀:Derivation ℤ E E}
theorem aeT.ae3[CharP Φ 2130706433]
  (hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:aeO φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈aab.afq φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hguard:agQ E δ h k)
  (hslant:∀z∈I₀,afy φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤aa6 l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=aOZ hb.aCF.standard hp
 have hlen:=(aab.ag5.mp hp).1
 let I:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=filter_subset ..
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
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
 have h₃:∀z∈I,1≤x z/(μ*aa7 μ τ k*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ,hne⟩:=mem_filter.mp hI
  have hv:=hb.points z hZ
  have hh₀:=hb.aCF.orders z hZ
  rw[afF,aeval_eq_eval] at hh₀
  exact hv.ae3 (hv.aOz hf hd (aO6 (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.afq hh hp) hlen hne
   hguard hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=aa8 μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,aa6,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end aaa.aaf
end
end FacetDeck
end
section
section JetPulse
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
private theorem kt1(f g:Polynomial Φ)(z:Φ):
  aNd f g=resultant (taylor z f) (taylor z (if f=g then derivative g else g))
   f.natDegree g.natDegree:=
 (aNl f (aM8 f g) z).symm
theorem ktQ(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/22)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (aOC z hf)
 have he':=aNY hμ v z f
 rw[aaK,←he] at he'
 have hv:=(ak9 hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=f8D hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
theorem ktN(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/22)
  (hf:f≠0):
  aMy v (aNd f f)
   (agx v μ z f f+μ*(f8J (lift v μ z f)*f8J (lift v μ z f)) +
    μ*(lift v μ z f-2*(f8J (lift v μ z f))^2 -
     (lift v μ z f-f8J (lift v μ z f))^2/22)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(f8o hz hμ hf).mono ?_
   rw[f8J,ite_eq_left h,agx,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[f8J,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 22 with ht|ht
 · have hl:=ktQ hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=f8C hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.aNP (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[kt1 f f z,ite_eq_left rfl,taylor_derivative]
   refine(aOn hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[agx,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl,ht]
 refine(aOd hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem ktP(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/22)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  aMy v (aNd f g)
   (agx v μ z f g+μ*(f8J (lift v μ z f)*f8J (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=f8C hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=f8C hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[kt1 f g z,ite_eq_right (Ne.symm hne)]
     refine(aOn hp hq zero_le_one).mono ?_
     rw[agx,ite_eq_right hne,f8J,ite_eq_left hx,f8J,ite_eq_left hy]
     have hn:=mul_nonneg (aN5 hz hμ hf) (aN5 hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[f8J,ite_eq_right hy,mul_zero,add_zero] using aOd hz hμ hf hg
 simpa only[f8J,ite_eq_right hx,zero_mul,mul_zero,add_zero] using aOd hz hμ hf hg
end aaa.Gauge
end
end JetPulse
section JetLoss
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
theorem ktO{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/22))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/21:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/22)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/22):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/22 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/21
 nlinarith only[hs,sq_nonneg (22*(U-q)+V)]
theorem ktM(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/22)(hh:h≠0)(hl:h.natDegree≤l):
  aMy v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/21)):=by
 let liftSum:=fun f=>(agW h f:ℚ)*lift v μ z f
 let S:=fun f=>(agW h f:ℚ)*f8J (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/22
 let D:=fun f=>(agW h f:ℚ)*liftSum f-T f
 have hp:aMy v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine aMy.prod fun f hf=>aMy.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((ktN hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((ktP hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,aOF _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(agW h f:ℚ)*(agW h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(agW h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((aMy.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/21:=by
  rw[lift_sum v μ z hh]
  apply ktO (parts h) liftSum S a
  intro f hf
  have hx:=aN5 hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=f8K hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,f8J,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(agW h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (agW h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aOE v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def ktK(τ k:ℚ):=(20*τ+22*k)/21
theorem ktJ(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/22)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*ktK τ a*(τ-a)):=by
 refine(ktM ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[aNY hμ,aaK,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤40*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 40*τ+2*a≤42*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold ktK
 linarith only[h₁,h₂,h₃]
end aaa.Gauge
end
end JetLoss
section RadPulse
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
theorem ktY(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/30)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (aOC z hf)
 have he':=aNY hμ v z f
 rw[aaK,←he] at he'
 have hv:=(ak9 hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=f8D hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
theorem ktV(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/30)
  (hf:f≠0):
  aMy v (aNd f f)
   (agx v μ z f f+μ*(f8J (lift v μ z f)*f8J (lift v μ z f)) +
    μ*(lift v μ z f-2*(f8J (lift v μ z f))^2 -
     (lift v μ z f-f8J (lift v μ z f))^2/30)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(f8o hz hμ hf).mono ?_
   rw[f8J,ite_eq_left h,agx,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[f8J,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 30 with ht|ht
 · have hl:=ktY hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=f8C hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.aNP (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[kt1 f f z,ite_eq_left rfl,taylor_derivative]
   refine(aOn hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[agx,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl,ht]
 refine(aOd hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem ktX(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/30)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  aMy v (aNd f g)
   (agx v μ z f g+μ*(f8J (lift v μ z f)*f8J (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=f8C hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=f8C hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[kt1 f g z,ite_eq_right (Ne.symm hne)]
     refine(aOn hp hq zero_le_one).mono ?_
     rw[agx,ite_eq_right hne,f8J,ite_eq_left hx,f8J,ite_eq_left hy]
     have hn:=mul_nonneg (aN5 hz hμ hf) (aN5 hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[f8J,ite_eq_right hy,mul_zero,add_zero] using aOd hz hμ hf hg
 simpa only[f8J,ite_eq_right hx,zero_mul,mul_zero,add_zero] using aOd hz hμ hf hg
end aaa.Gauge
end
end RadPulse
section RadLoss
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
theorem ktW{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/30))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/29:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/30)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/30):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/30 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/29
 nlinarith only[hs,sq_nonneg (30*(U-q)+V)]
theorem ktU(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/30)(hh:h≠0)(hl:h.natDegree≤l):
  aMy v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/29)):=by
 let liftSum:=fun f=>(agW h f:ℚ)*lift v μ z f
 let S:=fun f=>(agW h f:ℚ)*f8J (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/30
 let D:=fun f=>(agW h f:ℚ)*liftSum f-T f
 have hp:aMy v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine aMy.prod fun f hf=>aMy.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((ktV hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((ktX hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,aOF _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(agW h f:ℚ)*(agW h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(agW h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((aMy.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/29:=by
  rw[lift_sum v μ z hh]
  apply ktW (parts h) liftSum S a
  intro f hf
  have hx:=aN5 hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=f8K hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,f8J,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(agW h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (agW h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aOE v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def ktS(τ k:ℚ):=(28*τ+30*k)/29
theorem ktR(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/30)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*ktS τ a*(τ-a)):=by
 refine(ktU ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[aNY hμ,aaK,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤56*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 56*τ+2*a≤58*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold ktS
 linarith only[h₁,h₂,h₃]
end aaa.Gauge
end
end RadLoss
section SinglePulse
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
theorem kua(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/40)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (aOC z hf)
 have he':=aNY hμ v z f
 rw[aaK,←he] at he'
 have hv:=(ak9 hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=f8D hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
theorem kt7(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/40)
  (hf:f≠0):
  aMy v (aNd f f)
   (agx v μ z f f+μ*(f8J (lift v μ z f)*f8J (lift v μ z f)) +
    μ*(lift v μ z f-2*(f8J (lift v μ z f))^2 -
     (lift v μ z f-f8J (lift v μ z f))^2/40)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(f8o hz hμ hf).mono ?_
   rw[f8J,ite_eq_left h,agx,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[f8J,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 40 with ht|ht
 · have hl:=kua hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=f8C hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.aNP (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[kt1 f f z,ite_eq_left rfl,taylor_derivative]
   refine(aOn hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[agx,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl,ht]
 refine(aOd hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem kt9(hz:aMy v z 0)(hμ:0<μ)(hc:μ≤1/40)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  aMy v (aNd f g)
   (agx v μ z f g+μ*(f8J (lift v μ z f)*f8J (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=f8C hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=f8C hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[kt1 f g z,ite_eq_right (Ne.symm hne)]
     refine(aOn hp hq zero_le_one).mono ?_
     rw[agx,ite_eq_right hne,f8J,ite_eq_left hx,f8J,ite_eq_left hy]
     have hn:=mul_nonneg (aN5 hz hμ hf) (aN5 hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[f8J,ite_eq_right hy,mul_zero,add_zero] using aOd hz hμ hf hg
 simpa only[f8J,ite_eq_right hx,zero_mul,mul_zero,add_zero] using aOd hz hμ hf hg
end aaa.Gauge
end
end SinglePulse
section SingleLoss
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:abn Φ}{μ τ α β η:ℚ}
theorem kt8{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/39:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/40):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/40 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/39
 nlinarith only[hs,sq_nonneg (40*(U-q)+V)]
theorem kt6(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/40)(hh:h≠0)(hl:h.natDegree≤l):
  aMy v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/39)):=by
 let liftSum:=fun f=>(agW h f:ℚ)*lift v μ z f
 let S:=fun f=>(agW h f:ℚ)*f8J (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/40
 let D:=fun f=>(agW h f:ℚ)*liftSum f-T f
 have hp:aMy v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine aMy.prod fun f hf=>aMy.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((kt7 hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((kt9 hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,aOF _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(agW h f:ℚ)*(agW h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(agW h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((aMy.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/39:=by
  rw[lift_sum v μ z hh]
  apply kt8 (parts h) liftSum S a
  intro f hf
  have hx:=aN5 hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=f8K hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,f8J,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(agW h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (agW h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aOE v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def kt4(τ k:ℚ):=(38*τ+40*k)/39
theorem kt3(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/40)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*kt4 τ a*(τ-a)):=by
 refine(kt6 ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[aNY hμ,aaK,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤76*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 76*τ+2*a≤78*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold kt4
 linarith only[h₁,h₂,h₃]
end aaa.Gauge
end
end SingleLoss
section FacetToll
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
def bnX(μ τ k:ℚ):=
 if μ≤1/40 then aaD τ k else if μ≤1/30 then ktS τ k else if μ≤1/22 then ktK τ k else 2*k
theorem bnY(μ:ℚ)(ht:0<τ)(ha:0<α):
  0<bnX μ τ α:=by
 unfold bnX aaD ktK ktS
 split_ifs<;>positivity
theorem ktZ(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*bnX μ τ a*(τ-a)):=by
 unfold bnX
 split
 next hc=>exact kt3 ht hz hμ hc hh hl hu ha hl' hs
 split
 next hr=>exact ktR ht hz hμ hr hh hl hu ha hl' hs
 split
 next hj=>exact ktJ ht hz hμ hj hh hl hu ha hl' hs
 exact f8q ht hz hμ hh hl hu ha hl' hs
/-- The local retention ratio dominates the difference of the two squared multiplicities. -/
theorem kt2(hμ:0<μ)(hk:0<α)(ha:α≤β)(hb:β≤τ):
  (τ*τ-β*β)*(μ*bnX μ τ α*(τ-α)) ≤
   μ*bnX μ τ β*(τ-β)*(τ*τ):=by
 have hτ:=hk.trans_le (ha.trans hb)
 have hw:(τ+β)*bnX μ τ α≤bnX μ τ β*(τ+α):=by
  unfold bnX aaD ktK ktS
  split_ifs<;>nlinarith only[mul_le_mul_of_nonneg_left ha hτ.le]
 have h:=mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha.trans hb))
 have h':(τ+α)*(τ-α)≤τ*τ:=by nlinarith only[sq_nonneg α]
 have hc:=mul_le_mul_of_nonneg_left h' (bnY μ hτ (hk.trans_le ha)).le
 rw[mul_assoc (bnX μ τ β)] at h
 have hh:=mul_le_mul_of_nonneg_left (h.trans hc) (sub_nonneg.mpr hb)
 linarith only[mul_le_mul_of_nonneg_left hh hμ.le]
end aaa.Gauge
end
end FacetToll
section FacetDeck
noncomputable section
namespace aaa.aaf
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
def bnW(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*bnX μ τ k*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)
variable{d₀:Derivation ℤ E E}
end aaa.aaf
end
end FacetDeck
end
section
section FacetToll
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
theorem Local.fQo(hv:Local v φ.toRingHom u)(hd:aNF v δ)(hc:δ z=0)
  (hz:aMy v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:∀f∈parts h,ab0 δ f=0→a<agW h f→f.eval z≠0→lift v μ z f≤0)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:afy φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (agu δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→agu δ h l ⌈τ⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*bnX μ τ a*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (bnY μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₃:=hv.aOt hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(ktZ ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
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
 have hm':=(f8F (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ≤(⌈τ⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(agW h f:ℚ)≤τ
 · rw[min_eq_right (ht''.trans hcast)] at hm'
   have hr:=(ktZ hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=kt2 hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤agW h f) ht''
   have hz₂:(τ*τ-(agW h f:ℚ)*agW h f)/(τ*τ)≤x/(μ*bnX μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=le_of_not_ge ht''
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
  ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))
end aaa.Gauge
end
end FacetToll
section FacetDeck
noncomputable section
namespace aaa.aaf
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
theorem aeT.fQo[CharP Φ 2130706433]
  (hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:aeO φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈aab.afq φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  {Q₀:Polynomial E}(hq:Q₀≠0)
  (hguard:∀z∈I₀,Q₀.eval (ζ z)≠0→ ∀f∈parts h,ab0 δ f=0 →
   k<agW h f→f.eval (algebraMap E Φ (ζ z))≠0 →
   lift (v₀ z) μ (algebraMap E Φ (ζ z)) f≤0)
  (hslant:∀z∈I₀,afy φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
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
  exact hv.fQo (hv.aOz hf hd (aO6 (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.afq hh hp) hlen hne
   (hguard z hZ hgood) hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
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
end FacetDeck
end
