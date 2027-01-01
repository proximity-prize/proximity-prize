import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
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
theorem jump_score(hf:f≠0){x:Φ}(hs:score v 0 f<v.val x):
  score v 0 f+1≤v.val x:=by
 obtain⟨j,_,he,_⟩:=v.first 0 hf
 rw[zero_mul,add_zero] at he
 rw[←he] at hs ⊢
 exact v.jump hs
theorem discrete_shift(hz:Holds v z 0)(hμ:0<μ)(hf:f≠0)
  (he:0≤η)(ht:η*lift v μ z f≤1):
  Prices v η (taylor z f) f.natDegree (score v 0 f) (lift v μ z f):=by
 have hp:=price_shift hz hμ hf
 refine⟨hp.low,hp.high,hp.plain,fun i hi=> ?_⟩
 rcases le_or_gt (lift v μ z f) (i:ℚ) with h|h
 · linarith only[hp.plain i hi,mul_le_mul_of_nonneg_left h he]
 have hj:=jump_score hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[hp.tilt i hi,mul_lt_mul_of_pos_left h hμ])
 linarith only[hj,ht,mul_nonneg he (Nat.cast_nonneg (α:=ℚ) i)]
theorem moving_gain_capped(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (ha:0<lift v μ z f)(he:coeffDer δ f≠0):
  Holds v (moving δ h l a) (((min a (copies h f):ℕ):ℚ)*copies h f):=by
 have step (g) (hg:g∈parts h):
   Holds v (trial δ h g l^quota δ h a g)
    (l*(copies h g*score v 0 g)+(if g=f then ((min a (copies h f):ℕ):ℚ)*copies h f else 0)):=by
  by_cases hgf:g=f
  · subst g
    rw[quota,ite_eq_left he,ite_eq_left rfl]
    refine((strong_trial hv hz hc hμ hu hh hf hl ha).pow (min a (copies h f))).mono ?_
    have h₁:((min a (copies h f):ℕ):ℚ)≤copies h f:=Nat.cast_le.mpr (min_le_right ..)
    have h₃:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
     (monic_nonpos v (good hh hf).2.1)
    have h₄:=mul_le_mul_of_nonpos_right h₁ h₃
    linarith only[h₄]
  rw[ite_eq_right hgf,add_zero]
  refine((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
  have h₁:(quota δ h a g:ℚ)≤copies h g:=by exact_mod_cast (quota_le δ h a g).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (monic_nonpos v (good hh hg).2.1)
  rw[mul_left_comm (l:ℚ)]
  exact mul_le_mul_of_nonpos_right h₁ h₂
 have hs:=Holds.prod step
 rw[sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
 refine(((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[score_sum _ hh] at h₁
 linarith only[h₁]
/-- The integral valuation upgrades any positive lift to a matching order of
the derivation resultant.  Below the unit threshold we rescale the tilt. -/
theorem paired_lift(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hf:f≠0)(ha:0<lift v μ z f):
  Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
   (2*f.natDegree*score v 0 f+lift v μ z f):=by
 rw[←resultant_shift f (show(coeffDer δ f).natDegree≤f.natDegree from turn_degree δ 1 _) z,
  shift_fixed hc]
 have aux {r:ℚ} (hp:Prices v r (taylor z f) f.natDegree (score v 0 f) (lift v μ z f))
   (hr:0≤r)(h:1≤r*lift v μ z f):
   Holds v (resultant (taylor z f) (coeffDer δ (taylor z f)) f.natDegree f.natDegree)
    (2*f.natDegree*score v 0 f+lift v μ z f):=by
  refine(resultant_price hp (hp.steady hv) hr).mono ?_
  linarith only[mul_le_mul_of_nonneg_right h ha.le]
 rcases le_total 1 (μ*lift v μ z f) with he|_
 · exact aux (price_shift hz hμ hf) hμ.le he
 have hi:=inv_mul_cancel₀ ha.ne'
 exact aux (discrete_shift hz hμ hf (inv_nonneg.mpr ha.le) hi.le) (inv_nonneg.mpr ha.le) hi.ge
theorem trial_lift(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l):
  Holds v (trial δ h f l) (l*score v 0 f+copies h f*lift v μ z f):=by
 rcases (lift_nonneg hz hμ (good hh hf).1.ne_zero).eq_or_lt with he|ha
 · rw[←he,mul_zero,add_zero]
   exact basic_trial hv hu f l
 have h₁:=paired_lift hv hz hc hμ (good hh hf).1.ne_zero ha
 rw[trial_identity hh hf hl]
 refine((((Holds.nat v _).pow _).mul (h₁.pow _)).mul (simple_price _ _ _)).mono ?_
 obtain⟨hd,hs⟩:=rest_formula v hh hf
 rw[hd,hs]
 have h₂:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
 have h₃:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (monic_nonpos v (good hh hf).2.1)
 linarith only[h₂,h₃]
theorem trial_sum(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hl:h.natDegree≤l)(a:ℕ):
  Holds v (moving δ h l a)
   (∑f∈parts h,(quota δ h a f:ℚ)*(copies h f*lift v μ z f)):=by
 have step (f) (hf:f∈parts h):
   Holds v (trial δ h f l^quota δ h a f)
    (l*(copies h f*score v 0 f)+(quota δ h a f:ℚ)*(copies h f*lift v μ z f)):=by
  refine((trial_lift hv hz hc hμ hu hh hf hl).pow (quota δ h a f)).mono ?_
  have h₁:(quota δ h a f:ℚ)≤copies h f:=by exact_mod_cast (quota_le δ h a f).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (monic_nonpos v (good hh hf).2.1)
  linarith only[mul_le_mul_of_nonpos_right h₁ h₂]
 have hs:=Holds.prod step
 rw[sum_add_distrib,←mul_sum] at hs
 refine(((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[score_sum _ hh] at h₁
 linarith only[h₁]
theorem collision_diagonal(hz:Holds v z 0)(hμ:0<μ)(hh:h≠0)(hl:h.natDegree≤l):
  Holds v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-
   ∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f))):=by
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  exact(pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
 rw[total_price _ _ _ hh] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 push_cast
 linarith only[h₂]
theorem charge_joint(hμ:0<μ)(ha:0≤α)(ht:α<τ)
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Local.combined(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:Guarded E δ h a)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ⌉₊ ≠ 0 →
   (a:ℚ)<τ→1≤x/(μ*τ*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
 have h₂:=mul_pos ht ht
 by_cases hy':τ*τ≤y
 · exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr hy')
 have h₃:=hv.sloped hz hh hu hs
 let A:= ⌈τ⌉₊
 have hA:τ≤(A:ℚ):=Nat.le_ceil _
 have hy₀:=(trial_sum hd hz hc hμ hu hh hl A hn₂).trans hyx
 have hx₀:=(collision_diagonal hz hμ hh hl hn₁).trans hxy
 have hsup:=supporting hu hμ.le (Nat.cast_nonneg _) ha hl' (β:=lift v μ z h)
  (by rw[gain_eq hμ,gain,add_sub_cancel];exact h₃)
 apply charge_joint hμ (Nat.cast_nonneg _) hlt _ hx₀ hsup
 refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₀ (sub_nonneg.mpr hlt.le)))
 rw[lift_sum _ _ _ hh,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun f hf=> ?_
 have hg:=lift_nonneg hz hμ (good hh hf).1.ne_zero
 rcases hg.eq_or_lt with hz₀|hp
 · simp[←hz₀]
 have hpos:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) (copies h f)) hp.le
 rcases le_or_gt (copies h f) a with hba|hb
 · have hb':=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba:(copies h f:ℚ)≤a) ht.le
   have hq:=mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg
    (Nat.cast_nonneg (α:=ℚ) (quota δ h A f)) hpos)
   linarith only[mul_le_mul_of_nonneg_right hb' hpos,hq]
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hp.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
 have hb':(copies h f:ℚ)≤τ:=by
  by_contra! hbig
  have hm':=(moving_gain_capped (a:=A) hd hz hc hμ hu hh hf hl hp hd' hn₂).trans hyx
  rw[Nat.cast_min] at hm'
  exact hy' ((mul_le_mul (le_min hA hbig.le) hbig.le ht.le
   (ht.le.trans (le_min hA hbig.le))).trans hm')
 rw[quota,ite_eq_left hd',Nat.cast_min,min_eq_right (hb'.trans hA)]
 have hq:=mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℚ) a)
 linarith only[mul_le_mul_of_nonneg_right hq hpos]
end Aster71.Gauge
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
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
theorem Setting.totalOrder(hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hp:Asymptotic φ B₀.S B₀.T a b S)(hm:x∈S)(hx:x≠0)
  (hs:I₁⊆I₀):
  (∑z∈I₁,(v₀ z).val x)≤A₀/720*charge B₀ l₀ b₀ u₀ a b:=by
 obtain⟨y,c,hy,hp⟩:=hp
 refine coefficient_le (c:=∑z∈I₁,(v₀ z).val y) (d:=A₀/720*charge B₀ l₀ b₀ u₀ c c) ?_
 intro n
 have hn:=mul_ne_zero hy (pow_ne_zero n hx)
 have hu:=hb.order_bound (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hs
 rw[charge_add,charge_mul] at hu
 have hv':(∑z∈I₁,((v₀ z).val y+n*(v₀ z).val x))≤ ∑z∈I₁,(v₀ z).val (y*x^n):=
  Finset.sum_le_sum fun z hz=>((Holds.self _ _).mul ((Holds.self (v₀ z) x).pow n)) hn
 rw[sum_add_distrib,←mul_sum] at hv'
 linarith only[hu,hv']
theorem Setting.sumPlus(hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hp:Asymptotic φ B₀.S B₀.T a b S)(hm:x∈S)(hx:x≠0)
  (hs:I₁⊆I₀):
  (∑z∈I₁,max 0 ((v₀ z).val x))≤A₀/720*charge B₀ l₀ b₀ u₀ a b:=by
 have ht:=hb.totalOrder hp hm hx
  ((filter_subset (fun z=>0≤(v₀ z).val x) I₁).trans hs)
 rw[sum_filter] at ht
 simpa only[max_def] using ht
def shared(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)
variable{d₀:Derivation ℤ E E}
theorem Setting.combined[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hguard:Guarded E δ h k)
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let I:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=filter_subset ..
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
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
 have h₃:∀z∈I,1≤x z/(μ*τ*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ,hne⟩:=mem_filter.mp hI
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.combined (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   hguard hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 rw[←hsplit,Nat.cast_add,shared,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end Aster71.Deck
end
end
