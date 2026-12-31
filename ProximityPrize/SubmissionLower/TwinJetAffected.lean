import ProximityPrize.SubmissionLower.JetSelect
import ProximityPrize.SubmissionLower.TwinJetGuard
import ProximityPrize.SubmissionLower.EntrySelect
import ProximityPrize.SubmissionLower.TwinJetAffine
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3200000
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def Affected(E:Type)[Field E][Algebra E Φ](δ:Derivation ℤ Φ Φ)
  (h:Polynomial Φ)(k:ℕ)(v:Scale Φ)(μ:ℚ)(z:Φ):Prop:=
 ∃f∈parts h,coeffDer δ f=0∧k<copies h f ∧
  (¬ ∀i,IsAlgebraic E (f.coeff i))∧0<lift v μ z f

theorem Local.eval_zero_of_gain(hv:Local v φ.toRingHom u)
  {P:Polynomial (MvPolynomial Coord E)}{s:E}(hμ:0<μ)
  (hf:f∣P.map φ.toRingHom)
  (hpos:0<lift v μ (algebraMap E Φ s) f):
  (P.map (MvPolynomial.eval u)).eval s=0:=by
 let Q:=P.eval (MvPolynomial.C s)
 have hr:(P.map (MvPolynomial.eval u)).eval s=MvPolynomial.eval u Q:=by
  simpa only[MvPolynomial.eval_C] using Polynomial.eval_map_apply
   (p:=P) (MvPolynomial.eval u) (MvPolynomial.C s)
 rw[hr]
 by_contra hn
 have hQ:φ.toRingHom Q≠0:=by
  intro hzero
  have hq:Q∈thick u 1:=hv.marked.incident (RingHom.mem_ker.mpr hzero)
  rw[thick_one,aeval_eq_eval] at hq
  exact hn hq
 let t:=algebraMap E Φ s
 have ht:φ.toRingHom (MvPolynomial.C s)=t:=φ.commutes s
 have hz:(P.map φ.toRingHom).eval t=φ.toRingHom Q:=by
  simpa only[ht] using Polynomial.eval_map_apply (p:=P) φ.toRingHom (MvPolynomial.C s)
 have hP:P.map φ.toRingHom≠0:=by
  intro h
  exact hQ (hz.symm.trans (by rw[h,Polynomial.eval_zero]))
 have hlow:0≤ score v 0 (P.map φ.toRingHom):=by
  refine le_score hP fun i=> ?_
  rw[Polynomial.coeff_map,zero_mul,sub_zero]
  exact hv.positive _
 have hhigh:score v μ (Polynomial.taylor t (P.map φ.toRingHom))≤0:=by
  have hi:(Polynomial.taylor t (P.map φ.toRingHom)).coeff 0≠0:=by
   rw[Polynomial.taylor_coeff_zero,hz]
   exact hQ
  have hcost:=v.le_cost μ hi
  rwa[Polynomial.taylor_coeff_zero,hz,hv.unit hQ hn,Nat.cast_zero,mul_zero,add_zero] at hcost
 have hp:0<gain v μ t f:=by
  rw[←gain_eq hμ]
  exact mul_pos hμ hpos
 obtain⟨g,hg⟩:=hf
 have hsum:gain v μ t (P.map φ.toRingHom)≤0:=sub_nonpos.mpr (hhigh.trans hlow)
 rw[hg] at hP hsum
 rw[gain_mul v μ t (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at hsum
 exact hsum.not_gt (add_pos_of_pos_of_nonneg hp
  (gain_nonneg (show Holds v t 0 by rw[←ht];exact hv.positive _) hμ.le (right_ne_zero_of_mul hP)))

theorem Local.clean_combined(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:¬ Affected E δ h a v μ z)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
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
  exact hp.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (by
   by_contra nh
   exact hm ⟨f,hf,hd₀,hb,nh,hp⟩))
 have hb':(copies h f:ℚ)≤τ:=by
  by_contra! hbig
  have hm':=(moving_gain_capped (a:=A) hd hz hc hμ hu hh hf hl hp hd' hn₂).trans hyx
  rw[Nat.cast_min] at hm'
  exact hy' ((mul_le_mul (le_min hA hbig.le) hbig.le ht.le
   (ht.le.trans (le_min hA hbig.le))).trans hm')
 rw[quota,ite_eq_left hd',Nat.cast_min,min_eq_right (hb'.trans hA)]
 have hq:=mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℚ) a)
 linarith only[mul_le_mul_of_nonneg_right hq hpos]

theorem Local.clean_auctionFacet(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:¬ Affected E δ h a v μ z)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*auctionWidth μ τ a*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (auctionWidth_pos μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₃:=hv.sloped hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(auctionRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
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
  exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (by
   by_contra nh
   exact hm ⟨f,hf,hd₀,hb',nh,hg⟩))
 have hm':=(moving_gain_capped (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ≤(⌈τ⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(copies h f:ℚ)≤τ
 · rw[min_eq_right (ht''.trans hcast)] at hm'
   have hr:=(auctionRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=auction_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤copies h f) ht''
   have hz₂:(τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ)≤x/(μ*auctionWidth μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=le_of_not_ge ht''
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
  ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))

end Aster71.Gauge
end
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
variable{d₀:Derivation ℤ E E}
theorem Setting.clean_combined[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₁.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let I:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=(show I⊆I₁ from filter_subset ..).trans hsub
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
 have h₃:∀z∈I,1≤x z/(μ*τ*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ₁,hne⟩:=mem_filter.mp hI
  have hZ:=hsub hZ₁
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.clean_combined (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   (hguard z hZ₁) hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 rw[←hsplit,Nat.cast_add,shared,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)

theorem Setting.clean_auctionFacet[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₁.card:ℚ)≤auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let I:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=(show I⊆I₁ from filter_subset ..).trans hsub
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
  obtain⟨hZ₁,hne⟩:=mem_filter.mp hI
  have hZ:=hsub hZ₁
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.clean_auctionFacet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   (hguard z hZ₁) hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=auctionWidth_pos μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,auctionCost,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)


theorem Setting.mid_clean_auctionFacet[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ (1003/1000*A₀) C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  1000/1003*(I₁.card:ℚ)≤auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hb':=hb.clean_auctionFacet hf hd hi hz ha hs ht hh hp hl hμ hk₀ hk hτ hsub hguard hslant
 calc
  _≤_:=mul_le_mul_of_nonneg_left hb' (by norm_num:(0:ℚ)≤1000/1003)
  _=auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t)-3/1003*l:=by
   unfold auctionCost ticket
   ring
  _≤_:=sub_le_self _ (by positivity)

theorem Setting.mid_clean_combined[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ (1003/1000*A₀) C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  1000/1003*(I₁.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hb':=hb.clean_combined hf hd hi hz ha hs ht hh hp hl hμ hk hτ hsub hguard hslant
 calc
  _≤_:=mul_le_mul_of_nonneg_left hb' (by norm_num:(0:ℚ)≤1000/1003)
  _=shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t)-3/1003*l:=by
   unfold shared ticket
   ring
  _≤_:=sub_le_self _ (by positivity)
end Aster71.Deck
end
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
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
private theorem quota_count_mid{a b c d:ℕ}
  (hx:47000000000≤d)
  (hs:1000/1003*(a:ℚ)≤1000000*(((d-47000000000:ℕ):ℚ)+18))
  (ht:1000000*((d:ℚ)+18)<1000/1003*(b:ℚ))
  (hc:c+a=b):47000000000000000<c:=by
 rw[Nat.cast_sub hx] at hs
 subst b
 rw[Nat.cast_add] at ht
 have hh:(47000000000000000:ℚ)<c:=by
  push_cast at hs
  linarith only[hs,ht]
 exact_mod_cast hh

private theorem quota_floor(a:ℕ):47000000000≤floorCash a:=by
 unfold floorCash
 split<;>decide

def BadLedger(φ:MvPolynomial Coord E →ₐ[E] Φ)(d₀:Derivation ℤ E E)
  (H:MvPolynomial Coord E)(J:K→ Coord→E)(I₀:Finset K)(ζ:K→E)
  (h:Polynomial Φ)(k:ℕ):Prop:=
 ∃(δ:Derivation ℤ Φ Φ) (μ:ℚ) (v:K→ Scale Φ) (B:Finset K),
  Follows φ H d₀ δ∧0<μ∧47000000000000000<B.card∧B⊆clearSet H J I₀ ∧
  ∀z∈B,Local (v z) φ.toRingHom (J z)∧Affected E δ h k (v z) μ (algebraMap E Φ (ζ z))

theorem affectedSelect(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hpay:shared l k μ τ (price b u₁ a w) (price b u₁ (b-1) (u₁-2)) ≤
   1000000*((QuotaAffine.payment (Affine.lane χ) b u₁:ℚ)+18))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  BadLedger φ g.d H J I₀ (fun z=>lifted E (ρ z)) h k:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_regular hh g hn hgate hp hr hφ hf
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 let bad (z:K):=Affected E δ h k (v z) μ (algebraMap E Φ (ζ z))
 let clean:=(clearSet H J I₀).filter fun z=> ¬bad z
 let badSet:=(clearSet H J I₀).filter bad
 have hsub:clean⊆clearSet H J I₀:=filter_subset ..
 have hsum:=hSet.mid_clean_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hsub (fun z hz=>(mem_filter.mp hz).2)
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 have hpart:badSet.card+clean.card=(clearSet H J I₀).card:=
  card_filter_add_card_filter_not (s:=clearSet H J I₀) bad
 refine⟨δ,μ,v,badSet,hd,hμ,?_,filter_subset ..,?_⟩
 · exact quota_count_mid ((quota_floor _).trans hx) (hsum.trans hpay) (Affine.mid_clear_price hh g hinc hx).1 hpart
 · intro z hz
   obtain⟨hz₀,hz₁⟩:=mem_filter.mp hz
   exact⟨hSet.points z hz₀,hz₁⟩

theorem affectedSelectF(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hpay:auctionCost l k μ τ (price b u₁ a w) (price b u₁ (b-1) (u₁-2)) ≤
   1000000*((QuotaAffine.payment (Affine.lane χ) b u₁:ℚ)+18))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  BadLedger φ g.d H J I₀ (fun z=>lifted E (ρ z)) h k:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_regular hh g hn hgate hp hr hφ hf
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 let bad (z:K):=Affected E δ h k (v z) μ (algebraMap E Φ (ζ z))
 let clean:=(clearSet H J I₀).filter fun z=> ¬bad z
 let badSet:=(clearSet H J I₀).filter bad
 have hsub:clean⊆clearSet H J I₀:=filter_subset ..
 have hsum:=hSet.mid_clean_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hsub (fun z hz=>(mem_filter.mp hz).2)
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 have hpart:badSet.card+clean.card=(clearSet H J I₀).card:=
  card_filter_add_card_filter_not (s:=clearSet H J I₀) bad
 refine⟨δ,μ,v,badSet,hd,hμ,?_,filter_subset ..,?_⟩
 · exact quota_count_mid ((quota_floor _).trans hx) (hsum.trans hpay) (Affine.mid_clear_price hh g hinc hx).1 hpart
 · intro z hz
   obtain⟨hz₀,hz₁⟩:=mem_filter.mp hz
   exact⟨hSet.points z hz₀,hz₁⟩


private theorem quota_lane(b u a w χ:ℕ):Affine.cost (Affine.lane χ) b u a w=price b u a w:=rfl

theorem rejectAffected(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:∃(k:ℕ)(y:ℚ),Banner.width H*n<12*(k+1)∧l/180≤k∧y<r+1 ∧
    (QuotaAffine.Offer (Affine.lane χ) b u₁ a w l e k y ∨
    QuotaAffine.OfferF (Affine.lane χ) b u₁ a w l e k y))
  (hd:d≤1091)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  ∃k:ℕ,Banner.width H*n<12*(k+1)∧l/180≤k ∧
   BadLedger φ g.d H J I₀ (fun z=>lifted E (ρ z)) h k:=by
 obtain⟨k,y,hu,hstep,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine⟨k,hu,hstep,?_⟩
   have hpay:=hcost.tollReduced hp page.bound hμ hk
   rw[quota_lane,quota_lane] at hpay
   refine affectedSelect (χ:=χ) hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hpay ?_
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine⟨k,hu,hstep,?_⟩
   have hpay:=hcost.tollReduced hp page.bound hμ hk₀ hk
   rw[quota_lane,quota_lane] at hpay
   refine affectedSelectF (χ:=χ) hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hpay ?_
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end Aster71.Swell
end
