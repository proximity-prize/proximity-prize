import ProximityPrize.SubmissionLower.WidePay18
import ProximityPrize.SubmissionLower.WideCoupon18
import ProximityPrize.SubmissionLower.FluxClear18
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable[Fintype ι][CharP k 2130706433]
theorem archive_mixed(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) 2 r₀ 4 L₁)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Mixed H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ r₀ L₁ m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ J₀ L₀ 2 r₀ 4 L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ J₀ L₀ 2 r₀ 4 L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (J₀-4) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>m-e*μ i) H D π l a w z q₀ J₀ L₀ 2 r₀ 4 L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ J₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-2) (q₀-r₀) (J₀-4) (L₀-L₁) h
 have h₃:=exact_rank (J₀:=J₀) hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank (J₀:=J₀-4) hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-2) (q₀-r₀)
 have h₅:=Mixed.reserve hM ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.fourth hM.sloped ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-2) (q₀-r₀) (J₀-4) (L₀-L₁))
  (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-2) (q₀-r₀) (J₀-4) (L₀-L₁)) (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-2) (q₀-r₀) (J₀-4) (L₀-L₁))
  (poles a w z q₀ J₀ L₀) (poles (a-b) (w-u) (z-2) (q₀-r₀) (J₀-4) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end Aster71.Bevel.Tilt.Four.Wide18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Finset Module MvPolynomial Contact Census Banner Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F:MvPolynomial Coord E}
 {a b c e g i j l m n p q u w z r d J L h t y δ:ℕ}{H R:Form k}
def initial(b u g r y z p J a w l:ℕ):=
 let U:=a+w-y
 (l+1)*(economic a w z p J U 1 0 0 0 -
  economic (a-b) (w-u) (z-2) (p-r) (J-4) (U-(b+g)) 1 0 0 0)
theorem card_eq(a w z p J L:ℕ):
  FourthMotion.strip ⟨a,w,z,p,J⟩ slope (L+1)=tiles a w z p J L:=by
 ext x
 rw[FourthMotion.mem_strip,Tilt.tile,Clipped.tag_eq,DoubleCut.tag_eq,tag4_eq,slope_eq]
 simp only[Nat.lt_succ_iff]
theorem economic_eq(h:localOK a w z p J L=true):
  economic a w z p J L 1 0 0 0=count a w z p J L:=by
 obtain⟨hf,hj,hr⟩:=localOK_sound h
 rw[count_value hf hj,economic,rapidFull_eq hr]
 rfl
theorem angular:
  FourthMotion.roof φ l ⟨a,w,z,p,J⟩ slope (L+1)≤Angle18.roof φ l a w (J+1):=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine Angle18.tail_mem.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,hJ,_⟩:=FourthMotion.mem_strip.mp (FourthMotion.mem_box.mp hF x hx)
 refine Angle18.strip_mem.mpr ⟨ha,hw,?_⟩
 rw[Angle18.tail_eq]
 rw[tag4_eq] at hJ
 exact Nat.lt_succ_of_le hJ
theorem ordinary:
  FourthMotion.roof φ l ⟨a,w,z,p,J⟩ slope (L+1)≤roof φ l a w (w+1):=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨ha,hw,_⟩:=FourthMotion.mem_strip.mp (FourthMotion.mem_box.mp hF x hx)
 refine strip_mem.mpr ⟨ha,hw,?_⟩
 rw[tail_eq]
 change ord x≤w at hw
 rw[ord_eq] at hw
 omega
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem project_cut{P:Labels k}(φ:MvPolynomial Coord E →ₐ[E] Φ)
  (hP:P∈shelf k l a w z p J L):
  project k φ P∈FourthMotion.roof φ l ⟨a,w,z,p,J⟩ slope (L+1):=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),FourthMotion.mem_box.mpr ?_,rfl⟩
 intro x hx
 rw[Raw.base_support] at hx
 rw[card_eq]
 exact Four.member.mp (hf i) _ hx
theorem rank_start(hp:principal φ (toE H))(hh:H≠0)
  (hz:Clipped.endWeight H=2)(ht:topPair H=r)(hJ:topTag H=4)
  (hg:topSlope H=H.totalDegree+g)
  (hM:Funding H.totalDegree (Raw.index H) g r y z p J L h l a w m e δ c):
  finrank E (FourthMotion.roof φ l ⟨a,w,z,p,J⟩ slope (a+w-y+1)) =
   initial H.totalDegree (Raw.index H) g r y z p J a w l:=by
 have ha:FourthMotion.FrameBounds.allows ⟨a,w,z,p,J⟩ (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  rw[Raw.base_degree,Raw.base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hz,ht,hJ]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth⟩
 have htop:weightedTotalDegree slope (toE H)=H.totalDegree+g:=by
  rw[←hg,topSlope,weightedTotalDegree,Raw.base_support]
  rfl
 have hsize:=FourthMotion.rank_sum (ω:=slope) hp (Raw.base_ne hh) ha (a+w-y+1)
 simp only[FourthMotion.FrameBounds.residual,Raw.base_degree,Raw.base_index,DoubleCut.base_top,
  SlopeTrim.base_pair,FourthMotion.base_tag,hz,ht,hJ,htop] at hsize
 have hsl:=hM.meter.sloped
 rw[show a+w-y+1-(H.totalDegree+g)=a+w-y-(H.totalDegree+g)+1 by omega,
  card_eq,card_eq] at hsize
 rw[FourthMotion.roof,palette_dim,initial]
 rw[economic_eq hM.outer,economic_eq hM.inner]
 exact congrArg (fun t=>(l+1)*t) (Nat.eq_sub_of_add_eq hsize)
end Aster71.Bevel.Tilt.Four.Wide18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ledger18
open Finset Module Contact Biv
open scoped Classical
variable{a b c d e l m n r t u w i j:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {Q:Submodule E M}{W:ℕ→ Submodule E M}
 {N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→M→ Prop}
 {xs:List (ℕ×ℕ)}{o:Swell.Tiers}
variable{k:Type} [Field k]{H:Form k}{V:Submodule k (Labels k)}
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {z:Labels k→M}
theorem sieveClipped{extra:ℕ} [Module.Finite k V][Module.Finite E Q]
  (hz:faithful H E z)(hv:V≤physically k l a w d n)
  (hQ:∀h∈V,z h∈Q)(hr:finrank E Q≤b)
  (htest:test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀S:Submodule E M,S≤Q →
    (∀h∈S,h≠0→ ¬P i h)→finrank E S≤L i)
  (hend:∀h∈Q,h≠0→ P t h)
  (hstop:(∀P∈layer V H l a w d n o.z,Polynomial.C H∣P) →
   finrank k (layer V H l a w d n o.z)≤extra)
  (hp:(l+1)*o.cap+extra<finrank k V):
  ∃i y,N i y=true∧ ∃h∈fleet E z (layer V H l a w d n y),h∈Q∧h≠0∧P i h:=by
 let W:=fun r=>fleet E z (layer V H l a w d n r)
 have hw:Antitone W:=fun _ _ h=>slower h
 have hle (r:ℕ):W r≤Q:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact hQ h hh.1
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 have h₀:∀h∈layer V H l a w d n o.z,Polynomial.C H∣h:=by
  intro h hh
  apply zero_factor hz
  by_contra he
  exact hbad t _ ht _ (enters hh) (hQ _ hh.1) he (hend _ (hQ _ hh.1) he)
 have hf:∀r<o.z,layerLimit E z (layer V H l a w d n r) (finrank E (W r)):=by
  intro r _ m f hf hi
  have hf₀:=hfin r
  have hs:Submodule.span E (Set.range fun j=>z (f j))≤W r:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact enters (hf i)
  have hr:=Submodule.finrank_mono hs
  rwa[finrank_span_eq_card hi,Fintype.card_fin] at hr
 have hb:=layer_bill hz hf
 rw[layer_start hv] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hsum (hstop h₀)))
end Aster71.Banner.Ledger18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Finset Module MvPolynomial Contact Census Banner Koala73.Geometry Koala73.Loom Raw
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][CharP k 2130706433]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H R:Form k}
 {a b c e g i j l m n p q u w z r d J h t y δ:ℕ}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{D:Polynomial k}
 {o:Swell.Tiers}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem chooseLayer(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hp:principal φ (toE H))
  (hz:Clipped.endWeight H=2)(ht:topPair H=r)(hJ:topTag H=4)
  (hg:topSlope H=H.totalDegree+g)
  (hM:Funding H.totalDegree (Raw.index H) g r y z p J (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap)
  (htest:Ledger18.test o N (fun k=>min (initial H.totalDegree (Raw.index H) g r y z p J a w l) (L k)) (initial H.totalDegree (Raw.index H) g r y z p J a w l) l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤Angle18.roof φ l a w (J+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈roof φ l a w (w+1),h≠0→ P t h):
  ∃i y,N i y=true∧ ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧P i h:=by
 have ht':H∈frame k H.totalDegree (Raw.index H) 2 r 4 (H.totalDegree+g):=
  joint_box.mpr ⟨le_rfl,le_rfl,hz.le,ht.le,hJ.le,hg.le⟩
 have hs:=archive_mixed hh hD hM.labels hM.root hM.rest ht'
  (stable_axis (l:=l) S) hf hc hM.meter hM.whole hM.extra
 have hr:=rank_start hp hh.prime.ne_zero hz ht hJ hg hM
 obtain⟨i,u,hn,Y₀,hZ,hQ,hne,hP⟩:=
  Ledger18.sieveClipped (P:=P) (project_faithful hp hh) (store_sub.trans archive_le)
   (fun T₀ hX=>project_cut φ (palette_mono le_rfl stock_le (store_le hX)))
   hr.le htest (fun i u hu U hU hh=>le_min ((Submodule.finrank_mono hU).trans hr.le) (hbound i u hu U (hU.trans angular) hh))
   (fun T₀ hx=>hend T₀ (ordinary hx))
   (layer_stopC (.inl hz) (.inl ht) hJ (.inl hg) store_le) hs
 refine⟨i,u,hn,Y₀,?_,ordinary hQ,hne,hP⟩
 refine Submodule.span_mono (Set.image_mono ?_) hZ
 intro T hT
 exact⟨store_sub hT.1,hT.2⟩
end Aster71.Bevel.Tilt.Four.Wide18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Finset Module MvPolynomial Contact Census Banner Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F:MvPolynomial Coord E}
 {a b c e g i j l m n p q u w z r d J L h t y δ:ℕ}{H R:Form k}
theorem pair_free(hw:w≤2*p+1)(hc:p≤q):
  tiles a w z q J L=tiles a w z p J L:=by
 ext x
 rw[Tilt.tile,Tilt.tile,Contact.ord_eq]
 omega
theorem volume_free(hw:w≤2*p+1)(hc:p≤q):
  Tilt.volume a w z q J L d n=Tilt.volume a w z p J L d n:=by
 rw[Tilt.volume,Tilt.volume,pair_free hw hc]
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem rank_tall(hp:principal φ (toE H))(hh:H≠0)
  (hz:Clipped.endWeight H=2)(ht:topPair H≤r)(hb:w-Raw.index H≤2*(p-r)+1)(hJ:topTag H=4)
  (hg:topSlope H=H.totalDegree+g)
  (hM:Funding H.totalDegree (Raw.index H) g r y z p J L h l a w m e δ c):
  finrank E (FourthMotion.roof φ l ⟨a,w,z,p,J⟩ slope (a+w-y+1)) =
   initial H.totalDegree (Raw.index H) g r y z p J a w l:=by
 have ha:FourthMotion.FrameBounds.allows ⟨a,w,z,p,J⟩ (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  rw[Raw.base_degree,Raw.base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hz,hJ]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,ht.trans hM.meter.joint,hM.meter.fourth⟩
 have htop:weightedTotalDegree slope (toE H)=H.totalDegree+g:=by
  rw[←hg,topSlope,weightedTotalDegree,Raw.base_support]
  rfl
 have hsize:=FourthMotion.rank_sum (ω:=slope) hp (Raw.base_ne hh) ha (a+w-y+1)
 simp only[FourthMotion.FrameBounds.residual,Raw.base_degree,Raw.base_index,DoubleCut.base_top,
  SlopeTrim.base_pair,FourthMotion.base_tag,hz,hJ,htop] at hsize
 have hsl:=hM.meter.sloped
 rw[show a+w-y+1-(H.totalDegree+g)=a+w-y-(H.totalDegree+g)+1 by omega,
  card_eq,card_eq,pair_free hb (Nat.sub_le_sub_left ht p)] at hsize
 rw[FourthMotion.roof,palette_dim,initial]
 rw[economic_eq hM.outer,economic_eq hM.inner]
 exact congrArg (fun t=>(l+1)*t) (Nat.eq_sub_of_add_eq hsize)
end Aster71.Bevel.Tilt.Four.Wide18
end
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Finset Module MvPolynomial Contact Census Banner Koala73.Geometry Koala73.Loom Raw
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][CharP k 2130706433]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H R:Form k}
 {a b c e g i j l m n p q u w z r d J h t y δ:ℕ}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{D:Polynomial k}
 {o:Swell.Tiers}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem chooseTall(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hp:principal φ (toE H))
  (hz:Clipped.endWeight H=2)(ht:topPair H≤r)(hb:w-Raw.index H≤2*(p-r)+1)(hJ:topTag H=4)
  (hg:topSlope H=H.totalDegree+g)
  (hM:Funding H.totalDegree (Raw.index H) g r y z p J (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap)
  (htest:Ledger18.test o N (fun k=>min (initial H.totalDegree (Raw.index H) g r y z p J a w l) (L k)) (initial H.totalDegree (Raw.index H) g r y z p J a w l) l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤Angle18.roof φ l a w (J+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈roof φ l a w (w+1),h≠0→ P t h):
  ∃i y,N i y=true∧ ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧P i h:=by
 have ht':H∈frame k H.totalDegree (Raw.index H) 2 r 4 (H.totalDegree+g):=
  joint_box.mpr ⟨le_rfl,le_rfl,hz.le,ht,hJ.le,hg.le⟩
 have hs:=archive_mixed hh hD hM.labels hM.root hM.rest ht'
  (stable_axis (l:=l) S) hf hc hM.meter hM.whole hM.extra
 rw[←volume_free hb (Nat.sub_le_sub_left ht p)] at hs
 have hr:=rank_tall hp hh.prime.ne_zero hz ht hb hJ hg hM
 obtain⟨i,u,hn,Y₀,hZ,hQ,hne,hP⟩:=
  Ledger18.sieveClipped (P:=P) (project_faithful hp hh) (store_sub.trans archive_le)
   (fun T₀ hX=>project_cut φ (palette_mono le_rfl stock_le (store_le hX)))
   hr.le htest (fun i u hu U hU hh=>le_min ((Submodule.finrank_mono hU).trans hr.le) (hbound i u hu U (hU.trans angular) hh))
   (fun T₀ hx=>hend T₀ (ordinary hx))
   (layer_stopC (.inl hz) (.inl rfl) hJ (.inl hg) store_le) hs
 refine⟨i,u,hn,Y₀,?_,ordinary hQ,hne,hP⟩
 refine Submodule.span_mono (Set.image_mono ?_) hZ
 intro T hT
 exact⟨store_sub hT.1,hT.2⟩
end Aster71.Bevel.Tilt.Four.Wide18
end
end
