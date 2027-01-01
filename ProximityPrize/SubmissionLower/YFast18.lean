import ProximityPrize.SubmissionLower.Coupon18
import ProximityPrize.SubmissionLower.TicketRows
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Contact Banner Biv
variable{a b c e g h i j l m p q u w y L δ:ℕ}
/-- Here g is the excess of the maximum slope of H over its total degree.
The y=0 case retains the original coupons, including wide boxes. -/
def Funding(b u g y L h l a w m e δ c:ℕ):Prop:=
 if y=0 then Banner.Funding b u L h l a w m e δ c
 else Bevel.Funded b u L h l a w w w (a+w-y) u u (b+g) m e δ c
theorem Funding.bounds(hF:Funding b u g y L h l a w m e δ c):b≤a∧u≤w:=by
 unfold Funding at hF
 split at hF<;>exact⟨hF.meter.size,hF.meter.width⟩
def passes(b u g y a w l c i:ℕ)(x:Swell.Block):Bool:=
 if y=0 then x.na2k b u a w l c i else
 let r:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤r∧a-b≤r-t∧(i=132024*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
 Bevel.ready a w w w r && Bevel.ready (a-b) (w-u) (w-u) (w-u) (r-t) &&
 Bevel.cornerB b u a w w w r u u t l m e δ c i 953 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c (max i (132145*b)) 1074 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c j 953 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c j 1074 &&
 Bevel.ticketMeter b u a w w w r u u t m e δ
private theorem lower_line18(hf:953≤h)(hh:h≤1074)(hline:OnLine p q 953 h 1074)
  (hi:i=(131071+953)*b∨132145*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132145*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+953≤132145))]
   exact((OnLine.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132145 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
theorem coupon18{z:Swell.Block}(ht:a≤l)(hx:passes b u g y a w l c i z=true)
  (hf:953≤h)(hh:h≤1074)(hl:i≤L)(hr:L≤z.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L z.depth z.scale ∧
  Funding b u g y L h l a w z.depth z.scale z.charge c:=by
 unfold Funding
 by_cases hy:y=0
 · rw[if_pos hy]
   apply Swell.coupon18 ht _ hf hh hl hr hd
   simpa only[passes,if_pos hy] using hx
 rw[if_neg hy]
 rcases z with ⟨m,e,j,δ⟩
 simp only[passes,if_neg hy,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hL,hL',hi,hj,hk⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=Bevel.ready_sound hA
 obtain⟨hN,hG⟩:=Bevel.ready_sound hB
 change L≤j at hr
 have ha {x y:ℕ} (hlo:953≤y) (hhi:y≤1074) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178295-(131071+y)≤j+178295-131071-953 by omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071-953 by omega)
  unfold limitAt
  omega
 refine⟨ha hf hh hr,Bevel.ticketMeter_sound hm,ht,hL,hL',hw,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:953≤1074:=by decide
 have h₄:=Bevel.GoodB.linear hp (lower_line18 hf hh hq hi) hq
  (ha le_rfl hstep (hl.trans hr)) hlow (ha hstep le_rfl hj')
  (Bevel.corner_soundB hM hN hF hG h₀) (Bevel.corner_soundB hM hN hF hG h₁)
 have h₅:=Bevel.GoodB.linear hp (OnLine.fixed p q j) hq
  (ha le_rfl hstep le_rfl) htop (ha hstep le_rfl le_rfl)
  (Bevel.corner_soundB hM hN hF hG h₂) (Bevel.corner_soundB hM hN hF hG h₃)
 obtain⟨r,s,hrs,hline⟩:=weights hleft hr
 exact Bevel.GoodB.linear hrs hline (OnLine.fixed r s h) hlow (ha hf hh hr) htop h₄ h₅
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner
open scoped Classical Pointwise
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {a b c d e g h l m n u w y δ:ℕ}
 {H R:Form k}{S:Axis k}{D:Polynomial k}
 {pin msg:ι→k}{μ:ι→ℕ}{bdr:ℕ→ℕ}
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
def excess(H:Form k):=Bevel.topSlope H-H.totalDegree
theorem excess_le(H:Form k):excess H≤Raw.index H:=by
 unfold excess
 have:=(Bevel.slope_range H).2
 omega
theorem slope_eq(H:Form k):Bevel.topSlope H=H.totalDegree+excess H:=
 (Nat.add_sub_of_le (Bevel.slope_range H).1).symm
/-- The support of a multiple must fit the residual trim y+g-u. -/
theorem residual_trim(hb:b≤a)(hu:u≤w)(h:b+g≤a+w-y)(hy:y≤a+w):
  a-b+(w-u)-(a+w-y-(b+g))=y+g-u:=by omega
def residualVolume(b u g y a w d n:ℕ):=
 if y=0 then columns (a-b) (w-u) (w-u) d n
 else Bevel.volume (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g)) d n
variable[Fintype ι][CharP k 2130706433]
theorem archive_surplus(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Funding H.totalDegree (Raw.index H) (excess H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c):
  let d:=131071+D.natDegree
  let L:=altitude d H
  let n:=limitAt d L m e+D.natDegree*a
  (l+1)*c+(l+1)*residualVolume H.totalDegree (Raw.index H) (excess H) y a w d (n-L) <
   finrank k (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d n):=by
 dsimp only[residualVolume]
 unfold Funding at hM
 by_cases hy:y=0
 · rw[if_pos hy] at hM ⊢
   exact Banner.archive_surplus hh hD hM.large hM.small hM.labels (S.stable (l:=l))
    hf hc hM.meter hM.whole hM.extra
 rw[if_neg hy] at hM ⊢
 obtain⟨hz,hq⟩:=Bevel.index_caps H
 have ht:H∈Bevel.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H)
   (H.totalDegree+excess H):=Bevel.joint_box.mpr ⟨le_rfl,le_rfl,hz,hq,(slope_eq H).le⟩
 have hs:=Bevel.archive_surplusC hh hD hM.labels hM.root hM.rest ht
  (Bevel.stable_axis (l:=l) S) hf hc hM.meter hM.whole hM.extra
 exact hs.trans_le (Submodule.finrank_mono Bevel.store_sub)
/-- Only the interpolation space is trimmed. The roof, tower and increments
are exactly the ones used by the untrimmed auction. -/
theorem interpolate(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funding H.totalDegree (Raw.index H) (excess H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃Y'∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),Y'∈roof φ l a w (t+1)∧Y'≠0:=by
 unfold Funding at hM
 split at hM
 · exact Banner.interpolate hh hD (S.stable (l:=l)) hf hc hφ hM ht
 obtain⟨hz,hq⟩:=Bevel.index_caps H
 exact Bevel.interpolateFull hh hD hz le_rfl hq le_rfl (slope_eq H).le (.inl (slope_eq H))
  (Bevel.stable_axis (l:=l) S) hf hc hφ hM ht
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F P:MvPolynomial Coord E}
 {a b u w l t s d n:ℕ}
/-- Coefficients satisfying the physical slope bound after scalar extension. -/
def cell(E:Type)[Field E](a w t:ℕ):=
 restrictSupport E (↑(Bevel.tiles a w w w t):Set Shape)
def clipped(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w t:ℕ):=
 (cell E a w t).map φ.toLinearMap
theorem cell_mem:F∈cell E a w t↔ ∀x∈F.support,x∈Bevel.tiles a w w w t:=
 mem_restrictSupport_iff E
instance finite_cell:Module.Finite E (cell E a w t):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance finite_clipped:Module.Finite E (clipped φ a w t):=by
 unfold clipped
 infer_instance
theorem cell_size(E:Type)[Field E](a w t:ℕ):
  finrank E (cell E a w t)=Bevel.count a w w w t:=by
 rw[cell,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
theorem cell_iff:F∈cell E a w t↔F.totalDegree≤a∧idx F≤w∧Bevel.topSlope F≤t:=by
 rw[cell_mem]
 constructor
 · intro h
   refine⟨Finset.sup_le fun x hx=>(Bevel.tile.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(Bevel.tile.mp (h x hx)).2.1,Finset.sup_le fun x hx=> ?_⟩
   rw[Bevel.slope_eq]
   exact(Bevel.tile.mp (h x hx)).2.2.2.2
 rintro ⟨ha,hw,ht⟩ x hx
 have ho:ord x≤w:=(highest Fin.val F _ hx).trans hw
 have hs:=(highest Bevel.slope F _ hx).trans ht
 rw[Bevel.slope_eq] at hs
 refine Bevel.tile.mpr ⟨(le_totalDegree hx).trans ha,ho,?_⟩
 rw[ord_eq] at ho
 omega
theorem cell_mul(hh:P≠0)(hb:P.totalDegree≤a)(hu:idx P≤w)
  (ht:Bevel.topSlope P≤t):
  P*F∈cell E a w t↔F∈cell E (a-P.totalDegree) (w-idx P) (t-Bevel.topSlope P):=by
 by_cases hf:F=0
 · rw[hf,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[cell_iff,cell_iff,totalDegree_mul_of_isDomain hh hf,idx,Bevel.topSlope,
  weight_mul _ hh hf,weight_mul _ hh hf]
 unfold idx Bevel.topSlope at *
 omega
theorem clipped_size(hp:principal φ P)(hh:P≠0)(hb:P.totalDegree≤a)(hu:idx P≤w)
  (ht:Bevel.topSlope P≤t):
  finrank E (clipped φ a w t)=Bevel.count a w w w t -
   Bevel.count (a-P.totalDegree) (w-idx P) (w-idx P) (w-idx P) (t-Bevel.topSlope P):=by
 have hk:cell E a w t⊓LinearMap.ker φ.toLinearMap =
   (cell E (a-P.totalDegree) (w-idx P) (t-Bevel.topSlope P)).map (LinearMap.mulLeft E P):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change F∈cell E a w t∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact⟨G,(cell_mul hh hb hu ht).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact⟨(cell_mul hh hb hu ht).mpr hG,dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E P):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (cell E a w t)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,inj_map_dim _ hx,cell_size,cell_size] at hg
 exact Nat.eq_sub_of_add_eq hg
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H:Form k}
theorem first_rank(hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:Raw.index H≤w)(ht:H.totalDegree+excess H≤t)(l:ℕ):
  finrank E (Banner.palette l (clipped φ a w t))=(l+1)*(Bevel.count a w w w t -
   Bevel.count (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H)
    (t-(H.totalDegree+excess H))):=by
 have he:Bevel.topSlope (toE H)=H.totalDegree+excess H:=by
  rw[←slope_eq,Bevel.topSlope,Bevel.topSlope,weightedTotalDegree,Raw.base_support]
  rfl
 rw[palette_dim,clipped_size hp (Raw.base_ne hh) ((Raw.base_degree H).le.trans hb)
  ((Raw.base_index H).le.trans hu) (he.le.trans ht),Raw.base_degree,Raw.base_index,he]
theorem project_clipped(φ:MvPolynomial Coord E →ₐ[E] Φ){P:Labels k}
  (hp:P∈Bevel.shelf k l a w w w t):
  project k φ P∈Banner.palette l (clipped φ a w t):=by
 obtain⟨hd,hf⟩:=Bevel.in_shelf.mp hp
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),cell_mem.mpr ?_,rfl⟩
 intro x hx
 rw[Raw.base_support] at hx
 exact Bevel.member.mp (hf i) _ hx
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom Raw
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m y δ:ℕ}
 {ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{H R:Form k}
 {S:Axis k}{D:Polynomial k}{π:Labels k →ₗ[k] Labels k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def effective(b u g y a w:ℕ):=
 Bevel.valueCount a w w w (a+w-y) -
  Bevel.valueCount (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g))
theorem initial_limit(hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:Raw.index H≤w)(ht:H.totalDegree+excess H≤a+w-y)
  (h₀:Bevel.ready a w w w (a+w-y)=true)
  (h₁:Bevel.ready (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H)
   (a+w-y-(H.totalDegree+excess H))=true)
  {U:Submodule E (Polynomial Φ)}(hU:U≤Banner.palette l (clipped φ a w (a+w-y))):
  finrank E U≤(l+1)*effective H.totalDegree (Raw.index H) (excess H) y a w:=by
 obtain⟨hm,hf⟩:=Bevel.ready_sound h₀
 obtain⟨hn,hg⟩:=Bevel.ready_sound h₁
 have h:=Submodule.finrank_mono hU
 rw[first_rank hp hh hb hu ht l,←Bevel.valueCount_eq hf hm,←Bevel.valueCount_eq hg hn] at h
 exact h
/-- An arbitrary bound for every retained layer. The clipped bound may be used
on the initial layer alone, with the ordinary roof in all subsequent layers. -/
def Ledger(φ:MvPolynomial Coord E →ₐ[E] Φ)(pin msg:ι→k)(μ:ι→ℕ)
  (H:Form k)(D:Polynomial k)(π:Labels k →ₗ[k] Labels k)
  (l a w d n y c:ℕ):Prop:=
 ∃(last:ℕ) (cost:ℕ→ℕ),(∑r∈range last,cost r)≤(l+1)*c ∧
  (∀r<last,∀U:Submodule E (Polynomial Φ),U≤towerSpace φ pin msg μ H D π l a w d n r →
   U≤roof φ l a w (w+1)→(0<y→U≤Banner.palette l (clipped φ a w (a+w-y))) →
   finrank E U≤cost r) ∧
  (∀P∈towerSpace φ pin msg μ H D π l a w d n last,P∈roof φ l a w (w+1)→ P=0)
private theorem Ledger.stop(hh:Atom R H)(hp:principal φ (toE H))
  (hL:Ledger φ pin msg μ H D π l a w d n y c)
  {V:Submodule k (Labels k)} [Module.Finite k V]
  (hv:V≤archive pin msg μ H D π l a w d n)
  (hV:0<y→V≤Bevel.shelf k l a w w w (a+w-y))
  {extra:ℕ}(bound:∀last,(∀P∈layer V H l a w d n last,Polynomial.C H∣P) →
   finrank k (layer V H l a w d n last)≤extra)
  (hs:(l+1)*c+extra<finrank k V):False:=by
 obtain⟨last,cost,hc,hpay,hend⟩:=hL
 have hz:=project_faithful hp hh
 have hh':V≤physically k l a w d n:=hv.trans archive_le
 have hroof (P:Labels k) (hP:P∈V):=project_cap φ (physically_le (hh' hP))
 have hstop:∀P∈layer V H l a w d n last,Polynomial.C H∣P:=by
  intro P hP
  exact zero_factor hz (hend _ (enters ⟨hv hP.1,hP.2⟩) (hroof _ hP.1))
 have hlim:∀r<last,layerLimit E (project k φ) (layer V H l a w d n r) (cost r):=by
  intro r hr t f hf hi
  let U:=fleet E (project k φ) (layer V H l a w d n r)
  have h₀:U≤towerSpace φ pin msg μ H D π l a w d n r:=
   Submodule.span_mono (Set.image_mono fun _ h=>⟨hv h.1,h.2⟩)
  have h₁:U≤roof φ l a w (w+1):=by
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact hroof _ hP.1
  have h₂:0<y→U≤Banner.palette l (clipped φ a w (a+w-y)):=by
   intro hy
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact project_clipped φ (hV hy hP.1)
  letI:Module.Finite E U:=Submodule.finiteDimensional_of_le h₁
  have hx:Submodule.span E (Set.range fun i=>project k φ (f i))≤U:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact enters (hf i)
  have ht:=Submodule.finrank_mono hx
  rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
  exact ht.trans (hpay r hr _ h₀ h₁ h₂)
 have hb:=layer_bill hz hlim
 rw[layer_start hh'] at hb
 exact hs.not_ge (hb.trans (Nat.add_le_add hc (bound _ hstop)))
variable[Fintype ι][CharP k 2130706433]
theorem ledger_forbid(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hp:principal φ (toE H))
  (hM:Funding H.totalDegree (Raw.index H) (excess H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (hL:Ledger φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   y c):False:=by
 unfold Funding at hM
 split at hM
 next hy=>
  have hs:=Banner.archive_surplus hh hD hM.large hM.small hM.labels (S.stable (l:=l))
   hf hc hM.meter hM.whole hM.extra
  exact hL.stop hh hp le_rfl (by omega) (fun _ h=>layer_stop archive_le h) hs
 obtain⟨hz,hq⟩:=Bevel.index_caps H
 have ht:H∈Bevel.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H)
   (H.totalDegree+excess H):=Bevel.joint_box.mpr ⟨le_rfl,le_rfl,hz,hq,(slope_eq H).le⟩
 have hs:=Bevel.archive_surplusC hh hD hM.labels hM.root hM.rest ht
  (Bevel.stable_axis (l:=l) S) hf hc hM.meter hM.whole hM.extra
 exact hL.stop hh hp Bevel.store_sub (fun _=>Bevel.store_le.trans (palette_mono le_rfl Bevel.stock_le))
  (fun _ h=>Bevel.layer_stopC (.inr le_rfl) (.inr le_rfl) (.inl (slope_eq H)) Bevel.store_le h) hs
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Swell.YClip18
open Contact
variable{a b g h i j m t u w L:ℕ}
structure Batch where
 a:ℕ
 w:ℕ
 l:ℕ
 trim:ℕ
 block:Swell.Block
 levels:ℕ
 initial:Bool
 cap:ℕ
 rank:ℕ
/-- A first-layer saving uses the physical rank of the clipped coefficient
space. The cap itself must separately be justified by the tail ledger. -/
def Batch.valid(b u g:ℕ)(x:Batch):=
 0<x.block.scale∧0<x.a∧x.w≤x.a∧u≤x.w∧x.w-u≤x.a-b ∧
 2*b*x.a<2130706433∧x.a≤x.l∧x.l<4000000∧4≤x.levels ∧
 (x.initial=true→0<x.trim∧b+g≤x.a+x.w-x.trim ∧
  Bevel.ready x.a x.w x.w x.w (x.a+x.w-x.trim)=true ∧
  Bevel.ready (x.a-b) (x.w-u) (x.w-u) (x.w-u) (x.a+x.w-x.trim-(b+g))=true ∧
  effective b u g x.trim x.a x.w=x.rank)
instance (b u g:ℕ) (x:Batch):Decidable (x.valid b u g):=by
 unfold Batch.valid
 infer_instance
def Batch.ok(b u g i:ℕ)(x:Batch):=
 decide (x.valid b u g) && passes b u g x.trim x.a x.w x.l x.cap i x.block
def covers(b u g j:ℕ):ℕ→ List Batch→Bool
 | i,[]=>decide (j< i)
 | i,x::xs=>x.ok b u g i && covers b u g j (x.block.top+1) xs
structure Physical(b u g i j:ℕ) (xs:List Batch):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃x∈xs,x.valid b u g∧Biv.allowed (131071+h) L x.block.depth x.block.scale ∧
   Funding b u g x.trim L h x.l x.a x.w x.block.depth x.block.scale x.block.charge x.cap
theorem covers_sound{xs:List Batch}(h:covers b u g j i xs=true):
  Physical b u g i j xs:=by
 induction xs generalizing i with
 | nil=>
  rw[covers,decide_eq_true_eq] at h
  exact⟨fun L h _ _ hi hj=>by omega⟩
 | cons x xs ih=>
  simp only[covers,Batch.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases hx:L≤x.block.top
  · have ha:=h.1.1.2.2.2.2.2.2.1
    exact⟨x,List.mem_cons_self,h.1.1,coupon18 ha h.1.2 hf hg hi hx hd⟩
  obtain⟨z,hz,hv⟩:=(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge hx) hj hd
  exact⟨z,List.mem_cons_of_mem x hz,hv⟩
theorem Physical.join{xs ys:List Batch}(hx:Physical b u g i t xs)
  (hy:Physical b u g (t+1) j ys):Physical b u g i j (xs++ys):=by
 refine⟨fun L h hf hg hi hj hd=> ?_⟩
 by_cases he:L≤t
 · obtain⟨z,hz,hv⟩:=hx.get L h hf hg hi he hd
   exact⟨z,List.mem_append_left _ hz,hv⟩
 obtain⟨z,hz,hv⟩:=hy.get L h hf hg (Nat.lt_of_not_ge he) hj hd
 exact⟨z,List.mem_append_right _ hz,hv⟩
theorem Physical.plain{xs:List Batch}(hx:Physical b u 0 i j xs)
  (h₀:xs.all (fun x=>x.trim==0 && !x.initial)=true):
  Physical b u g i j xs:=by
 refine⟨fun L h hf hg hi hj hd=> ?_⟩
 obtain⟨x,hx,hv,ha,hm⟩:=hx.get L h hf hg hi hj hd
 have h:=List.all_eq_true.mp h₀ x hx
 simp only[Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
 refine⟨x,hx,?_,ha,?_⟩
 · simpa only[Batch.valid,h.2,Bool.false_eq_true,IsEmpty.forall_iff] using hv
 simpa only[Funding,h.1,if_true] using hm
end Aster71.Swell.YClip18
end
end
