import ProximityPrize.SubmissionLower.MovePlan18
import ProximityPrize.SubmissionLower.RowBounds
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 33000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Biv Banner Contact
structure Rule where
 den:ℕ
 fix:ℕ
 slope:ℕ
 cash:ℕ
 base:ℕ
 rise:ℕ
def Rule.Holds(b L h n s U:ℕ)(z:Rule):Prop:=
 z.den*s+(z.fix+z.slope*(h*b))≤z.cash+z.slope*(L+1107*b) ∧
 z.base+z.rise*n≤z.den*U+z.rise*132178
structure DeckRow where
 a:ℕ
 w:ℕ
 l:ℕ
 m:ℕ
 e:ℕ
 t:ℕ
 bill:Bill
def DeckRow.depth(L h n:ℕ)(v:DeckRow):=
 limitAt (131071+h) (L+v.t*n) v.m v.e
def DeckRow.Valid(L h n:ℕ)(v:DeckRow):=
 Biv.allowed (131071+h) (L+v.t*n) v.m v.e
def DeckRow.Corner(b u L h n c:ℕ)(z:Rule)(v:DeckRow):Prop:=
 z.den*debit v.l v.a v.w b u (v.depth L h n) h v.bill.base c +
  (v.l+1)*v.bill.slope*(z.cash+z.slope*(L+1107*b)) +
  (v.l+1)*v.bill.gain*(z.rise*132178) <
 z.den*credit v.l v.a v.w b u (v.depth L h n) L h +
  (v.l+1)*v.bill.slope*(z.fix+z.slope*(h*b)) +
  (v.l+1)*v.bill.gain*(z.base+z.rise*n)
def DeckRow.checkCorner(b u L h n c:ℕ)(z:Rule)(v:DeckRow):Bool:=
 let g:=v.depth L h n
 let a:=v.a
 let w:=v.w
 let l:=v.l
 decide (z.den*((l+1)*(g*massFast (a-b) (w-u)+131071*degFast a w+
   h*derFast a w+262144*v.bill.base+c)+h*poleFast a w) +
  (l+1)*v.bill.slope*(z.cash+z.slope*(L+1107*b)) +
  (l+1)*v.bill.gain*(z.rise*132178) <
  z.den*((l+1)*(g*massFast a w+L*massFast (a-b) (w-u)+131071*degFast (a-b) (w-u)+
   h*derFast (a-b) (w-u))+h*poleFast (a-b) (w-u)) +
  (l+1)*v.bill.slope*(z.fix+z.slope*(h*b)) +
  (l+1)*v.bill.gain*(z.base+z.rise*n))
variable{a b c d e i j k l n m p q u r t w s L h U L₀ L₁ h₀ h₁ n₀ n₁:ℕ}
 {v:DeckRow}{z:Rule}
theorem DeckRow.check_sound(ha:v.w≤v.a)(hw:v.w-u≤v.a-b)
  (hc:v.checkCorner b u L h n c z=true):v.Corner b u L h n c z:=by
 unfold Corner
 dsimp only[debit,credit]
 rw[mass_fast ha,mass_fast hw,deg_fast ha,deg_fast hw,der_fast ha,der_fast hw,
  pole_fast ha,pole_fast hw]
 exact of_decide_eq_true hc
private theorem enter{d P Q f g u w S U A B:ℕ}(hd:0<d)
  (hs:d*S+f≤g)(hu:u≤d*U+w)(h:d*P+A*g+B*w<d*Q+A*f+B*u):
  P+A*S<Q+B*U:=by
 have h₀:=Nat.mul_le_mul_left A hs
 have h₁:=Nat.mul_le_mul_left B hu
 rw[←Nat.mul_lt_mul_left hd]
 ring_nf at h₀ h₁ h ⊢
 omega
theorem DeckRow.pay(hc:v.Corner b u L h n c z)(hd:0<z.den)
  (hg:z.Holds b L h n s U):v.bill.pays b u v.a v.w v.l v.m v.e v.t L h n c s U:=by
 have h₀:=enter hd hg.1 hg.2 hc
 rw[mul_assoc _ v.bill.slope,mul_assoc _ v.bill.gain] at h₀
 exact h₀
theorem DeckRow.line(hp:0<p+q)
  (hL:OnLine p q L₀ L L₁)(hh:OnLine p q h₀ h h₁)(hn:OnLine p q n₀ n n₁)
  (hv₀:v.Valid L₀ h₀ n₀)(hv:v.Valid L h n)(hv₁:v.Valid L₁ h₁ n₁)
  (h₀':v.Corner b u L₀ h₀ n₀ c z)(h₁':v.Corner b u L₁ h₁ n₁ c z):
  v.Corner b u L h n c z:=by
 have ht:=(hL.add (hn.scale v.t)).limits ((OnLine.fixed p q 131071).add hh) hv₀ hv hv₁
 have hr:=((((((ht.right (sizeBox (v.a-b) (v.w-u))).add
  (OnLine.fixed p q (131071*degBox v.a v.w))).add (hh.right (derBox v.a v.w))).add
  (OnLine.fixed p q (262144*v.bill.base))).add (OnLine.fixed p q c)).scale (v.l+1)).add
  (hh.right (poleBox v.a v.w))
 have hs:=(((((ht.right (sizeBox v.a v.w)).add (hL.right (sizeBox (v.a-b) (v.w-u)))).add
  (OnLine.fixed p q (131071*degBox (v.a-b) (v.w-u)))).add
  (hh.right (derBox (v.a-b) (v.w-u)))).scale (v.l+1)).add (hh.right (poleBox (v.a-b) (v.w-u)))
 have ha:=((hr.scale z.den).add (((OnLine.fixed p q z.cash).add
  ((hL.add (OnLine.fixed p q (1107*b))).scale z.slope)).scale ((v.l+1)*v.bill.slope))).add
  (OnLine.fixed p q ((v.l+1)*v.bill.gain*(z.rise*132178)))
 have hb:=((hs.scale z.den).add (((OnLine.fixed p q z.fix).add
  ((hh.right b).scale z.slope)).scale ((v.l+1)*v.bill.slope))).add
  (((OnLine.fixed p q z.base).add (hn.scale z.rise)).scale ((v.l+1)*v.bill.gain))
 exact ha.below.strict hb hp h₀' h₁'
def DeckRow.check(b u L₀ L₁ n₀ n₁ r c:ℕ)(z:Rule)(v:DeckRow):Bool:=
 v.bill.test b u v.a v.w v.l v.m v.e r v.t &&
 decide (0<z.den∧(L₀=131995*b∨132178*b≤L₀)∧132178*b≤L₁ ∧
  v.e*(L₁+v.t*n₁+178286-131995)+L₁+max (v.t*n₁) (131071*(v.a-b))≤v.m*178286) &&
 v.checkCorner b u L₀ 924 n₀ c z && v.checkCorner b u L₁ 924 n₀ c z &&
 v.checkCorner b u (max L₀ (132178*b)) 1107 n₀ c z && v.checkCorner b u L₁ 1107 n₀ c z &&
 v.checkCorner b u L₀ 924 n₁ c z && v.checkCorner b u L₁ 924 n₁ c z &&
 v.checkCorner b u (max L₀ (132178*b)) 1107 n₁ c z && v.checkCorner b u L₁ 1107 n₁ c z
private theorem low(hf:924≤h)(hh:h≤1107)(hz:OnLine p q 924 h 1107)
  (hi:L₀=131995*b∨132178*b≤L₀):
  OnLine p q L₀ (max L₀ ((131071+h)*b)) (max L₀ (132178*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131995≤132178))]
   exact((OnLine.fixed p q 131071).add hz).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132178 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
theorem DeckRow.funded(hx:v.check b u L₀ L₁ n₀ n₁ r c z=true)
  (hf:924≤h)(hh:h≤1107)(hl:L₀≤L)(hr:L≤L₁)
  (hm:n₀≤n)(hn:n≤n₁)(hd:(131071+h)*b≤L)
  (hg:z.Holds b L h n s U):
  Funding b u v.a v.w v.l v.m v.e r v.t L h n c s U v.bill:=by
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hz,hi,hj,hk⟩,ha⟩,hb⟩,hc⟩,he⟩,hg₀⟩,hg₁⟩,hg₂⟩,hg₃⟩:=hx
 have htest:=ht
 simp only[Bill.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,_,hw,hw',_⟩,_⟩,_⟩:=htest
 have safe {i k j:ℕ} (h₁:i≤L₁) (h₂:924≤k) (h₃:k≤1107) (h₄:j≤n₁):
   v.Valid i k j∧i+131071*(v.a-b)≤v.depth i k j:=by
  have hv:=Nat.mul_le_mul_left v.t h₄
  have hy:=Nat.mul_le_mul_left v.e
   (show i+v.t*j+178286-(131071+k)≤L₁+v.t*n₁+178286-131995 by omega)
  unfold Valid Biv.allowed depth limitAt
  omega
 have hsafe:=safe hr hf hh hn
 refine⟨ht,hsafe.1,hsafe.2,pay ?_ hz hg⟩
 have hc':=(max_le hl hd).trans hr
 have he':=max_le (hl.trans hr) hj
 have part {d:ℕ} (hm':d≤n₁)
   (h₀:v.checkCorner b u L₀ 924 d c z=true)(h₁:v.checkCorner b u L₁ 924 d c z=true)
   (h₂:v.checkCorner b u (max L₀ (132178*b)) 1107 d c z=true)
   (h₃:v.checkCorner b u L₁ 1107 d c z=true):
   v.Corner b u L h d c z:=by
  obtain⟨p,q,hp,hq⟩:=weights hf hh
  have hs:924≤1107:=by decide
  have h₄:=line hp (low hf hh hq hi) hq (OnLine.fixed p q d)
   (safe (hl.trans hr) le_rfl hs hm').1 (safe hc' hf hh hm').1 (safe he' hs le_rfl hm').1
   (check_sound hw hw' h₀) (check_sound hw hw' h₂)
  have h₅:=line hp (OnLine.fixed p q L₁) hq (OnLine.fixed p q d)
   (safe le_rfl le_rfl hs hm').1 (safe le_rfl hf hh hm').1 (safe le_rfl hs le_rfl hm').1
   (check_sound hw hw' h₁) (check_sound hw hw' h₃)
  obtain⟨p,q,hp,hq⟩:=weights (max_le hl hd) hr
  exact line hp hq (OnLine.fixed p q h) (OnLine.fixed p q d)
   (safe hc' hf hh hm').1 (safe hr hf hh hm').1 (safe le_rfl hf hh hm').1 h₄ h₅
 obtain⟨p,q,hp,hq⟩:=weights hm hn
 exact line hp (OnLine.fixed p q L) (OnLine.fixed p q h) hq
  (safe hr hf hh (hm.trans hn)).1 hsafe.1 (safe hr hf hh le_rfl).1
  (part (hm.trans hn) ha hb hc he) (part le_rfl hg₀ hg₁ hg₂ hg₃)
end Aster71.Swell.MarkMove18
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace MarkMove18
open Plane
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem plain_forbid{χ:I→ℕ}{fee:Bill}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdeg:(row.hazard=1∧(toE H).degreeOf 3≤1)∨(row.hazard=2∧(toE H).degreeOf 3≤5))
  (hguard:Multiplicity φ δ₀ row.mult∨(row.mult=2∧Plane.Flux18.Safe φ δ₀ (width (toE H))))
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.test18 row H.totalDegree (Raw.index H) a w l e p 0=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 have h₁:(toE H).totalDegree≤a:=(base_degree _).le.trans hf₀.bounds.1
 have h₂:idx (toE H)≤w:=(base_index _).le.trans hf₀.bounds.2.1
 have h₄ (t:ℕ):=(view_increment hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [base_degree,base_index] at h₄
 have hsav:=Tiers.nb83 hp ((width_bound (toE H)).trans h.index.le) hQ
  (Plane.partial_width h.derivative) h₄
 have hv:=archive_surplus hA τ.positive (S.stable (l:=l)) hμ IRSProfile.card_index hχ hf₀
 have hr (i:ℕ):=roof_increment hφ (base_ne hA.prime.ne_zero) h₁ h₂ l i
 simp_rw [base_degree,base_index] at hr
 obtain⟨v,hv',y,hy,hy',hny⟩:=sieve (project_faithful hφ hA) archive_le (roof_start φ l a w)
  (roof_mono φ l a w) (fun _=>roof_finite) (fun i _=>hr i)
  (fun P hP=>project_cap φ (physically_le (archive_le hP))) hsav hv
 obtain⟨he',ha,_,_,_,hs',hl,_⟩:=Tiers.base18 hp
 obtain⟨i,hw,_,hnode⟩:=Tiers.node18 hp
  ((width_bound (toE H)).trans h.index.le) hQ (Plane.partial_width h.derivative) hv'
 have hg:Gauge.Guarded E δ₀ y i:=by
  rcases hguard with hm|⟨h₂,hg⟩
  · exact Plane.guarded hφ hf hsep hd hb (by rwa[base_degree]) hm hw hny hy'
  rw[h₂] at hw
  exact hg ((hf₀.bounds.2.2.2.2).trans hl.le) hw hny hy'
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost
  ((roof_mono φ l a w (Nat.succ_le_succ hv')) hy') hny hg he' hl hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact stair τ hdeg hμ hη hφ hf₀.allowed rfl le_rfl hy hz (hs hz) (he _ hz) h1 h2
def PlainBurn(b u L h n s U r p:ℕ)(row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  o.test18 row b u a w l e p 0=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def Plain(d b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:Lane18),Lane18.Allowed b u row ∧
  Grant18 b u N p 0∧Grant18 b u N (p+1) 0 ∧
  PlainBurn b u L h n s U r p row ∧
  row.q=(if d=0 then min u 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
  row.hazard=(if d=2 then 2 else 1) ∧
  (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
end MarkMove18
end Aster71.Swell
end
end
section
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
open Plane
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem plain_solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdeg:(toE H).degreeOf 3≤(if d=2 then 5 else 1))
  (hw:width (toE H)≤(if d=0 then min (Raw.index H) 6 else Raw.index H))
  (hguard:Multiplicity φ δ₀ (if d=0 then 1 else 2)∨(d≠0∧Plane.Flux18.Safe φ δ₀ (width (toE H))))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:Plain d H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hm,hz,hs',ht'⟩:=hplans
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
  by_cases hd₂:d=2
  · simp only[hd₂,ite_true] at hs' ht'
    exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
     (hok.positive.trans hok.spacing) hs' ht'
  simp only[hd₂,ite_false] at hs' ht' hdeg
  have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
   pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
  exact Runs18.linear (g.jets_at h'.inside) h'.vanishes he hl
   (hok.positive.trans hok.spacing) hs' ht' h₃
 rw[zero_add] at hv'
 refine plain_forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun ?_ ?_ (by rwa[hq]) hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
 · by_cases hd₂:d=2
   · exact .inr ⟨by simpa only[hd₂,ite_true] using hz,by simpa only[hd₂,ite_true] using hdeg⟩
   exact .inl ⟨by simpa only[hd₂,ite_false] using hz,by simpa only[hd₂,ite_false] using hdeg⟩
 rw[hm]
 exact hguard.imp_right fun ⟨h,g⟩=>⟨if_neg h,g⟩
end MarkMove18
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
namespace Aster71.Swell.MarkMove18
open Biv Banner Contact
variable{a b d e h i j k l m n p q r s u v w x y N U L:ℕ}{z:Rule}{row:Lane18}
def Range(b i j m n:ℕ)(z:Rule)(P:ℕ→ℕ→ℕ→ℕ→ℕ→ Prop):Prop:=
 ∀L h x s U:ℕ,924≤h→h≤1107→i≤L→L≤j→m≤x→x≤n→(131071+h)*b≤L→
  z.Holds b L h x s U→P L h x s U
def Scope(d b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>
  if d=3 then Plan b u N L h x s U r else Plain d b u N L h x s U r)
structure Bundle where
 v:DeckRow
 o:Tiers
def Bundle.check(d b u r i j m n p:ℕ)(row:Lane18)(z:Rule)(pack:Bundle):Bool:=
 (if d=3 then BMSmall18.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
  else pack.o.test18 row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0) &&
 pack.v.check b u i j m n r pack.o.cap z
structure Info(d b u N m₀ p:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 grant:Grant18 b u m₀ p 0
 grant':Grant18 b u m₀ (p+1) 0
 fields:if d=3 then
   720*m₀+Angular18.screenRate b u≤720*N ∧
   row.hazard=2∧row.q=u∧row.s=2*max b 8-4∧row.t=2*max u 7-10
  else m₀=N∧row.q=(if d=0 then min u 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
   row.hazard=(if d=2 then 2 else 1) ∧
   (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
-- The two adjacent grants share the same rate and the same smoothness
-- requirement. Check the larger fee and the smaller available amount.
def rowTests19 (b u n p : ℕ) (row : Lane18) (e m c : ℕ) : Bool :=
 let amt:=1000000*(p+4)
 let high:=1000000*(p+1+4)
 decide (0<row.t ∧ row.t<row.s ∧ b≤42 ∧ 2*(u-3)+1≤7*row.t ∧
   0<m ∧ m<2130706433 ∧ b*((37207*37207+2*37207)*row.s)≤m*c ∧ 3*c≤49200*row.t ∧
   ((e≤1240 ∧ m*1240≤e*21000000) ∨ (1240≤e ∧ m≤21000000+(e-1240)*12133)) ∧
   ((1≤e ∧ 7766500000+118023*(e-1)≤row.price^2) ∨
    (1240≤e ∧ 89000^2+118023*(e-1240)≤row.price^2)) ∧
   720*high+rate18 b u≤720*n ∧ 10000000000000000≤amt ∧
   2379734000000*(2*(u-3)+1)^2*b≤amt ∧ u≤19)
theorem rowTests19_sound {b u n p : ℕ} {row : Lane18} {e m c : ℕ}
  (h : rowTests19 b u n p row e m c = true) :
  Lane18.Allowed b u row ∧ Grant18 b u n p 0 ∧ Grant18 b u n (p+1) 0 := by
 simp only [rowTests19,decide_eq_true_eq] at h
 obtain ⟨ht,hs,hb,hu,h₁,h₂,h₃,h₄,h₅,h₆,hf,hl,hr,hm⟩ := h
 have le : 1000000*(p+4)≤1000000*(p+1+4) := Nat.mul_le_mul_left _ (by omega)
 refine ⟨⟨ht,hs,hb,hu,e,m,c,h₁,h₂,h₃,h₄,h₅,h₆⟩,⟨?_,?_,?_,hm⟩,⟨?_,?_,?_,hm⟩⟩
 · rw [Nat.zero_add]
   exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _).trans hf
 · rw [Nat.zero_add]; exact hl
 · rw [Nat.zero_add]; exact hr
 · rw [Nat.zero_add]; exact hf
 · rw [Nat.zero_add]
   exact hl.trans le
 · rw [Nat.zero_add]
   exact hr.trans le
theorem Info.fromChecks {d b u N m₀ p : ℕ} {row : Lane18} (e m c : ℕ)
  (h : rowTests19 b u m₀ p row e m c = true)
  (hf : if d=3 then
       720*m₀+Angular18.screenRate b u≤720*N ∧
       row.hazard=2∧row.q=u∧row.s=2*max b 8-4∧row.t=2*max u 7-10
      else m₀=N∧row.q=(if d=0 then min u 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
       row.hazard=(if d=2 then 2 else 1) ∧
       (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t) :
  Info d b u N m₀ p row := by
 obtain ⟨ha,hg,hg'⟩ := rowTests19_sound h
 exact ⟨ha,hg,hg',hf⟩

theorem Info.paid{m₀:ℕ}(h:Info d b u N m₀ p row)(pack:Bundle)
  (ht:pack.check d b u r i j m n p row z=true):Scope d b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[Bundle.check,Bool.and_eq_true] at ht
 have hv:=DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
 by_cases hq:d=3
 · simp only[hq,ite_true] at he ht ⊢
   exact⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
 simp only[hq,ite_false] at he ht ⊢
 obtain⟨rfl,he⟩:=he
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he⟩
theorem Scope.joinL(h₁:Scope d b u N r i k m n z)(h₂:Scope d b u N r (k+1) j m n z):
  Scope d b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem Scope.joinN(h₁:Scope d b u N r i j m k z)(h₂:Scope d b u N r i j (k+1) n z):
  Scope d b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
end Aster71.Swell.MarkMove18
end
end
section
set_option maxRecDepth 38000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MarkMove18
open Biv Biv.TicketCost18
def Bill.charge19 (b u a w l m e r t : ℕ) (x : Bill) : Bool :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b ∧ a≤l) &&
  Biv.nEE3 (a-b) (w-u) m &&
  Tests.check (fun j => Tests.check (fun v => decide
    (fastCost4 a w (m-e*(v+t*j)) + x.gain*j ≤
      x.base + x.slope*v + fastCost4 (a-b) (w-u) (m-e*(v+t*j)-v)))
    (b+u+1)) (r+1)

theorem nEG6 : Bill.charge19 = Bill.test := by
  funext b u a w l m e r t x
  simp only [Bill.charge19,Bill.test,nEF8,fastCost4_eq]
def DeckRow.nEE9 (b u L₀ L₁ n₀ n₁ r c : ℕ) (z : Rule) (v : DeckRow) : Bool :=
  v.bill.charge19 b u v.a v.w v.l v.m v.e r v.t &&
  decide (0<z.den ∧ (L₀=131995*b ∨ 132178*b≤L₀) ∧ 132178*b≤L₁ ∧
    v.e*(L₁+v.t*n₁+178286-131995)+L₁+max (v.t*n₁) (131071*(v.a-b))≤v.m*178286) &&
  v.checkCorner b u L₀ 924 n₀ c z && v.checkCorner b u L₁ 924 n₀ c z &&
  v.checkCorner b u (max L₀ (132178*b)) 1107 n₀ c z && v.checkCorner b u L₁ 1107 n₀ c z &&
  v.checkCorner b u L₀ 924 n₁ c z && v.checkCorner b u L₁ 924 n₁ c z &&
  v.checkCorner b u (max L₀ (132178*b)) 1107 n₁ c z && v.checkCorner b u L₁ 1107 n₁ c z

theorem nEH4 : DeckRow.nEE9 = DeckRow.check := by
  funext b u i j a c r f z v
  simp only [DeckRow.nEE9,DeckRow.check,nEG6]
end Aster71.Swell.MarkMove18

end
end
