import ProximityPrize.SubmissionLower.NewTravel20
import ProximityPrize.SubmissionLower.CrossJetRewrite19
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 34000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option maxHeartbeats 36000000
section
section
/-! Common-label slant estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
noncomputable section
namespace aaa.aap.cfn
open adI aab
variable {b u g p i j:ℕ} {row:ai8}
def test (o:aiH) (row:ai8) (b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (cfA.cfE row b u a w l e p)
  (fun k=>(l-k)*bFZ.cfH b u a w (k+1))
  (ai6.initial a w b u l) l (ai5.last 6 row.q u w)
end aaa.aap.cfn
end
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 cfn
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
variable {χ:ι→ℕ} {r t:ℕ} {fee:a4v}
theorem cfC {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:ajz k) (abw:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree) (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,cfA.cfE row H.totalDegree (Raw.index H) a w l e p i y=true ∧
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
 have htest:cfA.cfE row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  exact cfA.aju htest
 refine bnF.trimmed (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    exact cfA.aju hnode
   have hh':=bFZ.cfG hφ hr hn hd hg hx hse
    (by rwa[ajn]) (by rwa[ajn]) (by rwa[ajo])
    abw h₂ h₃ hi hl hsm hs hbad
   rwa[ajn,ajo] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=ai5.ajh.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:agP.width (toE H)≤_)
 have hh:=ai5.ajq hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[ajo] at hh
 exact ai5.ajb hφ hr hn hQ h₀ hz hh
end aaa.aap.bF8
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
open cfn
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
theorem cfB {χ:I→ℕ} {fee:a4v}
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
  (hdg:(toE H).degreeOf 3=2) (hhz:row.aaN=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=cfC hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.afN _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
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
open cfn
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
def cfz (b u L h n s U r p:ℕ) (row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  cfn.test o row b u a w l e p=true ∧
  aji b u a w l m e r t L h n o.cap s U fee
def cfo (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:ai8),720*m₀+ai5.ajO b u≤720*N ∧
  ai8.anJ b u row∧ajA b u m₀ p 0∧ajA b u m₀ (p+1) 0 ∧
  cfz b u L h n s U r p row∧row.aaN=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 7-10
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => ajR (toE H) G jets (akt fam jets H)
theorem cft
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:bGe (toE H) g.d jets screen (2*max H.totalDegree 8-4) (2*max (Raw.index H) 7-10))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:cfo H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨m₀,p,row,ad3,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=ai5.regular hc' hh.full g.toMidSetup hh.aaS ad3 hG hno
 have hs:screen⊆akt fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hrun':bGe (toE H) g.d jets T row.s row.t:=by
  obtain⟨M,hreg,ht⟩:=hrun
  exact⟨M,fun z hz=>hreg z (hT hz),ht⟩
 rw[zero_add] at hv'
 exact cfB τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
end
section
/-! The fast quadratic continuation for SlideConclude19.
    The height partition follows the restricted argument in BoxSail19.
    The final degree equality is supplied by the caller. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cfm
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
def aj0(b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>cfo b u N L h x s U r)
def check(b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 cfn.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.check b u i j m n r pack.o.cap z
theorem buy{m₀:ℕ}(h:Info 3 b u N m₀ p row)(pack:Bundle)
  (ht:check b u r i j m n p row z pack=true):aj0 b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[check,Bool.and_eq_true] at ht
 have hv:=cff.cfu ht.2 hf hh hl hr hm hn hd hg
 simp only[ite_true] at he
 exact⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
theorem aj0.bHP(h₁:aj0 b u N r i k m n z)(h₂:aj0 b u N r (k+1) j m n z):
  aj0 b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem aj0.b4F(h₁:aj0 b u N r i j m k z)(h₂:aj0 b u N r i j (k+1) n z):
  aj0 b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
def cfs{k:Type} [Field k](ρ:K →+* k)(fam:Family)(b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  cfo b u W L h n s (∑i,χ i) r
def Low(b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u→H.degreeOf 3=2 →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs ρ fam b u W (altitude (131071+h) H) h (∑i,μ i)
theorem Low.glue(hl:Low b u W i L)(hr:Low b u W (L+1) j):Low b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht (by omega) hj
theorem cfv(p:aj0 b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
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
def cfp(b u q j:ℕ):Prop:=
 ∀{k E Φ:Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
  [CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:ahI k}{D:Polynomial k}{S:ajz k}
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{δ:Derivation ℤ Φ Φ},
  let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
  bF6 ρ fam D S→Raw.Rich fam (ajD E ρ fam) F H (1000000000000*q) →
  (g:bGa k fam (ajD E ρ fam))→principal φ P→Fractions φ.toRingHom →
  aeO φ P g.d δ→H.totalDegree=b→Raw.index H=u→ajh fam 132167 →
  altitude (131071+D.natDegree) H≤j →
  ¬ Multiplicity φ δ 2→ ¬ Plane.bnF.cfr φ δ (width P)→ P.degreeOf 3=2→False
theorem bIM(hb₀:8≤b)(hb₁:b≤42)
  (cost:j≤1100000000)
  (hcert:Low b u (1000000000000*q) (131962*b) j):cfp b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ hs hdeg
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 have hdeg':H.degreeOf 3=2:=by
  unfold P at hdeg
  rwa[degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hdeg
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hdeg' hh τ.floor τ.anE hi hj
 obtain⟨hG,hno⟩:=aaa.aap.bnF.cfx hr.full hdeg
 have hrun:=(cfq.cfw hr.full g hφ hf hd hdeg hb₁).resolve_right hs
 exact cft τ hr g hφ hf hd hdeg hb₀ hb₁
  (by have:=hr.full.low;omega) hG hno hrun hh hχ hmark hp cost hj
end cfm
end aaa.adI
end
end
section
/-! Variant of BoxWide19 and BoxSpeed42x19 at lower degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
/-! General graph-degree cutoff for smaller b. -/
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.bcB abm Gauge aaf
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem dco[Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=2)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:7≤H.totalDegree)(hb':H.totalDegree≤42)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤afq φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.agQ E δ P k):
  finrank E V≤(l-k)*cfH H.totalDegree (idx H) a w (k+1):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 have hl' (P) (hP:P∈V):natDegree P≤l:=(ag5.mp (hv hP)).1
 by_cases hv':∃P∈V,P≠0
 · obtain⟨P,hP,hz,hdiv⟩:=common hk (show l<2130706433 by omega) hl' hv'
   have hu':=hbad P hP hz
   unfold agQ at hu'
   push Not at hu'
   obtain⟨f,hf',he,hm,i,hi⟩:=hu'
   obtain⟨hir,hm',_⟩:=good hz hf'
   letI:Fact (Irreducible f):=⟨hir⟩
   have hd':δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
   have ht':Transcendental (base φ 2) (f.coeff i):=fun ha'=>
    hi (agV hp hf hn hd (by omega:H.totalDegree<2130706433)
     (ag7 hf hz hf' (hv hP) i) (agX hf') (by nlinarith) ha' hd')
   have ht₂:k<(f^(k+1)).natDegree:=by
    rw[natDegree_pow]
    have h₀:0<f.natDegree:=Irreducible.natDegree_pos hir
    nlinarith
   refine(c6L (Q:=face φ a w) ht₂ hl' (hdiv f hf' hm)
    (fun P hP=>(ag5.mp (hv hP)).2)).trans (Nat.mul_le_mul_left _ ?_)
   exact dcs hp hf hn hd hg hx hs hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end aaa.aab.bFZ
end
/-! Pad only the speed42 upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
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
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
open aaf
namespace cfq
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => ajR P G₂ J₀ I₀
theorem dcn
  (hp:Full fam J₀ P b u I₀)(g:bGa k fam J₀)
  (hφ:principal φ P)(hf:Fractions φ.toRingHom)
  (hd:aeO φ P g.d δ₀)(hdg:P.degreeOf 3=2)
  (hh:b≤42):
  bGe P g.d J₀ screen (2*max (max b 8) (min 42 (u-2))-4) (2*max u 7-10)∨Plane.bnF.cfr φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  afh hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:abo Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.bnF.dcr hφ hf hn hd hdg (b:=max (max b 8) (min 42 (u-2)))
   (u:=max u 7) (hp.degree.le.trans (by omega)) (by omega) (by omega)
   (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
 · have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (bGe.c7a (g.afc (hs.trans hp.inside)) (fun z hz=>hp.afN z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
end cfq
end aaa.aap
end
end
section
/-! Variant of BoxBroadCore19 with a strict gap in both speeds. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 cfn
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
variable {χ:ι→ℕ} {r t:ℕ} {fee:a4v}
theorem dcq {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:ajz k) (abw:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb:7≤H.totalDegree) (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,cfA.cfE row H.totalDegree (Raw.index H) a w l e p i y=true ∧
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
 have htest:cfA.cfE row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  exact cfA.aju htest
 refine bnF.trimmed (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    exact cfA.aju hnode
   have hh':=bFZ.dco hφ hr hn hd hg hx hse
    (by rwa[ajn]) (by rwa[ajn]) (by rwa[ajo])
    abw h₂ h₃ hi hl hsm hs hbad
   rwa[ajn,ajo] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=ai5.ajh.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:agP.width (toE H)≤_)
 have hh:=ai5.ajq hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[ajo] at hh
 exact ai5.ajb hφ hr hn hQ h₀ hz hh
end aaa.aap.bF8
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
open cfn
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
theorem dcp {χ:I→ℕ} {fee:a4v}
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
  (hdg:(toE H).degreeOf 3=2) (hhz:row.aaN=2)
  (hbl:7≤H.totalDegree) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=dcq hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.afN _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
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
open cfn
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
def dck (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:ai8),720*m₀+ai5.ajO b u≤720*N ∧
  ai8.anJ b u row∧ajA b u m₀ p 0∧ajA b u m₀ (p+1) 0 ∧
  cfz b u L h n s U r p row∧row.aaN=2∧row.q=u ∧
  row.s=2*max (max b 8) (min 42 (u-2))-4∧row.t=2*max u 7-10
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => ajR (toE H) G jets (akt fam jets H)
theorem dcm
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:7≤H.totalDegree) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:bGe (toE H) g.d jets screen (2*max (max H.totalDegree 8) (min 42 (Raw.index H-2))-4) (2*max (Raw.index H) 7-10))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:dck H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨m₀,p,row,ad3,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=ai5.regular hc' hh.full g.toMidSetup hh.aaS ad3 hG hno
 have hs:screen⊆akt fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hrun':bGe (toE H) g.d jets T row.s row.t:=by
  obtain⟨M,hreg,ht⟩:=hrun
  exact⟨M,fun z hz=>hreg z (hT hz),ht⟩
 rw[zero_add] at hv'
 exact dcp τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
end
section
/-! The fast quadratic continuation for SlideConclude19.
    The height partition follows the restricted argument in BoxSail19.
    The final degree equality is supplied by the caller. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cfm.Pad
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
def aj0(b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>dck b u N L h x s U r)
def check(b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 cfn.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.check b u i j m n r pack.o.cap z
structure dcj(b u N m₀ p:ℕ) (row:ai8):Prop where
 ok:ai8.anJ b u row
 dcl:ajA b u m₀ p 0
 grant':ajA b u m₀ (p+1) 0
 fields:
   720*m₀+ai5.ajO b u≤720*N ∧
   row.aaN=2∧row.q=u∧row.s=2*max (max b 8) (min 42 (u-2))-4∧row.t=2*max u 7-10
theorem buy{m₀:ℕ}(h:dcj b u N m₀ p row)(pack:Bundle)
  (ht:check b u r i j m n p row z pack=true):aj0 b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[check,Bool.and_eq_true] at ht
 have hv:=cff.cfu ht.2 hf hh hl hr hm hn hd hg
 exact⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
theorem aj0.bHP(h₁:aj0 b u N r i k m n z)(h₂:aj0 b u N r (k+1) j m n z):
  aj0 b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem aj0.b4F(h₁:aj0 b u N r i j m k z)(h₂:aj0 b u N r i j (k+1) n z):
  aj0 b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
def cfs{k:Type} [Field k](ρ:K →+* k)(fam:Family)(b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  dck b u W L h n s (∑i,χ i) r
def Low(b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u→H.degreeOf 3=2 →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs ρ fam b u W (altitude (131071+h) H) h (∑i,μ i)
theorem Low.glue(hl:Low b u W i L)(hr:Low b u W (L+1) j):Low b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht (by omega) hj
theorem cfv(p:aj0 b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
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
theorem bIM(hb₀:7≤b)(hb₁:b≤42)
  (cost:j≤1100000000)
  (hcert:Low b u (1000000000000*q) (131962*b) j):cfp b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ hs hdeg
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 have hdeg':H.degreeOf 3=2:=by
  unfold P at hdeg
  rwa[degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hdeg
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hdeg' hh τ.floor τ.anE hi hj
 obtain⟨hG,hno⟩:=aaa.aap.bnF.cfx hr.full hdeg
 have hrun:=(cfq.dcn hr.full g hφ hf hd hdeg hb₁).resolve_right hs
 exact dcm τ hr g hφ hf hd hdeg hb₀ hb₁
  (by have:=hr.full.low;omega) hG hno hrun hh hχ hmark hp cost hj
end cfm.Pad
end aaa.adI
end
end
section
/-! A quadratic majorant for the six local orders of SixEnergy18.
    The price comes from SixRate18.Pitch. Degrees at or above the supplied
    threshold are certified by checking three coefficients of a polynomial. -/
namespace aaa.bF1.bGQ
open Finset
namespace dcv
def mass(a b p o f g:ℕ):=a+b+2*p+o+3*f+g
def variance(b p o f g:ℕ):=
 (b+p+o+f+g)^2+(p+f)^2+(o+g)^2+f^2+g^2
private theorem dcx(T w n B P O F G x y q r s l:ℕ):
  4*w*T*(n*x+B*y+P*q+O*r+F*s+G*l) ≤
   4*w^2*(x*(x-1)+y^2+q^2+s^2+r^2+l^2) +
    ((w+T*n)^2+T^2*(B^2+P^2+O^2+F^2+G^2)):=by
 have hh:x*(x-1)+x=x^2:=by cases x<;>simp<;>ring
 have h:=add_le_add (two_mul_le_add_sq (2*w*x) (w+T*n))
  (add_le_add (two_mul_le_add_sq (2*w*y) (T*B))
   (add_le_add (two_mul_le_add_sq (2*w*q) (T*P))
    (add_le_add (two_mul_le_add_sq (2*w*r) (T*O))
     (add_le_add (two_mul_le_add_sq (2*w*s) (T*F)) (two_mul_le_add_sq (2*w*l) (T*G))))))
 apply Nat.le_of_add_le_add_right (b:=4*w^2*x)
 convert h using 1
 · ring
 · rw[show 4*w^2*(x*(x-1)+y^2+q^2+s^2+r^2+l^2) +
     ((w+T*n)^2+T^2*(B^2+P^2+O^2+F^2+G^2))+4*w^2*x =
     4*w^2*((x*(x-1)+x)+y^2+q^2+s^2+r^2+l^2) +
     ((w+T*n)^2+T^2*(B^2+P^2+O^2+F^2+G^2)) by ring,hh]
   ring
def dcu(D n V w c t:ℕ):Prop:=
 0<w ∧
 4*w^2*D+4*262144*(n^2+V)≤8*w*c ∧
 4*w^2*D*(2*t+1)+262144*(4*n*(w+2*t*n)+8*t*V)≤8*w*c*(2*t+1) ∧
 4*w^2*(D*(t+1)*t)+262144*((w+2*t*n)^2+(2*t)^2*V)≤4*w*(2*t)*(c*(t+1))
instance (D n V w c t:ℕ):Decidable (dcu D n V w c t):=by unfold dcu;infer_instance
theorem dcw{a b p o f g w c t D d:ℕ}
  (hc:dcu D (mass a b p o f g) (variance b p o f g) w c t)
  (hd:2≤d)(ht:t+1≤d):∃u r v z,c2O D d a b p o f g w c u r v z:=by
 let n:=mass a b p o f g
 let V:=variance b p o f g
 have hw:=hc.1
 obtain⟨k,hk⟩:=Nat.exists_eq_add_of_le ht
 have he:d=t+k+1:=by omega
 have hu:0<t+k:=by omega
 let T:=2*(t+k)
 refine⟨4*w^2,0,(w+T*n)^2+T^2*V,4*w*T,?_,?_,?_,?_⟩
 · unfold T;positivity
 · rw[show 2*d-2=T by unfold T;omega];exact le_of_eq (by ring)
 · rw[he,Nat.add_sub_cancel]
   have h:=add_le_add hc.2.2.2
    (add_le_add (Nat.mul_le_mul_left k hc.2.2.1) (Nat.mul_le_mul_left (k^2) hc.2.1))
   unfold T n V
   convert h using 1<;>ring
 intro x _ y _ hxy _ q hq r hr s hs l hl
 obtain⟨y₁,hy⟩:=Nat.exists_eq_add_of_le hxy
 obtain⟨q₁,hq⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hq).1
 obtain⟨r₁,hr⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hr).1
 obtain⟨s₁,hs⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hs).1
 obtain⟨l₁,hl⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hl).1
 have hZ:=dcx T w n (b+p+o+f+g) (p+f) (o+g) f g x y₁ q₁ r₁ s₁ l₁
 simp only[zero_mul,add_zero,density,c5K.density,hl,hs,hr,hq,hy,Nat.add_sub_cancel_left]
 convert hZ using 1
 · unfold n mass;ring
 · rfl
end dcv
end aaa.bF1.bGQ
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.c2Q
open Finset
-- This specializes the moment argument from the Harvest18 contributors to weights nine and ten.
def dbU(m:ℕ)(g:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then g (x.1+11*x.2.1+66*x.2.2) else 0
def dbV:List Tri:=[(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),(0,3,0),(0,3,1),(0,4,0),(0,5,0),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,3,0),(1,3,1),(1,4,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(2,4,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,2,0),(3,2,1),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,1,0),(4,1,1),(4,2,0),(4,3,0),(5,0,0),(5,0,1),(5,1,0),(5,1,1),(5,2,0),(6,0,0),(6,0,1),(6,1,0),(6,2,0),(7,0,0),(7,0,1),(7,1,0),(8,0,0),(8,1,0),(9,0,0),(10,0,0)]
theorem dbS{x:Tri}(hx:wt x≤10):x∈dbV:=by
 rcases x with ⟨a,b,c⟩
 change a+2*b+3*c≤10 at hx
 have ha:a≤10:=by omega
 have hb:b≤5:=by omega
 have hc:c≤3:=by omega
 interval_cases a<;>interval_cases b<;>interval_cases c<;>first | decide | omega
def c9T(T:Tri→ℕ→ℤ)(u k n ajE:ℕ):Bool:=
 dbV.all fun v=>if wt v=u∧n≤size v then
  dbV.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (dbU (u-ajE) (T v))=(if x=v then 4 else 0))
   else true
  else true
theorem dbT{T:Tri→ℕ→ℤ}{u k n r:ℕ}(hu:u≤10)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:c9T T u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨dbU (u-r) (T v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (dbS (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (dbS (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem daa[CharP k 2130706433]{h:Poly}
  {T:Tri→ℕ→ℤ}{l:ℕ}(hu:u≤10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:c9T T u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=dbT hu h₀ hn hr
 have h₁:=c6r (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
end aaa.adI.c2Q
end
end
section
namespace aaa.adI.c2Q
def dbb(w x y:ℕ):ℤ:=
 let i:=if y<200 then ((0x70a8000000000000000000000000000000000000000000000000000000000000000000000000000d800000000000001d2c4000000000003d5e8cc91000000000000000000000000000000000000000000000000000000395600000000000078b9118000000000fd8a5364c60000020b34e74a8e1214000000000000000006e00000000000000ed6a100000000001f30486890000000406498e141a2000084d141e2c3c506070daa93e5c80b0e10101:ℕ) >>> (7*y))%128 else 0
 let v:=(x >>> (w*i))%(1 <<< w)
 if v%2=0 then Int.ofNat (v/2) else -(Int.ofNat (v/2))
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def da7:Tri→ℕ→ℤ
 | (0,2,2),y=>dbb 10 0x20000000002419000000200002000060000241902008080080600006019080201201806019104501206806041260680e04138038384e038400b4400 y
 | (0,5,0),y=>dbb 8 0x911090909000909092121211911190019513921291931117141113931693909593939390071009100 y
 | (1,0,3),y=>dbb 10 0x2400000090002100000024000240008409000210240908409084091442108421144211442128451144a1144a1284a1464a146519705c1706a1f0400 y
 | (1,3,1),y=>dbb 12 0x200000000000110610000100480180400180700180090510600780f80780b00480700291501501e81080c80181212d02682781380c14983181480495e81f8429540381000e11000 y
 | (2,1,2),y=>dbb 14 0x64000000002100440a9000000900c401100e4019028405100c410100e4051032406903c40910844169038411108441510a841e115042310a444810d0462111c454923c47112064a114364e0149857a19d84000 y
 | (2,4,0),y=>dbb 13 0x10000000000000001840000190000064010019020006403207901480c407002900801240520a9014804413003903883c44d205001c01c01a22c909400243b23410c409a51f20714d09f872a2000 y
 | (3,2,1),y=>dbb 15 0x2000000000021005205440000020009000c0020003000000044010819100e0028006800a0009000c00d881a102c0058007800c003020604430828003400484090889105c00204484889100e02304ea888c13b827e067608000 y
 | (4,0,2),y=>dbb 13 0x880000000110048124000009010804405201903080e4052091014810411205905481e42820f105083442d21090e485a46521910f48c244d24011948f44bc24f12d89c055729a1620bf072a2000 y
 | (4,3,0),y=>dbb 15 0x800000000000000000404000001900500064014001900e0006400c81190000002405c000900800124068814900e001c00a4000902320644360819001d000600bc872105900184354879903f01ce4ccc8541348269064188000 y
 | (5,1,1),y=>dbb 15 0x2200000000021004203c4000001000100060004001800a200a40148151004000e00040038008200640f0819900a0014003c8019042207243b0805000720b24114882101120b244dc88c907722924d3c8c4138027e063288000 y
 | (6,2,0),y=>dbb 15 0x50000000000000000036400000090040002401000090090002400480e10020004004400100070006406080f100e001c0074002001b204242e88140019000a407c85f1041001442f8861902301884b4485412d825e860588000 y
 | (7,0,1),y=>dbb 13 0x4800000000900480c4000000004800001200001080440220510048024042009014806410207101080840b2031050824438205103083c418221105884445122610c48b64cc23813809f861c2000 y
 | (8,1,0),y=>dbb 13 0x4000000000000001240000000040000010000008000000004900400200400080080000082049010008007001002081243e205001c00640821f104000643e21f101c07c4f521c13d49f86d02000 y
 | (10,0,0),y=>dbb 10 0x90000000000000000000000009000000000000000024090000000000024090e4000000902439000090e4390243938439384e1a8400 y
 | _,_=>0
theorem dax:c9T da7 10 3 4 1=true :=Kq
def da8:Tri→ℕ→ℤ
 | (10,0,0),y=>dbb 4 0x999999999999999999999999999999999999999999999999999990 y
 | _,_=>0
theorem daH:c9T da8 10 9 10 1=true :=Kq
def da6:Tri→ℕ→ℤ
 | (8,1,0),y=>dbb 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem dan:c9T da6 10 0 9 9=true :=Kq
def da9:Tri→ℕ→ℤ
 | (7,1,0),y=>dbb 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem daM:c9T da9 9 0 8 8=true :=Kq
def da5:Tri→ℕ→ℤ
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem dah:c9T da5 10 0 10 10=true :=Kq
def dba:Tri→ℕ→ℤ
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem daN:c9T dba 9 0 9 9=true :=Kq
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbc:Tri→ℕ→ℤ
 | (0,5,0),y=>dbb 11 0x90000440c8210521040000802000004821042104288790300600c011072184448b1080060088511723a4b0858042264749b1060304d8a010e27e5c09c17e2fc790800 y
 | (1,3,1),y=>dbb 10 0x2408084080801010040000110c4110a41010420180600c449224311043008480284a138441044a0281413c4f1000c8784f1144f08c439621c170000f0000 y
 | (2,1,2),y=>dbb 12 0x80000280100000400180a80000080200100380180900500200c00180300780480a80601500d80600901200c01700f02800f01402301902a81e02583c02d03483f05e85406207e0b40000 y
 | (2,4,0),y=>dbb 14 0x44021010405101840a102441010020010002402102040a104e4141050421100c000902440c107241e10d4432100a00c108a425911444311ae40a10aa455115448490b4464129449d91c04bd14444d914d056818524000 y
 | (3,2,1),y=>dbb 14 0x18008004001800e003c02a0004402100a40000100080048016006403800184049000006006001e01080460030400005401e013805402a800a106405001680be003c05a032a0d201500dc86900e007001d40d5c0000 y
 | (4,0,2),y=>dbb 12 0x80000200100000380180900080100280180400200900580280c00300480900600c00781600f00900c01500f01a01202a81401902801e02f82582d04383483f0498690620700900ca8000 y
 | (4,3,0),y=>dbb 13 0x5203104082241220d105c818402000802081442021110f887843a222901001842d218117c8bc48a23f1030878480240130896e4dc2231280a084fa29892f8a765a42c315e8bf06293341a80ea87de2000 y
 | (5,1,1),y=>dbb 15 0x8001800a00160030012002100cc000880110020008005000b003e007800e804800062006006c00f005500a8031805d0000004801b003600ef01c8076001400820244046010c0096029409d812c017a056a12b418805080b4025f80000 y
 | (6,2,0),y=>dbb 12 0x210210610610610610590e00080000410410c10c11291211190610000611211211e91e11c11a10811812b12a93012e10a11e13714614412814395a14b14617016910e18c13816c1348000 y
 | (7,0,1),y=>dbb 13 0x10008010008004006002c0400000000008004008004005802a014018000000600c006007c03c044020001002002901401500a00a000a00c80d006405c80f00f00dc06902301ea19c08c07003f03480000 y
 | (8,1,0),y=>dbb 12 0x90090190190190000000c80000000110110310310310310310780000190490490610610280280210610910910290291e00790c10790791680f10c90f00f01190785400004983f0d20000 y
 | (10,0,0),y=>dbb 10 0x80203000000000000000002008020300000000000020080c03000000020080c0302a000020300c0a8020302a0a80c0a8700a8701c0fc000 y
 | _,_=>0
theorem daA:c9T dbc 10 4 5 1=true:=by decide+kernel
def dbd:Tri→ℕ→ℤ
 | (8,1,0),y=>dbb 10 0x4419084210a4290c4310c4390c44114451184611c47118479244912a4a9304a1304e1385013c51950541545816c5c17e641b4400 y
 | (10,0,0),y=>dbb 10 0x241106419084210a4290a43108431104411445118461124611e479244912a481284c1304e1324f146519485516058970601a2400 y
 | _,_=>0
theorem daC:c9T dbd 10 5 9 2=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbf:Tri→ℕ→ℤ
 | (0,3,1),y=>if y=99 then 4 else 0
 | (1,1,2),y=>if y=144 then 4 else 0
 | (1,4,0),y=>if y=45 then -4 else 0
 | (2,2,1),y=>if y=90 then -4 else 0
 | (3,0,2),y=>if y=135 then -4 else 0
 | (3,3,0),y=>if y=36 then 4 else 0
 | (4,1,1),y=>if y=81 then 4 else 0
 | (5,2,0),y=>if y=27 then -4 else 0
 | (6,0,1),y=>if y=72 then -4 else 0
 | (7,1,0),y=>if y=18 then 4 else 0
 | (9,0,0),y=>if y=9 then -4 else 0
 | _,_=>0
theorem da3:c9T dbf 9 9 4 0=true:=by decide+kernel
def dbe:Tri→ℕ→ℤ
 | (8,1,0),y=>dbb 7 0x410306102050a143060e0818408142860c1838308142860c1c3840a183070e202860e1c4060e204071024409122800 y
 | (10,0,0),y=>dbb 7 0x82040c18408102850c0410306102050a1430206102050a1830308142860c1c2050c183850c1c3860e20388102400 y
 | _,_=>0
theorem daG:c9T dbe 10 8 9 1=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbg:Tri→ℕ→ℤ
 | (0,2,2),y=>dbb 12 0x90000190000080100000090290110290000210200210410910390290300900a10b90e90310b81991110290e0291029390221400240e10000 y
 | (0,5,0),y=>dbb 10 0x200002400000000200000009044000200008021044000202010400100200c4402c0402c12090000 y
 | (1,0,3),y=>dbb 12 0x80000200080000180000080280100380100780300200400a80500a80481100a00d81980d81601c01e82e81b03983604786005208a0b40000 y
 | (1,3,1),y=>dbb 14 0x44000008400000000200044019012402100e400000800400184081034405100a00600880141046409900c02980a040c10b003100a8431032c01c03800fc0b400000 y
 | (2,1,2),y=>dbb 14 0x2000000800100040050002001000c0018014003003800b80100060038009005e01380f000f005402c808a05300a403b81ec06c018409904e80d805c81d40f780000 y
 | (2,4,0),y=>dbb 13 0x1000000000000080000000000010000016000000400000b0020058000039000002c07001601c805007009c01c819013812808d04a04803840000 y
 | (3,2,1),y=>dbb 15 0xc800000a2000000000500022008403c803100d2000000000a0010203040bc8081009003c025801e1038204e40480618080204442dc078008821c80f280480448090038400000 y
 | (4,0,2),y=>dbb 13 0x100000100020010020000002005001001c0060100050010010015005806402403300a007006e02402480e408c07a03101f0130108076050036032a0000 y
 | (4,3,0),y=>dbb 14 0x80000000000000200000000000008000003600000000000018002003600000b80000018022803602e003002281c002e00fc07004280c404281ce0e100000 y
 | (5,1,1),y=>dbb 15 0x480000042000000000300000002401480110052000000000600042010404880310060024015000a1015201e40300388030201441900470034210408d002c0288051021c00000 y
 | (6,2,0),y=>dbb 14 0x2000000000000000000000000000200000140000000000000600080140000068000000600c001401a000c00c00d201a005403482a005402a00fc09d80000 y
 | (7,0,1),y=>dbb 12 0x80000000000000000000080100000000000000100180700000000100180980000180980c00180c02e80c0360360b40000 y
 | (8,1,0),y=>dbb 12 0x80000000000000000080000600000000100080600000100900600180902b80c02b8360b40000 y
 | (10,0,0),y=>dbb 9 0x1000000000008000001008000208008201024000 y
 | _,_=>0
theorem dav:c9T dbg 10 2 4 2=true:=by decide+kernel
def dbh:Tri→ℕ→ℤ
 | (4,3,0),y=>dbb 14 0x28012006001a0098009403801f00f005e01c8077001105502480c8045404c045018e079c1380a203300c184d4174096c0000 y
 | (5,1,1),y=>dbb 12 0x90000310000050090250110410000b502103d0b90510bd0910e12090c51c12313f14293f17e1bd1000 y
 | (6,2,0),y=>dbb 14 0x140090030011004c004401c00f007803300e4064000902a014006802cc024024410704700a406102b8076038a11709480000 y
 | (7,0,1),y=>dbb 11 0x40080200680c00a010000100080901e809018064100110220103e82c082104b08e91d29c688800 y
 | (8,1,0),y=>dbb 12 0x80000000000000000080000600000000100080600000100900600180902b80c02b8360b40000 y
 | (10,0,0),y=>dbb 9 0x1000000000008000001008000208008201024000 y
 | _,_=>0
theorem daw:c9T dbh 10 2 7 3=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbi:Tri→ℕ→ℤ
 | (2,4,0),y=>dbb 10 0x80401008018020200002002408060200e030160400804800028140501e060280700a0682a098320983a078321183c1183c14064148621c07e2308c2d0d2000 y
 | (3,2,1),y=>dbb 12 0x80090110190310390310810711090100000090210490510a10a10911310180190490610c10c11691590000610d10e11911812a10510f11b91b92d10f11e13193011f93495093815415a1871000 y
 | (4,0,2),y=>dbb 9 0x480012000c8240019048c412090c82432091886412310c864621918864a231188c4a231288c4f251289e4a2793c9e5527954aa5c2e170c86d200 y
 | (4,3,0),y=>dbb 10 0x40180c0301002804021184f100028180602207020040000790e0903a0d0380a01e00030130601403c07810590781e05a050a0258680e0d22300e380382a000000 y
 | (5,1,1),y=>dbb 13 0x4804406203104881e40c2121070896400002103081841b20c10e086042822d101882442721211108784782349060860458228121c8f04d821e119094a49627511e096851427e1348a4c5ab2a81700bf06d02000 y
 | (6,2,0),y=>dbb 12 0x180180300300100080000c10d92b90080300600600580500490610792410480900a80a00180001991c90c00f00900781211514a11400f00790a94111680003313810a82a18891c17e16c1f79000 y
 | (7,0,1),y=>dbb 12 0x90090190190410390310810691090000110310310690610d10b90a11510190490990911090f11c91990610c11591412111e13410f11912892593991e12d14413f13494996995417017e1b41000 y
 | (8,1,0),y=>dbb 12 0x80080100100110110110a10a12090000100200200080080810810811e10180300200200610611b91b90400380410411911914410500211691694110001413e13e11193b18513818197e1f01000 y
 | (10,0,0),y=>dbb 10 0x2409024290a4790000000000024090a4290a47900000024090a4291e479000090a4291e479464090a4791e5190a479465191e5198c5198c631fc400 y
 | _,_=>0
theorem daB:c9T dbi 10 5 6 1=true:=by decide+kernel
def dbj:Tri→ℕ→ℤ
 | (6,2,0),y=>dbb 9 0x10000484442291c904926134a2410090c88472412c984d2890006462392c9850289088c4a25940a256229289e502b1249e552b138aa5c2a170b663200 y
 | (7,0,1),y=>dbb 7 0x4892224889324449922848913244c9142648a1326509942654a142854a152858a952c54b162c5cb172e60c18326880 y
 | (8,1,0),y=>dbb 10 0x200006419104411e4791e4c13051900019104411e479304c130519064411e479304c14651910479304c1465196047930519465813051960581465817e5817e5f9a0400 y
 | (10,0,0),y=>dbb 9 0x48243219188c46251289e400090c864623128944a27904864623128944f2790c8c4a2513c9e55231289e4f2a9289e552a93caa5c2a970b864200 y
 | _,_=>0
theorem daF:c9T dbj 10 7 8 1=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbk:Tri→ℕ→ℤ
 | (0,3,1),y=>dbb 10 0x2000080080241000008080100c01018020060301c0401e0302a060220f0240c83a110620e86c1b0802a08c380fc000 y
 | (1,1,2),y=>dbb 11 0x48000520440004100002410811072064488510320c43c849152184a8861122484609711e2505189913c2965e0b497e3507f0800 y
 | (1,4,0),y=>dbb 11 0x800008004000020012040240200c00805c0400601a0780801d0180980d82407a08c1704008a1781b0720d01c85407e1a4360000 y
 | (2,2,1),y=>dbb 13 0x108044032081008002001200001480841820a100c000009203106c830451200002484841e22b903484c46722e90c08d84f323f13f0a3062e2000 y
 | (3,0,2),y=>dbb 12 0x90000210110000390090110290190410210910590310490910610c10791610910c11510f11a11411912811e12592d14393f1499621901000 y
 | (3,3,0),y=>dbb 12 0x280000800280000100110280a00500d00501300600700f01f81201a80b01201e02703a02201c04404404902607105583009303f08c0300000 y
 | (4,1,1),y=>dbb 14 0x44000014402900640c10040009010402102240510644121006406104840c1080418112640c105a433109c455109243b11d2460915048113a84a813f0534184c4000 y
 | (5,2,0),y=>dbb 12 0x200000600200000210090200800400a00400a80200600c01800e01080600611801e02701680203402f02000a04f82a02115401511c0901000 y
 | (6,0,1),y=>dbb 12 0x90000210110090410000090210110390210910690190310790510c10911990610991390f11e90f91712a92392113015313f15b1701bd1000 y
 | (7,1,0),y=>dbb 11 0x40000300200002100002010010050040080110300c030038050000588600f0200200911a028010871240021508a84e2707f0800 y
 | (9,0,0),y=>dbb 9 0x9000000000000001209000000000048246200000241231000246231048c5523154aa78200 y
 | _,_=>0
theorem daU:c9T dbk 9 3 4 1=true:=by decide+kernel
def dbl:Tri→ℕ→ℤ
 | (3,3,0),y=>dbb 7 0x8202040900658b9206101010448b150a141012a5cc06080031a0a0029a0220b87203080 y
 | (4,1,1),y=>dbb 10 0x9064110a4191443908469044211043116441244710c4491e4612647938461204c1284e9284c9464f13c52160551625c190400 y
 | (5,2,0),y=>dbb 11 0x10020040088190c21c440911030080040000a218474901060060188411b23c4e88300422c4649c1000284c89b10f2605749515b2a8640800 y
 | (6,0,1),y=>dbb 10 0x904411084191043108459044210e43114441204690c4491c4612447934461204b9284e1284c9444f13c5215e551625c190400 y
 | (7,1,0),y=>dbb 11 0x80100200c8190e21c438919020040088110d21a488911030024308612124250c8000b240480a110a23e504a091e2805c89f9712e06d0800 y
 | (9,0,0),y=>dbb 9 0x120910884425100000120910884a25100024422128945420910944a2a11094542a128a8632a18cc678200 y
 | _,_=>0
theorem daY:c9T dbl 9 5 6 1=true:=by decide+kernel
def dbm:Tri→ℕ→ℤ
 | (9,0,0),y=>dbb 4 0x888888888888888888888888888888888888888880 y
 | _,_=>0
theorem da2:c9T dbm 9 8 9 1=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbn:Tri→ℕ→ℤ
 | (0,2,2),y=>dbb 11 0x80100000000901206010018012064000280a0080088511500e0488b11a03c4948b94f30e61c800 y
 | (0,5,0),y=>dbb 8 0x80009000000000809190000191921005921219121919100 y
 | (1,0,3),y=>dbb 10 0x90440900011020190e4310c43100029204a11e4693e5292c4f1945893071184611b4400 y
 | (1,3,1),y=>dbb 12 0x110000000000090090410210390000000290711010710611091891d10c13692d12716c13c1901b41000 y
 | (2,1,2),y=>dbb 13 0x800800000000190048060070020008812400002803401200720e106c010025220109809247221a13c0a8861c2000 y
 | (2,4,0),y=>dbb 11 0x100000c80000000000000032184000000c2184648002c2324a4af929332784800 y
 | (3,2,1),y=>dbb 13 0x480000000000000000032011018800000000001882840c209903084444321311088d44a026613d0ba87842000 y
 | (4,0,2),y=>dbb 11 0x900000000000012064000000000240c849000064248a90322a49c8a9512a2784800 y
 | (4,3,0),y=>dbb 12 0x90000000000000000090390000000210390d10000c10d1231291231691e11000 y
 | (5,1,1),y=>dbb 13 0x480000000000000044022041000008412208101883c45221611f096861c2000 y
 | (6,2,0),y=>dbb 12 0x90000000000090490000190491590b91593199d9000 y
 | (7,0,1),y=>dbb 10 0x90000002411000111841124491b4400 y
 | (8,1,0),y=>dbb 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>dbb 7 0x4801226480 y
 | _,_=>0
theorem daq:c9T dbn 10 1 4 3=true:=by decide+kernel
def dbo:Tri→ℕ→ℤ
 | (4,3,0),y=>dbb 8 0x911090908001830385870111921110910103050682929291108283860413121003058805129002878510940703938a800a060f000 y
 | (5,1,1),y=>dbb 10 0x8060100a0181403808068120a804020100301604024070140b00c0481e06026078380b818080300a03a0c0500a0321183c1483c12060150541887e1c080240b4000 y
 | (6,2,0),y=>dbb 11 0x11022044080180c01c0401102508400c821012000280601d04008c200062064180401b03c0e81f0062080580c838078198000140640d83200f0601743102a0b62682a098120384000 y
 | (7,0,1),y=>dbb 10 0x80401008018100300805810090040200e0301404020068140a00c0481c06024078340b0180802e0a0380c04c0a0321103c1403c1205e150541887c1c080240b4000 y
 | (8,1,0),y=>dbb 12 0x90090090180180700700701181182280110110100100680681101101102200190080600601081082182180000581001002102103a00500f82082083980f02003903901f83885b03805a85a0870000 y
 | (10,0,0),y=>dbb 10 0x20080802008050140a000000020080802014050140a0000080802014050280a00202014050280a046020140a028118140a0461182811870118701c0a8000 y
 | _,_=>0
theorem daE:c9T dbo 10 6 7 1=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbp:Tri→ℕ→ℤ
 | (2,4,0),y=>dbb 11 0x4410811082044080000300842c8511020c4548110322a49c8d11f20c45c9013729c4ac8f95a2c45a8949a82fc550f71623f8640800 y
 | (3,2,1),y=>dbb 14 0x1001c012003c02a007c01700e0008403402900ac058011409e01dc00a01300a302340f102f417001a80e7064414b07c014b07fc30309dc2d10e8c4f314205cc1f80b2e0000 y
 | (4,0,2),y=>dbb 11 0xc00c0000700002c078190100080500b02207c1483b0280140582b0a619c5881405617c4390102e26c9995b13665d739c1702fc7de800 y
 | (4,3,0),y=>dbb 14 0x20011000001000c007002401400080019006401101c00d006c0270000004900600a00a803901ac008100602180e008f002c42b82280b200540a805e808c06e41a40ee80000 y
 | (5,1,1),y=>dbb 14 0x400200160040034008001400d0004405003c00d006801200b001c002001a00d4029010602d016002a0124077016407601c4095033409603800f5047c16c05401f809480000 y
 | (6,2,0),y=>dbb 15 0x18001001c00340190031005e01e0001000500420074033006301f003c400700320142026c0ba816b05c0013806c81ff03e60f5008f828109ce132418b85e1144a1c005e80dc830cc0000 y
 | (7,0,1),y=>dbb 11 0x100200c01007008008030000060240380e01205c0680601e0780b02202a0a80d0290820b81c0420a21a82387e0fc2106209a1f83f0000 y
 | (8,1,0),y=>dbb 14 0x2000800a0020020006801600f0000001801a005804000d809001e800c00a807201880d602e8188011009a051811e08200de06582da0a282220d9856a118064a1f80ccc0000 y
 | (10,0,0),y=>dbb 12 0x200200800601801200e02800000601601203002606805200c02405a04a09a07e11003c07a0f60ce1680b61322121c21aa2763c63484605b08dc000 y
 | _,_=>0
theorem daz:c9T dbp 10 3 6 2=true:=by decide+kernel
def dbq:Tri→ℕ→ℤ
 | (0,3,1),y=>dbb 9 0x120908824220900064722918864223130a24b23958b257269b4c24b3f954f040000 y
 | (1,1,2),y=>dbb 12 0x80080180100380280000180480380780580e80300780f80c01600d01582581e02202f84c04605b07e0d20000 y
 | (1,4,0),y=>dbb 11 0x8800000000100000320440c800040000440490320a0100880c20a08008800040150150540fc3f0000 y
 | (2,2,1),y=>dbb 13 0x10011008804402001001000440220310040040200020020800002213001080c42a01500188540c301503481c02a00000 y
 | (3,0,2),y=>dbb 12 0x80100100200200090100280300580500a00100580a80a01100801081b81901802583a8348498620a80000 y
 | (3,3,0),y=>dbb 13 0x3200000000000a00000108064032000028000032006100c82600a019003082605f01900600be10a04604283103480000 y
 | (4,1,1),y=>dbb 13 0x100090048024000018008002401201900800a01a0010010802003013000880202701880040620bb01883641c02a00000 y
 | (5,2,0),y=>dbb 13 0x12000000000006000000480240120000180000270021004818006013801081804401380440880e003103802682f40000 y
 | (6,0,1),y=>dbb 11 0x8000000000000100401800000002008050000040280700201c0b8070380702a0000 y
 | (7,1,0),y=>dbb 11 0x4000000000000000100002c0000000400405800004040058030201140a8450a83f0000 y
 | (9,0,0),y=>dbb 8 0x8000000000800000808000838083838e000 y
 | _,_=>0
theorem daS:c9T dbq 9 2 4 2=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbt:Tri→ℕ→ℤ
 | (1,4,0),y=>dbb 10 0x904411084190242102009064210e4311644100029144511e461284291a4a9264c91e4c9464f13c5416458970631b4400 y
 | (2,2,1),y=>dbb 11 0x12020080180600e01808002200004020090140500a003206024060180300b40000c0340701900a03c0dc1b81e07818c1f8690e02d0000 y
 | (3,0,2),y=>dbb 9 0x400010000c02000180402030080c02060180c060601818060a03018140605028140f0503c1e150a8543824000 y
 | (3,3,0),y=>dbb 10 0x44190c4311042904420000291846122471204410e4913a4d1384a11e4c14c581504f1645e178569a0659687498c781a8400 y
 | (4,1,1),y=>dbb 12 0x80100300300900780601200000200600600d80c01c01800300901381202201e03c00c01802c02804381e03205284b03c05a08a0690930a80fc0000 y
 | (5,2,0),y=>dbb 11 0x3206418831022024000c00120c4308610b214424060092244548a1032000cc0c11e22443c9202823c43c0a82d2001980a954070360000 y
 | (6,0,1),y=>dbb 11 0x100200c0180800e018080000040180300d0180680b80301204c0902103c0e4060180560a02101e0641442583c0b4220348931503f0000 y
 | (7,1,0),y=>dbb 11 0x1202408811020040080a000004410821012024400800320c4108210c0180dc041072100201900a2080b4168000501f0118760e03f0000 y
 | (9,0,0),y=>dbb 10 0x2008020280000000000020080a02800000020080a0281e000020280a078020281e0780a07846078461188c000 y
 | _,_=>0
theorem daW:c9T dbt 9 4 5 1=true:=by decide+kernel
def dbr:Tri→ℕ→ℤ
 | (0,3,1),y=>dbb 10 0x80200002400000200401104419100191a43100091284f13c64190400 y
 | (1,1,2),y=>dbb 11 0x240880902204400021052104188410e21e454899202484a09f9462e06a0800 y
 | (1,4,0),y=>dbb 10 0x44000000000009044390000010439184003046120561205d190400 y
 | (2,2,1),y=>dbb 12 0x80100000190000000200100290310610400591410c10611e12e9301451841d81000 y
 | (3,0,2),y=>dbb 10 0x90000000000024190000906441024412a44148521f0400 y
 | (3,3,0),y=>dbb 11 0x4800000000000000120c4000000420c44c800142264b09d12c3007c0800 y
 | (4,1,1),y=>dbb 12 0x90000000000000110110390000210810710310d12011312f1441b41000 y
 | (5,2,0),y=>dbb 11 0x240000000002420800032104888a122298760800 y
 | (6,0,1),y=>dbb 10 0x9000000241100011164112048190400 y
 | (7,1,0),y=>dbb 10 0x240000009144111448190400 y
 | (9,0,0),y=>dbb 7 0x4801226080 y
 | _,_=>0
theorem daO:c9T dbr 9 1 4 3=true:=by decide+kernel
def dbs:Tri→ℕ→ℤ
 | (3,3,0),y=>dbb 11 0x400005400000000054348000821a490921242c6730800 y
 | (4,1,1),y=>dbb 11 0x200802800015020038020290600445e83024233688800 y
 | (5,2,0),y=>dbb 11 0x240000000002420800032104888a122298760800 y
 | (6,0,1),y=>dbb 10 0x9000000241100011164112048190400 y
 | (7,1,0),y=>dbb 10 0x240000009144111448190400 y
 | (9,0,0),y=>dbb 7 0x4801226080 y
 | _,_=>0
theorem daP:c9T dbs 9 1 6 4=true:=by decide+kernel
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbu:Tri→ℕ→ℤ
 | (0,2,2),y=>dbb 7 0x80000000300080060e0010f0e007871e3c00 y
 | (0,5,0),y=>dbb 5 0x800000800008001004200 y
 | (1,0,3),y=>dbb 7 0x2000000004000020020108002070e2800 y
 | (1,3,1),y=>dbb 9 0x40000000100600000340a000b01c3e28000 y
 | (2,1,2),y=>dbb 9 0x10000004000200c120007054423c000 y
 | (2,4,0),y=>dbb 8 0x8000000200000480080c800 y
 | (3,2,1),y=>dbb 10 0x80000006028000801c170c8000 y
 | (4,0,2),y=>dbb 8 0x8000800083838c800 y
 | (4,3,0),y=>dbb 9 0x40000030002832000 y
 | (5,1,1),y=>dbb 9 0x2000101c1e3c000 y
 | (6,2,0),y=>dbb 9 0x8001023000 y
 | (7,0,1),y=>dbb 7 0x1022800 y
 | (8,1,0),y=>dbb 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem dai:c9T dbu 10 0 4 4=true :=Kq
def dbv:Tri→ℕ→ℤ
 | (2,4,0),y=>dbb 11 0x88000000000000902212400000092124548002122a494a692530e73c800 y
 | (3,2,1),y=>dbb 13 0x1001800000a8000000010006005405206901801042420d101887647722b92d8a766c72000 y
 | (4,0,2),y=>dbb 10 0x20180402800000080482a060180c04c200302a0c0281a03d2d090000 y
 | (4,3,0),y=>dbb 12 0x90000000000000000090390000000210390d10000c10d1231291231691e11000 y
 | (5,1,1),y=>dbb 13 0x480000000000000044022041000008412208101883c45221611f096861c2000 y
 | (6,2,0),y=>dbb 12 0x90000000000090490000190491590b91593199d9000 y
 | (7,0,1),y=>dbb 10 0x90000002411000111841124491b4400 y
 | (8,1,0),y=>dbb 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>dbb 7 0x4801226480 y
 | _,_=>0
theorem dar:c9T dbv 10 1 6 4=true :=Kq
def dbx:Tri→ℕ→ℤ
 | (3,3,0),y=>dbb 11 0x2a0440680002008016040072074000200b82005c055000150461180821d0941780705e15c150690d2330000 y
 | (4,1,1),y=>dbb 11 0x2c07017020068080270300a8188480681241805e0c61b04886b10c2e05e8ea15c4988e1443485e911288000 y
 | (5,2,0),y=>dbb 13 0x4800004002003001801900c000001001800c00c4060054006009009404903e00c00c40a805201ec1a013e07e05e83802d00000 y
 | (6,0,1),y=>dbb 10 0x180c05810070100b8180903214038148301b0661e0aa1d894340da450bc571485c1f869284b4000 y
 | (7,1,0),y=>dbb 13 0x3003004c02002a012015c09001201481800a80a5048045809609008883cc3240d80b2892841c1e616610807384da3092520000 y
 | (9,0,0),y=>dbb 11 0x401005008028040150200180581802809c1004202a090218390bc0e02b88e0f41e8560fc1c8498bd238000 y
 | _,_=>0
theorem daV:c9T dbx 9 3 6 2=true :=Kq
def dby:Tri→ℕ→ℤ
 | (7,1,0),y=>dbb 7 0x49132650a152a54b122650a152a58b132854a962c5ca152c58b952c5cb962e60b98306480 y
 | (9,0,0),y=>dbb 7 0x92244c9942850a91244c9942854a922650a152a589942a54b142a58b152c5cb172e6080 y
 | _,_=>0
theorem da1:c9T dby 9 7 8 1=true :=Kq
def dbw:Tri→ℕ→ℤ
 | (7,1,0),y=>dbb 10 0x240000009144111448190400 y
 | (9,0,0),y=>dbb 7 0x4801226080 y
 | _,_=>0
theorem daQ:c9T dbw 9 1 8 5=true :=Kq
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbF:Tri→ℕ→ℤ
 | (5,2,0),y=>dbb 8 0x90008102028384048600908182038405860001830385860801030505880285078804878a870a8a0d800 y
 | (6,0,1),y=>dbb 7 0x408202080830404182040c1030410183061018406142040a102850a182860c1c387102400 y
 | (7,1,0),y=>dbb 9 0x12000c06080403c1e0f0c00006080403c1e180c00c100f0786030230403c30181183c3023118604630118c0603f000 y
 | (9,0,0),y=>dbb 8 0x8081818303030500008181830305050081830305050781830505078305078785078a878a8a8e000 y
 | _,_=>0
theorem da0:c9T dbF 9 6 7 1=true :=Kq
def dbz:Tri→ℕ→ℤ
 | (0,5,0),y=>dbb 5 0x800000800008001004200 y
 | (1,3,1),y=>dbb 9 0x40000000100600000340a000b01c3e28000 y
 | (2,1,2),y=>dbb 9 0x10000004000200c120007054423c000 y
 | (2,4,0),y=>dbb 8 0x8000000200000480080c800 y
 | (3,2,1),y=>dbb 10 0x80000006028000801c170c8000 y
 | (4,0,2),y=>dbb 8 0x8000800083838c800 y
 | (4,3,0),y=>dbb 9 0x40000030002832000 y
 | (5,1,1),y=>dbb 9 0x2000101c1e3c000 y
 | (6,2,0),y=>dbb 9 0x8001023000 y
 | (7,0,1),y=>dbb 7 0x1022800 y
 | (8,1,0),y=>dbb 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem daj:c9T dbz 10 0 5 5=true :=Kq
def dbD:Tri→ℕ→ℤ
 | (0,3,1),y=>dbb 7 0x1000000404000090400482122400 y
 | (1,1,2),y=>dbb 8 0x80000100018183800586098d800 y
 | (1,4,0),y=>dbb 7 0x1000000300002800e2400 y
 | (2,2,1),y=>dbb 9 0x2000000c0800068243c36000 y
 | (3,0,2),y=>dbb 8 0x80008000830309000 y
 | (3,3,0),y=>dbb 8 0x80000280070f000 y
 | (4,1,1),y=>dbb 9 0x200010181a2d000 y
 | (5,2,0),y=>dbb 8 0x80038d800 y
 | (6,0,1),y=>dbb 7 0x1022400 y
 | (7,1,0),y=>dbb 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem daI:c9T dbD 9 0 4 4=true :=Kq
def dbA:Tri→ℕ→ℤ
 | (2,4,0),y=>dbb 8 0x8000000200000480080c800 y
 | (3,2,1),y=>dbb 10 0x80000006028000801c170c8000 y
 | (4,0,2),y=>dbb 8 0x8000800083838c800 y
 | (4,3,0),y=>dbb 9 0x40000030002832000 y
 | (5,1,1),y=>dbb 9 0x2000101c1e3c000 y
 | (6,2,0),y=>dbb 9 0x8001023000 y
 | (7,0,1),y=>dbb 7 0x1022800 y
 | (8,1,0),y=>dbb 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem dak:c9T dbA 10 0 6 6=true :=Kq
def dbE:Tri→ℕ→ℤ
 | (1,4,0),y=>dbb 7 0x1000000300002800e2400 y
 | (2,2,1),y=>dbb 9 0x2000000c0800068243c36000 y
 | (3,0,2),y=>dbb 8 0x80008000830309000 y
 | (3,3,0),y=>dbb 8 0x80000280070f000 y
 | (4,1,1),y=>dbb 9 0x200010181a2d000 y
 | (5,2,0),y=>dbb 8 0x80038d800 y
 | (6,0,1),y=>dbb 7 0x1022400 y
 | (7,1,0),y=>dbb 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem daJ:c9T dbE 9 0 5 5=true :=Kq
def dbB:Tri→ℕ→ℤ
 | (6,2,0),y=>dbb 12 0x90000000000090490000190491590b91593199d9000 y
 | (7,0,1),y=>dbb 10 0x90000002411000111841124491b4400 y
 | (8,1,0),y=>dbb 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>dbb 7 0x4801226480 y
 | _,_=>0
theorem das:c9T dbB 10 1 8 5=true :=Kq
def dbC:Tri→ℕ→ℤ
 | (10,0,0),y=>dbb 9 0x1000000000008000001008000208008201024000 y
 | _,_=>0
theorem dau:c9T dbC 10 2 10 4=true :=Kq
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def dbP:Tri→ℕ→ℤ
 | (7,1,0),y=>dbb 10 0x4018080200a0280c0300c04014050180601c0601e090240a8280c0380e03c11850150601c090000 y
 | (9,0,0),y=>dbb 10 0x201006018080200a02808030100401405018048180781e090200a0300c0320f0461205418880000 y
 | _,_=>0
theorem daX:c9T dbP 9 4 8 2=true :=Kq
def dbK:Tri→ℕ→ℤ
 | (10,0,0),y=>dbb 7 0x40810204081020408204081020408103060c183060c20408102050a142860c18387102400 y
 | _,_=>0
theorem daD:c9T dbK 10 6 10 2=true :=Kq
def dbG:Tri→ℕ→ℤ
 | (4,3,0),y=>dbb 9 0x40000030002832000 y
 | (5,1,1),y=>dbb 9 0x2000101c1e3c000 y
 | (6,2,0),y=>dbb 9 0x8001023000 y
 | (7,0,1),y=>dbb 7 0x1022800 y
 | (8,1,0),y=>dbb 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem dal:c9T dbG 10 0 7 7=true :=Kq
def dbL:Tri→ℕ→ℤ
 | (3,3,0),y=>dbb 8 0x80000280070f000 y
 | (4,1,1),y=>dbb 9 0x200010181a2d000 y
 | (5,2,0),y=>dbb 8 0x80038d800 y
 | (6,0,1),y=>dbb 7 0x1022400 y
 | (7,1,0),y=>dbb 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem daK:c9T dbL 9 0 6 6=true :=Kq
def dbQ:Tri→ℕ→ℤ
 | (9,0,0),y=>dbb 7 0x12244891224489224489122448993264c9942850a152a54b162e6080 y
 | _,_=>0
theorem daZ:c9T dbQ 9 5 9 2=true :=Kq
def dbJ:Tri→ℕ→ℤ
 | (8,1,0),y=>dbb 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>dbb 7 0x4801226480 y
 | _,_=>0
theorem dat:c9T dbJ 10 1 9 6=true :=Kq
def dbO:Tri→ℕ→ℤ
 | (9,0,0),y=>dbb 8 0x8000000000800000808000838083838e000 y
 | _,_=>0
theorem daT:c9T dbO 9 2 9 3=true :=Kq
def dbH:Tri→ℕ→ℤ
 | (6,2,0),y=>dbb 9 0x8001023000 y
 | (7,0,1),y=>dbb 7 0x1022800 y
 | (8,1,0),y=>dbb 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem dam:c9T dbH 10 0 8 8=true :=Kq
def dbM:Tri→ℕ→ℤ
 | (5,2,0),y=>dbb 8 0x80038d800 y
 | (6,0,1),y=>dbb 7 0x1022400 y
 | (7,1,0),y=>dbb 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem daL:c9T dbM 9 0 7 7=true :=Kq
def dbI:Tri→ℕ→ℤ
 | (10,0,0),y=>dbb 7 0x4801226480 y
 | _,_=>0
theorem dap:c9T dbI 10 1 10 7=true :=Kq
def dbN:Tri→ℕ→ℤ
 | (9,0,0),y=>dbb 7 0x4801226080 y
 | _,_=>0
theorem daR:c9T dbN 9 1 9 6=true :=Kq
end aaa.adI.c2Q
end
section
namespace aaa.adI.c2Q
def da4:Tri→ℕ→ℤ
 | (0,2,2),y=>if y=154 then 4 else 0
 | (0,5,0),y=>if y=55 then -4 else 0
 | (1,0,3),y=>if y=199 then 4 else 0
 | (1,3,1),y=>if y=100 then -4 else 0
 | (2,1,2),y=>if y=145 then -4 else 0
 | (2,4,0),y=>if y=46 then 4 else 0
 | (3,2,1),y=>if y=91 then 4 else 0
 | (4,0,2),y=>if y=136 then 4 else 0
 | (4,3,0),y=>if y=37 then -4 else 0
 | (5,1,1),y=>if y=82 then -4 else 0
 | (6,2,0),y=>if y=28 then 4 else 0
 | (7,0,1),y=>if y=73 then 4 else 0
 | (8,1,0),y=>if y=19 then -4 else 0
 | (10,0,0),y=>if y=10 then 4 else 0
 | _,_=>0
theorem dao:c9T da4 10 10 4 0=true:=by decide+kernel
end aaa.adI.c2Q
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
open ce2.ce0 bF1.c5K
open bF1.bGQ
def dab:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>4
 | 9,6=>4
 | 9,7=>4
 | 9,8=>4
 | 9,9=>5
 | 10,4=>4
 | 10,5=>4
 | 10,6=>4
 | 10,7=>5
 | 10,8=>5
 | 10,9=>5
 | 10,10=>5
 | _,_=>0
def dac:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>6
 | 9,8=>6
 | 9,9=>7
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>6
 | 10,8=>6
 | 10,9=>7
 | 10,10=>7
 | _,_=>0
def dad:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>6
 | 9,8=>6
 | 9,9=>7
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>6
 | 10,8=>7
 | 10,9=>7
 | 10,10=>8
 | _,_=>0
def dae:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>7
 | 9,8=>8
 | 9,9=>9
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>7
 | 10,8=>7
 | 10,9=>9
 | 10,10=>9
 | _,_=>0
def daf:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>7
 | 9,8=>8
 | 9,9=>9
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>7
 | 10,8=>8
 | 10,9=>9
 | 10,10=>10
 | _,_=>0
theorem c9U[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:4≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+dab u n≤ν.degree+2*z+j∧2*m+dac u n≤2*(ν.degree+j)+3*z∧m+dad u n≤ν.degree+3*z+j∧3*m+dae u n≤3*(ν.degree+j)+4*z∧m+daf u n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} {T:Tri→ℕ→ℤ} (ht:c9T T u l p r=true) (hp:p≤n) (hr:r≤u)
   (hx:z≤l∨u≤l):m+r≤ν.degree+z+j:=
  daa (by omega:u≤10) hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+dab u n≤ν.degree+2*z+j∧2*m+dac u n≤2*(ν.degree+j)+3*z∧m+dad u n≤ν.degree+3*z+j∧3*m+dae u n≤3*(ν.degree+j)+4*z∧m+daf u n≤ν.degree+4*z+j
 rcases hu with rfl|rfl
 · have h₀:=liftRow da3 hn Dp (by omega)
   interval_cases n
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow daI Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daO Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daS Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daU Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow daJ Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daO Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daS Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daU Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daW Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow daK Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daP Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daS Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daV Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daW Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daY Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow daL Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daP Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daS Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daV Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daW Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daY Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow da0 Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow daM Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daQ Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daS Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daV Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daX Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daY Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow da0 Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow da1 Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow daN Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daR Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daT Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daV Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daX Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daZ Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow da0 Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow da1 Dp Dp (by omega)
       omega
     by_cases h8:z=8
     · have hx:=liftRow da2 Dp Dp (by omega)
       omega
     omega
 · have h₀:=liftRow dao hn Dp (by omega)
   interval_cases n
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow dai Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daq Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow dav Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow dax Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow daj Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow daq Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow dav Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow dax Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daA Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow dak Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow dar Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow dav Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daz Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daA Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daB Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow dal Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow dar Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daw Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daz Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daA Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daB Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow daE Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow dam Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow das Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daw Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daz Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daA Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daB Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow daE Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow daF Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow dan Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow dat Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow daw Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daz Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daC Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daC Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow daE Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow daF Dp Dp (by omega)
       omega
     by_cases h8:z=8
     · have hx:=liftRow daG Dp Dp (by omega)
       omega
     omega
   · norm_num[dab,dac,dad,dae,daf]
     by_cases h0:z=0
     · have hx:=liftRow dah Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow dap Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow dau Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow daz Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow daC Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow daC Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow daD Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow daF Dp Dp (by omega)
       omega
     by_cases h8:z=8
     · have hx:=liftRow daG Dp Dp (by omega)
       omega
     by_cases h9:z=9
     · have hx:=liftRow daH Dp Dp (by omega)
       omega
     omega
theorem dag[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)
  (hn:4≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+dab u n≤ν.degree+level α β 2 h ∧
  2*m+dac u n≤2*ν.degree+mid α β h ∧
  m+dad u n≤ν.degree+level α β 3 h∧3*m+dae u n≤3*ν.degree+narrow α β h ∧
  m+daf u n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=c5L hne α β 1
   rw[hh]
   have ht:=(c9U hu hν hw hH he hm hj hn hn' hmin).1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 2
   rw[hh]
   have ht:=(c9U hu hν hw hH he hm hj hn hn' hmin).2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5O hne α β
   rw[hh]
   have ht:=(c9U hu hν hw hH he hm hj hn hn' hmin).2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 3
   rw[hh]
   have ht:=(c9U hu hν hw hH he hm hj hn hn' hmin).2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5P hne α β
   rw[hh]
   have ht:=(c9U hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 4
   rw[hh]
   have ht:=(c9U hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.2
   omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cfm
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
def minOrder(H:ahI k)(u n:ℕ):=
 ∀x∈H.support,ord x=u→n≤c2Q.size (c2Q.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=u)(hr:u=9∨u=10)(hx₃:H.degreeOf 3=2):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0 ∧
   4≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧minOrder H u ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=u:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=u)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H u (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 have hc:y 3≤H.degreeOf 3:=MvPolynomial.degreeOf_le_iff.mp le_rfl y hy
 rw[ad8] at hv
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[adW] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
open c2Q (dab dac dad dae daf)
open cdo (norm)
def bar(b u n a r p o f g w c:ℕ):cfI:=
 ⟨norm a r p o f g,(r*dab u n+p*dac u n+o*dad u n+f*dae u n+g*daf u n)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def cfK(ρ:K →+* k)(fam:Family)(H:ahI k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)(hu:u=9∨u=10)(hx₃:H.degreeOf 3=2)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,4≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧cfK ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy hu hx₃
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=c2Q.dag hu hν hw hy (c2W H ν) hf (hm i) hn hn' hmin
 have htwo:(3*dab u ν.degree+2)/3=dab u ν.degree:=by omega
 have hh:c2R (aSW ρ) (word ρ fam) μ H ν (3*dab u ν.degree):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,cfI.cfM,cdo.norm,htwo,add_assoc] using ht
end aaa.adI.cfm
end
end
section
/-! Separate the quadratic case, leaving only the higher-degree continuation. -/
namespace aaa.adI.bGf
theorem dfI{b u q j:ℕ}(aL6:cfm.cfp b u q j)
  (adu:dfD 3 b u q j):dfD 2 b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs hdeg
 by_cases h₂:P.degreeOf 3=2
 · exact aL6 τ hr g hφ hf hd hb hw fit hj hm hs h₂
 exact adu τ hr g hφ hf hd hb hw fit hj hm hs (Nat.succ_le_iff.mpr (lt_of_le_of_ne hdeg (Ne.symm h₂)))
end aaa.adI.bGf
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj
open Finset Polynomial
open scoped Classical
def Tag.tail(z:Tag):S:=
 Y₁^z.a*(1-Polynomial.X*Polynomial.C B)^z.b *
  (Polynomial.C B-Polynomial.X*Polynomial.C V)^z.c *
   Polynomial.C ((-1)^z.i*(1-B)^z.j*Polynomial.X^z.l)
theorem Tag.factor(z:Tag):z.val=Polynomial.X^z.p*z.tail:=by
 have h₂:Y₂=Polynomial.X*(1-Polynomial.X*Polynomial.C B):=by unfold Y₂;ring
 have h₃:Y₃=Polynomial.X^2*(Polynomial.C B-Polynomial.X*Polynomial.C V):=by
  unfold Y₃;ring
 have hd:D₁=Polynomial.X*Polynomial.C (-1):=by simp[D₁];ring
 have mp:∀(P Q:S) (d:ℕ),(P*Q)^d=P^d*Q^d:=fun P Q d=>mul_pow P Q d
 simp only[Tag.val,Tag.p,Tag.tail,h₂,h₃,hd,D₂,D₃,pow_add,pow_mul,map_mul,map_pow,mul_pow,mp]
 ring
def Tag.low(z:Tag):Polynomial ℤ:=Polynomial.C ((-1)^z.i) *
 (Polynomial.X^z.c*(1-Polynomial.X)^z.j)
theorem Tag.first(z:Tag):z.val.coeff z.p=Polynomial.C z.low*Polynomial.X^z.l:=by
 rw[z.factor,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
 simp only[Tag.tail,Y₁,eval_mul,eval_neg,eval_pow,eval_sub,eval_one,eval_X,eval_C,
  zero_mul,sub_zero,one_pow,one_mul,Tag.low,map_mul,map_pow,map_sub,map_one,map_neg,B]
 ring
def pick(p l q:ℕ):Func:=(fzp q).comp ((fzp l).comp (fzp p))
theorem fz5{p l q w:ℕ}(hp:p≤w):band w (pick p l q):=by
 intro y hy
 change ((((sample y).coeff p).coeff l).coeff q)=0
 rw[sample,coeff_C_mul_X_pow,if_neg (by omega)]
 simp
theorem Tag.fz7(z:Tag){p l q:ℕ}(hp:p<z.p):pick p l q z.val=0:=by
 change (((z.val.coeff p).coeff l).coeff q)=0
 rw[z.factor,coeff_X_pow_mul',if_neg (by omega)]
 simp
theorem Tag.fz6(z:Tag)(l q:ℕ):
  pick z.p l q z.val=if l=z.l then z.low.coeff q else 0:=by
 change (((z.val.coeff z.p).coeff l).coeff q)=_
 rw[z.first,coeff_C_mul_X_pow]
 split<;>simp
theorem Tag.fz3(z:Tag)(q:ℕ):z.low.coeff q =
  (-1)^z.i*(if z.c≤q then ((1-Polynomial.X:Polynomial ℤ)^z.j).coeff (q-z.c) else 0):=by
 rw[Tag.low,coeff_C_mul,coeff_X_pow_mul']
private theorem bin(d q:ℕ):((1-Polynomial.X:Polynomial ℤ)^d).coeff q =
  (-1)^d*((-1)^(d-q)*d.choose q):=by
 have h:(1-Polynomial.X:Polynomial ℤ) =
   Polynomial.C (-1)*(Polynomial.X+Polynomial.C (-1)):=by simp;ring
 rw[h,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow]
theorem Tag.lo(z:Tag):z.low.coeff z.c=(-1)^z.i:=by
 rw[z.fz3,if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
 simp
theorem Tag.hi(z:Tag):z.low.coeff (z.c+z.j)=(-1)^(z.i+z.j):=by
 rw[z.fz3,if_pos (by omega),Nat.add_sub_cancel_left,bin,pow_add]
 simp
theorem Tag.fz4(z:Tag){q:ℕ}(h:z.low.coeff q≠0):
  z.c≤q∧q≤z.c+z.j:=by
 rw[z.fz3] at h
 split at h
 next h₁=>
  refine⟨h₁,?_⟩
  by_contra! h₂
  rw[bin,Nat.choose_eq_zero_of_lt (by omega)] at h
  simp at h
 next=>simp at h
end aaa.adI.c2Q.fzj
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj
open Finset Polynomial
open scoped Classical
def Tag.q(z:Tag):=if z.c=z.n then z.c+z.j else z.c
def Tag.e(z:Tag):=if z.c=z.n then z.i+z.j else z.i
def Tag.dual(z:Tag):Func:=((-1:ℤ)^z.e)•pick z.p z.l z.q
theorem Tag.diagonal(z:Tag):z.dual z.val=1:=by
 rw[Tag.dual,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,
   z.fz6,if_pos rfl,Tag.q,Tag.e]
 split
 · rw[z.hi,fzl]
 · rw[z.lo,fzl]
theorem Tag.fAh{u k:ℕ}{z:Tag}(hz:z.good u k):
  band (u-((u+2)/3-k)) z.dual:=by
 have hp:z.p≤u-((u+2)/3-k):=by
  simp only[Tag.good,Tag.w,Tag.r,Tag.p] at *
  omega
 intro x hx
 rw[Tag.dual,AddMonoidHom.smul_apply,fz5 hp x hx,smul_zero]
private theorem fAi{z y:Tag}(hz:z.normal)(hy:y.normal)(hw:y.w=z.w)
  (hn:y.n=z.n)(hl:y.l=z.l)(hc:y.c=z.c)(hj:z.c=z.n→y.j=z.j):
  y=z:=by
 cases z;cases y
 simp only[Tag.normal,Tag.w,Tag.n,Tag.mk.injEq] at *
 refine⟨?_,?_,hc,?_,?_,hl⟩<;>omega
private theorem dUl{u k:ℕ}{z y:Tag}(hz:z.good u k)(hy:y.good u k)
  (hn:y.n≤z.n)(hc:y.n=z.n→z.c≤y.c)
  (hj:y.n=z.n→y.c=z.c→y.j≤z.j)(h:z.dual y.val≠0):
  y=z:=by
 rw[Tag.dual,AddMonoidHom.smul_apply] at h
 have hw:y.w=z.w:=hy.1.trans hz.1.symm
 have hnn:y.n=z.n:=by
  by_contra hne
  have hlt:z.p<y.p:=by simp only[Tag.n,Tag.p,Tag.w] at *;omega
  rw[y.fz7 hlt,smul_zero] at h
  contradiction
 have hpp:z.p=y.p:=by simp only[Tag.n,Tag.p,Tag.w] at *;omega
 rw[hpp,y.fz6] at h
 split at h
 next hl=>
  have h₀:y.low.coeff z.q≠0:=by
   intro he
   rw[he,smul_zero] at h
   contradiction
  obtain⟨h₁,h₂⟩:=y.fz4 h₀
  have h₃:=hc hnn
  rw[Tag.q] at h₁ h₂
  by_cases he:z.c=z.n
  · have hcc:y.c=z.c:=by unfold Tag.n at *;omega
    rw[if_pos he] at h₂
    exact fAi hz.2.2 hy.2.2 hw hnn hl.symm hcc
     (fun _=>le_antisymm (hj hnn hcc) (by omega))
  · rw[if_neg he] at h₁
    exact fAi hz.2.2 hy.2.2 hw hnn hl.symm (le_antisymm h₁ h₃)
     (fun hh=>(he hh).elim)
 next=>simp at h
private theorem top(s:Finset Tag)(hs:s.Nonempty):
  ∃z∈s, ∀y∈s,y.n≤z.n∧(y.n=z.n→z.c≤y.c)∧(y.n=z.n→y.c=z.c→y.j≤z.j):=by
 obtain⟨a,ha,hA⟩:=s.exists_max_image Tag.n hs
 let t:=s.filter (fun z=>z.n=a.n)
 obtain⟨b,hb,hB⟩:=t.exists_min_image Tag.c ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
 let w:=t.filter (fun z=>z.c=b.c)
 obtain⟨z,hz,hZ⟩:=w.exists_max_image Tag.j ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
 obtain⟨hz',hzc⟩:=mem_filter.mp hz
 obtain⟨hz'',hzn⟩:=mem_filter.mp hz'
 refine⟨z,hz'',fun y hy=> ?_⟩
 refine⟨hzn.symm ▸ hA y hy,fun hn=> ?_,fun hn hc=> ?_⟩
 · rw[hzc]
   exact hB y (mem_filter.mpr ⟨hy,hn.trans hzn⟩)
 · exact hZ y (mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hn.trans hzn⟩,hc.trans hzc⟩)
theorem interpolate{u k:ℕ}(G:Func)(s:Finset Tag)(hs:∀z∈s,z.good u k):
  ∃F:Func,band (u-((u+2)/3-k)) F∧ ∀z∈s,F z.val=G z.val:=by
 induction s using Finset.strongInductionOn with
 | _ s ih=>
  by_cases hh:s.Nonempty
  · obtain⟨z,hz,hZ⟩:=top s hh
    obtain⟨F,hF,hFG⟩:=ih (s.erase z) (erase_ssubset hz)
     (fun y hy=>hs y (mem_of_mem_erase hy))
    refine⟨F+(G z.val-F z.val)•z.dual,?_,?_⟩
    · intro x hx
      rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,hF x hx,
       Tag.fAh (hs z hz) x hx,smul_zero,add_zero]
    intro y hy
    rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
    by_cases he:y=z
    · subst y
      rw[z.diagonal]
      ring
    obtain⟨hn,hc,hj⟩:=hZ y hy
    have hd:z.dual y.val=0:=by
     by_contra hne
     exact he (dUl (hs z hz) (hs y hy) hn hc hj hne)
    rw[hd,mul_zero,add_zero,hFG y (mem_erase.mpr ⟨he,hy⟩)]
  · exact⟨0,fun _ _=>rfl,fun y hy=>(hh ⟨y,hy⟩).elim⟩
theorem trim{u k w:ℕ}(G:Tag→ℤ)(s:Finset Tag)(hs:∀z∈s,z.good u k)
  (hp:∀z∈s,z.p≤w):
  ∃F:Func,band w F∧(∀z:Tag,w<z.p→F z.val=0)∧ ∀z∈s,F z.val=G z:=by
 induction s using Finset.strongInductionOn with
 | _ s ih=>
  by_cases hh:s.Nonempty
  · obtain⟨z,hz,hZ⟩:=top s hh
    obtain⟨F,hF,hFl,hFG⟩:=ih (s.erase z) (erase_ssubset hz)
     (fun y hy=>hs y (mem_of_mem_erase hy)) (fun y hy=>hp y (mem_of_mem_erase hy))
    refine⟨F+(G z-F z.val)•z.dual,?_,?_,?_⟩
    · intro x hx
      rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,hF x hx,
       Tag.dual,AddMonoidHom.smul_apply,fz5 (hp z hz) x hx,smul_zero,smul_zero,add_zero]
    · intro y hy
      rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,hFl y hy,
       Tag.dual,AddMonoidHom.smul_apply,y.fz7 (lt_of_le_of_lt (hp z hz) hy),
       smul_zero,smul_zero,add_zero]
    intro y hy
    rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
    by_cases he:y=z
    · subst y
      rw[z.diagonal]
      ring
    obtain⟨hn,hc,hj⟩:=hZ y hy
    have hd:z.dual y.val=0:=by
     by_contra hne
     exact he (dUl (hs z hz) (hs y hy) hn hc hj hne)
    rw[hd,mul_zero,add_zero,hFG y (mem_erase.mpr ⟨he,hy⟩)]
  · exact⟨0,fun _ _=>rfl,fun _ _=>rfl,fun y hy=>(hh ⟨y,hy⟩).elim⟩
end aaa.adI.c2Q.fzj
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
abbrev U(k:Type) [Field k]:=Polynomial k
abbrev A(k:Type) [Field k]:=Polynomial (U k)
def L:U k:=1-2*Polynomial.X
def W:A k:=Polynomial.X+Polynomial.C L
def fzt:A k:=Polynomial.C Polynomial.X
def rev:U k →+* U k:=eval₂RingHom Polynomial.C (1-Polynomial.X)
def swap:A k →+* A k:=eval₂RingHom (Polynomial.C.comp rev) W
theorem fzE(x:k):rev (Polynomial.C x)=Polynomial.C x:=by simp[rev]
theorem fzF:rev (Polynomial.X:U k)=1-Polynomial.X:=by simp[rev]
theorem swap_C(x:U k):swap (Polynomial.C x)=Polynomial.C (rev x):=by simp[swap]
theorem swap_X:swap (Polynomial.X:A k)=W:=by simp[swap]
theorem swap_Y:swap (fzt:A k)=1-fzt:=by rw[fzt,swap_C,fzF,map_sub,map_one]
theorem fzw:swap (W:A k)=Polynomial.X:=by
 rw[W,map_add,swap_X,swap_C,L,map_sub,map_one,map_mul,map_ofNat,fzF]
 unfold W L
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
theorem rev_rev(p:U k):rev (rev p)=p:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[map_add,map_add,ha,hb]
 | monomial i a=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,fzE,fzF,map_mul,map_pow,fzE,
   map_sub,fzF,map_one,sub_sub_cancel]
theorem swap_swap(p:A k):swap (swap p)=p:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[map_add,map_add,ha,hb]
 | monomial i a=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,swap_C,swap_X,map_mul,map_pow,swap_C,
   fzw,rev_rev]
theorem cop:IsCoprime (Polynomial.X:U k) L:=by
 refine⟨2,1,?_⟩
 unfold L
 ring
theorem fzD(ht:(2:k)≠0):(L:U k).natDegree=1:=by
 rw[show(L:U k)= -(Polynomial.C 2*Polynomial.X-Polynomial.C 1) by
  unfold L;simp only[map_ofNat,map_one];ring]
 rw[natDegree_neg,natDegree_sub_C,natDegree_C_mul_X _ ht]
def Small(d:ℕ)(P:A k):Prop:= ∀i j:ℕ,d<2*i+j→(P.coeff i).coeff j=0
def Order(x:U k)(s d:ℕ)(P:A k):Prop:=
 ∀i:ℕ,x^(d-s*i)∣P.coeff i
variable{s d e:ℕ}{P Q:A k}{x:U k}
theorem Small.add(h:Small d P)(g:Small d Q):Small d (P+Q):=by
 intro i j h₀
 rw[coeff_add,coeff_add,h _ _ h₀,g _ _ h₀,add_zero]
theorem Small.mul(h:Small d P)(g:Small e Q):Small (d+e) (P*Q):=by
 intro i j h₀
 rw[coeff_mul,finsetSum_coeff]
 refine sum_eq_zero fun ⟨a,b⟩ ha=> ?_
 rw[mem_antidiagonal] at ha
 rw[coeff_mul]
 refine sum_eq_zero fun ⟨l,m⟩ hl=> ?_
 rw[mem_antidiagonal] at hl
 dsimp only at *
 by_cases hx:d<2*a+l
 · rw[h _ _ hx,zero_mul]
 · rw[g _ _ (by omega),mul_zero]
theorem Small.mono(h:Small d P)(he:d≤e):Small e P:=
 fun i j hx=>h i j (by omega)
theorem fzG(x:U k)(hx:x.natDegree≤d):Small d (Polynomial.C x):=by
 intro i j h
 rw[coeff_C]
 split
 next=>exact coeff_eq_zero_of_natDegree_lt (by omega)
 next=>simp
theorem fzH:Small 2 (Polynomial.X:A k):=by
 intro i j h
 rw[coeff_X]
 split
 next=>exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_one];omega)
 next=>simp
theorem Small.pow(h:Small d P)(n:ℕ):Small (d*n) (P^n):=by
 induction n with
 | zero=>
  rw[pow_zero,Nat.mul_zero,←map_one Polynomial.C]
  exact fzG _ (by simp)
 | succ n ih=>rw[pow_succ,Nat.mul_succ];exact ih.mul h
theorem Order.add(h:Order x s d P)(g:Order x s d Q):Order x s d (P+Q):=by
 intro i
 rw[coeff_add]
 exact dvd_add (h i) (g i)
theorem Order.mul(h:Order x s d P)(g:Order x s e Q):Order x s (d+e) (P*Q):=by
 intro i
 rw[coeff_mul]
 refine Finset.dvd_sum fun ⟨a,b⟩ ha=> ?_
 rw[mem_antidiagonal] at ha
 dsimp only at *
 have hh:=mul_dvd_mul (h a) (g b)
 rw[←pow_add] at hh
 apply dvd_trans _ hh
 apply pow_dvd_pow
 rw[←ha,Nat.mul_add]
 omega
theorem order_zero(x:U k)(s:ℕ)(P:A k):Order x s 0 P:=by
 intro i
 simp
theorem Order.mono(h:Order x s d P)(he:e≤d):Order x s e P:=
 fun i=>dvd_trans (pow_dvd_pow _ (by omega:e-s*i≤d-s*i)) (h i)
theorem Order.pow(h:Order x s d P)(n:ℕ):Order x s (d*n) (P^n):=by
 induction n with
 | zero=>rw[Nat.mul_zero];exact order_zero _ _ _
 | succ n ih=>rw[pow_succ,Nat.mul_succ];exact ih.mul h
theorem order_C(x:U k)(s:ℕ):Order x s 1 (Polynomial.C x):=by
 intro i
 rw[coeff_C]
 split
 next h=>subst i;simp
 next=>simp
theorem order_X(x:U k)(s:ℕ):Order x s s Polynomial.X:=by
 intro i
 rw[coeff_X]
 split
 next h=>subst i;simp
 next=>simp
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{s d e:ℕ}{P Q:A k}{x:U k}
theorem Small.degree(h:Small d P){i:ℕ}(hn:P.coeff i≠0):
  (P.coeff i).natDegree+2*i≤d:=by
 by_contra! htt
 have hq:=h i (P.coeff i).natDegree (by omega)
 rw[Polynomial.coeff_natDegree] at hq
 exact(Polynomial.leadingCoeff_ne_zero.mpr hn) hq
theorem fAe(p:U k):(rev p).natDegree≤p.natDegree:=by
 have he:rev p=p.comp (1-Polynomial.X):=rfl
 rw[he,natDegree_comp]
 have hx:=natDegree_sub_le (1:U k) Polynomial.X
 simp only[natDegree_one,natDegree_X] at hx
 simpa using Nat.mul_le_mul_left p.natDegree (show(1-Polynomial.X:U k).natDegree≤1 from hx)
theorem fAg(ht:(2:k)≠0):Small 2 (W:A k):=
 Small.add fzH (fzG _ (by rw[fzD ht];decide))
theorem Small.fzQ(h:Small d P)(ht:(2:k)≠0):Small d (swap P):=by
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 intro i j hl
 rw[finsetSum_coeff,finsetSum_coeff]
 refine sum_eq_zero fun l _=> ?_
 by_cases hn:P.coeff l=0
 · simp[hn]
 have hc:=h.degree hn
 rw[map_mul,map_pow,swap_X,swap_C]
 exact((fzG _ (fAe _)).mul ((fAg ht).pow l)).mono hc _ _ hl
theorem Small.peel(h:Small d (Polynomial.X*P)):Small (d-2) P:=by
 intro i j hl
 have hh:=h (i+1) j (by omega)
 rwa[coeff_X_mul] at hh
theorem Order.peel(h:Order x s d (Polynomial.X*P)):Order x s (d-s) P:=by
 intro i
 have hh:=h (i+1)
 rw[coeff_X_mul,Nat.mul_add,Nat.mul_one] at hh
 rw[show d-s-s*i=d-(s*i+s) by omega]
 exact hh
theorem fAf(h:Order Polynomial.X 2 d (W*P)):
  Order Polynomial.X 2 d P:=by
 intro i
 induction i with
 | zero=>
  have hh:=h 0
  rw[W,add_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul] at hh
  exact cop.pow_left.dvd_of_dvd_mul_left hh
 | succ i ih=>
  have hh:=h (i+1)
  rw[W,add_mul,coeff_add,coeff_X_mul,coeff_C_mul] at hh
  have hx:=dvd_trans (pow_dvd_pow _ (by omega:d-2*(i+1)≤d-2*i)) ih
  have hq:=dvd_sub hh hx
  rw[add_sub_cancel_left] at hq
  exact cop.pow_left.dvd_of_dvd_mul_left hq
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{s d e:ℕ}{P Q:A k}{x:U k}
variable{a b m:ℕ}
structure Block(a b m:ℕ) (P:A k):Prop where
 left:Order Polynomial.X 2 a P
 right:Order Polynomial.X 2 b (swap P)
 center:Order L 1 m P
theorem fAx(h:Order L 1 m P):Order L 1 m (swap P):=by
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 intro i
 rw[finsetSum_coeff]
 apply Finset.dvd_sum
 intro j hj
 rw[map_mul,map_pow,swap_C,swap_X]
 obtain⟨r,hr⟩:=h j
 have he:rev (L:U k)= - L:=by
  rw[L,map_sub,map_one,map_mul,map_ofNat,fzF]
  ring
 have ho:Order L 1 (m-1*j) (Polynomial.C (rev (P.coeff j))):=by
  intro r'
  rw[coeff_C]
  split
  next heq=>
   subst r'
   rw[Nat.mul_zero,Nat.sub_zero,hr,map_mul,map_pow,he,neg_eq_neg_one_mul,mul_pow]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  next=>simp
 have hw:Order L 1 1 (W:A k):=(order_X L 1).add (order_C L 1)
 exact(ho.mul (hw.pow j)).mono (by omega:m≤ m-1*j+1*j) i
theorem Block.fAw(h:Block a b m P):Block b a m (swap P):=
 ⟨h.right,by rw[swap_swap];exact h.left,fAx h.center⟩
theorem Block.drop(ht:(2:k)≠0)(h:Block a b m (Polynomial.X*P)):
  Block (a-2) b (m-1) P:=by
 have hr:=h.right
 rw[map_mul,swap_X] at hr
 exact⟨h.left.peel,fAf hr,h.center.peel⟩
theorem Small.empty(h:Small d P)(g:Order Polynomial.X 2 a P)(hd:d<a):
  P=0:=by
 ext i j
 rw[coeff_zero,coeff_zero]
 by_cases hi:d<2*i+j
 · exact h i j hi
 obtain⟨q,hq⟩:=g i
 rw[hq,coeff_X_pow_mul',if_neg (by omega)]
private theorem step(ht:(2:k)≠0)(hd:d<2*m)(hg:2*m≤a+b)
  (ha:m≤a)(hs:Small d P)(hb:Block a b m P)
  (ih:∀{e f g:ℕ}{Q:A k},e<2*(m-1)→2*(m-1)≤f+g →
   Small e Q→Block f g (m-1) Q→Q=0):P=0:=by
 have hz:P.coeff 0=0:=by
  by_contra hn
  have h₀:=hs.degree hn
  have h₁:=hb.left 0
  have h₂:=hb.center 0
  simp only[Nat.mul_zero,Nat.sub_zero] at h₁ h₂
  have h₃:=natDegree_le_of_dvd (cop.pow.mul_dvd h₁ h₂) hn
  have hl:(L:U k) ≠0:=by
   intro he
   have hg:=fzD ht
   rw[he,natDegree_zero] at hg
   contradiction
  rw[natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hl),
   natDegree_pow,natDegree_pow,natDegree_X,fzD ht] at h₃
  omega
 obtain⟨Q,rfl⟩:=X_dvd_iff.mpr hz
 by_cases h:d<2
 · ext i j
   rw[coeff_zero,coeff_zero]
   cases i with
   | zero=>simp[coeff_X_mul_zero]
   | succ i=>exact hs _ _ (by omega)
 have hh:=ih (e:=d-2) (f:=a-2) (g:=b) (by omega) (by omega) hs.peel (hb.drop ht)
 rw[hh,mul_zero]
theorem fAq(ht:(2:k)≠0)(hd:d<2*m)(hg:2*m≤a+b)
  (hs:Small d P)(hb:Block a b m P):P=0:=by
 induction m generalizing a b d P with
 | zero=>omega
 | succ m ih=>
  by_cases ha:m+1≤a
  · exact step ht hd hg ha hs hb (fun h₁ h₂ h₃ h₄=>ih h₁ h₂ h₃ h₄)
  have hv:=step ht hd (by omega:2*(m+1)≤b+a) (by omega:m+1≤b)
   (hs.fzQ ht) hb.fAw (fun h₁ h₂ h₃ h₄=>ih h₁ h₂ h₃ h₄)
  rw[←swap_swap P,hv,map_zero]
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
def reduce:R →+* A k:=
 Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.mapRingHom (Int.castRingHom k))) (-W)
theorem fAb:reduce B=(fzt:A k):=by simp[reduce,B,fzt]
theorem fAd:reduce Polynomial.X= -(W:A k):=by simp[reduce]
theorem fAc:reduce V=(Polynomial.X:A k):=by
 rw[V,map_sub,map_sub,map_mul,map_one,map_ofNat,fAb,fAd]
 unfold W L fzt
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
def aAy(P:S)(u:ℕ)(p:A k):Prop:=
 P.natDegree≤u∧reduce (P.coeff u)=p
variable{P Q:S}{s u v:ℕ}{p q:A k}
theorem aAy.mul(h:aAy P u p)(g:aAy Q v q):aAy (P*Q) (u+v) (p*q):=by
 refine⟨(natDegree_mul_le).trans (Nat.add_le_add h.1 g.1),?_⟩
 rw[coeff_mul_add_eq_of_natDegree_le h.1 g.1,map_mul,h.2,g.2]
theorem aAy.pow(h:aAy P u p)(n:ℕ):aAy (P^n) (u*n) (p^n):=by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero,Nat.mul_zero]
  exact⟨by simp,by simp⟩
 | succ n ih=>
  rw[pow_succ,pow_succ,Nat.mul_succ]
  exact ih.mul h
theorem aAy.sub(h:aAy P u p)(g:aAy Q u q):aAy (P-Q) u (p-q):=by
 refine⟨(natDegree_sub_le ..).trans (max_le h.1 g.1),?_⟩
 rw[coeff_sub,map_sub,h.2,g.2]
theorem aAy.raise(h:aAy P u p)(hv:u<v):aAy P v (0:A k):=
 ⟨by have:=h.1;omega,by rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 hv),map_zero]⟩
theorem fz9:aAy Polynomial.X 1 (1:A k):=⟨by simp,by simp⟩
theorem fz8(a:R):aAy (Polynomial.C a) 0 (reduce a:A k):=
 ⟨by simp,by simp⟩
theorem fAa(a:R)(n:ℕ):aAy (Polynomial.X^n*Polynomial.C a) n (reduce a:A k):=by
 simpa only[Nat.one_mul,Nat.add_zero,one_pow,one_mul] using
  ((fz9 (k:=k)).pow n).mul (fz8 a)
theorem peak_Y₁:aAy Y₁ 1 (-1:A k):=by
 have h:aAy 1 0 (1:A k):=⟨by simp,by simp⟩
 simpa[Y₁] using (h.raise (by decide:0<1)).sub fz9
theorem peak_Y₂:aAy Y₂ 2 (-fzt:A k):=by
 simpa only[Y₂,fAb,zero_sub] using
  ((fz9 (k:=k)).raise (by decide:1<2)).sub (fAa B 2)
theorem peak_Y₃:aAy Y₃ 3 (-Polynomial.X:A k):=by
 simpa only[Y₃,fAc,zero_sub] using
  ((fAa (k:=k) B 2).raise (by decide:2<3)).sub (fAa V 3)
theorem peak_D₁:aAy D₁ 1 (-1:A k):=by
 have h:aAy 0 1 (0:A k):=⟨by simp,by simp⟩
 rw[show D₁=0-Polynomial.X by unfold D₁;ring]
 simpa only[zero_sub] using h.sub fz9
theorem peak_D₂:aAy D₂ 2 (1-fzt:A k):=by
 simpa only[D₂,map_sub,map_one,fAb] using (fAa (k:=k) (1-B) 2)
theorem peak_D₃:aAy D₃ 3 (-W:A k):=by
 simpa only[D₃,fAd] using (fAa (k:=k) Polynomial.X 3)
def image(z:Tag):A k:=
 (-1)^z.a*(-fzt)^z.b*(-Polynomial.X)^z.c*(-1)^z.i *
  (1-fzt)^z.j*(-W)^z.l
theorem fzZ(z:Tag):aAy z.val z.w (image z:A k):=by
 simpa only[Tag.val,Tag.w,image,Nat.one_mul] using
  ((((((peak_Y₁ (k:=k)).pow z.a).mul (peak_Y₂.pow z.b)).mul (peak_Y₃.pow z.c)).mul
   (peak_D₁.pow z.i)).mul (peak_D₂.pow z.j)).mul (peak_D₃.pow z.l)
theorem fzY(x:Tri):aAy (raw x) (wt x)
  (Polynomial.C (Polynomial.C ((-1:k)^size x)) *
   (fzt^x.2.1*Polynomial.X^x.2.2)):=by
 have h:=(((peak_Y₁ (k:=k)).pow x.1).mul (peak_Y₂.pow x.2.1)).mul (peak_Y₃.pow x.2.2)
 rw[Nat.one_mul] at h
 have h₀:(-1:A k)^x.1*(-fzt)^x.2.1*(-Polynomial.X)^x.2.2 =
   Polynomial.C (Polynomial.C ((-1:k)^size x)) *
    (fzt^x.2.1*Polynomial.X^x.2.2):=by
  simp only[map_pow,map_mul,map_neg,map_one,size,pow_add,
   neg_eq_neg_one_mul (fzt:A k),neg_eq_neg_one_mul (Polynomial.X:A k),mul_pow]
  ring
 rw[h₀] at h
 exact h
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{s d e a b m:ℕ}{P Q:A k}{x:U k}
theorem Block.add(h:Block a b m P)(g:Block a b m Q):Block a b m (P+Q):=
 ⟨h.left.add g.left,by rw[map_add];exact h.right.add g.right,h.center.add g.center⟩
theorem Block.mul(h:Block a b m P)(Q:A k):Block a b m (Q*P):=
 ⟨by simpa using (order_zero _ _ Q).mul h.left,
   by rw[map_mul];simpa using (order_zero _ _ (swap Q)).mul h.right,
   by simpa using (order_zero _ _ Q).mul h.center⟩
theorem smul_C(r:k)(P:A k):r•P=Polynomial.C (Polynomial.C r)*P:=by
 ext i j
 rw[Polynomial.coeff_smul,Polynomial.coeff_smul,coeff_C_mul,coeff_C_mul,smul_eq_mul]
def fzL(k:Type)[Field k](d:ℕ):Submodule k (A k) where
 carrier:={P|Small d P}
 add_mem':=fun h g=>Small.add h g
 zero_mem':=by intro i j hl;simp
 smul_mem':=by
  intro r P h
  change Small d P at h
  intro i j hh
  rw[Polynomial.coeff_smul,Polynomial.coeff_smul,h _ _ hh,smul_zero]
def fAr(k:Type)[Field k](a b m:ℕ):Submodule k (A k) where
 carrier:={P|Block a b m P}
 add_mem':=fun h g=>Block.add h g
 zero_mem':=by constructor<;>intro i<;>simp
 smul_mem':=by
  intro r P h
  rw[smul_C]
  exact Block.mul h _
theorem project(ht:(2:k)≠0)(hg:2*m≤a+b)
  (hd:d<a∨d<b∨d<2*m):∃f:A k →ₗ[k] A k,
   (∀P,Small d P→f P=P)∧(∀P,Block a b m P→f P=0):=by
 let V:=fzL k d
 let M:=fAr k a b m
 let g:V →ₗ[k] A k ⧸ M:=M.mkQ.comp V.subtype
 have hg₀:LinearMap.ker g= ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro y hy
  have hz:M.mkQ y=0:=hy
  have hb:Block a b m (y:A k):=(Submodule.Quotient.mk_eq_zero M).mp hz
  have hs:Small d (y:A k):=y.2
  apply(Submodule.mem_bot k).mpr
  apply Subtype.ext
  change (y:A k)=0
  rcases hd with ha|hd|hd
  · exact hs.empty hb.left ha
  · rw[←swap_swap (y:A k),(hs.fzQ ht).empty hb.right hd,map_zero]
  · exact fAq ht hd hg hs hb
 obtain⟨r,hr⟩:=LinearMap.exists_leftInverse_of_injective (K:=k) (V:=↥V) (V':=A k ⧸ M) g hg₀
 refine⟨V.subtype.comp (r.comp M.mkQ),?_,?_⟩
 · intro P hP
   have hx:=LinearMap.ext_iff.mp hr (⟨P,hP⟩:V)
   exact congrArg (fun x:V=>(x:A k)) hx
 intro P hP
 have hx:M.mkQ P=0:=(Submodule.Quotient.mk_eq_zero M).mpr hP
 rw[LinearMap.comp_apply,LinearMap.comp_apply,hx,map_zero,map_zero]
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable {k:Type} [Field k]
variable {x:U k} {s d a b m u n r l:ℕ} {P Q:A k}
theorem Order.fzu (h:Order x s d P) (Q:A k):Order x s d (Q*P):=by
 have t:=(order_zero x s Q).mul h
 rwa[Nat.zero_add] at t
theorem Order.fzv (h:Order x s d P) (Q:A k):Order x s d (P*Q):=by
 have t:=h.mul (order_zero x s Q)
 rwa[Nat.add_zero] at t
theorem Order.neg (h:Order x s d P):Order x s d (-P):=by
 rw[show -P=(-1:A k)*P by ring]
 exact h.fzu _
theorem fzy (z:Tag):Order Polynomial.X 2 (z.b+2*z.c) (image z:A k):=by
 have hy:Order Polynomial.X 2 1 (-fzt:A k):=(order_C _ 2).neg
 have hyb:=hy.pow z.b
 rw[Nat.one_mul] at hyb
 unfold image
 have h₀:=(hyb.fzu ((-1:A k)^z.a)).mul ((order_X Polynomial.X 2).neg.pow z.c)
 exact((h₀.fzv _).fzv _).fzv _
theorem fzz (z:Tag):Order Polynomial.X 2 (z.j+2*z.l) (swap (image z:A k)):=by
 unfold image
 rw[map_mul,map_mul,map_pow,map_pow,map_sub,map_one,swap_Y,sub_sub_cancel,map_neg,fzw]
 have hy:Order Polynomial.X 2 1 (fzt:A k):=order_C _ 2
 have hj:=hy.pow z.j
 rw[Nat.one_mul] at hj
 exact(hj.fzu _).mul ((order_X Polynomial.X 2).neg.pow z.l)
theorem fzx (z:Tag):Order L 1 (z.c+z.l) (image z:A k):=by
 have hw:Order L 1 1 (W:A k):=(order_X L 1).add (order_C L 1)
 have hc:=(order_X (L:U k) 1).neg.pow z.c
 have hl:=hw.neg.pow z.l
 rw[Nat.one_mul] at hc hl
 exact(((hc.fzu _).fzv _).fzv _).mul hl
def aaK (u n l:ℕ):=max (n-3*l) (max ((n-l+2)/3) ((u+n+3)/4-l))
theorem fzs {u n l:ℕ} (ht:(2:k)≠0) (hn:n≤u):
  ∃f:A k →ₗ[k] A k,(∀P,Small (u-n) P→f P=P) ∧
   ∀z:Tag,z.good u l→z.n<aaK u n l→f (image z)=0:=by
 by_cases h₀:aaK u n l=0
 · exact⟨LinearMap.id,fun _ _=>rfl,fun _ _ h=>by omega⟩
 let s:=aaK u n l-1
 let a:=u-s-3*l
 let b:=u-3*s-l
 let m:=u-2*s-2*l
 have hg:2*m≤a+b:=by unfold m a b;omega
 have hd:u-n<a∨u-n<b∨u-n<2*m:=by
  unfold m a b s aaK at *
  omega
 obtain⟨f,hf,hg'⟩:=project ht hg hd
 refine⟨f,hf,?_⟩
 intro z hz ht
 have hzn:z.n≤s:=by unfold s;omega
 obtain⟨hw,hr,_⟩:=hz
 simp only[Tag.w,Tag.r,Tag.n] at hw hr hzn
 apply hg'
 exact⟨(fzy z).mono (by unfold a;omega),(fzz z).mono (by unfold b;omega),
  (fzx z).mono (by unfold m;omega)⟩
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{u n l:ℕ}{v:Tri}{f:A k →ₗ[k] A k}
def fzT(v:Tri)(f:A k →ₗ[k] A k):S →+ k:=
 ((-1:k)^size v)•((fzp v.2.1).comp ((fzp v.2.2).comp
  (f.toAddMonoidHom.comp (reduce.toAddMonoidHom.comp (fzp (wt v))))))
theorem fzU(v:Tri)(f:A k →ₗ[k] A k)(P:S):
  fzT v f P=(-1:k)^size v *
   ((f (reduce (P.coeff (wt v)))).coeff v.2.2).coeff v.2.1:=rfl
theorem fz2{x:Tri}(hx:wt x=u)(hn:n≤size x):
  Small (u-n) (Polynomial.C (Polynomial.C ((-1:k)^size x)) *
   (fzt^x.2.1*Polynomial.X^x.2.2)):=by
 have h₀:=fzG (Polynomial.C ((-1:k)^size x)) (by simp:_≤0)
 have h₁:Small 1 (fzt:A k):=fzG _ (by simp)
 exact(h₀.mul ((h₁.pow x.2.1).mul (fzH.pow x.2.2))).mono
  (by unfold wt at hx;unfold size at hn;omega)
theorem fzW(hf:∀P,Small (u-n) P→f P=P)(hv:wt v=u)
  (x:Tri)(hx:wt x≤u)(hn:wt x=u→n≤size x):
  fzT v f (raw x)=if x=v then 1 else 0:=by
 rw[fzU,hv]
 by_cases he:wt x=u
 · have hp:=(fzY (k:=k) x).2
   rw[he] at hp
   rw[hp,hf _ (fz2 he (hn he)),fzt,←map_pow,coeff_C_mul,coeff_C_mul_X_pow]
   split
   next hc=>
    rw[coeff_C_mul,coeff_X_pow]
    split
    next hb=>
     have heq:x=v:=Prod.ext (by unfold wt at he hv;omega) (Prod.ext hb.symm hc.symm)
     subst x
     simp only[if_pos rfl,mul_one,←mul_pow]
     simp
    next hb=>
     have hne:x≠v:=by rintro rfl;contradiction
     simp[hne]
   next hc=>
    have hne:x≠v:=by rintro rfl;contradiction
    simp[hne]
 have hne:x≠v:=by rintro rfl;contradiction
 rw[((fzY (k:=k) x).raise (lt_of_le_of_ne hx he)).2]
 simp[hne]
theorem fzV(hf:∀z:Tag,z.good u l→z.n<aaK u n l→f (image z)=0)
  (hv:wt v=u)(z:Tag)(hz:z.good u l)(hg:u-aaK u n l<z.p):
  fzT v f z.val=0:=by
 have hg':z.n<aaK u n l:=by
  have hw:=hz.1
  unfold Tag.n
  unfold Tag.w at hw
  unfold Tag.p at hg
  omega
 rw[fzU,hv,←hz.1,(fzZ z).2,hf z hz hg']
 simp
private def tags(u l w:ℕ):Finset Tag:=
 let I:=range (u+1)
 (((I ×ˢ I ×ˢ I) ×ˢ (I ×ˢ I ×ˢ I)).image fun z=>
  (⟨z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2.1,z.2.2.2⟩:Tag)).filter
   (fun z=>z.good u l∧z.p≤w)
private theorem fzX{u l w:ℕ}{z:Tag}:z∈tags u l w↔z.good u l∧z.p≤w:=by
 rw[tags,mem_filter]
 refine⟨And.right,fun hz=>⟨?_,hz⟩⟩
 refine mem_image.mpr ⟨((z.a,z.b,z.c),(z.i,z.j,z.l)),?_,rfl⟩
 have hw:=hz.1.1
 unfold Tag.w at hw
 simp only[mem_product,mem_range]
 omega
theorem fz1{p:ℕ} [Fact (Nat.Prime p)](ht:(2:ZMod p)≠0)
  (l:ℕ)(hv:wt v=u)(hn:n≤u):
  ∃f:Tri→ℤ,(∀y,u-aaK u n l<wt y→f y=0) ∧
   ∀x,wt x≤u→u≤wt x+l→(wt x=u→n≤size x) →
    (moment x f:ZMod p)=if x=v then 1 else 0:=by
 obtain⟨g,hg₀,hg₁⟩:=fzs (l:=l) ht hn
 let D:=fzT v g
 obtain⟨F,hF,h₀,h₁⟩:=trim (u:=u) (k:=l) (w:=u-aaK u n l)
  (fun z=>((D z.val).val:ℤ)) (tags u l (u-aaK u n l))
  (fun z hz=>(fzX.mp hz).1) (fun z hz=>(fzX.mp hz).2)
 let F':S →+ ZMod p:=(Int.castRingHom (ZMod p)).toAddMonoidHom.comp F
 have he:∀z:Tag,z.good u l→F' z.val=D z.val:=by
  intro z hz
  change (F z.val:ZMod p)=D z.val
  by_cases h:z.p≤u-aaK u n l
  · rw[h₁ z (fzX.mpr ⟨hz,h⟩),Int.cast_natCast,ZMod.natCast_zmod_val]
  have h':=lt_of_not_ge h
  rw[h₀ z h',Int.cast_zero]
  exact(fzV hg₁ hv z hz h').symm
 refine⟨fun y=>F (sample y),hF,?_⟩
 intro x hx hl hs
 rw[←fzm]
 exact(fz0 he x hx hl).trans (fzW hg₀ hv x hx hs)
end aaa.adI.c2Q.fzj.Corner
end
end
section
namespace aaa.adI.c2Q
def dbW:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=0 then 12 else if y=1 then 12 else if y=11 then 12 else if y=2 then 12 else if y=12 then 12 else if y=3 then 4 else if y=22 then 12 else if y=13 then 4 else if y=23 then 4 else if y=33 then 4 else 0
 | (0,3,1),y=>if y=0 then 36 else if y=1 then 36 else if y=11 then 8 else if y=2 then 36 else if y=12 then 8 else if y=3 then 36 else if y=13 then 8 else if y=4 then 16 else if y=14 then 4 else 0
 | (1,1,2),y=>if y=0 then 108 else if y=1 then 76 else if y=11 then 48 else if y=2 then 44 else if y=12 then 28 else if y=3 then 12 else if y=22 then 12 else if y=13 then 8 else if y=23 then 4 else 0
 | (1,4,0),y=>if y=0 then 36 else if y=1 then 28 else if y=2 then 20 else if y=3 then 12 else if y=4 then 4 else 0
 | (2,2,1),y=>if y=0 then 216 else if y=1 then 120 else if y=11 then 36 else if y=2 then 52 else if y=12 then 16 else if y=3 then 12 else if y=13 then 4 else 0
 | (3,0,2),y=>if y=0 then 72 else if y=1 then 24 else if y=11 then 24 else if y=2 then 4 else if y=12 then 4 else if y=22 then 4 else 0
 | (3,3,0),y=>if y=0 then 120 else if y=1 then 56 else if y=2 then 20 else if y=3 then 4 else 0
 | (4,1,1),y=>if y=0 then 180 else if y=1 then 52 else if y=11 then 24 else if y=2 then 8 else if y=12 then 4 else 0
 | (5,2,0),y=>if y=0 then 108 else if y=1 then 28 else if y=2 then 4 else 0
 | (6,0,1),y=>if y=0 then 36 else if y=1 then 4 else if y=11 then 4 else 0
 | (7,1,0),y=>if y=0 then 36 else if y=1 then 4 else 0
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem c9W:c9T dbW 9 0 3 3=true:=by decide+kernel
def dbX:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=0 then -96 else if y=1 then -96 else if y=11 then -96 else if y=2 then -40 else if y=66 then -36 else if y=12 then -40 else if y=3 then -8 else if y=22 then -40 else if y=67 then -20 else if y=13 then -8 else if y=77 then -20 else if y=23 then -8 else if y=68 then -4 else if y=33 then -8 else if y=78 then -4 else if y=88 then -4 else 0
 | (0,3,1),y=>if y=0 then -288 else if y=1 then -288 else if y=11 then -120 else if y=2 then -120 else if y=66 then -80 else if y=12 then -72 else if y=22 then -24 else if y=67 then -52 else if y=13 then -12 else if y=4 then 32 else if y=77 then -12 else if y=23 then -8 else if y=68 then -8 else if y=14 then 8 else if y=5 then 16 else if y=78 then -4 else if y=69 then 4 else if y=15 then 4 else 0
 | (1,1,2),y=>if y=0 then -864 else if y=1 then -640 else if y=11 then -472 else if y=2 then -332 else if y=66 then -232 else if y=12 then -224 else if y=3 then -144 else if y=22 then -156 else if y=67 then -124 else if y=13 then -76 else if y=4 then -56 else if y=77 then -72 else if y=23 then -40 else if y=68 then -40 else if y=14 then -20 else if y=5 then -16 else if y=33 then -24 else if y=78 then -16 else if y=24 then -4 else if y=69 then -8 else if y=15 then -4 else if y=88 then -8 else 0
 | (1,4,0),y=>if y=0 then -288 else if y=1 then -232 else if y=11 then -64 else if y=2 then -176 else if y=66 then -64 else if y=12 then -48 else if y=3 then -96 else if y=67 then -48 else if y=13 then -28 else if y=4 then -32 else if y=68 then -28 else if y=14 then -8 else if y=5 then -4 else if y=69 then -8 else 0
 | (2,2,1),y=>if y=0 then -1728 else if y=1 then -1056 else if y=11 then -552 else if y=2 then -384 else if y=66 then -372 else if y=12 then -240 else if y=3 then -48 else if y=22 then -96 else if y=67 then -160 else if y=13 then -44 else if y=4 then 32 else if y=77 then -48 else if y=23 then -24 else if y=68 then -20 else if y=14 then 8 else if y=5 then 16 else if y=78 then -12 else if y=69 then 8 else if y=15 then 4 else 0
 | (3,0,2),y=>if y=0 then -576 else if y=1 then -240 else if y=11 then -240 else if y=2 then -72 else if y=66 then -120 else if y=12 then -72 else if y=3 then -12 else if y=22 then -72 else if y=67 then -32 else if y=13 then -12 else if y=77 then -32 else if y=23 then -12 else if y=68 then -4 else if y=33 then -12 else if y=78 then -4 else if y=88 then -4 else 0
 | (3,3,0),y=>if y=0 then -960 else if y=1 then -512 else if y=11 then -176 else if y=2 then -232 else if y=66 then -176 else if y=12 then -76 else if y=3 then -80 else if y=67 then -76 else if y=13 then -24 else if y=4 then -16 else if y=68 then -24 else if y=14 then -4 else if y=69 then -4 else 0
 | (4,1,1),y=>if y=0 then -1440 else if y=1 then -544 else if y=11 then -376 else if y=2 then -152 else if y=66 then -256 else if y=12 then -104 else if y=3 then -24 else if y=22 then -56 else if y=67 then -64 else if y=13 then -16 else if y=77 then -28 else if y=23 then -8 else if y=68 then -8 else if y=78 then -4 else 0
 | (5,2,0),y=>if y=0 then -864 else if y=1 then -304 else if y=11 then -136 else if y=2 then -80 else if y=66 then -136 else if y=12 then -32 else if y=3 then -12 else if y=67 then -32 else if y=13 then -4 else if y=68 then -4 else 0
 | (6,0,1),y=>if y=0 then -288 else if y=1 then -64 else if y=11 then -64 else if y=2 then -8 else if y=66 then -44 else if y=12 then -8 else if y=22 then -8 else if y=67 then -4 else if y=77 then -4 else 0
 | (7,1,0),y=>if y=0 then -288 else if y=1 then -64 else if y=11 then -40 else if y=2 then -8 else if y=66 then -40 else if y=12 then -4 else if y=67 then -4 else 0
 | (9,0,0),y=>if y=0 then -32 else if y=1 then -4 else if y=11 then -4 else if y=66 then -4 else 0
 | _,_=>0
theorem c9X:c9T dbX 9 1 3 2=true:=by decide+kernel
def dbY:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=0 then 336 else if y=1 then 112 else if y=11 then 112 else if y=2 then 28 else if y=66 then 112 else if y=12 then 28 else if y=3 then 4 else if y=22 then 28 else if y=67 then 28 else if y=13 then 4 else if y=77 then 28 else if y=23 then 4 else if y=68 then 4 else if y=132 then 28 else if y=33 then 4 else if y=78 then 4 else if y=88 then 4 else if y=133 then 4 else if y=143 then 4 else 0
 | (0,3,1),y=>if y=1 then -224 else if y=11 then -84 else if y=2 then -252 else if y=66 then -44 else if y=12 then -132 else if y=3 then -180 else if y=22 then -52 else if y=67 then -92 else if y=13 then -100 else if y=4 then -88 else if y=77 then -28 else if y=23 then -44 else if y=68 then -68 else if y=14 then -48 else if y=5 then -24 else if y=132 then -8 else if y=33 then -12 else if y=78 then -24 else if y=24 then -20 else if y=69 then -28 else if y=15 then -12 else if y=88 then -4 else if y=133 then -8 else if y=34 then -4 else if y=79 then -8 else if y=25 then -4 else if y=70 then -4 else 0
 | (1,1,2),y=>if y=0 then 3024 else if y=1 then 1456 else if y=11 then 1176 else if y=2 then 672 else if y=66 then 1056 else if y=12 then 492 else if y=3 then 288 else if y=22 then 352 else if y=67 then 412 else if y=13 then 188 else if y=4 then 104 else if y=77 then 288 else if y=23 then 112 else if y=68 then 140 else if y=14 then 60 else if y=5 then 24 else if y=132 then 228 else if y=33 then 60 else if y=78 then 76 else if y=24 then 28 else if y=69 then 36 else if y=15 then 12 else if y=88 then 36 else if y=133 then 44 else if y=34 then 8 else if y=79 then 12 else if y=25 then 4 else if y=70 then 4 else if y=143 then 16 else 0
 | (1,4,0),y=>if y=0 then 1008 else if y=1 then 504 else if y=11 then 336 else if y=2 then 168 else if y=66 then 336 else if y=12 then 128 else if y=22 then 68 else if y=67 then 128 else if y=13 then 20 else if y=4 then -48 else if y=77 then 68 else if y=23 then 16 else if y=68 then 20 else if y=14 then -12 else if y=5 then -36 else if y=132 then 68 else if y=78 then 16 else if y=69 then -12 else if y=15 then -8 else if y=6 then -12 else if y=133 then 16 else if y=70 then -8 else 0
 | (2,2,1),y=>if y=0 then 4032 else if y=1 then 1344 else if y=11 then 1288 else if y=2 then 280 else if y=66 then 1228 else if y=12 then 280 else if y=3 then -8 else if y=22 then 280 else if y=67 then 280 else if y=13 then -8 else if y=4 then -16 else if y=77 then 264 else if y=23 then 8 else if y=68 then 16 else if y=14 then -32 else if y=5 then 16 else if y=132 then 240 else if y=33 then 24 else if y=78 then 20 else if y=24 then -24 else if y=69 then -8 else if y=15 then -8 else if y=6 then 16 else if y=88 then 24 else if y=133 then 24 else if y=34 then -8 else if y=79 then -8 else if y=25 then -8 else if y=70 then 4 else if y=143 then 16 else 0
 | (3,0,2),y=>if y=0 then 2016 else if y=1 then 1008 else if y=11 then 812 else if y=2 then 476 else if y=66 then 692 else if y=12 then 356 else if y=3 then 200 else if y=22 then 256 else if y=67 then 276 else if y=13 then 140 else if y=4 then 64 else if y=77 then 192 else if y=23 then 88 else if y=68 then 92 else if y=14 then 44 else if y=5 then 8 else if y=132 then 136 else if y=33 then 48 else if y=78 then 52 else if y=24 then 24 else if y=69 then 20 else if y=15 then 8 else if y=6 then -4 else if y=88 then 24 else if y=133 then 24 else if y=34 then 8 else if y=79 then 8 else if y=25 then 4 else if y=143 then 8 else 0
 | (3,3,0),y=>if y=0 then 3360 else if y=1 then 1568 else if y=11 then 1064 else if y=2 then 560 else if y=66 then 1064 else if y=12 then 380 else if y=3 then 96 else if y=22 then 200 else if y=67 then 380 else if y=13 then 76 else if y=4 then -48 else if y=77 then 200 else if y=23 then 40 else if y=68 then 76 else if y=14 then -12 else if y=5 then -48 else if y=132 then 200 else if y=78 then 40 else if y=69 then -12 else if y=15 then -12 else if y=6 then -16 else if y=133 then 40 else if y=70 then -12 else 0
 | (4,1,1),y=>if y=0 then 4032 else if y=1 then 1344 else if y=11 then 1316 else if y=2 then 308 else if y=66 then 1196 else if y=12 then 308 else if y=3 then 20 else if y=22 then 308 else if y=67 then 268 else if y=13 then 20 else if y=4 then -8 else if y=77 then 264 else if y=23 then 28 else if y=68 then 20 else if y=14 then -16 else if y=5 then 8 else if y=132 then 216 else if y=33 then 36 else if y=78 then 24 else if y=24 then -12 else if y=69 then -4 else if y=15 then -4 else if y=6 then 8 else if y=88 then 28 else if y=133 then 16 else if y=34 then -4 else if y=79 then -4 else if y=25 then -4 else if y=70 then 4 else if y=143 then 16 else 0
 | (5,2,0),y=>if y=0 then 3024 else if y=1 then 1232 else if y=11 then 896 else if y=2 then 392 else if y=66 then 896 else if y=12 then 272 else if y=3 then 68 else if y=22 then 156 else if y=67 then 272 else if y=13 then 48 else if y=4 then -16 else if y=77 then 156 else if y=23 then 24 else if y=68 then 48 else if y=14 then -4 else if y=5 then -16 else if y=132 then 156 else if y=78 then 24 else if y=69 then -4 else if y=15 then -4 else if y=6 then -4 else if y=133 then 24 else if y=70 then -4 else 0
 | (6,0,1),y=>if y=0 then 1008 else if y=1 then 336 else if y=11 then 336 else if y=2 then 84 else if y=66 then 296 else if y=12 then 84 else if y=3 then 12 else if y=22 then 84 else if y=67 then 68 else if y=13 then 12 else if y=77 then 68 else if y=23 then 12 else if y=68 then 8 else if y=132 then 52 else if y=33 then 12 else if y=78 then 8 else if y=88 then 8 else if y=133 then 4 else if y=143 then 4 else 0
 | (7,1,0),y=>if y=0 then 1008 else if y=1 then 336 else if y=11 then 276 else if y=2 then 84 else if y=66 then 276 else if y=12 then 64 else if y=3 then 12 else if y=22 then 44 else if y=67 then 64 else if y=13 then 8 else if y=77 then 44 else if y=23 then 4 else if y=68 then 8 else if y=132 then 44 else if y=78 then 4 else if y=133 then 4 else 0
 | (9,0,0),y=>if y=0 then 112 else if y=1 then 28 else if y=11 then 28 else if y=2 then 4 else if y=66 then 28 else if y=12 then 4 else if y=22 then 4 else if y=67 then 4 else if y=77 then 4 else if y=132 then 4 else 0
 | _,_=>0
theorem c9Y:c9T dbY 9 2 3 1=true:=by decide+kernel
def dbZ:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=198 then -4 else 0
 | (0,3,1),y=>if y=99 then 4 else 0
 | (1,1,2),y=>if y=144 then 4 else 0
 | (1,4,0),y=>if y=45 then -4 else 0
 | (2,2,1),y=>if y=90 then -4 else 0
 | (3,0,2),y=>if y=135 then -4 else 0
 | (3,3,0),y=>if y=36 then 4 else 0
 | (4,1,1),y=>if y=81 then 4 else 0
 | (5,2,0),y=>if y=27 then -4 else 0
 | (6,0,1),y=>if y=72 then -4 else 0
 | (7,1,0),y=>if y=18 then 4 else 0
 | (9,0,0),y=>if y=9 then -4 else 0
 | _,_=>0
theorem c9Z:c9T dbZ 9 9 3 0=true:=by decide+kernel
end aaa.adI.c2Q
end
section
/-! Six simultaneous bounds for the whole weight 9 or 10 layer,
including the cubic monomial at weight nine. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
open ce2.ce0 bF1.c5K
open bF1.bGQ
def c9O(u n:ℕ):=if n=3 then 3 else dab u n
def c9P(u n:ℕ):=if n=3 then 3 else dac u n
def c9Q(u n:ℕ):=if n=3 then 3 else dad u n
def c9R(u n:ℕ):=if n=3 then 3 else dae u n
def c9S(u n:ℕ):=if n=3 then 3 else daf u n
theorem c9V[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:(u+2)/3≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+c9O u n≤ν.degree+2*z+j∧2*m+c9P u n≤2*(ν.degree+j)+3*z∧m+c9Q u n≤ν.degree+3*z+j∧3*m+c9R u n≤3*(ν.degree+j)+4*z∧m+c9S u n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} {T:Tri→ℕ→ℤ} (ht:c9T T u l p r=true) (hp:p≤n) (hr:r≤u)
   (hx:z≤l∨u≤l):m+r≤ν.degree+z+j:=
  daa (by omega:u≤10) hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+c9O u n≤ν.degree+2*z+j∧2*m+c9P u n≤2*(ν.degree+j)+3*z∧m+c9Q u n≤ν.degree+3*z+j∧3*m+c9R u n≤3*(ν.degree+j)+4*z∧m+c9S u n≤ν.degree+4*z+j
 by_cases heq:n=3
 · have hu9:u=9:=by omega
   subst heq hu9
   norm_num[c9O,c9P,c9Q,c9R,c9S]
   have hall:=liftRow c9Z Dp Dp (by omega)
   by_cases h0:z=0
   · have hm:=liftRow c9W Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hm:=liftRow c9X Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hm:=liftRow c9Y Dp Dp (by omega)
     omega
   omega
 simpa only[c9O,c9P,c9Q,c9R,c9S,if_neg heq] using
  c9U hu hν hw hH he hm hj (by omega:4≤n) hn' hmin
theorem c9N[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)
  (hn:(u+2)/3≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+c9O u n≤ν.degree+level α β 2 h ∧
  2*m+c9P u n≤2*ν.degree+mid α β h ∧
  m+c9Q u n≤ν.degree+level α β 3 h∧3*m+c9R u n≤3*ν.degree+narrow α β h ∧
  m+c9S u n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=c5L hne α β 1
   rw[hh]
   have ht:=(c9V hu hν hw hH he hm hj hn hn' hmin).1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 2
   rw[hh]
   have ht:=(c9V hu hν hw hH he hm hj hn hn' hmin).2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5O hne α β
   rw[hh]
   have ht:=(c9V hu hν hw hH he hm hj hn hn' hmin).2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 3
   rw[hh]
   have ht:=(c9V hu hν hw hH he hm hj hn hn' hmin).2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5P hne α β
   rw[hh]
   have ht:=(c9V hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 4
   rw[hh]
   have ht:=(c9V hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.2
   omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cfm.All
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=u)(hr:u=9∨u=10):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0 ∧
   (u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧minOrder H u ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=u:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=u)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H u (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 have hc:y 3≤H.degreeOf 3:=MvPolynomial.degreeOf_le_iff.mp le_rfl y hy
 rw[ad8] at hv
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[adW] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
open c2Q (c9O c9P c9Q c9R c9S)
open cdo (norm)
def bar(b u n a r p o f g w c:ℕ):cfI:=
 ⟨norm a r p o f g,(r*c9O u n+p*c9P u n+o*c9Q u n+f*c9R u n+g*c9S u n)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def cfK(ρ:K →+* k)(fam:Family)(H:ahI k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)(hu:u=9∨u=10)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,(u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧cfK ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy hu
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=c2Q.c9N hu hν hw hy (c2W H ν) hf (hm i) hn hn' hmin
 have htwo:(3*c9O u ν.degree+2)/3=c9O u ν.degree:=by omega
 have hh:c2R (aSW ρ) (word ρ fam) μ H ν (3*c9O u ν.degree):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,cfI.cfM,cdo.norm,htwo,add_assoc] using ht
end aaa.adI.cfm.All
end
end
section
/-! Use the Harvest18 and HarvestStep18 probe of the scalar Taylor coefficients at every
positive weight. The integral normal form replaces the moment tables.
The six local orders are those of SevenDisc18 and SixEnergy18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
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
def ai3(u n c d:ℕ):ℕ→ℕ
 | 0=>c*aaK u n 0
 | j+1=>min (ai3 u n c d j) (c*aaK u n (j+1)+d*(j+1))
def charge(u n c d:ℕ):=ai3 u n c d u
private theorem fAo{c d z i:ℕ}(hi:z≤ i):
  ai3 u n c d i≤c*aaK u n z+d*z:=by
 induction i with
 | zero=>
  obtain rfl:z=0:=by omega
  simp[ai3]
 | succ i ih=>
  rw[ai3]
  by_cases h:z≤ i
  · exact(min_le_left ..).trans (ih h)
  obtain rfl:z=i+1:=by omega
  exact min_le_right ..
theorem aC1(hn:n≤u)(c d z:ℕ):
  charge u n c d≤c*aaK u n z+d*z:=by
 by_cases h:z≤u
 · exact fAo h
 have hr:=fAo (u:=u) (n:=n) (c:=c) (d:=d) (le_refl u)
 have hg:aaK u n u=0:=by unfold aaK;omega
 rw[hg,mul_zero,zero_add] at hr
 exact hr.trans ((Nat.mul_le_mul_left d (le_of_not_ge h)).trans (Nat.le_add_left ..))
theorem fAj(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:aH2 α 0 G=aGg α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→(wt x=u→n≤size x)→(moment x f:Polynomial k)=if x=pos ν then 1 else 0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (β:k)(j:ℕ):
  aGn α^(b+1)∣fAl (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*scalar (pos ν):=by
 rw[fAp hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(c6p x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[fAm]
 by_cases hk:u≤wt (pos x)+b
 · have he':wt (pos x)=u→n≤size (pos x):=by
    intro h₀
    apply hmin x _ ((c6p _).symm.trans h₀)
    have hx':=mem_support_iff.mp hx
    rw[asp hg hG x ho,h₀,Nat.sub_self,pow_zero,one_mul] at hx'
    exact mem_support_iff.mpr hx'
   rw[hf _ ho hk he']
   split
   next hv=>rw[hv,mul_one,sub_self];exact dvd_zero _
   rw[mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:aGn α^(b+1)∣G.coeff x:=by
  rw[asp hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem fAk[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+aaK u n z≤ν.degree+z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 letI:Fact (Nat.Prime 2130706433):=CharP.char_is_prime_of_pos k 2130706433
 have ht:(2:ZMod 2130706433)≠0:=by decide
 obtain⟨f,hf,hf'⟩:=fz1 ht z h₀ hn
 have hv:∀x,wt x≤u→u≤wt x+z→(wt x=u→n≤size x) →
   (moment x f:Polynomial k)=if x=pos ν then 1 else 0:=by
  intro x hx he hn
  have hq:=congrArg (ZMod.castHom (dvd_refl 2130706433) (Polynomial k)) (hf' x hx he hn)
  simpa only[map_intCast,apply_ite,map_one,map_zero] using hq
 have h₁:=fAj hν h₀ he' hg hG hv hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-aaK u n z)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (fAn (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+aaK u n z≤ν.degree+z+j
 have hx:aaK u n z≤u:=by unfold aaK;omega
 omega
open ce2.ce0 bF1.c5K bF1.bGQ
theorem fzr[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:ajj α β H m):
  m≤ν.degree+level α β 1 h∧m+charge u n 1 1≤ν.degree+level α β 2 h ∧
  2*m+charge u n 2 1≤2*ν.degree+mid α β h ∧
  m+charge u n 1 2≤ν.degree+level α β 3 h∧3*m+charge u n 3 1≤3*ν.degree+narrow α β h ∧
  m+charge u n 1 3≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=c5L hne α β 1
   rw[hh]
   have h₁:=fAk hν hw hH he hn hmin hm hj
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 2
   rw[hh]
   have h₁:=fAk hν hw hH he hn hmin hm hj
   have h₂:=aC1 hn 1 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5O hne α β
   rw[hh]
   have h₁:=fAk hν hw hH he hn hmin hm hj
   have h₂:=aC1 hn 2 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 3
   rw[hh]
   have h₁:=fAk hν hw hH he hn hmin hm hj
   have h₂:=aC1 hn 1 2 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5P hne α β
   rw[hh]
   have h₁:=fAk hν hw hH he hn hmin hm hj
   have h₂:=aC1 hn 3 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 4
   rw[hh]
   have h₁:=fAk hν hw hH he hn hmin hm hj
   have h₂:=aC1 hn 1 3 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
def lift(a:k):A k:=Polynomial.C (Polynomial.C a)
def core(a b c d:k):A k:=
 lift a*Polynomial.X^2 +
 lift b*(fzt*(1-fzt)*Polynomial.X) +
 lift c*(fzt^2*W) +
 lift d*(Polynomial.X*W)
private theorem fzR(a b c d:k):
  core a b c d =
   Polynomial.C (Polynomial.C (a+d))*Polynomial.X^2 +
   Polynomial.C (Polynomial.C d +
    Polynomial.C (b-2*d)*Polynomial.X^1 +
    Polynomial.C (c-b)*Polynomial.X^2)*Polynomial.X^1 +
   Polynomial.C (Polynomial.C c*Polynomial.X^2 +
    Polynomial.C (-2*c)*Polynomial.X^3)*Polynomial.X^0:=by
 unfold core lift fzt W L
 simp only[map_add,map_sub,map_neg,map_ofNat,map_mul,map_pow,map_one]
 ring
theorem fzS(ht:(2:k)≠0){a b c d:k}(h:Small 2 (core a b c d)):
  core a b c d=0:=by
 have h₂:=h 2 0 (by decide)
 have h₁:=h 1 1 (by decide)
 have h₀:=h 1 2 (by decide)
 have hc:=h 0 3 (by decide)
 simp only[fzR,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero,
  if_pos,if_neg,reduceCtorEq] at h₂ h₁ h₀ hc
 norm_num at h₂ h₁ h₀ hc
 have hc':c=0:=by
  exact hc.resolve_left ht
 have hb':b=0:=by rw[hc'] at h₀;simpa using h₀
 have hd':d=0:=by
  rw[hb'] at h₁
  exact(mul_eq_zero.mp (by simpa using h₁:2*d=0)).resolve_left ht
 have ha':a=0:=by rw[hd'] at h₂;simpa using h₂
 simp[core,lift,ha',hb',hc',hd']
def bcq(k:Type)[Field k](r:ℕ):Submodule k (A k) where
 carrier:={P | ∃a b c d:k,P=Polynomial.X^r*core a b c d}
 zero_mem':=by
  refine⟨0,0,0,0,?_⟩
  simp[core,lift]
 add_mem':=by
  rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
  refine⟨a+e,b+f,c+g,d+h,?_⟩
  unfold core lift
  simp only[map_add]
  ring
 smul_mem':=by
  rintro v _ ⟨a,b,c,d,rfl⟩
  refine⟨v*a,v*b,v*c,v*d,?_⟩
  rw[smul_C]
  unfold core lift
  simp only[map_mul]
  ring
theorem fzK(ht:(2:k)≠0){r:ℕ}{P:A k}(hs:Small (2*r+2) P)
  (he:P∈bcq k r):P=0:=by
 obtain⟨a,b,c,d,rfl⟩:=he
 have hc:Small 2 (core a b c d):=by
  intro i j ht
  have hh:=hs (i+r) j (by omega)
  rwa[coeff_X_pow_mul] at hh
 rw[fzS ht hc,mul_zero]
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{r u n l:ℕ}{z:Tag}
def mono(z:Tag):A k:=fzt^z.b*Polynomial.X^z.c*(1-fzt)^z.j*W^z.l
def fzO(z:Tag):Tag:=⟨z.i,z.j,z.l,z.a,z.b,z.c⟩
theorem edge(hw:z.w=3*r+7)(hn:z.n≤r+2)(hl:z.r≤1):mono z∈bcq k r:=by
 have he:
   (z.b=0∧z.c=r+2∧z.j=0∧z.l=0)∨(z.b=1∧z.c=r+1∧z.j=1∧z.l=0) ∨
   (z.b=2∧z.c=r∧z.j=0∧z.l=1)∨(z.b=0∧z.c=r+1∧z.j=0∧z.l=1):=by
  simp only[Tag.w,Tag.r,Tag.n] at hw hn hl
  omega
 unfold mono
 rcases he with ⟨hb,hc,hj,hd⟩|⟨hb,hc,hj,hd⟩|⟨hb,hc,hj,hd⟩|⟨hb,hc,hj,hd⟩
 · refine⟨1,0,0,0,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
 · refine⟨0,1,0,0,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
 · refine⟨0,0,1,0,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
 · refine⟨0,0,0,1,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
private theorem fzP(z:Tag):swap (mono z:A k)=mono (fzO z):=by
 simp only[mono,fzO,map_mul,map_pow,map_sub,map_one,swap_X,fzw,swap_Y,sub_sub_cancel]
 ring
private theorem sign(z:Tag):(image z:A k) =
  ((-1:k)^(z.a+z.b+z.c+z.i+z.l))•mono z:=by
 rw[smul_C]
 simp only[image,mono,pow_add,map_pow,map_mul,map_neg,map_one,
  neg_eq_neg_one_mul (fzt:A k),neg_eq_neg_one_mul (W:A k),
  neg_eq_neg_one_mul (Polynomial.X:A k),mul_pow]
 ring
def perm:A k →ₗ[k] A k where
 toFun:=swap
 map_add':=map_add _
 map_smul':=by
  intro r x
  change swap (r•x)=r•swap x
  rw[smul_C,smul_C,map_mul,swap_C,fzE]
theorem fzI(hw:z.w=3*r+7)(hn:z.n≤r+2)(hl:z.r≤1):
  image z∈bcq k r:=by
 rw[sign]
 exact(bcq k r).smul_mem _ (edge hw hn hl)
theorem fzJ(hw:z.w=3*r+7)(hn:z.n≤1)(hl:z.r≤r+2):
  swap (image z)∈bcq k r:=by
 change perm (image z)∈bcq k r
 rw[sign,map_smul]
 refine(bcq k r).smul_mem _ ?_
 change swap (mono z)∈bcq k r
 rw[fzP]
 exact edge (by simp only[fzO,Tag.w] at *;omega) hl hn
theorem select(r:ℕ)(ht:(2:k)≠0):∃f:A k →ₗ[k] A k,
  (∀P,Small (2*r+2) P→f P=P)∧(∀P,P∈bcq k r→f P=0):=by
 let V:=fzL k (2*r+2)
 let M:=bcq k r
 let g:V →ₗ[k] A k ⧸ M:=M.mkQ.comp V.subtype
 have hg₀:LinearMap.ker g= ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro y hy
  have hz:M.mkQ y=0:=hy
  have he:(y:A k)∈bcq k r:=(Submodule.Quotient.mk_eq_zero M).mp hz
  apply(Submodule.mem_bot k).mpr
  apply Subtype.ext
  exact fzK ht y.2 he
 obtain⟨g',hr⟩:=LinearMap.exists_leftInverse_of_injective (K:=k) (V:=↥V) (V':=A k ⧸ M) g hg₀
 refine⟨V.subtype.comp (g'.comp M.mkQ),?_,?_⟩
 · intro P hP
   have hx:=LinearMap.ext_iff.mp hr (⟨P,hP⟩:V)
   exact congrArg (fun x:V=>(x:A k)) hx
 intro P hP
 have hx:M.mkQ P=0:=(Submodule.Quotient.mk_eq_zero M).mpr hP
 rw[LinearMap.comp_apply,LinearMap.comp_apply,hx,map_zero,map_zero]
def fzM(u n l:ℕ):ℕ:=
 if u=3*(u/3)+1∧2≤u/3∧n=u/3+3∧(l=1∨l=u/3) then
  if l=1 then u/3+1 else 2
 else aaK u n l
theorem fzN{u n l:ℕ}(ht:(2:k)≠0)(hn:n≤u):
  ∃f:A k →ₗ[k] A k,(∀P,Small (u-n) P→f P=P) ∧
   ∀z:Tag,z.good u l→z.n<fzM u n l→f (image z)=0:=by
 by_cases h:u=3*(u/3)+1∧2≤u/3∧n=u/3+3∧(l=1∨l=u/3)
 · let r:=u/3-2
   have hu:u=3*r+7:=by unfold r;omega
   have hw:u-n=2*r+2:=by unfold r;omega
   obtain⟨f,hf,hg⟩:=select r ht
   by_cases he:l=1
   · refine⟨f,by rwa[hw],?_⟩
     intro z hz hz'
     rw[fzM,if_pos h,if_pos he] at hz'
     exact hg _ (fzI (hz.1.trans hu) (by unfold r;omega) (hz.2.1.trans he.le))
   refine⟨perm.comp (f.comp perm),?_,?_⟩
   · intro P hP
     change swap (f (swap P))=P
     rw[hw] at hP
     rw[hf _ (hP.fzQ ht),swap_swap]
   intro z hz hz'
   rw[fzM,if_pos h,if_neg he] at hz'
   change swap (f (swap (image z)))=0
   rw[hg _ (fzJ (hz.1.trans hu) (by omega) (by have:=hz.2.1;unfold r;omega)),map_zero]
 simpa only[fzM,if_neg h] using fzs (l:=l) ht hn
end aaa.adI.c2Q.fzj.Corner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{u n l:ℕ}{v:Tri}{f:A k →ₗ[k] A k}
theorem fAs(hf:∀z:Tag,z.good u l→z.n<fzM u n l→f (image z)=0)
  (hv:wt v=u)(z:Tag)(hz:z.good u l)(hg:u-fzM u n l<z.p):
  fzT v f z.val=0:=by
 have hg':z.n<fzM u n l:=by
  have hw:=hz.1
  unfold Tag.n
  unfold Tag.w at hw
  unfold Tag.p at hg
  omega
 rw[fzU,hv,←hz.1,(fzZ z).2,hf z hz hg']
 simp
private def aaR(u l w:ℕ):Finset Tag:=
 let I:=range (u+1)
 (((I ×ˢ I ×ˢ I) ×ˢ (I ×ˢ I ×ˢ I)).image fun z=>
  (⟨z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2.1,z.2.2.2⟩:Tag)).filter
   (fun z=>z.good u l∧z.p≤w)
private theorem fAt{u l w:ℕ}{z:Tag}:z∈aaR u l w↔z.good u l∧z.p≤w:=by
 rw[aaR,mem_filter]
 refine⟨And.right,fun hz=>⟨?_,hz⟩⟩
 refine mem_image.mpr ⟨((z.a,z.b,z.c),(z.i,z.j,z.l)),?_,rfl⟩
 have hw:=hz.1.1
 unfold Tag.w at hw
 simp only[mem_product,mem_range]
 omega
theorem fAu{p:ℕ} [Fact (Nat.Prime p)](ht:(2:ZMod p)≠0)
  (l:ℕ)(hv:wt v=u)(hn:n≤u):
  ∃f:Tri→ℤ,(∀y,u-fzM u n l<wt y→f y=0) ∧
   ∀x,wt x≤u→u≤wt x+l→(wt x=u→n≤size x) →
    (moment x f:ZMod p)=if x=v then 1 else 0:=by
 obtain⟨g,hg₀,hg₁⟩:=fzN (l:=l) ht hn
 let D:=fzT v g
 obtain⟨F,hF,h₀,h₁⟩:=trim (u:=u) (k:=l) (w:=u-fzM u n l)
  (fun z=>((D z.val).val:ℤ)) (aaR u l (u-fzM u n l))
  (fun z hz=>(fAt.mp hz).1) (fun z hz=>(fAt.mp hz).2)
 let F':S →+ ZMod p:=(Int.castRingHom (ZMod p)).toAddMonoidHom.comp F
 have he:∀z:Tag,z.good u l→F' z.val=D z.val:=by
  intro z hz
  change (F z.val:ZMod p)=D z.val
  by_cases h:z.p≤u-fzM u n l
  · rw[h₁ z (fAt.mpr ⟨hz,h⟩),Int.cast_natCast,ZMod.natCast_zmod_val]
  have h':=lt_of_not_ge h
  rw[h₀ z h',Int.cast_zero]
  exact(fAs hg₁ hv z hz h').symm
 refine⟨fun y=>F (sample y),hF,?_⟩
 intro x hx hl hs
 rw[←fzm]
 exact(fz0 he x hx hl).trans (fzW hg₀ hv x hx hs)
end aaa.adI.c2Q.fzj.Corner
end
end
section
/-! Use the Harvest18 and HarvestStep18 probe of the scalar Taylor coefficients at every
positive weight. The integral normal form replaces the moment tables.
The six local orders are those of SevenDisc18 and SixEnergy18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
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
def fAz(u n c d:ℕ):ℕ→ℕ
 | 0=>c*fzM u n 0
 | j+1=>min (fAz u n c d j) (c*fzM u n (j+1)+d*(j+1))
def fzB(u n c d:ℕ):=fAz u n c d u
private theorem fAA{c d z i:ℕ}(hi:z≤ i):
  fAz u n c d i≤c*fzM u n z+d*z:=by
 induction i with
 | zero=>
  obtain rfl:z=0:=by omega
  simp[fAz]
 | succ i ih=>
  rw[fAz]
  by_cases h:z≤ i
  · exact(min_le_left ..).trans (ih h)
  obtain rfl:z=i+1:=by omega
  exact min_le_right ..
theorem fAy(hn:n≤u)(c d z:ℕ):
  fzB u n c d≤c*fzM u n z+d*z:=by
 by_cases h:z≤u
 · exact fAA h
 have hr:=fAA (u:=u) (n:=n) (c:=c) (d:=d) (le_refl u)
 have hg:fzM u n u=0:=by unfold fzM;split<;>first | omega | (unfold aaK;omega) | (split<;>omega)
 rw[hg,mul_zero,zero_add] at hr
 exact hr.trans ((Nat.mul_le_mul_left d (le_of_not_ge h)).trans (Nat.le_add_left ..))
theorem lift_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+fzM u n z≤ν.degree+z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 letI:Fact (Nat.Prime 2130706433):=CharP.char_is_prime_of_pos k 2130706433
 have ht:(2:ZMod 2130706433)≠0:=by decide
 obtain⟨f,hf,hf'⟩:=fAu ht z h₀ hn
 have hv:∀x,wt x≤u→u≤wt x+z→(wt x=u→n≤size x) →
   (moment x f:Polynomial k)=if x=pos ν then 1 else 0:=by
  intro x hx he hn
  have hq:=congrArg (ZMod.castHom (dvd_refl 2130706433) (Polynomial k)) (hf' x hx he hn)
  simpa only[map_intCast,apply_ite,map_one,map_zero] using hq
 have h₁:=fAj hν h₀ he' hg hG hv hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-fzM u n z)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (fAn (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+fzM u n z≤ν.degree+z+j
 have hx:fzM u n z≤u:=by unfold fzM;split<;>first | omega | (unfold aaK;omega) | (split<;>omega)
 omega
open ce2.ce0 bF1.c5K bF1.bGQ
theorem fzC[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:ajj α β H m):
  m≤ν.degree+level α β 1 h∧m+fzB u n 1 1≤ν.degree+level α β 2 h ∧
  2*m+fzB u n 2 1≤2*ν.degree+mid α β h ∧
  m+fzB u n 1 2≤ν.degree+level α β 3 h∧3*m+fzB u n 3 1≤3*ν.degree+narrow α β h ∧
  m+fzB u n 1 3≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=c5L hne α β 1
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 2
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=fAy hn 1 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5O hne α β
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=fAy hn 2 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 3
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=fAy hn 1 2 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5P hne α β
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=fAy hn 3 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 4
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=fAy hn 1 3 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cfm.Jet
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=u):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0 ∧
   (u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧minOrder H u ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=u:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=u)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H u (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 have hc:y 3≤H.degreeOf 3:=MvPolynomial.degreeOf_le_iff.mp le_rfl y hy
 rw[ad8] at hv
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[adW] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
open c2Q (charge)
open cdo (norm)
def bar(b u n a r p o f g w c:ℕ):cfI:=
 ⟨norm a r p o f g,(r*charge u n 1 1+p*charge u n 2 1+o*charge u n 1 2+f*charge u n 3 1+g*charge u n 1 3)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def cfK(ρ:K →+* k)(fam:Family)(H:ahI k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,(u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧cfK ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=c2Q.fzr hν hw hy (c2W H ν) hf hn' hmin (hm i)
 have htwo:(3*charge u ν.degree 1 1+2)/3=charge u ν.degree 1 1:=by omega
 have hh:c2R (aSW ρ) (word ρ fam) μ H ν (3*charge u ν.degree 1 1):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,cfI.cfM,cdo.norm,htwo,add_assoc] using ht
end aaa.adI.cfm.Jet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cfm.fzA
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
open c2Q (fzB)
open cdo (norm)
def bar(b u n a r p o f g w c:ℕ):cfI:=
 ⟨norm a r p o f g,(r*fzB u n 1 1+p*fzB u n 2 1+o*fzB u n 1 2+f*fzB u n 3 1+g*fzB u n 1 3)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def cfK(ρ:K →+* k)(fam:Family)(H:ahI k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,(u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧cfK ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=Jet.exists_minimal hh hy
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=c2Q.fzC hν hw hy (c2W H ν) hf hn' hmin (hm i)
 have htwo:(3*fzB u ν.degree 1 1+2)/3=fzB u ν.degree 1 1:=by omega
 have hh:c2R (aSW ρ) (word ρ fam) μ H ν (3*fzB u ν.degree 1 1):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,cfI.cfM,cdo.norm,htwo,add_assoc] using ht
end aaa.adI.cfm.fzA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.dgT
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open cfm.fzA
open cdo (norm)
open scoped Classical Pointwise
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{μ:I→ℕ}
 {u b n m j a r p o f g w c L S:ℕ}
def Linear(ρ:K →+* k)(fam:Family)(m:ℕ):Prop:=
 ∀P:ce2.ce0.Biv k,Irreducible P→ P.natDegree=1 →
  178286*(∑i,ce2.ce0.level (aSW ρ i) (word ρ fam i) 2 P) ≤
   262144*(height 132178 P+m)
theorem Linear.line(h:Linear ρ fam m)(P:ce2.ce0.Biv k)
  (hw:norm a r p o f g*262144≤178286*w)
  (hc:norm a r p o f g*262144*(132178+m)≤178286*c):
  bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c P:=by
 intro Q _ hQ hd
 have hq:=cfV hQ.ne_zero 132178
 rw[hd,mul_one] at hq
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hq
 unfold dct
 simp only[zero_mul,zero_add, ←mul_sum]
 change norm a r p o f g*_+_≤_
 rw[he,mul_add]
 apply le_of_mul_le_mul_left _ (show 0<178286 by decide)
 have h₀:=Nat.mul_le_mul_left (norm a r p o f g) (h Q hQ hd)
 rw[he,add_right_comm 132178 e,mul_add,mul_add, ←mul_assoc,mul_comm _ 178286,
  mul_assoc, ←mul_assoc _ _ (132178+m), ←mul_assoc _ _ e] at h₀
 have h₁:=Nat.mul_le_mul_right e hw
 rw[mul_assoc 178286] at h₁
 rw[mul_add,mul_add,mul_add]
 omega
def rHy(b u n m L S:ℕ):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  b≤d+n→w*132178≤c→norm a r p o f g*262144≤178286*w →
  norm a r p o f g*262144*(132178+m)≤178286*c →
  (bar b u n a r p o f g w c).cfM L S
theorem rHy.raise(h:rHy b u n m L S)(hm:m≤j):rHy b u n j L S:=by
 intro d a r p o f g w c hnet hb hc hw hm'
 exact h hnet hb hc hw ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)).trans hm')
theorem mUW(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hh:H≠0)(hb:H.totalDegree=b)(hu:Raw.index H=u)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m):
  ∃n,(u+2)/3≤n∧n≤u∧n≤b∧rHy b u n m (altitude 132178 H) (∑i,μ i):=by
 subst b
 obtain⟨ν,h₁,h₂,h₃,h₄⟩:=basis (E:=E) hh hu hm
 refine⟨ν.degree,h₁,h₂,h₃,?_⟩
 intro d a r p o f g w c hnet hd hc hw hx
 exact h₄ hnet hd (hl.line _ hw hx) hc
end aaa.adI.dgT
end
end
end
