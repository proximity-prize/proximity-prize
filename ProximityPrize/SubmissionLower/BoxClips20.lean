import ProximityPrize.SubmissionLower.NewTravel20
import ProximityPrize.SubmissionLower.BoxNodes20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
section
section
noncomputable section
namespace aaa.aap.jXP
open adI aab
variable {b u g p i j:ℕ} {row:ai8}
def test (dep:ℕ) (o:aiH) (row:ai8) (b u g y a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (dRX.cfE row b u a w l e p)
  (fun k=>(l-k)*bFZ.deO b u a w (k+1) dep)
  ((l+1)*c6Y.effective b u g y a w) l (ai5.last 6 row.q u w)
end aaa.aap.jXP
end
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bQN
open bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 jXP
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
theorem jX4 {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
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
 refine ahE hM.aay.2.2.2.2.2.1 (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · intro V hV
   exact c6Y.jX2 hφ hh.prime.ne_zero hM.aay.1 hM.aay.2.1 hM.aay.2.2.2.2.2.2 hM.root hM.adu hV
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[dRX.cfE,Bool.and_eq_true,decide_eq_true_eq] at hnode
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
open jXP
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
theorem jX3 {χ:I→ℕ} {fee:bGG}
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
  (hdg:3≤(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=jX4 hA τ.positive S abw hsmall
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
open jXP
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
def jX1 (dep b u gc L h n s U r p:ℕ) (cost:ℕ→ℕ) (row:ai8):Prop:=
 ∃(a w l m e t y₀:ℕ) (o:aiH) (fee:bGG),
  jXP.test dep o row b u gc y₀ a w l e p=true ∧
  a5k b u gc y₀ a w l m e r t L h n o.cap s U cost fee
def dfE (dep b u gc N L h n s U r:ℕ) (cost:ℕ→ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) 0 ∧
  jX1 dep b u gc L h n s U r p cost row ∧
  row.q=u∧row.aaN=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem jXS
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:3≤(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:dfE dep H.totalDegree (Raw.index H) (c6Y.agd H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,cost (μ i)) (∑i,χ i) r cost)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,y₀,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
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
  exact bGe.agv (g.afc h'.inside) h'.afN he hl
   (hok.positive.trans hok.bn4) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 exact jX3 τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bQN
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bQN
open Biv aab adI adH
open bF8 (Rule)
structure cf4 where
 a:ℕ
 w:ℕ
 l:ℕ
 m:ℕ
 e:ℕ
 t:ℕ
 cut:ℕ
 g:ℕ
 aav:bGG
def cf4.depth(L h n:ℕ)(v:cf4):=
 ajr (131071+h) (L+v.t*n) v.m v.e
def cf4.Valid(L h n:ℕ)(v:cf4):=
 Biv.allowed (131071+h) (L+v.t*n) v.m v.e
def cf4.Corner(b u L h n c:ℕ)(z:Rule)(v:cf4):Prop:=
 z.den*biq v.l v.a v.w v.w v.w (v.a+v.w-v.cut) u u (b+v.g) b u (v.depth L h n) h v.aav.base c +
  (v.l+1)*v.aav.slope*(z.a4T+z.slope*(L+1107*b)) +
  (v.l+1)*v.aav.aaK*(z.arh*132178) <
 z.den*bip v.l v.a v.w v.w v.w (v.a+v.w-v.cut) u u (b+v.g) b u (v.depth L h n) L h +
  (v.l+1)*v.aav.slope*(z.fix+z.slope*(h*b)) +
  (v.l+1)*v.aav.aaK*(z.base+z.arh*n)
def cf4.cfi(b u L h n c:ℕ)(z:Rule)(v:cf4):Bool:=
 let g:=v.depth L h n
 let a:=v.a
 let w:=v.w
 let l:=v.l
 decide (z.den*((l+1)*(g*bjC (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))+131071*bjE a w w w (a+w-v.cut)+
   h*bjG a w w w (a+w-v.cut)+262144*v.aav.base+c)+h*bjI a w w w (a+w-v.cut)) +
  (l+1)*v.aav.slope*(z.a4T+z.slope*(L+1107*b)) +
  (l+1)*v.aav.aaK*(z.arh*132178) <
  z.den*((l+1)*(g*bjC a w w w (a+w-v.cut)+L*bjC (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))+131071*bjE (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))+
   h*bjG (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g)))+h*bjI (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))) +
  (l+1)*v.aav.slope*(z.fix+z.slope*(h*b)) +
  (l+1)*v.aav.aaK*(z.base+z.arh*n))
variable{a b c d e i j k l n m p q u r t w s L h U L₀ L₁ h₀ h₁ n₀ n₁:ℕ}
 {v:cf4}{z:Rule}
theorem cf4.check_sound(h₀:adH.ready v.a v.w v.w v.w (v.a+v.w-v.cut)=true)
  (h₀':adH.ready (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))=true)
  (hc:v.cfi b u L h n c z=true):v.Corner b u L h n c z:=by
 unfold Corner
 obtain⟨ha,h₁⟩:=adH.bkj h₀
 obtain⟨ht,h₂⟩:=adH.bkj h₀'
 dsimp only[biq,bip]
 rw[←bjD h₁ ha,←bjD h₂ ht,←bjF h₁ ha,
  ←bjF h₂ ht,←bjH h₁ ha,←bjH h₂ ht,
  ←bjJ h₁ ha,←bjJ h₂ ht]
 exact of_decide_eq_true hc
private theorem enter{d P Q f g u w S U A B:ℕ}(hd:0<d)
  (hs:d*S+f≤g)(hu:u≤d*U+w)(h:d*P+A*g+B*w<d*Q+A*f+B*u):
  P+A*S<Q+B*U:=by
 have h₀:=Nat.mul_le_mul_left A hs
 have h₁:=Nat.mul_le_mul_left B hu
 rw[←Nat.mul_lt_mul_left hd]
 ring_nf at h₀ h₁ h ⊢
 omega
theorem cf4.pay(hc:v.Corner b u L h n c z)(hd:0<z.den)
  (hg:z.aMy b L h n s U):v.aav.jXG b u v.g v.cut v.a v.w v.l v.m v.e v.t L h n c s U:=by
 have h₀:=enter hd hg.1 hg.2 hc
 rw[mul_assoc _ v.aav.slope,mul_assoc _ v.aav.aaK] at h₀
 exact h₀
theorem cf4.line(hp:0<p+q)
  (hL:aTy p q L₀ L L₁)(hh:aTy p q h₀ h h₁)(hn:aTy p q n₀ n n₁)
  (hv₀:v.Valid L₀ h₀ n₀)(hv:v.Valid L h n)(hv₁:v.Valid L₁ h₁ n₁)
  (h₀':v.Corner b u L₀ h₀ n₀ c z)(h₁':v.Corner b u L₁ h₁ n₁ c z):
  v.Corner b u L h n c z:=by
 have ht:=(hL.add (hn.scale v.t)).aEO ((aTy.fixed p q 131071).add hh) hv₀ hv hv₁
 have hr:=((((((ht.right (adH.count (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g)))).add
  (aTy.fixed p q (131071*adH.degree v.a v.w v.w v.w (v.a+v.w-v.cut)))).add (hh.right (adH.depth v.a v.w v.w v.w (v.a+v.w-v.cut)))).add
  (aTy.fixed p q (262144*v.aav.base))).add (aTy.fixed p q c)).scale (v.l+1)).add
  (hh.right (adH.bjx v.a v.w v.w v.w (v.a+v.w-v.cut)))
 have hs:=(((((ht.right (adH.count v.a v.w v.w v.w (v.a+v.w-v.cut))).add (hL.right (adH.count (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))).add
  (aTy.fixed p q (131071*adH.degree (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))).add
  (hh.right (adH.depth (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))).scale (v.l+1)).add (hh.right (adH.bjx (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))
 have ha:=((hr.scale z.den).add (((aTy.fixed p q z.a4T).add
  ((hL.add (aTy.fixed p q (1107*b))).scale z.slope)).scale ((v.l+1)*v.aav.slope))).add
  (aTy.fixed p q ((v.l+1)*v.aav.aaK*(z.arh*132178)))
 have hb:=((hs.scale z.den).add (((aTy.fixed p q z.fix).add
  ((hh.right b).scale z.slope)).scale ((v.l+1)*v.aav.slope))).add
  (((aTy.fixed p q z.base).add (hn.scale z.arh)).scale ((v.l+1)*v.aav.aaK))
 exact ha.below.strict hb hp h₀' h₁'
def cf4.check(b u L₀ L₁ n₀ n₁ r c:ℕ)(F:ℕ→ℕ)(z:Rule)(v:cf4):Bool:=
 (v.aav.check b u v.g v.cut v.a v.w v.l v.m v.e r v.t F &&
  adH.ready v.a v.w v.w v.w (v.a+v.w-v.cut) &&
  adH.ready (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g)) &&
  decide (v.cut+v.g≤v.w)) &&
 decide (0<z.den∧(L₀=131962*b∨132167*b≤L₀)∧132167*b≤L₁ ∧
  v.e*(L₁+v.t*n₁+178276-131962)+L₁+max (v.t*n₁) (131071*(v.a-b))≤v.m*178276) &&
 v.cfi b u L₀ 891 n₀ c z && v.cfi b u L₁ 891 n₀ c z &&
 v.cfi b u (max L₀ (132167*b)) 1096 n₀ c z && v.cfi b u L₁ 1096 n₀ c z &&
 v.cfi b u L₀ 891 n₁ c z && v.cfi b u L₁ 891 n₁ c z &&
 v.cfi b u (max L₀ (132167*b)) 1096 n₁ c z && v.cfi b u L₁ 1096 n₁ c z
private theorem low(hf:891≤h)(hh:h≤1096)(hz:aTy p q 891 h 1096)
  (hi:L₀=131962*b∨132167*b≤L₀):
  aTy p q L₀ (max L₀ ((131071+h)*b)) (max L₀ (132167*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131962≤132167))]
   exact((aTy.fixed p q 131071).add hz).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132167 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact aTy.fixed ..
theorem cf4.cfu{F:ℕ→ℕ}(hx:v.check b u L₀ L₁ n₀ n₁ r c F z=true)
  (hf:891≤h)(hh:h≤1096)(hl:L₀≤L)(hr:L≤L₁)
  (hm:n₀≤n)(hn:n≤n₁)(hd:(131071+h)*b≤L)
  (hg:z.aMy b L h n s U):
  a5k b u v.g v.cut v.a v.w v.l v.m v.e r v.t L h n c s U F v.aav:=by
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hz,hi,hj,hk⟩,ha⟩,hb⟩,hc⟩,he⟩,hg₀⟩,hg₁⟩,hg₂⟩,hg₃⟩:=hx
 obtain⟨⟨⟨ht,hw⟩,hw'⟩,htrim⟩:=ht
 have safe {i k j:ℕ} (h₁:i≤L₁) (h₂:891≤k) (h₃:k≤1096) (h₄:j≤n₁):
   v.Valid i k j∧i+131071*(v.a-b)≤v.depth i k j:=by
  have hv:=Nat.mul_le_mul_left v.t h₄
  have hy:=Nat.mul_le_mul_left v.e
   (show i+v.t*j+178276-(131071+k)≤L₁+v.t*n₁+178276-131962 by omega)
  unfold Valid Biv.allowed depth ajr
  omega
 have hsafe:=safe hr hf hh hn
 refine⟨ht,hsafe.1,hsafe.2,pay ?_ hz hg,hw,htrim,hw'⟩
 have hc':=(max_le hl hd).trans hr
 have he':=max_le (hl.trans hr) hj
 have part {d:ℕ} (hm':d≤n₁)
   (h₀:v.cfi b u L₀ 891 d c z=true)(h₁:v.cfi b u L₁ 891 d c z=true)
   (h₂:v.cfi b u (max L₀ (132167*b)) 1096 d c z=true)
   (h₃:v.cfi b u L₁ 1096 d c z=true):
   v.Corner b u L h d c z:=by
  obtain⟨p,q,hp,hq⟩:=weights hf hh
  have hs:891≤1096:=by decide
  have h₄:=line hp (low hf hh hq hi) hq (aTy.fixed p q d)
   (safe (hl.trans hr) le_rfl hs hm').1 (safe hc' hf hh hm').1 (safe he' hs le_rfl hm').1
   (check_sound hw hw' h₀) (check_sound hw hw' h₂)
  have h₅:=line hp (aTy.fixed p q L₁) hq (aTy.fixed p q d)
   (safe le_rfl le_rfl hs hm').1 (safe le_rfl hf hh hm').1 (safe le_rfl hs le_rfl hm').1
   (check_sound hw hw' h₁) (check_sound hw hw' h₃)
  obtain⟨p,q,hp,hq⟩:=weights (max_le hl hd) hr
  exact line hp hq (aTy.fixed p q h) (aTy.fixed p q d)
   (safe hc' hf hh hm').1 (safe hr hf hh hm').1 (safe le_rfl hf hh hm').1 h₄ h₅
 obtain⟨p,q,hp,hq⟩:=weights hm hn
 exact line hp (aTy.fixed p q L) (aTy.fixed p q h) hq
  (safe hr hf hh (hm.trans hn)).1 hsafe.1 (safe hr hf hh le_rfl).1
  (part (hm.trans hn) ha hb hc he) (part le_rfl hg₀ hg₁ hg₂ hg₃)
end aaa.aap.bQN
end
end
end
section
namespace aaa.aap.bQN
open adI bF8 aaf
def jXK(six:Bool)(u:ℕ):=
 if six then 2*max u 6-9 else 2*max u 7-10
def jXH(b u gc N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:ai8) (d5i:Bool),c6y.c6z b u N p row ∧
  ∃(a w l m e t cut:ℕ) (o:aiH) (fee:bGG),
  jXA d5i o row b u a w l e p=true ∧
  a5k b u gc cut a w l m e r t L h n o.cap s U id fee
def jXI(six:Bool)(b u gc N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:ai8),720*m₀+ai5.ajO b u≤720*N ∧
  ai8.anJ b u row∧ajA b u m₀ p 0∧ajA b u m₀ (p+1) 0 ∧
  (∃(a w l m e t cut:ℕ)(o:aiH)(fee:bGG),
   jXD o row b u a w l e p=true ∧
   a5k b u gc cut a w l m e r t L h n o.cap s U id fee) ∧
  row.aaN=2∧row.q=u∧row.s=2*max b 8-4∧row.t=jXK six u
def c6X(six:Bool)(d b u gc N L h n s U r:ℕ):Prop:=
 if d=0 then jXH b u gc N L h n s U r
 else if d=3 then jXI six b u gc N L h n s U r
 else jXJ d (if d=0 then 1 else 2) (if d=0 then min u 6 else u) b u gc N L h n s U r
structure dcG(six:Bool) (d b u N m₀ p:ℕ) (row:ai8):Prop where
 ok:ai8.anJ b u row
 dcl:ajA b u m₀ p 0
 grant':ajA b u m₀ (p+1) 0
 fields:if d=3 then
   720*m₀+ai5.ajO b u≤720*N ∧
   row.aaN=2∧row.q=u∧row.s=2*max b 8-4∧row.t=jXK six u
  else m₀=N∧row.q=(if d=0 then min u 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
   row.aaN=(if d=2 then 2 else 1) ∧
   (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
theorem bRs{d b u N m₀ p:ℕ}{row:ai8}(h:Info d b u N m₀ p row):
  dcG false d b u N m₀ p row:=
 ⟨h.ok,h.dcl,h.grant',h.fields⟩
structure cf2 where
 v:cf4
 o:aiH
 d5i:Bool
def cf2.angle(pack:cf2)(d b u p:ℕ)(row:ai8):Bool:=
 if d=0 then jXA pack.d5i pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
 else if d=3 then jXD pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
 else pack.o.dcB row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0
def cf2.check(pack:cf2)(d b u r i j m n p:ℕ)(row:ai8)(z:Rule):Bool:=
 pack.angle d b u p row && pack.v.check b u i j m n r pack.o.cap id z
def bQM(six:Bool)(d b u gc N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>c6X six d b u gc N L h x s U r)
variable{six:Bool}{d b u gc N r i j k m n p m₀:ℕ}{z:Rule}{row:ai8}
theorem bQO(h:dcG six d b u N m₀ p row)(pack:cf2)
  (ht:pack.check d b u r i j m n p row z=true):bQM six d b u pack.v.g N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 rw[cf2.check,Bool.and_eq_true] at ht
 obtain⟨ha,hv⟩:=ht
 have hp:=cf4.cfu hv hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 by_cases hq:d=0
 · subst d
   rw[cf2.angle,if_pos rfl] at ha
   simp only[show ¬0=3 by decide,show ¬0=2 by decide,if_pos,if_neg,if_false,if_true] at he
   obtain⟨rfl,-,-,hz,hs,ht'⟩:=he
   rw[c6X,if_pos rfl]
   exact⟨p,row,pack.d5i,⟨ok,h₁,h₂,hz,hs,ht'⟩,
    ⟨_,_,_,_,_,_,_,_,_,ha,hp⟩⟩
 by_cases heq:d=3
 · rw[cf2.angle,if_neg hq,if_pos heq] at ha
   rw[if_pos heq] at he
   rw[c6X,if_neg hq,if_pos heq]
   exact⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,_,ha,hp⟩,he.2⟩
 rw[cf2.angle,if_neg hq,if_neg heq] at ha
 rw[if_neg heq] at he
 obtain⟨rfl,he⟩:=he
 rw[c6X,if_neg hq,if_neg heq]
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,_,ha,hp⟩,he⟩
theorem bQM.bHP(h₀:bQM six d b u gc N r i k m n z)
  (h₁:bQM six d b u gc N r (k+1) j m n z):bQM six d b u gc N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases he:L≤k
 · exact h₀ L h x s U hf hh hl he hm hn hd hg
 exact h₁ L h x s U hf hh (by omega) hr hm hn hd hg
theorem bQM.b4F(h₀:bQM six d b u gc N r i j m k z)
  (h₁:bQM six d b u gc N r i j (k+1) n z):bQM six d b u gc N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases he:x≤k
 · exact h₀ L h x s U hf hh hl hr hm he hd hg
 exact h₁ L h x s U hf hh hl hr (by omega) hn hd hg
end aaa.aap.bQN
end
section
namespace aaa.aap.bF8
def bQQ(s:ℕ)(v:List (ℕ×ℕ)):bQN.cf2:=
 ⟨⟨s%2097152,(s >>> 21)%1048576,(s >>> 41)%4194304,(s >>> 63)%2097152,(s >>> 84)%32768,(s >>> 99)%32,(s >>> 104)%262144,(s >>> 122)%16,⟨(s >>> 126)%302231454903657293676544,(s >>> 204)%9444732965739290427392,(s >>> 277)%18889465931478580854784⟩⟩,⟨(s >>> 351)%309485009821345068724781056,(s >>> 439)%1073741824,v⟩,decide (s >>> 469=1)⟩
end aaa.aap.bF8
end
