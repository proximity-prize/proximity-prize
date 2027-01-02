import ProximityPrize.SubmissionLower.MovePlan18
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 33000
section
namespace aaa.aap.bF8
open Biv aab adI
structure Rule where
 den:ℕ
 fix:ℕ
 slope:ℕ
 a4T:ℕ
 base:ℕ
 arh:ℕ
def Rule.aMy(b L h n s U:ℕ)(z:Rule):Prop:=
 z.den*s+(z.fix+z.slope*(h*b))≤z.a4T+z.slope*(L+1107*b) ∧
 z.base+z.arh*n≤z.den*U+z.arh*132178
/-- Rewrite the fixed reference height of a row into the actual top height.
    Both adjustments are added to the left sides, so that no truncated
    subtraction is needed for rules with a small constant. -/
def Rule.dFI(b:ℕ)(z:Rule):Rule:=
 ⟨z.den,z.fix+z.slope*(11*b),z.slope,z.a4T,z.base+z.arh*11,z.arh⟩
theorem Rule.dFN{z:Rule}{b L h n s U:ℕ}:
  (z.dFI b).aMy b L h n s U↔
  (z.den*s+(z.fix+z.slope*(h*b))≤z.a4T+z.slope*(L+1096*b) ∧
   z.base+z.arh*n≤z.den*U+z.arh*132167):=by
 simp only[aMy,dFI]
 have hl:z.slope*(L+1107*b)=z.slope*(L+1096*b)+z.slope*(11*b):=by ring
 have ht:z.arh*132178=z.arh*132167+z.arh*11:=by ring
 rw[hl,ht]
 omega
structure cff where
 a:ℕ
 w:ℕ
 l:ℕ
 m:ℕ
 e:ℕ
 t:ℕ
 aav:a4v
def cff.depth(L h n:ℕ)(v:cff):=
 ajr (131071+h) (L+v.t*n) v.m v.e
def cff.Valid(L h n:ℕ)(v:cff):=
 Biv.allowed (131071+h) (L+v.t*n) v.m v.e
def cff.Corner(b u L h n c:ℕ)(z:Rule)(v:cff):Prop:=
 z.den*aDc v.l v.a v.w b u (v.depth L h n) h v.aav.base c +
  (v.l+1)*v.aav.slope*(z.a4T+z.slope*(L+1107*b)) +
  (v.l+1)*v.aav.aaK*(z.arh*132178) <
 z.den*amv v.l v.a v.w b u (v.depth L h n) L h +
  (v.l+1)*v.aav.slope*(z.fix+z.slope*(h*b)) +
  (v.l+1)*v.aav.aaK*(z.base+z.arh*n)
def cff.cfi(b u L h n c:ℕ)(z:Rule)(v:cff):Bool:=
 let g:=v.depth L h n
 let a:=v.a
 let w:=v.w
 let l:=v.l
 decide (z.den*((l+1)*(g*aiJ (a-b) (w-u)+131071*aFQ a w+
   h*aFW a w+262144*v.aav.base+c)+h*aGQ a w) +
  (l+1)*v.aav.slope*(z.a4T+z.slope*(L+1107*b)) +
  (l+1)*v.aav.aaK*(z.arh*132178) <
  z.den*((l+1)*(g*aiJ a w+L*aiJ (a-b) (w-u)+131071*aFQ (a-b) (w-u)+
   h*aFW (a-b) (w-u))+h*aGQ (a-b) (w-u)) +
  (l+1)*v.aav.slope*(z.fix+z.slope*(h*b)) +
  (l+1)*v.aav.aaK*(z.base+z.arh*n))
variable{a b c d e i j k l n m p q u r t w s L h U L₀ L₁ h₀ h₁ n₀ n₁:ℕ}
 {v:cff}{z:Rule}
theorem cff.check_sound(ha:v.w≤v.a)(hw:v.w-u≤v.a-b)
  (hc:v.cfi b u L h n c z=true):v.Corner b u L h n c z:=by
 unfold Corner
 dsimp only[aDc,amv]
 rw[aGo ha,aGo hw,aFR ha,aFR hw,aFX ha,aFX hw,
  aGR ha,aGR hw]
 exact of_decide_eq_true hc
private theorem enter{d P Q f g u w S U A B:ℕ}(hd:0<d)
  (hs:d*S+f≤g)(hu:u≤d*U+w)(h:d*P+A*g+B*w<d*Q+A*f+B*u):
  P+A*S<Q+B*U:=by
 have h₀:=Nat.mul_le_mul_left A hs
 have h₁:=Nat.mul_le_mul_left B hu
 rw[←Nat.mul_lt_mul_left hd]
 ring_nf at h₀ h₁ h ⊢
 omega
theorem cff.pay(hc:v.Corner b u L h n c z)(hd:0<z.den)
  (hg:z.aMy b L h n s U):v.aav.jXG b u v.a v.w v.l v.m v.e v.t L h n c s U:=by
 have h₀:=enter hd hg.1 hg.2 hc
 rw[mul_assoc _ v.aav.slope,mul_assoc _ v.aav.aaK] at h₀
 exact h₀
theorem cff.line(hp:0<p+q)
  (hL:aTy p q L₀ L L₁)(hh:aTy p q h₀ h h₁)(hn:aTy p q n₀ n n₁)
  (hv₀:v.Valid L₀ h₀ n₀)(hv:v.Valid L h n)(hv₁:v.Valid L₁ h₁ n₁)
  (h₀':v.Corner b u L₀ h₀ n₀ c z)(h₁':v.Corner b u L₁ h₁ n₁ c z):
  v.Corner b u L h n c z:=by
 have ht:=(hL.add (hn.scale v.t)).aEO ((aTy.fixed p q 131071).add hh) hv₀ hv hv₁
 have hr:=((((((ht.right (aHc (v.a-b) (v.w-u))).add
  (aTy.fixed p q (131071*aFP v.a v.w))).add (hh.right (aFV v.a v.w))).add
  (aTy.fixed p q (262144*v.aav.base))).add (aTy.fixed p q c)).scale (v.l+1)).add
  (hh.right (aGP v.a v.w))
 have hs:=(((((ht.right (aHc v.a v.w)).add (hL.right (aHc (v.a-b) (v.w-u)))).add
  (aTy.fixed p q (131071*aFP (v.a-b) (v.w-u)))).add
  (hh.right (aFV (v.a-b) (v.w-u)))).scale (v.l+1)).add (hh.right (aGP (v.a-b) (v.w-u)))
 have ha:=((hr.scale z.den).add (((aTy.fixed p q z.a4T).add
  ((hL.add (aTy.fixed p q (1107*b))).scale z.slope)).scale ((v.l+1)*v.aav.slope))).add
  (aTy.fixed p q ((v.l+1)*v.aav.aaK*(z.arh*132178)))
 have hb:=((hs.scale z.den).add (((aTy.fixed p q z.fix).add
  ((hh.right b).scale z.slope)).scale ((v.l+1)*v.aav.slope))).add
  (((aTy.fixed p q z.base).add (hn.scale z.arh)).scale ((v.l+1)*v.aav.aaK))
 exact ha.below.strict hb hp h₀' h₁'
def cff.check(b u L₀ L₁ n₀ n₁ r c:ℕ)(z:Rule)(v:cff):Bool:=
 v.aav.test b u v.a v.w v.l v.m v.e r v.t &&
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
theorem cff.cfu(hx:v.check b u L₀ L₁ n₀ n₁ r c z=true)
  (hf:891≤h)(hh:h≤1096)(hl:L₀≤L)(hr:L≤L₁)
  (hm:n₀≤n)(hn:n≤n₁)(hd:(131071+h)*b≤L)
  (hg:z.aMy b L h n s U):
  aji b u v.a v.w v.l v.m v.e r v.t L h n c s U v.aav:=by
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hz,hi,hj,hk⟩,ha⟩,hb⟩,hc⟩,he⟩,hg₀⟩,hg₁⟩,hg₂⟩,hg₃⟩:=hx
 have htest:=ht
 simp only[a4v.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,_,hw,hw',_⟩,_⟩,_⟩:=htest
 have safe {i k j:ℕ} (h₁:i≤L₁) (h₂:891≤k) (h₃:k≤1096) (h₄:j≤n₁):
   v.Valid i k j∧i+131071*(v.a-b)≤v.depth i k j:=by
  have hv:=Nat.mul_le_mul_left v.t h₄
  have hy:=Nat.mul_le_mul_left v.e
   (show i+v.t*j+178276-(131071+k)≤L₁+v.t*n₁+178276-131962 by omega)
  unfold Valid Biv.allowed depth ajr
  omega
 have hsafe:=safe hr hf hh hn
 refine⟨ht,hsafe.1,hsafe.2,pay ?_ hz hg⟩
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
end aaa.aap.bF8
end
section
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
open Plane
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
theorem neO{χ:I→ℕ}{fee:a4v}
  (τ:bF6 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets)(hR:aeU k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdeg:(row.aaN=1∧(toE H).degreeOf 3≤1)∨(row.aaN=2∧(toE H).degreeOf 3≤5))
  (hguard:Multiplicity φ δ₀ row.mult∨(row.mult=2∧Plane.bnF.cfr φ δ₀ (width (toE H))))
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.neU row H.totalDegree (Raw.index H) a w l e p 0=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 have h₁:(toE H).totalDegree≤a:=(ajn _).le.trans hf₀.aay.1
 have h₂:idx (toE H)≤w:=(ajo _).le.trans hf₀.aay.2.1
 have h₄ (t:ℕ):=(ah7 hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [ajn,ajo] at h₄
 have hsav:=aiH.neS hp ((ahg (toE H)).trans h.index.le) hQ
  (Plane.aPF h.derivative) h₄
 have hv:=ajm hA τ.positive (S.aAn (l:=l)) hμ IRSProfile.card_index hχ hf₀
 have hr (i:ℕ):=ahV hφ (ajp hA.prime.ne_zero) h₁ h₂ l i
 simp_rw [ajn,ajo] at hr
 obtain⟨v,hv',y,hy,hy',hny⟩:=sieve (ajw hφ hA) ajl (ahX φ l a w)
  (ahW φ l a w) (fun _=>ahU) (fun i _=>hr i)
  (fun P hP=>ahQ φ (ajv (ajl hP))) hsav hv
 obtain⟨he',ha,_,_,_,hs',hl,_⟩:=aiH.neR hp
 obtain⟨i,hw,_,hnode⟩:=aiH.neT hp
  ((ahg (toE H)).trans h.index.le) hQ (Plane.aPF h.derivative) hv'
 have hg:Gauge.agQ E δ₀ y i:=by
  rcases hguard with hm|⟨h₂,hg⟩
  · exact Plane.ae8 hφ hf hsep hd hb (by rwa[ajn]) hm hw hny hy'
  rw[h₂] at hw
  exact hg ((hf₀.aay.2.2.2.2).trans hl.le) hw hny hy'
 refine ai6.aPM (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3
  ((ahW φ l a w (Nat.succ_le_succ hv')) hy') hny hg he' hl hnode τ.anE ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact aS6 τ hdeg hμ hη hφ hf₀.allowed rfl le_rfl hy hz (hs hz) (he _ hz) h1 h2
def neQ(b u L h n s U r p:ℕ)(row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  o.neU row b u a w l e p 0=true ∧
  aji b u a w l m e r t L h n o.cap s U fee
def aEk(d b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) 0 ∧
  neQ b u L h n s U r p row ∧
  row.q=(if d=0 then min u 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
  row.aaN=(if d=2 then 2 else 1) ∧
  (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
end bF8
end aaa.aap
end
end
section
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
open Plane
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem c7c
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdeg:(toE H).degreeOf 3≤(if d=2 then 5 else 1))
  (hw:width (toE H)≤(if d=0 then min (Raw.index H) 6 else Raw.index H))
  (hguard:Multiplicity φ δ₀ (if d=0 then 1 else 2)∨(d≠0∧Plane.bnF.cfr φ δ₀ (width (toE H))))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:aEk d H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hm,hz,hs',ht'⟩:=hplans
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
  by_cases hd₂:d=2
  · simp only[hd₂,ite_true] at hs' ht'
    exact bGe.agv (g.afc h'.inside) h'.afN he hl
     (hok.positive.trans hok.bn4) hs' ht'
  simp only[hd₂,ite_false] at hs' ht' hdeg
  have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
   pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
  exact bGe.linear (g.afc h'.inside) h'.afN he hl
   (hok.positive.trans hok.bn4) hs' ht' h₃
 rw[zero_add] at hv'
 refine neO τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun ?_ ?_ (by rwa[hq]) hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
 · by_cases hd₂:d=2
   · exact .inr ⟨by simpa only[hd₂,ite_true] using hz,by simpa only[hd₂,ite_true] using hdeg⟩
   exact .inl ⟨by simpa only[hd₂,ite_false] using hz,by simpa only[hd₂,ite_false] using hdeg⟩
 rw[hm]
 exact hguard.imp_right fun ⟨h,g⟩=>⟨if_neg h,g⟩
end bF8
end aaa.aap
end
end
section
namespace aaa.aap.bF8
open Biv aab adI
variable{a b d e h i j k l m n p q r s u v w x y N U L:ℕ}{z:Rule}{row:ai8}
def Range(b i j m n:ℕ)(z:Rule)(P:ℕ→ℕ→ℕ→ℕ→ℕ→ Prop):Prop:=
 ∀L h x s U:ℕ,891≤h→h≤1096→i≤L→L≤j→m≤x→x≤n→(131071+h)*b≤L→
  z.aMy b L h x s U→P L h x s U
def Scope(d b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>
  if d=3 then a5l b u N L h x s U r else aEk d b u N L h x s U r)
structure Bundle where
 v:cff
 o:aiH
def Bundle.check(d b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 (if d=3 then ddL.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
  else pack.o.neU row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0) &&
 pack.v.check b u i j m n r pack.o.cap z
structure Info(d b u N m₀ p:ℕ) (row:ai8):Prop where
 ok:ai8.anJ b u row
 dcl:ajA b u m₀ p 0
 grant':ajA b u m₀ (p+1) 0
 fields:if d=3 then
   720*m₀+ai5.ajO b u≤720*N ∧
   row.aaN=2∧row.q=u∧row.s=2*max b 8-4∧row.t=2*max u 7-10
  else m₀=N∧row.q=(if d=0 then min u 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
   row.aaN=(if d=2 then 2 else 1) ∧
   (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
theorem Info.aKV{m₀:ℕ}(h:Info d b u N m₀ p row)(pack:Bundle)
  (ht:pack.check d b u r i j m n p row z=true):Scope d b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[Bundle.check,Bool.and_eq_true] at ht
 have hv:=cff.cfu ht.2 hf hh hl hr hm hn hd hg
 by_cases hq:d=3
 · simp only[hq,ite_true] at he ht ⊢
   exact⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
 simp only[hq,ite_false] at he ht ⊢
 obtain⟨rfl,he⟩:=he
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he⟩
theorem Scope.bHP(h₁:Scope d b u N r i k m n z)(h₂:Scope d b u N r (k+1) j m n z):
  Scope d b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem Scope.b4F(h₁:Scope d b u N r i j m k z)(h₂:Scope d b u N r i j (k+1) n z):
  Scope d b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
end aaa.aap.bF8
end
section
namespace aaa.adI
open aap aap.bF8
/- The first 323 bits contain fixed-width parameters and two presence flags.
   The following optional fields have 70 and 71 bits, then come n pairs of
   widths 21 and 32. All decoded bundles go through the original checks. -/
def bFW(x:ℕ):Bundle:=
 let n:=(x >>> 311)%1024
 let a:=((x >>> 321)%2)*70
 let b:=((x >>> 322)%2)*71
 let y:=x >>> 323
 let z:=y >>> (a+b)
 ⟨⟨x%4194304,(x >>> 22)%1048576,(x >>> 42)%4194304,
   (x >>> 64)%4194304,(x >>> 86)%32768,(x >>> 101)%32,
   ⟨(x >>> 106)%2417851639229258349412352,
   y%(1 <<< a),(y >>> a)%(1 <<< b)⟩⟩,
  ⟨(x >>> 187)%4951760157141521099596496896,(x >>> 279)%4294967296,
  (List.range n).map (fun i=>
   let u:=z >>> (53*i)
   (u%2097152,(u >>> 21)%4294967296))⟩⟩
end aaa.adI
end
