import ProximityPrize.SubmissionLower.BoxAvailable19
import ProximityPrize.SubmissionLower.SlideMotion19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
def bGc(b u q:ℕ):Prop:=
 ∀{k E:Type} [Field k] [IsAlgClosed k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:ahI k}{T:Finset K},
  Atom F H →
  Full fam (ajD E ρ fam) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
   H.totalDegree (Raw.index H) T →
  bGa k fam (ajD E ρ fam) →
  ayJ k 1100000000 (MvPolynomial.map (algebraMap (Polynomial k) E) H) →
  ajh fam 132167 →
  (∃B V G a w,Chord fam.r fam.g fam.aaR B V G a w ∧
   a+891≤B.natDegree∧B.natDegree≤a+1096) →
  H.totalDegree=b→Raw.index H=u→T.card≤1000000000000*q
variable{b u q j:ℕ}
theorem bGc.mono(hb:bGc b u q)(h:q≤j):bGc b u j:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit hw he hu
 exact(hb ha hf g hp fit hw he hu).trans (Nat.mul_le_mul_left _ h)
theorem ceZ.agu(hb:ceZ b u q):bGc b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit _ he hu
 exact hb ha hf g hp fit he hu
namespace cdn
def cfs{k:Type} [Field k](ρ:K →+* k)(fam:Family)(d b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  (if d=3 then a5l b u W L h n s (∑i,χ i) r
   else aEk d b u W L h n s (∑i,χ i) r)
def Low(d b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs ρ fam d b u W (altitude (131071+h) H) h (∑i,μ i)
variable{d i W L:ℕ}
theorem Low.glue(hl:Low d b u W i L)(hr:Low d b u W (L+1) j):Low d b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem cfv(p:Scope d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low d b u W i j:=by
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
structure c6T(b u W i j:ℕ):Prop where
 linear:Low 0 b u W i j
 double:6<u→ Low 1 b u W i j
 guard:6≤u→ Low 2 b u W i j
 c7a:6≤u→ Low 3 b u W i j
structure c6V(b u W j:ℕ):Prop where
 bound:j≤1100000000
 aTs:bF4.Quote (118040^2) b u 335 145 (W+1)
 high:∃s,bF4.aTI b u (W+1) (j+1) s=true
theorem bIM(hb:8≤b)(hb':b≤39)(hu:u≤7)
  (cost:c6V b u (1000000000000*q) j)
  (low:c6T b u (1000000000000*q) (131962*b) j):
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
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF4.upper ha ht g hH fit hn cost.aTs hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ ha.prime.ne_zero)
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 have useLow {d:ℕ}
   (hh:Low d H.totalDegree (Raw.index H) (1000000000000*q) (131962*H.totalDegree) j):=
  hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hm τ.floor τ.anE hi hj
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=aap.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=afb hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hw:width P≤Raw.index H:=(ahg _).trans hr.full.index.le
 have hdeg:3*P.degreeOf 3≤Raw.index H:=by
  rw[mul_comm]
  rw[←Nat.le_div_iff_mul_le (by decide:0<3)]
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 by_cases h₀:P.degreeOf 3≤1
 · by_cases h₁:width P≤6
   · obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow low.linear
     exact c7c (d:=0) τ hr g hφ hf hd h₀ (le_min hw h₁) (.inl (Plane.single φ δ₀))
      hm hχ hmk hs cost.bound hj
   have hsep:φ (pderiv 3 P)≠0:=fun h=>
    afh hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
   have ht':=(c9M hφ hsep hd).resolve_right (by dsimp[P] at h₀ h₁;omega)
   obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow (low.double (by omega))
   exact c7c (d:=1) τ hr g hφ hf hd h₀ hw (.inl ht') hm hχ hmk hs cost.bound hj
 have h₂:P.degreeOf 3=2:=by omega
 obtain⟨hG,hno⟩:=aaa.aap.bnF.cfx hr.full h₂
 rcases cfq.c7d hr.full g hφ hf hd h₂ hb' with hrun|hguard
 · obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow (low.c7a (by omega))
   exact c7g τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
    hm hχ hmk hs cost.bound hj
 obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow (low.guard (by omega))
 exact c7c (d:=2) τ hr g hφ hf hd (by change P.degreeOf 3≤5;omega) hw
  (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj
end cdn
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bQN
open Finset Module MvPolynomial adI Biv aae aab abk.Geometry abk.agR Raw c6Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U y i j v:ℕ}
 {ι:Type}{pin msg:ι→k}{μ χ:ι→ℕ}{H R:ahI k}
 {S:ajz k}{D:Polynomial k}{π:ahJ k →ₗ[k] ahJ k}
 {F:ℕ→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open adH
structure bGG where
 base:ℕ
 slope:ℕ
 aaK:ℕ
def bGG.check(b u g y a w l m e r t:ℕ)(F:ℕ→ℕ)(x:bGG):Bool:=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l∧0<y∧b+g≤a+w-y) &&
 Flat.biL (a-b) (w-u) m &&
 aaq.check (fun i=>aaq.check (fun j=>
  let f:=x.base+x.slope*F j
  decide (x.aaK*i≤f) &&
   Flat.bkk b u a w y (b+g) (m-e*(j+t*i)) j (f-x.aaK*i))
  (b+u+1)) (r+1)
variable{x:bGG}
def bGG.jXG(b u g y a w l m e t L h n c s U:ℕ)(x:bGG):Prop:=
 let z:=ajr (131071+h) (L+t*n) m e
 adH.biq l a w w w (a+w-y) u u (b+g) b u z h x.base c+(l+1)*(x.slope*s) <
  adH.bip l a w w w (a+w-y) u u (b+g) b u z L h+(l+1)*(x.aaK*U)
structure a5k(b u g y a w l m e r t L h n c s U:ℕ) (F:ℕ→ℕ) (x:bGG):Prop where
 test:x.check b u g y a w l m e r t F=true
 allowed:Biv.allowed (131071+h) (L+t*n) m e
 whole:L+131071*(a-b)≤ajr (131071+h) (L+t*n) m e
 aKV:x.jXG b u g y a w l m e t L h n c s U
 root:adH.ready a w w w (a+w-y)=true
 trim:y+g≤w
 adu:adH.ready (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g))=true
theorem a5k.aay(f:a5k b u g y a w l m e r t L h n c s U F x):
  b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l∧0<y∧b+g≤a+w-y:=by
 have h':=f.test
 simp only[bGG.check,Bool.and_eq_true,decide_eq_true_eq] at h'
 exact h'.1.1
variable[CharP k 2130706433]
theorem bGG.fee(hH:H∈adH.frame k b u u u (b+g))
  (h:x.check b u g y a w l m e r t F=true)
  {α β:k}(hp:ajj α β H j)(hj:j≤b+u)(hi:i≤r)(d n:ℕ):
  let cost:=m-e*(j+t*i)
  let cut:=Flat.jXL b u a w y cost-(b+g)
  finrank k ((adH.atj k a w w w (a+w-y) d n).map
   (adH.bmI H α β (a-b) (w-u) (w-u) (w-u) cut cost))+x.aaK*i ≤
   x.base+x.slope*F j:=by
 dsimp only
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,_,_,_,_,hl⟩,ht⟩,hs⟩:=h
 obtain⟨z,ht,hB⟩:=Flat.biM ht
 have he0:=aaq.checked hs (Nat.lt_succ_of_le hi)
 have he:=aaq.checked he0 (Nat.lt_succ_of_le hj)
 simp only[Flat.bkk,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨hf,⟨hz,ha,hv⟩,hs⟩:=he
 let d₀:=m-e*(j+t*i)
 let trim:=Flat.bkf b u a w y d₀
 have hc:a+w-y≤Flat.jXL b u a w y d₀:=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':adH.atj k a w w w (a+w-y) d n ≤
   adH.frame k a w w w (Flat.jXL b u a w y d₀):=by
  intro P hP
  obtain⟨h0,h1,h2,h3,h4⟩:=adH.bgr.mp (adH.bgv hP)
  exact adH.bgr.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
 have hx:=adH.bmJ hH hb hu hu hu (hl.trans hc) hp hB
  (show d₀-j≤z by unfold d₀;omega) _ hl'
 have hh:=Flat.step_sound (Flat.bki ha) (Flat.bki hv) hs
 have heq:Flat.jXL b u a w y d₀-(b+g)=a-b+(w-u)-(trim+(b+g)-(b+u)):=by
  unfold Flat.jXL
  have:b+u≤b+g+trim:=hz
  omega
 rw[heq] at hx ⊢
 dsimp only[trim,d₀,Flat.jXL] at hx hh ⊢
 omega
end aaa.aap.bQN
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bQN
open Finset Module MvPolynomial adI Biv aae aab abk.Geometry abk.agR Raw c6Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U y i j v:ℕ}
 {ι:Type}{pin msg:ι→k}{μ χ:ι→ℕ}{H R:ahI k}
 {S:ajz k}{D:Polynomial k}{π:ahJ k →ₗ[k] ahJ k}
 {F:ℕ→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open adH
variable[Fintype ι][CharP k 2130706433]{x:bGG}
theorem bGG.aK5(h:x.check H.totalDegree (Raw.index H) g y a w l m e r t F=true)
  (hh:H∈adH.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (H.totalDegree+g))
  (hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(hχ:∀i,χ i≤r)(d n:ℕ):
  adH.volume a w w w (a+w-y) d n+x.aaK*(∑i,χ i) ≤
   262144*x.base+x.slope*(∑i,F (μ i)) +
   finrank k (bmL pin msg (fun i=>m-e*(μ i+t*χ i)) H a w w w (a+w-y) d n):=by
 let q (i:ι):=m-e*(μ i+t*χ i)
 let cap (i:ι):=Flat.jXL H.totalDegree (Raw.index H) a w y (q i)-(H.totalDegree+g)
 let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
  (w-Raw.index H) (cap i) (q i)
 let T (i:ι):=adI.Image (pin i) (q i) ⧸ bmO H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (cap i) (q i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=adH.atj k a w w w (a+w-y) d n)
  (W:=bmL pin msg q H a w w w (a+w-y) d n) (P:=T) f (by
   intro G hG hx
   refine bmH.mpr ⟨hG,fun i=> ?_⟩
   obtain⟨P,_,hp⟩:=bmK.mp (hx i)
   exact⟨P,hp⟩)
 rw[adH.bln] at ht
 have pay (i:ι):finrank k ((adH.atj k a w w w (a+w-y) d n).map (f i))+x.aaK*χ i ≤
   x.base+x.slope*F (μ i):=
  bGG.fee hh h (hp i) (aHV hH (hp i).divides) (hχ i) d n
 have hs:=sum_le_sum (s:=univ) fun i _=>pay i
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←mul_sum,←mul_sum] at hs
 apply(Nat.add_le_add_right ht _).trans
 rw[add_right_comm]
 exact Nat.add_le_add_right hs _
private theorem pay(z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ A B:ℕ)
  (h₁:(n+h*a)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+h*a)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
  (h₄:s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
  (h₅:x+B≤262144*δ+A+v)(h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀+z*A <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁+z*B):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z h₁
 have hw:=Nat.mul_le_mul_left z h₅
 have hv:=congrArg (z * ·) h₂
 clear h₁ h₂ h₅
 ring_nf at hu hw hv h₃ h₄ h₆ h₇ ⊢
 omega
private theorem stop{y:ℕ}(hh:Atom R H)(hp:principal φ (toE H))
  (hL:c6Y.dRW φ pin msg μ H D π l a w d n y c)
  {V:Submodule k (ahJ k)} [Module.Finite k V]
  (hv:V≤aKo pin msg μ H D π l a w d n)
  (hV:0<y→V≤adH.bgs k l a w w w (a+w-y))
  {extra:ℕ}(bound:∀last,(∀P∈axa V H l a w d n last,Polynomial.C H∣P) →
   finrank k (axa V H l a w d n last)≤extra)
  (hs:(l+1)*c+extra<finrank k V):False:=by
 obtain⟨last,cost,hc,hpay,hend⟩:=hL
 have hz:=ajw hp hh
 have hh':V≤aGB k l a w d n:=hv.trans ajl
 have hroof (P:ahJ k) (hP:P∈V):=ahQ φ (ajv (hh' hP))
 have hstop:∀P∈axa V H l a w d n last,Polynomial.C H∣P:=by
  intro P hP
  exact aLq hz (hend _ (aKv ⟨hv hP.1,hP.2⟩) (hroof _ hP.1))
 have hlim:∀r<last,aKI E (project k φ) (axa V H l a w d n r) (cost r):=by
  intro r hr t f hf hi
  let U:=aKz E (project k φ) (axa V H l a w d n r)
  have h₀:U≤ajy φ pin msg μ H D π l a w d n r:=
   Submodule.span_mono (Set.image_mono fun _ h=>⟨hv h.1,h.2⟩)
  have h₁:U≤afq φ l a w (w+1):=by
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact hroof _ hP.1
  have h₂:0<y→U≤aab.ahN l (clipped φ a w (a+w-y)):=by
   intro hy
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact jX0 φ (hV hy hP.1)
  letI:Module.Finite E U:=Submodule.finiteDimensional_of_le h₁
  have hx:Submodule.span E (Set.range fun i=>project k φ (f i))≤U:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact aKv (hf i)
  have ht:=Submodule.finrank_mono hx
  rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
  exact ht.trans (hpay r hr _ h₀ h₁ h₂)
 have hb:=aKJ hz hlim
 rw[aKN hh'] at hb
 exact hs.not_ge (hb.trans (Nat.add_le_add hc (bound _ hstop)))
theorem cfD(hh:Atom R H)(hD:0<D.natDegree)(S:ajz k)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)
  (hp:principal φ (toE H))
  (hM:a5k H.totalDegree (Raw.index H) (agd H) y a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,F (μ i)) (∑i,χ i) F x)
  (hL:c6Y.dRW φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
   y c):False:=by
 obtain⟨hz,hq⟩:=adH.bh5 H
 let b:=H.totalDegree
 let u:=Raw.index H
 let g:=agd H
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let z:=ajr (131071+h) (L+t*n) m e
 let top:=a+w-y
 let left:=top-(b+g)
 have ht:H∈adH.frame k b u u u (b+g):=
  adH.bgr.mpr ⟨le_rfl,le_rfl,hz,hq,(aei H).le⟩
 obtain⟨hb,hu,_,_,hl,hy,hs⟩:=hM.aay
 have hty:y+g≤w:=hM.trim
 have h₁:=adH.bnm a w w w top (131071+h) (z+h*a)
 have h₂:=adH.bns hM.whole (w-u) (w-u) (w-u) left h
 have h₃:=adH.bjf hD (show a≤a from le_rfl) hl (show a≤top by unfold top;omega) w w w
 have h₄:=adH.bjf hD (show a-b≤a from Nat.sub_le _ _) hl (show a-b≤left by unfold left top;omega)
  (w-u) (w-u) (w-u)
 have h₅:=bGG.aK5 hM.test ht hh hf hc hχ (131071+h) (z+h*a)
 have h₆:=adH.bnv hh hD hb hu hu hu hs ht (adH.bic (l:=l) S)
  pin msg (fun i=>m-e*(μ i+t*χ i)) (131071+h) (z+h*a)
 have hp':=pay (l+1) a z L h x.base c _ _ _ _ _ _
  (adH.count a w w w top) (adH.count (a-b) (w-u) (w-u) (w-u) left)
  (adH.degree a w w w top) (adH.degree (a-b) (w-u) (w-u) (w-u) left)
  (adH.depth a w w w top) (adH.depth (a-b) (w-u) (w-u) (w-u) left)
  (adH.bjx a w w w top) (adH.bjx (a-b) (w-u) (w-u) (w-u) left)
  _ _ h₁ h₂ h₃ h₄ h₅ h₆ hM.aKV
 exact stop hh hp hL adH.bgx (fun _=>adH.bgw.trans (afg le_rfl adH.bgv))
  (fun _ h=>adH.bmW (.inr le_rfl) (.inr le_rfl) (.inl (aei H)) adH.bgw h) hp'
end aaa.aap.bQN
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
theorem ahE(hy:0<y)
  (hr:∀U:Submodule E (Polynomial Φ),U≤aab.ahN l (c6Y.clipped φ a w (a+w-y))→finrank E U≤b)
  (htest:ai9.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤afq φ l a w (w+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈afq φ l a w (w+1),h≠0→ P t h)
  (hp:c6Y.dRW φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈ajy φ pin msg μ H D π l a w d n y,
   h∈afq φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>ajy φ pin msg μ H D π l a w d n r⊓aab.ahN l (c6Y.clipped φ a w (a+w-y))
 have hw:Antitone W:=by
  intro i j hij
  exact inf_le_inf_right _ (aLn hij)
 have hle (r:ℕ):W r≤afq φ l a w (w+1):=by
  refine le_trans inf_le_left ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact ahQ φ (ajv (ajl hh.1))
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[ai9.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,ad3⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv.1 (hle _ hv) he)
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
-- From SmallLin18 in the 71.18 formalization.
noncomputable section
namespace aaa.Plane.bcB
set_option backward.isDefEq.respectTransparency false
section
open Matrix Finset Polynomial
open scoped Classical
section
variable{E Φ S:Type} [Field E][Field Φ][Algebra E Φ][CommRing S][IsDomain S]
 {d e:ℕ}{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {H:MvPolynomial (Fin 4) E}{f:Polynomial Φ}
 {F G:Polynomial (MvPolynomial (Fin 4) E)}
theorem c6D(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hm:f.Monic)(hn:0<f.natDegree)
  (hF:F.natDegree≤e)(hG:G.natDegree≤e)
  (hfd:∀i,(F.coeff i).totalDegree≤d)(hgd:∀i,(G.coeff i).totalDegree≤d)
  (σ:MvPolynomial (Fin 4) E →+* S)
  (hprime:Prime (F.map σ))(hnd:¬ (F.map σ)∣(G.map σ))
  (hfe:(F.map σ).natDegree=e)(hl:f.natDegree≤e)(hu:e≤f.natDegree)
  (hz:f∣F.map φ.toRingHom)(hw:f∣G.map φ.toRingHom):
  H.totalDegree≤2*d:=by
 have hd:∀i j,(syl F G e e i j).totalDegree≤d:=by
  intro i j
  change ((aef F G e e i).coeff j.val).totalDegree≤d
  induction i using Fin.addCases with
  | left i=>
   rw[bdT,coeff_X_pow_mul']
   split
   · exact hfd _
   simp
  | right i=>
   rw[bdU,coeff_X_pow_mul']
   split
   · exact hgd _
   simp
 have amJ:(syl F G e e).det≠0:=by
  intro hz'
  apply bdS hprime hnd hfe (natDegree_map_le.trans hG) (hn.trans_le hl)
  rw[←det_map,hz',map_zero]
 have hm':=bdL hp hf hH hm (le_trans hl (Nat.le_add_right e e)) hd amJ
 have hv:f.natDegree*H.totalDegree≤(e+e)*d:=by
  apply hm'
  intro i
  refine⟨(aef F G e e i).map φ.toRingHom,
   lt_of_le_of_lt natDegree_map_le (bdR hF hG i),?_,fun j=>coeff_map ..⟩
  induction i using Fin.addCases with
  | left i=>
   rw[bdT,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hz _
  | right i=>
   rw[bdU,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hw _
 apply Nat.le_of_mul_le_mul_left _ hn
 rw[←mul_assoc]
 exact hv.trans (Nat.mul_le_mul_right _ (by omega))
end
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {f:Polynomial Φ}
theorem c6J(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1):
  Module.Finite (Front φ) Φ∧Module.finrank (Front φ) Φ≤1:=by
 have hi:Function.Injective (toFront φ):=by
  apply Function.Injective.of_comp (f:=algebraMap (Front φ) Φ)
  exact show Function.Injective ((algebraMap (Front φ) Φ).comp (toFront φ))
   from by rw[toFront_eq];exact bdp hp hn
 let P:=(bdA E H).map (toFront φ)
 have hd:P.natDegree=1:=by rw[show P=_ from rfl,natDegree_map_eq_of_injective hi,bdz,hg]
 have hP:P≠0:=by intro h;rw[h,natDegree_zero] at hd;contradiction
 have he:Polynomial.aeval (axis φ 3) P=0:=(bdC φ H).trans ((hp H).mpr (dvd_refl H))
 have hi':IsIntegral (Front φ) (axis φ 3):=IsAlgebraic.isIntegral ⟨P,hP,he⟩
 have hm:=IntermediateField.adjoin.finrank hi'
 have hp':0<Module.finrank (Front φ) Φ:=by
  rw[←IntermediateField.finrank_top',←bdy hf]
  letI:=IntermediateField.adjoin.finiteDimensional hi'
  exact Module.finrank_pos
 refine⟨Module.finite_of_finrank_pos hp',?_⟩
 rw[bdy hf,IntermediateField.finrank_top'] at hm
 rw[hm,←hd]
 exact natDegree_le_of_dvd (minpoly.dvd _ _ he) hP
variable[Fact (Irreducible f)]
theorem c6O(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1)
  (hm:f.Monic):
  ∃P:Polynomial (Three E),P≠0∧P.natDegree≤1*f.natDegree ∧
   (P.map (bcS φ f)).eval (AdjoinRoot.root f)=0:=by
 obtain⟨hfin,hr⟩:=c6J hp hf hn hg
 letI:Module.Finite (Front φ) Φ:=hfin
 letI:=(AdjoinRoot.powerBasis hm.ne_zero).finite
 letI:Module.Finite (Front φ) (AdjoinRoot f):=Module.Finite.trans Φ _
 let t:=AdjoinRoot.root f
 let A:=minpoly (Front φ) t
 have hA:A≠0:=minpoly.ne_zero (IsIntegral.of_finite _ _)
 have ha:A.natDegree≤1*f.natDegree:=by
  apply(minpoly.natDegree_le t).trans
  rw[←Module.finrank_mul_finrank (Front φ) Φ (AdjoinRoot f),
   (AdjoinRoot.powerBasis hm.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact Nat.mul_le_mul_right _ hr
 obtain⟨P,c,hc,hd,he⟩:=bdq (bdx φ) A
 refine⟨P,?_,hd.trans ha,?_⟩
 · intro h
   rw[h,Polynomial.map_zero] at he
   exact mul_ne_zero (C_ne_zero.mpr hc) hA he.symm
 have he':bcS φ f=(algebraMap (Front φ) (AdjoinRoot f)).comp (toFront φ):=by
  rw[IsScalarTower.algebraMap_eq (Front φ) Φ (AdjoinRoot f),
   RingHom.comp_assoc,toFront_eq]
  rfl
 rw[he',←Polynomial.map_map,he,eval_map,←aeval_def,map_mul]
 exact mul_eq_zero_of_right _ (minpoly.aeval (Front φ) t)
theorem c6K(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1)
  (hm:f.Monic):∃P,bcC φ f P∧P.natDegree≤f.natDegree:=by
 obtain⟨Q,hQ,hd,hz⟩:=c6O hp hf hn hg hm
 obtain⟨P,hP,hdv,hz'⟩:=bdD (bcV φ f) Q hQ
  ((bdE _ _ _).trans hz)
 have hne:P.map (bdi φ)≠0:=by
  intro he
  exact hP.ne_zero (Polynomial.map_injective _ (bdp hp hn)
   (he.trans (Polynomial.map_zero _).symm))
 have hl:=(natDegree_le_of_dvd ((bde _).mp hz') hne).trans natDegree_map_le
 have hnf:0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have hup:=(natDegree_le_of_dvd hdv hQ).trans hd
 refine⟨P,⟨hP,hl,by omega,fun R=>⟨?_,?_⟩⟩,by omega⟩
 · intro hR
   apply bds hP (hnf.trans_le hl) _ (bdt hp hn f) (AdjoinRoot.root f)
   · rwa[←bdE]
   rwa[←bdE]
 rintro ⟨S,rfl⟩
 rw[map_mul,hz',zero_mul]
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
theorem principal_one(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hg:H.degreeOf 3=1)(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i)):
  ∃F:MvPolynomial (Fin 3) (bcD E f),
   (F≠0∧ ∀Q,τ Q=0↔F∣Q)∧1≤F.degreeOf 2:=by
 obtain⟨P,hP,_⟩:=c6K hp hf hn hg hm
 have ht:=bcY hm hi
 refine⟨carry (bcW E f) P,bcL hτ ht hP,?_⟩
 by_contra! hx
 apply hP.prime.ne_zero
 apply bdn hp hn (bcZ hm hi) ((hP.afN _).mpr (dvd_refl _))
 intro j
 exact Nat.eq_zero_of_le_zero ((bcI (P:=P) ht j 2).trans (by omega))
theorem degree_one{F:MvPolynomial (Fin 3) (bcD E f)}
  (hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)(hg:H.degreeOf 3=1)
  (hm:f.Monic)(hs:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:F.degreeOf 2=1):
  H.totalDegree≤2*F.totalDegree:=by
 obtain⟨P,hP,hu⟩:=c6K hp hf hn hg hm
 have hb:=ad2 hm hi hτ hF hP
 have ht:=bcZ hm hi
 have hz:=bdd hp hn ht hP (fun j=>(hb j).2.trans_eq hx)
 obtain⟨c,hc⟩:=bdg d₀ hP hz
 have ha:∀j,((bc5 P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[bc5,Polynomial.coeff_map]
  exact(totalDegree_rename_le _ _).trans (hb j).1
 have hmoving:∀j,((agu d₀ P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[agu,bc9]
  exact(bc1 _ _).trans (ha j)
 have hH:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 have hn':0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have he:(bc5 P).natDegree≤P.natDegree:=Polynomial.natDegree_map_le
 refine c6D hp hf hH hm hn' he ((bda _ _).trans he)
  ha hmoving (Projection.apF c).toRingHom ?_ ?_ ?_ hP.lower hu ?_
   (bc3 hn hd hs hP)
 · rw[bc7];exact hP.prime
 · rwa[bc7]
 · rw[bc7]
 rw[bc6,←bde,hP.afN]
end
end aaa.Plane.bcB
end
-- From LinFlex18 in the 71.18 formalization.
noncomputable section
namespace aaa.Plane.bcB
set_option backward.isDefEq.respectTransparency false
open MvPolynomial abk.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
theorem c6C[CharP E 2130706433](Q R:Three E)(h:Q.degreeOf 2<2130706433)
  (he:pderiv 2 Q=Q*R):Q.degreeOf 2=0:=by
 by_contra hn
 have hd:pderiv 2 Q=0:=by
  by_contra hc
  have hm:Q*R≠0:=he ▸ hc
  have ha:(pderiv 2 Q).degreeOf 2≤Q.degreeOf 2-1:=by
   rw[degreeOf_le_iff]
   intro ν hν
   have hh:ν+Finsupp.single 2 1∈Q.support:=by
    rw[mem_support_iff] at hν ⊢
    rw[coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
   have hx:=le_degreeOf_of_mem_support 2 hh
   simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hx
   omega
  rw[he,degreeOf_mul_eq (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at ha
  omega
 apply hn
 refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun ν hν=> ?_)
 by_contra! hx
 let μ:=ν-Finsupp.single 2 1
 have heq:μ+Finsupp.single 2 1=ν:=Finsupp.sub_add_single_one_cancel hx.ne'
 have hv:μ 2+1=ν 2:=by simpa using DFunLike.congr_fun heq 2
 have hlt:=(le_degreeOf_of_mem_support 2 hν).trans_lt h
 have hc:(ν 2:E)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact fun hdv=>hlt.not_ge (Nat.le_of_dvd hx hdv)
 have ha:=coeff_pderiv (i:=2) Q μ
 rw[heq,←Nat.cast_add_one,hv,hd] at ha
 exact mul_ne_zero (mem_support_iff.mp hν) hc (by simpa using ha.symm)
theorem c6N[CharP E 2130706433](hp:aab.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hP:bcC φ f P)(hx:∀i,(P.coeff i).degreeOf 2<2130706433):
  bcV φ f (bdb P)≠0:=by
 intro hz
 obtain⟨Q,hQ⟩:=(hP.afN _).mp hz
 have hd:Q.natDegree=0:=by
  by_cases hq:Q=0
  · rw[hq,Polynomial.natDegree_zero]
  have he:(bdb P).natDegree≤P.natDegree:=bda _ _
  rw[hQ,Polynomial.natDegree_mul hP.prime.ne_zero hq] at he
  omega
 apply hP.prime.ne_zero
 apply bdn hp hn ht ((hP.afN _).mpr (dvd_refl P))
 intro j
 apply c6C _ (Q.coeff 0) (hx j)
 rw[←bdc,hQ]
 have he:=congrArg (fun t=>(P*t).coeff j) (Polynomial.eq_C_of_natDegree_eq_zero hd)
 exact he.trans (Polynomial.coeff_mul_C _ _ _)
theorem c6B[CharP E 2130706433]{F:MvPolynomial (Fin 3) (bcD E f)}
  (hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)(hg:H.degreeOf 3=1)
  (hm:f.Monic)(hs:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:H.totalDegree≤64):
  H.totalDegree≤2*F.totalDegree:=by
 obtain⟨P,hP,hu⟩:=c6K hp hf hn hg hm
 have hb:=ad2 hm hi hτ hF hP
 have ht:=bcZ hm hi
 by_contra! hh
 apply hh.not_ge
 have hz:=c6N hp hn ht hP (fun j=>by
  have hv:=(degreeOf_le_totalDegree (P.coeff j) 2).trans (hb j).1
  omega)
 obtain⟨c,hc⟩:=bdg d₀ hP hz
 have ha:∀j,((bc5 P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[bc5,Polynomial.coeff_map]
  exact(totalDegree_rename_le _ _).trans (hb j).1
 have hmoving:∀j,((agu d₀ P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[agu,bc9]
  exact(bc1 _ _).trans (ha j)
 have hH:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 have hn':0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have he:(bc5 P).natDegree≤P.natDegree:=Polynomial.natDegree_map_le
 refine c6D hp hf hH hm hn' he ((bda _ _).trans he)
  ha hmoving (Projection.apF c).toRingHom ?_ ?_ ?_ hP.lower hu ?_
   (bc3 hn hd hs hP)
 · rw[bc7];exact hP.prime
 · rwa[bc7]
 · rw[bc7]
 rw[bc6,←bde,hP.afN]
end aaa.Plane.bcB
end
-- From LinCost18 in the 71.18 formalization.
noncomputable section
namespace aaa.aab.bFZ
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.bcB abm Gauge aaf
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
def c6E(b u a w m:ℕ):=
 max (c6A u w m+1) (u^2*(a+3)+6*b*m-(2+3*((b+1)/2))*u*m)
def c6G(b u a w m d j:ℕ):=
 let A:=c6E b u a w m
 let W:=c6A u w m
 (slope b u A W (a+3) (w+3)-m*aaK d j A W)^3/(216*volume b u A W^2)
def boT(b u a w m:ℕ):=
 c6G b u a w m ((b+1)/2) 2
theorem Limit.c6F{b u a w m d j r:ℕ}(h:Limit b u d j m a w r)(hu:0<u):
  r≤c6G b u a w m d j:=by
 let W:=c6A u w m
 let A:=c6E b u a w m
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
theorem c6R[CharP E 2130706433][Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=1)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:H.totalDegree≤64)(hu:0< idx H)
  (hm:f.Monic)(hz:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤boT H.totalDegree (idx H) a w m:=by
 let τ:=MvPolynomial.aeval (R:=bcD E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=principal_one hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (bcZ hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=c6S F
 have h₁:=c6B hp hf hn hd hg hm hz hi hτ hF hb
 refine Limit.c6F ?_ hu
 exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
theorem c6H[CharP E 2130706433][Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=1)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:1≤H.totalDegree)(hb':H.totalDegree≤64)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤afq φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.agQ E δ P k):
  finrank E V≤(l-k)*boT H.totalDegree (idx H) a w (k+1):=by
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
   exact c6R hp hf hn hd hg hx hs (by omega) hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end aaa.aab.bFZ
end
-- From FlyTier18 in the 71.18 formalization.
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.aab.ai9
open Finset Module adI Biv
open scoped Classical
variable{a b c d e l m n r t u w i j:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {Q:Submodule E M}{W:ℕ→ Submodule E M}
 {N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→M→ Prop}
 {xs:List (ℕ×ℕ)}{o:aap.aiH}
variable{k:Type} [Field k]{H:ahI k}{V:Submodule k (ahJ k)}
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {z:ahJ k→M}
theorem c6P[Module.Finite k V][Module.Finite E Q]
  (hz:faithful H E z)(hv:V≤aGB k l a w d n)
  (hQ:∀h∈V,z h∈Q)(hr:finrank E Q≤b)
  (htest:test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀S:Submodule E M,S≤Q →
    (∀h∈S,h≠0→ ¬P i h)→finrank E S≤L i)
  (hend:L t=0)
  (hp:(l+1)*o.cap+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃i y,N i y=true∧ ∃h∈aKz E z (axa V H l a w d n y),h∈Q∧h≠0∧P i h:=by
 let W:=fun r=>aKz E z (axa V H l a w d n r)
 have hw:Antitone W:=fun _ _ h=>aLn h
 have hle (r:ℕ):W r≤Q:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact hQ h hh.1
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,ad3⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(integrate hfin hw hi hpath hc).2.trans ad3
 rw[Nat.Ico_zero_eq_range] at hsum
 have h₀:∀h∈axa V H l a w d n o.z,Polynomial.C H∣h:=by
  intro h hh
  apply aLq hz
  have hrow:finrank E (W o.z)=0:=Nat.eq_zero_of_le_zero (hend ▸ hc _ _ ht)
  have hw₀:=Submodule.finrank_eq_zero.mp hrow
  have hmem:z h∈W o.z:=aKv hh
  rwa[hw₀,Submodule.mem_bot] at hmem
 refine hp.not_ge (aKK hz hv (aav:=fun r=>finrank E (W r)) ?_ h₀ hsum)
 intro r _ m f hf hi
 have hf₀:=hfin r
 have hs:Submodule.span E (Set.range fun j=>z (f j))≤W r:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact aKv (hf i)
 have hr:=Submodule.finrank_mono hs
 rwa[finrank_span_eq_card hi,Fintype.card_fin] at hr
end aaa.aab.ai9
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.c6y
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 bF8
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
def agx(b u a w l i:ℕ):=(l-i)*bFZ.boT b u a w (i+1)
def test(o:aiH)(row:ai8)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000∧1≤b∧b≤64∧0<u∧agx b u a w l (u*(w+3)/6+6)=0) &&
 ai9.test o (ai8.aaX row b u a w l e p)
  (agx b u a w l) (ai6.initial a w b u l) l (u*(w+3)/6+6)
theorem interpolate[CharP E 2130706433]{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:ajz k)(abw:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=1)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,ai8.aaX row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=bF8.ajm hh hD (S.aAn (l:=l)) hf hc hχ hM
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.aay.1
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.aay.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl,hb,hb',hu,hstop⟩,hcheck⟩:=hcheck
 have hsm':12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 refine ai9.c6P (Q:=afq φ l a w (w+1)) (P:=fun i h=>agQ E δ₀ h i)
  (ajw hφ hh) ajl (fun P hP=>ahQ φ (ajv (ajl hP)))
  ?_ hcheck ?_ hstop h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
 intro i y hnode U hsV hbad
 have hi:0< i:=by
  exact ai8.aju hnode
 have hflex:=bFZ.c6H hφ hr hn hd hg hx hse
  (by rwa[ajn]) (by rwa[ajn]) (by rwa[ajo])
  abw h₂ h₃ hi hl hsm' hsV hbad
 rw[ajn,ajo] at hflex
 exact hflex
end aaa.aap.c6y
end
-- From FlyApply18 in the 71.18 formalization.
noncomputable section
namespace aaa.aap
set_option backward.isDefEq.respectTransparency false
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
namespace c6y
open bF8
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
theorem c6I{χ:I→ℕ}{fee:a4v}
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
  (hdg:(toE H).degreeOf 3=1)(hhz:row.aaN=1)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=interpolate hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.afN _ hz) (he _ hz) hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.aPM (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2.1 hnode τ.anE ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact aS6 τ (.inl ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz) h1 h2
variable{χ:I→ℕ}{N:ℕ}{U:ℕ}
def c6x(b u L h n s U r p:ℕ)(row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  test o row b u a w l e p=true ∧
  aji b u a w l m e r t L h n o.cap s U fee
structure c6z(b u N p:ℕ) (row:ai8):Prop where
 ok:ai8.anJ b u row
 base:ajA b u N p 0
 extra:ajA b u N (p+1) 0
 aaN:row.aaN=1
 s:b-1≤row.s
 t:u-3+1≤row.t
local notation "activeSites" => aeZ (toE H) jets (akt fam jets H)
theorem c6Q
    (τ : bF6 ρ fam D S)
    (hh : Raw.Rich fam jets R H N) (g : bGa k fam jets)
    (hφ : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hd : aeO φ (toE H) g.d δ₀)
    (hdg : (toE H).degreeOf 3=1)
    (hμ : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (hχ : ∀ i,χ i≤r) (hmark : bF7 ρ fam χ n)
    (hc₀ : c6z H.totalDegree (Raw.index H) N p row)
    (hp : c6x H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree n (∑ i,μ i) (∑ i,χ i) r p row)
    (hj : j≤1100000000)
    (hh₁ : altitude (131071+D.natDegree) H ≤ j) : False := by
  obtain ⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩ := hp
  obtain ⟨hok,hc,hc',hz,hb,hu⟩ := hc₀
  have hv := hc'.regular hh.full g.toMidSetup hh.aaS
  have hs : activeSites ⊆ akt fam jets H := filter_subset ..
  obtain ⟨T,hT,hcard,hmark'⟩ := hmark _ (hs.trans hh.full.inside) _ hv
  have hv' : 0+1000000*(p+4)<T.card :=
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide : 0<1000000)) 0).trans_le hcard
  have ht := hc.aaS.trans_lt hv'
  have h' := hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
  have hR : aeU k (toE H) :=
    (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
  have he : ∀ z∈T,eval (jets z) (pderiv 3 (toE H))≠0 :=
    fun _ hz => (mem_filter.mp (hT hz)).2
  have h₃ : pderiv 3 (pderiv 3 (toE H))=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have := degreeOf_pderiv_le_sub_one 3 (toE H);omega)
  have hw : abo Fin.val (Raw.index H) (toE H) := Finset.sup_le_iff.mp h'.index.le
  have hl : Law (toE H) 3 H.totalDegree (Raw.index H) := ⟨h'.degree.le,hw,fun i _ => by omega⟩
  have hrun : bGe (toE H) g.d jets T row.s row.t :=
    bGe.linear (g.afc h'.inside) h'.afN he hl (hok.positive.trans hok.bn4) hb hu h₃
  rw [zero_add] at hv'
  exact c6I τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide : 1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa [zero_add])) hd hrun hdg hz hok (by exact_mod_cast hv')
    hcheck hμ hχ hmark' hfund
end c6y
end aaa.aap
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
theorem jXO(hy:0<y)
  (hr:∀U:Submodule E (Polynomial Φ),U≤aab.ahN l (c6Y.clipped φ a w (a+w-y))→finrank E U≤b)
  (htest:ai9.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤afq φ l a w (w+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:L t=0)
  (hp:c6Y.dRW φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈ajy φ pin msg μ H D π l a w d n y,
   h∈afq φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>ajy φ pin msg μ H D π l a w d n r⊓aab.ahN l (c6Y.clipped φ a w (a+w-y))
 have hw:Antitone W:=by
  intro i j hij
  exact inf_le_inf_right _ (aLn hij)
 have hle (r:ℕ):W r≤afq φ l a w (w+1):=by
  refine le_trans inf_le_left ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact ahQ φ (ajv (ajl hh.1))
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[ai9.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,ad3⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv.1 (hle _ hv) he)
 have hi:=hr (W 0) inf_le_right
 have hsum:=(ai9.integrate hfin hw hi hpath hc).2.trans ad3
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ hx
   letI:=hfin r
   exact Submodule.finrank_mono (show U≤W r from le_inf hu (hx hy))
 intro h htower hroof
 let U:=ajy φ pin msg μ H D π l a w d n o.z⊓afq φ l a w (w+1)
 have hU:U≤afq φ l a w (w+1):=inf_le_right
 letI:Module.Finite E U:=Submodule.finiteDimensional_of_le hU
 have hcap:=hbound t _ ht U hU (fun p hp he=>hbad t _ ht p hp.1 hp.2 he)
 rw[hend] at hcap
 have hzero:=Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hcap)
 have hh:h∈U:=⟨htower,hroof⟩
 rwa[hzero,Submodule.mem_bot] at hh
end aaa.aap.bQN
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bQN
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 bF8
open scoped Classical
/-- Select the existing plain or slanted angular test. -/
def jXM(d5i:Bool)(row:ai8)(b u a w l e p:ℕ):ℕ→ℕ→Bool:=
 if d5i then cfA.cfE row b u a w l e p else ai8.aaX row b u a w l e p
private theorem jXN{d5i:Bool}{row:ai8}{b u a w l e p i y:ℕ}
  (h:jXM d5i row b u a w l e p i y=true):0< i:=by
 cases d5i
 · change ai8.aaX row b u a w l e p i y=true at h
   exact ai8.aju h
 · change cfA.cfE row b u a w l e p i y=true at h
   exact cfA.aju h
def jXA(d5i:Bool)(o:aiH)(row:ai8)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000∧1≤b∧b≤64∧0<u ∧
  c6y.agx b u a w l (u*(w+3)/6+6)=0) &&
 ai9.test o (jXM d5i row b u a w l e p)
  (c6y.agx b u a w l) (ai6.initial a w b u l) l (u*(w+3)/6+6)
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Algebra E Φ]
 [CharP k 2130706433][CharP E 2130706433][Infinite E][CharP Φ 2130706433]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a w n p l m e r t yc:ℕ}{R H:ahI k}{D:Polynomial k}{o:aiH}{row:ai8}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ χ:ι→ℕ}{fee:bGG}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- The trimmed store is charged at the original Fly18 full-roof price. -/
theorem jXC{d5i:Bool}{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:ajz k)(abw:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hg:(toE H).degreeOf 3=1)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hcheck:jXA d5i o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:a5k H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) id fee):
  ∃i y,jXM d5i row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=cfD (F:=id) hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.aay.1
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.aay.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hsmall
 simp only[jXA,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨_,hc',hl,_,_,_,hstop⟩,hcheck⟩:=hcheck
 have hsm':12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 refine jXO hM.aay.2.2.2.2.2.1 (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ hstop h₁
 · intro V hV
   have hv:=Submodule.finrank_mono (hV.trans (c6Y.d2Y φ a w (a+w-yc) l))
   rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo] at hv
   exact hv
 intro i y hnode V hsV hbad
 have hflex:=bFZ.c6H hφ hr hn hd hg hx hse
  (by rwa[ajn]) (by rwa[ajn]) (by rwa[ajo])
  abw h₂ h₃ (jXN hnode) hl hsm' hsV hbad
 rwa[ajn,ajo] at hflex
/-- The trimmed store is charged at the original quadratic full-roof price. -/
def jXD(o:aiH)(row:ai8)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (cfA.cfE row b u a w l e p)
  (fun k=>(l-k)*bFZ.dcD b u a w (k+1))
  (ai6.initial a w b u l) l (ai5.last 6 row.q u w)
theorem jXF{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:ajz k)(abw:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree)(hb':H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)(hcheck:jXD o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:a5k H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) id fee):
  ∃i y,cfA.cfE row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=cfD (F:=id) hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.aay.1
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.aay.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hsmall
 simp only[jXD,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨_,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 have htest:cfA.cfE row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  exact cfA.aju htest
 refine ahE hM.aay.2.2.2.2.2.1 (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · intro V hV
   have hv:=Submodule.finrank_mono (hV.trans (c6Y.d2Y φ a w (a+w-yc) l))
   rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo] at hv
   exact hv
 · intro i y hnode V hs hbad
   have hi:0< i:=by
    exact cfA.aju hnode
   have hh':=bFZ.degreeBound hφ hr hn hd hg hx hse
    (by rwa[ajn]) (by rwa[ajn]) (by rwa[ajo])
    abw h₂ h₃ hi hl hsm hs hbad
   rwa[ajn,ajo] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=ai5.ajh.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:agP.width (toE H)≤_)
 have hp:=ai5.ajq hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[ajo] at hp
 exact ai5.ajb hφ hr hn hQ h₀ hz hp
end aaa.aap.bQN
end
end
section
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
namespace bQN
open bF8
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
variable{yc:ℕ}
theorem jXB{d5i:Bool}{χ:I→ℕ}{fee:bGG}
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
  (hdg:(toE H).degreeOf 3=1)(hhz:row.aaN=1)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:jXA d5i o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:a5k H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) id fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=jXC hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hdg (h.afN _ hz) (he _ hz) hp hf₀
 simp only[jXA,Bool.and_eq_true,decide_eq_true_eq] at hp
 have hdeg:H.degreeOf 3≤1:=by
  have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
   rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
  exact(heq ▸ hdg).le
 cases d5i
 · refine ai6.aPM (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2.1 hnode τ.anE ?_
   intro z hz i' j' h1 h2
   exact aS6 τ (.inl ⟨hhz,hdeg⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz) h1 h2
 · refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2.1 hnode τ.anE ?_
   intro z hz
   exact bGx τ (.inl ⟨hhz,hdeg⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
theorem jXE{χ:I→ℕ}{fee:bGG}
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
  (hdg:(toE H).degreeOf 3=2)(hhz:row.aaN=2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:jXD o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:a5k H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) id fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=jXF hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.afN _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[jXD,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact bGx τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end bQN
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bQN
open Finset Module MvPolynomial adI Biv aae aab abk.Geometry abk.agR Raw c6Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E Φ:Type} [Field k] [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U y i j v:ℕ}
 {ι:Type} {pin msg:ι→k} {μ χ:ι→ℕ} {H R:ahI k}
 {S:ajz k} {D:Polynomial k} {π:ahJ k →ₗ[k] ahJ k}
 {F:ℕ→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open adH
variable [Fintype ι] [CharP k 2130706433] {x:bGG}
private theorem jXY (z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ A B:ℕ)
  (h₁:(n+h*a)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+h*a)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
  (h₄:s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
  (h₅:x+B≤262144*δ+A+v) (h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀+z*A <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁+z*B):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z h₁
 have hw:=Nat.mul_le_mul_left z h₅
 have hv:=congrArg (z * ·) h₂
 clear h₁ h₂ h₅
 ring_nf at hu hw hv h₃ h₄ h₆ h₇ ⊢
 omega
theorem jXU (hh:Atom R H) (hD:0<D.natDegree) (S:ajz k)
  (hf:∀i,ajj (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)
  (hM:a5k H.totalDegree (Raw.index H) (agd H) y a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,F (μ i)) (∑i,χ i) F x)
  : let d:=131071+D.natDegree
   let L:=altitude d H
   let z:=ajr d (L+t*n) m e+D.natDegree*a
   (l+1)*c+(l+1)*adH.volume (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H)
    (a+w-y-(H.totalDegree+agd H)) d (z-L) <
   finrank k (adH.bnt pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w w w
    (a+w-y) (Raw.index H) (Raw.index H) (H.totalDegree+agd H) d z):=by
 obtain⟨hz,hq⟩:=adH.bh5 H
 let b:=H.totalDegree
 let u:=Raw.index H
 let g:=agd H
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let z:=ajr (131071+h) (L+t*n) m e
 let top:=a+w-y
 let left:=top-(b+g)
 have ht:H∈adH.frame k b u u u (b+g):=
  adH.bgr.mpr ⟨le_rfl,le_rfl,hz,hq,(aei H).le⟩
 obtain⟨hb,hu,_,_,hl,hy,hs⟩:=hM.aay
 have hty:y+g≤w:=hM.trim
 have h₁:=adH.bnm a w w w top (131071+h) (z+h*a)
 have h₂:=adH.bns hM.whole (w-u) (w-u) (w-u) left h
 have h₃:=adH.bjf hD (show a≤a from le_rfl) hl (show a≤top by unfold top;omega) w w w
 have h₄:=adH.bjf hD (show a-b≤a from Nat.sub_le _ _) hl (show a-b≤left by unfold left top;omega)
  (w-u) (w-u) (w-u)
 have h₅:=bGG.aK5 hM.test ht hh hf hc hχ (131071+h) (z+h*a)
 have h₆:=adH.bnv hh hD hb hu hu hu hs ht (adH.bic (l:=l) S)
  pin msg (fun i=>m-e*(μ i+t*χ i)) (131071+h) (z+h*a)
 exact jXY (l+1) a z L h x.base c _ _ _ _ _ _
  (adH.count a w w w top) (adH.count (a-b) (w-u) (w-u) (w-u) left)
  (adH.degree a w w w top) (adH.degree (a-b) (w-u) (w-u) (w-u) left)
  (adH.depth a w w w top) (adH.depth (a-b) (w-u) (w-u) (w-u) left)
  (adH.bjx a w w w top) (adH.bjx (a-b) (w-u) (w-u) (w-u) left)
  _ _ h₁ h₂ h₃ h₄ h₅ h₆ hM.aKV
end aaa.aap.bQN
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
open bF8
namespace bQN
open Plane
open aaf
variable {δ₀:Derivation ℤ Φ Φ} {yc:ℕ}
theorem jXZ {χ:I→ℕ} {fee:bGG}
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
  (hdeg:(row.aaN=1∧(toE H).degreeOf 3≤1)∨(row.aaN=2∧(toE H).degreeOf 3≤5))
  (hguard:Multiplicity φ δ₀ row.mult∨(row.mult=2∧Plane.bnF.cfr φ δ₀ (width (toE H))))
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.dcB row H.totalDegree (Raw.index H) a w l e p 0=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:a5k H.totalDegree (Raw.index H) (c6Y.agd H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) id fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 have h₁:(toE H).totalDegree≤a:=(ajn _).le.trans hf₀.aay.1
 have h₂:idx (toE H)≤w:=(ajo _).le.trans hf₀.aay.2.1
 have h₄ (t:ℕ):=(ah7 hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [ajn,ajo] at h₄
 have hsav:=aiH.jXW hp ((ahg (toE H)).trans h.index.le) hQ
  (Plane.aPF h.derivative) h₄
 have hv:=jXU (F:=id) hA τ.positive S hμ IRSProfile.card_index hχ hf₀
 have hr (i:ℕ):=ahV hφ (ajp hA.prime.ne_zero) h₁ h₂ l i
 simp_rw [ajn,ajo] at hr
 obtain⟨v,hv',y,hy,hy',hny⟩:=adH.bgu (ajw hφ hA)
  (Or.inr le_rfl) (Or.inr le_rfl) (Or.inl (c6Y.aei H)) adH.bgw
  (ahX φ l a w) (ahW φ l a w) (fun _=>ahU) (fun i _=>hr i)
  (fun P hP=>ahQ φ (adH.bgt (afg le_rfl adH.bgv (adH.bgw hP))))
  hsav hv
 have hy'₀:y∈ajy φ (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l)
   l a w (131071+D.natDegree) (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
   (o.aQg w (Raw.index H) (width (toE H)) v):=by
  apply Submodule.span_mono (Set.image_mono ?_) hy
  intro P hP
  exact⟨adH.bgx hP.1,hP.2⟩
 obtain⟨he',ha,_,_,_,hs',hl,_⟩:=aiH.jXV hp
 obtain⟨i,hw,_,hnode⟩:=aiH.jXX hp
  ((ahg (toE H)).trans h.index.le) hQ (Plane.aPF h.derivative) hv'
 have hg:Gauge.agQ E δ₀ y i:=by
  rcases hguard with hm|⟨h₂,hg⟩
  · exact Plane.ae8 hφ hf hsep hd hb (by rwa[ajn]) hm hw hny hy'
  rw[h₂] at hw
  exact hg ((hf₀.aay.2.2.2.2.1).trans hl.le) hw hny hy'
 refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3
  ((ahW φ l a w (Nat.succ_le_succ hv')) hy') hny hg he' hl hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact bGx τ hdeg hμ hη hφ hf₀.allowed rfl le_rfl hy'₀ hz (hs hz) (he _ hz)
def jXT (b u gc L h n s U r p:ℕ) (row:ai8):Prop:=
 ∃(a w l m e t cover:ℕ) (o:aiH) (fee:bGG),
  o.dcB row b u a w l e p 0=true ∧
  a5k b u gc cover a w l m e r t L h n o.cap s U id fee
def jXJ (d mult top b u gc N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) 0 ∧
  jXT b u gc L h n s U r p row ∧
  row.q=top∧row.mult=mult∧row.aaN=(if d=2 then 2 else 1) ∧
  (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem c7f
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdeg:(toE H).degreeOf 3≤(if d=2 then 5 else 1))
  (hw:width (toE H)≤top)
  (hguard:Multiplicity φ δ₀ mult∨(mult=2∧Plane.bnF.cfr φ δ₀ (width (toE H))))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:jXJ d mult top H.totalDegree (Raw.index H) (c6Y.agd H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,cover,o,fee,hcheck,hfund⟩,hq,hm,hz,hs',ht'⟩:=hplans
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
 refine jXZ τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun ?_ ?_ (by rwa[hq]) hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
 · by_cases hd₂:d=2
   · exact .inr ⟨by simpa only[hd₂,ite_true] using hz,by simpa only[hd₂,ite_true] using hdeg⟩
   exact .inl ⟨by simpa only[hd₂,ite_false] using hz,by simpa only[hd₂,ite_false] using hdeg⟩
 rw[hm]
 exact hguard
end bQN
end aaa.aap
end
end
end
section
section
/-!
The auction on the last coefficient extends beyond the degree of the
moving polynomial.  The term 2*l*score₀ in JetFacet.single_base pays for
the part of the contact above l.  The underlying single-factor and moving
estimates are those of JetFacet and JointToll.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{h:Polynomial Φ}
 {a l:ℕ}{z:Φ}{v:abn Φ}{μ τ σ α β:ℚ}
def arf(μ σ L k:ℚ):=
 μ*bnX μ (min σ L) k*(min σ L-k)+2*L*μ*(σ-min σ L)
theorem sCF(hμ:0<μ)(hk:0<α)(ha:α< min σ τ):
  0<arf μ σ τ α:=by
 have ht:=hk.trans ha
 have hl:=ht.trans_le (min_le_right σ τ)
 exact add_pos_of_pos_of_nonneg
  (mul_pos (mul_pos hμ (bnY _ ht hk)) (sub_pos.mpr ha))
  (mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left σ τ)))
theorem sCG(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)
  (hc:μ≤1/40)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤min σ l)(hs:μ*σ≤score v μ (taylor z h)):
  aMy v (collision h l) (arf μ σ l a):=by
 rcases le_total σ (l:ℚ) with ht₀|ht₀
 · rw[min_eq_left ht₀] at ha
   simpa only[arf,min_eq_left ht₀,sub_self,mul_zero,add_zero] using
    ktZ ht hz hμ hh hl hu ha ht₀ hs
 refine(kt6 ht hz hμ hc hh hl).mono ?_
 rw[min_eq_right ht₀] at ha
 rw[arf,min_eq_right ht₀,bnX,if_pos hc,aaD]
 have h₁:μ*σ≤ score v 0 h+μ*lift v μ z h:=by
  rw[aNY hμ,aaK,add_sub_cancel];exact hs
 have h₂:μ*lift v μ z h≤μ*l:=by
  rw[aNY hμ]
  exact(aNZ hz hμ.le hh).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hμ.le)
 linarith only[mul_le_mul_of_nonneg_left h₁ (show 0≤(l:ℚ) by positivity),
  mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ha),
  mul_nonneg hμ.le (sq_nonneg (lift v μ z h-l))]
theorem sCH(hμ:0<μ)(hk:0<α)(ha:α≤β)(hb:β≤min σ τ):
  (min σ τ*min σ τ-β*β)*arf μ σ τ α ≤
   arf μ σ τ β*(min σ τ*min σ τ):=by
 have ht:=(hk.trans_le (ha.trans hb)).trans_le (min_le_right σ τ)
 have hp:=mul_nonneg (show 0≤2*τ*μ by positivity)
  (sub_nonneg.mpr (min_le_left σ τ))
 unfold arf
 linarith only[kt2 hμ hk ha hb,mul_nonneg (sq_nonneg β) hp]
end aaa.Gauge
end
end
section
/-! Extends the local and deck arguments in middle_check’s SlideJet19 and SiftJet18. The moving polynomial keeps the common ceil cutoff. -/
section RidgeFacetToll
set_option backward.isDefEq.respectTransparency false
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
private theorem sCW{τ₀ q r v:ℚ}
  (hp:0<τ₀)(hle:τ₀≤τ)(hq:τ₀≤q)(hr:r≤τ)(hr₀:0≤r)
  (hv:min q r*r≤v):r*r/(τ*τ)≤v/(τ₀*τ₀):=by
 have ht:=hp.trans_le hle
 have h₁:r*τ₀≤ min q r*τ:=by
  rcases le_total q r with h | h
  · rw[min_eq_left h,mul_comm q]
    exact mul_le_mul hr hq hp.le ht.le
  rw[min_eq_right h]
  exact mul_le_mul_of_nonneg_left hle hr₀
 have h₂:=mul_le_mul_of_nonneg_left hle hr₀
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only[mul_le_mul h₁ h₂ (by positivity) ((show 0≤r*τ₀ by positivity).trans h₁),
  mul_le_mul_of_nonneg_right hv (show 0≤τ*τ by positivity)]
theorem Local.dSj{τ₀:ℚ}(hτ₀:0<τ₀)(hcut:τ₀≤ min τ l)(hv:Local v φ.toRingHom u)(hd:aNF v δ)(hc:δ z=0)
  (hz:aMy v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:∀f∈parts h,ab0 δ f=0→a<agW h f→f.eval z≠0→lift v μ z f≤0)(hcμ:μ≤1/40)(hs:afy φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (agu δ h l ⌈τ₀⌉₊)≤y →
   collision h l≠0→agu δ h l ⌈τ₀⌉₊ ≠ 0 →
   0<a→(a:ℚ)< min τ l→1≤x/(arf μ τ l a)+y/(τ₀*τ₀):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 let t:=min τ (l:ℚ)
 have h₁:=sCF hμ (by exact_mod_cast ha₀:(0:ℚ)<a) hlt
 have h₂:0<t*t:=mul_pos ht ht
 have h₂':0<τ₀*τ₀:=by positivity
 have h₃:=hv.aOt hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(sCG ht' hz hμ hcμ hh hl hu hlt.le h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂'.le)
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
 have hm':=(f8F (a:=⌈τ₀⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ₀≤(⌈τ₀⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(agW h f:ℚ)≤min τ l
 · have hv₀:=sCW hτ₀ hcut hcast ht'' (Nat.cast_nonneg _) hm'
   have hr:=(sCG hfree hz hμ hcμ hh hl hu ht'' h₃ hn₁).trans hxy
   have hq:=sCH hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤agW h f) ht''
   have hz₂:(t*t-(agW h f:ℚ)*agW h f)/(t*t)≤x/(arf μ τ l a):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ hv₀)
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=hcut.trans (le_of_not_ge ht'')
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂').mpr
  ((mul_le_mul (le_min hcast hh') hh' hτ₀.le (hτ₀.le.trans (le_min hcast hh'))).trans hm'))
end aaa.Gauge
end
end RidgeFacetToll
section RidgeFacetDeck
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
theorem aeT.dSj[CharP Φ 2130706433]
  (hb:aeT B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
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
end RidgeFacetDeck
end
section
/-! A quadratic lower bound on the contact below the degree, continued
with the contribution of the leading coefficient beyond the degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.dRX
open Gauge cfA
def aL6(K x:ℚ):=(38*x+40*K)*(x-K)
def afq(K L x:ℚ):=aL6 K (min x L)+78*L*(x-min x L)
variable{y K L P ε z R B:ℚ}
theorem sCT(hP:0<P)(hR:0<R)(hz:0≤z)
  (h₀:B≤R*aL6 K y)
  (h₁:ε*B≤R*P*(76*y+2*K) ∨
   (ε*B-R*P*(76*y+2*K))^2≤152*R*P^2*(R*aL6 K y-B)):
  B+ε*B*z≤R*aL6 K (y+P*z):=by
 have hh:0≤R*aL6 K y-B:=sub_nonneg.mpr h₀
 have he:0≤R*aL6 K y-B+38*R*P^2*z^2-(ε*B-R*P*(76*y+2*K))*z:=by
  rcases h₁ with h|h
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
     (sub_nonpos.mpr h) hz).trans (add_nonneg hh (by positivity)))
  apply nonneg_of_mul_nonneg_right _ (show 0<152*R*P^2 by positivity)
  linarith only[h,sq_nonneg (76*R*P^2*z-(ε*B-R*P*(76*y+2*K)))]
 unfold aL6 at he ⊢
 linarith only[he]
theorem sCC(hP:0<P)(hR:0<R)(hz:0≤z)(hy:y≤L)
  (h₀:B≤R*aL6 K y)(hl:ε*B≤R*P*(78*L))
  (h₁:ε*B≤R*P*(76*y+2*K) ∨
   (ε*B-R*P*(76*y+2*K))^2≤152*R*P^2*(R*aL6 K y-B)):
  B+ε*B*z≤R*afq K L (y+P*z):=by
 unfold afq
 rcases le_total (y+P*z) L with h|h
 · rw[min_eq_left h,sub_self,mul_zero,add_zero]
   exact sCT hP hR hz h₀ h₁
 let t:=(L-y)/P
 have ht:0≤t:=div_nonneg (sub_nonneg.mpr hy) hP.le
 have hx:y+P*t=L:=by rw[show P*t=L-y from mul_div_cancel₀ _ hP.ne'];ring
 have hz':t≤z:=le_of_mul_le_mul_left (by linarith only[hx,h]:P*t≤P*z) hP
 have h₂:=sCT hP hR ht h₀ h₁
 rw[hx] at h₂
 rw[min_eq_right h]
 linarith only[h₂,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hz'),
  congrArg (fun a:ℚ=>R*(78*L)*a) hx]
theorem sCE(μ S k l:ℚ)(hc:μ≤1/40):
  arf μ (S/1096) l k=μ*afq (1096*k) (1096*l) S/(39*1096^2):=by
 rw[arf,bnX,if_pos hc,aaD]
 have h:min (S/1096) l=min S (1096*l)/1096:=by
  rcases le_total S (1096*l) with h|h
  · rw[min_eq_left h,min_eq_left (show S/1096≤l by linarith)]
  rw[min_eq_right h,min_eq_right (show l≤S/1096 by linarith)]
  ring
 rw[h]
 unfold afq aL6
 ring
theorem sCD(μ y k:ℚ)(hc:μ≤1/40):
  bGG μ (y/1096) k=μ*aL6 (1096*k) y/(39*1096^2):=by
 rw[bGG,bnX,if_pos hc,aaD,aL6];ring
end aaa.aap.dRX
end
end
section
/-! Contact with excess evaluated on the full line and its continuation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.dRX
open Gauge cfA
variable{k l y ε e:ℕ}{μ R B:ℚ}
def Angle(k l e ε y:ℕ)(μ τ:ℚ):Prop:=
 ∀δ:ℕ, ∃ν σ:ℚ,0<ν∧τ≤σ∧ν≤1/40 ∧
  (47205+(ε:ℚ)*δ)*(ν*σ)≤y+(e:ℚ)*δ ∧
  1096*σ≤y+(e:ℚ)*δ∧bGG μ τ k≤arf ν σ l k
theorem angle(he:0<e)(hR:0<R)(hy:(y:ℚ)≤1096*l)(hμ:μ≤1/40)
  (hpay:μ*aL6 (1096*k) y=1096*B/(47205*R))
  (h₀:B≤R*aL6 (1096*k) y)
  (hl:ε*B≤R*(47205*e)*(78*(1096*l)))
  (h₁:ε*B≤R*(47205*e)*(76*y+2*(1096*k)) ∨
   (ε*B-R*(47205*e)*(76*y+2*(1096*k)))^2≤
    152*R*(47205*e)^2*(R*aL6 (1096*k) y-B)):
  Angle k l e ε y μ (y/1096):=by
 intro δ
 let S:=(y:ℚ)+(e:ℚ)*δ
 let ν:=1096/(47205+(ε:ℚ)*δ)
 have hp:0<47205+(ε:ℚ)*δ:=by positivity
 have hν:0<ν:=div_pos (by decide) hp
 have hc:ν≤1/40:=(div_le_iff₀ hp).mpr (by
  linarith only[show 0≤(ε:ℚ)*δ by positivity])
 refine⟨ν,S/1096,hν,div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
  (by decide),hc,?_,?_,?_⟩
 · unfold ν S
   apply le_of_eq
   field_simp
 · unfold S
   linarith
 have h:=sCC (show(0:ℚ)<47205*e by positivity) hR
  (show(0:ℚ)≤δ/47205 by positivity) hy h₀ hl h₁
 rw[show(y:ℚ)+47205*e*(δ/47205)=S by unfold S;ring] at h
 rw[sCD _ _ _ hμ,sCE _ _ _ _ hc,hpay]
 apply div_le_div_of_nonneg_right _ (by positivity)
 unfold ν
 field_simp
<;>linarith only[h]
theorem dSv{m n p y:ℚ}
  (hy:0<y)(hR:0<R)(hB:0<B)(hμ:μ≤1/40)
  (hpay:μ*aL6 (1096*k) y=1096*B/(47205*R))
  (hr:R=p*y*y-1096*(1096*(m+n)+n*y))
  (hb:B=39*1096*m*47205*y*y+1):
  (m+n)/((y/1096)*(y/1096))+n/(y/1096)+m/bGG μ (y/1096) k<p:=by
 rw[sCD _ _ _ hμ,hpay]
 have hh:m/(1096*B/(47205*R)/(39*1096^2))<R/(y*y):=by
  field_simp
 <;>linarith only[hb]
 refine(add_lt_add_right hh _).trans_le ?_
 field_simp
<;>linarith only[hr]
end aaa.aap.dRX
end
end
section
/-! Gross billing and toll from middle_check’s SlideNode19 and Bill18. The new cut uses a quadratic on the full line. -/
noncomputable section
namespace aaa.aap.dRX
set_option backward.isDefEq.respectTransparency false
open ai8
open aaf Gauge abk.Geometry
variable{row:ai8}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
private theorem bn1(ok:ai8.anJ b u row)(a w:ℕ):
  (ai8.aaL row b u a w:ℚ)=36*ai8.bn2 row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.bn4.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold ai8.aaL ai8.bn2
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold aae.mixed
 push_cast
 ring
private theorem bn3(ok:ai8.anJ b u row)(a w:ℕ):
  ai8.bn2 row b u a w≤1000000*(ai8.aav row b u a w:ℚ):=by
 have he:=bn1 ok a w
 have hh:(ai8.aaL row b u a w:ℚ)≤36000000*(ai8.aav row b u a w:ℚ):=by
  exact_mod_cast (show ai8.aaL row b u a w≤36000000*ai8.aav row b u a w by unfold ai8.aav;omega)
 linarith only[he,hh]
private def aal(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.bnX μ τ k*(τ-k))<p
private theorem abe(ok:ai8.anJ b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:aal p (ai8.both row b u a w l) (ai8.aaE row b u l) k μ τ):
  aaf.bnW l k μ τ (ai8.bn2 row b u a w) (ai8.bn2 row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.bnX μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.bnY μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*ai8.bn2 row b u a w≤1000000*(ai8.both row b u a w l:ℚ):=by
  unfold ai8.both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*ai8.bn2 row b u (b-1) (u-2)≤1000000*x*(ai8.aaE row b u l:ℚ):=by
  unfold ai8.aaE
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (ai8.aaE row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(ai8.both row b u a w l:ℚ)+1000000*(τ+1)*(ai8.aaE row b u l:ℚ))/(τ*τ) =
   1000000*(((ai8.both row b u a w l:ℚ)+ai8.aaE row b u l)/(τ*τ)+(ai8.aaE row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((ai8.both row b u a w l:ℚ)+ai8.aaE row b u l)/(τ*τ)+(ai8.aaE row b u l:ℚ)/τ+
  (ai8.both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def aNg(p m n k y l e ε:ℕ):Bool:=
 let R:=p*y*y-1096*(1096*(m+n)+n*y)
 let B:=39*1096*m*47205*y*y+1
 let P:=47205*e
 let W:=(38*y+40*(1096*k))*(y-1096*k)
 decide (B≤R*W∧ε*B≤R*P*(78*(1096*l)) ∧
  (ε*B-R*P*(76*y+2*(1096*k)))^2≤152*R*P^2*(R*W-B))
def cfE(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 decide (0<k∧1096*k<y∧y≤1096*l) &&
  aNg p (ai8.both row b u a w l) (ai8.aaE row b u l) k y l e row.aaN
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
theorem dSa(h:cfE row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:ai8.anJ b u row):
  ∃μ τ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧Angle k l e row.aaN y μ τ ∧
   aaf.bnW l k μ τ (ai8.bn2 row b u a w) (ai8.bn2 row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[cfE,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hk,ha,hb⟩,h⟩:=h
 have hτ:(k:ℚ)<y/1096:=by
  have ha':(1096:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 have hb':(y:ℚ)≤1096*l:=by exact_mod_cast hb
 obtain⟨μ,hμ,hall,hq⟩:=dSe ha hb he h
 exact⟨μ,y/1096,hμ,hk,hτ,by linarith,hall,abe ok hl hμ hk hτ hq⟩
end aaa.aap.dRX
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
theorem bGu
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
  (hnode:dRX.cfE row b u₁ a w l e p k n=true)(hd':d≤1096)
  (hsl:∀z∈I₀,∃Δ:ℕ,∀i' j':ℕ,
   (47205+row.aaN*Δ)*j'+d*i'≤n+e*Δ→h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=dSg hh g hφ hf ok.positive ok.bn4 he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,hμ,hk₀,hk',hτ,hangle,htoll⟩:=dRX.dSa hnode he' hl ok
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
 have hsum:=hSet.dSj hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ ν hν f hfx hder hcopies hne=>
   (hSet.points z hzi).aOa (isAlgebraic_algebraMap _) hν (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[ai8.bn5 row hB,ai8.bn5 row hB,Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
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
namespace aaa.aap.dFY
open adI aab
variable {b u g p i j:ℕ} {row:ai8}
def test (dep:ℕ) (o:aiH) (row:ai8) (b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (dRX.cfE row b u a w l e p)
  (fun k=>(l-k)*bFZ.deO b u a w (k+1) dep)
  (ai6.initial a w b u l) l (ai5.last 6 row.q u w)
end aaa.aap.dFY
end
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 dFY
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
variable {dep:ℕ}
theorem jX4 {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:ajz k) (abw:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3) (hdeep:bFZ.bF0 φ δ₀ dep) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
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
 refine bnF.trimmed (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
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
open dFY
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
theorem jX3 {χ:I→ℕ} {fee:a4v}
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
  (hp:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=jX4 hA τ.positive S abw hsmall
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
open dFY
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
def jX1 (dep b u L h n s U r p:ℕ) (row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  dFY.test dep o row b u a w l e p=true ∧
  aji b u a w l m e r t L h n o.cap s U fee
def dfE (dep b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:ai8),ai8.anJ b u row ∧
  ajA b u N p 0∧ajA b u N (p+1) 0 ∧
  jX1 dep b u L h n s U r p row ∧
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
  (hplans:dfE dep H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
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
end bF8
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
/-- Remove every denominator in a principal equation, without changing its line. -/
theorem de0.rLD(k:Type)[Field k][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](hP:de0 φ f P r):
  ∃(L:ahI k) (c:E),c≠0∧Prime L∧0<L.totalDegree ∧
   bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) L)=C (MvPolynomial.C c)*P:=by
 let J:ahI k →+* Polynomial (Three E):=
  (bdA E).toAlgHom.toRingHom.comp (MvPolynomial.map (algebraMap (Polynomial k) E))
 obtain⟨⟨A,⟨D,hd⟩⟩,ha⟩:=IsLocalization.surj (den k) ((bdA E).symm P)
 obtain⟨q,hq,rfl⟩:=hd
 let a:=algebraMap (Polynomial k) E q
 have h₀:a≠0:=(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
 have h₁:J A=P*C (MvPolynomial.C a):=by
  change (bdA E).symm P*(algebraMap (ahI k) (Four E)) (MvPolynomial.C q) =
   (algebraMap (ahI k) (Four E)) A at ha
  rw[MvPolynomial.algebraMap_def,MvPolynomial.map_C] at ha
  change bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) A)=_
  rw[←ha,map_mul,AlgEquiv.apply_symm_apply]
  exact congrArg (P * ·) ((bdA E).commutes a)
 have hu:J A≠0:=h₁ ▸ mul_ne_zero hP.prime.ne_zero (C_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr h₀))
 have hz:(bcV φ f).comp J A=0:=(hP.afN _).mpr ⟨_,h₁⟩
 obtain⟨L,hL,⟨B,hb⟩,hl⟩:=bdD _ A (ne_of_apply_ne J (by rwa[map_zero])) hz
 obtain⟨V,hv⟩:=(hP.afN (J L)).mp hl
 have hx:V*J B=C (MvPolynomial.C a):=by
  rw[hb,map_mul,hv,mul_assoc] at h₁
  exact mul_left_cancel₀ hP.prime.ne_zero h₁
 let W₀:=(bdA E).symm V
 have he:W₀*MvPolynomial.map (algebraMap (Polynomial k) E) B=MvPolynomial.C a:=by
  apply(bdA E).injective
  rw[map_mul,show bdA E W₀=V from (bdA E).apply_symm_apply V]
  exact hx.trans ((bdA E).commutes a).symm
 have hn:W₀*MvPolynomial.map (algebraMap (Polynomial k) E) B≠0:=he.symm ▸ MvPolynomial.C_ne_zero.mpr h₀
 have hy:W₀.totalDegree=0:=by
  have ht:=congrArg MvPolynomial.totalDegree he
  rw[MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn)
   (right_ne_zero_of_mul hn),MvPolynomial.totalDegree_C] at ht
  omega
 have hy':=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hy
 have hc:W₀.coeff 0≠0:=
  MvPolynomial.C_ne_zero.mp (hy' ▸ left_ne_zero_of_mul hn)
 have hL':bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) L) =
   C (MvPolynomial.C (W₀.coeff 0))*P:=by
  have he':V=C (MvPolynomial.C (W₀.coeff 0)):=
   ((bdA E).apply_symm_apply V).symm.trans
    ((congrArg (bdA E) hy').trans ((bdA E).commutes _))
  exact hv.trans (by rw[he',mul_comm])
 refine⟨L,W₀.coeff 0,hc,hL,?_,hL'⟩
 have hpos:=((Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower)
 have hb':=MvPolynomial.degreeOf_le_totalDegree L 3
 have hv':=congrArg Polynomial.natDegree hL'
 rw[bdz,MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective ..),
  natDegree_mul (C_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr hc)) hP.prime.ne_zero,natDegree_C,zero_add] at hv'
 omega
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- First three jet coordinates are projected to Φ. The final coordinate stays free. -/
def pTP(k:Type)[Field k][Algebra (Polynomial k) E](φ:Four E →ₐ[E] Φ):
  ahI k →+* Polynomial Φ:=
 (Polynomial.mapRingHom (bdi φ)).comp
  ((bdA E).toAlgHom.toRingHom.comp (MvPolynomial.map (algebraMap (Polynomial k) E)))
theorem rLI(Q:ahI k):
  pTP k φ Q=(bdA E (toE Q)).map (bdi φ):=rfl
variable[CharP Φ 2130706433]
theorem de0.rLK(hP:de0 φ f P r)(hu:P.natDegree<2130706433):
  ¬ f∣derivative (P.map (bdi φ)):=by
 have hp:=(Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower
 have hn:derivative P≠0:=by
  intro h
  have h₀:=congrArg (fun p:Polynomial (Three E)=>p.coeff (P.natDegree-1)) h
  change (derivative P).coeff (P.natDegree-1)=(0:Polynomial (Three E)).coeff (P.natDegree-1) at h₀
  rw[coeff_derivative,←Nat.cast_succ,Nat.sub_add_cancel hp,coeff_natDegree,coeff_zero] at h₀
  have hh:=(mul_eq_zero.mp h₀).resolve_left (leadingCoeff_ne_zero.mpr hP.prime.ne_zero)
  have hz:=congrArg (bdi φ) hh
  rw[map_natCast,map_zero,CharP.cast_eq_zero_iff Φ 2130706433] at hz
  rw[Nat.succ_eq_add_one,Nat.sub_add_cancel hp] at hz
  exact Nat.not_dvd_of_pos_of_lt hp hu hz
 rw[derivative_map,←bde,hP.afN]
 exact fun h=>(natDegree_derivative_lt hp.ne').not_ge (natDegree_le_of_dvd h hn)
/-- Multiplicity is preserved upon contraction to the primitive integral equation. -/
theorem de0.rLF(hP:de0 φ f P r)(hu:P.natDegree<2130706433)
  {L:ahI k}{c:E}(hc:c≠0)(hl:Prime L)(ht:0<L.totalDegree)
  (he:bdA E (toE L)=C (MvPolynomial.C c)*P)
  (hz:f^m∣pTP k φ R):L^m∣R:=by
 have hu':IsUnit (C (MvPolynomial.C c):Polynomial (Three E)):=
  ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C).map Polynomial.C
 have hiff (Q:ahI k):f∣pTP k φ Q↔L∣Q:=by
  rw[rLI,←bde,hP.afN,←aEQ (E:=E) hl ht,
   ←map_dvd_iff (bdA E),he,(associated_unit_mul_left P _ hu').dvd_iff_dvd_left]
 obtain⟨U,hU⟩:=(hiff L).mpr (dvd_refl _)
 have hn:¬ f∣U:=by
  intro hu₀
  have hda:f∣derivative (pTP k φ L):=by
   rw[hU,derivative_mul]
   exact dvd_add (dvd_mul_of_dvd_right hu₀ _) (dvd_mul_right _ _)
  rw[rLI,he,Polynomial.map_mul,Polynomial.map_C,derivative_C_mul] at hda
  have hn₀:=hu'.map (Polynomial.mapRingHom (bdi φ))
  change IsUnit (Polynomial.map (bdi φ) (C (MvPolynomial.C c))) at hn₀
  rw[Polynomial.map_C] at hn₀
  apply hP.rLK hu
  exact(associated_unit_mul_left _ _ hn₀).dvd_iff_dvd_right.mp hda
 induction m generalizing R with
 | zero=>simp
 | succ m ih=>
  obtain⟨Q,rfl⟩:=(hiff R).mp (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero m)) hz)
  rw[map_mul,hU,mul_assoc,pow_succ',mul_dvd_mul_iff_left (Fact.out:Irreducible f).ne_zero] at hz
  rw[pow_succ']
  exact mul_dvd_mul_left _
   (ih ((Fact.out:Irreducible f).prime.pow_dvd_of_dvd_mul_left m hn hz))
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
/-- Exchange the last jet variable with the exterior label. -/
def rLU(k:Type)[Field k]:ahI k →+* ahJ k:=
 MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
  (fun i=>if i=3 then Polynomial.X else C (fx i))
def rLO(k:Type)[Field k]:ahJ k →+* ahJ k:=
 Polynomial.eval₂RingHom (rLU k) (C (fx 3))
theorem rLV(a:Polynomial k):rLU k (fc a)=C (fc a):=
 MvPolynomial.eval₂Hom_C ..
theorem rLW(i:Coord):rLU k (fx i)=if i=3 then Polynomial.X else C (fx i):=by
 rw[rLU,MvPolynomial.eval₂Hom_X']
theorem rLP(F:ahI k):rLO k (C F)=rLU k F:=by
 change Polynomial.eval₂ _ _ (C F)=_
 rw[eval₂_C]
theorem rLR(k:Type)[Field k]:rLO k Polynomial.X=C (fx 3):=by
 change Polynomial.eval₂ _ _ Polynomial.X=_
 rw[eval₂_X]
theorem rLT(F:ahI k):rLO k (rLU k F)=C F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[rLV,rLP,rLV]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,rLW]
  by_cases h:i=3
  · subst i;rw[if_pos rfl,rLR,map_mul]
  rw[if_neg h,rLP,rLW,if_neg h,map_mul]
theorem rLS(p:ahJ k):rLO k (rLO k p)=p:=by
 have he:(rLO k).comp (rLO k)=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  · intro x
    change rLO k (rLO k (C x))=C x
    rw[rLP,rLT]
  · change rLO k (rLO k Polynomial.X)=Polynomial.X
    rw[rLR,rLP,rLW,if_pos rfl]
 exact DFunLike.congr_fun he p
def rLQ(k:Type)[Field k]:ahJ k ≃+* ahJ k:=
 { toFun:=rLO k
   invFun:=rLO k
   left_inv:=rLS
   right_inv:=rLS
   map_add':=map_add _
   map_mul':=map_mul _ }
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem rLJ(Q:ahI k):
  pTP k φ Q=aab.project k φ (rLU k Q):=by
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[rLI,MvPolynomial.map_C]
  have hc:bdA E (MvPolynomial.C (algebraMap (Polynomial k) E c)) =
    Polynomial.C (MvPolynomial.C (algebraMap (Polynomial k) E c)):=(bdA E).commutes _
  rw[hc,Polynomial.map_C,rLV]
  change _=Polynomial.map (aLA k φ) _
  rw[Polynomial.map_C]
  simp[aLA,bdi,Projection.lower]
 | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_mul,map_mul,hp]
  apply congrArg (_ * ·)
  rw[rLI,MvPolynomial.map_X,rLW]
  change _=Polynomial.map (aLA k φ) _
  by_cases hi:i=3
  · subst i;rw[bdB,Polynomial.map_X,if_pos rfl,Polynomial.map_X]
  let j:Fin 3:=⟨i.val,by omega⟩
  rw[if_neg hi,show i=j.castSucc from Fin.ext rfl,bdu,Polynomial.map_C,Polynomial.map_C]
  simp[aLA,bdi,Projection.lower]
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
section
variable{S W:Type} [CommRing S][IsDomain S][CommRing W]
 {F G:Polynomial S}
/-- The cofactor expansion for the constant column gives an integral Bézout combination. -/
theorem rLL(σ:Polynomial S →+* W){q:W}(hf:F.natDegree≤r)
  (hg:G.natDegree≤e)(hr:0<r)(hF:q∣σ F)(hG:q∣σ G):
  q∣σ (C (syl F G e r).det):=by
 let M:=syl F G e r
 let z:Fin (e+r):=⟨0,by omega⟩
 have he:C M.det= ∑i,C (M.adjugate z i)*aef F G e r i:=by
  ext j
  rw[finsetSum_coeff,coeff_C]
  simp only[coeff_C_mul]
  by_cases hj:j<e+r
  · let t:Fin (e+r):=⟨j,hj⟩
    change _=∑i,M.adjugate z i*M i t
    rw[←Matrix.mul_apply,Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,
     smul_eq_mul]
    by_cases h:j=0
    · subst j;simp[z,t]
    · rw[if_neg h,if_neg (by intro he;exact h (congrArg Fin.val he.symm)),mul_zero]
  rw[if_neg (by omega)]
  exact(Finset.sum_eq_zero fun i _=>by
   rw[coeff_eq_zero_of_natDegree_lt
    ((bdR hf hg i).trans_le (not_lt.mp hj)),mul_zero]).symm
 change q∣σ (C M.det)
 rw[he,map_sum]
 apply Finset.dvd_sum
 intro i _
 rw[map_mul]
 apply dvd_mul_of_dvd_right
 induction i using Fin.addCases with
 | left i=>rw[bdT,map_mul];exact dvd_mul_of_dvd_right hF _
 | right i=>rw[bdU,map_mul];exact dvd_mul_of_dvd_right hG _
end
theorem rLC(F:ahI k):(Raw.flip F).natDegree≤n↔altitude 0 F≤n:=by
 rw[aFw,natDegree_le_iff_coeff_eq_zero]
 constructor
 · intro h a ha
   simpa only[zero_mul,add_zero] using (natDegree_le_iff_coeff_eq_zero.mpr
    (show ∀j,n<j→(F.coeff a).coeff j=0 from fun j hj=>by
     rw[←Raw.aEF,h j hj];simp))
 intro h j hj
 ext a
 rw[Raw.aEF]
 simp only[MvPolynomial.coeff_zero,Finsupp.zero_apply]
 by_cases ha:a∈F.support
 · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    (by simpa only[zero_mul,add_zero] using h a ha) hj)
 rw[MvPolynomial.notMem_support_iff.mp ha,coeff_zero]
theorem rLM{F G:ahJ k}(hf:∀i,altitude 0 (F.coeff i)≤a)
  (hg:∀i,altitude 0 (G.coeff i)≤n)(e r:ℕ):
  altitude 0 (syl F G e r).det≤r*n+e*a:=by
 let v:Fin (e+r)→ℕ:=Fin.addCases (fun _:Fin e=>a) (fun _:Fin r=>n)
 have hb (i j:Fin (e+r)):(Raw.flip (syl F G e r i j)).natDegree≤v i:=by
  change (Raw.flip ((aef F G e r i).coeff j.val)).natDegree≤_
  induction i using Fin.addCases with
  | left i=>
   rw[bdT,coeff_X_pow_mul']
   simp only[v,Fin.addCases_left]
   split
   · exact(rLC _).mpr (hf _)
   simp
  | right i=>
   rw[bdU,coeff_X_pow_mul']
   simp only[v,Fin.addCases_right]
   split
   · exact(rLC _).mpr (hg _)
   simp
 apply(rLC _).mp
 rw[Matrix.det_apply',map_sum]
 apply natDegree_sum_le_of_forall_le
 intro σ _
 rw[map_mul,map_intCast,map_prod]
 apply natDegree_mul_le.trans
 rw[natDegree_intCast,zero_add]
 refine(natDegree_prod_le _ _).trans ((sum_le_sum fun i _=>hb (σ i) i).trans ?_)
 rw[Equiv.sum_comp,Fin.sum_univ_add]
 simp[v,Fin.addCases_left,Fin.addCases_right,add_comm]
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
theorem rLX(F:ahI k)(x:Shape)(j:ℕ):
  ((rLU k F).coeff j).coeff x =
   if x 3=0 then F.coeff (x+Finsupp.single 3 j) else 0:=by
 induction F using MvPolynomial.induction_on generalizing x j with
 | C c=>
  rw[rLV,coeff_C]
  by_cases h:j=0
  · subst j
    by_cases hx:x 3=0
    · simp[hx]
    have hn:0≠x:=by rintro rfl;exact hx rfl
    simp[hx,MvPolynomial.coeff_C,hn]
  have hn:0≠x+Finsupp.single 3 j:=by
   intro he
   have:=congrArg (fun y:Shape=>y 3) he
   simp at this
   omega
  simp[h,hn,MvPolynomial.coeff_C]
 | add p q hp hq=>
  rw[map_add,coeff_add,MvPolynomial.coeff_add,hp,hq,MvPolynomial.coeff_add]
  split<;>simp
 | mul_X p i hp=>
  rw[map_mul,rLW]
  by_cases hi:i=3
  · subst i
    rw[if_pos rfl]
    cases j with
    | zero=>
     rw[coeff_mul_X_zero]
     by_cases hx:x 3=0
     · simp[MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff,hx]
     simp[hx]
    | succ j=>
     rw[coeff_mul_X,hp,Finsupp.single_add,←add_assoc,MvPolynomial.coeff_mul_X]
  rw[if_neg hi,coeff_mul_C,MvPolynomial.coeff_mul_X',MvPolynomial.coeff_mul_X']
  have he:x+Finsupp.single 3 j-Finsupp.single i 1 =
    (x-Finsupp.single i 1)+Finsupp.single 3 j:=by
   ext y
   by_cases hy:y=i
   · subst y
     simp[Finsupp.tsub_apply,Finsupp.single_eq_of_ne hi]
   simp[Finsupp.tsub_apply,Finsupp.single_eq_of_ne hy]
  simp only[he,Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_eq_of_ne hi,
   add_zero,hp,Finsupp.tsub_apply,Finsupp.single_eq_of_ne (Ne.symm hi),tsub_zero]
  split<;>split<;>simp_all
theorem rLY(F:ahI k):(rLU k F).natDegree=F.degreeOf 3:=by
 apply le_antisymm
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro j hj
   ext x
   rw[rLX]
   have hx:x+Finsupp.single 3 j∉F.support:=by
    intro hx
    have hd:(x+Finsupp.single 3 j:Shape) 3≤F.degreeOf 3:=
     MvPolynomial.degreeOf_le_iff.mp le_rfl _ hx
    rw[Finsupp.add_apply,Finsupp.single_eq_same] at hd
    omega
   simp[MvPolynomial.notMem_support_iff.mp hx]
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro x hx
 apply le_natDegree_of_ne_zero
 intro he
 have hz:=rLX F (x.erase 3) (x 3)
 rw[he,if_pos Finsupp.erase_same,Finsupp.erase_add_single] at hz
 exact MvPolynomial.mem_support_iff.mp hx hz.symm
theorem rLZ(F:ahI k)(j d:ℕ):
  altitude 0 ((rLU k F).coeff j)≤altitude d F:=by
 apply aFw.mpr
 intro x hx
 rw[zero_mul,add_zero,rLX]
 split
 · by_cases h:x+Finsupp.single 3 j∈F.support
   · exact(Nat.le_add_right _ _).trans (Raw.af6 d F _ h)
   rw[MvPolynomial.notMem_support_iff.mp h,natDegree_zero]
   exact Nat.zero_le _
 simp
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
theorem rLN(hh:h∈aGB k l a w d n):
  (rLO k h).natDegree≤w/3∧ ∀j,altitude 0 ((rLO k h).coeff j)≤n:=by
 obtain⟨hl,ha⟩:=ag5.mp hh
 have hp (i:ℕ):(h.coeff i).degreeOf 3≤w/3∧altitude 0 (h.coeff i)≤n:=by
  constructor
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro x hx
    have hw:=(entry.mp (aGx.mp (ha i) x hx).1).2.1
    rw[ad8] at hw
    omega
  apply aFw.mpr
  intro x hx
  rw[zero_mul,add_zero]
  exact(Nat.le_add_right _ _).trans ((aGx.mp (ha i) x hx).2.le)
 rw[h.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hl),map_sum]
 simp only[map_mul,rLP,map_pow (rLO k),rLR,←map_pow (Polynomial.C (R:=ahI k))]
 constructor
 · apply natDegree_sum_le_of_forall_le
   intro i _
   apply(natDegree_mul_C_le _ _).trans
   rw[rLY]
   exact(hp i).1
 intro j
 apply(rLC _).mp
 rw[finsetSum_coeff,map_sum]
 apply natDegree_sum_le_of_forall_le
 intro i _
 rw[coeff_mul_C,map_mul,map_pow,Raw.aEE,←map_pow]
 exact(natDegree_mul_C_le _ _).trans
  ((rLC _).mpr ((rLZ (h.coeff i) j 0).trans (hp i).2))
theorem rLH(hh:Atom R H)(hr:0<H.degreeOf 3)
  (hg:(rLO k h).natDegree≤e)(hnd:¬ C H∣h):
  (syl (rLU k H) (rLO k h) e (H.degreeOf 3)).det≠0:=by
 refine bdS ?_ ?_ (rLY _) hg hr
 · rw[←rLP]
   exact(MulEquiv.prime_iff (rLQ k)).mpr (prime_C_iff.mpr hh.prime)
 intro hd
 have hd':=map_dvd (rLO k) hd
 rw[rLT,rLS] at hd'
 exact hnd hd'
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem rLG(hp:aab.principal φ (toE H))(hr:0<H.degreeOf 3)
  (hg:(rLO k h).natDegree≤e)(hz:f^m∣aab.project k φ h):
  f^m∣pTP k φ (syl (rLU k H) (rLO k h) e (H.degreeOf 3)).det:=by
 rw[rLJ,←rLP]
 apply rLL ((aab.project k φ).comp (rLO k))
  (rLY _).le hg hr
 · rw[RingHom.comp_apply,rLT]
   have he:aab.project k φ (C H)=0:=by
    change Polynomial.map (aLA k φ) (C H)=0
    rw[Polynomial.map_C,show aLA k φ H=0 from (hp _).mpr (dvd_refl _),map_zero]
   rw[he]
   exact dvd_zero _
 rw[RingHom.comp_apply,rLS]
 exact hz
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem rLE(hl:H≠0)(m d:ℕ):
  altitude d (H^m)=m*altitude d H:=by
 induction m with
 | zero=>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply aFw.mpr
  intro x hx
  simp at hx
  subst x
  simp
 | succ m ih=>
  rw[pow_succ,aFy (pow_ne_zero _ hl) hl,ih,Nat.succ_mul]
variable[CharP Φ 2130706433]
/-- The multiplicity-weighted physical height of the primitive equation
is bounded by the two column contributions of the Sylvester determinant. -/
theorem de0.dSb(hP:de0 φ f P r)(hh:Raw.Atom R H)
  (hp:aab.principal φ (toE H))(hr:0<H.degreeOf 3)
  (hu:P.natDegree<2130706433)(hhx:h∈aGB k l a w d n)
  (hz:aab.project k φ h≠0)(hdv:f^m∣aab.project k φ h)(hm:0<m):
  ∃(P':ahI k) (c:E),c≠0∧bdA E (toE P')=C (MvPolynomial.C c)*P ∧
   altitude 0 P'≤(H.degreeOf 3*n+(w/3)*altitude d H)/m:=by
 obtain⟨L,c,hc,hl,ht,he⟩:=hP.rLD k
 refine⟨L,c,hc,he,?_⟩
 obtain⟨htg,hg⟩:=rLN hhx
 have hnd:¬ C H∣h:=mt (aGV hp hh).mpr hz
 have hne:=rLH hh hr htg hnd
 have hd:=hP.rLF hu hc hl ht he (rLG hp hr htg hdv)
 have hb:=aFv 0 hne hd
 rw[rLE hl.ne_zero] at hb
 rw[Nat.le_div_iff_mul_le hm,mul_comm]
 exact hb.trans (rLM (fun i=>rLZ H i d) hg _ _)
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
section
variable{S:Type} [CommRing S][IsDomain S]
 {F G V:Polynomial S}
theorem rMG[WfDvdMonoid (Polynomial S)][DecompositionMonoid (Polynomial S)]
  (hf:F≠0)(hv:V≠0)(hd:F∣V*G)
  (hc:∀Q:Polynomial S,Prime Q→0<Q.natDegree→Q∣F→ ¬ Q∣G):
  F.natDegree≤V.natDegree:=by
 induction F using WfDvdMonoid.induction_on_irreducible generalizing V with
 | zero=>exact absurd rfl hf
 | unit a ha=>rw[natDegree_eq_zero_of_isUnit ha];exact Nat.zero_le _
 | mul a i ha hi ih=>
  have ha' (Q:Polynomial S) (hq:Prime Q) (hu:0<Q.natDegree) (hqa:Q∣a):=
   hc Q hq hu (dvd_mul_of_dvd_right hqa _)
  rw[natDegree_mul hi.ne_zero ha]
  by_cases h:0< i.natDegree
  · have hn:=hc i hi.prime h (dvd_mul_right _ _)
    obtain⟨W,rfl⟩:=(hi.prime.dvd_or_dvd ((dvd_mul_right i a).trans hd)).resolve_right hn
    rw[mul_assoc,mul_dvd_mul_iff_left hi.ne_zero] at hd
    rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hv)]
    exact Nat.add_le_add_left (ih ha (right_ne_zero_of_mul hv) hd ha') _
  rw[Nat.eq_zero_of_le_zero (le_of_not_gt h),zero_add]
  exact ih ha hv ((dvd_mul_left a i).trans hd) ha'
private def rMH{n:ℕ}(a:Fin n→ S):=
 ∑i:Fin n,C (a i)*Polynomial.X^i.val
private theorem rMI{n:ℕ}(a:Fin n→ S)(j:Fin n):
  (rMH a).coeff j.val=a j:=by
 simp[rMH,finsetSum_coeff,coeff_C_mul,coeff_X_pow,←Fin.ext_iff]
/-- A vanishing Sylvester determinant yields a shared positive-degree prime,
even over a coefficient domain where a scalar need not be invertible. -/
theorem rMJ[WfDvdMonoid (Polynomial S)][DecompositionMonoid (Polynomial S)]
  (hf:F.natDegree=r)(hg:G.natDegree≤e)(hr:0<r)
  (hz:(syl F G e r).det=0):
  ∃Q:Polynomial S,Prime Q∧0<Q.natDegree∧Q∣F∧Q∣G:=by
 by_contra! hn
 have hne:F≠0:=by intro h;rw[h,natDegree_zero] at hf;omega
 apply absurd hz
 change (syl F G e r).det≠0
 rw[←Matrix.nonsingular_iff_det_ne_zero,←Matrix.linearIndependent_row_iff,
  Fintype.linearIndependent_iff]
 intro g hrow
 let a:=fun i:Fin e=>g (Fin.castAdd r i)
 let b:=fun i:Fin r=>g (Fin.natAdd e i)
 have hw: ∑i:Fin (e+r),C (g i)*aef F G e r i=0:=by
  ext j
  rw[finsetSum_coeff,coeff_zero]
  by_cases hj:j<e+r
  · have hz':=congrFun hrow (⟨j,hj⟩:Fin (e+r))
    simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hz'
    simp only[coeff_C_mul]
    exact hz'
  exact Finset.sum_eq_zero fun i _=>by
   rw[coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (bdR hf.le hg i) (le_of_not_gt hj)),mul_zero]
 have he:rMH a*F+rMH b*G=0:=by
  rw[Fin.sum_univ_add] at hw
  simpa only[bdT,bdU,rMH,Finset.sum_mul,mul_assoc,a,b] using hw
 have hb:rMH b=0:=by
  by_contra h
  have hd:F∣rMH b*G:=by
   rw[eq_neg_of_add_eq_zero_right he]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  have hl:=rMG hne h hd hn
  have hl':(rMH b).natDegree≤r-1:=by
   refine natDegree_sum_le_of_forall_le _ _ fun i _=>natDegree_mul_le.trans ?_
   rw[natDegree_X_pow,natDegree_C];omega
  omega
 rw[hb,zero_mul,add_zero] at he
 have ha:=(mul_eq_zero.mp he).resolve_right hne
 intro i
 induction i using Fin.addCases with
 | left i=>change a i=0;rw[←rMI a i,ha,coeff_zero]
 | right i=>change b i=0;rw[←rMI b i,hb,coeff_zero]
end
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{P Q G:Polynomial (Polynomial k)}
def rL2(P:Polynomial (Polynomial k)):=
 Bivariate.swap (derivative (Bivariate.swap P))
theorem rL3(P:Polynomial (Polynomial k))(i:ℕ):
  (rL2 P).coeff i=derivative (P.coeff i):=by
 ext n
 rw[rL2,abk.Square.transpose,coeff_derivative,coeff_derivative]
 simp only[mul_add,mul_one,coeff_add,coeff_mul_natCast,abk.Square.transpose]
theorem rMD(P:Polynomial (Polynomial k)):(rL2 P).natDegree≤P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[rL3,coeff_eq_zero_of_natDegree_lt hi,map_zero]
theorem rME(P Q:Polynomial (Polynomial k)):
  rL2 (P*Q)=rL2 P*Q+P*rL2 Q:=by
 simp only[rL2,map_mul,derivative_mul,map_add,Bivariate.swap_swap_apply]
theorem rMC(P Q:Polynomial (Polynomial k)):
  rL2 (P+Q)=rL2 P+rL2 Q:=by
 simp only[rL2,map_add]
theorem rMA(u:Polynomial k):rL2 (C u)=C (derivative u):=by
 rw[rL2,Bivariate.swap_C,derivative_map,Bivariate.swap_map_C]
theorem rMB(k:Type)[Field k]:rL2 (Polynomial.X:Polynomial (Polynomial k))=0:=by
 rw[rL2,Bivariate.swap_Y,derivative_C,map_zero]
variable[CharP k 2130706433][IsAlgClosed k]
theorem rMF(hq:0<Q.natDegree)
  (hb:(Bivariate.swap Q).natDegree<2130706433)
  (hd:Q∣rL2 Q):∃t:k,Q.eval (C t)=0:=by
 have hx:Bivariate.swap Q∣derivative (Bivariate.swap Q):=by
  simpa only[rL2,Bivariate.swap_swap_apply] using map_dvd Bivariate.swap hd
 have hf:Q≠0:=by intro h;rw[h,natDegree_zero] at hq;omega
 have hf':=(map_ne_zero_iff _ Bivariate.swap.injective).mpr hf
 have he:(Bivariate.swap Q).natDegree=0:=by
  by_contra hn
  have ht:=natDegree_derivative_lt hn
  have hz:derivative (Bivariate.swap Q)=0:=by
   by_contra h
   exact ht.not_ge (natDegree_le_of_dvd hx h)
  let n:=(Bivariate.swap Q).natDegree
  have hu:1≤n:=Nat.pos_of_ne_zero hn
  have h₀:(derivative (Bivariate.swap Q)).coeff (n-1)=0:=by rw[hz,coeff_zero]
  rw[coeff_derivative,Nat.sub_add_cancel hu,←Nat.cast_succ,Nat.succ_eq_add_one,
   Nat.sub_add_cancel hu] at h₀
  have hl:(Bivariate.swap Q).coeff n≠0:=leadingCoeff_ne_zero.mpr hf'
  have hh:=(mul_eq_zero.mp h₀).resolve_left hl
  rw[CharP.cast_eq_zero_iff (Polynomial k) 2130706433] at hh
  exact Nat.not_dvd_of_pos_of_lt hu hb hh
 let g:=(Bivariate.swap Q).coeff 0
 have he':Q=g.map Polynomial.C:=by
  conv_lhs=>rw[←Bivariate.swap_swap_apply Q,eq_C_of_natDegree_eq_zero he,Bivariate.swap_C]
 have hp:g.degree≠0:=by
  rw[he'] at hq
  have hpos:=hq.trans_le natDegree_map_le
  exact ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos)
 obtain⟨t,ht⟩:=IsAlgClosed.exists_root g hp
 refine⟨t,?_⟩
 rw[he',eval_map,eval₂_at_apply,show Polynomial.eval t g=0 from ht,map_zero]
theorem rMx(hp:P.natDegree=r)(hr:0<r)(hd:r-1≤d)(hg:G.natDegree≤e)
  (hX:∀i,(P.coeff i).natDegree<2130706433)
  (hreg:(syl P (derivative P) d r).det≠0)(hgood:(syl P G e r).det≠0)
  (hlock:(syl P (rL2 P) r r).det=0):
  ∃t:k,P.eval (C t)=0∧(derivative P).eval (C t)≠0∧G.eval (C t)≠0:=by
 have hne:P≠0:=by intro h;rw[h,natDegree_zero] at hp;omega
 have hdn:(derivative P).natDegree≤d:=(natDegree_derivative_le P).trans (hp ▸ hd)
 obtain⟨Q,hq,hn,hpQ,hdQ⟩:=
  rMJ hp ((rMD P).trans hp.le) hr hlock
 have hx:¬ Q∣derivative P:=by
  intro hv
  have hc:Q∣ C (syl P (derivative P) d r).det:=
   rLL (RingHom.id _) hp.le hdn hr hpQ hv
  have hdz:=natDegree_le_of_dvd hc (C_ne_zero.mpr hreg)
  rw[natDegree_C] at hdz
  omega
 have he:Q∣rL2 Q:=by
  obtain⟨V,he⟩:=hpQ
  rw[he,rME] at hdQ
  have h₁:=(dvd_add_left (dvd_mul_right Q (rL2 V))).mp hdQ
  apply(hq.dvd_or_dvd h₁).resolve_right
  intro hv
  apply hx
  rw[he,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_right _ _)
 have hb:(Bivariate.swap P).natDegree≤2130706432:=
  abk.Square.lH5.mp fun i=>Nat.le_of_lt_succ (hX i)
 have hb':=(natDegree_le_of_dvd (map_dvd Bivariate.swap hpQ)
  ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hne)).trans hb
 obtain⟨t,ht⟩:=rMF hn (Nat.lt_succ_of_le hb') he
 have hz:P.eval (C t)=0:=by
  obtain⟨V,rfl⟩:=hpQ
  rw[eval_mul,ht,zero_mul]
 exact⟨t,hz,fun h=>hreg (det_zero hp.le hdn hr _ hz h),
  fun h=>hgood (det_zero hp.le hg hr _ hz h)⟩
end aaa.Plane.bcB
end
end
section
/- StemMotion19 -/
section
/-! Motion with the last coordinate held constant.
The motion and tangent-space checks here specialize the implicit derivative from
Arc004 and the observation argument of Arc014 to the second derivative. -/
noncomputable section
namespace aaa.bGg
open Finset abk.Geometry abk.Protocol MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{P:MvPolynomial Coord E}{x:Coord→E}
 {a b s t n:ℕ}{W:Coord→ℕ}
def agt(P:MvPolynomial Coord E)(d:Derivation ℤ E E):aeH E Coord where
 D:=pderiv 2 P
 R:=dr d 1 (after 2) (pderiv 2 P)
 v:=Implicit.W d (after 2) P 2
 value:=0
def wall:Coord→ℕ:= ![0,1,2,0]
theorem small (hcap : abo W b P)
    (hnext : ∀ i,abo W (W i+t) (after 2 i : MvPolynomial Coord E))
    (hs : b-W 2+t≤s) (h₀ : W 0≤s) : (agt P d).Small W s := by
 refine⟨(hcap.pd 2).mono (by omega),?_,fun i=> ?_,h₀⟩
 · exact(adX d _ _ (abo.one.mono (Nat.zero_le _)) hnext (hcap.pd 2)).mono hs
 exact(Implicit.aoR d _ _ _ hnext hcap i).mono (Nat.add_le_add_left hs _)
theorem dRR(hdeg:P.totalDegree≤ s+1)(hs:0<s):
  (agt P d).Small (fun _=>1) s:=
 small (abo.acJ hdeg) (adL 2) (by omega) hs
theorem dRS(hw:abo wall 2 P):(agt P d).Small wall 1:=by
 refine small (t:=1) hw ?_ Dp Dp
 intro i
 unfold after
 split
 · rename_i h
   exact(abo.var _).mono (by fin_cases i<;>first | exact le_rfl | contradiction)
 exact abo.zero
theorem normal(hp:pderiv 2 (pderiv 2 P)=0):Normal d (agt P d):=by
 change Implicit.delta d (after 2) P 2 (pderiv 2 P)=_
 rw[Implicit.agb,hp,mul_zero,sub_zero]
 rfl
theorem aCl(P:MvPolynomial Coord E)(d:Derivation ℤ E E):
  (agt P d).differential d P=0:=
 Implicit.an5 d (after 2) P 2
theorem regular(ha:Aligned d x 2)(ht:d (x 3)=0)
  (he:eval x P=0)(hn:eval x (pderiv 2 P)≠0)
  (hv:pderiv 2 (pderiv 2 P)=0):(agt P d).Regular d x:=by
 have hg (j:Coord) (hj:j≠2):
   eval x (after 2 j:MvPolynomial Coord E)=d (x j):=by
  by_cases h:j<2
  · rw[after,dif_pos h,eval_X,ha j h]
  rw[after,dif_neg h,map_zero,show j=3 by omega,ht]
 have hw (i:Coord):eval x (Implicit.W d (after 2) P 2 i)=eval x (pderiv 2 P)*d (x i):=by
  by_cases h:i=2
  · subst i
    rw[Implicit.W,if_pos rfl,eval_sub,eval_mul,Implicit.correction d _ _ _ x hg he]
    ring
  rw[Implicit.W,if_neg h,sub_zero,eval_mul,hg _ h]
 refine⟨hn,?_,hw⟩
 have hh:=agc d _ _ x hw (pderiv 2 P)
 change eval x (Implicit.delta d (after 2) P 2 (pderiv 2 P))=_ at hh
 rw[Implicit.agb,hv,mul_zero,sub_zero,eval_mul] at hh
 exact mul_left_cancel₀ hn hh
theorem dRM(h:Orbit φ (agt P d) d δ){i:Coord}(hi:i≠2):
  φ (after (E:=E) 2 i)=δ (φ (MvPolynomial.X i)):=by
 have h₀:=h.coeff (MvPolynomial.X i)
 rw[aeH.differential,acE] at h₀
 change φ (Implicit.W d (after 2) P 2 i)=φ (pderiv 2 P)*_ at h₀
 rw[Implicit.W,if_neg hi,sub_zero,map_mul] at h₀
 exact mul_left_cancel₀ h.denom h₀
theorem dRK(h:Orbit φ (agt P d) d δ):δ (φ (MvPolynomial.X 3))=0:=by
 rw[←dRM h (i:=3) Dp,after,dif_neg Dp,map_zero]
theorem lower(h:Orbit φ (agt P d) d δ)(i:Coord)(hi:i<3):
  φ (MvPolynomial.X i)=δ^[i.val] (φ (MvPolynomial.X 0)):=by
 have h₀:φ (MvPolynomial.X 1)=δ (φ (MvPolynomial.X 0)):=dRM h (i:=0) Dp
 have h₁:φ (MvPolynomial.X 2)=δ (φ (MvPolynomial.X 1)):=dRM h (i:=1) Dp
 fin_cases i
 · rfl
 · exact h₀
 · exact h₁.trans (congrArg δ h₀)
 · contradiction
theorem azj(h:Orbit φ (agt P d) d δ)(he:φ P=0)
  (hx:x∈zeroLocus E (RingHom.ker φ))(hu:eval x (pderiv 3 P)≠0):
  afX φ (agt P d) δ x:=by
 intro L hL hv hh
 refine apB hx (H:=P) he hu hL hv ?_
 intro i
 exact hh _ (lower h i.castSucc (show i.val<3 from i.isLt))
end aaa.bGg
end
end
/- StemFresh19 -/
section
/-! The independent-center construction of Arc011 with the last coordinate fixed. -/
noncomputable section
namespace aaa.bGg
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]
 {k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
 {N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
 {R:MvPolynomial Coord E}
def center(E H:Type)[Field E][Field H][Algebra (Polynomial F) H][Algebra E H]
  (P Q:Polynomial F)(t:F):MvPolynomial Coord E →ₐ[E] H:=
 MvPolynomial.aeval (fun i:Coord=>if i=3 then afd H t else awn H P Q i)
structure Old(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:avW δ₀ (af4 φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,af4 φ (afd E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,i<3→φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))
 last:δ₀ (φ (MvPolynomial.X 3))=0
variable[Algebra E H][Algebra k F]
variable(h:Old k φ δ₀ P Q)(hf:atz k F E H)
theorem dRG(P Q:Polynomial F)(t:F)(i:Coord):
  center E H P Q t (MvPolynomial.X i)=if i=3 then afd H t else awn H P Q i:=by
 rw[center,MvPolynomial.aeval_X]
include h hf in
theorem Old.specialize:
  RingHom.ker (center E H P Q (φ (MvPolynomial.X 3))).toRingHom≤RingHom.ker φ:=by
 refine auS (v:=af4 φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change atG _ _ (center E H P Q _ (MvPolynomial.C a))
   rw[show center E H P Q (φ (MvPolynomial.X 3)) (MvPolynomial.C a)=algebraMap E H a from
    (center E H P Q _).commutes _]
   exact hf.auP (af4 φ) h.scale a
 · change atG _ _ (center E H P Q _ (MvPolynomial.X i))
   rw[dRG]
   by_cases hi:i=3
   · subst i
     rw[if_pos rfl]
     exact⟨Polynomial.C (φ (MvPolynomial.X 3)),1,by simp,by simp,by simp[afd]⟩
   rw[h.jets i (by omega),if_neg hi]
   exact h.old.awH i
include h hf in
theorem Old.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:avX Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*102332,(i+1:F)≠0):
  center E H P Q (φ (MvPolynomial.X 3)) (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.akE (by rw[hh,eval_zero])
 refine avR.awe (awa (φ:=φ)
  (ψ:=(center E H P Q (φ (MvPolynomial.X 3))).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),atT _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,auQ (af4 φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((center E H P Q _).commutes _).symm
 · intro j
   change avR _ _ _ _ _ _ (center E H P Q _ (MvPolynomial.X j))
   rw[dRG]
   by_cases hj:j=3
   · subst j
     rw[if_pos rfl]
     refine avR.pad (n:=0) ?_ (by omega) h.old.right h.old.den
     exact⟨Polynomial.C (φ (MvPolynomial.X 3)),by rw[ab1,h.last,map_zero],by simp,
      by simp,by simp[afd]⟩
   rw[h.jets j (by omega),if_neg hj]
   exact h.old.awj _
include h hf in
theorem Old.extend(hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:aeU k R):
  R∈RingHom.ker (center E H P Q (φ (MvPolynomial.X 3))).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end aaa.bGg
end
end
/- StemOrbit19 -/
section
/-! The independent-center construction of Arc011 with the last coordinate fixed. -/
noncomputable section
namespace aaa.bGg
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]
 {k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
 {N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
 {R:MvPolynomial Coord E}
open MvPolynomial
theorem dRO(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (R:MvPolynomial Coord E):
  ψ (M.differential d R)-ψ M.D*δ (ψ R) =
   (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R):=by
 induction R using MvPolynomial.induction_on with
 | C c=>rw[aeH.differential,acD,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
 | add p q hp hq=>
  simp only[map_add]
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:ψ (M.differential d (MvPolynomial.X i))-ψ M.D*δ (ψ (MvPolynomial.X i)) =
    (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)):=by
   rw[aeH.differential,acE]
   by_cases he:i=2
   · subst i;rw[pderiv_X_self,map_one,mul_one]
   rw[pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
  simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul]
  linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp
theorem dRL(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (hq:ψ R=0)(hp:ψ (pderiv 2 R)≠0)(hM:M.differential d R=0)
  (hD:ψ M.D≠0)(hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
 have hh:=dRO hd hv R
 rw[hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
 have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
 have h (p:MvPolynomial Coord E):=dRO hd hv p
 have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
  apply sub_eq_zero.mp
  rw[h,he,zero_mul]
 refine⟨ha,hD,mul_left_cancel₀ hD ?_⟩
 rw[←ha,hr,map_mul]
variable[Algebra E H][Algebra k F]
theorem Old.orbit(h:Old k φ δ₀ P Q)
  (hf:atz k F E H)(he:afS k d)(hd:afS F δ)
  (hR:center E H P Q (φ (MvPolynomial.X 3)) R=0)(hs:φ (pderiv 2 R)≠0)
  (hn:pderiv 2 (pderiv 2 R)=0):
  Orbit (center E H P Q (φ (MvPolynomial.X 3))).toRingHom (agt R d) d δ:=by
 let g:=center E H P Q (φ (MvPolynomial.X 3))
 have hp:g (pderiv 2 R)≠0:=fun h'=>hs (h.specialize hf h')
 refine dRL ?_ ?_ hR hp (aCl ..) hp (normal hn)
 · intro c
   change δ (g (MvPolynomial.C c))=g (MvPolynomial.C (d c))
   have hc (a:E):g (MvPolynomial.C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g (Implicit.W d (after 2) R 2 i)=g (pderiv 2 R)*δ (g (MvPolynomial.X i))
   rw[Implicit.W,if_neg hi,sub_zero,map_mul]
   congr 1
   unfold g
   by_cases hj:i<2
   · have h₁:(⟨i.val+1,by omega⟩:Coord)≠3:=by intro ht;have he:=congrArg Fin.val ht;change i.val+1=3 at he;omega
     rw[after,dif_pos hj,dRG,dRG,if_neg h₁,if_neg (show i≠3 by omega),
      h.old.awr hd,h.old.awr hd]
     exact Function.iterate_succ_apply' _ _ _
   rw[after,dif_neg hj,map_zero,dRG,if_pos (show i=3 by omega),hd.constant]
end aaa.bGg
end
end
/- StemRank19 -/
section
/-! The coefficient bound of EntryGraph with the independent center from StemFresh19. -/
set_option backward.isDefEq.respectTransparency false
section
section
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
open bGg
theorem dP4.dRT(g:dP4 φ b ι (ν Polynomial.X)
  (agt R d) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37212):
  bGg.Old k φ g.deriv g.num g.den:=by
 refine⟨g.awu hc' he.var hf hn hs,hc,?_,bGg.lower g.orbit,dRK g.orbit⟩
 intro c
 have hd:g.deriv (af4 φ (afd E c)) =
   af4 φ (d (afd E c)):=g.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
theorem dP4.dRU
  (g:dP4 φ b ι (ν Polynomial.X) (agt R d) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(agt R d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)(hlin:MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 R)=0)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   R∈I→(agt R d).bpv d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=bGg.center E H g.num g.den (φ (MvPolynomial.X 3))
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.dRT hd hc hι hf hp hr.aay.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=ho.specialize h
 have hgen:θ R=0:=ho.extend h hchar hR hR'
 have hor:Orbit θ.toRingHom (agt R d) d δ:=
  ho.orbit h hd hδ hgen g.orbit.denom hlin
 have hθ:θ (MvPolynomial.X (agt R d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change bGg.center E H g.num g.den (φ (MvPolynomial.X 3)) (MvPolynomial.X 0)=_
  rw[dRG,if_neg Dp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 exact hgen
end aaa
end
end
end
end
/- StemTangent19 -/
section
/-! The tangent test from MidTangent18 for the weights on the three lower jets. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{agx extra steps limit:ℕ}
namespace bGg
structure dRF(B:Box Coord) (l s v:ℕ):Prop where
 first:B.S=fun _=>1
 second:B.T=wall
 pos:0<l
 agv:0<s
 index:0<v
 horizontal:l*s≤B.a
 vertical:l*v≤B.b
end bGg
theorem afQ.dRN[CharP E 2130706433]
  (spec:dRE r b.d b₀ s v₀ agx extra steps limit)
  (h:afQ B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j₀ T 2 n)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hs:bGg.dRF B₀ l s v₀)(h₁:M.Small B₀.S s)
  (h₂:M.Small B₀.T v₀)
  (hv:M.value=0)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤99)
  (hsep:pderiv 3 R∉D)(hzero:Tangent (M.differential d) (Ideal.span {R}))
  (hf:M.bpv d b ι u n r.x∉Ideal.span {R}):
  Tangent (M.differential d) D∧M.bpv d b ι u n r.x∈D:=by
 let M₀:=M
 let Q:=M₀.bpv d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.bpv _ _ _ _ h' hn,h₂.bpv _ _ _ _ h' hn⟩
 have hw:18880<r.x:=by omega
 have he:=spec.agE
 generalize hδ:(18880:ℕ)=δ₁ at hw he
 have hc:=aeH.aga h₁ h₂ hm
 have hQ:af1 (M₀.differential d) D steps Q:=h.agJ hfee
  (t:=r.x-δ₁) (by omega) he (hJ.bpv hm hv b hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) hc.deriv
 refine⟨?_,hQ 0 spec.ticket.positive⟩
 have hvert:=spec.ticket.vertical
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤limit
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤limit:=by exact_mod_cast hF'.trans hl
   have ht':af2 B₀ s v₀ F 49200:=by
    constructor
    · rw[hs.first]
      exact(abo.acJ hh).mono (by omega)
    rw[hs.second]
    exact(agO (k:=3) (fun i=>by fin_cases i<;>decide) _).mono (by omega)
   exact h.agJ ht' (t:=1) Dp (by omega)
    (fun z hz=>afF.mpr (h.agI z hz _ hF)) hc.afs hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.ticket.small
 have hd:Q.totalDegree≤(37212*37212+2*37212)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:r.x≤37212:=hr.aay.2.2.1.trans Dp
  have hw':r.wt b.d≤37212*37212+2*37212:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(acP ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*limit:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.ticket.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.ticket.positive))
end aaa
end
end
/- StemSingular19 -/
section
/-! Bounding a singular surface by the coefficient space as in MidSteady18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{agx extra steps limit:ℕ}
namespace bGg
theorem dRP{L:ℚ}(hL:0<L)(hs:s≤96)(hc:95000≤r.c)
  (hv:49584≤r.agK)(hb:L≤e):
  12000000*(s:ℚ)*L≤((r.c+1:ℚ)/2)*((r.agK:ℚ)/2)*e:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity:0≤(r.c+1:ℚ)/2*(r.agK/2:ℚ)))
 apply mul_le_mul_of_nonneg_right _ hL.le
 have h₁:(95000:ℚ)≤r.c:=by exact_mod_cast hc
 have h₂:(49584:ℚ)≤r.agK:=by exact_mod_cast hv
 have h₃:(s:ℚ)≤96:=by exact_mod_cast hs
 nlinarith only[h₁,h₂,h₃,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
theorem dRQ
  (hb:afT k d ι n)
  (g:dP4 φ b ι (ν Polynomial.X) (agt R d) d n r.x)
  (h:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(agt R d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hs:0<s)(hs':s≤96)(hSize:R.totalDegree≤ s+1)
  (hG:R∈RingHom.ker φ)(hG':aeU k R)(hlin:pderiv 2 (pderiv 2 R)=0)
  (hsep:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hz:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   R∈I→(agt R d).bpv d b ι (ν Polynomial.X) n r.x∈I→dim I≤1+1)
  (hm:dim (RingHom.ker φ)=2):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) 2
   (((r.c+1:ℚ)/2)*((r.agK:ℚ)/2)*coeff (B₀.aeX E) (RingHom.ker φ) 2):=by
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,afX φ (agt R d) g.deriv (j₀ z):=
  fun z hZ=>azj g.orbit hG (hz z hZ) (hsep z hZ)
 have hn:=hb.length
 have hx':=hr.aay.2.2.1
 have hg:=g.covered (afd E) hbase h rfl hreg hseen hz hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hk:Cap (af9 k g.A g.B) 2 (104000*(s:ℚ)*L):=by
  refine g.dRU hbase hι hb.deriv h.ae6 hb.char hr (by omega) hb.upper
   (dRR hSize hs) (fun _ _=>le_rfl) hs hG hG' hlin hcut hm
   (e:=101/100*L) (by change L<101/100*L;linarith) ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) s) hl.le]
 have he (z:K) (hZ:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=
  agC hp hm (hz z hZ) hG (hsep z hZ)
 have hh:=hg.mass hp hm Dp he hk (b:=12000000*(s:ℚ)*L) (by
  norm_num[Nat.factorial]
  linarith only[mul_pos (show 0<(s:ℚ) by positivity) hl])
 apply af5 hh (fun _=>le_rfl)
 apply dRP hl hs' hr.aay.2.2.2.1 hr.aay.2.2.2.2.2.1
 simpa[L] using (Box.agk (B:=B₀) (q:=1) Dp
  (fun i=>by rw[one_mul];exact B₀.first i)
  (fun i=>by rw[one_mul];exact B₀.second i) hm)
end bGg
end aaa
end
end
/- StemSurface19 -/
section
/-! A surface rate on the graph of a horizontal parameter, following MidDirected18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{agx extra steps limit:ℕ}
namespace bGg
theorem agK[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 2 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 2 R)≠0)
  (ht:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hc:∀z∈T,d (j₀ z 3)=0)
  (hs:dRF B₀ 2 s 1)(hs':s≤96)
  (hSize:R.totalDegree≤s+1)(hw:abo wall 2 R)
  (hlin:pderiv 2 (pderiv 2 R)=0)
  (hf:(agt R d).bpv d b ι (ν Polynomial.X) n r.x∉Ideal.span {R})
  (ticket:bGk (s+1) s 1 agx extra steps limit):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((agx:ℕ):ℚ)^2/(2:ℚ)^2):=by
 have hn:=hb.length
 have hx:=hr.aay.2.2.1
 have htβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc':=hr.aay.2.2.2.1
 have hsurf:=hr.aay.2.2.2.2.2.1
 have h₁:(agt R d).Small B₀.S s:=by rw[hs.first];exact dRR hSize hs.agv
 have h₂:(agt R d).Small B₀.T 1:=by rw[hs.second];exact dRS hw
 have hreg (z:K) (hz:z∈T):=regular (h.aeW z hz) (hc z hz) (hv z hz) (ha z hz) hlin
 have hcurve:aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/2):=by
  have hv':=(agt R d).afe hreg h.init h.constant h.unit h.char h.ae6
   h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
  refine hv'.dRH hr (by omega) (by omega) ?_
  simpa only[aeH.flow,agt,eval_X] using h.values
 have spec:=ticket.aK5 hr
 refine aeR.mono ?_ (spec.ags (l:=2))
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 by_contra hh
 have hH:afQ B₀ D U j₀ s 1 2 ((r.c+1:ℚ)/2) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hu':1<U.card:=by
  by_contra! he
  apply hh
  refine agq hd (le_trans (b:=1) (by exact_mod_cast he) ?_)
  push_cast
  nlinarith only[show(95000:ℚ)≤r.c by exact_mod_cast hc',
   show(49584:ℚ)≤r.agK by exact_mod_cast hsurf,
   mul_nonneg (Nat.cast_nonneg (α:=ℚ) r.c) (Nat.cast_nonneg (α:=ℚ) r.agK),
   Nat.cast_nonneg (α:=ℚ) extra,
   mul_nonneg (Nat.cast_nonneg (α:=ℚ) r.c) (Nat.cast_nonneg (α:=ℚ) extra)]
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
  exact fun h'=>ht z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')
 have hzero:Tangent ((agt R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[aCl];exact Ideal.zero_mem _)
 have hnorm:(agt R d).differential d (agt R d).D-(agt R d).D*(agt R d).R∈D:=by
  rw[show _=_ from normal hlin,sub_self];exact Ideal.zero_mem _
 have hr':=fun z hz=>hreg z (hu hz)
 have hj:=h.sub hu (le_refl 2)
 obtain⟨htan,hsing⟩:=hH.dRN spec hr (by omega) hj hr' hs h₁ h₂ rfl
  hs.agv hD' hq hSize (by omega) hsep hzero hf
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hj.dRI (M:=agt R d) rfl hr' hr (by omega)
  hp hu' hsites htan hnorm hsing
 apply hH.dRJ.agd
 exact dRQ hb g hj hr' hr hs.agv hs' hSize hD' hR hlin
  (fun z hz=>ht z (hu hz)) hsites (fun I _ _ hI hF=>axv hq hI hf hF) hd
end bGg
end aaa
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
/-- Substitute the first three ordinary derivatives and leave the last variable free. -/
def rMh(A:Polynomial k):ahI k →+* Polynomial (Polynomial k):=
 (Polynomial.mapRingHom (MvPolynomial.eval (state A))).comp (rLU k)
theorem rMi(A c:Polynomial k):rMh A (fc c)=C c:=by
 change (rLU k _).map _=_
 rw[rLV,Polynomial.map_C,MvPolynomial.eval_C]
theorem rMj(A:Polynomial k)(i:Coord):
  rMh A (fx i)=if i=3 then Polynomial.X else C (state A i):=by
 change (rLU k _).map _=_
 rw[rLW]
 split<;>simp
theorem rMm(A:Polynomial k)(F:ahI k):
  (rMh A F).natDegree≤F.degreeOf 3:=by
 change ((rLU k _).map _).natDegree≤_
 exact natDegree_map_le.trans (rLY _).le
theorem rMn(A:Polynomial k)(F:ahI k):
  derivative (rMh A F)=rMh A (MvPolynomial.pderiv 3 F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[rMi,derivative_C,MvPolynomial.pderiv_C,map_zero]
 | add p q hp hq=>rw[map_add,derivative_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  have h:derivative (rMh A (fx i))=rMh A (MvPolynomial.pderiv 3 (fx i)):=by
   by_cases h:i=3
   · subst i;simp[rMj,MvPolynomial.pderiv_X]
   simp[rMj,MvPolynomial.pderiv_X,h]
  rw[map_mul,derivative_mul,hp,h,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
theorem rMg{A:Polynomial k}(ha:A.natDegree≤d)(F:ahI k):
  (MvPolynomial.eval (state A) F).natDegree≤altitude d F:=by
 conv_lhs=>rw[F.as_sum,map_sum]
 apply natDegree_sum_le_of_forall_le
 intro x hx
 have ht (i:Coord):(state A i^x i).natDegree≤d*x i:=by
  rw[mul_comm]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (aKb ha i))
 have hb:=Raw.af6 d F x hx
 rw[adW,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at hb
 rw[aGq]
 simp only[map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X]
 apply le_trans _ hb
 exact natDegree_mul_le.trans (Nat.add_le_add
  (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add le_rfl (ht 0))) (ht 1))) (ht 2))) (ht 3))
theorem rMq{A:Polynomial k}(ha:A.natDegree≤d)(F:ahI k)(i:ℕ):
  ((rMh A F).coeff i).natDegree≤altitude d F:=by
 change (((rLU k F).map (MvPolynomial.eval (state A))).coeff i).natDegree≤_
 rw[coeff_map]
 apply(rMg ha _).trans
 apply aFw.mpr
 intro x hx
 have h:=MvPolynomial.mem_support_iff.mp hx
 rw[rLX] at h ⊢
 split at h
 · rename_i he
   rw[if_pos he]
   have hb:=Raw.af6 d F _ (MvPolynomial.mem_support_iff.mpr h)
   rw[map_add Finsupp.degree,Finsupp.degree_single,mul_add,←add_assoc] at hb
   exact(Nat.le_add_right _ _).trans hb
 exact absurd rfl h
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
variable{d₀:Derivation ℤ E E}
def rMa(x:Coord→E):Four E →ₐ[E] E:=MvPolynomial.aeval x
theorem rMb(x:Coord→E)(Q:Four E):
  rMa x Q=MvPolynomial.eval x Q:=by
 rw[rMa,MvPolynomial.aeval_eq_eval]
theorem rL9(hd:afS k d₀)(A:Polynomial k):
  Flow (rMa (point E A)) d₀ d₀:=by
 refine⟨fun _=>rfl,?_⟩
 intro i hi
 rw[axis,axis,rMb,rMb,MvPolynomial.eval_X,MvPolynomial.eval_X]
 exact bfb hd A i hi
theorem rMs(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E](A:Polynomial k)(F:ahI k):
  Polynomial.map (algebraMap (Polynomial k) E) (rMh A F) =
   (bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) F)).map
    (bdi (rMa (point E A))):=by
 change _=pTP k (rMa (point E A)) F
 rw[rLJ]
 ext i
 rw[coeff_map,ahR,rMb]
 change algebraMap (Polynomial k) E (((rLU k F).map (MvPolynomial.eval (state A))).coeff i)=_
 rw[coeff_map]
 generalize (rLU k F).coeff i=Q
 induction Q using MvPolynomial.induction_on with
 | C c=>rw[MvPolynomial.eval_C,MvPolynomial.map_C,MvPolynomial.eval_C]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.eval_X,
   MvPolynomial.eval_X]
  rfl
theorem rL4(hd:afS k d₀)(A:Polynomial (Polynomial k)):
  (rL2 A).map ν=ab0 d₀ (A.map ν):=by
 ext j
 rw[ab2,coeff_map,coeff_map,rL3,hd]
theorem rMt(hd:afS k d₀)(A:Polynomial k)(F:ahI k):
  (rL2 (rMh A F)).map ν =
   (agu d₀ (bdA E (toE F))).map (rMa (point E A)).toRingHom:=by
 rw[bdl (rL9 hd A),rL4 hd,rMs]
theorem rMp(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E](A:Polynomial k)(F:ahI k):
  Polynomial.map (algebraMap (Polynomial k) E) (rMh A F) =
   (bc5 (bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) F))).map
    (rMa (point E A)).toRingHom:=by
 rw[bc6,rMs]
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
theorem rL6(Q:Three E):bdb (C Q)=C (MvPolynomial.pderiv 2 Q):=by
 ext i
 rw[bdc,coeff_C,coeff_C]
 split<;>simp
theorem rL8(E:Type)[Field E]:
  bdb (Polynomial.X:Polynomial (Three E))=0:=by
 ext i
 rw[bdc,coeff_X,coeff_zero]
 split<;>simp
theorem rL7(Q:Four E):
  bdA E (MvPolynomial.pderiv 2 Q)=bdb (bdA E Q):=by
 induction Q using MvPolynomial.induction_on with
 | C c=>
  have hc:bdA E (MvPolynomial.C c)=C (MvPolynomial.C c):=(bdA E).commutes _
  rw[MvPolynomial.pderiv_C,map_zero,hc,rL6,MvPolynomial.pderiv_C,map_zero]
 | add p q hp hq=>
  rw[map_add,map_add,hp,hq,map_add]
  exact(map_add _ _ _).symm
 | mul_X p i hp=>
  have hi:bdA E (MvPolynomial.pderiv 2 (fx i))=bdb (bdA E (fx i)):=by
   by_cases h:i=3
   · subst i;rw[bdB,rL8];simp[MvPolynomial.pderiv_X]
   let j:Fin 3:=⟨i.val,by omega⟩
   rw[show i=j.castSucc from Fin.ext rfl,bdu,rL6]
   have hj:j.castSucc=(2:Coord)↔j=2:=(by decide:∀j:Fin 3,j.castSucc=(2:Coord)↔j=2) j
   simp[MvPolynomial.pderiv_X,Pi.single_apply,hj]
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hi,hp,map_mul]
  unfold bdb
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
theorem rMu(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](A:Polynomial k)(F:ahI k):
  Polynomial.map (algebraMap (Polynomial k) E) (rMh A (MvPolynomial.pderiv 2 F)) =
   (bc5 (bdb (bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) F)))).map
    (rMa (point E A)).toRingHom:=by
 rw[rMp,←MvPolynomial.pderiv_map,rL7]
theorem rMo(A:Polynomial k)(F:ahI k)(t:E):
  Polynomial.eval t ((rMh A F).map ν) =
   MvPolynomial.eval (Function.update (point E A) 3 t) (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[rMi,Polynomial.map_C,eval_C,MvPolynomial.map_C,MvPolynomial.eval_C]
 | add p q hp hq=>
  rw[map_add,Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,Polynomial.map_mul,eval_mul,hp,map_mul,map_mul,MvPolynomial.map_X,
   MvPolynomial.eval_X,rMj]
  by_cases hi:i=3
  · subst i;simp
  rw[if_neg hi,Polynomial.map_C,eval_C,Function.update_of_ne hi]
  rfl
theorem rMk(A:Polynomial k)(F:ahI k)(t:k):
  ν ((rMh A F).eval (C t)) =
   MvPolynomial.eval (Function.update (point E A) 3 (ν (C t))) (toE F):=by
 rw[←rMo,eval_map,eval₂_at_apply]
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
variable{F:ahI k}{A:Polynomial k}
open abk.Geometry abk.agR
theorem rMl(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](F:ahI k)(i:ℕ):
  MvPolynomial.map (algebraMap (Polynomial k) E) ((rLU k F).coeff i) =
  Projection.lower E ((bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) F)).coeff i):=by
 let S:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
 have he:Polynomial.map S (rLU k F)=(bdA E (S F)).map
   (Projection.lower E).toRingHom:=by
  induction F using MvPolynomial.induction_on with
  | C c=>
   rw[rLV,Polynomial.map_C]
   unfold S
   rw[MvPolynomial.map_C]
   have hc:bdA E (fc (algebraMap (Polynomial k) E c)) =
     C (MvPolynomial.C (algebraMap (Polynomial k) E c)):=(bdA E).commutes _
   rw[hc,Polynomial.map_C]
   simp[Projection.lower]
  | add p q hp hq=>
   rw[map_add,Polynomial.map_add,hp,hq,map_add,map_add,Polynomial.map_add]
  | mul_X p j hp=>
   rw[map_mul,Polynomial.map_mul,hp,map_mul,map_mul,Polynomial.map_mul]
   apply congrArg (_ * ·)
   unfold S
   rw[MvPolynomial.map_X,rLW]
   by_cases h:j=3
   · subst j;rw[bdB,Polynomial.map_X,if_pos rfl,Polynomial.map_X]
   let q:Fin 3:=⟨j.val,by omega⟩
   rw[if_neg h,show j=q.castSucc from Fin.ext rfl,bdu,Polynomial.map_C,Polynomial.map_C]
   simp[Projection.lower]
 have hco:=congrArg (fun p:Polynomial (Four E)=>p.coeff i) he
 change ((rLU k _).map S).coeff i=((bdA E _).map _).coeff i at hco
 rw[coeff_map,coeff_map] at hco
 exact hco
theorem rMc{Q:ahI k}(d:ℕ):
  altitude d Q≤altitude 0 Q+d*Q.totalDegree:=by
 apply aFw.mpr
 intro x hx
 have hl:=Raw.af6 0 Q x hx
 rw[zero_mul,add_zero] at hl
 have hb:x.degree≤Q.totalDegree:=by
  exact Finset.le_sup (f:=fun v:Shape=>v.sum fun _ n=>n) hx
 exact Nat.add_le_add hl (Nat.mul_le_mul_left _ hb)
theorem rMv(he:bdA E (toE F)=P)(hb:∀i,(P.coeff i).totalDegree≤d)
  (A:Polynomial k)(i:ℕ):
  ((rMh A F).coeff i).natDegree≤altitude 0 F+d*A.natDegree:=by
 change (((rLU k F).map (MvPolynomial.eval (state A))).coeff i).natDegree≤_
 rw[coeff_map]
 refine(rMg (A:=A) le_rfl _).trans ((rMc _).trans ?_)
 have ht:((rLU k F).coeff i).totalDegree≤d:=by
  rw[←Raw.ajn (E:=E),rMl E F i,he]
  exact(MvPolynomial.totalDegree_rename_le ..).trans (hb i)
 rw[mul_comm d]
 exact Nat.add_le_add (rLZ F i 0) (Nat.mul_le_mul_left _ ht)
theorem rMr(he:bdA E (toE F)=P)
  (h:bdi (rMa (point E A)) P.leadingCoeff≠0):
  (rMh A F).natDegree=P.natDegree:=by
 rw[←natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k) E),rMs,he]
 apply natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le
 rw[coeff_map]
 exact h
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "ν" => algebraMap (Polynomial k) E
variable{F:ahI k}{A:Polynomial k}{d₀:Derivation ℤ E E}
def rMy(P:Polynomial (Three E)):Three E:=
 P.leadingCoeff*(syl P (derivative P) P.natDegree P.natDegree).det *
  (syl P (bdb P) P.natDegree P.natDegree).det
def rMd(P:Polynomial (Three E)):Four E:=Projection.lower E (rMy P)
def qDw(d₀:Derivation ℤ E E)(P:Polynomial (Three E)):Four E:=
 (syl (bc5 P) (agu d₀ P) P.natDegree P.natDegree).det
variable[CharP k 2130706433][IsAlgClosed k]
/-- An ordinary specialization with nonzero leading coefficient, discriminant
and spatial resultant admits a constant last coordinate. -/
theorem rL5(hd:afS k d₀)(he:bdA E (toE F)=P)
  (hb:∀i,(P.coeff i).totalDegree≤d)(hr:0<P.natDegree)
  (hcap:altitude 0 F+d*A.natDegree<2130706433)
  (hreg:MvPolynomial.eval (point E A) (rMd P)≠0)
  (hlock:MvPolynomial.eval (point E A) (qDw d₀ P)=0):
  ∃t:k,let x:=Function.update (point E A) 3 (ν (C t))
       MvPolynomial.eval x (toE F)=0 ∧
       MvPolynomial.eval x (MvPolynomial.pderiv 3 (toE F))≠0 ∧
       MvPolynomial.eval x (MvPolynomial.pderiv 2 (toE F))≠0:=by
 let ψ:=rMa (point E A)
 have hh:bdi ψ (rMy P)≠0:=by
  change rMa (point E A) (rMd P)≠0
  rwa[rMb]
 rw[rMy,map_mul,map_mul] at hh
 have ht:=left_ne_zero_of_mul (left_ne_zero_of_mul hh)
 have heq:=rMr (A:=A) he ht
 have h₁:(syl (rMh A F) (derivative (rMh A F)) P.natDegree P.natDegree).det≠0:=by
  apply(map_ne_zero_iff ν (IsFractionRing.injective ..)).mp
  rw[det_map,←derivative_map,rMs,he,derivative_map,←det_map]
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hh)
 have h₂:(syl (rMh A F) (rMh A (MvPolynomial.pderiv 2 F)) P.natDegree P.natDegree).det≠0:=by
  apply(map_ne_zero_iff ν (IsFractionRing.injective ..)).mp
  rw[det_map,rMs,rMs,←MvPolynomial.pderiv_map,rL7,he,←det_map]
  exact right_ne_zero_of_mul hh
 have h₃:(syl (rMh A F) (rL2 (rMh A F)) P.natDegree P.natDegree).det=0:=by
  apply IsFractionRing.injective (Polynomial k) E
  rw[det_map,rMp,rMt hd,he,←det_map,map_zero]
  change rMa (point E A) (qDw d₀ P)=0
  exact(rMb ..).trans hlock
 have hdeg:(rMh A (MvPolynomial.pderiv 2 F)).natDegree≤P.natDegree:=by
  rw[←natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k) E),
   rMs,←MvPolynomial.pderiv_map,rL7,he]
  exact natDegree_map_le.trans (bda _ P)
 obtain⟨t,h₄,h₅,h₆⟩:=rMx heq hr (Nat.sub_le _ _) hdeg
  (fun i=>(rMv he hb A i).trans_lt hcap) h₁ h₂ h₃
 refine⟨t,?_⟩
 dsimp only
 rw[MvPolynomial.pderiv_map,MvPolynomial.pderiv_map,←rMk,←rMk,←rMk,
   ←rMn,h₄,map_zero]
 exact⟨rfl,(map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr h₅,
   (map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr h₆⟩
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open abk.Geometry abk.agR
theorem rMw{W:Fin 3→ℕ}{Q:Polynomial (Three E)}
  (hp:∀i,abo W d (P.coeff i))(hq:∀i,abo W d (Q.coeff i)):
  abo W ((m+n)*d) (syl P Q m n).det:=by
 have hm (i j:Fin (m+n)):abo W d (syl P Q m n i j):=by
  change abo W d ((aef P Q m n i).coeff j.val)
  induction i using Fin.addCases with
  | left i=>
   rw[bdT,coeff_X_pow_mul']
   split
   · apply hp
   exact abo.zero
  | right i=>
   rw[bdU,coeff_X_pow_mul']
   split
   · apply hq
   exact abo.zero
 rw[Matrix.det_apply']
 apply abo.sum
 intro σ _
 have he:(((Equiv.Perm.sign σ:ℤ):Three E)) =
   MvPolynomial.C ((Equiv.Perm.sign σ:ℤ):E):=by simp
 rw[he]
 apply abo.alo
 have he':(∑_i:Fin (m+n),d)=(m+n)*d:=by simp
 rw[←he']
 exact abo.prod fun i _=>hm (σ i) i
theorem rMz{W:Fin 3→ℕ}(hp:∀i,abo W d (P.coeff i)):
  abo W ((4*P.natDegree+1)*d) (rMy P):=by
 have ht (i:ℕ):abo W d ((derivative P).coeff i):=by
  have he:(i:Three E)+1=MvPolynomial.C ((i:E)+1):=by simp
  rw[coeff_derivative,he,mul_comm]
  exact(hp _).alo _
 have hx (i:ℕ):abo W d ((bdb P).coeff i):=by
  rw[bdc]
  exact((hp _).pd 2).mono (Nat.sub_le _ _)
 rw[rMy,show(4*P.natDegree+1)*d =
    d+(P.natDegree+P.natDegree)*d+(P.natDegree+P.natDegree)*d by ring]
 exact((hp P.natDegree).mul (rMw hp ht)).mul (rMw hp hx)
theorem rMe(hb:∀i,(P.coeff i).totalDegree≤d)
  (hw:∀i,MvPolynomial.weightedTotalDegree Fin.val (P.coeff i)≤w):
  (rMd P).totalDegree≤(4*P.natDegree+1)*d ∧
  MvPolynomial.weightedTotalDegree Fin.val (rMd P)≤(4*P.natDegree+1)*w:=by
 rw[rMd,Projection.lower,
  MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)]
 exact⟨(MvPolynomial.totalDegree_rename_le ..).trans
      (acP (rMz fun i=>abo.acJ (hb i))),
     agS.mpr (rMz (W:=Fin.val) fun i=>agS.mp (hw i))⟩
theorem rL0(Q:Three E)(hw:MvPolynomial.weightedTotalDegree Fin.val Q≤2):
  Q.degreeOf 2≤1:=by
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro x hx
 have h:=agS.mp hw _ hx
 rw[Finsupp.weight_eq_sum] at h
 simp[Fin.sum_univ_succ,smul_eq_mul] at h
 omega
end aaa.Plane.bcB
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial aab Raw adI
open scoped Classical
local notation "Coord" => Fin 4
local notation "fc" => MvPolynomial.C (σ:=Coord)
local notation "fx" => MvPolynomial.X (σ:=Coord)
variable{k:Type} [Field k]{a b d e l m n r w:ℕ}
 {H R:ahI k}{h:ahJ k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]
 {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {f:Polynomial Φ} [Fact (Irreducible f)]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open MvPolynomial abk.Geometry
variable{H₀:Four E}{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}{i:ℕ}
theorem de0.rL1(hP:de0 φ f P r)
  (hn:φ (pderiv 3 H₀)≠0)(hd:aaf.aeO φ H₀ d₀ δ)(hs:ab0 δ f=0):
  φ (qDw d₀ P)=0:=by
 change φ.toRingHom (qDw d₀ P)=0
 rw[qDw,det_map]
 have h₁:=de2 hn hd hs hP
 have h₂:f∣(bc5 P).map φ.toRingHom:=by
  rw[bc6,←bde,hP.afN]
 have ht:((agu d₀ P).map φ.toRingHom).natDegree≤P.natDegree:=
  natDegree_map_le.trans ((bda ..).trans natDegree_map_le)
 have he:((bc5 P).map φ.toRingHom).natDegree≤P.natDegree:=
  natDegree_map_le.trans natDegree_map_le
 have hfp:=(Fact.out:Irreducible f).natDegree_pos
 have hr:=hfp.trans_le hP.lower
 have hx:=rLL (RingHom.id _) he ht hr h₂ h₁
 by_contra h
 have hz:=natDegree_le_of_dvd hx (C_ne_zero.mpr h)
 rw[RingHom.id_apply,natDegree_C] at hz
 omega
variable[CharP Φ 2130706433]
theorem de0.rMf(hP:de0 φ f P r)
  (hp:aab.principal φ H₀)(hn:φ (pderiv 3 H₀)≠0)
  (hm:f.Monic)(hi:Transcendental (base φ 2) (f.coeff i))
  (hu:P.natDegree<2130706433)
  (hw:∀i,weightedTotalDegree Fin.val (P.coeff i)≤2):
  φ (rMd P)≠0:=by
 have hx:¬ P∣bdb P:=by
  rw[←hP.afN]
  exact de8 hp hn (bcZ hm hi) hP
   (fun j=>rL0 _ (hw j))
 have ht:¬ P∣derivative P:=by
  intro hh
  apply hP.rLK hu
  rw[derivative_map,←bde,hP.afN]
  exact hh
 have hpos:=(Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower
 have htd:(derivative P).natDegree≤P.natDegree:=
  (natDegree_derivative_le P).trans (Nat.sub_le _ _)
 have hxd:(bdb P).natDegree≤P.natDegree:=bda _ _
 change bdi φ (rMy P)≠0
 exact(map_ne_zero_iff (bdi φ) (bdp hp hn)).mpr
  (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP.prime.ne_zero)
    (bdS hP.prime ht rfl htd hpos))
    (bdS hP.prime hx rfl hxd hpos))
variable[IsAlgClosed k][CharP k 2130706433]
local notation "ν" => algebraMap (Polynomial k) E
variable{F:ahI k}
theorem de0.dSU(hP:de0 φ f P r)
  (he:bdA E (toE F)=P)
  (hp:aab.principal φ H₀)(hn:φ (pderiv 3 H₀)≠0)
  (hd:aaf.aeO φ H₀ d₀ δ)(hs:ab0 δ f=0)
  (hd₀:afS k d₀)(hm:f.Monic)(hi:Transcendental (base φ 2) (f.coeff i))
  (hu:P.natDegree<2130706433)(hb:∀i,(P.coeff i).totalDegree≤d)
  (hw:∀i,weightedTotalDegree Fin.val (P.coeff i)≤2):
  ∃Q:Four E,φ Q≠0∧Q.totalDegree≤(4*P.natDegree+1)*d ∧
   weightedTotalDegree Fin.val Q≤(4*P.natDegree+1)*2 ∧
   ∀A:Polynomial k,altitude 0 F+d*A.natDegree<2130706433 →
    MvPolynomial.eval (point E A) H₀=0→MvPolynomial.eval (point E A) Q≠0 →
    ∃t:k,let x:=Function.update (point E A) 3 (ν (Polynomial.C t))
         MvPolynomial.eval x (toE F)=0 ∧
         MvPolynomial.eval x (pderiv 3 (toE F))≠0 ∧
         MvPolynomial.eval x (pderiv 2 (toE F))≠0:=by
 obtain⟨ha,hb'⟩:=rMe hb hw
 refine⟨rMd P,hP.rMf hp hn hm hi hu hw,ha,hb',?_⟩
 intro A hcap h₀ h₁
 apply rL5 hd₀ he hb ((Fact.out:Irreducible f).natDegree_pos.trans_le hP.lower)
  hcap h₁
 obtain⟨U,hU⟩:=(hp _).mp (hP.rL1 hn hd hs)
 rw[hU,map_mul,h₀,zero_mul]
end aaa.Plane.bcB
end
end
section
/- StemBox19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
noncomputable section
namespace aaa.bGg
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem pack(hs:0<s):anR (2*s) 2 1 0:=by
 intro a b c d n h h'
 rw[Nat.mul_succ,one_mul] at h
 rw[Nat.mul_succ,zero_mul] at h'
 have hn:2*n≤2*s*n:=Nat.mul_le_mul_right _ (by omega)
 by_cases hc:0<c
 · let q:=min a (2*s-1)
   let k:=min d (2*s-1-q)
   refine⟨q,0,1,k,?_⟩
   simp only[one_mul,zero_mul]
   unfold k q
   omega
 · let r:=min b 2
   let q:=min a (2*s-r)
   let k:=min d (2*s-r-q)
   refine⟨q,r,0,k,?_⟩
   simp only[one_mul,zero_mul]
   unfold k q r
   omega
def aBV(s:ℕ)(hs:0<s):Box Coord:=
 aoc (2*s) 2 1 0 (pack hs) Dp (by omega) Dp Dp
theorem dSY(hs:0<s):dRF (aBV s hs) 2 s 1:=by
 refine⟨?_,rfl,by decide,hs,by decide,le_rfl,le_rfl⟩
 funext i
 change four 1 i=1
 fin_cases i<;>rfl
abbrev chain(a b:ℕ):=
 Σ k:Fin (b/2+1),Σ j:Fin (b-2*k.val+1),
  Σ r:Fin (a-(k.val+j.val)+1),Fin (a+1-(k.val+j.val+r.val))
def read(hS:B.S=four 1)(hT:B.T=three 0)(x:B.region a b):chain a b:=by
 have h:=x.property
 change Finsupp.weight B.S x.val≤a∧Finsupp.weight B.T x.val≤b at h
 rw[hS,hT,an7,aoL,one_mul,zero_mul] at h
 exact⟨⟨x.val 2,by omega⟩,⟨x.val 1,by dsimp only;omega⟩,
  ⟨x.val 3,by dsimp only;omega⟩,⟨x.val 0,by dsimp only;omega⟩⟩
def akM(hS:B.S=four 1)(hT:B.T=three 0)(y:chain a b):B.region a b:=by
 obtain⟨k,j,r,i⟩:=y
 refine⟨vec i.val j.val k.val r.val,?_⟩
 change Finsupp.weight B.S _≤a∧Finsupp.weight B.T _≤b
 rw[hS,hT,an7,aoL,one_mul,zero_mul]
 change i.val+j.val+k.val+r.val≤a∧j.val+2*k.val+0≤b
 omega
def azq(hS:B.S=four 1)(hT:B.T=three 0)(a b:ℕ):
  B.region a b ≃ chain a b where
 toFun:=read hS hT
 invFun:=akM hS hT
 left_inv:=by
  intro x
  apply Subtype.ext
  ext i
  fin_cases i<;>rfl
 right_inv:=by rintro ⟨r,k,j,i⟩;rfl
def raw(a b:ℕ):=
 ∑k∈range (b/2+1), ∑j∈range (b-2*k+1),
  ∑r∈range (a-(k+j)+1),(a+1-(k+j+r))
theorem azx(hS:B.S=four 1)(hT:B.T=three 0)
  (a b:ℕ):B.count a b=raw a b:=by
 rw[Box.count,Fintype.card_congr (azq hS hT a b)]
 simp only[chain,Fintype.card_sigma,Fintype.card_fin,raw]
 rw[←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun k _=> ?_
 rw[←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun j _=> ?_
 rw[←Fin.sum_univ_eq_sum_range]
end aaa.bGg
end
end
/- StemCount19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
noncomputable section
namespace aaa.bGg
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def tri(a:ℚ):=(a+2)*(a+1)/2
def line(a b:ℚ):=((a+3)*(a+2)*(a+1)-(a-b+2)*(a-b+1)*(a-b))/6
def full(a b:ℚ)(r:ℕ):=
 ((b+2)^2*(24*a^2-24*a*b+72*a+7*b^2-32*b+48)
  -3*r*(8*a^2-8*a*b+24*a+2*b^2-12*b+15))/192
theorem triangle(j:ℕ):
  (∑i∈range (j+1),((j+1-i:ℕ):ℚ))=tri j:=by
 induction j with
 | zero=>norm_num[tri]
 | succ j ih=>
  rw[sum_range_succ',show(fun i:ℕ=>((j.succ+1-(i+1):ℕ):ℚ)) =
   (fun i:ℕ=>((j+1-i:ℕ):ℚ)) from by ext i;rw[show j.succ+1-(i+1)=j+1-i by omega],ih]
  unfold tri
  rw[Nat.sub_zero]
  push_cast
  ring
theorem rows(a b:ℕ):
  (∑j∈range (b+1),tri ((a:ℚ)-j))=line a b:=by
 induction b with
 | zero=>norm_num[sum_range_one,Nat.cast_zero,sub_zero,tri,line];ring
 | succ b ih=>
  rw[sum_range_succ,ih]
  unfold tri line
  push_cast
  ring
theorem dST(a b:ℕ)(hw₀:b≤a):
  (∑i∈range (b/2+1),line ((a:ℚ)-i) ((b:ℚ)-2*i))=full a b (b%2):=by
 induction b using Nat.strong_induction_on generalizing a with
 | ind b ih=>
  by_cases hw:b<2
  · interval_cases b<;>norm_num[full,line]<;>ring
  have hb:2≤b:=by omega
  have he:=ih (b-2) (by omega) (a-1) (by omega)
  rw[show b/2+1=((b-2)/2+1)+1 by omega,sum_range_succ']
  have hg:(∑i∈range ((b-2)/2+1),line ((a:ℚ)-(↑(i+1:ℕ))) ((b:ℚ)-2*(↑(i+1:ℕ)))) =
    full (↑(a-1:ℕ)) (↑(b-2:ℕ)) ((b-2)%2):=by
   rw[←he]
   refine sum_congr rfl (fun i hi=> ?_)
   rw[Nat.cast_sub (by omega:1≤a),Nat.cast_sub hb]
   push_cast
   congr 1<;>ring
  rw[hg,Nat.cast_sub (by omega:1≤a),Nat.cast_sub hb,show(b-2)%2=b%2 by omega]
  unfold full line
  push_cast
  ring
theorem count(hS:B.S=four 1)(hT:B.T=three 0)(hb:b≤a):
  (B.count a b:ℚ)=full a b (b%2):=by
 rw[azx hS hT,raw,←dST a b hb]
 simp only[Nat.cast_sum]
 refine sum_congr rfl (fun i hi=> ?_)
 rw[mem_range] at hi
 have h:line (↑a-i) (↑b-2*i) =
   ∑j∈range (b-2*i+1),tri ((↑(a-i:ℕ):ℚ)-j):=by
  rw[rows,Nat.cast_sub (by omega:i≤a),Nat.cast_sub (by omega:2*i≤b)];push_cast;rfl
 rw[h]
 refine sum_congr rfl (fun j hj=> ?_)
 rw[mem_range] at hj
 rw[show(↑(a-i:ℕ):ℚ)-j=↑(a-(i+j):ℕ) by rw[←Nat.cast_sub (by omega:j≤a-i),Nat.sub_sub],←triangle]
 exact sum_congr rfl (fun r _=>by rw[show a+1-(i+j+r)=a-(i+j)+1-r by omega])
end aaa.bGg
end
end
/- StemCubic19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
noncomputable section
namespace aaa.bGg
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
open aae abk.agR
def aqf(x b:ℚ):=b*x-b+x^2-3*x+7/3
def mix(x b a w:ℚ):=(2*b+4*x-6)*a+(2*b*x-3*b+x^2-6*x+7)*w
def aL6(x b:ℚ):=(-b^2+5*b+x^2+4*x-8)/2
def dSB(b a w:ℚ)(r:ℕ):=full a w r-full (a-b) (w-2) r
def dSZ(x b a w:ℚ)(r:ℕ):=
 full (x+a) (2+w) r-full (x+a-b) w r-aqf x b-mix x b a w/2-aL6 x b-dSB b a w r
theorem expand(x b a w n:ℚ)(r:ℕ):
  full (x*n+a) (2*n+w) r-full (x*n+a-b) (2*n+w-2) r =
  aqf x b*n^3+(mix x b a w/2+aL6 x b)*n^2+(dSZ x b a w r*n+dSB b a w r):=by
 unfold dSZ dSB aqf mix aL6 full
 ring
variable{E:Type} [Field E]{R:MvPolynomial Coord E}
theorem cubic(hp:Prime R)(hS:B.S=four 1)(hT:B.T=three 0)
  (ha:4≤B.a)(hw:B.b=2)
  (hd:weightedTotalDegree B.S R=b)(he:weightedTotalDegree B.T R=2)(a w:ℕ):
  Cubic (fun n=>(B.size (Ideal.span {R}) (B.a*n+a) (B.b*n+w):ℚ))
   (aqf B.a b) (mix B.a b a w/2+aL6 B.a b):=by
 refine⟨dSZ B.a b a w (w%2),dSB b a w (w%2),?_⟩
 filter_upwards [eventually_ge_atTop (a+w+b+2)] with n hn
 have hn':=Nat.mul_le_mul_right n ha
 rw[hw]
 have hb:b≤B.a*n+a:=by omega
 have hu:2≤2*n+w:=by omega
 have hs:=B.aAh hp.ne_zero hd he (B.a*n+a-b) (2*n+w-2)
 rw[Nat.add_sub_of_le hb,Nat.add_sub_of_le hu] at hs
 have h:(B.size (Ideal.span {R}) (B.a*n+a) (2*n+w):ℚ) =
   (B.count (B.a*n+a) (2*n+w):ℚ)-B.count (B.a*n+a-b) (2*n+w-2):=by
  rw[eq_sub_iff_add_eq]
  exact_mod_cast hs
 rw[h,count hS hT (by omega),count hS hT (by omega),show(2*n+w)%2=w%2 by omega,
  show(2*n+w-2)%2=w%2 by omega,Nat.cast_sub hb,Nat.cast_sub hu]
 push_cast
 exact expand B.a b a w n (w%2)
theorem cost(hp:Prime R)(hS:B.S=four 1)(hT:B.T=three 0)
  (ha:4≤B.a)(hw:B.b=2)
  (hd:weightedTotalDegree B.S R=b)(he:weightedTotalDegree B.T R=2)(a w:ℕ):
  Box.Mixed B (Ideal.span {R}) a w (mix B.a b a w/2):=by
 intro n
 have h:=(cubic hp hS hT ha hw hd he (n*a) (n*w)).diff (cubic hp hS hT ha hw hd he 0 0)
 have hi:mix B.a b (↑(n*a)) (↑(n*w))/2+aL6 B.a b -
   (mix B.a b (↑(0:ℕ)) (↑(0:ℕ))/2+aL6 B.a b)=n*(mix B.a b a w /2):=by
  unfold mix
  push_cast
  ring
 rw[hi] at h
 exact h.replace (by simp[Box.arh])
end aaa.bGg
end
end
/- StemRate19 -/
section
/-! A chart with vertical weights 0,1,2,0. The enumeration uses the
nested coordinate method of Arc015 in the order 2,1,3,0. -/
noncomputable section
namespace aaa.bGg
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
open aae abk.agR
variable{E J:Type} [Field E]{R F:MvPolynomial Coord E}{agx:ℕ}
 {T:Finset J}{j₀:J→ Coord→E}{v₀:J→ℕ}
theorem dSD(h₂:pderiv 2 R≠0)(hne:abo wall 2 R):
  weightedTotalDegree wall R=2:=by
 refine le_antisymm (agS.mpr hne) ?_
 obtain⟨x,hx,hx'⟩:=an0 (show 2∈R.vars from
  by by_contra h;exact h₂ (pderiv_eq_zero_of_notMem_vars h))
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=(agZ wall R) _ hx
 rw[map_add,Finsupp.weight_single,one_smul,show wall 2=2 by rfl] at he
 omega
theorem proper{A M:ℚ}(hp:Prime R)(hc:0≤A)
  (hR:aeR (B.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 A)
  (ho:∀z∈T,eval (j₀ z) R=0)
  (hn:F∉Ideal.span {R})(hF:F∈B.frame E a w)
  (hm:Box.Mixed B (Ideal.span {R}) a w M)
  (hv:∀z∈T,F∈Ideal.span {R}⊔afE (j₀ z) (v₀ z)):
  ((∑z∈T,v₀ z:ℕ):ℚ)≤2*A*M:=by
 have hI:=Ideal.isPrime_span_singleton_of_prime hp
 have hD:=aBt hp
 have hd:dim (Ideal.span {R}⊔Ideal.span {F})≤2:=
  (an4 hI hn).trans_eq (by rw[hD])
 have h:=hR.bound hc Dp le_sup_left hd
  (mul_le_mul_of_nonneg_left (hm.agx hI hD hn hF) hc)
 have hl:=aoj hv (d:=3) (b:=A*M/3) Dp h (by norm_num;linarith)
 have ho' (z:J) (hz:z∈T):R∈afE (j₀ z) 1:=afF.mpr (ho z hz)
 have hh:=apR (by simp) ho' hl
 norm_num[Nat.factorial] at hh ⊢
 linarith only[hh]
def rate(s agx a w:ℕ):ℚ:=
 (agx:ℚ)^2/4*((10*(s:ℚ)-4)*a+(8*(s:ℚ)^2-11*s+4)*w)
theorem total(hs:2≤s)(hp:Prime R)(h₂:pderiv 2 R≠0)
  (hdeg:R.totalDegree≤ s+1)(hne:abo wall 2 R)
  (hR:aeR ((aBV s (by omega)).aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2
   ((agx:ℚ)^2/(2:ℚ)^2))
  (ho:∀z∈T,eval (j₀ z) R=0)
  (hn:F∉Ideal.span {R})(ha:F.totalDegree≤a)(hw:abo wall w F)
  (hv:∀z∈T,F∈Ideal.span {R}⊔afE (j₀ z) (v₀ z)):
  ((∑z∈T,v₀ z:ℕ):ℚ)≤rate s agx a w:=by
 have hs':0<s:=by omega
 have ht:=dSY hs'
 have hd:weightedTotalDegree (aBV s hs').S R=R.totalDegree:=by
  rw[ht.first,aCu]
 have he:weightedTotalDegree (aBV s hs').T R=2:=dSD h₂ hne
 have hm:=cost hp rfl rfl (by change 4≤2*s;omega) rfl hd he a w
 have hF:F∈(aBV s hs').frame E a w:=by
  rw[Box.azZ,ht.first]
  exact⟨abo.acJ ha,hw⟩
 refine(proper hp (by positivity) hR ho hn hF hm hv).trans ?_
 rw[show(aBV s hs').a=2*s by rfl]
 unfold rate mix
 push_cast
 have hd':(0:ℚ)≤s+1-(R.totalDegree:ℚ):=sub_nonneg.mpr (by exact_mod_cast hdeg)
 have hs'':(0:ℚ)≤4*s-3:=by
  have h':(2:ℚ)≤s:=by exact_mod_cast hs
  linarith
 have h':(0:ℚ)≤(agx:ℚ)^2/4*(s+1-(R.totalDegree:ℚ))*(2*a+(4*s-3)*w):=
  by positivity
 linarith only[h']
end aaa.bGg
end
end
/- StemPull19 -/
section
/-! Clearing a denominator in the third derivative, following Arc014 Graph.merged. -/
noncomputable section
namespace aaa.bGg
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
open abk.agR
variable{E L:Type} [Field E][CommRing L]{R F A N:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{φ ψ:MvPolynomial Coord E →+* L}
def num(d:Derivation ℤ E E)(R:MvPolynomial Coord E):= -(dr d 1 (after 2) R)
theorem dSA (i : Coord) : abo wall (wall i+1) (after 2 i : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (abo.var _).mono (by fin_cases i <;> first | exact le_rfl | contradiction)
  exact abo.zero
theorem dSS(hd:R.totalDegree≤ s+1)(hw:abo wall 2 R):
  abo (fun _=>1) (s+1) (num d₀ R)∧abo wall 3 (num d₀ R):=by
 refine⟨?_,?_⟩
 · exact((adX d₀ _ _ (abo.one.mono (Nat.zero_le _)) (adL 2)
    (abo.acJ hd)).neg).mono (by omega)
 exact(adX d₀ _ _ (abo.one.mono (Nat.zero_le _)) dSA hw).neg
def term(A N:MvPolynomial Coord E)(k:ℕ)(x:Coord →₀ ℕ)(c:E):=
 monomial (x.erase 3) c*N^(x 3)*A^(k-x 3)
def pull(A N:MvPolynomial Coord E)(k:ℕ)(F:MvPolynomial Coord E):=
 ∑x∈F.support,term A N k x (F.coeff x)
theorem ajC(x:Coord →₀ ℕ):Finsupp.weight Fin.val x=x 1+2*x 2+3*x 3:=by
 rw[show(Fin.val:Coord→ℕ)=three 3 by funext i;fin_cases i<;>rfl,aoL]
theorem dS0(hA:abo (fun _=>1) s A)(hA':abo wall 0 A)
  (hN:abo (fun _=>1) (s+1) N)(hN':abo wall 3 N)
  {x:Coord →₀ ℕ}(ha:Finsupp.weight (fun _=>1) x≤a)
  (hw:Finsupp.weight Fin.val x≤w)(c:E):
  abo (fun _=>1) (a+w/3*s) (term A N (w/3) x c) ∧
  abo wall w (term A N (w/3) x c):=by
 have ht:(fun _:Coord=>(1:ℕ))=four 1:=by funext i;fin_cases i<;>rfl
 rw[ht,an7,one_mul] at ha
 rw[ajC] at hw
 have hh:x 3≤w/3:=by omega
 have h₀:abo (fun _=>1) (x 0+x 1+x 2)
   (monomial (x.erase 3) c:MvPolynomial Coord E):=by
  intro i hi
  have hh':=mem_singleton.mp (support_monomial_subset hi)
  subst i
  rw[ht,an7];simp
 have h₁:abo wall (x 1+2*x 2)
   (monomial (x.erase 3) c:MvPolynomial Coord E):=by
  intro i hi
  have hh':=mem_singleton.mp (support_monomial_subset hi)
  subst i
  rw[show wall=three 0 from rfl,aoL];simp
 constructor
 · apply((h₀.mul (hN.pow (x 3))).mul (hA.pow (w/3-x 3))).mono
   have hle:=Nat.mul_le_mul_right s hh
   rw[Nat.sub_mul,Nat.mul_succ];omega
 apply((h₁.mul (hN'.pow (x 3))).mul (hA'.pow (w/3-x 3))).mono
 omega
theorem dSW(hd:R.totalDegree≤ s+1)(hh:abo wall 2 R)
  (ha:abo (fun _=>1) a F)(hw:abo Fin.val w F):
  (pull (pderiv 2 R) (num d₀ R) (w/3) F).totalDegree≤a+w/3*s ∧
  abo wall w (pull (pderiv 2 R) (num d₀ R) (w/3) F):=by
 obtain⟨hN,hN'⟩:=dSS (d₀:=d₀) hd hh
 have hA:=((abo.acJ hd).pd 2).mono (by omega:s+1-1≤s)
 have hA':abo wall 0 (pderiv 2 R):=hh.pd 2
 have h (x) (hx:x∈F.support):=dS0 hA hA' hN hN' (ha x hx) (hw x hx) (F.coeff x)
 exact⟨acP (abo.sum fun x hx=>(h x hx).1),abo.sum fun x hx=>(h x hx).2⟩
structure Connection(A N:MvPolynomial Coord E) (φ ψ:MvPolynomial Coord E →+* L):Prop where
 base:∀c,ψ (C c)=φ (C c)
 axis:∀i:Coord,i≠3→ψ (MvPolynomial.X i)=φ (MvPolynomial.X i)
 last:ψ N=φ (MvPolynomial.X 3)*ψ A
theorem Connection.term_eq(h:Connection A N φ ψ)(x:Coord →₀ ℕ)(c:E)(hx:x 3≤k):
  ψ (term A N k x c)=φ (monomial x c)*ψ A^k:=by
 have he:ψ (monomial (x.erase 3) c)=φ (monomial (x.erase 3) c):=by
  rw[monomial_eq,Finsupp.prod,map_mul,map_prod,map_mul,map_prod,h.base]
  refine congrArg (_*·) (prod_congr rfl fun j hj=> ?_)
  rw[Finsupp.support_erase] at hj
  rw[map_pow,map_pow,h.axis j (mem_erase.mp hj).1]
 have ha:monomial x c=monomial (x.erase 3) c*MvPolynomial.X 3^(x 3):=by
  rw[←monomial_add_single]
  apply congrArg (fun y:Coord →₀ ℕ=>monomial y c)
  ext j
  by_cases hj:j=3<;>simp[hj]
 rw[term,map_mul,map_mul,he,map_pow,map_pow,h.last,mul_pow,ha,map_mul,map_pow,
  ←mul_assoc,mul_assoc _ (ψ A^_),←pow_add,Nat.add_sub_of_le hx]
theorem Connection.eq(h:Connection A N φ ψ)(hw:abo Fin.val w F):
  ψ (pull A N (w/3) F)=φ F*ψ A^(w/3):=by
 unfold pull
 conv_rhs=>rw[as_sum F,map_sum,sum_mul]
 rw[map_sum]
 refine sum_congr rfl fun x hx=>h.term_eq x _ ?_
 have he:=hw x hx
 rw[ajC] at he
 omega
end aaa.bGg
end
end
/- StemLocal19 -/
section
/-! Clearing denominators preserves all truncated local orders at ordinary sites. -/
noncomputable section
namespace aaa.bGg
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM abk.agR
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E:Type} [Field E]{R H F A N V:MvPolynomial Coord E}
  {x y:Coord→E}{D:Ideal (MvPolynomial Coord E)}
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)
theorem dSO(hA:eval y A≠0)(n:ℕ):
  ∃V,eval y A*eval y V=1∧1-A*V∈afE y n:=by
 let K:=MvPolynomial.C (σ:=Coord) ((eval y A)⁻¹)
 let B:=1-A*K
 let V:=K*(∑i∈range (n+1),B^i)
 have hB:eval y B=0:=by
  rw[show B=1-A*C ((eval y A)⁻¹) from rfl,map_sub,map_one,map_mul,eval_C,
   mul_inv_cancel₀ hA,sub_self]
 have hV:1-A*V=B^(n+1):=by
  unfold V
  rw[←mul_assoc,show A*K=1-B from by unfold B;ring,mul_neg_geom_sum,sub_sub_cancel]
 refine⟨V,?_,?_⟩
 · apply sub_eq_zero.mp
   have h:=congrArg (eval y) hV
   rw[map_sub,map_one,map_mul,map_pow,hB,zero_pow (by omega)] at h
   exact(sub_eq_zero.mp h).symm ▸ by ring
 rw[hV,pow_succ']
 exact Ideal.mul_mem_left _ _ (aoJ y n (Ideal.pow_mem_pow (afF.mpr hB) n))
def adapt(N V:MvPolynomial Coord E):MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E:=
 aeval (fun i=>if i=3 then N*V else Y i)
theorem dSy(hc:Connection A N (eval x) (eval y))(he:eval y A*eval y V=1)
  (F:MvPolynomial Coord E):eval y (adapt N V F)=eval x F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[adapt,aeval_C,algebraMap_eq,hc.base]
 | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_mul,map_mul,hp]
  unfold adapt
  rw[aeval_X]
  by_cases hi:i=3
  · rw[if_pos hi,map_mul,hc.last,mul_assoc,he,mul_one,hi]
  rw[if_neg hi,hc.axis i hi]
theorem dSz(hc:Connection A N (eval x) (eval y))(he:eval y A*eval y V=1)
  (n:ℕ):afE x n≤(afE y n).comap (adapt N V):=by
 have hi:(afE x 1).map (adapt N V)≤afE y 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro P hP
  change adapt N V P∈afE y 1
  rw[afF,aeval_eq_eval,dSy hc he]
  exact afF.mp hP
 rw[←Ideal.map_le_iff_le_comap,anC,anC y,Ideal.map_pow]
 exact Ideal.pow_right_mono hi _
theorem dSx(hi:1-A*V∈D):
  Connection A N ((Ideal.Quotient.mk D).comp (adapt N V).toRingHom) (Ideal.Quotient.mk D) ∧
  IsUnit ((Ideal.Quotient.mk D) A):=by
 let π:=Ideal.Quotient.mk D
 have hv:π A*π V=1:=by
  have h:=Ideal.Quotient.eq_zero_iff_mem.mpr hi
  rw[map_sub,map_one,map_mul,sub_eq_zero] at h
  exact h.symm
 refine⟨⟨fun c=> ?_,fun i h=> ?_,?_⟩,isUnit_of_dvd_one ⟨π V,hv.symm⟩⟩
 · change π (C c)=π (adapt N V (C c))
   rw[adapt,aeval_C,algebraMap_eq]
 · change π (Y i)=π (adapt N V (Y i))
   rw[adapt,aeval_X,if_neg h]
 change π N=π (adapt N V (Y 3))*π A
 rw[adapt,aeval_X,if_pos rfl,map_mul,mul_assoc,mul_comm (π V),hv,mul_one]
theorem anh(hc:Connection A N (eval x) (eval y))(hA:eval y A≠0)
  (hH:pull A N (weightedTotalDegree Fin.val H/3) H∈Ideal.span {R})
  (hw:abo Fin.val w F)(hv:F∈Ideal.span {H}⊔afE x n):
  pull A N (w/3) F∈Ideal.span {R}⊔afE y n:=by
 let D:=Ideal.span {R}⊔afE y n
 let π:=Ideal.Quotient.mk D
 obtain⟨V,he,hi⟩:=dSO hA n
 obtain⟨hpc,hu⟩:=dSx (N:=N) (D:=D) (Ideal.mem_sup_right hi)
 have hp:adapt N V H∈D:=by
  have hh:π (pull A N (weightedTotalDegree Fin.val H/3) H)=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hH)
  unfold π at hh
  rw[hpc.eq (agZ Fin.val H),(hu.pow _).mul_left_eq_zero] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh
 have hm:Ideal.span {H}⊔afE x n≤D.comap (adapt N V):=by
  refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)) ?_
  exact(dSz hc he n).trans (Ideal.comap_mono (show afE y n≤D from le_sup_right))
 have hf:π (adapt N V F)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (hm hv)
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 rw[hpc.eq hw]
 exact mul_eq_zero_of_left hf _
end aaa.bGg
end
end
/- StemSheet19 -/
section
/-! Uniform charge for sheets and their asymptotic closures, following Arc028 and JointDeck. -/
noncomputable section
namespace aaa.bGg
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM abk.agR
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
open Gauge aaf
open scoped Pointwise
variable{E Φ L J:Type} [Field E][Field Φ][Field L][Algebra E Φ]
 {H R:MvPolynomial Coord E}{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {ψ:MvPolynomial Coord E →+* L}{ι:Φ →+* L}
 {T I:Finset J}{V:J→abn Φ}{x:Φ}{S:Submodule E Φ}
 {j₀ j₁:J→ Coord→E}{d₀:Derivation ℤ E E}
 {agx:ℕ}
def charge(s p a w:ℕ):ℚ:=
 (p:ℚ)^2/12*((30*(s:ℚ)-12)*a+(34*(s:ℚ)^2-37*s+12)*w)
theorem dSX(hs:2≤s):rate s p (a+w/3*s) w≤charge s p a w:=by
 have hs':(2:ℚ)≤s:=by exact_mod_cast hs
 have hw':(0:ℚ)≤w-3*↑(w/3:ℕ):=sub_nonneg.mpr (by exact_mod_cast show 3*(w/3)≤w by omega)
 have ht:(0:ℚ)≤10*s-4:=by linarith
 have h:(0:ℚ)≤(p:ℚ)^2/12*(10*s-4)*s*(w-3*↑(w/3:ℕ)):=by positivity
 unfold rate charge
 rw[Nat.cast_add,Nat.cast_mul]
 linarith only[h]
theorem aCZ:charge s p (a+b) (w+k)=charge s p a w+charge s p b k:=by
 unfold charge
 push_cast
 ring
theorem charge_mul:charge s p (n*a) (n*w)=n*charge s p a w:=by
 unfold charge
 push_cast
 ring
def bGb(φ:MvPolynomial Coord E →ₐ[E] Φ)(T:Finset J)(V:J→abn Φ)
  (s agx:ℕ):Prop:=
 ∀ ⦃a w:ℕ⦄ ⦃x:Φ⦄,x∈ag9 φ (fun _=>1) Fin.val a w→x≠0 →
  ∀ ⦃I:Finset J⦄,I⊆T→(∑z∈I,(V z).val x)≤charge s agx a w
theorem dSR(hs:2≤s)(hp:Prime R)(hd:R.totalDegree≤s+1)(hh:abo wall 2 R)
  (hR:aeR ((aBV s (by omega)).aeX E) (Ideal.span {R}) T j₁ (fun _=>1) 2
   ((agx:ℚ)^2/(2:ℚ)^2))
  (ho:∀z∈T,eval (j₁ z) R=0)
  (hc:∀z∈T,Connection (pderiv 2 R) (num d₀ R) (eval (j₀ z)) (eval (j₁ z)))
  (hA:∀z∈T,eval (j₁ z) (pderiv 2 R)≠0)
  (hφ:RingHom.ker φ.toRingHom=Ideal.span {H})
  (hψ:∀F,ψ F=0↔F∈Ideal.span {R})(hm:ψ (pderiv 2 R)≠0)
  (hg:Connection (pderiv 2 R) (num d₀ R) (ι.comp φ.toRingHom) ψ)
  (hl:∀z∈T,Local (V z) φ.toRingHom (j₀ z)):
  bGb φ T V s agx:=by
 intro a w x hx hne I hI
 obtain⟨F,ha,hw,rfl⟩:=hx
 have hs₀:pderiv 2 R≠0:=fun h=>hm (by rw[h,map_zero])
 let P:=pull (pderiv 2 R) (num d₀ R) (w/3) F
 have hn:P∉Ideal.span {R}:=by
  rw[←hψ]
  unfold P
  rw[hg.eq hw]
  exact mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hne) (pow_ne_zero _ hm)
 have hr:pull (pderiv 2 R) (num d₀ R) (weightedTotalDegree Fin.val H/3) H∈Ideal.span {R}:=by
  rw[←hψ,hg.eq (agZ Fin.val H),RingHom.comp_apply]
  have hz:φ.toRingHom H=0:=RingHom.mem_ker.mp (hφ.symm ▸ Ideal.mem_span_singleton_self H)
  rw[hz,map_zero,zero_mul]
 have hh':=fun z (hz:z∈T)=>(hl z hz).order (show φ.toRingHom F≠0 from hne)
 choose! m hval hnear using hh'
 unfold ajV at hnear
 rw[hφ] at hnear
 obtain⟨hft,hfw⟩:=dSW (d₀:=d₀) hd hh ha hw
 have ht:=total hs hp hs₀ hd hh hR ho hn hft hfw
  (fun z hz=>anh (hc z hz) (hA z hz) hr hw (hnear z hz))
 rw[Nat.cast_sum] at ht
 refine le_trans ?_ (ht.trans (dSX hs))
 refine le_trans (b:=∑z∈I,(m z:ℚ)) (le_of_eq (sum_congr rfl (fun z hz=>hval z (hI hz)))) ?_
 exact Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _=>by positivity)
theorem bGb.dS1(h:bGb φ T V s agx)(hb:B.Standard)
  (hp:Asymptotic φ B.S B.T a w S)(hm:x∈S)(hx:x≠0)
  (hi:I⊆T):(∑z∈I,(V z).val x)≤charge s agx a w:=by
 rw[hb.first,hb.second] at hp
 obtain⟨y,c,hy,hp⟩:=hp
 refine aOR (c:=∑z∈I,(V z).val y) (d:=charge s agx c c) ?_
 intro n
 have hn:=mul_ne_zero hy (pow_ne_zero n hx)
 have hu:=h (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hi
 rw[aCZ,charge_mul] at hu
 have hv':(∑z∈I,((V z).val y+n*(V z).val x))≤ ∑z∈I,(V z).val (y*x^n):=
  Finset.sum_le_sum fun z hz=>((aMy.self _ _).mul ((aMy.self (V z) x).pow n)) hn
 rw[sum_add_distrib,←mul_sum] at hv'
 linarith only[hu,hv']
theorem bGb.dSq(h:bGb φ T V s agx)(hb:B.Standard)
  (hp:Asymptotic φ B.S B.T a w S)(hm:x∈S)(hx:x≠0)
  (hi:I⊆T):(∑z∈I,max 0 ((V z).val x))≤charge s agx a w:=by
 have ht:=h.dS1 hb hp hm hx ((filter_subset (fun z=>0≤(V z).val x) I).trans hi)
 rw[sum_filter] at ht
 simpa only[max_def] using ht
end aaa.bGg
end
end
/- StemField19 -/
section
/-! A derivation on the stationary root field and its two systems of jet coordinates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bGg
open Plane Plane.bcB MvPolynomial abk.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {H R:MvPolynomial Coord E}{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {d:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {r:ℕ}{f:Polynomial Φ} [Fact (Irreducible f)]
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)
local notation "ρ" => algebraMap Φ (AdjoinRoot f)
theorem dSM(hs:ab0 δ f=0):
  ∃Δ:Derivation ℤ (AdjoinRoot f) (AdjoinRoot f),
   (∀x,Δ (ρ x)=ρ (δ x))∧Δ (AdjoinRoot.root f)=0:=by
 have hi:Fractions (AdjoinRoot.mk f):=by
  intro x
  obtain⟨a,rfl⟩:=AdjoinRoot.mk_surjective x
  exact⟨a,1,by simp,by simp⟩
 have ht:Tangent (ab0 δ) (RingHom.ker (AdjoinRoot.mk f)):=by
  intro g hg
  rw[RingHom.mem_ker,AdjoinRoot.mk_eq_zero] at hg ⊢
  obtain⟨q,rfl⟩:=hg
  rw[Derivation.leibniz,hs,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right _ _
 obtain⟨Δ,hΔ⟩:=hi.extend ht
 refine⟨Δ,fun x=> ?_,?_⟩
 · rw[AdjoinRoot.algebraMap_eq,←AdjoinRoot.mk_C,hΔ,ab1,AdjoinRoot.mk_C]
 have hz:ab0 δ Polynomial.X=0:=by
  ext i
  rw[ab2,Polynomial.coeff_X,Polynomial.coeff_zero]
  split<;>simp
 rw[←AdjoinRoot.mk_X,hΔ,hz,map_zero]
theorem dSN(hd:aaf.aeO φ H d δ)(hn:φ (pderiv 3 H)≠0)
  (hs:ab0 δ f=0):
  ∃Δ:Derivation ℤ (AdjoinRoot f) (AdjoinRoot f),
   (∀c,Δ (ρ (φ (C c)))=ρ (φ (C (d c)))) ∧
   (∀i:Coord, ∀h:i<3,Δ (ρ (φ (Y i)))=ρ (φ (Y ⟨i.val+1,by omega⟩))) ∧
   Δ (AdjoinRoot.root f)=0:=by
 obtain⟨D,h,hkill⟩:=ae9 hd hn
 have hs':ab0 D f=0:=by
  ext j
  rw[ab2,Polynomial.coeff_zero]
  apply hkill
  rw[←ab2,hs,Polynomial.coeff_zero]
 obtain⟨Δ,he,hz⟩:=dSM hs'
 refine⟨Δ,fun c=> ?_,fun i hi=> ?_,hz⟩
 · rw[he,algHom_C,algHom_C,h.start]
 rw[he]
 exact congrArg ρ (h.next i hi)
def dSF(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]:
  Four E →+* AdjoinRoot f:=(bcV φ f).comp (bdA E).toRingEquiv.toRingHom
theorem dSH(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)](c:E):
  dSF φ f (C c)=algebraMap Φ (AdjoinRoot f) (φ (C c)):=by
 change bcV φ f (bdA E (C c))=_
 have hc:bdA E (C c)=Polynomial.C (C c):=(bdA E).commutes c
 rw[hc,bdE,Polynomial.map_C,Polynomial.eval_C,bcS,RingHom.comp_apply,bcE]
 simp only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,algHom_C]
theorem dSG(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)](i:Coord)
  (hi:i≠3):dSF φ f (Y i)=algebraMap Φ (AdjoinRoot f) (φ (Y i)):=by
 let j:Fin 3:=⟨i.val,by omega⟩
 have hi':i=j.castSucc:=rfl
 change bcV φ f (bdA E (Y i))=_
 rw[hi',bdu,bdE,Polynomial.map_C,Polynomial.eval_C,bcS,
  RingHom.comp_apply,bcE]
 simp only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
 rfl
theorem dSK(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]:
  dSF φ f (Y 3)=AdjoinRoot.root f:=by
 change bcV φ f (bdA E (Y 3))=_
 rw[bdB,bdE,Polynomial.map_X,Polynomial.eval_X]
theorem dSI(hP:de0 φ f (bdA E R) r)(Q:Four E):
  dSF φ f Q=0↔Q∈Ideal.span {R}:=by
 change bcV φ f (bdA E Q)=_↔_
 rw[hP.afN,Ideal.mem_span_singleton]
 constructor
 · rintro ⟨S,hS⟩
   exact⟨(bdA E).symm S,(bdA E).injective (by rw[map_mul,AlgEquiv.apply_symm_apply,hS])⟩
 exact fun h=>map_dvd (bdA E) h
theorem dSJ(hP:de0 φ f (bdA E R) r):Prime R:=
 (MulEquiv.prime_iff (bdA E)).mp hP.prime
end aaa.bGg
end
end
/- StemConcord19 -/
section
/-! Comparing motions in two charts extends the coincidence test from
FourthCompare and ClusterTangent19 to maps with a common base and observable. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bGg
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L]{d:Derivation ℤ E E}{δ:Derivation ℤ L L}
 {φ ψ:MvPolynomial Coord E →+* L}{M N:aeH E Coord}
 {f:Family}{n y:ℕ}
theorem dSE(h:Orbit φ M d δ)(g:Orbit ψ N d δ)
  (hv:φ (MvPolynomial.X M.value)=ψ (MvPolynomial.X N.value))
  (hc:∀i,i+1<n→(i+1:E)≠0):
  anG φ M.D (M.flow d) n=anG ψ N.D (N.flow d) n:=by
 ext i
 by_cases hi:i<n
 · have hm:=atE.auO.mp (h.horizontal hc)
   have hn:=atE.auO.mp (g.horizontal hc)
   induction i with
   | zero=>
    rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
    rw[anI _ _ _ hi,anI _ _ _ hi,aeH.flow,aeH.flow,hv]
   | succ i ih=>
    have hh:(i+1:L)≠0:=by
     simpa using (map_ne_zero_iff (φ.comp MvPolynomial.C) (RingHom.injective _)).mpr (hc i hi)
    apply mul_left_cancel₀ hh
    rw[←hm i (by omega),←hn i (by omega),ih (by omega)]
 simp only[anG,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
open Polynomial in
theorem dSQ(h:Orbit φ M d δ)(g:Orbit ψ N d δ)
  (hv:φ (MvPolynomial.X M.value)=ψ (MvPolynomial.X N.value))
  (he:∀c,φ (MvPolynomial.C c)=ψ (MvPolynomial.C c))
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.bom)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hn:2*y≤n):
  φ (M.bpv d b ι u n y)=0↔ψ (N.bpv d b ι u n y)=0:=by
 have hh (π:MvPolynomial Coord E →+* L) (A:aeH E Coord) (hz:Orbit π A d δ):
   ajW π A.D (b.anr ι u A.D (A.flow d) n) (b.ans ι u A.D (A.flow d) n)
    ((translate ι u b.P).map (af4 π) -
     (translate ι u b.Q).map (af4 π)*anG π A.D (A.flow d) n)
    ((translate ι u b.R).map (af4 π) -
     (translate ι u b.S).map (af4 π)*anG π A.D (A.flow d) n) n:=
  ⟨hz.denom,amz (fun _=>rfl) (anH hz.denom (A.flow d)) _ _,
   amz (fun _=>rfl) (anH hz.denom (A.flow d)) _ _⟩
 have ht:y+b.d+(y-b.d)≤n:=by omega
 have hb:af4 φ=af4 ψ:=RingHom.ext he
 unfold aeH.bpv
 rw[(hh φ M h).alG ht,(hh ψ N g).alG ht,dSE h g hv hc,hb]
theorem original(hd:∀c,δ (φ (C c))=φ (C (d c)))
  (hstep:∀i:Coord, ∀h:i<3,δ (φ (MvPolynomial.X i))=φ (MvPolynomial.X ⟨i.val+1,by omega⟩))
  {H:MvPolynomial Coord E}(hv:φ H=0)(hn:φ (pderiv 3 H)≠0):
  Orbit φ (agF d H) d δ:=by
 refine aws hd ?_ hv hn (avK ..) ?_ (agH ..)
 · intro i hi
   rw[awI d H i hi,map_mul,hstep i hi]
 change φ (pderiv 3 H*pderiv 3 H)≠0
 rw[map_mul]
 exact mul_ne_zero hn hn
theorem dSL(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hstep:∀i:Coord, ∀h:i<2,δ (ψ (MvPolynomial.X i))=ψ (MvPolynomial.X ⟨i.val+1,by omega⟩))
  (hlast:δ (ψ (MvPolynomial.X 3))=0)
  {R:MvPolynomial Coord E}(hv:ψ R=0)(hn:ψ (pderiv 2 R)≠0)
  (hl:pderiv 2 (pderiv 2 R)=0):Orbit ψ (agt R d) d δ:=by
 refine dRL hd ?_ hv hn (aCl ..) hn (normal hl)
 intro i hi
 change ψ (Implicit.W d (after 2) R 2 i)=ψ (pderiv 2 R)*_
 rw[Implicit.W,if_neg hi,sub_zero,map_mul,after]
 by_cases hh:i<2
 · rw[dif_pos hh,hstep i hh]
 rw[dif_neg hh,map_zero,show i=3 by omega,hlast]
theorem connect{R:MvPolynomial Coord E}(h:Orbit ψ (agt R d) d δ)
  (hd:∀c,ψ (C c)=φ (C c))
  (ha:∀i:Coord,i≠3→ψ (MvPolynomial.X i)=φ (MvPolynomial.X i))
  (hx:δ (φ (MvPolynomial.X 2))=φ (MvPolynomial.X 3)):
  Connection (pderiv 2 R) (num d R) φ ψ:=by
 refine⟨hd,ha,?_⟩
 have hv:=h.coeff (MvPolynomial.X 2)
 rw[aeH.differential,acE,ha 2 Dp,hx] at hv
 change ψ (Implicit.W d (after 2) R 2 2)=ψ (pderiv 2 R)*_ at hv
 rw[Implicit.W,if_pos rfl,after,dif_neg Dp,mul_zero,zero_sub,mul_comm (ψ (pderiv 2 R))] at hv
 exact hv
end aaa.bGg
end
end
/- StemCover19 -/
section
/-! The graph ambient check is inherited from the original hypersurface. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bGg
open Plane Plane.bcB MvPolynomial abk.Geometry abk.Protocol Finset
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {H R:MvPolynomial Coord E}{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {d:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {q n y:ℕ}{f:Polynomial Φ} [Fact (Irreducible f)]
 {g:Family}{b:g.bom}{ι:K →+* E}{u:E}
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)
local notation "ρ" => algebraMap Φ (AdjoinRoot f)
theorem cover(hd:aaf.aeO φ H d δ)(hn:φ (pderiv 3 H)≠0)
  (hφ:RingHom.ker φ.toRingHom=Ideal.span {H})(hs:ab0 δ f=0)
  (hP:de0 φ f (bdA E R) q)(h₂:pderiv 2 R≠0)(hl:pderiv 2 (pderiv 2 R)=0)
  (hc:∀i,i+1<n→(i+1:E)≠0)(hy:b.d≤y)(ht:2*y≤n)
  (hf:(agF d H).bpv d b ι u n y∉Ideal.span {H}):
  dSF φ f (pderiv 2 R)≠0 ∧
  Connection (pderiv 2 R) (num d R) ((ρ).comp φ.toRingHom) (dSF φ f) ∧
  (agt R d).bpv d b ι u n y∉Ideal.span {R}:=by
 obtain⟨Δ,hc₀,hx,hz⟩:=dSN hd hn hs
 have hH:φ.toRingHom H=0:=RingHom.mem_ker.mp (hφ.symm ▸ Ideal.mem_span_singleton_self H)
 have ho:Orbit ((ρ).comp φ.toRingHom) (agF d H) d Δ:=by
  refine original hc₀ hx ?_ ?_
  · rw[RingHom.comp_apply,hH,map_zero]
  exact(map_ne_zero_iff ρ (ρ).injective).mpr hn
 have ha:dSF φ f (pderiv 2 R)≠0:=mt (dSI hP _).mp (afh h₂)
 have hR:dSF φ f R=0:=(dSI hP _).mpr (Ideal.mem_span_singleton_self _)
 have hg:Orbit (dSF φ f) (agt R d) d Δ:=by
  refine dSL ?_ ?_ ?_ hR ha hl
  · intro c
    rw[dSH,dSH,hc₀]
  · intro i hi
    rw[dSG φ f i (by omega),dSG φ f _ (by
     intro h0;have hh0:=congrArg Fin.val h0;change i.val+1=3 at hh0;omega)]
    exact hx i (by omega)
  rw[dSK,hz]
 refine⟨ha,connect hg (dSH φ f) (dSG φ f) (hx 2 Dp),?_⟩
 have htest:=dSQ hg ho (dSG φ f 0 Dp) (dSH φ f) hc b ι u hy ht
 intro he
 have h:=htest.mp ((dSI hP _).mpr he)
 rw[RingHom.comp_apply,map_eq_zero_iff ρ (ρ).injective] at h
 exact hf (hφ ▸ RingHom.mem_ker.mpr h)
variable{T:Finset K}{j₀ j₁:K→ Coord→E}
theorem dSV(h:afR g ι u d j₀ T 3 n)
  (hpre:∀z∈T,∀i:Coord,i≠3→j₁ z i=j₀ z i):afR g ι u d j₁ T 2 n:=by
 refine⟨h.constant,h.unit,h.char,h.ae6,h.inside,?_,?_,?_⟩
 · intro z hz w hw he
   change j₁ z 0=j₁ w 0 at he
   rw[hpre z hz 0 Dp,hpre w hw 0 Dp] at he
   exact h.values hz hw he
 · intro z hz
   rw[hpre z hz 0 Dp,h.init z hz]
 intro z hz i hi
 rw[hpre z hz i (by omega),hpre z hz _ (by intro h0;have hh0:=congrArg Fin.val h0;change i.val+1=3 at hh0;omega)]
 exact h.aeW _ hz i (by omega)
theorem site(h:afR g ι u d j₀ T 3 n)
  (hpre:∀z∈T,∀i:Coord,i≠3→j₁ z i=j₀ z i)
  (hc:∀z∈T,d (j₁ z 3)=0)
  (hv:∀z∈T,eval (j₁ z) R=0)
  (ha:∀z∈T,eval (j₁ z) (pderiv 2 R)≠0)
  (hl:pderiv 2 (pderiv 2 R)=0)(z:K)(hz:z∈T):
  Connection (pderiv 2 R) (num d R) (eval (j₀ z)) (eval (j₁ z)):=by
 have hg:Orbit (eval (j₁ z)) (agt R d) d d:=by
  refine dSL ?_ ?_ ?_ (hv z hz) (ha z hz) hl
  · intro c;rw[eval_C,eval_C]
  · intro i hi
    rw[eval_X,eval_X]
    exact(dSV h hpre).aeW z hz i hi
  rw[eval_X,hc z hz]
 refine connect hg (fun c=>by rw[eval_C,eval_C]) ?_ ?_
 · intro i hi;rw[eval_X,eval_X,hpre z hz i hi]
 rw[eval_X,eval_X]
 exact h.aeW z hz 2 Dp
end aaa.bGg
end
end
/- StemDegree19 -/
section
/-! From a primitive polynomial over three axes to the weighted equation of the graph. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bGg
open Plane Plane.bcB MvPolynomial abk.Geometry abk.agR Finset
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {H R:Four E}{φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
 {D m q n i y:ℕ}{f:Polynomial Φ} [Fact (Irreducible f)]
local notation "Y" => MvPolynomial.X (R:=E) (σ:=Coord)
theorem scale(hP:de0 φ f P q){c:E}(hc:c≠0)
  (he:bdA E R=Polynomial.C (C c)*P)
  (hb:∀j,(P.coeff j).totalDegree≤D)(hw:∀j,weightedTotalDegree Fin.val (P.coeff j)≤2):
  de0 φ f (bdA E R) q∧(bdA E R).natDegree=P.natDegree ∧
  (∀j,((bdA E R).coeff j).totalDegree≤D) ∧
  (∀j,weightedTotalDegree Fin.val ((bdA E R).coeff j)≤2):=by
 have hu:IsUnit (C (σ:=Fin 3) c):=(isUnit_iff_ne_zero.mpr hc).map C
 have ha:=associated_unit_mul_left P _ (Polynomial.isUnit_C.mpr hu)
 rw[he]
 have hn:=Polynomial.natDegree_C_mul (p:=P) hu.ne_zero
 refine⟨⟨ha.prime_iff.mpr hP.prime,hn.symm ▸ hP.lower,by rw[hn];exact hP.upper,fun Q=> ?_⟩,
  hn,fun j=> ?_,fun j=> ?_⟩
 · rw[hP.afN]
   exact⟨ha.dvd.trans,ha.symm.dvd.trans⟩
 · rw[Polynomial.coeff_C_mul]
   exact acP ((abo.acJ (hb j)).alo c)
 rw[Polynomial.coeff_C_mul]
 exact agS.mpr ((agS.mp (hw j)).alo c)
theorem aKS(Q:Three E):bdA E (Projection.lower E Q)=Polynomial.C Q:=by
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[algHom_C,algebraMap_eq]
  exact(bdA E).commutes c
 | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X p i hp=>rw[map_mul,map_mul,map_mul,hp,Projection.lower,rename_X,bdu]
theorem decompose(R:Four E):
  R= ∑i∈(bdA E R).support,
     Projection.lower E ((bdA E R).coeff i)*(Y 3)^i:=by
 apply(bdA E).injective
 rw[map_sum]
 simp only[map_mul,map_pow,aKS,bdB]
 exact(bdA E R).as_sum_support_C_mul_X_pow
theorem dSC(hb:∀j,((bdA E R).coeff j).totalDegree≤D)
  (hw:∀j,weightedTotalDegree Fin.val ((bdA E R).coeff j)≤2):
  R.totalDegree≤D+(bdA E R).natDegree∧abo wall 2 R:=by
 constructor
 · have hm:abo (fun _=>1) (D+(bdA E R).natDegree) R:=by
    conv_rhs=>rw[decompose R]
    refine abo.sum fun i hi=> ?_
    have hb':=(totalDegree_rename_le (Fin.castSucc) ((bdA E R).coeff i)).trans (hb i)
    have hi':=Polynomial.le_natDegree_of_mem_supp i hi
    exact((abo.acJ hb').mul ((abo.var 3).pow i)).mono (by simpa)
   exact acP hm
 conv_rhs=>rw[decompose R]
 refine abo.sum fun i _=> ?_
 have hh:abo wall 2 (Projection.lower E ((bdA E R).coeff i)):=by
  rw[←agS,Projection.lower,weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)]
  rw[show(wall ∘ Fin.castSucc:Fin 3→ℕ)=Fin.val by funext j;fin_cases j<;>rfl]
  exact hw _
 apply(hh.mul ((abo.var 3).pow i)).mono
 simp only[show wall 3=0 by rfl,mul_zero,add_zero,le_refl]
theorem linear(hw:abo wall 2 R):pderiv 2 (pderiv 2 R)=0:=by
 apply pderiv_eq_zero_of_notMem_vars
 intro h
 obtain⟨x,hx,hx'⟩:=an0 h
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=hw.pd 2 _ hx
 rw[map_add,Finsupp.weight_single,one_smul,show wall 2=2 by rfl] at he
 omega
theorem dR6{K:Type} [Field K][Algebra E K]{t:K}(ht:Transcendental E t)
  (hw:weightedTotalDegree Fin.val (carry t P)≤2):
  ∀i,weightedTotalDegree Fin.val (P.coeff i)≤2:=
 fun i=>(Finset.sup_mono (bcN ht i)).trans hw
end aaa.bGg
end
end
/- StemBuild19 -/
section
/-! The exceptional polynomial is independent of the later choice of sample subset. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bGg
open Plane Plane.bcB MvPolynomial abk.Geometry abk.agR Finset
open abk.Protocol ProximityPrize.Benchmark aeP aae Raw adI aab Gauge aaf
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Four E →ₐ[E] Φ}{P:Polynomial (Three E)}
  {s agx extra steps limit q b u:ℕ}{δ:Derivation ℤ Φ Φ}
  {ρ:K →+* k}{fam:Family}{H:Four E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
def Small(k:Type)[Field k][Algebra (Polynomial k) E]
  (φ:Four E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(s:ℕ):Prop:=
 ∃(f:Polynomial Φ) (_:Fact (Irreducible f)) (F:ahI k) (D q i:ℕ),
  let P:=bdA E (MvPolynomial.map (algebraMap (Polynomial k) E) F)
  de0 φ f P q∧f.Monic∧ab0 δ f=0 ∧
  Transcendental (base φ 2) (f.coeff i) ∧
  (∀j,(P.coeff j).totalDegree≤D) ∧
  (∀j,weightedTotalDegree Fin.val (P.coeff j)≤2) ∧
  D+P.natDegree≤ s+1∧altitude 0 F≤1100000000
variable[CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
 [IsAlgClosed k][Infinite E]
theorem bGn(hc:Small k φ δ s)(g:bGa k fam jets)
  (fit:adI.ajh fam 132167)(hp:principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H g.d δ)
  (hs:2≤s)(hs':s≤96)
  (ticket:bGk (s+1) s 1 agx extra steps limit):
  ∃Q:Four E,φ Q≠0∧Q.totalDegree≤(s+2)^2 ∧
   weightedTotalDegree Fin.val Q≤8*(s+1)+2 ∧
   ∀{T:Finset K} {b u:ℕ},Full fam jets H b u T →
    (∀z∈T,eval (jets z) Q≠0)→(∀z∈T,eval (jets z) (pderiv 3 H)≠0) →
    1<T.card→2379734000000*(2*(u-3)+1)^2*b<T.card→aeU k H →
    ∀V:K→abn Φ,(∀z∈T,Local (V z) φ.toRingHom (jets z))→ bGb φ T V s agx:=by
 obtain⟨f,hi,F,D,q,i,hP,hm,hf,hi',hb,hw,hD,hheight⟩:=hc
 letI:Fact (Irreducible f):=hi
 let R:=toE F
 let P:=bdA E R
 change D+P.natDegree≤s+1 at hD
 have hp':P.natDegree<2130706433:=by omega
 obtain⟨Q,hQ,hQ₀,hQ₁,hget⟩:=hP.dSU (F:=F) rfl hp hn hd hf g.properties.deriv
  hm hi' hp' hb hw
 have hcap:(4*P.natDegree+1)*D≤(s+2)^2:=by
  have h:=Nat.pow_le_pow_left hD 2
  nlinarith [sq_nonneg ((D:ℤ)-(P.natDegree:ℤ))]
 refine⟨Q,hQ,hQ₀.trans hcap,hQ₁.trans ?_,?_⟩
 · change (4*P.natDegree+1)*2≤_
   omega
 intro T b u h ho he hcard hsum hH V hV
 have hj:=g.afc h.inside
 have hx (z:K) (hz:z∈T):
   ∃t:k,let x:=Function.update (jets z) 3 (ν (Polynomial.C t))
       eval x R=0∧eval x (pderiv 3 R)≠0∧eval x (pderiv 2 R)≠0:=by
  refine hget ((fam.g z).map ρ) ?_ (h.afN z hz) (ho z hz)
  have ha:=Polynomial.natDegree_map_le (p:=fam.g z) (f:=ρ)
  have hd':=Nat.mul_le_mul (show D≤97 by omega) (ha.trans (fit z (h.inside hz)))
  omega
 choose! t ht using hx
 let J:=fun z=>Function.update (jets z) 3 (ν (Polynomial.C (t z)))
 have hv (z:K) (hz:z∈T):eval (J z) R=0:=(ht z hz).1
 have ha (z:K) (hz:z∈T):eval (J z) (pderiv 2 R)≠0:=(ht z hz).2.2
 have ht' (z:K) (hz:z∈T):eval (J z) (pderiv 3 R)≠0:=(ht z hz).2.1
 have hpre (z:K) (hz:z∈T) (i:Coord) (hi:i≠3):J z i=jets z i:=
  Function.update_of_ne hi _ _
 have hconst (z:K) (hz:z∈T):g.d (J z 3)=0:=by
  rw[show J z 3=ν (Polynomial.C (t z)) from Function.update_self ..,g.properties.deriv,
   Polynomial.derivative_C,map_zero]
 have hW:Law H 3 b u:=
  ⟨h.degree.le,Finset.sup_le_iff.mp h.index.le,fun i _=>by omega⟩
 have ha₀:=hsum
 rw[←h.degree] at ha₀
 have hbase:=hj.dSP g.properties g.afn hcard ha₀ h.prime hH h.afN he
  (hW.second le_rfl) (by omega)
 have hlin:pderiv 2 (pderiv 2 R)=0:=linear (dSC hb hw).2
 obtain⟨z,hz⟩:=h.nonempty
 have h₂:pderiv 2 R≠0:=fun ha'=>ha z hz (by rw[ha',map_zero])
 have hm₀:=adm hp
 obtain⟨hψ,hconn,hfresh⟩:=cover hd hn hm₀ hf hP h₂ hlin hj.char
  (by have:=g.afn.aay;omega) (by have:=g.afn.aay;omega) hbase
 have hsize:R.totalDegree≤s+1:=(dSC hb hw).1.trans hD
 have hshort:aeU k R:=(aze (E:=E) (aFw.mp hheight)).short
  le_rfl (hsize.trans (by omega))
 have hwt:=(dSC hb hw).2
 have hsurface:=agK (dSV hj hpre) g.properties g.afn (dSJ hP) hshort
  hv ha ht' hconst (dSY (by omega:0<s)) hs' hsize hwt hlin hfresh ticket
 exact dSR hs (dSJ hP) hsize hwt hsurface hv (site hj hpre hconst hv ha hlin) ha
  hm₀ (dSI hP) hψ hconn hV
end aaa.bGg
end
end
end
section
/-! The bundling and interpolation structure follows MarkMove18.MoveProof18. -/
namespace aaa.aap
open bF8
def bF8.Bundle.uHF(b u r i j m n p:ℕ)(row:ai8)(z:Rule)
  (pack:Bundle):Bool:=
 pack.o.dcB row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0 &&
  pack.v.check b u i j m n r pack.o.cap z
namespace cfA
variable{d mult top b u N r i j m n k p:ℕ}{z:Rule}{row:ai8}
def Scope(d mult top b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>a5l d mult top b u N L h x s U r)
structure Info(d mult top b u N p:ℕ) (row:ai8):Prop where
 ok:ai8.anJ b u row
 dcl:ajA b u N p 0
 grant':ajA b u N (p+1) 0
 fields:row.q=top∧row.mult=mult∧row.aaN=(if d=2 then 2 else 1) ∧
   (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
theorem Info.aKV(h:Info d mult top b u N p row)(pack:Bundle)
  (ht:pack.uHF b u r i j m n p row z=true):Scope d mult top b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[Bundle.uHF,Bool.and_eq_true] at ht
 have hv:=cff.cfu ht.2 hf hh hl hr hm hn hd hg
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,Or.inl hv⟩,he⟩
theorem Scope.bHP(h₁:Scope d mult top b u N r i k m n z)
  (h₂:Scope d mult top b u N r (k+1) j m n z):
  Scope d mult top b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem Scope.b4F(h₁:Scope d mult top b u N r i j m k z)
  (h₂:Scope d mult top b u N r i j (k+1) n z):
  Scope d mult top b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
end cfA
end aaa.aap
end
section
/-! Motion bounds for independent multiplicity and width inputs.
    The height reduction is the same as in BoxMotion19. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bGf
variable{b u q j mult top:ℕ}
def cfs{k:Type} [Field k](ρ:K →+* k)(fam:Family)(d mult top b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  cfA.a5l d mult top b u W L h n s (∑i,χ i) r
def Low(d mult top b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs ρ fam d mult top b u W (altitude (131071+h) H) h (∑i,μ i)
variable{d i W L:ℕ}
theorem Low.glue(hl:Low d mult top b u W i L)(hr:Low d mult top b u W (L+1) j):Low d mult top b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem cfv(p:cfA.Scope d mult top b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low d mult top b u W i j:=by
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
/-- Admissibility for all equations whose degree in the last variable is at least r.
    The ambient witnesses are exposed so that a separate geometric argument can use them. -/
def kBr(r b u:ℕ):Prop:=
 ∀{k E Φ:Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
  [CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:ahI k}{T:Finset K}
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{δ:Derivation ℤ Φ Φ},
  let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
  Atom F H→Full fam (ajD E ρ fam) P H.totalDegree (Raw.index H) T →
  (g:bGa k fam (ajD E ρ fam))→principal φ P→Fractions φ.toRingHom →
  aeO φ P g.d δ→H.totalDegree=b→Raw.index H=u→ r≤P.degreeOf 3 →
  Multiplicity φ δ 2∨Plane.bnF.cfr φ δ (width P)
/-- A general continuation for the only branch that the ordinary double row leaves open. -/
def Residual(b u q j:ℕ):Prop:=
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
  ¬ Multiplicity φ δ 2→ ¬ Plane.bnF.cfr φ δ (width P)→False
theorem discharge(hu:u≤17)(cost:cdn.c6V b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131962*b) j)
  (adu:Residual b u q j):bGc b u q:=by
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
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF4.upper ha ht g hH fit hn cost.aTs hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=aap.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=afb hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hw:width P≤Raw.index H:=(ahg _).trans hr.full.index.le
 have hdeg:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 by_cases hg:Multiplicity φ δ₀ 2∨Plane.bnF.cfr φ δ₀ (width P)
 · choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
   obtain⟨r,n,χ,hχ,hmark,hp⟩:=low k E ρ fam F H D.natDegree μ ha fit rfl rfl hm
    τ.floor τ.anE hi hj
   exact cfA.c6Q (d:=2) (mult:=2) τ hr g hφ hf hd hdeg hw (hg.imp_right fun h=>⟨rfl,h⟩)
    hm hχ hmark hp cost.bound hj
 exact adu τ hr g hφ hf hd rfl rfl fit hj (fun h=>hg (.inl h)) (fun h=>hg (.inr h))
theorem bIM(hu:u≤17)(cost:cdn.c6V b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131962*b) j)
  (guard:kBr 0 b u):bGc b u q:=by
 refine discharge hu cost low ?_
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs
 exact(guard hr.toAtom hr.full g hφ hf hd hb hw (Nat.zero_le _)).elim hm hs
theorem linear(hu:u≤17)(cost:cdn.c6V b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131962*b) j)
  (one:Low 1 1 6 b u (1000000000000*q) (131962*b) j)
  (guard:kBr 2 b u):bGc b u q:=by
 refine discharge hu cost low ?_
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs
 by_cases h2:2≤P.degreeOf 3
 · exact(guard hr.toAtom hr.full g hφ hf hd hb hw h2).elim hm hs
 have hsep:φ (pderiv 3 P)≠0:=fun h=>
  afh hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwd:width P≤6:=by
  have hw':width P≤6*P.degreeOf 3:=(Plane.c9M hφ hsep hd).resolve_left hm
  omega
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=one k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl hh
  τ.floor τ.anE hi hj
 have hdeg:P.degreeOf 3≤1:=by omega
 exact cfA.c6Q (d:=1) (mult:=1) τ hr g hφ hf hd hdeg hwd (.inl (Plane.single φ δ))
  hh hχ hmark hp cost.bound hj
end bGf
end aaa.adI
end
end
section
/-! Complete the linear case and keep the nonlinear residue visible. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bGf
variable{b u q j mult top:ℕ}
def dfD(r b u q j:ℕ):Prop:=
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
  ¬ Multiplicity φ δ 2→ ¬ Plane.bnF.cfr φ δ (width P)→ r≤P.degreeOf 3→False
theorem uHz(hu:u≤17)(cost:cdn.c6V b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131962*b) j)
  (one:Low 1 1 6 b u (1000000000000*q) (131962*b) j)
  (adu:dfD 2 b u q j):bGc b u q:=by
 refine discharge hu cost low ?_
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs
 by_cases h2:2≤P.degreeOf 3
 · exact adu τ hr g hφ hf hd hb hw fit hj hm hs h2
 have hsep:φ (pderiv 3 P)≠0:=fun h=>
  afh hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwd:width P≤6:=by
  have hw':width P≤6*P.degreeOf 3:=(Plane.c9M hφ hsep hd).resolve_left hm
  omega
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=one k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl hh
  τ.floor τ.anE hi hj
 have hdeg:P.degreeOf 3≤1:=by omega
 exact cfA.c6Q (d:=1) (mult:=1) τ hr g hφ hf hd hdeg hwd (.inl (Plane.single φ δ))
  hh hχ hmark hp cost.bound hj
end bGf
end aaa.adI
end
end
section
/-! The prices, endpoint coverage and ledger rows are verified with integer arithmetic. -/
namespace aaa.adI.bGf
open aap aap.bF8
structure dFG where
 p:ℕ
 agx:ℕ
 extra:ℕ
 steps:ℕ
 limit:ℕ
def dFG.row(d mult top b u:ℕ)(f:dFG):ai8:=
 ⟨top,if d=2 then 2*(b-1) else b-1,if d=2 then 2*(u-3)+1 else u-3+1,
  mult,if d=2 then 2 else 1,f.agx⟩
def dFG.ok(d mult top b u N:ℕ)(f:dFG):Bool:=
 let h:=f.row d mult top b u
 decide (0<h.t∧h.t<h.s∧b≤42∧2*(u-3)+1≤7*h.t ∧
  0<f.steps∧f.steps<2130706433 ∧
  b*((37212*37212+2*37212)*h.s)≤f.steps*f.limit∧3*f.limit≤49200*h.t ∧
  ((f.extra≤1240∧f.steps*1240≤f.extra*21000000) ∨
   (1240≤f.extra∧f.steps≤21000000+(f.extra-1240)*12128)) ∧
  ((1≤f.extra∧7770000000+118040*(f.extra-1)≤h.agx^2) ∨
   (1240≤f.extra∧89000^2+118040*(f.extra-1240)≤h.agx^2)) ∧
  720*(0+1000000*(f.p+4))+ajM b u≤720*N ∧
  10000000000000000≤0+1000000*(f.p+4) ∧
  2379734000000*(2*(u-3)+1)^2*b≤0+1000000*(f.p+4)∧u≤19 ∧
  720*(0+1000000*(f.p+1+4))+ajM b u≤720*N)
variable{d mult top b u N i j:ℕ}{f:dFG}
theorem dFG.info(h:f.ok d mult top b u N=true):
  cfA.Info d mult top b u N f.p (f.row d mult top b u):=by
 simp only[ok,decide_eq_true_eq] at h
 obtain⟨ht,hs,hb,hu,hp,hq,hτ,hv,hr,hc,h₀,h₁,h₂,h₃,h₄⟩:=h
 have hm:0+1000000*(f.p+4)≤0+1000000*(f.p+1+4):=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_succ _) _)) _
 exact⟨⟨ht,hs,hb,hu,f.extra,f.steps,f.limit,hp,hq,hτ,hv,hr,hc⟩,
  ⟨h₀,h₁,h₂,h₃⟩,⟨h₄,h₁.trans hm,h₂.trans hm,h₃⟩,rfl,rfl,rfl,le_rfl,le_rfl⟩
abbrev dFH:=List (ℕ×Bundle)
def dSf(b u:ℕ):Rule:=⟨1,0,0,262144*(b+u),0,0⟩
def dFG.dLS(d mult top b u j:ℕ)(f:dFG):ℕ→dFH→Bool
 | _,[]=>false
 | i,t :: adu=>
  t.2.uHF b u 0 i t.1 0 0 f.p (f.row d mult top b u) (dSf b u) &&
   if adu.isEmpty then decide (t.1=j) else f.dLS d mult top b u j (t.1+1) adu
theorem dFG.cover{xs:dFH}(h:f.ok d mult top b u N=true)
  (hx:f.dLS d mult top b u j i xs=true):
  cfA.Scope d mult top b u N 0 i j 0 0 (dSf b u):=by
 induction xs generalizing i with
 | nil=>simp[dLS] at hx
 | cons t adu ih=>
  rw[dLS,Bool.and_eq_true] at hx
  have ht:=(dFG.info h).aKV t.2 hx.1
  split at hx
  · have he:t.1=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ht.bHP (ih hx.2)
theorem dFG.low(f:dFG)(xs:dFH)(h:f.ok d mult top b u N=true)
  (hx:f.dLS d mult top b u j i xs=true):Low d mult top b u N i j:=
 cfv (dFG.cover h hx)
theorem cht{q:ℕ}(high:List Biv.Step)(f₂:dFG)(x₂:dFH)(f₁:dFG)(x₁:dFH)
  (check:u≤17∧j≤1100000000∧bF4.Quote (118040^2) b u 335 145 (1000000000000*q+1) ∧
   bF4.aTI b u (1000000000000*q+1) (j+1) high=true ∧
   f₂.ok 2 2 u b u (1000000000000*q)=true∧f₂.dLS 2 2 u b u j (131962*b) x₂=true ∧
   f₁.ok 1 1 6 b u (1000000000000*q)=true∧f₁.dLS 1 1 6 b u j (131962*b) x₁=true)
  (adu:dfD 2 b u q j):bGc b u q:=by
 obtain⟨hu,hj,ht,hs,h₂,h₂',h₁,h₁'⟩:=check
 exact uHz hu ⟨hj,ht,high,hs⟩ (f₂.low x₂ h₂ h₂') (f₁.low x₁ h₁ h₁') adu
end aaa.adI.bGf
end
section
/-! Unconditional version, using only the trivial multiplicity one. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bGf
variable{b u q j mult top:ℕ}
theorem single(hu:u≤17)(cost:cdn.c6V b u (1000000000000*q) j)
  (low:Low 2 1 u b u (1000000000000*q) (131962*b) j):bGc b u q:=by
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
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF4.upper ha ht g hH fit hn cost.aTs hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=aap.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=afb hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hw:width P≤Raw.index H:=(ahg _).trans hr.full.index.le
 have hdeg:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=low k E ρ fam F H D.natDegree μ ha fit rfl rfl hm
  τ.floor τ.anE hi hj
 exact cfA.c6Q (d:=2) (mult:=1) τ hr g hφ hf hd hdeg hw (.inl (Plane.single φ δ₀))
  hm hχ hmark hp cost.bound hj
theorem uHy(high:List Biv.Step)(f:dFG)(xs:dFH)
  (check:u≤17∧j≤1100000000∧bF4.Quote (118040^2) b u 335 145 (1000000000000*q+1) ∧
   bF4.aTI b u (1000000000000*q+1) (j+1) high=true ∧
   f.ok 2 1 u b u (1000000000000*q)=true∧f.dLS 2 1 u b u j (131962*b) xs=true):
  bGc b u q:=by
 obtain⟨hu,hj,ht,hs,hf,hx⟩:=check
 exact single hu ⟨hj,ht,high,hs⟩ (f.low xs hf hx)
end bGf
end aaa.adI
end
end
section
/-! For smaller total degrees increase the horizontal speed to preserve strict spacing. -/
namespace aaa.adI.bGf
open aap aap.bF8
def dFG.dFX(d mult top b u:ℕ)(f:dFG):ai8:=
 let t:=if d=2 then 2*(u-3)+1 else u-3+1
 ⟨top,max (if d=2 then 2*(b-1) else b-1) (t+1),t,
  mult,if d=2 then 2 else 1,f.agx⟩
def dFG.dFW(d mult top b u N:ℕ)(f:dFG):Bool:=
 let h:=f.dFX d mult top b u
 decide (0<h.t∧h.t<h.s∧b≤42∧2*(u-3)+1≤7*h.t ∧
  0<f.steps∧f.steps<2130706433 ∧
  b*((37212*37212+2*37212)*h.s)≤f.steps*f.limit∧3*f.limit≤49200*h.t ∧
  ((f.extra≤1240∧f.steps*1240≤f.extra*21000000) ∨
   (1240≤f.extra∧f.steps≤21000000+(f.extra-1240)*12128)) ∧
  ((1≤f.extra∧7770000000+118040*(f.extra-1)≤h.agx^2) ∨
   (1240≤f.extra∧89000^2+118040*(f.extra-1240)≤h.agx^2)) ∧
  720*(0+1000000*(f.p+4))+ajM b u≤720*N ∧
  10000000000000000≤0+1000000*(f.p+4) ∧
  2379734000000*(2*(u-3)+1)^2*b≤0+1000000*(f.p+4)∧u≤19 ∧
  720*(0+1000000*(f.p+1+4))+ajM b u≤720*N)
variable{d mult top b u N i j:ℕ}{f:dFG}
theorem dFG.dFV(h:f.dFW d mult top b u N=true):
  cfA.Info d mult top b u N f.p (f.dFX d mult top b u):=by
 simp only[dFW,decide_eq_true_eq] at h
 obtain⟨ht,hs,hb,hu,hp,hq,hτ,hv,hr,hc,h₀,h₁,h₂,h₃,h₄⟩:=h
 have hm:0+1000000*(f.p+4)≤0+1000000*(f.p+1+4):=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_succ _) _)) _
 exact⟨⟨ht,hs,hb,hu,f.extra,f.steps,f.limit,hp,hq,hτ,hv,hr,hc⟩,
  ⟨h₀,h₁,h₂,h₃⟩,⟨h₄,h₁.trans hm,h₂.trans hm,h₃⟩,rfl,rfl,rfl,le_max_left _ _,le_rfl⟩
def dFG.uHH(d mult top b u j:ℕ)(f:dFG):ℕ→dFH→Bool
 | _,[]=>false
 | i,t :: adu=>
  t.2.uHF b u 0 i t.1 0 0 f.p (f.dFX d mult top b u) (dSf b u) &&
   if adu.isEmpty then decide (t.1=j) else f.uHH d mult top b u j (t.1+1) adu
theorem dFG.uHI{xs:dFH}(h:f.dFW d mult top b u N=true)
  (hx:f.uHH d mult top b u j i xs=true):
  cfA.Scope d mult top b u N 0 i j 0 0 (dSf b u):=by
 induction xs generalizing i with
 | nil=>simp[uHH] at hx
 | cons t adu ih=>
  rw[uHH,Bool.and_eq_true] at hx
  have ht:=(dFG.dFV h).aKV t.2 hx.1
  split at hx
  · have he:t.1=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ht.bHP (ih hx.2)
theorem dFG.uHJ(f:dFG)(xs:dFH)(h:f.dFW d mult top b u N=true)
  (hx:f.uHH d mult top b u j i xs=true):Low d mult top b u N i j:=
 cfv (dFG.uHI h hx)
theorem uHG{q:ℕ}(high:List Biv.Step)(f₂:dFG)(x₂:dFH)(f₁:dFG)(x₁:dFH)
  (check:u≤17∧j≤1100000000∧bF4.Quote (118040^2) b u 335 145 (1000000000000*q+1) ∧
   bF4.aTI b u (1000000000000*q+1) (j+1) high=true ∧
   f₂.dFW 2 2 u b u (1000000000000*q)=true∧f₂.uHH 2 2 u b u j (131962*b) x₂=true ∧
   f₁.dFW 1 1 6 b u (1000000000000*q)=true∧f₁.uHH 1 1 6 b u j (131962*b) x₁=true)
  (adu:dfD 2 b u q j):bGc b u q:=by
 obtain⟨hu,hj,ht,hs,h₂,h₂',h₁,h₁'⟩:=check
 exact uHz hu ⟨hj,ht,high,hs⟩ (f₂.uHJ x₂ h₂ h₂') (f₁.uHJ x₁ h₁ h₁') adu
end aaa.adI.bGf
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
namespace bCH
open bGf
variable{dep:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
def aj0(dep b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>dfE dep b u N L h x s U r)
def check(dep b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 dFY.test dep pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.check b u i j m n r pack.o.cap z
theorem buy(h:cfA.Info 2 1 u b u N p row)(pack:Bundle)
  (ht:check dep b u r i j m n p row z pack=true):aj0 dep b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[check,Bool.and_eq_true] at ht
 have hv:=cff.cfu ht.2 hf hh hl hr hm hn hd hg
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.1,he.2.2⟩
theorem aj0.bHP(h₁:aj0 dep b u N r i k m n z)(h₂:aj0 dep b u N r (k+1) j m n z):
  aj0 dep b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem aj0.b4F(h₁:aj0 dep b u N r i j m k z)(h₂:aj0 dep b u N r i j (k+1) n z):
  aj0 dep b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
def cfs(dep:ℕ){k:Type} [Field k](ρ:K →+* k)(fam:Family)(b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧bF7 ρ fam χ n ∧
  dfE dep b u W L h n s (∑i,χ i) r
def Low(dep b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:ahI k)(h:ℕ)(μ:I→ℕ),
  Atom F H→ajh fam 132167→H.totalDegree=b→Raw.index H=u →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  891≤h→h≤1096→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  cfs dep ρ fam b u W (altitude (131071+h) H) h (∑i,μ i)
theorem Low.glue(hl:Low dep b u W i L)(hr:Low dep b u W (L+1) j):Low dep b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem cfv(p:aj0 dep b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low dep b u W i j:=by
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
def cfp(dep b u q j:ℕ):Prop:=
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
  ¬ Multiplicity φ δ 2→ ¬ Plane.bnF.cfr φ δ (width P)→3≤P.degreeOf 3→ bFZ.bF0 φ δ dep→False
theorem bIM(hu₁:u≤17)(hb₁:b≤42)
  (cost:j≤1100000000)
  (hcert:Low dep b u (1000000000000*q) (131962*b) j):cfp dep b u q j:=by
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
 exact jXS τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
  hh hχ hmark hp cost hj
theorem cfp.discharge(x:cfp dep b u q j)
  (h:(u/3+u/3)*(dep-1)<b):dfD 3 b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj hm hs hdeg
 refine x τ hr g hφ hf hd hb hu fit hj hm hs hdeg ?_
 have hn:φ (pderiv 3 P)≠0:=fun hv=>
  afh hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp hv))
 have hdg:P.degreeOf 3≤u/3:=by
  refine degreeOf_le_iff.mpr fun a ha=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord a≤Raw.index H:=hc a ha
  rw[adI.ad8] at h₀
  omega
 intro f _ i τ₀ F₀ h₀ h₁ h₂ h₃ h₄ h₅
 refine bFZ.bGm (d:=dep) hφ hf hn hd (by omega:0<P.degreeOf 3) ?_ h₀ h₁ h₂ h₃ h₄ h₅
 change (P.degreeOf 3+P.degreeOf 3)*(dep-1)<P.totalDegree
 have he:P.totalDegree=b:=hr.full.degree.trans hb
 rw[he]
 exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add hdg hdg)) h
variable{f:dFG}
def dLS(dep b u j:ℕ)(f:dFG):ℕ→dFH→Bool
 | _,[]=>false
 | i,t :: adu=>
  check dep b u 0 i t.1 0 0 f.p (f.dFX 2 1 u b u) (dSf b u) t.2 &&
   if adu.isEmpty then decide (t.1=j) else dLS dep b u j f (t.1+1) adu
theorem cover{xs:dFH}(h:f.dFW 2 1 u b u N=true)
  (hx:dLS dep b u j f i xs=true):
  aj0 dep b u N 0 i j 0 0 (dSf b u):=by
 induction xs generalizing i with
 | nil=>simp[dLS] at hx
 | cons t adu ih=>
  rw[dLS,Bool.and_eq_true] at hx
  have ht:=buy (dFG.dFV h) t.2 hx.1
  split at hx
  · have he:t.1=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ht.bHP (ih hx.2)
theorem low(f:dFG)(xs:dFH)(h:f.dFW 2 1 u b u N=true)
  (hx:dLS dep b u j f i xs=true):Low dep b u N i j:=
 cfv (cover h hx)
end bCH
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.bF4
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae ProximityPrize.Benchmark abk.Protocol
open scoped Classical Pointwise
open aaa.Biv
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable{a b u w m n d p q h j r L i c f s δ:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
def naV(b u a w n:ℕ):=
 118040^2*aaq.mv b u (naU b u) a w<720*n
instance {b u a w n:ℕ}:Decidable (naV b u a w n):=by
 unfold naV
 infer_instance
theorem naV.sound{b u a w n:ℕ}(h:naV b u a w n):
  ((118040:ℚ)^2/720)*aC6 b u (naU b u) a w<n:=by
 have he:(aaq.mv b u (naU b u) a w:ℚ)=aC6 b u (naU b u) a w:=by
  have hs:21*ajQ u≤naU b u:=le_max_left ..
  have he:220*u*w*ajQ u≤20*ajQ u*(6*u*a+6*w*b)+12*u*w*naU b u:=by
   have hx:=Nat.mul_le_mul_left (u*w) hs
   have hz:=Nat.zero_le (20*ajQ u*(6*u*a+6*w*b))
   nlinarith only[hx,hz,Nat.zero_le (u*w*ajQ u)]
  unfold aaq.mv aC6
  dsimp only
  rw[Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
 unfold naV at h
 have h':(118040:ℚ)^2*(aaq.mv b u (naU b u) a w:ℚ)<720*n:=by
  exact_mod_cast h
 rw[he] at h'
 linarith only[h']
/-- At the left endpoint i, limitAt retains the depth discount
in the characteristic bound for the short solid auxiliary. -/
def naS(b u n a w m e i:ℕ):=
 let a':=a+(b-1)
 let w':=w+(u-3)
 naV b u a' w' n ∨
  (a'≤7652∧ajr 132167 i m e+(b+u)*178276+(a'+w')*102332<2130706433 ∧
   hHP b u a' w' n)
instance {b u n a w m e i:ℕ}:Decidable (naS b u n a w m e i):=by
 unfold naS
 infer_instance
structure bF9 where
 a:ℕ
 w:ℕ
 m:ℕ
 e:ℕ
 high:ℕ
 base:ℕ
 slope:ℕ
 upper:Bool
namespace bF9
variable{x:bF9}{z:cfI}
def bar(x:bF9)(b d:ℕ):cfI:=
 if x.upper then ⟨132167,262144*(129977*d),262144,0⟩ else ⟨1,0,1,129977*b⟩
def gh2(x:bF9)(b u:ℕ)(z:cfI)(L:ℕ):Bool:=
 let n:=ajr 132167 L x.m x.e
 decide (x.w≤x.a∧x.w-u≤x.a-b∧132167*(x.w-u)≤n-L ∧
  z.c*(262144*x.base+aSB (x.a-b) (x.w-u) 132167 (n-L)+132167*aFQ x.a x.w)
   +x.slope*(z.f*L+z.g)<z.c*(n*aiJ x.a x.w)+x.slope*z.h)
def as3(x:bF9)(b u n i:ℕ)(z:cfI):Bool:=
 decide (0<z.c∧b≤x.a∧u≤x.w∧x.w≤x.a∧x.w-u≤x.a-b ∧
  x.e*(x.high+178276-132167)+x.high≤x.m*178276∧naS b u n x.a x.w x.m x.e i) &&
 Biv.hot (x.a-b) (x.w-u) x.m &&
 aaq.check (fun v=>decide (aFL x.a x.w (x.m-x.e*v) ≤
  x.base+x.slope*v+aFL (x.a-b) (x.w-u) (x.m-(x.e+1)*v))) (b+u+1) &&
 x.gh2 b u z i && x.gh2 b u z x.high
private theorem aDU{p q a b c:ℕ}(h:aTx p q a b c)(d:ℕ):
  aTx p q (d*a) (d*b) (d*c):=by
 unfold aTx at *
 rw[mul_left_comm]
 exact(Nat.mul_le_mul_left d h).trans_eq (by ring)
private theorem naT(he:x.gh2 b u z L):
  let n:=ajr 132167 L x.m x.e
  z.c*(262144*x.base+aFJ (x.a-b) (x.w-u) (x.w-u) 132167 (n-L)+132167*aFP x.a x.w)
   +x.slope*(z.f*L+z.g)<z.c*(n*aHc x.a x.w)+x.slope*z.h:=by
 simp only[gh2,decide_eq_true_eq] at he
 obtain⟨ha,ht,hw,he⟩:=he
 dsimp only
 rw[aSC (by decide) ht hw,aFR ha,aGo ha]
 exact he
theorem amB{S:ℕ}
  (ht:x.as3 b u n i z)(hi:i≤L)(hj:L≤x.high)(hz:z.cfM L S):
  let r:=ajr 132167 L x.m x.e
  262144*x.base+x.slope*S +
   aFJ (x.a-b) (x.w-u) (x.w-u) 132167 (r-L)<aFJ x.a x.w x.w 132167 r:=by
 simp only[as3,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨⟨hc,_,_,_,_,he,_⟩,_⟩,_⟩,hl⟩,hr⟩:=ht
 have hh:allowed 132167 x.high x.m x.e:=⟨by decide,he⟩
 obtain⟨p,q,hp,hg⟩:=weights hi hj
 have ha:=hh.mono (hi.trans hj)
 have hb:=hh.mono hj
 have hx:=hg.aEO (aTy.fixed p q 132167) ha hb hh
 have hs:=hx.sub hg ha.limit hb.limit hh.limit
 have hcols:=hs.aFJ (x.a-b) (x.w-u) 132167
 have left:=aDU (((aTy.fixed p q (262144*x.base)).below.add hcols).add
   (aTy.fixed p q (132167*aFP x.a x.w)).below) z.c
 have affine:=((hg.scale z.f).add (aTy.fixed p q z.g)).scale x.slope
 have right:=((hx.right (aHc x.a x.w)).scale z.c).add (aTy.fixed p q (x.slope*z.h))
 have mid:=(left.add affine.below).strict right hp (naT hl) (naT hr)
 let r:=ajr 132167 L x.m x.e
 have tax:=Nat.mul_le_mul_left x.slope hz
 have bound:=Nat.mul_le_mul_left z.c (aGm x.a x.w 132167 r)
 apply(Nat.mul_lt_mul_left hc).mp
 unfold r at bound
 nlinarith only[tax,bound,mid]
theorem pick{μ:ι→ℕ}
  (ht:x.as3 H.totalDegree (Raw.index H) n i z)
  (hi:i≤altitude 132167 H)(hj:altitude 132167 H≤x.high)
  (hz:z.cfM (altitude 132167 H) (∑i,μ i))
  (hc:Fintype.card ι=262144)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:∀i,μ i≤H.totalDegree+Raw.index H):
  ∃F∈awu k x.a x.w x.w 132167 (ajr 132167 (altitude 132167 H) x.m x.e),
   ¬H∣F∧aKr pin msg (fun i=>x.m-x.e*μ i) H F:=by
 apply c8e (δ:=fun i=>x.base+x.slope*μ i) (r₀:=fun i=>x.m-x.e*μ i)
 · simp only[as3,Bool.and_eq_true,decide_eq_true_eq] at ht
   obtain⟨⟨⟨⟨⟨_,hb,hu',hw,hw',_,_⟩,hhot⟩,hfee⟩,_⟩,_⟩:=ht
   obtain⟨t,hmt,ht⟩:=Biv.aTE hw' hhot
   intro y
   have hf:=of_decide_eq_true (aaq.checked hfee (Nat.lt_succ_of_le (hu y)))
   have hh:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
    hb hu' (hm y) ht (show x.m-x.e*μ y-μ y≤t by omega)
    (awu k x.a x.w x.w 132167 (ajr 132167 (altitude 132167 H) x.m x.e)) aGw
   rw[Nat.succ_mul,←Nat.sub_sub] at hf
   rw[aFM hw,aFM hw'] at hh
   exact Nat.le_of_add_le_add_right (hh.trans hf)
 · simp only[Finset.sum_add_distrib,Finset.sum_const,card_univ,hc,smul_eq_mul,←Finset.mul_sum]
   exact x.amB ht hi hj hz
end bF9
end aaa.adI.bF4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.bF4
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae ProximityPrize.Benchmark abk.Protocol
open scoped Classical Pointwise
open aaa.Biv
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable{a b u w m n d p q h j r L i c f s δ:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem na2{G P:MvPolynomial Coord E}{b u a w:ℕ}
  (h:Full fam jets P b u T)(g:bGa k fam jets)
  (hG:G∈flat.frame E a w)
  (hn:¬ P∣G)(hv:∀z∈T,eval (jets z) G=0):
  (T.card:ℚ)≤((118040:ℚ)^2/720)*aC6 b u (naU b u) a w:=by
 obtain⟨B,hr,hsp,hx,hy⟩:=na5 (b:=b) h.low
 have hb:aae.aB3 B P b u (naU b u/20) (ajQ u) 120:=
  ⟨h.model hr,h.active,h.small,hsp,by decide,by decide,
   by have:40*(b-1)≤naU b u:=le_max_right ..;omega,
   by have:=h.low;unfold ajQ;omega⟩
 have hjet:=g.afc h.inside
 have hout:G∉Ideal.span {P}:=fun he=>hn (Ideal.mem_span_singleton.mp he)
 have aCF:=hb.dWf g.afn (by decide) hjet h.afN h.nonempty
 rw[←aCa hr.toStandard] at hG
 have h':=(h.model hr).aCA aCF hout hG
 rw[filter_true_of_mem hv] at h'
 have heq:=aDN hsp.pos B b u a w (118040^2)
 have hc:aeP.charge B 120 b u a w=aC6 b u (naU b u) a w:=by
  unfold aeP.charge aae.mixed aC6
  rw[hx,hy]
  push_cast
  ring
 rw[hc] at heq
 linarith only[h',heq]
theorem bF9.j4q{aQ9:bF9}{z:cfI}{μ:I→ℕ}
  (hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (ht:altitude 132167 H≤(H.totalDegree+Raw.index H)*178276)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hx:aQ9.as3 H.totalDegree (Raw.index H) n i z)
  (hi:i≤altitude 132167 H)(hj:altitude 132167 H≤aQ9.high)
  (hz:z.cfM (altitude 132167 H) (∑i,μ i)):(T.card:ℚ)<n:=by
 obtain⟨F,hF,hn,he⟩:=aQ9.pick hx hi hj hz IRSProfile.card_index hμ
  (fun y=>aHV hA (hμ y).divides)
 have hp:naS H.totalDegree (Raw.index H) n aQ9.a aQ9.w aQ9.m aQ9.e i:=by
  simp only[as3,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.1.1.1.1.2.2.2.2.2.2
 have hf:F≠0:=fun hzero=>hn (hzero ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(aGA hpos).mp hF
 have hframe:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[aCi,ajn,ajo]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.azZ.mpr ⟨(flat.azZ.mp hframe).1.pd 3,(flat.azZ.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (aQ9.a+(H.totalDegree-1)) (aQ9.w+(Raw.index H-3)):=by
  rw[hmap]
  exact flat.azS (c8d hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hn ((aEQ hA.prime hA.degree_pos).mp h₁)
  exact afh h.derivative (Ideal.mem_span_singleton.mpr h₂)
 have hv:∀z∈T,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>aK2.mpr ?_
  obtain⟨J,hc,hJ⟩:=aTj ρ fam hl
  exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hl))
   hJ hc hμ he (aK2.mp (h.afN z hz)) (mt aK2.mpr h₁) halt
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(na2 h g hG hnot hv).trans_lt hp.sound
 have hlim:ajr 132167 (altitude 132167 H) aQ9.m aQ9.e ≤
   ajr 132167 i aQ9.m aQ9.e:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left aQ9.e
   (Nat.sub_le_sub_right (Nat.add_le_add_right hi _) _)) _
 have hFlt:altitude 132080 F≤ajr 132167 i aQ9.m aQ9.e:=
  (aFx (by decide:132080≤132167) F).trans (halt.le.trans hlim)
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178276:=
  (aFx (by decide:132080≤132167) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤ajr 132167 i aQ9.m aQ9.e+(H.totalDegree+Raw.index H)*178276:=by
  rw[show G=F*pderiv 3 H from rfl,aFy hf hpd]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((aKW 3 hpd 132080).trans hHlt))
 have hs:aeU k (toE G):=by
  refine⟨G,_,_,⟨aFw.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=aCi.mp hG
  rw[ajn,ajo] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(c8f h g hH hG hdegree hs hnot hv).trans_lt hp.sound
namespace bF9
def k0E(b u d n:ℕ):ℕ→ List bF9→Bool
 | i,[]=>decide ((b+u)*178276< i)
 | i,x::xs=>x.as3 b u n i (x.bar b d) && k0E b u d n (x.high+1) xs
theorem bk3{xs:List bF9}(h:k0E b u d n i xs)
  (hi:i≤L)(hl:L≤(b+u)*178276):
  ∃j, ∃x:bF9,x.as3 b u n j (x.bar b d)∧j≤L∧L≤x.high:=by
 induction xs generalizing i with
 | nil=>
  rw[k0E,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[k0E,Bool.and_eq_true] at h
  by_cases hr:L≤x.high
  · exact⟨i,x,h.1,hi,hr⟩
  exact ih h.2 (by omega)
def dLS(b u d q:ℕ)(xs:List bF9):Bool:=
 let n:=1000000000000*q+1
 decide (Quote (118040^2) b u 335 145 n) && k0E b u d n (132167*b) xs
theorem na3(x:bF9){S:ℕ}
  (h₁:S≤L+129977*b)
  (h₂:132167*S+262144*(129977*d)≤262144*L):
  (x.bar b d).cfM L S:=by
 unfold bar
 split
 · change 132167*S+262144*(129977*d)≤262144*L+0
   exact h₂
 change 1*S+0≤1*L+129977*b
 rw[one_mul,Nat.add_zero,one_mul]
 exact h₁
theorem valid{xs:List bF9}(hr:c2Q.dcu u d)
  (hc:dLS b u d q xs):ceZ b u q:=by
 intro K E _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit he hu
 subst b u
 simp only[dLS,Bool.and_eq_true,decide_eq_true_eq] at hc
 by_contra! hh
 apply(not_lt_of_ge (Nat.cast_le.mpr hh:((1000000000000*q+1:ℕ):ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H
 · exact(aTt ha hf g fit ht).trans_lt hc.1.basic
 have hl:=(lt_of_not_ge ht).le
 obtain⟨j,x,hx,hj,hl'⟩:=bk3 hc.2 (aFu _ ha.prime.ne_zero) hl
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 refine x.j4q ha hf g hp fit hl hm hx hj hl' ?_
 obtain⟨h₁,h₂⟩:=c2Q.na7 hr rfl ha.prime.ne_zero (aTl ρ) IRSProfile.card_index hm
 exact na3 x h₁ h₂
/-- A tail can start strictly above the floor of the box. Its tall branch
uses the sharper total degree supplied by the seed at height 1096. -/
def bGD(b u d q i:ℕ)(xs:List bF9):Bool:=
 let n:=1000000000000*q+1
 decide (Quote (118040^2) b u 334 145 n) && k0E b u d n i xs
def na1(b u d q:ℕ)(xs:List bF9):Bool:=
 bGD b u d q (132167*b) xs
theorem na8{xs:List bF9}(hr:c2Q.dcu (Raw.index H) d)
  (ha:Atom R H)
  (hf:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hp:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (hn:1000000000000*q+1≤T.card)
  (hc:bGD H.totalDegree (Raw.index H) d q i xs):
  altitude 132167 H< i:=by
 by_contra! hi
 simp only[bGD,Bool.and_eq_true,decide_eq_true_eq] at hc
 apply(not_lt_of_ge (Nat.cast_le.mpr hn:((1000000000000*q+1:ℕ):ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H
 · exact(na6 le_rfl ha hf g fit ht).trans_lt hc.1.basic
 have hl:=(lt_of_not_ge ht).le
 obtain⟨j,x,hx,hj,hl'⟩:=bk3 hc.2 hi hl
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 refine x.j4q ha hf g hp fit hl hm hx hj hl' ?_
 obtain⟨h₁,h₂⟩:=c2Q.na7 hr rfl ha.prime.ne_zero (aTl ρ) IRSProfile.card_index hm
 exact na3 x h₁ h₂
/-- This needs no higher moment grid. -/
theorem bGA{xs:List bF9}
  (ha:Atom R H)
  (hf:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hp:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (hn:1000000000000*q+1≤T.card)
  (hc:bGD H.totalDegree (Raw.index H) 0 q i xs):
  altitude 132167 H< i:=
 na8 (c2Q.na4 _) ha hf g hp fit hn hc
theorem na9{xs:List bF9}(hr:c2Q.dcu u d)
  (hc:na1 b u d q xs):ceZ b u q:=by
 intro K E _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit he hu
 subst b u
 by_contra! hn
 exact(na8 hr ha hf g hp fit hn hc).not_ge (aFu _ ha.prime.ne_zero)
end bF9
end aaa.adI.bF4
end
end
section
/-! Physical tails use both inequalities for the sum of contact orders at d = 0.
The separate prefix only needs to reach its prescribed altitude. -/
namespace aaa.adI.bF4
structure bFX(b u q j:ℕ):Prop where
 bound:j≤1100000000
 high:∃xs,bF9.bGD b u 0 q (j+1) xs=true
def bGB(b u n bound:ℕ):ℕ→ List bF9→Bool
 | i,[]=>decide (bound< i)
 | i,x::xs=>
  x.as3 b u n i (x.bar b 0) && bGB b u n bound (x.high+1) xs
theorem bGC{b u n bound i L:ℕ}{xs:List bF9}
  (h:bGB b u n bound i xs=true)(hi:i≤L)(hl:L≤bound):
  ∃j, ∃x:bF9,x.as3 b u n j (x.bar b 0)∧j≤L∧L≤x.high:=by
 induction xs generalizing i with
 | nil=>
  rw[bGB,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[bGB,Bool.and_eq_true] at h
  by_cases hr:L≤x.high
  · exact⟨i,x,h.1,hi,hr⟩
  exact ih h.2 (by omega)
end aaa.adI.bF4
end
section
section SingleLift19
/-! Following LiftFive18, lift the sixth-order contact equation after rescaling the linear coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ γ:ℕ}
variable{P₃ P₄ P₅ P₆:ahI k}
-- Treat the residual V as a separate variable so its powers stay unexpanded.
private theorem uaZ(F G H P₃ P₄ P₅ P₆ Q V:ahI k)
  (hv:F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5+P₆*Q^6=V):
  F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3+P₄*(Q-V)^4+P₅*(Q-V)^5+P₆*(Q-V)^6 =
    V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)
     -P₆*(6*Q^5-15*Q^4*V+20*Q^3*V^2-15*Q^2*V^3+6*Q*V^4-V^5)):=by
 linear_combination hv
theorem uaU(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(hZ:Slope g (L+L) P₃)
  (hW:Slope g (L+L+L) P₄)(hX:Slope g (L+L+L+L) P₅)(hY:Slope g (L+L+L+L+L) P₆)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope g (-L) Q∧aLr (n+1) (F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5+P₆*Q^6):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,aLG.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5+P₆*Q^6
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  have hVs:Slope g (-L) V:=by
   refine((((hF.aL6 hG hH hQ).add ?_).add ?_).add ?_).add ?_
   · rw[show P₃*Q^3=P₃*Q*Q*Q by ring]
     exact(((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
   · rw[show P₄*Q^4=P₄*Q*Q*Q*Q by ring]
     exact((((hW.mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
   · rw[show P₅*Q^5=P₅*Q*Q*Q*Q*Q by ring]
     exact(((((hX.mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
   rw[show P₆*Q^6=P₆*Q*Q*Q*Q*Q*Q by ring]
   exact((((((hY.mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
  have hx:aLr 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)
     -P₆*(6*Q^5-15*Q^4*V+20*Q^3*V^2-15*Q^2*V^3+6*Q*V^4-V^5)):=by
   rw[aLG]
   simp[hq,hg,hv]
  rw[uaZ F G H P₃ P₄ P₅ P₆ Q V rfl]
  exact h.mul hx
theorem ua2(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (hZ:Slope g ((γ:ℤ)+γ+δ) P₃)(hW:Slope g ((γ:ℤ)+γ+γ+δ) P₄)
  (hX:Slope g ((γ:ℤ)+γ+γ+γ+δ) P₅)
  (hY:Slope g ((γ:ℤ)+γ+γ+γ+γ+δ) P₆)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope (g+2*δ) (-(γ:ℤ)) Q ∧
   aLr (n+1) (aLJ (A^2) F+aLJ (A^2) G*Q+aLJ (A^2) H*Q^2+aLJ (A^2) P₃*Q^3+aLJ (A^2) P₄*Q^4+
    aLJ (A^2) P₅*Q^5+aLJ (A^2) P₆*Q^6):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ aL2 hG
 let L':ℤ:=γ+δ
 let U:=aMd A 2 2 F
 have hu:constantCoeff U=0:=(aMg ..).trans hf
 have hU:Slope (g+2*δ) (-L') U:=by
  have hx:=aMh ha hF (le_rfl:2≤2) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=aL1 hG (show 1≤2 by decide)
 rw[←hA] at hy
 have hz:=aMi.mpr (aJd.const ha (g+2*δ))
 have hZ':Slope (g+2*δ) (L'+L') (cc A*aLJ (A^2) P₃):=
  (hz.mul (aLM ha hZ 2)).mono (by unfold L';omega)
 have hW':Slope (g+2*δ) (L'+L'+L') (cc A*cc A*aLJ (A^2) P₄):=
  ((hz.mul hz).mul (aLM ha hW 2)).mono (by unfold L';omega)
 have hX':Slope (g+2*δ) (L'+L'+L'+L') (cc A*cc A*cc A*aLJ (A^2) P₅):=
  (((hz.mul hz).mul hz).mul (aLM ha hX 2)).mono (by unfold L';omega)
 have hY':Slope (g+2*δ) (L'+L'+L'+L'+L') (cc A*cc A*cc A*cc A*aLJ (A^2) P₆):=
  ((((hz.mul hz).mul hz).mul hz).mul (aLM ha hY 2)).mono (by unfold L';omega)
 obtain⟨Q,hq,hQ,h⟩:=uaU hu hv hU hV (aLM ha hH 2) hZ' hW' hX' hY' n
 refine⟨cc A*Q,by rw[map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
 rw[aMf A (le_rfl:2≤2) (Or.inr hf),hy]
 convert h.left (cc (A^2)) using 1
 unfold U
 rw[map_pow]
 ring
theorem Slope.ua0(h:Slope g L F):Slope g L (6*F):=by
 rw[show(6:ahI k)*F=5*F+F by ring]
 exact h.mVh.add h
theorem Slope.ua3(h:Slope g L F):Slope g L (30*F):=by
 rw[show(30:ahI k)*F=6*(5*F) by ring]
 exact h.mVh.ua0
theorem Slope.uaV(h:Slope g L F):Slope g L (120*F):=by
 rw[show(120:ahI k)*F=6*(20*F) by ring]
 exact h.mVq.ua0
theorem Slope.ua4(h:Slope g L F):Slope g L (360*F):=by
 rw[show(360:ahI k)*F=6*(60*F) by ring]
 exact h.mVn.ua0
theorem ua6[CharP k 2130706433]{M:Type} [CommRing M](φ:Polynomial k →+* M):IsUnit (720:M):=by
 have hh:(720:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 720).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem ua5(hF:pderiv 3 F=0)
  (v:Coord→ahI k)(Q:ahI k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤6):
  720*aeval (raise v Q) (F*xx 3^i)=720*aeval v (F*xx 3^i)+
   (720*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   360*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
   120*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3+
   30*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))*Q^4+
   6*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))))*Q^5+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))))*Q^6:=by
 have top (n:ℕ):pderiv 3 (F*xx 3^n)=(n:ahI k)*(F*xx 3^(n-1)):=by
  rw[pderiv_mul,hF,pderiv_pow,pderiv_X_self]
  ring
 have down (n:ℕ) (G:ahI k):pderiv 3 ((n:ahI k)*G)=(n:ahI k)*pderiv 3 G:=by
  rw[pderiv_mul,Derivation.map_natCast]
  ring
 simp only[top,down,map_mul,map_natCast]
 simp[raise] at hf
 interval_cases i<;>norm_num[raise,hf]<;>ring
theorem uaX(x:Shape)(P:Polynomial k)(v:Coord→ahI k)(Q:ahI k)
  (hi:x 3≤6):
  720*aeval (raise v Q) (monomial x P)=720*aeval v (monomial x P)+
   (720*aeval v (pderiv 3 (monomial x P)))*Q+
   360*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
   120*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3+
   30*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))*Q^4+
   6*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))))*Q^5+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))))*Q^6:=by
 rw[aGq]
 exact ua5 (aLt x P) v Q (aLu x P v Q) hi
theorem uaY(hh:H.degreeOf 3≤6)(v:Coord→ahI k)(Q:ahI k):
  720*aeval (raise v Q) H=720*aeval v H+
   (720*aeval v (pderiv 3 H))*Q+
   360*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
   120*aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3+
   30*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))*Q^4+
   6*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))*Q^5+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))))*Q^6:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>uaX x _ v Q ?_
 exact(le_degreeOf_of_mem_support 3 hx).trans hh
theorem uaT(hh:H.degreeOf 3≤6)
  {Z₀:Polynomial k}
  (hf:cc B*F=2*aeval (aJH P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (aJH P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 H)))
  (hz:cc B*P₃=cc (W^3)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
  (hw:cc B*P₄=cc (W^4)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))
  (hx:cc B*P₅=cc (W^5)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))))
  (hy:cc B*P₆=cc (W^6)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))))
  (A:Polynomial k)(Q:ahI k):
  720*aeval (aLC P Z₀ A W Q) H =
   cc B*(aLJ A (360*F)+aLJ A (360*G)*Q+aLJ A (360*R)*Q^2+aLJ A (120*P₃)*Q^3+aLJ A (30*P₄)*Q^4+
    aLJ A (6*P₅)*Q^5+aLJ A P₆*Q^6):=by
 have h₁:=congrArg (aLJ A) hf
 have h₂:=congrArg (aLJ A) hg
 have h₃:=congrArg (aLJ A) hr
 have h₄:=congrArg (aLJ A) hz
 have h₅:=congrArg (aLJ A) hw
 have h₆:=congrArg (aLJ A) hx
 have h₇:=congrArg (aLJ A) hy
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
 rw[aLC,uaY hh]
 simp only[aLY,map_mul,map_ofNat]
 linear_combination -360*h₁-360*Q*h₂-360*Q^2*h₃-120*Q^3*h₄-30*Q^4*h₅-6*Q^5*h₆-Q^6*h₇
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem ua1:∃P₆:ahI k,cc (aLv pin J μ)*P₆=
  cc ((akH pin J)^6)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))) ∧
  Slope g ((γ:ℤ)+γ+γ+γ+γ+δ) P₆:=by
 have hp (i:ι):aGg (pin i)^(μ i-6)∣aHn (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))):=by
  have hx:=abG (abG (abG (abG (abG (abG (ctx.adO i).divides)))))
  rw[Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₆,hw,hW,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=aBT hh d
  have h₂:=aBT (F:=pderiv 3 (pderiv 3 H)) (fun he=>hh (by rw[he,map_zero,map_zero])) d
  have h₃:=aBT (F:=H) (fun he=>hh (by rw[he,map_zero,map_zero,map_zero,map_zero])) d
  omega)
 exact⟨P₆,hw,hW.mono (by push_cast;omega)⟩
/-- The linear normalization still costs 2δ for degree six in the last variable. -/
theorem uaW(hh:H.degreeOf 3≤6)(n:ℕ):
  ∃A Q,Lift P Z₀ (akH pin J) H γ g (2*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,_⟩:=ctx.high
 obtain⟨P₃,hz,hZ⟩:=ctx.arP
 obtain⟨P₄,hw,hW⟩:=ctx.aum
 obtain⟨P₅,hx,hX⟩:=ctx.mVg
 obtain⟨P₆,hy,hY⟩:=ctx.ua1
 obtain⟨Q,hq,hQ,h⟩:=ua2 hF.ua4 (by rw[map_mul,hf₀,mul_zero]) hG.ua4 hR.ua4
  hZ.uaV hW.ua3 hX.ua0 hY rfl n
 have h₃:(360:Polynomial k)≠0:=
  (isUnit_of_dvd_unit (show(360:Polynomial k)∣720 from ⟨2,by norm_num⟩)
    (ua6 (RingHom.id (Polynomial k)))).ne_zero
 have hn:constantCoeff (360*G)≠0:=by rw[map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
 refine⟨constantCoeff (360*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (aL2 hG.ua4)
 obtain⟨u,hu⟩:=(ua6 (cc)).exists_left_inv
 have hv:=h.left (cc (aLv pin J μ))
 rw[←uaT hh hf hg hr hz hw hx hy] at hv
 have hx:=hv.left u
 rwa[←mul_assoc,hu,one_mul] at hx
end Hit
end aaa.aeV
end
end SingleLift19
end
section
/-! Extend the trace in SlideTrace19 to degree six. The ordinary branch below
uses the same physical and rank checks as RidgeVault19 and RidgeInvoice19. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
open aab
variable {v₀:Coord→ahI k} {T:ahJ k} {S:ajz k} {z:k}
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {Φ:Type} [Field Φ] [Algebra E Φ] {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ} {y₀:Coord→E} {ζ:Φ}
variable {η:ι→ℕ} {t:ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem ua8 (hz:Z₀≠0) (hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤6)
  (hd:D≠0) (hz':D∣Z₀) (hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant) (hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:(g+2*δ)*j+D.natDegree*i≤r+e*δ):
  project k φ T∈afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[aNu,aMX,aMU]
 obtain⟨A,Q,hl⟩:=ctx.uaW hh j
 refine hl.aM0 hz ctx.regular (φ:=φ.toRingHom) hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.bGx hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left (g+2*δ) hu) _).trans h₁)
end Hit
end aaa.aeV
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
namespace bF8
variable {χ:I→ℕ} {T:Finset K} (τ:bF6 ρ fam D S)
include τ
variable {G:ahI k} {η:I→ℕ} {V:Submodule k (ahJ k)}
variable {ε:ℕ}
theorem uba
  (hh:(ε=1∧H.degreeOf 3≤1)∨(ε=2∧H.degreeOf 3≤6))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hη:bF2.bF5 ρ fam T χ n)
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e)
  (hb:b=ajr (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
  (hV:V≤aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+t*χ i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r))
  (hz:z∈T) (h₀:z∈akt fam jets H) (hr:eval (jets z) (pderiv 3 (toE H))≠0):
  ∃δ:ℕ, ∀i j:ℕ,(47205+ε*δ)*j+D.natDegree*i≤r+e*δ →
  y∈aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1):=by
 obtain⟨hl,hv⟩:=mem_filter.mp h₀
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,hcap,ctx⟩:=neX τ hη hz hl hμ (aK2.mp hv) (mt aK2.mpr hr)
 refine⟨δ,?_⟩
 intro i j h₁
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (aJv (aSW ρ) J) τ.nonzero
 have hm:(∑i∈J,t*χ i)≤t*n:=by
  rw[←mul_sum]
  exact Nat.mul_le_mul_left t hcap
 have he:b+e*(altitude (131071+D.natDegree) H+t*n+
   (178276-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold ajr
  have:=ha.fee
  omega
 apply(show aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r) ≤
  aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.ubb hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
 exact ctx.ua8 hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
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
open dFY
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
theorem ua9 {χ:I→ℕ} {fee:a4v}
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
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤6)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hhz:row.aaN=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=jX4 hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.afN _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.bGu (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact uba τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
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
open dFY
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => aeZ (toE H) jets (akt fam jets H)
theorem ua7
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤6)
  (hdeep:bFZ.bF0 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:dfE dep H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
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
 exact ua9 τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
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
namespace bCH
open bGf
variable {dep:ℕ}
variable {a b d e h i j k l m n p q r s u v w x y N U L W:ℕ} {z:Rule} {row:ai8}
theorem bFU (hu:u≤20) (hb:b≤42) (hdp:(u/3+u/3)*(dep-1)<b)
  (cost:bF4.bFX b u q j)
  (hcert:Low dep b u (1000000000000*q) (131962*b) j):bGc b u q:=by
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
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF4.bF9.bGA ha ht g hH fit hn hs))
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
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.anE hi hj
 exact ua7 τ hr g hφ hf hd hdeg (show P.degreeOf 3≤6 by omega) hdep hb
  (by have:=hr.full.low;omega) hh hχ hmark hp cost.bound hj
end bCH
end aaa.adI
end
end
section
/-! The physical prefix meets the moving height interval
with a possible displacement of 205 times the total degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bCH
open bGf
variable{dep:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:ai8}
theorem uaL(hu:u≤20)(hb:b≤42)(hdp:(u/3+u/3)*(dep-1)<b)
  (cost:bF4.bFX b u q j)
  (hmargin:i+205*b≤(b+u)*178276)(xs:List bF9)
  (hpre:bGB b u (1000000000000*q+1) (i+205*b-1) (132167*b) xs=true)
  (hcert:Low dep b u (1000000000000*q) i j):bGc b u q:=by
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
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF4.bF9.bGA ha ht g hH fit hn hs))
 have hi:i≤altitude (131071+D.natDegree) H:=by
  by_contra! hsmall
  have hgap:altitude 132167 H≤altitude (131071+D.natDegree) H+205*H.totalDegree:=by
   apply aFw.mpr
   intro x hx
   have hx':=Raw.af6 131962 H x hx
   have hg:=Nat.mul_le_mul_left 205 (show x.degree≤H.totalDegree from le_totalDegree hx)
   have hD:=aFx (show 131962≤131071+D.natDegree by have:=τ.floor;omega) H
   omega
  have hx:altitude 132167 H≤ i+205*H.totalDegree-1:=by omega
  obtain⟨_,v,hv,hlo,hhi⟩:=bGC hpre (aFu _ ha.prime.ne_zero) hx
  have hk:altitude 132167 H≤(H.totalDegree+Raw.index H)*178276:=by omega
  choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
  obtain⟨h₁,h₂⟩:=c2Q.na7 (c2Q.na4 (Raw.index H)) rfl
   ha.prime.ne_zero (aTl ρ) IRSProfile.card_index hm
  exact(not_lt_of_ge (Nat.cast_le.mpr hn:(↑(1000000000000*q+1:ℕ):ℚ)≤T.card))
   (v.j4q ha ht g hH fit hk hm hv hlo hhi (bF9.na3 v h₁ h₂))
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
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.anE hi hj
 exact ua7 τ hr g hφ hf hd hdeg (show P.degreeOf 3≤6 by omega) hdep hb
  (by have:=hr.full.low;omega) hh hχ hmark hp cost.bound hj
end bCH
end aaa.adI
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
namespace bGf
variable{b u q j mult top:ℕ}
/-- The terminal case is proved using physical height and the degree-334 seed. -/
structure npi(b u q j:ℕ):Prop where
 bound:j≤1100000000
 high:∃xs,bF9.bGD b u 0 q (j+1) xs
theorem npj(hu:u≤17)(cost:npi b u q j)
  (low:Low 2 2 u b u (1000000000000*q) (131962*b) j)
  (adu:Residual b u q j):bGc b u q:=by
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
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF9.bGA ha ht g hH fit hn hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=aap.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=afb hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hw:width P≤Raw.index H:=(ahg _).trans hr.full.index.le
 have hdeg:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 by_cases hg:Multiplicity φ δ₀ 2∨Plane.bnF.cfr φ δ₀ (width P)
 · choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
   obtain⟨r,n,χ,hχ,hmark,hp⟩:=low k E ρ fam F H D.natDegree μ ha fit rfl rfl hm
    τ.floor τ.anE hi hj
   exact cfA.c6Q (d:=2) (mult:=2) τ hr g hφ hf hd hdeg hw (hg.imp_right fun h=>⟨rfl,h⟩)
    hm hχ hmark hp cost.bound hj
 exact adu τ hr g hφ hf hd rfl rfl fit hj (fun h=>hg (.inl h)) (fun h=>hg (.inr h))
theorem npk(hu:u≤17)(cost:npi b u q j)
  (low:Low 2 2 u b u (1000000000000*q) (131962*b) j)
  (one:Low 1 1 6 b u (1000000000000*q) (131962*b) j)
  (adu:dfD 2 b u q j):bGc b u q:=by
 refine npj hu cost low ?_
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs
 by_cases h2:2≤P.degreeOf 3
 · exact adu τ hr g hφ hf hd hb hw fit hj hm hs h2
 have hsep:φ (pderiv 3 P)≠0:=fun h=>
  afh hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwd:width P≤6:=by
  have hw':width P≤6*P.degreeOf 3:=(Plane.c9M hφ hsep hd).resolve_left hm
  omega
 subst b u
 choose μ hh using fun i=>aIG hr.toAtom (aSW ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ hr.toAtom.prime.ne_zero)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=one k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl hh
  τ.floor τ.anE hi hj
 have hdeg:P.degreeOf 3≤1:=by omega
 exact cfA.c6Q (d:=1) (mult:=1) τ hr g hφ hf hd hdeg hwd (.inl (Plane.single φ δ))
  hh hχ hmark hp cost.bound hj
theorem npl(hu:u≤17)(cost:npi b u q j)
  (low:Low 2 1 u b u (1000000000000*q) (131962*b) j):bGc b u q:=by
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
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (aFx (by have:=τ.anE;omega:131071+D.natDegree≤132167) H).trans
  (Nat.le_of_lt_succ (bF9.bGA ha ht g hH fit hn hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131962≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (aFu _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=aap.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=afb hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hw:width P≤Raw.index H:=(ahg _).trans hr.full.index.le
 have hdeg:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:abo Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:adI.ord x≤Raw.index H:=hc x hx
  rw[adI.ad8] at h₀
  omega
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=low k E ρ fam F H D.natDegree μ ha fit rfl rfl hm
  τ.floor τ.anE hi hj
 exact cfA.c6Q (d:=2) (mult:=1) τ hr g hφ hf hd hdeg hw (.inl (Plane.single φ δ₀))
  hm hχ hmark hp cost.bound hj
end bGf
end aaa.adI
end
end
