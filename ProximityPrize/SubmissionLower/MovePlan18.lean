import ProximityPrize.SubmissionLower.BranchArea20
import ProximityPrize.SubmissionLower.BMMinor18
import ProximityPrize.SubmissionLower.AngularTier18
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.bF2
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae ProximityPrize.Benchmark abk.Protocol
open scoped Classical Pointwise
open aaa.Biv bF4 bF1
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T T':Finset K}{R H F:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable{a b u w m n d p q h j r L i c f s δ:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ χ:ι→ℕ}
def bF5(ρ:K →+* k)(fam:Family)(T:Finset K)(χ:I→ℕ)(h:ℕ):Prop:=
 ∀z∈T, ∃J:Finset I,J.card=178276 ∧
  (∀i∈J,((fam.g z).map ρ).eval (aSW ρ i)=word ρ fam i)∧(∑i∈J,χ i)≤h
open ce2.ce0
variable{P:ce2.ce0.Biv k}{f₀:Polynomial k}
theorem fRd(hp:Irreducible P)(hd:P.natDegree=1)(hf:f₀.natDegree≤d):
  (tr P f₀).natDegree≤height d P:=by
 have hh:=height_le.mp (show height d P≤height d P from le_rfl)
 have hl:=hh P.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)
 rw[Polynomial.coeff_natDegree,hd,mul_one] at hl
 have hz:(P.coeff 0).natDegree≤height d P:=by
  by_cases h₀:P.coeff 0=0
  · simp[h₀]
  simpa only[mul_zero,add_zero] using hh 0 h₀
 unfold tr
 rw[hd,Nat.cast_one,one_mul,Nat.sub_self]
 exact(Polynomial.natDegree_add_le ..).trans (max_le hz
  ((Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add_left hf _).trans hl)))
def agree(pin msg:ι→k)(P:ce2.ce0.Biv k)(i:ι):ℕ:=
 level (pin i) (msg i) 2 P
theorem cfO(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k)(i:ι):agree pin msg P i≤1:=
 (fQZ hp (by omega) _ _).trans_eq hd
theorem fRc(hp:Irreducible P)(hd:P.natDegree=1)
  (hi:Function.Injective pin)(hf:f₀.natDegree≤d)(hn:tr P f₀≠0)
  (J:Finset ι)(hh:∀i∈J,f₀.eval (pin i)=msg i):
  (∑i∈J,agree pin msg P i)≤height d P:=by
 have cell (i:ι) (h:i∈J):
   agree pin msg P i≤Polynomial.rootMultiplicity (pin i) (tr P f₀):=by
  have hz:=cfO hp hd pin msg i
  by_cases h0:agree pin msg P i=0
  · omega
  have he:=fRb (α:=pin i) (β:=msg i) (by omega:0<P.natDegree)
   hn (by change _≤agree pin msg P i;omega)
  rw[abe,if_pos (hh i h)] at he
  omega
 exact(sum_le_sum cell).trans (aLh hi hn
  (fun i _=>Polynomial.pow_rootMultiplicity_dvd ..) |>.trans (fRd hp hd hf))
theorem fRa(hp:Irreducible P)(hd:P.natDegree=1)(fit:ajh fam 132178)
  (ρ:K →+* k)(hT:T⊆fam.aaR)(hm:n<T.card):
  ∃T'⊆T,n≤T'.card∧bF5 ρ fam T' (agree (aSW ρ) (word ρ fam) P) (height 132178 P):=by
 have choose_mark (U:Finset K) (hu:U⊆T)
   (he:∀z∈U,tr P ((fam.g z).map ρ)≠0):
   bF5 ρ fam U (agree (aSW ρ) (word ρ fam) P) (height 132178 P):=by
  intro z hz
  have hi:=hT (hu hz)
  obtain⟨J,hJ,hc⟩:=aTj ρ fam hi
  exact⟨J,hJ,hc,fRc hp hd (aTl ρ)
   ((Polynomial.natDegree_map_le ..).trans (fit z hi)) (he z hz) J hc⟩
 by_cases hn:∀z∈T,tr P ((fam.g z).map ρ)≠0
 · exact⟨T,Subset.rfl,hm.le,choose_mark T Subset.rfl hn⟩
 push Not at hn
 obtain⟨z,hz,he⟩:=hn
 refine⟨T.erase z,erase_subset ..,?_,choose_mark _ (erase_subset ..) ?_⟩
 · rw[card_erase_of_mem hz];omega
 intro y hy hy'
 have ht:=hy'.trans he.symm
 rw[tr,tr,hd,Nat.cast_one,one_mul] at ht
 exact(mem_erase.mp hy).1 (fam.inj (hT (mem_erase.mp hy).2) (hT hz)
  (Polynomial.map_injective _ ρ.injective
   (mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero) (add_left_cancel ht))))
end aaa.adI.bF2
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bF8
open Finset Module MvPolynomial adI Biv aae aab abk.Geometry abk.agR Raw c6Y
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U:ℕ}
 {ι:Type}{pin msg:ι→k}{μ χ:ι→ℕ}{H R:ahI k}
 {S:ajz k}{D:Polynomial k}{π:ahJ k →ₗ[k] ahJ k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
structure a4v where
 base:ℕ
 slope:ℕ
 aaK:ℕ
def a4v.test(b u a w l m e r t:ℕ)(x:a4v):Bool:=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l) &&
 Biv.hot (a-b) (w-u) m &&
 aaq.check (fun j=>aaq.check (fun v=>decide
  (aFL a w (m-e*(v+t*j))+x.aaK*j ≤
   x.base+x.slope*v+aFL (a-b) (w-u) (m-e*(v+t*j)-v)))
  (b+u+1)) (r+1)
def a4v.jXG(b u a w l m e t L h n c s U:ℕ)(x:a4v):Prop:=
 let z:=ajr (131071+h) (L+t*n) m e
 aDc l a w b u z h x.base c+(l+1)*(x.slope*s) <
  amv l a w b u z L h+(l+1)*(x.aaK*U)
structure aji(b u a w l m e r t L h n c s U:ℕ) (x:a4v):Prop where
 test:x.test b u a w l m e r t=true
 allowed:Biv.allowed (131071+h) (L+t*n) m e
 whole:L+131071*(a-b)≤ajr (131071+h) (L+t*n) m e
 aKV:x.jXG b u a w l m e t L h n c s U
variable{x:a4v}
theorem aji.aay(f:aji b u a w l m e r t L h n c s U x):
  b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l:=by
 have h':=f.test
 simp only[a4v.test,Bool.and_eq_true,decide_eq_true_eq] at h'
 exact h'.1.1
variable[Fintype ι][CharP k 2130706433]
theorem a4v.aK6(h:x.test H.totalDegree (Raw.index H) a w l m e r t=true)
  (hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(hχ:∀i,χ i≤r)(d n:ℕ):
  aFJ a w w d n+x.aaK*(∑i,χ i)≤262144*x.base+x.slope*(∑i,μ i)+
   finrank k (aK5 pin msg (fun i=>m-e*(μ i+t*χ i)) H a w d n):=by
 let q (i:ι):=m-e*(μ i+t*χ i)
 let f (i:ι):=aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (q i)
 let T (i:ι):=adI.Image (pin i) (q i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (q i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w w d n)
  (W:=aK5 pin msg q H a w d n) (P:=T) f (by
   intro F hF hh
   refine aKF.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=aIt.mp (hh i)
   exact⟨G,hg⟩)
 rw[aGy] at ht
 have aav (i:ι):finrank k ((awu k a w w d n).map (f i))+x.aaK*χ i ≤
   x.base+x.slope*μ i:=by
  simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hb,hu,hw,hw',_⟩,hhot⟩,hfee⟩:=h
  obtain⟨z,hm,hth⟩:=Biv.aTE hw' hhot
  have hj:=aaq.checked hfee (Nat.lt_succ_of_le (hχ i))
  have hf:=of_decide_eq_true (aaq.checked hj (Nat.lt_succ_of_le (aHV hH (hp i).divides)))
  have hh:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
   hb hu (hp i) hth (show q i-μ i≤z by unfold q;omega)
   (awu k a w w d n) aGw
  rw[aFM hw,aFM hw'] at hh
  unfold f q
  unfold q at hh
  omega
 have hs:=sum_le_sum (s:=univ) fun i _=>aav i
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
theorem ajm(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,μ i) (∑i,χ i) x):
  let z:=ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e
  (l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (z+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (aKo pin msg (fun i=>m-e*(μ i+t*χ i)) H D π l a w (131071+D.natDegree)
    (z+D.natDegree*a)):=by
 obtain⟨hb,hu,ha,hw,hl⟩:=hM.aay
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let z:=ajr (131071+h) (L+t*n) m e
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=aGm a w (131071+h) (z+h*a)
 have h₂:=aK8 hM.whole (w-u) h
 have h₃:=aEI hD ha le_rfl hl
 have h₄:=aEI hD hw (Nat.sub_le _ _) hl
 have h₅:=a4v.aK6 hM.test hh hf hc hχ (131071+h) (z+h*a)
 have h₆:=aKp hh hD hb hu hp pin msg (fun i=>m-e*(μ i+t*χ i))
  (131071+h) (z+h*a)
 exact pay (l+1) a z L h x.base c _ _ _ _ _ _ (aHc a w) (aHc (a-b) (w-u))
  (aFP a w) (aFP (a-b) (w-u)) (aFV a w) (aFV (a-b) (w-u))
  (aGP a w) (aGP (a-b) (w-u)) _ _ h₁ h₂ h₃ h₄ h₅ h₆ hM.aKV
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
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,μ i) (∑i,χ i) x)
  (hL:c6Y.dRW φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
   0 c):False:=by
 have hs:=ajm hh hD (S.aAn (l:=l)) hf hc hχ hM
 exact stop hh hp hL le_rfl (by omega) (fun _ h=>aKO ajl h) hs
end aaa.aap.bF8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane.bcB
variable{x:Fin 4→E}{A W j n c:ℕ}
theorem dfx.mono(hq:Q≤U)(hs:dfx Q f r):dfx U f r:=by
 obtain⟨ι,hι,P,hc,hp,hv⟩:=hs
 exact⟨ι,hι,P,hc,hp,fun i j=>hq (hv i j)⟩
theorem dfy(hw:0<W)(hc:c=d*m):
  d*m+6*W*n≤6*W*(n+c)+a:=by
 have hh:=Nat.le_mul_of_pos_left c (show 0<6*W by omega)
 rw[Nat.mul_add]
 omega
theorem dfi[hI:Fact (Irreducible f)]{z:Φ}(hz:z≠0)
  (hz':Within (face φ c c) (f*C z))(hW:0<W)(hA:W<A)
  (ht:Transcendental E (AdjoinRoot.root f))
  {v:Fin r→Φ}(hv:∀i,v i∈face φ (6*A*n) (6*W*n))
  (hi:LinearIndependent (bcD E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i))):
  rows φ (f^m) (6*A*(n+c*m)+a) (6*W*(n+c*m)+w)+m*r ≤
   size φ (6*A*(n+c*m)+a) (6*W*(n+c*m)+w):=by
 have hi':=dfz hz hI.out.ne_zero hz' (dfA ht hi hv) m
 exact(hi'.mono (face_mono (dfy (hW.trans hA) rfl) (dfy hW rfl))).bound
def aaK(d j A W:ℕ):=9*(2*d*W^2+j*W*(4*A-3*W))
def Limit(b u d j m a w r:ℕ):Prop:=
 ∀A W:ℕ,0<W→ W<A →
  216*r*volume b u A W^2≤(slope b u A W (a+3) (w+3)-m*aaK d j A W)^3
end aaa.aab.bFZ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial
open scoped Classical
section
variable{R S:Type} [CommRing R][IsDomain R][CommRing S][IsDomain S]
 {e h:ℕ}{F G:Polynomial R}
def aef(F G:Polynomial R)(e h:ℕ)(i:Fin (e+h)):Polynomial R:=
 Fin.addCases (motive:=fun _=>Polynomial R) (fun j=>Polynomial.X^j.val*F)
   (fun j=>Polynomial.X^j.val*G) i
@[simp] theorem bdT (F G:Polynomial R) (h:ℕ) (i:Fin e):
  aef F G e h (Fin.castAdd h i)=Polynomial.X^i.val*F:=Fin.addCases_left i
@[simp] theorem bdU (F G:Polynomial R) (e:ℕ) (i:Fin h):
  aef F G e h (Fin.natAdd e i)=Polynomial.X^i.val*G:=Fin.addCases_right i
theorem bdR(hf:F.natDegree≤h)(hg:G.natDegree≤e)
  (i:Fin (e+h)):(aef F G e h i).natDegree<e+h:=by
 induction i using Fin.addCases with
 | left i=>
  rw[bdT]
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_X_pow];omega
 | right i=>
  rw[bdU]
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_X_pow];omega
def syl(F G:Polynomial R)(e h:ℕ):Matrix (Fin (e+h)) (Fin (e+h)) R:=
 Matrix.of fun i j=>(aef F G e h i).coeff j.val
private def assemble(g:Fin e→R):=
 ∑i:Fin e,C (g i)*Polynomial.X^i.val
private theorem bdP(g:Fin e→R)(j:Fin e):
  (assemble g).coeff j.val=g j:=by
 simp[assemble,finsetSum_coeff,coeff_C_mul,coeff_X_pow,←Fin.ext_iff]
private theorem bdQ(g:Fin e→R)(he:0<e):(assemble g).natDegree<e:=by
 suffices (assemble g).natDegree≤e-1 from by omega
 refine natDegree_sum_le_of_forall_le _ _ fun i _=>natDegree_mul_le.trans ?_
 rw[natDegree_X_pow,natDegree_C];omega
theorem bdS(hF:Prime F)(hG:¬F∣G)
  (hf:F.natDegree=h)(hg:G.natDegree≤e)(hh:0<h):
  (syl F G e h).det≠0:=by
 rw[←Matrix.nonsingular_iff_det_ne_zero,←Matrix.linearIndependent_row_iff,
  Fintype.linearIndependent_iff]
 intro g hrow
 let a:=fun i:Fin e=>g (Fin.castAdd h i)
 let b:=fun i:Fin h=>g (Fin.natAdd e i)
 have hz: ∑i:Fin (e+h),C (g i)*aef F G e h i=0:=by
  ext j
  rw[finsetSum_coeff,coeff_zero]
  by_cases hj:j<e+h
  · have hz':=congrFun hrow (⟨j,hj⟩:Fin (e+h))
    simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hz'
    simp only[coeff_C_mul]
    exact hz'
  exact Finset.sum_eq_zero fun i _=>by
   rw[coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (bdR hf.le hg i) (le_of_not_gt hj)),mul_zero]
 have heq:assemble a*F+assemble b*G=0:=by
  rw[Fin.sum_univ_add] at hz
  simpa only[bdT,bdU,assemble,Finset.sum_mul,mul_assoc,a,b] using hz
 have hb:assemble b=0:=by
  by_contra h
  have hm:F∣assemble b*G:=by
   rw[eq_neg_of_add_eq_zero_right heq]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  have:=natDegree_le_of_dvd ((hF.dvd_or_dvd hm).resolve_right hG) h
  exact(bdQ b hh).not_ge (hf ▸ this)
 rw[hb,zero_mul,add_zero] at heq
 have ha:=(mul_eq_zero.mp heq).resolve_right hF.ne_zero
 intro i
 induction i using Fin.addCases with
 | left i=>change a i=0;rw[←bdP a i,ha,coeff_zero]
 | right i=>change b i=0;rw[←bdP b i,hb,coeff_zero]
theorem det_map(σ:R →+* S)(F G:Polynomial R)(e h:ℕ):
  σ (syl F G e h).det=(syl (F.map σ) (G.map σ) e h).det:=by
 rw[RingHom.map_det]
 congr 1
 ext i j
 change σ ((aef F G e h i).coeff j.val)=(aef (F.map σ) (G.map σ) e h i).coeff j.val
 rw[←coeff_map]
 induction i using Fin.addCases<;>simp[Polynomial.map_mul]
theorem det_zero(hf:F.natDegree≤h)(hg:G.natDegree≤e)(hh:0<h)
  (x:R)(hz:F.eval x=0)(hw:G.eval x=0):(syl F G e h).det=0:=by
 by_contra amJ
 have hli:=Fintype.linearIndependent_iff.mp
  (Matrix.linearIndependent_cols_of_det_ne_zero amJ)
 have ha:(∑j:Fin (e+h),x^j.val•(syl F G e h).col j)=0:=by
  funext i
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  suffices ∑j:Fin (e+h),x^j.val*(aef F G e h i).coeff j.val=0 from this
  have hx:(aef F G e h i).eval x=0:=by
   induction i using Fin.addCases<;>simp[hz,hw]
  rw[(aef F G e h i).as_sum_range_C_mul_X_pow' (bdR hf hg i)] at hx
  rw[Fin.sum_univ_eq_sum_range (fun j=>x^j*(aef F G e h i).coeff j)]
  simpa only[eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,mul_comm] using hx
 have:=hli _ ha ⟨0,by omega⟩
 exact one_ne_zero (by simpa using this:(1:R)=0)
theorem bds(hF:Prime F)(hh:0<F.natDegree)(σ:R →+* S)
  (hi:Function.Injective σ)(x:S)(hz:(F.map σ).eval x=0)
  (hw:(G.map σ).eval x=0):F∣G:=by
 by_contra hG
 apply bdS hF hG rfl le_rfl hh
 apply hi
 rw[det_map,map_zero]
 exact det_zero natDegree_map_le natDegree_map_le hh x hz hw
end
section
variable{E Φ S:Type} [Field E][Field Φ][Algebra E Φ][CommRing S][IsDomain S]
 {d e:ℕ}{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {H:MvPolynomial (Fin 4) E}{f:Polynomial Φ}
 {F G:Polynomial (MvPolynomial (Fin 4) E)}
theorem bc4(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hm:f.Monic)(hn:0<f.natDegree)
  (hF:F.natDegree≤e)(hG:G.natDegree≤e)
  (hfd:∀i,(F.coeff i).totalDegree≤d)(hgd:∀i,(G.coeff i).totalDegree≤d)
  (σ:MvPolynomial (Fin 4) E →+* S)
  (hprime:Prime (F.map σ))(hnd:¬ (F.map σ)∣(G.map σ))
  (hfe:(F.map σ).natDegree=e)(hl:f.natDegree≤e)(hu:e≤2*f.natDegree)
  (hz:f∣F.map φ.toRingHom)(hw:f∣G.map φ.toRingHom):
  H.totalDegree≤4*d:=by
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
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial
open scoped Classical
section
variable{R K L:Type} [CommRing R][Field K][Field L][Algebra K L]
 {π:R →+* K}
theorem bcT(π:R →+* K)(σ:R →+* L)
  (hπ:∀a,algebraMap K L (π a)=σ a)
  (hs:∀x:K, ∃a b,algebraMap K L x=σ a/σ b):Fractions π:=by
 intro x
 obtain⟨a,b,h⟩:=hs x
 by_cases hb:σ b=0
 · rw[hb,div_zero] at h
   have hz:x=0:=(map_eq_zero_iff _ (algebraMap K L).injective).mp h
   exact⟨0,1,by simp,by simp[hz]⟩
 exact⟨a,b,fun hb'=>hb (by rw[←hπ,hb',map_zero]),(algebraMap K L).injective
  (by rw[hπ,map_mul,hπ,←(eq_div_iff hb).mp h])⟩
theorem bcP(h:Fractions π)(s:Finset K):
  ∃c:K,c≠0∧ ∀a∈s,∃p,π p=c*a:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_ne_zero,by simp⟩
 | @insert a s ha ih=>
  obtain⟨c,hc,hs⟩:=ih
  obtain⟨p,q,hq,hp⟩:=h a
  obtain⟨e,b,hb,he⟩:=h c
  refine⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact⟨e*p,by rw[map_mul,he,hp];ring⟩
  obtain⟨r,hr⟩:=hs x hx
  exact⟨b*r*q,by rw[map_mul,map_mul,hr];ring⟩
theorem bdq(h:Fractions π)(A:Polynomial K):
  ∃(p:Polynomial R) (c:K),c≠0∧p.natDegree≤A.natDegree ∧
   p.map π=C c*A:=by
 obtain⟨c,hc,ha⟩:=bcP h (A.support.image A.coeff)
 choose! q hq using ha
 let p:= ∑i∈A.support,monomial i (q (A.coeff i))
 refine⟨p,c,hc,?_,?_⟩
 · exact natDegree_sum_le_of_forall_le _ _ fun i hi=>
    (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
 ext i
 rw[coeff_map,coeff_C_mul]
 unfold p
 rw[finsetSum_coeff]
 by_cases hi:i∈A.support
 · rw[sum_eq_single_of_mem i hi]
   · rw[coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
   · exact fun j _ hj=>by rw[coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
 · rw[sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
   intro j hj
   rw[coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he:j=i=>hi (he ▸ hj))]
end
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {f:Polynomial Φ}
abbrev Three(E:Type) [Field E]:=MvPolynomial (Fin 3) E
abbrev Four(E:Type) [Field E]:=MvPolynomial (Fin 4) E
def bdi(φ:Four E →ₐ[E] Φ):Three E →+* Φ:=
 (φ.comp (Projection.lower E)).toRingHom
theorem bcE(φ:Four E →ₐ[E] Φ):
  bdi φ=(MvPolynomial.aeval (first φ)).toRingHom:=by
 have he:MvPolynomial.aeval (first φ)=φ.comp (Projection.lower E):=by
  ext i
  simp[first,axis,Projection.lower]
 rw[he];rfl
theorem bdp(hp:aab.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0):
  Function.Injective (bdi φ):=by
 rw[bcE]
 exact independent hp hn
abbrev Front(φ:Four E →ₐ[E] Φ):=
 IntermediateField.adjoin E (Set.range (first φ))
def toFront(φ:Four E →ₐ[E] Φ):Three E →+* Front φ:=
 (MvPolynomial.aeval (R:=E) (fun i=>(⟨first φ i,
  IntermediateField.subset_adjoin E _ ⟨i,rfl⟩⟩:Front φ))).toRingHom
theorem toFront_eq(φ:Four E →ₐ[E] Φ):
  (algebraMap (Front φ) Φ).comp (toFront φ)=bdi φ:=by
 rw[bcE]
 ext x<;>simp[toFront]<;>rfl
theorem bdx(φ:Four E →ₐ[E] Φ):Fractions (toFront φ):=by
 apply bcT _ (bdi φ) (fun a=>DFunLike.congr_fun (toFront_eq φ) a)
 intro x
 rw[bcE]
 exact(IntermediateField.mem_adjoin_range_iff E (first φ) x.val).mp x.property
def bdA(E:Type)[Field E]:Four E ≃ₐ[E] Polynomial (Three E):=
 (MvPolynomial.renameEquiv E (finRotate 4)).trans (MvPolynomial.finSuccEquiv E 3)
theorem bdz(H:Four E):(bdA E H).natDegree=H.degreeOf 3:=by
 change (MvPolynomial.finSuccEquiv E 3 (MvPolynomial.rename (finRotate 4) H)).natDegree=_
 rw[MvPolynomial.natDegree_finSuccEquiv]
 exact MvPolynomial.degreeOf_rename_of_injective (finRotate 4).injective 3
theorem bdu(E:Type)[Field E](i:Fin 3):
  bdA E (MvPolynomial.X i.castSucc)=Polynomial.C (MvPolynomial.X i):=by
 change MvPolynomial.finSuccEquiv E 3
  (MvPolynomial.rename (finRotate 4) (MvPolynomial.X i.castSucc))=_
 rw[MvPolynomial.rename_X,show finRotate 4 i.castSucc=i.succ from by fin_cases i<;>rfl,
  MvPolynomial.finSuccEquiv_X_succ]
theorem bdB(E:Type)[Field E]:
  bdA E (MvPolynomial.X 3)=Polynomial.X:=by
 change MvPolynomial.finSuccEquiv E 3
  (MvPolynomial.rename (finRotate 4) (MvPolynomial.X 3))=_
 rw[MvPolynomial.rename_X,show finRotate 4 3=0 from rfl,MvPolynomial.finSuccEquiv_X_zero]
theorem bdC(φ:Four E →ₐ[E] Φ)(H:Four E):
  Polynomial.aeval (axis φ 3) ((bdA E H).map (toFront φ))=φ H:=by
 rw[aeval_def,←eval_map,Polynomial.map_map,toFront_eq]
 induction H using MvPolynomial.induction_on with
 | C c=>
  have hc:bdA E (MvPolynomial.C c)=Polynomial.C (MvPolynomial.C c):=
   (bdA E).commutes c
  rw[hc,Polynomial.map_C,eval_C]
  simp[bdi,Projection.lower]
 | add p q hp hq=>rw[map_add,Polynomial.map_add,eval_add,hp,hq,map_add]
 | mul_X p i hp=>
  rw[map_mul,Polynomial.map_mul,eval_mul,hp,map_mul]
  apply congrArg (fun y=>φ p*y)
  by_cases hi:i=3
  · subst i;rw[bdB,Polynomial.map_X,eval_X]<;>rfl
  let j:Fin 3:=⟨i.val,by omega⟩
  rw[show i=j.castSucc from Fin.ext rfl,bdu,Polynomial.map_C,eval_C]
  simp[bdi,Projection.lower]
theorem bdy(hf:Fractions φ.toRingHom):
  IntermediateField.adjoin (Front φ) ({axis φ 3}:Set Φ)= ⊤ := by
 let L:=IntermediateField.adjoin (Front φ) ({axis φ 3}:Set Φ)
 have hv (P:Four E):φ P∈L:=by
  rw[←bdC]
  exact IntermediateField.algebra_adjoin_le_adjoin _ _
   (Polynomial.aeval_mem_adjoin_singleton _ _)
 apply top_unique
 intro x _
 obtain⟨P,Q,hq,he⟩:=hf x
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
theorem bdw(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=2):
  Module.Finite (Front φ) Φ∧Module.finrank (Front φ) Φ≤2:=by
 have hi:Function.Injective (toFront φ):=by
  apply Function.Injective.of_comp (f:=algebraMap (Front φ) Φ)
  exact show Function.Injective ((algebraMap (Front φ) Φ).comp (toFront φ))
   from by rw[toFront_eq];exact bdp hp hn
 let P:=(bdA E H).map (toFront φ)
 have hd:P.natDegree=2:=by rw[show P=_ from rfl,natDegree_map_eq_of_injective hi,bdz,hg]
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
def bcS(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]:
  Three E →+* AdjoinRoot f:=(algebraMap Φ (AdjoinRoot f)).comp (bdi φ)
theorem bdt(hp:aab.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (f:Polynomial Φ)[Fact (Irreducible f)]:Function.Injective (bcS φ f):=
 (algebraMap Φ (AdjoinRoot f)).injective.comp (bdp hp hn)
theorem bdv(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=2)
  (hm:f.Monic):
  ∃P:Polynomial (Three E),P≠0∧P.natDegree≤2*f.natDegree ∧
   (P.map (bcS φ f)).eval (AdjoinRoot.root f)=0:=by
 obtain⟨hfin,hr⟩:=bdw hp hf hn hg
 letI:Module.Finite (Front φ) Φ:=hfin
 letI:=(AdjoinRoot.powerBasis hm.ne_zero).finite
 letI:Module.Finite (Front φ) (AdjoinRoot f):=Module.Finite.trans Φ _
 let t:=AdjoinRoot.root f
 let A:=minpoly (Front φ) t
 have hA:A≠0:=minpoly.ne_zero (IsIntegral.of_finite _ _)
 have ha:A.natDegree≤2*f.natDegree:=by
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
theorem bdD{R S:Type} [CommRing R][IsDomain R]
  [WfDvdMonoid R][DecompositionMonoid R][CommRing S][IsDomain S]
  (σ:R →+* S)(x:R)(hx:x≠0)(hy:σ x=0):
  ∃y,Prime y∧y∣x∧σ y=0:=by
 induction x using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact absurd rfl hx
 | unit u hu=>exact absurd hy (hu.map σ).ne_zero
 | mul a i ha hi ih=>
  rw[map_mul,mul_eq_zero] at hy
  rcases hy with hy|hy
  · exact⟨i,hi.prime,dvd_mul_right _ _,hy⟩
  obtain⟨y,hp,hd,hz⟩:=ih ha hy
  exact⟨y,hp,dvd_mul_of_dvd_right hd _,hz⟩
def bcV(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]:
  Polynomial (Three E) →+* AdjoinRoot f:=
 Polynomial.eval₂RingHom (bcS φ f) (AdjoinRoot.root f)
theorem bdE(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]
  (P:Polynomial (Three E)):
  bcV φ f P=(P.map (bcS φ f)).eval (AdjoinRoot.root f):=
 (eval_map ..).symm
theorem bde(P:Polynomial (Three E)):
  bcV φ f P=0↔f∣P.map (bdi φ):=by
 rw[bdE,bcS,←Polynomial.map_map,eval_map,←aeval_def,AdjoinRoot.aeval_eq,
  AdjoinRoot.mk_eq_zero]
structure bcC(φ:Four E →ₐ[E] Φ) (f:Polynomial Φ) [Fact (Irreducible f)]
  (P:Polynomial (Three E)):Prop where
 prime:Prime P
 lower:f.natDegree≤P.natDegree
 upper:P.natDegree≤2*f.natDegree
 afN:∀Q,bcV φ f Q=0↔P∣Q
theorem bc8(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=2)
  (hm:f.Monic):∃P,bcC φ f P:=by
 obtain⟨Q,hQ,hd,hz⟩:=bdv hp hf hn hg hm
 obtain⟨P,hP,hdv,hz'⟩:=bdD (bcV φ f) Q hQ
  ((bdE _ _ _).trans hz)
 have hne:P.map (bdi φ)≠0:=by
  intro he
  exact hP.ne_zero (Polynomial.map_injective _ (bdp hp hn)
   (he.trans (Polynomial.map_zero _).symm))
 have hl:=(natDegree_le_of_dvd ((bde _).mp hz') hne).trans natDegree_map_le
 have hnf:0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 refine⟨P,hP,hl,(natDegree_le_of_dvd hdv hQ).trans hd,fun R=>⟨?_,?_⟩⟩
 · intro hR
   apply bds hP (hnf.trans_le hl) _ (bdt hp hn f) (AdjoinRoot.root f)
   · rwa[←bdE]
   rwa[←bdE]
 rintro ⟨S,rfl⟩
 rw[map_mul,hz',zero_mul]
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Finset MvPolynomial
open scoped Classical
section
variable{E K:Type} [Field E][Field K][Algebra E K]
 {σ:Type}{t:K}{P:Polynomial (MvPolynomial σ E)}{ν:σ →₀ ℕ}
def carry(t:K):Polynomial (MvPolynomial σ E) →+* MvPolynomial σ K:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap E K)) (C t)
@[simp] theorem bcF (t:K) (P:MvPolynomial σ E):
  carry t (Polynomial.C P)=MvPolynomial.map (algebraMap E K) P:=Polynomial.eval₂_C ..
@[simp] theorem bcG (t:K):
  carry t (Polynomial.X:Polynomial (MvPolynomial σ E))=C t:=Polynomial.eval₂_X ..
private def bcQ(P:Polynomial (MvPolynomial σ E))(ν:σ →₀ ℕ):Polynomial E:=
 ∑i∈P.support,Polynomial.C ((P.coeff i).coeff ν)*Polynomial.X^i
private theorem bcR(P:Polynomial (MvPolynomial σ E))(ν:σ →₀ ℕ)(i:ℕ):
  (bcQ P ν).coeff i=(P.coeff i).coeff ν:=by
 simp only[bcQ,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero]
 by_cases hi:i∈P.support
 · simp[hi]
 simp[hi,Polynomial.notMem_support_iff.mp hi]
private theorem bcH(P:Polynomial (MvPolynomial σ E))(ν:σ →₀ ℕ)(t:K):
  (carry t P).coeff ν=Polynomial.aeval t (bcQ P ν):=by
 conv_lhs=>rw[P.as_sum_support_C_mul_X_pow]
 simp only[bcQ,map_sum,map_mul,map_pow,bcF,bcG,coeff_sum,
  coeff_C_mul,coeff_map,Polynomial.aeval_C,Polynomial.aeval_X]
 refine sum_congr rfl fun i _=> ?_
 rw[←C_pow,mul_comm,coeff_C_mul,coeff_map,mul_comm]
theorem bcN(ht:Transcendental E t)(i:ℕ):
  (P.coeff i).support⊆(carry t P).support:=by
 intro ν hν
 rw[mem_support_iff,bcH]
 intro h
 have he:=(transcendental_iff_injective.mp ht)
  (h.trans (map_zero (Polynomial.aeval t)).symm)
 exact(mem_support_iff.mp hν) (by rw[←bcR P ν i,he,Polynomial.coeff_zero])
theorem bcK(ht:Transcendental E t)(hP:P≠0):carry t P ≠0:=by
 intro h
 apply hP
 ext i ν
 rw[Polynomial.coeff_zero]
 change (P.coeff i).coeff ν=0
 by_contra hn
 have hv:=bcN ht i (mem_support_iff.mpr hn)
 rw[h] at hv
 simpa using hv
theorem bcO(ht:Transcendental E t)(i:ℕ):
  (P.coeff i).totalDegree≤(carry t P).totalDegree:=
 Finset.sup_mono (bcN ht i)
theorem bcI(ht:Transcendental E t)(i:ℕ)(j:σ):
  (P.coeff i).degreeOf j≤(carry t P).degreeOf j:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup]
 exact Finset.sup_mono (bcN ht i)
theorem bcM(t:K)(p:Polynomial E):
  carry t (p.map (C:E →+* MvPolynomial σ E))=C (Polynomial.aeval t p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>rw[Polynomial.map_add,map_add,hp,hq,map_add,map_add]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,bcF,bcG,map_C,
   map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,map_mul,C_pow]
theorem bcU(h:Fractions (Polynomial.aeval (R:=E) t).toRingHom) (Q:MvPolynomial σ K):
  ∃(P:Polynomial (MvPolynomial σ E)) (c:K),c≠0∧carry t P=C c*Q:=by
 obtain⟨c,hc,ha⟩:=bcP h (Q.support.image (fun ν=>Q.coeff ν))
 choose! u hu using ha
 let P:= ∑ν∈Q.support,(u (Q.coeff ν)).map C*Polynomial.C (monomial ν (1:E))
 refine⟨P,c,hc,?_⟩
 conv_rhs=>rw[as_sum Q]
 rw[Finset.mul_sum]
 unfold P
 rw[map_sum]
 refine sum_congr rfl fun ν hν=> ?_
 rw[map_mul,bcM,bcF,map_monomial,map_one,
  show Polynomial.aeval t (u (Q.coeff ν))=c*Q.coeff ν from
   hu _ (mem_image_of_mem (fun i=>Q.coeff i) hν)]
 rw[map_mul,mul_assoc,C_mul_monomial,mul_one]
end
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}
def bcW(E:Type)[Field E]{Φ:Type} [Field Φ][Algebra E Φ](f:Polynomial Φ)
  [Fact (Irreducible f)]:bcD E f:=
 ⟨AdjoinRoot.root f,IntermediateField.subset_adjoin E _ (Set.mem_singleton _)⟩
theorem bcY(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  Transcendental E (bcW E f):=by
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective
   (bcZ hm hi)
 rintro ⟨p,hp,he⟩
 refine ht ⟨p,hp,?_⟩
 change Polynomial.aeval ((bcD E f).val (bcW E f)) p=0
 rw[Polynomial.aeval_algHom_apply,he,map_zero]
theorem bcX(E:Type)[Field E]{Φ:Type} [Field Φ][Algebra E Φ](f:Polynomial Φ)
  [Fact (Irreducible f)]:
  Fractions (Polynomial.aeval (R:=E) (bcW E f)).toRingHom:=by
 apply bcT _ (Polynomial.aeval (R:=E) (AdjoinRoot.root f)).toRingHom
 · intro a
   change (bcD E f).val (Polynomial.aeval (bcW E f) a)=_
   rw[←Polynomial.aeval_algHom_apply]
   rfl
 intro x
 exact(IntermediateField.mem_adjoin_simple_iff E x.val).mp x.property
variable{τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
theorem bcJ(hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (P:Polynomial (Three E)):τ (carry (bcW E f) P)=bcV φ f P:=by
 have hA:τ.toRingHom.comp (MvPolynomial.map (algebraMap E (bcD E f))) =
   bcS φ f:=by
  ext i
  · simp only[RingHom.comp_apply,map_C,AlgHom.toRingHom_eq_coe,
     AlgHom.coe_toRingHom,aeval_C]
    rw[show τ (C _)=_ from τ.commutes _,←IsScalarTower.algebraMap_apply]
    rw[bcS,bcE,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
     AlgHom.coe_toRingHom,aeval_C,←IsScalarTower.algebraMap_apply]
  · rw[RingHom.comp_apply,map_X]
    exact(hτ i).trans (by simp[bcS,bcE])
 have hC (p:Three E):τ (carry (bcW E f) (Polynomial.C p)) =
   bcV φ f (Polynomial.C p):=by
  rw[bcF,bcV,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
  exact DFunLike.congr_fun hA p
 have hX:τ (carry (bcW E f) (Polynomial.X:Polynomial (Three E))) =
   bcV φ f Polynomial.X:=by
  rw[bcG,bcV,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  exact τ.commutes _
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | monomial n x=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,hC,hX,map_mul,map_pow]
theorem bcL(hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (ht:Transcendental E (bcW E f)){P:Polynomial (Three E)}
  (hP:bcC φ f P):
  carry (bcW E f) P≠0 ∧
   ∀Q,τ Q=0↔carry (bcW E f) P∣Q:=by
 refine⟨bcK ht hP.prime.ne_zero,fun Q=>⟨?_,?_⟩⟩
 · intro hz
   obtain⟨R,c,hc,hR⟩:=bcU (bcX E f) Q
   have hdv:P∣R:=by
    rw[←hP.afN,←bcJ hτ,hR,map_mul,hz,mul_zero]
   have hv:=map_dvd (carry (bcW E f)) hdv
   rw[hR] at hv
   exact(isUnit_iff_ne_zero.mpr hc).map C |>.dvd_mul_left.mp hv
 rintro ⟨R,rfl⟩
 rw[map_mul,bcJ hτ,(hP.afN _).mpr (dvd_refl _),zero_mul]
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Finset MvPolynomial
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
theorem bdN(φ:Four E →ₐ[E] Φ)(Q:Three E)
  (hq:Q.degreeOf 2=0):bdi φ Q∈base φ 2:=by
 rw[bcE,as_sum Q,map_sum]
 refine(base φ 2).sum_mem fun ν hν=> ?_
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod]
 refine(base φ 2).mul_mem ?_ ((base φ 2).prod_mem fun j hj=> ?_)
 · simpa only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C] using
    (base φ 2).algebraMap_mem (Q.coeff ν)
 have hne:j≠2:=by
  intro h
  subst j
  exact(mem_vars_iff_degreeOf_ne_zero.mp
   ((mem_vars_iff_mem_support 2).mpr ⟨ν,hν,hj⟩)) hq
 rw[map_pow,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
 exact pow_mem (acU (ι:=2) (j:=j.castSucc) φ (by
  change j.castSucc≠2∧j.castSucc≠3;fin_cases j<;>first | decide | contradiction)) _
theorem bdn(hp:aab.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hz:bcV φ f P=0)(hx:∀i,(P.coeff i).degreeOf 2=0):P=0:=by
 have hm:P.map (bdi φ)∈Polynomial.lifts (algebraMap (base φ 2) Φ):=by
  rw[Polynomial.lifts_iff_coeff_lifts]
  intro i
  rw[Polynomial.coeff_map]
  exact⟨⟨_,bdN φ _ (hx i)⟩,rfl⟩
 obtain⟨Q,hQ⟩:=(Polynomial.mem_lifts _).mp hm
 have hv:Polynomial.aeval (AdjoinRoot.root f) Q=0:=by
  rw[AdjoinRoot.aeval_eq_of_algebra,hQ,AdjoinRoot.mk_eq_zero]
  exact(bde _).mp hz
 have hg:Q=0:=transcendental_iff_injective.mp ht
  (hv.trans (map_zero (Polynomial.aeval (AdjoinRoot.root f))).symm)
 apply Polynomial.map_injective _ (bdp hp hn)
 rw[←hQ,hg,Polynomial.map_zero,Polynomial.map_zero]
theorem bdO(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hg:H.degreeOf 3=2)(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i)):
  ∃F:MvPolynomial (Fin 3) (bcD E f),
   (F≠0∧ ∀Q,τ Q=0↔F∣Q)∧1≤F.degreeOf 2:=by
 obtain⟨P,hP⟩:=bc8 hp hf hn hg hm
 have ht:=bcY hm hi
 refine⟨carry (bcW E f) P,bcL hτ ht hP,?_⟩
 by_contra! hx
 apply hP.prime.ne_zero
 apply bdn hp hn (bcZ hm hi) ((hP.afN _).mpr (dvd_refl _))
 intro j
 exact Nat.eq_zero_of_le_zero ((bcI (P:=P) ht j 2).trans (by omega))
theorem ad2(hm:f.Monic)(hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  {F:Three (bcD E f)}(hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)
  (hP:bcC φ f P)(j:ℕ):
  (P.coeff j).totalDegree≤F.totalDegree∧(P.coeff j).degreeOf 2≤F.degreeOf 2:=by
 have ht:=bcY hm hi
 obtain⟨hc,hv⟩:=bcL hτ ht hP
 have hd:=(hv F).mp ((hF.2 F).mpr (dvd_refl _))
 refine⟨(bcO ht j).trans (totalDegree_le_of_dvd_of_isDomain hd hF.1),
  (bcI ht j _).trans ?_⟩
 obtain⟨Q,hQ⟩:=hd
 have hq:Q≠0:=fun h=>hF.1 (by rw[hQ,h,mul_zero])
 rw[hQ,degreeOf_mul_eq hc hq]
 exact Nat.le_add_right _ _
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
def bdk{R:Type} [CommRing R](d:Derivation ℤ R R):
  Derivation ℤ (Polynomial R) (Polynomial R):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem bc9{R:Type} [CommRing R](d:Derivation ℤ R R)(P:Polynomial R)(i:ℕ):
  (bdk d P).coeff i=d (P.coeff i):=rfl
theorem bda{R:Type} [CommRing R](d:Derivation ℤ R R)(P:Polynomial R):
  (bdk d P).natDegree≤P.natDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[bc9,Polynomial.coeff_eq_zero_of_natDegree_lt hj,map_zero]
def a6O(d₀:Derivation ℤ E E):Derivation ℤ (Four E) (Four E):=
 dr d₀ 1 (after 3)
theorem bc1(d₀:Derivation ℤ E E)(Q:Four E):
  (a6O d₀ Q).totalDegree≤Q.totalDegree:=by
 apply acP
 exact adX d₀ 1 (after 3) (c:=0) (w:=fun _=>1) (n:=Q.totalDegree)
  (abo.acJ (by simp)) (adL 3) (abo.acJ le_rfl)
def bc5(P:Polynomial (Three E)):Polynomial (Four E):=
 P.map (Projection.lower E).toRingHom
def agu(d₀:Derivation ℤ E E)(P:Polynomial (Three E)):Polynomial (Four E):=
 bdk (a6O d₀) (bc5 P)
def bdb(P:Polynomial (Three E)):Polynomial (Three E):=
 bdk ((pderiv (R:=E) (σ:=Fin 3) 2).restrictScalars ℤ) P
theorem bdc(P:Polynomial (Three E))(i:ℕ):
  (bdb P).coeff i=pderiv 2 (P.coeff i):=rfl
theorem bdj(Q:Three E)(hq:Q.degreeOf 2≤1):
  (pderiv 2 Q).degreeOf 2=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[degreeOf_le_iff]
 intro ν hν
 have h:ν+Finsupp.single 2 1∈Q.support:=by
  rw[mem_support_iff] at hν ⊢
  rw[coeff_pderiv] at hν
  exact left_ne_zero_of_mul hν
 have:=(le_degreeOf_of_mem_support 2 h).trans hq
 simpa using this
theorem bdm(Q:Three E)(hq:Q.degreeOf 2≤1)(hzero:pderiv 2 Q=0):
  Q.degreeOf 2=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[degreeOf_le_iff]
 intro ν hν
 by_contra! h
 have hv:ν 2=1:=le_antisymm ((le_degreeOf_of_mem_support 2 hν).trans hq) h
 let μ:=ν-Finsupp.single 2 1
 have hm:μ 2=0:=by simp[μ,hv]
 have ha:=coeff_pderiv (i:=2) Q μ
 rw[show μ+Finsupp.single 2 1=ν from Finsupp.sub_add_single_one_cancel h.ne',
  hm,Nat.cast_zero,zero_add,mul_one,hzero] at ha
 exact(mem_support_iff.mp hν) ha.symm
theorem bdd(hp:aab.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hP:bcC φ f P)(hx:∀i,(P.coeff i).degreeOf 2≤1):
  bcV φ f (bdb P)≠0:=by
 intro hz
 have hz':=bdn hp hn ht hz (fun j=>bdj _ (hx j))
 apply hP.prime.ne_zero
 apply bdn hp hn ht ((hP.afN _).mpr (dvd_refl P))
 intro i
 exact bdm _ (hx i) (by rw[←bdc,hz',Polynomial.coeff_zero])
theorem bdh(h:Flow φ d₀ D₀)(Q:Three E):
  φ (a6O d₀ (Projection.lower E Q))=D₀ (bdi φ Q):=by
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[bcE,a6O]
  simp only[Projection.lower,rename_C,acD,one_mul,AlgHom.toRingHom_eq_coe,
   AlgHom.coe_toRingHom,aeval_C,h.start]
  exact φ.commutes _
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq,map_add,map_add]
 | mul_X P j hp=>
  have he:φ (a6O d₀ (Projection.lower E (MvPolynomial.X j))) =
    D₀ (bdi φ (MvPolynomial.X j)):=by
   rw[bcE,a6O]
   simp only[Projection.lower,rename_X,acE,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,aeval_X,first]
   have hj:j.castSucc<(3:Fin 4):=by fin_cases j<;>decide
   rw[h.next _ hj,after,dif_pos hj];rfl
  rw[map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
   he,hp,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  rfl
theorem bc6(φ:Four E →ₐ[E] Φ)(P:Polynomial (Three E)):
  (bc5 P).map φ.toRingHom=P.map (bdi φ):=by
 rw[bc5,Polynomial.map_map]
 rfl
theorem bdl(h:Flow φ d₀ D₀)(P:Polynomial (Three E)):
  (agu d₀ P).map φ.toRingHom=ab0 D₀ (P.map (bdi φ)):=by
 ext j
 rw[Polynomial.coeff_map,ab2,agu,bc9,bc5,
  Polynomial.coeff_map,Polynomial.coeff_map]
 exact bdh h _
theorem bc3(hn:φ (pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hs:ab0 δ f=0)(hP:bcC φ f P):
  f∣(agu d₀ P).map φ.toRingHom:=by
 obtain⟨D₀,h,hkill⟩:=ae9 hd hn
 have hs':ab0 D₀ f=0:=by
  ext j
  rw[ab2,Polynomial.coeff_zero]
  apply hkill
  rw[←ab2,hs,Polynomial.coeff_zero]
 have hz:=(bde _).mp ((hP.afN P).mpr (dvd_refl _))
 obtain⟨Q,hQ⟩:=hz
 rw[bdl h,hQ,Derivation.leibniz,hs',smul_zero,add_zero,smul_eq_mul]
 exact dvd_mul_right _ _
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
theorem bdf(c:E)(Q:Three E):
  Projection.apF c (Projection.lower E Q)=Q:=by
 have h:(Projection.apF c).comp (Projection.lower E)=AlgHom.id E (Three E):=by
  ext i
  fin_cases i<;>simp[Projection.lower,Projection.apF,Fin.castSucc]
 exact DFunLike.congr_fun h Q
theorem bc0(d₀:Derivation ℤ E E)(Q:Three E):
  Projection.apF 1 (a6O d₀ (Projection.lower E Q)) =
   Projection.apF 0 (a6O d₀ (Projection.lower E Q))+pderiv 2 Q:=by
 induction Q using MvPolynomial.induction_on with
 | C c=>simp[Projection.lower,Projection.apF,a6O,acD]
 | add P Q hp hq=>
  rw[map_add,map_add,map_add,hp,hq,map_add,map_add]
  ring
 | mul_X P i hp=>
  have he:Projection.apF 1 (a6O d₀ (Projection.lower E (MvPolynomial.X i))) =
    Projection.apF 0 (a6O d₀ (Projection.lower E (MvPolynomial.X i))) +
     pderiv 2 (MvPolynomial.X i):=by
   fin_cases i<;>simp[Projection.lower,Projection.apF,a6O,acE,after,
    Fin.castSucc,pderiv_X,Pi.single_apply]
  rw[map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
   map_add,map_mul,map_mul,hp,he,bdf,bdf,
   map_add,map_mul,map_mul,bdf,bdf,pderiv_mul]
  ring
theorem bc7(c:E)(P:Polynomial (Three E)):
  (bc5 P).map (Projection.apF c).toRingHom=P:=by
 ext i:2
 rw[Polynomial.coeff_map,bc5,Polynomial.coeff_map]
 exact bdf c (P.coeff i)
theorem bdg(d₀:Derivation ℤ E E)(hP:bcC φ f P)
  (h:bcV φ f (bdb P)≠0):
  ∃c:E, ¬P∣(agu d₀ P).map (Projection.apF c).toRingHom:=by
 by_contra! ha
 apply h
 rw[hP.afN]
 have he:bdb P =
   (agu d₀ P).map (Projection.apF 1).toRingHom -
   (agu d₀ P).map (Projection.apF 0).toRingHom:=by
  ext i:2
  rw[bdc,Polynomial.coeff_sub,Polynomial.coeff_map,Polynomial.coeff_map,
   agu,bc9,bc5,Polynomial.coeff_map]
  exact(eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (bc0 d₀ (P.coeff i)).symm))
 rw[he]
 exact dvd_sub (ha 1) (ha 0)
theorem bc2{F:MvPolynomial (Fin 3) (bcD E f)}
  (hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)(hg:H.degreeOf 3=2)
  (hm:f.Monic)(hs:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:F.degreeOf 2=1):
  H.totalDegree≤4*F.totalDegree:=by
 obtain⟨P,hP⟩:=bc8 hp hf hn hg hm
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
 refine bc4 hp hf hH hm hn' he ((bda _ _).trans he)
  ha hmoving (Projection.apF c).toRingHom ?_ ?_ ?_ hP.lower hP.upper ?_
   (bc3 hn hd hs hP)
 · rw[bc7];exact hP.prime
 · rwa[bc7]
 · rw[bc7]
 rw[bc6,←bde,hP.afN]
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane.bcB
variable{x:Fin 4→E}{A W j n c:ℕ}
variable[Fact (Irreducible f)]{ψ:MvPolynomial (Fin 3) (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
 {F:MvPolynomial (Fin 3) (bcD E f)}
theorem c6M(hp:principal φ H)(hn:H≠0)(hφ:Fractions φ.toRingHom)
  (hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (ht:Transcendental E (AdjoinRoot.root f))
  (hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (Plane.first φ i))
  (hF:F≠0)(hP:∀P,ψ P=0↔F∣P)
  (hd:d≤F.totalDegree)(hj:j≤MvPolynomial.weightedTotalDegree Fin.val F):
  Limit H.totalDegree (idx H) d j m a w (rows φ (f^m) a w):=by
 intro A W hW hA
 obtain⟨z,hz,c,hz'⟩:=deV hφ f
 obtain⟨C,hC⟩:=ai0 hp hn A W (a+3) (w+3) hW hA
 obtain⟨D,hD⟩:=Plane.bcB.three hψ hF hP hd hj hW hA
 let Y₀:=slope H.totalDegree (idx H) A W (a+3) (w+3)
 let t:=c*m
 refine dff (C:=C*(t+2)^2)
  (D:=Y₀*(2*t+t^2)+C*(t+2)+m*D*2) ?_
 intro n hn'
 obtain⟨r,v,hv,hi,hr⟩:=hD n
 obtain⟨hu,hl⟩:=hC (n+t)
 have h₁:=dfi (m:=m) (a:=a+3) (w:=w+3) hz hz' hW hA ht hv hi
 have h₂:=dfg (a:=a) (w:=w) (b:=6*A*(n+t)) (u:=6*W*(n+t)) (f:=f^m) hp hx hs
 exact dfh hn' hu hl hr h₁ h₂
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
def c6A(u w m:ℕ):=max 1 (u*(u*(w+3)-6*m))
def deK(b u a w m:ℕ):=
 max (c6A u w m+1) (u^2*(a+3)+6*b*m-17*u*m)
def deL(b u a w m d j:ℕ):=
 let A:=deK b u a w m
 let W:=c6A u w m
 (slope b u A W (a+3) (w+3)-m*aaK d j A W)^3/(216*volume b u A W^2)
def cut(b u a w m:ℕ):=
 max (deL b u a w m 5 2) (deL b u a w m 2 4)
theorem Limit.cost{b u a w m d j r:ℕ}(h:Limit b u d j m a w r)(hu:0<u):
  r≤deL b u a w m d j:=by
 let W:=c6A u w m
 let A:=deK b u a w m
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
end aaa.aab.bFZ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.bcB abm Gauge aaf
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem c6S{K:Type} [Field K](F:MvPolynomial (Fin 3) K):
  2*F.degreeOf 2≤MvPolynomial.weightedTotalDegree Fin.val F:=by
 rw[mul_comm,←Nat.le_div_iff_mul_le (by decide:0<2)]
 refine MvPolynomial.degreeOf_le_iff.mpr fun t ht=> ?_
 have h:Finsupp.weight Fin.val t≤MvPolynomial.weightedTotalDegree Fin.val F:=
  Finset.le_sup (f:=Finsupp.weight Fin.val) ht
 rw[(dfB t).2] at h
 omega
theorem stationary[Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=2)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:17≤H.totalDegree)(hu:0< idx H)
  (hm:f.Monic)(hz:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤cut H.totalDegree (idx H) a w m:=by
 let τ:=MvPolynomial.aeval (R:=bcD E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=bdO hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (bcZ hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=c6S F
 by_cases hg':F.degreeOf 2=1
 · have h₁:=bc2 hp hf hn hd hg hm hz hi hτ hF hg'
   refine le_max_of_le_left (Limit.cost ?_ hu)
   exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 refine le_max_of_le_right (Limit.cost ?_ hu)
 exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
end aaa.aab.bFZ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
section
open Matrix Finset Polynomial
open scoped Classical
section
variable{r:ℕ}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {f:Polynomial Φ}
theorem de6(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=r)(hr₀:0<r):
  Module.Finite (Front φ) Φ∧Module.finrank (Front φ) Φ≤r:=by
 have hi:Function.Injective (toFront φ):=by
  apply Function.Injective.of_comp (f:=algebraMap (Front φ) Φ)
  exact show Function.Injective ((algebraMap (Front φ) Φ).comp (toFront φ))
   from by rw[toFront_eq];exact bdp hp hn
 let P:=(bdA E H).map (toFront φ)
 have hd:P.natDegree=r:=by rw[show P=_ from rfl,natDegree_map_eq_of_injective hi,bdz,hg]
 have hP:P≠0:=by
  intro h
  rw[h,natDegree_zero] at hd
  have hx:0<H.degreeOf 3:=by omega
  omega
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
theorem de5(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=r)(hr₀:0<r)
  (hm:f.Monic):
  ∃P:Polynomial (Three E),P≠0∧P.natDegree≤r*f.natDegree ∧
   (P.map (bcS φ f)).eval (AdjoinRoot.root f)=0:=by
 obtain⟨hfin,hr⟩:=de6 hp hf hn hg hr₀
 letI:Module.Finite (Front φ) Φ:=hfin
 letI:=(AdjoinRoot.powerBasis hm.ne_zero).finite
 letI:Module.Finite (Front φ) (AdjoinRoot f):=Module.Finite.trans Φ _
 let t:=AdjoinRoot.root f
 let A:=minpoly (Front φ) t
 have hA:A≠0:=minpoly.ne_zero (IsIntegral.of_finite _ _)
 have ha:A.natDegree≤r*f.natDegree:=by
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
structure de0(φ:Four E →ₐ[E] Φ) (f:Polynomial Φ) [Fact (Irreducible f)]
  (P:Polynomial (Three E))(r:ℕ):Prop where
 prime:Prime P
 lower:f.natDegree≤P.natDegree
 upper:P.natDegree≤r*f.natDegree
 afN:∀Q,bcV φ f Q=0↔P∣Q
theorem de7(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=r)(hr₀:0<r)
  (hm:f.Monic):∃P,de0 φ f P r:=by
 obtain⟨Q,hQ,hd,hz⟩:=de5 hp hf hn hg hr₀ hm
 obtain⟨P,hP,hdv,hz'⟩:=bdD (bcV φ f) Q hQ
  ((bdE _ _ _).trans hz)
 have hne:P.map (bdi φ)≠0:=by
  intro he
  exact hP.ne_zero (Polynomial.map_injective _ (bdp hp hn)
   (he.trans (Polynomial.map_zero _).symm))
 have hl:=(natDegree_le_of_dvd ((bde _).mp hz') hne).trans natDegree_map_le
 have hnf:0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 refine⟨P,hP,hl,(natDegree_le_of_dvd hdv hQ).trans hd,fun R=>⟨?_,?_⟩⟩
 · intro hR
   apply bds hP (hnf.trans_le hl) _ (bdt hp hn f) (AdjoinRoot.root f)
   · rwa[←bdE]
   rwa[←bdE]
 rintro ⟨S,rfl⟩
 rw[map_mul,hz',zero_mul]
end
section
variable{E Φ S:Type} [Field E][Field Φ][Algebra E Φ][CommRing S][IsDomain S]
 {d e r:ℕ}{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {H:MvPolynomial (Fin 4) E}{f:Polynomial Φ}
 {F G:Polynomial (MvPolynomial (Fin 4) E)}
theorem de3(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hm:f.Monic)(hn:0<f.natDegree)
  (hF:F.natDegree≤e)(hG:G.natDegree≤e)
  (hfd:∀i,(F.coeff i).totalDegree≤d)(hgd:∀i,(G.coeff i).totalDegree≤d)
  (σ:MvPolynomial (Fin 4) E →+* S)
  (hprime:Prime (F.map σ))(hnd:¬ (F.map σ)∣(G.map σ))
  (hfe:(F.map σ).natDegree=e)(hl:f.natDegree≤e)(hu:e≤r*f.natDegree)
  (hz:f∣F.map φ.toRingHom)(hw:f∣G.map φ.toRingHom):
  H.totalDegree≤(r+r)*d:=by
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
 rw[mul_add,mul_comm f.natDegree r]
 exact hv.trans (Nat.mul_le_mul_right _ (by omega))
end
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{r:ℕ}
theorem de1(hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (ht:Transcendental E (bcW E f)){P:Polynomial (Three E)}
  (hP:de0 φ f P r):
  carry (bcW E f) P≠0 ∧
   ∀Q,τ Q=0↔carry (bcW E f) P∣Q:=by
 refine⟨bcK ht hP.prime.ne_zero,fun Q=>⟨?_,?_⟩⟩
 · intro hz
   obtain⟨R,c,hc,hR⟩:=bcU (bcX E f) Q
   have hdv:P∣R:=by
    rw[←hP.afN,←bcJ hτ,hR,map_mul,hz,mul_zero]
   have hv:=map_dvd (carry (bcW E f)) hdv
   rw[hR] at hv
   exact(isUnit_iff_ne_zero.mpr hc).map C |>.dvd_mul_left.mp hv
 rintro ⟨R,rfl⟩
 rw[map_mul,bcJ hτ,(hP.afN _).mpr (dvd_refl _),zero_mul]
theorem deS(hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hg:H.degreeOf 3=r)(hr₀:0<r)(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i)):
  ∃F:MvPolynomial (Fin 3) (bcD E f),
   (F≠0∧ ∀Q,τ Q=0↔F∣Q)∧1≤F.degreeOf 2:=by
 obtain⟨P,hP⟩:=de7 hp hf hn hg hr₀ hm
 have ht:=bcY hm hi
 refine⟨carry (bcW E f) P,de1 hτ ht hP,?_⟩
 by_contra! hx
 apply hP.prime.ne_zero
 apply bdn hp hn (bcZ hm hi) ((hP.afN _).mpr (dvd_refl _))
 intro j
 exact Nat.eq_zero_of_le_zero ((bcI (P:=P) ht j 2).trans (by omega))
theorem de4(hm:f.Monic)(hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  {F:Three (bcD E f)}(hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)
  (hP:de0 φ f P r)(j:ℕ):
  (P.coeff j).totalDegree≤F.totalDegree∧(P.coeff j).degreeOf 2≤F.degreeOf 2:=by
 have ht:=bcY hm hi
 obtain⟨hc,hv⟩:=de1 hτ ht hP
 have hd:=(hv F).mp ((hF.2 F).mpr (dvd_refl _))
 refine⟨(bcO ht j).trans (totalDegree_le_of_dvd_of_isDomain hd hF.1),
  (bcI ht j _).trans ?_⟩
 obtain⟨Q,hQ⟩:=hd
 have hq:Q≠0:=fun h=>hF.1 (by rw[hQ,h,mul_zero])
 rw[hQ,degreeOf_mul_eq hc hq]
 exact Nat.le_add_right _ _
theorem de8(hp:aab.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hP:de0 φ f P r)(hx:∀i,(P.coeff i).degreeOf 2≤1):
  bcV φ f (bdb P)≠0:=by
 intro hz
 have hz':=bdn hp hn ht hz (fun j=>bdj _ (hx j))
 apply hP.prime.ne_zero
 apply bdn hp hn ht ((hP.afN _).mpr (dvd_refl P))
 intro i
 exact bdm _ (hx i) (by rw[←bdc,hz',Polynomial.coeff_zero])
theorem de2(hn:φ (pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hs:ab0 δ f=0)(hP:de0 φ f P r):
  f∣(agu d₀ P).map φ.toRingHom:=by
 obtain⟨D₀,h,hkill⟩:=ae9 hd hn
 have hs':ab0 D₀ f=0:=by
  ext j
  rw[ab2,Polynomial.coeff_zero]
  apply hkill
  rw[←ab2,hs,Polynomial.coeff_zero]
 have hz:=(bde _).mp ((hP.afN P).mpr (dvd_refl _))
 obtain⟨Q,hQ⟩:=hz
 rw[bdl h,hQ,Derivation.leibniz,hs',smul_zero,add_zero,smul_eq_mul]
 exact dvd_mul_right _ _
theorem de9(d₀:Derivation ℤ E E)(hP:de0 φ f P r)
  (h:bcV φ f (bdb P)≠0):
  ∃c:E, ¬P∣(agu d₀ P).map (Projection.apF c).toRingHom:=by
 by_contra! ha
 apply h
 rw[hP.afN]
 have he:bdb P =
   (agu d₀ P).map (Projection.apF 1).toRingHom -
   (agu d₀ P).map (Projection.apF 0).toRingHom:=by
  ext i:2
  rw[bdc,Polynomial.coeff_sub,Polynomial.coeff_map,Polynomial.coeff_map,
   agu,bc9,bc5,Polynomial.coeff_map]
  exact(eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (bc0 d₀ (P.coeff i)).symm))
 rw[he]
 exact dvd_sub (ha 1) (ha 0)
theorem deR{F:MvPolynomial (Fin 3) (bcD E f)}
  (hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)(hg:H.degreeOf 3=r)(hr₀:0<r)
  (hm:f.Monic)(hs:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:F.degreeOf 2=1):
  H.totalDegree≤(r+r)*F.totalDegree:=by
 obtain⟨P,hP⟩:=de7 hp hf hn hg hr₀ hm
 have hb:=de4 hm hi hτ hF hP
 have ht:=bcZ hm hi
 have hz:=de8 hp hn ht hP (fun j=>(hb j).2.trans_eq hx)
 obtain⟨c,hc⟩:=de9 d₀ hP hz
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
 refine de3 hp hf hH hm hn' he ((bda _ _).trans he)
  ha hmoving (Projection.apF c).toRingHom ?_ ?_ ?_ hP.lower hP.upper ?_
   (de2 hn hd hs hP)
 · rw[bc7];exact hP.prime
 · rwa[bc7]
 · rw[bc7]
 rw[bc6,←bde,hP.afN]
end
end aaa.Plane.bcB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
/-! General graph-degree cutoff for smaller b. -/
def fZZ(b u a w m:ℕ):=
 max (c6A u w m+1) (u^2*(a+3)+6*b*m-(2+3*((b+3)/4))*u*m)
def deG(b u a w m d j:ℕ):=
 let A:=fZZ b u a w m
 let W:=c6A u w m
 (slope b u A W (a+3) (w+3)-m*aaK d j A W)^3/(216*volume b u A W^2)
def dcD(b u a w m:ℕ):=
 max (deG b u a w m ((b+3)/4) 2) (deG b u a w m 2 4)
theorem Limit.deF{b u a w m d j r:ℕ}(h:Limit b u d j m a w r)(hu:0<u):
  r≤deG b u a w m d j:=by
 let W:=c6A u w m
 let A:=fZZ b u a w m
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
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.bcB abm Gauge aaf
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem fZ0[Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=2)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hu:0< idx H)
  (hm:f.Monic)(hz:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤dcD H.totalDegree (idx H) a w m:=by
 let τ:=MvPolynomial.aeval (R:=bcD E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=bdO hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (bcZ hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=c6S F
 by_cases hg':F.degreeOf 2=1
 · have h₁:=bc2 hp hf hn hd hg hm hz hi hτ hF hg'
   refine le_max_of_le_left (Limit.deF ?_ hu)
   exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 refine le_max_of_le_right (Limit.deF ?_ hu)
 exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
theorem degreeBound[Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=2)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:8≤H.totalDegree)(hb':H.totalDegree≤39)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤afq φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.agQ E δ P k):
  finrank E V≤(l-k)*dcD H.totalDegree (idx H) a w (k+1):=by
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
   exact fZ0 hp hf hn hd hg hx hs hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end aaa.aab.bFZ
end
end
section
/-! One choice of auxiliary dimensions for each of the two cases in
EightCost18. In the higher degree case the gain is twice gain 1 2,
so the width uses twice the original multiplicity. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
/-! General graph-degree cutoff for smaller b. -/
def deH(b u a w m:ℕ):=
 max (c6A u w (2*m)+1) (u^2*(a+3)+12*b*m-10*u*m)
def deJ(b u a w m:ℕ):=
 let A:=deH b u a w m
 let W:=c6A u w (2*m)
 (slope b u A W (a+3) (w+3)-m*aaK 2 4 A W)^3/(216*volume b u A W^2)
def cfH(b u a w m:ℕ):=
 max (deG b u a w m ((b+3)/4) 2) (deJ b u a w m)
theorem Limit.deI{b u a w m r:ℕ}(h:Limit b u 2 4 m a w r)(hu:0<u):
  r≤deJ b u a w m:=by
 let W:=c6A u w (2*m)
 let A:=deH b u a w m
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
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.bcB abm Gauge aaf
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem dcs[Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=2)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hu:0< idx H)
  (hm:f.Monic)(hz:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤cfH H.totalDegree (idx H) a w m:=by
 let τ:=MvPolynomial.aeval (R:=bcD E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=bdO hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (bcZ hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=c6S F
 by_cases hg':F.degreeOf 2=1
 · have h₁:=bc2 hp hf hn hd hg hm hz hi hτ hF hg'
   refine le_max_of_le_left (Limit.deF ?_ hu)
   exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 refine le_max_of_le_right (Limit.deI ?_ hu)
 exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
theorem cfG[Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:H.degreeOf 3=2)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:8≤H.totalDegree)(hb':H.totalDegree≤42)(hu:0< idx H)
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
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.bcB abm Gauge aaf
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
def deM(b u a w m d:ℕ):=
 max (c6A u w m+1) (u^2*(a+3)+6*b*m-(2+3*d)*u*m)
def deQ(b u a w m d j:ℕ):=
 let A:=deM b u a w m d
 let W:=c6A u w m
 (slope b u A W (a+3) (w+3)-m*aaK d j A W)^3/(216*volume b u A W^2)
theorem Limit.deP{b u a w m d j r:ℕ}(h:Limit b u d j m a w r)(hu:0<u):
  r≤deQ b u a w m d j:=by
 let W:=c6A u w m
 let A:=deM b u a w m d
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
def deO(b u a w m d:ℕ):=
 max (deQ b u a w m d 2) (deJ b u a w m)
def bF0(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(d:ℕ):Prop:=
 ∀{f:Φ[X]} [Fact (Irreducible f)] {i:ℕ}
  {τ:Three (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
  {F:Three (bcD E f)},f.Monic→ab0 δ f=0 →
  Transcendental (base φ 2) (f.coeff i) →
  (∀j:Fin 3,τ (MvPolynomial.X j)=algebraMap Φ (AdjoinRoot f) (first φ j)) →
  (F≠0∧ ∀Q,τ Q=0↔F∣Q)→F.degreeOf 2=1→d≤F.totalDegree∨(2≤F.totalDegree∧4≤MvPolynomial.weightedTotalDegree Fin.val F)
theorem bGm(hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:0<H.degreeOf 3)(h₁:(H.degreeOf 3+H.degreeOf 3)*(d-1)<H.totalDegree):
  bF0 φ δ d:=by
 intro f _ i τ F hm hz hi hτ hF hx
 have h:=deR hp hf hn hd rfl hg hm hz hi hτ hF hx
 left
 by_contra! he
 exact h₁.not_ge (h.trans (Nat.mul_le_mul_left _ (by omega)))
theorem deT[Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:0<H.degreeOf 3)(hdeep:bF0 φ δ d)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hu:0< idx H)
  (hm:f.Monic)(hz:ab0 δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤deO H.totalDegree (idx H) a w m d:=by
 let τ:=MvPolynomial.aeval (R:=bcD E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=deS hp hf hn rfl hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (bcZ hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=c6S F
 by_cases hg':F.degreeOf 2=1
 · rcases hdeep hm hz hi hτ hF hg' with h₁|h₁
   · refine le_max_of_le_left (Limit.deP ?_ hu)
     exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 h₁ (by omega)
   refine le_max_of_le_right (Limit.deI ?_ hu)
   exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 h₁.1 h₁.2
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 refine le_max_of_le_right (Limit.deI ?_ hu)
 exact c6M hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
theorem deN[Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aaf.aeO φ H d₀ δ)
  (hg:0<H.degreeOf 3)(hdeep:bF0 φ δ d)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb':H.totalDegree≤42)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤afq φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.agQ E δ P k):
  finrank E V≤(l-k)*deO H.totalDegree (idx H) a w (k+1) d:=by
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
   exact deT hp hf hn hd hg hdeep hx hs hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end aaa.aab.bFZ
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
namespace bF8
variable{χ:I→ℕ}{T:Finset K}(τ:bF6 ρ fam D S)
include τ
theorem neX(hc:bF2.bF5 ρ fam T χ n)(hz₀:z∈T)
  (hz:z∈fam.aaR)(hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178276∧(∑i∈J,χ i)≤n ∧
   aeV.Hit (aSW ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (akH (aSW ρ) J*D)
    (131071+D.natDegree) (178276-(131071+D.natDegree)) δ 47205:=by
 obtain⟨J,hJ,akt,hcap⟩:=hc z hz₀
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=aK3 (aTl ρ) hp akt hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.anE
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178276-(131071+D.natDegree)):=by
  omega
 obtain⟨δ,he⟩:=Nat.exists_eq_add_of_le hh
 refine⟨J,δ,hJ,hcap,aTl ρ,by omega,hp,?_,akt,?_,hμ,he.symm,hv,hr⟩
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[akI,hJ]
   omega
 · intro i hi
   rw[Polynomial.eval_mul,(akJ _ _ (aTl ρ) i).mpr hi,zero_mul]
variable{G:ahI k}{η:I→ℕ}{V:Submodule k (ahJ k)}
variable{ε:ℕ}
theorem aS6
  (hh:(ε=1∧H.degreeOf 3≤1)∨(ε=2∧H.degreeOf 3≤5))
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
  (hz:z∈T)(h₀:z∈akt fam jets H)(hr:eval (jets z) (pderiv 3 (toE H))≠0)
  (h₁:47205*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  y∈aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1):=by
 obtain⟨hl,hv⟩:=mem_filter.mp h₀
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,hcap,ctx⟩:=neX τ hη hz hl hμ (aK2.mp hv) (mt aK2.mpr hr)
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
 · exact ctx.nbZ hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
 exact ctx.mVj hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
end bF8
end aaa.aap
end
end
section
/-! Combining the angular ledger with physical trimming. -/
namespace aaa.aap.bnF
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
theorem trimmed
  (hr:finrank E (afq φ l a w (w+1))≤b)
  (htest:ai9.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤afq φ l a w (w+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈afq φ l a w (w+1),h≠0→ P t h)
  (hp:c6Y.dRW φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈ajy φ pin msg μ H D π l a w d n y,
   h∈afq φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>ajy φ pin msg μ H D π l a w d n r
 have hw:Antitone W:=by
  intro i j hij
  exact aLn hij
 have hle (r:ℕ):W r≤afq φ l a w (w+1):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact ahQ φ (ajv (ajl hh.1))
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[ai9.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,ad3⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(ai9.integrate hfin hw hi hpath hc).2.trans ad3
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ _
   letI:=hfin r
   exact Submodule.finrank_mono hu
 intro h hh h₀
 by_contra hn
 exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)
end aaa.aap.bnF
end
section
noncomputable section
namespace aaa.aap.ddL
open adI aab
variable{b u g p i j:ℕ}{row:ai8}
def test(o:aiH)(row:ai8)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (ai8.aaX row b u a w l e p)
  (fun k=>(l-k)*bFZ.dcD b u a w (k+1))
  (ai6.initial a w b u l) l (ai5.last 6 row.q u w)
end aaa.aap.ddL
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 ddL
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
theorem interpolate{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:ajz k)(abw:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree)(hb':H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)(hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,ai8.aaX row H.totalDegree (Raw.index H) a w l e p i y=true ∧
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
 have htest:ai8.aaX row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  exact ai8.aju htest
 refine bnF.trimmed (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    exact ai8.aju hnode
   have hh':=bFZ.degreeBound hφ hr hn hd hg hx hse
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
end
section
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
theorem aPM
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
  (hnode:ai8.aaX row b u₁ a w l e p k n=true)(hd':d≤1096)
  (hsl:∀z∈I₀,∀i' j':ℕ,47205*j'+d*i'≤n →
   row.aaN*j'≤e→h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=dSg hh g hφ hf ok.positive ok.bn4 he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,κ,hμ,hk₀,hk',hτ,hκ,hx,hb,hc',htoll⟩:=ai8.aaZ hnode he' hl ok
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hslant:∀z∈I₀,afy φ (J z) μ τ (algebraMap E Φ (ζ z)) h:=by
  intro z hz i' j' hij
  have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
  have h₂:(d:ℚ)≤κ*μ:=(show(d:ℚ)≤1096 by exact_mod_cast hd').trans hx
  have h₃:κ*(μ*τ)<n+1:=hb.trans_lt (by linarith)
  obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
   h₂ hμ.le h₃ hc' hij
  exact hsl z hz i' j' h₅ h₆
 have hsum:=hSet.fQo hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ f hfx hder hcopies hne=>
   (hSet.points z hzi).aOa (isAlgebraic_algebraMap _) hμ (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[ai8.bn5 row hB,ai8.bn5 row hB,Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
 exact ad3.not_ge (hsum.trans htoll)
end ai6
end aaa.aap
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
namespace bF8
open ddL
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
  (hdg:(toE H).degreeOf 3=2)(hhz:row.aaN=2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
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
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.afN _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.aPM (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact aS6 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz) h1 h2
end bF8
end aaa.aap
end
end
section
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
open ddL
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
def c6x (b u L h n s U r p:ℕ) (row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  ddL.test o row b u a w l e p=true ∧
  aji b u a w l m e r t L h n o.cap s U fee
def a5l (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:ai8),720*m₀+ai5.ajO b u≤720*N ∧
  ai8.anJ b u row∧ajA b u m₀ p 0∧ajA b u m₀ (p+1) 0 ∧
  c6x b u L h n s U r p row∧row.aaN=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 7-10
def bF7 (ρ:K →+* k) (fam:Family) (χ:I→ℕ) (n:ℕ):Prop:=
 ∀(T:Finset K),T⊆fam.aaR→ ∀m<T.card,
  ∃T'⊆T,m≤T'.card∧bF2.bF5 ρ fam T' χ n
theorem cfy (ρ:K →+* k) (fam:Family):bF7 ρ fam (fun _=>0) 0:=by
 intro T hT m hm
 refine⟨T,Subset.rfl,hm.le,?_⟩
 intro z hz
 obtain⟨J,hc,hh⟩:=aTj ρ fam (hT hz)
 exact⟨J,hc,hh,by simp⟩
open ce2.ce0
theorem cfX {P:ce2.ce0.Biv k}
  (hp:Irreducible P) (hd:P.natDegree=1)
  (fit:adI.ajh fam 132178) (ρ:K →+* k):
  bF7 ρ fam (bF2.agree (aSW ρ) (word ρ fam) P) (bF1.height 132178 P):=
 fun _ hT _ hm=>bF2.fRa hp hd fit ρ hT hm
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => ajR (toE H) G jets (akt fam jets H)
theorem c7g
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:bGe (toE H) g.d jets screen (2*max H.totalDegree 8-4) (2*max (Raw.index H) 7-10))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:a5l H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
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
 exact c6I τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
end
