import ProximityPrize.SubmissionLower.FrontJetMid
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.HaltTwelveCore
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace fZ2
set_option Elab.async false
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem nA2(hu:ord x=6)(hm:∀y∈H.support,ord y=6→y.degree≤x.degree+1)
  (hi:Raw.index H=6):aTw (cut x H)≤1:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=kSp 3 _ (kSp 2 _ (kSp 1 _ (kSp 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤6:=(Finset.le_sup (f:=ord) h).trans hi.le
 have he:ord (y+x)=6:=by
  rw[ad8] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[ad8] at he hu
 simp only[Finsupp.add_apply] at he
 rw[map_add Finsupp.degree,adW] at hd
 rw[aei,adW]
 omega
theorem nA3(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤12)(he:x.degree%2=0)(i:ι):
  aGg (pin i)^(min (μ i) 10-(10-(14-x.degree)/2))∣aHn (pin i) (msg i) (cut x H):=by
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn he ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact j7D _ _ hu.le hz hh
   · omega
   · exact j7x _ _ hu.le hz hh
   · omega
   · exact j7r _ _ hu.le hz hh
   · omega
   · exact j7l _ _ hu.le hz hh
   · omega
   · exact j7g _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact j7C _ _ hu.le hz hh
   · omega
   · exact j7w _ _ hu.le hz hh
   · omega
   · exact j7q _ _ hu.le hz hh
   · omega
   · exact j7k _ _ hu.le hz hh
   · omega
   · exact j7f _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact j7G _ _ hu.le hz hh
   · omega
   · exact j7A _ _ hu.le hz hh
   · omega
   · exact j7u _ _ hu.le hz hh
   · omega
   · exact j7o _ _ hu.le hz hh
   · omega
   · exact j7i _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact j7F _ _ hu.le hz hh
   · omega
   · exact j7z _ _ hu.le hz hh
   · omega
   · exact j7t _ _ hu.le hz hh
   · omega
   · exact j7n _ _ hu.le hz hh
   · omega
   · exact j7h _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · omega
   · exact j7B _ _ hu.le hz hh
   · omega
   · exact j7v _ _ hu.le hz hh
   · omega
   · exact j7p _ _ hu.le hz hh
   · omega
   · exact j7j _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact j7E _ _ hu.le hz hh
   · omega
   · exact j7y _ _ hu.le hz hh
   · omega
   · exact j7s _ _ hu.le hz hh
   · omega
   · exact j7m _ _ hu.le hz hh
theorem aVX(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤5)(he:x.degree%2=1)(i:ι):
  aGg (pin i)^(min (μ i) 10-(10-(15-x.degree)/2))∣aHn (pin i) (msg i) (cut x H):=by
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn he ⊢
 unfold cut
 have cases:
  (x 0=0∧x 1=0∧x 2=3∧x 3=0) ∨
  (x 0=0∧x 1=1∧x 2=1∧x 3=1) ∨
  (x 0=0∧x 1=4∧x 2=1∧x 3=0) ∨
  (x 0=1∧x 1=2∧x 2=2∧x 3=0) ∨
  (x 0=2∧x 1=0∧x 2=3∧x 3=0) ∨
  (x 0=1∧x 1=3∧x 2=0∧x 3=1) ∨
  (x 0=2∧x 1=1∧x 2=1∧x 3=1):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩
 · rw[a,b,c,e]
   exact m9e.m9l _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact m9e.m9k _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact m9e.m9j _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact m9e.m9i _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact m9e.m9g _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact m9e.m9h _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact m9e.m9f _ _ hu.le hz hh
theorem nCn(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hd:131071≤d)
  (v:Shape)(hq:ord v=6)(hv:v∈H.support)(hl:v.degree≤5)(hpv:v.degree%2=1)
  (hmax:∀y∈H.support,ord y=6→y.degree≤v.degree):
  1756474≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=j60 hv (by omega)
 have ad3:=hJp hn d
 have hs:=j6Z hq hmax hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(15-v.degree)/2
 let val:=fun i=>min (μ i) 10-(10-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (aVX hp hu ht v hq ht' hl hpv i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 d _ y hy
 unfold R at hv
 interval_cases v.degree<;>omega
end fZ2
end Triple
end aaa.adI
end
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
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
open adH
variable{F G:ahI k}
open adI.Triple.fZ2
theorem nyR{x:Shape}(hn:cut x H≠0)(hs:aTw (cut x H)≤1):
  nCl H (cut x H) x.degree:=by
 obtain⟨hi,hb⟩:=igG hs
 refine⟨aF7.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
 intro P d hp _
 exact(Nat.add_le_add_right (aKZ hp _) _).trans (hJp hn d)
theorem nyX{α β:k}(hs:aTw F≤1)
  (hx:aGg α^m∣aHn α β F)(j:ℕ):
  aGg α^(m-1)∣aHn α β (iter 0 j F):=by
 obtain⟨hr,hb⟩:=igG hs
 by_cases hj:j≤1
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (ny5 hr hx j)
 have hn:iter 0 j F=0:=by
  by_contra hh
  obtain⟨x,hx⟩:=support_nonempty.mpr hh
  have hd:=(le_totalDegree (kSp 0 j hx)).trans hb
  change (x+Finsupp.single (0:Fin 4) j).degree≤1 at hd
  rw[map_add Finsupp.degree] at hd
  simp only[Finsupp.degree_single] at hd
  omega
 rw[hn,map_zero]
 exact dvd_zero _
theorem Trace.nCm(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (ht:bgm.bgp H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (ho:bd5 H%2=1):
  1756474≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+6*(890-D.natDegree):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:bd5 H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 by_cases hsmall:v.degree≤5
 · exact(nCn (aTl ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    v hq hv hsmall ho hm).trans (Nat.le_add_right ..)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn:=j60 hv (by omega)
 have h₃:v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 have h₀:0<v 0:=by
  rw[adW] at ho hsmall
  rw[ad8] at hq
  omega
 let x:=v-Finsupp.single (0:Fin 4) 1
 have hx:x 0+1=v 0∧x 1=v 1∧x 2=v 2∧x 3=v 3:=by
  simp[x,Finsupp.single_apply];omega
 have hd':x.degree+1=v.degree:=by rw[adW,adW];omega
 have hi:ord x=6:=by rw[ad8] at hq ⊢;omega
 have hdiff:pd 0 (cut x H)=cut v H:=by
  unfold cut
  rw[←nzd,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
 have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
 have hs:=nA2 hi (fun y hy he=>(hm y hy he).trans hd'.ge) hu
 have drop:=nA3 hp hu ht x hi (by omega) (by omega) (by omega)
 have short:=τ.short
 have pos:=τ.positive
 have hr:=τ.nyY g hh hu (nyR hn' hs) hn' 10 (10-(14-x.degree)/2) 1
  (by omega) drop (fun i j _=>nyX hs (drop i) j)
 have lo:6≤x.degree:=by omega
 have up:x.degree≤12:=by omega
 interval_cases x.degree<;>omega
end aaa.aap
end
