import ProximityPrize.SubmissionLower.OddOrders107
import ProximityPrize.SubmissionLower.OddGuards107
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 18000000
set_option maxRecDepth 36000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{H:ahI k}
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace fZ2
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
/-- A derivative at maximal weight with a positive zeroth coordinate has no
support when all top terms of that degree omit the zeroth coordinate. -/
theorem nA7{a b c d n:ℕ}(hu:Raw.index H=6)
  (hm:∀y∈H.support,ord y=6→n≤y.degree→y 0=0)
  (h0:0<a)(hw:b+2*c+3*d=6)(hd:n≤a+b+c+d):
  iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0:=by
 by_contra hn
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let v:Shape:=y+Finsupp.single 0 a+Finsupp.single 1 b +
  Finsupp.single 2 c+Finsupp.single 3 d
 have hx:v∈H.support:=kSp 3 _ (kSp 2 _ (kSp 1 _ (kSp 0 _ hy)))
 have hl:ord v≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 have he:ord v=6:=by
  rw[ad8] at hl ⊢
  simp[v,Finsupp.single_apply] at hl ⊢
  omega
 have hd':n≤v.degree:=by
  rw[adW]
  simp[v,Finsupp.single_apply]
  omega
 have hv:=hm v hx he hd'
 simp[v,Finsupp.single_apply] at hv
 omega
theorem nA6(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hs:x.degree≤6)
  (he:x.degree%2=0)(h0:x 0=0)
  (hm:∀y∈H.support,ord y=6→x.degree≤y.degree→y 0=0)(i:ι):
  aGg (pin i)^(min (μ i) 10-(10-(16-x.degree)/2))∣aHn (pin i) (msg i) (cut x H):=by
 have hz:=j7N ht
 have hd:=adW x
 rw[ad8] at hx
 have cases:(x 1=2∧x 2=2∧x 3=0)∨(x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · have h0222:=nA7 (a:=1) (b:=0) (c:=3) (d:=0) hu hm Dp Dp (by omega)
   have h0123:=nA7 (a:=1) (b:=1) (c:=1) (d:=1) hu hm Dp Dp (by omega)
   rw[adW,cut,h0,a,b,c]
   simp only[nzd,kSm] at h0222 h0123 ⊢
   exact j7L _ _ hu.le hz h0222 h0123 (hp i).divides
 · have h0123:=nA7 (a:=1) (b:=1) (c:=1) (d:=1) hu hm Dp Dp (by omega)
   rw[adW,cut,h0,a,b,c]
   simp only[nzd,kSm] at h0123 ⊢
   exact j7K _ _ hu.le hz h0123 (hp i).divides
 · have h000222:=nA7 (a:=3) (b:=0) (c:=3) (d:=0) hu hm Dp Dp (by omega)
   have h000123:=nA7 (a:=3) (b:=1) (c:=1) (d:=1) hu hm Dp Dp (by omega)
   have h011112:=nA7 (a:=1) (b:=4) (c:=1) (d:=0) hu hm Dp Dp (by omega)
   rw[adW,cut,h0,a,b,c]
   simp only[nzd,kSm] at h000222 h000123 h011112 ⊢
   exact j7J _ _ hu.le hz h000222 h000123 h011112 (hp i).divides
theorem plusBudget8'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=0)(hd:0<h)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,aGg (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1572860+4*h≤(∑i,(8-μ i))+altitude (131071+h) H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:bd5 H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn (131071+h)
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 by_cases hl:11≤v.degree
 · have hbase:=Nat.mul_le_mul_right (131071+h) (show 12≤v.degree by omega)
   omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 (131071+h) _ y hy
 unfold R at hv
 have hlow:4≤v.degree:=by
  have hdeg:=adW v
  rw[ad8] at hq
  omega
 have hup:v.degree≤10:=by omega
 interval_cases v.degree<;>omega
set_option maxHeartbeats 8000000 in
theorem plusReserve8'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=0)(hd:0<h):
  1572860+4*h≤(∑i,(8-μ i))+altitude (131071+h) H:=by
 apply plusBudget8' hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn ⊢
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
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact f4Y _ _ hu.le hz hh
   · exact kTy _ _ hu.le hz hh
   · exact kTs _ _ hu.le hz hh
   · exact f4X _ _ hu.le hz hh
   · exact kTh _ _ hu.le hz hh
   · exact f4W _ _ hu.le hz hh
   · exact kS7 _ _ hu.le hz hh
   · exact kS3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kTD _ _ hu.le hz hh
   · exact kTx _ _ hu.le hz hh
   · exact kTr _ _ hu.le hz hh
   · exact kTm _ _ hu.le hz hh
   · exact kTg _ _ hu.le hz hh
   · exact kTb _ _ hu.le hz hh
   · exact kS6 _ _ hu.le hz hh
   · exact kS2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kTC _ _ hu.le hz hh
   · exact kTw _ _ hu.le hz hh
   · exact kTq _ _ hu.le hz hh
   · exact kTl _ _ hu.le hz hh
   · exact kTf _ _ hu.le hz hh
   · exact kTa _ _ hu.le hz hh
   · exact kS5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kTB _ _ hu.le hz hh
   · exact kTv _ _ hu.le hz hh
   · exact kTp _ _ hu.le hz hh
   · exact kTk _ _ hu.le hz hh
   · exact kTe _ _ hu.le hz hh
   · exact kS9 _ _ hu.le hz hh
   · exact kS4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kTA _ _ hu.le hz hh
   · exact kTu _ _ hu.le hz hh
   · exact kTo _ _ hu.le hz hh
   · exact kTj _ _ hu.le hz hh
   · exact kTd _ _ hu.le hz hh
   · exact kS8 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact kTz _ _ hu.le hz hh
   · exact kTt _ _ hu.le hz hh
   · exact kTn _ _ hu.le hz hh
   · exact kTi _ _ hu.le hz hh
   · exact kTc _ _ hu.le hz hh
theorem plusBudget9'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=1)(hd:0<h)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,aGg (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1703933+3*h≤(∑i,(9-μ i))+altitude (131071+h) H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:bd5 H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn (131071+h)
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 by_cases hl:12≤v.degree
 · have hbase:=Nat.mul_le_mul_right (131071+h) (show 13≤v.degree by omega)
   omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 (131071+h) _ y hy
 unfold R at hv
 have hlow:3≤v.degree:=by
  have hdeg:=adW v
  rw[ad8] at hq
  omega
 have hup:v.degree≤11:=by omega
 interval_cases v.degree<;>omega
set_option maxHeartbeats 8000000 in
theorem plusReserve9'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=1)(hd:0<h):
  1703933+3*h≤(∑i,(9-μ i))+altitude (131071+h) H:=by
 apply plusBudget9' hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn ⊢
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
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact kUo _ _ hu.le hz hh
   · exact kUi _ _ hu.le hz hh
   · exact kUc _ _ hu.le hz hh
   · exact kT6 _ _ hu.le hz hh
   · exact kT0 _ _ hu.le hz hh
   · exact kTU _ _ hu.le hz hh
   · exact kTO _ _ hu.le hz hh
   · exact kTJ _ _ hu.le hz hh
   · exact kTF _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact kUn _ _ hu.le hz hh
   · exact kUh _ _ hu.le hz hh
   · exact kUb _ _ hu.le hz hh
   · exact kT5 _ _ hu.le hz hh
   · exact kTZ _ _ hu.le hz hh
   · exact kTT _ _ hu.le hz hh
   · exact kTN _ _ hu.le hz hh
   · exact kTI _ _ hu.le hz hh
   · exact kTE _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kUm _ _ hu.le hz hh
   · exact kUg _ _ hu.le hz hh
   · exact kUa _ _ hu.le hz hh
   · exact kT4 _ _ hu.le hz hh
   · exact kTY _ _ hu.le hz hh
   · exact kTS _ _ hu.le hz hh
   · exact kTM _ _ hu.le hz hh
   · exact kTH _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kUl _ _ hu.le hz hh
   · exact kUf _ _ hu.le hz hh
   · exact kT9 _ _ hu.le hz hh
   · exact kT3 _ _ hu.le hz hh
   · exact kTX _ _ hu.le hz hh
   · exact kTR _ _ hu.le hz hh
   · exact kTL _ _ hu.le hz hh
   · exact kTG _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kUk _ _ hu.le hz hh
   · exact kUe _ _ hu.le hz hh
   · exact kT8 _ _ hu.le hz hh
   · exact kT2 _ _ hu.le hz hh
   · exact kTW _ _ hu.le hz hh
   · exact kTQ _ _ hu.le hz hh
   · exact kTK _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kUj _ _ hu.le hz hh
   · exact kUd _ _ hu.le hz hh
   · exact kT7 _ _ hu.le hz hh
   · exact kT1 _ _ hu.le hz hh
   · exact kTV _ _ hu.le hz hh
   · exact kTP _ _ hu.le hz hh
theorem nA5(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hu:Raw.index H=6)(v:Shape)(hq:ord v=6)(hv:v∈H.support)
  (hl:v.degree≤12)(hmax:∀y∈H.support,ord y=6→y.degree≤v.degree)
  (d R:ℕ)(hr:R≤10)
  (drop:∀i,aGg (pin i)^(min (μ i) 10-(10-R))∣aHn (pin i) (msg i) (cut v H)):
  R*262144+v.degree*d≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=j60 hv (by omega)
 have ad3:=hJp hn d
 have hs:=j6Z hq hmax hu
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let val:=fun i=>min (μ i) 10-(10-R)
 have hroots:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val;omega)
 have he:=Raw.af6 d _ y hy
 have haux:=hroots.trans ((Nat.le_add_right _ _).trans he)
 apply(Nat.add_le_add_right hv _).trans
 rw[Nat.add_assoc]
 exact add_le_add le_rfl ((Nat.add_le_add_right haux _).trans ad3)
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
theorem Trace.nA4(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (ht:bgm.bgp H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (ho:bd5 H%2=0):
  1842120≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+8*(890-D.natDegree):=by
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
 have short:=τ.short
 have pos:=τ.positive
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have h₃:v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 by_cases abw:8≤v.degree
 · have hr:=nA5 (μ:=μ) (msg:=word ρ fam) (aTl ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((14-v.degree)/2) (by omega) (nA3 hp hu ht v hq h₃ hl ho)
   interval_cases v.degree<;>omega
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=j60 hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←bgm.aem]
    exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[adW,adW];omega
   have hi:ord x=6:=by rw[ad8] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←nzd,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=nA2 hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have drop:=aVX hp hu ht x hi (by omega) (by omega) (by omega)
   have hr:=τ.nyY g hh hu (nyR hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>nyX hs (drop i) j)
   have up:x.degree≤5:=by omega
   interval_cases x.degree<;>omega
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hr:=nA5 (μ:=μ) (msg:=word ρ fam) (aTl ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (nA6 hp hu ht v hq h₃ (by omega) ho hv0 hpure)
 interval_cases v.degree<;>omega
end aaa.aap
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : ahI k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open aaa.adH
namespace fZ2
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem nzN (hi : Raw.index H = 6) (hu : ord x=6)
    (hm : ∀ y∈H.support, ord y=6 → y.degree≤r+x.degree)
    (hn : cut x H ≠ 0) (d : ℕ) :
    ∃ P : Polynomial (Polynomial k), Odd.lift P = cut x H ∧ P ≠ 0 ∧ P.natDegree≤r ∧
      Odd.height d P + d*x.degree ≤ altitude d H := by
  have hs (y : Shape) (hy : y∈(cut x H).support) : y=Finsupp.single 0 (y 0) ∧ y.degree≤r := by
    unfold cut at hy
    have hv := kSp 3 _ (kSp 2 _ (kSp 1 _ (kSp 0 _ hy)))
    rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
        + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at hv
    have hl : ord (y+x) ≤ 6 := (Finset.le_sup (f:=ord) hv).trans hi.le
    have he : ord (y+x)=6 ∧ y 1=0 ∧ y 2=0 ∧ y 3=0 := by
      rw [ad8] at hu hl ⊢
      simp only [Finsupp.add_apply] at hl ⊢
      omega
    have hd := hm _ hv he.1
    rw [map_add Finsupp.degree] at hd
    refine ⟨?_,by omega⟩
    ext i
    fin_cases i <;> simp [he.2.1,he.2.2.1,he.2.2.2]
  obtain ⟨P,hp⟩ := Odd.nAt (G:=cut x H) (fun y hy => (hs y hy).1)
  have hp' : P≠0 := by intro he;exact hn (hp.symm.trans (by simp [he,Odd.lift]))
  have hy (i : ℕ) (hc : P.coeff i ≠ 0) : Finsupp.single 0 i ∈ (cut x H).support := by
    rwa [MvPolynomial.mem_support_iff,←hp,Odd.dSM]
  refine ⟨P,hp,hp',?_,?_⟩
  · simpa using (hs _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).2
  have hv : Odd.height d P ≤ altitude d (cut x H) := by
    refine Odd.nAv hp' fun i hc => ?_
    have hx := Raw.af6 d _ _ (hy i hc)
    rwa [←hp,Odd.dSM,Finsupp.degree_single,hp] at hx
  rw [Nat.mul_comm d]
  exact (Nat.add_le_add_right hv _).trans (hJp hn d)

theorem nCo (α β : k) :
    eval (0:Fin 4 → Polynomial k) (aHn α β (xx 0)) = Polynomial.C β := by
  simp [aHp,aGe]

theorem nzn {P : Polynomial (Polynomial k)} (hp : Odd.lift P=F) (hj : j≤10)
    (h : aGg α^m ∣ aHn α β (iter 0 j F)) :
    (Polynomial.X-Polynomial.C α)^m ∣ (Polynomial.taylor (Polynomial.C β) P).coeff j := by
  rw [←hp] at h
  exact Odd.nCG (nCo α β) hj h

def nyS (a b c : ℕ) : Shape := Finsupp.equivFunOnFinite.symm ![0,a,b,c]

theorem nyU (a b c : ℕ) : ord (nyS a b c) = a+2*b+3*c := by
  rw [ad8] <;> rfl

theorem moj (a b c : ℕ) : (nyS a b c).degree = a+b+c := by
  rw [adW]
  change 0+a+b+c = a+b+c
  rw [Nat.zero_add]

theorem nyT (a b c : ℕ) (H : ahI k) :
    cut (nyS a b c) H = iter 1 a (iter 2 b (iter 3 c H)) := by
  have h0 : nyS a b c 0 = 0 := rfl
  have h1 : nyS a b c 1 = a := rfl
  have h2 : nyS a b c 2 = b := rfl
  have h3 : nyS a b c 3 = c := rfl
  rw [cut,h0,kSm,h1,h2,h3]

theorem nCp (n : ℕ) : iter 0 n (0 : ahI k) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nzd,ih,map_zero]

theorem nC4 (hi : Raw.index H=6) (ht : bgm.bgp H≤1)
    (hs : aTw H≤16 ∨ H.totalDegree≤12) (hb : H.totalDegree≤13)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (ho : bd5 H%2=1) : bd5 H≤11 := by
  have h₁ : bd5 H ≤ 12 := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have h₃ : x 3≤1 := by
      rw [←bgm.aem]
      exact (Finset.le_sup (f:=Finsupp.weight bgm.tag) hx).trans ht
    have hd : x.degree≤13 := (le_totalDegree hx).trans hb
    have hn := j60 hx (by omega)
    rcases hs with hs|hs
    swap
    · exact (le_totalDegree hx).trans hs
    have hl := (Finset.le_sup (f:=Finsupp.weight slope) hx).trans hs
    rw [aei] at hl
    by_contra! hu
    rw [ad8] at he
    rw [adW] at hu hl
    have hs : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨ (x 1=1 ∧ x 2=1 ∧ x 3=1) := by omega
    apply hn
    unfold cut
    rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw [a,b,c]
      change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
      rw [h222]
      exact nCp _
    rw [a,b,c]
    change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0
    rw [h123]
    exact nCp _
  omega

section EvenSummit
variable (α β : k)
local notation "T" => aHn α β
local notation "z" => aGg α
theorem nCD (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤8) :
    z^(aaa.Odd.nBe m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  by_cases he : j≤7
  · exact nBf α β hi ht h222 h123 h j he
  rw [show j=8 by omega, show aaa.Odd.nBe m 8=min m 10-9 by unfold aaa.Odd.nBe;omega]
  exact j7h α β hi ht h

theorem nCE (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤8) :
    z^(aaa.Odd.nBe m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  by_cases he : j≤7
  · exact nBg α β hi ht h222 h123 h j he
  rw [show j=8 by omega, show aaa.Odd.nBe m 8=min m 10-9 by unfold aaa.Odd.nBe;omega]
  exact j7i α β hi ht h

end EvenSummit

section QuadContact
theorem nC3 (hu : Raw.index H=6) (hpair : adH.aeA H=3)
    (hb : H.totalDegree≤13) : pd 2 (pd 2 (pd 2 H))≠0 := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight aag.tag)
  have hp : Finsupp.weight aag.tag x=3 := he.symm.trans hpair
  rw [aag.aem] at hp
  have hq : ord x≤6 := (Finset.le_sup (f:=ord) hx).trans hu.le
  have hv := j60 hx ((le_totalDegree hx).trans (show H.totalDegree≤16 by omega))
  rw [ad8] at hq
  unfold cut at hv
  rw [show x 3=0 by omega,show x 2=3 by omega,show x 1=0 by omega] at hv
  intro hz
  apply hv
  change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
  rw [hz]
  exact nCp _

variable (α β : k)
local notation "T" => aHn α β
local notation "z" => aGg α
theorem hNy (hi : Raw.index H≤6) (h : z^m ∣ T H) :
    z^(m-3) ∣ T (pd 2 (pd 2 (pd 2 H))) := by
  apply aHI (m:=m) (w:=3)
  apply f46 (f45 (n:=8) (by decide) (by decide))
  have eq : (8:ahI k)*(z^3*T (pd 2 (pd 2 (pd 2 H)))) =
      pd 2 (pd 2 (pd 2 (T H))) - 3*z*pd 1 (pd 2 (pd 2 (T H))) +
      3*z^2*pd 1 (pd 1 (pd 2 (T H))) - z^3*pd 1 (pd 1 (pd 1 (T H))) := by
    simp only [f41,f42,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,nBk,nBl,nBm,nBn,nBo,nBp,nBj hi,gone (i:=2) (lt_of_le_of_lt (f4Z 3 (f4Z 3 hi)) (by decide)),gone (i:=3) (lt_of_le_of_lt (f4Z 3 (f4Z 3 hi)) (by decide))]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_sub (dvd_add (dvd_sub (aJE 2 (aJE 2 (aJE 2 h))) (dvd_mul_of_dvd_right (aJE 1 (aJE 2 (aJE 2 h))) _)) (dvd_mul_of_dvd_right (aJE 1 (aJE 1 (aJE 2 h))) _)) (dvd_mul_of_dvd_right (aJE 1 (aJE 1 (aJE 1 h))) _)

theorem nCR (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [] True.intro 7 4 80 ⟨2,0,3,0⟩
  [6291616,21037185,86056995,125837378,86114402,42139715] (by decide+kernel)

theorem nCO (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 10 6 160 ⟨3,0,3,0⟩
  [6291648,65028100,52633605,50397345,251666530,377626660,316801154,505487427,50659365,503513187,316932164] (by decide+kernel)

theorem nCU (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 8 5 80 ⟨3,0,3,0⟩
  [25305093,14680225,128000036,62980226,125837379,27525157,170000483,126025796] (by decide+kernel)

theorem nCX (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [] True.intro 9 6 280 ⟨4,0,3,0⟩
  [146939910,17104903,90177698,530653221,440467587,266600486,440410180,1029832804,881000517] (by decide+kernel)

theorem nCQ (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [] True.intro 7 5 280 ⟨4,0,3,0⟩
  [90251270,19136519,176168997,148897923,205717542,440467556,530710597] (by decide+kernel)

theorem nCN (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [] True.intro 10 7 112 ⟨5,0,3,0⟩
  [75636743,21299208,60817571,237051942,212074535,176169029,293666948,648151141,587399238] (by decide+kernel)

theorem nCT (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [] True.intro 8 6 224 ⟨5,0,3,0⟩
  [69279751,35913736,117448742,268632103,148897924,469827685,589430854] (by decide+kernel)

theorem nCW (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) :=
 sixEarned α β hi h [] True.intro 9 7 672 ⟨6,0,3,0⟩
  [190914568,174325769,301998119,1132658728,530579589,2267152455,1761673318] (by decide+kernel)

theorem nCP (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) :=
 sixEarned α β hi h [] True.intro 7 6 112 ⟨6,0,3,0⟩
  [58728456,90308648,125894727,60817510] (by decide+kernel)

theorem nCM (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) :=
 sixEarned α β hi h [] True.intro 10 8 192 ⟨7,0,3,0⟩
  [52502537,73662474,75505704,419627049,794951752,178258054,604045415] (by decide+kernel)

theorem nCS (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) :=
 sixEarned α β hi h [] True.intro 8 7 96 ⟨7,0,3,0⟩
  [50339849,86114345,113311816,52428903] (by decide+kernel)

theorem nCV (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) :=
 sixEarned α β hi h [] True.intro 9 8 120 ⟨8,0,3,0⟩
  [62922762,115474474,146866249,65011816] (by decide+kernel)

theorem nCL (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) :=
 sixEarned α β hi h [] True.intro 10 9 440 ⟨9,0,3,0⟩
  [230694923,442630187,553713738,232783977] (by decide+kernel)

theorem nCY (hi : Raw.index H≤6)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(aaa.Odd.nBd m j) ∣ T (iter 0 j (pd 2 (pd 2 (pd 2 H)))) := by
  have hbase := hNy α β hi h
  have hidx : Raw.index (pd 2 (pd 2 (pd 2 H)))≤0 :=
    f4Z 2 (f4Z 2 (f4Z 2 hi))
  unfold aaa.Odd.nBd
  interval_cases j
  · have hv := (nBq (nBq (nBq (aaa.aap.ny5 hidx hbase 0) (nB8 α β hi h)) (nBQ α β hi h)) (nBG α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 0 (0,0) [(5,2),(3,1),(1,0)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (aaa.aap.ny5 hidx hbase 1) (nCi α β hi h)) (nBW α β hi h)) (nBI α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 1 (0,1) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (aaa.aap.ny5 hidx hbase 2) (nCR α β hi h)) (nB4 α β hi h)) (nBM α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 2 (0,2) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (nCO α β hi h) (nCU α β hi h)) (nCe α β hi h)) (nBS α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 3 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nCX α β hi h) (nCQ α β hi h)) (nB0 α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 4 (9,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nCN α β hi h) (nCT α β hi h)) (nCa α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 5 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (nBq (nCW α β hi h) (nCP α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 6 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (nBq (nCM α β hi h) (nCS α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 7 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (nCV α β hi h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 8 (9,8) [] (by decide +kernel))).trans hv
  · have hv := (nCL α β hi h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 9 (10,9) [] (by decide +kernel))).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

end QuadContact

theorem nCx (hp : ∀ i,ajj (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : bgm.bgp H≤1)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h1113 : pd 1 (pd 1 (pd 1 (pd 3 H)))=0) (h1122 : pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hn : x.degree≤11) (he : x.degree%2=1)
    (hne : cut x H ≠ 0) (i : ι) :
    aGg (pin i)^(min (μ i) 10-(10-(15-x.degree)/2)) ∣ aHn (pin i) (msg i) (cut x H) := by
  by_cases hs : x.degree≤5
  · exact aVX hp hu ht x hx h₃ hs he i
  have hz := j7N ht
  have hh := (hp i).divides
  rw [ad8] at hx
  rw [adW] at hn he hs ⊢
  unfold cut at hne ⊢
  have cases := aaa.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0; rw [h222]; exact nCp _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0; rw [h123]; exact nCp _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 2 (pd 2 H)))) = 0; rw [h1122]; exact nCp _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 3 H)))) = 0; rw [h1113]; exact nCp _))
  · rw [a,b,c] at hn he hs ⊢
    have hv : x 0=2 ∨ x 0=4 ∨ x 0=6 := by omega
    rcases hv with hv|hv|hv <;> rw [hv]
    · exact nBx _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nBt _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nBr _ _ hu.le hz h222 h123 h1113 h1122 hh
  · rw [a,b,c] at hn he hs ⊢
    have hv : x 0=1 ∨ x 0=3 ∨ x 0=5 := by omega
    rcases hv with hv|hv|hv <;> rw [hv]
    · exact nBy _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nBu _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nBs _ _ hu.le hz h222 h123 h1113 h1122 hh

theorem nC2 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,ajj (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : bgm.bgp H≤1) (hd : 131071≤d)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h1113 : pd 1 (pd 1 (pd 1 (pd 3 H)))=0) (h1122 : pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
    (v : Shape) (hq : ord v=6) (hv : v∈H.support) (hl : v.degree≤11) (hpv : v.degree%2=1)
    (hmax : ∀ y∈H.support, ord y=6 → y.degree≤v.degree) :
    1830350 ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn := j60 hv (by omega)
  have ad3 := hJp hn d
  have hs := j6Z hq hmax hu
  have hh := Nat.mul_le_mul_left v.degree hd
  have ht' : v 3≤1 := by
    rw [←bgm.aem]
    exact (Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (15-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    aIm.mp (j7M hs (nCx hp hu ht h222 h123 h1113 h1122 v hq ht' hl hpv hn i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.af6 d _ y hy
  unfold R at hv
  interval_cases v.degree <;> omega

end fZ2
end Triple
end aaa.adI
end

noncomputable section
namespace aaa.aap

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : ahI k} {D : Polynomial k} {S : ajz k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam

open aaa.adI.Triple


local notation "pd" => MvPolynomial.pderiv



open adH
variable {F G : ahI k}

open adI.Triple.fZ2

theorem Trace.nzr (τ : Trace ρ fam D S) :
    Odd.nyO (aSW ρ) (word ρ fam) (131071+D.natDegree) 178276 := by
  refine ⟨IRSProfile.card_index,?_,?_⟩
  · intro U V hv
    obtain ⟨z,hz,y,hy,hzy⟩ := fam.pair
    have hex : ∃ a∈fam.aaR, U+V*((fam.g a).map ρ) ≠ 0 := by
      by_contra! he
      have hp := add_left_cancel ((he z hz).trans (he y hy).symm)
      exact fam.distinct hz hy hzy (Polynomial.map_injective ρ ρ.injective (mul_left_cancel₀ hv hp))
    obtain ⟨a,ha,hne⟩ := hex
    obtain ⟨J,hJ,akt⟩ := aTj ρ fam ha
    exact ⟨_,J,(Polynomial.natDegree_map_le ..).trans (τ.fits _ ha),hJ,akt,hne⟩
  intro P m hn hd
  exact aLh (J:=univ) (μ:=m) (aTl ρ) hn (fun i _ => hd i)

private theorem nC8 {n l p q a b : ℕ}
    (h : 1830350 ≤ n+(l+p)+22*((131071+b)-(131071+a))) :
    1830350 ≤ n+(l+max p (13081+q))+22*(b-a) := by
  rw [Nat.add_sub_add_left] at h
  omega

private theorem nC9 {n l p q a b : ℕ}
    (h : 1817269 ≤ n+(l+q)+22*((131071+b)-(131071+a))) :
    1830350 ≤ n+(l+max p (13081+q))+22*(b-a) := by
  rw [Nat.add_sub_add_left] at h
  omega

private theorem nDa {n l p q a b : ℕ}
    (h : 1830350 ≤ n+l) :
    1830350 ≤ n+(l+max p (13081+q))+22*(b-a) := by omega

theorem Trace.nCZ (τ : Trace ρ fam D S) (hu : Raw.index H=6)
    (hpair : adH.aeA H=3) (hb : H.totalDegree≤13)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (hD : D.natDegree≤890) :
    let level22 : ℕ := altitude (131071+D.natDegree) H
    2914542 ≤ (∑ i,(10-μ i)) + (level22+(632*level22+999)/1000) + 22*(890-D.natDegree) := by
  intro level22
  have hx : ord (nyS 0 3 0)=6 := by rw [nyU] <;> decide
  have hl : (nyS 0 3 0).degree=3 := by rw [moj] <;> decide
  have hn : cut (nyS 0 3 0) H ≠ 0 := by
    rw [nyT]
    exact nC3 hu hpair hb
  have hmax (y : Shape) (hy : y∈H.support) (_ : ord y=6) :
      y.degree≤10+(nyS 0 3 0).degree := by
    rw [hl]
    exact (le_totalDegree hy).trans hb
  obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
  rw [hl] at hm
  have hv (i : I) (j : ℕ) (hj : j≤10) :
      aGg (aSW ρ i)^(Odd.nBd (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut (nyS 0 3 0) H)) := by
    rw [nyT]
    exact nCY _ _ hu.le (hp i).divides j hj
  have hh := Odd.nz6 τ.nzr (by omega) Odd.nzF hn' hr Odd.ny1
    (μ:=μ) (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
  change 233203302400 + 163200*((131071+D.natDegree)*(10+3)) ≤ 221716508800 +
    163200*(altitude (131071+D.natDegree) H) + 100000*∑ i,(10-μ i) at hh
  dsimp [level22]
  omega

private theorem nCy {p n h t : ℕ} (hl : 5≤t) (hu : t≤11) (ho : t%2=1)
    (hr : (10-(10-(15-t)/2))*178276+(10-(10-(15-t)/2)-1)*83868+
      t*(131071+h) ≤ p+n) :
    1885534 ≤ p+(n+(632*(n-1558000)+999)/1000)+22*(890-h) := by
  have hf : 1885534 ≤ p+n+22*(890-h) := by interval_cases t <;> omega
  exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

private theorem nCC {p n h t : ℕ} (hu : t≤6) (ho : t%2=0)
    (hr : (16-t)/2*262144+t*(131071+h) ≤ p+n) :
    1885534 ≤ p+(n+(632*(n-1558000)+999)/1000)+22*(890-h) := by
  have hf : 1885534 ≤ p+n+22*(890-h) := by interval_cases t <;> omega
  exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

theorem Trace.nCz (τ : Trace ρ fam D S) (g : bgO ρ fam R E)
    (hh : aTz fam jets R H) (hu : Raw.index H=6)
    (ht : bgm.bgp H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (ho : bd5 H%2=0) (hD : D.natDegree≤890) :
    let level17 : ℕ := altitude (131071+D.natDegree) H
    1885534 ≤ (∑ i,(10-μ i)) + (level17+(632*(level17-1558000)+999)/1000) +
      22*(890-D.natDegree) := by
  intro level17
  have hz := j7N ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → aGg (aSW ρ i)^(Odd.nBd (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1885534 ≤ (∑ i,(10-μ i)) + (level17+(632*(level17-1558000)+999)/1000) +
        22*(890-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.nCA τ.nzr (by omega) hn' hr
      (μ:=μ) (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
    rw [show 22*(131961-(131071+D.natDegree))=22*(890-D.natDegree) by omega] at hc
    exact hc
  have via4 (x : Shape) (hx : ord x=6) (hl : x.degree=4) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤8+x.degree)
      (hv : ∀ i j, j≤8 → aGg (aSW ρ i)^(Odd.nBe (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1885534 ≤ (∑ i,(10-μ i)) + (level17+(632*(level17-1558000)+999)/1000) +
        22*(890-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.nCB τ.nzr (by omega) hn' hr
      (μ:=μ) (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
    rw [show 22*(131961-(131071+D.natDegree))=22*(890-D.natDegree) by omega] at hc
    exact hc
  by_cases h222 : (pd 2 (pd 2 (pd 2 H)))=0
  swap
  · refine via3 (nyS 0 3 0) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h222
    · intro y hy he
      rw [moj]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [nyT]
    exact nBi _ _ hu.le hz (hp i).divides j hj
  by_cases h123 : (pd 1 (pd 2 (pd 3 H)))=0
  swap
  · refine via3 (nyS 1 1 1) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h123
    · intro y hy he
      rw [moj]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [nyT]
    exact nBh _ _ hu.le hz (hp i).divides j hj
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : bd5 H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hl : v.degree≤12 := by omega
  have hh₀ : bd5 H≤12 := by rw [hs₁];exact hl
  by_cases h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0
  swap
  · refine via4 (nyS 3 0 1) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h1113
    · intro y hy he
      rw [moj]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [nyT]
    exact nCD _ _ hu.le hz h222 h123 (hp i).divides j hj
  by_cases h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0
  swap
  · refine via4 (nyS 2 2 0) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h1122
    · intro y hy he
      rw [moj]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [nyT]
    exact nCE _ _ hu.le hz h222 h123 (hp i).divides j hj
  have h₃ : v 3≤1 := by
    rw [←bgm.aem]
    exact (Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
  by_cases hex : ∃ w∈H.support, ord w=6 ∧ w.degree=v.degree ∧ 0<w 0
  · obtain ⟨w,hw,hwq,hwdeg,hw₀⟩ := hex
    have hn := j60 hw (by omega)
    have hw₃ : w 3≤1 := by
      rw [←bgm.aem]
      exact (Finset.le_sup (f:=Finsupp.weight bgm.tag) hw).trans ht
    let x := w-Finsupp.single (0:Fin 4) 1
    have hx : x 0+1=w 0 ∧ x 1=w 1 ∧ x 2=w 2 ∧ x 3=w 3 := by
      simp [x,Finsupp.single_apply];omega
    have hd' : x.degree+1=w.degree := by rw [adW,adW];omega
    have hi : ord x=6 := by rw [ad8] at hwq ⊢;omega
    have hdiff : pd 0 (cut x H)=cut w H := by
      unfold cut
      rw [←nzd,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    have hn' : cut x H≠0 := fun hz => hn (by rw [←hdiff,hz,map_zero])
    have hs := nA2 hi (fun y hy he => (hm y hy he).trans (by omega)) hu
    have hlo : 5≤x.degree := by
      by_contra! hhx
      have hodd : x.degree%2=1 := by omega
      rw [adW] at hhx hodd
      rw [ad8] at hi
      have hvx : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨ (x 1=1 ∧ x 2=1 ∧ x 3=1) := by omega
      apply hn'
      unfold cut
      rcases hvx with ⟨a,b,c⟩|⟨a,b,c⟩
      · rw [a,b,c]
        change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
        rw [h222]
        exact nCp _
      rw [a,b,c]
      change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0
      rw [h123]
      exact nCp _
    have drop := nCx hp hu ht h222 h123 h1113 h1122 x hi (by omega) (by omega) (by omega) hn'
    have hr := τ.nyY g hh hu (nyR hn' hs) hn' 10 (10-(15-x.degree)/2) 1
      (by omega) drop (fun i j _ => nyX hs (drop i) j)
    exact nCy (t:=x.degree) hlo (by omega) (by omega) hr
  have hpure : ∀ y∈H.support, ord y=6 → v.degree≤y.degree → y 0=0 := by
    intro y hy he hy'
    by_contra hne
    exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
  have hv0 := hpure v hv hq le_rfl
  have hsmall : v.degree≤6 := by rw [adW];rw [ad8] at hq;omega
  have hr := nA5 (μ:=μ) (msg:=word ρ fam) (aTl ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((16-v.degree)/2) (by omega) (nA6 hp hu ht v hq h₃ hsmall ho hv0 hpure)
  exact nCC hsmall ho hr

theorem Trace.nCJ (τ : Trace ρ fam D S) (g : bgO ρ fam R E)
    (hh : aTz fam jets R H) (hu : Raw.index H=6)
    (ht : bgm.bgp H≤1) (hpair : adH.aeA H=3) (hb : H.totalDegree≤13)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (ho : bd5 H%2=1) (hD : D.natDegree≤890) :
    let nCF : ℕ := altitude (131071+D.natDegree) H
    1804140 ≤ (∑ i,(10-μ i)) + (nCF+(nCF-1787000+1)/2) +
      22*(890-D.natDegree) := by
  intro nCF
  have hz := j7N ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → aGg (aSW ρ i)^(Odd.nBd (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1804140 ≤ (∑ i,(10-μ i)) + (nCF+(nCF-1787000+1)/2) +
        22*(890-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.nC6 (H:=890) (h:=D.natDegree) τ.nzr (by decide) hD
      hn' hr (μ:=μ)
      (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
    exact hc
  have h222 := nC3 hu hpair hb
  refine via3 (nyS 0 3 0) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
  · rw [nyT]
    exact h222
  · intro y hy he
    rw [moj]
    exact (le_totalDegree hy).trans hb
  intro i j hj
  rw [nyT]
  exact nBi _ _ hu.le hz (hp i).divides j hj

theorem Trace.nCI (τ : Trace ρ fam D S) (g : bgO ρ fam R E)
    (hh : aTz fam jets R H) (hu : Raw.index H=6)
    (ht : bgm.bgp H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (ho : bd5 H%2=1) (hs : aTw H≤16 ∨ H.totalDegree≤12) (hD : D.natDegree≤890) :
    let level15 : ℕ := altitude (131071+D.natDegree) H
    1803311 ≤ (∑ i,(10-μ i)) + (level15+(level15-1782000+2)/3) +
      22*(890-D.natDegree) := by
  intro level15
  have hz := j7N ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → aGg (aSW ρ i)^(Odd.nBd (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1803311 ≤ (∑ i,(10-μ i)) + (level15+(level15-1782000+2)/3) +
        22*(890-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.nC6 (H:=890) (h:=D.natDegree) τ.nzr (by decide) hD
      hn' hr (μ:=μ)
      (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
    exact Odd.nCH (n:=level15) (w:=890-D.natDegree) hc
  have via4 (x : Shape) (hx : ord x=6) (hl : x.degree=4) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤7+x.degree)
      (hv : ∀ i j, j≤7 → aGg (aSW ρ i)^(Odd.nBe (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1803311 ≤ (∑ i,(10-μ i)) + (level15+(level15-1782000+2)/3) +
        22*(890-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.nC7 (H:=890) (h:=D.natDegree) τ.nzr (by decide) hD
      hn' hr (μ:=μ)
      (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
    exact hc
  by_cases h222 : (pd 2 (pd 2 (pd 2 H)))=0
  swap
  · refine via3 (nyS 0 3 0) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h222
    · intro y hy he
      rw [moj]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [nyT]
    exact nBi _ _ hu.le hz (hp i).divides j hj
  by_cases h123 : (pd 1 (pd 2 (pd 3 H)))=0
  swap
  · refine via3 (nyS 1 1 1) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h123
    · intro y hy he
      rw [moj]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [nyT]
    exact nBh _ _ hu.le hz (hp i).divides j hj
  have hh₀ := nC4 hu ht hs hb h222 h123 ho
  by_cases h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0
  swap
  · refine via4 (nyS 3 0 1) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h1113
    · intro y hy he
      rw [moj]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [nyT]
    exact nBf _ _ hu.le hz h222 h123 (hp i).divides j hj
  by_cases h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0
  swap
  · refine via4 (nyS 2 2 0) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h1122
    · intro y hy he
      rw [moj]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [nyT]
    exact nBg _ _ hu.le hz h222 h123 (hp i).divides j hj
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : bd5 H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hc := nC2 (d:=131071+D.natDegree) (aTl ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    h222 h123 h1113 h1122 v hq hv (by omega) ho hm
  change 1830350 ≤ (∑ i,(10-μ i)) + level15 at hc
  omega

theorem Trace.nCK (τ : Trace ρ fam D S) (g : bgO ρ fam R E)
    (hh : aTz fam jets R H) (hu : Raw.index H=6)
    (ht : bgm.bgp H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (ho : bd5 H%2=1) (hs : aTw H≤16 ∨ H.totalDegree≤12) (hD : D.natDegree≤890) :
    let level22 : ℕ := altitude (131071+D.natDegree) H
    let delta22 : ℕ := level22-13*(131071+890)
    1830350 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
      22*(890-D.natDegree) := by
  intro level22 delta22
  have hz := j7N ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → aGg (aSW ρ i)^(Odd.nBd (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1830350 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
        22*(890-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.nCr τ.nzr (by omega) hn' hr
      (μ:=μ) (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
    exact nC8 (b:=890) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
  have via4 (x : Shape) (hx : ord x=6) (hl : x.degree=4) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤7+x.degree)
      (hv : ∀ i j, j≤7 → aGg (aSW ρ i)^(Odd.nBe (μ i) j) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1830350 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
        22*(890-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := nzN hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.nCs τ.nzr (by omega) hn' hr
      (μ:=μ) (fun i j hj => nzn hp' (by omega) (hv i j hj)) hm
    exact nC9 (b:=890) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
  by_cases h222 : (pd 2 (pd 2 (pd 2 H)))=0
  swap
  · refine via3 (nyS 0 3 0) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h222
    · intro y hy he
      rw [moj]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [nyT]
    exact nBi _ _ hu.le hz (hp i).divides j hj
  by_cases h123 : (pd 1 (pd 2 (pd 3 H)))=0
  swap
  · refine via3 (nyS 1 1 1) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h123
    · intro y hy he
      rw [moj]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [nyT]
    exact nBh _ _ hu.le hz (hp i).divides j hj
  have hh₀ := nC4 hu ht hs hb h222 h123 ho
  by_cases h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0
  swap
  · refine via4 (nyS 3 0 1) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h1113
    · intro y hy he
      rw [moj]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [nyT]
    exact nBf _ _ hu.le hz h222 h123 (hp i).divides j hj
  by_cases h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0
  swap
  · refine via4 (nyS 2 2 0) (by rw [nyU] <;> decide) (by rw [moj] <;> decide) ?_ ?_ ?_
    · rw [nyT]
      exact h1122
    · intro y hy he
      rw [moj]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [nyT]
    exact nBg _ _ hu.le hz h222 h123 (hp i).divides j hj
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : bd5 H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hc := nC2 (d:=131071+D.natDegree) (aTl ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    h222 h123 h1113 h1122 v hq hv (by omega) ho hm
  exact nDa (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
end aaa.aap
end

noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : ahI k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open aaa.adH
namespace fZ2
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem nC1 (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ 7) :
    (crest H).totalDegree ≤ 4 ∧ Raw.index (crest H) ≤ 0 := by
  have hd' (i j q : Coord) : (pd i (pd j (pd q H))).totalDegree ≤ 4 :=
    hNs i (hNs j (hNs q hd))
  have hb (i j q : Coord) (hv : i.val+j.val+q.val=6) :
      pd i (pd j (pd q H)) ∈ box k 4 0 0 := by
    have ht := f4Z i (f4Z j (f4Z q hu))
    exact aF7.mpr ⟨hd' _ _ _,by omega⟩
  apply aF7.mp
  unfold crest
  have step (i j q : Coord) (hv : i.val+j.val+q.val=6) (t : ℕ) :
      (t:ahI k)* pd i (pd j (pd q H)) ∈ box k 4 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 2 2 2 (by decide) 8)
    (by simpa only [Nat.cast_ofNat] using step 1 2 3 (by decide) 72))
    (by simpa only [Nat.cast_ofNat] using step 0 3 3 (by decide) 108))

end fZ2
end Triple
end aaa.adI
end

noncomputable section
namespace aaa.aap

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : ahI k} {D : Polynomial k} {S : ajz k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam

open aaa.adI.Triple


local notation "pd" => MvPolynomial.pderiv



open adH
variable {F G : ahI k}

open adI.Triple.fZ2

theorem nCq {α β : k} (hr : Raw.index F≤0) (hb : F.totalDegree≤4)
    (hx : aGg α^m ∣ aHn α β F) (j : ℕ) :
    aGg α^(m-4) ∣ aHn α β (iter 0 j F) := by
  by_cases hj : j≤4
  · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (ny5 hr hx j)
  have hn : iter 0 j F = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := support_nonempty.mpr hh
    have hd := (le_totalDegree (kSp 0 j hx)).trans hb
    change (x + Finsupp.single (0:Fin 4) j).degree ≤ 4 at hd
    rw [map_add Finsupp.degree] at hd
    simp only [Finsupp.degree_single] at hd
    omega
  rw [hn,map_zero]
  exact dvd_zero _

theorem Trace.nC0 (τ : Trace ρ fam D S) (g : bgO ρ fam R E)
    (hh : aTz fam jets R H) (hu : Raw.index H=6)
    (ht : bgm.bgp H=2)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) (hm : 7≤M) (hu' : M≤8) (hb : H.totalDegree ≤ 7) (hd₀ : 560 < D.natDegree) :
    (if M=7 then 1322380 else 1500656) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by

  by_cases hz : crest H = 0
  case neg =>
    obtain ⟨hd,hw⟩ := nC1 hu.le hb
    have qb : nCl H (crest H) 3 :=
      ⟨aF7.mpr ⟨hd.trans (by decide),hw⟩,fun _ _ hP hn => nCu hP hn⟩
    have drop (i : I) : aGg (aSW ρ i)^(min (μ i) M-2) ∣
        aHn (aSW ρ i) (word ρ fam i) (crest H) :=
      (pow_dvd_pow _ (show min (μ i) M-2 ≤ min (μ i) 8-2 by omega)).trans
        (nz7 hu.le (hp i).divides)
    have hr := τ.nyY (μ:=μ) g hh hu qb hz M 2 4 (by omega) drop
      (fun i j _ => nCq hw hd (drop i) j)
    split <;> omega
  let F := pd 3 (pd 3 H)
  have hl : F.totalDegree ≤ M-2 := (hNs 3 (hNs 3 hb)).trans (by omega)
  have hn : F ≠ 0 := nAW ht
  have hw : Raw.index F ≤ 0 := f4Z 3 (f4Z 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.aGa hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.aaR, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (aTn hh.toRich table.toSetup
      (aF7.mpr ⟨hl.trans (by omega : M-2≤251),hw.trans (by decide : 0≤109)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := aTj ρ fam hz'
  have hdeg := aKZ (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-(M-2)) 2
  have hroot (i : I) : aGn (aSW ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply aK1 (hs i hi)
      simpa only [Nat.sub_sub] using abG (abG (hp i).divides)
    have hdiv : aGg (aSW ρ i)^min (μ i-(M-2)) 2 ∣ F := by
      by_cases h9 : M ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-(M-2))]
        interval_cases M
        · exact nCv (hp i).divides h9 hu.le hz hl
        exact nCw (hp i).divides h9 hu.le hz hl
      by_cases h8 : M-1 ≤ μ i
      · rw [show min (μ i-(M-2)) 2 = 1 by omega,pow_one]
        exact nCt (hp i).divides (by omega : M-2≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-(M-2)) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,aGg,eval_C]
    exact dvd_mul_right _ _
  have hr := (aLh (J:=univ) (μ:=v) (aTl ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+(M-4)*178276 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178276 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := nC5 hn _
  split <;> omega

end aaa.aap
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
/- Height 890. Quadratic degree eleven. -/
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 36000
set_option linter.all false
noncomputable section
namespace aaa.Odd
namespace Basis
open Polynomial Finset
open scoped Classical

def due (m j : ℕ) := max (min m 8-2-j) ((2*min m 8-2*j)/3)

def gbQ : aeQ := ⟨0,100000,100000,400000,
  fun i => ([0, 64767000000, 122594973808, 189213600000, 259070561796, 321268716760, 379986061628, 442877259828][i]?).getD 0,
  fun j i => ((if j=3 then [0, 64767000000, 129534000000, 194301000000, 259068000000, 323835000000, 388602000000, 453369000000] else if j=4 then [0, 64767000000, 129534000000, 194301000000, 259070561796, 323837561796, 388604561796, 453371561796] else [0, 64767000000, 129534000000, 194301000000, 259068000000, 323835000000, 388602000000, 453369000000])[i]?).getD 0,
  453371561796⟩

def nAA : List Row := [
    ⟨0,0,300000⟩,
    ⟨333333,133333,1⟩,
    ⟨480000,80000,0⟩,
    ⟨642858,57142,6⟩,
    ⟨777780,44444,4⟩,
    ⟨900007,36363,7⟩,
    ⟨1038465,30769,3⟩]

theorem nAz : gaW gbQ 7 178276 131961 :=
  checked (rows:=nAA) (by decide +kernel)

theorem nAy : Covers due gbQ 300000 8 2000000 := by
  intro m i j r a q p hi hj hr
  unfold due at hi hj hr
  simp only [max_le_iff] at hi hj hr
  replace hi := hi.1
  clear hj
  replace hr := hr.2
  change 2000000 ≤ 0*(2*q+j)+100000*(a+i)+100000*(3*p+2*r)+300000*(8-m)
  omega

def nAL : aeQ := ⟨0,162000,69000,423360,
  fun i => ([0, 64767000000, 120568951680, 177387750000, 241107052800, 302344700160, 361680447000, 422193939284, 479987415552][i]?).getD 0,
  fun j i => ((if j=3 then [0, 64767000000, 129534000000, 194301000000, 259068000000, 323835000000, 388602000000, 453369000000, 518136000000] else if j=4 then [0, 64767000000, 129534000000, 194301000000, 259068000000, 323835000000, 388602000000, 453369000000, 518136000000] else [0, 64767000000, 129534000000, 194301000000, 259068000000, 323835000000, 388602000000, 453369000000, 518136000000])[i]?).getD 0,
  518136000000⟩

def nAO : List Row := [
    ⟨0,0,300000⟩,
    ⟨317760,141120,0⟩,
    ⟨450000,75000,0⟩,
    ⟨554160,60480,0⟩,
    ⟨679440,47040,0⟩,
    ⟨813000,37500,0⟩,
    ⟨921548,32566,0⟩,
    ⟨1034832,28224,0⟩]

theorem nAN : gaW nAL 8 178276 131961 :=
  checked (rows:=nAO) (by decide +kernel)

theorem nAM : Covers due nAL 300000 8 1938000 := by
  intro m i j r a q p hi hj hr
  unfold due at hi hj hr
  simp only [max_le_iff] at hi hj hr
  replace hi := hi.1
  clear hj
  replace hr := hr.2
  change 1938000 ≤ 0*(2*q+j)+162000*(a+i)+69000*(3*p+2*r)+300000*(8-m)
  omega

def nAD : aeQ := ⟨0,74700,112650,490500,
  fun i => ([0, 64767000000, 118258500000, 191207356200, 259076314098, 322184043200, 384580193900, 444067211400, 512982806400][i]?).getD 0,
  fun j i => ((if j=3 then [0, 64767000000, 129534000000, 194301000000, 259068000000, 323835000000, 388602000000, 453369000000, 518136000000] else if j=4 then [0, 64767000000, 129534000000, 194301000000, 259076314098, 323843314098, 388610314098, 453377314098, 518152628196] else [0, 64767000000, 129534000000, 194301000000, 259068000000, 323835000000, 388602000000, 453369000000, 518136000000])[i]?).getD 0,
  518168124000⟩

def nAG : List Row := [
    ⟨0,0,300000⟩,
    ⟨300000,150000,0⟩,
    ⟨432900,98100,0⟩,
    ⟨564729,70071,3⟩,
    ⟨725300,50000,0⟩,
    ⟨899600,37550,0⟩,
    ⟨900600,37500,0⟩,
    ⟨1110600,30000,0⟩]

theorem nAF : gaW nAD 8 178276 131961 :=
  checked (rows:=nAG) (by decide +kernel)

theorem nAE : Covers due nAD 300000 8 2025300 := by
  intro m i j r a q p hi hj hr
  unfold due at hi hj hr
  simp only [max_le_iff] at hi hj hr
  replace hi := hi.1
  clear hj
  replace hr := hr.2
  change 2025300 ≤ 0*(2*q+j)+74700*(a+i)+112650*(3*p+2*r)+300000*(8-m)
  omega

end Basis
end aaa.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option linter.all false
noncomputable section
namespace aaa.Odd.Basis
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] {d n : ℕ} {F G P Q : k[X][X]} {α β : k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

def nz2 (pin msg : ι → k) (μ : ι → ℕ) (F : k[X][X]) :=
  ∀ i j, j≤8 → (Polynomial.X-C (pin i))^(due (μ i) j) ∣ (taylor (C (msg i)) F).coeff j

theorem nAJ (hf : F≠0) (hr : F.natDegree≤8) (hv : nz2 pin msg μ F) (i : ι) :
    7 ≤ tag (pin i) (msg i) 2 1 F + (8-μ i) := by
  obtain ⟨j,hj,he⟩ := nAS (pin i) (msg i) 2 1 hf
  have hh := (le_rootMultiplicity_iff hj).mpr (hv i j
    ((le_natDegree_of_ne_zero hj).trans (by rwa [natDegree_taylor])))
  unfold due at hh
  omega

theorem nAI (α β : k) (hf : F≠0) :
    tag α β 2 1 F ≤ 2*rootMultiplicity α F.leadingCoeff + F.natDegree := by
  have hl : (taylor (C β) F).coeff F.natDegree≠0 := by
    rw [coeff_taylor_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  simpa only [coeff_taylor_natDegree,one_mul] using nAT α 2 1 hl

theorem triple (g : nyO pin msg d 178276) (hd : 131632≤d)
    (hp : Irreducible P) (hl : P.natDegree=1) (hg : G≠0) (ht : G.natDegree=5)
    (hv : nz2 pin msg μ (P*(P*(P*G)))) (hm : height d (P*(P*(P*G))) + d*3 ≤ n) :
    1493400 ≤ (∑ i,(8-μ i)) + n := by
  have he : (P*(P*(P*G))).natDegree = 8 := by
    simp only [natDegree_mul hp.ne_zero hg,natDegree_mul hp.ne_zero (mul_ne_zero hp.ne_zero hg),
      natDegree_mul hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg)),hl,ht]
  have hj := nAJ (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg))) he.le hv
  have hx (i : ι) : 2 ≤ (8-μ i) + 2*full 0 P (pin i) (msg i) +
      2*rootMultiplicity (pin i) G.leadingCoeff := by
    have hh := hj i
    rw [bGM _ _ _ _ hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg)),
        bGM _ _ _ _ hp.ne_zero (mul_ne_zero hp.ne_zero hg),bGM _ _ _ _ hp.ne_zero hg] at hh
    have ht' := nzP (pin i) (msg i) 2 1 (hp.isPrimitive (by omega))
    have hv' := nAI (pin i) (msg i) hg
    unfold full
    split <;> omega
  have hs := sum_le_sum (s:=univ) fun i _ => hx i
  simp only [sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at hs
  have ht' := cfV d hp.ne_zero
  rw [hl] at ht'
  have hp' := nzu (n:=0) g hl (by simp) (Nat.add_sub_of_le ht').symm
  have hh := g.roots G.leadingCoeff (fun i => rootMultiplicity (pin i) G.leadingCoeff)
    (leadingCoeff_ne_zero.mpr hg) (fun i => pow_rootMultiplicity_dvd _ _)
  have hc : G.leadingCoeff.natDegree + d*G.natDegree ≤ height d G :=
    nAu (i:=G.natDegree) (leadingCoeff_ne_zero.mpr hg) d
  rw [fQX d hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg)),
      fQX d hp.ne_zero (mul_ne_zero hp.ne_zero hg),fQX d hp.ne_zero hg] at hm
  rw [ht] at hc
  clear * - ht ht' hp' hm hs hh hc hd
  omega
end aaa.Odd.Basis
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option linter.all false
noncomputable section
namespace aaa.Odd.Basis
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] [CharP k 2130706433]
variable {d n : ℕ} {F G P Q : k[X][X]}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
variable {w : aeQ} {S B : ℕ}

theorem nAP (g : nyO pin msg d 178276) (hd : d≤131961)
    (hw : gaW w 8 178276 131961)
    (hf : F≠0) (hr : F.natDegree≤8)
    (h : ∀ Q : k[X][X], Irreducible Q → Q ∣ F → 0 < Q.natDegree →
      w.one Q.natDegree ≤ B*Q.natDegree) :
    Entry pin msg d w F (B*F.natDegree) := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ny4 g hw hf (natDegree_eq_zero_of_isUnit hu) _
  | mul G P hg hp ih =>
    rw [natDegree_mul hp.ne_zero hg] at hr ⊢
    have ih' := ih hg (by omega) (fun Q hq hi => h Q hq (dvd_mul_of_dvd_right hi _))
    by_cases he : P.natDegree=0
    · exact Entry.mul hp.ne_zero hg (ny4 g hw hp.ne_zero he 0) ih'
        (by rw [he,zero_add,zero_add])
    have ht := nzI hp (by omega) (by omega)
    exact Entry.mul hp.ne_zero hg (ny3 g hd hw ht (by omega) (by omega)) ih'
      (by rw [Nat.mul_add]; exact Nat.add_le_add (h P hp (dvd_mul_right ..) (by omega)) le_rfl)

theorem nAX (i : ℕ) (h : i≤8) : nAD.one i ≤ 64770000000*i := by
  interval_cases i <;> decide

theorem nAY (i : ℕ) (h : i≤8) (h1 : i≠1) :
    nAL.one i ≤ 60469000000*i := by
  interval_cases i <;> first | decide | contradiction

def few (G : k[X][X]) := ∀ P : k[X][X], Irreducible P → P ∣ G → P.natDegree≠1

theorem nAK (g : nyO pin msg d 178276) (hd : d≤131961)
    (hf : F≠0) (hr : F.natDegree≤8) (h : few F) :
    Entry pin msg d nAL F (60469000000*F.natDegree) := by
  apply nAP g hd nAN hf hr
  intro Q hq hi _
  exact nAY _ ((natDegree_le_of_dvd hi hf).trans hr) (h Q hq hi)

theorem dual (g : nyO pin msg d 178276) (hf : F≠0) (he : F.natDegree=8)
    (hv : nz2 pin msg μ F) (hc : Covers due w 300000 8 S)
    (h : Entry pin msg d w F B) (hm : height d F + d*3 ≤ n) :
    262144*S + w.tax*(d*11) ≤ B + w.tax*n + 300000*∑ i,(8-μ i) := by
  have ha := sum_le_sum fun i (_:i∈univ) => nzt hf he.le hc (hv i)
  simp only [sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at ha
  unfold Entry at h
  rw [he] at h
  have hx := Nat.mul_le_mul_left w.tax hm
  rw [Nat.mul_add] at hx
  rw [show 11=8+3 by decide,Nat.mul_add d,Nat.mul_add w.tax]
  omega

theorem nA0 (g : nyO pin msg d 178276) (lo : 131632≤d)
    (hf : F≠0) (he : F.natDegree=8) (hv : nz2 pin msg μ F)
    (hm : height d F + d*3 ≤ n) (h : Entry pin msg d nAL F 488050000000) :
    1493400 ≤ (∑ i,(8-μ i)) + n := by
  have h' := dual g hf he hv nAM h hm
  change 508035072000 + 423360*(d*11) ≤ 488050000000 + 423360*n + 300000*∑ i,(8-μ i) at h'
  clear * - lo h'
  omega

theorem nAZ (g : nyO pin msg d 178276) (hd : d≤131961) (lo : 131632≤d)
    (hp : Regular P) (hl : P.natDegree=2) (hg : G≠0) (he : (P*G).natDegree=8)
    (hv : nz2 pin msg μ (P*G)) (hm : height d (P*G) + d*3 ≤ n) :
    1493400 ≤ (∑ i,(8-μ i)) + n := by
  have hn := hp.1.ne_zero
  have hh : G.natDegree=6 := by rw [natDegree_mul hn hg,hl] at he;omega
  have ha := nAP (B:=64770000000) g hd nAF hg (by omega)
    (fun Q _ hi _ => nAX _ ((natDegree_le_of_dvd hi hg).trans (by omega)))
  have hb := ny3 g hd nAF hp (by omega) (by omega)
  rw [hl] at hb
  rw [hh] at ha
  have h := Entry.mul hn hg hb ha (by decide : nAD.one 2+64770000000*6≤506880000000)
  have h' := dual g (mul_ne_zero hn hg) he hv nAE h hm
  change 530920243200 + 490500*(d*11) ≤ 506880000000 + 490500*n + 300000*∑ i,(8-μ i) at h'
  clear * - lo h'
  omega

end aaa.Odd.Basis
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option linter.all false
noncomputable section
namespace aaa.Odd.Basis
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] [CharP k 2130706433]
variable {d n : ℕ} {F G P Q : k[X][X]}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem nAx (hp : Irreducible P) (hq : Irreducible Q)
    (hl : P.natDegree=1) (hk : Q.natDegree=1) (hn : ¬P ∣ Q) : Regular (P*Q) := by
  obtain ⟨hp₁,hp₂⟩ := nzI hp (by omega) (by omega)
  obtain ⟨hq₁,hq₂⟩ := nzI hq (by omega) (by omega)
  refine ⟨hp₁.mul hq₁,?_⟩
  rw [Polynomial.map_mul]
  have he := nyW hp (by omega)
  apply hp₂.mul hq₂
  exact he.coprime_iff_not_dvd.mpr fun h => hn
    (hp₁.dvd_of_fraction_map_dvd_fraction_map (K:=FractionRing k[X]) h)

theorem nAH (hg : G≠0) (ht : 0<G.natDegree) :
    ∃ Q : k[X][X], Irreducible Q ∧ Q ∣ G ∧ 0<Q.natDegree := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => rw [natDegree_eq_zero_of_isUnit hu] at ht;omega
  | mul G Q hn hq ih =>
    by_cases hh : 0<Q.natDegree
    · exact ⟨Q,hq,dvd_mul_right ..,hh⟩
    rw [natDegree_mul hq.ne_zero hn] at ht
    obtain ⟨P,hp,hv,ht'⟩ := ih hn (by omega)
    exact ⟨P,hp,dvd_mul_of_dvd_right hv _,ht'⟩

theorem gUw (g : nyO pin msg d 178276) (hd : d≤131961)
    (hp : Irreducible P) (hl : P.natDegree=1) (hg : G≠0) (he : G.natDegree=7) (h : few G) :
    Entry pin msg d nAL (P*G) 488050000000 := by
  have ha := nAK g hd hg (by omega) h
  have hb := ny3 g hd nAN (nzI hp (by omega) (by omega))
    (by omega) (by omega)
  rw [hl] at hb
  rw [he] at ha
  exact Entry.mul hp.ne_zero hg hb ha (by decide)

theorem nAV (g : nyO pin msg d 178276) (hd : d≤131961)
    (hp : Irreducible P) (hl : P.natDegree=1) (hg : G≠0) (he : G.natDegree=6) (h : few G) :
    Entry pin msg d nAL (P*(P*G)) 488050000000 := by
  obtain ⟨Q,hq,hdiv,hu⟩ := nAH hg (by omega)
  have hk := h Q hq hdiv
  obtain ⟨U,rfl⟩ := hdiv
  have hn := right_ne_zero_of_mul hg
  rw [natDegree_mul hq.ne_zero hn] at he
  have hu' : few U := fun R hr hi => h R hr (dvd_mul_of_dvd_right hi _)
  have hu'' := nzH hp hq (by omega) hu (by omega) (by omega)
  have ha := nAK g hd hn (by omega) hu'
  have hb : Entry pin msg d nAL (P*Q) (nAL.one (P*Q).natDegree) :=
    ny3 g hd nAN hu'' (by rw [natDegree_mul hp.ne_zero hq.ne_zero];omega)
      (by rw [natDegree_mul hp.ne_zero hq.ne_zero];omega)
  have ht := Entry.mul (mul_ne_zero hp.ne_zero hq.ne_zero) hn hb ha
    (show nAL.one (P*Q).natDegree + 60469000000*U.natDegree ≤ 60469000000*7 by
      have hh := nAY (P*Q).natDegree (by rw [natDegree_mul hp.ne_zero hq.ne_zero];omega)
        (by rw [natDegree_mul hp.ne_zero hq.ne_zero];omega)
      rw [natDegree_mul hp.ne_zero hq.ne_zero] at hh ⊢
      omega)
  rw [mul_assoc] at ht
  have hv := ny3 g hd nAN (nzI hp (by omega) (by omega))
    (by omega) (by omega)
  rw [hl] at hv
  exact Entry.mul hp.ne_zero (mul_ne_zero hp.ne_zero hg) hv ht (by decide)

theorem adO (g : nyO pin msg d 178276) (hd : d≤131961) (lo : 131632≤d)
    (hf : F≠0) (hr : F.natDegree≤8) (hv : nz2 pin msg μ F)
    (hm : height d F + d*3 ≤ n) :
    1493400 ≤ (∑ i,(8-μ i)) + n := by
  by_cases hr' : F.natDegree≤7
  · have ha := nz6 g hd nAz hf hr' nAy (fun i j hj => hv i j (by omega)) hm
    change 524288000000 + 400000*(d*10) ≤ 453371561796 + 400000*n + 300000*∑ i,(8-μ i) at ha
    clear * - lo ha
    omega
  have he : F.natDegree=8 := by omega
  by_cases h0 : few F
  · have ha := nAK g hd hf hr h0
    rw [he] at ha
    apply nA0 g lo hf he hv hm
    exact le_trans ha (Nat.add_le_add (by decide : 60469000000*8 ≤ 488050000000) le_rfl)
  unfold few at h0
  push Not at h0
  obtain ⟨P,hp,⟨G,rfl⟩,hl⟩ := h0
  have hg := right_ne_zero_of_mul hf
  have h7 : G.natDegree=7 := by rw [natDegree_mul hp.ne_zero hg,hl] at he;omega
  by_cases h1 : few G
  · exact nA0 g lo hf he hv hm (gUw g hd hp hl hg h7 h1)
  unfold few at h1
  push Not at h1
  obtain ⟨Q,hq,hdiv,hk⟩ := h1
  by_cases hpd : P ∣ Q
  case neg =>
    obtain ⟨U,rfl⟩ := hdiv
    rw [←mul_assoc] at hf he hv hm
    exact nAZ g hd lo (nAx hp hq hl hk hpd)
      (by rw [natDegree_mul hp.ne_zero hq.ne_zero,hl,hk]) (right_ne_zero_of_mul hf) he hv hm
  obtain ⟨V,rfl⟩ := hpd.trans hdiv
  have hn := right_ne_zero_of_mul hg
  have h6 : V.natDegree=6 := by rw [natDegree_mul hp.ne_zero hn,hl] at h7;omega
  by_cases h2 : few V
  · exact nA0 g lo hf he hv hm (nAV g hd hp hl hn h6 h2)
  unfold few at h2
  push Not at h2
  obtain ⟨R,hR,hdivR,hlR⟩ := h2
  by_cases hpdR : P ∣ R
  · obtain ⟨U,rfl⟩ := hpdR.trans hdivR
    have hu := right_ne_zero_of_mul hn
    apply triple g lo hp hl hu _ hv hm
    rw [natDegree_mul hp.ne_zero hu,hl] at h6
    omega
  obtain ⟨U,rfl⟩ := hdivR
  rw [show P*(P*(R*U))=(P*R)*(P*U) by ring] at hf he hv hm
  exact nAZ g hd lo (nAx hp hR hl hlR hpdR)
    (by rw [natDegree_mul hp.ne_zero hR.ne_zero,hl,hlR]) (right_ne_zero_of_mul hf) he hv hm

end aaa.Odd.Basis
end

set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : ahI k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open aaa.adH
namespace nz0
set_option Elab.async false
def joint (H : ahI k) : ahI k :=
  6 * pd 0 (pd 1 (pd 2 (pd 3 H))) +
  pd 1 (pd 1 (pd 2 (pd 2 H))) +
  pd 1 (pd 1 (pd 1 (pd 3 H)))

variable (α β : k)
local notation "T" => aHn α β
local notation "z" => aGg α
private theorem f4Q (F : ahI k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem f4R (F : ahI k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem f4S (F : ahI k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem f4T (F : ahI k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem f4U (F : ahI k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem f4V (F : ahI k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem f3K (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 hi)))))) (by decide))
private theorem f3L (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 2 hi))))) (by decide))
private theorem j61 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 3 hi)))) (by decide))
private theorem f3M (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 2 (f4Z 2 hi)))) (by decide))
private theorem j62 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 2 (f4Z 3 hi))) (by decide))
private theorem f3N (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem f3O (hi : Raw.index H≤6) : (pd 1 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (f4Z 3 (f4Z 3 hi)) (by decide))
private theorem f3P (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem j63 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 3 hi)) (by decide))
private theorem f3Q (hi : Raw.index H≤6) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (f4Z 3 (f4Z 3 hi)) (by decide))

private theorem crest_neg {F G : ahI k} (h : F ∣ G) : F ∣ -G := dvd_neg.mpr h

open aaa.SparseJet (Frame)
theorem nAj (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (crest H) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 have elem:(crest H)=-((pd 2 (pd 2 (pd 2 H)))+(7•(pd 2 (pd 2 (pd 2 H))))+(72•(pd 1 (pd 2 (pd 3 H))))+(108•(pd 0 (pd 3 (pd 3 H))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem,map_neg]
 apply crest_neg
 apply aHI (m:=min m 3) (w:=1)
 apply f46 (f45 (n:=2) (by decide) (by decide))
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 3) h₀ [] True.intro
  [⟨⟨1,0,2,0⟩,0,6⟩,⟨⟨0,2,1,0⟩,0,6⟩,⟨⟨1,1,1,0⟩,1,-12⟩,⟨⟨0,3,0,0⟩,1,-2⟩] 2 1 ⟨⟨0,0,3,0⟩,[(7,⟨0,0,3,0⟩),(72,⟨0,1,1,1⟩),(108,⟨1,0,0,2⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAk (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (crest H)) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have elem:(pd 0 (crest H))=-((pd 0 (pd 2 (pd 2 (pd 2 H))))+(7•(pd 0 (pd 2 (pd 2 (pd 2 H)))))+(72•(pd 0 (pd 1 (pd 2 (pd 3 H)))))+(108•(pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem,map_neg]
 apply crest_neg
 apply aHI (m:=min m 4) (w:=2)
 apply f46 (f45 (n:=2) (by decide) (by decide))
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 4) h₀ [] True.intro
  [⟨⟨2,0,2,0⟩,0,6⟩,⟨⟨1,2,1,0⟩,0,6⟩,⟨⟨2,1,1,0⟩,1,-12⟩,⟨⟨1,3,0,0⟩,1,-2⟩] 2 2 ⟨⟨1,0,3,0⟩,[(7,⟨1,0,3,0⟩),(72,⟨1,1,1,1⟩),(108,⟨2,0,0,2⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAl (hi : Raw.index H≤6) (hz : joint H=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (crest H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have elem:(pd 0 (pd 0 (crest H)))=-((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))+(7•(pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))+(72•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))+(108•(pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem,map_neg]
 apply crest_neg
 apply aHI (m:=min m 5) (w:=3)
 apply f46 (f45 (n:=2) (by decide) (by decide))
 have eq₂:(pd 0 (joint H))=((pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))+(5•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))+(1•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(1•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 have hfree₂:((pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))+(5•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))+(1•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(1•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by rw[←eq₂,hz];simp
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 5) h₀ [] True.intro
  [⟨⟨3,0,2,0⟩,0,6⟩,⟨⟨3,1,0,1⟩,0,8⟩,⟨⟨2,2,1,0⟩,0,12⟩,⟨⟨1,4,0,0⟩,0,2⟩,⟨⟨3,1,1,0⟩,1,-24⟩,⟨⟨2,3,0,0⟩,1,-10⟩,⟨⟨4,0,1,0⟩,2,4⟩,⟨⟨3,2,0,0⟩,2,8⟩] 2 3 ⟨⟨2,0,3,0⟩,[(7,⟨2,0,3,0⟩),(72,⟨2,1,1,1⟩),(108,⟨3,0,0,2⟩)]⟩
  [⟨-24,3,⟨⟨2,1,1,1⟩,[(5,⟨2,1,1,1⟩),(1,⟨1,2,2,0⟩),(1,⟨1,3,0,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨hfree₂,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAm (hi : Raw.index H≤6) (hz : joint H=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (crest H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have elem:(pd 0 (pd 0 (pd 0 (crest H))))=-((pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))+(7•(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))+(72•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))+(108•(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem,map_neg]
 apply crest_neg
 apply aHI (m:=min m 6) (w:=4)
 apply f46 (f45 (n:=40) (by decide) (by decide))
 have eq₂:(pd 0 (pd 0 (joint H)))=((pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))+(5•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))+(1•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(1•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 have hfree₂:((pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))+(5•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))+(1•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(1•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by rw[←eq₂,hz];simp
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 6) h₀ [] True.intro
  [⟨⟨4,0,2,0⟩,0,120⟩,⟨⟨4,1,0,1⟩,0,180⟩,⟨⟨3,2,1,0⟩,0,300⟩,⟨⟨2,4,0,0⟩,0,75⟩,⟨⟨5,0,0,1⟩,1,-84⟩,⟨⟨4,1,1,0⟩,1,-600⟩,⟨⟨3,3,0,0⟩,1,-340⟩,⟨⟨5,0,1,0⟩,2,126⟩,⟨⟨4,2,0,0⟩,2,315⟩,⟨⟨5,1,0,0⟩,3,-42⟩] 40 4 ⟨⟨3,0,3,0⟩,[(7,⟨3,0,3,0⟩),(72,⟨3,1,1,1⟩),(108,⟨4,0,0,2⟩)]⟩
  [⟨-720,4,⟨⟨3,1,1,1⟩,[(5,⟨3,1,1,1⟩),(1,⟨2,2,2,0⟩),(1,⟨2,3,0,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨hfree₂,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAn (hi : Raw.index H≤6) (hz : joint H=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (crest H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have elem:(pd 0 (pd 0 (pd 0 (pd 0 (crest H)))))=-((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))+(7•(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))+(72•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))+(108•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem,map_neg]
 apply crest_neg
 apply aHI (m:=min m 7) (w:=5)
 apply f46 (f45 (n:=35) (by decide) (by decide))
 have eq₂:(pd 0 (pd 0 (pd 0 (joint H))))=((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))+(5•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 have hfree₂:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))+(5•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by rw[←eq₂,hz];simp
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 7) h₀ [] True.intro
  [⟨⟨5,0,2,0⟩,0,105⟩,⟨⟨5,1,0,1⟩,0,168⟩,⟨⟨4,2,1,0⟩,0,315⟩,⟨⟨3,4,0,0⟩,0,105⟩,⟨⟨6,0,0,1⟩,1,-84⟩,⟨⟨5,1,1,0⟩,1,-630⟩,⟨⟨4,3,0,0⟩,1,-455⟩,⟨⟨6,0,1,0⟩,2,154⟩,⟨⟨5,2,0,0⟩,2,462⟩,⟨⟨6,1,0,0⟩,3,-105⟩,⟨⟨7,0,0,0⟩,4,5⟩] 35 5 ⟨⟨4,0,3,0⟩,[(7,⟨4,0,3,0⟩),(72,⟨4,1,1,1⟩),(108,⟨5,0,0,2⟩)]⟩
  [⟨-840,5,⟨⟨4,1,1,1⟩,[(5,⟨4,1,1,1⟩),(1,⟨3,2,2,0⟩),(1,⟨3,3,0,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨hfree₂,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAo (hi : Raw.index H≤6) (hz : joint H=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have elem:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H))))))=-((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))+(7•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))+(72•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))+(108•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem,map_neg]
 apply crest_neg
 apply aHI (m:=min m 8) (w:=6)
 apply f46 (f45 (n:=56) (by decide) (by decide))
 have eq₂:(pd 0 (pd 0 (pd 0 (pd 0 (joint H)))))=((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))+(5•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 have hfree₂:((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))+(5•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by rw[←eq₂,hz];simp
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 8) h₀ [] True.intro
  [⟨⟨6,0,2,0⟩,0,168⟩,⟨⟨6,1,0,1⟩,0,280⟩,⟨⟨5,2,1,0⟩,0,588⟩,⟨⟨4,4,0,0⟩,0,245⟩,⟨⟨7,0,0,1⟩,1,-152⟩,⟨⟨6,1,1,0⟩,1,-1176⟩,⟨⟨5,3,0,0⟩,1,-1036⟩,⟨⟨7,0,1,0⟩,2,320⟩,⟨⟨6,2,0,0⟩,2,1120⟩,⟨⟨7,1,0,0⟩,3,-328⟩,⟨⟨8,0,0,0⟩,4,26⟩] 56 6 ⟨⟨5,0,3,0⟩,[(7,⟨5,0,3,0⟩),(72,⟨5,1,1,1⟩),(108,⟨6,0,0,2⟩)]⟩
  [⟨-1680,6,⟨⟨5,1,1,1⟩,[(5,⟨5,1,1,1⟩),(1,⟨4,2,2,0⟩),(1,⟨4,3,0,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨hfree₂,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAp (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have elem:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H)))))))=-((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))+(7•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))+(72•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))+(108•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem,map_neg]
 apply crest_neg
 apply aHI (m:=min m 8) (w:=7)
 apply f46 (f45 (n:=84) (by decide) (by decide))
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 8) h₀ [] True.intro
  [⟨⟨7,0,2,0⟩,0,252⟩,⟨⟨7,1,1,0⟩,1,-72⟩,⟨⟨6,3,0,0⟩,1,-84⟩,⟨⟨8,0,1,0⟩,2,-270⟩,⟨⟨7,2,0,0⟩,2,180⟩,⟨⟨8,1,0,0⟩,3,-90⟩,⟨⟨9,0,0,0⟩,4,91⟩] 84 7 ⟨⟨6,0,3,0⟩,[(7,⟨6,0,3,0⟩),(72,⟨6,1,1,1⟩),(108,⟨7,0,0,2⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAq (hi : Raw.index H≤6) (ht : pd 2 (pd 2 (pd 2 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T (joint H) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have elem:(joint H)=((pd 0 (pd 1 (pd 2 (pd 3 H))))+(5•(pd 0 (pd 1 (pd 2 (pd 3 H)))))+(1•(pd 1 (pd 1 (pd 2 (pd 2 H)))))+(1•(pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem]
 apply aHI (m:=min m 8) (w:=3)
 apply f46 (f45 (n:=24) (by decide) (by decide))
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨ht,True.intro⟩)
  [⟨⟨1,1,2,0⟩,0,-6⟩,⟨⟨1,2,0,1⟩,0,-6⟩,⟨⟨0,3,1,0⟩,0,-4⟩,⟨⟨2,0,2,0⟩,1,6⟩,⟨⟨2,1,0,1⟩,1,12⟩,⟨⟨1,2,1,0⟩,1,24⟩,⟨⟨0,4,0,0⟩,1,3⟩,⟨⟨3,0,0,1⟩,2,-4⟩,⟨⟨2,1,1,0⟩,2,-24⟩,⟨⟨1,3,0,0⟩,2,-10⟩,⟨⟨3,0,1,0⟩,3,4⟩,⟨⟨2,2,0,0⟩,3,6⟩] 24 3 ⟨⟨1,1,1,1⟩,[(5,⟨1,1,1,1⟩),(1,⟨0,2,2,0⟩),(1,⟨0,3,0,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAr (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have elem:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H))))))=((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))+(5•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem]
 apply aHI (m:=min m 8) (w:=7)
 apply f46 (f45 (n:=1008) (by decide) (by decide))
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 8) h₀ [] True.intro
  [⟨⟨7,1,1,0⟩,1,-72⟩,⟨⟨8,0,1,0⟩,2,48⟩,⟨⟨7,2,0,0⟩,2,12⟩,⟨⟨8,1,0,0⟩,3,24⟩,⟨⟨9,0,0,0⟩,4,-19⟩] 1008 7 ⟨⟨6,1,1,1⟩,[(5,⟨6,1,1,1⟩),(1,⟨5,2,2,0⟩),(1,⟨5,3,0,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via


theorem nAs (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have elem:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H)))))))=((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))+(5•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))+(1•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))):=by
  simp only [crest,joint,map_add,map_neg,pderiv_mul,f44,zero_mul,zero_add,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 rw[elem]
 apply aHI (m:=min m 8) (w:=7)
 apply f46 (f45 (n:=5040) (by decide) (by decide))
 have via := (aaa.adI.Triple.hXf.jetFrame α β).aaK (H:=H) hi (min_le_right m 8) h₀ [] True.intro
  [⟨⟨8,1,1,0⟩,0,-315⟩,⟨⟨9,0,1,0⟩,1,220⟩,⟨⟨8,2,0,0⟩,1,45⟩,⟨⟨9,1,0,0⟩,2,125⟩,⟨⟨10,0,0,0⟩,3,-102⟩] 5040 7 ⟨⟨7,1,1,1⟩,[(5,⟨7,1,1,1⟩),(1,⟨6,2,2,0⟩),(1,⟨6,3,0,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end nz0
end Triple
end aaa.adI
end
end SlopeRows
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Triple.nz0
open MvPolynomial Finset Raw
open scoped Classical
open aaa.adH
open aaa.adI.Triple.fZ2
local notation "Coord" => Fin 4
variable {k : Type} [Field k] [CharP k 2130706433] {b n d w : ℕ} {H F G : ahI k}
local notation "pd" => MvPolynomial.pderiv

structure Slice (H F : ahI k) (n w : ℕ) : Prop where
  bound : ∀ x∈F.support, x.degree+n≤11 ∧ ord x≤w ∧
    ∀ d : ℕ,(F.coeff x).natDegree+d*x.degree+n*d≤altitude d H

theorem Slice.start (hu : Raw.index H=6) (hb : H.totalDegree≤11) : Slice H H 0 6 := by
  constructor
  intro x hx
  exact ⟨(le_totalDegree hx).trans hb,(Finset.le_sup (f:=ord) hx).trans hu.le,
    fun d => by simpa using Raw.af6 d H x hx⟩

theorem Slice.step (h : Slice H F n w) (i : Coord) : Slice H (pd i F) (n+1) (w-i.val) := by
  constructor
  intro x hx
  have he := mem_support_iff.mp hx
  rw [coeff_pderiv] at he
  obtain ⟨hs,hi,hc⟩ := h.bound _ (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw [map_add Finsupp.degree,Finsupp.degree_single] at hs
  rw [ord,map_add,Finsupp.weight_single] at hi
  simp only [one_smul,smul_eq_mul,one_mul] at hi
  refine ⟨by omega,by unfold ord;omega,?_⟩
  intro d
  specialize hc d
  rw [map_add Finsupp.degree,Finsupp.degree_single,mul_add,mul_one] at hc
  have hx' : ((x i:Polynomial k)+1).natDegree = 0 := by
    rw [←map_natCast (Polynomial.C (R:=k)),←map_one (Polynomial.C (R:=k)),←map_add]
    exact Polynomial.natDegree_C _
  rw [coeff_pderiv,Nat.add_mul,one_mul]
  have ht := Polynomial.natDegree_mul_le (p:=F.coeff (x+Finsupp.single i 1))
    (q:=((x i:Polynomial k)+1))
  rw [hx'] at ht
  omega

theorem Slice.plus (hf : Slice H F n w) (hg : Slice H G n w) : Slice H (F+G) n w := by
  constructor
  intro x hx
  by_cases hF : x∈F.support
  · obtain ⟨hs,hi,hh⟩ := hf.bound _ hF
    refine ⟨hs,hi,?_⟩
    intro d
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    by_cases hG : x∈G.support
    · have hl := hh d
      have hr := (hg.bound _ hG).2.2 d
      have hu := Polynomial.natDegree_add_le (F.coeff x) (G.coeff x)
      omega
    rw [notMem_support_iff.mp hG,add_zero]
    exact hh d
  have hG := (mem_union.mp (support_add hx)).resolve_left hF
  obtain ⟨hs,hi,hh⟩ := hg.bound _ hG
  refine ⟨hs,hi,?_⟩
  intro d
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,notMem_support_iff.mp hF,zero_add]
  exact hh d

theorem Slice.negative (h : Slice H F n w) : Slice H (-F) n w := by
  constructor
  intro x hx
  have hF : x∈F.support := by simpa only [mem_support_iff,coeff_neg,neg_ne_zero] using hx
  obtain ⟨hs,hi,hh⟩ := h.bound _ hF
  refine ⟨hs,hi,?_⟩
  intro d
  rw [coeff_neg,Polynomial.natDegree_neg]
  exact hh d

theorem Slice.scale (h : Slice H F n w) (b : ℕ) : Slice H ((b:ahI k)*F) n w := by
  induction b with
  | zero => constructor; simp
  | succ b ih => rw [Nat.cast_succ,add_mul,one_mul];exact ih.plus h

theorem Slice.degree (h : Slice H F n w) : F.totalDegree≤11-n := by
  apply Finset.sup_le
  intro x hx
  have := (h.bound x hx).1
  change x.degree≤11-n
  omega

theorem Slice.idx (h : Slice H F n w) : Raw.index F≤w :=
  Finset.sup_le fun x hx => (h.bound x hx).2.1

theorem Slice.cost (h : Slice H F n w) (d : ℕ) (hn : F≠0) :
    altitude d F+n*d≤altitude d H := by
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hd : n*d≤altitude d H := (Nat.le_add_left ..).trans ((h.bound x hx).2.2 d)
  apply (Nat.le_sub_iff_add_le hd).mp
  exact aFw.mpr fun y hy => (Nat.le_sub_iff_add_le hd).mpr ((h.bound y hy).2.2 d)

theorem Slice.flatten (h : Slice H F 3 0) (hn : F≠0) (d : ℕ) :
    ∃ P : Polynomial (Polynomial k), Odd.lift P = F ∧ P ≠ 0 ∧ P.natDegree≤8 ∧
      Odd.height d P + d*3 ≤ altitude d H := by
  have hs (x : Shape) (hx : x∈F.support) : x=Finsupp.single 0 (x 0) := by
    have hw := (h.bound x hx).2.1
    rw [ad8] at hw
    ext i
    fin_cases i <;> simp [show x 1=0 by omega,show x 2=0 by omega,show x 3=0 by omega]
  obtain ⟨P,hp⟩ := Odd.nAt (G:=F) hs
  have hp' : P≠0 := by intro he;exact hn (hp.symm.trans (by simp [he,Odd.lift]))
  have hy (i : ℕ) (hc : P.coeff i ≠ 0) : Finsupp.single 0 i ∈ F.support := by
    rwa [mem_support_iff,←hp,Odd.dSM]
  refine ⟨P,hp,hp',?_,?_⟩
  · have h' := (h.bound _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).1
    rw [Finsupp.degree_single] at h'
    omega
  have hv : Odd.height d P ≤ altitude d F := by
    refine Odd.nAv hp' fun i hc => ?_
    have hx := Raw.af6 d _ _ (hy i hc)
    rwa [←hp,Odd.dSM,Finsupp.degree_single,hp] at hx
  rw [Nat.mul_comm d]
  exact (Nat.add_le_add_right hv _).trans (h.cost d hn)

theorem nAR (h : Slice H H 0 6) : Slice H (joint H) 4 0 := by
  refine Slice.plus (Slice.plus ?_ ?_) ?_
  · rw [←Nat.cast_ofNat (n:=6)]; exact ((((h.step 3).step 2).step 1).step 0).scale 6
  · exact (((h.step 2).step 2).step 1).step 1
  exact (((h.step 3).step 1).step 1).step 1

theorem nAQ (h : Slice H H 0 6) : Slice H (crest H) 3 0 := by
  refine Slice.negative (Slice.plus (Slice.plus ?_ ?_) ?_)
  · rw [←Nat.cast_ofNat (n:=8)]; exact (((h.step 2).step 2).step 2).scale 8
  · rw [←Nat.cast_ofNat (n:=72)]; exact (((h.step 3).step 2).step 1).scale 72
  rw [←Nat.cast_ofNat (n:=108)]; exact (((h.step 3).step 3).step 0).scale 108

theorem nAC (h : adH.aeA H=2) : pd 2 (pd 2 (pd 2 H))=0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hv := kSp 2 3 (H:=H) (x:=x) hx
  have hu := (Finset.le_sup (f:=Finsupp.weight aag.tag) hv).trans h.le
  rw [aag.aem] at hu
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hu
  omega

end aaa.adI.Triple.nz0
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section EightBasis
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace aaa.aap

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : ahI k} {D : Polynomial k} {S : ajz k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam

open aaa.adI.Triple


local notation "pd" => MvPolynomial.pderiv



open adH
variable {F G : ahI k} {α β : k}
open adI.Triple.fZ2

private theorem nz5 (h : nz1 H F b 0) (j : ℕ) :
    nz1 H (iter 0 j F) (b+j) 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [nzd]
    exact ih.step 0

private theorem nz3 (hr : Raw.index F≤0)
    (hp : aGg α^m ∣ aHn α β F) (hz : iter 0 (n+1) F=0) (j : ℕ) :
    aGg α^(m-n) ∣ aHn α β (iter 0 j F) := by
  by_cases hj : j≤n
  · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (ny5 hr hp j)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show n+1≤j by omega)
  have hzero : iter 0 j F = 0 := by
    rw [hl,add_comm]
    unfold iter at hz ⊢
    rw [Function.iterate_add_apply,hz]
    exact nAw l
  rw [hzero,map_zero]
  exact dvd_zero _

private theorem nz4 (ho : Raw.index H≤6) (hz : crest H=0)
    (h : aGg α^m ∣ aHn α β H) :
    aGg α^(min m 8-6) ∣ aHn α β (iter 0 6 (pd 3 (pd 3 H))) := by
  by_cases hm : 8 ≤ m
  · rw [show min m 8 - 6 = 2 by omega]
    exact nAi ho h hm hz
  by_cases hm' : 7 ≤ m
  · rw [show min m 8 - 6 = 1 by omega,pow_one]
    exact nAU (n:=5) h (by omega) (by decide) ho hz
  rw [show min m 8 - 6 = 0 by omega,pow_zero]
  exact one_dvd _

theorem Trace.nA1 (τ : Trace ρ fam D S) (g : bgO ρ fam R E)
    (hh : aTz fam jets R H) (hu : Raw.index H=6)
    (ht : bgm.bgp H=2)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (hb : H.totalDegree≤11) (hz : crest H=0) (hd : 560<D.natDegree) :
    1493400 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  have h0 : nz1 H F 2 0 := ((nz1.start hu (hb.trans (by decide))).step 3).step 3
  have h6 := nz5 h0 6
  have h8 := nz5 h0 8
  by_cases hn8 : iter 0 8 F≠0
  · have drop (i : I) : aGg (aSW ρ i)^(min (μ i) 8-7) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 8 F) := by
      by_cases hm : 8 ≤ μ i
      · rw [show min (μ i) 8 - 7 = 1 by omega,pow_one]
        exact nAU (n:=7) (hp i).divides hm (by decide) hu.le hz
      rw [show min (μ i) 8 - 7 = 0 by omega,pow_zero]
      exact one_dvd _
    have hv := τ.nyY g hh hu (nz1.base (n:=8) h8) hn8 8 7 1
      (by decide) drop (by
        intro i j _
        rw [show min (μ i) 8 - 7 - 1=0 by omega,pow_zero]
        exact one_dvd _)
    apply le_trans _ hv
    clear * - hd
    omega
  replace hn8 := not_ne_iff.mp hn8
  by_cases hn6 : iter 0 6 F≠0
  · have drop (i : I) : aGg (aSW ρ i)^(min (μ i) 8-6) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 6 F) :=
      nz4 hu.le hz (hp i).divides
    have hn : iter 0 2 (iter 0 6 F)=0 := by
      change iter 0 (2+6) F=0 at hn8
      unfold iter at hn8 ⊢
      rw [Function.iterate_add_apply] at hn8
      exact hn8
    have hv := τ.nyY g hh hu (nz1.base (n:=6) h6) hn6 8 6 1
      (by decide) drop (fun i j _ => nz3 (n:=1) h6.index (drop i) hn j)
    apply le_trans _ hv
    clear * - hd
    omega
  replace hn6 := not_ne_iff.mp hn6
  have drop (i : I) : aGg (aSW ρ i)^(min (μ i) 8-2) ∣ aHn (aSW ρ i) (word ρ fam i) F :=
    (pow_dvd_pow _ (by omega : min (μ i) 8-2≤μ i-1-1)).trans (abG (abG (hp i).divides))
  have extra (i : I) (j : ℕ) (_ : j≤10) : aGg (aSW ρ i)^(min (μ i) 8-2-4) ∣
      aHn (aSW ρ i) (word ρ fam i) (iter 0 j F) := by
    by_cases hj : j≤4
    · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj _)).trans (ny5 h0.index (drop i) j)
    by_cases hj' : j=5
    · subst j
      by_cases hm : 7≤μ i
      · exact (pow_dvd_pow _ (by omega : min (μ i) 8-2-4≤2)).trans
          (nAh hu.le (hp i).divides hm hz)
      rw [show min (μ i) 8-2-4=0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 6≤j by omega)
    have hzero : iter 0 j F=0 := by
      rw [hl,add_comm]
      unfold iter at hn6 ⊢
      rw [Function.iterate_add_apply,hn6]
      exact nAw l
    rw [hzero,map_zero]
    exact dvd_zero _
  have hv := τ.nyY g hh hu (nz1.base (n:=0) h0) (nAW ht) 8 2 4
    (by decide) drop extra
  apply le_trans _ hv
  clear * - hd
  omega

open aaa.adI.Triple.nz0

private theorem nAB (j : ℕ) (hl : j≤8)
    (hu : Raw.index H≤6) (hw : Raw.index (crest H)≤0) (hj : aaa.adI.Triple.nz0.joint H=0)
    (h : aGg α^m ∣ aHn α β H) :
    aGg α^(Odd.Basis.due m j) ∣ aHn α β (iter 0 j (crest H)) := by
  unfold Odd.Basis.due
  have hbase := ny5 hw (nz7 hu h) j
  by_cases ha : (2*min m 8-2*j)/3 ≤ min m 8-2-j
  · rw [max_eq_left ha]
    exact hbase
  rw [max_eq_right (by omega)]
  interval_cases j
  · exact (pow_dvd_pow _ (by omega : (2*min m 8-2*0)/3 ≤ min m 3-1)).trans (nAj α β hu h)
  · exact (pow_dvd_pow _ (by omega : (2*min m 8-2*1)/3 ≤ min m 4-2)).trans (nAk α β hu h)
  · exact (pow_dvd_pow _ (by omega : (2*min m 8-2*2)/3 ≤ min m 5-3)).trans (nAl α β hu hj h)
  · exact (pow_dvd_pow _ (by omega : (2*min m 8-2*3)/3 ≤ min m 6-4)).trans (nAm α β hu hj h)
  · exact (pow_dvd_pow _ (by omega : (2*min m 8-2*4)/3 ≤ min m 7-5)).trans (nAn α β hu hj h)
  · exact (pow_dvd_pow _ (by omega : (2*min m 8-2*5)/3 ≤ min m 8-6)).trans (nAo α β hu hj h)
  · exact (pow_dvd_pow _ (by omega : (2*min m 8-2*6)/3 ≤ min m 8-7)).trans (nAp α β hu h)
  · omega
  · omega

theorem Trace.nz8 (τ : Trace ρ fam D S) (g : bgO ρ fam R E)
    (hh : aTz fam jets R H) (hu : Raw.index H=6)
    (ht : bgm.bgp H=2)
    (hp : ∀ i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
    (hb : H.totalDegree≤11) (hq : adH.aeA H=2) (_hs : aTw H≤14)
    (hd : 560<D.natDegree) :
    1493400 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  by_cases hz : crest H=0
  · exact τ.nA1 g hh hu ht hp hb hz hd
  have hs := Slice.start hu hb
  have hj := nAR hs
  have h0 : nz1 H (aaa.adI.Triple.nz0.joint H) 4 0 := ⟨hj.degree.trans (by decide),hj.idx,hj.cost⟩
  have h6 := nz5 h0 6
  by_cases hn6 : iter 0 6 (aaa.adI.Triple.nz0.joint H)≠0
  · have drop (i : I) : aGg (aSW ρ i)^(min (μ i) 8-7) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 6 (aaa.adI.Triple.nz0.joint H)) :=
      nAs _ _ hu.le (hp i).divides
    have hv := τ.nyY g hh hu (nz1.base (n:=8) h6) hn6 8 7 1
      (by decide) drop (by
        intro i j _
        rw [show min (μ i) 8-7-1=0 by omega,pow_zero]
        exact one_dvd _)
    apply le_trans _ hv
    clear * - hd
    omega
  replace hn6 := not_ne_iff.mp hn6
  by_cases hn : aaa.adI.Triple.nz0.joint H ≠ 0
  · have drop (i : I) : aGg (aSW ρ i)^(min (μ i) 8-3) ∣
        aHn (aSW ρ i) (word ρ fam i) (aaa.adI.Triple.nz0.joint H) :=
      nAq _ _ hu.le (nAC hq) (hp i).divides
    have extra (i : I) (j : ℕ) (_ : j≤10) : aGg (aSW ρ i)^(min (μ i) 8-3-4) ∣
        aHn (aSW ρ i) (word ρ fam i) (iter 0 j (aaa.adI.Triple.nz0.joint H)) := by
      by_cases hj' : j≤4
      · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj' _)).trans (ny5 h0.index (drop i) j)
      by_cases he : j=5
      · rw [he,Nat.sub_sub]
        exact nAr _ _ hu.le (hp i).divides
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 6≤j by omega)
      have hzero : iter 0 j (aaa.adI.Triple.nz0.joint H)=0 := by
        rw [hl,add_comm]
        unfold iter at hn6 ⊢
        rw [Function.iterate_add_apply,hn6]
        exact nAw l
      rw [hzero,map_zero]
      exact dvd_zero _
    have hv := τ.nyY g hh hu (nz1.base (n:=2) h0) hn 8 3 4
      (by decide) drop extra
    apply le_trans _ hv
    clear * - hd
    omega
  replace hn := not_ne_iff.mp hn
  have hc := nAQ hs
  obtain ⟨P,he,hn',hR,hM⟩ := hc.flatten hz (131071+D.natDegree)
  have hv : Odd.Basis.nz2 (aSW ρ) (word ρ fam) μ P := by
    intro i j h
    exact nzn he (by omega) (nAB j h hu.le hc.idx hn (hp i).divides)
  exact Odd.Basis.adO τ.nzr (by have := τ.anE;omega) (by omega) hn' hR hv hM

end aaa.aap
end
end EightBasis
end
/- End quadratic degree eleven. -/
end
section
noncomputable section
namespace aaa.Odd
open Polynomial Finset
open scoped Classical
def nFl:aeQ:=⟨0,24900,37550,163500,
 fun i=>([0,21589000000,39419500000,63735785400,86358771366,107394862356,128193495138,148022403800,170994268800,192296234200,212686819670][i]?).getD 0,
 fun j i=>((if j=3 then [0,21589000000,43178000000,64767000000,86356000000,107945000000,129534000000,151123000000,172712000000,194301000000,215890000000] else if j=4 then [0,21589000000,43178000000,64767000000,86358771366,107947771366,129536771366,151125771366,172717542732,194306542732,215895542732] else [0,21589000000,43178000000,64767000000,86356000000,107945000000,129534000000,151123000000,172712000000,194301000000,215890000000])[i]?).getD 0,
 215903385000⟩
def nFn:List Row:=[
  ⟨0,0,100000⟩,
  ⟨100000,50000,0⟩,
  ⟨144300,32700,0⟩,
  ⟨188243,23357,1⟩,
  ⟨241764,16667,0⟩,
  ⟨299862,12517,0⟩,
  ⟨300200,12500,0⟩,
  ⟨370200,10000,0⟩,
  ⟨384754,9617,0⟩,
  ⟨433550,8333,0⟩]
theorem nFm:gaW nFl 10 178276 131961:=
 checked (rows:=nFn) (by decide+kernel)
def nFk(m j:ℕ):=max (min m 9-2-j) ((2*min m 9+2-2*j)/3)
theorem nFi:Covers nFk nFl 100000 9 850200:=by
 intro m i j r a q p hi hj hr
 unfold nFk at hi hj hr
 change 850200≤0*(2*q+j)+24900*(a+i)+37550*(3*p+2*r)+100000*(9-m)
 omega
theorem nFj:Covers (fun m j=>nFk (m-1) j) nFl 100000 10 850200:=by
 intro m i j r a q p hi hj hr
 have h:=nFi (m-1) i j r a q p hi hj hr
 exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
end aaa.Odd
end
noncomputable section
namespace aaa.adI
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace fZ2
theorem nFc(hpair:adH.aeA H≤2):pd 2 (pd 2 (pd 2 H))=0:=by
 by_contra he
 obtain⟨x,hx⟩:=support_nonempty.mpr he
 have hy:=kSp 2 3 (H:=H) hx
 have ht:=(Finset.le_sup (f:=Finsupp.weight aag.tag) hy).trans hpair
 rw[aag.aem] at ht
 simp at ht
 omega
theorem nFd(hu:Raw.index H=6)(he:bgm.bgp H=2)
  (hb:H.totalDegree≤13):pd 3 (pd 3 H)≠0:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,heq⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (Finsupp.weight bgm.tag)
 have hp:Finsupp.weight bgm.tag x=2:=heq.symm.trans he
 rw[bgm.aem] at hp
 have hq:ord x≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 have hv:=j60 hx ((le_totalDegree hx).trans (show H.totalDegree≤16 by omega))
 rw[ad8] at hq
 unfold cut at hv
 rw[hp,show x 2=0 by omega,show x 1=0 by omega] at hv
 intro hz
 apply hv
 change iter 0 _ (pd 3 (pd 3 H))=0
 rw[hz]
 exact nCp _
theorem nFe(hf:F.totalDegree≤n)(hj:n<j):iter 0 j F=0:=by
 by_contra he
 obtain⟨x,hx⟩:=support_nonempty.mpr he
 have hg:=(le_totalDegree (kSp 0 j hx)).trans hf
 change (x+Finsupp.single 0 j).degree≤n at hg
 rw[map_add Finsupp.degree,Finsupp.degree_single] at hg
 omega
theorem nEY(hi:Raw.index F≤0)(hd:F.totalDegree≤11)(hz:pd 0 F=0):
  F.totalDegree≤0:=by
 apply Finset.sup_le
 intro x hx
 have hw:=(Finset.le_sup (f:=ord) hx).trans hi
 have h:=j60 hx ((le_totalDegree hx).trans (show F.totalDegree≤16 by omega))
 rw[ad8] at hw
 unfold cut at h
 rw[show x 1=0 by omega,show x 2=0 by omega,show x 3=0 by omega] at h
 change iter 0 (x 0) F≠0 at h
 change x.degree≤0
 rw[adW]
 by_cases h0:x 0=0
 · omega
 obtain⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero h0
 rw[hr,kSk,hz,nCp] at h
 exact False.elim (h rfl)
structure nEV(H F:ahI k) (b n w:ℕ):Prop where
 size:F.totalDegree≤b-n
 index:Raw.index F≤w
 height:∀d,F≠0→altitude d F+n*d≤altitude d H
theorem nEV.start(hu:Raw.index H=6)(hb:H.totalDegree≤b):nEV H H b 0 6:=
 ⟨hb,hu.le,fun d _=>by simp⟩
theorem nEV.step(h:nEV H F b n w)(i:Coord):
  nEV H (pd i F) b (n+1) (w-i.val):=by
 refine⟨(hNs i h.size).trans (by omega),f4Z i h.index,?_⟩
 intro d hn
 have ht:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 have:=aKW i hn d
 rw[Nat.add_mul,one_mul];omega
theorem nEV.add(hf:nEV H F b n w)(hg:nEV H G b n w):
  nEV H (F+G) b n w:=by
 refine⟨(totalDegree_add _ _).trans (max_le hf.size hg.size),?_,?_⟩
 · apply Finset.sup_le
   intro x hx
   rcases mem_union.mp (support_add hx) with hh|hh
   · exact(Finset.le_sup (f:=Finsupp.weight Fin.val) hh).trans hf.index
   · exact(Finset.le_sup (f:=Finsupp.weight Fin.val) hh).trans hg.index
 intro d hn
 have hlim (x:Shape) (hx:x∈(F+G).support):
   ((F+G).coeff x).natDegree+d*x.degree+n*d≤altitude d H:=by
  have hf' (h:x∈F.support):=(Nat.add_le_add_right (Raw.af6 d F x h) _).trans
   (hf.height d (support_nonempty.mp ⟨x,h⟩))
  have hg' (h:x∈G.support):=(Nat.add_le_add_right (Raw.af6 d G x h) _).trans
   (hg.height d (support_nonempty.mp ⟨x,h⟩))
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  by_cases hf0:x∈F.support
  · by_cases hg0:x∈G.support
    · exact(Nat.add_le_add_right (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) _) _).trans
       (by have:=hf' hf0;have:=hg' hg0;omega)
    · rw[notMem_support_iff.mp hg0,add_zero]
      exact hf' hf0
  · rw[notMem_support_iff.mp hf0,zero_add]
    exact hg' ((mem_union.mp (support_add hx)).resolve_left hf0)
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hh:n*d≤altitude d H:=(Nat.le_add_left ..).trans (hlim x hx)
 exact(Nat.le_sub_iff_add_le hh).mp (aFw.mpr fun x hx=>
  (Nat.le_sub_iff_add_le hh).mpr (hlim x hx))
theorem nEV.scale(hf:nEV H F b n w)(a:ℕ):nEV H (a•F) b n w:=by
 induction a with
 | zero=>
  rw[zero_smul]
  exact⟨by simp,by simp[Raw.index,weightedTotalDegree],fun d hn=>(hn rfl).elim⟩
 | succ a ih=>rw[succ_nsmul];exact ih.add hf
variable(α β:k)
local notation "T" => aHn α β
local notation "z" => aGg α
private theorem nFf{rowX rowY:ahI k}{a b:ℕ}(h:rowX^a∣rowY)(h':rowX^b∣rowY):
  rowX^(max a b)∣rowY:=by
 rcases le_total a b with h₀|h₀
 · rwa[max_eq_right h₀]
 rwa[max_eq_left h₀]
private theorem nEZ(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))).totalDegree≤1)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-8-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 rw[show min m 9-8-1=0 by omega,pow_zero]
 exact one_dvd _
private theorem nE0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (hd:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))).totalDegree≤7)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-4-4)∣T (iter 0 j ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 by_cases ho:7<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤7:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h1K α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))
   simpa only[map_add,map_nsmul] using (h1L α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   simpa only[map_add,map_nsmul] using (h2Y α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   simpa only[map_add,map_nsmul] using (h2Z α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   simpa only[map_add,map_nsmul] using (hZz α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   simpa only[map_add,map_nsmul] using (hZC α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   simpa only[map_add,map_nsmul] using (hZD α β hi h222 h0 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))))
   simpa only[map_add,map_nsmul] using (hZE α β hi h222 h0 h)
private theorem nE1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-7-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 by_cases ho:3<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (hZF α β hi h222 h1 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   exact hZH α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact hZI α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact hZJ α β hi h222 h0 h
private theorem nE2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
  (hd:(pd 1 (pd 2 (pd 3 H))).totalDegree≤9)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-3-4)∣T (iter 0 j (pd 1 (pd 2 (pd 3 H)))):=by
 by_cases ho:9<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤9:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h1N α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 1 (pd 2 (pd 3 H))))
   exact h1O α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))
   exact h1R α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))
   exact h1S α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))
   exact h24 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))
   exact h26 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   exact hZK α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   exact hZL α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact hZM α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact hZN α β hi h222 h0 h
private theorem nE3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-7-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 by_cases ho:3<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (hZO α β hi h222 h1 h2 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact hZP α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact hZQ α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact hZR α β hi h222 h
private theorem nE4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))).totalDegree≤5)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-6-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 by_cases ho:5<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤5:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h27 α β hi h222 h1 h3 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))
   exact h29 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))
   exact hZS α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact hZT α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact hZU α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact hZV α β hi h222 h4 h
private theorem nE5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (hd:(pd 1 (pd 1 (pd 1 (pd 3 H)))).totalDegree≤8)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-4-2)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 by_cases ho:8<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤8:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h1W α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))
   exact h1X α β hi h222 h3 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))
   exact h1Y α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))
   exact h3a α β hi h222 h5 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))
   exact h3b α β hi h222 h5 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))
   exact hZX α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact hZY α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact hZZ α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact hZ1 α β hi h222 h4 h
private theorem nFg(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(aaa.Odd.nFk m j)∣T (iter 0 j (pd 3 (pd 3 H))):=by
 unfold aaa.Odd.nFk
 interval_cases j
 · have h₁:=(nFf (nFf (h1l α β hi h222 h) (h1k α β hi h222 h)) (h1j α β hi h222 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (nFf (h1r α β hi h222 h) (h1p α β hi h222 h)) (h1o α β hi h222 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (nFf (h1y α β hi h222 h) (h1v α β hi h222 h)) (h1s α β hi h222 h6 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (nFf (h1F α β hi h222 h) (h1B α β hi h222 h6 h1 h3 h)) (h1A α β hi h222 h6 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (h1H α β hi h222 h6 h1 h3 h) (h1G α β hi h222 h6 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (h2V α β hi h222 h5 h1 h3 h) (h2T α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (h2X α β hi h222 h) (h2W α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(hZw α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(hZx α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · rw[show max (min m 9-2-9) ((2*min m 9+2-2*9)/3)=0 by omega,pow_zero]
   exact one_dvd _
 · rw[show max (min m 9-2-10) ((2*min m 9+2-2*10)/3)=0 by omega,pow_zero]
   exact one_dvd _
theorem nEW{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
  (g:Odd.nyO pin msg (131071+δ) 178276)
  (hu:Raw.index H=6)(hb:H.totalDegree≤12)
  (hpair:adH.aeA H≤2)(he:bgm.bgp H=2)
  (hp:∀i,aGg (pin i)^(μ i)∣aHn (pin i) (msg i) H)
  (hD:δ≤890)
  (take:∀(F:ahI k)(n:ℕ),nEV H F 12 n 0→F.totalDegree≤10 →
   F≠0→ ∀(κ e:ℕ),e≤9-κ →
    (∀i,aGg (pin i)^(min (μ i) 9-κ)∣aHn (pin i) (msg i) F) →
    (∀i, ∀j≤10,aGg (pin i)^(min (μ i) 9-κ-e)∣aHn (pin i) (msg i) (iter 0 j F)) →
    (9-κ)*178276+(9-κ-e)*83868+n*(131071+δ) ≤
     (∑i,(9-μ i))+altitude (131071+δ) H):
  1604804≤(∑i,(9-μ i))+altitude (131071+δ) H+12*(890-δ):=by
 by_contra! fail
 have h222:=nFc hpair
 have h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  by_contra hn
  have hs:nEV H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) 12 11 0:=
   ((((((((((((nEV.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 8 1 Dp
   (fun i=>hZy _ _ hu.le h222 (hp i))
   (fun i=>nEZ _ _ hu.le h222 hs.size (hp i))
  omega
 have h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  by_contra hn
  have hs:nEV H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) 12 5 0:=
   (((((((((nEV.start hu hb).step 2).step 1).step 1).step 1).step 1).add (((((((nEV.start hu hb).step 2).step 2).step 1).step 1).step 0).scale 8)).add (((((((nEV.start hu hb).step 3).step 1).step 1).step 1).step 0).scale 8)).add (((((((nEV.start hu hb).step 3).step 2).step 1).step 0).step 0).scale 24))
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 4 4 Dp
   (fun i=>h1K _ _ hu.le h222 (hp i))
   (fun i=>nE0 _ _ hu.le h222 h0 hs.size (hp i))
  omega
 have h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  by_contra hn
  have hs:nEV H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) 12 9 0:=
   ((((((((((nEV.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 7 1 Dp
   (fun i=>hZF _ _ hu.le h222 h1 (hp i))
   (fun i=>nE1 _ _ hu.le h222 h0 h1 hs.size (hp i))
  omega
 have h3:(pd 1 (pd 2 (pd 3 H)))=0:=by
  by_contra hn
  have hs:nEV H (pd 1 (pd 2 (pd 3 H))) 12 3 0:=
   ((((nEV.start hu hb).step 3).step 2).step 1)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 3 4 Dp
   (fun i=>h1N _ _ hu.le h222 (hp i))
   (fun i=>nE2 _ _ hu.le h222 h0 h1 h2 hs.size (hp i))
  omega
 have h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
  by_contra hn
  have hs:nEV H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) 12 9 0:=
   ((((((((((nEV.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 7 1 Dp
   (fun i=>hZO _ _ hu.le h222 h1 h2 (hp i))
   (fun i=>nE3 _ _ hu.le h222 h0 h1 h2 h3 hs.size (hp i))
  omega
 have h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  by_contra hn
  have hs:nEV H (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) 12 7 0:=
   ((((((((nEV.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 6 1 Dp
   (fun i=>h27 _ _ hu.le h222 h1 h3 (hp i))
   (fun i=>nE4 _ _ hu.le h222 h0 h1 h2 h3 h4 hs.size (hp i))
  omega
 have h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  by_contra hn
  have hs:nEV H (pd 1 (pd 1 (pd 1 (pd 3 H)))) 12 4 0:=
   (((((nEV.start hu hb).step 3).step 1).step 1).step 1)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 4 2 Dp
   (fun i=>h1W _ _ hu.le h222 (hp i))
   (fun i=>nE5 _ _ hu.le h222 h0 h1 h2 h3 h4 h5 hs.size (hp i))
  omega
 have hne:=nFd hu he (hb.trans Dp)
 let x:Shape:=Finsupp.equivFunOnFinite.symm ![0,0,0,2]
 have hx:ord x=6:=by rw[ad8];rfl
 have hl:x.degree=2:=by rw[adW];rfl
 have hc:cut x H=(pd 3 (pd 3 H)):=rfl
 have hn:cut x H≠0:=hc.symm ▸ hne
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤10+x.degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=nzN hu hx hmax hn (131071+δ)
 rw[hl] at hm
 have hv (i:ι) (j:ℕ) (hj:j≤10):
   aGg (pin i)^(Odd.nFk (μ i) j) ∣
    aHn (pin i) (msg i) (iter 0 j (cut x H)):=by
  rw[hc]
  exact nFg _ _ hu.le h222 h0 h1 h2 h3 h4 h5 h6 (hp i) j hj
 have ad3:=Odd.nz6 g (by omega) Odd.nFm hn' hr Odd.nFi
  (μ:=μ) (fun i j hj=>nzn hp' (by omega) (hv i j hj)) hm
 change 222874828800+163500*((131071+δ)*(10+2))≤215903385000 +
  163500*(altitude (131071+δ) H)+100000*∑i,(9-μ i) at ad3
 omega
private theorem nE6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))).totalDegree≤1)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-9-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))):=by
 rw[show min m 10-9-1=0 by omega,pow_zero]
 exact one_dvd _
private theorem nE7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (hd:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))).totalDegree≤7)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-5-4)∣T (iter 0 j ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 by_cases ho:7<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤7:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h2p α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   simpa only[map_add,map_nsmul] using (h3g α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   simpa only[map_add,map_nsmul] using (h3h α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   simpa only[map_add,map_nsmul] using (hZ8 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   simpa only[map_add,map_nsmul] using (hZ9 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   simpa only[map_add,map_nsmul] using (h0b α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))))
   simpa only[map_add,map_nsmul] using (h0d α β hi h222 h0 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))))
   simpa only[map_add,map_nsmul] using (h0e α β hi h222 h0 h)
private theorem nE8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-8-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 by_cases ho:3<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h0f α β hi h222 h1 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact h0g α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact h0h α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   exact h0i α β hi h222 h0 h
private theorem nE9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
  (hd:(pd 1 (pd 2 (pd 3 H))).totalDegree≤10)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-3-5)∣T (iter 0 j (pd 1 (pd 2 (pd 3 H)))):=by
 by_cases ho:10<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤10:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h2q α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 1 (pd 2 (pd 3 H))))
   exact h2r α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))
   exact h2s α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))
   exact h2t α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))
   exact h3i α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))
   exact h3j α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   exact h0k α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   exact h0l α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact h0m α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact h0n α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   exact h0j α β hi h222 h0 h
private theorem nFa(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-8-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
 by_cases ho:3<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h0o α β hi h222 h1 h2 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact h0p α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact h0q α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))
   exact h0r α β hi h222 h
private theorem nFb(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (hd:(pd 1 (pd 1 (pd 1 (pd 3 H)))).totalDegree≤9)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-4-4)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 by_cases ho:9<j
 · rw[nFe hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤9:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (h2u α β hi h222 h3 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))
   exact h2v α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))
   exact h2y α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))
   exact h3k α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))
   exact h3l α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))
   exact h0t α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact h0w α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact h0x α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact h0y α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))
   exact h0z α β hi h222 h4 h
private theorem nFh(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(aaa.Odd.nFk (m-1) j)∣T (iter 0 j (pd 0 (pd 3 (pd 3 H)))):=by
 unfold aaa.Odd.nFk
 interval_cases j
 · have h₁:=(nFf (nFf (h1Z α β hi h222 h) (h2b α β hi h222 h)) (h2a α β hi h222 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (nFf (h2c α β hi h222 h) (h2h α β hi h222 h)) (h2f α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (nFf (h2i α β hi h222 h) (h2k α β hi h222 h5 h3 h)) (h2j α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (nFf (h2l α β hi h222 h) (h2n α β hi h222 h5 h3 h1 h)) (h2m α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (h3c α β hi h222 h5 h1 h3 h) (h3d α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (h3e α β hi h222 h5 h1 h3 h) (h3f α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nFf (hZ3 α β hi h222 h) (hZ4 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(hZ5 α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(hZ6 α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · rw[show max (min (m-1) 9-2-9) ((2*min (m-1) 9+2-2*9)/3)=0 by omega,pow_zero]
   exact one_dvd _
 · rw[show max (min (m-1) 9-2-10) ((2*min (m-1) 9+2-2*10)/3)=0 by omega,pow_zero]
   exact one_dvd _
theorem nEX{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
  (g:Odd.nyO pin msg (131071+δ) 178276)
  (hu:Raw.index H=6)(hb:H.totalDegree≤13)
  (hpair:adH.aeA H≤2)(he:bgm.bgp H=2)
  (hp:∀i,aGg (pin i)^(μ i)∣aHn (pin i) (msg i) H)
  (hD:δ≤890)
  (take:∀(F:ahI k)(n:ℕ),nEV H F 13 n 0→F.totalDegree≤10 →
   F≠0→ ∀(κ e:ℕ),e≤10-κ →
    (∀i,aGg (pin i)^(min (μ i) 10-κ)∣aHn (pin i) (msg i) F) →
    (∀i, ∀j≤10,aGg (pin i)^(min (μ i) 10-κ-e)∣aHn (pin i) (msg i) (iter 0 j F)) →
    (10-κ)*178276+(10-κ-e)*83868+n*(131071+δ) ≤
     (∑i,(10-μ i))+altitude (131071+δ) H):
  1757732≤(∑i,(10-μ i))+altitude (131071+δ) H+13*(890-δ):=by
 by_contra! fail
 have h222:=nFc hpair
 have h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  by_contra hn
  have hs:nEV H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) 13 12 0:=
   (((((((((((((nEV.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 9 1 Dp
   (fun i=>hZ7 _ _ hu.le h222 (hp i))
   (fun i=>nE6 _ _ hu.le h222 hs.size (hp i))
  omega
 have h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  by_contra hn
  have hs:nEV H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) 13 6 0:=
   (((((((((((nEV.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).add ((((((((nEV.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).scale 45)).add ((((((((nEV.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).scale 180)).add ((((((((nEV.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).scale 180)).add ((((((((nEV.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).scale 360))
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 5 4 Dp
   (fun i=>h2p _ _ hu.le h222 (hp i))
   (fun i=>nE7 _ _ hu.le h222 h0 hs.size (hp i))
  omega
 have h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  by_contra hn
  have hs:nEV H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) 13 10 0:=
   (((((((((((nEV.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 8 1 Dp
   (fun i=>h0f _ _ hu.le h222 h1 (hp i))
   (fun i=>nE8 _ _ hu.le h222 h0 h1 hs.size (hp i))
  omega
 have h3:(pd 1 (pd 2 (pd 3 H)))=0:=by
  by_contra hn
  have hs:nEV H (pd 1 (pd 2 (pd 3 H))) 13 3 0:=
   ((((nEV.start hu hb).step 3).step 2).step 1)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 3 5 Dp
   (fun i=>h2q _ _ hu.le h222 (hp i))
   (fun i=>nE9 _ _ hu.le h222 h0 h1 h2 hs.size (hp i))
  omega
 have h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
  by_contra hn
  have hs:nEV H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) 13 10 0:=
   (((((((((((nEV.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 8 1 Dp
   (fun i=>h0o _ _ hu.le h222 h1 h2 (hp i))
   (fun i=>nFa _ _ hu.le h222 h0 h1 h2 h3 hs.size (hp i))
  omega
 have h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  by_contra hn
  have hs:nEV H (pd 1 (pd 1 (pd 1 (pd 3 H)))) 13 4 0:=
   (((((nEV.start hu hb).step 3).step 1).step 1).step 1)
  have ad3:=take _ _ hs (hs.size.trans Dp) hn 4 4 Dp
   (fun i=>h2u _ _ hu.le h222 h3 (hp i))
   (fun i=>nFb _ _ hu.le h222 h0 h1 h2 h3 h4 hs.size (hp i))
  omega
 have hne:=nFd hu he (hb.trans Dp)
 have hne':pd 0 (pd 3 (pd 3 H))≠0:=by
  intro hz
  have hs:nEV H (pd 3 (pd 3 H)) 13 2 0:=((nEV.start hu hb).step 3).step 3
  have hd:=nEY hs.index hs.size hz
  have hdrop:=fun i=>h2o _ _ hu.le h222 (hp i)
  have ad3:=take _ _ hs (hd.trans Dp) hne 2 0 Dp
   hdrop (fun i j hj=>by
    by_cases hj0:j=0
    · subst j
      simpa only[kSm,Nat.sub_zero] using hdrop i
    rw[nFe hd (by omega),map_zero]
    exact dvd_zero _)
  omega
 let x:Shape:=Finsupp.equivFunOnFinite.symm ![1,0,0,2]
 have hx:ord x=6:=by rw[ad8];rfl
 have hl:x.degree=3:=by rw[adW];rfl
 have hc:cut x H=(pd 0 (pd 3 (pd 3 H))):=rfl
 have hn:cut x H≠0:=hc.symm ▸ hne'
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤10+x.degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=nzN hu hx hmax hn (131071+δ)
 rw[hl] at hm
 have hv (i:ι) (j:ℕ) (hj:j≤10):
   aGg (pin i)^(Odd.nFk (μ i-1) j) ∣
    aHn (pin i) (msg i) (iter 0 j (cut x H)):=by
  rw[hc]
  exact nFh _ _ hu.le h222 h0 h1 h2 h3 h4 h5 (hp i) j hj
 have ad3:=Odd.nz6 g (by omega) Odd.nFm hn' hr Odd.nFj
  (μ:=μ) (fun i j hj=>nzn hp' (by omega) (hv i j hj)) hm
 change 222874828800+163500*((131071+δ)*(10+3))≤215903385000 +
  163500*(altitude (131071+δ) H)+100000*∑i,(10-μ i) at ad3
 omega
end fZ2
end Triple
end aaa.adI
end
section FrontBounds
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
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
open adH
variable{F G:ahI k}
open adI.Triple.fZ2
theorem Trace.nFp(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (hb:H.totalDegree≤12)(hpair:adH.aeA H≤2)
  (hs:adH.aTw H≤15)(he:bgm.bgp H=2)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤890):
  1604804≤(∑i,(9-μ i))+altitude (131071+D.natDegree) H+12*(890-D.natDegree):=by
 refine nEW τ.nzr hu hb hpair he (μ:=μ) (fun i=>(hp i).divides) hD ?_
 intro F n hf hd hn κ e he' hdrop hextra
 have hbase:nCl H F n:=by
  refine⟨aF7.mpr ⟨hd,hf.index⟩,?_⟩
  intro P d hP hne
  exact(Nat.add_le_add_right (aKZ hP F) _).trans (hf.height d hn)
 exact τ.nyY g hh hu hbase hn 9 κ e he' (μ:=μ) hdrop hextra
theorem Trace.nFo(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (hb:H.totalDegree≤13)(hpair:adH.aeA H≤2)
  (hs:adH.aTw H≤16)(he:bgm.bgp H=2)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤890):
  1757732≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+13*(890-D.natDegree):=by
 refine nEX τ.nzr hu hb hpair he (μ:=μ) (fun i=>(hp i).divides) hD ?_
 intro F n hf hd hn κ e he' hdrop hextra
 have hbase:nCl H F n:=by
  refine⟨aF7.mpr ⟨hd,hf.index⟩,?_⟩
  intro P d hP hne
  exact(Nat.add_le_add_right (aKZ hP F) _).trans (hf.height d hn)
 exact τ.nyY g hh hu hbase hn 10 κ e he' (μ:=μ) hdrop hextra
end aaa.aap
end
end FrontBounds
end
section
section NineScalar
noncomputable section
namespace aaa.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:aeQ}{α β:k}
def due(m j:ℕ):ℕ:=max (min m 9-2-j) ((min m 9+1-j)/2)
def nzy:aeQ:=⟨300000,0,0,600000,
 fun i=>([0,64767000000,143410200000,222053400000,300696600000,379339800000,457983000000,536626200000,615269400000,693912600000][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,143410200000,222053400000,286820400000,379339800000,444106800000,536626200000,615269400000,693912600000] else if j=4 then [0,64767000000,143410200000,208177200000,300696600000,379339800000,444106800000,536626200000,615269400000,693912600000] else [0,64767000000,143410200000,208177200000,286820400000,379339800000,457983000000,536626200000,615269400000,693912600000])[i]?).getD 0,
 713075400000⟩
def nzA:List Row:=[
  ⟨0,0,300000⟩,
  ⟨300000,0,300000⟩,
  ⟨600000,0,300000⟩,
  ⟨900000,0,300000⟩,
  ⟨1200000,0,300000⟩,
  ⟨1500000,0,300000⟩,
  ⟨1800000,0,300000⟩,
  ⟨2100000,0,300000⟩,
  ⟨2400000,0,300000⟩]
theorem nzz:gaW nzy 9 178276 131961:=
 checked (rows:=nzA) (by decide+kernel)
theorem nyZ:Covers due nzy 300000 9 2700000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2700000≤300000*(2*q+j)+0*(a+i)+0*(3*p+2*r)+300000*(9-m)
 omega
def nzE:aeQ:=⟨112500,187500,0,412500,
 fun i=>([0,64767000000,121510825000,184832025000,250010125000,308916733522,364826175000,428549124240,489095500000,547587945624][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else if j=4 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000])[i]?).getD 0,
 582903000000⟩
def nzG:List Row:=[
  ⟨0,0,300000⟩,
  ⟨325000,137500,0⟩,
  ⟨475000,62500,50000⟩,
  ⟨600000,50000,62500⟩,
  ⟨716668,45833,3⟩,
  ⟨825000,37500,0⟩,
  ⟨963470,31730,10⟩,
  ⟨1090000,27500,0⟩,
  ⟨1208844,24264,12⟩]
theorem nzF:gaW nzE 9 178276 131961:=
 checked (rows:=nzG) (by decide+kernel)
theorem ny1:Covers due nzE 300000 9 2325000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2325000≤112500*(2*q+j)+187500*(a+i)+0*(3*p+2*r)+300000*(9-m)
 omega
def nzB:aeQ:=⟨120000,120000,30000,450000,
 fun i=>([0,64767000000,118258500000,192276300000,258106000000,315551800000,382752450000,446059924620,504961200000,571797868100][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else if j=4 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000])[i]?).getD 0,
 582903000000⟩
def nzD:List Row:=[
  ⟨0,0,300000⟩,
  ⟨300000,150000,0⟩,
  ⟨500000,50000,100000⟩,
  ⟨600000,50000,100000⟩,
  ⟨700000,50000,0⟩,
  ⟨862500,37500,37500⟩,
  ⟨969235,34615,5⟩,
  ⟨1080000,30000,0⟩,
  ⟨1221190,26470,10⟩]
theorem nzC:gaW nzB 9 178276 131961:=
 checked (rows:=nzD) (by decide+kernel)
theorem ny0:Covers due nzB 300000 9 2400000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2400000≤120000*(2*q+j)+120000*(a+i)+30000*(3*p+2*r)+300000*(9-m)
 omega
end M9
end aaa.Odd
end
noncomputable section
namespace aaa.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:aeQ}{α β:k}
variable{L B R S:ℕ}
structure Data(pin msg:ι→k) (μ:ι→ℕ) (d L:ℕ) (F:k[X][X]):Prop where
 nz:F≠0
 size:F.natDegree≤9
 ny2:∀i j,j≤9→(Polynomial.X-C (pin i))^(due (μ i) j)∣(taylor (C (msg i)) F).coeff j
 mass:height d F+d*2≤L
def Goal(μ:ι→ℕ)(d L:ℕ):Prop:=
 1585300≤(∑i,(9-μ i))+(L+(500*(L-1538000)+999)/1000)+22*(131961-d)
def nyQ(pin msg:ι→k)(d:ℕ)(w:aeQ)(F:k[X][X])(B:ℕ):Prop:=
 ∃i,Entry pin msg d w F i∧i+w.tax*(131961*(9-F.natDegree))≤B
theorem Data.aNg(a:Data pin msg μ d L F)(g:nyO pin msg d 178276)(hd:d≤131961)
  (h:Covers due w 300000 9 S)(hf:nyQ pin msg d w F B):
  262144*S+w.tax*(d*11)≤B+w.tax*L+300000*∑i,(9-μ i):=by
 obtain⟨i,he,hc⟩:=hf
 have hu:=Nat.mul_le_mul_left w.tax (Nat.mul_le_mul_right (9-F.natDegree) hd)
 have hs:d*F.natDegree+d*(9-F.natDegree)=d*9:=by rw[←Nat.mul_add,Nat.add_sub_of_le a.size]
 unfold Entry at he
 have ha:=sum_le_sum fun i (_:i∈univ)=>nzt a.nz a.size h (a.ny2 i)
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at ha
 have hb:=Nat.mul_le_mul_left w.tax a.mass
 rw[Nat.mul_add] at hb
 rw[show d*11=d*9+d*2 by omega,←hs,Nat.mul_add,Nat.mul_add]
 omega
def atH(w:aeQ)(ban us:List ℕ)(R base B:ℕ):Bool:=
 (List.range (R+1)).all fun t=>
  decide (base+us[t]?.getD 0+w.tax*(131961*(R-t))≤B) &&
  (List.range (R+1)).all fun i=>
   decide (0< i→i+t≤R→i∉ban →
    w.one i+us[t]?.getD 0≤us[i+t]?.getD 0)
variable[CharP k 2130706433]
variable{ban us:List ℕ}{base:ℕ}
theorem residue(g:nyO pin msg d 178276)(hd:d≤131961)(hw:gaW w 9 178276 131961)
  (hf:F≠0)(h:F.natDegree≤R)(hr:R≤9)
  (ht:atH w ban us R base B=true)
  (hs:∀P:k[X][X],Irreducible P→ P∣F→ P.natDegree∉ban):
  Entry pin msg d w F (us[F.natDegree]?.getD 0):=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu=>exact ny4 g hw hf (natDegree_eq_zero_of_isUnit hu) _
 | mul G P hg hp ih=>
  have he:=natDegree_mul hp.ne_zero hg
  rw[he] at h ⊢
  have hh:=ih hg (by omega) (fun rowX hx hxg=>hs rowX hx (dvd_mul_of_dvd_right hxg _))
  by_cases hz:P.natDegree=0
  · exact Entry.mul hp.ne_zero hg (ny4 g hw hp.ne_zero hz 0) hh (by simp[hz])
  have hc:=nzI hp (by omega) (by omega)
  have h₁:=ny3 g hd hw hc (by omega) (by omega)
  have hl:=(Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ht G.natDegree
   (List.mem_range.mpr (by omega)))).2
  have hu:=of_decide_eq_true (List.all_eq_true.mp hl P.natDegree (List.mem_range.mpr (by omega)))
  exact Entry.mul hp.ne_zero hg h₁ hh (hu (by omega) h (hs P hp (dvd_mul_right ..)))
theorem gjz(ht:atH w ban us R base B=true)
  (h:G.natDegree≤R)(hF:F.natDegree=(9-R)+G.natDegree)(hr:R≤9)
  (he:Entry pin msg d w F (base+us[G.natDegree]?.getD 0)):
  nyQ pin msg d w F B:=by
 refine⟨_,he,?_⟩
 rw[show 9-F.natDegree=R-G.natDegree by omega]
 exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ht G.natDegree
   (List.mem_range.mpr (by omega)))).1
end M9
end aaa.Odd
end
noncomputable section
namespace aaa.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:aeQ}{α β:k}
variable{L B R S:ℕ}
variable[CharP k 2130706433]
theorem distinct(hp:Irreducible F)(hq:Irreducible G)
  (hf:0<F.natDegree)(hg:0<G.natDegree)(hu:F.natDegree+G.natDegree≤10)
  (he:¬ F∣G):Regular (F*G):=by
 obtain⟨hf₁,hf₂⟩:=nzI hp hf (by omega)
 obtain⟨hg₁,hg₂⟩:=nzI hq hg (by omega)
 refine⟨hf₁.mul hg₁,?_⟩
 rw[Polynomial.map_mul]
 apply hf₂.mul hg₂
 apply(nyW hp hf.ne').coprime_iff_not_dvd.mpr
 exact fun h=>he (hf₁.dvd_of_fraction_map_dvd_fraction_map h)
theorem nzw(α β:k)(hg:G≠0)(h:F∣G):
  tag α β 2 1 F≤tag α β 2 1 G:=by
 obtain⟨P,rfl⟩:=h
 rw[bGM _ _ _ _ (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
 omega
theorem nzv(α β:k)(hp:Irreducible F)(hq:Irreducible G)(h:F∣G):
  tag α β 2 1 F=tag α β 2 1 G:=
 le_antisymm (nzw α β hq.ne_zero h) (nzw α β hp.ne_zero (hp.associated_of_dvd hq h).symm.dvd)
def total(pin msg:ι→k)(F:k[X][X]):= ∑i,tag (pin i) (msg i) 2 1 F
theorem nzT(pin msg:ι→k)(hf:F≠0)(hg:G≠0):
  total pin msg (F*G)=total pin msg F+total pin msg G:=by
 simp only[total,bGM _ _ _ _ hf hg,sum_add_distrib]
theorem nzR(g:nyO pin msg d 178276)(hf:F≠0)(h:F.natDegree=0):
  total pin msg F≤2*height d F:=by
 have he:=eq_C_of_natDegree_eq_zero h
 have h₀:F.coeff 0≠0:=by intro hz;exact hf (he.trans (by rw[hz,map_zero]))
 have hm:=g.roots _ (fun i=>rootMultiplicity (pin i) (F.coeff 0)) h₀ (fun i=>pow_rootMultiplicity_dvd _ _)
 rw[he,nza _ h₀]
 simp only[total,nzO _ _ _ _ h₀,←mul_sum]
 exact Nat.mul_le_mul_left 2 hm
theorem nzS(g:nyO pin msg d 178276)(hp:Irreducible P)
  (h:P.natDegree=n+1)(hn:n<10):
  total pin msg P+d*(n+1)+178276≤(n+1)*262144+d+height d P:=by
 have h₀:=cfV d hp.ne_zero
 rw[h] at h₀
 have ha:=nzu g h (scalar hn) (Nat.add_sub_of_le h₀).symm
 have hb:∀i,tag (pin i) (msg i) 2 1 P≤n+full n P (pin i) (msg i):=by
  intro i
  have hu:=nzP (pin i) (msg i) 2 1 (hp.isPrimitive (by omega))
  rw[one_mul] at hu
  unfold full
  split<;>omega
 have hl:=sum_le_sum fun i (_:i∈univ)=>hb i
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib] at hl
 unfold total
 omega
variable{P₁ P₂ P₃ Q₁ Q₂:k[X][X]}
theorem bd1(g:nyO pin msg d 178276)(hd:d≤131961)
  (p₁:Irreducible P₁)(p₂:Irreducible P₂)(p₃:Irreducible P₃)
  (q₁:Irreducible Q₁)(q₂:Irreducible Q₂)
  (hp₁:P₁.natDegree=1)(hp₂:P₂.natDegree=1)(hp₃:P₃.natDegree=1)
  (hq₁:Q₁.natDegree=3)(hq₂:Q₂.natDegree=3)
  (hp:P₁∣P₂)(hp':P₁∣P₃)(hq:Q₁∣Q₂)
  (hg:G≠0)(hz:G.natDegree=0)
  (a:Data pin msg μ d L (P₁*(P₂*(P₃*(Q₁*(Q₂*G))))) ):
  Goal μ d L:=by
 have e:=eq_C_of_natDegree_eq_zero hz
 have h₀:G.coeff 0≠0:=by intro h;exact hg (e.trans (by rw[h,map_zero]))
 have n₂:=mul_ne_zero q₂.ne_zero hg
 have n₁:=mul_ne_zero q₁.ne_zero n₂
 have m₃:=mul_ne_zero p₃.ne_zero n₁
 have m₂:=mul_ne_zero p₂.ne_zero m₃
 have kBB:∀i,10≤tag (pin i) (msg i) 2 1 (P₁*(P₂*(P₃*(Q₁*(Q₂*G))))) +
   tag (pin i) (msg i) 2 1 P₁+2*(9-μ i):=by
  intro i
  have ht:=nzt a.nz a.size nyZ (a.ny2 i)
  have hm:9≤tag (pin i) (msg i) 2 1 (P₁*(P₂*(P₃*(Q₁*(Q₂*G)))))+(9-μ i):=by
   simp only[aeQ.cost,aeQ.value,nzy,zero_mul,add_zero] at ht
   omega
  rw[bGM _ _ _ _ p₁.ne_zero m₂,bGM _ _ _ _ p₂.ne_zero m₃,bGM _ _ _ _ p₃.ne_zero n₁,
   bGM _ _ _ _ q₁.ne_zero n₂,bGM _ _ _ _ q₂.ne_zero hg,←nzv _ _ p₁ p₂ hp,
   ←nzv _ _ p₁ p₃ hp',←nzv _ _ q₁ q₂ hq,e,nzO _ _ _ _ h₀] at hm ⊢
  omega
 have hb:=sum_le_sum fun i (_:i∈univ)=>kBB i
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at hb
 change 262144*10≤total pin msg (P₁*(P₂*(P₃*(Q₁*(Q₂*G))))) +
   total pin msg P₁+2*∑i,(9-μ i) at hb
 rw[nzT _ _ p₁.ne_zero m₂,nzT _ _ p₂.ne_zero m₃,nzT _ _ p₃.ne_zero n₁,
  nzT _ _ q₁.ne_zero n₂,nzT _ _ q₂.ne_zero hg] at hb
 have ha:=a.mass
 rw[fQX _ p₁.ne_zero m₂,fQX _ p₂.ne_zero m₃,fQX _ p₃.ne_zero n₁,
  fQX _ q₁.ne_zero n₂,fQX _ q₂.ne_zero hg] at ha
 have t₁:=nzS (n:=0) g p₁ hp₁ Dp
 have t₂:=nzS (n:=0) g p₂ hp₂ Dp
 have t₃:=nzS (n:=0) g p₃ hp₃ Dp
 have u₁:=nzS (n:=2) g q₁ hq₁ Dp
 have u₂:=nzS (n:=2) g q₂ hq₂ Dp
 have z:=nzR g hg hz
 have a₂:=cfV d p₂.ne_zero
 have a₃:=cfV d p₃.ne_zero
 have b₁:=cfV d q₁.ne_zero
 have b₂:=cfV d q₂.ne_zero
 rw[hp₂] at a₂
 rw[hp₃] at a₃
 rw[hq₁] at b₁
 rw[hq₂] at b₂
 unfold Goal
 omega
end M9
end aaa.Odd
end
noncomputable section
namespace aaa.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:aeQ}{α β:k}
variable{L B R S:ℕ}
theorem Data.ny7(a:Data pin msg μ d L F)(g:nyO pin msg d 178276)(hd:d≤131961)
  (h:nyQ pin msg d nzy F 636924400000):Goal μ d L:=by
 have hu:=a.aNg g hd nyZ h
 change 707788800000+600000*(d*11)≤636924400000+600000*L+300000*∑i,(9-μ i) at hu
 unfold Goal
 omega
theorem Data.ny9(a:Data pin msg μ d L F)(g:nyO pin msg d 178276)(hd:d≤131961)
  (h:nyQ pin msg d nzE F 559540212500):Goal μ d L:=by
 have hu:=a.aNg g hd ny1 h
 change 609484800000+412500*(d*11)≤559540212500+412500*L+300000*∑i,(9-μ i) at hu
 unfold Goal
 omega
theorem Data.ny8(a:Data pin msg μ d L F)(g:nyO pin msg d 178276)(hd:d≤131961)
  (h:nyQ pin msg d nzB F 575997050000):Goal μ d L:=by
 have hu:=a.aNg g hd ny0 h
 change 629145600000+450000*(d*11)≤575997050000+450000*L+300000*∑i,(9-μ i) at hu
 unfold Goal
 omega
variable[CharP k 2130706433]
theorem bIM{G0:k[X][X]}(a:Data pin msg μ d L G0)
  (g:nyO pin msg d 178276)(hd:d≤131961):Goal μ d L:=by
 have n0:=a.nz
 have k0:=a.size
 by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G0
 · obtain⟨P1,p1,k1,G1,rfl⟩:=b1
   have n1:=right_ne_zero_of_mul n0
   have l1:=natDegree_mul p1.ne_zero n1
   by_cases b4:∃P:k[X][X],Irreducible P∧P.natDegree=4∧P∣G1
   · obtain⟨P2,p2,k2,G2,rfl⟩:=b4
     have n2:=right_ne_zero_of_mul n1
     have l2:=natDegree_mul p2.ne_zero n2
     apply a.ny8 g hd
     have eqm:(P1*(P2*G2))=((P1*P2)*G2):=by ring
     rw[eqm]
     have tv:atH nzB [] [0,64767000000,129534000000,194301000000,259068000000] 4 315551800000 575997050000=true:=by decide+kernel
     have hr:G2.natDegree≤4:=by omega
     have es:=residue g hd nzC n2 hr Dp tv (by
      simp)
     have dp0:(P1*P2).natDegree=5:=by rw[natDegree_mul p1.ne_zero p2.ne_zero];omega
     have ep0:=ny3 g hd nzC (nzH p1 p2 (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
     rw[dp0] at ep0
     have ee0:=Entry.mul (mul_ne_zero p1.ne_zero p2.ne_zero) n2 ep0 es le_rfl
     apply gjz (F:=((P1*P2)*G2)) tv hr (by rw[←eqm];omega) Dp
     have cost:nzB.one 5=315551800000:=by decide+kernel
     simpa only[←Nat.add_assoc,cost] using ee0
   by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G1
   · obtain⟨P2,p2,k2,G2,rfl⟩:=b1
     have n2:=right_ne_zero_of_mul n1
     have l2:=natDegree_mul p2.ne_zero n2
     by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G2
     · obtain⟨P3,p3,k3,G3,rfl⟩:=b1
       have n3:=right_ne_zero_of_mul n2
       have l3:=natDegree_mul p3.ne_zero n3
       by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G3
       · obtain⟨P4,p4,k4,G4,rfl⟩:=b1
         have n4:=right_ne_zero_of_mul n3
         have l4:=natDegree_mul p4.ne_zero n4
         by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G4
         · obtain⟨P5,p5,k5,G5,rfl⟩:=b1
           have n5:=right_ne_zero_of_mul n4
           have l5:=natDegree_mul p5.ne_zero n5
           by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G5
           · obtain⟨P6,p6,k6,G6,rfl⟩:=b1
             have n6:=right_ne_zero_of_mul n5
             have l6:=natDegree_mul p6.ne_zero n6
             apply a.ny7 g hd
             have tv:atH nzy [4] [0,79230600000,158461200000,237691800000] 3 388602000000 636924400000=true:=by decide+kernel
             have hr:G6.natDegree≤3:=by omega
             have es:=residue g hd nzz n6 hr Dp tv (by
              intro rowY hy hyG hb
              simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
              · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _) _) _)⟩)
             have ep5:=ny3 g hd nzz (nzI p6 (by omega) (by omega)) (by omega) (by omega)
             rw[k6] at ep5
             have ee5:=Entry.mul p6.ne_zero n6 ep5 es le_rfl
             have ep4:=ny3 g hd nzz (nzI p5 (by omega) (by omega)) (by omega) (by omega)
             rw[k5] at ep4
             have ee4:=Entry.mul p5.ne_zero (mul_ne_zero p6.ne_zero n6) ep4 ee5 le_rfl
             have ep3:=ny3 g hd nzz (nzI p4 (by omega) (by omega)) (by omega) (by omega)
             rw[k4] at ep3
             have ee3:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6)) ep3 ee4 le_rfl
             have ep2:=ny3 g hd nzz (nzI p3 (by omega) (by omega)) (by omega) (by omega)
             rw[k3] at ep2
             have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6))) ep2 ee3 le_rfl
             have ep1:=ny3 g hd nzz (nzI p2 (by omega) (by omega)) (by omega) (by omega)
             rw[k2] at ep1
             have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6)))) ep1 ee2 le_rfl
             have ep0:=ny3 g hd nzz (nzI p1 (by omega) (by omega)) (by omega) (by omega)
             rw[k1] at ep0
             have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6))))) ep0 ee1 le_rfl
             apply gjz (F:=(P1*(P2*(P3*(P4*(P5*(P6*G6))))))) tv hr (by omega) Dp
             have cost:nzy.one 1+nzy.one 1+nzy.one 1+nzy.one 1+nzy.one 1+nzy.one 1=388602000000:=by decide+kernel
             simpa only[←Nat.add_assoc,cost] using ee0
           apply a.ny8 g hd
           have tv:atH nzB [1,4] [0,59422950000,118845900000,192276300000,251699250000] 4 323835000000 575997050000=true:=by decide+kernel
           have hr:G5.natDegree≤4:=by omega
           have es:=residue g hd nzC n5 hr Dp tv (by
            intro rowY hy hyG hb
            simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
            rcases hb with hb | hb
            · exact b1 ⟨rowY,hy,hb,hyG⟩
            · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _) _)⟩)
           have ep4:=ny3 g hd nzC (nzI p5 (by omega) (by omega)) (by omega) (by omega)
           rw[k5] at ep4
           have ee4:=Entry.mul p5.ne_zero n5 ep4 es le_rfl
           have ep3:=ny3 g hd nzC (nzI p4 (by omega) (by omega)) (by omega) (by omega)
           rw[k4] at ep3
           have ee3:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero n5) ep3 ee4 le_rfl
           have ep2:=ny3 g hd nzC (nzI p3 (by omega) (by omega)) (by omega) (by omega)
           rw[k3] at ep2
           have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)) ep2 ee3 le_rfl
           have ep1:=ny3 g hd nzC (nzI p2 (by omega) (by omega)) (by omega) (by omega)
           rw[k2] at ep1
           have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5))) ep1 ee2 le_rfl
           have ep0:=ny3 g hd nzC (nzI p1 (by omega) (by omega)) (by omega) (by omega)
           rw[k1] at ep0
           have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)))) ep0 ee1 le_rfl
           apply gjz (F:=(P1*(P2*(P3*(P4*(P5*G5)))))) tv hr (by omega) Dp
           have cost:nzB.one 1+nzB.one 1+nzB.one 1+nzB.one 1+nzB.one 1=323835000000:=by decide+kernel
           simpa only[←Nat.add_assoc,cost] using ee0
         apply a.ny8 g hd
         have tv:atH nzB [1,4] [0,59422950000,118845900000,192276300000,251699250000,315551800000] 5 259068000000 575997050000=true:=by decide+kernel
         have hr:G4.natDegree≤5:=by omega
         have es:=residue g hd nzC n4 hr Dp tv (by
          intro rowY hy hyG hb
          simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with hb | hb
          · exact b1 ⟨rowY,hy,hb,hyG⟩
          · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _)⟩)
         have ep3:=ny3 g hd nzC (nzI p4 (by omega) (by omega)) (by omega) (by omega)
         rw[k4] at ep3
         have ee3:=Entry.mul p4.ne_zero n4 ep3 es le_rfl
         have ep2:=ny3 g hd nzC (nzI p3 (by omega) (by omega)) (by omega) (by omega)
         rw[k3] at ep2
         have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero n4) ep2 ee3 le_rfl
         have ep1:=ny3 g hd nzC (nzI p2 (by omega) (by omega)) (by omega) (by omega)
         rw[k2] at ep1
         have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4)) ep1 ee2 le_rfl
         have ep0:=ny3 g hd nzC (nzI p1 (by omega) (by omega)) (by omega) (by omega)
         rw[k1] at ep0
         have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4))) ep0 ee1 le_rfl
         apply gjz (F:=(P1*(P2*(P3*(P4*G4))))) tv hr (by omega) Dp
         have cost:nzB.one 1+nzB.one 1+nzB.one 1+nzB.one 1=259068000000:=by decide+kernel
         simpa only[←Nat.add_assoc,cost] using ee0
       by_cases b3:∃P:k[X][X],Irreducible P∧P.natDegree=3∧P∣G3
       · obtain⟨P4,p4,k4,G4,rfl⟩:=b3
         have n4:=right_ne_zero_of_mul n3
         have l4:=natDegree_mul p4.ne_zero n4
         by_cases b3:∃P:k[X][X],Irreducible P∧P.natDegree=3∧P∣G4
         · obtain⟨P5,p5,k5,G5,rfl⟩:=b3
           have n5:=right_ne_zero_of_mul n4
           have l5:=natDegree_mul p5.ne_zero n5
           by_cases h12:P1∣P2
           · by_cases h13:P1∣P3
             · by_cases h45:P4∣P5
               · exact bd1 g hd p1 p2 p3 p4 p5 k1 k2 k3 k4 k5 h12 h13 h45 n5 (by omega) a
               apply a.ny9 g hd
               have eqm:(P1*(P2*(P3*(P4*(P5*G5)))))=(P1*(P2*(P3*((P4*P5)*G5)))):=by ring
               rw[eqm]
               have tv:atH nzE [] [0] 0 559127175000 559540212500=true:=by decide+kernel
               have hr:G5.natDegree≤0:=by omega
               have es:=residue g hd nzF n5 hr Dp tv (by
                simp)
               have dp3:(P4*P5).natDegree=6:=by rw[natDegree_mul p4.ne_zero p5.ne_zero];omega
               have ep3:=ny3 g hd nzF (distinct p4 p5 (by omega) (by omega) (by omega) h45) (by omega) (by omega)
               rw[dp3] at ep3
               have ee3:=Entry.mul (mul_ne_zero p4.ne_zero p5.ne_zero) n5 ep3 es le_rfl
               have ep2:=ny3 g hd nzF (nzI p3 (by omega) (by omega)) (by omega) (by omega)
               rw[k3] at ep2
               have ee2:=Entry.mul p3.ne_zero (mul_ne_zero (mul_ne_zero p4.ne_zero p5.ne_zero) n5) ep2 ee3 le_rfl
               have ep1:=ny3 g hd nzF (nzI p2 (by omega) (by omega)) (by omega) (by omega)
               rw[k2] at ep1
               have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero (mul_ne_zero p4.ne_zero p5.ne_zero) n5)) ep1 ee2 le_rfl
               have ep0:=ny3 g hd nzF (nzI p1 (by omega) (by omega)) (by omega) (by omega)
               rw[k1] at ep0
               have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero (mul_ne_zero p4.ne_zero p5.ne_zero) n5))) ep0 ee1 le_rfl
               apply gjz (F:=(P1*(P2*(P3*((P4*P5)*G5))))) tv hr (by rw[←eqm];omega) Dp
               have cost:nzE.one 1+nzE.one 1+nzE.one 1+nzE.one 6=559127175000:=by decide+kernel
               simpa only[←Nat.add_assoc,cost] using ee0
             apply a.ny8 g hd
             have eqm:(P1*(P2*(P3*(P4*(P5*G5)))))=((P1*P3)*(P2*(P4*(P5*G5)))):=by ring
             rw[eqm]
             have tv:atH nzB [] [0] 0 567578100000 575997050000=true:=by decide+kernel
             have hr:G5.natDegree≤0:=by omega
             have es:=residue g hd nzC n5 hr Dp tv (by
              simp)
             have ep3:=ny3 g hd nzC (nzI p5 (by omega) (by omega)) (by omega) (by omega)
             rw[k5] at ep3
             have ee3:=Entry.mul p5.ne_zero n5 ep3 es le_rfl
             have ep2:=ny3 g hd nzC (nzI p4 (by omega) (by omega)) (by omega) (by omega)
             rw[k4] at ep2
             have ee2:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero n5) ep2 ee3 le_rfl
             have ep1:=ny3 g hd nzC (nzI p2 (by omega) (by omega)) (by omega) (by omega)
             rw[k2] at ep1
             have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)) ep1 ee2 le_rfl
             have dp0:(P1*P3).natDegree=2:=by rw[natDegree_mul p1.ne_zero p3.ne_zero];omega
             have ep0:=ny3 g hd nzC (distinct p1 p3 (by omega) (by omega) (by omega) h13) (by omega) (by omega)
             rw[dp0] at ep0
             have ee0:=Entry.mul (mul_ne_zero p1.ne_zero p3.ne_zero) (mul_ne_zero p2.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5))) ep0 ee1 le_rfl
             apply gjz (F:=((P1*P3)*(P2*(P4*(P5*G5))))) tv hr (by rw[←eqm];omega) Dp
             have cost:nzB.one 2+nzB.one 1+nzB.one 3+nzB.one 3=567578100000:=by decide+kernel
             simpa only[←Nat.add_assoc,cost] using ee0
           apply a.ny8 g hd
           have eqm:(P1*(P2*(P3*(P4*(P5*G5)))))=((P1*P2)*(P3*(P4*(P5*G5)))):=by ring
           rw[eqm]
           have tv:atH nzB [] [0] 0 567578100000 575997050000=true:=by decide+kernel
           have hr:G5.natDegree≤0:=by omega
           have es:=residue g hd nzC n5 hr Dp tv (by
            simp)
           have ep3:=ny3 g hd nzC (nzI p5 (by omega) (by omega)) (by omega) (by omega)
           rw[k5] at ep3
           have ee3:=Entry.mul p5.ne_zero n5 ep3 es le_rfl
           have ep2:=ny3 g hd nzC (nzI p4 (by omega) (by omega)) (by omega) (by omega)
           rw[k4] at ep2
           have ee2:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero n5) ep2 ee3 le_rfl
           have ep1:=ny3 g hd nzC (nzI p3 (by omega) (by omega)) (by omega) (by omega)
           rw[k3] at ep1
           have ee1:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)) ep1 ee2 le_rfl
           have dp0:(P1*P2).natDegree=2:=by rw[natDegree_mul p1.ne_zero p2.ne_zero];omega
           have ep0:=ny3 g hd nzC (distinct p1 p2 (by omega) (by omega) (by omega) h12) (by omega) (by omega)
           rw[dp0] at ep0
           have ee0:=Entry.mul (mul_ne_zero p1.ne_zero p2.ne_zero) (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5))) ep0 ee1 le_rfl
           apply gjz (F:=((P1*P2)*(P3*(P4*(P5*G5))))) tv hr (by rw[←eqm];omega) Dp
           have cost:nzB.one 2+nzB.one 1+nzB.one 3+nzB.one 3=567578100000:=by decide+kernel
           simpa only[←Nat.add_assoc,cost] using ee0
         apply a.ny8 g hd
         have tv:atH nzB [1,3,4] [0,59422950000,118845900000,178268850000] 3 386577300000 575997050000=true:=by decide+kernel
         have hr:G4.natDegree≤3:=by omega
         have es:=residue g hd nzC n4 hr Dp tv (by
          intro rowY hy hyG hb
          simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with hb | hb | hb
          · exact b1 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right hyG _)⟩
          · exact b3 ⟨rowY,hy,hb,hyG⟩
          · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _)⟩)
         have ep3:=ny3 g hd nzC (nzI p4 (by omega) (by omega)) (by omega) (by omega)
         rw[k4] at ep3
         have ee3:=Entry.mul p4.ne_zero n4 ep3 es le_rfl
         have ep2:=ny3 g hd nzC (nzI p3 (by omega) (by omega)) (by omega) (by omega)
         rw[k3] at ep2
         have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero n4) ep2 ee3 le_rfl
         have ep1:=ny3 g hd nzC (nzI p2 (by omega) (by omega)) (by omega) (by omega)
         rw[k2] at ep1
         have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4)) ep1 ee2 le_rfl
         have ep0:=ny3 g hd nzC (nzI p1 (by omega) (by omega)) (by omega) (by omega)
         rw[k1] at ep0
         have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4))) ep0 ee1 le_rfl
         apply gjz (F:=(P1*(P2*(P3*(P4*G4))))) tv hr (by omega) Dp
         have cost:nzB.one 1+nzB.one 1+nzB.one 1+nzB.one 3=386577300000:=by decide+kernel
         simpa only[←Nat.add_assoc,cost] using ee0
       apply a.ny9 g hd
       have tv:atH nzE [1,3,4] [0,54471037500,121510825000,175981862500,243021650000,308916733522,364826175000] 6 194301000000 559540212500=true:=by decide+kernel
       have hr:G3.natDegree≤6:=by omega
       have es:=residue g hd nzF n3 hr Dp tv (by
        intro rowY hy hyG hb
        simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with hb | hb | hb
        · exact b1 ⟨rowY,hy,hb,hyG⟩
        · exact b3 ⟨rowY,hy,hb,hyG⟩
        · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _)⟩)
       have ep2:=ny3 g hd nzF (nzI p3 (by omega) (by omega)) (by omega) (by omega)
       rw[k3] at ep2
       have ee2:=Entry.mul p3.ne_zero n3 ep2 es le_rfl
       have ep1:=ny3 g hd nzF (nzI p2 (by omega) (by omega)) (by omega) (by omega)
       rw[k2] at ep1
       have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero n3) ep1 ee2 le_rfl
       have ep0:=ny3 g hd nzF (nzI p1 (by omega) (by omega)) (by omega) (by omega)
       rw[k1] at ep0
       have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero n3)) ep0 ee1 le_rfl
       apply gjz (F:=(P1*(P2*(P3*G3)))) tv hr (by omega) Dp
       have cost:nzE.one 1+nzE.one 1+nzE.one 1=194301000000:=by decide+kernel
       simpa only[←Nat.add_assoc,cost] using ee0
     apply a.ny8 g hd
     have tv:atH nzB [1,4] [0,59422950000,118845900000,192276300000,251699250000,315551800000,384552600000,446059924620] 7 129534000000 575997050000=true:=by decide+kernel
     have hr:G2.natDegree≤7:=by omega
     have es:=residue g hd nzC n2 hr Dp tv (by
      intro rowY hy hyG hb
      simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with hb | hb
      · exact b1 ⟨rowY,hy,hb,hyG⟩
      · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right hyG _)⟩)
     have ep1:=ny3 g hd nzC (nzI p2 (by omega) (by omega)) (by omega) (by omega)
     rw[k2] at ep1
     have ee1:=Entry.mul p2.ne_zero n2 ep1 es le_rfl
     have ep0:=ny3 g hd nzC (nzI p1 (by omega) (by omega)) (by omega) (by omega)
     rw[k1] at ep0
     have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero n2) ep0 ee1 le_rfl
     apply gjz (F:=(P1*(P2*G2))) tv hr (by omega) Dp
     have cost:nzB.one 1+nzB.one 1=129534000000:=by decide+kernel
     simpa only[←Nat.add_assoc,cost] using ee0
   apply a.ny8 g hd
   have tv:atH nzB [1,4] [0,59422950000,118845900000,192276300000,251699250000,315551800000,384552600000,446059924620,507828100000] 8 64767000000 575997050000=true:=by decide+kernel
   have hr:G1.natDegree≤8:=by omega
   have es:=residue g hd nzC n1 hr Dp tv (by
    intro rowY hy hyG hb
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb | hb
    · exact b1 ⟨rowY,hy,hb,hyG⟩
    · exact b4 ⟨rowY,hy,hb,hyG⟩)
   have ep0:=ny3 g hd nzC (nzI p1 (by omega) (by omega)) (by omega) (by omega)
   rw[k1] at ep0
   have ee0:=Entry.mul p1.ne_zero n1 ep0 es le_rfl
   apply gjz (F:=(P1*G1)) tv hr (by omega) Dp
   have cost:nzB.one 1=64767000000:=by decide+kernel
   simpa only[←Nat.add_assoc,cost] using ee0
 apply a.ny9 g hd
 have tv:atH nzE [1] [0,54471037500,121510825000,184832025000,250010125000,308916733522,371520950000,434842150000,500020250000,558926858522] 9 0 559540212500=true:=by decide+kernel
 have hr:G0.natDegree≤9:=by omega
 have es:=residue g hd nzF n0 hr Dp tv (by
  intro rowY hy hyG hb
  simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
  · exact b1 ⟨rowY,hy,hb,hyG⟩)
 apply gjz (F:=G0) tv hr (by omega) Dp
 simpa only[zero_add] using es
end M9
end aaa.Odd
end
set_option backward.isDefEq.respectTransparency true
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
private theorem nzk(h:nyM α (pd 2 (pd 2 (aHn α β (H)))) r n)
  (h₀:nyM α (pd 2 (aHn α β (pd 0 (H)))) (r+3) n):
  nyM α (pd 2 (aHn α β (pd 3 (H)))) r n:=by
 have hu:IsUnit (cc (6)):=by
  rw[map_ofNat]
  exact aI7 (cc)
 refine nyM.trim (u:=6) hu ?_ h₀
 rw[show aGg α^3*(pd 2 (aHn α β (pd 0 (H))))+cc (6)*(pd 2 (aHn α β (pd 3 (H)))) =
    pd 2 (pd 2 (aHn α β (H))) by
  simp only[f42,map_ofNat,pderiv_mul,map_add,f44,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
private theorem nzm(ho:Raw.index H≤6)
  (h:aGg α^m∣aHn α β H)(hj:j≤9)(hm:j< m):
  aGg α∣aHn α β (iter 0 j (pd 3 (pd 3 H))):=by
 have s:dWq α β H 6 (j+2):=front (r:=6) (n:=j+2) h (by omega)
 have s0:dWq α β (pd 0 H) 6 (j+1):=dWq.down (n:=j+1) s ho (by omega)
 have s00:dWq α β (pd 0 (pd 0 H)) 6 j:=dWq.down (n:=j) s0 (f4Z 0 ho) (by omega)
 have s3:dWq α β (pd 3 H) 3 (j+1):=
  nyV (r:=3) (n:=j+1) (front (r:=3) (n:=j+1) (aJE 2 h) (by omega)) s0
 have s03:dWq α β (pd 0 (pd 3 H)) 3 j:=
  dWq.down (n:=j) s3 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3)) (by omega)
 have s30:dWq α β (pd 3 (pd 0 H)) 3 j:=by
  rw[pderiv_comm 3 0 H]
  exact s03
 have s2_0:nyM α (pd 2 (aHn α β (pd 0 H))) 3 j:=by
  simpa only[f42,map_ofNat] using nyM.join (v:=6) (r:=3) (q:=3) s00 s30
 have s2_3:=nzk (r:=0) (n:=j)
  (front (r:=0) (n:=j) (aJE 2 (aJE 2 h)) (by omega)) s2_0
 have s33:dWq α β (pd 3 (pd 3 H)) 0 j:=nyV (r:=0) (n:=j) s2_3 s03
 have h0:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 simpa only[Nat.sub_zero,kSm] using
  (dOO (α:=α) (β:=β) h0 (show j≤14 by omega) (Nat.zero_le j)).mp (s33 j le_rfl)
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
variable{F G:ahI k}{α β:k}
open adI.Triple.fZ2
private theorem nzl(ho:Raw.index H≤6)
  (h:aGg α^m∣aHn α β H)(j:ℕ)(hj:j≤9):
  aGg α^(Odd.M9.due m j)∣aHn α β (iter 0 j (pd 3 (pd 3 H))):=by
 have h0:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 by_cases ha:Odd.M9.due m j≤ m-1-1-j
 · exact(pow_dvd_pow _ ha).trans (ny5 h0 (abG (abG h)) j)
 by_cases hb:Odd.M9.due m j≤ min m 7-1-j
 · exact(pow_dvd_pow _ hb).trans (ny5 h0 (nzK h) j)
 unfold Odd.M9.due at *
 by_cases hc:max (min m 9-2-j) ((min m 9+1-j)/2)≤1
 · apply(pow_dvd_pow _ hc).trans
   rw[pow_one]
   exact nzm ho h hj (by omega)
 rcases show j=5∨j=6 by omega with rfl|rfl
 · exact(pow_dvd_pow _ (show _≤2 by omega)).trans (ny6 ho h (by omega))
 exact(pow_dvd_pow _ (show _≤2 by omega)).trans (nzU ho h (by omega))
theorem Trace.nzq(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (ht:bgm.bgp H=2)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hb:H.totalDegree≤11)(hq:adH.aeA H=2)(hs:aTw H≤14)
  (hd:560<D.natDegree)(htop:D.natDegree≤890):
  let L:=altitude (131071+D.natDegree) H
  1585300≤(∑i,(9-μ i))+(L+(500*(L-1538000)+999)/1000)+22*(890-D.natDegree):=by
 intro L
 have hx:ord (nyS 0 0 2)=6:=by rw[nyU]<;>decide
 have hl:(nyS 0 0 2).degree=2:=by rw[moj]<;>decide
 have hn:cut (nyS 0 0 2) H≠0:=by
  rw[nyT]
  exact hNE ht
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤9+(nyS 0 0 2).degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=nzN hu hx hmax hn (131071+D.natDegree)
 rw[hl] at hm
 have hv (i:I) (j:ℕ) (hj:j≤9):
   aGg (aSW ρ i)^(Odd.M9.due (μ i) j) ∣
    aHn (aSW ρ i) (word ρ fam i) (iter 0 j (cut (nyS 0 0 2) H)):=by
  rw[nyT]
  exact nzl hu.le (hp i).divides j hj
 have ha:Odd.M9.Data (aSW ρ) (word ρ fam) μ (131071+D.natDegree) L P:=
  ⟨hn',hr,fun i j hj=>nzn hp' (by omega) (hv i j hj),hm⟩
 have hb':=Odd.M9.bIM ha τ.nzr (by omega)
 unfold Odd.M9.Goal at hb'
 rw[show 131961-(131071+D.natDegree)=890-D.natDegree by omega] at hb'
 exact hb'
end aaa.aap
end
end NineScalar
section QuadSixteen
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Triple.fZ2.nyP
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae aaa.adH
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "pd" => MvPolynomial.pderiv
variable{k:Type} [Field k][CharP k 2130706433]{a b c d i j m n r:ℕ}
 {F G H:ahI k}{x y:Shape}{α β:k}
/-- Only the order-n derivatives enter a single horizontal row. -/
def Bound(H:ahI k)(n r:ℕ):Prop:=
 ∀i j:ℕ,i+j=n→ r<j→iter 0 i (iter 1 j H)=0
theorem Bound.nzo(h:Bound H (n+1) r):Bound (pd 0 H) n r:=by
 intro i j hq hr
 rw[khN 1 0,←kSk 0]
 exact h _ _ (by omega) hr
theorem Bound.nzp(h:Bound H (n+1) (r+1)):Bound (pd 1 H) n r:=by
 intro i j hq hr
 rw[←kSk 1]
 exact h _ _ (by omega) (by omega)
theorem vanishing(he:∀i j:ℕ,i+j=n→iter 0 i (iter 1 j H)=0):
  iter 0 n (aHn α β H)=0:=by
 induction n generalizing H with
 | zero=>
  have h:H=0:=he 0 0 rfl
  rw[h,map_zero,kSm]
 | succ n ih=>
  have h0:iter 0 n (aHn α β (pd 0 H))=0:=by
   apply ih
   intro i j hq
   rw[khN 1 0,←kSk 0]
   exact he _ _ (by omega)
  have h1:iter 0 n (aHn α β (pd 1 H))=0:=by
   apply ih
   intro i j hq
   rw[←kSk 1]
   exact he _ _ (by omega)
  rw[nzc,h0,h1,mul_zero,add_zero]
theorem leading(ho:Bound H n r):
  ∃B:ahI k,aGg α^r*iter 0 n (aHn α β H) =
   aGg α^n*(term α β H n r+aGg α*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[term]⟩
  | succ r=>exact⟨aGg α^r*aHn α β H,by simp[term,pow_succ'];ring⟩
 | succ n ih=>
  rw[nzc]
  cases r with
  | zero=>
   have h1:iter 0 n (aHn α β (pd 1 H))=0:=by
    apply vanishing
    intro i j hq
    rw[←kSk 1]
    exact ho _ _ (by omega) (by omega)
   obtain⟨B,hB⟩:=ih ho.nzo
   refine⟨B,?_⟩
   simp only[h1,pow_zero,one_mul,add_zero] at hB ⊢
   rw[hB,nzQ,pow_succ' (aGg α) n,mul_assoc]
  | succ r=>
   obtain⟨B,hB⟩:=ih ho.nzo
   obtain⟨C',hC⟩:=ih ho.nzp
   refine⟨B+C',?_⟩
   rw[mul_add,show aGg α^(r+1)*(aGg α*iter 0 n (aHn α β (pd 0 H))) =
    aGg α*(aGg α^(r+1)*iter 0 n (aHn α β (pd 0 H))) by ring,
    hB,pow_succ' (aGg α) r,mul_assoc,hC,←k0B,pow_succ' (aGg α) n]
   ring
theorem row(ho:Bound H n r)(hr:r≤n):
  ∃B:ahI k,iter 0 n (aHn α β H) =
   aGg α^(n-r)*(term α β H n r+aGg α*B):=by
 obtain⟨B,hB⟩:=leading (α:=α) (β:=β) ho
 refine⟨B,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero r (aGh α))
 rw[hB,←mul_assoc,←pow_add,Nat.add_sub_of_le hr]
theorem lower(ho:Bound H n r)(hr:r≤n):
  ∃B:ahI k,iter 0 n (aHn α β H)=aGg α^(n-r)*B:=by
 obtain⟨B,hB⟩:=row (α:=α) (β:=β) ho hr
 exact⟨_,hB⟩
/-- At slope twenty, a term of degree fifteen can be charged immediately.
    When none is present, derivatives of that degree have at most four
    indices different from zero. -/
def nyN(H:ahI k):Prop:=
 ∀x∈H.support,Finsupp.weight adH.slope x=20→x.degree≠15
theorem afN(hs:aTw H=20)(hm:nyN H)
  (hd:a+b+c+d=15)(hu:4<b+c+d):
  iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0:=by
 by_contra hn
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 have h:=kSp 3 _ (kSp 2 _ (kSp 1 _ (kSp 0 _ hy)))
 have hl:Finsupp.weight adH.slope _≤20:=
  (Finset.le_sup (f:=Finsupp.weight adH.slope) h).trans hs.le
 apply hm _ h
 · rw[aei,adW] at hl ⊢
   simp at hl ⊢
   omega
 · rw[aei,adW] at hl
   rw[adW]
   simp at hl ⊢
   omega
theorem bound(hs:aTw H=20)(hm:nyN H)
  (hd:n+a+c+d=15)(hr:r+c+d=4):
  Bound (iter 0 a (iter 2 c (iter 3 d H))) n r:=by
 intro i j he hj
 have shift (l:ℕ) (P:ahI k):
   iter 0 i (iter 1 j (iter 0 l P))=iter 0 (i+l) (iter 1 j P):=by
  induction l with
  | zero=>rfl
  | succ l ih=>
   rw[nzd 0 l,khN 1 0,khN 0 0,ih,Nat.add_succ,nzd 0 (i+l)]
 rw[shift]
 exact afN hs hm (by omega) (by omega)
theorem affine(hs:aTw H=20)(hx:Finsupp.weight adH.slope x=19):
  aTw (cut x H)≤1:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=kSp 3 _ (kSp 2 _ (kSp 1 _ (kSp 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:Finsupp.weight adH.slope (y+x)≤20:=
  (Finset.le_sup (f:=Finsupp.weight adH.slope) h).trans hs.le
 rw[map_add,hx] at hl
 omega
theorem nzM (ho : Raw.index H ≤ 6) (h : aGg α^m ∣ aHn α β H) :
    aGg α^(min m 12 - 10) ∣ aHn α β (iter 0 7 (iter 1 6 H)) := by
 by_cases hm : 11≤m
 · obtain ⟨B,hB⟩ := nzJ (n:=13) ho h (by omega)
   by_cases hm':12≤m
   · rw[show min m 12-10=2 by omega]
     obtain⟨G,hG⟩:=dGr (n:=12) ho h (by omega)
     simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
      show Nat.choose 13 6=1716 by decide,show Nat.choose 13 5=1287 by decide,
      show Nat.choose 12 6=924 by decide,show Nat.choose 12 5=792 by decide,
      Nat.cast_ofNat,one_mul] at hB hG
     apply f46 (f45 (n:=1716) Dp Dp)
     refine⟨8*B-13*G,?_⟩
     linear_combination 8*hB-13*hG
   rw[show min m 12-10=1 by omega,pow_one]
   simp only[pair,term,Nat.reduceSub,
    show Nat.choose 13 6=1716 by decide,show Nat.choose 13 5=1287 by decide,
    Nat.cast_ofNat,one_mul] at hB
   apply f46 (f45 (n:=1716) Dp Dp)
   refine⟨aGg α*B-1287*aHn α β (iter 0 8 (iter 1 5 H)),?_⟩
   linear_combination hB
 rw[show min m 12-10=0 by omega,pow_zero]
 exact one_dvd _
theorem nzj(hs:aTw H=20)(hm:nyN H)(ho:ord x≤6)
  (hd:x.degree=15)(hx:Finsupp.weight adH.slope x=19)
  (h:aGg α^m∣aHn α β H):
  aGg α^(min m 12-11)∣aHn α β (cut x H):=by
 by_cases he:12≤ m
 swap
 · rw[show min m 12-11=0 by omega,pow_zero]
   exact one_dvd _
 rw[show min m 12-11=1 by omega,pow_one]
 have hz:aGg α^12∣aHn α β H:=(pow_dvd_pow _ he).trans h
 rw[aei] at hx
 rw[ad8] at ho
 rw[adW] at hd hx
 have h0:x 0=11:=by omega
 have cases:(x 1=4∧x 2=0∧x 3=0)∨(x 1=3∧x 2=1∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1)∨(x 1=2∧x 2=2∧x 3=0):=by omega
 have hv:Bound (pd 0 H) 14 4:=
  bound (a:=1) (c:=0) (d:=0) hs hm Dp Dp
 unfold cut
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩<;>rw[h0,a,b,c]
 · change aGg α∣aHn α β (iter 0 11 (iter 1 4 H))
   have hu:Bound H 15 4:=
    bound (a:=0) (c:=0) (d:=0) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨W,hW⟩:=nzb 0 15 hz
   rw[hB] at hW
   simp only[term,Nat.reduceSub,show Nat.choose 15 4=1365 by decide,Nat.cast_ofNat] at hW
   apply f46 (f45 (n:=1365) Dp Dp)
   refine⟨W-B,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (aGh α))
   simp only[Nat.cast_ofNat]
   linear_combination hW
 · change aGg α∣aHn α β (iter 0 11 (iter 1 3 (pd 2 H)))
   have hu:Bound (pd 2 H) 14 3:=
    bound (a:=0) (c:=1) (d:=0) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨C',hC⟩:=lower (α:=α) (β:=β) hv Dp
   obtain⟨W,hW⟩:=nzb 0 14 (aJE 1 hz)
   rw[f41,nzg,nzh,nze,hB,hC] at hW
   simp only[term,Nat.reduceSub,show Nat.choose 14 3=364 by decide,Nat.cast_ofNat] at hW
   apply f46 (f45 (n:=728) Dp Dp)
   refine⟨C'-2*B-W,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (aGh α))
   simp only[Nat.cast_ofNat]
   linear_combination -hW
 · change aGg α∣aHn α β (iter 0 11 (iter 1 3 (pd 3 H)))
   have hu:Bound (pd 3 H) 14 3:=
    bound (a:=0) (c:=0) (d:=1) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨C',hC⟩:=lower (α:=α) (β:=β) hv Dp
   obtain⟨W,hW⟩:=nzb 0 14 (aJE 2 hz)
   rw[f42,nzg,nzh,nzi,hB,hC] at hW
   simp only[term,Nat.reduceSub,show Nat.choose 14 3=364 by decide,Nat.cast_ofNat] at hW
   apply f46 (f45 (n:=2184) Dp Dp)
   refine⟨W-aGg α*C'-6*B,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (aGh α))
   simp only[Nat.cast_ofNat]
   linear_combination hW
 · change aGg α∣aHn α β (iter 0 11 (iter 1 2 (pd 2 (pd 2 H))))
   have hu:Bound (pd 2 (pd 2 H)) 13 2:=
    bound (a:=0) (c:=2) (d:=0) hs hm Dp Dp
   have hv':Bound (pd 0 (pd 0 H)) 13 4:=
    bound (a:=2) (c:=0) (d:=0) hs hm Dp Dp
   have hw:Bound (pd 0 (pd 2 H)) 13 3:=
    bound (a:=1) (c:=1) (d:=0) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨C',hC⟩:=lower (α:=α) (β:=β) hv' Dp
   obtain⟨D,hD⟩:=lower (α:=α) (β:=β) hw Dp
   obtain⟨W,hW⟩:=nzb 0 13 (aJE 1 (aJE 1 hz))
   simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,
    nze,nzh,nzg,nzL,hB,hC,hD,
    term,Nat.reduceSub,show Nat.choose 13 2=78 by decide,Nat.cast_ofNat] at hW
   apply f46 (f45 (n:=312) Dp Dp)
   refine⟨W-aGg α*C'+4*D-4*B,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (aGh α))
   simp only[Nat.cast_ofNat]
   linear_combination hW
end aaa.adI.Triple.fZ2.nyP
end
end QuadSixteen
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
theorem Trace.nzx(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (hb:H.totalDegree=16)(hs:aTw H=20)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤890):
  2155586≤(∑i,(12-μ i))+altitude (131071+D.natDegree) H +
   15*(890-D.natDegree):=by
 by_cases hm:nyP.nyN H
 case neg=>
  unfold nyP.nyN at hm
  push Not at hm
  obtain⟨v,hv,ht,hd⟩:=hm
  have h0:v 0<12:=by
   rw[aei,adW] at ht
   rw[adW] at hd
   omega
  have hl:=bgz (aTl ρ) IRSProfile.card_index hp hv (ht.trans hs.symm) h0
   (131071+D.natDegree)
  rw[hd] at hl
  refine le_trans ?_ (Nat.add_le_add_right hl _)
  omega
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨v,hv,ht⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight adH.slope y)
 have ht':Finsupp.weight adH.slope v=20:=ht.symm.trans hs
 have ha:v.degree≠15:=hm v hv ht'
 have hd:v.degree≤16:=(le_totalDegree hv).trans hb.le
 have hi:ord v≤6:=(Finset.le_sup (f:=fun y:Shape=>ord y) hv).trans hu.le
 have h0:0<v 0∧14≤v.degree:=by
  rw[aei,adW] at ht'
  rw[ad8] at hi
  rw[adW]
  omega
 let x:=v-Finsupp.single (0:Fin 4) 1
 have hx:x 0+1=v 0∧x 1=v 1∧x 2=v 2∧x 3=v 3:=by
  simp[x,Finsupp.single_apply];omega
 have hd':x.degree+1=v.degree:=by rw[adW,adW];omega
 have hi':ord x≤6:=by rw[ad8] at hi ⊢;omega
 have ht'':Finsupp.weight adH.slope x=19:=by rw[aei] at ht' ⊢;omega
 have hdiff:pd 0 (cut x H)=cut v H:=by
  unfold cut
  rw[←nzd,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
 have hn':cut x H≠0:=fun hz=>j60 hv hd (by rw[←hdiff,hz,map_zero])
 have hs':=nyP.affine hs ht''
 by_cases he:x.degree=15
 · have drop (i:I):=nyP.nzj hs hm hi' he ht'' (hp i).divides
   have hr:=τ.nyY (μ:=μ) g hh hu (nyR hn' hs') hn' 12 11 1
    Dp drop (fun i j _=>nyX hs' (drop i) j)
   rw[he] at hr
   refine le_trans ?_ (Nat.add_le_add_right hr _)
   omega
 have he':x.degree=13:=by omega
 have shape:x 0=7∧x 1=6∧x 2=0∧x 3=0:=by
  rw[aei,adW] at ht''
  rw[adW] at he'
  rw[ad8] at hi'
  omega
 have drop (i:I):aGg (aSW ρ i)^(min (μ i) 12-10) ∣
   aHn (aSW ρ i) (word ρ fam i) (cut x H):=by
  unfold cut
  rw[shape.1,shape.2.1,shape.2.2.1,shape.2.2.2,kSm,kSm]
  exact nyP.nzM hu.le (hp i).divides
 have hr:=τ.nyY (μ:=μ) g hh hu (nyR hn' hs') hn' 12 10 1
  Dp drop (fun i j _=>nyX hs' (drop i) j)
 rw[he'] at hr
 refine le_trans ?_ (Nat.add_le_add_right hr _)
 omega
end aaa.aap
end
end
end
