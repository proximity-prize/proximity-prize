import ProximityPrize.SubmissionLower.ShortCost18
import ProximityPrize.SubmissionLower.EarlyEight20
import ProximityPrize.SubmissionLower.PeakRowGroup10
import ProximityPrize.SubmissionLower.Odd107
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option Elab.async false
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
namespace f3J
set_option Elab.async false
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
private theorem f3M (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 2 (f4Z 2 hi)))) (by decide))
private theorem f3N (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem f3O (hi : Raw.index H≤6) : (pd 1 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (f4Z 3 (f4Z 3 hi)) (by decide))
private theorem f3P (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem f3Q (hi : Raw.index H≤6) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (f4Z 3 (f4Z 3 hi)) (by decide))

theorem f4Y (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 fZ2.sixEarned α β hi h [] True.intro 8 3 8 ⟨0,0,3,0⟩
  [27272224,25240577,12650528,12656704,14813185,6488160] (by decide+kernel)

theorem f4X (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 fZ2.sixEarned α β hi h [] True.intro 8 5 80 ⟨3,0,3,0⟩
  [125837379,14680225,128000036,62980226,25305093,170000483,126025796,27525157] (by decide+kernel)

theorem f4W (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 fZ2.sixEarned α β hi h [] True.intro 8 6 224 ⟨5,0,3,0⟩
  [117448742,148897924,69279751,469827685,589430854,268632103,35913736] (by decide+kernel)

end f3J
end Triple
end aaa.adI
end
end SlopeRows
end
section
set_option Elab.async false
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
namespace fZ2
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem mW6 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,ajj (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : bgm.bgp H≤1) (hb : H.totalDegree≤16)
    (hpv : bd5 H%2=1) (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤9 →
      ∀ i, aGg (pin i)^(min (μ i) 7-(7-(11-x.degree)/2)) ∣ aHn (pin i) (msg i) (cut x H)) :
    1441781 ≤ (∑ i,(7-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : bd5 H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := j60 hv ((le_totalDegree hv).trans hb)
  have ad3 := hJp hn d
  have hs := j6Z hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 10≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←bgm.aem]
    exact (Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (11-v.degree)/2
  let val := fun i => min (μ i) 7-(7-R)
  have hr := aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(7-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.af6 d _ y hy
  unfold R at hv
  omega
theorem mW7 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,ajj (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : bgm.bgp H≤1) (hb : H.totalDegree≤16)
    (hpv : bd5 H%2=1) (hd : 131071≤d) :
    1441781 ≤ (∑ i,(7-μ i)) + altitude d H := by
  apply mW6 hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn i
  have hz := j7N ht
  have hh := (hp i).divides
  rw [ad8] at hx
  rw [adW] at hn ⊢
  unfold cut
  have cases := aaa.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact kS1 _ _ hu.le hz hh
    · exact kSV _ _ hu.le hz hh
    · exact kSP _ _ hu.le hz hh
    · exact kSJ _ _ hu.le hz hh
    · exact kSD _ _ hu.le hz hh
    · exact kSy _ _ hu.le hz hh
    · exact kSu _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact kS0 _ _ hu.le hz hh
    · exact kSU _ _ hu.le hz hh
    · exact kSO _ _ hu.le hz hh
    · exact kSI _ _ hu.le hz hh
    · exact kSC _ _ hu.le hz hh
    · exact kSx _ _ hu.le hz hh
    · exact kSt _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact kSZ _ _ hu.le hz hh
    · exact kST _ _ hu.le hz hh
    · exact kSN _ _ hu.le hz hh
    · exact kSH _ _ hu.le hz hh
    · exact kSB _ _ hu.le hz hh
    · exact kSw _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact kSY _ _ hu.le hz hh
    · exact kSS _ _ hu.le hz hh
    · exact kSM _ _ hu.le hz hh
    · exact kSG _ _ hu.le hz hh
    · exact kSA _ _ hu.le hz hh
    · exact kSv _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact kSX _ _ hu.le hz hh
    · exact kSR _ _ hu.le hz hh
    · exact kSL _ _ hu.le hz hh
    · exact kSF _ _ hu.le hz hh
    · exact kSz _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤3 := by omega
    interval_cases x 0
    · exact kSW _ _ hu.le hz hh
    · exact kSQ _ _ hu.le hz hh
    · exact kSK _ _ hu.le hz hh
    · exact kSE _ _ hu.le hz hh
end fZ2
end Triple
end aaa.adI
end
end SlopeRows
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
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
open adH
variable{F G:ahI k}
open adI.Triple.fZ2
open adI.Triple.hXf
private theorem u8p(q n:ℕ)(hq:560<q)(hl:3≤n)(hn:n≤12)
  (he:n%2=0∨n≤7):
  let κ:=10-max (10-n) ((15-n)/2)
  1754500≤(10-κ)*178276+(10-κ-1)*83868+n*(131071+q):=by
 intro κ
 unfold κ
 interval_cases n<;>omega
theorem Trace.rM8(τ:Trace ρ fam D S)(g:Nonempty (Concrete k fam jets))
  (hh:aTz fam jets R H)(hu:Raw.index H=7)
  (hb:H.totalDegree≤13)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hD:560<D.natDegree):
  1754500≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
 have pay (x:Shape) (hx:ord x=7) (hl:x.degree≤12) (ht:x.degree%2=0∨x 0=0)
   (hm:∀y∈H.support,ord y=7→y.degree≤x.degree+1)
   (hn:cut x H≠0)
   (h6:x.degree=7→ ∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
    iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0):
   1754500≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
  have hs:=nOO hx hm hu
  have drop (i:I):=nOR _ _ hu.le hx hl ht h6 (hp i).divides
  have hr:=τ.nON g hh hu (nOL hn hs) hn 10
   (10-max (10-x.degree) ((15-x.degree)/2)) 1
   (by omega) drop (fun i j _=>nOM hs (drop i) j)
  refine(u8p _ _ hD ?_ hl ?_).trans hr
  · rw[adW]
    rw[ad8] at hx
    omega
  · rw[adW] at ht ⊢
    rw[ad8] at hx
    omega
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun y=>ord y=7).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun y=>y.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=7):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn':=j60 hv (by omega)
 by_cases hpar:v.degree%2=0
 · exact pay v hq (by omega) (Or.inl hpar)
    (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' (by intro;omega)
 by_cases h₀:0<v 0
 · let w:=v-Finsupp.single (0:Fin 4) 1
   have hw:w 0+1=v 0∧w 1=v 1∧w 2=v 2∧w 3=v 3:=by
    simp[w,Finsupp.single_apply];omega
   have hd':w.degree+1=v.degree:=by rw[adW,adW];omega
   have hi:ord w=7:=by rw[ad8] at hq ⊢;omega
   have hdiff:pd 0 (cut w H)=cut v H:=by
    unfold cut
    rw[←nzd,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
   have hn'':cut w H≠0:=fun hz=>hn' (by rw[←hdiff,hz,map_zero])
   exact pay w hi (by omega) (Or.inl (by omega))
    (fun y hy hz=>(hm y hy hz).trans hd'.ge) hn'' (by intro;omega)
 have hsmall:v.degree≤7:=by rw[ad8] at hq;rw[adW];omega
 by_cases h6:∃y:Shape,ord y=7∧y.degree=6∧cut y H≠0
 · obtain⟨y,hy,hd,hn⟩:=h6
   exact pay y hy (by omega) (Or.inl (by omega))
    (fun z hz ho=>(hm z hz ho).trans (by omega)) hn (by intro;omega)
 refine pay v hq (by omega) (Or.inr (by omega))
  (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' ?_
 intro _ a b c d hdeg hord
 by_contra hne
 let y:Shape:=Finsupp.equivFunOnFinite.symm ![a,b,c,d]
 have hy:ord y=7:=by rw[ad8];exact hord
 have hdy:y.degree=6:=by rw[adW];exact hdeg
 exact h6 ⟨y,hy,hdy,hne⟩
end aaa.aap
end
end
section
section
section
end
section
section SpotBalance
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k][CharP k 2130706433]
 {b j m n:ℕ}{H:ahI k}{x:Shape}{α β:k}
namespace Triple
open aaa.adH
local notation "pd" => MvPolynomial.pderiv
private theorem rNa{T:Type} [CommRing T]{factor primary mGM witnessB witnessG:T}
  (hB:factor*primary+factor^2*(5*mGM)=factor^3*witnessB)(hG:factor^2*mGM=factor^3*witnessG):
  factor*primary=factor*(factor^2*(witnessB-5*witnessG)):=by
 linear_combination hB-5*hG
private theorem rM0{T:Type} [CommRing T]{factor primary mGM witnessG witnessU:T}
  (hG: -2*(primary+factor*(4*mGM))=factor^2*witnessG)(hU: -2*(factor*mGM)=factor^2*witnessU):
  2*primary=factor^2*(4*witnessU-witnessG):=by
 linear_combination 4*hU-hG
theorem rM7(i:Coord)(hx:x i=n)(hn:n≤5)
  (hh:aGn α^2∣(iter i n H).coeff (x-Finsupp.single i n)):
  aGn α^2∣H.coeff x:=by
 have hy:(x-Finsupp.single i n)+Finsupp.single i n=x:=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx.ge)
 have hv:=congrArg (fun z:Shape=>z i) hy
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
 have he:=rMT i (y:=x-Finsupp.single i n) (n:=n) (by omega) hh
 rwa[hy] at he
private theorem rMQ:
  1*rM9 α β H 5 6=aGg α*aHn α β (iter 1 5 H) +
  aGg α^2*(5*aHn α β (iter 0 1 (iter 1 4 H))):=by
 simp only[rM9,term,Nat.reduceAdd,Nat.reduceSub,kSm,
  show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 4=5 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul,mul_zero,zero_add,add_zero]
private theorem rMR:
  1*rM9 α β H 4 6=aGg α^2*aHn α β (iter 1 4 H):=by
 simp only[rM9,term,Nat.reduceAdd,Nat.reduceSub,kSm,
  show Nat.choose 4 6=0 by decide,show Nat.choose 4 5=0 by decide,show Nat.choose 4 4=1 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul,mul_zero,zero_add,add_zero]
private theorem rMK:
  pair α β H 4 4=aHn α β (iter 1 4 H) +
  aGg α*(4*aHn α β (iter 0 1 (iter 1 3 H))):=by
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,kSm,
  show Nat.choose 4 4=1 by decide,show Nat.choose 4 3=4 by decide,
  Nat.cast_ofNat,Nat.cast_one,one_mul]
private theorem rML:
  pair α β H 3 4=aGg α*aHn α β (iter 1 3 H):=by
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,kSm,
  show Nat.choose 3 4=0 by decide,show Nat.choose 3 3=1 by decide,
  Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,zero_add]
private theorem rMN(hn:n≤4):pair α β H n 6=0:=by
 simp only[pair,term,Nat.reduceAdd,Nat.choose_eq_zero_of_lt (by omega:n<6),
  Nat.choose_eq_zero_of_lt (by omega:n<5),Nat.cast_zero,zero_mul,mul_zero,add_zero]
private theorem rMS(ho:Raw.index H≤6)
  (h:aGg α^m∣aHn α β H)(hm:5≤m):aGg α^2∣aHn α β (iter 1 5 H):=by
 obtain⟨B,hB⟩:=rNg (n:=5) ho h (by omega)
 obtain⟨G,hG⟩:=rNf (n:=4) ho h (by omega)
 rw[rMQ] at hB
 rw[rMR,khN 1 0 4 H] at hG
 refine⟨B-5*G,?_⟩
 apply mul_left_cancel₀ (aGh α)
 exact rNa hB hG
private theorem rMM(ho:Raw.index H≤6)
  (h:aGg α^m∣aHn α β H)(hm:5≤m):aGg α^2∣aHn α β (iter 1 4 (pd 2 H)):=by
 obtain⟨G,hG⟩:=dGp (n:=4) ho h (by omega)
 obtain⟨U,hU⟩:=rLp (n:=3) ho h (by omega)
 rw[rMN le_rfl,mul_zero,zero_add,rMK] at hG
 rw[rMN (by decide:3≤4),mul_zero,zero_add,rML,khN 1 0 3 (pd 2 H)] at hU
 have hu:IsUnit (2:ahI k):=by
  simpa only[Nat.cast_ofNat] using f45 (k:=k) (n:=2) Dp Dp
 apply f46 hu
 exact⟨4*U-G,rM0 hG hU⟩
theorem rMO(ho:Raw.index H≤6)(hs:aTw H≤10)
  (h:aGg α^m∣aHn α β H)(hm:5≤m)
  (hx:x 1=5∨(x 1=4∧x 2=1)):
  aGn α^2∣H.coeff x:=by
 have hk {F:ahI k} {j:ℕ} (hf:aTw F≤j) (n:ℕ):
   aTw (iter 1 n F)≤j-2*n:=by
  induction n with
  | zero=>simpa only[kSm,mul_zero,Nat.sub_zero] using hf
  | succ n ih=>
   rw[nzd]
   have he:=(weightedTotalDegree_pderiv_le_sub aaa.adH.slope 1 (iter 1 n F)).trans
    (Nat.sub_le_sub_right ih _)
   rw[show aaa.adH.slope 1=2 by decide] at he
   exact he.trans (by omega)
 rcases hx with hx | ⟨hx,hy⟩
 · apply rM7 1 hx Dp
   apply aIm.mp
   apply fZ2.j7M (β:=β) (hk hs 5)
   exact rMS ho h hm
 · apply rM7 2 hy Dp
   have he:(x-Finsupp.single (2:Coord) (1:ℕ):Shape) (1:Coord)=4:=by
    simp[Finsupp.tsub_apply,Finsupp.single_apply,hx]
   apply rM7 1 he Dp
   have hl:aTw (pd 2 H)≤8:=
    (weightedTotalDegree_pderiv_le_sub aaa.adH.slope 2 H).trans
     ((Nat.sub_le_sub_right hs _).trans Dp)
   have ht:iter 2 1 H=pd 2 H:=rfl
   rw[ht]
   apply aIm.mp
   apply fZ2.j7M (β:=β) (hk hl 4)
   exact rMM ho h hm
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem rM4(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=7)(hu:Raw.index H=6)(hs:aTw H=10)
  (d:ℕ)(hd:131632≤d):
  1051936≤(∑i,(5-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight aaa.adH.slope y)
 have ht:Finsupp.weight aaa.adH.slope x=aTw H:=he.symm
 have ha:x.degree≤7:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[aei,adW] at hz
 have he':=adW x
 rw[ad8] at hw
 by_cases hdeg:6≤x.degree
 · refine le_trans (by decide:1051936≤262144+131632*6) ?_
   exact(Nat.add_le_add_left (Nat.mul_le_mul hd hdeg) 262144).trans
    (bgz hi hc hp hx ht (by omega:x 0<5) _)
 let v:=fun i=>if 5≤μ i then 2 else if 4≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(5-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=aLh (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact rMO hu.le hs.le (hp i).divides (by omega) (by omega)
  split
  · rw[pow_one];exact bgG (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.af6 d H x hx
 rw[show x.degree=5 by omega] at hh'
 omega
end Triple
end aaa.adI
end
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k][CharP k 2130706433]
 {b j m n:ℕ}{H:ahI k}{x:Shape}{α β:k}
namespace Triple
open aaa.adH
-- The sixth row for b=14 uses the minor from orders 12 and 11.
theorem rNe(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hj:j≤6)(hm:j+5≤ m):
  aGg α^2∣aHn α β (iter 0 j (iter 1 6 H)):=by
 by_cases h₅:j≤5
 · exact rNd ho h h₅ hm
 have hj':j=6:=by omega
 subst j
 obtain⟨B,hB⟩:=nzJ (n:=12) ho h (by omega)
 obtain⟨G,hG⟩:=dGr (n:=11) ho h (by omega)
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
  show Nat.choose 12 6=924 by decide,show Nat.choose 12 5=792 by decide,
  show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
 apply f46 (f45 (n:=924) Dp Dp)
 refine⟨7*B-12*G,?_⟩
 linear_combination 7*hB-12*hG
theorem rM2(ho:Raw.index H≤6)(hs:aTw H≤n+12)(hn:n≤6)
  (h:aGg α^m∣aHn α β H)(hm:n+5≤m):aGg α^2∣iter 1 6 H:=by
 obtain⟨hi,hd⟩:=rM3 ho hs
 exact kSn (β:=β) hi hd (by omega)
  (fun j hj=>rNe ho h (by omega) (by omega))
theorem rM1(ho:Raw.index H≤6)(hs:aTw H≤n+12)(hn:n≤6)
  (h:aGg α^m∣aHn α β H)(hm:n+5≤m)(hx:x 1=6):
  aGn α^2∣H.coeff x:=by
 have he:=rM2 ho hs hn h hm
 have hx':Finsupp.single (1:Coord) 6≤x:=Finsupp.single_le_iff.mpr hx.ge
 let y:=x-Finsupp.single 1 6
 have hy:y+Finsupp.single 1 6=x:=tsub_add_cancel_of_le hx'
 have h₆:y 1+6<2130706433:=by
  have hv:=congrArg (fun z:Shape=>z 1) hy
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
  omega
 exact hy ▸ rMT 1 h₆ (aIm.mp he y)
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem rM5(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤aTw H)
  (hl:7≤b)(hr:b≤14)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 by_cases hc13:b≤13
 · exact rM6 hi hc hp hb hu hs hl hc13 hm d hd
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight aaa.adH.slope y)
 have ht:Finsupp.weight aaa.adH.slope x=aTw H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[aei,adW] at hz
 have he':=adW x
 rw[ad8] at hw
 by_cases hdeg:b-1≤x.degree
 · exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (bgz hi hc hp hx ht (by omega:x 0< m) _)
 have hx₁:x 1=6:=by omega
 have ht':aTw H≤(b-8)+12:=by omega
 let v:=fun i=>if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=aLh (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact rM1 hu.le ht' (by omega) (hp i).divides (by omega) hx₁
  split
  · rw[pow_one];exact bgG (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.af6 d H x hx
 rw[show b-1=x.degree+1 by omega,mul_add,mul_one]
 omega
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
private theorem rMW(hu:Raw.index H≤6)(hp:aGg α^m∣aHn α β H):
  aGg α^(min m 8-7) ∣
   aHn α β (iter 0 7 (iter 2 3 H)):=by
 by_cases hm:8≤ m
 · rw[show min m 8-7=1 by omega,pow_one]
   have hr:Raw.index (iter 2 3 H)≤0:=f4Z 2 (f4Z 2 (f4Z 2 hu))
   have he:=(aaa.adI.Triple.edge hp (n:=7) hm Dp hu).1 7 le_rfl
   have hh:=(dOO hr (n:=7) Dp Dp).mp he
   simpa only[Nat.sub_zero,kSm] using hh
 rw[show min m 8-7=0 by omega,pow_zero]
 exact one_dvd _
private theorem rMV(hr:Raw.index F≤0)
  (hp:aGg α^m∣aHn α β F)(hz:iter 0 (n+1) F=0)(j:ℕ):
  aGg α^(m-n)∣aHn α β (iter 0 j F):=by
 by_cases hj:j≤n
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (ny5 hr hp j)
 obtain⟨l,hl⟩:=Nat.exists_eq_add_of_le (show n+1≤j by omega)
 have hzero:iter 0 j F=0:=by
  rw[hl,add_comm]
  unfold iter at hz ⊢
  rw[Function.iterate_add_apply,hz]
  exact nAw l
 rw[hzero,map_zero]
 exact dvd_zero _
private theorem rMX(hu:Raw.index H=6)(hb:H.totalDegree≤11)
  (hq:adH.aeA H=3):iter 2 3 H≠0:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight aag.tag y)
 have ht:Finsupp.weight aag.tag x=3:=he.symm.trans hq
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun y:Shape=>ord y) hx
 rw[aag.aem] at ht
 rw[ad8] at hw
 have hne:=j60 hx ((le_totalDegree hx).trans (hb.trans Dp))
 unfold cut at hne
 rw[show x 1=0 by omega,show x 2=3 by omega,show x 3=0 by omega,kSm,kSm] at hne
 exact kSl 0 hne
private theorem rMY(h:nz1 H F b 0)(j:ℕ):
  nz1 H (iter 0 j F) (b+j) 0:=by
 induction j with
 | zero=>exact h
 | succ j ih=>
  rw[nzd]
  exact ih.step 0
private theorem rMZ(p q:ℕ)(h:iter 0 (p+q) F=0):
  iter 0 p (iter 0 q F)=0:=by
 unfold iter at h ⊢
 rw[Function.iterate_add_apply] at h
 exact h
theorem Trace.rMU(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (_ht:bgm.bgp H=2)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hb:H.totalDegree≤11)(hq:adH.aeA H=3)(hd:560<D.natDegree):
  1492000≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H:=by
 let F:=iter 2 3 H
 have h0:nz1 H F 3 0:=by
  unfold F
  rw[nzd 2 2,nzd 2 1,nzd 2 0,kSm]
  exact(((nz1.start hu (hb.trans Dp)).step 2).step 2).step 2
 have h3:=rMY h0 3
 have h5:=rMY h0 5
 have h7:=rMY h0 7
 by_cases hn7:iter 0 7 F≠0
 · have hv:=τ.nyY g hh hu (nz1.base (n:=8) h7) hn7 8 7 1
    Dp (fun i=>rMW hu.le (hp i).divides) (by
     intro i j _
     rw[show min (μ i) 8-7-1=0 by omega,pow_zero]
     exact one_dvd _)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn7:=not_ne_iff.mp hn7
 by_cases hn5:iter 0 5 F≠0
 · have drop (i:I):aGg (aSW ρ i)^(min (μ i) 8-6) ∣
     aHn (aSW ρ i) (word ρ fam i) (iter 0 5 F):=by
    unfold F
    rw[nzd 0 4,nzd 0 3,nzd 0 2,nzd 0 1,nzd 0 0,kSm,nzd 2 2,nzd 2 1,nzd 2 0,kSm]
    exact f3J.f4W _ _ hu.le (hp i).divides
   have hv:=τ.nyY g hh hu (nz1.base (n:=6) h5) hn5 8 6 1
    Dp drop (fun i j _=>rMV (n:=1) h5.index (drop i) (rMZ 2 5 hn7) j)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn5:=not_ne_iff.mp hn5
 by_cases hn3:iter 0 3 F≠0
 · have drop (i:I):aGg (aSW ρ i)^(min (μ i) 8-5) ∣
     aHn (aSW ρ i) (word ρ fam i) (iter 0 3 F):=by
    unfold F
    rw[nzd 0 2,nzd 0 1,nzd 0 0,kSm,nzd 2 2,nzd 2 1,nzd 2 0,kSm]
    exact f3J.f4X _ _ hu.le (hp i).divides
   have hv:=τ.nyY g hh hu (nz1.base (n:=4) h3) hn3 8 5 1
    Dp drop (fun i j _=>rMV (n:=1) h3.index (drop i) (rMZ 2 3 hn5) j)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn3:=not_ne_iff.mp hn3
 have hn0:F≠0:=rMX hu hb hq
 have drop (i:I):aGg (aSW ρ i)^(min (μ i) 8-3) ∣
    aHn (aSW ρ i) (word ρ fam i) F:=by
  unfold F
  rw[nzd 2 2,nzd 2 1,nzd 2 0,kSm]
  exact f3J.f4Y _ _ hu.le (hp i).divides
 have hv:=τ.nyY g hh hu (nz1.base (n:=1) h0) hn0 8 3 2
  Dp drop (fun i j _=>rMV (n:=2) h0.index (drop i) hn3 j)
 apply le_trans _ hv
 clear * - hd
 omega
end aaa.aap
end
end SpotBalance
end
end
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
def rNc(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:ahI k):=
 1<(fam.aaR.filter (fun z=>
  ¬ eval (ajD E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) H)=0)).card
theorem Trace.rNb(τ:Trace ρ fam D S)(q:ℕ)
  (hs:rNc ρ fam E H)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  2*q*178276-131961≤(∑i,((q-μ i)+(q-1-μ i))) +
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H):=by
 unfold rNc at hs
 obtain⟨z,hz,z',hz',hne⟩:=Finset.one_lt_card.mp hs
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 obtain⟨hz',hn'⟩:=mem_filter.mp hz'
 obtain⟨J,hc,hJ⟩:=aTj ρ fam hz
 obtain⟨V,hc',hV⟩:=aTj ρ fam hz'
 have hf (z:K) (hz:z∈fam.aaR):
   ((fam.g z).map ρ).natDegree≤131071+D.natDegree:=
  (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hpair:(J ∩ V).card≤131961:=by
  have hne':(fam.g z).map ρ≠(fam.g z').map ρ:=
   fun he=>fam.distinct hz hz' hne ((Polynomial.map_injective _ ρ.injective) he)
  have hx:(J ∩ V).card≤((fam.g z).map ρ-(fam.g z').map ρ).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (sub_ne_zero.mpr hne') (aTl ρ).injOn
   intro i hi
   rw[Polynomial.eval_sub,hJ i (mem_inter.mp hi).1,hV i (mem_inter.mp hi).2,sub_self]
  have hd:=hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hf z hz) (hf z' hz')))
  have:=τ.anE
  omega
 have short (w:K) (hw:w∈fam.aaR)
   (hnw:eval (jets w) (toE H)≠0)
   (A:Finset I)(ha:A.card=178276)
   (hsw:∀i∈A,((fam.g w).map ρ).eval (aSW ρ i)=word ρ fam i):
   q*178276≤(∑i∈A,(q-μ i))+altitude (131071+D.natDegree) H:=by
  have hn:eval (state ((fam.g w).map ρ)) H≠0:=fun he=>hnw (aK2.mpr he)
  have hr:=(aLh (J:=A) (μ:=μ) (aTl ρ) hn
   (fun i h=>aK1 (hsw i h) (hp i).divides)).trans (aKZ (hf w hw) H)
  have h:=aLp A μ 1 q
  simp only[ha,one_mul] at h
  exact h.trans (Nat.add_le_add_left hr _)
 have h₁:=short z hz hn J hc hJ
 have h₂:=short z' hz' hn' V hc' hV
 have hU:(∑i∈J ∪ V,(q-μ i))≤ ∑i,(q-μ i):=
  sum_le_univ_sum_of_nonneg (fun i=>Nat.zero_le _)
 have hI:(∑i∈J ∩ V,(q-μ i))≤(∑i,(q-1-μ i))+131961:=by
  refine le_trans (show(∑i∈J ∩ V,(q-μ i)) ≤
   ∑i∈J ∩ V,((q-1-μ i)+1) from sum_le_sum fun _ _=>by omega) ?_
  rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)) hpair
 have hu:=Finset.sum_union_inter (f:=fun i=>q-μ i) (s₁:=J) (s₂:=V)
 rw[sum_add_distrib]
 clear * - h₁ h₂ hU hI hu
 omega
structure fZ3(ρ:K →+* k) (fam:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](H:ahI k)(f:Info):Prop where
 ags:Affine.budget (Affine.aQ9 f.aQ9) H.totalDegree (Raw.index H)<(akt fam (ajD E ρ fam) H).card
 au4:f.gap=1→ rNc ρ fam E H
theorem Trace.dcl(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hf:fZ3 ρ fam E H f)
  (hd:560<D.natDegree)(hb:f.b=H.totalDegree)(hu:f.u=Raw.index H)
  (hs:aTw H=f.b+j)
  (hD:f.family=2→ bgm.bgp H=2)
  (hpair:f.family=2→adH.aeA H=f.r)
  (hpairL:f.family=1→adH.aeA H=f.r)
  (hL:f.family=1→Raw.index H=6∧bgm.bgp H≤1)
  (hcre:f.family=0→3≤f.bd1 →
   ∃y∈H.support,Finsupp.weight aaa.adH.slope y=aTw H∧y.degree=f.bd1)
  (hE:f.bd1=1→f.b≤13∧bd5 H%2=0)
  (hO:f.bd1=2→f.b≤13∧bd5 H%2=1)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  (f.bdZ j).met (altitude (131071+D.natDegree) H) D.natDegree μ:=by
 intro M
 by_cases h23:23≤M
 · simp only[Info.bdZ,Info.common,bdX.hPt,bdX.level,if_pos h23]
   split
   next hc=>
    exact(τ.rNb (bdX.bd0 M) (hf.au4 hc) hp).trans (Nat.le_add_right ..)
   exact Nat.zero_le _
 by_cases h22:M=22
 · subst M
   simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_pos rfl,if_true]
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.depth j 22=22 from by simp[Info.depth]]
    exact τ.nCK g hh hi ht (by omega) hp hv (by omega) τ.anE
   exact Nat.zero_le _
 by_cases h21:M=21
 · simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_pos h21]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2
    have h8:=plusReserve8' (aTl ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
    have h10:=τ.nA4 g hh hi ht (by omega) hp hv
    rw[show f.depth j 21=12 from by simp[Info.depth],Finset.sum_add_distrib]
    change 3418540≤((∑i,(8-μ i)) + ∑i,(10-μ i)) +
     (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H)+12*(890-D.natDegree)
    change 1572860+4*D.natDegree≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H at h8
    clear * - h8 h10
    omega
   exact Nat.zero_le _
 by_cases h20:M=20
 · simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_neg h21,if_pos h20]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2
    have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
    have h7:=jYw (aTl ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    have h9:=jYt (aTl ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
    apply le_trans _ (Nat.le_add_right ..)
    rw[Finset.sum_add_distrib]
    change 3014633≤((∑i,(7-μ i)) + ∑i,(9-μ i)) +
     (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H)
    change 1310710≤(∑i,(7-μ i))+altitude (131071+D.natDegree) H at h7
    change 1703923≤(∑i,(9-μ i))+altitude (131071+D.natDegree) H at h9
    clear * - h7 h9
    omega
   exact Nat.zero_le _
 by_cases h19:M=19
 · simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_pos h19]
   subst M
   split
   next hc=>
    have hq:adH.aeA H=3:=(hpair hc.1).trans hc.2.2.1
    rw[show f.depth j 19=22 from by simp[Info.depth]]
    exact τ.nCZ (by omega:Raw.index H=6) hq (by omega) hp τ.anE
   exact Nat.zero_le _
 by_cases h17:M=17
 · simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_pos h17]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2.1
    rw[show f.depth j 17=22 from by simp[Info.depth]]
    exact τ.nCz g hh hi ht (by omega) hp hv τ.anE
   exact Nat.zero_le _
 by_cases h16:M=16
 · simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_pos h16]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    have hq:adH.aeA H=3:=(hpairL hc.1).trans hc.2.2.2
    rw[show f.depth j 16=22 from by simp[Info.depth]]
    exact τ.nCJ g hh hi ht hq (by omega) hp hv τ.anE
   exact Nat.zero_le _
 by_cases h15:M=15
 · simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_pos h15]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.depth j 15=22 from by simp[Info.depth]]
    exact τ.nCI g hh hi ht (by omega) hp hv (by omega) τ.anE
   exact Nat.zero_le _
 by_cases h18:M=18
 · simp only[Info.bdZ,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_pos h18]
   subst M
   split
   next hc=>
    have hq:adH.aeA H=2:=(hpair hc.1).trans hc.2.2.2.1
    rw[show f.depth j 18=22 from by simp[Info.depth]]
    exact τ.nzq g hh (by omega) (hD hc.1) hp (by omega) hq (by omega) hd τ.anE
   exact Nat.zero_le _
 simp only[Info.bdZ,max_le_iff,bdX.hPt,bdX.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_neg h18]
 have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
 constructor
 · apply le_trans _ (Nat.le_add_right ..)
   unfold Info.common
   rw[if_neg h23]
   split
   next hv=>
    have ht:=hf.au4 hv
    unfold rNc at ht
    obtain⟨z,hm,_,_,_⟩:=Finset.one_lt_card.mp ht
    obtain⟨hz,hz'⟩:=mem_filter.mp hm
    obtain⟨J,hc,hs'⟩:=aTj ρ fam hz
    exact adH.cfy (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (aK2.mpr he)) M
   exact Nat.zero_le _
 split
 next h₂=>
  rw[max_le_iff]
  constructor
  · unfold Info.double
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:adH.aeA H=2:=(hpair h₂).trans hr
     rw[show f.depth j 9=12 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.nFp g hh (by omega) (by omega) hq.le (by omega) (hD h₂) hp τ.anE
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:adH.aeA H=2:=(hpair h₂).trans hr
     rw[show f.depth j 10=13 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.nFo g hh (by omega) (by omega) hq.le (by omega) (hD h₂) hp τ.anE
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:adH.aeA H=3:=(hpair h₂).trans hr
     rw[show f.depth j 12=15 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.nzx g hh (by omega) (by omega) (by omega) hp τ.anE
    apply le_trans _ (Nat.le_add_right ..)
    split
    next h=>
     have:M=7:=h.2.2
     subst M
     exact τ.nC0 g hh (by omega) (hD h₂) hp 7 Dp Dp (by omega) hd
    split
    next h=>
     have:M=8:=h.2.2
     subst M
     exact τ.nC0 g hh (by omega) (hD h₂) hp 8 Dp Dp (by omega) hd
    split
    next h=>
     have:M=10:=h.2.2
     subst M
     exact τ.rM8 g.table hh (by omega) (by omega) hp hd
    split
    next h=>
     have:M=8:=h.2.2.2.2
     subst M
     have hq:adH.aeA H=2:=(hpair h₂).trans h.2.2.1
     exact τ.nz8 g hh (by omega) (hD h₂) hp (by omega) hq (by omega) hd
    split
    next h=>
     have:M=7:=h.2.2
     subst M
     exact τ.rMP g hh (by omega) (hD h₂) hp 7 Dp Dp (by omega) hd
    split
    next h=>
     have:M=8:=h.2.2.2
     subst M
     have hq:adH.aeA H=3:=(hpair h₂).trans h.2.2.1
     exact τ.rMU g hh (by omega) (hD h₂) hp (by omega) hq hd
    split
    next h=>
     have:M=8:=h.2.2
     subst M
     exact τ.rMP g hh (by omega) (hD h₂) hp 8 Dp Dp (by omega) hd
    exact Nat.zero_le _
  apply le_trans _ (Nat.le_add_right ..)
  split
  next hu₆=>
   unfold Info.slope
   split
   next hv=>
    have hx:=rM5 (m:=M) (aTl ρ) IRSProfile.card_index hp hb.symm
     (by omega) (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.anE;omega)
    rw[Nat.mul_comm (131071+D.natDegree)] at hx
    have hd':131632≤131071+D.natDegree:=by omega
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
   exact Nat.zero_le _
  exact Nat.zero_le _
 split
 next h₁=>
  obtain⟨hi,ht⟩:=hL h₁
  rw[max_le_iff,max_le_iff]
  refine⟨?_,?_,?_⟩
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.linear
    split_ifs with hl he he' he''
    · subst M
      exact jYw (aTl ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact jYx (aTl ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact jYy (aTl ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · exact Nat.zero_le _
    exact Nat.zero_le _
  · unfold Info.bd5
    split
    next he=>
     obtain⟨hl,hv⟩:=hE he
     split
     next h5=>
      have:M=5:=h5.2.2
      subst M
      exact(rM4 (aTl ρ) IRSProfile.card_index hp (by omega) hi
       (by omega) (131071+D.natDegree) (by omega)).trans (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       have hv':=plusReserve8' (aTl ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
       rw[show f.depth j 8=4 from by simp[Info.depth,h₁,he]]
       apply le_trans _ (Nat.add_le_add_right hv' (4*(890-D.natDegree)))
       omega
     · subst M
       have hno:¬(f.family=1∧f.bd1=2∧(10:ℕ)=10):=by omega
       rw[Info.depth,if_neg hno,if_pos ⟨h₁,he,rfl⟩]
       exact τ.nA4 g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    split
    next ho=>
     obtain⟨hl,hv⟩:=hO ho
     split
     next h=>
      subst M
      exact(mW7 (aTl ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans
       (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       exact(jYt (aTl ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans (Nat.le_add_right ..)
     · subst M
       rw[Info.depth,if_pos ⟨h₁,ho,rfl⟩]
       exact τ.nCm g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    exact Nat.zero_le _
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.slope
    split
    next hv=>
     have hx:=rM5 (m:=M) (aTl ρ) IRSProfile.card_index hp hb.symm hi
      (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.anE;omega)
     rw[Nat.mul_comm (131071+D.natDegree)] at hx
     have hd':131632≤131071+D.natDegree:=by omega
     exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
    exact Nat.zero_le _
 apply le_trans _ (Nat.le_add_right ..)
 unfold Info.crest
 split
 next hc=>
  obtain⟨y,hy,ht,hdeg⟩:=hcre hc.1 hc.2.1
  have hzero:y 0<M:=by
   have hv:=hc.2.2
   clear * - hv ht hs hdeg
   rw[aei,adW] at ht
   rw[adW] at hdeg
   omega
  have hx:=bgz (aTl ρ) IRSProfile.card_index hp hy ht hzero (131071+D.natDegree)
  rw[hdeg,Nat.mul_comm (131071+D.natDegree)] at hx
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx
 exact Nat.zero_le _
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hNr
open adI adH aab MvPolynomial Finset Module aap
open aeP Raw aae abk.Geometry abk.agR
open scoped Classical
variable{a b w y g t l:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] L}{H:MvPolynomial (Fin 4) E}
theorem pyZ{A:hM8}:
  afq φ l A aab.scale t≤aab.afq φ l A.degree A.index t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine aab.afC.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=a8c.mp (mem_box.mp hF x hx)
 exact aab.afA.mpr ⟨ha,hw,ht⟩
theorem pyV(x:Shape):Finsupp.weight aab.scale x≤adI.ord x:=by
 change aab.tail x≤adI.ord x
 rw[aab.aen,adI.ad8]
 omega
namespace pyT
theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-5≤a-b)(hy':y+g-5≤a-b-(w-5))(hY':2*(y+g-5)≤w-5)
  (hw:5≤w)(hd:b≤a)(hg:5≤y+g)(hp:principal φ H)(hh:H≠0)
  (hf:hM8.hNa ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(k5r:idx H=5)(hZ:bgm.bgp H≤5)
  (hP:adH.aeA H≤5)(hS:adH.aTw H=b+g)(hT:aab.width H=5):
  (aXv a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (hM8.residual ⟨a,w,w,w,a+w-y⟩ H) aab.scale 5):=by
 have hm:=hNl (ω:=aab.scale) hp hh hf
 change ∀t,(row _ _ (aab.width H) t).card≤_ at hm
 have hs:a+w-y-(b+g)=a-b+(w-5)-(y+g-5):=by omega
 simp only[hM8.residual,hdg,k5r,hS,hT,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY'
  (Nat.sub_le_sub_left hZ w) (Nat.sub_le_sub_left hP w) hm
end pyT
end aaa.hNr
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
abbrev f0g(H:ahI k) (r fam gap bd1:ℕ):Info:=
 ⟨H.totalDegree,Raw.index H,r,fam,gap,bd1⟩
theorem fZ3.standard(hh:aTz fam jets R H)(he:f.gap=0):
  fZ3 ρ fam E H f:=by
 refine⟨?_,by omega⟩
 simpa only[Info.aQ9,he,show(2:ℕ)≠0 by decide,Affine.aQ9,Affine.budget,
  if_neg (show(0:ℕ)≠2 by decide),show(31:ℕ)%2=1 by decide,if_true,
  show(30:ℕ)≤31 by decide] using hh.aaS
theorem pyW(hb:14≤b)(ht:b≤15):
  570000000000000*aBn (↑(b-1:ℕ)) 5+discard b 7≤((264939999999999998:ℕ):ℚ):=by
 have h:570000000000000*180*(6*(b-1)*5^2)+aaq.fee b 7 b 7 ≤
   720*264939999999999998+570000000000000*180*(3*5^3):=by
  interval_cases b<;>decide+kernel
 have hh:=aPs h
 push_cast at hh
 unfold aBn
 norm_num at hh ⊢
 exact hh
theorem pyY(g:bgO ρ fam R E)(hh:aTz fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:264939999999999998<(akt fam jets H).card)
  (he:bgm.bgp H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':bgm.bgp (toE H)≤1:=(bgm.bhY _).le.trans he
 have hf:=hh.full.hI9 table (hh.toAtom.short g.seed)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show aBn (↑(H.totalDegree-1:ℕ)) 5≤aBn (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using pyW hb ht))
theorem Trace.pyU{gap p:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:bgm.bgp H≤1)
  (hw:3≤aab.width (toE H)∧aab.width (toE H)≤6)
  (hs:aTw H=H.totalDegree+j)
  (hm:fZ3 ρ fam E H (f0g H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=aTw H∧y.degree=p)
  (hc:ag9.check (f0g H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=aaa.bdV.avX.aFk hc
 let f:=f0g H r 0 gap p
 change ag9.simple f j=true at htest
 rw[aaa.bdV.avX.simple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.aQ9 f.aQ9) H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:aab.width (toE H)≤Raw.index H:=(aab.ahg _).trans hh.full.index.le
 have hwin':x.basic (f.bdZ j) H.totalDegree (Raw.index H) j ag9.a ag9.w ag9.z ag9.p
   (ag9.tip f) (ag9.edge f) ag9.l ag9.d ag9.c=true:=hwin
 rw[aaa.bdV.avX.tip,aaa.bdV.avX.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,aXv⟩:=adH.aj0.fZ6 hwin' (by omega) τ.anE hl hr
  (aFu _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 have hdue:=τ.dcl (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=adH.aj0.f0j hguard hr hdue
 obtain⟨table⟩:=g.table
 have ht':bgm.bgp (toE H)≤1:=by rw[bgm.bhY];exact ht
 have hmix:f0u f.aQ9 H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  intro heq
  by_cases hi:Raw.index H=5
  · exact hh.mixed hi
  unfold f0u at heq
  split at heq
  next hχ=>
   have hc:264939999999999998<(akt fam jets H).card:=by
    have h:Affine.budget (Affine.aQ9 f.aQ9) H.totalDegree (Raw.index H)<(akt fam jets H).card:=hm.ags
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact pyY g hh hr.1 hr.2.1 hχ.2 hc ht hz
  exact(hi heq).elim
 by_cases hcut5:f.u=5∧0<ag9.cut
 · rw[if_pos hcut5,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=5:=hcut5.1
   have amP:aab.width (toE H)=5:=
    le_antisymm (hq.trans hi.le) (Plane.aPE (hh.mixed hi))
   have hZ:bgm.bgp (toE H)≤5:=
    (bgm.bhY _).le.trans ((adH.bh5 H).1.trans hi.le)
   have hP:adH.aeA (toE H)≤5:=
    (hNr.bhX _).le.trans ((adH.bh5 H).2.trans hi.le)
   have hS:adH.aTw (toE H)=H.totalDegree+j:=(hNr.mXa _).trans hs
   have hI:idx (toE H)=5:=(ajo _).trans hi
   let A:hNr.hM8:=⟨ag9.a,ag9.w,ag9.z,ag9.p,ag9.a+ag9.w-ag9.cut⟩
   have hA:A.hNa (toE H):=by
    unfold hNr.hM8.hNa A
    dsimp only
    rw[ajn,ajo,bgm.bhY,hNr.bhX,hNr.mXa,hs]
    exact⟨aXv.ajs.size,aXv.ajs.width,(adH.bh5 H).1.trans aXv.ajs.cap,
     (adH.bh5 H).2.trans aXv.ajs.joint,
     aXv.ajs.aOt.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw5:5≤ag9.w:=hi.ge.trans hu
   have hw5':ag9.w-5≤ag9.a-H.totalDegree:=by
    change ag9.w-Raw.index H≤ag9.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=hNr.pyT.direct hw₁ hy₂ hY₂ hw5' hy₃ hY₃ hw5 hb₁ hg
    hφ (ajp hh.prime.ne_zero) hA (ajn _) hI hZ hP hS amP
   have charge:=fZ4.bound hand (by decide:0<5) hnodes
   have charge': ∑t∈range (ag9.w+1),hNr.increment A (A.residual (toE H))
     aab.scale (aab.width (toE H)) t*ag9.c7a.cost (f0u f.aQ9 H.totalDegree
      (Raw.index H)) (aab.width (toE H)) t≤ag9.c:=by
    unfold A
    rw[hz,hp,amP]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=hNr.mXh hh.toAtom τ.positive
    (adH.bh5 H).1 (Or.inr (by rw[hz])) (adH.bh5 H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) hNr.pyV
    (bdr:=ag9.c7a.cost (f0u f.aQ9 H.totalDegree (Raw.index H)) (aab.width (toE H)))
    (π:=S.swap ag9.l) (fun P hv=>adH.bic S P hv)
    hμ IRSProfile.card_index hpay hφ aXv charge'
   simp only[f0m,aeV.f0B,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hwide:y∈aab.afq φ ag9.l ag9.a ag9.w (n+1):=
    hNr.pyZ (φ:=φ) (l:=ag9.l) (A:=A) (t:=n+1) hroof
   exact pyX (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
    hpermit ht' hmix hcase hφ hff ρ h₀ hwide page (Affine.f0v he hq hn hchain)
    τ.anE hstep (fun z hz i j h₁ h₂=>τ.a5E hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hcut5] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6⟩:=hrest
 have charge: ∑t∈range (ag9.w+1),aab.increment ag9.a ag9.w H.totalDegree
   (Raw.index H) (aab.width (toE H)) t*ag9.c7a.cost (f0u f.aQ9 H.totalDegree (Raw.index H)) (aab.width (toE H)) t≤ag9.c:=by
  have hw':aab.width (toE H)=3∨aab.width (toE H)=4 ∨
    aab.width (toE H)=5∨aab.width (toE H)=6:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=aab.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   exact⟨0,2,by omega,by omega⟩
  have hplan:=f0l hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<aab.width (toE H):=by clear * - hw;omega
  refine fZ4.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  have hu7:f.u=7:=by
   change Raw.index H=7
   clear * - hcase hq hw'
   omega
  rw[hw']
  rw[if_pos hu7] at h6
  exact h6
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.f0h hh.toAtom τ.positive
  (adH.bh5 H).1 (by rw[hz]) (adH.bh5 H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=ag9.c7a.cost (f0u f.aQ9 H.totalDegree (Raw.index H)) (aab.width (toE H))) (π:=S.swap ag9.l)
  (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hpay hφ aXv charge
 simp only[f0m,aeV.f0B,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 exact pyX (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (Affine.f0v he hq hn hchain)
  τ.anE hstep (fun z hz i j h₁ h₂=>τ.a5E hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
open adH.Tilt adH.Tilt.Four
theorem hNt(he:bgm.bgp H=2)(hi:Raw.index H≤7):hNp H=4:=by
 have hu:hNp H≤4:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:adI.ord x≤Raw.index H:=le_sup (f:=Finsupp.weight Fin.val) hx
  rw[hNo]
  rw[adI.ad8] at ht
  omega
 have hl:bgm.bgp H≤hNp H/2:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight hNn x≤hNp H:=le_sup (f:=Finsupp.weight hNn) hx
  rw[bgm.aem]
  rw[hNo] at ht
  omega
 omega
theorem hNB(he:bgm.bgp H=2)(hi:Raw.index H≤7)
  (hp:adH.aeA H≤3):
  aab.width (toE H)=6∨aab.width (toE H)=7∧Raw.index H=7∧adH.aeA H=3:=by
 have hu:=(aab.ahg (toE H)).trans (ajo H).le
 have hl:bgm.bgp (toE H)≤aab.width (toE H)/3:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:aab.tail x≤aab.width (toE H):=agZ aab.scale _ _ hx
  rw[bgm.aem]
  rw[aab.aen] at ht
  omega
 have hx:aab.width (toE H)≤3*adH.aeA (toE H):=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight aag.tag x≤adH.aeA (toE H):=agZ aag.tag _ _ hx
  change aab.tail x≤_
  rw[aab.aen]
  rw[aag.aem] at ht
  omega
 rw[hNr.bhX] at hx
 rw[bgm.bhY] at hl
 omega
theorem hNC{σ:Affine.Scheme}(g:bgO ρ fam R E)(hh:aTz fam jets R H)
  (hu:Raw.index H=6)(htop:bgm.bgp H=2)
  (hl:8≤H.totalDegree)(hr:H.totalDegree≤17){gap offset:ℕ}
  (hσ:σ.1.1=(if gap=2 then (if offset=3 then 24 else 20) else 10))
  (hbudget:Affine.budget (Affine.aQ9 (if gap=2 then 30 else 31))
   H.totalDegree (Raw.index H)<(akt fam jets H).card):
  ∃A:Finset K,A⊆akt fam jets H∧Affine.budget σ H.totalDegree (Raw.index H)<A.card ∧
   ∀z∈A,eval (jets z) (pderiv 3 (pderiv 3 (toE H)))≠0:=by
 let A:=akt fam jets H
 obtain⟨table⟩:=g.table
 let F:=pderiv 3 (pderiv 3 H)
 have hn:F≠0:=hNE htop
 have hw:Raw.index F≤0:=f4Z 3 (f4Z 3 hu.le)
 let bad:=fun z:K=>eval (jets z) (toE F)=0
 let B:=A.filter bad
 have hbad:B.card≤170000000000000:=by
  by_cases hnB:B.Nonempty
  case neg=>
   rw[not_nonempty_iff_eq_empty.mp hnB,card_empty]
   exact Nat.zero_le _
  have hv:toE F∈flat.frame E 15 0:=by
   rw[aCi,ajn,ajo]
   exact⟨(hNs 3 (hNs 3 hr)).trans (by decide),hw⟩
  have hd:¬toE H∣toE F:=by
   intro hd
   have h:=(aEQ hh.prime hh.degree_pos).mp hd
   have hx:=Raw.aGa hn h
   omega
  have hh':=hh.full.restrict (show B⊆A from filter_subset ..) hnB
  have hroot:=hh'.intersection table.toSetup hv hd (fun z hz=>(mem_filter.mp hz).2)
  rw[hu] at hroot
  have Hpay:Below H.totalDegree 6 15 0 170000000000000:=by
   generalize H.totalDegree=b at hl hr ⊢
   interval_cases b<;>decide
  exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
 refine⟨A.filter (fun z=> ¬bad z),filter_subset ..,?_,fun z hz=> ?_⟩
 · have hsum:B.card+(A.filter (fun z=> ¬bad z)).card=A.card:=
    card_filter_add_card_filter_not bad
   have hn':170000000000000≤ aaP H.totalDegree (Raw.index H):=by
    rw[hu]
    generalize H.totalDegree=b at hl hr ⊢
    interval_cases b<;>decide
   change Affine.budget (Affine.aQ9 (if gap=2 then 30 else 31))
    H.totalDegree (Raw.index H)<A.card at hbudget
   rw[Affine.budget,Affine.aas,hσ]
   clear * - hsum hn' hbudget hbad
   by_cases he:gap=2
   · by_cases hj:offset=3<;>simp[hj,he,Affine.aQ9,Affine.budget] at hbudget ⊢<;>omega
   simp[he,Affine.aQ9,Affine.budget] at hbudget ⊢
   omega
 rw[pderiv_map,pderiv_map]
 exact(mem_filter.mp hz).2
theorem hND{σ:Affine.Scheme}(g:bgO ρ fam R E)(hh:aTz fam jets R H)
  (hu:Raw.index H=7)(htop:bgm.bgp H=2)
  (hl:9≤H.totalDegree)(hr:H.totalDegree≤17){gap:ℕ}
  (hσ:σ.1.1=(if gap=2 then 20 else 10))
  (hbudget:Affine.budget (Affine.aQ9 (if gap=2 then 30 else 31))
   H.totalDegree (Raw.index H)<(akt fam jets H).card):
  ∃A:Finset K,A⊆akt fam jets H∧Affine.budget σ H.totalDegree (Raw.index H)<A.card ∧
   ∀z∈A,eval (jets z) (pderiv 3 (pderiv 3 (toE H)))≠0:=by
 let A:=akt fam jets H
 obtain⟨table⟩:=g.table
 let F:=pderiv 3 (pderiv 3 H)
 have hn:F≠0:=hNE htop
 have hw:Raw.index F≤1:=f4Z 3 (f4Z 3 hu.le)
 let bad:=fun z:K=>eval (jets z) (toE F)=0
 let B:=A.filter bad
 have hbad:B.card≤170000000000000:=by
  by_cases hnB:B.Nonempty
  case neg=>
   rw[not_nonempty_iff_eq_empty.mp hnB,card_empty]
   exact Nat.zero_le _
  have hv:toE F∈flat.frame E 15 1:=by
   rw[aCi,ajn,ajo]
   exact⟨(hNs 3 (hNs 3 hr)).trans (by decide),hw⟩
  have hd:¬toE H∣toE F:=by
   intro hd
   have h:=(aEQ hh.prime hh.degree_pos).mp hd
   have hx:=Raw.aGa hn h
   omega
  have hh':=hh.full.restrict (show B⊆A from filter_subset ..) hnB
  have hroot:=hh'.intersection table.toSetup hv hd (fun z hz=>(mem_filter.mp hz).2)
  rw[hu] at hroot
  have Hpay:Below H.totalDegree 7 15 1 170000000000000:=by
   generalize H.totalDegree=b at hl hr ⊢
   interval_cases b<;>decide
  exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
 refine⟨A.filter (fun z=> ¬bad z),filter_subset ..,?_,fun z hz=> ?_⟩
 · have hsum:B.card+(A.filter (fun z=> ¬bad z)).card=A.card:=
    card_filter_add_card_filter_not bad
   have hn':170000000000000≤ aaP H.totalDegree (Raw.index H):=by
    rw[hu]
    generalize H.totalDegree=b at hl hr ⊢
    interval_cases b<;>decide
   change Affine.budget (Affine.aQ9 (if gap=2 then 30 else 31))
    H.totalDegree (Raw.index H)<A.card at hbudget
   rw[Affine.budget,Affine.aas,hσ]
   clear * - hsum hn' hbudget hbad
   by_cases he:gap=2
   · simp[he,Affine.aQ9,Affine.budget] at hbudget ⊢
     omega
   simp[he,Affine.aQ9,Affine.budget] at hbudget ⊢
   omega
 rw[pderiv_map,pderiv_map]
 exact(mem_filter.mp hz).2
theorem hNx{offset:ℕ}{s:aaa.bdV.avX}(h:s.hNy f offset=true)
  (hw:q=6∨q=7∧f.u=7∧f.r=3)
  (c7a cut:Bool):
  ∃(N:fZ4) (v:ℕ),
   let σ:=if f.quick then f.prefix offset c7a cut else Affine.aQ9 f.aQ9
   Affine.abb σ=radius v∧s.hNA f offset N v q=true∧s.hNz f σ N=true:=by
 simp only[aaa.bdV.avX.hNy,Bool.and_eq_true] at h
 obtain⟨⟨⟨_,h6⟩,h7⟩,hp⟩:=h
 have hh:s.hNA f offset s.c7a 6 q=true:=by
  rcases hw with rfl|⟨rfl,hu,hr⟩
  · exact h6
  rw[if_pos ⟨hu,hr⟩] at h7
  exact h7
 by_cases hf:f.quick=true
 · rw[if_pos hf] at hp
   simp only[Bool.and_eq_true] at hp
   have hi:=hf
   rw[Info.quick,decide_eq_true_eq] at hi
   cases c7a
   · have hq:q=6:=hw.resolve_right (by have:=hi.1;omega)
     subst q
     refine⟨s.hNF,5,?_⟩
     rw[if_pos hf]
     have hstride:Affine.abb (f.prefix offset false cut)=radius 5:=by
      by_cases he:f.gap=2<;>by_cases hj:offset=3 <;>
       simp[Info.prefix,Affine.abb,he,hj,radius]
     exact⟨hstride,hp.2,by simpa[Info.prefix] using hp.1.2⟩
   refine⟨s.c7a,6,?_⟩
   rw[if_pos hf]
   exact⟨rfl,hh,by cases cut;exact hp.1.1.1;exact hp.1.1.2⟩
 rw[if_neg hf] at hp
 refine⟨s.c7a,6,?_⟩
 rw[if_neg hf]
 exact⟨Affine.hNw _,hh,hp⟩
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.Four
variable{χ:bdX}{ξ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
variable{Lmax:ℕ}
local notation "AB" => nPm.hM8.mk a w z q₀ J₀ Lmax
theorem qsH(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H=r₀)(hjt:hNp H=J₁)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hL:L₀≤Lmax)
  (hp:∀P∈bgs k l a w z q₀ J₀ L₀,π P∈bgs k l a w z q₀ J₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.aKV μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   nPm.increment AB (nPm.hM8.residual AB (toE H)) aab.scale
    (weightedTotalDegree aab.scale (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈hM7.afq φ l ⟨a,w,z,q₀,J₀⟩ aab.scale (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀∧hNp H≤J₁∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hf₀:nPm.hM8.hNa AB (toE H):=by
  unfold nPm.hM8.hNa
  dsimp only
  rw[ajn,ajo,aag.bhY,hNr.bhX,hM7.hNb,hNr.mXa,hZ,hQ,hjt]
  exact⟨hM.ajs.size,hM.ajs.width,hM.ajs.cap,hM.ajs.joint,hM.ajs.aum,hS.trans (hM.ajs.aOt.trans hL)⟩
 have hr (t:ℕ):=nPm.ahV hφ (ajp hh.prime.ne_zero) hf₀ l t (ω:=aab.scale)
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs bgw
  (nPm.ahX φ l AB aab.scale) (nPm.ahW φ l AB aab.scale)
  (fun _=>nPm.ahU) (fun t _=>hr t)
  (fun P hP=>nPm.hNh φ (afg le_rfl bgv (bgw hP)) hL) ht h₁
 refine⟨t,hw,y,?_,nPm.bld hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.adH.Tilt.Four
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
open adH.Tilt adH.Tilt.Four
theorem Trace.nP3{gap:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:bgm.bgp H=2)
  (hpair:adH.aeA H=r)(hr₃:r≤3)(hs:aTw H=H.totalDegree+j)
  (hm:fZ3 ρ fam E H (f0g H r 2 gap 0))
  (hc:ag9.check (f0g H r 2 gap 0) j x=true)
  (hnew:ag9.nP3 (f0g H r 2 gap 0)=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=f0g H r 2 gap 0
 obtain⟨htest,_,_,hwin⟩:=aaa.bdV.avX.aFk hc
 have hwin':x.aL6 (f.bdZ j) H.totalDegree (Raw.index H) j ag9.a ag9.w ag9.z ag9.p ag9.R
   r ag9.l ag9.d ag9.c=true:=hwin
 obtain⟨hguard,hstep,hallow,aXv⟩:=adH.aj0.qsJ hwin' (by omega) τ.anE hl hr
  (aFu _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 have hdue:=τ.dcl g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=adH.aj0.f0j hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:aab.width (toE H)=6∨aab.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=hNB (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=hNt ht hu
 change ag9.nP3 f=true at hnew
 simp only[aaa.bdV.avX.nP3,Bool.and_eq_true,decide_eq_true_eq] at hnew
 obtain⟨⟨⟨⟨⟨⟨⟨hinfo,hzones⟩,hlane⟩,hfast⟩,hslow⟩,h6⟩,h7s⟩,h7f⟩:=hnew
 obtain⟨hu₇,hr₃',hb₉,hb₁⟩:=hinfo
 change Raw.index H=7 at hu₇
 change 9≤H.totalDegree at hb₉
 change H.totalDegree≤17 at hb₁
 have pick:∃(c7a:Bool) (δ':Derivation ℤ L L),
   aab.width (toE H)=7→ Affine.Path (f.hDX c7a) φ δ' table.d (toE H) H.totalDegree:=by
  by_cases h7:aab.width (toE H)=7
  case neg=>exact⟨false,0,fun h=>(h7 h).elim⟩
  have hfull:=hh.full
  rw[hu₇] at hfull
  have he:(toE H).degreeOf 3=2:=(bgm.bmU _).symm.trans
   ((bgm.bhY H).trans ht)
  have hn:pderiv 3 (pderiv 3 (toE H))≠0:=by
   rw[pderiv_map,pderiv_map]
   exact ajp (hNE ht)
  obtain⟨c7a,δ',hpath⟩:=Affine.aeY (if gap=2 then 20 else 10) (by split<;>decide)
   h7 hfull table hφ hff he hn (by omega) hb₁
  exact⟨c7a,δ',fun _=>hpath⟩
 obtain⟨c7a,δ',hpath⟩:=pick
 let σ:=if aab.width (toE H)=7 then f.hDX c7a else Affine.aQ9 f.aQ9
 have get:∃(N:fZ4) (v:ℕ),Affine.abb σ=radius v ∧
   ag9.nP2 f N v (aab.width (toE H))=true∧ag9.hNz f σ N=true:=by
  by_cases h:aab.width (toE H)=7
  · have hσ:σ=f.hDX c7a:=if_pos h
    rw[hσ,h]
    cases c7a
    · refine⟨ag9.c7a,5,?_,h7s,hslow⟩
      by_cases he:f.gap=2<;>simp[Info.hDX,Affine.abb,he,radius]
    exact⟨ag9.hNF,6,rfl,h7f,hfast⟩
  have hσ:σ=Affine.aQ9 f.aQ9:=if_neg h
  have he:aab.width (toE H)=6:=by clear * - hw h;omega
  rw[hσ,he]
  exact⟨ag9.c7a,6,Affine.hNw _,h6,hlane⟩
 obtain⟨N,v,hstride,ad3,hpage⟩:=get
 obtain⟨page,hchain⟩:=Affine.aa2 hpage
 have hq:aab.width (toE H)≤Raw.index H:=(aab.ahg _).trans hh.full.index.le
 have hpos:0<aab.width (toE H):=by clear * - hw;omega
 let A:hM7.hM8:=⟨ag9.a,ag9.w,ag9.z,ag9.p,ag9.R⟩
 have hA:A.hNa (toE H):=by
  unfold hM7.hM8.hNa
  dsimp only[A]
  rw[ajn,ajo,bgm.bhY,hNr.bhX,hM7.hNb,ht,hpair,ht₄]
  exact⟨aXv.ajs.size,aXv.ajs.width,aXv.ajs.cap,aXv.ajs.joint,aXv.ajs.aum⟩
 have charge: ∑t∈range (ag9.w+1),hM7.increment A (A.residual (toE H)) aab.scale
   (aab.width (toE H)) t*N.cost v (aab.width (toE H)) t≤ag9.c:=by
  have ho:=hM7.hNl (ω:=aab.scale) hφ (ajp hh.prime.ne_zero) hA
  change ∀t,(hM7.row _ _ (aab.width (toE H)) t).card≤_ at ho
  simp only[hM7.hM8.residual,A,ajn,ajo,bgm.bhY,
   hNr.bhX,hM7.hNb,ht,hpair,ht₄] at ho ⊢
  exact fZ4.bound (hM7.sound hzones.1 hzones.2 ho) hpos ad3
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.Tilt.Four.hPo hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
  (bdr:=N.cost v (aab.width (toE H))) (π:=S.swap ag9.l)
  (fun P hv=>adH.Tilt.Four.bic S P hv) hμ IRSProfile.card_index hpay hφ aXv charge
 have hoff:(fun i=>f0m x.level x.abb 0 (μ i))=fun i=>x.level-x.abb*μ i:=by
  funext i
  simp[f0m,aeV.f0B]
 rw[hoff] at hy
 have ho:Affine.Mixed σ H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d
   (aab.width (toE H)) n (N.cost v (aab.width (toE H)) n):=by
  have he:=Affine.aat page.positive hq hn hchain
  rw[hstride] at he
  exact he
 have hp:Affine.Basics σ H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d:=page
 have hi:Raw.index H≤12:=hu.trans (by decide)
 by_cases hf:aab.width (toE H)=7
 · specialize hpath hf
   have hσ:σ=f.hDX c7a:=if_pos hf
   rw[hσ] at ho hp
   have hw':aab.width (toE H)=Raw.index H:=hf.trans hu₇.symm
   have ho':Affine.Mixed (f.hDX c7a) H.totalDegree (Raw.index H) ag9.a ag9.w
     ag9.l ag9.d (Raw.index H) n (N.cost v (aab.width (toE H)) n):=by
    conv=>arg 8;rw[←hw']
    exact ho
   obtain⟨I₀,hI,hcard,hsecond⟩:=hND (σ:=f.hDX c7a) g hh hu₇ ht hb₉ hb₁ (gap:=gap) rfl hm.ags
   have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
   apply Affine.j4U hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
    ρ h₀ (hM7.agv hroof) hw' hu₇ hp ho' τ.anE hstep
   intro z hz i j h₁ h₂
   obtain⟨hz',hr⟩:=mem_filter.mp hz
   exact τ.a5E hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
 have hσ:σ=Affine.aQ9 f.aQ9:=if_neg hf
 rw[hσ] at ho hp
 exact jYu (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
  hh.mixed hφ hff ρ h₀ (hM7.agv hroof) hp ho τ.anE hstep
  (fun z hz i j h₁ h₂=>τ.a5E hh hi hμ hφ hallow hy hz h₁ h₂)
theorem Trace.qsI{gap:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:bgm.bgp H=2)
  (hpair:adH.aeA H=r)(hr₃:r≤3)(hs:aTw H=H.totalDegree+j)
  (hm:fZ3 ρ fam E H (f0g H r 2 gap 0))
  (hc:ag9.check (f0g H r 2 gap 0) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=f0g H r 2 gap 0
 obtain⟨htest,hcut,_,hwin⟩:=aaa.bdV.avX.aFk hc
 change ag9.aL6 f j=true at htest
 rw[aaa.bdV.avX.aL6] at htest
 split at htest
 · exact τ.nP3 g hh hd hgate hu ht hpair hr₃ hs hm hc htest hl hr
 have hwin':x.aL6 (f.bdZ j) H.totalDegree (Raw.index H) j ag9.a ag9.w ag9.z ag9.p ag9.R
   r ag9.l ag9.d ag9.c=true:=hwin
 obtain⟨hguard,hstep,hallow,aXv⟩:=adH.aj0.qsJ hwin' (by omega) τ.anE hl hr
  (aFu _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 have hdue:=τ.dcl g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=adH.aj0.f0j hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:aab.width (toE H)=6∨aab.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=hNB (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=hNt ht hu
 have pick:∃(c7a cut:Bool) (δ':Derivation ℤ L L),
   f.quick=true→ Affine.Path (f.prefix j c7a cut) φ δ' table.d (toE H) H.totalDegree:=by
  by_cases hf:f.quick=true
  case neg=>exact⟨false,false,0,fun h=>(hf h).elim⟩
  rw[Info.quick,decide_eq_true_eq] at hf
  obtain⟨hu₆,hb₈,hb₁⟩:=hf
  change Raw.index H=6 at hu₆
  have hfull:=hh.full
  rw[hu₆] at hfull
  have he:(toE H).degreeOf 3=2:=(bgm.bmU _).symm.trans
   ((bgm.bhY H).trans ht)
  have hn:pderiv 3 (pderiv 3 (toE H))≠0:=by
   rw[pderiv_map,pderiv_map]
   exact ajp (hNE ht)
  obtain⟨c7a,cut,δ',hpath⟩:=Affine.choice (if gap=2 then (if j=3 then 24 else 20) else 10) (by split_ifs<;>decide) ((aag.bhX H).trans hpair)
   hfull table hφ hff he hn hb₈ hb₁
   (by
    intro _ he hb
    apply abk.agR.agS.mp
    change adH.aTw (toE H)≤15
    rw[hNr.mXa,hs]
    split_ifs at he<;>omega)
   (by
    intro _ he hb
    apply abk.agR.agS.mp
    change adH.aTw (toE H)≤16
    rw[hNr.mXa,hs]
    split_ifs at he<;>omega)
  exact⟨c7a,cut,δ',fun _=>hpath⟩
 obtain⟨c7a,cut,δ',hpath⟩:=pick
 obtain⟨N,v,hstride,ad3,hpage⟩:=hNx htest hw c7a cut
 let σ:=if f.quick then f.prefix j c7a cut else Affine.aQ9 f.aQ9
 obtain⟨page,hchain⟩:=Affine.aa2 hpage
 have hq:aab.width (toE H)≤Raw.index H:=(aab.ahg _).trans hh.full.index.le
 have hpos:0<aab.width (toE H):=by clear * - hw;omega
 by_cases hzero:ag9.cut=0
 · rw[aaa.bdV.avX.hNA,if_pos hzero] at ad3
   let A:hM7.hM8:=⟨ag9.a,ag9.w,ag9.z,ag9.p,ag9.R⟩
   have hA:A.hNa (toE H):=by
    unfold hM7.hM8.hNa
    dsimp only[A]
    rw[ajn,ajo,bgm.bhY,hNr.bhX,hM7.hNb,ht,hpair,ht₄]
    exact⟨aXv.ajs.size,aXv.ajs.width,aXv.ajs.cap,aXv.ajs.joint,aXv.ajs.aum⟩
   have charge: ∑t∈range (ag9.w+1),hM7.increment A (A.residual (toE H)) aab.scale
     (aab.width (toE H)) t*N.cost v (aab.width (toE H)) t≤ag9.c:=by
    have ho:=hM7.hNl (ω:=aab.scale) hφ (ajp hh.prime.ne_zero) hA
    change ∀t,(hM7.row _ _ (aab.width (toE H)) t).card≤_ at ho
    simp only[hM7.hM8.residual,A,ajn,ajo,bgm.bhY,
     hNr.bhX,hM7.hNb,ht,hpair,ht₄] at ho ⊢
    simp only[aaa.bdV.avX.hNy,Bool.and_eq_true,decide_eq_true_eq] at htest
    exact fZ4.bound (hM7.sound htest.1.1.1.1 htest.1.1.1.2 ho) hpos ad3
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.Tilt.Four.hPo hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
    (bdr:=N.cost v (aab.width (toE H))) (π:=S.swap ag9.l)
    (fun P hv=>adH.Tilt.Four.bic S P hv) hμ IRSProfile.card_index hpay hφ aXv charge
   have hoff:(fun i=>f0m x.level x.abb 0 (μ i))=fun i=>x.level-x.abb*μ i:=by
    funext i
    simp[f0m,aeV.f0B]
   rw[hoff] at hy
   have ho:Affine.Mixed σ H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d
     (aab.width (toE H)) n (N.cost v (aab.width (toE H)) n):=by
    have he:=Affine.aat page.positive hq hn hchain
    rw[hstride] at he
    exact he
   have hp:Affine.Basics σ H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d:=page
   have hi:Raw.index H≤12:=hu.trans (by decide)
   by_cases hf:f.quick=true
   · specialize hpath hf
     have hσ:σ=f.prefix j c7a cut:=if_pos hf
     rw[hσ] at ho hp
     rw[Info.quick,decide_eq_true_eq] at hf
     obtain⟨hu₆,hb₈,hb₁⟩:=hf
     change Raw.index H=6 at hu₆
     have hw':aab.width (toE H)=Raw.index H:=by clear * - hu₆ hw hq;omega
     have hW:aag.afz 3 (toE H)=2*3:=by
      change aab.width (toE H)=6
      exact hw'.trans hu₆
     have ho':Affine.Mixed (f.prefix j c7a cut) H.totalDegree (Raw.index H) ag9.a ag9.w
       ag9.l ag9.d (Raw.index H) n (N.cost v (aab.width (toE H)) n):=by
      conv=>arg 8;rw[←hw']
      exact ho
     obtain⟨I₀,hI,hcard,hsecond⟩:=hNC (σ:=f.prefix j c7a cut) g hh hu₆ ht hb₈ hb₁ (gap:=gap) (offset:=j) rfl hm.ags
     have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
     apply Affine.j4V hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
      ρ h₀ (hM7.abi hroof) hW hu₆ hp (Or.inr rfl) ho' τ.anE hstep
     intro z hz i j h₁ h₂
     obtain⟨hz',hr⟩:=mem_filter.mp hz
     exact τ.a5E hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
   have hσ:σ=Affine.aQ9 f.aQ9:=if_neg hf
   rw[hσ] at ho hp
   exact jYu (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
    hh.mixed hφ hff ρ h₀ (hM7.agv hroof) hp ho τ.anE hstep
    (fun z hz i j h₁ h₂=>τ.a5E hh hi hμ hφ hallow hy hz h₁ h₂)
 rw[aaa.bdV.avX.hNA,if_neg hzero,Bool.and_eq_true,decide_eq_true_eq] at ad3
 obtain⟨⟨hroom,hroom',hyg⟩,ad3⟩:=ad3
 have hL:ag9.a+ag9.w-x.trim≤ag9.a+ag9.w-ag9.cut:=
  Nat.sub_le_sub_left hcut _
 let A:nPm.hM8:=
  ⟨ag9.a,ag9.w,ag9.z,ag9.p,ag9.R,ag9.a+ag9.w-ag9.cut⟩
 have hA:A.hNa (toE H):=by
  unfold nPm.hM8.hNa
  dsimp only[A]
  rw[ajn,ajo,bgm.bhY,hNr.bhX,hM7.hNb,
   hNr.mXa,ht,hpair,ht₄,hs]
  exact⟨aXv.ajs.size,aXv.ajs.width,aXv.ajs.cap,aXv.ajs.joint,
   aXv.ajs.aum,aXv.ajs.aOt.trans hL⟩
 have charge: ∑t∈range (ag9.w+1),nPm.increment A (A.residual (toE H)) aab.scale
   (aab.width (toE H)) t*N.cost v (aab.width (toE H)) t≤ag9.c:=by
  have ho:=nPm.hNl (ω:=aab.scale) hφ (ajp hh.prime.ne_zero) hA
  change ∀t,(nPm.row _ _ (aab.width (toE H)) t).card≤_ at ho
  have hres:ag9.a+ag9.w-ag9.cut-(H.totalDegree+j) =
    ag9.a-H.totalDegree+(ag9.w-Raw.index H)-(ag9.cut+j-Raw.index H):=by
   change Raw.index H≤ag9.cut+j at hyg
   have hs₀:=aXv.ajs.size
   have hw₀:=aXv.ajs.width
   clear * - hyg hs₀ hw₀
   omega
  simp only[nPm.hM8.residual,A,ajn,ajo,bgm.bhY,
   hNr.bhX,hM7.hNb,hNr.mXa,ht,hpair,ht₄,hs,hres] at ho ⊢
  simp only[aaa.bdV.avX.hNy,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact fZ4.bound (nPm.sound htest.1.1.1.1 htest.1.1.1.2 hroom hroom' ho) hpos ad3
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.Tilt.Four.qsH hh.toAtom τ.positive ht hpair ht₄ hs.le
  (Or.inl hs) hL (bdr:=N.cost v (aab.width (toE H))) (π:=S.swap ag9.l)
  (fun P hv=>adH.Tilt.Four.bic S P hv) hμ IRSProfile.card_index hpay hφ aXv charge
 have hoff:(fun i=>f0m x.level x.abb 0 (μ i))=fun i=>x.level-x.abb*μ i:=by
  funext i
  simp[f0m,aeV.f0B]
 rw[hoff] at hy
 have ho:Affine.Mixed σ H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d
   (aab.width (toE H)) n (N.cost v (aab.width (toE H)) n):=by
  have he:=Affine.aat page.positive hq hn hchain
  rw[hstride] at he
  exact he
 have hp:Affine.Basics σ H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d:=page
 have hi:Raw.index H≤12:=hu.trans (by decide)
 by_cases hf:f.quick=true
 · specialize hpath hf
   have hσ:σ=f.prefix j c7a cut:=if_pos hf
   rw[hσ] at ho hp
   rw[Info.quick,decide_eq_true_eq] at hf
   obtain⟨hu₆,hb₈,hb₁⟩:=hf
   change Raw.index H=6 at hu₆
   have hw':aab.width (toE H)=Raw.index H:=by clear * - hu₆ hw hq;omega
   have hW:aag.afz 3 (toE H)=2*3:=by
    change aab.width (toE H)=6
    exact hw'.trans hu₆
   have ho':Affine.Mixed (f.prefix j c7a cut) H.totalDegree (Raw.index H) ag9.a ag9.w
     ag9.l ag9.d (Raw.index H) n (N.cost v (aab.width (toE H)) n):=by
    conv=>arg 8;rw[←hw']
    exact ho
   obtain⟨I₀,hI,hcard,hsecond⟩:=hNC (σ:=f.prefix j c7a cut) g hh hu₆ ht hb₈ hb₁ (gap:=gap) (offset:=j) rfl hm.ags
   have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
   apply Affine.j4V hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
    ρ h₀ (hM7.abi hroof) hW hu₆ hp (Or.inr rfl) ho' τ.anE hstep
   intro z hz i j h₁ h₂
   obtain⟨hz',hr⟩:=mem_filter.mp hz
   exact τ.a5E hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
 have hσ:σ=Affine.aQ9 f.aQ9:=if_neg hf
 rw[hσ] at ho hp
 exact jYu (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
  hh.mixed hφ hff ρ h₀ (hM7.agv hroof) hp ho τ.anE hstep
  (fun z hz i j h₁ h₂=>τ.a5E hh hi hμ hφ hallow hy hz h₁ h₂)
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
theorem mXe{F:MvPolynomial Coord E}(hm:pderiv 2 (pderiv 3 F)≠0):
  1≤bgm.bgp F∧2≤adH.aeA F:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.acX hm)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 2).mp hi
 have hh:ν+Finsupp.single 3 1∈F.support:=by
  rw[MvPolynomial.mem_support_iff] at hν ⊢
  rw[coeff_pderiv] at hν
  exact left_ne_zero_of_mul hν
 have ht:=abk.agR.agZ bgm.tag F _ hh
 have ht':=abk.agR.agZ aag.tag F _ hh
 change _≤bgm.bgp F at ht
 change _≤adH.aeA F at ht'
 rw[bgm.aem] at ht
 rw[aag.aem] at ht'
 simp[Finsupp.single_apply] at ht ht'
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem Trace.mXc{gap bd1:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hpair:adH.aeA H=r)(hs:aTw H=H.totalDegree+j)
  (hm:fZ3 ρ fam E H (f0g H r 1 gap bd1))
  (hE:bd1=1→H.totalDegree≤13∧bd5 H%2=0)
  (hO:bd1=2→H.totalDegree≤13∧bd5 H%2=1)
  (hc:ag9.check (f0g H r 1 gap bd1) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=f0g H r 1 gap bd1
 have htop:bgm.bgp (toE H)≤1:=(bgm.bhY _).le.trans ht
 have hz:bgm.bgp (toE H)=1:=le_antisymm htop (mXe hmix).1
 have hz':bgm.bgp H=1:=(bgm.bhY (E:=E) _).symm.trans hz
 obtain⟨htest,hcut,hpad,hwin⟩:=aaa.bdV.avX.aFk hc
 change ag9.line f j=true at htest
 rw[aaa.bdV.avX.line,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,hb₁,hw₁,hj⟩,hpage⟩,hrest⟩:=htest
 obtain⟨page,bmB,hchain⟩:=Affine.jYq hpage
 have hwin':x.basic (f.bdZ j) H.totalDegree (Raw.index H) j ag9.a ag9.w ag9.z ag9.p
   (ag9.tip f) (ag9.edge f) ag9.l ag9.d ag9.c=true:=hwin
 obtain⟨hguard,hstep,hallow,aXv⟩:=adH.aj0.fZ6 hwin' (by omega) τ.anE hl hr
  (aFu _ hh.prime.ne_zero)
 have hq:aab.bet (toE H)≤3:=by
  refine abk.agR.agS.mpr fun x hx=> ?_
  have h₁:adI.ord x≤6:=(abk.agR.agZ Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu.le)
  have h₂:Finsupp.weight bgm.tag x≤1:=(abk.agR.agZ bgm.tag (toE H) _ hx).trans htop
  rw[bgm.aem] at h₂
  rw[adI.ad8] at h₁
  change aab.bep x≤3
  rw[aab.ber]
  omega
 have hw:=le_antisymm hq (Plane.bel hmix)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 have hdue:=τ.dcl g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (fun _=>hpair) (fun _=>⟨hu,ht⟩) (by intro h;cases h) hE hO hμ
 have hpay:=adH.aj0.f0j hguard hr hdue
 have ht₀:bgm.bgp H≤ag9.tip f ∧
   (bgm.bgp H=ag9.tip f∨ag9.w-Raw.index H≤ag9.z-ag9.tip f) ∧
   adH.aeA H≤ag9.edge f ∧
   (adH.aeA H=ag9.edge f∨ag9.w-Raw.index H≤ag9.p-ag9.edge f):=by
  unfold aaa.bdV.avX.tip aaa.bdV.avX.edge
  by_cases he:ag9.z=ag9.w
  · rw[if_pos he,if_pos he,he,hpad he]
    exact⟨(adH.bh5 H).1,Or.inr le_rfl,(adH.bh5 H).2,Or.inr le_rfl⟩
  rw[if_neg he,if_neg he]
  exact⟨ht,Or.inl hz',hpair.le,Or.inl hpair⟩
 obtain⟨ht₀,hz₀,hp₀,hp₁⟩:=ht₀
 have allowed (d:ℕ) (hd:d≤x.trim):
   hNr.hM8.hNa ⟨ag9.a,ag9.w,ag9.z,ag9.p,ag9.a+ag9.w-d⟩ (toE H):=by
  unfold hNr.hM8.hNa
  dsimp only
  rw[ajn,ajo,bgm.bhY,hNr.bhX,hNr.mXa,hs]
  exact⟨aXv.ajs.size,aXv.ajs.width,ht₀.trans aXv.ajs.cap,hp₀.trans aXv.ajs.joint,
   aXv.ajs.aOt.trans (Nat.sub_le_sub_left hd _)⟩
 have hp':adH.aeA (toE H)=r:=(hNr.bhX _).trans hpair
 have hs':adH.aTw (toE H)=H.totalDegree+j:=(hNr.mXa _).trans hs
 have hi':idx (toE H)=6:=(ajo _).trans hu
 have hoff:(fun i=>f0m x.level x.abb 0 (μ i))=fun i=>x.level-x.abb*μ i:=by
  funext i
  simp[f0m,aeV.f0B]
 obtain⟨table⟩:=g.table
 have hpage':Affine.Basics (Affine.aQ9 f.aQ9) H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d:=
  hu.symm ▸ page
 have hpermit:bmw H.totalDegree (Raw.index H) ag9.a ag9.w ag9.alt:=hu.symm ▸ bmB
 by_cases hzero:ag9.cut=0
 · rw[if_pos hzero] at hrest
   rw[aaa.bdV.avX.ce3,Bool.and_eq_true,decide_eq_true_eq] at hrest
   have hA:hNr.hM8.hNa ⟨ag9.a,ag9.w,ag9.z,ag9.p,ag9.a+ag9.w⟩ (toE H):=
    allowed 0 (Nat.zero_le _)
   have hand:=hNr.mW8.direct hrest.1.1 hrest.1.2 hw₁ hb₁ hj hφ
    (ajp hh.prime.ne_zero) hA (ajn _) hi' hz hp' hs' hw
   have charge:=fZ4.mXb hand (by decide:0<9) hrest.2
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=hNr.mXh hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
    (Nat.sub_le _ _) hNr.mXd (bdr:=ag9.c7a.cost 5 9) (π:=S.swap ag9.l)
    (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hpay hφ aXv charge
   rw[hoff] at hy
   have ho:Affine.bmx f.aQ9 H.totalDegree (Raw.index H) ag9.alt 0 ag9.l ag9.d n
     (ag9.c7a.cost 5 9 n):=by
    rw[hu]
    have hk:3*n/4≤6*ag9.w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
    obtain⟨s,y,hs,hy,hO⟩:=Affine.jYo page.positive hk hchain
    rw[fZ4.cost,bdr,show 6*radius 5=12 by decide,show 9*n/12=3*n/4 by omega]
    exact⟨s,y,by omega,hy,hO⟩
   exact jYv (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
    hpermit htop hmix hw hφ hff ρ h₀ (hNr.mXi hroof) hpage' ho
    τ.anE hstep (fun z hz i j h₁ h₂=>τ.a5E hh (by omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hzero] at hrest
 simp only[aaa.bdV.avX.aE3,Bool.and_eq_true,decide_eq_true_eq] at hrest
 obtain⟨⟨hr₂,hz₂,hp₂,hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
 have hA:=allowed ag9.cut hcut
 rw[hz₂,hp₂] at hA
 have hp₂':adH.aeA (toE H)=2:=hp'.trans hr₂
 have hand:=hNr.mW9.direct page.aaS hy₂ hY₂ page.residual hy₃ hY₃ hw₁ hb₁ hg
  hφ (ajp hh.prime.ne_zero) hA (ajn _) hi' hz hp₂' hs'
 have charge:=fZ4.bound hand (by decide:0<6) hnodes
 let A:hNr.hM8:=⟨ag9.a,ag9.w,ag9.z,ag9.p,ag9.a+ag9.w-ag9.cut⟩
 have charge': ∑t∈range (ag9.w+1),hNr.increment A (A.residual (toE H)) aag.tag
   (adH.aeA (toE H)) t*ag9.c7a.cost 6 6 t≤ag9.c:=by
  unfold A
  rw[hz₂,hp₂]
  exact charge
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=hNr.mXh hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
  (Nat.sub_le_sub_left hcut _) hNr.mXg (bdr:=ag9.c7a.cost 6 6) (π:=S.swap ag9.l)
  (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hpay hφ aXv charge'
 rw[hoff] at hy
 rw[hz₂,hp₂] at hroof
 have ho:Affine.j4S f.aQ9 H.totalDegree (Raw.index H) ag9.alt 0 ag9.l ag9.d n
   (ag9.c7a.cost 6 6 n):=by
  rw[hu]
  have hk:6*n/(6*radius 6)≤6*ag9.w/(6*radius 6):=
   Nat.div_le_div_right (Nat.mul_le_mul_left 6 hn)
  obtain⟨s,y,hs,hy,hO⟩:=Affine.jYo page.positive hk hchain
  rw[show 6*radius 6=6 by decide] at hs
  exact⟨s,y,by omega,hy,hO⟩
 have hW:aag.afz 2 (toE H)=4:=(hNr.mXf _).trans (by rw[hp₂'])
 exact j4T (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
  hpermit htop hmix hW hφ hff ρ h₀ (hNr.mXj hroof) hpage' ho
  τ.anE hstep (fun z hz i j h₁ h₂=>τ.a5E hh (by omega) hμ hφ hallow hy hz h₁ h₂)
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
inductive f1G(b u r t g i j:ℕ):Prop where
 | fixed (h:aaa.bdV.anK ⟨b,u,r,t,0,0⟩ g i j)
 | pair (h₁:aaa.bdV.anK ⟨b,u,r,t,1,0⟩ g i j) (h₂:aaa.bdV.anK ⟨b,u,r,t,2,0⟩ g i j)
 | both (ht:t=1) (hb:b≤13) (h₁:aaa.bdV.anK ⟨b,u,r,t,1,1⟩ g i j) (h₂:aaa.bdV.anK ⟨b,u,r,t,1,2⟩ g i j)
  (h₃:aaa.bdV.anK ⟨b,u,r,t,2,1⟩ g i j)(h₄:aaa.bdV.anK ⟨b,u,r,t,2,2⟩ g i j)
theorem f1G.get(g:bgO ρ fam R E)(hh:aTz fam jets R H)
  (h:f1G H.totalDegree (Raw.index H) r t v i j):
  ∃gap bd1:ℕ,fZ3 ρ fam E H (f0g H r t gap bd1) ∧
   (bd1=1→H.totalDegree≤13∧bd5 H%2=0) ∧
   (bd1=2→H.totalDegree≤13∧bd5 H%2=1) ∧
   (t=2→ bd1=0) ∧
   aaa.bdV.anK (f0g H r t gap bd1) v i j:=by
 have hsplit:∃gap:ℕ,(gap=1∨gap=2)∧ ∀p,fZ3 ρ fam E H (f0g H r t gap p):=by
  by_cases hg:rNc ρ fam E H
  · exact⟨1,Or.inl rfl,fun _=>⟨by simpa[f0g,Info.aQ9,Affine.aQ9,Affine.budget] using hh.aaS,fun _=>hg⟩⟩
  have hv:264939999999999998<(akt fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.aaR)
    (fun z=>eval (jets z) (toE H)=0)
   rw[←g.seed.count] at hs
   unfold rNc at hg
   unfold akt aPx
   clear * - hg hs
   omega
  exact⟨2,Or.inr rfl,fun _=>⟨by simpa[f0g,Info.aQ9,Affine.aQ9,Affine.budget] using hv,fun h=>by cases h⟩⟩
 obtain⟨gap,hg,hm⟩:=hsplit
 cases h with
 | fixed h=>exact⟨0,0,fZ3.standard hh rfl,by omega,by omega,by omega,h⟩
 | pair h₁ h₂=>
  refine⟨gap,0,hm 0,by omega,by omega,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₁
  exact h₂
 | both ht hb h₁ h₂ h₃ h₄=>
  by_cases he:bd5 H%2=0
  · refine⟨gap,1,hm 1,fun _=>⟨hb,he⟩,by omega,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₃
  refine⟨gap,2,hm 2,by omega,fun _=>⟨hb,by omega⟩,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₂
  exact h₄
theorem m8e(H:ahI k):adH.aeA H≤H.totalDegree:=by
 refine Finset.sup_le fun x hx=> ?_
 refine le_trans ?_ (show x.degree≤H.totalDegree from le_totalDegree hx)
 rw[aag.aem,adW]
 omega
theorem hWH(hi:Raw.index H≤7):adH.aeA H≤3:=by
 refine Finset.sup_le fun x hx=> ?_
 have h:ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
 rw[ad8] at h
 rw[aag.aem]
 omega
theorem m8d{F:MvPolynomial Coord E}(hu:idx F=7)(ht:bgm.bgp F≤1)
  (hm:pderiv 2 (pderiv 3 F)=0):aab.width F≤6:=by
 refine Finset.sup_le fun x hx=> ?_
 have h:ord x≤7:=(abk.agR.agZ Fin.val F _ hx).trans hu.le
 have h':Finsupp.weight bgm.tag x≤1:=(abk.agR.agZ bgm.tag F _ hx).trans ht
 rw[bgm.aem] at h'
 rw[ad8] at h
 change aab.tail x≤6
 rw[aab.aen]
 by_contra! hhigh
 have he:x 3=1∧x 2=2:=by omega
 obtain⟨y,rfl⟩:=aoo (show 0<x 3 by omega)
 simp[Finsupp.single_apply] at he
 obtain⟨z,rfl⟩:=aoo (show 0<y 2 by omega)
 have hz:z 3=0∧z 2=1:=by
  simp[Finsupp.single_apply] at he
  omega
 have hzero:=congrArg (fun f:MvPolynomial Coord E=>f.coeff z) hm
 have hunit:(1:E)+1≠0:=by
  rw[one_add_one_eq_two]
  exact_mod_cast (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide:(3:Coord)≠2),
  hz.1,hz.2,add_zero,Nat.cast_zero,Nat.cast_one,zero_add,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
theorem uWi(hb:9≤b)(ht:b≤13):
  570000000000000*aBn (↑(b-1:ℕ)) 5+discard b 7≤(aaP b 7:ℚ):=by
 have h:570000000000000*180*(6*(b-1)*5^2)+aaq.fee b 7 b 7 ≤
   720*aaP b 7+570000000000000*180*(3*5^3):=by
  interval_cases b<;>decide+kernel
 have hh:=aPs h
 push_cast at hh
 unfold aBn
 norm_num at hh ⊢
 exact hh
theorem m8u(g:bgO ρ fam R E)(hh:aTz fam jets R H)
  (hu:Raw.index H=7)(hb:9≤H.totalDegree)(ht:H.totalDegree≤13)
  (he:bgm.bgp H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':bgm.bgp (toE H)≤1:=(bgm.bhY _).le.trans he
 have hf:=hh.full.hI9 table (hh.toAtom.short g.seed)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show aBn (↑(H.totalDegree-1:ℕ)) 5≤aBn (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hh.aaS.not_ge
 rw[hu]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using uWi hb ht))
theorem m8j(h:(u=5∧b=15)∨(u=6∧2≤b∧b≤17)∨(u=7∧9≤b∧b≤17)):
  aaI u≤a4T b u:=by
 rcases h with ⟨rfl,rfl⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩
 · decide+kernel
 · interval_cases b<;>decide+kernel
 interval_cases b<;>decide+kernel
theorem Trace.f18(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:bgm.bgp H=2)
  (hs:aTw H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:f1G H.totalDegree (Raw.index H) (adH.aeA H) 2 v i j):False:=by
 obtain⟨gap,p,hm,_,_,hp,hc⟩:=hc.get g hh
 obtain rfl:=hp rfl
 obtain⟨ag9,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.qsI g hh hd hgate hu ht rfl (hWH hu) hs hm hc h₁ h₂
theorem Trace.m8p(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hs:aTw H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:f1G H.totalDegree (Raw.index H) (adH.aeA H) 1 v i j):False:=by
 obtain⟨gap,p,hm,hE,hO,_,hc⟩:=hc.get g hh
 obtain⟨ag9,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.mXc g hh hd hgate hu ht hmix rfl hs hm hE hO hc h₁ h₂
inductive pG9(b u g i j:ℕ):Prop where
 | fixed (h:aaa.bdV.anK ⟨b,u,3,0,0,0⟩ g i j)
 | pair (h₁:aaa.bdV.anK ⟨b,u,3,0,1,0⟩ g i j)
   (h₂:aaa.bdV.anK ⟨b,u,3,0,2,0⟩ g i j)
 | crest (h:∀d,b+g≤d+u→d≤b→aaa.bdV.anK ⟨b,u,3,0,0,d⟩ g i j)
theorem Trace.m8q(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:bgm.bgp H≤1)
  (hw:3≤aab.width (toE H)∧aab.width (toE H)≤6)
  (hs:aTw H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:pG9 H.totalDegree (Raw.index H) v i j):False:=by
 have finish (gap p:ℕ) (hm:fZ3 ρ fam E H (f0g H 3 0 gap p))
   (hp:p=0∨3≤p)
   (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=aTw H∧y.degree=p)
   (cv:aaa.bdV.anK (f0g H 3 0 gap p) v i j):False:=by
  obtain⟨ag9,x,h₁,h₂,hc⟩:=cv _ hl hr
  exact τ.pyU g hh hd hgate hcase ht hw hs hm hp hcre hc h₁ h₂
 cases hc with
 | fixed cv=>exact finish 0 0 (fZ3.standard hh rfl) (Or.inl rfl) (by omega) cv
 | pair h₁ h₂=>
  by_cases hg:rNc ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[f0g,Info.aQ9,Affine.aQ9,Affine.budget] using hh.aaS
  have hv:264939999999999998<(akt fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.aaR)
    (fun z=>eval (jets z) (toE H)=0)
   rw[←g.seed.count] at hs
   unfold rNc at hg
   unfold akt aPx
   clear * - hg hs
   omega
  refine finish 2 0 ⟨?_,fun h=>by cases h⟩ (Or.inl rfl) (by omega) h₂
  simpa[f0g,Info.aQ9,Affine.aQ9,Affine.budget] using hv
 | crest cv=>
  obtain⟨y,hy,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
   (fun z=>Finsupp.weight slope z)
  have ht':Finsupp.weight slope y=aTw H:=he.symm
  have hd':y.degree≤H.totalDegree:=le_totalDegree hy
  have hw':adI.ord y≤Raw.index H:=Finset.le_sup (f:=fun z:Shape=>adI.ord z) hy
  have hmin:H.totalDegree+v≤y.degree+Raw.index H:=by
   clear * - ht' hw' hs
   rw[aei] at ht'
   rw[adI.ad8] at hw'
   omega
  have hn:3≤y.degree:=by clear * - hmin hcase;omega
  exact finish 0 y.degree (fZ3.standard hh rfl) (Or.inr hn) (fun _=>⟨y,hy,ht',rfl⟩)
   (cv y.degree hmin hd')
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f0C:avX:=⟨650000,242703,242703,242703,0,11637361,10236,0x1ab23c8aeae62a9f87201,358639,0,⟨34454712,[⟨934,34881289⟩,⟨5470,35114018⟩,⟨14686,36986743⟩,⟨27243,42088903⟩,⟨42622,51095052⟩,⟨60509,63744193⟩,⟨80688,79463652⟩,⟨102997,97757807⟩,⟨127307,118274088⟩,⟨153514,140770797⟩,⟨181531,165077363⟩,⟨211282,191066781⟩,⟨242703,218643132⟩,⟨283153,254388420⟩]⟩,⟨0,[]⟩⟩
private theorem f0E:f0C.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f0D:fZ1 ⟨8,7,3,0,0,0⟩ 0 1350000 1436809:=
 f0K (xs:=[⟨1350000,1395047,59805,560668,10236,3291001503469086666234,0,0,0,0⟩,
  ⟨1395048,1421779,59805,562203,10236,3313216168678399814718,0,0,0,0⟩,
  ⟨1421780,1436808,59805,563066,10236,3325738742112704842925,0,0,0,0⟩]) f0E Kq
private def f0F:avX:=⟨650000,266501,266501,266501,0,6883500,6825,0x21d1aecc9f97c3d55dc8e,374133,0,⟨26998412,[⟨1,27342227⟩,⟨6533,27820980⟩,⟨34482,40767535⟩,⟨91245,85466885⟩,⟨181995,164184709⟩,⟨310917,278916015⟩]⟩,⟨0,[]⟩⟩
private theorem f0J:f0F.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f0G:fZ1 ⟨8,7,3,0,0,0⟩ 0 1436809 1508827:=
 f0K (xs:=[⟨1436809,1451826,82482,568358,10763,3981200814408881354490,0,0,0,0⟩,
  ⟨1451827,1469465,82482,569440,10765,3999637070692049159723,0,0,0,0⟩,
  ⟨1469466,1488773,82482,570606,10765,4019907590500046266710,0,0,0,0⟩,
  ⟨1488774,1508826,82482,571817,10765,4041014201141059395447,0,0,0,0⟩]) f0J Kq
private theorem f0H:fZ1 ⟨8,7,3,0,0,0⟩ 0 1508827 1575485:=
 f0K (xs:=[⟨1508827,1529763,82482,573214,10780,4063067807162051548933,0,0,0,0⟩,
  ⟨1529764,1544051,82482,572820,10639,4078393257575072447469,0,0,0,0⟩,
  ⟨1544052,1559204,82482,573337,10596,4094256442612696456219,0,0,0,0⟩,
  ⟨1559205,1575484,82482,572767,10427,4111065112623749673349,0,0,0,0⟩]) f0J Kq
private theorem f0I:fZ1 ⟨8,7,3,0,0,0⟩ 0 1575485 1590001:=
 f0K (xs:=[⟨1575485,1590000,82482,573617,10427,4126143191075424528701,0,0,0,0⟩]) f0J Kq
theorem fZ8:fZ1 ⟨8,7,3,0,0,0⟩ 0 1350000 1590001:=((f0D.join f0G).join (f0H.join f0I))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f0L:avX:=⟨650000,241971,241971,241971,0,11569583,10203,0x1a74ed4d865afff59746b,358162,0,⟨34330604,[⟨931,34755654⟩,⟨5454,34987933⟩,⟨14641,36855920⟩,⟨27161,41945505⟩,⟨42493,50927236⟩,⟨60326,63540959⟩,⟨80445,79215863⟩,⟨102686,97455886⟩,⟨126923,117911764⟩,⟨153051,140341568⟩,⟨180983,164575089⟩,⟨210645,190487307⟩,⟨241971,217980719⟩,⟨282299,253618956⟩]⟩,⟨0,[]⟩⟩
private theorem f0N:f0L.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f0M:fZ1 ⟨8,7,3,0,0,0⟩ 1 1350000 1433447:=
 f0K (xs:=[⟨1350000,1393787,54702,560329,10203,3271784712776390083977,0,0,0,0⟩,
  ⟨1393788,1419207,54702,561784,10203,3292735088564844706378,0,0,0,0⟩,
  ⟨1419208,1433446,54702,562599,10203,3304499673680607822068,0,0,0,0⟩]) f0N Kq
private def f0O:avX:=⟨1007500,382257,382257,382257,0,12168571,15612,0x9cc9865795bd4b1c6d01a,559840,0,⟨43939623,[⟨1191,44484629⟩,⟨10763,45299493⟩,⟨30208,51521588⟩,⟨56704,66731993⟩,⟨89153,90477513⟩,⟨126896,120980705⟩,⟨169475,156929548⟩,⟨216547,197526916⟩,⟨267843,242273362⟩,⟨323141,290828143⟩,⟨382257,342944354⟩,⟨445966,399452710⟩]⟩,⟨0,[]⟩⟩
private theorem f0R:f0O.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f0P:fZ1 ⟨8,7,3,0,0,0⟩ 1 1433447 1568996:=
 f0K (xs:=[⟨1433447,1472944,99417,873821,15614,0x439c757998d08c5cb4f,0,0,0,0⟩,
  ⟨1472945,1509535,99417,877026,15614,0x44391b1b55898381c46,0,0,0,0⟩,
  ⟨1509536,1542302,99417,879896,15614,0x44c5fa2f24802d8c528,0,0,0,0⟩,
  ⟨1542303,1568995,99417,882234,15614,0x453926d91a1ae87fd92,0,0,0,0⟩]) f0R Kq
private theorem f0Q:fZ1 ⟨8,7,3,0,0,0⟩ 1 1568996 1590001:=
 f0K (xs:=[⟨1568996,1590000,99417,884075,15614,0x45941ad7bf6a2d0b186,0,0,0,0⟩]) f0R Kq
theorem fZ9:fZ1 ⟨8,7,3,0,0,0⟩ 1 1350000 1590001:=(f0M.join (f0P.join f0Q))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f0S:avX:=⟨650000,243251,243251,243251,0,11804797,10249,0x1ae61a48af35cf7683552,358995,0,⟨34721223,[⟨941,35151072⟩,⟨5488,35383083⟩,⟨14724,37250213⟩,⟨27309,42341668⟩,⟨42722,51339578⟩,⟨60649,63991177⟩,⟨80873,79725335⟩,⟨103232,98045229⟩,⟨127597,118596537⟩,⟨153863,141135282⟩,⟨181942,165489003⟩,⟨211760,191531740⟩,⟨243251,219165364⟩,⟨283792,254990960⟩]⟩,⟨0,[]⟩⟩
private theorem f0U:f0S.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f0T:fZ1 ⟨8,7,3,0,0,0⟩ 2 1350000 1432649:=
 f0K (xs:=[⟨1350000,1393097,58557,560661,10249,3303853690616779921307,0,0,0,0⟩,
  ⟨1393098,1418386,58557,562115,10249,3324991499710547126791,0,0,0,0⟩,
  ⟨1418387,1432648,58557,562935,10249,3336942407540179405676,0,0,0,0⟩]) f0U Kq
private def f0V:avX:=⟨1007500,377227,377227,377227,0,17999999,15435,0x9b52547b3651e92873739,556565,0,⟨53380122,[⟨1447,54041023⟩,⟨10886,54692700⟩,⟨30061,59800793⟩,⟨56190,72964074⟩,⟨88189,94634605⟩,⟨125408,123432746⟩,⟨167396,157998390⟩,⟨213816,197417871⟩,⟨264400,241102544⟩,⟨318931,288658683⟩,⟨377227,339805304⟩,⟨440098,395479766⟩]⟩,⟨0,[]⟩⟩
private theorem f0Y:f0V.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f0W:fZ1 ⟨8,7,3,0,0,0⟩ 2 1432649 1553500:=
 f0K (xs:=[⟨1432649,1467814,99702,871885,15439,0x41d9d6e0f43d420c3f2,0,0,0,0⟩,
  ⟨1467815,1500386,99702,874706,15439,0x42604aa1a93adb19db5,0,0,0,0⟩,
  ⟨1500387,1529356,99702,877215,15439,0x42d852992aac2995976,0,0,0,0⟩,
  ⟨1529357,1553499,99702,879306,15439,0x433cadb3b3f492c282f,0,0,0,0⟩]) f0Y Kq
private theorem f0X:fZ1 ⟨8,7,3,0,0,0⟩ 2 1553500 1590001:=
 f0K (xs:=[⟨1553500,1572747,99702,880973,15439,0x438ce4dc6c7a5438552,0,0,0,0⟩,
  ⟨1572748,1587792,99702,882276,15439,0x43cbb90472b50b0ecbb,0,0,0,0⟩,
  ⟨1587793,1590000,99702,882469,15439,0x43d509dc5c6700d7bd0,0,0,0,0⟩]) f0Y Kq
theorem f0a:fZ1 ⟨8,7,3,0,0,0⟩ 2 1350000 1590001:=(f0T.join (f0W.join f0X))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f0Z:avX:=⟨650000,243123,243123,243123,0,11771420,10243,0x1ada4013d7c1291faa7e3,358912,0,⟨34667641,[⟨940,35096832⟩,⟨5484,35328948⟩,⟨14715,37196830⟩,⟨27294,42289961⟩,⟨42699,51288492⟩,⟨60617,63938605⟩,⟨80831,79668837⟩,⟨103178,97981788⟩,⟨127529,118523426⟩,⟨153782,141052629⟩,⟨181846,165394584⟩,⟨211648,191424323⟩,⟨243123,219044686⟩,⟨283643,254852333⟩]⟩,⟨0,[]⟩⟩
private theorem f03:f0Z.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f00:fZ1 ⟨8,7,3,0,0,0⟩ 3 1350000 1429895:=
 f0K (xs:=[⟨1350000,1391904,63471,560544,10243,3299452143975605092574,0,0,0,0⟩,
  ⟨1391905,1416250,63471,561943,10243,3319765813003101154098,0,0,0,0⟩,
  ⟨1416251,1429894,63471,562727,10243,3331177111226910596728,0,0,0,0⟩]) f03 Kq
private def f04:avX:=⟨1007500,382073,382073,382073,0,17999999,15592,0xa1054721fdcab7da1ffb7,559720,0,⟨53529699,[⟨1451,54192471⟩,⟨11012,54859247⟩,⟨30434,60079764⟩,⟨56899,73501862⟩,⟨89311,95544076⟩,⟨127009,124783874⟩,⟨169539,159846053⟩,⟨216556,199808049⟩,⟨267792,244081437⟩,⟨323026,292269668⟩,⟨382073,344089652⟩,⟨445751,400493561⟩]⟩,⟨0,[]⟩⟩
private theorem f07:f04.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f05:fZ1 ⟨8,7,3,0,0,0⟩ 3 1429895 1557625:=
 f0K (xs:=[⟨1429895,1466080,99886,873084,15598,0x437188394621bbe1688,0,0,0,0⟩,
  ⟨1466081,1500286,99886,876077,15598,0x4403a548b5a247e9534,0,0,0,0⟩,
  ⟨1500287,1531338,99886,878794,15598,0x4488d13f323cbabf99e,0,0,0,0⟩,
  ⟨1531339,1557624,99886,881094,15598,0x44f9f1c635c9f2fdb72,0,0,0,0⟩]) f07 Kq
private theorem f06:fZ1 ⟨8,7,3,0,0,0⟩ 3 1557625 1590001:=
 f0K (xs:=[⟨1557625,1578572,99886,882927,15598,0x45545c1a6f1928fb123,0,0,0,0⟩,
  ⟨1578573,1590000,99886,883928,15598,0x4585d4f78a4f5aed7a4,0,0,0,0⟩]) f07 Kq
theorem f0b:fZ1 ⟨8,7,3,0,0,0⟩ 3 1350000 1590001:=(f00.join (f05.join f06))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f08:avX:=⟨650000,243017,243017,243017,0,9579866,10236,0x1a63f8c690caed89e0d36,358843,0,⟨31240726,[⟨847,31627875⟩,⟨5391,31885952⟩,⟨14622,33945897⟩,⟨27200,39464319⟩,⟨42604,48986391⟩,⟨60521,62102775⟩,⟨80733,78192603⟩,⟨103079,96772615⟩,⟨127430,117513059⟩,⟨153680,140189528⟩,⟨181744,164646668⟩,⟨211544,190764953⟩,⟨243017,218455635⟩,⟨283519,254291371⟩]⟩,⟨0,[]⟩⟩
private theorem f1a:f08.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f09:fZ1 ⟨8,7,3,0,0,0⟩ 4 1350000 1429512:=
 f0K (xs:=[⟨1350000,1391999,67734,560493,10236,3296756407803956889114,0,0,0,0⟩,
  ⟨1392000,1416223,67734,561884,10236,3316940383673093103647,0,0,0,0⟩,
  ⟨1416224,1429511,67734,562647,10236,3328038227830852777971,0,0,0,0⟩]) f1a Kq
private def f1b:avX:=⟨1007500,376241,376241,376241,0,14286227,15390,0x97755911be035efbdfd2c,555923,0,⟨47476742,[⟨1287,48065196⟩,⟨10705,48795250⟩,⟨29838,54441213⟩,⟨55910,68592174⟩,⟨87838,91215286⟩,⟨124976,120701402⟩,⟨166872,155714945⟩,⟨213189,195413517⟩,⟨263662,239265536⟩,⟨318073,286911568⟩,⟨376241,338093627⟩,⟨438947,393673367⟩]⟩,⟨0,[]⟩⟩
private theorem f1e:f1b.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f1c:fZ1 ⟨8,7,3,0,0,0⟩ 4 1429512 1545094:=
 f0K (xs:=[⟨1429512,1463348,106589,871134,15396,0x41748e58ad61089c964,0,0,0,0⟩,
  ⟨1463349,1494691,106589,873841,15396,0x41f4eb12f29a0b76b56,0,0,0,0⟩,
  ⟨1494692,1521982,106589,876198,15396,0x42651776084c94bae5f,0,0,0,0⟩,
  ⟨1521983,1545093,106589,878194,15396,0x42c460e31d89e64fc84,0,0,0,0⟩]) f1e Kq
private theorem f1d:fZ1 ⟨8,7,3,0,0,0⟩ 4 1545094 1590001:=
 f0K (xs:=[⟨1545094,1563514,106589,879785,15396,0x4310855db2b64a3dd57,0,0,0,0⟩,
  ⟨1563515,1577970,106589,880997,15392,0x434c5d9c51a7286b647,0,0,0,0⟩,
  ⟨1577971,1589150,106589,881944,15390,0x437ab5e6eed10157ad8,0,0,0,0⟩,
  ⟨1589151,1590000,106589,882019,15390,0x437e50aa0898ee849cf,0,0,0,0⟩]) f1e Kq
theorem f0c:fZ1 ⟨8,7,3,0,0,0⟩ 4 1350000 1590001:=(f09.join (f1c.join f1d))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f1m:avX:=⟨650000,245541,245541,245541,0,11772784,10319,0x1b9cf9315b98bebc0b196,360486,0,⟨34744845,[⟨942,35175001⟩,⟨5531,35411227⟩,⟨14855,37311655⟩,⟨27559,42486633⟩,⟨43118,51614888⟩,⟨61214,64427171⟩,⟨81630,80343399⟩,⟨104199,98859896⟩,⟨128794,119623530⟩,⟨155308,142388956⟩,⟨183653,166984083⟩,⟨213752,193280645⟩,⟨245541,221182482⟩,⟨286464,257355820⟩]⟩,⟨0,[]⟩⟩
private theorem f1o:f1m.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f1n:fZ1 ⟨8,7,3,0,0,0⟩ 6 1350000 1427244:=
 f0K (xs:=[⟨1350000,1392590,85687,561197,10319,3361397358830767873915,0,0,0,0⟩,
  ⟨1392591,1415583,85687,562528,10319,3381073857424930374654,0,0,0,0⟩,
  ⟨1415584,1427243,85687,563203,10319,3391075261459397646334,0,0,0,0⟩]) f1o Kq
private def f1p:avX:=⟨1007500,379185,379185,379185,0,17999999,15476,0x9d9ba243fbf932cae10c5,557840,0,⟨53440620,[⟨1449,54102277⟩,⟨10937,54760051⟩,⟨30212,59913568⟩,⟨56477,73181512⟩,⟨88643,95002346⟩,⟨126055,123978565⟩,⟨168262,158744872⟩,⟨214923,198383399⟩,⟨265770,242305581⟩,⟨320585,290117090⟩,⟨379185,341536286⟩,⟨442382,397510978⟩]⟩,⟨0,[]⟩⟩
private theorem f1s:f1p.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f1q:fZ1 ⟨8,7,3,0,0,0⟩ 6 1427244 1542144:=
 f0K (xs:=[⟨1427244,1459989,119300,871520,15476,0x4260a25f1dce367e0a6,0,0,0,0⟩,
  ⟨1459990,1491147,119300,874225,15476,0x42e2bf6e465c05aa518,0,0,0,0⟩,
  ⟨1491148,1518861,119300,876631,15476,0x4356e84150dfe008729,0,0,0,0⟩,
  ⟨1518862,1542143,119300,878670,15478,0x43b8ca5fe5db144b92e,0,0,0,0⟩]) f1s Kq
private theorem f1r:fZ1 ⟨8,7,3,0,0,0⟩ 6 1542144 1590001:=
 f0K (xs:=[⟨1542144,1560685,119300,880280,15478,0x4406f891b1b7030e61e,0,0,0,0⟩,
  ⟨1560686,1575567,119300,881563,15477,0x4445d6fd3a893a5f239,0,0,0,0⟩,
  ⟨1575568,1586912,119300,882548,15477,0x4475d90a9c4ff2ddcdb,0,0,0,0⟩,
  ⟨1586913,1590000,119300,882817,15477,0x4482f86adb2d1a05aed,0,0,0,0⟩]) f1s Kq
theorem f0e:fZ1 ⟨8,7,3,0,0,0⟩ 6 1350000 1590001:=(f1n.join (f1q.join f1r))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f1t:avX:=⟨650000,243889,243889,243889,0,11621917,10254,0x1b1024686762abeb30f91,359411,0,⟨34468282,[⟨935,34895034⟩,⟨5494,35130120⟩,⟨14754,37019930⟩,⟨27373,42165483⟩,⟨42827,51238665⟩,⟨60802,63971194⟩,⟨81080,79784453⟩,⟨103498,98180495⟩,⟨127927,118806540⟩,⟨154263,141421052⟩,⟨182417,165851922⟩,⟨212314,191973157⟩,⟨243889,219688083⟩,⟨284537,255617842⟩]⟩,⟨0,[]⟩⟩
private theorem f1v:f1t.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f1u:fZ1 ⟨8,7,3,0,0,0⟩ 7 1350000 1423287:=
 f0K (xs:=[⟨1350000,1402078,97673,561218,10254,3326248837922598912209,0,0,0,0⟩,
  ⟨1402079,1423286,97673,562438,10254,3344071021156573802049,0,0,0,0⟩]) f1v Kq
private def f1w:avX:=⟨1007500,381157,381157,381157,0,17999999,15538,0x9feed8fb35832d257266b,559124,0,⟨53501475,[⟨1451,54163893⟩,⟨10989,54827919⟩,⟨30364,60027203⟩,⟨56766,73400720⟩,⟨89099,95372097⟩,⟨126707,124528863⟩,⟨169134,159496764⟩,⟨216038,199356098⟩,⟨267151,243518429⟩,⟨322252,291587091⟩,⟨381157,343279764⟩,⟨444683,399552244⟩]⟩,⟨0,[]⟩⟩
private theorem f1B:f1w.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f1y:fZ1 ⟨8,7,3,0,0,0⟩ 7 1423287 1544923:=
 f0K (xs:=[⟨1423287,1459656,136420,872015,15538,0x43051fd2535a3a59ad2,0,0,0,0⟩,
  ⟨1459657,1492893,136420,874912,15538,0x4391c5eb3c4dad8f213,0,0,0,0⟩,
  ⟨1492894,1521850,136420,877436,15538,0x440ccb20d703c0cbda5,0,0,0,0⟩,
  ⟨1521851,1544922,136420,879447,15538,0x446f214fa36bfc85d16,0,0,0,0⟩]) f1B Kq
private theorem f1A:fZ1 ⟨8,7,3,0,0,0⟩ 7 1544923 1590001:=
 f0K (xs:=[⟨1544923,1563313,136420,881050,15538,0x44bdb80e43b57f8d649,0,0,0,0⟩,
  ⟨1563314,1577299,136420,882269,15538,0x44f99a32ea47083666b,0,0,0,0⟩,
  ⟨1577300,1587613,136420,883168,15538,0x4525d518824e6061f53,0,0,0,0⟩,
  ⟨1587614,1590000,136420,883377,15538,0x45301f86508584659c2,0,0,0,0⟩]) f1B Kq
theorem f0f:fZ1 ⟨8,7,3,0,0,0⟩ 7 1350000 1590001:=(f1u.join (f1y.join f1A))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
private def f1f:avX:=⟨650000,243111,243111,243111,0,10358542,10235,0x1a9301d805026e2907b79,358904,0,⟨32500059,[⟨881,32902668⟩,⟨5426,33150667⟩,⟨14659,35136625⟩,⟨27240,40493995⟩,⟨42648,49823047⟩,⟨60569,62771576⟩,⟨80787,78735806⟩,⟨103138,97224025⟩,⟨127495,117898688⟩,⟨153752,140527917⟩,⟨181822,164949393⟩,⟨211630,191042666⟩,⟨243111,218714845⟩,⟨283629,254550213⟩]⟩,⟨0,[]⟩⟩
private theorem f1h:f1f.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f1g:fZ1 ⟨8,7,3,0,0,0⟩ 5 1350000 1427549:=
 f0K (xs:=[⟨1350000,1391565,73764,560460,10235,3298638751929433775318,0,0,0,0⟩,
  ⟨1391566,1414955,73764,561803,10235,3318140051951605685588,0,0,0,0⟩,
  ⟨1414956,1427548,73764,562526,10235,3328663151455260556149,0,0,0,0⟩]) f1h Kq
private def f1i:avX:=⟨1007500,380107,380107,380107,0,16398263,15513,0x9d840864c25ec2d5649ff,558440,0,⟨51011528,[⟨1383,51643403⟩,⟨10896,52336395⟩,⟨30221,57735692⟩,⟨56555,71477724⟩,⟨88805,93797715⟩,⟨126315,123186335⟩,⟨168633,158280622⟩,⟨215415,198188179⟩,⟨266396,242345741⟩,⟨321354,290370512⟩,⟨380107,341991241⟩,⟨443458,398124249⟩]⟩,⟨0,[]⟩⟩
private theorem f1l:f1i.f0i ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem f1j:fZ1 ⟨8,7,3,0,0,0⟩ 5 1427549 1545961:=
 f0K (xs:=[⟨1427549,1461095,111703,871929,15513,0x42b41ca9c2530ebf55f,0,0,0,0⟩,
  ⟨1461096,1493007,111703,874706,15513,0x433a51fe9b36b2a4bd0,0,0,0,0⟩,
  ⟨1493008,1521586,111703,877193,15513,0x43b2f87402a7dcae49d,0,0,0,0⟩,
  ⟨1521587,1545960,111703,879332,15515,0x441a34afd7fbf424833,0,0,0,0⟩]) f1l Kq
private theorem f1k:fZ1 ⟨8,7,3,0,0,0⟩ 5 1545961 1590001:=
 f0K (xs:=[⟨1545961,1565838,111703,881062,15515,0x446ea31f636e26916a7,0,0,0,0⟩,
  ⟨1565839,1581429,111703,882419,15515,0x44b1018415029bfd210,0,0,0,0⟩,
  ⟨1581430,1590000,111703,883166,15515,0x44d597eb5de1c011303,0,0,0,0⟩]) f1l Kq
theorem f0d:fZ1 ⟨8,7,3,0,0,0⟩ 5 1350000 1590001:=(f1g.join (f1j.join f1k))
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
section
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
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
section
open aaa.bdV
theorem f0p (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : aaP b u₁<I₀.card) (hx : aaI u₁≤a4T b u₁)
    (hp : core b u₁) (hR : aeU k₀ H)
    (hu : u₁=7) (hb₀ : 8≤b) (hb₁ : b≤17) (htop : bgm.bgp H ≤ 1)
    (hφ : aab.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → abn Φ),Tile B₁ ((b-1)) 5 ∧
      aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((f0y b u₁:ℚ)^2) (117765/6) := by
  subst u₁
  have hs : aeZ H J I₀⊆I₀ := filter_subset _ _
  have ht := (ae0 h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := afH (by decide : 0 < 5) (show 5 < (b-1) by omega)
  have hb : b ≤ 28 := by unfold core narrow at hp; omega
  have hN : (b-1) ≤ 54 := by omega
  have hv : 5 ≤ (b-1) := by omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.aj4] at hj
  have high : 90000000000000000 ≤ (aeZ H J I₀).card := by
    have hc := (ae0 h g hn hx).1
    have hi : 1000000*(a4T b 7+18) < (aeZ H J I₀).card := by exact_mod_cast hc
    change 90000000000 ≤ a4T b 7 at hx
    omega
  have hz := hj.f0A g.properties g.afn high hh.prime hR hh.afN he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate : a4K b ((b-1)) ≤ f0y b 7 := by
    interval_cases b <;> decide
  have ad3 : ((a4K b ((b-1)):ℚ)^2/(6:ℚ)^2) ≤ (f0y b 7:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.aeS H (aeZ H J I₀) J (fun _ => 1) ((f0y b 7:ℚ)^2/(6:ℚ)^2)
      (117765/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [afF,aeval_eq_eval];exact hh.afN z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono ad3,
      (f0k (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.afN he).1,
      by have : 0<f0y b 7 := by interval_cases b <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := afa (A₀:=((f0y b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
theorem f0z(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hR:aeU k₀ H)
  (hu:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))(htop:bgm.bgp H≤1)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ (b-1) (u₁-2) ∧
   aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((f0y b u₁:ℚ)^2) (117765/6):=by
 rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
 · exact f0o h g hn hx hp hR rfl hb htop hφ hf
 exact f0p h g hn hx hp hR rfl hb hb' htop hφ hf
end
section
variable{χ:ℕ}
open aaa.bdV
theorem f0s(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:f0w b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:f0u χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius (f0u χ b u₁)*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=f0z hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (f0u χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.bmA hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=f0x hp (by omega) hB bmB.1
 have hC:=f0x hp (by omega) hB bmB.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem f0t(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:f0w b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:f0u χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius (f0u χ b u₁)*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=f0z hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (f0u χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.bmA hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=f0x hp (by omega) hB bmB.1
 have hC:=f0x hp (by omega) hB bmB.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=aa8 μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold aa6
 gcongr
theorem f0q(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:f0w b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:f0u χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Affine.Basics (Affine.aQ9 χ) b u₁ a w l e)
  (hs:Affine.fZ5 χ b u₁ z₀ l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (f0s hh g hn hgate hinc page.floor hp hr bmB htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (f0t hh g hn hgate hinc page.floor hp hr bmB htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end
end
section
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
theorem Trace.f0n{gap p:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hcase:Raw.index H=7∧H.totalDegree=8)
  (ht:bgm.bgp H≤1)(hgap:gap=0)
  (hw:aab.width (toE H)=7)
  (hs:aTw H=H.totalDegree+j)
  (hm:fZ3 ρ fam E H (f0g H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=aTw H∧y.degree=p)
  (hc:ag9.fZ7 (f0g H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 rw[aaa.bdV.avX.fZ7,Bool.and_eq_true] at hc
 obtain⟨htest,hwin⟩:=hc
 let f:=f0g H r 0 gap p
 change ag9.f0i f=true at htest
 rw[aaa.bdV.avX.f0i,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,h7⟩:=htest
 have page:Affine.Basics (Affine.aQ9 f.aQ9) H.totalDegree (Raw.index H) ag9.a ag9.w ag9.l ag9.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:aab.width (toE H)≤Raw.index H:=(aab.ahg _).trans hh.full.index.le
 have charge: ∑t∈range (ag9.w+1),aab.increment ag9.a ag9.w H.totalDegree
   (Raw.index H) (aab.width (toE H)) t*ag9.c7a.cost (f0u f.aQ9 H.totalDegree (Raw.index H)) (aab.width (toE H)) t≤ag9.c:=by
  have ha':∃c d:ℕ,2*c+3*d=aab.width (toE H)∧c+d≤H.totalDegree:=
   ⟨2,1,hw.symm,by rw[hcase.2];decide⟩
  have hplan:=f0l hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<aab.width (toE H):=by rw[hw];decide
  refine fZ4.bound hplan hpos ?_
  rw[hw]
  exact h7
 have hwin':x.basic (f.bdZ j) H.totalDegree (Raw.index H) j ag9.a ag9.w ag9.z ag9.p
   (ag9.tip f) (ag9.edge f) ag9.l ag9.d ag9.c=true:=hwin
 rw[aaa.bdV.avX.tip,aaa.bdV.avX.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,aXv⟩:=adH.aj0.fZ6 hwin' (by omega) τ.anE hl hr
  (aFu _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 have hdue:=τ.dcl (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=adH.aj0.f0j hguard hr hdue
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.f0h hh.toAtom τ.positive
  (adH.bh5 H).1 (by rw[hz]) (adH.bh5 H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=ag9.c7a.cost (f0u f.aQ9 H.totalDegree (Raw.index H)) (aab.width (toE H))) (π:=S.swap ag9.l)
  (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hpay hφ aXv charge
 simp only[f0m,aeV.f0B,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 obtain⟨table⟩:=g.table
 have ht':bgm.bgp (toE H)≤1:=by rw[bgm.bhY];exact ht
 have hmix:f0u f.aQ9 H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  have hlane:f.aQ9=31:=by simp[f,f0g,Info.aQ9,hgap]
  simp[hlane,f0u,hcase.1]
 exact f0q (χ:=f.aQ9) hh.full table hh.aaS hgate hm.ags hh.band (hh.toAtom.short g.seed)
  hpermit ht' hmix (Or.inr ⟨hcase.1,hcase.2.ge,by rw[hcase.2];decide⟩) hφ hff ρ h₀ hroof page (Affine.f0v he hq hn hchain)
  τ.anE hstep (fun z hz i j h₁ h₂=>τ.a5E hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
theorem Trace.f0r(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hb:H.totalDegree=8)(hu:Raw.index H=7)(ht:bgm.bgp H≤1)
  (hw:aab.width (toE H)=7)(hs:aTw H=H.totalDegree+v)
  (hv₁:v≤7)
  (hl:1350000≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<1590001):False:=by
 have hc:fZ1 ⟨8,7,3,0,0,0⟩ v 1350000 1590001:=by
  clear * - hv₁
  interval_cases v
  · exact fZ8
  · exact fZ9
  · exact f0a
  · exact f0b
  · exact f0c
  · exact f0d
  · exact f0e
  · exact f0f
 have hc':fZ1 (f0g H 3 0 0 0) v 1350000 1590001:=by
  unfold f0g
  rw[hb,hu]
  exact hc
 have hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H):=by
  rw[hu,hb]
  decide+kernel
 obtain⟨s,x,h₁,h₂,hc⟩:=hc' _ hl hr
 exact τ.f0n g hh hd hgate ⟨hu,hb⟩ ht rfl hw hs (fZ3.standard hh rfl)
  (Or.inl rfl) (by intro h;exact False.elim ((by decide:¬3≤(0:ℕ)) h)) hc h₁ h₂
end
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH
private def sc0:avX:=⟨910000,341209,80321,160386,160642,5838641,13707,0x610ba2199ef093f9d73a4,0,0,⟨63886499,[⟨1732,64682501⟩,⟨8727,64981989⟩,⟨22937,67419738⟩,⟨42300,74222603⟩,⟨66013,86662726⟩,⟨93594,104749607⟩,⟨124710,127812716⟩,⟨159110,155108190⟩,⟨196595,186044951⟩,⟨237006,220197857⟩,⟨280207,257259358⟩,⟨326082,297003267⟩,⟨398077,360500677⟩]⟩,⟨0,[]⟩⟩
private def sc1:avX:=⟨650000,256257,59227,118452,118454,4049500,6825,0x1c85bd82c6897d82f4b85,0,0,⟨45534020,[⟨1234,46101414⟩,⟨6397,46330454⟩,⟨16885,48190852⟩,⟨31176,53359766⟩,⟨48678,62749518⟩,⟨69036,76310487⟩,⟨92002,93511902⟩,⟨117391,113798459⟩,⟨145059,136741870⟩,⟨174885,162071174⟩,⟨206771,190425009⟩,⟨240630,220540746⟩,⟨298966,272437755⟩]⟩,⟨0,[]⟩⟩
private def sc2:avX:=⟨910000,340197,80236,159367,160472,5853426,13682,0x605d47283b0d2d575e20a,0,0,⟨63920577,[⟨1733,64716998⟩,⟨8702,65014086⟩,⟨22859,67432851⟩,⟨42150,74186299⟩,⟨65775,86546000⟩,⟨93253,104530224⟩,⟨124253,127477228⟩,⟨158525,154647253⟩,⟨195871,185450824⟩,⟨236131,219461818⟩,⟨279171,256374014⟩,⟨324876,295961771⟩,⟨396896,359467880⟩]⟩,⟨0,[]⟩⟩
private def sc3:avX:=⟨650000,255281,59001,118000,118002,4049500,6825,0x1c396ada1549d7bd4c8c0,0,0,⟨45489911,[⟨1233,46056754⟩,⟨6376,46284248⟩,⟨16824,48132492⟩,⟨31060,53269323⟩,⟨48496,62606738⟩,⟨68775,76098088⟩,⟨91653,93219203⟩,⟨116945,113416974⟩,⟨144507,136263820⟩,⟨174219,161466296⟩,⟨205982,189710650⟩,⟨239712,219711569⟩,⟨297827,271411879⟩]⟩,⟨0,[]⟩⟩
private def sc4:avX:=⟨910000,339875,79810,158764,159620,5708149,13640,0x5f83628b30b7333c7c882,0,0,⟨63104658,[⟨1711,63890948⟩,⟨8648,64189189⟩,⟨22742,66616541⟩,⟨41945,73386276⟩,⟨65464,85757284⟩,⟨92819,103729363⟩,⟨123679,126631253⟩,⟨157796,153724704⟩,⟨194973,184424657⟩,⟨235052,218310415⟩,⟨277898,255077867⟩,⟨323396,294503482⟩,⟨396520,358993020⟩]⟩,⟨0,[]⟩⟩
private def sc5:avX:=⟨650000,253331,58551,117100,117102,4049500,6825,0x1ba2dd64c367fced2b744,0,0,⟨45401655,[⟨1231,45967393⟩,⟨6335,46191898⟩,⟨16703,48016087⟩,⟨30830,53089553⟩,⟨48132,62321530⟩,⟨68256,75675833⟩,⟨90959,92637310⟩,⟨116058,112658441⟩,⟨143408,135312232⟩,⟨172893,160294144⟩,⟨204413,188289967⟩,⟨237885,218061249⟩,⟨295552,269362823⟩]⟩,⟨0,[]⟩⟩
private def sc6:avX:=⟨910000,339371,80391,159053,160782,5669153,13672,0x5f92b4db6c5d4508f0be1,0,0,⟨62864866,[⟨1704,63648178⟩,⟨8673,63950328⟩,⟨22831,66408242⟩,⟨42123,73256949⟩,⟨65750,85752159⟩,⟨93230,103874987⟩,⟨124232,126940821⟩,⟨158506,154205255⟩,⟨195854,185082181⟩,⟨236117,219151156⟩,⟨279160,256109271⟩,⟨324867,295733126⟩,⟨395932,358408994⟩]⟩,⟨0,[]⟩⟩
private def sc7:avX:=⟨650000,243459,56269,112536,112538,4225000,6825,0x18ecbcdc6d5a8de422279,0,0,⟨45919520,[⟨1245,46491646⟩,⟨6149,46696347⟩,⟨16110,48364734⟩,⟨29684,53034748⟩,⟨46307,61613876⟩,⟨65643,74148045⟩,⟨87455,90189395⟩,⟨111570,109224013⟩,⟨137848,130834000⟩,⟨166177,154715857⟩,⟨196462,181366976⟩,⟨228622,209968816⟩,⟨284035,259262269⟩]⟩,⟨0,[]⟩⟩
private def sc8:avX:=⟨910000,338943,80450,158079,160900,5702157,13667,0x5f5ef094f2eca22d4ccd7,0,0,⟨63028592,[⟨1708,63813935⟩,⟨8659,64113676⟩,⟨22778,66552396⟩,⟨42018,73352434⟩,⟨65581,85771189⟩,⟨92987,103801885⟩,⟨123906,126769061⟩,⟨158087,153930375⟩,⟨195335,184702137⟩,⟨235489,218661506⟩,⟨278415,255505576⟩,⟨324000,295012902⟩,⟨395433,357998845⟩]⟩,⟨0,[]⟩⟩
private def sc9:avX:=⟨650000,252681,58400,116798,116800,4225000,6825,0x1b97f2c3a907ba6973524,0,0,⟨46348538,[⟨1256,46926030⟩,⟨6346,47144577⟩,⟨16686,48923439⟩,⟨30776,53886075⟩,⟨48031,62955834⟩,⟨68101,76135205⟩,⟨90743,92932829⟩,⟨115775,112807267⟩,⟨143052,135328715⟩,⟨172458,160188188⟩,⟨203893,188100232⟩,⟨237276,217790639⟩,⟨294794,268957646⟩]⟩,⟨0,[]⟩⟩
private def f19:avX:=⟨910000,338699,79661,159201,159322,5770419,13590,0x5ee87d8c4340274142502,0,0,⟨63394837,[⟨1718,64184726⟩,⟨8658,64481753⟩,⟨22757,66900050⟩,⟨41969,73649105⟩,⟨65497,85991208⟩,⟨92864,103936851⟩,⟨123737,126819103⟩,⟨157868,153900510⟩,⟨195061,184595789⟩,⟨235157,218482098⟩,⟨278021,255254194⟩,⟨323538,294687711⟩,⟨395148,357851457⟩]⟩,⟨0,[]⟩⟩
private def f2a:avX:=⟨910000,340311,80335,154509,160670,6183620,13684,0x60ca7b55059e7024a3d03,0,0,⟨65710947,[⟨1781,66529592⟩,⟨8647,66809806⟩,⟨22595,69097373⟩,⟨41601,75516662⟩,⟨64877,87356505⟩,⟨91950,104725447⟩,⟨122492,127030001⟩,⟨156257,153555789⟩,⟨193052,183716561⟩,⟨232717,217078734⟩,⟨275122,253331786⟩,⟨320151,292243048⟩,⟨397029,359941815⟩]⟩,⟨0,[]⟩⟩
private def f2b:avX:=⟨650000,248187,57362,114722,114724,4225000,6825,0x1a455b045795dfef67365,0,0,⟨46139972,[⟨1251,46714855⟩,⟨6250,46926611⟩,⟨16406,48651488⟩,⟨30244,53470768⟩,⟨47192,62301429⟩,⟨66904,75165998⟩,⟨89142,91595473⟩,⟨113727,111060708⟩,⟨140518,133138852⟩,⟨169399,157521954⟩,⟨200274,184820990⟩,⟨233060,213980023⟩,⟨289551,264232953⟩]⟩,⟨0,[]⟩⟩
private def f2c:avX:=⟨910000,340735,79755,158385,159510,5845004,13623,0x603b8b9478bcaf4427cf2,0,0,⟨63899409,[⟨1732,64695570⟩,⟨8658,64989033⟩,⟨22729,67379706⟩,⟨41902,74059299⟩,⟨65383,86297321⟩,⟨92694,104124669⟩,⟨123504,126890134⟩,⟨157567,153861969⟩,⟨194685,184452310⟩,⟨234699,218235986⟩,⟨277477,254908223⟩,⟨322902,294241346⟩,⟨397524,360049767⟩]⟩,⟨0,[]⟩⟩
private def f2d:avX:=⟨650000,251707,58175,116348,116350,4225000,6825,0x1b4da240ee186e39623d5,0,0,⟨46303415,[⟨1255,46880342⟩,⟨6325,47097394⟩,⟨16625,48864441⟩,⟨30661,53796116⟩,⟨47849,62813730⟩,⟨67842,75925227⟩,⟨90396,92642747⟩,⟨115331,112428416⟩,⟨142503,134854083⟩,⟨171795,159610153⟩,⟨203109,187389827⟩,⟨236362,216964525⟩,⟨293658,267933942⟩]⟩,⟨0,[]⟩⟩
private theorem f1I:anK ⟨8,7,3,2,0,0⟩ 0 1350000 1498893:=
 bd4 (xs:=[⟨sc0,⟨1350000,1406230,84553,780753,13707,0x2860a593912ac9d81b6,0,0,0,0⟩⟩,
  ⟨sc0,⟨1406231,1439563,84553,783316,13707,0x28b450e5af3ec265bcc,0,0,0,0⟩⟩,
  ⟨sc0,⟨1439564,1458160,84553,784746,13707,0x28e3256d155b4dfbafa,0,0,0,0⟩⟩,
  ⟨sc1,⟨1458161,1498892,72392,563302,9852,3454864976584463711809,0,0,0,0⟩⟩]) Kq
private theorem f1J:anK ⟨8,7,3,2,0,0⟩ 0 1498893 1590001:=
 bd4 (xs:=[⟨sc1,⟨1498893,1526432,72392,563677,9722,3478250048946865402413,0,0,0,0⟩⟩,
  ⟨sc1,⟨1526433,1558574,72392,565448,9724,3504878092182057354715,0,0,0,0⟩⟩,
  ⟨sc1,⟨1558575,1590000,72392,567164,9724,3531041162910811920750,0,0,0,0⟩⟩]) Kq
theorem f1H:anK ⟨8,7,3,2,0,0⟩ 0 1350000 1590001:=(f1I.join f1J)
private theorem f1L:anK ⟨8,7,3,2,0,0⟩ 1 1350000 1494682:=
 bd4 (xs:=[⟨sc2,⟨1350000,1404846,85686,780443,13682,0x282a9fdac7739ad53e8,0,0,0,0⟩⟩,
  ⟨sc2,⟨1404847,1437027,85686,782913,13682,0x287adc56fbf5ce86c4d,0,0,0,0⟩⟩,
  ⟨sc2,⟨1437028,1454721,85686,784271,13682,0x28a71bbf7b7691e6fef,0,0,0,0⟩⟩,
  ⟨sc3,⟨1454722,1494681,72116,562758,9816,3426973756005302999704,0,0,0,0⟩⟩]) Kq
private theorem f1M:anK ⟨8,7,3,2,0,0⟩ 1 1494682 1590001:=
 bd4 (xs:=[⟨sc3,⟨1494682,1521690,72116,563216,9699,3449685400305900682243,0,0,0,0⟩⟩,
  ⟨sc3,⟨1521691,1550365,72116,564400,9657,3473241813236969108618,0,0,0,0⟩⟩,
  ⟨sc3,⟨1550366,1582569,72116,565313,9566,3499454549490729545490,0,0,0,0⟩⟩,
  ⟨sc3,⟨1582570,1590000,72116,565713,9566,3505522091854568582690,0,0,0,0⟩⟩]) Kq
theorem f1K:anK ⟨8,7,3,2,0,0⟩ 1 1350000 1590001:=(f1L.join f1M)
private theorem f1O:anK ⟨8,7,3,2,0,0⟩ 2 1350000 1492474:=
 bd4 (xs:=[⟨sc4,⟨1350000,1403316,86964,779984,13640,0x28022e528429247bc56,0,0,0,0⟩⟩,
  ⟨sc4,⟨1403317,1434604,86964,782378,13640,0x284fb0f8cc6af0641d5,0,0,0,0⟩⟩,
  ⟨sc4,⟨1434605,1451803,86964,783694,13640,0x287a6cc1cafd050972c,0,0,0,0⟩⟩,
  ⟨sc5,⟨1451804,1492473,71566,562058,9749,3376370612463732966672,0,0,0,0⟩⟩]) Kq
private theorem f1P:anK ⟨8,7,3,2,0,0⟩ 2 1492474 1590001:=
 bd4 (xs:=[⟨sc5,⟨1492474,1514192,71566,561880,9593,3394541725426019239418,0,0,0,0⟩⟩,
  ⟨sc5,⟨1514193,1540776,71566,563275,9589,3415812494067702037644,0,0,0,0⟩⟩,
  ⟨sc5,⟨1540777,1569123,71566,563957,9496,3438463238383069662924,0,0,0,0⟩⟩,
  ⟨sc5,⟨1569124,1590000,71566,565070,9496,3455106746162952750918,0,0,0,0⟩⟩]) Kq
theorem f1N:anK ⟨8,7,3,2,0,0⟩ 2 1350000 1590001:=(f1O.join f1P)
private theorem f1R:anK ⟨8,7,3,2,0,0⟩ 3 1350000 1487982:=
 bd4 (xs:=[⟨sc6,⟨1350000,1401944,89850,780139,13672,0x2806e5ed310a8b028f5,0,0,0,0⟩⟩,
  ⟨sc6,⟨1401945,1432102,89850,782452,13672,0x2851cfbcbde7a78bd92,0,0,0,0⟩⟩,
  ⟨sc6,⟨1432103,1448387,89850,783701,13672,0x287a60df5c2aa5f2c0e,0,0,0,0⟩⟩,
  ⟨sc7,⟨1448388,1487981,68777,558963,9418,3129629417081429920963,0,0,0,0⟩⟩]) Kq
private theorem f1S:anK ⟨8,7,3,2,0,0⟩ 3 1487982 1587788:=
 bd4 (xs:=[⟨sc7,⟨1487982,1510753,68777,559179,9305,3146620135599177096244,0,0,0,0⟩⟩,
  ⟨sc7,⟨1510754,1535791,68777,560486,9305,3164681179680403871068,0,0,0,0⟩⟩,
  ⟨sc7,⟨1535792,1560954,68777,561547,9277,3182877027741373027919,0,0,0,0⟩⟩,
  ⟨sc7,⟨1560955,1587787,68777,562155,9191,3202085099453647570889,0,0,0,0⟩⟩]) Kq
private theorem f1T:anK ⟨8,7,3,2,0,0⟩ 3 1587788 1590001:=
 bd4 (xs:=[⟨sc7,⟨1587788,1590000,68777,562271,9191,3203699961531817697146,0,0,0,0⟩⟩]) Kq
theorem f1Q:anK ⟨8,7,3,2,0,0⟩ 3 1350000 1590001:=(f1R.join (f1S.join f1T))
private theorem f1V:anK ⟨8,7,3,2,0,0⟩ 4 1350000 1482597:=
 bd4 (xs:=[⟨sc8,⟨1350000,1400947,94172,780022,13667,0x27f2082a6ab70305acd,0,0,0,0⟩⟩,
  ⟨sc8,⟨1400948,1429891,94172,782241,13667,0x2839c45e15cf979c601,0,0,0,0⟩⟩,
  ⟨sc8,⟨1429892,1445516,94172,783439,13667,0x286099ca6e4d5327d88,0,0,0,0⟩⟩,
  ⟨sc9,⟨1445517,1482596,71382,561209,9713,3352811617569045929134,0,0,0,0⟩⟩]) Kq
private theorem f1W:anK ⟨8,7,3,2,0,0⟩ 4 1482597 1590001:=
 bd4 (xs:=[⟨sc9,⟨1482597,1519933,71382,563261,9715,3382839639146195262829,0,0,0,0⟩⟩,
  ⟨sc9,⟨1519934,1539118,71382,562154,9473,3398704212820832709936,0,0,0,0⟩⟩,
  ⟨sc9,⟨1539119,1564059,71382,563362,9460,3418382032237824402094,0,0,0,0⟩⟩,
  ⟨sc9,⟨1564060,1590000,71382,564908,9460,3441505376829260397339,0,0,0,0⟩⟩]) Kq
theorem f1U:anK ⟨8,7,3,2,0,0⟩ 4 1350000 1590001:=(f1V.join f1W)
private theorem f1Y:anK ⟨8,7,3,2,0,0⟩ 5 1350000 1498355:=
 bd4 (xs:=[⟨f19,⟨1350000,1400741,101212,779381,13590,0x27c26f610889ef19b4a,0,0,0,0⟩⟩,
  ⟨f19,⟨1400742,1429061,101212,781540,13590,0x2807f65a812b97fcc46,0,0,0,0⟩⟩,
  ⟨sc9,⟨1429062,1462762,71382,560069,9706,3337266592225366673892,0,0,0,0⟩⟩,
  ⟨sc9,⟨1462763,1498354,71382,562007,9706,3365821859903593166542,0,0,0,0⟩⟩]) Kq
private theorem f1Z:anK ⟨8,7,3,2,0,0⟩ 5 1498355 1590001:=
 bd4 (xs:=[⟨sc9,⟨1498355,1520628,71382,562200,9590,3384111505997030262489,0,0,0,0⟩⟩,
  ⟨sc9,⟨1520629,1543061,71382,562961,9540,3402064260113484699046,0,0,0,0⟩⟩,
  ⟨sc9,⟨1543062,1569302,71382,564175,9519,3422921977457387050477,0,0,0,0⟩⟩,
  ⟨sc9,⟨1569303,1590000,71382,565282,9519,3439423476291375112892,0,0,0,0⟩⟩]) Kq
theorem f1X:anK ⟨8,7,3,2,0,0⟩ 5 1350000 1590001:=(f1Y.join f1Z)
private theorem f11:anK ⟨8,7,3,2,0,0⟩ 6 1350000 1508265:=
 bd4 (xs:=[⟨f2a,⟨1350000,1403969,113379,780392,13684,0x28217226cce654e2635,0,0,0,0⟩⟩,
  ⟨f2a,⟨1403970,1431652,113379,782517,13684,0x28666f5eb306de2b0c2,0,0,0,0⟩⟩,
  ⟨f2b,⟨1431653,1470662,80040,559231,9557,3232084627559982876594,0,0,0,0⟩⟩,
  ⟨f2b,⟨1470663,1508264,80040,561247,9557,3260848786433608943142,0,0,0,0⟩⟩]) Kq
private theorem f13:anK ⟨8,7,3,2,0,0⟩ 6 1508265 1590001:=
 bd4 (xs:=[⟨f2b,⟨1508265,1527438,80040,560774,9387,3275982384708220525776,0,0,0,0⟩⟩,
  ⟨f2b,⟨1527439,1550205,80040,561946,9384,3293192683307656758364,0,0,0,0⟩⟩,
  ⟨f2b,⟨1550206,1575663,80040,562904,9342,3312423991436913919435,0,0,0,0⟩⟩,
  ⟨f2b,⟨1575664,1590000,80040,563657,9342,3323288496378941207176,0,0,0,0⟩⟩]) Kq
theorem f10:anK ⟨8,7,3,2,0,0⟩ 6 1350000 1590001:=(f11.join f13)
private theorem f15:anK ⟨8,7,3,2,0,0⟩ 7 1350000 1514495:=
 bd4 (xs:=[⟨f2c,⟨1350000,1414861,135420,780728,13623,0x283c1bad1c4f0030ed5,0,0,0,0⟩⟩,
  ⟨f2c,⟨1414862,1439305,135420,782596,13623,0x2878d10f1ead90fa5b2,0,0,0,0⟩⟩,
  ⟨f2d,⟨1439306,1477603,84951,560518,9664,3324514436767518174741,0,0,0,0⟩⟩,
  ⟨f2d,⟨1477604,1514494,84951,562518,9664,3353833201466326398741,0,0,0,0⟩⟩]) Kq
private theorem f16:anK ⟨8,7,3,2,0,0⟩ 7 1514495 1590001:=
 bd4 (xs:=[⟨f2d,⟨1514495,1536039,84951,562310,9509,3371296766947768920296,0,0,0,0⟩⟩,
  ⟨f2d,⟨1536040,1558200,84951,562880,9441,3388733272048779211799,0,0,0,0⟩⟩,
  ⟨f2d,⟨1558201,1585374,84951,564127,9420,3409982732219975703176,0,0,0,0⟩⟩,
  ⟨f2d,⟨1585375,1590000,84951,564373,9420,3413646217611590672741,0,0,0,0⟩⟩]) Kq
theorem f14:anK ⟨8,7,3,2,0,0⟩ 7 1350000 1590001:=(f15.join f16)
end aaa.bdV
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
open bgm adH
open aaa.adI.Triple
open aaa.bdV
open aaa.adI.Triple.fZ2
variable{f:Info}{x:adH.aj0}{ag9:aaa.bdV.avX}
theorem Trace.f17(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hd:560<D.natDegree)
  (hb:H.totalDegree=8)(hu:Raw.index H=7)(ht:bgm.bgp H=2)
  (hp:adH.aeA H=3)(hs:aTw H=H.totalDegree+v)
  (hv₁:v≤7)
  (hl:1350000≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<1590001):False:=by
 have hc:f1G 8 7 3 2 v 1350000 1590001:=by
  clear * - hv₁
  interval_cases v
  · exact .fixed f1H
  · exact .fixed f1K
  · exact .fixed f1N
  · exact .fixed f1Q
  · exact .fixed f1U
  · exact .fixed f1X
  · exact .fixed f10
  · exact .fixed f14
 have hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H):=by
  rw[hu,hb]
  decide+kernel
 refine τ.f18 g hh hd hgate hu.le ht hs hl hr ?_
 rw[hb,hu,hp]
 exact hc
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
section
open Finset aab adH
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z Q:ℕ}{xs:List Node}
/-- The sample bound needs the actual width of the selected form only. -/
structure hP9(b u Q a w l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∀q,start u≤q→ q≤Q→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)
theorem hQf(h:aa1 b u a w l e i x xs=true)
  (hQ:Q≤u)(hs:∀q,start u≤q→ q≤Q→fRG (count a w b u q) w u q 0 i x xs≤c):
  hP9 b u Q a w l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>aat ha.positive (hk.trans hQ) ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[fRH _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[a5h ha.aaS ha.residual,total,adI.loop_eq]
 exact hv
theorem hWJ(hp:aa1 b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hQ:Q≤u)(hc:∀q,start u≤q→ q≤Q→hWL a w b u q i x c xs=true):
  hP9 b u Q a w l e c:=by
 have hp':=hp
 simp only[aa1,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine hQf hp hQ ?_
 intro q hq hk
 refine hWK ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
open adH
/-- Vary the interpolation card while retaining one height and one width cap. -/
def hQa(M b u Q i j g₀ g₁:ℕ):=
  ∀h L g,M≤890→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
   ∃a w l d c,hP9 b u Q a w l d c∧bka b u a w w w u u l d c g L h
theorem hQa.of_card{M b u Q a w l d c i j g₀ g₁:ℕ}
  (p:hP9 b u Q a w l d c)
  (h:hQb M b u a w w w u u l d c i j g₀ g₁):
  hQa M b u Q i j g₀ g₁:=
 fun h₀ L g hM hh hd hi hj hg hk=>⟨a,w,l,d,c,p,h h₀ L g hM hh hd hi hj hg hk⟩
theorem hQa.join{M b u Q i j k g₀ g₁:ℕ}
  (h₀:hQa M b u Q i j g₀ g₁)(h₁:hQa M b u Q j k g₀ g₁):
  hQa M b u Q i k g₀ g₁:=by
 intro h L g hM hh hd hi hk hg ht
 by_cases hj:L<j
 · exact h₀ h L g hM hh hd hi hj hg ht
 exact h₁ h L g hM hh hd (by omega) hk hg ht
theorem hQa.stack{M b u Q i j g₀ g₁ g₂:ℕ}
  (h₀:hQa M b u Q i j g₀ g₁)(h₁:hQa M b u Q i j (g₁+1) g₂):
  hQa M b u Q i j g₀ g₂:=by
 intro h L g hM hh hd hi hj hg ht
 by_cases hk:g≤g₁
 · exact h₀ h L g hM hh hd hi hj hg hk
 exact h₁ h L g hM hh hd hi hj (by omega) ht
private def hVN:List Node:=hWO 1 0 7 16 64 1 4095936 0x17f29917be992ee2b25abd62b318c4072002d0832570f62af08c952158aa723251e962a462c93cf18a7b5b24c7b629928c9269d8a4d4b246c2628d54c90f298a1cdb24208647e60c4f6918809c003d3b6474dec4e7d191b9831369d6467c2c4ccd591840b12fbc645a26c4b0d1914cab1289d644c14c493e191138b12147643ec8c8760190d88b119b7642eaec45791909c9311208641bdcc4000190000310000640000c400019000031000064ac90c557298aaa6b1 (hWO 1 707 7 17 64 3235 5005581 0x705ccb6e934a4a95324a71b2b9587db874fd2362982358989414e591fee4915ae490b1e4241d1922a0986bd3cb69ff4a4768b2473832459d31456cb16b4acc696e4baeaefdabfe7c000000ad60feaa937d65a0cb63bb4a430fb242cd324135b140f43164424c62514b1f46981de79782dbe58060e47f28e47de6641f2d191dd7189bf5fe988ffd3b17b13abbb15a7acc586acb1bf7981bde1873c9e47224e48d76fe8992fd510dcb4eebca349e32341db2819afe7d53fd175d18173b18 (hWO 1 774 8 18 64 7861 8091335 0x299bac952c11914ac86453765954a4d64a5b8f2695ddc9a60572a93aec951f9591479a6451d359146fd64a4037268ebcc9a426b2a8be9c950f859143806450c699142b364a298f2a856fc978eee5de2aa9727204c49c61313c8e530eebe4b131c4604c69184f63d913d046400090018e9d7e62a39f4e9334a3a37928a054332741cc987b57d61ac9f44af91812bb861377c644db25900015004d83d91323c6313510644d3619610a1f97fd67d2588cc495ef313944d2ce4954b5ef69f57a6c7d00000012daa644a6c18c4b0019 (hWO 101 85998 7 17 64 14560 13577551 0xb716e5078f80079000078f80078f80b8d2e6b71565b71565b7146506e301041b80041380040b00aff5e5afd4e5b165e6af8f6503be8003b58003ac0003a280b0d2e6aef965aed065aea765034800033d8004e401032700ae23e5adf4e5af7666ad936502bb8002ae0002a180029380acf665acbee5ae3466ac496502120002028001f30001e280ad3966ab4765ab0165aab8e502f181013200011e00010a80a9d065a97ce5aad1e6a8cce5004880003080001900000000a955e6a744e5 (hWO 101 89871 7 17 41 24268 22001426 0xb14b66af8e65000300000300000300000300b14ae6af8d65af8d65af8ce501bf81000280000280000280af8c65af8c65b148e6af8be5000200000180000200000180b147e6af8ae5af8ae5af89e500018000010001be01000080af89e5af88e5b145e6af88e5000000000000000000000000af87e5af8765 ([])))))
private theorem hQh:hP9 8 7 7 69478 26002 451542 870 270045961774332940429:=by
 have hp:aa1 8 7 69478 26002 451542 870 0 4095500 hVN=true:=by decide+kernel
 refine hWJ hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem hQx:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 7 5 0x1130e17c01058a5cd49787114996f01786bcae68947a44c28384a2c4080b935d921f9d22f874e1c04f695806666e56f61caa90f240e0269448030676f55ebd93474b908092b9f2) Kq
private theorem hQN:hQa 890 8 7 7 1048568 1350000 0 0:=
 (hQa.of_card hQh hQx)
private theorem hQy:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 6 5 0x870b37b7a1a5f20e36847094996f0328b78f507dcd4c59287094487c0307f75e4426516fc3ac7013ca5102fdb726443e00ee7a806f933a1f034096f51f3c671bb1748092b9f2) Kq
private theorem hQO:hQa 890 8 7 7 1048568 1350000 1 1:=
 (hQa.of_card hQh hQy)
private theorem hQA:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 6 0xcdddebd18f42f5f5be1c25265bf1e17ac000673e72a2870949070c69de0321f0bb944551c050882b5fd74ea47eec2c87007013a3dedaadc5a136a0fefd851be4c4eaf4a56eb5b7f80f808348012a04f) Kq
private theorem hQQ:hQa 890 8 7 7 1048568 1350000 2 2:=
 (hQa.of_card hQh hQA)
private theorem hQG:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 7 6 0x2668a2f85204fec007380e12932de037db7a1fa7120f9d1347094788e01a2ebbe3fb481c51676380a0b9c80d3f5d26872a12cf5691be4e55c807362e2cfa19b5d02e10df26275603c0d6ea9b5c535e2c6c8012a04f) Kq
private theorem hQU:hQa 890 8 7 7 1048568 1350000 3 3:=
 (hQa.of_card hQh hQG)
private theorem hQH:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 14 6 6 0x397462f7aafc7afa47648e12932de038c37a27d6f4374bd687014788e01dd9bbdeaf31a217212380a0b9c80ecbdd248355559395e1be4e55c807a96e2cdab14b730690df262756040396ea71501401c51c7f92a04f) Kq
private theorem hQY:hQa 890 8 7 7 1048568 1350000 4 4:=
 (hQa.of_card hQh hQH)
private theorem hQI:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 14 7 6 0xaaf4adf1185b8a6bbf321c05265bc03dad7ad7b6b4ba827ec70149516010995e1e1063788c9d41c050d9d80408b75d6938c08124a06f93ca51011485c92f89a14a85451be4ce87c0467f6f40e22fd8f68347e12b9f2) Kq
private theorem hQ3:hQa 890 8 7 7 1048568 1350000 5 5:=
 (hQa.of_card hQh hQI)
private theorem hQJ:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 14 7 5 0x2f44497c616455a32bda47014996f01171dea60f70238ecea1be523394048a17824cf130f5aa746f942a5b0143a5d2f444ed21c84e1be4e89c005549705e92347b496bc7a92ed37) Kq
private theorem hQ4:hQa 890 8 7 7 1048568 1350000 6 6:=
 (hQa.of_card hQh hQJ)
private theorem hQK:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1048568 1350000 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 14 6 2 0x33b002f715a6c36be3010df2932de064b777a7aedfab3bef4729420d5) Kq
private theorem hQ5:hQa 890 8 7 7 1048568 1350000 7 7:=
 (hQa.of_card hQh hQK)
private theorem hQw:hQa 890 8 7 7 1048568 1350000 0 7:=
 (((hQN.stack hQO).stack (hQQ.stack hQU)).stack ((hQY.stack hQ3).stack (hQ4.stack hQ5)))
private def hVP:List Node:=hWO 1 0 7 16 64 1 4095936 0x17f29917be992ee2b25abd62b318c4072002d0832570f62af08c952158aa723251e962a462c93cf18a7b5b24c7b629928c9269d8a4d4b246c2628d54c90f298a1cdb24208647e60c4f6918809c003d3b6474dec4e7d191b9831369d6467c2c4ccd591840b12fbc645a26c4b0d1914cab1289d644c14c493e191138b12147643ec8c8760190d88b119b7642eaec45791909c9311208641bdcc4000190000310000640000c400019000031000064ac90c557298aaa6b1 (hWO 1 707 7 17 64 3235 5005581 0x705ccb6e934a4a95324a71b2b9587db874fd2362982358989414e591fee4915ae490b1e4241d1922a0986bd3cb69ff4a4768b2473832459d31456cb16b4acc696e4baeaefdabfe7c000000ad60feaa937d65a0cb63bb4a430fb242cd324135b140f43164424c62514b1f46981de79782dbe58060e47f28e47de6641f2d191dd7189bf5fe988ffd3b17b13abbb15a7acc586acb1bf7981bde1873c9e47224e48d76fe8992fd510dcb4eebca349e32341db2819afe7d53fd175d18173b18 (hWO 1 774 8 18 64 7861 8091335 0x299bac952c11914ac86453765954a4d64a5b8f2695ddc9a60572a93aec951f9591479a6451d359146fd64a4037268ebcc9a426b2a8be9c950f859143806450c699142b364a298f2a856fc978eee5de2aa9727204c49c61313c8e530eebe4b131c4604c69184f63d913d046400090018e9d7e62a39f4e9334a3a37928a054332741cc987b57d61ac9f44af91812bb861377c644db25900015004d83d91323c6313510644d3619610a1f97fd67d2588cc495ef313944d2ce4954b5ef69f57a6c7d00000012daa644a6c18c4b0019 (hWO 101 85998 7 17 64 14560 13577551 0xb716e5078f80079000078f80078f80b8d2e6b71565b71565b7146506e301041b80041380040b00aff5e5afd4e5b165e6af8f6503be8003b58003ac0003a280b0d2e6aef965aed065aea765034800033d8004e401032700ae23e5adf4e5af7666ad936502bb8002ae0002a180029380acf665acbee5ae3466ac496502120002028001f30001e280ad3966ab4765ab0165aab8e502f181013200011e00010a80a9d065a97ce5aad1e6a8cce5004880003080001900000000a955e6a744e5 (hWO 101 89871 7 17 41 24268 22001426 0xb14b66af8e65000300000300000300000300b14ae6af8d65af8d65af8ce501bf81000280000280000280af8c65af8c65b148e6af8be5000200000180000200000180b147e6af8ae5af8ae5af89e500018000010001be01000080af89e5af88e5b145e6af88e5000000000000000000000000af87e5af8765 ([])))))
private theorem hQl:hP9 8 7 7 69478 26002 451542 870 270045961774332940429:=by
 have hp:aa1 8 7 69478 26002 451542 870 0 4095500 hVP=true:=by decide+kernel
 refine hWJ hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def hVQ:List Node:=hWO 143 0 11 21 57 1 6619149 0x8a9d246d896b0c628854bc588722944d8534144382d22c3781a34c2d80573c227eedec167d9dec0b7c4b9c007adb83f47968bbe877f303dc769513d174fd43c4737c8bb871dc73ab7037739e6ea7db926cdc93846b256b77694c1b696784f35c6599cb4e638a033f6188b3315f600b225d28a3135ae05b04586bf2f455e292e4534172d4505552c24d7c6ab24a531aa04706b28e437d927b3fcc2a683bdb6a5437acfa3f33697a2b2ec9e2142a1109fd253931e52053b1cc1b7571b216a24195120fa1770dce815709f449340143c90c000000e1000000ad0d8ad86b07a3c000 ([])
private theorem hQn:hP9 8 7 7 106372 42402 747049 1673 1783784533241700770974:=by
 have hp:aa1 8 7 106372 42402 747049 1673 0 6618714 hVQ=true:=by decide+kernel
 refine hWJ hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def hVR:List Node:=hWO 234 0 11 21 57 1 9945911 0xe1d9a735e0009f24de278f13dc32b701da7566f1d7d356ded3bcdecdd18876bacf6cbea8cd4e2696cb10f683c8eb9671c68bc65dc427c649c1da6636bf87ce23bcde160dba7f85fab7e3b5e5b5253dcfb29415bbafa895a4accd4d8ea9e5e578a6f0cd62a3b76d4aa06d25329d0f9d1a999c1d0295dc34e89233a4d08e0594b489ffb49b856dac7e80e004637beeac4676adac2871453c0b6b3e7bea651cb3cb5e6f5ba957647b8650010362484eb33d404e1b16381c1aed2fd112c127a942931fd39a6318697a2e11a999f402ded9b50000016d00000118162408ae0c824000 ([])
private theorem hQo:hP9 8 7 7 165714 69099 1059164 2628 0x28111f015c5f2abebf9:=by
 have hp:aa1 8 7 165714 69099 1059164 2628 0 9945476 hVR=true:=by decide+kernel
 refine hWJ hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def hVV:List Node:=hWO 225 0 11 21 57 1 8601672 0xd8ba96ead6e1a6d9d54046cad34b76b8d18e3ea8cfb53e97cddc3686cbe75674c8d8f663c58bde51c38f6e40c159462dbf202e1abd1a7609babefdf5b87abde2b631fdcfb3c8fdbbb15a65a7aee5a593ac69dd7fa9b04d69a7240555a458053fa18115299e831d129b91b4fc9875bce595477cce91d024b58e5b949d8ab2148486d05c6a82b2c44f7e8684357a13641a753c0bfd70140bdf6ac34bc264fd0ba35ebf3b8258474362512d6b3e49dd9b1b42273af63a1362ce31d7d2a429a03a78219efa4a19f1aa1712e149df042fc9a30000015e0000010c154530a60c09a800 ([])
private theorem hQr:hP9 8 7 7 149656 66305 850847 2325 9254186137172198926733:=by
 have hp:aa1 8 7 149656 66305 850847 2325 0 8601237 hVV=true:=by decide+kernel
 refine hWJ hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hWz:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hRU:hWz 1590001 1656786 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xaaee60bc4e758d6d2614e651f46b019758d954e581a0c5399255fab3e5a0a148463f1bc14c640bb6a2595d7ff80fbeeb3c5318e779a896546db21b3a538214c63251ee739455364b76850645318ab15b9ce4e7775f4dcdce614c62358ae1992e8074f86af02853186fae) Kq
private theorem hRV:hWz 1656786 1714606 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xaec676d81cc44abc5315268a6b60799d2ab577191d78c541a10230006724566ad6b945914e67d3c2b3f9c10593cda871505419e682ac866d6c5c9a74eda315067269ab839a9415a17b900885419a9c1b136672342755b891615066276ead998fce9e4b54159c539968d6) Kq
private theorem hSb:hWz 1714606 1747055 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xb05e834802b4cba95c1146aa1bac0fa0706d160d6640c451a98acb02680f6350341a36f1146a432ec0d9fd36ff7240f90c509a7f87afbe7e726122eaa40d15269d8922699f3553ad818a1b8549a635e9d3e7ba16017b0fdaa15269608ebc99e4e2fa7c794e78549a41ad) Kq
private theorem hSi:hWz 1747055 1777157 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 7 0x2c4fa3a493e04c578f8459b1e049f668d136a6977f59f1166c315ac29a2b67ede8de4724459af78cb04e898672b62a24bc1166ba5e27f5a20140276976600451ad8099336860e4ca4b426b31146b0a52bf9a12302451b508c4451ab581) Kq
private theorem hSj:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1777157 1784172 0 0:=
 shortAgreeF (xs:=[⟨95397,1673,1784171,2944153546922432992,0⟩]) Kq
private abbrev hV9:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hSk:hV9 1784172 1843320 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa406a7d4343f50459411a7081de99ba93b10427381b30469c027ea3b6a2005bf6ed8a4111a6f921284fa7ca1029765d024461bc761a38e9c50d07c73f1321186ea8f6923a65ffabbfc224c4461b8d05a1ce96a74d94ac8fab1186dbf32807a5008f2414307c4459b549c) Kq
private theorem hSl:hV9 1843320 1894025 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa546bb4e4622989d1c11c739a2291fae8a3546b4b5034471cdafca416b7ecea15790cc611c730f8e8f3ad5aec2f6b7d278471caa6ba3c6b2ea597499b63811c7243ce09fac182c8c875c2a4469c7512a2cead71dd837aa41311a7164c289faaa706424a1c6c4469c3cd4) Kq
private theorem hSn:hV9 1894025 1917051 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa656c4208a1d10847b0f67501ea98db0d3fb0e4f73e74479d375ea626c25c65873483c211e74b90680db061f117066b654479d25258e66c0c8f25e455bcd11c747022801afe8454baf42d8c479d118ba5aebe7e0cf44aaaf511e741c3a95baf1d4f50e4d7154471cf214) Kq
private theorem hSo:hV9 1917051 1942932 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa64ecdddc732b6b3d40e476964e8f7b2feba5c7c4d9e0389d91a1a6d6cacb360dc2511c0e27617c29a5b26d312b3da20f8389d7a3ea676c8585fbc38789a0e275b1e698fb1c3707bba6f324389d5eb3a696c59f124de261cc0e2753e5e35db144e5610f2091c389d4809) Kq
private theorem hSp:hV9 1942932 1983029 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9c16dd21ab8cabb7d40e67908d2603b6a98142f6e4d94391e2828a14ed7c0be9b5291cc0e4782d6e961b5889f526c48f94391dfad9a7ced3fe930af7125d0e477936270bb4907136047a008391dd196a736d0ed7b558a18830e47714d69b9b3e437d6ddbd314391db6c4) Kq
private theorem hRX:hV9 1983029 2038127 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9a7ef232c701beecc50e87c65ba68dbbe8b7167ddc0543a1eff4a99deed1381e8b762bb0e87b949676fba96eebc33b30083a1ec9f29c06e7b1bdf2b6c01c0e87abafa645b9483469e18940c399e93b49986e26e63aac461740e679e2aa6fdb7f37f3b9fbea4c399e5d6f) Kq
private theorem hRY:hV9 2038127 2057246 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 3 0x26dbbe5e8fbae1486483a9f641d9b0ef73060266a88070ea7d31e2745bd2c0657bc995583a9f32f3) Kq
private theorem hR3:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2057246 2079846 0 0:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 4 0x8d0898831d1fd7be0003f78cb19b97a3cdd2d4d4d0007ea13232b12bceb88b0098000fc903c63df01a18e1bdfc4001f7bc2) Kq
private theorem hR4:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2079846 2096453 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 7 0x2339c22c69e7738b3142c9ffd449da707cb7aaefe593a0ec7fd4a2763c1b8ebaa71cac603b1febfe89a70622e06c9dd1f10ec7f8b4e757c1450fecce25a803b1fd9a89d47042c9cc4d08abd0ec7f41f6749c0ccd14ffb8b0783b1fc671) Kq
private theorem hR5:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2096453 2106381 0 0:=
 shortAgreeF (xs:=hWN 165706 2628 65 15 0 2 0x54591bc3ebd83b04201500080903228e46d31d44f8fb7b08400201597) Kq
private theorem hR6:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2106381 2110081 0 0:=
 shortAgreeF (xs:=[⟨62692,959,2110080,508246325845886570,5052⟩]) Kq
private theorem hR7:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2110081 2128417 0 0:=
 shortAgreeF (xs:=[⟨138409,2325,2128416,15426656510775216674,0⟩]) Kq
private theorem hR8:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2128417 2169288 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9a2f241897dc0c55880b684671e493c87a95dad18f4c82da1023e9b1f1f867e9c8ea8230b683aad65f5c765c4768afd71c2da0d68f9d171b98459ddded530b48309a65d7c66f52d59df76002d20aef47bef180a41b32668030b4826dfa647c58e52157bd90142d208acf) Kq
private theorem hR9:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2169288 2182477 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0x9197292fbe18c00d0b0b6853532453c9ad7663f1224282da1338a) Kq
private theorem hSa:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2182477 2298918 0 0:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 4 0xdea62d4847aa1c930008c509775a2ff67b9bda58c0022b477dd4c04da2801ca620008aae776d5adb207604b244002213e0) Kq
private theorem hSc:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2298918 2306388 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0x96b7587350148af6030868cc54e5a5d5c1324294d6d6421a322bc) Kq
private theorem hSd:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2306388 2371175 0 0:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 2 0xe251d7982488f18200090b99b81675fb57530561800239773) Kq
private theorem hSe:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2371175 2381234 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0x8edf74f43f0ab8f89f08a9156c657bdcc0aeec131e38422a4420c) Kq
private theorem hSf:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2381234 2658177 0 0:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 7 0x3c483cd4a2ad7148800288f80f02c290b69c492fb000a11fabb8a4a7a1472ae3840027b102ebc331f41cf3aeca0009bf1eba52d9c1dc204a780002641f8e719c42b4055a1af000966d8f94e26fe07db5d69000250c71) Kq
private theorem hSg:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2658177 2674141 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0x888fe41f27c864e405000a3377222bf83445bca04785c0028aa4b) Kq
private theorem hU6:hQa 890 8 7 7 1590001 2674141 0 0:=
 (((((hQa.of_card hQl hRU).join ((hQa.of_card hQl hRV).join (hQa.of_card hQl hSb))).join ((hQa.of_card hQl hSi).join ((hQa.of_card hQn hSj).join (hQa.of_card hQl hSk)))).join (((hQa.of_card hQl hSl).join ((hQa.of_card hQl hSn).join (hQa.of_card hQl hSo))).join ((hQa.of_card hQl hSp).join ((hQa.of_card hQl hRX).join (hQa.of_card hQl hRY))))).join ((((hQa.of_card hQo hR3).join ((hQa.of_card hQl hR4).join (hQa.of_card hQo hR5))).join ((hQa.of_card hQl hR6).join ((hQa.of_card hQr hR7).join (hQa.of_card hQl hR8)))).join (((hQa.of_card hQl hR9).join ((hQa.of_card hQr hSa).join (hQa.of_card hQl hSc))).join (((hQa.of_card hQr hSd).join (hQa.of_card hQl hSe)).join ((hQa.of_card hQr hSf).join (hQa.of_card hQl hSg))))))
private abbrev hWv:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hSq:hWv 1590001 1647968 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xacc65d72a2ea325f8414e64957eae79685ad65b77258c531902eda966579d81a078663914c63a796a5995402cc8e7b92985318ce5eb9f6522e72a26af7e214c62cb5ae7d93e95aafa552398531898daa93e4d47c736a2f4d114a61fb76a4f92bfb0ee950bb70529867c4) Kq
private theorem hSs:hWv 1647968 1708068 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xadae7466efdf51163015068408c0019c9159ab5ae51645399f4f0ac4e7051aab0799ec9150679a0ab119b5edd1810284f85419c9a6ad266a649deccd61ce15066a706adb99ceb45605fd330539989dbadee63fc400d7fdd5b14e65a35ab0198323e1b32ff51c539947d1) Kq
private theorem hSD:hWv 1708068 1741004 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xaec68109adf949319f1146a432ebb59ff5fce3caea70c451a8439aebe7efb87e776a0bc15269eb5ab999f66011f5ba78c8549a6cc1ae3e7c99f66b42b0b3152698d7ab8b9ee2b43b3faf798549a5823adfe794b07875b51a41526906b6b739dba70894d69784541a29ad) Kq
private theorem hSH:hWv 1741004 1772631 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa2be8d19e018f04fab1166c315a865a2c30395e4e1a9c459af78cae9e899b303bea39411166ba5e2afba1fe2d613a7471c451ad809aeae85e24ea0b695251146b0a51f89a13d16464f69aa0451ab581aede835bf67e912e9a1146aa1babb1a0755d98e058dec451a98ac) Kq
private theorem hSI:hWv 1772631 1827973 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa006a21bb1ea6888931186f92127fda7cd94c37263a14461bc761a37e9c5fa64218d5e01186ea8f6813a665eafd8f92d98461b8d057a1696f61df3b7bd6e1166dbf32845a502e13b50117e4459b549cae6e91546d5e8687941166ce5ae943a3afcd72c0d9828459b1e04) Kq
private theorem hSK:hWv 1827973 1885156 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa1ceb7febcdf0c984f11c730f8e865ad5f4c5755c0e64471caa6ba42eb2f917c4fb50dd11c7243ce847ac0d8d8e2b312c4469c7512a0dead822f040dfd1911a7164c2403aab2d0744478640469c3cd4a196a7e8c8e0a3f15511a7081de80da9405c0304ac514461c027e) Kq
private theorem hSL:hWv 1885156 1910054 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa36ec18df230b8523b11e7494968d1b02b044b2444e3c479d1c08a4b6bfa41e148ca26d11e74462e8cbafa4449038a38f4471d070ea30ebd8c8b0c98a88b11c73f2468bbaf2205910709d94471cf214a2debb60d404dcdc5e11c739a22887ae8ec3f3f9c6448471cdafc) Kq
private theorem hSM:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1910054 1924788 1 1:=
 shortAgreeF (xs:=[⟨150910,2628,1924787,19588026795895071244,0⟩]) Kq
private abbrev hWw:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hSN:hWw 1924788 1954199 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x581ed292a4bddb40aa0e277465a903b440d5801477954391dc5359ffecf9f850d54933f0e276db1284fb37dcdef997d7b4389da593a3eecc08b7578c20ab0e27646868f9b2b808e37d94b54389d85f0a3aec9c97f35c15f3b0e275e8fa8e9b21b32bc76d1d18389d6c79) Kq
private theorem hSO:hWw 1954199 1996971 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x989ee27cb9b082ca260e679e2aa623b7f87013dcf7d6c399e5d6f97bedd3725e9d24d390e67908d21abb6b2e8a7f32ddac391e28289a96d80f4fa0c40c4c0e47835ae915b5f19b9cba2d3a4391e0b5ba4eed6328514b74fd50e477eb66921b50543bf3eb3844391de4d8) Kq
private theorem hSt:hWw 1996971 2038127 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 6 0x999ef23f71afb02c8d0e87c65ba5cdbbeccee44160b443a1eff4a9816ed23a36928a4e30e87b9496675ba9c63663f51a343a1ec9f296a6e7cff7897692330e67abafa599b94bfae92c26adc399e93b4) Kq
private theorem hSu:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2038127 2079846 1 1:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 6 0x23422620c747f5ef8000fde32c66e5e8f374b53534001fa84c8cac4af3ae22c0260003f240f18f7c0686386f7f10007def0a31202170bbf6ec80000fb20ec60a66306563c5110001f4c78) Kq
private theorem hSv:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2079846 2089684 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 4 0x99c7060f7f036ed2bf0ec7f8b4e66fc149e7526ea68383b1fd9a899970440070640d9120ec7f41f6661c0d19ee357438dc3b1fc671) Kq
private theorem hSw:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2089684 2094377 1 1:=
 shortAgreeF (xs:=[⟨153411,2628,2094376,20394671889673621444,0⟩]) Kq
private theorem hSx:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2094377 2096453 1 1:=
 shortAgreeF (xs:=[⟨62619,959,2096452,506834740910455613,4927⟩]) Kq
private theorem hSy:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2096453 2110081 1 1:=
 shortAgreeF (xs:=hWN 165706 2628 65 15 0 2 0x86591bd8a3557c1c867f00080ca0219446d665969a6c8ff1000201597) Kq
private theorem hSz:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2110081 2128417 1 1:=
 shortAgreeF (xs:=[⟨138409,2325,2128416,15426656510775216674,0⟩]) Kq
private theorem hSA:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2128417 2146922 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 4 0x96df1bae550bf09f390b48309a669dc670b680daf116c2d20aef49a7f17deae775b22c40b4826dfa395c59646ea39b46082d208acf) Kq
private theorem hSB:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2146922 2298918 1 1:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 5 0x37a98b5211ea8724c00231425dd68bfd9ee6f69630008ad1df75301368a00729880022ab9ddb56b6c81d812c91000884f836327f4407123af5800214d4c) Kq
private theorem hSC:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2298918 2306388 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0x91d758880e4c6df3640868cc54e471d5c653a545756b021a322bc) Kq
private theorem hSE:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2306388 2371175 1 1:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 2 0xe251d7982488f18200090b99b81675fb57530561800239773) Kq
private theorem hSF:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2371175 2381234 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0x91ef74f7d94469224908a9156c643ddcc57562888777422a4420c) Kq
private theorem hSG:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2381234 2674141 1 1:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 4 7 0x27c7fe1a454d77a3c40028cddc0f02c290b69c492fb000a11fa83b8a4a7a1472ae3840027b1020ebc331f41cf3aeca0009bf1e83a52d9c1dc204a780002641f80e719c42b4055a1af000966d8c394e26fe07db5d69000250c71) Kq
private theorem hU7:hQa 890 8 7 7 1590001 2674141 1 1:=
 (((((hQa.of_card hQl hSq).join (hQa.of_card hQl hSs)).join ((hQa.of_card hQl hSD).join ((hQa.of_card hQl hSH).join (hQa.of_card hQl hSI)))).join (((hQa.of_card hQl hSK).join ((hQa.of_card hQl hSL).join (hQa.of_card hQo hSM))).join ((hQa.of_card hQl hSN).join ((hQa.of_card hQl hSO).join (hQa.of_card hQl hSt))))).join ((((hQa.of_card hQo hSu).join ((hQa.of_card hQl hSv).join (hQa.of_card hQo hSw))).join ((hQa.of_card hQl hSx).join ((hQa.of_card hQo hSy).join (hQa.of_card hQr hSz)))).join (((hQa.of_card hQl hSA).join ((hQa.of_card hQr hSB).join (hQa.of_card hQl hSC))).join ((hQa.of_card hQr hSE).join ((hQa.of_card hQl hSF).join (hQa.of_card hQr hSG))))))
private abbrev hWx:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hSP:hWx 1590001 1639150 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xac3e5a2305d9754bf114c640bb6d43960f04bbd2591ec5318f02fb50e557dcbce9c1dbe14c63504ae6194adf9e54f2b1785318b7f5b986504fe736a0816814c627cd6a9f938280c78bfbfbc52988674aa7e4be34344db25c814a61c1d2e7d926bc65f9256fd452985a73) Kq
private theorem hSQ:hWx 1639150 1701105 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x6724566ad6b945914e67d3c2ad79c1888c0d72c7105419e682ae5e6d88c7b5b2785b15067269aac39a9cc017dfe08285399a9c1aaf66749bff440b89614e66276e8d59907d5f4fad0438539968d6ac3e60d9a746cbab3f14e651f46ab1975f9766a80f1185319255f) Kq
private theorem hS3:hWx 1701105 1731778 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xaca67dab4f7810146515269b306b239f2b422ac68a548549a635ead2e7b9c6fffee541a15269608eb219e9f62462a1f640541a4ce8ac86795d6ac48eab6c1506906b6b1b9e0f65110f8c4b0541a3671ac5e76fbe80490653515068a6b6b179d1e2af671c4c48541a1023) Kq
private theorem hS4:hWx 1731778 1747055 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa3468382acd692ce941146aa1bab33a0a91b210c7f440451aa08dacbe81e9aa54314b511146a62b2b31a0477175d331b10451a90cbacee8062a7ca7c4e841146a23aa2299ff04858195bb40541a7f87acee7f0f1e502a04e715269eb5ab299fa6381e6ce58e4549a7624) Kq
private theorem hS5:hWx 1747055 1777157 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xacae8ebe8baa908c681166c781279fa34864c747f016c451b0c56a8468b0ebd0b4a86b51146bde32a9da26d07019e6559c451ae978ac9e88062f626766eb1146b602693fa1c135cd7bf9c44451acd4fac7685f71a459423a21146b0a52b1da12d00c91c676f4451ab581) Kq
private theorem hS6:hWx 1777157 1835647 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9dfea510e512f0cb231187009fa77da88aae150a91138461be484a71e9f368acaaf6a031186f1d86835a71cd6aa4aa7760461baa3d9dbe999e7ae526be6b1166e341676fa5b2f74e3a0f384459b6fccabce94046d433af8c81166d5272af1a45aaecb7bdb088459b396b) Kq
private theorem hS7:hWx 1835647 1878636 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x6b5eac24f576db511a72a9ac001ad283debdb88dc0469c9daf0006b368a47fbb06dc11a7243cc001ac7f46a465c4ea4469c83039e6eb04732819eecf911a71d44a793ab64b10f145ff1c469c5930ab0eaaa4b95df6924411a70f3527f9a9feac91dc248f0469c2077) Kq
private theorem hS8:hWx 1878636 1902351 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9fbebea4a0d3103ab911c741c39aa1af78b0ea1c9a558471cfc919f9ebc9b3f105dcfff11c73c8527e5aedcf6c5998be54471ce6889f8eba4c8f3747dcda11c736bf27e1ae4956dd70c15dc471ccf709f96b80f71a12fee0111c730f8c001adc8d3562f56384469cb727) Kq
private theorem hS9:hWx 1902351 1910054 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 3 0x27f7b0687d14293868c471d25259fc6c0bfdf45c759bf11c747022767afefacf685f2a38471d118b) Kq
private theorem hTa:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1910054 1942932 2 2:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 2 0x2220e7a2e786c0314000ed2c9c41331b9c4984be10001d7a3e) Kq
private theorem hSR:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1942932 1968988 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 6 0x9f1ed7df006a929b470e4782d6e711b594604b181f458391dfad9a03ed42bb99afc04ff0e477936258db495a6d88fb0298389dd1969bfed1226033ca13530e27714d67efb3eaaf0a757b964389db6c4) Kq
private theorem hSS:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1968988 1990000 2 2:=
 shortAgreeF (xs:=[⟨151872,2628,1989999,19896563923013351317,0⟩]) Kq
private theorem hSU:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1990000 2010815 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 3 0x24b9b9f7f2b6e0860e0399eaebe98a6e536451d8efe890e67a4ed2633b8a231b5460eed0399e78aa) Kq
private theorem hSV:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2010815 2079846 2 2:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 8 0x8d0898831d1fd7be0003f78cb19b97a3cdd2d4d4d0007ea13232b12bceb88b0098000fc903c63df01a18e1bdfc4001f7bc28c48085c2efdbb200003ec83b182998c1958f14440007d31e22e9986dba1fcbf88000f8cb7459a564b36105ce54001ee525) Kq
private theorem hSW:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2079846 2110081 2 2:=
 shortAgreeF (xs:=hWN 165706 2628 65 14 0 7 0x72031bf48d627fc5525800080ca035a28ddd29d0efa48bc4800404819a08c6df404221685092400201597000236588d2d9d38e5d4000ffea200011b086e072ea40fc40007fd4a00008d5c55ff5d63af060003fc5a6000469a3cfb680c969c4001fd07d) Kq
private theorem hSX:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2110081 2128417 2 2:=
 shortAgreeF (xs:=[⟨138409,2325,2128416,15426656510775216674,0⟩]) Kq
private theorem hSY:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2128417 2146922 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 4 0x94ff1bbd3a617416160b48309a653bc676399fa0279242d20aef48ca71801e38840b4c00b4826dfa305c5999a0a428903c2d208acf) Kq
private theorem hSZ:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2146922 2371175 2 2:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 7 0x389475e609223c60800242e66e059d7ed5d4c15860008e5dcf7c1a2b2215cfdd5800233153dd68bfd9ee6f69630008ad1df75301368a00729880022ab9ddb56b6c81d812c91000884f836327f4407123af5800214d4c) Kq
private theorem hS1:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 2371175 2376205 2 2:=
 shortAgreeF (xs:=[⟨63854,939,2376204,536831631817818068,4132⟩]) Kq
private theorem hS2:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2376205 2674141 2 2:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 4 8 0x9f1ff8691535de8f1000a337703c0b0a42da7124bec002847ea0ee2929e851cab8e10009ec4083af0cc7d073cebb280026fc7a0e94b6707708129e00009907e039c6710ad015686bc00259b630e5389bf81f6d75a40009431c438b5380bfaec5d47c002455b1) Kq
private theorem hU8:hQa 890 8 7 7 1590001 2674141 2 2:=
 (((((hQa.of_card hQl hSP).join (hQa.of_card hQl hSQ)).join ((hQa.of_card hQl hS3).join ((hQa.of_card hQl hS4).join (hQa.of_card hQl hS5)))).join (((hQa.of_card hQl hS6).join (hQa.of_card hQl hS7)).join ((hQa.of_card hQl hS8).join ((hQa.of_card hQl hS9).join (hQa.of_card hQo hTa))))).join ((((hQa.of_card hQl hSR).join (hQa.of_card hQo hSS)).join ((hQa.of_card hQl hSU).join ((hQa.of_card hQo hSV).join (hQa.of_card hQo hSW)))).join (((hQa.of_card hQr hSX).join (hQa.of_card hQl hSY)).join ((hQa.of_card hQr hSZ).join ((hQa.of_card hQl hS1).join (hQa.of_card hQr hS2))))))
private abbrev hWy:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hTb:hWy 1590001 1639150 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xb86e5a1adfcc3dc2dd14c640bb6e1195a115426f052345318ddd9b846542c259470ea8314c63180eaed947c197861092045298ae2cabb64fa65df3314b8d14a625ac2e5f93513e05a05e51052987f34b97e4b41945f2a2bc514a61a952e8b924f47ee7a494b452985574) Kq
private theorem hTc:hWy 1639150 1701105 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x6724566ad6b945914e67d3c2b719c1bb22c37511885419e682a9f66d9c6dba38f01d14e67269aa8b9aa0a68b626a1f45399a9c1aa4e6758cf2365c2ab14e66276eb839906f336b3c16d8539968d6aaae60e5aa73f20c3f14c651f46ab99762e81ece59fbc5319255f) Kq
private theorem hTo:hWy 1701105 1729375 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xadce7cbbda04be291c152698d7aa839eec54a4490a348541a5823aa267a90e24fea3c151506933a23f19e65cef73f20f7c541a41adaa367850825c11d02115068d9c6a939dc39ee95a2ab38541a29adaa6675cc93951f711f1506873a00019cea37b1efbcee8539a035e) Kq
private theorem hTp:hWy 1729375 1743021 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9bd682150097a3b73b1126a62b2945a04ea4359cd357c449a90cbaa1e807734f644d7b11126a23aaa89a0001175a0b0fcc449a8439aa3e7f893f01167df514269fe1ea8b9fc8df06adcddc8549a7ad6a9f67ead07e4c0a76815269d892a819f6fd36a5e601f0541a6cc1) Kq
private theorem hTq:hWy 1743021 1747055 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0xa9be838578f6ece7841146aa1baa77a0ae5274494948c451aa08d) Kq
private theorem hTs:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1747055 1753749 3 3:=
 shortAgreeF (xs:=[⟨95111,1673,1753748,2922482104850612576,0⟩]) Kq
private theorem hTt:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1753749 1777157 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 6 0x9cbe8eecad9ca16d9d1146c78128cda34948cd29d2dbc451b0c56a72e8b1df8e5fb09861146bde321efa27d5736489af18451ae978a956881be8d24574411146b60269e5a1c3a805f18ab58451acd4f) Kq
private theorem hTu:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1777157 1784172 3 3:=
 shortAgreeF (xs:=[⟨95397,1673,1784171,2944153546922432992,0⟩]) Kq
private abbrev hWC:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hTv:hWC 1784172 1835647 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x932ea52b302f9ecb911187009fa955a88a9e918d32684461be48400069fa7cc9a99b7cd1186f1d84001a78ff1c42eaf9a8461bb8cf9cae9c8811bc2aa5e11186ea8f66d1a66b37fb41c14f4459b8d05a79696c7c3c09dab241166dbf329a1a50786a71c02940459b549c) Kq
private theorem hTw:hWC 1835647 1872116 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x6b368a47fbb06dc11a7243cc001ac7f46a465c4ea4469c83030006b0a473ee6c205c11a71d448001abd2fb983de0860469c6721a01ead9babdaf6270b11a7164c0001aac82f1a205c548469c3cd40006a9c8beaf7cb71211a70ba9a6abaa0652f5a5470c8461c2077) Kq
private theorem hTe:hWC 1872116 1896981 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9adebcaf0afb332e4511c73c8526b9aee1df8768e3df8471ce6889aeeba600977a5e16711c736bf26c1ae4e25547e1f078471ccf709e26b81f105bcb4f4811c730f8c001adc8d3562f56384469cb7270006b5eac24f576db511a72a9ac001ad283debdb88dc0469c9daf) Kq
private theorem hTf:hWC 1896981 1910054 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9b0ec1b62ba843031f11c7494966c5b04f10f93ff5970471d20979b06c0d3ec0ace94fa11c7470226c3b0122931d108be0471d16ca9b0ebfced55514244e11c74462e6c5afd0e6077b9f34c471d0c4d9adebeb8c01b37650211c741c3a6b9af6cf40cd080f78471cfc91) Kq
private theorem hTg:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1910054 1942932 3 3:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 2 0x2220e7a2e786c0314000ed2c9c41331b9c4984be10001d7a3e) Kq
private theorem hTh:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1942932 1968988 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 7 0x2699b5fcfcd0036fae4391e0b5b915ed66e51347123570e477eb660c7b54087f6a1ac7a0389debb88ebed371a28762e2cc0e2776f9e3edb49a1494040d7c8389dd1969a0ed13009aa0d10340e27714d667db3f04668c56b98c389db6c4) Kq
private abbrev hWF:=hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9
private theorem hTi:hWF 1968988 2063299 3 3:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 8 0x8c7be03431c37bf88003ef785189010b85dfb76400007d9076305331832b1e2888000fa63c45d330db743f97f10001f196e8b34ac966c20b9ca8003dca4b157e3c66eb05bb980007abafa29293c20178f5dcc000f3c5544ce47f703ebace28001e2828) Kq
private theorem hTj:hWF 2063299 2102680 3 3:=
 shortAgreeF (xs:=hWN 165706 2628 65 14 0 8 0xf49e36e704c012e9e9f600100acb80011b2c4696ce9c72ea0007ff5100008d843703975207e20003fea5000046ae2affaeb1d7830001fe2d3000234d1e7db4064b4e2000fe83e80011a1131063a3faf7c0007ef1940008cdcbd1e6e96a6a68003f509800046562579d71160130001f9207) Kq
private theorem hTk:hWF 2102680 2110081 3 3:=
 shortAgreeF (xs:=hWN 165706 2628 65 14 0 2 0x3ae28dfb3b2b45d5d196800406501e90c6ecc9414b112d1880020240c) Kq
private theorem hTl:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2110081 2376205 3 3:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xe292d801d6d3ef9700091083381675fb57530561800239773df068ac88573f7560008cc54f75a2ff67b9bda58c0022b477dd4c04da2801ca620008aae776d5adb207604b244002213e0d8c9fd101c48ebd60008535335c0c6b2f92e733580020c269) Kq
private theorem hTm:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2376205 2674141 3 3:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 4 8 0x9f1ff8691535de8f1000a337703c0b0a42da7124bec002847ea0ee2929e851cab8e10009ec4083af0cc7d073cebb280026fc7a0e94b6707708129e00009907e039c6710ad015686bc00259b630e5389bf81f6d75a40009431c438b5380bfaec5d47c002455b1) Kq
private theorem hU9:hQa 890 8 7 7 1590001 2674141 3 3:=
 (((((hQa.of_card hQl hTb).join (hQa.of_card hQl hTc)).join ((hQa.of_card hQl hTo).join (hQa.of_card hQl hTp))).join (((hQa.of_card hQl hTq).join (hQa.of_card hQn hTs)).join ((hQa.of_card hQl hTt).join ((hQa.of_card hQn hTu).join (hQa.of_card hQl hTv))))).join ((((hQa.of_card hQl hTw).join (hQa.of_card hQl hTe)).join ((hQa.of_card hQl hTf).join ((hQa.of_card hQo hTg).join (hQa.of_card hQl hTh)))).join (((hQa.of_card hQo hTi).join (hQa.of_card hQo hTj)).join ((hQa.of_card hQo hTk).join ((hQa.of_card hQr hTl).join (hQa.of_card hQr hTm))))))
private abbrev hWG:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hTx:hWG 1590001 1632092 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xb5f65785a8bbce6aa114c639d6ed7d9553a02ba75003c5318d062adce53174496e6812b14a62e5a2b73943fd10312dca185298a39eb85e4ec8740469599714a62374ee1793397e090d94a3c52987a74b97e4b01ccfb69c05f14a619c56e5f9258955e102b398529855dd) Kq
private theorem hTy:hWG 1632092 1690023 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x66dfa1057b134f914e6726980019b1d88314c7adec5399b9b4a89e6a92d95df1c02c14e66a706b0599d97dcdf5ac33c539989dbac066430d59395db8214e65a35aa9f983ce37b2fbfc5c531947d1ab2e5d98b72f77e8ce14c64957ed83968c7b4cf41b070531902ed) Kq
private theorem hTO:hWG 1690023 1717874 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa6ce786425e669802615068d9c69bf9dc87c66b77cd0c541a29ada74675dfb93c9373961506873a287d9d298c0f5bab0cc541a1023000673a8dec7bef3ba14e680d780019c9159ab5ae51645399f4f0000670d129458ebf2514e679a080019bdb7f679825b085399d814) Kq
private theorem hTQ:hWG 1717874 1726500 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 3 0x298f9ef16c0df144b8c541a5823a66e7aa5144e715ca41506933a29a79e612437350bdf0541a41ad) Kq
private theorem hTR:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1726500 1743021 4 4:=
 shortAgreeF (xs:=hWN 106364 1673 62 0 0 3 0xa1cf8acf1ce2cfb4001a98aca1bb256d8f8a1378001a90cba145287f83529ef4001a635e) Kq
private theorem hTT:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1743021 1747055 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 2 0xa13683a163e0393f461126aa1ba947a0b3d5cf158ea10449aa08d) Kq
private theorem hTU:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1747055 1763705 4 4:=
 shortAgreeF (xs:=hWN 106364 1673 62 0 0 2 0xa2a011f61bf34960001ae978a23af7f6283a0580001ac294) Kq
private theorem hTV:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1763705 1777157 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 4 0x99be8efaa7241fd9f31146c78128cfa34c78313e9e650451b0c569ff68c58cfe77882871146c0bca8dba2cc8fbc864c524451af78c) Kq
private theorem hTW:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1777157 1798093 4 4:=
 shortAgreeF (xs:=hWN 106364 1673 62 14 0 3 0x2552a3ef067e35951cf8001b6fcc95c68e9ea4e2e0a5e4f0006d5270000a36ef03562126780001b396b) Kq
private abbrev hVY:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hTX:hVY 1798093 1827973 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd4512de1c88e0c4230df2426a10ff6dbcc28d91186f57cf4fd3e64d4cdbe688c378ec3a78ff1c42eaf9a8461bb8cfd39b13399c19ab022cdd51ee9b5f09cbe48fd51166e6e874cfbba233cf5b908b371a0ba62400e327323c4459b7e69) Kq
private theorem hTz:hVY 1827973 1857841 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd5be713db6308a2234e2c986ac8a10e6ac85b511a712c0b55905e3440b8a908d3879a9aa722fabdf2dc48469c2ea6d50c26aa055c732230e103bea6e59a5667ef9e1187045ef52b5d5a3d2483c88c3804fda8fc791b7fa6314461bf381) Kq
private theorem hTA:hVY 1857841 1885156 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9416b836bcd9bcd82111a730f8c001adc8d3562f56384469cb7270006b5eac24f576db511a72a9ac001ad283debdb88dc0469c9daf0006b368a47fbb06dc11a7243cc001ac7f46a465c4ea4469c83030006b0a473ee6c205c11a71d448001abd2fb983de0860469c6721) Kq
private theorem hTB:hVY 1885156 1903694 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x938ebf58a942ec972411c7431364e7afb358fafa97648471d070e0006be8a303107ca3111c7407424e1af7223eaaa34044471cfc91939ebcc395fdfd904711c73c8523a3aee86e3081efb98471ce6889c86ba699dcc8d1e8111c736bf2729ae50f94ef44d594471ccf70) Kq
private theorem hTC:hVY 1903694 1910054 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 5 0x24d3b072e68d6efcc54471d25259356c151af30f149ac11c74825e4d5b03a4e8c89f9774471d1c089366c05de57397148f11c745b2a4dbaff901aedae63d4471d118b) Kq
private theorem hTD:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1910054 1951030 4 4:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 3 0x1118eadd8a5eee46d0007714d622a26868dc13a94c000edb62441331b9c4984be10001d7a3e) Kq
private theorem hTE:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1951030 1968988 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 5 0x225db605219320f0f68391e0b5b8f36d67b6643ee92ce0e477eb663bbb53f4fcd70ceefc389debb88be6d37cdbd227433b0e2776f9e447b49c25bbb1d9628389dd196) Kq
private abbrev hV6:=hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9
private theorem hTG:hV6 1968988 2063299 4 4:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 8 0x8c7be03431c37bf88003ef785189010b85dfb76400007d9076305331832b1e2888000fa63c45d330db743f97f10001f196e8b34ac966c20b9ca8003dca4b157e3c66eb05bb980007abafa29293c20178f5dcc000f3c5544ce47f703ebace28001e2828) Kq
private theorem hTH:hV6 2063299 2098529 4 4:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 8 0x8da77c85b274c48a800400ac11b2c4696ce9c72ea0007ff5123610dc0e5d481f88000ffa9446ae2affaeb1d7830001fe2d38d3479f6d0192d388003fa0fb1a1131063a3faf7c0007ef1963372f479ba5a9a9a000fd42646562579d71160130001f9207) Kq
private theorem hTK:hV6 2098529 2110081 4 4:=
 shortAgreeF (xs:=hWN 165706 2628 65 14 0 3 0x6ffd1bff5f2774bb0f8300080ca0380f8ddfd29069b027fd800404819c1146dffbc0137a0ef4000201597) Kq
private theorem hTL:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2110081 2376205 4 4:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xe292d801d6d3ef9700091083381675fb57530561800239773df068ac88573f7560008cc54f75a2ff67b9bda58c0022b477dd4c04da2801ca620008aae776d5adb207604b244002213e0d8c9fd101c48ebd60008535335c0c6b2f92e733580020c269) Kq
private theorem hTP:hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733 2376205 2674141 4 4:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 4 8 0x9f1ff8691535de8f1000a337703c0b0a42da7124bec002847ea0ee2929e851cab8e10009ec4083af0cc7d073cebb280026fc7a0e94b6707708129e00009907e039c6710ad015686bc00259b630e5389bf81f6d75a40009431c438b5380bfaec5d47c002455b1) Kq
private theorem hVc:hQa 890 8 7 7 1590001 2674141 4 4:=
 (((((hQa.of_card hQl hTx).join (hQa.of_card hQl hTy)).join ((hQa.of_card hQl hTO).join ((hQa.of_card hQl hTQ).join (hQa.of_card hQn hTR)))).join (((hQa.of_card hQl hTT).join (hQa.of_card hQn hTU)).join ((hQa.of_card hQl hTV).join ((hQa.of_card hQn hTW).join (hQa.of_card hQl hTX))))).join ((((hQa.of_card hQl hTz).join (hQa.of_card hQl hTA)).join ((hQa.of_card hQl hTB).join ((hQa.of_card hQl hTC).join (hQa.of_card hQo hTD)))).join (((hQa.of_card hQl hTE).join ((hQa.of_card hQo hTG).join (hQa.of_card hQo hTH))).join ((hQa.of_card hQo hTK).join ((hQa.of_card hQr hTL).join (hQa.of_card hQr hTP))))))
private abbrev hV7:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hTY:hV7 1590001 1626074 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xb0e65549f9a6e4199914a633f66c3994d8f48310802a85298bc58b4de517af94d01781114a62a35ed3793e5ff10d9a3c9052989556b6de4db25fa3bc0df514a620756db7930075d3f87b3345298707fb77e4a547779e74cfa148617ca2ddf923d610e6b40a545218510c) Kq
private theorem hTZ:hV7 1626074 1673692 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x667c6ba609f44c614c66276c001998843af82e3ec853197959a88e644d947a01e15414c65a35aa8798406712cd714e8531947d1ae465da496d21e67c114c64957ec2b96933cdcf739de8531902edb116590f1045be358d14c63d8a2c4595cabcffcb01c705318e301) Kq
private theorem hUb:hV7 1673692 1704799 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xce751bd8f7de77429cd01af6724566ad6b945914e67d3c3386894a2c75f928a733cd059bdb7f679825b085399d814cdbf420af6269f229cce4d366c7620c531eb7b14e66e6d335718002d22b6b8a73353839a5403e0a22054c539999ce) Kq
private theorem hUc:hV7 1704799 1725063 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x9f567b430d2b7551f1150694a1a7e19eaec8bfe26fc30541a4ce89fb67a333e26e248e4150691d2e7f79e669cb1ffe9c48541a41ada0367879dabe95da3715068d9c68339dcdcbb3b3df750541a29ada49e75f28745d095591506873a29459d2c7f34488ad88541a1023) Kq
private theorem hUd:hV7 1725063 1726500 5 5:=
 shortAgreeF (xs:=[⟨61413,1038,1726499,467208943348016982,5089⟩]) Kq
private theorem hUe:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1726500 1763705 5 5:=
 shortAgreeF (xs:=hWN 106364 1673 62 0 0 5 0xa2a011f61bf34960001ae978a23af7f6283a0580001ac294a1f8593fc722b264001aa86ea1bb256d8f8a1378001a90cba145287f83529ef4001a635e) Kq
private theorem hUf:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1763705 1777157 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 4 0x983e8f07b47675d5431146c7812633a352e6d4e392574451b0c5699168c6da3c46cc73d1146c0bca677a2d2c1a0c4f0bc4451af78c) Kq
private theorem hUh:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1777157 1798093 5 5:=
 shortAgreeF (xs:=hWN 106364 1673 62 14 0 3 0x2262a3f4267fa1b3f7b0001b6fcc8b628eb22196d4787a90006d5270000a36ef03562126780001b396b) Kq
private abbrev hV8:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hUi:hV8 1798093 1827973 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd4512de1c88e0c4230df2426a10ff6dbcc28d91186f57cf4fd3e64d4cdbe688c378ec3a78ff1c42eaf9a8461bb8cfd39b13399c19ab022cdd51ee9b5f09cbe48fd51166e6e874cfbba233cf5b908b371a0ba62400e327323c4459b7e69) Kq
private theorem hUj:hV8 1827973 1857841 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd5be713db6308a2234e2c986ac8a10e6ac85b511a712c0b55905e3440b8a908d3879a9aa722fabdf2dc48469c2ea6d50c26aa055c732230e103bea6e59a5667ef9e1187045ef52b5d5a3d2483c88c3804fda8fc791b7fa6314461bf381) Kq
private theorem hT2:hV8 1857841 1885156 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x87f6b84be53b93eafa11a730f8c001adc8d3562f56384469cb7270006b5eac24f576db511a72a9ac001ad283debdb88dc0469c9daf0006b368a47fbb06dc11a7243cc001ac7f46a465c4ea4469c83030006b0a473ee6c205c11a71d448001abd2fb983de0860469c6721) Kq
private theorem hT3:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1885156 1951030 5 5:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 4 0x88c756ec52f772368003b8a6b115134346e09d4a600076db1220998dce24c25f08000ebd1f43b8206ba1ecc3e74001d2525) Kq
private theorem hT4:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1951030 1968988 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 5 0x1fd7b6096f73906ef88391e0b5b7eded6965d101c11d80e277eb65f1fb5450c71b3fa484389debb8809ed38f95b96d50620e2776f9e07db4a207746d70344389dd196) Kq
private theorem hT5:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1968988 2063299 5 5:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 8 0x8c7be03431c37bf88003ef785189010b85dfb76400007d9076305331832b1e2888000fa63c45d330db743f97f10001f196e8b34ac966c20b9ca8003dca4b157e3c66eb05bb980007abafa29293c20178f5dcc000f3c5544ce47f703ebace28001e2828) Kq
private theorem hT6:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2063299 2096453 5 5:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 7 0x11b2c4696ce9c72ea0007ff5123610dc0e5d481f88000ffa9446ae2affaeb1d7830001fe2d38d3479f6d0192d388003fa0fb1a1131063a3faf7c0007ef1963372f479ba5a9a9a000fd42646562579d71160130001f9207) Kq
private abbrev hWa:=hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733
private theorem hT7:hWa 2096453 2332532 5 5:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xe059d7ed5d4c15860008e5dcf7c1a2b2215cfdd5800233153dd68bfd9ee6f69630008ad1df75301368a00729880022ab9ddb56b6c81d812c91000884f836327f4407123af5800214d4cd7031acbe4b9ccd60008309a754b4fadffcdc1eec00203280) Kq
private theorem hT8:hWa 2332532 2639851 5 5:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xf02c290b69c492fb000a11fabb8a4a7a1472ae3840027b102ebc331f41cf3aeca0009bf1eba52d9c1dc204a780002641f8e719c42b4055a1af000966d8f94e26fe07db5d69000250c71e2d4e02febb1751f0009156c78a4b60075b4fbe5c0024420c) Kq
private theorem hT9:hWa 2639851 2674141 5 5:=
 shortAgreeF (xs:=[⟨145538,2325,2674140,17437804240928893169,0⟩]) Kq
private theorem hVe:hQa 890 8 7 7 1590001 2674141 5 5:=
 (((((hQa.of_card hQl hTY).join (hQa.of_card hQl hTZ)).join ((hQa.of_card hQl hUb).join (hQa.of_card hQl hUc))).join (((hQa.of_card hQl hUd).join (hQa.of_card hQn hUe)).join ((hQa.of_card hQl hUf).join ((hQa.of_card hQn hUh).join (hQa.of_card hQl hUi))))).join ((((hQa.of_card hQl hUj).join (hQa.of_card hQl hT2)).join ((hQa.of_card hQo hT3).join (hQa.of_card hQl hT4))).join (((hQa.of_card hQo hT5).join (hQa.of_card hQo hT6)).join ((hQa.of_card hQr hT7).join ((hQa.of_card hQr hT8).join (hQa.of_card hQr hT9))))))
private abbrev hWc:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hUl:hWc 1590001 1621679 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xa9de53bfb4ed575fa914a62fabaa77948391961441eb85298ad8dade650698599e3c85d14a6271b2b7993ae22212a3742452988b4bca8e4cf4dd40472f7914861e8ab2a392dd0839e6b9c7852186af0b5c64a125cbfd978ec148616edad719239ca68195065852184f53) Kq
private theorem hUm:hWc 1621679 1661013 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x662e72f7f70c6e214c6561500019850884be420fb4531947d100065f9f6fd73dd50114c64da60001977b1934422bda45319255f00065c3992a8c9b9c714c64509acc99694580fd31adb8529902edb3d6576da1dd8cf95d14a639446cf59561f49e4da0d5c5298d1e0) Kq
private theorem hUx:hWc 1661013 1693717 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xcdedbfb3cc12d8429ccec0a66dfa1057b134f914e67269b363b106298f5bd8a73373699ab8c0016915b5c5399a9c1cd2a01f051102a629cccce7667c6ba609f44c614c66276f3310875f05c7d90a632f2b399231cbf416b64c531968d6) Kq
private theorem hUy:hWc 1693717 1716240 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x678190159f25daa15068c03c0019ddc1bd4d9d6588541a29ad000676d8bfd4ab3843150688d2e2699d85f04fcf671b4541a1ce892c674dcc5b9275dae14e68408c0019cea37b1efbcee8539a035e0006724566ad6b945914e67d3c00019c344a5163afc945399e682) Kq
private theorem hUz:hWc 1716240 1726500 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x8c767bf72a90aa7a3215069608c0019ef37500b1cc0dc541a55558d0e7b5e0c05a03e14150694a1a35d9eb582b269d0450541a4ce88de67a4e090e6d09d3150691d2c0019e7435dce2aec98541a41ad000679492976fb541515068f03c0019e2c2fc672273d4541a3671) Kq
private theorem hUC:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1726500 1767309 6 6:=
 shortAgreeF (xs:=hWN 106364 1673 62 0 0 6 0xa2c4aae77753c240001af78ca272e1f6d53b72d8001ad809a219a6f9ac565a54001ab581a1f8593fc722b264001aa86ea1bb256d8f8a1378001a90cba145287f83529ef4001a635e) Kq
private theorem hUE:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1767309 1777157 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 4 0x7f268f245046b8fcdb1146c7811fefa38903555e18484451b13b680368d68276ea67a1a1146c315a035a32286966619e08451b02f2) Kq
private theorem hUF:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1777157 1791133 6 6:=
 shortAgreeF (xs:=hWN 106364 1673 62 13 0 2 0x39a3476394ee97e302980036a938000a36ef03562126780001b396b) Kq
private abbrev hWd:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hUG:hWd 1791133 1820514 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd3f4f9935336f9a230de3b0e9e3fc710babe6a1186ee33f4e6c4ce67066ac08b37547ba6d7c272f923f54459b9ba1d33eee88cf3d6e422cdc682e9890038c9cc8f11166df9a74b945bd1a1ff2188b36df99a574aa7dd925508459b6234) Kq
private theorem hUH:hWd 1820514 1850581 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd564178d102e2a4234e1e6a6a9c8beaf7cb71211a70ba9b54309aa81571cc88c3840efa9b9669599fbe78461c117bd4ad7568f4920f2230e013f6a3f1e46dfe98c51186fce075144b78722383108c37c909a843fdb6f30a364461bd5f3) Kq
private theorem hUn:hWd 1850581 1878636 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd6bd5849eaedb6a234e5535eb4a0f7af6e237011a7276bf59b4523fdd836e08d3921e7ac7f46a465c4ea4469c8303d6148e7dcd840b8234e3a896af4bee60f7821811a719c8756f9c4f6d8c22888d38b261ab228439ab216d4469c4b02) Kq
private theorem hUo:hWd 1878636 1885156 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 12 0 2 0x369b5c30d1f0b4e80c08d3987c6001adc8d3562f56384469cb727) Kq
private theorem hUp:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1885156 1951030 6 6:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 4 0x88c756ec52f772368003b8a6b115134346e09d4a600076db1220998dce24c25f08000ebd1f43b8206ba1ecc3e74001d2525) Kq
private theorem hUq:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1951030 1968988 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 12 0 5 0x1847b60e767075964e4391e0b5bc4ddad5131a876ffd41c4efd6ce226d5254d9c112e5e0e277aee315369d203a29366e48713bb7cf8bfb4a75b77d7b1a44389dd196) Kq
private theorem hUs:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1968988 2063299 6 6:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 8 0x8c7be03431c37bf88003ef785189010b85dfb76400007d9076305331832b1e2888000fa63c45d330db743f97f10001f196e8b34ac966c20b9ca8003dca4b157e3c66eb05bb980007abafa29293c20178f5dcc000f3c5544ce47f703ebace28001e2828) Kq
private theorem hUt:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2063299 2096453 6 6:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 7 0x11b2c4696ce9c72ea0007ff5123610dc0e5d481f88000ffa9446ae2affaeb1d7830001fe2d38d3479f6d0192d388003fa0fb1a1131063a3faf7c0007ef1963372f479ba5a9a9a000fd42646562579d71160130001f9207) Kq
private abbrev hWe:=hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733
private theorem hUu:hWe 2096453 2332532 6 6:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xe059d7ed5d4c15860008e5dcf7c1a2b2215cfdd5800233153dd68bfd9ee6f69630008ad1df75301368a00729880022ab9ddb56b6c81d812c91000884f836327f4407123af5800214d4cd7031acbe4b9ccd60008309a754b4fadffcdc1eec00203280) Kq
private theorem hUv:hWe 2332532 2639851 6 6:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xf02c290b69c492fb000a11fabb8a4a7a1472ae3840027b102ebc331f41cf3aeca0009bf1eba52d9c1dc204a780002641f8e719c42b4055a1af000966d8f94e26fe07db5d69000250c71e2d4e02febb1751f0009156c78a4b60075b4fbe5c0024420c) Kq
private theorem hUw:hWe 2639851 2674141 6 6:=
 shortAgreeF (xs:=[⟨145538,2325,2674140,17437804240928893169,0⟩]) Kq
private theorem hVf:hQa 890 8 7 7 1590001 2674141 6 6:=
 (((((hQa.of_card hQl hUl).join (hQa.of_card hQl hUm)).join ((hQa.of_card hQl hUx).join (hQa.of_card hQl hUy))).join (((hQa.of_card hQl hUz).join (hQa.of_card hQn hUC)).join ((hQa.of_card hQl hUE).join ((hQa.of_card hQn hUF).join (hQa.of_card hQl hUG))))).join ((((hQa.of_card hQl hUH).join (hQa.of_card hQl hUn)).join ((hQa.of_card hQl hUo).join ((hQa.of_card hQo hUp).join (hQa.of_card hQl hUq)))).join (((hQa.of_card hQo hUs).join (hQa.of_card hQo hUt)).join ((hQa.of_card hQr hUu).join ((hQa.of_card hQr hUv).join (hQa.of_card hQr hUw))))))
private abbrev hWf:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hUJ:hWf 1590001 1617873 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xd85e521bf3ca297bf014862bf43617942ae146848209c5218a08abfc64f4f7b7a2e1ee414862450eff19373af011cc166c521881fd95464c847357ad9f7f14861cada55192c94e6ec045f4852186522000649ece680353097148615e38001923cc047863aa2c52184d3f) Kq
private theorem hUK:hWf 1617873 1652377 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0x65f9f6fd73dd50114c64da60001977b1934422bda45319255f00065c3992a8c9b9c714c64509addd9696ec57ee2c238529902eda7f6593c58efc3d08414a63daf69fd95dde9fd07af0a85298e476000655d5581d5ad7df14a6348b80019508b7c81c727e45298c0ff) Kq
private theorem hUX:hWf 1652377 1685941 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xcd8ec418a63d6f629ccdcda66ae30005a456d714e66a70734a807c14440a98a733339d99f1ae9827d1318531989dbccc421d7c171f64298cbcace648c72fd05ad9314c65a35b317397bfb863710a632b0a99850884be420fb4531947d1) Kq
private theorem hUY:hWf 1685941 1711337 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 4 0 8 0xcec607b4b338c6a2a0d0e740675989c699e1fb2150685a1bf3a7dc61d9408978a734204619cea37b1efbcee8539a035e0ce48acd5ad728b229ccfa780670d129458ebf2514e679a08337b6fecf304b610a733b02819b7e8415ec4d3e45399c9a6) Kq
private theorem hUZ:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1711337 1767309 7 7:=
 shortAgreeF (xs:=hWN 106364 1673 62 0 0 7 0xa2c4aae77753c240001af78ca272e1f6d53b72d8001ad809a219a6f9ac565a54001ab581a1f8593fc722b264001aa86ea1bb256d8f8a1378001a90cba145287f83529ef4001a635ea12838da7ca73c00001a5823) Kq
private theorem hU0:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1767309 1777157 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 6 0 4 0x97479bb63a46731388a363c08068e37746801eba01146c4ed85d1af794f938e75c228d862b2fa32783aff6557a0451b02f2) Kq
private theorem hU1:hQb 890 8 7 106372 42402 42402 42402 7 7 747049 1673 1783784533241700770974 1777157 1784172 7 7:=
 shortAgreeF (xs:=[⟨95397,1673,1784171,2944153546922432992,0⟩]) Kq
private abbrev hWg:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429
private theorem hU2:hWg 1784172 1813054 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd39b13399c19ab022cdd51ee9b5f09cbe48fd51166e6e874cfbba233cf5b908b371a0ba62400e327323c4459b7e69d2e516f4687fc8622cdb7e6695d2a9f76495421166d88d34a3e5edc4bc64d08b36a939a4ce0244194466c459b4704) Kq
private theorem hU4:hWg 1813054 1843320 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd50c26aa055c732230e103bea6e59a5667ef9e1187045ef52b5d5a3d2483c88c3804fda8fc791b7fa6314461bf381d4512de1c88e0c4230df2426a10ff6dbcc28d91186f57cf4fd3e64d4cdbe688c378ec3a78ff1c42eaf9a8461bb8cf) Kq
private theorem hU5:hWg 1843320 1872116 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 8 0xd66d148ff760db8234e4879eb1fd1a919713a911a720c0f585239f736102e08d38ea25abd2fb983de0860469c6721d5be713db6308a2234e2c986ac8a10e6ac85b511a712c0b55905e3440b8a908d3879a9aa722fabdf2dc48469c2ea6) Kq
private theorem hUM:hWg 1872116 1885156 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 0 0 5 0x1ae1b54b95f29be8469cc3e3d6fa1f74f925e42234e5ec2eb7234d58bd58e111a72dc9f5af56127abb6da88d3954d7ad283debdb88dc0469c9daf) Kq
private theorem hUN:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1885156 1951030 7 7:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 4 0x88c756ec52f772368003b8a6b115134346e09d4a600076db1220998dce24c25f08000ebd1f43b8206ba1ecc3e74001d2525) Kq
private theorem hUO:hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1951030 1968988 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 6 0 7 0x2ed8468821db74300e2782d6c0dae121d813fd89e1c4eff2501b5ac38e9d1e3f10389dfad9976a96cee7a3f5680713bd7702ed4900a2ef262c30e27793605da758f35c81ac581c4eedf381b4a97e02ae15244389dd196) Kq
private theorem hUP:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 1968988 2063299 7 7:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 8 0x8c7be03431c37bf88003ef785189010b85dfb76400007d9076305331832b1e2888000fa63c45d330db743f97f10001f196e8b34ac966c20b9ca8003dca4b157e3c66eb05bb980007abafa29293c20178f5dcc000f3c5544ce47f703ebace28001e2828) Kq
private theorem hUR:hQb 890 8 7 165714 69099 69099 69099 7 7 1059164 2628 0x28111f015c5f2abebf9 2063299 2096453 7 7:=
 shortAgreeF (xs:=hWN 165706 2628 65 0 0 7 0x11b2c4696ce9c72ea0007ff5123610dc0e5d481f88000ffa9446ae2affaeb1d7830001fe2d38d3479f6d0192d388003fa0fb1a1131063a3faf7c0007ef1963372f479ba5a9a9a000fd42646562579d71160130001f9207) Kq
private abbrev hWh:=hQb 890 8 7 149656 66305 66305 66305 7 7 850847 2325 9254186137172198926733
private theorem hUS:hWh 2096453 2332532 7 7:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xe059d7ed5d4c15860008e5dcf7c1a2b2215cfdd5800233153dd68bfd9ee6f69630008ad1df75301368a00729880022ab9ddb56b6c81d812c91000884f836327f4407123af5800214d4cd7031acbe4b9ccd60008309a754b4fadffcdc1eec00203280) Kq
private theorem hUT:hWh 2332532 2639851 7 7:=
 shortAgreeF (xs:=hWN 149648 2325 64 0 0 8 0xf02c290b69c492fb000a11fabb8a4a7a1472ae3840027b102ebc331f41cf3aeca0009bf1eba52d9c1dc204a780002641f8e719c42b4055a1af000966d8f94e26fe07db5d69000250c71e2d4e02febb1751f0009156c78a4b60075b4fbe5c0024420c) Kq
private theorem hUU:hWh 2639851 2674141 7 7:=
 shortAgreeF (xs:=[⟨145538,2325,2674140,17437804240928893169,0⟩]) Kq
private theorem hVh:hQa 890 8 7 7 1590001 2674141 7 7:=
 (((((hQa.of_card hQl hUJ).join (hQa.of_card hQl hUK)).join ((hQa.of_card hQl hUX).join (hQa.of_card hQl hUY))).join (((hQa.of_card hQn hUZ).join (hQa.of_card hQl hU0)).join ((hQa.of_card hQn hU1).join ((hQa.of_card hQl hU2).join (hQa.of_card hQl hU4))))).join ((((hQa.of_card hQl hU5).join (hQa.of_card hQl hUM)).join ((hQa.of_card hQo hUN).join (hQa.of_card hQl hUO))).join (((hQa.of_card hQo hUP).join (hQa.of_card hQo hUR)).join ((hQa.of_card hQr hUS).join ((hQa.of_card hQr hUT).join (hQa.of_card hQr hUU))))))
private theorem hRP:hQa 890 8 7 7 1590001 2674141 0 7:=
 (((hU6.stack hU7).stack (hU8.stack hU9)).stack ((hVc.stack hVe).stack (hVf.stack hVh)))
private def hVX:List Node:=hWO 1 0 7 16 64 1 4095936 0x17f29917be992ee2b25abd62b318c4072002d0832570f62af08c952158aa723251e962a462c93cf18a7b5b24c7b629928c9269d8a4d4b246c2628d54c90f298a1cdb24208647e60c4f6918809c003d3b6474dec4e7d191b9831369d6467c2c4ccd591840b12fbc645a26c4b0d1914cab1289d644c14c493e191138b12147643ec8c8760190d88b119b7642eaec45791909c9311208641bdcc4000190000310000640000c400019000031000064ac90c557298aaa6b1 (hWO 1 707 7 17 64 3235 5005581 0x705ccb6e934a4a95324a71b2b9587db874fd2362982358989414e591fee4915ae490b1e4241d1922a0986bd3cb69ff4a4768b2473832459d31456cb16b4acc696e4baeaefdabfe7c000000ad60feaa937d65a0cb63bb4a430fb242cd324135b140f43164424c62514b1f46981de79782dbe58060e47f28e47de6641f2d191dd7189bf5fe988ffd3b17b13abbb15a7acc586acb1bf7981bde1873c9e47224e48d76fe8992fd510dcb4eebca349e32341db2819afe7d53fd175d18173b18 (hWO 1 774 8 18 64 7861 8091335 0x299bac952c11914ac86453765954a4d64a5b8f2695ddc9a60572a93aec951f9591479a6451d359146fd64a4037268ebcc9a426b2a8be9c950f859143806450c699142b364a298f2a856fc978eee5de2aa9727204c49c61313c8e530eebe4b131c4604c69184f63d913d046400090018e9d7e62a39f4e9334a3a37928a054332741cc987b57d61ac9f44af91812bb861377c644db25900015004d83d91323c6313510644d3619610a1f97fd67d2588cc495ef313944d2ce4954b5ef69f57a6c7d00000012daa644a6c18c4b0019 (hWO 101 85998 7 17 64 14560 13577551 0xb716e5078f80079000078f80078f80b8d2e6b71565b71565b7146506e301041b80041380040b00aff5e5afd4e5b165e6af8f6503be8003b58003ac0003a280b0d2e6aef965aed065aea765034800033d8004e401032700ae23e5adf4e5af7666ad936502bb8002ae0002a180029380acf665acbee5ae3466ac496502120002028001f30001e280ad3966ab4765ab0165aab8e502f181013200011e00010a80a9d065a97ce5aad1e6a8cce5004880003080001900000000a955e6a744e5 (hWO 101 89871 7 17 41 24268 22001426 0xb14b66af8e65000300000300000300000300b14ae6af8d65af8d65af8ce501bf81000280000280000280af8c65af8c65b148e6af8be5000200000180000200000180b147e6af8ae5af8ae5af89e500018000010001be01000080af89e5af88e5b145e6af88e5000000000000000000000000af87e5af8765 ([])))))
private theorem hQu:hP9 8 7 7 69478 26002 451542 870 270045961774332940429:=by
 have hp:aa1 8 7 69478 26002 451542 870 0 4095500 hVX=true:=by decide+kernel
 refine hWJ hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem hVj:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 7 4 0x8570cc971f033eb62ed4298c217800b7c6325bc8f9cc79111885daff805e5b078cb2449cc6490c22c0806031837eaa823e9e2c5f863953120) Kq
private theorem hVv:hQa 560 8 7 7 1350000 1590001 0 0:=
 (hQa.of_card hQu hVj)
private theorem hVl:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 5 6 0x2b73cc916a992f0c9af0294c217802e998c99c10980c4df862176bfe05bc7183fa2754389640c42eb05c0c6960ccb0fa37cb4f518457b258194fbf547ba40fdc9f0304a9890031d17e86dbf11239c90711529f8) Kq
private theorem hVx:hQa 560 8 7 7 1350000 1590001 1 1:=
 (hQa.of_card hQu hVl)
private theorem hVn:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 6 6 0x8ee7d926bc65f9256fd4529842f002f198c9d2acde5d4ac062176bfe02e418b1bdb056b1307861972e8302e4382af15879f1b3a46095d527033277ead5a1a4600cf860953120032d37df8fdebdf0b258711512ff) Kq
private theorem hVy:hQa 560 8 7 7 1350000 1590001 2 2:=
 (hQa.of_card hQu hVn)
private theorem hVo:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 5 6 0x39745c929b77cfb18192294c2178032218c9b66ed0cd5dc862176bfe05e3b143f1abdce6a370c32e0b700d00e0317150526ecdb182561e941a61bf57bfd23c5b4ec300a9890034837d6e10737c40d107094fd37) Kq
private theorem hVA:hQa 560 8 7 7 1350000 1590001 3 3:=
 (hQa.of_card hQu hVo)
private theorem hVp:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 2 7 0xec4991f537f7892ae08521842f02ed9913122cedc3c1a45218260830498ca4463f1616ee461976bfe30ef8909692c916a4406116d91e35af806fef1a6e7562860157938376f7eafd91ba6d0a986015312037c37d1c94a165ef5007094f03d) Kq
private theorem hVB:hQa 560 8 7 7 1350000 1590001 4 4:=
 (hQa.of_card hQu hVp)
private theorem hVq:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 6 6 0xaaddf92994b68fbff6c8521842f002fa3901ee540eb5233c5217f915031d58ca694e9fbcd1b861976bfe034d58829a1ac948efe06116b5da03c6f7eab6cbc664bce86015312003cdb7d582e97bf1ae2c7014fa44) Kq
private theorem hVC:hQa 560 8 7 7 1350000 1590001 5 5:=
 (hQa.of_card hQu hVq)
private theorem hVr:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 14 6 6 0x255ae325117df10856288a43085e0032378f34162ac4c9b105197d33601a0ac6542275add477a30cbb5ff00eb86208d04bc1d81571825ad790083c6fd4da27b8ef1f00c02a62400423f7e2d0fd463f588870151ceb) Kq
private theorem hVJ:hQa 560 8 7 7 1350000 1590001 6 6:=
 (hQa.of_card hQu hVr)
private theorem hVt:hQb 560 8 7 69478 26002 26002 26002 7 7 451542 870 270045961774332940429 1350000 1590001 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 14 5 7 0xf8001927f67aac5d9234521842f003cd78fedcf1ceabc8d05197f340039b18ed28f6fe8c12146197c42a03e258c9b3d582fab0f861176bfe040838993fe82cdd94b86096f1a20483d7fb85f0a93ac5685f955dfd04b1b7e99fcd0bb816085f953120) Kq
private theorem hVK:hQa 560 8 7 7 1350000 1590001 7 7:=
 (hQa.of_card hQu hVt)
private theorem hVi:hQa 560 8 7 7 1350000 1590001 0 7:=
 (((hVv.stack hVx).stack (hVy.stack hVA)).stack ((hVB.stack hVC).stack (hVJ.stack hVK)))
private def hVO:List Node:=hWO 1 0 7 16 64 1 4095936 0x17f29917be992ee2b25abd62b318c4072002d0832570f62af08c952158aa723251e962a462c93cf18a7b5b24c7b629928c9269d8a4d4b246c2628d54c90f298a1cdb24208647e60c4f6918809c003d3b6474dec4e7d191b9831369d6467c2c4ccd591840b12fbc645a26c4b0d1914cab1289d644c14c493e191138b12147643ec8c8760190d88b119b7642eaec45791909c9311208641bdcc4000190000310000640000c400019000031000064ac90c557298aaa6b1 (hWO 1 707 7 17 64 3235 5005581 0x705ccb6e934a4a95324a71b2b9587db874fd2362982358989414e591fee4915ae490b1e4241d1922a0986bd3cb69ff4a4768b2473832459d31456cb16b4acc696e4baeaefdabfe7c000000ad60feaa937d65a0cb63bb4a430fb242cd324135b140f43164424c62514b1f46981de79782dbe58060e47f28e47de6641f2d191dd7189bf5fe988ffd3b17b13abbb15a7acc586acb1bf7981bde1873c9e47224e48d76fe8992fd510dcb4eebca349e32341db2819afe7d53fd175d18173b18 (hWO 1 774 8 18 64 7861 8091335 0x299bac952c11914ac86453765954a4d64a5b8f2695ddc9a60572a93aec951f9591479a6451d359146fd64a4037268ebcc9a426b2a8be9c950f859143806450c699142b364a298f2a856fc978eee5de2aa9727204c49c61313c8e530eebe4b131c4604c69184f63d913d046400090018e9d7e62a39f4e9334a3a37928a054332741cc987b57d61ac9f44af91812bb861377c644db25900015004d83d91323c6313510644d3619610a1f97fd67d2588cc495ef313944d2ce4954b5ef69f57a6c7d00000012daa644a6c18c4b0019 (hWO 101 85998 7 17 64 14560 13577551 0xb716e5078f80079000078f80078f80b8d2e6b71565b71565b7146506e301041b80041380040b00aff5e5afd4e5b165e6af8f6503be8003b58003ac0003a280b0d2e6aef965aed065aea765034800033d8004e401032700ae23e5adf4e5af7666ad936502bb8002ae0002a180029380acf665acbee5ae3466ac496502120002028001f30001e280ad3966ab4765ab0165aab8e502f181013200011e00010a80a9d065a97ce5aad1e6a8cce5004880003080001900000000a955e6a744e5 (hWO 101 89871 7 17 41 24268 22001426 0xb14b66af8e65000300000300000300000300b14ae6af8d65af8d65af8ce501bf81000280000280000280af8c65af8c65b148e6af8be5000200000180000200000180b147e6af8ae5af8ae5af89e500018000010001be01000080af89e5af88e5b145e6af88e5000000000000000000000000af87e5af8765 ([])))))
private theorem hQi:hP9 8 7 6 69478 26002 451542 870 261433426459530691689:=by
 have hp:aa1 8 7 69478 26002 451542 870 0 4095500 hVO=true:=by decide+kernel
 refine hWJ hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hWi:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hQ7:hWi 1350000 1484348 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xb2de1ef486fc0a41f01865a98ef01385babb3bba8a5e06196551fbcb60f196489398c9218458100f0dd81cb301c5cb89b46115b2e7c326002e2488a7d58e18255ab3b1837eaa823e9e2c5f863953120c265f76f34b2c3a9671c4543d1f0e17c01058a5cd49787114c4d1) Kq
private theorem hQ8:hWi 1484348 1587937 0 0:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xb6ae46873ecbc4ceee14a60eb82e79907d24e0b9e75a052980bf0b9ce3e76f6735a127c18a5f998ee498ec7374c8fda4386297c502b8d6375fab427477e318a5e7b72df18c96f23e731e44462176bfeb52e2e12ab25e639861885d00ff06989b04fdaf0032106216f757) Kq
private theorem hQ9:hWi 1587937 1590001 0 0:=
 shortAgreeF (xs:=[⟨60665,1036,1590000,453613974367967082,5900⟩]) Kq
private theorem hRF:hQa 890 8 7 6 1350000 1590001 0 0:=
 ((hQa.of_card hQi hQ7).join ((hQa.of_card hQi hQ8).join (hQa.of_card hQi hQ9)))
private abbrev hWj:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hRa:hWj 1350000 1478351 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xc2be1ca2f8fd1ef9a41865a3b3ad098535f8e897bf44861163db2c6960ccb0fa37cb4f518457b25af0b8178a45a1bb47e86095a47dc79dffa50ea9e490e018255919b29f7ea8f7481fb93e060953120c745fa1b6fc448e7241c454a7e31537d4a4de0d3a88c87114f7df) Kq
private theorem hRb:hWj 1478351 1572226 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xba664099d43dc71de614a5ff606e998f63fcc487a16486297dca6b98e3aa9e7d5801ced18a5efdc6e3d8db30ea7992ac9862179880ba663267042603137e1885daffade38c1fd13aa1c4b206217582ec4e62a84eea46e8b4a1885c72fad7988ea965c2d075986196d5c6) Kq
private theorem hRe:hWj 1572226 1590001 1 1:=
 shortAgreeF (xs:=hWN 69470 870 59 13 5 2 0x2b73cc916a992f0c9af0294c217802e93910a51c86edd1f852982277) Kq
private theorem hRG:hQa 890 8 7 6 1350000 1590001 1 1:=
 ((hQa.of_card hQi hRa).join ((hQa.of_card hQi hRb).join (hQa.of_card hQi hRe)))
private abbrev hWk:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hRf:hWk 1350000 1467160 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xb87e18821d2a27ca62184598c5f245845f070ba9827a861161c1fb90e0abc561e7c6ce918257549f2a3811be93584267b460959611cb75ff10bcffb9eab81825577f73277ead5a1a4600cf860953120cb4df7e3f7af7c2c961c4544bff2597cbc7c91fe0784c7094e0c8) Kq
private theorem hRg:hWk 1467160 1567732 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xbb363efd2daf821a141485fafceecf8f2a27830825e606217d2eababe3a24dbbf4a6ac21885ee786e818db6f908caeae1c62179880bc663274ab379752b01885daffae418b1bdb056b1307861972e83b86626671a29de85aa1865bc41f1c787d2e0fb8b6203c6196aa0f) Kq
private theorem hRh:hWk 1567732 1590001 2 2:=
 shortAgreeF (xs:=hWN 69470 870 59 13 6 3 0x8ee7d926bc65f9256fd4529842f002ea391599455a34e1ac52982e7202ac9908a88211245ef852180b3e) Kq
private theorem hRI:hQa 890 8 7 6 1350000 1590001 2 2:=
 ((hQa.of_card hQi hRf).join ((hQa.of_card hQi hRg).join (hQa.of_card hQi hRh)))
private abbrev hWl:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hRi:hWl 1350000 1476350 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xbd661c0d3db4769c221845a1bf730785570ce9dbace5c61164366bf860ee30ed790a1ba18257ff3f39f823ab4acfd665046095c3bad00e0317150526ecdb182561e972097fa3ddd7b5563f860155794d30dfabdfe91e2da7618054c4834837d6e10737c40d107094fd37) Kq
private theorem hRj:hWl 1476350 1563279 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xbc663d6f2ce686197c1645f6a3af0d8ee813e1f94920c6217c7c8bc46391b6365f6c6821885ebb02f058d955ab75a6805c62179224c886326d9bb43357721885daffaf158b6075f29b06f30619738dbbc76287e357b9cd46e1865c16e327988a36e5f17bbe286196ca94) Kq
private theorem hRl:hWl 1563279 1590001 3 3:=
 shortAgreeF (xs:=hWN 69470 870 59 13 5 4 0xe5d1724a6ddf3ec60648a53085e00bac645aae2605d245a14a60c15c176ac84fd37d639542a290c07ac82efb8fe8bee07b11bc85217f205) Kq
private theorem hRJ:hQa 890 8 7 6 1350000 1590001 3 3:=
 ((hQa.of_card hQi hRi).join ((hQa.of_card hQi hRj).join (hQa.of_card hQi hRl)))
private abbrev hWm:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hRm:hWm 1350000 1450743 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xc9961252e1b2407618182588bdb5458303f175a58e4546095e39ad7660699c5c889101318256ad235af806fef1a6e7562860157938dba5fdda60f913efb21805544af76f7eafd91ba6d0a9860153120de45f7a8d2f7640cda1c25442bf7c37d1c94a165ef5007094f03d) Kq
private theorem hRn:hWm 1450743 1550641 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xbebe38a59c04642db61885ea4c31fb8d7fd2e0cb05a2062178ef6c126329118fc585bb91865daffb03d8b83e29704d9cd061973e46caee297c2f5f2afa961865c423b0ef8909692c916a4406116d91ec52e1eb074639f336e1845a86bb411861a62114f3b21061166252) Kq
private theorem hRo:hWm 1550641 1590001 4 4:=
 shortAgreeF (xs:=hWN 69470 870 59 13 2 7 0xec4991f537f7892ae08521842f02ed9913122cedc3c1a4521826082f0d9086b3b6381567052180ad12f418ff1336878a8d485217f2a02f678f78dfe7dcec6285217df452f818f113fbd0403b086217ce102f998ea58e1ae8d18186217bcdb) Kq
private theorem hRK:hQa 890 8 7 6 1350000 1590001 4 4:=
 ((hQa.of_card hQi hRm).join ((hQa.of_card hQi hRn).join (hQa.of_card hQi hRo)))
private abbrev hWn:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hRp:hWn 1350000 1429955 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xe5fe0a51c74380a7df18257470baaf8156466366cec2860159f12ef1600f1d5a040d7db18055c80fc577f5d0e533f58a9860154df7f1bdfaadb2f1992f3a18054c483ca97e05b6482341f28701515b2f36df560ba5efc6b8b1c053e913d2b7c4a1a8d8791b447014cf9a) Kq
private theorem hRq:hWn 1429955 1534975 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xc756329a53a7ef346e1865daffb28b8ba1a18b329a504619742d1cc7e2a77d8b74f744c1865c66934458962a6f069e40a06116e7bfd35620a686b2523bf81845ad76b5e986c47f8e218fe3c61167cd4dcc6157217fe022896182590f3b83d83f808abfac90c060960ac8) Kq
private theorem hRr:hWn 1534975 1571094 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xbe8e407b9503ad48cf1485fe456fe18fb2d1c273ea6285217e7c2c0663d6e1d2b9e8ca81485f679b0478f14e299fd963a06217cd94c2963b16bad47418db1885f050b0b78e5e316515a66486197b0d5c41637975966b5dce41865e783f1598d5cfdda55068186197889a) Kq
private theorem hRs:hWn 1571094 1590001 5 5:=
 shortAgreeF (xs:=hWN 69470 870 59 13 6 4 0xaaddf92994b68fbff6c8521842f002e9b91d8217e052f1885218405502eff912d5f802d86534521824ee02f59909788d555ef14852180c92) Kq
private theorem hRM:hQa 890 8 7 6 1350000 1590001 5 5:=
 (((hQa.of_card hQi hRp).join (hQa.of_card hQi hRq)).join ((hQa.of_card hQi hRr).join (hQa.of_card hQi hRs)))
private abbrev hWo:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hRt:hWo 1350000 1446394 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 14 0 8 0x7fdf08366afd6ae27d0c12c23f2f70e0aefd123b693c71805763d6070c0be0b096511486300ad323415380640784c4d666060157938835afed9cf643f3d1c8c02aa257078dfa9b44f71de3e018054c48211fbf1687ea31fac44380a8e75c4497c616455a32bda47014d4bf) Kq
private theorem hRu:hWo 1446394 1534975 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xd05632a113ad6ea3bd1865daffb91d8c3bacac943cce861175c40e81e2d7cfe9f8e05921845ce67ba478a6ff25b6302ad86117136ddb16258ef4303a08111845b9f1fae18823412f076055c6096b5e4ed261babbe383350ac1825a1007f69857e1e513e2be7c60964afd) Kq
private theorem hRv:hWo 1534975 1569501 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xc4163fe2ea7a99e6a81465fcb7317d8fad4193c121cc85197e6b0c8de3cd058ab1326c41465f4cdb2c58ee49785cdac1e86197c621ceae39eee68dd081eb1865ed6d34638e2bf47abfed7d46197a930d52636fbba3b383b131865e62036778d44fa6ec8b39906197856d) Kq
private theorem hRw:hWo 1569501 1590001 6 6:=
 shortAgreeF (xs:=hWN 69470 870 59 13 6 5 0x96d719288bef8842b144521842f002e5191dd54f970a2690521840a402f259146d11290851405218289402fd990c544a5be92e8052181330034c3905241b7311cf3451980213) Kq
private theorem hRN:hQa 890 8 7 6 1350000 1590001 6 6:=
 (((hQa.of_card hQi hRt).join (hQa.of_card hQi hRu)).join ((hQa.of_card hQi hRv).join (hQa.of_card hQi hRw)))
private abbrev hWp:=hQb 890 8 7 69478 26002 26002 26002 7 7 451542 870 261433426459530691689
private theorem hRx:hWp 1350000 1476826 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 14 0 8 0x8abf0df13bcc4b60868c12d11b30e9615bf7e3a1e1ea61805923ea271c1f090872995104300b048dc93782480d8d9ba23886015c93c94cf01d1e04534ad8a0c02b20eb20f5fee17c2a4eb15a17e5577f658dbf4cfe685dc0b042fca98904fe37d7aa56990688386f950474) Kq
private theorem hRy:hWp 1476826 1547868 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 14 0 8 0x682b1bd841c0f7623e8c32f3cb6c58636533448eae29d1865e3f056c0c696cf23438359a30cbbf88be258c9b3d582fab0f861176bfe732b1718b6b7b043a10c22e7e76ff3e2a93d4c19a65821825c71ae041c4c9ff4166eca5c304b78d1416788622bf95e987a86096c0bc) Kq
private theorem hRz:hWp 1547868 1575853 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 13 0 8 0xf2ce420d779560396e146602eb3cc390304ccf86cef585197fe1bf35e3fb73c73aaf2341465fcd03cf18f7db99a74741a85197e104f4063cbba3baabfa511465f502fd1b8ee8510036bd5686117c870e6c63b4a3dbfa304851865f10ab74b8e6b638840d17246197b2e2) Kq
private theorem hRD:hWp 1575853 1590001 7 7:=
 shortAgreeF (xs:=hWN 69470 870 59 13 5 4 0xf800324fecf558bb2468a43085e00e2ee472ee72a2f6e8f14660fda81e41c8a59df5b56a65428cc160d03c9d90e2f8113f0f8f851981aef) Kq
private theorem hRO:hQa 890 8 7 6 1350000 1590001 7 7:=
 (((hQa.of_card hQi hRx).join (hQa.of_card hQi hRy)).join ((hQa.of_card hQi hRz).join (hQa.of_card hQi hRD)))
private theorem hQ6:hQa 890 8 7 6 1350000 1590001 0 7:=
 (((hRF.stack hRG).stack (hRI.stack hRJ)).stack ((hRK.stack hRM).stack (hRN.stack hRO)))
end
section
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
open bgm adH
theorem Trace.hVM{M Q:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hM:M≤890)(hm:D.natDegree≤M)
  (hp:hQa M H.totalDegree (Raw.index H) Q i j 0 (Raw.index H))
  (hw:aab.width (toE H)≤Q)
  (hi:i≤altitude (131071+D.natDegree) H)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=aTr H
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp D.natDegree (altitude d H) (aTw H-H.totalDegree) hM hm
   (aFu d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 obtain⟨r,hr,hs⟩:=p.abd _ (a5D hh hu) hw
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh8 hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact bh9 hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
/-- At full width, a surviving monomial has three factors in the last two coordinates. -/
private theorem hWI(hu:Raw.index H=7)(hw:aab.width (toE H)=7):
  adH.aeA H=3:=by
 refine le_antisymm (hWH hu.le) ?_
 by_contra! hl
 have hp:adH.aeA (toE H)≤2:=by rw[hNr.bhX];omega
 have ht:aab.width (toE H)≤6:=by
  refine Finset.sup_le fun x hx=> ?_
  have hv:Finsupp.weight aag.tag x≤2:=
   (abk.agR.agZ aag.tag (toE H) _ hx).trans hp
  rw[aag.aem] at hv
  change aab.tail x≤6
  rw[aab.aen]
  omega
 omega
theorem Trace.hVL(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hb:H.totalDegree=8)(hu:Raw.index H=7):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 have hi:1048568≤altitude d H:=by
  have hp:=aFu d hh.prime.ne_zero
  rw[hb] at hp
  exact(Nat.mul_le_mul_right 8 (Nat.le_add_right 131071 D.natDegree)).trans hp
 have hj:altitude d H<2674141:=by rw[hb,hu] at hL;omega
 have hf:Raw.index H≤12:=by omega
 have hq:aab.width (toE H)≤7:=
  (aab.ahg (toE H)).trans (hh.full.index.le.trans hu.le)
 rcases lt_or_ge (altitude d H) 1350000 with he|hl
 · refine τ.hVM g hh hf (M:=890) Dp τ.short ?_ hq hi he
   rw[hb,hu]
   exact hQw
 rcases lt_or_ge (altitude d H) 1590001 with hr|he
 · by_cases hm:D.natDegree≤560
   · refine τ.hVM g hh hf (M:=560) Dp hm ?_ hq hl hr
     rw[hb,hu]
     exact hVi
   by_cases hw:aab.width (toE H)≤6
   · refine τ.hVM g hh hf (M:=890) Dp τ.short ?_ hw hl hr
     rw[hb,hu]
     exact hQ6
   have amP:aab.width (toE H)=7:=by omega
   let v:=aTw H-H.totalDegree
   have hs:aTw H=H.totalDegree+v:=(Nat.add_sub_of_le (aTr H).1).symm
   have hv:v≤7:=by have:=(aTr H).2;omega
   have hhigh:560<D.natDegree:=by omega
   by_cases ht:bgm.bgp H≤1
   · exact τ.f0r g hh hhigh hb hu ht amP hs hv hl hr
   have he:bgm.bgp H≤2:=by
    refine Finset.sup_le fun x hx=> ?_
    have hx':adI.ord x≤Raw.index H:=
     Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw[bgm.aem]
    rw[ad8] at hx'
    omega
   exact τ.f17 g hh hhigh hb hu (by omega) (hWI hu amP) hs hv hl hr
 refine τ.hVM g hh hf (M:=890) Dp τ.short ?_ hq he hj
 rw[hb,hu]
 exact hRP
end
end aaa.aap
end
end
end
