import ProximityPrize.SubmissionLower.Coupon18
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset Biv
def due(u:ℕ):=if u=3 then 10688737772123832 else if u=4 then 51309319695991200 else aPB 47
end aaa.aaq
end
end
section
-- TwinMeter
section uFT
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
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
variable{A U M L:ℕ}
def uFX(a w m:ℕ):=cost a w w m
def uFW(H:ahI k)(a w d n m:ℕ)(α β:k):=
 finrank k ((awu k a w w d n).map
  (aIr H α β (a-H.totalDegree) (w-Raw.index H) m))
theorem uFY(h₂:(∑i,uFW H a w d n (r₀ i) (pin i) (msg i))+aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<aFJ a w w d n):
  ∃F∈awu k a w w d n,¬H∣F∧ ∀i,∃G,aGg (pin i)^(r₀ i) ∣
   aHn (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈awu k a w w d n,(∀i,f i F=0)→F∈auB H a w d n:=by
  intro F hF hh
  apply aKw hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=aIt.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w w d n) (W:=auB H a w d n)
  (P:=T) f he
 rw[aGy] at ht
 apply h₂.not_ge
 exact ht.trans (Nat.add_le_add le_rfl (aKT ..))
theorem uhN(hs:(∑i,uFX a w (r₀ i))<aFJ a w w d n):
  ∃F∈awu k a w w d n,F≠0∧ ∀i,aGg (pin i)^(r₀ i)∣aHn (pin i) (msg i) F:=by
 by_contra! hx
 have ht:=aHb (P:=fun i=>Image (pin i) (r₀ i)) (V:=awu k a w w d n)
  (W:=(⊥ : Submodule k (ahI k))) (fun i=>aFD (pin i) (msg i) (r₀ i))
  (by
   intro F hF he
   rw[Submodule.mem_bot]
   by_contra hn
   obtain⟨i,hi⟩:=hx F hF hn
   exact hi (aFE.mp (LinearMap.mem_ker.mpr (he i))))
 rw[aGy,finrank_bot,add_zero] at ht
 apply hs.not_ge
 refine ht.trans (sum_le_sum fun i _=> ?_)
 exact(Submodule.finrank_mono (show _≤aGW (pin i) (msg i) a w w (r₀ i)
  from Submodule.map_mono aGw)).trans (aHs ..)
structure uFT(b u a w m e A U M r p q δ:ℕ):Prop where
 degree:b≤a
 width:u≤w
 amB:∃n,m≤n∧Balanced (a-b) (w-u) n
 alZ:∀j≤b+u,p*uFX a w (m-e*j)+q*uFX A U (M-r*j)
  ≤ δ+p*uFX (a-b) (w-u) (m-(e+1)*j)
def uFS(d L b u a w m e A U M r p q δ:ℕ):=
 let n:=ajr d L m e
 262144*δ+p*aFJ (a-b) (w-u) (w-u) d (n-L)
  < p*aFJ a w w d n+q*aFJ A U U d (M*178276-r*L)
theorem uFT.cover{μ:ι→ℕ}
  (h:uFT H.totalDegree (Raw.index H) a w m e A U M r p q δ)
  (hh:Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:uFS d (altitude d H) H.totalDegree (Raw.index H) a w m e A U M r p q δ):
  (∃F∈awu k a w w d (ajr d (altitude d H) m e),
   ¬ H∣F∧aKr pin msg (fun i=>m-e*μ i) H F) ∨
  (∃F∈awu k A U U d (M*178276-r*altitude d H),F≠0 ∧
   ∀i,aGg (pin i)^(M-r*μ i)∣aHn (pin i) (msg i) F):=by
 let n:=ajr d (altitude d H) m e
 let rankCost (i:ι):=uFW H a w d n (m-e*μ i) (pin i) (msg i)
 let rightCost (i:ι):=uFX A U (M-r*μ i)
 have hb:p*(∑i,rankCost i)+q*(∑i,rightCost i)≤262144*δ:=by
  rw[mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun i _=> ?_
  obtain⟨t,ht,hbal⟩:=h.amB
  have hr:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
   h.degree h.width (hp i) hbal (show m-e*μ i-μ i≤t by omega)
   (awu k a w w d n) aGw
  have hl:=h.alZ _ (aHV hh (hp i).divides)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  have hx:=(Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
  rw[mul_add,add_right_comm] at hx
  exact Nat.le_of_add_le_add_right hx
 by_cases he:(∑i,rightCost i)<aFJ A U U d (M*178276-r*altitude d H)
 · exact Or.inr (uhN (r₀:=fun i=>M-r*μ i) he)
 left
 apply uFY (r₀:=fun i=>m-e*μ i)
 by_contra! hn
 have ht:=Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
 rw[mul_add,add_right_comm] at ht
 exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))
end aaa.adI
end
end uFT
section TwinSeed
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
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{A U M L:ℕ}
def uFU(L b u n A U:ℕ):=
 ∃a w m e M r p q δ,0<r ∧
  uFT b u a w m e A U M r p q δ ∧
  uFS 131961 L b u a w m e A U M r p q δ ∧
  Below b u (a+b) (w+u) n∧M≤186
structure aVN(b u n A U:ℕ):Prop where
 reduced:A+b≤251∧U+u≤109
 aTs:Below b u (251+b) (109+u) n
 uFV:∀L,131961*b≤L→ L≤(b+u)*178276→uFU L b u n A U
theorem aVN.seed(src:Source ρ fam R E)(h:Rich fam jets R H n)
  (fit:ajh fam 131961)(s:aVN H.totalDegree (Raw.index H) n A U):
  ∃F:ahI k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 131961 H
 · exact False.elim (s.aTs.sound.not_ge (aTt h src ht le_rfl fit).le)
 obtain⟨a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩:=
  s.uFV _ (aFu _ h.prime.ne_zero) (le_of_not_ge ht)
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 rcases hm.cover h.toAtom hμ IRSProfile.card_index hg with
  ⟨F,hF,hn,he⟩|⟨F,hF,h0,hg⟩
 · exfalso
   obtain⟨table⟩:=src.table
   have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
   obtain⟨x,hx⟩:=support_nonempty.mpr hf
   have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
   obtain⟨hb₀,hh⟩:=(aGA hp).mp hF
   refine hb.sound.not_ge (aTn h table.toSetup hb₀ hn ?_).le
   intro z hz h₁ h₂
   obtain⟨s,hc,hs⟩:=aTj ρ fam hz
   exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
    hs hc hμ he h₁ h₂ hh
 obtain⟨x,hx⟩:=support_nonempty.mpr h0
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨ha,hh⟩:=(aGA hp).mp hF
 obtain⟨ht,hu⟩:=aF7.mp ha
 have hH:=h.prime.ne_zero
 have hx (j:ℕ):altitude 131961 (H^j*F)=j*altitude 131961 H+altitude 131961 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,aFy hH (mul_ne_zero (pow_ne_zero _ hH) h0),
    ih,Nat.succ_mul]
   omega
 have hf:altitude 131961 (H^r*F)<M*178276:=by
  rw[hx]
  omega
 have hk:altitude 131961 (H*F)<M*178276:=by
  rw[aFy hH h0]
  have:=Nat.mul_le_mul_right (altitude 131961 H) (show 1≤r from hr)
  omega
 have had:accepts (aSW ρ) (word ρ fam) M (H^r*F):=by
  intro i
  rw[map_mul,map_pow]
  refine(pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw[mul_comm (μ i)];omega)).trans ?_
  rw[pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
 refine⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
 · rw[totalDegree_mul_of_isDomain hH h0]
   have:=s.reduced.1
   omega
 · rw[aGc hH h0]
   have:=s.reduced.2
   omega
 intro z hz
 have hv:eval (jets z) (toE (H^r*F))=0:=by
  rw[←aeval_eq_eval,←afF]
  exact bfg (j:=0) (g:=46315) hz (fit z hz) (by decide)
   (by rw[mul_zero,add_zero];exact hf) had
 rw[map_mul,map_pow,eval_mul,eval_pow] at hv
 rw[map_mul,eval_mul]
 rcases mul_eq_zero.mp hv with h|h
 · rw[eq_zero_of_pow_eq_zero h,zero_mul]
 · rw[h,mul_zero]
theorem a6n{S:ahI k}(hr:Seed fam jets R)(g:Setup fam jets)
  (h:Rich fam jets S H n)(hb:Below H.totalDegree (Raw.index H)
   (251+H.totalDegree) (109+Raw.index H) n):H∣R:=by
 by_contra hn
 refine hb.sound.not_ge (aTn h g (aF7.mpr ⟨hr.degree,hr.order⟩) hn ?_).le
 intro z hz _ _
 exact aK2.mp (hr.afN z hz)
end aaa.adI
end
end TwinSeed
end
section
-- TwinProof
section TwinProof
noncomputable section
namespace aaa.Biv
open Finset adI
variable{a b c d e f g h i j l m n p q r s t u v w A U M L δ r₁:ℕ}
theorem aTx.mul(h:aTx p q a b c)(v:ℕ):
  aTx p q (v*a) (v*b) (v*c):=by
 unfold aTx at *
 rw[mul_left_comm,mul_left_comm p,mul_left_comm q,←mul_add]
 exact Nat.mul_le_mul_left v h
def uF0(d L b u a w m e A U M r₁ p q δ:ℕ):=
 let n:=ajr d L m e
 262144*δ+p*aFJ (a-b) (w-u) (w-u) d (n-L)
  +p*(d*aFP a w)+q*(d*aFP A U)
  < p*(n*aHc a w)+q*((M*178276-r₁*L)*aHc A U)
theorem uF0.sound(hx:uF0 d L b u a w m e A U M r₁ p q δ):
  uFS d L b u a w m e A U M r₁ p q δ:=by
 have hx':=hx.trans_le (Nat.add_le_add
  (Nat.mul_le_mul_left p (aGm a w d (ajr d L m e)))
  (Nat.mul_le_mul_left q (aGm A U d (M*178276-r₁*L))))
 rw[mul_add,mul_add q] at hx'
 unfold uFS
 dsimp only
 omega
theorem uFZ(h₁:uF0 d i b u a w m e A U M r₁ p q δ)
  (h₂:uF0 d l b u a w m e A U M r₁ p q δ)(h₃:Biv.allowed d l m e)
  (hf:r₁*l≤M*178276)(hi:i≤j)(hl:j≤l):
  uFS d j b u a w m e A U M r₁ p q δ:=by
 obtain⟨r,s,hr,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.aEO (aTy.fixed r s d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hy:=(aTy.fixed r s _).sub (hg.scale r₁)
  ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
 have hc:=((((aTy.fixed r s (262144*δ)).below.add
  ((he.aFJ (a-b) (w-u) d).mul p)).add
  (aTy.fixed r s (p*(d*aFP a w))).below).add
  (aTy.fixed r s (q*(d*aFP A U))).below)
 have hd:=((hx.right (aHc a w)).scale p).add ((hy.right (aHc A U)).scale q)
 exact uF0.sound (hc.strict hd hr h₁ h₂)
def jq0(d L b u a w m e A U M r₁ p q δ:ℕ):=
 let n:=ajr d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧U≤A∧d*(w-u)≤n-L ∧
  262144*δ+p*aSB (a-b) (w-u) d (n-L)
   +p*(d*aFQ a w)+q*(d*aFQ A U)
   < p*(n*aiJ a w)+q*((M*178276-r₁*L)*aiJ A U))
theorem jq0.sound(h₀:jq0 d L b u a w m e A U M r₁ p q δ=true):
  uF0 d L b u a w m e A U M r₁ p q δ:=by
 simp only[jq0,decide_eq_true_eq] at h₀
 obtain⟨hd,ha,ht,hU,hw,he⟩:=h₀
 unfold uF0
 dsimp only
 rw[aSC hd ht hw,aFR ha,aGo ha,aFR hU,aGo hU]
 exact he
def ihT(b u a w m e A U M r₁ p q δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧U≤A) &&
  hot (a-b) (w-u) m &&
  aaq.check (fun j=>decide (p*aFL a w (m-e*j)+q*aFL A U (M-r₁*j) ≤
   δ+p*aFL (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem ihT.sound(h:ihT b u a w m e A U M r₁ p q δ=true):
  uFT b u a w m e A U M r₁ p q δ:=by
 simp only[ihT,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht,hU⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,aTE ht hg,fun j h=> ?_⟩
 unfold uFX
 rw[aFM hw,aFM ht,aFM hU]
 exact of_decide_eq_true (aaq.checked hj (Nat.lt_succ_of_le h))
structure aVO where
 high:ℕ
 degree:ℕ
 width:ℕ
 depth:ℕ
 charge:ℕ
 cover:ℕ
 agW:ℕ
 first:ℕ
 second:ℕ
 aav:ℕ
def aVO.test(b u n A U i:ℕ)(x:aVO):=
 let d:=131961
 let a:=x.degree
 let w:=x.width
 let m:=x.depth
 let e:=x.charge
 let j:=x.high
 let M:=x.cover
 let r₁:=x.agW
 let p:=x.first
 let q:=x.second
 let δ:=x.aav
 decide (e*(j+178276-d)+j≤ m*178276∧0<r₁∧r₁*j≤M*178276∧M≤186 ∧
  aaq.Below b u (a+b) (w+u) n) &&
  jq0 d i b u a w m e A U M r₁ p q δ &&
  jq0 d j b u a w m e A U M r₁ p q δ && ihT b u a w m e A U M r₁ p q δ
theorem aVO.sound{x:aVO}(h:x.test b u n A U i=true)
  (hi:i≤L)(hl:L≤x.high):uFU L b u n A U:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨he,hr,hf,hm,hb⟩,h₁⟩,h₂⟩,hc⟩:=h
 exact⟨_,_,_,_,_,_,_,_,_,hr,ihT.sound hc,
  uFZ (jq0.sound h₁) (jq0.sound h₂) ⟨by decide,he⟩ hf hi hl,hb,hm⟩
def jq4(b u n A U:ℕ):ℕ→ List aVO→Bool
 | i,[]=>decide ((b+u)*178276< i)
 | i,x::xs=>x.test b u n A U i && jq4 b u n A U (x.high+1) xs
theorem jq4.sound{xs:List aVO}(h:jq4 b u n A U i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178276):uFU L b u n A U:=by
 induction xs generalizing i with
 | nil=>
  rw[jq4,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[jq4,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)
def aWd(b u n A U:ℕ)(xs:List aVO):=
 decide ((A+b≤251∧U+u≤109)∧aaq.Below b u (251+b) (109+u) n) &&
  jq4 b u n A U (131961*b) xs
theorem aWd.sound{xs:List aVO}(h:aWd b u n A U xs=true):
  aVN b u n A U:=by
 rw[aWd,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨h.1.1,h.1.2,fun _ hi hl=>jq4.sound h.2 hi hl⟩
end aaa.Biv
end
end TwinProof
end
section
-- TrimFocus
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open aaq
variable{A U:ℕ}
theorem Seed.uFz(h:Seed f y R)(g:Setup f y)(hd:D∣R)
  (hu₀:index R≤U+index D)
  (hl:251+W.agx U<(adu f y D).card):
  ∃H,aPg f y R D H W:=by
 obtain⟨F,rfl⟩:=hd
 have hn:=h.ne
 have ht:=right_ne_zero_of_mul hn
 have hx:aPx y (adu f y D) F=adu f y D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hd⟩:=mem_filter.mp hz
  have he:=h.afN z hz
  rw[map_mul,map_mul] at he
  exact(mul_eq_zero.mp he).resolve_left hd
 have hb:=(aFU hn (dvd_mul_left F D)).trans h.degree
 have hi:=hu₀
 rw[aGc (left_ne_zero_of_mul hn) ht] at hi
 have hu:=W.aE6 (show index F≤U by omega)
 by_contra! hh
 have ht':∀H,Atom F H→(aPx y (adu f y D) H).card≤W.agx (index H):=by
  intro H hH
  apply le_of_not_gt
  intro he
  exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
   mul_dvd_mul_left _ hH.divides,he⟩
 have hm:=aNp (T:=adu f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
 rw[hx] at hm
 exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))
theorem Seed.aXB(h:Seed f y R)(g:Setup f y)(hd:D∣R)
  (hu:index R≤U+index D)
  (hl:(akt f y D).card+251+W.agx U<target):
  ∃H,aPg f y R D H W:=by
 apply h.uFz g hd hu
 have he:=aPW f y D
 rw[←h.count] at he
 unfold target at hl
 omega
theorem aPg.a4z(h:aPg f y R D H W)(g:Concrete k f y)(hr:Seed f y R)(hw:Trimmed W A U)
  (hA:R.totalDegree≤aSH W A+D.totalDegree)
  (hU:index R≤aSI W U+index D)
  (hd:asc f y R D W):
  Rich f y R H (W.agx (index H))∧H.totalDegree≤W.limit (index H):=by
 have hx:=(aFU hr.ne h.joint).trans hr.degree
 have ht:=(aGa hr.ne h.joint).trans hr.order
 have hn:=ne_zero_of_dvd_ne_zero hr.ne hd.divides
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
 rw[aGc hn h.prime.ne_zero] at ht
 have hb:=hd.aE7.degree
 have hu:=hd.aE7.index
 rw[ajn] at hb
 rw[ajo] at hu
 have h₁:=(aFU hr.ne h.joint).trans hA
 have h₂:=(aGa hr.ne h.joint).trans hU
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
 rw[aGc hn h.prime.ne_zero] at h₂
 obtain⟨hf,ha,_⟩:=hw.aSF.focus g h.aPw hd.aE7
  (fun _ hx=>(aPS.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤251;omega) (by change index H+W.t≤109;omega)
  (h.toAtom.box hr) (by decide) h.aaS.le (by omega)
 have hl:H.totalDegree≤W.limit (index H):=by
  by_contra! hl
  have hp:0<W.agx (index H):=hw.aSF.positive h.positive
  exact h.aaS.not_ge (hf.aEm g hd.aE7
   (fun _ hx=>(aPS.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
   (hw.charge _ _ hf.low h.aPw.aCp (by omega) (by omega) hl)).le
 have he:=aPU f y D H
 exact⟨⟨h.toAtom,⟨⟨h.aHq,filter_subset _ _,hf.nonempty.mono he,
  fun _ hz=>(mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
  h.aaS.trans_le (card_le_card he)⟩,hl⟩
theorem aPg.a4F{k':K →+* k}(h:aPg f (adI.ajD E k' f) S D H W)
  (hr:Seed f (adI.ajD E k' f) R)(hd:D∣R)
  (g:Setup f (adI.ajD E k' f))
  (h':Rich f (adI.ajD E k' f) S H n)
  (hb:Below H.totalDegree (index H) (251+H.totalDegree) (109+index H) n)
  [CharP k 2130706433]:aPg f (adI.ajD E k' f) R D H W:=by
 have ha:=adI.a6n hr g h' hb
 refine⟨⟨h.prime,ha,h.positive⟩,?_,h.aaS⟩
 have hn:¬ H∣D:=by
  intro hh
  obtain⟨x,hx⟩:=h.aPw.nonempty
  have ht:=aPS.mp hx
  apply ht.1.2
  obtain⟨T,rfl⟩:=hh
  rw[map_mul,map_mul,ht.2,zero_mul]
 obtain⟨F,rfl⟩:=hd
 exact mul_dvd_mul_left D ((h.prime.dvd_or_dvd ha).resolve_left hn)
end aaa.Raw
end
end
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
def a4B(V:aEl):=V.aEg∧aEO V (fun e v=>decide (aPo e v (V.agx v) true))=true
structure a4y(b u floor:ℕ) where
 degree:ℕ
 weight:ℕ
 aas:ℕ
 proof:aap.a4x b u floor degree weight aas ∨
  adI.a4w 131961 b u floor degree weight aas
def a4D{b u floor:ℕ}(xs:List (a4y b u floor))(e v p:ℕ):=
 xs.any fun x=>decide (x.degree=e∧x.weight=v∧x.aas≤p)
def a4G(W V:aEl)(b u n floor e v:ℕ):=
 let burden:=n+251+V.agx (109-u-v)
 let m:=target-burden-1
 decide (aPo e v (W.agx v) true ∨
  (V.r≤b+e∧V.t≤u+v∧aPe b u floor V.z∧aPe e v (W.agx v) V.z ∧
   burden<target ∧
   (aPo e v m true∨(v≤4∧e≤27∧due v≤ m) ∨
    (priority b u<priority e v∧primary.agx v≤ m) ∨
    (e=b∧v=u∧n≤m) ∨
    (v=6∧2≤e∧e≤5∧aaP e v≤m))))
def a4E(W:aEl)(A U:ℕ)(next:ℕ→ℕ→aEl)
  (b u n floor:ℕ)(xs:List (a4y b u floor)):=
 decide (W.r≤b∧W.t≤u∧aPe b u floor W.z ∧
   n+251+W.agx (if U=0 then 109-u else U)<target) &&
  aEO W (fun e v=>
   decide (v≤12∧e≤aSA.limit v∧(A=0∨Below e v (251+e) (109+v) (W.agx v))) &&
    (a4D xs e v (W.agx v) || a4G W (next e v) b u n floor e v))
def Support(b u floor A U:ℕ):=
 (A=0∧U=0)∨(0<A∧0<U∧ ∃s,s≤floor∧adI.aVN b u s A U)
structure a4v(b u n floor:ℕ):Prop where
 ready:∃(W:aEl) (A U:ℕ) (xs:List (a4y b u floor)) (next:ℕ→ℕ→aEl),
  Support b u floor A U∧Trimmed W A U∧(∀e v,a4B (next e v)) ∧
   a4E W A U next b u n floor xs=true
end aaa.aaq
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
variable{G:ahI k}{η:I→ℕ}{V:Submodule k (ahJ k)}
theorem a4H(τ:Trace ρ fam D S)(src:Source ρ fam R E)
  (h:Rich fam jets R H n)(g:Rich fam jets R G p)(hc:IsRelPrime (toE H) (toE G))
  {xs:List (a4y H.totalDegree (Raw.index H) n)}
  (he:a4D xs G.totalDegree (Raw.index G) p=true):False:=by
 obtain⟨x,_,hx⟩:=List.any_eq_true.mp he
 obtain⟨b,u,m,hp⟩:=x
 change decide (b=G.totalDegree∧u=Raw.index G∧m≤p)=true at hx
 obtain⟨rfl,rfl,hm⟩:=of_decide_eq_true hx
 have hg:Rich fam jets R G m:=⟨g.toAtom,g.full,hm.trans_lt g.aaS⟩
 rcases hp with hp|hp
 · let d:=131071+D.natDegree
   have hd:d≤131961:=(Nat.add_le_add_left τ.wide 131071).trans (by decide)
   by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude d H
   · exact hp.1.sound.not_ge (aTt h src ht hd τ.fits).le
   by_cases ht':(G.totalDegree+Raw.index G)*178276≤altitude d G
   · exact hp.2.1.sound.not_ge (aTt hg src ht' hd τ.fits).le
   obtain⟨q⟩:=src.table
   apply τ.joint h hg hc q
   apply hp.2.2 _ _ τ.wide
   · rw[mul_add]
     exact Nat.add_le_add (aFu _ h.prime.ne_zero)
      (aFu _ g.prime.ne_zero)
   · have hlt:=Nat.add_lt_add (lt_of_not_ge ht) (lt_of_not_ge ht')
     rw[←Nat.add_mul] at hlt
     rw[show H.totalDegree+G.totalDegree+(Raw.index H+Raw.index G) =
       H.totalDegree+Raw.index H+(G.totalDegree+Raw.index G) by omega]
     exact hlt
 have hf:adI.ajh fam 131961:=
  fun z hz=>(τ.fits z hz).trans ((Nat.add_le_add_left τ.wide 131071).trans (by decide))
 exact a4C src h hg hc hp le_rfl hf
end aaa.aap
end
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
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{W:aEl}{A U floor:ℕ}
theorem a4A(src:Source ρ fam R E)(fit:ajh fam 131961)
  (h:Rich fam jets R H floor)(hn:(akt fam jets H).card≤n)
  (hs:Support H.totalDegree (Raw.index H) floor A U)(hw:Trimmed W A U)
  (h₁:W.r≤H.totalDegree)(h₂:W.t≤Raw.index H)
  (h₃:aPe H.totalDegree (Raw.index H) floor W.z)
  (h₄:n+251+W.agx (if U=0 then 109-Raw.index H else U)<target)
  (hb:∀e v,possible W e v→ A=0∨Below e v (251+e) (109+v) (W.agx v)):
  ∃G,aPg fam jets R H G W∧Rich fam jets R G (W.agx (Raw.index G)) ∧
   G.totalDegree≤W.limit (Raw.index G):=by
 obtain⟨q⟩:=src.table
 rcases hs with ⟨rfl,rfl⟩|⟨hA,hU,s,hs,aXv⟩
 · rw[ite_eq_left rfl] at h₄
   obtain⟨G,hG⟩:=src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 251) _) h₄)
   exact⟨G,hG,hG.focus q src.seed hw.checked (h.aK5 q.toSetup h₁ h₂ h₃.sound)⟩
 rw[ite_eq_right (Nat.ne_of_gt hU)] at h₄
 have hr:Rich fam jets R H s:=⟨h.toAtom,h.full,hs.trans_lt h.aaS⟩
 obtain⟨F,hF,hbF,huF⟩:=aXv.seed src hr fit
 have hnF:=right_ne_zero_of_mul hF.ne
 have hx:(H*F).totalDegree≤A+H.totalDegree:=by
  rw[totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
  exact Nat.add_le_add_right hbF _
 have hy:Raw.index (H*F)≤U+Raw.index H:=by
  rw[aGc h.prime.ne_zero hnF,add_comm]
  exact Nat.add_le_add_right huF _
 have h':Rich fam jets (H*F) H floor:=
  ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.aaS⟩
 obtain⟨G,hG⟩:=hF.aXB q.toSetup h'.divides hy
  (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 251) _) h₄)
 obtain⟨hg,hk⟩:=hG.a4z q hF hw
  (by rw[aSH,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
  (by rw[aSI,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
  (h'.aK5 q.toSetup h₁ h₂ h₃.sound)
 have hl:=(hb _ _ (hg.possible hF hk)).resolve_left (Nat.ne_of_gt hA)
 have ret:=hG.a4F src.seed h.divides q.toSetup hg hl
 exact⟨G,ret,⟨ret.toAtom,hg.full,hg.aaS⟩,hk⟩
end aaa.adI
end
end
section
section Arc181
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open aaq
theorem Seed.a6p(hr:Seed f y R)(g:Concrete k f y)
  (hit:∃H,aPg f y R 1 H primary∧(index H≤12∧H.totalDegree≤aSA.limit (index H))):
  ∃H,Rich f y R H (primary.agx (index H))∧possible aSA H.totalDegree (index H) ∧
   index H≤12∧aVM f y R H:=by
 classical
 let grade:=fun (G:MvPolynomial Coord (Polynomial k))=>priority G.totalDegree (index G)
 let s:=(range 16380).filter fun n=> ∃H,aPg f y R 1 H primary∧(index H≤12∧H.totalDegree≤aSA.limit (index H))∧grade H=n
 have inside {G} (h:aPg f y R 1 G primary) (hl:(index G≤12∧G.totalDegree≤aSA.limit (index G))):grade G∈s:=by
  refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,hl,rfl⟩
  have:=h.toAtom.degree hr
  unfold grade priority
  omega
 obtain⟨J,hJ,hj⟩:=hit
 have hs:s.Nonempty:=⟨_,inside hJ hj⟩
 obtain⟨A,hA,hp,ha⟩:=(mem_filter.mp (max'_mem s hs)).2
 let a6o:=(range (f.aaR.card+1)).filter fun c=>
  ∃G,Atom R G∧G.totalDegree=A.totalDegree∧index G=index A∧(akt f y G).card=c
 have belongs {G} (hG:Atom R G) (hd:G.totalDegree=A.totalDegree)
   (hu:index G=index A):(akt f y G).card∈a6o:=by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),G,hG,hd,hu,rfl⟩
  exact card_le_card (filter_subset _ _)
 have hnonempty:a6o.Nonempty:=⟨_,belongs hA.toAtom rfl rfl⟩
 obtain⟨H,hH₀,hb,hu,hm⟩:=(mem_filter.mp (max'_mem a6o hnonempty)).2
 have hi:index H≤12∧H.totalDegree≤aSA.limit (index H):=by rwa[hu,hb]
 have hH:aPg f y R 1 H primary:=by
  refine⟨hH₀,by simpa using hH₀.divides,?_⟩
  rw[aPT,hu,hm]
  have hh:=hA.aaS
  rw[aPT] at hh
  exact hh.trans_le (le_max' a6o _ (belongs hA.toAtom rfl rfl))
 have hh:aVM f y R H:=by
  constructor
  · intro G hG hgg hlt
    by_contra! h
    have hg:aPg f y R 1 G primary:=⟨hG,by simpa using hG.divides,by rwa[aPT]⟩
    rw[hb,hu] at hlt
    exact hlt.not_ge ((le_max' s _ (inside hg hgg)).trans ha.ge)
  · intro G hG hd hw
    rw[hm]
    exact le_max' a6o _ (belongs hG (hd.trans hb) (hw.trans hu))
 obtain⟨h₁,_⟩:=(show aPg f y R 1 H aSE from ⟨hH.toAtom,hH.joint,
  (by change 2000*index H*1000000000000≤2360*index H*1000000000000;omega:aSE.agx (index H)≤primary.agx (index H)).trans_lt hH.aaS⟩).focus g hr
  aSv.valid (asc.one _ _ _ rfl rfl)
 exact⟨H,⟨h₁.toAtom,h₁.full,by rw[←aPT];exact hH.aaS⟩,h₁.possible (W:=aSA) hr hi.2,hi.1,hh⟩
end aaa.Raw
end
end
end Arc181
section BillAdvance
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
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{D:Polynomial k}{S:aab.ajz k}
theorem advance{floor:ℕ}(src:Source ρ fam R E)(fit:ajh fam 131961)
  (τ:aap.Trace ρ fam D S)
  (h:Rich fam jets R H floor)(pick:aVM fam jets R H)
  (a4b:∀{G:ahI k}{n:ℕ},Rich fam jets R G n→Raw.index G≤4 →
   G.totalDegree≤30→(akt fam jets G).card≤due (Raw.index G))
  (six:∀{G:ahI k}{n:ℕ},Rich fam jets R G n→Raw.index G=6 →
   2≤G.totalDegree→G.totalDegree≤5 →
   (akt fam jets G).card≤aaP G.totalDegree (Raw.index G))
  (aav:a4v H.totalDegree (Raw.index H) n floor):
  Rich fam jets R H n:=by
 obtain⟨q⟩:=src.table
 obtain⟨W,A,U,xs,next,hs,hw,hv,ok⟩:=aav.ready
 rw[a4E,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩:=ok
 refine⟨h.toAtom,h.full,lt_of_not_ge fun hn=> ?_⟩
 obtain⟨G,hG,h',hk⟩:=a4A src fit h hn hs hw h₁ h₂ h₃ h₄
  (by
   intro e v ht
   have h₆:=aP7 h₅ ht
   rw[Bool.and_eq_true,decide_eq_true_eq] at h₆
   exact h₆.1.2.2)
 have ht:=aP7 h₅ (h'.possible src.seed hk)
 rw[Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
 obtain⟨⟨hu,hb,_⟩,hx|ht⟩:=ht
 · exact aap.a4H τ src h h' hG.coprime hx
 unfold a4G at ht
 rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,choice⟩
 · exact h'.aPM q src.seed (aPt he)
 let V:=next G.totalDegree (Raw.index G)
 have hm:(akt fam jets G).card≤target-(n+251+V.agx (109-Raw.index H-Raw.index G))-1:=by
  rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hu',hl,hh,hc⟩
  · exact h'.graph q src.seed (aPt he) (fun _=>rfl)
  · exact(a4b h' hl (by omega)).trans he
  · exact(pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
  · exact(pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
  · exact(six h' hu' hl hh).trans hc
 have hp:=hG.aK5 q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
 have cut:n+(target-(n+251+V.agx (109-Raw.index H-Raw.index G))-1)+251+
    V.agx (109-Raw.index H-Raw.index G)<target:=by
  unfold V
  omega
 obtain⟨Q,hQ⟩:=src.seed.aPN q.toSetup hG h hn hm cut
 obtain⟨hq,hq'⟩:=hQ.focus q src.seed (hv _ _).1 hp
 exact hq.aPM q src.seed
  (aPt (of_decide_eq_true (aP7 (hv _ _).2 (hq.possible src.seed hq'))))
end aaa.adI
end
end BillAdvance
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable {fam:Family} {ρ:K →+* k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable {p q:ℕ}
variable {ι:Type} [Fintype ι] {pin msg:ι→k} {r₀:ι→ℕ}
variable {A U M L:ℕ}
open aab Biv aap
variable {μ:ι→ℕ} {D:Polynomial k} {S:ajz k} {δ₀:ℕ}
theorem u8d (d n:ℕ):
  aFJ a w w d n≤(∑i,uFW H a w d n (m-e*μ i) (pin i) (msg i)) +
   finrank k (aK5 pin msg (fun i=>m-e*μ i) H a w d n):=by
 let f (i:ι):=aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w w d n)
  (W:=aK5 pin msg (fun i=>m-e*μ i) H a w d n) (P:=T) f (by
   intro F hF hh
   refine aKF.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=aIt.mp (hh i)
   exact⟨G,hg⟩)
 rw[aGy] at ht
 exact ht
theorem u79 (hm:uFT H.totalDegree (Raw.index H) a w m e A U M r p q δ)
  (hh:Atom R H) (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144) (d n:ℕ):
  p*(∑i,uFW H a w d n (m-e*μ i) (pin i) (msg i)) +
  q*(∑i,uFX A U (M-r*μ i))≤262144*δ:=by
 let rankCost (i:ι):=uFW H a w d n (m-e*μ i) (pin i) (msg i)
 let rightCost (i:ι):=uFX A U (M-r*μ i)
 have hb:p*(∑i,rankCost i)+q*(∑i,rightCost i)≤262144*δ:=by
  rw[mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun i _=> ?_
  obtain⟨t,ht,hbal⟩:=hm.amB
  have hr:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
   hm.degree hm.width (hp i) hbal (show m-e*μ i-μ i≤t by omega)
   (awu k a w w d n) aGw
  have hl:=hm.alZ _ (aHV hh (hp i).divides)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  have hx:=(Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
  rw[mul_add,add_right_comm] at hx
  exact Nat.le_of_add_le_add_right hx
 exact hb
theorem u8b (hh:Atom R H) (hD:0<D.natDegree)
  (ha:w≤a) (hw:w-Raw.index H≤a-H.totalDegree) (hl:a≤l)
  (hb:H.totalDegree≤a) (hu:Raw.index H≤w)
  (hr: ∑i,uFW H a w (131071+D.natDegree) (n+D.natDegree*a) (m-e*μ i)
   (pin i) (msg i)≤262144*δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:aDc l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
   amv l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (aKo pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=aGm a w (131071+h) (n+h*a)
 have h₂:=aK8 hn (w-u) h
 have h₃:=aEI hD ha le_rfl hl
 have h₄:=aEI hD hw (Nat.sub_le _ _) hl
 have h₅:=(u8d (H:=H) (131071+h) (n+h*a)).trans (Nat.add_le_add_right hr _)
 have h₆:=aKp (l:=l) hh hD hb hu S.aAn pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact aKV (l+1) a n L h δ c _ _ _ _ _ _ (aHc a w) (aHc (a-b) (w-u))
  (aFP a w) (aFP (a-b) (w-u)) (aFV a w) (aFV (a-b) (w-u))
  (aGP a w) (aGP (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg
theorem u8g (α β:k):ajj α β 1 0:=by
 constructor
 · rw[pow_zero];exact one_dvd _
 rw[map_one,pow_one,aGg,C_dvd_iff_dvd_coeff]
 intro h
 have hh:=h 0
 simp only[coeff_one,if_pos rfl] at hh
 have:=Polynomial.natDegree_le_of_dvd hh (by simp)
 simp[aGn] at this
theorem arh (hh:h≤890) (H:ahI k):
  altitude 131961 H≤altitude (131071+h) H+890*H.totalDegree:=by
 apply aFw.mpr
 intro x hx
 have hb:=Raw.af6 (131071+h) H x hx
 have ht:x.sum (fun _ v=>v)≤H.totalDegree:=Finset.le_sup (f:=fun y:Shape=>y.sum fun _ v=>v) hx
 change Finsupp.degree x≤H.totalDegree at ht
 nlinarith only[hb,Nat.mul_le_mul_left 890 ht,Nat.zero_le (h*Finsupp.degree x)]
variable {o:aiH} {μ₀:I→ℕ}
theorem u8a (τ:aap.Trace ρ fam D S) (hh:Rich fam jets R H n)
  (g:Concrete k fam jets) (hdeg:H.totalDegree≤a)
  (hc:fET H.totalDegree (Raw.index H) 0 0 n p)
  (ht:o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ₀ i))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hb:b=ajr (131071+D.natDegree)
   (altitude (131071+D.natDegree) H) m e+D.natDegree*a):
  finrank k (aKo (aSW ρ) (word ρ fam) (fun i=>m-e*μ₀ i) H D
   (S.swap l) l a w (131071+D.natDegree) b) ≤
  (l+1)*o.cap+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (b-altitude (131071+D.natDegree) H):=by
 let V:=aKo (aSW ρ) (word ρ fam) (fun i=>m-e*μ₀ i) H D
   (S.swap l) l a w (131071+D.natDegree) b
 have ht':=ht
 simp only[aiH.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
 obtain⟨⟨⟨_,_,_,_,hu,_,hw,_⟩,_⟩,_⟩:=ht'
 have hn:¬ toE H∣toE (1:ahI k):=by
  rw[map_one]
  exact fun hd=>hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
 have ho:Raw.index (1:ahI k)=0:=by simp[Raw.index,weightedTotalDegree]
 have hx:altitude (131071+D.natDegree) (1:ahI k)=0:=by simp[altitude,weightedTotalDegree]
 obtain⟨U,hU,hi,hj⟩:=τ.step (V:=V) (b:=b) hh g hn
  (by omega:H.totalDegree≤a) (by omega:Raw.index H≤w)
  (by rw[totalDegree_one,ho];exact hc) ht hμ
  (fun i=>u8g _ _) (by rw[hx,add_zero];exact ha)
  (by rw[hx,add_zero];exact hb) (by simp only[add_zero];exact le_rfl)
 have he:=hU.trans (show V≤aGB k l a w (131071+D.natDegree) b from ajl)
 have hz:=aKO (H:=H) (r:=0) he (fun P hP=>hj P hP.1)
 rw[aKN he] at hz
 exact hi.trans (Nat.add_le_add_left hz _)
structure Joined (b u n A U L h:ℕ):Prop where
 witness:∃(a w l m e M r p q δ δ₀ x:ℕ) (o:aiH),
  0<r∧M≤186∧w≤a∧w-u≤a-b∧a≤l ∧
  uFT b u a w m e A U M r p q δ ∧
  fET b u 0 0 n x∧o.test b u a w l e x (w/3) (2*w/3)=true ∧
  Biv.allowed (131071+h) L m e∧L+131071*(a-b)≤ajr (131071+h) L m e ∧
  amg b u a w l m e δ₀ o.cap L h ∧
  0<p∧262144*δ+q*(131961*aFP A U) ≤
     p*(262144*δ₀)+q*((M*178276-r*(L+890*b))*aHc A U)
structure be3 (b u n A U:ℕ):Prop where
 reduced:A+b≤251∧U+u≤109
 aTs:Below b u (251+b) (109+u) n
 uFV:∀L h,h≤890→(131071+h)*b≤L→ L≤(b+u)*178276→Joined b u n A U L h
theorem be3.seed (src:Source ρ fam R E) (h:Rich fam jets R H n)
  (fit:ajh fam 131961) (τ:aap.Trace ρ fam D S)
  (s:be3 H.totalDegree (Raw.index H) n A U):
  ∃F:ahI k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 131961 H
 · exact False.elim (s.aTs.sound.not_ge (aTt h src ht le_rfl fit).le)
 let d:=131071+D.natDegree
 let L₀:=altitude d H
 have hd:d≤131961:=by have:=τ.wide;unfold d;omega
 have hl:=(aFx hd H).trans (le_of_not_ge ht)
 obtain⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hgood,hp,hsum⟩:=
  (s.uFV L₀ _ τ.wide (aFu _ h.prime.ne_zero) hl).witness
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 let cap:=ajr d L₀ m e+D.natDegree*a
 have hrank:=u79 hm h.toAtom hμ IRSProfile.card_index d cap
 let v:= ∑i,uFX A U (M-r*μ i)
 have he:v<aFJ A U U 131961 (M*178276-r*altitude 131961 H):=by
  by_contra! hle
  have hcol:=(aGm A U 131961 (M*178276-r*altitude 131961 H)).trans
   (Nat.add_le_add_right hle _)
  have hshift:=Nat.sub_le_sub_left (Nat.mul_le_mul_left r (arh τ.wide H)) (M*178276)
  have hv:=Nat.mul_le_mul_left q ((Nat.mul_le_mul_right (aHc A U) hshift).trans hcol)
  rw[mul_add q] at hv
  have hb: ∑i,uFW H a w d cap (m-e*μ i) (aSW ρ i) (word ρ fam i) ≤
    262144*δ₀:=by
   apply Nat.le_of_mul_le_mul_left _ hp
   unfold v at hv
   change q*((M*178276-r*(L₀+890*H.totalDegree))*aHc A U)≤q*(∑i,uFX A U (M-r*μ i))+q*(131961*aFP A U) at hv
   omega
  obtain⟨g⟩:=src.table
  have hz:=u8a (b:=cap) τ h g hm.degree hx htest hμ had rfl
  exact hz.not_gt (u8b (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
   hb hbound hgood)
 obtain⟨F,hF,h0,hg⟩:=uhN (pin:=aSW ρ) (msg:=word ρ fam) (r₀:=fun i=>M-r*μ i) he
 obtain⟨x,hx⟩:=support_nonempty.mpr h0
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨ha,hh⟩:=(aGA hp).mp hF
 obtain⟨ht,hu⟩:=aF7.mp ha
 have hH:=h.prime.ne_zero
 have hx (j:ℕ):altitude 131961 (H^j*F)=j*altitude 131961 H+altitude 131961 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,aFy hH (mul_ne_zero (pow_ne_zero _ hH) h0),
    ih,Nat.succ_mul]
   omega
 have hf:altitude 131961 (H^r*F)<M*178276:=by
  rw[hx]
  omega
 have hk:altitude 131961 (H*F)<M*178276:=by
  rw[aFy hH h0]
  have:=Nat.mul_le_mul_right (altitude 131961 H) (show 1≤r from hr)
  omega
 have had:accepts (aSW ρ) (word ρ fam) M (H^r*F):=by
  intro i
  rw[map_mul,map_pow]
  refine(pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw[mul_comm (μ i)];omega)).trans ?_
  rw[pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
 refine⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
 · rw[totalDegree_mul_of_isDomain hH h0]
   have:=s.reduced.1
   omega
 · rw[aGc hH h0]
   have:=s.reduced.2
   omega
 intro z hz
 have hv:eval (jets z) (toE (H^r*F))=0:=by
  rw[←aeval_eq_eval,←afF]
  exact bfg (j:=0) (g:=46315) hz (fit z hz) (by decide)
   (by rw[mul_zero,add_zero];exact hf) had
 rw[map_mul,map_pow,eval_mul,eval_pow] at hv
 rw[map_mul,eval_mul]
 rcases mul_eq_zero.mp hv with h|h
 · rw[eq_zero_of_pow_eq_zero h,zero_mul]
 · rw[h,mul_zero]
structure Bridge where
 top:ℕ
 a:ℕ
 w:ℕ
 l:ℕ
 m:ℕ
 e:ℕ
 M:ℕ
 r:ℕ
 p:ℕ
 q:ℕ
 aav:ℕ
 left:ℕ
 agx:ℕ
 u8e:aiH
theorem amg.u8c {slope k₀ i' h' k':ℕ} (hp:0<p+q)
  (hj:aTy p q i j k₀) (hh:aTy p q i' h' k')
  (hi:Biv.allowed (131071+i') i m e) (hd:Biv.allowed (131071+h') j m e)
  (hk:Biv.allowed (131071+k') k₀ m e)
  (h₀:amg b u a w l m e (δ+slope*i) c i i')
  (h₁:amg b u a w l m e (δ+slope*k₀) c k₀ k'):
  amg b u a w l m e (δ+slope*j) c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hδ:aTy p q (δ+slope*i) (δ+slope*j) (δ+slope*k₀):=
  (aTy.fixed p q δ).add (hj.scale slope)
 have hr:=((((((ht.right (aHc (a-b) (w-u))).add
  (aTy.fixed p q (131071*aFP a w))).add (hh.right (aFV a w))).add
  (hδ.scale 262144)).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (aGP a w))
 have hs:=(((((ht.right (aHc a w)).add (hj.right (aHc (a-b) (w-u)))).add
  (aTy.fixed p q (131071*aFP (a-b) (w-u)))).add
  (hh.right (aFV (a-b) (w-u)))).scale (l+1)).add (hh.right (aGP (a-b) (w-u)))
 exact hr.below.strict hs hp h₀ h₁
theorem amg.u8f {slope:ℕ} (hs:Biv.allowed 131071 j m e)
  (hi:i=131071*b∨131961*b≤ i) (hj:max i (131961*b)≤j)
  (h₀:amg b u a w l m e (δ+slope*i) c i 0)
  (h₁:amg b u a w l m e (δ+slope*max i (131961*b)) c (max i (131961*b)) 890)
  (h₂:amg b u a w l m e (δ+slope*j) c j 0)
  (h₃:amg b u a w l m e (δ+slope*j) c j 890)
  (hh:h≤890) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  amg b u a w l m e (δ+slope*L) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=a5n hs (hh₀.trans hr) hh
 have hy:=a5n hs le_rfl hh
 have hA:=amg.u8c hp (a5s hh hq hi) hq
  (a5n hs (hl.trans hr) (by decide)) hx
  (a5n hs hj le_rfl) h₀ h₁
 have hB:=amg.u8c hp (aTy.fixed p q j) hq
  (a5n hs le_rfl (by decide)) hy
  (a5n hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact amg.u8c hp hr' (aTy.fixed r s h) hx (a5n hs hr hh) hy hA hB
def Bridge.test (b u n A U i:ℕ) (y:Bridge):=
 let⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩:=y
 let slope:=(q*r*aiJ A U+262144*p-1)/(262144*p)
 decide (0<r∧M≤186∧w≤a∧w-u≤a-b∧a≤l∧U≤A ∧
  (i=131071*b∨131961*b≤ i)∧max i (131961*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276 ∧
  fET b u 0 0 n x∧0<p ∧
  262144*δ+q*(131961*aFQ A U)+q*r*(890*b)*aiJ A U ≤
   p*(262144*δ₀)+q*(M*178276*aiJ A U)) &&
  o.test b u a w l e x (w/3) (2*w/3) &&
  corner b u a w l m e (δ₀+slope*i) o.cap i 0 &&
  corner b u a w l m e (δ₀+slope*max i (131961*b)) o.cap (max i (131961*b)) 890 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 0 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 890 &&
  ihT b u a w m e A U M r p q δ
theorem Bridge.sound {y:Bridge} (hy:y.test b u n A U i=true) (hh:h≤890)
  (hl:i≤L) (hr:L≤y.top) (hd:(131071+h)*b≤L):
  Joined b u n A U L h:=by
 rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩
 let slope:=(q*r*aiJ A U+262144*p-1)/(262144*p)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hy
 obtain⟨⟨⟨⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp,hs⟩,ho⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hy
 change L≤j at hr
 have had:Biv.allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hb:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 refine⟨a,w,l,m,e,M,r,p,q,δ,δ₀+slope*L,x,o,ht,hM,hw,hu,ha,ihT.sound hm,hx,ho,
  a5n had hr hh,hb,amg.u8f had hi hj (a5p hw hu h₀)
  (a5p hw hu h₁) (a5p hw hu h₂) (a5p hw hu h₃) hh hl hr hd,hp,?_⟩
 have hdiv:q*r*aiJ A U≤p*(262144*slope):=by
  have hm':0<262144*p:=by omega
  have h1:262144*p*slope+(q*r*aiJ A U+262144*p-1)%(262144*p) =
    q*r*aiJ A U+262144*p-1:=Nat.div_add_mod ..
  have h2:=Nat.mod_lt (q*r*aiJ A U+262144*p-1) hm'
  have h3:262144*p*slope=p*(262144*slope):=by ring
  omega
 have hL:q*r*aiJ A U*L≤p*(262144*(slope*L)):=by
  have hmul:=Nat.mul_le_mul_right L hdiv
  have h1:p*(262144*slope)*L=p*(262144*(slope*L)):=by ring
  omega
 have hsub:M*178276≤(M*178276-r*(L+890*b))+r*(L+890*b):=by omega
 have hqsub:=Nat.mul_le_mul_left q (Nat.mul_le_mul_right (aiJ A U) hsub)
 have heq1:p*(262144*(δ₀+slope*L))=p*(262144*δ₀)+p*(262144*(slope*L)):=by ring
 have heq2:q*(((M*178276-r*(L+890*b))+r*(L+890*b))*aiJ A U) =
   q*((M*178276-r*(L+890*b))*aiJ A U)+q*r*aiJ A U*L+q*r*(890*b)*aiJ A U:=by ring
 rw[aFR hU,aGo hU]
 omega
def igP (b u n A U j:ℕ):ℕ→ List Bridge→Bool
 | i,[]=>decide (j≤ i)
 | i,y::ys=>y.test b u n A U i && igP b u n A U j (y.top+1) ys
theorem igP.sound {ys:List Bridge} (hy:igP b u n A U j i ys=true) (hh:h≤890)
  (hi:i≤L) (hl:L<j) (hd:(131071+h)*b≤L):Joined b u n A U L h:=by
 induction ys generalizing i with
 | nil=>
  rw[igP,decide_eq_true_eq] at hy
  omega
 | cons y ys ih=>
  rw[igP,Bool.and_eq_true] at hy
  by_cases hx:L≤y.top
  · exact y.sound hy.1 hh hi hx hd
  exact ih hy.2 (by omega)
def aB3 (b u n A U i j:ℕ):=
 ∀L h,h≤890→i≤L→ L<j→(131071+h)*b≤L→Joined b u n A U L h
theorem jAO (ys:List Bridge) (hy:igP b u n A U j i ys=true):
  aB3 b u n A U i j:=
 fun _ _ hh hi hl hd=>igP.sound hy hh hi hl hd
theorem aB3.append (s:aB3 b u n A U i j) (t:aB3 b u n A U j l):
  aB3 b u n A U i l:=by
 intro L h hh hi hl hd
 rcases lt_or_ge L j with hj | hj
 · exact s _ _ hh hi hj hd
 exact t _ _ hh hj hl hd
theorem jAP (hy:aB3 b u n A U (131071*b) j)
  (ht:(A+b≤251∧U+u≤109)∧aaq.Below b u (251+b) (109+u) n∧(b+u)*178276<j):
  be3 b u n A U:=
 ⟨ht.1,ht.2.1,fun L h hh hd hl=>hy L h hh
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩
end aaa.adI
end
end
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{b u v i j a r t:ℕ}{W:aEl}
def jlh(W:aEl)(a v:ℕ):aEl:=⟨W.c,251-a,109-v,W.z,[]⟩
structure aWE(W:aEl) (a v:ℕ):Prop where
 rate:0<W.c
 project:aP2 (jlh W a v)=true
 aEG:∀b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109 →
  discard b u<W.agx (2*u)∨aEk b u W.r W.t W.z (W.agx (2*u))
 charge:∀b u,3≤u→u≤3*b→ b≤aSH W a→u≤aSI W v→ W.limit u<b →
  aEf b u W.r W.t W.z (W.agx u)
def aXD(W:aEl)(a v:ℕ)(M N:List (List aj0)):=
 decide (0<W.c) && aP2 (jlh W a v) && aSN W a v 3 M && aSf W true 3 N
theorem aXD.sound{M N:List (List aj0)}(h:aXD W a v M N=true):
  aWE W a v:=by
 simp only[aXD,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hc,hp⟩,hs⟩,hf⟩:=h
 refine⟨hc,hp,?_,?_⟩
 · intro b u hu he hb ht
   exact aSh hf hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];change 2*b+W.r≤251 at hb;omega)
 exact fun _ _ hu=>aSN.sound hs hu hu
theorem aWE.positive(h:aWE W a v)(hu:0<u):0<W.agx u:=by
 have:=h.rate
 unfold aEl.agx
 positivity
end aaa.aaq
end
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
noncomputable section
namespace aaa.aaq
open aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
namespace aWE
variable{W:aEl}{a₁ v₁:ℕ}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
theorem ayS(h:aWE W a₁ v₁)(g:Setup f y)(hh:Full f y H b u T)
  (hp:aB4 D f.aaR y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.agx u≤T.card):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=aEC (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=aE3 hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.aE6 hu').trans hx
 rcases h.aEG _ _ hg.low ht.aCp (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (aFp hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=aFd L g
 have hd' (x) (h₀:x∈T):eval (extended L y x) (ρ D)≠0:=by
  rw[extended,aCd]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (aEL hp) hd'
  (accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:aWE W a₁ v₁)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:aB4 D f.aaR y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤251)(hw:u+W.t≤109)
  (ha:b≤a₁)(hv:u≤v₁)
  (hF:ayJ k m H)(hm:m≤1100000000)
  (hx:W.agx u≤T.card):
  Full f y H b u T∧Accessible (Ideal.span {H}):=by
 have hf:Full f y H b u T:=by
  refine⟨hh,?_,by omega⟩
  by_contra hn
  obtain⟨h₁,h₂⟩:=aQa h.project hu
   (show u+(jlh W a₁ v₁).t≤109 by unfold jlh;dsimp;omega)
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.apx g hF hm hu hn
   (show b≤(jlh W a₁ v₁).width by unfold aEl.width jlh;dsimp;omega)
   (Nat.sub_le ..) h₁))
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.ayS (L:=L) g.toSetup hf hp hd hb hw hx
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 exact⟨hf,ha⟩
end aWE
end aaa.aaq
end
end
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open aaq
variable{A U:ℕ}
theorem aPg.aWG(h:aPg f y R D H W)(g:Concrete k f y)(hr:Seed f y R)(hw:aWE W A U)(ha:0<A)(hv:0<U)
  (hA:R.totalDegree≤aSH W A+D.totalDegree)
  (hU:index R≤aSI W U+index D)
  (hd:asc f y R D W):
  Rich f y R H (W.agx (index H))∧H.totalDegree≤W.limit (index H):=by
 have hx:=(aFU hr.ne h.joint).trans hr.degree
 have ht:=(aGa hr.ne h.joint).trans hr.order
 have hn:=ne_zero_of_dvd_ne_zero hr.ne hd.divides
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
 rw[aGc hn h.prime.ne_zero] at ht
 have hb:=hd.aE7.degree
 have hu:=hd.aE7.index
 rw[ajn] at hb
 rw[ajo] at hu
 have h₁:=(aFU hr.ne h.joint).trans hA
 have h₂:=(aGa hr.ne h.joint).trans hU
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
 rw[aGc hn h.prime.ne_zero] at h₂
 obtain⟨hf,ha⟩:=hw.focus g h.aPw hd.aE7
  (fun _ hx=>(aPS.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤251;omega) (by change index H+W.t≤109;omega)
  (by rw[aSH,ite_eq_right (Nat.ne_of_gt ha)] at h₁;omega)
  (by rw[aSI,ite_eq_right (Nat.ne_of_gt hv)] at h₂;omega)
  (h.toAtom.box hr) (by decide) h.aaS.le
 have hl:H.totalDegree≤W.limit (index H):=by
  by_contra! hl
  have hp:0<W.agx (index H):=hw.positive h.positive
  exact h.aaS.not_ge (hf.aEm g hd.aE7
   (fun _ hx=>(aPS.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
   (hw.charge _ _ hf.low h.aPw.aCp (by omega) (by omega) hl)).le
 have he:=aPU f y D H
 exact⟨⟨h.toAtom,⟨⟨h.aHq,filter_subset _ _,hf.nonempty.mono he,
  fun _ hz=>(mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
  h.aaS.trans_le (card_le_card he)⟩,hl⟩
end aaa.Raw
end
end
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
theorem aWF{b u n z w:ℕ}(h:aPe b u n z)(hz:z≤w):aPe b u n w:=by
 unfold aPe at h ⊢
 rw[mul_assoc (z+1)] at h
 rw[mul_assoc (w+1),show w+1=z+1+(w-z) by omega,add_mul (z+1),add_mul (z+1)]
 have hb:fee b u b u≤720*n:=by
  by_contra! neg
  have:=Nat.mul_le_mul_left (z+1) neg.le
  omega
 have:=Nat.mul_le_mul_left (w-z) hb
 omega
structure aWg where
 aXv:aEl
 degree:ℕ
 width:ℕ
 ready:aWE aXv degree width
 done:aEO aXv (fun e v=>decide (aPo e v (aXv.agx v) true))=true
def fE0(W:aEl)(A U:ℕ)(L:aWg)(extra b u:ℕ):=
 let V:=L.aXv
 decide (aPo b u (W.agx u) true ∨
  (V.r≤W.r+b∧V.t≤W.t+u∧W.z≤V.z∧aPe b u (W.agx u) V.z ∧
   0<L.degree∧0<L.width∧A≤L.degree+b∧U≤L.width+u ∧
   aPo b u (V.agx u+extra) true))
structure aiU where
 aXv:aEl
 degree:ℕ
 width:ℕ
 ready:aWE aXv degree width
 aWL:aWg
 extra:ℕ
 done:aEO aXv (fE0 aXv degree width aWL extra)=true
def aiU.charge(C:aiU)(u:ℕ):=
 max (C.aXv.agx u) (C.aWL.aXv.agx u+C.extra)
def fE2(W:aEl)(C:aiU)(A U:ℕ)(b u n floor e v:ℕ):=
 let V:=C.aXv
 let burden:=n+251+C.charge (U-v)
 let m:=target-burden-1
 decide (aPo e v (W.agx v) true ∨
  (priority b u<priority e v∧primary.agx v≤W.agx v) ∨
  (e=b∧v=u∧n≤W.agx v) ∨
  (v≤4∧e≤40∧due v≤W.agx v) ∨
  (V.r≤b+e∧V.t≤u+v∧aPe b u floor V.z∧aPe e v (W.agx v) V.z ∧
   0<C.degree∧0<C.width∧A≤C.degree+e∧U≤C.width+v∧burden<target ∧
   (aPo e v m true∨(v≤4∧e≤40∧due v≤ m) ∨
    (priority b u<priority e v∧primary.agx v≤ m) ∨
    (e=b∧v=u∧n≤m) ∨
    ((v=6∧2≤e∧e≤21∨v=5∧15≤e∧e≤19)∧aaP e v≤m))))
def fE1(W:aEl)(A U:ℕ)(next:ℕ→ℕ→aiU)
  (b u n floor:ℕ)(xs:List (a4y b u floor)):=
 decide (W.r≤b∧W.t≤u∧aPe b u floor W.z ∧
   n+251+W.agx U<target) &&
  aEO W (fun e v=>
   decide (v≤12∧e≤aSA.limit v∧(Below e v (251+e) (109+v) (W.agx v))) &&
    (a4D xs e v (W.agx v) || fE2 W (next e v) A U b u n floor e v))
def Compact(b u floor A U:ℕ):=
 (0<A∧0<U∧adI.aVN b u floor A U)
structure fEV(b u n floor:ℕ):Prop where
 ready:∃(W:aEl) (A U:ℕ) (xs:List (a4y b u floor)) (next:ℕ→ℕ→aiU),
  (Compact b u floor A U∨(0<A∧0<U∧adI.be3 b u floor A U))∧Trimmed W A U ∧
   fE1 W A U next b u n floor xs=true
inductive fEU(b u:ℕ):ℕ→ Prop where
 | base:fEU b u (primary.agx u)
 | step {n floor:ℕ}:fEU b u floor→fEV b u n floor→fEU b u n
def a4y.mono{b u f₁ f₂:ℕ}(hf:f₁≤f₂)(v:a4y b u f₁):a4y b u f₂:=
 ⟨v.degree,v.weight,v.aas,by
  rcases v.proof with h|h
  · left
    refine⟨by have h1:=h.1;unfold Below at h1 ⊢;omega,h.2.1,fun L hh h1 h2 h3=> ?_⟩
    obtain⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,hA,hB,hC,hD⟩:=(h.2.2 L hh h1 h2 h3).fEZ
    exact⟨a,w,l,m,e,δ,i,j,x,y,o,o',by unfold aap.fET at hx ⊢;omega,hy,hA,hB,hC,hD⟩
  · right
    refine⟨by have h1:=h.left;unfold Below at h1 ⊢;omega,h.right,fun L h1 h2=> ?_⟩
    obtain⟨a,w,m,e,δ,hm,hg,s1,s2⟩:=h.abd L h1 h2
    exact⟨a,w,m,e,δ,hm,hg,by unfold Below at s1 ⊢;omega,s2⟩⟩
end aaa.aaq
end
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
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{W:aEl}{A U floor:ℕ}
theorem fEY(src:Source ρ fam R E)(fit:ajh fam 131961)
  (h:Rich fam jets R H floor)(hn:(akt fam jets H).card≤n)
  (hA:0<A)(hU:0<U)
  (hs:∃F:ahI k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U)(hw:Trimmed W A U)
  (h₁:W.r≤H.totalDegree)(h₂:W.t≤Raw.index H)
  (h₃:aPe H.totalDegree (Raw.index H) floor W.z)
  (h₄:n+251+W.agx U<target)
  (hb:∀e v,possible W e v→Below e v (251+e) (109+v) (W.agx v)):
  ∃G,aPg fam jets R H G W∧Rich fam jets R G (W.agx (Raw.index G)) ∧
   G.totalDegree≤W.limit (Raw.index G) ∧
   ∃S,Seed fam jets S∧aPg fam jets S H G W ∧
    S.totalDegree≤A+H.totalDegree∧Raw.index S≤U+Raw.index H∧H∣S:=by
 obtain⟨q⟩:=src.table
 obtain⟨F,hF,hbF,huF⟩:=hs
 have hnF:=right_ne_zero_of_mul hF.ne
 have hx:(H*F).totalDegree≤A+H.totalDegree:=by
  rw[totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
  exact Nat.add_le_add_right hbF _
 have hy:Raw.index (H*F)≤U+Raw.index H:=by
  rw[aGc h.prime.ne_zero hnF,add_comm]
  exact Nat.add_le_add_right huF _
 have h':Rich fam jets (H*F) H floor:=
  ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.aaS⟩
 obtain⟨G,hG⟩:=hF.aXB q.toSetup h'.divides hy
  (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 251) _) h₄)
 obtain⟨hg,hk⟩:=hG.a4z q hF hw
  (by rw[aSH,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
  (by rw[aSI,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
  (h'.aK5 q.toSetup h₁ h₂ h₃.sound)
 have hl:=(hb _ _ (hg.possible hF hk))
 have ret:=hG.a4F src.seed h.divides q.toSetup hg hl
 exact⟨G,ret,⟨ret.toAtom,hg.full,hg.aaS⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩
theorem aVP(src:Source ρ fam R E)(fit:ajh fam 131961)
  (h:Rich fam jets R H floor)(hn:(akt fam jets H).card≤n)
  (hs:Compact H.totalDegree (Raw.index H) floor A U)(hw:Trimmed W A U)
  (h₁:W.r≤H.totalDegree)(h₂:W.t≤Raw.index H)
  (h₃:aPe H.totalDegree (Raw.index H) floor W.z)
  (h₄:n+251+W.agx U<target)
  (hb:∀e v,possible W e v→Below e v (251+e) (109+v) (W.agx v)):
  ∃G,aPg fam jets R H G W∧Rich fam jets R G (W.agx (Raw.index G)) ∧
   G.totalDegree≤W.limit (Raw.index G) ∧
   ∃S,Seed fam jets S∧aPg fam jets S H G W ∧
    S.totalDegree≤A+H.totalDegree∧Raw.index S≤U+Raw.index H∧H∣S:=by
 exact fEY src fit h hn hs.1 hs.2.1 (hs.2.2.seed src h fit) hw h₁ h₂ h₃ h₄ hb
variable{D:Polynomial k}{S:aab.ajz k}
theorem fEW{floor:ℕ}(src:Source ρ fam R E)(fit:ajh fam 131961)
  (τ:aap.Trace ρ fam D S)
  (h:Rich fam jets R H floor)(pick:aVM fam jets R H)
  (a4b:∀{G:ahI k}{n:ℕ},Rich fam jets R G n→Raw.index G≤4 →
   G.totalDegree≤40→(akt fam jets G).card≤due (Raw.index G))
  (six:∀{G:ahI k}{n:ℕ},Rich fam jets R G n →
   (Raw.index G=6∧2≤G.totalDegree∧G.totalDegree≤21 ∨
    Raw.index G=5∧15≤G.totalDegree∧G.totalDegree≤19) →
   (akt fam jets G).card≤aaP G.totalDegree (Raw.index G))
  (aav:fEV H.totalDegree (Raw.index H) n floor):
  Rich fam jets R H n:=by
 obtain⟨q⟩:=src.table
 obtain⟨W,A,U,xs,next,hs,hw,ok⟩:=aav.ready
 rw[fE1,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩:=ok
 refine⟨h.toAtom,h.full,lt_of_not_ge fun hn=> ?_⟩
 have hseed:0<A∧0<U∧ ∃F:ahI k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
  rcases hs with hs|hs
  · exact⟨hs.1,hs.2.1,hs.2.2.seed src h fit⟩
  exact⟨hs.1,hs.2.1,hs.2.2.seed src h fit τ⟩
 obtain⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩:=fEY src fit h hn hseed.1 hseed.2.1 hseed.2.2 hw h₁ h₂ h₃ h₄
  (by
   intro e v ht
   have h₆:=aP7 h₅ ht
   rw[Bool.and_eq_true,decide_eq_true_eq] at h₆
   exact h₆.1.2.2)
 have ht:=aP7 h₅ (h'.possible src.seed hk)
 rw[Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
 obtain⟨⟨hu,hb,_⟩,hx|ht⟩:=ht
 · exact aap.a4H τ src h h' hG.coprime hx
 unfold fE2 at ht
 rcases of_decide_eq_true ht with he|⟨hp,hh⟩|⟨hdg,hi,hh⟩|⟨hl,hdeg,hh⟩|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
 · exact h'.aPM q src.seed (aPt he)
 · exact h'.aaS.not_ge ((pick.1 G h'.toAtom ⟨hu,hb⟩ hp).trans hh)
 · exact h'.aaS.not_ge ((pick.2 G h'.toAtom hdg hi).trans (hn.trans hh))
 · exact h'.aaS.not_ge ((a4b h' hl hdeg).trans hh)
 let C:=next G.totalDegree (Raw.index G)
 let V:=C.aXv
 have hm:(akt fam jets G).card≤target-(n+251+C.charge (U-Raw.index G))-1:=by
  rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hcase,hc⟩
  · exact h'.graph q src.seed (aPt he) (fun _=>rfl)
  · exact(a4b h' hl (by omega)).trans he
  · exact(pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
  · exact(pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
  · exact(six h' hcase).trans hc
 have hrH:Rich fam jets R₀ H floor:=
  ⟨⟨h.prime,hd,h.positive⟩,h.full,h.aaS⟩
 have hrG:Rich fam jets R₀ G (W.agx (Raw.index G)):=
  ⟨hg.toAtom,h'.full,h'.aaS⟩
 have hp:asc fam jets R₀ (H*G) V:=
  hg.aK5 q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
 have hu':Raw.index R₀≤U-Raw.index G+Raw.index (H*G):=by
  rw[aGc h.prime.ne_zero h'.prime.ne_zero];omega
 have hc:(akt fam jets (H*G)).card+251+C.charge (U-Raw.index G)<target:=by
  rw[akt,aPy]
  have hb:=(card_union_le (akt fam jets H) (akt fam jets G)).trans (Nat.add_le_add hn hm)
  unfold akt at hb
  change n+251+C.charge (U-Raw.index G)<target at fee
  omega
 obtain⟨Q,hQ⟩:=hr.aXB (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
 change 0<C.degree at pa
 change 0<C.width at pv
 change A≤C.degree+G.totalDegree at ca
 change U≤C.width+Raw.index G at cv
 obtain⟨hq,hq'⟩:=hQ.aWG q hr C.ready pa pv
  (by rw[aSH,ite_eq_right (Nat.ne_of_gt pa),
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[aSI,ite_eq_right (Nat.ne_of_gt pv),aGc h.prime.ne_zero h'.prime.ne_zero];omega) hp
 have test:=aP7 C.done (hq.possible hr hq')
 unfold fE0 at test
 rcases of_decide_eq_true test with hstop|⟨r₁,t₁,hz,hoff,pa',pv',ca',cv',bound⟩
 · exact hq.aPM q hr (aPt hstop)
 let L:=C.aWL
 let T:=L.aXv
 have hcard:=hq.graph q hr (aPt bound) (fun _=>rfl)
 have hprior:asc fam jets R₀ (H*G*Q) T:=by
  refine⟨hQ.joint,?_⟩
  rw[map_mul,map_mul]
  have oh:=(aWF hf₁ hz).sound
  have og:=(aWF hf₂ hz).sound
  have hrel:=hQ.coprime
  rw[map_mul] at hrel
  exact(((hrH.aE7 q.toSetup oh).two (hrG.aE7 q.toSetup og) hg.coprime).two
   (hq.aE7 q.toSetup hoff.sound) hrel).narrow le_rfl le_rfl
   (r₁.trans (Nat.add_le_add_right hd₁ _)) (t₁.trans (Nat.add_le_add_right hd₂ _)) le_rfl
 have htR:=aGa hr.ne hQ.joint
 have hne:=mul_ne_zero h.prime.ne_zero h'.prime.ne_zero
 rw[aGc hne hq.prime.ne_zero,aGc h.prime.ne_zero h'.prime.ne_zero] at htR
 have hu'':Raw.index R₀≤U-Raw.index G-Raw.index Q+Raw.index (H*G*Q):=by
  rw[aGc hne hq.prime.ne_zero,aGc h.prime.ne_zero h'.prime.ne_zero]
  omega
 have hch:(akt fam jets (H*G*Q)).card+251+T.agx (U-Raw.index G-Raw.index Q)<target:=by
  have hle:(akt fam jets (H*G*Q)).card≤(akt fam jets (H*G)).card+(akt fam jets Q).card:=by
   rw[akt,aPy];exact card_union_le ..
  have ad3:T.agx (U-Raw.index G-Raw.index Q)+T.agx (Raw.index Q)≤C.charge (U-Raw.index G):=by
   rw[←aEl.aE5,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
  have hcost':T.agx (U-Raw.index G-Raw.index Q)+ (T.agx (Raw.index Q)+C.extra)≤C.charge (U-Raw.index G):=by
   rw[←add_assoc,←aEl.aE5,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_max_right ..
  change _≤T.agx (Raw.index Q)+C.extra at hcard
  omega
 obtain⟨B,hB⟩:=hr.aXB (W:=T) q.toSetup hQ.joint hu'' hch
 change 0<L.degree at pa'
 change 0<L.width at pv'
 change C.degree≤L.degree+Q.totalDegree at ca'
 change C.width≤L.width+Raw.index Q at cv'
 obtain⟨hx,hx'⟩:=hB.aWG q hr L.ready pa' pv'
  (by rw[aSH,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[aSI,ite_eq_right (Nat.ne_of_gt pv'),aGc hne hq.prime.ne_zero,
     aGc h.prime.ne_zero h'.prime.ne_zero];omega) hprior
 exact hx.aPM q hr (aPt (of_decide_eq_true (aP7 L.done (hx.possible hr hx'))))
theorem fEX(src:Source ρ fam R E)(fit:ajh fam 131961)
  (τ:aap.Trace ρ fam D S)
  (h:Rich fam jets R H (primary.agx (Raw.index H)))(pick:aVM fam jets R H)
  (a4b:∀{G:ahI k}{n:ℕ},Rich fam jets R G n→Raw.index G≤4 →
   G.totalDegree≤40→(akt fam jets G).card≤due (Raw.index G))
  (six:∀{G:ahI k}{n:ℕ},Rich fam jets R G n →
   (Raw.index G=6∧2≤G.totalDegree∧G.totalDegree≤21 ∨
    Raw.index G=5∧15≤G.totalDegree∧G.totalDegree≤19) →
   (akt fam jets G).card≤aaP G.totalDegree (Raw.index G))
  (aav:fEU H.totalDegree (Raw.index H) n):
  Rich fam jets R H n:=by
 induction aav with
 | base=>exact h
 | step _ ticket ih=>exact fEW src fit τ ih pick a4b six ticket
end aaa.adI
end
end
section FundTaxSpeedScope
noncomputable section
namespace aaa.aaq.jkB
open aaa.aaq aaa.aeP aaa.aae
variable {a b c d e u v l i j w f n n' m L₀ s t z h k r B A κ κ' g γ ε p q σ σ' mode:ℕ} {D:aj0}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
def gUd {α:Type} (x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
def g7r(x:aQB):aQB:=(x.2,x.1)
def g7J(x y:aQB):aQB:=(x.1 +ₙ y.1,x.2 +ₙ y.2)
def g7Z(x y:aQB):aQB:=(x.1 *ₙ y.1 +ₙ x.2 *ₙ y.2,x.1 *ₙ y.2 +ₙ x.2 *ₙ y.1)
def g7R(n:ℕ)(f:ℕ→ aQB):aQB:=
 gUd n fun n=>
 if n=0 then (0,0) else
 let b:=((n -ₙ 1) *ₙ (n *ₙ 1)) /ₙ 2
 let c:=((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))) /ₙ 6
 let d:=((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1)))) /ₙ 24
 let e:=((n -ₙ 4) *ₙ ((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))))) /ₙ 120
 g7J (g7Z (n +ₙ c +ₙ e,b +ₙ d) (f 0))
  (g7J (g7Z (b +ₙ 3 *ₙ d,2 *ₙ c +ₙ 4 *ₙ e) (f 1))
   (g7J (g7Z (c +ₙ 6 *ₙ e,3 *ₙ d) (f 2))
    (g7J (g7Z (d,4 *ₙ e) (f 3)) (g7Z (e,0) (f 4)))))
def g7D(n m r:ℕ):=(n +ₙ m -ₙ 1 -ₙ r) /ₙ m
def g7p(a b p q:ℕ):=
 if q<p then (b -ₙ a +ₙ (p -ₙ q) -ₙ 1) /ₙ (p -ₙ q) else 0
def g7F(a b p q n:ℕ):=
 if p<q then min n ((a +ₙ (q -ₙ p) -ₙ b) /ₙ (q -ₙ p))
  else if p=q∧a<b then 0 else n
def g7f(a w:ℕ):aQB :=
 (a *ₙ (24 *ₙ w ^ₙ 3 +ₙ 252 *ₙ w ^ₙ 2 +ₙ 792 *ₙ w),
  11 *ₙ w ^ₙ 4 +ₙ 94 *ₙ w ^ₙ 3 +ₙ 132 *ₙ w ^ₙ 2)
def g7i(a w b u n r:ℕ):aQB :=
 let i := g7D n 6 r
 let x := a -ₙ r *ₙ b
 let y := w -ₙ r *ₙ u
 let v := y %ₙ 6
 let g := b *ₙ aQ5 v +ₙ u *ₙ aQ6 v
 (i *ₙ (x *ₙ aQ5 v +ₙ y *ₙ aQ6 v +ₙ aQ7 v +ₙ 3 *ₙ g),3 *ₙ i ^ₙ 2 *ₙ g)
def g7g(a w b u n:ℕ) :=
 g7J (g7R n (fun i=>g7f (a -ₙ i *ₙ b) (w -ₙ i *ₙ u)))
  (aRt (g7i a w b u n) 6)
def g7c(x:ℕ):aQB := (18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2 *ₙ (x +ₙ 4),0)
def g7e(x:ℕ):aQB := (9 *ₙ x ^ₙ 2 *ₙ (x +ₙ 2) ^ₙ 2,18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2)
def g7d(x:ℕ):aQB := (2 *ₙ x ^ₙ 4 +ₙ 72 *ₙ x,8 *ₙ x ^ₙ 3 +ₙ 12 *ₙ x ^ₙ 2)
def g7k(x p q n:ℕ):aQB := (n *ₙ 54 *ₙ (x %ₙ 2),0)
def g7m(x p q n:ℕ):aQB :=
 let r:=27 *ₙ (x %ₙ 2)
 (r *ₙ n *ₙ (1 +ₙ 2 *ₙ x +ₙ 2 *ₙ (p *ₙ n +ₙ q)), r *ₙ n *ₙ 2 *ₙ (q *ₙ n +ₙ p))
def g7l(x p q n:ℕ):aQB :=
 let r:=32 *ₙ (x %ₙ 3)
 (n *ₙ (aQ0 (x %ₙ 6) +ₙ 3 *ₙ r *ₙ (q *ₙ n +ₙ p)),
  n *ₙ (54 +ₙ r *ₙ (x +ₙ 3 *ₙ (p *ₙ n +ₙ q))))
def g7h(f:ℕ→aQB)(g:ℕ→ℕ→ℕ→ℕ→aQB)(m a b p q n:ℕ): aQB :=
 let lo:=g7p a b p q
 let n0:=g7F a b p q n -ₙ lo
 if n0=0 then (0,0) else
 let x:=fun i=>a +ₙ (lo +ₙ i) *ₙ p -ₙ (b +ₙ (lo +ₙ i) *ₙ q)
 g7J (g7R n0 (fun i=>f (x i))) (aRt (fun i=>g (x i) p q (g7D n0 m i)) m)
def g7j(a w b u n:ℕ):aQB:=
 gUd a fun a => gUd w fun w => gUd b fun b => gUd u fun u => gUd n fun n =>
 g7J (g7J (g7g a w b u n)
  (g7h g7c g7k 2 w (a +ₙ 1) b u n))
  (g7J (g7r (g7h g7e g7m 2 w (2 *ₙ (a +ₙ 1)) (2 *ₙ b) u n))
   (g7h g7d g7l 6 w (3 *ₙ (a +ₙ 1)) (3 *ₙ b) u n))
def g7T(a w b u n:ℕ):=
 gUd a fun a=>gUd w fun w=>gUd b fun b=>gUd u fun u=>gUd n fun n=>
 g7j (a -ₙ b) (w -ₙ u) b u (min n (min (a /ₙ b) (w /ₙ u)))
def g7B(a w b u z:ℕ):aQB:=
 if b=0∨u=0 then headI a w b u z else g7T a w b u z
def g7t(a w b u r t z:ℕ):aQB:=
 g7J (g7B a w b u z)
  (g7T (a -ₙ z *ₙ b) (w -ₙ z *ₙ u) (b +ₙ r) (u +ₙ t) (a -ₙ z))
def gUn(a w b u r t z:ℕ):=
 let x:=gUd b fun b => gUd u fun u => gUd r fun r => gUd t fun t => g7t a w b u r t z
 (x.1 -ₙ x.2) /ₙ 864
def g7x(k x:ℕ):=6 *ₙ x ^ₙ 5 +ₙ 10 *ₙ k ^ₙ 2 *ₙ x ^ₙ 3
def g7v(k x:ℕ):=15 *ₙ k *ₙ x ^ₙ 4 +ₙ k ^ₙ 4 *ₙ x
def g7X(k x:ℕ):=x ^ₙ 4 +ₙ k ^ₙ 2 *ₙ x ^ₙ 2
def g7V(k x:ℕ):=2 *ₙ k *ₙ x ^ₙ 3
def g7L(z k n m:ℕ):=
 gUd z fun z => gUd k fun k => gUd n fun n => gUd m fun m =>
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 if m=4∧0<k then
  (g7x k x +ₙ g7v k y -ₙ (g7v k x +ₙ g7x k y)) /ₙ (30 *ₙ k)
 else if m=3∧0<k then
  (g7X k x +ₙ g7V k y -ₙ (g7V k x +ₙ g7X k y)) /ₙ (4 *ₙ k)
 else
  let g:=g7R (min n (z /ₙ k +ₙ 1)) (fun i=>((z -ₙ i *ₙ k) ^ₙ m,0))
  g.1 -ₙ g.2
def g7H(h:ℕ):=24 *ₙ 720 *ₙ h ^ₙ 2
def g7z(h z k n:ℕ):=g7L z k n 4 /ₙ g7H h
def g7P(h z k f q n:ℕ):=
 gUd h fun h => gUd z fun z => gUd k fun k => gUd f fun f => gUd q fun q => gUd n fun n =>
 g7L z k n 4 *ₙ f /ₙ (g7H h *ₙ q)
def g7n(h z k f q n:ℕ):=
 gUd h fun h => gUd z fun z => gUd k fun k => gUd f fun f => gUd q fun q => gUd n fun n =>
 g7L (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n 4 *ₙ f /ₙ (g7H h *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def g7N(h z k n:ℕ):=
 gUd h fun h => gUd z fun z => gUd k fun k => gUd n fun n =>
 (z *ₙ g7L z k n 3 -ₙ g7L z k n 4) /ₙ (6 *ₙ 720 *ₙ k *ₙ h ^ₙ 2) +ₙ 1
def jkS(b p t q d:ℕ):=
 p≤t∨p ^ₙ 2 *ₙ q≤4 *ₙ b *ₙ t *ₙ d
instance:Decidable (jkS b p t q d):=by unfold jkS;infer_instance
def jkJ(a h k c z d f n t e:ℕ):=
 d *ₙ (a +ₙ 1)≤d *ₙ (e *ₙ g7P h z (k +ₙ e *ₙ c) f (c *ₙ f +ₙ e *ₙ d) n) +ₙ t *ₙ c *ₙ e *ₙ (e -ₙ 1) *ₙ f
def jkO(h k c z d f n t e:ℕ):=
 d *ₙ (g7z h z (k +ₙ c) n +ₙ 1) ≤
  d *ₙ g7z h z (k +ₙ e *ₙ c) n +ₙ t *ₙ c *ₙ (c *ₙ f +ₙ d) *ₙ e *ₙ (e -ₙ 1)
instance:Decidable (jkJ a h k c z d f n t e):=by unfold jkJ;infer_instance
instance:Decidable (jkO h k c z d f n t e):=by unfold jkO;infer_instance
def jkE(a r z L:ℕ):=(a +ₙ z *ₙ r) /ₙ (L +ₙ r) +ₙ 1
def jkY(u:ℕ):=2 *ₙ u -ₙ 5
def jhv(b u s:ℕ):=
 gUd b fun b => gUd u fun u => gUd s fun s =>
 let v:=jkY u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2
def jmv(b u s a w:ℕ):=
 gUd b fun b => gUd u fun u => gUd s fun s => gUd a fun a => gUd w fun w =>
 let v:=jkY u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)
variable {W:aEl} {aEG:Bool} {L:List aj0} {M N:List (List aj0)}
def jkQ(A a κ d f:ℕ):=(budget -ₙ A -ₙ a -ₙ 2) *ₙ d /ₙ (κ *ₙ f)
def jkC(A h k c z d f κ n:ℕ):=
 let g:=k +ₙ c
 let q:=c *ₙ f +ₙ d
 let b:=g7n h z g f q n
 A +ₙ b +ₙ 2≤budget∧jkS b (g7N h z g n) (jkQ A b κ d f) q d
instance:Decidable (jkC A h k c z d f κ n):=by unfold jkC;(try dsimp only) <;> infer_instance
def jkU(A h k c z d f κ n m l:ℕ):=
 let b:=g7P h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 let t:=jkQ A b κ d f
 0<c∧2≤ m∧A +ₙ b +ₙ 2≤budget ∧
  check (fun i=>decide (jkJ b h k c z d f n t (i +ₙ 2))) (m -ₙ 2)=true ∧
  (m≤l→ jkO h k c z d f n t m)
instance:Decidable (jkU A h k c z d f κ n m l):=by unfold jkU;(try dsimp only) <;> infer_instance
def jk0(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j≤2 then jkC A h k c z d f κ n else jkU A h k c z d f κ n (j -ₙ 2) l)
instance:Decidable (jk0 A h k c z d f κ n l j):=by unfold jk0;(try dsimp only) <;> infer_instance
def jkG(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=jmv b u s b u
 let c:=jmv b u s r t
 let y:=jmv b u s 144503 63003
 0<b∧0<u∧z *ₙ b≤144500∧z *ₙ u≤63000 ∧
  33 *ₙ jkY u≤ s∧40 *ₙ b≤ s +ₙ 40∧k≤κ ∧
  0<q∧144503 *ₙ 20 *ₙ q≤p *ₙ s∧63003 *ₙ q≤p *ₙ jkY u ∧
  117765 *ₙ y *ₙ p *ₙ (2 *ₙ (720 *ₙ n) +ₙ κ *ₙ f)≤ε ^ₙ 2 *ₙ f *ₙ (q *ₙ 2 *ₙ f) ∧
  jk0 (gUn 144500 63000 b u r t z) (jhv b u s) k c (y +ₙ ε +ₙ z *ₙ c) (720 *ₙ n) f κ (jkE 144500 r z L₀) m j
instance:Decidable (jkG b u r t z n m L₀ s f κ ε p q j):=by unfold jkG;(try dsimp only) <;> infer_instance
def jk2(D:aj0)(u r t z n f:ℕ):=
 let κ:=max (jmv D.lo u D.left D.lo u) (jmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=jkY u
 let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
 let q:=s *ₙ v
 D.hi≤251∧0<D.eps ∧
  jkG D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  jkG D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (jk2 D u r t z n f):=by unfold jk2;(try dsimp only) <;> infer_instance
def jkL(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z *ₙ l≤7619∧z *ₙ u≤3284 then gUn 7619 3284 l u r t z
   else gUn 7619 3284 l u 0 0 0) *ₙ 46315<16660167134212416409
instance:Decidable (jkL l u r t z):=by unfold jkL;(try dsimp only) <;> infer_instance
def jkW(W:aEl)(aEG:Bool)(u:ℕ)(D:aj0):=
 let n:=aSa W aEG u
 if aEG=true∧D.first=0 then Below D.hi u D.hi u n
 else if aEG=false∧(D.hi≤229∨229<D.lo)∧jkL D.lo u W.r W.t W.z then
  jk2 D u W.r W.t W.z n (if D.hi≤229 then aFl u else 7732000000)
 else jk2 D u W.r W.t W.z n (117765 ^ₙ 2)
instance:Decidable (jkW W aEG u D):=by unfold jkW;(try dsimp only) <;> infer_instance
theorem gUe {α:Type} (x:ℕ)(f:ℕ→α):gUd x f=f x:=rfl
theorem g7s : g7r = aQ4 := rfl
theorem g7K : g7J = aRe := rfl
theorem g70 : g7Z = aRs := rfl
theorem g7S : g7R = aAd := by unfold g7R; simp only [gUe, g7K, g70] <;> rfl
theorem g7E : g7D = aQ9 := rfl
theorem g7q : g7p = enter := rfl
theorem g7G : g7F = leave := rfl
open Finset
-- Separate the polynomial part from the periodic affine remainder.
theorem g61 (c d:ℤ) (n:ℕ) :
 (∑i∈range n, (c+2*(i:ℤ)*d)) = n*(c+n*d-d) := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
theorem g63 {f g w:ℕ→aQB} (hm:0<m)
 (hg : aQA n (fun i=> amt (g i)))
 (hr : ∀ r:ℕ, r<m → ∃ c d:ℤ,
  amt (w r)=(aQ9 n m r:ℤ)*(c+aQ9 n m r*d-d) ∧
  ∀ i:ℕ, r+m*i<n → amt (f (r+m*i))-amt (g (r+m*i))=c+2*i*d) :
 amt (aRe (aAd n g) (aRt w m)) = ∑i∈range n, amt (f i) := by
 rw [aQO,aQR hg,aQV,add_comm,←eq_sub_iff_add_eq,←sum_sub_distrib]
 rw [←aQX hm (fun i=>amt (f i)-amt (g i)) n]
 refine sum_congr rfl fun r hr' => ?_
 obtain ⟨c,d,hw,h⟩:=hr r (mem_range.mp hr')
 rw [hw,←g61]
 exact sum_congr rfl fun i hi => (h i ((aRa hm).mp (mem_range.mp hi))).symm
theorem g62 {x y m:ℕ} {t:ℤ} (h : (y:ℤ)=x+(m:ℤ)*t) : y%m=x%m := by
 rw [aRb (m:=m) h,←Int.natCast_emod,Int.toNat_natCast]
theorem g64 (a w:ℕ) : amt (g7f a w)=
 (a:ℤ)*(24*(w:ℤ)^3+252*w^2+792*w)-(11*w^4+94*w^3+132*w^2) := by
 change amt (a*(24*w^3+252*w^2+792*w),11*w^4+94*w^3+132*w^2)=_
 simp only [amt]
 push_cast
 rfl
theorem g65 {x y:ℕ→ℕ} (a b w u:ℤ)
 (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
 (hy:∀i:ℕ,i<n→(y i:ℤ)=w+i*u) :
 aQA n (fun i=>amt (g7f (x i) (y i))) := by
 apply aQA.transfer (g:=fun i=>
  let v:=w+i*u
  (a+i*b)*(24*v^3+252*v^2+792*v)-(11*v^4+94*v^3+132*v^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw [g64,hx i hi,hy i hi]
theorem g66 (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (g7g a w b u n) =
 amt (grouped n 6 (fun i=>aRn (a-i*b) (w-i*u))) := by
 let x:=fun i:ℕ=>a-i*b
 let y:=fun i:ℕ=>w-i*u
 have hx : ∀i:ℕ,i<n→(x i:ℤ)=(a:ℤ)+i*(-(b:ℤ)) := by
  intro i hi
  rw [show x i=a-i*b from rfl,Nat.cast_sub (ha _ hi)]
  push_cast
  ring
 have hy : ∀i:ℕ,i<n→(y i:ℤ)=(w:ℤ)+i*(-(u:ℤ)) := by
  intro i hi
  rw [show y i=w-i*u from rfl,Nat.cast_sub (hw _ hi)]
  push_cast
  ring
 change amt (g7J (g7R n (fun i=>g7f (x i) (y i))) (aRt (g7i a w b u n) 6)) =
  amt (grouped n 6 (fun i=>aRn (x i) (y i)))
 rw [g7K,g7S,aQ8 _ _ _ _ hx hy]
 apply g63 (by decide) (g65 _ _ _ _ hx hy)
 intro r _
 let v:=y r%6
 refine ⟨(x r:ℤ)*aQ5 v+(y r:ℤ)*aQ6 v+aQ7 v,
  -3*((b:ℤ)*aQ5 v+(u:ℤ)*aQ6 v),?_,?_⟩
 · change amt (aQ9 n 6 r*(x r*aQ5 v+y r*aQ6 v+aQ7 v+3*(b*aQ5 v+u*aQ6 v)),
    3*aQ9 n 6 r^2*(b*aQ5 v+u*aQ6 v))=_
   simp only [amt]
   push_cast
   ring
 intro i hi
 have hr:r<n:=by omega
 have he:(y (r+6*i):ℤ)=(y r:ℤ)+(↑(6:ℕ):ℤ)*(-((i:ℤ)*u)):=by
  rw [hy _ hi,hy _ hr]
  push_cast
  ring
 rw [aQS,g64,show y (r+6*i)%6=v from g62 he,
    hx _ hi,hy _ hi,hx _ hr,hy _ hr]
 push_cast
 ring
theorem g79 {F f:ℕ→aQB} {g:ℕ→ℕ→ℕ→ℕ→aQB}
 (hm:0<m) (hF:Regular m F)
 (hp:∀(l:ℕ) (x:ℕ→ℕ) (z t:ℤ), (∀i:ℕ,i<l→(x i:ℤ)=z+i*t) →
  aQA l (fun i=>amt (f (x i))))
 (hr:∀x l:ℕ, ∃ c d:ℤ,
  amt (g x p q l)=l*(c+l*d-d) ∧
  ∀ i y:ℕ, (y:ℤ)=x+(m:ℤ)*i*((p:ℤ)-q) → amt (F y)-amt (f y)=c+2*i*d) :
 amt (g7h f g m a b p q n) = amt (clipped F m a b p q n) := by
 let lo:=enter a b p q
 let len:=leave a b p q n-lo
 let x:=fun i:ℕ=>a+(lo+i)*p-(b+(lo+i)*q)
 let z:ℤ:=a+(lo:ℤ)*p-(b+(lo:ℤ)*q)
 have hx : ∀i:ℕ,i<len→(x i:ℤ)=z+i*((p:ℤ)-q) := by
  intro i hi
  have h: b+(lo+i)*q≤a+(lo+i)*p :=
   ((aae.clip a b p q (lo+i) n).mp ⟨by omega,by unfold len at hi;omega⟩).2
  unfold x z
  rw [Nat.cast_sub h]
  push_cast
  ring
 simp only [g7h,g7q,g7G,g7K,g7S,g7E]
 change amt (if len=0 then (0,0) else
  aRe (aAd len (fun i=>f (x i))) (aRt (fun r=>g (x r) p q (aQ9 len m r)) m))
   =amt (grouped len m (fun i=>F (x i)))
 by_cases he:len=0
 · rw [if_pos he,grouped,if_pos he]
 rw [if_neg he,hF.group hm z _ hx]
 apply g63 hm (hp len x z _ hx)
 intro r _
 obtain ⟨c,d,hw,h⟩:=hr (x r) (aQ9 len m r)
 refine ⟨c,d,hw,fun i hi=>h i _ ?_⟩
 rw [hx _ hi,hx r (by omega)]
 push_cast
 ring
theorem g74 (a b p q n:ℕ) :
 amt (g7h g7c g7k 2 a b p q n)=amt (clipped aQC 2 a b p q n) := by
 apply g79 (by decide) aRh
 · intro l x z t hx
   apply aQA.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    18*y*(y+2)^2*(y+4))
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (18*x i*(x i+2)^2*(x i+4),0) =_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨54*(x%2:ℕ),0,?_,?_⟩
 · change amt (l*54*(x%2),0)=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= g62 (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (aQC y)-amt (18*y*(y+2)^2*(y+4),0)=_
 rw [aQN,he]
 simp only [amt]
 push_cast
 ring
theorem g76 (a b p q n:ℕ) :
 amt (g7h g7e g7m 2 a b p q n)=amt (clipped aQE 2 a b p q n) := by
 apply g79 (by decide) aRk
 · intro l x z t hx
   apply aQA.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    9*y*(y-2)*(y+2)^2)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (9*x i^2*(x i+2)^2,18*x i*(x i+2)^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨27*(x%2:ℕ)*(1+2*(x:ℤ)),54*(x%2:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt ((27*(x%2))*l*(1+2*x+2*(p*l+q)),(27*(x%2))*l*2*(q*l+p))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= g62 (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (aQE y)-amt (9*y^2*(y+2)^2,18*y*(y+2)^2)=_
 rw [aQW,he]
 simp only [amt]
 push_cast
 rw [hy]
 ring
theorem g75 (a b p q n:ℕ) :
 amt (g7h g7d g7l 6 a b p q n)=amt (clipped aQD 6 a b p q n) := by
 apply g79 (by decide) aRj
 · intro l x z t hx
   apply aQA.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    2*y^4-8*y^3-12*y^2+72*y)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (2*x i^4+72*x i,8*x i^3+12*x i^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨(aQ0 (x%6):ℤ)-54-32*(x%3:ℕ)*x,-96*(x%3:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt (l*(aQ0 (x%6)+3*(32*(x%3))*(q*l+p)),l*(54+(32*(x%3))*(x+3*(p*l+q))))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%6=x%6:= g62 (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 have hd:y%3=x%3:= g62 (t:=2*(i:ℤ)*(p-q:ℤ)) (by rw[hy];push_cast;ring)
 change amt (aQD y)-amt (2*y^4+72*y,8*y^3+12*y^2)=_
 rw [aQT,he,hd,←aRf]
 simp only [amt]
 push_cast
 rw [hy]
 ring
theorem g78 (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (g7j a w b u n)=amt (running a w b u n) := by
 simp only [g7j,gUe,g7K,g7s,running,aQO,aQL,
   g66 ha hw,g74,g76,g75] <;> rfl
theorem g7U(a w b u n:ℕ) : amt (g7T a w b u n)=amt (aRp a w b u n):=by
 simp only [g7T,gUe,aRp]
 refine g78 ?_ ?_
 · intro i hi
   have he:(i+1)*b≤a:=
    (Nat.mul_le_mul_right b (lt_min_iff.mp (lt_min_iff.mp hi).2).1).trans (Nat.div_mul_le_self ..)
   rw [Nat.succ_mul] at he
   change i*b≤a-b
   omega
 · intro i hi
   have he:(i+1)*u≤w:=
    (Nat.mul_le_mul_right u (lt_min_iff.mp (lt_min_iff.mp hi).2).2).trans (Nat.div_mul_le_self ..)
   rw [Nat.succ_mul] at he
   change i*u≤w-u
   omega
theorem g7C(a w b u z:ℕ) : amt (g7B a w b u z)=amt (headI a w b u z):=by
 unfold g7B
 split
 · rfl
 next h=>
  have hb:0<b:=by omega
  have hu:0<u:=by omega
  rw [g7U,aRq hb hu,aRR hb hu,mul_sum]
  exact sum_congr rfl (fun _ _=>(aQ2 ..).symm)
theorem g7u(a w b u r t z:ℕ) :
 amt (g7t a w b u r t z)=amt (aRH a w b u r t z):=by
 simp only [g7t,g7K,aRH,aQO,g7C,g7U] <;> rfl
theorem gUo : gUn=aRY:=by
 funext a w b u r t z
 simp only [gUn,aRY,gUe]
 apply congrArg (fun x:ℕ=>x/864)
 change (g7t a w b u r t z).1-(g7t a w b u r t z).2=(aRH a w b u r t z).1-(aRH a w b u r t z).2
 have he:=g7u a w b u r t z
 simp only [amt] at he
 omega
theorem g7y : g7x = aRK := rfl
theorem g7w : g7v = aRJ := rfl
theorem g7Y : g7X = aSo := rfl
theorem g7W : g7V = aSn := rfl
theorem g7M : g7L = aR3 := by unfold g7L; simp only [gUe, g7w, g7y, g7S, g7W, g7Y] <;> rfl
theorem g7I : g7H = aRW := rfl
theorem g7A : g7z = aRN := by unfold g7z; simp only [g7I, g7M] <;> rfl
theorem g7Q : g7P = aSb := by unfold g7P; simp only [gUe, g7I, g7M] <;> rfl
theorem g7o : g7n = aRy := by unfold g7n; simp only [gUe, g7I, g7M] <;> rfl
theorem g7O : g7N = aR7 := by unfold g7N; simp only [gUe, g7M] <;> rfl
theorem jkT : jkS = aR9 := rfl
theorem jkK : jkJ = aRT := by unfold jkJ; simp only [g7Q] <;> rfl
theorem jkP : jkO = aR1 := by unfold jkO; simp only [g7A] <;> rfl
theorem jkF : jkE = aDe := rfl
theorem jkZ : jkY = ajQ := rfl
theorem jkI : jhv = hv := by unfold jhv; simp only [gUe, jkZ] <;> rfl
theorem jkN : jmv = mv := by unfold jmv; simp only [gUe, jkZ] <;> rfl
theorem jkR : jkQ = pay := rfl
theorem jkD : jkC = aRA := by unfold jkC;simp only [jkT,g7o,g7O,jkR] <;> rfl
theorem jkV : jkU = aSj := by unfold jkU;simp only [jkK,jkP,g7Q,jkR] <;> rfl
theorem jk1 : jk0 = aSq := by unfold jk0;simp only [jkD,jkV] <;> rfl
theorem jkH : jkG = aRM := by unfold jkG;simp only [jkN,jkI,jkF,jkZ,gUo,jk1] <;> rfl
theorem jk3 : jk2 = aSu := by unfold jk2;simp only [jkN,jkZ,jkH] <;> rfl
theorem jkM : jkL = asH := by unfold jkL;simp only [gUo] <;> rfl
theorem jkX : jkW = aSm := by unfold jkW;simp only [jk3,jkM] <;> rfl
def jk6(W:aEl)(aEG:Bool)(u v:ℕ):ℕ→ List aj0→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>(gUd D.lo fun lo=> gUd D.hi fun hi=> gUd D.left fun left=> gUd D.right fun right=> gUd D.eps fun eps=> gUd D.first fun first=> gUd D.last fun last=>
  decide (lo≤l∧jkW W aEG u ⟨lo,hi,left,right,eps,first,last⟩)) && jk6 W aEG u v (D.hi+1) L
theorem jk7(l:ℕ) : jk6 W aEG u v l L=aRE W aEG u v l L := by
 induction L generalizing l with
 | nil=>rfl
 | cons d ds ih=>simp only [jk6,aRE,gUe,jkX,ih] <;> rfl
def jla(W:aEl)(aEG:Bool):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (109<aSt aEG i+W.t)
 | i,L::M=>gUd i fun i=>jk6 W aEG i (aSp W aEG) (aRU W aEG i) L &&
  jla W aEG (i+1) M
def jk8(W:aEl)(a v:ℕ):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (aSI W v< i)
 | i,L::M=>gUd i fun i=>jk6 W false i (aSH W a) (aRU W false i) L &&
  jk8 W a v (i+1) M
theorem jlb(i:ℕ) : jla W aEG i M=aSf W aEG i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [jla,aSf,gUe,jk7,ih]
theorem jk9(i:ℕ) : jk8 W a v i M=aSN W a v i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [jk8,aSN,gUe,jk7,ih]
def jlc(W:aEl)(a v:ℕ)(M N:List (List aj0)):=
 decide (0<W.c) && aP2 (jlh W a v) && jk8 W a v 3 M && jla W true 3 N
theorem sound{M N:List (List aj0)}(h:jlc W a v M N=true) : aWE W a v := by
 apply aXD.sound (M:=M) (N:=N)
 simpa only [jlc,aXD,jlb,jk9] using h
def jk4(v:ℕ)(W:aEl)(aEG:Bool):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (aSI W v<aSt aEG i)
 | i,L::M=>gUd i fun i=>jk6 W aEG i (aSp W aEG) (aRU W aEG i) L &&
  jk4 v W aEG (i+1) M
theorem jk5(i:ℕ) : jk4 v W aEG i M=aSK v W aEG i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [jk4,aSK,gUe,jk7,ih]
def jlf(W:aEl)(a v:ℕ)(M N:List (List aj0)):=
 decide (0<W.c) && aSO W v && jk8 W a v 3 M && jk4 v W true 3 N
theorem trim{M N:List (List aj0)}(h:jlf W a v M N=true) : Trimmed W a v := by
 apply aSS.sound (M:=M) (N:=N)
 simpa only [jlf,aSS,jk5,jk9] using h
theorem jld (M N : List (List aj0)) :
    jlc W a v M N = aXD W a v M N := by
  simp only [jlc,aXD,jlb,jk9]
theorem jlg (M N : List (List aj0)) :
    jlf W a v M N = aSS W a v M N := by
  simp only [jlf,aSS,jk5,jk9]
end aaa.aaq.jkB
end
end FundTaxSpeedScope
section
namespace aaa.aaq
open aeP Raw aae
def aWh(b u:ℕ):=
 (u=3∧15≤b∧b≤45)∨(u=4∧18≤b∧b≤42)
instance {b u:ℕ}:Decidable (aWh b u):=by unfold aWh;infer_instance
def aWJ(W:aEl)(A U:ℕ)(L:aWg)(extra b u:ℕ):=
 let V:=L.aXv
 decide (aPo b u (W.agx u) true ∨
  (((5≤u∧u≤12∧b≤aSA.limit u)∨aWh b u)∧primary.agx u≤W.agx u) ∨
  (V.r≤W.r+b∧V.t≤W.t+u∧W.z≤V.z∧aPe b u (W.agx u) V.z ∧
   0<L.degree∧0<L.width∧A≤L.degree+b∧U≤L.width+u ∧
   aPo b u (V.agx u+extra) true))
structure aWf where
 aXv:aEl
 degree:ℕ
 width:ℕ
 ready:aWE aXv degree width
 aWL:aWg
 extra:ℕ
 done:aEO aXv (aWJ aXv degree width aWL extra)=true
def aWf.charge(C:aWf)(u:ℕ):=
 max (C.aXv.agx u) (C.aWL.aXv.agx u+C.extra)
def aWK(W:aEl)(C:aWf)(A U:ℕ)(b u n e v:ℕ):=
 let V:=C.aXv
 let burden:=n+251+C.charge (U-v)
 let m:=target-burden-1
 decide (aPo e v (W.agx v) true ∨
  (V.r≤b+e∧V.t≤u+v∧aPe b u (primary.agx u) V.z∧aPe e v (W.agx v) V.z ∧
   0<C.degree∧0<C.width∧A≤C.degree+e∧U≤C.width+v∧burden<target∧aPo e v m true))
def aXu(W:aEl)(A U:ℕ)(next:ℕ→ℕ→aWf)(b u n:ℕ):=
 decide (W.r≤b∧W.t≤u∧aPe b u (primary.agx u) W.z ∧
   n+251+W.agx U<target) &&
  aEO W (fun e v=>
   decide (v≤12∧e≤aSA.limit v∧Below e v (251+e) (109+v) (W.agx v)) &&
    (decide ((priority b u<priority e v∨aWh e v)∧primary.agx v≤W.agx v)
      || aWK W (next e v) A U b u n e v))
structure aWe(b u:ℕ):Prop where
 ready:∃(W:aEl) (A U n:ℕ) (next:ℕ→ℕ→aWf),
  Compact b u (primary.agx u) A U∧Trimmed W A U∧aPo b u n true ∧
   aXu W A U next b u n=true
end aaa.aaq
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
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{W:aEl}{A U floor:ℕ}
theorem aXA(src:Source ρ fam R E)(fit:ajh fam 131961)
  (h:Rich fam jets R H (primary.agx (Raw.index H)))(pick:aVM fam jets R H)
  (gridBound:∀{S₀ G:ahI k}{n:ℕ},Seed fam jets S₀→Rich fam jets S₀ G n→aWh G.totalDegree (Raw.index G) →
   (akt fam jets G).card≤primary.agx (Raw.index G))
  (noHigh:∀{S₀ Q:ahI k},Seed fam jets S₀→Rich fam jets S₀ Q (primary.agx (Raw.index Q)) →
   5≤Raw.index Q→Raw.index Q≤12→Q.totalDegree≤aSA.limit (Raw.index Q)→False)
  (aav:aWe H.totalDegree (Raw.index H)):False:=by
 obtain⟨q⟩:=src.table
 obtain⟨W,A,U,n,next,hs,hw,graph,ok⟩:=aav.ready
 have hn:=h.graph q src.seed (aPt graph) (fun _=>rfl)
 rw[aXu,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩:=ok
 obtain⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩:=aVP src fit h hn hs hw h₁ h₂ h₃ h₄
  (by
   intro e v ht
   have h₆:=aP7 h₅ ht
   rw[Bool.and_eq_true,decide_eq_true_eq] at h₆
   exact h₆.1.2.2)
 have ht:=aP7 h₅ (h'.possible src.seed hk)
 rw[Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
 obtain⟨⟨hu,hb,_⟩,hx|ht⟩:=ht
 · obtain⟨reason,agx⟩:=of_decide_eq_true hx
   rcases reason with hp|hg
   · exact h'.aaS.not_ge ((pick.1 G h'.toAtom ⟨hu,hb⟩ hp).trans agx)
   exact h'.aaS.not_ge ((gridBound src.seed h' hg).trans agx)
 unfold aWK at ht
 rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
 · exact h'.aPM q src.seed (aPt he)
 let C:=next G.totalDegree (Raw.index G)
 let V:=C.aXv
 have hm:(akt fam jets G).card≤target-(n+251+C.charge (U-Raw.index G))-1:=
  h'.graph q src.seed (aPt choice) (fun _=>rfl)
 have hrH:Rich fam jets R₀ H (primary.agx (Raw.index H)):=
  ⟨⟨h.prime,hd,h.positive⟩,h.full,h.aaS⟩
 have hrG:Rich fam jets R₀ G (W.agx (Raw.index G)):=
  ⟨hg.toAtom,h'.full,h'.aaS⟩
 have hp:asc fam jets R₀ (H*G) V:=
  hg.aK5 q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
 have hu':Raw.index R₀≤U-Raw.index G+Raw.index (H*G):=by
  rw[aGc h.prime.ne_zero h'.prime.ne_zero];omega
 have hc:(akt fam jets (H*G)).card+251+C.charge (U-Raw.index G)<target:=by
  rw[akt,aPy]
  have hb:=(card_union_le (akt fam jets H) (akt fam jets G)).trans (Nat.add_le_add hn hm)
  unfold akt at hb
  change n+251+C.charge (U-Raw.index G)<target at fee
  omega
 obtain⟨Q,hQ⟩:=hr.aXB (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
 change 0<C.degree at pa
 change 0<C.width at pv
 change A≤C.degree+G.totalDegree at ca
 change U≤C.width+Raw.index G at cv
 obtain⟨hq,hq'⟩:=hQ.aWG q hr C.ready pa pv
  (by rw[aSH,ite_eq_right (Nat.ne_of_gt pa),
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[aSI,ite_eq_right (Nat.ne_of_gt pv),aGc h.prime.ne_zero h'.prime.ne_zero];omega) hp
 have test:=aP7 C.done (hq.possible hr hq')
 unfold aWJ at test
 rcases of_decide_eq_true test with hstop|⟨hkind,hpr⟩|⟨r₁,t₁,hz,hoff,pa',pv',ca',cv',bound⟩
 · exact hq.aPM q hr (aPt hstop)
 · rcases hkind with ⟨h5,h12,hlim⟩|hlg
   · exact noHigh hr ⟨hq.toAtom,hq.full,lt_of_le_of_lt hpr hq.aaS⟩ h5 h12 hlim
   · exact hq.aaS.not_ge ((gridBound hr hq hlg).trans hpr)
 let L:=C.aWL
 let T:=L.aXv
 have hcard:=hq.graph q hr (aPt bound) (fun _=>rfl)
 have hprior:asc fam jets R₀ (H*G*Q) T:=by
  refine⟨hQ.joint,?_⟩
  rw[map_mul,map_mul]
  have oh:=(aWF hf₁ hz).sound
  have og:=(aWF hf₂ hz).sound
  have hrel:=hQ.coprime
  rw[map_mul] at hrel
  exact(((hrH.aE7 q.toSetup oh).two (hrG.aE7 q.toSetup og) hg.coprime).two
   (hq.aE7 q.toSetup hoff.sound) hrel).narrow le_rfl le_rfl
   (r₁.trans (Nat.add_le_add_right hd₁ _)) (t₁.trans (Nat.add_le_add_right hd₂ _)) le_rfl
 have htR:=aGa hr.ne hQ.joint
 have hne:=mul_ne_zero h.prime.ne_zero h'.prime.ne_zero
 rw[aGc hne hq.prime.ne_zero,aGc h.prime.ne_zero h'.prime.ne_zero] at htR
 have hu'':Raw.index R₀≤U-Raw.index G-Raw.index Q+Raw.index (H*G*Q):=by
  rw[aGc hne hq.prime.ne_zero,aGc h.prime.ne_zero h'.prime.ne_zero]
  omega
 have hch:(akt fam jets (H*G*Q)).card+251+T.agx (U-Raw.index G-Raw.index Q)<target:=by
  have hle:(akt fam jets (H*G*Q)).card≤(akt fam jets (H*G)).card+(akt fam jets Q).card:=by
   rw[akt,aPy];exact card_union_le ..
  have ad3:T.agx (U-Raw.index G-Raw.index Q)+T.agx (Raw.index Q)≤C.charge (U-Raw.index G):=by
   rw[←aEl.aE5,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
  have hcost':T.agx (U-Raw.index G-Raw.index Q)+ (T.agx (Raw.index Q)+C.extra)≤C.charge (U-Raw.index G):=by
   rw[←add_assoc,←aEl.aE5,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_max_right ..
  change _≤T.agx (Raw.index Q)+C.extra at hcard
  omega
 obtain⟨B,hB⟩:=hr.aXB (W:=T) q.toSetup hQ.joint hu'' hch
 change 0<L.degree at pa'
 change 0<L.width at pv'
 change C.degree≤L.degree+Q.totalDegree at ca'
 change C.width≤L.width+Raw.index Q at cv'
 obtain⟨hx,hx'⟩:=hB.aWG q hr L.ready pa' pv'
  (by rw[aSH,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[aSI,ite_eq_right (Nat.ne_of_gt pv'),aGc hne hq.prime.ne_zero,
     aGc h.prime.ne_zero h'.prime.ne_zero];omega) hprior
 exact hx.aPM q hr (aPt (of_decide_eq_true (aP7 L.done (hx.possible hr hx'))))
end aaa.adI
end
namespace aaa.Biv
def aXx:List aVO:=[⟨786572,38078,15333,29241,226,175,3,1,189657215,62952148464217459⟩,⟨912988,38078,15333,29403,226,177,3,1,188086182,64076233229562821⟩,⟨924542,37324,16002,28472,154,172,2,1,334155983,94025648383270136⟩,⟨936340,37324,16002,28482,154,172,2,1,334283609,94072639910025377⟩,⟨950616,37324,16002,28482,152,174,2,1,329976818,95217499813282880⟩,⟨968033,37324,16002,28483,150,174,2,1,330776371,95408598573094743⟩,⟨1022515,38078,15333,29544,226,179,3,1,186235996,65104839666758659⟩,⟨1098708,37324,16002,28706,168,174,2,1,326377710,94783133886419170⟩,⟨1221089,37324,16002,28706,152,174,2,1,333090521,96334165896596516⟩,⟨1432495,35628,16287,27571,147,176,2,1,325421934,95343834941034157⟩,⟨1604484,35628,16287,27656,134,176,2,1,329738813,96646104892630037⟩]
theorem aXw:adI.aVN 5 4 9440000000000000 217 93:=
 aWd.sound (xs:=aXx) Kq
end aaa.Biv
namespace aaa.aaq
open aeP Raw aae
def aXC:aEl:=⟨1,245,105,0,[]⟩
def aXF:aWg:=⟨aXC,2,1,aaa.aaq.jkB.sound (M:=[]) (N:=[]) Kq,by decide+kernel⟩
def aXE:aWf:=⟨aXC,2,1,aXF.ready,aXF,0,by decide+kernel⟩
def aWM:aEl:=⟨2580,5,4,3,[37,35,32,29,26,21,15,8]⟩
namespace aWi
def aSG:List (List aj0):=[
 [⟨38,44,1480,1720,1713428845,1,1⟩,⟨45,217,1760,8640,3834874701,1,1⟩],
 [⟨36,109,1400,4320,3793556681,1,1⟩,⟨110,217,4360,8640,5364108355,1,1⟩],
 [⟨33,55,1280,2160,3454332920,1,1⟩,⟨56,217,2200,8640,6898095848,1,1⟩],
 [⟨30,47,1160,1840,3902935090,1,1⟩,⟨48,217,1880,8640,8444033488,1,1⟩],
 [⟨27,82,1040,3240,6109928371,1,1⟩,⟨83,217,3280,8640,10006922323,1,1⟩],
 [⟨22,54,840,2120,5721792942,1,1⟩,⟨55,217,2160,8640,11590959918,1,1⟩],
 [⟨16,41,600,1600,5659600873,1,1⟩,⟨42,217,1640,8640,13199943780,1,1⟩],
 [⟨9,24,495,920,5731651397,1,1⟩,⟨25,217,960,8640,14837414845,1,1⟩],
 [⟨4,43,1680,1680,7193050565,1,1⟩,⟨44,217,1720,8640,16506715011,1,1⟩],
 [⟨4,124,627,4920,15967745091,4,1⟩,⟨125,217,4960,8640,18211011899,1,1⟩],
 [⟨5,177,693,7040,21066922676,4,1⟩,⟨178,217,7080,8640,19953310074,1,1⟩],
 [⟨5,202,759,8040,24633791592,4,1⟩,⟨203,217,8080,8640,21736456529,1,1⟩],
 [⟨5,217,825,8640,30220606063,4,1⟩],
 [⟨6,217,891,8640,32598655105,4,1⟩],
 [⟨6,217,957,8640,35034533960,4,1⟩],
 [⟨6,217,1023,8640,37530986249,4,1⟩],
 [⟨7,217,1089,8640,40090591913,4,1⟩],
 [⟨7,217,1155,8640,42715771237,4,1⟩],
 [⟨7,217,1221,8640,45408789430,4,1⟩],
 [⟨8,217,1287,8640,48171761729,4,1⟩],
 [⟨8,217,1353,8640,51006658912,4,1⟩],
 [⟨8,217,1419,8640,53915313143,4,1⟩],
 [⟨9,217,1485,8640,56899424052,4,1⟩],
 [⟨9,217,1551,8640,59960564963,4,1⟩],
 [⟨9,217,1617,8640,63100189190,4,1⟩],
 [⟨10,217,1683,8640,66319636330,4,1⟩],
 [⟨10,217,1749,8640,69620138487,4,1⟩],
 [⟨10,217,1815,8640,78270409208,4,1⟩],
 [⟨11,217,1881,8640,81931625779,4,1⟩],
 [⟨11,217,1947,8640,85679118315,4,1⟩],
 [⟨11,217,2013,8640,89513838356,4,1⟩],
 [⟨12,217,2079,8640,93436655479,4,1⟩],
 [⟨12,217,2145,8640,97448362234,4,1⟩],
 [⟨12,217,2211,8640,101549678867,4,1⟩],
 [⟨13,217,2277,8640,105741257823,4,1⟩],
 [⟨13,217,2343,8640,110023688017,4,1⟩],
 [⟨13,217,8640,8640,97028805429,1,1⟩],
 [⟨14,217,8640,8640,100816459658,1,1⟩],
 [⟨14,217,8640,8640,104682379982,1,1⟩],
 [⟨14,217,8640,8640,108626882803,1,1⟩],
 [⟨15,217,8640,8640,112650245937,1,1⟩],
 [⟨15,217,8640,8640,116752711135,1,1⟩],
 [⟨15,217,8640,8640,120935158601,1,1⟩],
 [⟨16,217,8640,8640,125200216740,1,1⟩],
 [⟨16,217,8640,8640,129545057865,1,1⟩],
 [⟨16,217,8640,8640,133969799650,1,1⟩],
 [⟨17,217,8640,8640,138474534099,1,1⟩],
 [⟨17,217,8640,8640,143059329213,1,1⟩],
 [⟨17,217,8640,8640,152330600310,1,1⟩],
 [⟨18,217,8640,8640,157192358829,1,1⟩],
 [⟨18,217,8640,8640,162135734976,1,1⟩],
 [⟨18,217,8640,8640,167160728161,1,1⟩],
 [⟨19,217,8640,8640,172267319576,1,1⟩],
 [⟨19,217,8640,8640,177455473311,1,1⟩],
 [⟨19,217,8640,8640,182725137390,1,1⟩],
 [⟨20,217,8640,8640,188076244736,1,1⟩],
 [⟨20,217,8640,8640,193508714065,1,1⟩],
 [⟨20,217,8640,8640,199022450722,1,1⟩],
 [⟨21,217,8640,8640,204617347453,1,1⟩],
 [⟨21,217,8640,8640,210293285123,1,1⟩],
 [⟨21,217,8640,8640,216050133387,1,1⟩],
 [⟨22,217,8640,8640,221887751314,1,1⟩],
 [⟨22,217,8640,8640,227805987959,1,1⟩],
 [⟨22,217,8640,8640,233804682903,1,1⟩],
 [⟨23,217,8640,8640,239883666756,1,1⟩],
 [⟨23,217,8640,8640,246042761613,1,1⟩],
 [⟨23,217,8640,8640,252281781496,1,1⟩],
 [⟨24,217,8640,8640,258600532748,1,1⟩],
 [⟨24,217,8640,8640,264998814410,1,1⟩],
 [⟨24,217,8640,8640,271476418568,1,1⟩],
 [⟨25,217,8640,8640,278033130678,1,1⟩],
 [⟨25,217,8640,8640,284668729865,1,1⟩],
 [⟨25,217,8640,8640,291382989205,1,1⟩],
 [⟨26,217,8640,8640,298175675986,1,1⟩],
 [⟨26,217,8640,8640,305046551952,1,1⟩],
 [⟨26,217,8640,8640,311995373525,1,1⟩],
 [⟨27,217,8640,8640,319021892023,1,1⟩],
 [⟨27,217,8640,8640,326125853851,1,1⟩],
 [⟨27,217,8640,8640,333307000686,1,1⟩],
 [⟨28,217,8640,8640,340565069649,1,1⟩],
 [⟨28,217,8640,8640,347899793462,1,1⟩],
 [⟨28,217,8640,8640,355310900597,1,1⟩],
 [⟨29,217,8640,8640,366493630921,1,1⟩],
 [⟨29,217,8640,8640,374118557988,1,1⟩],
 [⟨29,217,8640,8640,381819577429,1,1⟩],
 [⟨30,217,8640,8640,389596401399,1,1⟩],
 [⟨30,217,8640,8640,397448738314,1,1⟩],
 [⟨30,217,8640,8640,405376292949,1,1⟩],
 [⟨31,217,8640,8640,413378766535,1,1⟩],
 [⟨31,217,8640,8640,421455856843,1,1⟩],
 [⟨31,217,8640,8640,429607258271,1,1⟩],
 [⟨32,217,8640,8640,437832661916,1,1⟩]]
def far:List (List aj0):=aSy 123 (aSz 123 9 36 0x220f775c9dde0883bfd6c69d8220e8922adb50883852cc4b5c220da20bc4a108834c4afe9b8220cc212a50f0883152f9ae44220be92da7d3) 36 0
theorem valid:Trimmed aWM 217 93:=
 aaa.aaq.jkB.trim (M:=aSG) (N:=far) Kq
end aWi
def aWO:aEl:=⟨2575,16,7,3,[17,14,9,3]⟩
namespace aWj
def aSG:List (List aj0):=[[⟨18,18,680,680,1079740145,1,1⟩,⟨19,66,720,2600,2103159303,1,1⟩,⟨67,206,2640,8200,3732345369,1,1⟩],[⟨15,130,560,5160,4141312073,1,1⟩,⟨131,206,5200,8200,5220507048,1,1⟩],[⟨10,102,360,4040,4710483985,1,1⟩,⟨103,206,4080,8200,6712865699,1,1⟩],[⟨4,52,231,2040,4837033310,1,1⟩,⟨53,206,2080,8200,8216247477,1,1⟩],[⟨3,191,297,7600,11043882895,4,1⟩,⟨192,206,7640,8200,9735345722,1,1⟩]] ++ aSz 206 84 5 0x8daf5f7618b42369c57be62d08d9edff466f42365af66a10d08d8eaef7acbc2361ad0855ac08d7ecd2cb030235cc9a25d3808d6b77cd5a042358f743095208d5c5659cb0c235538f27b9808d4d856fde5c23518ed7a4c908d3f05a8aad4234df918198c08d30d797a504234a77d7f89308b22fbca301822c70b39ccc908b1572c71e0822c3b35e6b0c08b083d0e1c5c22c07064cab008afb5b170ac022bd4269d80908aeecd5137d022ba2988400308ae29422800c22b725d833c108ad6afe64a7022b4376f22ef08acb20ec5d2022b15e5f6b6808abfe777843c222e9ab7fc82088b503bc0370222bec83ec0e088aa75ddca64222953c9faf6088a03dee62a822259f2ff5dd08891b51b162c222340a2dc1408888650c51702220f725dcd50887f6924c0dc221ec2aa8dae08876c14b9fe4221ca35fcf860886e6e75832c221a9906ca5e088666e5a3ccc2218a3467b070885ec03e58642216c1ea18230885763356a382214f4afc9e808850561b5a5422133b46e4bc08849978cede02091954df3590883e8df10ce4208ee75ec04508238bf130f34208d7c9c5b360823337482cb0208c2350b9fb0822df4066758208adacc132608228f256bd082089a24203b3082242eca79c8208878c6f3560821fa5712c1420875d4db3b60821b51cfcf742085caf1117208215473aed602084db577fa8082119d6e6bdc2083f5a8b4520820e18270ff822031846dfac
def far:List (List aj0):=aSy 117 (aSz 117 12 37 0x824306c793a02090489daf690823f44be03c4208f5b6821470823b9d208e80208e74cfe45f082380ffe1adc208d94d6f22f082349d574018208cbb7b887b08231451cffcc208be8b7d3ff) 37 0
theorem valid:aWE aWO 206 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWj
def aWR:aEl:=⟨1500,22,10,10,[]⟩
namespace aWk
def aSG:List (List aj0):=[[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,206,2360,8200,2862640784,1,1⟩],[⟨2,118,4680,4680,3012487951,1,1⟩,⟨119,206,4720,8200,4007772716,1,1⟩],[⟨2,206,8200,8200,5137397672,4,1⟩]] ++ aSz 206 86 3 0x8f9d6e757fa023e54cda734608f8d0c0d4fc823e13e1defc008f7cf8c0a0c423dd433fd24108f6d354ad8e42458975fd35c0915abd93bd1c2454cc7476b008f4bba4fd03823d115c8e41308f3d0862d55c23cd7388c80408f2ea879b5bc23c9e5dee7b208f209b3da4d423c66cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308cebadb8c34423395bed999608cdf4734771023364d11170008cd336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244229ffa7932eb08a7b697fa89c229dbfc50e0708a72aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0088261a7882a02208f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far:List (List aj0):=aSy 114 (aSz 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:aWE aWR 206 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWk
def aWQ:aWg:=⟨aWR,206,91,aWk.valid,by decide+kernel⟩
def aWP:aWf:=⟨aWO,206,91,aWj.valid,aWQ,35047489041421500,by decide+kernel⟩
def aWS:aEl:=⟨2566,17,7,3,[16,13,8,2]⟩
namespace aWl
def aSG:List (List aj0):=[[⟨17,19,640,720,1108773777,1,1⟩,⟨20,139,760,5520,3057226776,1,1⟩,⟨140,205,5560,8160,3716724920,1,1⟩],[⟨14,130,520,5160,4134083820,1,1⟩,⟨131,205,5200,8160,5198665175,1,1⟩],[⟨9,99,320,3920,4632113117,1,1⟩,⟨100,205,3960,8160,6684776682,1,1⟩],[⟨3,51,231,2000,4781650954,1,1⟩,⟨52,205,2040,8160,8181852137,1,1⟩],[⟨3,175,297,6960,10544515441,4,1⟩,⟨176,205,7000,8160,9694560274,1,1⟩]] ++ aSz 205 84 5 0x8dad2f500a0023693c631a3d08d9cc731090023652c14fed708d8cad0b0ca823612f5af0cc08d7ce18b5d2c235c527b642908d69a5eb600c235885706ebd08d5a9984a5382354cc51f45608d4bdd1e9dbc23512747047808d3d7152db2c234d9675526b08d2f56b54c6822ca1a011b6c08b218dd3ceec22c6b20d090d08b141735afa022c35eba0f0c08b06f35b185c22c02027440d08afa22bc673022bcf671b45408aeda5c96c1022b9e1b42d9d08ae17ce888dc22b6e20702fc08ad5a875af1c22b3f77fc78908aca28c1362022b12230fe6008abefe0e8354222e6229be5c088b428927dc4222bb775479b088a9a871c4b42229221a88b30889f7dbea0302225721360390889106d1d77c22231692ffd708887c2b781082220d0038d3c0887ed248265c221e9e56dd120887635b887b4221c81cea53a0886ded60f920221a7a0626a608865f74bb3fc221886b869980885e52bec8602216a7b10c9308856fecf875c2214dcaeaef50884ffa5bd828221325612e43082494402cca820918167b3450823e471b6558208ed68bf3cb082387f388c24208d6d7b8f5808232fe036958208c15c9097e0822dc0f5c228208acec59bef08228c51ceec0208997a60ed108224070f3eb820886f80218f0821f82e1fed0208755482e320821b3420b2d42085c4a72ea208215302f50342084d617d40e082118a6ec2902083f16559ff0820e0900552c220314f4490c
def far:List (List aj0):=aSy 117 (aSz 117 12 37 0x8242f6388c782090448722680823f34998af0208f576cade60823b8d6a64a4208e70f082fa0823800ba42a4208d9114abda082348e89ffbc208cb7d7774d0823136cae1e8208be533232c) 37 0
theorem valid:aWE aWS 205 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWl
def aWV:aEl:=⟨1500,22,10,10,[]⟩
namespace aWm
def aSG:List (List aj0):=[[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,205,2360,8160,2855647919,1,1⟩],[⟨2,118,4680,4680,3012487951,1,1⟩,⟨119,205,4720,8160,3997951085,1,1⟩],[⟨2,205,8160,8160,5124729471,4,1⟩]] ++ aSz 205 86 3 0x8f9b62b89acc23e4ccd8ac5b08f8b17989e7823e0c3dc89b208f7b1b06dda423dcce9b88fb08f6b6dbf276c2458290f6487091590efc6e4c245463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08f2d3708a4b023c98bf0a63f08f1f3d1a32c823c617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408cde41887b7423360dad3c3308cd241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d7908a7ae494edd0229d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742208ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far:List (List aj0):=aSy 114 (aSz 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:aWE aWV 205 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWm
def aWU:aWg:=⟨aWV,205,91,aWm.valid,by decide+kernel⟩
def aWT:aWf:=⟨aWS,205,91,aWl.valid,aWU,31626878823231600,by decide+kernel⟩
def aWW:aEl:=⟨2556,18,7,3,[15,12,7]⟩
namespace aWn
def aSG:List (List aj0):=[[⟨16,19,600,720,1106611293,1,1⟩,⟨20,168,760,6680,3356379721,4,1⟩,⟨169,204,6720,8120,3700379406,1,1⟩],[⟨13,129,480,5120,4110035584,1,1⟩,⟨130,204,5160,8120,5175811841,1,1⟩],[⟨8,94,280,3720,4504016613,1,1⟩,⟨95,204,3760,8120,6655392606,1,1⟩],[⟨2,51,231,2000,4772354581,1,1⟩,⟨52,204,2040,8120,8145880938,1,1⟩],[⟨3,190,297,7560,10974442468,4,1⟩,⟨191,204,7600,8120,9651921329,1,1⟩]] ++ aSz 204 84 5 0x8daafaf277382368b23d7e9208d9aaa3eb5a02364a7b8b2e308d8aa6f819a42360b0a50dc40837af1cc72bc235bda52d2fc08d67d00759602358129e681208d58d8b634bc23545eb4365a08d4a30dcfcdc2350bebb6dad08d3bd915c47422cd32d9e19008b2dd1f4fb5822c9bb33ef8f08b201c09009822c657ec61bc08b12b7d9a3d022c309244cb908b05a5e7936c22bfcefae8a008af8e6abb4c822bca98d63f508aec7a9662e022b998f6afc508ae0620e8f5422b69d4f43cd08ad49d70c18422b3b6acd97c08ac92d0dee0c2230e5221c5a088be112a20dc222e28be4e37088b349faf2b4222b818cdd36088a8d7a5c1e42228ef94e99f0889eba3da5b0222544300cb8088905574ec702222ebc01887088871d5e3bdc2220a8221cd40887e387736d0221e7948329c08875a747b1cc221c5f8845d10886d6980cb98221a5a54f901088657d84cd382218697ec7680885de29b64c422168cd1bdf10885697dbbac82214c40cf9e40884f9c25d0e422130ee0e8bf08248ee1b213820916ced58340823dfe397f94208ec5392d2e082383d6ae450208d5de1478408232c2e65f24208c07cecf340822d8c298e78208ac2540605082289646361020898ca6e2df08223ddd7b408208865de7ea70821f5ef9160c20874cf0bb370821b153c60902085be1b412c08215182d0cd02084d09efb5c08211769cbf242083ecf218500820df92d15402083117b6c34
def far:List (List aj0):=aSy 116 (aSz 116 12 37 0x8242758f90642090256c92940823ebc586990208f3a614e0b0823b1d3b2f04208e55defb3d0823798482d6c208d77e7efa8082342d817730208ca07acadb08230dcd9a204208bcf92220f) 37 0
theorem valid:aWE aWW 204 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWn
def aWZ:aEl:=⟨1500,23,10,9,[]⟩
namespace aWo
def aSG:List (List aj0):=[[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,204,2800,8120,2848637971,1,1⟩],[⟨2,124,4920,4920,3088739596,1,1⟩,⟨125,204,4960,8120,3988105816,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,204,7400,8120,5135649227,1,1⟩]] ++ aSz 204 86 3 0x8f9956f7ae3c23e44cd5fccc08f892320a98823e0499a68fa08f793d4a82f423dc59f6ad2b08f69a63173b02457babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08f39fdd0a4f023ccb5e2d10908f2bc597141823c932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ce98121a9c42338d4f83f9a08cdd3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8229fb5258e2d08a7a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208825da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far:List (List aj0):=aSy 114 (aSz 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:aWE aWZ 204 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWo
def aWY:aWg:=⟨aWZ,204,91,aWo.valid,by decide+kernel⟩
def aWX:aWf:=⟨aWW,204,91,aWn.valid,aWY,28206268605041700,by decide+kernel⟩
def aW0:aEl:=⟨2547,19,7,3,[14,11,6]⟩
namespace aWp
def aSG:List (List aj0):=[[⟨15,19,560,720,1104661438,1,1⟩,⟨20,115,760,4560,2768659812,1,1⟩,⟨116,203,4600,8080,3684755857,1,1⟩],[⟨12,127,440,5040,4070674154,1,1⟩,⟨128,203,5080,8080,5153965697,1,1⟩],[⟨7,88,240,3480,4349217321,1,1⟩,⟨89,203,3520,8080,6627298189,1,1⟩],[⟨2,87,231,3440,6233521574,1,1⟩,⟨88,203,3480,8080,8111479116,1,1⟩]] ++ aSz 203 85 4 0x236a32af3ff508da0a48463c02366245b79b708d90918fbc4c2362293ff49408380cbd3d0a020de418845a208d6d8ca5d6c423597f87218108d5e83270a882355c6f6620e08d4fc847d17423522221591e08d415ca5687022ce912eaa9e08b3340d79a4822cb144391a708b257570598c22c7ab83c51808b17fafb4b3822c45711581908b0ad1fd3f5822c1170c95d508afdfaf3958022bdeb93d7b408af17653895422bad4c3554008ae54489640c22b7d2b4eca908ad965f78e1822b4e57fe2d308acddaf57c8022320d389995088c2a3ce73fc222f49f03aa3088b7c0c01b64222c9bb45562088ad31f8d5f0222a028e6dac088a2f795dcdc22277e837945088945c4dde502223e9caebcf0888b06c0f01822219ec259820888203ff2970221f6866a24d088795404e498221d46ed1aa808870f7dc32ac221b3a1afe3108868ed50fe382219419d77af0886133c262f822175d46d40f08859ca62353422158cdd4cf208852b02ec7e02213d01962d30824be3ebf684209226a407b108245641b7138208f6dd8c0660823ad198a060208dff63dcea082353b00f6cc208ca26826bb0822fe91b7218208b5645f67c0822ad93526b4208a1a42d3e608226082a9db02088ed86d79208221725d9a1c2087cf1a349e0821d13abc5582086bde30e4a08216df44912c208540482403082132d7c69c8208458e713270820fa2ba3c4c20837a816b790820c38a2ba342202a36a1742
def far:List (List aj0):=aSy 116 (aSz 116 12 37 0x824264fed83c20902155a3170823eac328cc8208f36658ae50823b0d83e9e0208e51ff5bb30823789037e2c208d74257bac082341eb39f7c208c9cd69b5b08230ce8727b8208bcc0d610c) 37 0
theorem valid:aWE aW0 203 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWp
def aW3:aEl:=⟨1500,24,10,8,[]⟩
namespace aWq
def aSG:List (List aj0):=[[⟨1,79,3120,3120,1758208430,1,1⟩,⟨80,203,3160,8080,2841610814,1,1⟩],[⟨2,130,5160,5160,3163178487,1,1⟩,⟨131,203,5200,8080,3978236732,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,203,7600,8080,5122863343,1,1⟩]] ++ aSz 203 86 3 0x8f974b32aa6823e3ccd2611808f872ea5647823dfcf578acd08f775f8b86cc235be5513ca408d67dea1b60c23d74c6d2c9f08f55b1c9221c23d39167bb8508f46ed4c62d023cfea39e52e08f3878865ef823cc570f988108f2a542502202348d813d96c08d1c80d2736823456d70b41608d0eff34ddbc2342174f2daf08d01cfee2dcc233ed5d7327e08cf4f39bc3dc233ba92f809708ce86ad617282338917d8eae08adc3630483c22b58ee56e3908ad056379ee422b2a189a80008ac4cb72ef9822afc98b120608ab99661e3ec22ad07089d6d08aaeb77c1fd422aa5a1f1ac808aa42f303cc822a7c2e8f2d208a99fde2923422a5417dd14408a9023ebc0ac22a1da3f7d9808a82ceafcbb8229f927b037708879dab933a0221d604723dc088713d1a374c221b43ad3a9c08868f5edf45c22193cb1433f08861053835b422174b50e4be088596ae1421422156f824ab90885226b0cd002213a932c2060884b3847def02211f8450d28088449f1983c022105c8f63b70883e5a6209e4220ed5d90f0f08834d4d1b878220c87e5788f0882f7e229a44220b3c114dd40882a75c4a280220a0398312808825b9d1e9dc2088ddf207340822147ea79802087ca759e800821d1d1f3e182086c85334260821935db6d182085d68eb263082158dcd6780208490781ffd08210afa155542083ca9073ed0820db0f08d8c208310b2f7ad0820adee150082082610b43df082083198c3442201b97e3481
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aW3 203 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWq
def aW2:aWg:=⟨aW3,203,91,aWq.valid,by decide+kernel⟩
def aW1:aWf:=⟨aW0,203,91,aWp.valid,aW2,24785658386851800,by decide+kernel⟩
def aWN:ℕ→ℕ→aWf
 | 11,3=>aWP
 | 12,3=>aWT
 | 13,3=>aWX
 | 14,3=>aW1
 | _,_=>aXE
theorem aWH:aWe 5 4:=by
 refine⟨aWM,217,93,10261997077712400,aWN,
  ⟨by decide,by decide,Biv.aXw⟩,aWi.valid,?_⟩
 decide+kernel
end aaa.aaq
namespace aaa.Biv
def aXz:List aVO:=[⟨874562,28927,11319,22116,121,172,2,1,91153434,27000714215223237⟩,⟨889919,17710,7181,13494,73,172,2,1,14120667,4136225681892055⟩,⟨903328,17710,7181,13500,73,173,2,1,14018039,4159595229854924⟩,⟨918791,17710,7181,13506,73,173,2,1,14025370,4162309603321890⟩,⟨933779,17710,7181,13512,73,173,2,1,14032513,4164987187647282⟩,⟨948367,17710,7181,13518,73,173,2,1,14039703,4167682400950328⟩,⟨962903,17710,7408,13524,73,173,2,1,15311359,4509163096900192⟩,⟨978133,17710,7408,13530,73,173,2,1,15319219,4512082370604113⟩,⟨992930,17710,7408,13536,73,173,2,1,15327015,4515014427151024⟩,⟨1009682,17710,7408,13542,73,174,2,1,15215500,4540319955253397⟩,⟨1028424,17710,7408,13549,73,174,2,1,15224224,4543666335400508⟩,⟨1050029,17710,7559,13557,73,174,2,1,16103348,4782858171229133⟩,⟨1073597,17710,7559,13566,73,174,2,1,16114947,4787359078668951⟩,⟨1098864,17710,7937,13576,73,175,2,1,18278199,5437888331358308⟩,⟨1129366,17710,7710,13586,73,175,2,1,16904451,5064525938967208⟩,⟨1164537,17710,7937,13572,69,176,2,1,18321147,5509470696296658⟩,⟨1206934,17710,7937,13586,69,176,2,1,18336160,5516485655168110⟩,⟨1258732,17583,8291,13501,68,177,2,1,20293487,6117914020211916⟩,⟨1322545,17583,8727,13521,68,177,2,1,23221201,6938926727235422⟩,⟨1400761,17583,9163,13545,68,178,2,1,26108587,7846559369944022⟩,⟨1496649,17583,9163,13575,68,179,2,1,25834913,7883124771837379⟩,⟨1601919,17583,8727,13612,68,180,2,1,22441152,7025523191849563⟩,⟨1719714,17583,8727,13652,68,182,2,1,21533900,6992150953580923⟩,⟨1782760,28465,13026,22063,99,178,2,1,115926146,37400315068393687⟩]
theorem aXy:adI.aVN 6 4 9440000000000000 217 94:=
 aWd.sound (xs:=aXz) Kq
end aaa.Biv
namespace aaa.aaq
open aeP Raw aae
def aW4:aEl:=⟨2516,6,4,4,[36,34,31,28,25,20,14,7]⟩
namespace aWr
def aSG:List (List aj0):=[
 [⟨37,44,1440,1720,1692046776,1,1⟩,⟨45,217,1760,8640,3805433267,1,1⟩],
 [⟨35,111,1360,4400,3780743834,1,1⟩,⟨112,217,4440,8640,5323067707,1,1⟩],
 [⟨32,58,1240,2280,3503870015,1,1⟩,⟨59,217,2320,8640,6845608835,1,1⟩],
 [⟨29,49,1120,1920,3936045538,1,1⟩,⟨50,217,1960,8640,8380267253,1,1⟩],
 [⟨26,84,1000,3320,6108055051,1,1⟩,⟨85,217,3360,8640,9932072613,1,1⟩],
 [⟨21,56,800,2200,5755101623,1,1⟩,⟨57,217,2240,8640,11505254248,1,1⟩],
 [⟨15,41,560,1600,5767963910,1,1⟩,⟨42,217,1640,8640,13103641107,1,1⟩],
 [⟨8,24,495,920,5660480950,1,1⟩,⟨25,217,960,8640,14730803821,1,1⟩],
 [⟨4,53,561,2080,9300920141,1,1⟩,⟨54,217,2120,8640,16390111551,1,1⟩],
 [⟨4,136,627,5400,16635766023,4,1⟩,⟨137,217,5440,8640,18084756403,1,1⟩],
 [⟨5,189,693,7520,21674095906,5,1⟩,⟨190,217,7560,8640,19817764486,1,1⟩],
 [⟨5,214,759,8520,25261333727,5,4⟩,⟨215,217,8560,8640,21592001330,1,1⟩],
 [⟨5,217,825,8640,29998071957,4,1⟩],
 [⟨6,217,891,8640,32363683863,4,1⟩],
 [⟨6,217,957,8640,34787626206,4,1⟩],
 [⟨6,217,1023,8640,37272652298,4,1⟩],
 [⟨7,217,1089,8640,39821348892,4,1⟩],
 [⟨7,217,1155,8640,42436140426,4,1⟩],
 [⟨7,217,1221,8640,45119293840,4,1⟩],
 [⟨8,217,1287,8640,47872923914,4,1⟩],
 [⟨8,217,1353,8640,50698999024,4,1⟩],
 [⟨8,217,1419,8640,53599347222,4,1⟩],
 [⟨9,217,1485,8640,56575662542,4,1⟩],
 [⟨9,217,1551,8640,59629511444,4,1⟩],
 [⟨9,217,1617,8640,62762339308,4,1⟩],
 [⟨10,217,1683,8640,65975476917,4,1⟩],
 [⟨10,217,1749,8640,69270146849,4,1⟩],
 [⟨10,217,1815,8640,77868471734,4,1⟩],
 [⟨11,217,1881,8640,81523480035,4,1⟩],
 [⟨11,217,1947,8640,85265239091,4,1⟩],
 [⟨11,217,2013,8640,89094689641,4,1⟩],
 [⟨12,217,2079,8640,93012690259,4,1⟩],
 [⟨12,217,2145,8640,97020022380,4,1⟩],
 [⟨12,217,2211,8640,101117395100,5,1⟩],
 [⟨13,217,2277,8640,105305449748,5,1⟩],
 [⟨13,217,2343,8640,109584764212,5,1⟩],
 [⟨13,217,2409,8640,113955857037,5,1⟩],
 [⟨14,217,2475,8640,118419191289,5,1⟩],
 [⟨14,217,8640,8640,104304156587,1,1⟩],
 [⟨14,217,8640,8640,108247312216,1,1⟩],
 [⟨15,217,8640,8640,112269630301,1,1⟩],
 [⟨15,217,8640,8640,116371344347,1,1⟩],
 [⟨15,217,8640,8640,120552654406,1,1⟩],
 [⟨16,217,8640,8640,124813729286,1,1⟩],
 [⟨16,217,8640,8640,129154708620,1,1⟩],
 [⟨16,217,8640,8640,133575704789,1,1⟩],
 [⟨17,217,8640,8640,138076804708,1,1⟩],
 [⟨17,217,8640,8640,142658071498,1,1⟩],
 [⟨17,217,8640,8640,151901970156,1,1⟩],
 [⟨18,217,8640,8640,156760116153,1,1⟩],
 [⟨18,217,8640,8640,161699979201,1,1⟩],
 [⟨18,217,8640,8640,166721554401,1,1⟩],
 [⟨19,217,8640,8640,171824818818,1,1⟩],
 [⟨19,217,8640,8640,177009732591,1,1⟩],
 [⟨19,217,8640,8640,182276239964,1,1⟩],
 [⟨20,217,8640,8640,187624270243,1,1⟩],
 [⟨20,217,8640,8640,193053738686,1,1⟩],
 [⟨20,217,8640,8640,198564547331,1,1⟩],
 [⟨21,217,8640,8640,204156585763,1,1⟩],
 [⟨21,217,8640,8640,209829731829,1,1⟩],
 [⟨21,217,8640,8640,215583852299,1,1⟩],
 [⟨22,217,8640,8640,221418803485,1,1⟩],
 [⟨22,217,8640,8640,227334431810,1,1⟩],
 [⟨22,217,8640,8640,233330574341,1,1⟩],
 [⟨23,217,8640,8640,239407059283,1,1⟩],
 [⟨23,217,8640,8640,245563706440,1,1⟩],
 [⟨23,217,8640,8640,251800327640,1,1⟩],
 [⟨24,217,8640,8640,258116727132,1,1⟩],
 [⟨24,217,8640,8640,264512701958,1,1⟩],
 [⟨24,217,8640,8640,270988042292,1,1⟩],
 [⟨25,217,8640,8640,277542531764,1,1⟩],
 [⟨25,217,8640,8640,284175947754,1,1⟩],
 [⟨25,217,8640,8640,290888061669,1,1⟩],
 [⟨26,217,8640,8640,297678639203,1,1⟩],
 [⟨26,217,8640,8640,304547440573,1,1⟩],
 [⟨26,217,8640,8640,311494220745,1,1⟩],
 [⟨27,217,8640,8640,318518729641,1,1⟩],
 [⟨27,217,8640,8640,325620712332,1,1⟩],
 [⟨27,217,8640,8640,332799909217,1,1⟩],
 [⟨28,217,8640,8640,340056056194,1,1⟩],
 [⟨28,217,8640,8640,347388884816,1,1⟩],
 [⟨28,217,8640,8640,354798122435,1,1⟩],
 [⟨29,217,8640,8640,365561195514,1,1⟩],
 [⟨29,217,8640,8640,373182793484,1,1⟩],
 [⟨29,217,8640,8640,380880525308,1,1⟩],
 [⟨30,217,8640,8640,388654101417,1,1⟩],
 [⟨30,217,8640,8640,396503228573,1,1⟩],
 [⟨30,217,8640,8640,404427609965,1,1⟩],
 [⟨31,217,8640,8640,412426945299,1,1⟩],
 [⟨31,217,8640,8640,420500930886,1,1⟩],
 [⟨31,217,8640,8640,428649259719,1,1⟩],
 [⟨32,217,8640,8640,436871621548,1,1⟩]]
def far:List (List aj0):=aSy 122 (aSz 122 10 35 0x883d379edba8220ed6fc52a108839875a12a0220dee761be708835f36a9ce8220d0d037279088327bbe0d70220c329d963a0882f20306ab0220b56c44030) 35 0
theorem valid:Trimmed aW4 217 94:=
 aaa.aaq.jkB.trim (M:=aSG) (N:=far) Kq
end aWr
def aW6:aEl:=⟨2510,17,7,4,[17,13,8,2]⟩
namespace aWs
def aSG:List (List aj0):=[[⟨18,64,680,2520,2044339837,1,1⟩,⟨65,206,2560,8200,3703599837,1,1⟩],[⟨14,125,520,4960,4008907735,1,1⟩,⟨126,206,5000,8200,5180431057,1,1⟩],[⟨9,94,320,3720,4463444988,1,1⟩,⟨95,206,3760,8200,6661602620,1,1⟩],[⟨3,48,231,1880,4587256058,1,1⟩,⟨49,206,1920,8200,8153952684,1,1⟩]] ++ aSz 206 85 4 0x236b93cbcf9d08da6069b4598236774654c2708d95b0331d44236368a2b98608d85a8b220c0235f70af870808d729248e104235ab907a1bf08d6349f0ff582356f0f514fe08d5451dc3e6023533d07094208d45aaa71884234f9d63f41e08d3754e8a83c234c1230e6dc08b295132421822c89b91732808b1ba00eff7022c539a78b9108b0e4203372422c1ec935f4008b01378be1e422beb473302d08af4811de69422bb916322e908ae81f254b5422b8837d070508adc1204467c22b58ad816e808ad05a122ae422b2a788adb808ac4f79a298022afd99ff1d1088b9ead9e184222d212b71ef088af33ffb7b0222a7e34b318088a4d328ebd02227f0c0acd70889609ae62fc222450c591700888c919b12dc2221fd4e23c9088836de8d138221fbee909170887a9e60e928221d9584dd030887222ade974221b810805d508869fa574c302219814f8ad80886224bc7e542217962dc0c50885aa10f37942215bf68c878088536e4d15302213fcb8dcf10884c8b386d8c22124dc66ef408845f65059c4220f8ed149050883b4c41f254220e1bda2e8e08835a47234cc208cbac43b2e0823042f0e55c208b6aedd0400822b2501e774208a2b99cb6b0822647757fcc2088fbecc3b308221a69d82e02087daea6cfe0821d3e4369982086c77348aa0821703f0a64c20854878a39d082134a9a712020845f55fe040820fb95044f422037f6b63650880c498e4fbc2202a3a2393d
def far:List (List aj0):=aSy 117 (aSz 117 13 36 0x2090af423d8a08240d95009a4208fbf0d993d0823d25bf5678208ed57b56b1082398cc21384208df28f8f7a082360e61a89c208d164aca4f08232aa989138208c40a9a8980822f615102b8208b71a48bfc) 36 0
theorem valid:aWE aW6 206 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWs
def aW9:aEl:=⟨1500,22,10,10,[]⟩
namespace aWt
def aSG:List (List aj0):=[[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,206,2360,8200,2862640784,1,1⟩],[⟨2,118,4680,4680,3012487951,1,1⟩,⟨119,206,4720,8200,4007772716,1,1⟩],[⟨2,206,8200,8200,5137397672,4,1⟩]] ++ aSz 206 86 3 0x8f9d6e757fa023e54cda734608f8d0c0d4fc823e13e1defc008f7cf8c0a0c423dd433fd24108f6d354ad8e42458975fd35c0915abd93bd1c2454cc7476b008f4bba4fd03823d115c8e41308f3d0862d55c23cd7388c80408f2ea879b5bc23c9e5dee7b208f209b3da4d423c66cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308cebadb8c34423395bed999608cdf4734771023364d11170008cd336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244229ffa7932eb08a7b697fa89c229dbfc50e0708a72aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0088261a7882a02208f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far:List (List aj0):=aSy 114 (aSz 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:aWE aW9 206 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWt
def aW8:aWg:=⟨aW9,206,91,aWt.valid,by decide+kernel⟩
def aW7:aWf:=⟨aW6,206,91,aWs.valid,aW8,31626878823231600,by decide+kernel⟩
def aXa:aEl:=⟨2500,18,7,4,[15,12,7]⟩
namespace aWu
def aSG:List (List aj0):=[[⟨16,17,600,640,1032476947,1,1⟩,⟨18,101,680,4000,2569284135,1,1⟩,⟨102,205,4040,8160,3687201323,1,1⟩],[⟨13,124,480,4920,3984789694,1,1⟩,⟨125,205,4960,8160,5157503456,1,1⟩],[⟨8,90,280,3560,4358080452,1,1⟩,⟨91,205,3600,8160,6632122920,1,1⟩],[⟨2,48,231,1880,4578137240,1,1⟩,⟨49,205,1920,8160,8117864318,1,1⟩],[⟨3,190,297,7560,10910099207,5,1⟩,⟨191,205,7600,8160,9619422823,1,1⟩]] ++ aSz 205 84 5 0x8dac1ab2f0782368f779a38d08d9bb4850bbc2364e7a925f008d8b9c5b1da02360eb6f90ea08d7bd2e3695c235c2c665e8d08d690e2d84f023585fa7050b08d5a02f941e42354a6d635e708d4b47ce4bcc2351021b2fc308d3cdd46f8ec234d719bd93408b2ec3f80e5c22c9f57ca76b08b20fc70535022c68de080fc08b13873813a822c33ae89c4108b0664d08fa422bffcb4589c08af995b3557822bcd36111cc08aed1a51816c22b9bf09ec6708ae0f312e09422b6bfc79a6e08ad52054f16422b3d5b016b108ac9a269bccc22b100d65598088be799681b0222e4149e9a2088b3a6122bac222b971699c2088a928038cd022290243e7530889eff7f514c22255487be040889091b7a2402222f9938857088874fde598c2220b398a09e0887e61d30a3c221e82899d9908875c7514274221c66516f150886d7ff3de18221a5ed2494a088658b3066c822186be4686e0885de851ccc822168d54a8a90885696726a2c2214c2e2eeff0884f9475448022130c4060c808848e0fe861c2211690d68ee0883df2362fd4220ec1b2f780088382d7223a4220d59788a0e08232afceecf8208c02b93d1e0822d76c9e964208abcc71164082287f72fa34208986d7469e08223c661897c20885fffab4f0821f47aa279020874734258f0821afed55b242085ba6acd6f0821509cc564c2084cd29359808211697570c02083e9dd198c0880dedcd19d022030ee7d16b
def far:List (List aj0):=aSy 116 (aSz 116 13 36 0x20908f0b4acf082405cb557cc208fa0f1c8610823cb165f978208eb9651ffd0823920547b7c208dd869b3d308235a98b7188208cfe00582c082324d0698cc208c2a2601fe0822f0ab1827c208b53fb6abc) 36 0
theorem valid:aWE aXa 205 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWu
def aXd:aEl:=⟨1500,23,10,9,[]⟩
namespace aWv
def aSG:List (List aj0):=[[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,205,2800,8160,2855647919,1,1⟩],[⟨2,124,4920,4920,3088739596,1,1⟩,⟨125,205,4960,8160,3997951085,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,205,7400,8160,5148404948,1,1⟩]] ++ aSz 205 86 3 0x8f9b62b89acc23e4ccd8ac5b08f8b17989e7823e0c3dc89b208f7b1b06dda423dcce9b88fb08f6b6dbf276c2458290f648708f590efc6e4c23d463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08f2d3708a4b023c98bf0a63f08f1f3d1a32c8234617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408cde41887b7423360dad3c3308ad241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d7908a7ae494edd0221d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742088ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far:List (List aj0):=aSy 114 (aSz 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:aWE aXd 205 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWv
def aXc:aWg:=⟨aXd,205,91,aWv.valid,by decide+kernel⟩
def aXb:aWf:=⟨aXa,205,91,aWu.valid,aXc,28206268605041700,by decide+kernel⟩
def aXe:aEl:=⟨2491,19,7,4,[14,11,6]⟩
namespace aWw
def aSG:List (List aj0):=[[⟨15,17,560,640,1030616918,1,1⟩,⟨18,132,680,5240,2934913711,1,1⟩,⟨133,204,5280,8120,3671537968,1,1⟩],[⟨12,122,440,4840,3945205827,1,1⟩,⟨123,204,4880,8120,5135601417,1,1⟩],[⟨7,84,240,3320,4201689723,1,1⟩,⟨85,204,3360,8120,6603956337,1,1⟩],[⟨2,85,231,3360,6093189295,1,1⟩,⟨86,204,3400,8120,8083373774,1,1⟩]] ++ aSz 204 85 4 0x236a7a98246908da1b9589020236666e6169208d9191362f802362669202e908d81b6e3a56c235e79c79b2508d6ed4e7f1142359cf0db36e08d5fb73dcf002356118447a208d50e8c4956c235267daee6a08d426a19bb40234ed2385c5108b343bd5567822cb50c1e17b08b265e89b72422c7e39b4e8c08b18d2c2f33822c48ae6d57c08b0b990660a022c146c4e5ac08afeb1d1fb0822be1754027708af21d9bb20422bafcb0937c08ae5dcd09bf022b7f6f4ad8508ad9efd4094c22b50637d2fc08ace56fe739c22b22a8eaa8a088c3129c4200222f640aaa59088b822ec5cf8222cb2b9b63f088ad881e89c4222a16a5aeb4088a3425184b422278fd3ee69088949dacec782223f8dbc7c40888b3e0fda282221ab62c7b80888231db436c221f72be35910887978da7f2c221d4edd37850887112ba6788221b3fa6cfb108868ff050d14221944f8b5a4088613d1ccc0822175ea6067908859cc36b42422158c75c7cb08852ab54357c2213ce213a930884bd93c08f822122351fc57088455472515c220f6ace6af40883ac35bc6a0220dfb5d29c008235293ddfc8208c9d9ab9760822fd4a8b844208b50e761ea0822ac2e85dd8208a148831a908225f0d67aec2088e7a443d2082215acfa76c2087c9422be50821cfca99d0c2086b845adab08216d07187e020853cac08c6082131f9713302084559a0a440820f965aca90220377a6e3c80880c2e4b74e42202a11f8923
def far:List (List aj0):=aSy 116 (aSz 116 13 36 0x20908adbe4aa082404c2cf860208f9cdd39470823ca14ad240208eb56c5a200823910aa76e0208dd48dba51082359a56be7c208cfa423f76082323e4bac28208c2686f0190822efc7517a0208b50803fe7) 36 0
theorem valid:aWE aXe 204 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWw
def aXh:aEl:=⟨1500,24,10,8,[]⟩
namespace aWx
def aSG:List (List aj0):=[[⟨1,79,3120,3120,1758208430,1,1⟩,⟨80,204,3160,8120,2848637971,1,1⟩],[⟨2,130,5160,5160,3163178487,1,1⟩,⟨131,204,5200,8120,3988105816,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,204,7600,8120,5135649227,1,1⟩]] ++ aSz 204 86 3 0x8f9956f7ae3c23e44cd5fccc08f892320a98823e0499a68fa08f793d4a82f423dc59f6ad2b08d69a63173b023d7babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08f39fdd0a4f023ccb5e2d10908f2bc5971418234932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ce98121a9c42338d4f83f9a08add3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8229fb5258e2d0887a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208825da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aXh 204 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWx
def aXg:aWg:=⟨aXh,204,91,aWx.valid,by decide+kernel⟩
def aXf:aWf:=⟨aXe,204,91,aWw.valid,aXg,24785658386851800,by decide+kernel⟩
def aXi:aEl:=⟨2481,20,7,4,[13,10,5]⟩
namespace aWy
def aSG:List (List aj0):=[[⟨14,17,520,640,1028546275,1,1⟩,⟨18,159,680,6320,3216508193,4,1⟩,⟨160,203,6360,8080,3655873036,1,1⟩],[⟨11,120,400,4760,3904674388,1,1⟩,⟨121,203,4800,8080,5113697206,1,1⟩],[⟨6,70,200,2760,4096480943,1,1⟩,⟨71,203,2800,8080,6575787009,1,1⟩],[⟨2,115,231,4560,7082117612,4,1⟩,⟨116,203,4600,8080,8048879934,1,1⟩]] ++ aSz 203 85 4 0x2369ed74b7d108d9f909384082365df9e391808d8f7f9950fc2361e502b5b908d7fbbe33dcc20ddfdce019908d6cf831a1a823595a8eeb1c08d5defdb77242355a2494ecd08d4f362ce1782351fdc17fe508d40cbc3d52822ce6d1e523608b32b138e4f022caf085350408b24e71edd5022c7881a181508b176e0250e822c433ff4ca008b0a4669133022c0f455619508afd70d19eec22bdc93afa5d08af0edb2653c22bab2cc9f5b08ae4bd79015c22b7b124871908ad8e0894d2822b4c45a570308acd573c51342231ec82da61088c221df0af8222f29afae02088b740b10234222c7beeded8088acb3e2a65c2229e34a7982088a27b936b5422275fc8087e08893e93ae0d82223cd49a6c90888a95d19084222182cdf7c5088819553fbbc221f4d07a55608878e78e7608221d2be6188a088708c2ef500221b1f509ec30886882c0c9882219272544e008860caa7bbdc22174337892c08859631a7b642215734ee07a088524b1c54c82213b7250b830884b8176251822120e643add0884504ae86b4220f590f2f000883a7feb3d50220deb5dacb008234ec991a88208c8f41974f0822f9e6bf684208b441c273f0822a92b3ea84208a0933816108225c64f4cac2088ddb001860822135a013382087c099aaac0821cdc8219582086b0d5e2c208216b7376430208536e4df9b082130a88e3bc208450d69eca0820f8540cf98208373da6b300880c20f754c822029e3fb16b
def far:List (List aj0):=aSy 115 (aSz 115 12 37 0x8241ac70f680208ff45a60a90823dfcd6ce54208f0baf1d410823a671d4278208e297eca7908236eb573c90208d4dcc680008233898983bc208c789745990823041a97a84208ba9daaeae) 37 0
theorem valid:aWE aXi 203 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWy
def aXl:aEl:=⟨1500,25,10,7,[]⟩
namespace aWz
def aSG:List (List aj0):=[[⟨1,88,3480,3480,1856700290,1,1⟩,⟨89,203,3520,8080,2841610814,1,1⟩],[⟨2,135,5360,5360,3223916836,1,1⟩,⟨136,203,5400,8080,3978236732,1,1⟩],[⟨2,195,7760,7760,5019462652,5,1⟩,⟨196,203,7800,8080,5122863343,1,1⟩]] ++ aSz 203 86 3 0x8f974b32aa6823e3ccd2611808f872ea56478235fcf578acd08d775f8b86cc235be5513ca408d67dea1b60c23d74c6d2c9f08f55b1c9221c23d39167bb8508f46ed4c62d023cfea39e52e08f3878865ef8234c570f988108d2a542502202348d813d96c08d1c80d2736823456d70b41608d0eff34ddbc2342174f2daf08d01cfee2dcc233ed5d7327e08cf4f39bc3dc233ba92f809708ce86ad6172822b8917d8eae08adc3630483c22b58ee56e3908ad056379ee422b2a189a80008ac4cb72ef9822afc98b120608ab99661e3ec22ad07089d6d08aaeb77c1fd422aa5a1f1ac808aa42f303cc822a7c2e8f2d208a99fde2923422a5417dd14408a9023ebc0ac22a1da3f7d9808a82ceafcbb8229f927b037708879dab933a0221d604723dc088713d1a374c221b43ad3a9c08868f5edf45c22193cb1433f08861053835b422174b50e4be088596ae1421422156f824ab90885226b0cd002213a932c2060884b3847def02211f8450d28088449f1983c022105c8f63b70883e5a6209e4220ed5d90f0f08834d4d1b878220c87e5788f0882f7e229a44220b3c114dd40882a75c4a280220a0398312808225b9d1e9dc2088ddf207340822147ea79802087ca759e800821d1d1f3e182086c85334260821935db6d182085d68eb263082158dcd6780208490781ffd08210afa155542083ca9073ed0820db0f08d8c208310b2f7ad0820adee150082082610b43df082083198c3442201b97e3481
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aXl 203 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWz
def aXk:aWg:=⟨aXl,203,91,aWz.valid,by decide+kernel⟩
def aXj:aWf:=⟨aXi,203,91,aWy.valid,aXk,21365048168661900,by decide+kernel⟩
def aXm:aEl:=⟨2514,11,8,4,[19,14,8]⟩
namespace aWA
def aSG:List (List aj0):=[[⟨20,51,760,2000,1823337115,1,1⟩,⟨52,212,2040,8440,3760388634,1,1⟩],[⟨15,99,560,3920,3567677162,1,1⟩,⟨100,212,3960,8440,5259964927,1,1⟩],[⟨9,89,320,3520,4345702256,1,1⟩,⟨90,212,3560,8440,6764183695,1,1⟩],[⟨2,45,231,1760,4444198789,1,1⟩,⟨46,212,1800,8440,8280085648,1,1⟩],[⟨3,169,297,6720,10306599042,5,1⟩,⟨170,212,6760,8440,9812558270,1,1⟩]] ++ aSz 212 83 5 0x23ec842801b808fa99695846823e84c40a44f08f98dffcc050236428e6585608d887bed7f1823df3d70b72d08f750800808423db4bc2d40608f656af7183823d76ef5d5bd08d5621bf38f02353a73065a108d472cf0f0a8234ff497db6c08d388d1ed5a4234c575023a408d2a42d5984c2348cf7ba20d08d1c4e9b845c23455d3b0fa008d0eb0efee9c22c200ad534308b016a4a8c4022beb9ef548008af47b1ab02c22bb891bc73a08ae7e3c66a3422b86e4aef3e08adba4a9833822b569925a7108acfbe1450e022b27b04901108ac4304a5a2422afa2b0b34c08ab8fb80c58c22ace0a2172c08aae1fdc881022aa34dfc196088a39d704b6822266a14064108894be2472942223fa76ff6a0888b2b724e282221a0b8514308881f020f264221f5cc9dd43088790be8d838221d2e95bb90088707e6128fc221b15fd1bd30886846faef9c221912d6fbde0886064fb97ec221724eeafa708858d776ab7822154c0236c8088519d46bda0221387c05c7f0884ab5057e242211d7c6a0ec0883f7cf31130220f1ec42397088398c092f5c220dabe4f3ed08833e560e198220c4b4683c60882e8661da48208afc34cf55082296c014bac2089bdddb5570822492b60e0820888f4e0e310821ff66d5a6420876f6efcdd0821b9280c2c42085d99e0b24082157b3643882084e6cacb3808211c58f0adc2203fe63baf00880e364c65d822031eb732ea
def far:List (List aj0):=aSy 120 (aSz 120 12 36 0x82421f2df26820900d8ad7700823e540ebca0208f1e368ed70823aa48f2854208e35cb7a800823710b5f488208d54496fa808233987ab628208c79ac4cff082303bc46f60208ba5eb9c35) 36 0
theorem valid:aWE aXm 212 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWA
def aXp:aEl:=⟨1500,16,11,11,[]⟩
namespace aWB
def aSG:List (List aj0):=[[⟨1,68,2680,2680,912027825,4,1⟩,⟨69,212,2720,8440,2904246135,1,1⟩],[⟨2,126,5000,5000,3113747492,1,1⟩,⟨127,212,5040,8440,4066215656,1,1⟩],[⟨2,212,8440,8440,5212793274,1,1⟩]] ++ aSz 212 85 3 0x24e84cd2c2a109398c6878b4024641b9799b8091882ae6d738245fff0df97309177e2686b10255b2d395bbb09364d50033e024d7428531860935554390e0824536ce0afb209146280754d4244fac7705280913751160910244c0172807509128d00c91a023c86bfc830e08f1aa58e843c23c4ec3d723c08f0cd23b63ac23c1825ca54608eff56ae523423be2e80504808cf2337db580233af0cd6b2d08ce5693ac98c2337c96793f208cd8f8711f082334b870eb5808ccce1a6015c2331be09eae108cc12557bf38232eda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c229e7eb1fc8b08a75857eb2b4229c49bf308f08a6cdf436540229a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20220920d005e7088223e8962d02208032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508808613b42cc2201c367fd02
def far:List (List aj0):=aSy 117 (aSz 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350882175a2fa8c220806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid:aWE aXp 212 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWB
def aXo:aWg:=⟨aXp,212,90,aWB.valid,by decide+kernel⟩
def aXn:aWf:=⟨aXm,212,90,aWA.valid,aXo,35047489041421500,by decide+kernel⟩
def aXq:aEl:=⟨2476,12,8,4,[18,13,7]⟩
namespace aWC
def aSG:List (List aj0):=[[⟨19,50,720,1960,1791383911,1,1⟩,⟨51,211,2000,8400,3723051937,1,1⟩],[⟨14,99,520,3920,3540655775,1,1⟩,⟨100,211,3960,8400,5207830334,1,1⟩],[⟨8,84,280,3320,4189060157,1,1⟩,⟨85,211,3360,8400,6697311309,1,1⟩],[⟨2,72,231,2840,5587703164,1,1⟩,⟨73,211,2880,8400,8198502860,1,1⟩],[⟨3,182,297,7240,10623177610,5,1⟩,⟨183,211,7280,8400,9716279548,1,1⟩]] ++ aSz 211 83 5 0x23ebdcbd697a08fa704f3b0dc23e7aad1e6ef08d966607161c23638d51e33808d86191e285823dea930840208f72c227a31823dabd0e675408f633b0beacc23d6e5ac8a6808d54073fa73023532331d75608d45275bef74234f75c3e9c308d369bf47068234bdd86f5b208d286597005423485a9daa7608d1a84cb221c2344ed29113608d0cfa11757022c19548664608affc5e310b422be5318ec8908af2e8b0c12422bb26b5b9e408ae662e22d2c22b810377ba908ada34d4d41822b50fb431ac08ace5edae59822b2253ede8308ac2e139ea7822af50e72b3008ab7bc29374c22ac92b8fc4508aacefd020682229eabbf61a088a27c43e53022262644e16008893b5e0a6f02223ba1df5890888a30d50b28222163bca3eb0888102c8e12c221f2313a43f088782b7821c4221cf80df8b00886faa7dc808221ae28dd016088677f4f07b82218e26b3dca0885fa935d0f82216f772c28608858274a8fa422152163a25308850f86d180022135fee04500884a1b3cb6d82211b2b0dad60883ef946cc2c220eff1626e9088391238b2a8220d8ea7ae7808833753bf3d4220c306eb7450882e1fbecb7c208ae3b8e347082290ebd08302089a7b5b745082243eb40bc020887b73a78e0821fab97593820875ddd5d240821b50c65c302085cb9e230308215475c063c2084dadd20e80821199faa6682083f486fb860880e12fa548c220316eae135
def far:List (List aj0):=aSy 119 (aSz 119 12 36 0x82416ee4bf7c208fe2ad54b00823dad595408208ef5b4cb550823a07246c34208e0f936e01082367c4ec760208d30499553082330cd215c0208c57d3aa630822fb89791e4208b8629c8cb) 36 0
theorem valid:aWE aXq 211 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWC
def aXt:aEl:=⟨1500,17,11,10,[]⟩
namespace aWD
def aSG:List (List aj0):=[[⟨1,77,3040,3040,971243980,4,1⟩,⟨78,211,3080,8400,2897353194,1,1⟩],[⟨2,132,5240,5240,3187610655,1,1⟩,⟨133,211,5280,8400,4056532288,1,1⟩],[⟨2,195,7760,7760,5019462652,4,1⟩,⟨196,211,7800,8400,5224318200,1,1⟩]] ++ aSz 211 85 3 0x2467ccd629e009196d22575dc2463a15a5c01091864d3bdc20245f8a6cf3ef091761ae82f0c24dabeeb7c10093632671c15824d6d9832ee309153ba94d1e424530907f07009144a2c311a4244f4da503ed09135dfa7d04823cba784cb0f08f2771eabf2423c816d0b95308f195a2fb9b023c49bb144e308f0b991683e823c1364dd4b708efe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008cd802dd37f823347d02226208ccbfba19da02331866e024708cc04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018229e5ee12a5c08a750bb5c970229c2ca3464208a6c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30220919678b7b088222338bac42207fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far:List (List aj0):=aSy 117 (aSz 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350822175a2fa8c208806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid:aWE aXt 211 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aWD
def aXs:aWg:=⟨aXt,211,90,aWD.valid,by decide+kernel⟩
def aXr:aWf:=⟨aXq,211,90,aWC.valid,aXs,31626878823231600,by decide+kernel⟩
def aW5:ℕ→ℕ→aWf
 | 11,3=>aW7
 | 12,3=>aXb
 | 13,3=>aXf
 | 14,3=>aXj
 | 5,4=>aXn
 | 6,4=>aXr
 | _,_=>aXE
theorem aWI:aWe 6 4:=by
 refine⟨aW4,217,94,13682607295902300,aW5,
  ⟨by decide,by decide,Biv.aXy⟩,aWr.valid,?_⟩
 decide+kernel
end aaa.aaq
end
section
namespace aaa.Biv
def a0d:List aVO:=[⟨933195,26789,10941,20597,112,173,2,1,75499047,22425380860628828⟩,⟨947935,26119,10512,20000,107,174,2,1,64903279,19564012191844398⟩,⟨1055054,26119,10844,20003,107,174,2,1,70745647,21155100012502530⟩,⟨1069125,26047,11034,19951,107,175,2,1,73324595,22101707154397256⟩,⟨1083576,26047,11034,19959,107,175,2,1,73358544,22114579259124516⟩,⟨1099434,26047,11034,19968,107,175,2,1,73397490,22129228600203145⟩,⟨1115193,26047,11034,19977,107,176,2,1,72869366,22252339032014911⟩,⟨1133824,26047,11034,19987,107,176,2,1,72910592,22268322568599942⟩,⟨1153700,26047,11034,19998,107,176,2,1,72954886,22285762747429112⟩,⟨1174832,26047,11034,20010,107,176,2,1,73003480,22304875212398789⟩,⟨1198114,25295,11129,19478,108,177,2,1,71064333,21842660802205783⟩,⟨1225662,24433,11238,18826,105,177,2,1,69672234,21216271141352266⟩,⟨1257255,24433,11238,18842,105,177,2,1,69708965,21235756942443259⟩,⟨1293413,24433,11238,18861,105,177,2,1,69766295,21261900521085519⟩,⟨1335962,23244,11388,17957,99,179,2,1,66697737,20579520986750260⟩,⟨1396372,17243,8795,13229,59,179,2,1,23114529,7023376398801580⟩,⟨1485197,17243,9054,13249,59,180,2,1,24698932,7572794090281311⟩,⟨1599768,17243,8623,13210,51,181,2,1,21964350,6851973482211426⟩,⟨1754989,17243,8623,13224,49,183,2,1,21587371,6922002983330358⟩,⟨1903656,17243,8623,13266,49,175,1,1,42573294,11523039016948586⟩,⟨1961036,17243,8623,13307,49,175,1,1,32175620,9364691308759312⟩]
theorem a0c:adI.aVN 7 4 9440000000000000 218 94:=
 aWd.sound (xs:=a0d) Kq
end aaa.Biv
namespace aaa.aaq
open aeP Raw aae
def aYy:aEl:=⟨2479,7,4,5,[35,33,30,27,24,19,13,6]⟩
namespace aXG
def aSG:List (List aj0):=[
 [⟨36,44,1400,1720,1679561096,1,1⟩,⟨45,218,1760,8680,3786877295,1,1⟩],
 [⟨34,112,1320,4440,3769876228,1,1⟩,⟨113,218,4480,8680,5297240868,1,1⟩],
 [⟨31,60,1200,2360,3538009806,1,1⟩,⟨61,218,2400,8680,6812676430,1,1⟩],
 [⟨28,51,1080,2000,3986543338,1,1⟩,⟨52,218,2040,8680,8340430614,1,1⟩],
 [⟨25,87,960,3440,6171638914,1,1⟩,⟨88,218,3480,8680,9885577337,1,1⟩],
 [⟨20,58,760,2280,5814625090,1,1⟩,⟨59,218,2320,8680,11452391134,1,1⟩],
 [⟨14,40,520,1560,5868986126,1,1⟩,⟨41,218,1600,8680,13044744710,1,1⟩],
 [⟨7,23,495,880,5502444270,1,1⟩,⟨24,218,920,8680,14666249969,1,1⟩],
 [⟨4,64,561,2520,10154097361,1,1⟩,⟨65,218,2560,8680,16320314327,1,1⟩],
 [⟨4,149,627,5920,17334393773,5,1⟩,⟨150,218,5960,8680,18010164847,1,1⟩],
 [⟨5,201,693,8000,22263204695,5,1⟩,⟨202,218,8040,8680,19738859136,1,1⟩],
 [⟨5,218,759,8680,25359572886,4,4⟩],
 [⟨5,218,825,8680,29885124991,4,1⟩],
 [⟨6,218,891,8680,32246781567,4,1⟩],
 [⟨6,218,957,8680,34667458653,4,1⟩],
 [⟨6,218,1023,8680,37149929462,4,1⟩],
 [⟨7,218,1089,8680,39696797308,4,1⟩],
 [⟨7,218,1155,8680,42310500078,4,1⟩],
 [⟨7,218,1221,8680,44993315300,4,1⟩],
 [⟨8,218,1287,8680,47747365727,4,1⟩],
 [⟨8,218,1353,8680,50574625349,4,1⟩],
 [⟨8,218,1419,8680,53476925724,4,1⟩],
 [⟨9,218,1485,8680,56455962523,4,1⟩],
 [⟨9,218,1551,8680,59513302205,4,1⟩],
 [⟨9,218,1617,8680,62650388735,4,1⟩],
 [⟨10,218,1683,8680,65868550259,4,1⟩],
 [⟨10,218,1749,8680,69169005695,4,1⟩],
 [⟨10,218,1815,8680,77752270909,4,1⟩],
 [⟨11,218,1881,8680,81414189767,4,1⟩],
 [⟨11,218,1947,8680,85163643670,4,1⟩],
 [⟨11,218,2013,8680,89001567762,4,1⟩],
 [⟨12,218,2079,8680,92928814567,4,1⟩],
 [⟨12,218,2145,8680,96946159122,4,1⟩],
 [⟨12,218,2211,8680,101054303866,4,1⟩],
 [⟨13,218,2277,8680,105253883291,5,1⟩],
 [⟨13,218,2343,8680,109545468339,5,1⟩],
 [⟨13,218,2409,8680,113929570560,5,1⟩],
 [⟨14,218,2475,8680,118406646024,5,1⟩],
 [⟨14,218,8680,8680,104305785772,1,1⟩],
 [⟨14,218,8680,8680,108261820125,1,1⟩],
 [⟨15,218,8680,8680,112297620196,1,1⟩],
 [⟨15,218,8680,8680,116413413881,1,1⟩],
 [⟨15,218,8680,8680,120609395754,1,1⟩],
 [⟨16,218,8680,8680,124885729296,1,1⟩],
 [⟨16,218,8680,8680,129242548970,1,1⟩],
 [⟨16,218,8680,8680,133679962153,1,1⟩],
 [⟨17,218,8680,8680,138198050932,1,1⟩],
 [⟨17,218,8680,8680,142796873771,1,1⟩],
 [⟨17,218,8680,8680,152048218341,1,1⟩],
 [⟨18,218,8680,8680,156925219632,1,1⟩],
 [⟨18,218,8680,8680,161884509239,1,1⟩],
 [⟨18,218,8680,8680,166926078152,1,1⟩],
 [⟨19,218,8680,8680,172049899494,1,1⟩],
 [⟨19,218,8680,8680,177255929634,1,1⟩],
 [⟨19,218,8680,8680,182544109210,1,1⟩],
 [⟨20,218,8680,8680,187914364088,1,1⟩],
 [⟨20,218,8680,8680,193366606247,1,1⟩],
 [⟨20,218,8680,8680,198900734598,1,1⟩],
 [⟨21,218,8680,8680,204516635756,1,1⟩],
 [⟨21,218,8680,8680,210214184741,1,1⟩],
 [⟨21,218,8680,8680,215993245639,1,1⟩],
 [⟨22,218,8680,8680,221853672218,1,1⟩],
 [⟨22,218,8680,8680,227795308489,1,1⟩],
 [⟨22,218,8680,8680,233817989235,1,1⟩],
 [⟨23,218,8680,8680,239921540504,1,1⟩],
 [⟨23,218,8680,8680,246105780059,1,1⟩],
 [⟨23,218,8680,8680,252370517804,1,1⟩],
 [⟨24,218,8680,8680,258715556176,1,1⟩],
 [⟨24,218,8680,8680,265140690510,1,1⟩],
 [⟨24,218,8680,8680,271645709376,1,1⟩],
 [⟨25,218,8680,8680,278230394899,1,1⟩],
 [⟨25,218,8680,8680,284894523048,1,1⟩],
 [⟨25,218,8680,8680,291637863912,1,1⟩],
 [⟨26,218,8680,8680,298460181954,1,1⟩],
 [⟨26,218,8680,8680,305361236243,1,1⟩],
 [⟨26,218,8680,8680,312340780681,1,1⟩],
 [⟨27,218,8680,8680,319398564199,1,1⟩],
 [⟨27,218,8680,8680,326534330957,1,1⟩],
 [⟨27,218,8680,8680,333747820514,1,1⟩],
 [⟨28,218,8680,8680,341038767996,1,1⟩],
 [⟨28,218,8680,8680,348406904250,1,1⟩],
 [⟨28,218,8680,8680,355851955988,1,1⟩],
 [⟨29,218,8680,8680,366638994276,1,1⟩],
 [⟨29,218,8680,8680,374297611712,1,1⟩],
 [⟨29,218,8680,8680,382032873005,1,1⟩],
 [⟨30,218,8680,8680,389844488134,1,1⟩],
 [⟨30,218,8680,8680,397732163463,1,1⟩],
 [⟨30,218,8680,8680,405695601836,1,1⟩],
 [⟨31,218,8680,8680,413734502670,1,1⟩],
 [⟨31,218,8680,8680,421848562034,1,1⟩],
 [⟨31,218,8680,8680,430037472728,1,1⟩],
 [⟨32,218,8680,8680,438300924357,1,1⟩]]
def far:List (List aj0):=aSy 122 (aSz 122 10 35 0x883cf7620da8220ec7253f850883948e2a6b8220ddf129a2208835b6caa4a8220cfe182c1b088324108c8d8220c242f81610882ee77a4aec220b514d8f07) 35 0
theorem valid:Trimmed aYy 218 94:=
 aaa.aaq.jkB.trim (M:=aSG) (N:=far) Kq
end aXG
def aYA:aEl:=⟨2472,18,7,5,[16,12,7]⟩
namespace aXH
def aSG:List (List aj0):=[[⟨17,62,640,2440,1996433782,1,1⟩,⟨63,207,2480,8240,3684453231,1,1⟩],[⟨13,120,480,4760,3897600069,1,1⟩,⟨121,207,4800,8240,5153774731,1,1⟩],[⟨8,85,280,3360,4210709551,1,1⟩,⟨86,207,3400,8240,6627598858,1,1⟩],[⟨2,45,231,1760,4407026809,1,1⟩,⟨46,207,1800,8240,8112798140,1,1⟩]] ++ aSz 207 85 4 0x236bee90009508da76695fcb82367c9a7aecb08d96fa7060002363b88832d008d86ddc59920235fbb5d080c08d73b25e24d8235afe8c416108d6456257adc23573193e6a508d554ac32b48235378e4e87608d4690d41e94234fd4a5da9108d3828eff2d8234c44fbf20108b2a13a8977822c8ca0aea3608b1c5189d98422c563f4e5fa08b0ee318de8822c212da4bac08b01c8d38ab822bed6d99bf808af5032fcfb022bbb00f423708ae8929adfa822b89e955d6c08adc7778410822b5a28380b608ad0b220bd0822b2bbee69d908ac542e123c422afeae7ac52088ba29f8ded4222d2f7d4f13088af67984ac8222a89b95aea088a4fbdece502227f9a15723088962b76000822245801d0100888ca9dea2642222023e1050088837d4e8c64221fc1b68abc0887aa591dc1c221d965a95640887222561f3c221b80115b2d08869f325f3c022197eb8b00f08862176404d422179223ba390885a8e4553142215ba196c290885356cab9882213f652cc4b0884c6fb9a3cc22124679082908845d793f0f0220f881e07660883b30303548220e1490355e088358662e498208cb312427208230239f5118208b6302b3b20822b05294278208a23a42edf0822627cf3f502088f41a9cdf0822187df4c602087d36870870821d211c8ce02086c06c3a5e08216ebb0caa0208542b2b1200821334ceb66820845a3e90a70820fa680460c22037b221d610880c3a2e94782202a0450392
def far:List (List aj0):=aSy 116 (aSz 116 13 36 0x209082029104082402937f89c208f943c88c10823c7f3c4e3c208ead064d3508238ef8ab7f4208dcc647577082357a2e9fdc208cf2580bfc082321f249dac208c1ede3cb50822ede591f40208b51effb1b) 36 0
theorem valid:aWE aYA 207 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXH
def aYD:aEl:=⟨1500,23,10,9,[]⟩
namespace aXI
def aSG:List (List aj0):=[[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,207,2800,8240,2869616692,1,1⟩],[⟨2,124,4920,4920,3088739596,1,1⟩,⟨125,207,4960,8240,4017570882,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,207,7400,8240,5173826795,1,1⟩]] ++ aSz 207 86 3 0x8f9f7a2e6bf823e5ccdb54fa08f8f007ec9c823e1b85e9de108f7ed677d60823ddb7e38b2008f6efcd48f94245905afd1030915c6c29841c23d535780b7f08f4d53f9605423d179a2c0bb08f3e8daac58c23cdd25b87a008f3019ea491023ca3fcd10f908f21f960cf282346c2211aa608d142cb3537023435980607e08d06b482a718234006128a6008cf9916b22c0233cc7fe16fd08cecc4044a3c23399f6842b708ce04ce05f0823368c74e9d108ad42c8bde6c22b38f46650c08ac8638ce72c22b0a7fd5f9408abcf26281e022add6b8a4e708ab1d983c64422ab1b94e51508aa7195ed5e022a876ac6d5a08a9cb257a3c422a5e816d2af08a92a4c67e7422a270c1516108a8510bfb63c22a01d22500f08a7bee685580229ddf98910908873247b1e1c221bb82d67ac0886ab3130d342219a6e4c734088629a33c91c2217abbc4bd00885ad9c563182215c6aa101208853718f36802213f79b44380884c6131b7d022123e727b3e08845a81f00b822109b05a03a0883f4591e020220f0d1b8558088359a132d58220cb60e5034088302aa4dc40220b6448b2fb0882b0b7950e8220a2659e24b088263aa4cdc42208fbb801d808221b5befa6c2087e3b762f50821d79cd00742086dd84ce57082198329f0242085e81f7db108215cd6e7ee020849dd5514f08210df890c782083d53ddcd90820dd6ca05702083190659bb0820afbecdbd82082674e6a3f0820846e1ea182201bdec7616
def far:List (List aj0):=aSy 114 (aSz 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:aWE aYD 207 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXI
def aYC:aWg:=⟨aYD,207,91,aXI.valid,by decide+kernel⟩
def aYB:aWf:=⟨aYA,207,91,aXH.valid,aYC,28206268605041700,by decide+kernel⟩
def aYE:aEl:=⟨2463,19,7,5,[14,11,6]⟩
namespace aXJ
def aSG:List (List aj0):=[[⟨15,15,560,560,959391688,1,1⟩,⟨16,61,600,2400,1976440770,1,1⟩,⟨62,206,2440,8200,3668814256,1,1⟩],[⟨12,118,440,4680,3857738315,1,1⟩,⟨119,206,4720,8200,5131906415,1,1⟩],[⟨7,80,240,3160,4076659207,1,1⟩,⟨81,206,3200,8200,6599475062,1,1⟩],[⟨2,83,231,3280,5986791904,1,1⟩,⟨84,206,3320,8200,8078359115,1,1⟩]] ++ aSz 206 85 4 0x236b6278ccfa08da541fd3ebc23674369c12608d94ecf6b81c23633800926208d84e6df651c235f4068dc5708d71d5a1280c235a8a0bb38408d628ebbb1ac2356c256fdfe08d53982376d823530ec96c9a08d44f275da2c234f6f89b18308d369e4af32822cbe4bd201608b289c352a7422c86e87921808b1aecc0c6b822c50d0b48d208b0d9073680422c1c068c97508b0087cb6ecc22be88beb40608af3d33f4b5c22bb662993ee08ae7733cb21822b858c3a94208adb6827b00022b560a4a97708acfb2599ac022b27de1764908ac4521fd61c222fb08bc92c088b947ba6848222cf8b1d187088ae935a5560222a565dc3a1088a4351fb8f02227c99555e5088957703b8bc22242c6fc2720888c01a130d42221d9a9995608882e0c93530221f9c0099e00887a1448dd78221d73645c30088719bcecfa0221b5fbc559c0886976e6e684221960e6ae8608861a4f53590221776b6ed590885a2530591c2215a0f472c208852f69b04882213df58c3d10884c17fcc2f02212318d9ff40884587d9e63c220f7660f69c0883aecc8a3c8220e0493070e0883549c794ec208ca4bb8a060822fed6c5dc0208b5639f3e00822ad4fecc6c208a1851ff7a08225fd520eb02088ea28d5570822162b9839c2087cac256eb0821d00fe6d082086b8feb65908216d27e8df020853ced6c6a082131fc7b6c42084557cd57d0820f956c91b02203775714e90880c2cdfa41022029d69b422
def far:List (List aj0):=aSy 116 (aSz 116 13 36 0x20907dcfdc170824018a25140208f9024a4b90823c6f13c8a0208ea90a2d6408238dfd34378208dc8851e56082356aec7160208cee96939b08232105c3110208c1b3bcb000822ed00f3810208b4e6dc9ec) 36 0
theorem valid:aWE aYE 206 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXJ
def aYH:aEl:=⟨1500,24,10,8,[]⟩
namespace aXK
def aSG:List (List aj0):=[[⟨1,79,3120,3120,1758208430,1,1⟩,⟨80,206,3160,8200,2862640784,1,1⟩],[⟨2,130,5160,5160,3163178487,1,1⟩,⟨131,206,5200,8200,4007772716,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,206,7600,8200,5161130730,1,1⟩]] ++ aSz 206 86 3 0x8f9d6e757fa023e54cda734608f8d0c0d4fc823e13e1defc008f7cf8c0a0c423dd433fd24108d6d354ad8e423d8975fd35c08f5abd93bd1c23d4cc7476b008f4bba4fd03823d115c8e41308f3d0862d55c23cd7388c80408f2ea879b5bc2349e5dee7b208d209b3da4d423466cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308cebadb8c34423395bed999608cdf4734771022b64d11170008ad336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244229ffa7932eb08a7b697fa89c221dbfc50e0708872aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0088261a7882a02088f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aYH 206 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXK
def aYG:aWg:=⟨aYH,206,91,aXK.valid,by decide+kernel⟩
def aYF:aWf:=⟨aYE,206,91,aXJ.valid,aYG,24785658386851800,by decide+kernel⟩
def aYI:aEl:=⟨2453,20,7,5,[13,10,5]⟩
namespace aXL
def aSG:List (List aj0):=[[⟨14,15,520,560,957442198,1,1⟩,⟨16,96,600,3800,2480682051,1,1⟩,⟨97,205,3840,8160,3653173912,1,1⟩],[⟨11,116,400,4600,3816928326,1,1⟩,⟨117,205,4640,8160,5110036214,1,1⟩],[⟨6,67,200,2640,3984448481,1,1⟩,⟨68,205,2680,8160,6571348884,1,1⟩],[⟨2,113,231,4480,6980278734,4,1⟩,⟨114,205,4520,8160,8043917234,1,1⟩]] ++ aSz 205 85 4 0x236ad552919e08da3192c97542366bc1ee79008d92db4d9ed42362b66e268808d82ebd24d18235ec46c0bb608d6ff8df5140235a158a05fc08d60c74dc078235653191fdd08d51e5803a382352a4ad211008d4354149c64234f0a6cda7708b3513a3790c22cb847dbe0608b2724bfb32822c81303c41c08b1987f60bf822c4b6214cbf08b0c3dcc9f1022c16df6fc3108aff46c24a0c22be3aa3920708af2a34dfcd822bb1c43b9f708ae653ddeed422b812f1d55908ada58d6b47822b51ec5bc3108aceb29230ac22b23fd4745f088c3615e5ba0222f762fdd84088b8657bd8e0222cc1e64fa8088adbf1c54c4222a23022ab6088a36e60a06422279989546408894c29170dc222400ddb4d40888b5963bed42221b11521e9088824443d9f8221f764aa7440887982ffd414221d506e1f360887115476bfc221b3f6749ae08868faa7b9f022194314a39b0886132863a3c22175b4a13c508859bc1b2578221587cf693008852966b07d82213c85ea7af0884bc03f8c9c22121ca220b708845381f78f8220f64a3cfb50883aa960b444220df495bfef082350d2bdd3c208c9664b6850822fb738fa40208b497117350822aa4d3e058208a0cffb21308225d2d464c42088e036ef59082213d9341402087c21c1f2b0821ce0dfd6782086b191154f08216b94bebfc208537280f49082130ac059d0208450bb04460820f84588af42083738bf97c0880c1f906f0422029de2baa9
def far:List (List aj0):=aSy 115 (aSz 115 13 36 0x20905e1253d10823f9de7e218208f727f826d0823bfc8f7b58208e8d67c74208238752efc88208daed011840823507d33a50208cd6b9c90c08231b47a4dd0208c05227d540822e7b1240c4208b3a038c7e) 36 0
theorem valid:aWE aYI 205 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXL
def aYL:aEl:=⟨1500,25,10,7,[]⟩
namespace aXM
def aSG:List (List aj0):=[[⟨1,88,3480,3480,1856700290,1,1⟩,⟨89,205,3520,8160,2855647919,1,1⟩],[⟨2,135,5360,5360,3223916836,1,1⟩,⟨136,205,5400,8160,3997951085,1,1⟩],[⟨2,195,7760,7760,5019462652,5,1⟩,⟨196,205,7800,8160,5148404948,1,1⟩]] ++ aSz 205 86 3 0x8f9b62b89acc23e4ccd8ac5b08f8b17989e7823e0c3dc89b208d7b1b06dda4235cce9b88fb08d6b6dbf276c23d8290f648708f590efc6e4c23d463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08d2d3708a4b023498bf0a63f08d1f3d1a32c8234617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408ade41887b7422b60dad3c3308ad241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d790887ae494edd0221d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742088ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aYL 205 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXM
def aYK:aWg:=⟨aYL,205,91,aXM.valid,by decide+kernel⟩
def aYJ:aWf:=⟨aYI,205,91,aXL.valid,aYK,21365048168661900,by decide+kernel⟩
def aYM:aEl:=⟨2444,21,7,5,[12,9,4]⟩
namespace aXN
def aSG:List (List aj0):=[[⟨13,15,480,560,955684256,1,1⟩,⟨16,125,600,4960,2828445076,1,1⟩,⟨126,204,5000,8120,3636789393,1,1⟩],[⟨10,112,360,4440,3743219551,1,1⟩,⟨113,204,4480,8120,5087127946,1,1⟩],[⟨5,52,165,2040,3853553344,1,1⟩,⟨53,204,2080,8120,6541893683,1,1⟩],[⟨2,139,231,5520,7735628925,4,1⟩,⟨140,204,5560,8120,8007858334,1,1⟩]] ++ aSz 204 85 4 0x236a49373ada08da0f48454d8236635dd57de08d90cdc65f8c236235e359ae08b80f4e0424c22de49751e6a08d6e1813021c2359a006cd0e08d5efbddf4c02355e2dbe22208d502ee3e51423523993ab8308d41b1c3326822cea4551a5f08b338514efd822cb2345c0f108b25a96c819c22c7b689b7f908b181f572b0022c45e43802c08b0ae75b8b2022c11a93deec08afe01f9055422bdeb99b59c08af16fa7126c22bad171d2a708ae530d476d022b7cc36bb4808ad945e6595422b4dc006cde08acdaf3735d0223200e41484088c26d15a5ac222f3af3bb57088b77fc2f7a4222c8a3de59b088ace7718f5c2229eecd22cd088a2a44303bc222768a78c26088940afeb4342223d48558680888aae148024222187be20d108881a4bc382c221f4fd62a3d08878eec4fd98221d2cbd96bd088708bdfbf10221b1e5c76c8088687b9aead022192491a22f08860bd5d800c22173f3166c90885950616f0422156e0408ec0885233ad39402213b0c412690884b660cc7402212071c6e1008844e6096ee0220f52611e110883a63ef030c220de4193f1808234cea08e64208c87956f2f0822f7f320a48208b3c37078b0822a72f368c4208a0143f26308225a6c137502088d5e3daec0822116f9935c2087b91d811b0821cbf71fbd82086a9d458c9082169f0aaef020853123835208212f4ce94e020844bc349810820f7280081420836f94a1d10880c11a42d4022029ae1c2f6
def far:List (List aj0):=aSy 115 (aSz 115 13 36 0x20905967b2090823f8b789cf0208f6df2c2920823bea99cec0208e88f9f6720823863b742c8208daa824fe808234f6de1ad4208cd28d4a4b08231a40cbebc208c011888e40822e6b3187b8208b361d7db7) 36 0
theorem valid:aWE aYM 204 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXN
def aYP:aEl:=⟨1500,26,10,7,[]⟩
namespace aXO
def aSG:List (List aj0):=[[⟨1,96,3800,3800,1940063781,1,1⟩,⟨97,204,3840,8120,2848637971,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,204,7120,8120,3988105816,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,204,7960,8120,5135649227,1,1⟩]] ++ aSz 204 86 3 0x8f9956f7ae3c23e44cd5fccc08d892320a9882360499a68fa08d793d4a82f4235c59f6ad2b08d69a63173b023d7babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08d39fdd0a4f0234cb5e2d10908d2bc5971418234932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ae98121a9c422b8d4f83f9a08add3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8221fb5258e2d0887a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208225da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far:List (List aj0):=aSy 112 (aSz 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:aWE aYP 204 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXO
def aYO:aWg:=⟨aYP,204,91,aXO.valid,by decide+kernel⟩
def aYN:aWf:=⟨aYM,204,91,aXN.valid,aYO,17944437950472000,by decide+kernel⟩
def aYQ:aEl:=⟨2476,12,8,5,[18,13,7]⟩
namespace aXP
def aSG:List (List aj0):=[[⟨19,48,720,1880,1754576791,1,1⟩,⟨49,213,1920,8480,3740736898,1,1⟩],[⟨14,93,520,3680,3430889729,1,1⟩,⟨94,213,3720,8480,5232607105,1,1⟩],[⟨8,79,280,3120,4061555851,1,1⟩,⟨80,213,3160,8480,6729287035,1,1⟩],[⟨2,71,231,2800,5548490944,1,1⟩,⟨72,213,2840,8480,8237852713,1,1⟩],[⟨3,181,297,7200,10593400925,4,1⟩,⟨182,213,7240,8480,9763235797,1,1⟩]] ++ aSz 213 83 5 0x23ecdc30a67508faaebc3ab2023e89ed8438f08d9a1fb05c5823647631bb1d08d89a6b9d1a423df857ad8a308f761e225da823db8ed2ca3808f666d799d7023d7ad3051ca08d57113561a42353e0ba356708d4809ee35cc23502995eeec08d3958374408234c87e792c508d2afc9de89c2348fbd1b2df08d1cf7a93520234585753d1808d0f49d9604422c224f1548808b01f3a71f7022beda6324c808af4f582e66c22bba5e5ae4508ae84fd4092022b887918a7a08adc02f7ba6c22b57f7ca6c608ad00f3fe27c22b28db9f45d08ac474f1c62022afb2590b8708ab93444777822aced65c02e08aae4d5f0768222a3ee7a564088a3c0566da0222672611ffb08894da7c54c82224006025ad0888b3e8d32442221a467191608881faa69c0c221f5e689699088790e840f88221d2e4f7d620887079bfe854221b13fdceb9088683bce897022190f4b621b0886053f8d04c22172004697e08858c155bf98221545e7c17f0885182c35250221380a50a110884a96de6ca02211cfda86140883f614eb294220f17896013088396e067738220da42a2aa408833c5bcb394220c433b13f00882e65d9fdd0208af4082699082294b52fd982089b5bee6a708224729c22bc2088876b4b5d0821fd79de6c4208767f4f15c0821b75aa4a0c2085d365e0ac08215638552c42084e133b2b208211b0aa01802203f9906e670880e24b4feb422031ac59711
def far:List (List aj0):=aSy 119 (aSz 119 12 36 0x82416ee4bf7c208fe2ad54b00823dad595408208ef5b4cb550823a07246c34208e0f936e01082367c4ec760208d30499553082330cd215c0208c57d3aa630822fb89791e4208b8629c8cb) 36 0
theorem valid:aWE aYQ 213 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXP
def aYT:aEl:=⟨1500,17,11,10,[]⟩
namespace aXQ
def aSG:List (List aj0):=[[⟨1,77,3040,3040,971243980,4,1⟩,⟨78,213,3080,8480,2911122838,1,1⟩],[⟨2,132,5240,5240,3187610655,1,1⟩,⟨133,213,5280,8480,4075876556,1,1⟩],[⟨2,195,7760,7760,5019462652,4,1⟩,⟨196,213,7800,8480,5249391147,1,1⟩]] ++ aSz 213 85 3 0x2468ccce89620919abae6ae30246495d42eda0918a088f7ae0246073ae7a8e09179a9e6d64424db9b86d39409366838d3ee824d7ab86e71a09156eddc44c82453d0b9384109147ad4ae3a824500b48e1e409138c283ce5023cc5b601fa208f2a2e2e223023c8c128412208f1bf0ed300823c53cc99b0308f0e0b603a5023c1ce6b750a08f007e222794233e7633f4ff08cf349c92694233b344805a908ce66ee64128233808cb391808cd9ee04dabc2334f3dfa55c08ccdc7aa16782331f5a5ba8508cc1fc541fb822af0e3c109008ab68c794f6822ac3dbf2ba208aab7887266822a98449348008aa0c0e1146022a6e1f1a2cc08a9665df001022a35278b04408a8873a5505822a0ed0f738e08a7f0bb2a800229e9e8249fb08a75ff455ccc229c66da7fbd08a6d4e7852a4229a461c01d108864f94f137822183c44635b0885cffb17f4422164949adbe088556166919422146d18f0460884e1e0e0cb02212a79482a8088473518d3942210f891eba708840a5bfb56c220f5fd75c1508836c168a06c220cfb27301e088312cd22064220ba075325b0882beb6a0e2c220a5a53facc08826fb3c5c7c220928372a260882259d4a1fc2208096f78020821e0426f1a42086fd24a2f508219f676b7602086024f0068082162c3cb4542084b1bd8ac60821126dad81c2083e520ecfd0820e0f12b34020832565fe8a0820b27115ae02082709a6c92082086677bbf02201c47ed590
def far:List (List aj0):=aSy 117 (aSz 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350822175a2fa8c208806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid:aWE aYT 213 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXQ
def aYS:aWg:=⟨aYT,213,90,aXQ.valid,by decide+kernel⟩
def aYR:aWf:=⟨aYQ,213,90,aXP.valid,aYS,31626878823231600,by decide+kernel⟩
def aYU:aEl:=⟨2438,13,8,5,[17,12,6]⟩
namespace aXR
def aSG:List (List aj0):=[[⟨18,48,680,1880,1741063004,1,1⟩,⟨49,212,1920,8440,3703960195,1,1⟩],[⟨13,93,480,3680,3404501953,1,1⟩,⟨94,212,3720,8440,5181254316,1,1⟩],[⟨7,73,240,2880,3873141477,1,1⟩,⟨74,212,2920,8440,6663416995,1,1⟩],[⟨2,94,231,3720,6342042873,1,1⟩,⟨95,212,3760,8440,8157491864,1,1⟩],[⟨3,194,297,7720,10894071307,4,1⟩,⟨195,212,7760,8440,9668397652,1,1⟩]] ++ aSz 212 83 5 0x23ec34b7ac2708fa859e765642367fd5aaf6508d97a57e6ed02363da8dfb3e08d8743ac688823def22caf4808f73dc0cfe8c23db010e0f8e08f64414873f8235724d452b108d54fa661e3423535da67de908d4607ff8b4c234fabaa4d4008d376aa8f4c8234c0f041acc08d2922f0d544234887d6c21708d1b315f6d7c234516437f1d08b0d9676368c22c1ba69c83408b0052af3dfc22be746721f908af3667c685822bb4456ec6508ae6d24695fc22b82a5227d908ada966ca57022b5266f30df08aceb3424d8022b238c1711308ac3290ec8c022af6159038008ab7f80b4ac422aca0424a5608aad206136802229f58573bd088a2a2280b9422262f4555d008893d4fdc6702223c0b6522e0888a46a42cf02221681645b6088810ff0e124221f25589f580887830a2d168221cf86924910886fa8581c58221ae12ad22f0886776893f842218df7691bb0885f9a838f242216f319beb6088581362e40c22151bd4775808850e00a6fd022135957b52808849ff1cabc02211ab432ba50883edf626c44220ef84844cf08838f5dcb8ac220d87534f4e0883357240af8220c28c2ecb40882e00a78874208adbe4cf8108228ef62804420899fe8253e082241fcffc6c208873da85fa0821f8dded688208756a51a760821b34e7034c2085c59ab19808215306f12b82084d57343630821185bb51ac2083efd945cc0880e01e9d1502203131719f6
def far:List (List aj0):=aSy 119 (aSz 119 13 35 0x20904a9312d30823f46f8e76c208f5a9f3c520823b94daf72c208e71852ae208237fe2adb18208d8f4758960823482eb227c208cb3e47d7c08231230ea434208bdf5735460822dde7703a4208b0892c615) 35 0
theorem valid:aWE aYU 212 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXR
def aYX:aEl:=⟨1500,18,11,9,[]⟩
namespace aXS
def aSG:List (List aj0):=[[⟨1,85,3360,3360,1021010246,4,1⟩,⟨86,212,3400,8440,2904246135,1,1⟩],[⟨2,137,5440,5440,3247898857,1,1⟩,⟨138,212,5480,8440,4066215656,1,1⟩],[⟨2,200,7960,7960,5084322439,5,1⟩,⟨201,212,8000,8440,5236868897,1,1⟩]] ++ aSz 212 85 3 0x24684cd2c2a109198c6878b4024641b9799b8091882ae6d73823dfff0df97308f77e2686b1024db2d395bbb09164d50033e02457428531860915554390e0824536ce0afb209146280754d4244fac77052808f375116091023cc0172807508f28d00c91a023c86bfc830e08f1aa58e843c23c4ec3d723c08f0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ce5693ac98c2337c96793f208cd8f8711f082334b870eb5808ccce1a6015c2331be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c229e7eb1fc8b08a75857eb2b4229c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20220920d005e7088223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aYX 212 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXS
def aYW:aWg:=⟨aYX,212,90,aXS.valid,by decide+kernel⟩
def aYV:aWf:=⟨aYU,212,90,aXR.valid,aYW,28206268605041700,by decide+kernel⟩
def aYY:aEl:=⟨2400,14,8,5,[16,11,5]⟩
namespace aXT
def aSG:List (List aj0):=[[⟨17,48,640,1880,1727443502,1,1⟩,⟨49,211,1920,8400,3666320861,1,1⟩],[⟨12,92,440,3640,3359559539,1,1⟩,⟨93,211,3680,8400,5128698542,1,1⟩],[⟨6,59,200,2320,3696629943,1,1⟩,⟨60,211,2360,8400,6596007606,1,1⟩],[⟨2,115,231,4560,6966454502,4,1⟩,⟨116,211,4600,8400,8075259530,1,1⟩],[⟨3,207,297,8240,11174813441,4,1⟩,⟨208,211,8280,8400,9571360773,1,1⟩]] ++ aSz 211 83 5 0x23eb8d2c893f08fa5c7c34aa423675bcb573508d952b062dc423633ed8d39508d84e05a0c7023de5dccf06108f7195b5ab4023da7239f1ab08f6210de2adc23569b6b28ab08d52df66aa5c2352d987db2b08d4401e9c014234f2cb608e508d3578fcbb48234b951a533708d27452f3b94234812d7e10908d19670ab8342344a6103e5e08b0bdf11f49422c14ee336d908afeadc05f1022be0d6eaa5f08af1d389566022bae1ce5aee08ae550d751b822b7cc1bb28408ad9260ae6a022b4cc6d7fd008acd5379a70c22b1e2d7a82308ac1d96cd12822af0f6acce808ab6b81fc94822ac5233e29b08aabefbe55442229ab3bb6e7088a180628f4c2225eb528bc708892cc2a19a822238038fc22088894b7467cc22212af5a346088802203a9f4221eeb7cc8f7088774f9a59dc221cc1bb1fee0886ed3da7630221aad94a82208866ae40b6f82218aee3657b0885ede1f09f82216c575e61608857629643d02214f10d9382088503a8ef5042213315ccb410884964b156a022118604bc540883e5b2716ac220ed8768615088387b7d7408220d69f2775d08832e6719514220c0dc801250822d997959c8208ac3468844082289196e0482089899eece508223cb4bed6820885fe06ed40821f428dd104208744f5c6d30821af2ba7bbc2085b782358608214fc376fc82084c96f98120821159d4c0c02083e5e98dd30880dde5295ac22030b3b4558
def far:List (List aj0):=aSy 118 (aSz 118 13 35 0x20901e6e1da90823e9b395984208f30dfc7530823af28c8e98208e4a18e7ee0823765055eec208d6a1c7af708233f2a86cc4208c90e9c0b8082309b6abe60208bbe7be4740822d5f3044e4208af2c999ab) 35 0
theorem valid:aWE aYY 211 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXT
def aY1:aEl:=⟨1500,19,11,9,[]⟩
namespace aXU
def aSG:List (List aj0):=[[⟨1,93,3680,3680,1909228141,1,1⟩,⟨94,211,3720,8400,2897353194,1,1⟩],[⟨2,142,5640,5640,3307104693,1,1⟩,⟨143,211,5680,8400,4056532288,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,211,8160,8400,5224318200,1,1⟩]] ++ aSz 211 85 3 0x2467ccd629e009196d22575dc23e3a15a5c0108f864d3bdc2023df8a6cf3ef08f761ae82f0c245abeeb7c10091632671c1582456d9832ee309153ba94d1e424530907f07008f44a2c311a423cf4da503ed08f35dfa7d04823cba784cb0f08f2771eabf2423c816d0b95308f195a2fb9b023c49bb144e308d0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008cd802dd37f823347d02226208ccbfba19da022b1866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018229e5ee12a5c08a750bb5c970229c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30220919678b7b088222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aY1 211 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXU
def aY0:aWg:=⟨aY1,211,90,aXU.valid,by decide+kernel⟩
def aYZ:aWf:=⟨aYY,211,90,aXT.valid,aY0,24785658386851800,by decide+kernel⟩
def aYz:ℕ→ℕ→aWf
 | 11,3=>aYB
 | 12,3=>aYF
 | 13,3=>aYJ
 | 14,3=>aYN
 | 5,4=>aYR
 | 6,4=>aYV
 | 7,4=>aYZ
 | _,_=>aXE
theorem aYv:aWe 7 4:=by
 refine⟨aYy,218,94,17103217514092200,aYz,
  ⟨by decide,by decide,Biv.a0c⟩,aXG.valid,?_⟩
 decide+kernel
end aaa.aaq
namespace aaa.Biv
def a0f:List aVO:=[⟨1104659,21383,8961,16488,87,178,2,1,31872894,10023513804630677⟩,⟨1119773,22095,9396,16946,90,178,2,1,37532830,11748861511973092⟩,⟨1137981,22344,9584,17123,88,179,2,1,40123609,12670029368020358⟩,⟨1156891,22344,9584,17131,88,179,2,1,40145615,12678838519310982⟩,⟨1179426,22344,9584,17141,88,179,2,1,40173876,12689989438014286⟩,⟨1205673,21383,9545,16408,83,180,2,1,37379324,11842210721990632⟩,⟨1237042,21383,9545,16420,83,180,2,1,37409693,11854709911195786⟩,⟨1275005,21286,9696,16361,83,180,2,1,38785387,12244631257427807⟩,⟨1317099,21286,9696,16378,83,181,2,1,38534094,12320863701448132⟩,⟨1366213,21286,9696,16398,83,181,2,1,38582899,12341864334074252⟩,⟨1420877,21286,9696,16421,83,182,2,1,38348801,12424580613155377⟩,⟨1480160,21286,9696,16446,83,182,2,1,38404121,12449953273624160⟩,⟨1580791,20332,9796,15410,41,175,1,1,79517546,21286802312644792⟩,⟨1725934,20332,9796,15415,39,175,1,1,79660100,21333145524239180⟩,⟨1926414,20332,9796,15427,37,177,1,1,78428700,21588436587169636⟩,⟨2139312,20332,9796,15467,37,175,1,1,77085768,20847419097393060⟩]
theorem a0e:adI.aVN 8 4 9440000000000000 222 94:=
 aWd.sound (xs:=a0f) Kq
end aaa.Biv
namespace aaa.aaq
open aeP Raw aae
def aY2:aEl:=⟨2443,8,4,6,[34,32,29,26,22,18,12,5]⟩
namespace aXV
def aSG:List (List aj0):=[
 [⟨35,44,1360,1720,1667323127,1,1⟩,⟨45,222,1760,8840,3793813040,1,1⟩],
 [⟨33,114,1280,4520,3775951533,1,1⟩,⟨115,222,4560,8840,5307141113,1,1⟩],
 [⟨30,61,1160,2400,3541667871,1,1⟩,⟨62,222,2440,8840,6825877729,1,1⟩],
 [⟨27,53,1040,2080,4034949465,1,1⟩,⟨54,222,2120,8840,8357409667,1,1⟩],
 [⟨23,25,880,960,3274672624,1,1⟩,⟨26,199,1000,7920,9321748163,1,1⟩,⟨200,222,7960,8840,9906943140,1,1⟩],
 [⟨19,59,720,2320,5822440788,1,1⟩,⟨60,222,2360,8840,11478878483,1,1⟩],
 [⟨13,39,480,1520,5988227151,1,1⟩,⟨40,222,1560,8840,13077207578,1,1⟩],
 [⟨6,23,495,880,5462547126,1,1⟩,⟨24,222,920,8840,14705654491,1,1⟩],
 [⟨4,75,561,2960,10925627286,1,1⟩,⟨76,222,3000,8840,16367731413,1,1⟩],
 [⟨4,161,627,6400,17934680590,4,1⟩,⟨162,222,6440,8840,18066762508,1,1⟩],
 [⟨5,214,693,8520,22885890286,5,4⟩,⟨215,222,8560,8840,19805894667,1,1⟩],
 [⟨5,222,759,8840,25452492824,4,4⟩],
 [⟨5,222,825,8840,29998067263,4,4⟩],
 [⟨6,222,891,8840,32377422654,4,1⟩],
 [⟨6,222,957,8840,34817645515,4,1⟩],
 [⟨6,222,1023,8840,37321575501,4,1⟩],
 [⟨7,222,1089,8840,39891874744,4,1⟩],
 [⟨7,222,1155,8840,42531032774,4,1⟩],
 [⟨7,222,1221,8840,45241372078,4,1⟩],
 [⟨8,222,1287,8840,48025054195,4,1⟩],
 [⟨8,222,1353,8840,50884086243,4,1⟩],
 [⟨8,222,1419,8840,53820327755,4,1⟩],
 [⟨9,222,1485,8840,56835497729,4,1⟩],
 [⟨9,222,1551,8840,59931181784,4,1⟩],
 [⟨9,222,1617,8840,63108839324,4,1⟩],
 [⟨10,222,1683,8840,66369810653,4,1⟩],
 [⟨10,222,1749,8840,69715323956,4,1⟩],
 [⟨10,222,1815,8840,78361989423,4,1⟩],
 [⟨11,222,1881,8840,82074829649,4,1⟩],
 [⟨11,222,1947,8840,85877559046,4,1⟩],
 [⟨11,222,2013,8840,89771116041,4,1⟩],
 [⟨12,222,2079,8840,93756354841,4,1⟩],
 [⟨12,222,2145,8840,97834050800,4,1⟩],
 [⟨12,222,2211,8840,102004905519,4,1⟩],
 [⟨13,222,2277,8840,106269551683,5,1⟩],
 [⟨13,222,2343,8840,110628557624,5,1⟩],
 [⟨13,222,2409,8840,115082431628,5,1⟩],
 [⟨14,222,2475,8840,119631625974,5,1⟩],
 [⟨14,222,8840,8840,105407936428,1,1⟩],
 [⟨14,222,8840,8840,109429110555,1,1⟩],
 [⟨15,222,8840,8840,113532029725,1,1⟩],
 [⟨15,222,8840,8840,117716917680,1,1⟩],
 [⟨15,222,8840,8840,121983964764,1,1⟩],
 [⟨16,222,8840,8840,126333330201,1,1⟩],
 [⟨16,222,8840,8840,130765144203,1,1⟩],
 [⟨16,222,8840,8840,135279509943,1,1⟩],
 [⟨17,222,8840,8840,139876505372,1,1⟩],
 [⟨17,222,8840,8840,144556184914,1,1⟩],
 [⟨17,222,8840,8840,153919470853,1,1⟩],
 [⟨18,222,8840,8840,158882781173,1,1⟩],
 [⟨18,222,8840,8840,163930366392,1,1⟩],
 [⟨18,222,8840,8840,169062213908,1,1⟩],
 [⟨19,222,8840,8840,174278293399,1,1⟩],
 [⟨19,222,8840,8840,179578557944,1,1⟩],
 [⟨19,222,8840,8840,184962945052,1,1⟩],
 [⟨20,222,8840,8840,190431377622,1,1⟩],
 [⟨20,222,8840,8840,195983764834,1,1⟩],
 [⟨20,222,8840,8840,201620002969,1,1⟩],
 [⟨21,222,8840,8840,207339976177,1,1⟩],
 [⟨21,222,8840,8840,213143557184,1,1⟩],
 [⟨21,222,8840,8840,219030607951,1,1⟩],
 [⟨22,222,8840,8840,225000980281,1,1⟩],
 [⟨22,222,8840,8840,231054516388,1,1⟩],
 [⟨22,222,8840,8840,237191049418,1,1⟩],
 [⟨23,222,8840,8840,243410403939,1,1⟩],
 [⟨23,222,8840,8840,249712396393,1,1⟩],
 [⟨23,222,8840,8840,256096835512,1,1⟩],
 [⟨24,222,8840,8840,262563522714,1,1⟩],
 [⟨24,222,8840,8840,269112252456,1,1⟩],
 [⟨24,222,8840,8840,275742812578,1,1⟩],
 [⟨25,222,8840,8840,282454984611,1,1⟩],
 [⟨25,222,8840,8840,289248544069,1,1⟩],
 [⟨25,222,8840,8840,296123260718,1,1⟩],
 [⟨26,222,8840,8840,303078898825,1,1⟩],
 [⟨26,222,8840,8840,310115217395,1,1⟩],
 [⟨26,222,8840,8840,317231970385,1,1⟩],
 [⟨27,222,8840,8840,324428906905,1,1⟩],
 [⟨27,222,8840,8840,331705771408,1,1⟩],
 [⟨27,222,8840,8840,339062303866,1,1⟩],
 [⟨28,222,8840,8840,346498239927,1,1⟩],
 [⟨28,222,8840,8840,354013311070,1,1⟩],
 [⟨28,222,8840,8840,361607244749,1,1⟩],
 [⟨29,222,8840,8840,372584638462,1,1⟩],
 [⟨29,222,8840,8840,380397160092,1,1⟩],
 [⟨29,222,8840,8840,388288291209,1,1⟩],
 [⟨30,222,8840,8840,396257742926,1,1⟩],
 [⟨30,222,8840,8840,404305222839,1,1⟩],
 [⟨30,222,8840,8840,412430435122,1,1⟩],
 [⟨31,222,8840,8840,420633080613,1,1⟩],
 [⟨31,222,8840,8840,428912856899,1,1⟩],
 [⟨31,222,8840,8840,437269458387,1,1⟩],
 [⟨32,222,8840,8840,445702576378,1,1⟩]]
def far:List (List aj0):=aSy 121 (aSz 121 10 35 0x883c58a28700220ea09957a708838b330f224220dbac138cc0883529dfd560220cdbefd89808831bca00d6c220c041f4d9a0882e6b510c10220b33451f79) 35 0
theorem valid:Trimmed aY2 222 94:=
 aaa.aaq.jkB.trim (M:=aSG) (N:=far) Kq
end aXV
def aY4:aEl:=⟨2434,19,7,6,[15,11,6]⟩
namespace aXW
def aSG:List (List aj0):=[[⟨16,59,600,2320,1931843751,1,1⟩,⟨60,211,2360,8400,3692146963,1,1⟩],[⟨12,114,440,4520,3769003413,1,1⟩,⟨115,211,4560,8400,5164721856,1,1⟩],[⟨7,75,240,2960,3923026736,1,1⟩,⟨76,211,3000,8400,6642123403,1,1⟩],[⟨2,81,231,3200,5878952231,1,1⟩,⟨82,211,3240,8400,8131361302,1,1⟩]] ++ aSz 211 85 4 0x236dd136f86208daec330c78423699571cef308d9dfcb5418423656e0426d908d8d87eeca4023615b1942d108d7a00062190235c8781e38508d6a50b776982358a60a77ae08d5af4727d142354d9692e2d08d4bebd3a63c235121c4814108d3d37723bd8234d7f41956408d2ed7dffd5c22c9f2041eb708b20cda8add422c67a2e426708b131951903822c317e0734708b05bb58cf6022bfcb3948f408af8b434ce3822bc9455509b08aec04535ca022b9734ed65108adfac18cc3c22b6683da5d908ad3abdee05422b37336c16208ac803f3927022b0944c0cb208abcb497a4f0222dcb8beac6088b1bdfcfb7c222b1900cbce088a72044affc22287cb0a90808898185b489c2224cd92d0a50888e6a0df78822226ce7f17a0888512fb620c222022066e200887c12f1cdf8221decde27400887369a0f108221bcd56cfb00886b169579c02219c34eb9bd088631933ec282217ce9977080885b70b2bf682215eefe4667088541c13ab1c221424364bcb0884d1a1c166422126dea8f6608846694ca13c220fa8c1d6920883ba8153cdc220e3000fc8808835ea8bb28c208cc9d79252082307626b240208b75a22dc60822b48208b98208a32a09abf082265d3a37182088fff2c6bc08221b1af32082087dc95cd880821d412a349c2086c761532f0821702a296382085479a49ce082134577df6420845dc1a2ac0820fb241a70c22037d9280960880c4233f4342202a1c0ebc8
def far:List (List aj0):=aSy 116 (aSz 116 13 36 0x209070b978e20823fe4ee1670208f8361a1bf0823c3cb2e2d0208e9c9d81f108238aed1fac8208dbc71f794082353b57e85c208ce2e055f208231e2426954208c0fe612fe0822ea37f14c4208b437c6c92) 36 0
theorem valid:aWE aY4 211 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXW
def aY7:aEl:=⟨1500,24,10,8,[]⟩
namespace aXX
def aSG:List (List aj0):=[[⟨1,79,3120,3120,1758208430,1,1⟩,⟨80,211,3160,8400,2897353194,1,1⟩],[⟨2,130,5160,5160,3163178487,1,1⟩,⟨131,211,5200,8400,4056532288,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,211,7600,8400,5224318200,1,1⟩]] ++ aSz 211 86 3 0x8fa7a8eb8ef823e7ccd629e008f96d22575dc23e3a15a5c0108f864d3bdc2023df8a6cf3ef08f761ae82f0c245abeeb7c1008f632671c15823d6d9832ee308f53ba94d1e423d30907f07008f44a2c311a423cf4da503ed08f35dfa7d04823cba784cb0f08d2771eabf24234816d0b95308d195a2fb9b023449bb144e308d0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd822b78a03e77008ad802dd37f822b47d02226208acbfba19da022b1866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018221e5ee12a5c088750bb5c970221c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30208919678b7b082222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aY7 211 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXX
def aY6:aWg:=⟨aY7,211,91,aXX.valid,by decide+kernel⟩
def aY5:aWf:=⟨aY4,211,91,aXW.valid,aY6,24785658386851800,by decide+kernel⟩
def aY8:aEl:=⟨2425,20,7,6,[14,10,5]⟩
namespace aXY
def aSG:List (List aj0):=[[⟨15,58,560,2280,1911623535,1,1⟩,⟨59,210,2320,8360,3676544072,1,1⟩],[⟨11,111,400,4400,3711870597,1,1⟩,⟨112,210,4440,8360,5142903423,1,1⟩],[⟨6,63,200,2480,3840694476,1,1⟩,⟨64,210,2520,8360,6614062858,1,1⟩],[⟨2,111,231,4400,6878371526,1,1⟩,⟨112,210,4440,8360,8096998388,1,1⟩]] ++ aSz 210 85 4 0x236d451d2afb08dac9e8cbd6023690f30da6208d9bef2ec32c2364ed79272608d8b90fa86182360e021730908d78233b1f10235c12fdbb5708d68893ef1b4235836c9cfa108d5941c3993423546f49dddd08d4a4d65fc982350bca47da808d3bacbddaf4234d1efef0c808b2d605d68fc22c9967d08ba08b1f68d0df7022c62341083608b11c69df81c22c2c56b7ff408b047a43566422bf7d1b260508af78437d86422bc4a6ca6c608aeae4e9cca022b92d7a6e8108ade9cbe080822b6265c6a7608ad2ac0ed6e022b33527bff608ac7132ac30822b059ee77e7088bbd2532814222d94bf1ce0088b0e9ba8dd0222ae5a449ad088a65982bf7422284ca425c60889763e75bec2224a2008c2f0888dc1d0767022224453a9e90888476779680221ffc5113c40887b81abf77c221dc9e8eb7108872e31e631c221bad032d1b0886a9a5cc0282219a57e7e4408862a6ccf5f02217b32ecf7e0885b07a711e82215d5dbcc6608853bbee9e1c22140d3f160a0884cc26b1af02212590244e008846199f9484220f9707aa370883b64b9ad78220e2006e80e08835adfd2378208cbb841d210823040010a50208b68dcccbf0822b1803b0e4208a2751d6220822632cab0402088f60464d9082218c96da342087d3f302030821d2119014c2086bff6f27608216e97b3f84208541d7a20308213307aced0208459023da70820fa136a38c220379c976520880c34ec354022029ee734cd
def far:List (List aj0):=aSy 115 (aSz 115 13 36 0x209050fdfea20823f6a3c6c18208f65bed2b70823bca38663c208e80fdafb30823844387d4c208da2bfba4f08234d84a5eec208ccb06914208231866d01b8208bf9cffbc50822e4e8f4f3c208b2f158ff7) 36 0
theorem valid:aWE aY8 210 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXY
def aZb:aEl:=⟨1500,25,10,8,[]⟩
namespace aXZ
def aSG:List (List aj0):=[[⟨1,88,3480,3480,1856700290,1,1⟩,⟨89,210,3520,8360,2890443897,1,1⟩],[⟨2,135,5360,5360,3223916836,1,1⟩,⟨136,210,5400,8360,4046826291,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,210,7760,8360,5211738851,1,1⟩]] ++ aSz 210 86 3 0x8fa59d41f20823e74cd8bc1308f94ddc0631023e3271c734508f846f8e80f0235f15cb681a08d7453661b8c23da509d331608f6177e1e22c23d67080de1808f5220ef8cac23d2a52ef9b608f431d7e178823ceeed2ddaf08d346e39225c234b4d96ff2208d2613c8a9c82347c1a4e3ca08d180ed0cff823444b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ae35de3a3c822b74aa0337908ad70d4924f822b441934a4708acb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10221e3f0fd1cb0887491ea99f4221c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94208911fdb79b0822207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aZb 210 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aXZ
def aZa:aWg:=⟨aZb,210,91,aXZ.valid,by decide+kernel⟩
def aY9:aWf:=⟨aY8,210,91,aXY.valid,aZa,21365048168661900,by decide+kernel⟩
def aZc:aEl:=⟨2416,21,7,6,[12,9,4]⟩
namespace aX0
def aSG:List (List aj0):=[[⟨13,13,480,480,492948397,1,1⟩,⟨14,57,520,2240,1891312645,1,1⟩,⟨58,209,2280,8320,3660183922,1,1⟩],[⟨10,108,360,4280,3654229298,1,1⟩,⟨109,209,4320,8320,5120028735,1,1⟩],[⟨5,49,165,1920,3718322837,1,1⟩,⟨50,209,1960,8320,6584650123,1,1⟩],[⟨2,138,231,5480,7663594278,4,1⟩,⟨139,209,5520,8320,8060990460,1,1⟩]] ++ aSz 209 85 4 0x236cb901649108daa79e14ba8236888ee29a608d99e1a1c5bc23646ceca2c708d899a00969423606528510708d764264cd58235b9d77c9c208d66bdc3794c2357c689798708d578b1a42542354042d04c708d48ab068b4023505689220b08b3a1e208ed022ccbdc3320c08b2be4fafdc822c939ff256608b1e00228df422c5cb5f5e4108b10701d77d422c272048d4a08b03356adfe022bf2e0d893908af65082289c22bbff97200308ae9c1d2293422b8e6bbe0c108add89c044a022b5e393dd0208ad1a8a75bfc22b2f634604708ac61ed6963c22301eaf9bf0088baec8ff61c222d5d1445ce088b01206b6b4222ab16d273d088a58f5d650422281bc09a3a08896ac4e4648222475a6c4310888d167c372c22221afb94b708883d6ec5678221fd5dbdc160887aed6eeaf0221da63802b10887259b5e9dc221b8bf854250886a1b508b94221986fbcfb50886231a635a422179716cbcf0885a9bf0a83c2215bc1168230885359355dac2213f5a5ca690884c683e0e302212437e231808845c79050f4220f84c67ecf0883b1f4e8354220e0f8c225d082356f791d68208cacb6bc84082300801fca0208b5ba4c4a80822ae62b8794208a1b9832d80822606c00a902088ebb3747d082216605b7102087caf681a90821cffb37b002086b83c3eba08216cf411ad820853bd4cbb4082131a8f91182084540c0d870820f8f63e1cc208375d3718c0880c2704be3422029f6466fc
def far:List (List aj0):=aSy 115 (aSz 115 13 36 0x20904c4f9e250823f57be1d5c208f612e4d0f0823bb8339610208e7c8c13410823832b18b88208d9e6e28bf08234c745f9a0208cc6d6400d0823175f026ec208bf5c234820822e3e9f4dcc208b2b2bb07d) 36 0
theorem valid:aWE aZc 209 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX0
def aZf:aEl:=⟨1500,26,10,7,[]⟩
namespace aX1
def aSG:List (List aj0):=[[⟨1,96,3800,3800,1940063781,1,1⟩,⟨97,209,3840,8320,2883518127,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,209,7120,8320,4037097501,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,209,7960,8320,5199130641,1,1⟩]] ++ aSz 209 86 3 0x8fa3919496ac23e6ccda761d08f92e95847b82362acdddd0808d8291debce4235ea129540408d728be229c423d9e24e7f4908f5fc950912823d6077e3e0708f5087493a9423d24155cab908f41983863ec234e900091ea08d32fcc9fda8234af3a91c5c08d24b5a650a423476c79024708d16c371c6a82343fa98dc3808d0926cca88423409e30313108cfbe052d044233d5765617508ceef09b4cec22ba265d8d7108ae25837f52422b70b3c77f308ad617b4e57422b4062462d308aca2f97e60c22b11735e4de08abea05fb33c22ae3e8fb7c708ab36a83229022ab7c4e7c5a08aa88e701d9c22a8d08c730e08a9e0c8a692822a63b61267808a93e52a2eb022a2bbffeb4308a8631bd724022a0627327740887cf8339fd0221e1f3df12f08874181d1d1c221bf26998b80886b9194dbe82219dbfa0e6b08863649e75a02217dbecea870885b9121e7282215f23840d00885416e6673022141ec935400884cf58c2930221261824583088462c84d8682210ba39395d0883fbb0a90f4220f28b4aaed08835fc975b68220ccd1b5ab50883080c78c70220b785c92760882b563392dc220a37b288c2088267aecdcfc20890a9286f508221ec86fbb02087f04fa6a50821da80153942086e814fda708219a9aefff02085f0df74bd08215ed1dfc902084a47cb8ad08210f7610c602083da8de2d60820de99d62a020831d2a18410820b0a5ca51820826a6aff40082085174bbec2201c01fbff0
def far:List (List aj0):=aSy 112 (aSz 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:aWE aZf 209 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX1
def aZe:aWg:=⟨aZf,209,91,aX1.valid,by decide+kernel⟩
def aZd:aWf:=⟨aZc,209,91,aX0.valid,aZe,17944437950472000,by decide+kernel⟩
def aZg:aEl:=⟨2406,22,7,6,[11,8,3]⟩
namespace aX2
def aSG:List (List aj0):=[[⟨12,13,440,480,492030215,1,1⟩,⟨14,89,520,3520,2364714352,1,1⟩,⟨90,208,3560,8280,3644579312,1,1⟩],[⟨9,104,320,4120,3578025486,1,1⟩,⟨105,208,4160,8280,5098207941,1,1⟩],[⟨4,48,165,1880,3672234540,1,1⟩,⟨49,208,1920,8280,6556586601,1,1⟩],[⟨2,162,231,6440,8293940889,4,1⟩,⟨163,208,6480,8280,8026623983,1,1⟩]] ++ aSz 208 85 4 0x236c2bd63cbf08da850fc71dc2368019e275308d97cfe3a8702363eb54e16908d879edde50022dfe9260ca808d74658f6edc235b28f1382e08d64f641fc4823575746bca808d55d863a79c23539a0bebd908d470c924bac22cff1679a3408b3893669a9c22cc5d7f464108b2a6d73bc6c22c8de76fe7408b1c9b46de8c22c5747142f908b0f1d66b21c22c21f8ee2d608b01f452d5f822bedfeed3a408af52083297822bbb5ae02f508ae8a267041422b8a0e7207908adc7a644d8c22b5a1b25fa308ad0a8d6719022b2b8252f6d088c52e0d28c8222fe451e6b3088ba0a4b1088222d26476339088af3dc4095c222a7e109946088a4c89b52dc2227ebb4116108895f7da47a422244a147d320888c6e3eb1b42221f2674d08088833a688c9c221fb02682490887a5c2915bc221d8342c6a208871d333576c221b6ba4af46088699f17c3382219692b8eee08861bf3f22f822177bac1b320885a32e4ce182215a2eee0ca08852f910124c2213deae82c40884c108cc1f022122e95c2130884577e2e130220f730c3c0f0883adbf29264220dff91f3980823532ea1df8208c9e6329920822fd1dbd7a0208b4edf43070822ab60e25ec208a10494b8f08225dc4ff6342088e1c4eec20822140eccf042087c25392250821cdfa1b9002086b0d1baee08216b61949442085361206240821305920e4420844f4c8d670820f7e5878b82083720a4fd20880c19bcaa0c22029c87389f
def far:List (List aj0):=aSy 114 (aSz 114 13 36 0x20902c9479660823edd0dc514208f438bd0c50823b45ba5a90208e60ec8e2e08237c819341c208d84bc30d90823464397368208caefcb73e082311a1b99f0208bdfac4e7b0822de9b03678208b16c4f9a9) 36 0
theorem valid:aWE aZg 208 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX2
def aZj:aEl:=⟨1500,27,10,6,[]⟩
namespace aX3
def aSG:List (List aj0):=[[⟨1,104,4120,4120,2019997377,1,1⟩,⟨105,208,4160,8280,2876575766,1,1⟩],[⟨2,184,7320,7320,3785949092,4,1⟩,⟨185,208,7360,8280,4027345754,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,208,8160,8280,5186493360,1,1⟩]] ++ aSz 208 86 3 0x8da185e36ec423664cdb54d308d90f4ed187c2362329e96c308d80b42c86f8235e2c86b5b208d70c45c52cc23d973ff5f1e08f5e1abdc8f023d59e7b4d8d08f4eeda1d7c42351dd7c62ab08d4012f1f428234e312e201308d318b5a6074234a99bb226a08d235783b2c02347174d149f08d1578129d4c2343aa0ca0c608d07eda7aca0234052215e3308cfab8def9ac233d0fb1bc4808aedda4fcd7022b9e2e2e95308ae1528c33a422b6cbd8b4c408ad5222078d022b3cab56bd108ac94992901022b0df99af6208abdc9615b8c22ae0aa441f808ab2a203d19422ab4bf1cbef08aa7d3e7f75822a8a39c940b08a9d5f71a88822a611bc29ff08a9344f920bc22a29660ce9b08a85a13f69bc22203fcaf6680887c734efb14221dff6b86d6088739e4d4ba0221bd54bd19f0886b225552742219c16fc87308862ff6aaf002217c3d5056d0885b357567d02215dc719f9208853c43cc54c22140b32c0d60884cab611ac022124ffaf15808845ea5449b82210aaa00a490883f8050c6b0220f1ae8c18508835cb579a80220cc195701f0883055b8b270220b6e5346c80882b30d912c0220a2f06e175082265acb91f020890325f62d08221d125ca142087ea0439d20821d90e9ffec2086e2cd9b0e08219966f46c42085ec802a8008215dd48f4e42084a1299c4608210eb7756882083d7e66c740820de035ca1420831b18b6370820b03268f80208268dd1deb082084c2cc9142201bf066be9
def far:List (List aj0):=aSy 112 (aSz 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:aWE aZj 208 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX3
def aZi:aWg:=⟨aZj,208,91,aX3.valid,by decide+kernel⟩
def aZh:aWf:=⟨aZg,208,91,aX2.valid,aZi,14523827732282100,by decide+kernel⟩
def aZk:aEl:=⟨2438,13,8,6,[17,12,6]⟩
namespace aX4
def aSG:List (List aj0):=[[⟨18,46,680,1800,1703757045,1,1⟩,⟨47,217,1840,8640,3747585808,1,1⟩],[⟨13,88,480,3480,3311013392,1,1⟩,⟨89,217,3520,8640,5242381589,1,1⟩],[⟨7,69,240,2720,3764725091,1,1⟩,⟨70,217,2760,8640,6742319743,1,1⟩],[⟨2,93,231,3680,6307943649,1,1⟩,⟨94,217,3720,8640,8254615126,1,1⟩]] ++ aSz 217 84 4 0x8fbacd76717c23ec86c1499808fa97dbe59e423683d6de2cb08d988305f90c2364096fa81408f8463a4aea823df1081eb0208f7435e8f5ec23db0fd7159608f645e754be8235724d1c1cb08d54dde467e023534f97fe8008d45b4cbf27c234f904e8af508d36e3bc2268234be718bc1b08d286b3f49b4234854185dc508d1a4bd951642344d76d8f1108b0c8607205022c17136994208aff1a3dea2c22be218fc02508af208ea628c22bae8930ae708ae5526fcf8822b7c658043708ad8f726f68422b4baf3702c08accf75cdce422b1c676f64508ac1535155a822aee8f0bda408ab60b35531022ac226af91c08aab1f28f320222972eb60a508a9bb590dc142225abf74e1a08891c0c293b422233a0f48dd0888826476f002220deb68c3d0887ee5ec3660221e99dc8edb08875ff5ec534221c6b687e400886d7229705c221a53380284088653dadb7cc2218511dd2120885d611e2df4221664e0106e08855db7781f422148e36736d0884eab789bcc2212ccc82b8908847cf99c12c220ff8a0ba250883cd4ab63c4220e7699c62e08836f36c7ed4220d07dad976088315e0c8de8220babbc4f7e0822c11b2d974208a61789da4082270b0876302089282907d208222462b3f102087fec273f00821dbea1a7702086e4128c1508217637ec16420855d8962220821394879b3820846f754cdf0820ff132a9a822038b6e04800880c7270769c2202ac0866bb
def far:List (List aj0):=aSy 119 (aSz 119 13 35 0x20904a9312d30823f46f8e76c208f5a9f3c520823b94daf72c208e71852ae208237fe2adb18208d8f4758960823482eb227c208cb3e47d7c08231230ea434208bdf5735460822dde7703a4208b0892c615) 35 0
theorem valid:aWE aZk 217 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX4
def aZn:aEl:=⟨1500,18,11,9,[]⟩
namespace aX5
def aSG:List (List aj0):=[[⟨1,85,3360,3360,1021010246,4,1⟩,⟨86,217,3400,8640,2938469533,1,1⟩],[⟨2,137,5440,5440,3247898857,1,1⟩,⟨138,217,5480,8640,4114298638,1,1⟩],[⟨2,200,7960,7960,5084322439,5,1⟩,⟨201,217,8000,8640,5299199702,1,1⟩]] ++ aSz 217 85 3 0x246accb5ab5f091a28c46949424667ec01cad091917f1b46442462462b77ae08f80c7cedbd424dd54b8c17f0936d3db3c36824594f8ad0100915d545f31f42455601946810914dc25244a02451868ef1d508f3e88367f8423cdc315c42e08f2fa6b1e2e423ca15d6c81c08f211e66b41423c67efa11a208f12eff33c0c23c2fea6ac6a08d051bf17a2c233f950286c008cf7a2f6c890233c4232589d08cea85936f4823390659860508cddc452234c2335e199fbd708cd15fb76cc02332d41405dd08cc55840efdc22afdde61cc408ab9ae64924022acff2caa5e08aae628f755822aa3801c20208aa37524bccc22a7887ccaae08a98e67c15e022a3e8ebca2c08a8ab5741c1022a177a4dbc308a811f138d60229f1dbe701808a77e64a1670229cdb41d1f108a6f0b32987c221ab032ede9088668dd09ad022189c8f55800885e6e0bef782216a04d0bc508856abab68a42214bb59103e0884f464e6cec2212ed959a8e088483d653118221136d7f7aa088419027570c220f96e5f7ca0883785f2fc20220d2920ac3608831d890f2c4220bc87a544b0882c80508880220a7ce0f772088277b386e8c220945c69d5b08822c6cc844022082279ad520821e5ff5d4f42087121ea1c80821a42e86acc208613a9501d082166b0817542084beec38ce08211560e4ce02083efa313c50820e3447d38020832d92d5230820b438e5628208276bd2fb4082087b4daa242201c8d42add
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aZn 217 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX5
def aZm:aWg:=⟨aZn,217,90,aX5.valid,by decide+kernel⟩
def aZl:aWf:=⟨aZk,217,90,aX4.valid,aZm,28206268605041700,by decide+kernel⟩
def aZo:aEl:=⟨2400,14,8,6,[16,11,5]⟩
namespace aX6
def aSG:List (List aj0):=[[⟨17,46,640,1800,1690429270,1,1⟩,⟨47,216,1840,8600,3709707783,1,1⟩],[⟨12,87,440,3440,3266281289,1,1⟩,⟨88,216,3480,8600,5189494097,1,1⟩],[⟨6,56,200,2200,3600645987,1,1⟩,⟨57,216,2240,8600,6674487947,1,1⟩],[⟨2,114,231,4520,6935813841,4,1⟩,⟨115,216,4560,8600,8171872507,1,1⟩],[⟨3,206,297,8200,11147190348,4,1⟩,⟨207,216,8240,8600,9686698864,1,1⟩]] ++ aSz 216 83 5 0x23ee0bdbd49e08faf890237e42369bde77eef08d9e7b5838dc23658511929008d8dc27d496023e0848cf17a08f79fbbab49023dc7ea7cd3608f6a0ef52f4823d88e34106808d5a7843bc582354b358a7fa08d4b383f99c82350ee3b405c08d3c4f7cd4c8234d3f002d2b08d2dbe89e0e42349a5ca4d0308d1f85ef1ef8234622bae8f908d11a62e513422c2b5f18ef608b041fc1f93822bf5f8be62c08af6f31c9c8c22bc1fa57c9e08aea20a7eb6022b8f6578ca808adda8c3c4a022b5e3b8b92508ad18bc5119422b2e7dcbeae08ac5c9f4726422b002d4181f08aba638cb3a422ad34ab944c08aaf58b9040022aa7d6bda76088a4a992df742226a95d787f08895a6b7502422242f9e272d0888becb663002221cc5ae542088828c915d24221f7f87bf58088798609ac44221d49111bc108870d8bff0cc221b28da95c308868842f129c22191ebdab600886087a6953022172a88384f08858e244162c22154bfab91d0885192ebe378221382c652290884a98409a642211ce8a97d20883f5ddfe800220f153f03d5088395f9efed0220d9f60016808833ae4fcedc220c3c6dfe1e0882e475aa8b0208aebb488970822927b059d42089ac5fa2d5082244bbcd4a020887d7874e00821faf5a4a8c20875de2338e0821b4dc57b482085cab42e430821541a56d442084d90d1eaa0821191ae98382083f24e225e0880e09eabcf4220314b4222c
def far:List (List aj0):=aSy 118 (aSz 118 13 35 0x20901e6e1da90823e9b395984208f30dfc7530823af28c8e98208e4a18e7ee0823765055eec208d6a1c7af708233f2a86cc4208c90e9c0b8082309b6abe60208bbe7be4740822d5f3044e4208af2c999ab) 35 0
theorem valid:aWE aZo 216 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX6
def aZr:aEl:=⟨1500,19,11,9,[]⟩
namespace aX7
def aSG:List (List aj0):=[[⟨1,93,3680,3680,1909228141,1,1⟩,⟨94,216,3720,8600,2931656652,1,1⟩],[⟨2,142,5640,5640,3307104693,1,1⟩,⟨143,216,5680,8600,4104726034,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,216,8160,8600,5286789233,1,1⟩]] ++ aSz 216 85 3 0x246a4cbd0f45091a097f2d25824660486126d08f8fa17bad3023e1d18cf5e508f7f005773b8245ce66cdaa10916b8f2c24f02458e68a44260915bbabfecf02454fc4191460914c3d116eb823d127bda22008f3d16ca78b823cd69287ae108f2e4891513423c9c0ab370f08f1fd3087f2023c62e6dfa8808f11b6ce88b02342b297dfb408d03f47da5f4233f4d4ee27908cf68cab6520233bfeb7c74308ce97fe83dbc2338c6f5fd5a08cdccebf0f682335a62b7bae08cd079b4881c23329c7896e208ac481466d0422afa9fbcf4008ab8e5eabfb822acced194fa08aada80eb8a822aa0b14008d08aa2c8158db022a75eda7cee08a984656f9a022a3c34f87d308a8a2502b1a422a15500226008a809a3e12dc229efdf025cc08a776c8c24d4229cbe28dcfa0886e9c07c870221a95ae345a0886628b4847c2218847dbd840885e127a2d3022168a8d7cc108856591f9d742214a7ca75150884efc4450d82212dc16e5a108847fb58a5582211274829230884155948544220f892427310883754d6e1bc220d1da3fb0108831ada82d54220bbe7ad4b60882c5b1e3dec220a743f9830088275b410fc022093e64b1ed08822ab9669cc20881c391baa0821e490a127420870ce21f1a0821a2fd3e51420860f54afd2082165b5ce8102084bba23860082114a47e8482083ed0417f50820e2b00744420832b8902920820b3c74399820827535a9ad08208761c56002201c7bfbbaa
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aZr 216 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX7
def aZq:aWg:=⟨aZr,216,90,aX7.valid,by decide+kernel⟩
def aZp:aWf:=⟨aZo,216,90,aX6.valid,aZq,24785658386851800,by decide+kernel⟩
def aZs:aEl:=⟨2362,15,8,6,[15,10,4]⟩
namespace aX8
def aSG:List (List aj0):=[[⟨16,46,600,1800,1676995577,1,1⟩,⟨47,215,1840,8560,3671714292,1,1⟩],[⟨11,85,400,3360,3202599384,1,1⟩,⟨86,215,3400,8560,5136445866,1,1⟩],[⟨5,42,165,1640,3401414339,1,1⟩,⟨43,215,1680,8560,6606451196,1,1⟩],[⟨2,134,231,5320,7466456559,4,1⟩,⟨135,215,5360,8560,8088881992,1,1⟩]] ++ aSz 215 84 4 0x8fb591205e0423eb3dae0c6e08da471373b7c2367002ccc7b08d93a5418c542362d7bde03808f7fc0808d0423dded4afe8b08f6fbf14369023d9f793525008d6012eaef3c23561740263e08d50bca167ac23524c780a9e08d41bccf5b58234e976046ed08d33140730f0234af81cc02108d24c2d58bd823476ecfdaf608d16c9c0cc3022c3fb9a598708b0929487af022c09e9b338108afbe1e49e7022bd57ef680008aeef404f3d422ba27b1c81508ae26010088c22b70dfab8b708ad626622ee022b40adfeaac08aca474c471822b11e7406c708abec312564c22ae48c64c8a08ab399e9e24c22ab89e220da088a8cbf808e82228e1ce8a43088999521308022252755dbe60888fbbf469402222bc3d47c3088863c54ee1c222067835c410887d16165f54221e29195aa90887448ee18ec221c00e867000886bd46ea6142219eed04ec008863b8027e242217f2a61f350885bf2e5f50822160c32860f0885484204a7022143b2ff73f0884d6a7bc59422127f48943f08846a47cd1e0220fb64191060883bd516290c220e39281deb08836075d5948220ccf3f95a608830852dedf0220b77e3c9d40822b4bbd2788208a3252b0eb0822657c215c42088fda9053408221a568315c2087d8defe1a0821d3042be8c2086c2c5551b08216f1fd45042085434070630821333bfd2b42084595a2b010820fa1217b2022037980c1c50880c3318ef402202a1d8003d
def far:List (List aj0):=aSy 118 (aSz 118 13 35 0x20900cb24f660823e552c3d18208f1f960f7f0823aae503318208e39458d670823722ab7b40208d59c412eb08233b243f58c208c811130b7082305d0fecd8208baf2863c80822d22f49a74208ae400b1b3) 35 0
theorem valid:aWE aZs 215 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX8
def aZv:aEl:=⟨1500,20,11,8,[]⟩
namespace aX9
def aSG:List (List aj0):=[[⟨1,100,3960,3960,1980432942,1,1⟩,⟨101,215,4000,8560,2924827983,1,1⟩],[⟨2,146,5800,5800,3353728615,1,1⟩,⟨147,215,5840,8560,4095131589,1,1⟩],[⟨2,209,8320,8320,5199130641,5,1⟩,⟨210,215,8360,8560,5274351115,1,1⟩]] ++ aSz 215 85 3 0x2469ccc3accc08f9ea39c475023e58a4b68e208f8dc3d9dda023e15cedf6f608f7d38de543c245c7820919c09169e0a3328c24587d896f5e0915a211fb0b423d49869a84e08f4ab7cfee2c23d0c8ec2fe308f3ba55e049823cd0f3b1c8d08f2cea70811823c96b7f9afb08f1e87aa2d142345dde1df1a08d107da9ccb423426689123e08d02cd09d174233f059b3e1708cf5765ffe58233bbb3d33ac08ce87a3cfb04233887926db408cdbd92bd26023356abced5708acf93b158d822b264dd103408ac3aa4b751022af76115e5a08ab81d70452c22ac9e764e7a08aaced8d193022a9de25fe5d08aa21b0539b422a73537dd0d08a97a6306f9c22a39db2ee1e08a89948fc4c022a1325afec108a801566c798229ede215d0908a76f2cc0f18229ca10f54230886e2cda7c7c221a7b28d07e08865c39596d822186c6b64000885db6e53560221674cd14670885606903ccc2214943ae8830884eb2363ef42212ca97274808847b947c48c221117b739b3088411afd0240220f7b611f380883723b67c04220d12262d390883182bad078220bb47a26900882c35e718e8220a6b9cfb11088273b44a020220937017cfe08822905b18dc208815f7399b0821e32190920208707a44b0c0821a1cba224c20860afec44d082164baca4582084b8571cc7082113e7d39302083ea6414480820e21b529a82083297e447a0820b3556b534208273ad5d740820870e840542201c6aab3c7
def far:List (List aj0):=aSy 115 (aSz 115 19 28 0x208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0822268af292c2088432d26e30821fb7b3903020879a690ea10821d227d2a542086f88ccc89) 28 0
theorem valid:aWE aZv 215 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aX9
def aZu:aWg:=⟨aZv,215,90,aX9.valid,by decide+kernel⟩
def aZt:aWf:=⟨aZs,215,90,aX8.valid,aZu,21365048168661900,by decide+kernel⟩
def aZw:aEl:=⟨2324,16,8,6,[14,9,3]⟩
namespace aYa
def aSG:List (List aj0):=[[⟨15,45,560,1760,1644939313,1,1⟩,⟨46,214,1800,8520,3634381737,1,1⟩],[⟨10,83,360,3280,3138871421,1,1⟩,⟨84,214,3320,8520,5084319780,1,1⟩],[⟨4,41,165,1600,3333177936,1,1⟩,⟨42,214,1640,8520,6539595617,1,1⟩],[⟨2,153,231,6080,7920470475,4,1⟩,⟨154,214,6120,8520,8007329639,1,1⟩]] ++ aSz 214 84 4 0x8fb2f2884804236a990972a908da1ea88d28823666171cc9308d9135f67d8823623ecb01d308f7d7293b59423dd5c98214c08f6d87494d7423596c588cdf08d5df0bf13002355915cdef908d4eaf92af982351cbcbe79108d3fc45ce3bc234e1bcb311308d312fb12928234a817ee72b08d22f21d46542346fd09b99208b150c28d0c822c38e8cba4108b077e549bb022c03627364c08afa491a0f3022bcf3f6887d08aed6cea64e022b9c815e4ab08ae0ea2dc4c822b6b29e1a8f08ad4c1423dac22b3b3a54eb008ac8f27a928022b0cb3ea7be08abd7e1cd5bc22adf979ee5e08ab26460ca5422ab3e631d3f088a7a56e009022289a01deba0889887bf69242224e5b8d3650888ebc548f2822227e0424e2088854a1320bc22202c958fce0887c30d219bc221df15f369f08873704a85ac221bcc4b34530886b0812f9c02219bd3a64d008862f79a57ec2217c402fc960885b3e21c4382215e06eea5b08853dab5b6dc22141239fd5b0884ccc2618982212590fcc4c0884610fd5bc4220f9586b4a70883b57122b54220e1addca76088359302cfe4220cb359e0a0088301a509f38208b5e5883c20822aea37d868208a1b196c4308225ff7691582088e8bb129b08221563f21082087c6375ba40821cea2b4a3c2086b2608eec08216ba1d686820853650495b08213041d5fa820844e78f3070820f79ba0814220370ae4e3e0880c13ed4dd822029b14d6ad
def far:List (List aj0):=aSy 117 (aSz 117 13 35 0x208fe0f152a20823daaf7c534208ef638243e0823a0d82de9c208e123841b8082368afc80a0208d34f5759d08233236c9ba8208c5e6fd8300822fd6cba760208b8ea375670822ca50128a4208ac587e9bf) 35 0
theorem valid:aWE aZw 214 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYa
def aZz:aEl:=⟨1500,18,11,7,[]⟩
namespace aYb
def aSG:List (List aj0):=[[⟨1,87,3440,3440,1846015755,1,1⟩,⟨88,214,3480,8520,2917983416,1,1⟩],[⟨2,138,5480,5480,3259824711,1,1⟩,⟨139,214,5520,8520,4085515148,1,1⟩],[⟨2,201,8000,8000,5097200180,5,1⟩,⟨202,214,8040,8520,5261885153,1,1⟩]] ++ aSz 214 85 3 0x24694cc981200919caf42e95c246510101dcb0918be635cf9423e0e84e791d08f7b7163772c24dc09d3e50f091683218e77c2458148850b209158877e79d4245434918ae009149328dc0a024506a1a9aa308f3a33f121a423ccb54da8e608f2b8c4f71b823c91653f3b908f1d3c4bbd8423c58d55bf4808f0f448507f023421a7a440608d01a595fca8233ebde7999908cf460149430233b77c29dd008ce77491a6e42338482ed6fb08cdae3986bac23352f4e50a108cceadadddf423322d41718508ac2d350067822af4226c99c08ab754f5207422ac6e1ad63e08aac330a941422a9b137ba9f08aa16df3bd3022a70b94ea0508a970608734c22a37815fbf708a89041b509822a10fb56f9708a7f908da5e4229ebe52144908a767909cea8229c83f535a808a6dbdaaad1c221a60a2c053088655e73c9602218545846b50885d5b4cfe9c22165f0bd03c08855b3fd3c58221480aa67d20884e68242c082212b9165c9b08847773282b022110825264008840e060c144220f6d9cdc9d08836f291bf7c220d06a73fec0883157c8d034220baa7846ce0882c10ab0d24220a62f91cfc088271b43133c22092f9cfb7308822751a851820880fb404160821e1b22acf02087026522aa0821a099b16f8208606a78ac6082163bf741642084b50ae3b20821132ae36c82083e7c306a90820e1865ebf02083277299120820b2e35c27c208272244993082086bb164082201c595121d
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aZz 214 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYb
def aZy:aWg:=⟨aZz,214,90,aYb.valid,by decide+kernel⟩
def aZx:aWf:=⟨aZw,214,90,aYa.valid,aZy,17944437950472000,by decide+kernel⟩
def aY3:ℕ→ℕ→aWf
 | 11,3=>aY5
 | 12,3=>aY9
 | 13,3=>aZd
 | 14,3=>aZh
 | 5,4=>aZl
 | 6,4=>aZp
 | 7,4=>aZt
 | 8,4=>aZx
 | _,_=>aXE
theorem aYw:aWe 8 4:=by
 refine⟨aY2,222,94,20523827732282100,aY3,
  ⟨by decide,by decide,Biv.a0e⟩,aXV.valid,?_⟩
 decide+kernel
end aaa.aaq
namespace aaa.Biv
def a0h:List aVO:=[⟨1395088,14772,6311,11410,59,179,2,1,7850210,2422669379260347⟩,⟨1467413,14340,7067,11058,54,182,2,1,10056766,3121919425113082⟩,⟨1560867,14340,7274,11080,54,183,2,1,10768368,3371062295742259⟩,⟨1673157,14340,7274,11081,51,185,2,1,10714436,3432471985244663⟩,⟨1786791,14522,6889,11277,54,185,2,1,9439044,3068298651814567⟩,⟨1910872,14772,6975,11486,53,186,2,1,9964149,3282375730180842⟩,⟨2024401,14522,6889,11316,51,176,1,1,18880467,5091589861958315⟩,⟨2150602,14522,6889,11348,51,177,1,1,18502278,5078362532732621⟩,⟨2290375,14522,6889,11384,51,178,1,1,17652695,4966695828102261⟩,⟨2317588,14340,6928,11289,51,175,1,1,10001088,3288891804941382⟩]
theorem a0g:adI.aVN 9 4 9440000000000000 221 93:=
 aWd.sound (xs:=a0h) Kq
end aaa.Biv
namespace aaa.aaq
open aeP Raw aae
def aZA:aEl:=⟨2433,9,4,7,[33,31,28,25,21,17,11,4]⟩
namespace aYc
def aSG:List (List aj0):=[
 [⟨34,44,1320,1720,1663907717,1,1⟩,⟨45,221,1760,8800,3758431223,1,1⟩],
 [⟨32,115,1240,4560,3784834843,1,1⟩,⟨116,221,4600,8800,5257708867,1,1⟩],
 [⟨29,63,1120,2480,3592364521,1,1⟩,⟨64,221,2520,8800,6762414305,1,1⟩],
 [⟨26,55,1000,2160,4102484593,1,1⟩,⟨56,221,2200,8800,8279889308,1,1⟩],
 [⟨22,26,840,1000,3332811662,1,1⟩,⟨27,221,1040,8800,9815314274,1,1⟩],
 [⟨18,60,680,2360,5859944134,1,1⟩,⟨61,221,2400,8800,11373069998,1,1⟩],
 [⟨12,37,440,1440,6079859886,1,1⟩,⟨38,221,1480,8800,12957131280,1,1⟩],
 [⟨5,23,880,880,4623738052,1,1⟩,⟨24,221,920,8800,14571206146,1,1⟩],
 [⟨4,87,561,3440,11760457677,1,1⟩,⟨88,221,3480,8800,16218791200,1,1⟩],
 [⟨4,174,627,6920,18564010605,4,1⟩,⟨175,221,6960,8800,17903195207,1,1⟩],
 [⟨5,221,693,8800,23140989819,4,4⟩],
 [⟨5,221,759,8800,25224604727,4,1⟩],
 [⟨5,221,825,8800,29753495573,4,1⟩],
 [⟨6,221,891,8800,32114890949,4,1⟩],
 [⟨6,221,957,8800,34536911484,4,1⟩],
 [⟨6,221,1023,8800,37022380117,4,1⟩],
 [⟨7,221,1089,8800,39573942503,4,1⟩],
 [⟨7,221,1155,8800,42194071985,4,1⟩],
 [⟨7,221,1221,8800,44885075194,4,1⟩],
 [⟨8,221,1287,8800,47649098187,4,1⟩],
 [⟨8,221,1353,8800,50488133007,4,1⟩],
 [⟨8,221,1419,8800,53404024557,4,1⟩],
 [⟨9,221,1485,8800,56398477672,4,1⟩],
 [⟨9,221,1551,8800,59473064296,4,1⟩],
 [⟨9,221,1617,8800,62629230666,4,1⟩],
 [⟨10,221,1683,8800,65868304433,4,1⟩],
 [⟨10,221,1749,8800,69191501652,4,1⟩],
 [⟨10,221,1815,8800,77778293383,4,1⟩],
 [⟨11,221,1881,8800,81466680303,4,1⟩],
 [⟨11,221,1947,8800,85244501021,4,1⟩],
 [⟨11,221,2013,8800,89112683391,4,1⟩],
 [⟨12,221,2079,8800,93072071530,4,1⟩],
 [⟨12,221,2145,8800,97123431173,4,1⟩],
 [⟨12,221,2211,8800,101267454770,4,1⟩],
 [⟨13,221,2277,8800,105504766300,4,1⟩],
 [⟨13,221,2343,8800,109835925829,4,1⟩],
 [⟨13,221,2409,8800,114262839719,5,1⟩],
 [⟨14,221,2475,8800,118786979248,5,1⟩],
 [⟨14,221,2541,8800,123406488874,5,1⟩],
 [⟨14,221,8800,8800,108669303865,1,1⟩],
 [⟨15,221,8800,8800,112750058283,1,1⟩],
 [⟨15,221,8800,8800,116912462438,1,1⟩],
 [⟨15,221,8800,8800,121156700004,1,1⟩],
 [⟨16,221,8800,8800,125482923835,1,1⟩],
 [⟨16,221,8800,8800,129891258065,1,1⟩],
 [⟨16,221,8800,8800,134381800065,1,1⟩],
 [⟨17,221,8800,8800,138954622255,1,1⟩],
 [⟨17,221,8800,8800,143609773782,1,1⟩],
 [⟨17,221,8800,8800,152910505917,1,1⟩],
 [⟨18,221,8800,8800,157847824055,1,1⟩],
 [⟨18,221,8800,8800,162869044430,1,1⟩],
 [⟨18,221,8800,8800,167974149825,1,1⟩],
 [⟨19,221,8800,8800,173163105513,1,1⟩],
 [⟨19,221,8800,8800,178435860361,1,1⟩],
 [⟨19,221,8800,8800,183792347853,1,1⟩],
 [⟨20,221,8800,8800,189232487039,1,1⟩],
 [⟨20,221,8800,8800,194756183416,1,1⟩],
 [⟨20,221,8800,8800,200363329745,1,1⟩],
 [⟨21,221,8800,8800,206053806801,1,1⟩],
 [⟨21,221,8800,8800,211827484079,1,1⟩],
 [⟨21,221,8800,8800,217684220442,1,1⟩],
 [⟨22,221,8800,8800,223623864722,1,1⟩],
 [⟨22,221,8800,8800,229646256281,1,1⟩],
 [⟨22,221,8800,8800,235751225526,1,1⟩],
 [⟨23,221,8800,8800,241938594392,1,1⟩],
 [⟨23,221,8800,8800,248208176786,1,1⟩],
 [⟨23,221,8800,8800,254559779002,1,1⟩],
 [⟨24,221,8800,8800,260993200105,1,1⟩],
 [⟨24,221,8800,8800,267508232286,1,1⟩],
 [⟨24,221,8800,8800,274104661195,1,1⟩],
 [⟨25,221,8800,8800,280782266248,1,1⟩],
 [⟨25,221,8800,8800,287540820911,1,1⟩],
 [⟨25,221,8800,8800,294380092969,1,1⟩],
 [⟨26,221,8800,8800,301299844769,1,1⟩],
 [⟨26,221,8800,8800,308299833451,1,1⟩],
 [⟨26,221,8800,8800,315379811162,1,1⟩],
 [⟨27,221,8800,8800,322539525252,1,1⟩],
 [⟨27,221,8800,8800,329778718461,1,1⟩],
 [⟨27,221,8800,8800,337097129092,1,1⟩],
 [⟨28,221,8800,8800,344494491163,1,1⟩],
 [⟨28,221,8800,8800,351970534564,1,1⟩],
 [⟨28,221,8800,8800,359524985194,1,1⟩],
 [⟨29,221,8800,8800,370820367679,1,1⟩],
 [⟨29,221,8800,8800,378593453291,1,1⟩],
 [⟨29,221,8800,8800,386444669285,1,1⟩],
 [⟨30,221,8800,8800,394373725995,1,1⟩],
 [⟨30,221,8800,8800,402380330238,1,1⟩],
 [⟨30,221,8800,8800,410464185403,1,1⟩],
 [⟨31,221,8800,8800,418624991540,1,1⟩],
 [⟨31,221,8800,8800,426862445439,1,1⟩],
 [⟨31,221,8800,8800,435176240710,1,1⟩],
 [⟨32,221,8800,8800,443566067848,1,1⟩]]
def far:List (List aj0):=aSy 121 (aSz 121 10 35 0x823c1c07f4d4208e91bb36a10823878db36cc220dac74b11808834f1d2407c220cce35d7be0883186debdc4220bf6f8f5f30882e37e0f744220b26b3c9d4) 35 0
theorem valid:Trimmed aZA 221 93:=
 aaa.aaq.jkB.trim (M:=aSG) (N:=far) Kq
end aYc
def aZC:aEl:=⟨2423,20,7,7,[14,10,5]⟩
namespace aYd
def aSG:List (List aj0):=[[⟨15,57,560,2240,1894049992,1,1⟩,⟨58,210,2280,8360,3655740939,1,1⟩],[⟨11,107,400,4240,2032196204,1,1⟩,⟨108,210,4280,8360,5113860775,1,1⟩],[⟨6,60,200,2360,2090292482,1,1⟩,⟨61,210,2400,8360,6576830843,1,1⟩],[⟨2,109,231,4320,6812769329,1,1⟩,⟨110,210,4360,8360,8051616050,1,1⟩]] ++ aSz 210 85 4 0x236d4302f91d08dac962b257823690d1a453208d9be6dbc6102364eb66432208d8b88b679682360de12568b08d77b28492a4235bf6eaa78a08d68195e481c23581aececbd08d58d2beb4bc235453a4b52b08d49df43484c2350a138bc2a08d3b3f84571c234d03ce6a8108b2cf414b90422c97b89bc5208b1efd81593022c6088d22fc08b115c50b4a822c2aaf9624f08b04110244bc22bf62ed685508af71c0dd1e822bc30861ec508aea7de2abb422b913de353108ade36e6c0cc22b60d0de29f08ad24775929422b31c2a9d4708ac6afdefdb422b04146c6c0088bb7065d128222d7c714acd088b0893e2b68222acdb52e92088a5fa8b9478222835190dc3088970bbf94c022248c28195d0888d6b3a92bc22222ee2b76708884218c61a0221fe74e1dd20887b2e869440221db55b0a4a0887291dc7ce8221b98f2214d0886a4b1ebc40221991f2bcdf0886259b623182217a0318d960885abd408b1c2215c3bd2d9e08853755ffbc02213fc166a510884c7fb4c9a0221248cff6b108245dac48160220f88ccb81e0823b2d9fd70c208e12b54d55082357a8bf2cc208caf1da84408230104109dc208b5d63f2ed0822aebfff600208a1cc9a980082260a90a5682088ec708319082216835e8602087cb577a400821d00a214d82086b85821b908216cb5e975c20853acf368808213166164782084530121890820f8b691d60208374e58f5e0820c239e0a3c22029ea1f166
def far:List (List aj0):=aSy 115 (aSz 115 13 36 0x2090444d5b470823f386bbae8208f59870ad30823b9a4a9c24208e753e873908238162ce5b0208d9779137c08234ac20c244208cc0386e88082315c25acd0208bef7a81810822e262b19b4208b253905ed) 36 0
theorem valid:aWE aZC 210 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYd
def aZF:aEl:=⟨1500,25,10,8,[]⟩
namespace aYe
def aSG:List (List aj0):=[[⟨1,88,3480,3480,1856700290,1,1⟩,⟨89,210,3520,8360,2890443897,1,1⟩],[⟨2,135,5360,5360,3223916836,1,1⟩,⟨136,210,5400,8360,4046826291,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,210,7760,8360,5211738851,1,1⟩]] ++ aSz 210 86 3 0x8fa59d41f20823e74cd8bc1308f94ddc0631023e3271c734508f846f8e80f0235f15cb681a08d7453661b8c23da509d331608f6177e1e22c23d67080de1808f5220ef8cac23d2a52ef9b608f431d7e178823ceeed2ddaf08d346e39225c234b4d96ff2208d2613c8a9c82347c1a4e3ca08d180ed0cff823444b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ae35de3a3c822b74aa0337908ad70d4924f822b441934a4708acb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10221e3f0fd1cb0887491ea99f4221c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94208911fdb79b0822207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far:List (List aj0):=aSy 113 (aSz 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:aWE aZF 210 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYe
def aZE:aWg:=⟨aZF,210,91,aYe.valid,by decide+kernel⟩
def aZD:aWf:=⟨aZC,210,91,aYd.valid,aZE,21365048168661900,by decide+kernel⟩
def aZG:aEl:=⟨2414,21,7,7,[13,9,4]⟩
namespace aYf
def aSG:List (List aj0):=[[⟨14,56,520,2200,1873626070,1,1⟩,⟨57,209,2240,8320,3640211307,1,1⟩],[⟨10,104,360,4120,1999548993,1,1⟩,⟨105,209,4160,8320,5092144550,1,1⟩],[⟨5,46,165,1800,2008558271,1,1⟩,⟨47,209,1840,8320,6548901264,1,1⟩],[⟨2,136,231,5400,7604142760,4,1⟩,⟨137,209,5440,8320,8017412710,1,1⟩]] ++ aSz 209 85 4 0x236cb6e6e9fa08daa717e9824236886d74f5f08d99d94dbb7c23646ad97d4608d8991bb8b2023606318f6a108d75d5a79e40235b8262315408d6651d5401c2357aba8500008d572000a9f82353e981c50308d4840c7c29423503c15695908d39b4c354a422cca388c35a08b2b7c86ae3422c91fffecc108b1d989f312c22c5b19d74b608b100993d24822c258823d2808b02cfe4844c22bf14cd52c608af5ec098bb022bbe69bbeae08ae95e72b76022b8ce0850d308add27867a0022b5cb2b61e408ad147a0de9822b2de1a8b5e08ac5bf1252b4223006e8541c088ba8e1e3f00222d45a3cf97088afb4f9667c222a9a582da5088a533c802dc2228050c384608896574a8fb422246095a3020888cc2fc990c2222064e64ff088838508b62c221fc198dde70887a9d416f60221d92660c63088720b5b2abc221b789ede3208869cee7c0c022197423007208861e7516500221784c782800885a547684882215aaaaa83e088531578f0402213e52e41720884c283e367c209233f5d408082458b4e4d40208f771f0a0b0823aea74931c208e02c6e0ad082353e2a57e0208ca0d5057f0822fda450160208b50a88f290822abc09655c208a11840c6808225e0440f382088e28a719508221433d20bc2087c2bc25d90821ce0ad07802086b0f45c2108216b23a56082085350d4be608213016722a820844e4653210820f7a71b58420837120eb210820c1665dccc22029bc837fb
def far:List (List aj0):=aSy 115 (aSz 115 13 36 0x2090401b4a280823f27d86554208f556fabaa0823b8a23eaec208e7142cc8f082380676c588208d939a0142082349cdf6668208cbc771a8a082314d5d90b4208bebd813b80822e17e101d0208b21b6b89c) 36 0
theorem valid:aWE aZG 209 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYf
def aZJ:aEl:=⟨1500,26,10,7,[]⟩
namespace aYg
def aSG:List (List aj0):=[[⟨1,96,3800,3800,1940063781,1,1⟩,⟨97,209,3840,8320,2883518127,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,209,7120,8320,4037097501,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,209,7960,8320,5199130641,1,1⟩]] ++ aSz 209 86 3 0x8fa3919496ac23e6ccda761d08f92e95847b82362acdddd0808d8291debce4235ea129540408d728be229c423d9e24e7f4908f5fc950912823d6077e3e0708f5087493a9423d24155cab908f41983863ec234e900091ea08d32fcc9fda8234af3a91c5c08d24b5a650a423476c79024708d16c371c6a82343fa98dc3808d0926cca88423409e30313108cfbe052d044233d5765617508ceef09b4cec22ba265d8d7108ae25837f52422b70b3c77f308ad617b4e57422b4062462d308aca2f97e60c22b11735e4de08abea05fb33c22ae3e8fb7c708ab36a83229022ab7c4e7c5a08aa88e701d9c22a8d08c730e08a9e0c8a692822a63b61267808a93e52a2eb022a2bbffeb4308a8631bd724022a0627327740887cf8339fd0221e1f3df12f08874181d1d1c221bf26998b80886b9194dbe82219dbfa0e6b08863649e75a02217dbecea870885b9121e7282215f23840d00885416e6673022141ec935400884cf58c2930221261824583088462c84d8682210ba39395d0883fbb0a90f4220f28b4aaed08835fc975b68220ccd1b5ab50883080c78c70220b785c92760882b563392dc220a37b288c2088267aecdcfc20890a9286f508221ec86fbb02087f04fa6a50821da80153942086e814fda708219a9aefff02085f0df74bd08215ed1dfc902084a47cb8ad08210f7610c602083da8de2d60820de99d62a020831d2a18410820b0a5ca51820826a6aff40082085174bbec2201c01fbff0
def far:List (List aj0):=aSy 112 (aSz 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:aWE aZJ 209 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYg
def aZI:aWg:=⟨aZJ,209,91,aYg.valid,by decide+kernel⟩
def aZH:aWf:=⟨aZG,209,91,aYf.valid,aZI,17944437950472000,by decide+kernel⟩
def aZK:aEl:=⟨2404,22,7,7,[12,8,3]⟩
namespace aYh
def aSG:List (List aj0):=[[⟨13,54,480,2120,1023428091,1,1⟩,⟨55,208,2160,8280,3623927558,1,1⟩],[⟨9,100,320,3960,1956334493,1,1⟩,⟨101,208,4000,8280,5069376461,1,1⟩],[⟨4,46,165,1800,2004406799,1,1⟩,⟨47,208,1840,8280,6519625134,1,1⟩],[⟨2,161,231,6400,8264588812,4,1⟩,⟨162,208,6440,8280,7981571246,1,1⟩]] ++ aSz 208 85 4 0x236c29bb736b08da848988a782367ff8701d908d97c78e786c2363e941743708d879697c1b822dfe7166e0808d73f4bd74a4235b0cd778a408d64864761c823573b638cd608d5569464bdc23537e60d43c08d469e589688234fd5f6470408b382617894422cc42498aba08b2a0116ef3422c8c37ed87b08b1c2fe4a84022c559b8df1b08b0eb30828d022c20518a0b808b018b01e59422bec5bd4add08af4b84aa83822bb9bc4087508ae83b52c91822b88747cc6e08adc148149a022b5886113f308ad04432ca4822b29f259eda088c4cab8564c222fcba81c99088b9a855fe08222d0df7cc04088aedd413838222a66200b9a088a4699f00b42227d427d7f8088959fae7bc02224343b2ebf0888c17a5f4182221dcf5c8c508882e57ba1c0221f9b23429c0887a09031880221d6eb4e1a10887181f1e9ec221b5793e2fe088694fdb3fe0221955a04d8008861722acbe8221768b9e38d08859e904bff4221590f0f39408852b3008a7c2213cda4b4390884bce4e449420921e8081c50824539786ca4208f64eaf0f50823aa53bf134208df2584d0e08234ffd55ae8208c9212f7730822fa2717f10208b437afa160822a8a594800208a05d3fbc808225b45df15c2088d8423202082211cccf9d42087b9c772350821cbf64e7f82086a9408e52082169801ff5420852f0ae4f908212eb84cac020844955c71b0820f68b36bfc20836d2f7d9d0820c088ea4b8220298cbd7af
def far:List (List aj0):=aSy 114 (aSz 114 13 36 0x20901ff8b4970823eab8ef4a0208f37681b360823b161b442c208e5540ada5082379a5929d8208d798809160823438584318208ca4404bde08230f0199454208bd567c4ac0822dc18e35b8208b0cf8999f) 36 0
theorem valid:aWE aZK 208 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYh
def aZN:aEl:=⟨1500,27,10,7,[]⟩
namespace aYi
def aSG:List (List aj0):=[[⟨1,103,4080,4080,2010179096,1,1⟩,⟨104,208,4120,8280,2876575766,1,1⟩],[⟨2,184,7320,7320,3785949092,4,1⟩,⟨185,208,7360,8280,4027345754,1,1⟩],[⟨2,204,8120,8120,5135649227,5,1⟩,⟨205,208,8160,8280,5186493360,1,1⟩]] ++ aSz 208 86 3 0x8fa185e36ec423664cdb54d308d90f4ed187c2362329e96c308d80b42c86f8235e2c86b5b208d70c45c52cc23d973ff5f1e08f5e1abdc8f023d59e7b4d8d08f4eeda1d7c42351dd7c62ab08d4012f1f428234e312e201308d318b5a6074234a99bb226a08d235783b2c02347174d149f08d1578129d4c2343aa0ca0c608d07eda7aca0234052215e3308cfab8def9ac233d0fb1bc4808aedda4fcd7022b9e2e2e95308ae1528c33a422b6cbd8b4c408ad5222078d022b3cab56bd108ac94992901022b0df99af6208abdc9615b8c22ae0aa441f808ab2a203d19422ab4bf1cbef08aa7d3e7f75822a8a39c940b08a9d5f71a88822a611bc29ff08a9344f920bc22a29660ce9b08a85a13f69bc22203fcaf6680887c734efb14221dff6b86d6088739e4d4ba0221bd54bd19f0886b225552742219c16fc87308862ff6aaf002217c3d5056d0885b357567d02215dc719f9208853c43cc54c22140b32c0d60884cab611ac022124ffaf15808845ea5449b82210aaa00a490883f8050c6b0220f1ae8c18508835cb579a80220cc195701f0883055b8b270220b6e5346c80882b30d912c0220a2f06e175082265acb91f020890325f62d08221d125ca142087ea0439d20821d90e9ffec2086e2cd9b0e08219966f46c42085ec802a8008215dd48f4e42084a1299c4608210eb7756882083d7e66c740820de035ca1420831b18b6370820b03268f80208268dd1deb082084c2cc9142201bf066be9
def far:List (List aj0):=aSy 112 (aSz 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:aWE aZN 208 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYi
def aZM:aWg:=⟨aZN,208,91,aYi.valid,by decide+kernel⟩
def aZL:aWf:=⟨aZK,208,91,aYh.valid,aZM,14523827732282100,by decide+kernel⟩
def aZO:aEl:=⟨2395,23,7,7,[11,7,2]⟩
namespace aYj
def aSG:List (List aj0):=[[⟨12,52,440,2040,1002112990,1,1⟩,⟨53,207,2080,8240,3608396222,1,1⟩],[⟨8,95,280,3760,1902808687,1,1⟩,⟨96,207,3800,8240,5047657895,1,1⟩],[⟨3,45,165,1760,1978562294,1,1⟩,⟨46,207,1800,8240,6491692603,1,1⟩],[⟨2,184,231,7320,8826538021,4,1⟩,⟨185,207,7360,8240,7947364374,1,1⟩]] ++ aSz 207 85 4 0x236b9d9b346108da623dc402c236779405a9d08d95b9f29490236368b1707408b859f90b32c22df6c1a396108d7217d5b4a0235a984c7e6108d62beb4fbe02356cc1cc30208d53b6802dbc2353143c056e08d44ffd6270422cf70d15c0408b369b50a7ac22cbe2028a6908b288983f33422c867f3e7cf08b1acafe621c22c502c8414f08b0d6047e26022c1b2a0b79c08b0049e163fc22be779c975808af388442e4822bb51d92b3d08ae71be11ab422b84171870308adb051fb02822b5467e49e408acf445d1a54223261155754088c3d9eaf6bc222f9149846c088b8c60df0dc222cd72a380b088ae08fc2548222a32c2fbb9088a3a2db42d02227a41afaab08894eb395d00222408a8b44f0888b6f67f1642221b46175750888248f7f644221f756e032a0887977bdf5e4221d4bbfe40a08870fb7096b0221b37409ec208868d3a43b60221937d08d7b08860ffc5f94022174d60132808859803a8eb4221577de616108852531942c02213b6bc7a040824b76d762e8209209a6493008244ea01d7d0208f533d2d020823a62104dd0208de269c6a108234c37351b4208c83ca37710822f6c74fb90208b36bf76380822a5a6232542089fa8e3c7b082258a10cf7c2088ce5bfd1608220f7d3a3ac2087b12bfa350821c9f6f4d782086a1dca602082167edd4e7820852948df4608212d69ee2582084449bae410820f57bb9f802083696ac2220820bfb5622d8220295f20b7d
def far:List (List aj0):=aSy 114 (aSz 114 13 36 0x20901bc611f30823e9af98228208f33503eda0823b05f2c534208e51448905082378aa186a0208d75a89f03082342915aa5c208ca07eb0ff08230e1507ce4208bd1c51fcd0822db3435f48208b097623d0) 36 0
theorem valid:aWE aZO 207 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYj
def aZR:aEl:=⟨1500,28,10,7,[]⟩
namespace aYk
def aSG:List (List aj0):=[[⟨1,110,4360,4360,2077935470,1,1⟩,⟨111,207,4400,8240,2869616692,1,1⟩],[⟨2,190,7560,7560,3847687581,4,1⟩,⟨191,207,7600,8240,4017570882,1,1⟩],[⟨2,207,8240,8240,5173826795,4,1⟩]] ++ aSz 207 86 3 0x8d9f7a2e6bf82365ccdb54fa08d8f007ec9c82361b85e9de108d7ed677d608235db7e38b2008d6efcd48f9423d905afd10308f5c6c29841c235535780b7f08d4d53f96054235179a2c0bb08d3e8daac58c234dd25b87a008d3019ea4910234a3fcd10f908d21f960cf282346c2211aa608d142cb3537023435980607e08d06b482a718234006128a6008af9916b22c022bcc7fe16fd08aecc4044a3c22b99f6842b708ae04ce05f0822b68c74e9d108ad42c8bde6c22b38f46650c08ac8638ce72c22b0a7fd5f9408abcf26281e022add6b8a4e708ab1d983c64422ab1b94e51508aa7195ed5e022a876ac6d5a08a9cb257a3c422a5e816d2af08a92a4c67e7422a270c151610888510bfb63c22201d22500f0887bee685580221ddf98910908873247b1e1c221bb82d67ac0886ab3130d342219a6e4c734088629a33c91c2217abbc4bd00885ad9c563182215c6aa101208853718f36802213f79b44380884c6131b7d022123e727b3e08845a81f00b822109b05a03a0883f4591e020220f0d1b8558088359a132d58220cb60e5034088302aa4dc40220b6448b2fb0882b0b7950e8220a2659e24b082263aa4cdc42088fbb801d808221b5befa6c2087e3b762f50821d79cd00742086dd84ce57082198329f0242085e81f7db108215cd6e7ee020849dd5514f08210df890c782083d53ddcd90820dd6ca05702083190659bb0820afbecdbd82082674e6a3f0820846e1ea182201bdec7616
def far:List (List aj0):=aSy 111 (aSz 111 19 28 0x208d4145d004082335dbdf4ec208c6f3d823f0823022c66484208ba3cd4b210822d0247b82c208adf00a15e08229fc692cf8208a20df9531082271143a26c2089696e6b030822440dfe83c2088b8ad273f082218b34cda420880e9709de0821ef024ed5c20876b21f8870821c6f7c31b42086ce3dd655) 28 0
theorem valid:aWE aZR 207 91:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYk
def aZQ:aWg:=⟨aZR,207,91,aYk.valid,by decide+kernel⟩
def aZP:aWf:=⟨aZO,207,91,aYj.valid,aZQ,11103217514092200,by decide+kernel⟩
def aZS:aEl:=⟨2427,14,8,7,[16,11,5]⟩
namespace aYl
def aSG:List (List aj0):=[[⟨17,44,640,1720,1661855102,1,1⟩,⟨45,216,1760,8600,3710897303,1,1⟩],[⟨12,81,440,3200,1767400462,1,1⟩,⟨82,216,3240,8600,5191126721,1,1⟩],[⟨6,53,200,2080,1964963728,1,1⟩,⟨54,216,2120,8600,6676523250,1,1⟩],[⟨2,113,231,4480,6943471798,4,1⟩,⟨114,216,4520,8600,8174256932,1,1⟩]] ++ aSz 216 84 4 0x8fb8a083696023ebfe6dd90308da767f32b802367bad3139e08d9683d81b5023638c6ae79108f821233c5e823de7eeead2408f71fa9f34d823da83bd4bd208f6238d041a023569e10ef1608d52cd629fe82352ce0fe67208d43b8ed0170234f13df353208d34fc00b4ac234b6fa2783908d269729340c2347e17bc7be08d188aeba3e42344698b944d08b0ad7c63bd822c107f07e4e08afd7e2f98b022bdbcc7272308af07e95f27822ba8829fad808ae3d95e32a022b76a30f12808ad78ee2e49422b462f1446508acb9f72fab822b1727d1c9908ac00b50607c22ae98e32ce908ab4d2ae513022abd62e410008aa9f5af69d822292a64b7dd0889aa575e1fc222569add40908890be789cb42222fb2d98c008887316b95082220a32457490887dfe1efd60221e61826b110887524446f04221c362ffc330886ca36a570c221a2119654f088647c0384402218225f9e120885cacb864a822163963ea730885533ded470221465df16390884e103a4a742212a77983b40884740480d80220fd87dacc30883c598481b4220e5923413b0823682c776a0208cecf91c2e08230f78d8508208b935934da0822bb5049f10208a4b7fb91608226b7dcf04420891487beca08221fc3bc8302087ed6812d90821d7daf57b02086d4f05599082172b51bd58208550929d840821364f379382084649f837b0820fca0f987c208382b04e380880c539f06d42202a8e9982b
def far:List (List aj0):=aSy 118 (aSz 118 13 35 0x20901f51a4340823e9f0ef5a0208f31e634ab0823af6e6e748208e4b3ec6280823769d667d4208d6b5e39e608233f7e1b154208c9243b66c08230a0fd647c208bbfea4e110822d650d110c208af4489cb0) 35 0
theorem valid:aWE aZS 216 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYl
def aZV:aEl:=⟨1500,19,11,8,[]⟩
namespace aYm
def aSG:List (List aj0):=[[⟨1,93,3680,3680,1909228141,1,1⟩,⟨94,216,3720,8600,2931656652,1,1⟩],[⟨2,142,5640,5640,3307104693,1,1⟩,⟨143,216,5680,8600,4104726034,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,216,8160,8600,5286789233,1,1⟩]] ++ aSz 216 85 3 0x246a4cbd0f45091a097f2d25824660486126d08f8fa17bad3023e1d18cf5e508f7f005773b8245ce66cdaa10916b8f2c24f02458e68a44260915bbabfecf02454fc4191460914c3d116eb823d127bda22008f3d16ca78b823cd69287ae108f2e4891513423c9c0ab370f08f1fd3087f2023c62e6dfa8808f11b6ce88b02342b297dfb408d03f47da5f4233f4d4ee27908cf68cab6520233bfeb7c74308ce97fe83dbc2338c6f5fd5a08cdccebf0f682335a62b7bae08cd079b4881c23329c7896e208ac481466d0422afa9fbcf4008ab8e5eabfb822acced194fa08aada80eb8a822aa0b14008d08aa2c8158db022a75eda7cee08a984656f9a022a3c34f87d308a8a2502b1a422a15500226008a809a3e12dc229efdf025cc08a776c8c24d4229cbe28dcfa0886e9c07c870221a95ae345a0886628b4847c2218847dbd840885e127a2d3022168a8d7cc108856591f9d742214a7ca75150884efc4450d82212dc16e5a108847fb58a5582211274829230884155948544220f892427310883754d6e1bc220d1da3fb0108831ada82d54220bbe7ad4b60882c5b1e3dec220a743f9830088275b410fc022093e64b1ed08822ab9669cc20881c391baa0821e490a127420870ce21f1a0821a2fd3e51420860f54afd2082165b5ce8102084bba23860082114a47e8482083ed0417f50820e2b00744420832b8902920820b3c74399820827535a9ad08208761c56002201c7bfbbaa
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aZV 216 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYm
def aZU:aWg:=⟨aZV,216,90,aYm.valid,by decide+kernel⟩
def aZT:aWf:=⟨aZS,216,90,aYl.valid,aZU,24785658386851800,by decide+kernel⟩
def aZW:aEl:=⟨2388,15,8,7,[15,10,4]⟩
namespace aYn
def aSG:List (List aj0):=[[⟨16,44,600,1720,919100894,1,1⟩,⟨45,215,1760,8560,3672414874,1,1⟩],[⟨11,80,400,3160,1742220062,1,1⟩,⟨81,215,3200,8560,5137396498,1,1⟩],[⟨5,40,165,1560,1861464078,1,1⟩,⟨41,215,1600,8560,6607613423,1,1⟩],[⟨2,133,231,5280,7478690836,4,1⟩,⟨134,215,5320,8560,8090204258,1,1⟩]] ++ aSz 215 84 4 0x8fb5fe3101d4236b58db603008da4dd9030dc23671b2baf4d08d9410de90e42362f28d355d08f7fc0808d0423dded4afe8b08f6fbf14369023d9f793525008d6012eaef3c23561740263e08d50bca167ac23524c780a9e08d41bccf5b58234e976046ed08d33140730f0234af81cc02108d24c2d58bd823476ecfdaf608d16c9c0cc3022c3fb9a598708b0929487af022c09e9b338108afbe1e49e7022bd57ef680008aeef404f3d422ba27b1c81508ae26010088c22b70dfab8b708ad626622ee022b40adfeaac08aca474c471822b11e7406c708abec312564c22ae48c64c8a08ab399e9e24c22ab89e220da088a8cbf808e82228e1ce8a43088999521308022252755dbe60888fbbf469402222bc3d47c3088863c54ee1c222067835c410887d16165f54221e29195aa90887448ee18ec221c00e867000886bd46ea6142219eed04ec008863b8027e242217f2a61f350885bf3a56a4822160c91331d08854864adc1022143be3b2710884d6de36b6422128045bbcb08846a8f28af4220fb6ea3ddc0883bd832d0a8220e3a0ad6d5082360b4aad48208cd0508ff30823089bc8674208b791721050822b50bd5ec4208a339c7d0a082265d046f502088fefd786408221aabde0442087da328a2e0821d357e4c582086c40cd98c08216f1fd45042085434070630821333e511f82084596aa89a0820fa17793942083799956230820c33804c842202a1f181ea
def far:List (List aj0):=aSy 118 (aSz 118 13 35 0x20900d4055370823e57b08558208f2049587a0823ab162d0a8208e3a1ab78b08237263eb39c208d5ab7a30e08233b649aa64208c821f93030823061799e94208bb04dec880822d27b36c48208ae5399e91) 35 0
theorem valid:aWE aZW 215 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYn
def aZZ:aEl:=⟨1500,20,11,8,[]⟩
namespace aYo
def aSG:List (List aj0):=[[⟨1,100,3960,3960,1980432942,1,1⟩,⟨101,215,4000,8560,2924827983,1,1⟩],[⟨2,146,5800,5800,3353728615,1,1⟩,⟨147,215,5840,8560,4095131589,1,1⟩],[⟨2,209,8320,8320,5199130641,5,1⟩,⟨210,215,8360,8560,5274351115,1,1⟩]] ++ aSz 215 85 3 0x2469ccc3accc08f9ea39c475023e58a4b68e208f8dc3d9dda023e15cedf6f608f7d38de543c245c7820919c09169e0a3328c24587d896f5e0915a211fb0b423d49869a84e08f4ab7cfee2c23d0c8ec2fe308f3ba55e049823cd0f3b1c8d08f2cea70811823c96b7f9afb08f1e87aa2d142345dde1df1a08d107da9ccb423426689123e08d02cd09d174233f059b3e1708cf5765ffe58233bbb3d33ac08ce87a3cfb04233887926db408cdbd92bd26023356abced5708acf93b158d822b264dd103408ac3aa4b751022af76115e5a08ab81d70452c22ac9e764e7a08aaced8d193022a9de25fe5d08aa21b0539b422a73537dd0d08a97a6306f9c22a39db2ee1e08a89948fc4c022a1325afec108a801566c798229ede215d0908a76f2cc0f18229ca10f54230886e2cda7c7c221a7b28d07e08865c39596d822186c6b64000885db6e53560221674cd14670885606903ccc2214943ae8830884eb2363ef42212ca97274808847b947c48c221117b739b3088411afd0240220f7b611f380883723b67c04220d12262d390883182bad078220bb47a26900882c35e718e8220a6b9cfb11088273b44a020220937017cfe08822905b18dc208815f7399b0821e32190920208707a44b0c0821a1cba224c20860afec44d082164baca4582084b8571cc7082113e7d39302083ea6414480820e21b529a82083297e447a0820b3556b534208273ad5d740820870e840542201c6aab3c7
def far:List (List aj0):=aSy 115 (aSz 115 19 28 0x208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0822268af292c2088432d26e30821fb7b3903020879a690ea10821d227d2a542086f88ccc89) 28 0
theorem valid:aWE aZZ 215 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYo
def aZY:aWg:=⟨aZZ,215,90,aYo.valid,by decide+kernel⟩
def aZX:aWf:=⟨aZW,215,90,aYn.valid,aZY,21365048168661900,by decide+kernel⟩
def aZ0:aEl:=⟨2350,16,8,7,[14,9,3]⟩
namespace aYp
def aSG:List (List aj0):=[[⟨15,43,560,1680,901139078,1,1⟩,⟨44,214,1720,8520,3634580518,1,1⟩],[⟨10,78,360,3080,1706389367,1,1⟩,⟨79,214,3120,8520,5084570501,1,1⟩],[⟨4,39,165,1520,1823138538,1,1⟩,⟨40,214,1560,8520,6539861880,1,1⟩],[⟨2,152,231,6040,7937788193,4,1⟩,⟨153,214,6080,8520,8007561992,1,1⟩]] ++ aSz 214 84 4 0x8fb35fc5b56c236ab441fd0108da2570eb5c023667c7bf06508d91a1c09f10236259a5a52708f7d7293b59423dd5c98214c08f6d87494d7423d96c588cdf08d5df0bf13002355915cdef908d4eaf92af982351cbcbe79108d3fc45ce3bc234e1bcb311308d312fb12928234a817ee72b08d22f21d46542346fd09b99208d150c28d0c822c38e8cba4108b077e549bb022c03627364c08afa491a0f3022bcf3f6887d08aed6cea64e022b9c815e4ab08ae0ea2dc4c822b6b29e1a8f08ad4c1423dac22b3b3a54eb008ac8f27a928022b0cb3ea7be08abd7e1cd5bc22adf979ee5e08ab26460ca5422ab3e631d3f088a7a56e009022289a01deba0889887bf69242224e5b8d3650888ebc548f2822227e0424e2088854a1320bc22202c958fce0887c30d219bc221df15f369f08873704a85ac221bcc4b34530886b0812f9c02219bd3a64d008862f79a57ec2217c402fc960885b3e21c4382215e06eea5b08853db0ece942214127b530f0884ccdcc64fc2212599ec35e0884613c347bc220f95d09d5f0883b58bc2338220e1b66070308235958f5044208cb41505d1082301d91c574208b5f3b10030822aedff8fd4208a1c17dcf9082260396f5f02088e9ca005c082215a8aff702087c74b9e280821cee76bf842086b36f68ff08216ba1d686820853650495b08213041d5fa820844e78f3070820f79ba0814220370ae4e3e0880c13ed4dd822029b174a9c
def far:List (List aj0):=aSy 117 (aSz 117 13 35 0x208fe12e3a890823dac3adb34208ef69bf9370823a0f5b2bdc208e12bfbf42082368d5cc358208d359d3f6b08233264733b4208c5f347aa70822fda1298e0208b8f81666e0822ca8a61fe4208ac67b89f4) 35 0
theorem valid:aWE aZ0 214 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYp
def aZ3:aEl:=⟨1500,18,11,7,[]⟩
namespace aYq
def aSG:List (List aj0):=[[⟨1,87,3440,3440,1846015755,1,1⟩,⟨88,214,3480,8520,2917983416,1,1⟩],[⟨2,138,5480,5480,3259824711,1,1⟩,⟨139,214,5520,8520,4085515148,1,1⟩],[⟨2,201,8000,8000,5097200180,5,1⟩,⟨202,214,8040,8520,5261885153,1,1⟩]] ++ aSz 214 85 3 0x24694cc981200919caf42e95c246510101dcb0918be635cf9423e0e84e791d08f7b7163772c24dc09d3e50f091683218e77c2458148850b209158877e79d4245434918ae009149328dc0a024506a1a9aa308f3a33f121a423ccb54da8e608f2b8c4f71b823c91653f3b908f1d3c4bbd8423c58d55bf4808f0f448507f023421a7a440608d01a595fca8233ebde7999908cf460149430233b77c29dd008ce77491a6e42338482ed6fb08cdae3986bac23352f4e50a108cceadadddf423322d41718508ac2d350067822af4226c99c08ab754f5207422ac6e1ad63e08aac330a941422a9b137ba9f08aa16df3bd3022a70b94ea0508a970608734c22a37815fbf708a89041b509822a10fb56f9708a7f908da5e4229ebe52144908a767909cea8229c83f535a808a6dbdaaad1c221a60a2c053088655e73c9602218545846b50885d5b4cfe9c22165f0bd03c08855b3fd3c58221480aa67d20884e68242c082212b9165c9b08847773282b022110825264008840e060c144220f6d9cdc9d08836f291bf7c220d06a73fec0883157c8d034220baa7846ce0882c10ab0d24220a62f91cfc088271b43133c22092f9cfb7308822751a851820880fb404160821e1b22acf02087026522aa0821a099b16f8208606a78ac6082163bf741642084b50ae3b20821132ae36c82083e7c306a90820e1865ebf02083277299120820b2e35c27c208272244993082086bb164082201c595121d
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aZ3 214 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYq
def aZ2:aWg:=⟨aZ3,214,90,aYq.valid,by decide+kernel⟩
def aZ1:aWf:=⟨aZ0,214,90,aYp.valid,aZ2,17944437950472000,by decide+kernel⟩
def aZ4:aEl:=⟨2311,17,8,7,[13,8,2]⟩
namespace aYr
def aSG:List (List aj0):=[[⟨14,42,520,1640,882973508,1,1⟩,⟨43,213,1680,8480,3596150877,1,1⟩],[⟨9,75,320,2960,1659026253,1,1⟩,⟨76,213,3000,8480,5030941138,1,1⟩],[⟨3,38,165,1480,1784385402,1,1⟩,⟨39,213,1520,8480,6471137615,1,1⟩],[⟨2,170,231,6760,8331381390,4,1⟩,⟨171,213,6800,8480,7923829702,1,1⟩]] ++ aSz 213 84 4 0x8db0bcdbbccc236a0e8a00b708d9fcc171f5c2365dcafbd7408d8f2e352ab42361bfa3c87c08f7b2059edb823dccad3175208f6b4b39f3a82358e00dbd2b08d5bca575b7823550a6bb60208d4c9e50ccb823514a1412dd08d3dc7c012c4234d9f2ca2a308d2f4739c0b0234a09d9d95408d211d4cc6e023468a3eb37008b134a81f7b422c3207c94bc08b05cf5b78a422bfccb321d408af8ac541c7c22bc8f00138308aebe1dea30c22b9677f02f508adf7064d9b022b656492d7508ad35846978c22b35b752e6d08ac799d88f5422b07716add908abc3562ef7422ada93e015c08ab12b1fc82c22aaf1f7bdab088a67b392e282228514c35aa0889776f5a3b02224a34374740888db95a323822223ef624690888454852224221ff0d6975b0887b4850e4e0221db8d7d7c108872947a5244221b96e4ff350886a389c299022198ae00066088623429da90221794a0404a0885a866980082215b3f0f8b3088532e6cf4e02213e88f5f160884c2b09f08422123249b6e4088457be8bc48220f7434763f0883ad6f5a6c4220dfc307a87082351d9e6f90208c974f9cc60822faf4e303c208b44dc9d2c0822a894831b0208a0419034c08225a851f4642088d4252c440822108a5834c2087b3fcf0640821ca5e480b42086a274915a0821680fd402c20852915230308212d363efb82084435766fe0820f51679614208367a6d6130880bf40515d0220294288708
def far:List (List aj0):=aSy 117 (aSz 117 13 35 0x208fcf1593000823d646afe7c208ee4dde31d08239c9525378208e017a8b87082364940b098208d24d5a0e008232e42b58d4208c4eef781a0822f9a0bbbb4208b7fc45c440822c6aca5e5c208ab74c2ac1) 35 0
theorem valid:aWE aZ4 213 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYr
def aZ7:aEl:=⟨1500,19,11,7,[]⟩
namespace aYs
def aSG:List (List aj0):=[[⟨1,94,3720,3720,1919561603,1,1⟩,⟨95,213,3760,8480,2911122838,1,1⟩],[⟨2,142,5640,5640,3307104693,1,1⟩,⟨143,213,5680,8480,4075876556,1,1⟩],[⟨2,205,8160,8160,5148404948,4,1⟩,⟨206,213,8200,8480,5249391147,1,1⟩]] ++ aSz 213 85 3 0x2468ccce89620919abae6ae3023e495d42eda08f8a088f7ae023e073ae7a8e08f79a9e6d644245b9b86d39409166838d3ee82457ab86e71a09156eddc44c82453d0b9384108f47ad4ae3a823d00b48e1e408f38c283ce5023cc5b601fa208f2a2e2e223023c8c128412208f1bf0ed300823c53cc99b0308d0e0b603a502341ce6b750a08d007e222794233e7633f4ff08cf349c92694233b344805a908ce66ee64128233808cb391808cd9ee04dabc2334f3dfa55c08ccdc7aa167822b1f5a5ba8508ac1fc541fb822af0e3c109008ab68c794f6822ac3dbf2ba208aab7887266822a98449348008aa0c0e1146022a6e1f1a2cc08a9665df001022a35278b04408a8873a5505822a0ed0f738e08a7f0bb2a800229e9e8249fb08a75ff455ccc229c66da7fbd0886d4e7852a4221a461c01d108864f94f137822183c44635b0885cffb17f4422164949adbe088556166919422146d18f0460884e1e0e0cb02212a79482a8088473518d3942210f891eba708840a5bfb56c220f5fd75c1508836c168a06c220cfb27301e088312cd22064220ba075325b0882beb6a0e2c220a5a53facc08826fb3c5c7c220928372a260882259d4a1fc2088096f78020821e0426f1a42086fd24a2f508219f676b7602086024f0068082162c3cb4542084b1bd8ac60821126dad81c2083e520ecfd0820e0f12b34020832565fe8a0820b27115ae02082709a6c92082086677bbf02201c47ed590
def far:List (List aj0):=aSy 116 (aSz 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:aWE aZ7 213 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYs
def aZ6:aWg:=⟨aZ7,213,90,aYs.valid,by decide+kernel⟩
def aZ5:aWf:=⟨aZ4,213,90,aYr.valid,aZ6,14523827732282100,by decide+kernel⟩
def aZ8:aEl:=⟨2273,18,8,7,[12,7]⟩
namespace aYt
def aSG:List (List aj0):=[[⟨13,41,480,1600,864986074,1,1⟩,⟨42,212,1640,8440,3557793306,1,1⟩],[⟨8,71,280,2800,1600444419,1,1⟩,⟨72,212,2840,8440,4977386136,1,1⟩],[⟨2,36,165,1400,1721930784,1,1⟩,⟨37,212,1440,8440,6402454797,1,1⟩],[⟨2,188,231,7480,8696109865,4,1⟩,⟨189,212,7520,8440,7840057943,1,1⟩]] ++ aSz 212 84 4 0x8dae1dd9a27c236969cb4cab08d9d4501da0423653ddb660c08d8cbe862e4823612698475308f78cdda238c23dc38fcb18508d690ee5b590235853b1d52808d59a3abbde023548369b06108d4a8ccbe2e42350c84b957008d3bcae0fb5c234d227d97d408d2d5e80b43c23499224740608d1f483b285823461763736808b11889a675822c2b25c4bae08b042021e98422bf632ef91908af70f4decd022bc29f9929808aea5692b7d022b906d816ce08addf65bbdd822b5f9e430ca08ad1ef0a9f2c22b30334f30808ac640f5ff2822b022de871308abaec68294822ad58f1cfde08aaff19d7c94222aa57bfc8b088a550c293e02228088609090889665ee74b8222460bea8270888cb621d0202221ffd88ddf088835eb87538221fb507dd360887a5f904f00221d804089cb08871b86a06ac221b616ead300886968e48bac22195875529f088617077e3642217652d119c08859ce6f28942215876271a50885281e1a4002213bed588fd0884b8a55f28822120b81d21d08844e635cab0220f52e967fd0883a570b5a88208ddd6ed1ff08234a77018e4208c7af77b200822f42b1e494208b2ae46db10822a261b3c902089ec7900be082254e78db682088bed75bc408220b80bd6c02087a0fd0e370821c5e7c6f3c208691bfedaa0821647b4475020851bd047fe08212a285de442084382d4ba00820f28f57cd420835e9825970880bd402efb422028d36830d
def far:List (List aj0):=aSy 116 (aSz 116 13 35 0x208fa2d469ba0823cb88e7140208ebb1bfc7c0823926f9b4dc208dda0b9c1608235b00ffb28208cffa7d0900823253dc3dcc208c2bf1796a0822f125a2544208b5ee573bd0822beb748ea8208a987c36fb) 35 0
theorem valid:aWE aZ8 212 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYt
def a0b:aEl:=⟨1500,23,11,7,[]⟩
namespace aYu
def aSG:List (List aj0):=[[⟨1,119,4720,4720,2161940683,1,1⟩,⟨120,212,4760,8440,2904246135,1,1⟩],[⟨2,202,8040,8040,3968343656,4,1⟩,⟨203,212,8080,8440,4066215656,1,1⟩],[⟨2,212,8440,8440,5236868897,4,1⟩]] ++ aSz 212 85 3 0x23e84cd2c2a108f98c6878b4023e41b9799b808f882ae6d73823dfff0df97308d77e2686b1023db2d395bbb08f64d50033e023d74285318608f5554390e0823d36ce0afb208f46280754d423cfac77052808f3751160910234c0172807508d28d00c91a023486bfc830e08d1aa58e843c2344ec3d723c08d0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ce5693ac98c22b7c96793f208ad8f8711f0822b4b870eb5808acce1a6015c22b1be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c221e7eb1fc8b08875857eb2b4221c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20208920d005e7082223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far:List (List aj0):=aSy 114 (aSz 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:aWE a0b 212 90:=
 aaa.aaq.jkB.sound (M:=aSG) (N:=far) Kq
end aYu
def a0a:aWg:=⟨a0b,212,90,aYu.valid,by decide+kernel⟩
def aZ9:aWf:=⟨aZ8,212,90,aYt.valid,a0a,11103217514092200,by decide+kernel⟩
def aZB:ℕ→ℕ→aWf
 | 11,3=>aZD
 | 12,3=>aZH
 | 13,3=>aZL
 | 14,3=>aZP
 | 5,4=>aZT
 | 6,4=>aZX
 | 7,4=>aZ1
 | 8,4=>aZ5
 | 9,4=>aZ9
 | _,_=>aXE
theorem aYx:aWe 9 4:=by
 refine⟨aZA,221,93,23944437950472000,aZB,
  ⟨by decide,by decide,Biv.a0g⟩,aYc.valid,?_⟩
 decide+kernel
end aaa.aaq
end
