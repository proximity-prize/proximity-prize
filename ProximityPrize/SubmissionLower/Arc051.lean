import ProximityPrize.SubmissionLower.Slateord9_14
import ProximityPrize.SubmissionLower.SwellTwin
import ProximityPrize.SubmissionLower.Arc181
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxHeartbeats 1982000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{b u v i j a r t:ℕ}{W:Trial}

def shadowTrial(W:Trial)(a v:ℕ):Trial:=⟨W.c,251-a,109-v,W.z,[]⟩

structure Taxed(W:Trial) (a v:ℕ):Prop where
 rate:0<W.c
 project:checkProjection (shadowTrial W a v)=true
 foreign:∀b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109 →
  discard b u<W.price (2*u)∨Plain b u W.r W.t W.z (W.price (2*u))
 charge:∀b u,3≤u→u≤3*b→ b≤limitA W a→u≤limitU W v→ W.limit u<b →
  Afford b u W.r W.t W.z (W.price u)

def taxTest(W:Trial)(a v:ℕ)(M N:List (List Window)):=
 decide (0<W.c) && checkProjection (shadowTrial W a v) && scanHere W a v 3 M && scanI W true 3 N

theorem taxTest.sound{M N:List (List Window)}(h:taxTest W a v M N=true):
  Taxed W a v:=by
 simp only[taxTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hc,hp⟩,hs⟩,hf⟩:=h
 refine⟨hc,hp,?_,?_⟩
 · intro b u hu he hb ht
   exact scan_ok hf hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];change 2*b+W.r≤251 at hb;omega)
 exact fun _ _ hu=>scanHere.sound hs hu hu

theorem Taxed.positive(h:Taxed W a v)(hu:0<u):0<W.price u:=by
 have:=h.rate
 unfold Trial.price
 positivity

end Aster71.Tests
end

section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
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
namespace Taxed
variable{W:Trial}{a₁ v₁:ℕ}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent(h:Taxed W a₁ v₁)(g:Setup f y)(hh:Full f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.price u≤T.card):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=first_factor (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=paired hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.price_mono hu').trans hx
 rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=setup_lift L g
 have hd' (x) (h₀:x∈T):eval (extended L y x) (ρ D)≠0:=by
  rw[extended,eval_base]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
  (accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)

theorem focus(h:Taxed W a₁ v₁)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤251)(hw:u+W.t≤109)
  (ha:b≤a₁)(hv:u≤v₁)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hx:W.price u≤T.card):
  Full f y H b u T∧Accessible (Ideal.span {H}):=by
 have hf:Full f y H b u T:=by
  refine⟨hh,?_,by omega⟩
  by_contra hn
  obtain⟨h₁,h₂⟩:=projection_sound h.project hu
   (show u+(shadowTrial W a₁ v₁).t≤109 by unfold shadowTrial;dsimp;omega)
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
   (show b≤(shadowTrial W a₁ v₁).width by unfold Trial.width shadowTrial;dsimp;omega)
   (Nat.sub_le ..) h₁))
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.descent (L:=L) g.toSetup hf hp hd hb hw hx
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 exact⟨hf,ha⟩

end Taxed
end Aster71.Tests
end
end

noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]

open Tests
variable{A U:ℕ}
theorem Excess.focus_tax(h:Excess f y R D H W)(g:Concrete k f y)(hr:Seed f y R)(hw:Taxed W A U)(ha:0<A)(hv:0<U)
  (hA:R.totalDegree≤limitA W A+D.totalDegree)
  (hU:index R≤limitU W U+index D)
  (hd:Reserve f y R D W):
  Rich f y R H (W.price (index H))∧H.totalDegree≤W.limit (index H):=by
 have hx:=(degree_factor hr.ne h.joint).trans hr.degree
 have ht:=(index_factor hr.ne h.joint).trans hr.order
 have hn:=ne_zero_of_dvd_ne_zero hr.ne hd.divides
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
 rw[index_mul hn h.prime.ne_zero] at ht
 have hb:=hd.prior.degree
 have hu:=hd.prior.index
 rw[base_degree] at hb
 rw[base_index] at hu
 have h₁:=(degree_factor hr.ne h.joint).trans hA
 have h₂:=(index_factor hr.ne h.joint).trans hU
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
 rw[index_mul hn h.prime.ne_zero] at h₂
 obtain⟨hf,ha⟩:=hw.focus g h.incidence hd.prior
  (fun _ hx=>(site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤251;omega) (by change index H+W.t≤109;omega)
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt ha)] at h₁;omega)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt hv)] at h₂;omega)
  (h.toAtom.box hr) (by decide) h.large.le
 have hl:H.totalDegree≤W.limit (index H):=by
  by_contra! hl
  have hp:0<W.price (index H):=hw.positive h.positive
  exact h.large.not_ge (hf.afford g hd.prior
   (fun _ hx=>(site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
   (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
 have he:=sites_subset f y D H
 exact⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
  fun _ hz=>(mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
  h.large.trans_le (card_le_card he)⟩,hl⟩

end Aster71.Raw
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
theorem ahead_extend{b u n z w:ℕ}(h:Ahead b u n z)(hz:z≤w):Ahead b u n w:=by
 unfold Ahead at h ⊢
 rw[mul_assoc (z+1)] at h
 rw[mul_assoc (w+1),show w+1=z+1+(w-z) by omega,add_mul (z+1),add_mul (z+1)]
 have hb:fee b u b u≤720*n:=by
  by_contra! neg
  have:=Nat.mul_le_mul_left (z+1) neg.le
  omega
 have:=Nat.mul_le_mul_left (w-z) hb
 omega

structure LastTax where
 plan:Trial
 degree:ℕ
 width:ℕ
 ready:Taxed plan degree width
 done:limits plan (fun e v=>decide (graphI e v (plan.price v) true))=true

def lastCheck(W:Trial)(A U:ℕ)(L:LastTax)(extra b u:ℕ):=
 let V:=L.plan
 decide (graphI b u (W.price u) true ∨
  (V.r≤W.r+b∧V.t≤W.t+u∧W.z≤V.z∧Ahead b u (W.price u) V.z ∧
   0<L.degree∧0<L.width∧A≤L.degree+b∧U≤L.width+u ∧
   graphI b u (V.price u+extra) true))

structure Third where
 plan:Trial
 degree:ℕ
 width:ℕ
 ready:Taxed plan degree width
 lastTax:LastTax
 extra:ℕ
 done:limits plan (lastCheck plan degree width lastTax extra)=true

def Third.charge(C:Third)(u:ℕ):=
 max (C.plan.price u) (C.lastTax.plan.price u+C.extra)

def thirdOK(W:Trial)(C:Third)(A U:ℕ)(b u n floor e v:ℕ):=
 let V:=C.plan
 let burden:=n+251+C.charge (U-v)
 let m:=target-burden-1
 decide (graphI e v (W.price v) true ∨
  (priority b u<priority e v∧primary.price v≤W.price v) ∨
  (e=b∧v=u∧n≤W.price v) ∨
  (v≤4∧e≤40∧due v≤W.price v) ∨
  (V.r≤b+e∧V.t≤u+v∧Ahead b u floor V.z∧Ahead e v (W.price v) V.z ∧
   0<C.degree∧0<C.width∧A≤C.degree+e∧U≤C.width+v∧burden<target ∧
   (graphI e v m true∨(v≤4∧e≤40∧due v≤ m) ∨
    (priority b u<priority e v∧primary.price v≤ m) ∨
    (e=b∧v=u∧n≤m) ∨
    ((v=6∧2≤e∧e≤21∨v=5∧15≤e∧e≤19)∧income e v≤m))))

def paidOK(W:Trial)(A U:ℕ)(next:ℕ→ℕ→Third)
  (b u n floor:ℕ)(xs:List (Voucher b u floor)):=
 decide (W.r≤b∧W.t≤u∧Ahead b u floor W.z ∧
   n+251+W.price U<target) &&
  limits W (fun e v=>
   decide (v≤12∧e≤broad.limit v∧(Below e v (251+e) (109+v) (W.price v))) &&
    (listed xs e v (W.price v) || thirdOK W (next e v) A U b u n floor e v))

def Compact(b u floor A U:ℕ):=
 (0<A∧0<U∧Contact.TwinPlan b u floor A U)

structure CompactBill(b u n floor:ℕ):Prop where
 ready:∃(W:Trial) (A U:ℕ) (xs:List (Voucher b u floor)) (next:ℕ→ℕ→Third),
  (Compact b u floor A U∨(0<A∧0<U∧Contact.JointSeed b u floor A U))∧Trimmed W A U ∧
   paidOK W A U next b u n floor xs=true

inductive Climb(b u:ℕ):ℕ→ Prop where
 | base:Climb b u (primary.price u)
 | step {n floor:ℕ}:Climb b u floor→ CompactBill b u n floor→ Climb b u n

def Voucher.mono{b u f₁ f₂:ℕ}(hf:f₁≤f₂)(v:Voucher b u f₁):Voucher b u f₂:=
 ⟨v.degree,v.weight,v.amount,by
  rcases v.proof with h|h
  · left
    refine⟨by have h1:=h.1;unfold Below at h1 ⊢;omega,h.2.1,fun L hh h1 h2 h3=> ?_⟩
    obtain⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,hA,hB,hC,hD⟩:=(h.2.2 L hh h1 h2 h3).exists_data
    exact⟨a,w,l,m,e,δ,i,j,x,y,o,o',by unfold Swell.Allows at hx ⊢;omega,hy,hA,hB,hC,hD⟩
  · right
    refine⟨by have h1:=h.left;unfold Below at h1 ⊢;omega,h.right,fun L h1 h2=> ?_⟩
    obtain⟨a,w,m,e,δ,hm,hg,s1,s2⟩:=h.supply L h1 h2
    refine⟨a,w,m,e,δ,hm,hg,?_,s2⟩
    unfold Contact.PairBudget at s1 ⊢
    rcases s1 with hx|⟨h₁,h₂,h₃,h₄⟩
    · left
      unfold Below at hx ⊢
      exact lt_of_lt_of_le hx (Nat.mul_le_mul_left 720 hf)
    · exact Or.inr ⟨h₁,h₂,h₃,lt_of_lt_of_le h₄ (Nat.mul_le_mul_left 720 hf)⟩⟩

end Aster71.Tests
end
end

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}

variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable{p q:ℕ}


variable{W:Trial}{A U floor:ℕ}

theorem compactSecondAux(src:Source ρ fam R E)(fit:Fits fam 132051)
  (h:Rich fam jets R H floor)(hn:(hits fam jets H).card≤n)
  (hA:0<A)(hU:0<U)
  (hs:∃F:Form k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U)(hw:Trimmed W A U)
  (h₁:W.r≤H.totalDegree)(h₂:W.t≤Raw.index H)
  (h₃:Ahead H.totalDegree (Raw.index H) floor W.z)
  (h₄:n+251+W.price U<target)
  (hb:∀e v,possible W e v→Below e v (251+e) (109+v) (W.price v)):
  ∃G,Excess fam jets R H G W∧Rich fam jets R G (W.price (Raw.index G)) ∧
   G.totalDegree≤W.limit (Raw.index G) ∧
   ∃S,Seed fam jets S∧Excess fam jets S H G W ∧
    S.totalDegree≤A+H.totalDegree∧Raw.index S≤U+Raw.index H∧H∣S:=by
 obtain⟨q⟩:=src.table
 obtain⟨F,hF,hbF,huF⟩:=hs
 have hnF:=right_ne_zero_of_mul hF.ne
 have hx:(H*F).totalDegree≤A+H.totalDegree:=by
  rw[totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
  exact Nat.add_le_add_right hbF _
 have hy:Raw.index (H*F)≤U+Raw.index H:=by
  rw[index_mul h.prime.ne_zero hnF,add_comm]
  exact Nat.add_le_add_right huF _
 have h':Rich fam jets (H*F) H floor:=
  ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
 obtain⟨G,hG⟩:=hF.retry_cap q.toSetup h'.divides hy
  (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 251) _) h₄)
 obtain⟨hg,hk⟩:=hG.focus_trim q hF hw
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
  (h'.reserve q.toSetup h₁ h₂ h₃.sound)
 have hl:=(hb _ _ (hg.possible hF hk))
 have ret:=hG.return_to src.seed h.divides q.toSetup hg hl
 exact⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩

theorem compactSecond(src:Source ρ fam R E)(fit:Fits fam 132051)
  (h:Rich fam jets R H floor)(hn:(hits fam jets H).card≤n)
  (hs:Compact H.totalDegree (Raw.index H) floor A U)(hw:Trimmed W A U)
  (h₁:W.r≤H.totalDegree)(h₂:W.t≤Raw.index H)
  (h₃:Ahead H.totalDegree (Raw.index H) floor W.z)
  (h₄:n+251+W.price U<target)
  (hb:∀e v,possible W e v→Below e v (251+e) (109+v) (W.price v)):
  ∃G,Excess fam jets R H G W∧Rich fam jets R G (W.price (Raw.index G)) ∧
   G.totalDegree≤W.limit (Raw.index G) ∧
   ∃S,Seed fam jets S∧Excess fam jets S H G W ∧
    S.totalDegree≤A+H.totalDegree∧Raw.index S≤U+Raw.index H∧H∣S:=by
 exact compactSecondAux src fit h hn hs.1 hs.2.1 (hs.2.2.seed src h fit) hw h₁ h₂ h₃ h₄ hb

variable{D:Polynomial k}{S:Banner.Axis k}

theorem advanceCompact{floor:ℕ}(src:Source ρ fam R E)(fit:Fits fam 132051)
  (τ:Swell.Trace ρ fam D S)
  (h:Rich fam jets R H floor)(pick:ShortPick fam jets R H)
  (early:∀{G:Form k}{n:ℕ},Rich fam jets R G n→Raw.index G≤4 →
   G.totalDegree≤40→(hits fam jets G).card≤due (Raw.index G))
  (six:∀{G:Form k}{n:ℕ},Rich fam jets R G n →
   (Raw.index G=6∧2≤G.totalDegree∧G.totalDegree≤21 ∨
    Raw.index G=5∧15≤G.totalDegree∧G.totalDegree≤19) →
   (hits fam jets G).card≤ income G.totalDegree (Raw.index G))
  (bill:CompactBill H.totalDegree (Raw.index H) n floor):
  Rich fam jets R H n:=by
 obtain⟨q⟩:=src.table
 obtain⟨W,A,U,xs,next,hs,hw,ok⟩:=bill.ready
 rw[paidOK,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩:=ok
 refine⟨h.toAtom,h.full,lt_of_not_ge fun hn=> ?_⟩
 have hseed:0<A∧0<U∧ ∃F:Form k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
  rcases hs with hs|hs
  · exact⟨hs.1,hs.2.1,hs.2.2.seed src h fit⟩
  exact⟨hs.1,hs.2.1,hs.2.2.seed src h fit τ⟩
 obtain⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩:=compactSecondAux src fit h hn hseed.1 hseed.2.1 hseed.2.2 hw h₁ h₂ h₃ h₄
  (by
   intro e v ht
   have h₆:=limits_sound h₅ ht
   rw[Bool.and_eq_true,decide_eq_true_eq] at h₆
   exact h₆.1.2.2)
 have ht:=limits_sound h₅ (h'.possible src.seed hk)
 rw[Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
 obtain⟨⟨hu,hb,_⟩,hx|ht⟩:=ht
 · exact Swell.voucher_reject τ src h h' hG.coprime hx
 unfold thirdOK at ht
 rcases of_decide_eq_true ht with he|⟨hp,hh⟩|⟨hdg,hi,hh⟩|⟨hl,hdeg,hh⟩|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
 · exact h'.reject q src.seed (graph_sound he)
 · exact h'.large.not_ge ((pick.1 G h'.toAtom ⟨hu,hb⟩ hp).trans hh)
 · exact h'.large.not_ge ((pick.2 G h'.toAtom hdg hi).trans (hn.trans hh))
 · exact h'.large.not_ge ((early h' hl hdeg).trans hh)
 let C:=next G.totalDegree (Raw.index G)
 let V:=C.plan
 have hm:(hits fam jets G).card≤target-(n+251+C.charge (U-Raw.index G))-1:=by
  rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hcase,hc⟩
  · exact h'.graph q src.seed (graph_sound he) (fun _=>rfl)
  · exact(early h' hl (by omega)).trans he
  · exact(pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
  · exact(pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
  · exact(six h' hcase).trans hc
 have hrH:Rich fam jets R₀ H floor:=
  ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
 have hrG:Rich fam jets R₀ G (W.price (Raw.index G)):=
  ⟨hg.toAtom,h'.full,h'.large⟩
 have hp:Reserve fam jets R₀ (H*G) V:=
  hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
 have hu':Raw.index R₀≤U-Raw.index G+Raw.index (H*G):=by
  rw[index_mul h.prime.ne_zero h'.prime.ne_zero];omega
 have hc:(hits fam jets (H*G)).card+251+C.charge (U-Raw.index G)<target:=by
  rw[hits,locus_mul]
  have hb:=(card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
  unfold hits at hb
  change n+251+C.charge (U-Raw.index G)<target at fee
  omega
 obtain⟨Q,hQ⟩:=hr.retry_cap (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
 change 0<C.degree at pa
 change 0<C.width at pv
 change A≤C.degree+G.totalDegree at ca
 change U≤C.width+Raw.index G at cv
 obtain⟨hq,hq'⟩:=hQ.focus_tax q hr C.ready pa pv
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt pa),
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt pv),index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
 have test:=limits_sound C.done (hq.possible hr hq')
 unfold lastCheck at test
 rcases of_decide_eq_true test with hstop|⟨r₁,t₁,hz,hoff,pa',pv',ca',cv',bound⟩
 · exact hq.reject q hr (graph_sound hstop)
 let L:=C.lastTax
 let T:=L.plan
 have hcard:=hq.graph q hr (graph_sound bound) (fun _=>rfl)
 have hprior:Reserve fam jets R₀ (H*G*Q) T:=by
  refine⟨hQ.joint,?_⟩
  rw[map_mul,map_mul]
  have oh:=(ahead_extend hf₁ hz).sound
  have og:=(ahead_extend hf₂ hz).sound
  have hrel:=hQ.coprime
  rw[map_mul] at hrel
  exact(((hrH.prior q.toSetup oh).two (hrG.prior q.toSetup og) hg.coprime).two
   (hq.prior q.toSetup hoff.sound) hrel).narrow le_rfl le_rfl
   (r₁.trans (Nat.add_le_add_right hd₁ _)) (t₁.trans (Nat.add_le_add_right hd₂ _)) le_rfl
 have htR:=index_factor hr.ne hQ.joint
 have hne:=mul_ne_zero h.prime.ne_zero h'.prime.ne_zero
 rw[index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero] at htR
 have hu'':Raw.index R₀≤U-Raw.index G-Raw.index Q+Raw.index (H*G*Q):=by
  rw[index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero]
  omega
 have hch:(hits fam jets (H*G*Q)).card+251+T.price (U-Raw.index G-Raw.index Q)<target:=by
  have hle:(hits fam jets (H*G*Q)).card≤(hits fam jets (H*G)).card+(hits fam jets Q).card:=by
   rw[hits,locus_mul];exact card_union_le ..
  have hcost:T.price (U-Raw.index G-Raw.index Q)+T.price (Raw.index Q)≤C.charge (U-Raw.index G):=by
   rw[←Trial.price_add,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
  have hcost':T.price (U-Raw.index G-Raw.index Q)+ (T.price (Raw.index Q)+C.extra)≤C.charge (U-Raw.index G):=by
   rw[←add_assoc,←Trial.price_add,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_max_right ..
  change _≤T.price (Raw.index Q)+C.extra at hcard
  omega
 obtain⟨B,hB⟩:=hr.retry_cap (W:=T) q.toSetup hQ.joint hu'' hch
 change 0<L.degree at pa'
 change 0<L.width at pv'
 change C.degree≤L.degree+Q.totalDegree at ca'
 change C.width≤L.width+Raw.index Q at cv'
 obtain⟨hx,hx'⟩:=hB.focus_tax q hr L.ready pa' pv'
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt pv'),index_mul hne hq.prime.ne_zero,
     index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hprior
 exact hx.reject q hr (graph_sound (of_decide_eq_true (limits_sound L.done (hx.possible hr hx'))))

theorem climbRich(src:Source ρ fam R E)(fit:Fits fam 132051)
  (τ:Swell.Trace ρ fam D S)
  (h:Rich fam jets R H (primary.price (Raw.index H)))(pick:ShortPick fam jets R H)
  (early:∀{G:Form k}{n:ℕ},Rich fam jets R G n→Raw.index G≤4 →
   G.totalDegree≤40→(hits fam jets G).card≤due (Raw.index G))
  (six:∀{G:Form k}{n:ℕ},Rich fam jets R G n →
   (Raw.index G=6∧2≤G.totalDegree∧G.totalDegree≤21 ∨
    Raw.index G=5∧15≤G.totalDegree∧G.totalDegree≤19) →
   (hits fam jets G).card≤ income G.totalDegree (Raw.index G))
  (bill:Climb H.totalDegree (Raw.index H) n):
  Rich fam jets R H n:=by
 induction bill with
 | base=>exact h
 | step _ ticket ih=>exact advanceCompact src fit τ ih pick early six ticket

end Aster71.Contact
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Aster71.Tests
open Layers Raw Census
def LowGrid(b u:ℕ):=
 (u=3∧15≤b∧b≤45)∨(u=4∧18≤b∧b≤42)
instance {b u:ℕ}:Decidable (LowGrid b u):=by unfold LowGrid;infer_instance
def gardenLastCheck(W:Trial)(A U:ℕ)(L:LastTax)(extra b u:ℕ):=
 let V:=L.plan
 decide (graphI b u (W.price u) true ∨
  (((5≤u∧u≤12∧b≤broad.limit u)∨LowGrid b u)∧primary.price u≤W.price u) ∨
  (V.r≤W.r+b∧V.t≤W.t+u∧W.z≤V.z∧Ahead b u (W.price u) V.z ∧
   0<L.degree∧0<L.width∧A≤L.degree+b∧U≤L.width+u ∧
   graphI b u (V.price u+extra) true))

structure GardenThird where
 plan:Trial
 degree:ℕ
 width:ℕ
 ready:Taxed plan degree width
 lastTax:LastTax
 extra:ℕ
 done:limits plan (gardenLastCheck plan degree width lastTax extra)=true

def GardenThird.charge(C:GardenThird)(u:ℕ):=
 max (C.plan.price u) (C.lastTax.plan.price u+C.extra)

def gardenThirdOK(W:Trial)(C:GardenThird)(A U:ℕ)(b u n e v:ℕ):=
 let V:=C.plan
 let burden:=n+251+C.charge (U-v)
 let m:=target-burden-1
 decide (graphI e v (W.price v) true ∨
  (V.r≤b+e∧V.t≤u+v∧Ahead b u (primary.price u) V.z∧Ahead e v (W.price v) V.z ∧
   0<C.degree∧0<C.width∧A≤C.degree+e∧U≤C.width+v∧burden<target∧graphI e v m true))

def paidFour(W:Trial)(A U:ℕ)(next:ℕ→ℕ→GardenThird)(b u n:ℕ):=
 decide (W.r≤b∧W.t≤u∧Ahead b u (primary.price u) W.z ∧
   n+251+W.price U<target) &&
  limits W (fun e v=>
   decide (v≤12∧e≤broad.limit v∧Below e v (251+e) (109+v) (W.price v)) &&
    (decide ((priority b u<priority e v∨LowGrid e v)∧primary.price v≤W.price v)
      || gardenThirdOK W (next e v) A U b u n e v))

structure GardenFour(b u:ℕ):Prop where
 ready:∃(W:Trial) (A U n:ℕ) (next:ℕ→ℕ→GardenThird),
  Compact b u (primary.price u) A U∧Trimmed W A U∧graphI b u n true ∧
   paidFour W A U next b u n=true
end Aster71.Tests

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}

variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable{p q:ℕ}


variable{W:Trial}{A U floor:ℕ}

theorem reject_gardenFour(src:Source ρ fam R E)(fit:Fits fam 132051)
  (h:Rich fam jets R H (primary.price (Raw.index H)))(pick:ShortPick fam jets R H)
  (gridBound:∀{S₀ G:Form k}{n:ℕ},Seed fam jets S₀→Rich fam jets S₀ G n→ LowGrid G.totalDegree (Raw.index G) →
   (hits fam jets G).card≤primary.price (Raw.index G))
  (noHigh:∀{S₀ Q:Form k},Seed fam jets S₀→Rich fam jets S₀ Q (primary.price (Raw.index Q)) →
   5≤Raw.index Q→Raw.index Q≤12→Q.totalDegree≤broad.limit (Raw.index Q)→False)
  (bill:GardenFour H.totalDegree (Raw.index H)):False:=by
 obtain⟨q⟩:=src.table
 obtain⟨W,A,U,n,next,hs,hw,graph,ok⟩:=bill.ready
 have hn:=h.graph q src.seed (graph_sound graph) (fun _=>rfl)
 rw[paidFour,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩:=ok
 obtain⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩:=compactSecond src fit h hn hs hw h₁ h₂ h₃ h₄
  (by
   intro e v ht
   have h₆:=limits_sound h₅ ht
   rw[Bool.and_eq_true,decide_eq_true_eq] at h₆
   exact h₆.1.2.2)
 have ht:=limits_sound h₅ (h'.possible src.seed hk)
 rw[Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
 obtain⟨⟨hu,hb,_⟩,hx|ht⟩:=ht
 · obtain⟨reason,price⟩:=of_decide_eq_true hx
   rcases reason with hp|hg
   · exact h'.large.not_ge ((pick.1 G h'.toAtom ⟨hu,hb⟩ hp).trans price)
   exact h'.large.not_ge ((gridBound src.seed h' hg).trans price)
 unfold gardenThirdOK at ht
 rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
 · exact h'.reject q src.seed (graph_sound he)
 let C:=next G.totalDegree (Raw.index G)
 let V:=C.plan
 have hm:(hits fam jets G).card≤target-(n+251+C.charge (U-Raw.index G))-1:=
  h'.graph q src.seed (graph_sound choice) (fun _=>rfl)
 have hrH:Rich fam jets R₀ H (primary.price (Raw.index H)):=
  ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
 have hrG:Rich fam jets R₀ G (W.price (Raw.index G)):=
  ⟨hg.toAtom,h'.full,h'.large⟩
 have hp:Reserve fam jets R₀ (H*G) V:=
  hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
 have hu':Raw.index R₀≤U-Raw.index G+Raw.index (H*G):=by
  rw[index_mul h.prime.ne_zero h'.prime.ne_zero];omega
 have hc:(hits fam jets (H*G)).card+251+C.charge (U-Raw.index G)<target:=by
  rw[hits,locus_mul]
  have hb:=(card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
  unfold hits at hb
  change n+251+C.charge (U-Raw.index G)<target at fee
  omega
 obtain⟨Q,hQ⟩:=hr.retry_cap (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
 change 0<C.degree at pa
 change 0<C.width at pv
 change A≤C.degree+G.totalDegree at ca
 change U≤C.width+Raw.index G at cv
 obtain⟨hq,hq'⟩:=hQ.focus_tax q hr C.ready pa pv
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt pa),
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt pv),index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
 have test:=limits_sound C.done (hq.possible hr hq')
 unfold gardenLastCheck at test
 rcases of_decide_eq_true test with hstop|⟨hkind,hpr⟩|⟨r₁,t₁,hz,hoff,pa',pv',ca',cv',bound⟩
 · exact hq.reject q hr (graph_sound hstop)
 · rcases hkind with ⟨h5,h12,hlim⟩|hlg
   · exact noHigh hr ⟨hq.toAtom,hq.full,lt_of_le_of_lt hpr hq.large⟩ h5 h12 hlim
   · exact hq.large.not_ge ((gridBound hr hq hlg).trans hpr)
 let L:=C.lastTax
 let T:=L.plan
 have hcard:=hq.graph q hr (graph_sound bound) (fun _=>rfl)
 have hprior:Reserve fam jets R₀ (H*G*Q) T:=by
  refine⟨hQ.joint,?_⟩
  rw[map_mul,map_mul]
  have oh:=(ahead_extend hf₁ hz).sound
  have og:=(ahead_extend hf₂ hz).sound
  have hrel:=hQ.coprime
  rw[map_mul] at hrel
  exact(((hrH.prior q.toSetup oh).two (hrG.prior q.toSetup og) hg.coprime).two
   (hq.prior q.toSetup hoff.sound) hrel).narrow le_rfl le_rfl
   (r₁.trans (Nat.add_le_add_right hd₁ _)) (t₁.trans (Nat.add_le_add_right hd₂ _)) le_rfl
 have htR:=index_factor hr.ne hQ.joint
 have hne:=mul_ne_zero h.prime.ne_zero h'.prime.ne_zero
 rw[index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero] at htR
 have hu'':Raw.index R₀≤U-Raw.index G-Raw.index Q+Raw.index (H*G*Q):=by
  rw[index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero]
  omega
 have hch:(hits fam jets (H*G*Q)).card+251+T.price (U-Raw.index G-Raw.index Q)<target:=by
  have hle:(hits fam jets (H*G*Q)).card≤(hits fam jets (H*G)).card+(hits fam jets Q).card:=by
   rw[hits,locus_mul];exact card_union_le ..
  have hcost:T.price (U-Raw.index G-Raw.index Q)+T.price (Raw.index Q)≤C.charge (U-Raw.index G):=by
   rw[←Trial.price_add,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
  have hcost':T.price (U-Raw.index G-Raw.index Q)+ (T.price (Raw.index Q)+C.extra)≤C.charge (U-Raw.index G):=by
   rw[←add_assoc,←Trial.price_add,Nat.sub_add_cancel (by omega:Raw.index Q≤U-Raw.index G)]
   exact le_max_right ..
  change _≤T.price (Raw.index Q)+C.extra at hcard
  omega
 obtain⟨B,hB⟩:=hr.retry_cap (W:=T) q.toSetup hQ.joint hu'' hch
 change 0<L.degree at pa'
 change 0<L.width at pv'
 change C.degree≤L.degree+Q.totalDegree at ca'
 change C.width≤L.width+Raw.index Q at cv'
 obtain⟨hx,hx'⟩:=hB.focus_tax q hr L.ready pa' pv'
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt pv'),index_mul hne hq.prime.ne_zero,
     index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hprior
 exact hx.reject q hr (graph_sound (of_decide_eq_true (limits_sound L.done (hx.possible hr hx'))))

end Aster71.Contact
end

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
namespace Aster71.Biv
def reduced_4_5_data:List SlopeStep:=[⟨1098708,35648,14752,27364,150,171,2,1,256768718,71928342649214094,38⟩,⟨1221089,33886,15214,26053,138,174,2,1,257686628,73522906325225524,37⟩,⟨1432495,32023,15630,24749,129,175,2,1,256682426,72978736561606155,37⟩,⟨1604745,28553,17299,22089,107,177,2,1,266790938,76230714860416987,39⟩]
theorem reduced_4_5:Contact.TwinPlan 5 4 9440000000000000 217 93:=
 slopeTest.sound (xs:=reduced_4_5_data) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def smallLast:Trial:=⟨1,245,105,0,[]⟩
def tinyLast:LastTax:=⟨smallLast,2,1,taxTest.sound (M:=[]) (N:=[]) Kq,by decide+kernel⟩
def tinyGardenThird:GardenThird:=⟨smallLast,2,1,tinyLast.ready,tinyLast,0,by decide+kernel⟩
def our5:Trial:=⟨2580,5,4,3,[37,35,32,29,26,21,15,8]⟩
namespace Pour5
def home:List (List Window):=[
 [⟨38,44,1480,1720,957043108,1,1⟩,⟨45,217,1760,8640,3843759343,4,1⟩],
 [⟨36,109,1400,4320,2120258065,4,1⟩,⟨110,217,4360,8640,5376514164,1,1⟩],
 [⟨33,55,1280,2160,1930821584,4,1⟩,⟨56,217,2200,8640,6914004642,1,1⟩],
 [⟨30,47,1160,1840,2182398201,4,1⟩,⟨48,217,1880,8640,8463433030,1,1⟩],
 [⟨27,82,1040,3240,3423404155,4,1⟩,⟨83,217,3280,8640,10029801627,1,1⟩],
 [⟨22,54,840,2120,3205094131,4,1⟩,⟨55,217,2160,8640,11617307843,1,1⟩],
 [⟨16,41,600,1600,3170207975,4,1⟩,⟨42,217,1640,8640,13229748626,1,1⟩],
 [⟨9,24,495,920,3207671378,4,1⟩,⟨25,217,960,8640,14870664327,1,1⟩],
 [⟨4,43,1680,1680,7209592835,1,1⟩,⟨44,217,1720,8640,16543396400,1,1⟩],
 [⟨4,124,627,4920,16003681852,4,1⟩,⟨125,217,4960,8640,18251112253,1,1⟩],
 [⟨5,177,693,7040,21113363349,4,1⟩,⟨178,217,7080,8640,19996816504,1,1⟩],
 [⟨5,202,759,8040,24687195181,4,1⟩,⟨203,217,8080,8640,21783356473,1,1⟩],
 [⟨5,217,825,8640,30290588049,4,1⟩],
 [⟨6,217,891,8640,32673347574,4,1⟩],
 [⟨6,217,957,8640,35113925256,4,1⟩],
 [⟨6,217,1023,8640,37615066329,4,1⟩],
 [⟨7,217,1089,8640,40179352609,4,1⟩],
 [⟨7,217,1155,8640,42809206484,4,1⟩],
 [⟨7,217,1221,8640,45506895471,4,1⟩],
 [⟨8,217,1287,8640,48274537281,4,1⟩],
 [⟨8,217,1353,8640,51114105308,4,1⟩],
 [⟨8,217,1419,8640,54027434439,4,1⟩],
 [⟨9,217,1485,8640,57016227110,4,1⟩],
 [⟨9,217,1551,8640,60082059504,4,1⟩],
 [⟨9,217,1617,8640,63226387829,4,1⟩],
 [⟨10,217,1683,8640,66450554579,4,1⟩],
 [⟨10,217,1749,8640,69755794754,4,1⟩],
 [⟨10,217,1815,8640,78422986220,4,1⟩],
 [⟨11,217,1881,8640,82089370441,4,1⟩],
 [⟨11,217,1947,8640,85842054914,4,1⟩],
 [⟨11,217,2013,8640,89681993932,4,1⟩],
 [⟨12,217,2079,8640,93610059765,4,1⟩],
 [⟨12,217,2145,8640,97627047587,4,1⟩],
 [⟨12,217,2211,8640,101733680196,5,1⟩],
 [⟨13,217,2277,8640,105930612503,5,1⟩],
 [⟨13,217,2343,8640,110218435809,5,1⟩],
 [⟨13,217,8640,8640,97198595099,1,1⟩],
 [⟨14,217,8640,8640,100990896830,1,1⟩],
 [⟨14,217,8640,8640,104861503993,1,1⟩],
 [⟨14,217,8640,8640,108810734706,1,1⟩],
 [⟨15,217,8640,8640,112838868424,1,1⟩],
 [⟨15,217,8640,8640,116946148461,1,1⟩],
 [⟨15,217,8640,8640,121132784357,1,1⟩],
 [⟨16,217,8640,8640,125398954084,1,1⟩],
 [⟨16,217,8640,8640,129744806112,1,1⟩],
 [⟨16,217,8640,8640,134170461331,1,1⟩],
 [⟨17,217,8640,8640,138676014844,1,1⟩],
 [⟨17,217,8640,8640,143261537633,1,1⟩],
 [⟨17,217,8640,8640,152550732025,1,1⟩],
 [⟨18,217,8640,8640,157413282248,1,1⟩],
 [⟨18,217,8640,8640,162357363636,1,1⟩],
 [⟨18,217,8640,8640,167382978262,1,1⟩],
 [⟨19,217,8640,8640,172490109881,1,1⟩],
 [⟨19,217,8640,8640,177678725039,1,1⟩],
 [⟨19,217,8640,8640,182948774118,1,1⟩],
 [⟨20,217,8640,8640,188300192303,1,1⟩],
 [⟨20,217,8640,8640,193732900479,1,1⟩],
 [⟨20,217,8640,8640,199246806070,1,1⟩],
 [⟨21,217,8640,8640,204841803813,1,1⟩],
 [⟨21,217,8640,8640,210517776484,1,1⟩],
 [⟨21,217,8640,8640,216274595571,1,1⟩],
 [⟨22,217,8640,8640,222112121893,1,1⟩],
 [⟨22,217,8640,8640,228030206188,1,1⟩],
 [⟨22,217,8640,8640,234028689648,1,1⟩],
 [⟨23,217,8640,8640,240107404426,1,1⟩],
 [⟨23,217,8640,8640,246266174100,1,1⟩],
 [⟨23,217,8640,8640,252504814107,1,1⟩],
 [⟨24,217,8640,8640,258823132154,1,1⟩],
 [⟨24,217,8640,8640,265220928585,1,1⟩],
 [⟨24,217,8640,8640,271697996740,1,1⟩],
 [⟨25,217,8640,8640,278254123275,1,1⟩],
 [⟨25,217,8640,8640,284889088469,1,1⟩],
 [⟨25,217,8640,8640,291602666506,1,1⟩],
 [⟨26,217,8640,8640,298394625737,1,1⟩],
 [⟨26,217,8640,8640,305264728927,1,1⟩],
 [⟨26,217,8640,8640,312212733481,1,1⟩],
 [⟨27,217,8640,8640,319238391662,1,1⟩],
 [⟨27,217,8640,8640,326341450782,1,1⟩],
 [⟨27,217,8640,8640,333521653394,1,1⟩],
 [⟨28,217,8640,8640,340778737459,1,1⟩],
 [⟨28,217,8640,8640,348112436509,1,1⟩],
 [⟨28,217,8640,8640,355522479799,1,1⟩],
 [⟨29,217,8640,8640,366274163851,1,1⟩],
 [⟨29,217,8640,8640,373894524890,1,1⟩],
 [⟨29,217,8640,8640,381590932735,1,1⟩],
 [⟨30,217,8640,8640,389363099717,1,1⟩],
 [⟨30,217,8640,8640,397210734423,10,1⟩],
 [⟨30,217,8640,8640,405133541808,10,1⟩],
 [⟨31,217,8640,8640,413131223279,11,1⟩],
 [⟨31,217,8640,8640,421203476790,11,1⟩],
 [⟨31,217,8640,8640,429349996921,12,15⟩],
 [⟨32,217,8640,8640,437570474954,13,17⟩]]
def far:List (List Window):=arcBlanks 123 (arcRows 123 9 36 0x220f7c76892e0883c11641928220e8e04b09f0883865e50740220da6b632fd08834d6eae730220cc685c553088316457eb40220bed69b250) 36 0
theorem valid:Trimmed our5 217 93:=
 trimTest.sound (M:=home) (N:=far) Kq
end Pour5
def our5_11_3:Trial:=⟨2576,16,7,3,[17,14,9,3]⟩
namespace Pour5_11_3
def home:List (List Window):=[[⟨18,18,680,680,603189011,1,1⟩,⟨19,66,720,2600,1174992589,4,1⟩,⟨67,206,2640,8200,3741718489,1,1⟩],[⟨15,130,560,5160,2315388174,4,1⟩,⟨131,206,5200,8200,5233594597,1,1⟩],[⟨10,102,360,4040,2635286721,4,1⟩,⟨103,206,4080,8200,6729647594,1,1⟩],[⟨4,52,231,2040,2705596880,4,1⟩,⟨53,206,2080,8200,8236709521,1,1⟩],[⟨3,191,3948,7600,9390356454,4,1⟩,⟨192,206,7640,8200,9759474643,1,1⟩]] ++ arcRows 206 84 5 0x8faf21834adc23e9b64f91bc08f9ea48187fc23e5a0d8c2bc08f8e75f8884c23619f15dc9a08d7e9694f3a4235cd8e3f71e08d6bb512c2f4235906a3764d08d5c941504fc2355486ef69008d4dc395986423519e6d49d008d3f442d1414234e08c3e38408d31166e62c422ca8796be8f08b233ae652d422c71b083f3108b15b21b155822c3c339107508b087c8ba9d822c08047fc6708afb9aaf337422bd5251be4708aef0cf4345c22ba3970cdca08ae2d3bfab4822b735bd224e08ad6ef6c0e8022b4474becce08acb60481ee022b16e2f471708ac026958cf4222eaa75d6a6088b5428768d8222bfc2a613f088aab44054e022296353511d088a07bd072102225ad68350408891edbdb4b022234eba5095088889d1eb37422210515e2b70887fa08b7a80221ed06c110a08876f7b99804221cb0a63c360886ea23d6dd0221aa5a4ea65088669f858eec2218af3e8a9b0885eeed579582216cd3e0d62088578f3f9e642214ff614fad088507f9eaf782213455755f308849be8e29c022119ebe57210883eaf7fdb14220eef7913f308838de576514220d842449090823354437374208c2a4670240822e0eb8a978208ae12f6997082290abeb4d42089a812815b0822444e5ad2020887e03d6dc0821fb93c16d0208761f5ffff0821b63461d3c2085ce6911fe08215541b42942084de4f582608211a84b95142083f81f20a40880e20fc15a822031a3aad43
def far:List (List Window):=arcBlanks 117 (arcRows 117 12 37 0x82431e444c5020904e5fbfc30823f5b5217e0208f60f02bfb0823bb2cd0ddc208e7a1e27340823824c3e304208d99eb9def08234b136f904208cc056c02908231581718d8208bed59ac1b) 37 0
theorem valid:Taxed our5_11_3 206 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_11_3
def our5_11_3Last:Trial:=⟨1500,22,10,10,[]⟩
namespace Pour5_11_3Last
def home:List (List Window):=[[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,206,2360,8200,2862640784,1,1⟩],[⟨2,118,4680,4680,1687698469,4,1⟩,⟨119,206,4720,8200,4007772716,1,1⟩]] ++ arcRows 206 87 2 0x24e74bc51bd609394f54bbf8c24e333cbd01d09384bcd6a5c0245f2f965c7409174d3cef50c245b3f539343091625d7f4d702456af64ef470915331d1dac023d2ee93f40e08f445723904c23cf4218b55708f35ce23201023cbaa1e6d6f08f27977b9ec823c826cf693508f19b3d450c42344b854fa2808d0c23d06d4423415ed765f208cfee80ed6d0233e1a7dd2e108cf20129c64c233aeb6e30d108ce56fb666582337d1cd1dc408cd934445c002334cdbdc56c08acd4f5d393422b1df61ba8e08ac1c183d46c22af06d8c91e08ab68b33803822ac4440bf8b08aabacdf1c5022a997b52d7708aa126eff83022a7014f15ac08a96f9c47d7022a4812490a908a892c85c95822a1200f949108a7fe9e4cbac229eda5fea2708a76ff14381c229caaa9a3410886e6c396374221a90f380e5088663164219822188d3e6e960885e4e8aec9422169f84739508856c3863e042214c7b76bc30884f900af164221305bf7cef08848b3a37fb4221159793bf7088422da7decc220fc2b373bf0883bfd33cafc220d5a3281be08832aa17dea8220bffe2ff1e0882d68f34ea4220ab9850fe60882876ae1f402209869e20a808823d1229a0c208866949fbd0821f75a47aa8208758aa91f20821b60ea50ec20865bf7bbd1082178ef5ace420856f63a3a90821269ff54d8208434e5891c0820f4a50c6ec20837356830b0820c5bcc03602082bd2be0bd0820996fb8a8c20821065065608806f34775042200cb06353c
def far:List (List Window):=arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:Taxed our5_11_3Last 206 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_11_3Last
def our5_11_3L:LastTax:=⟨our5_11_3Last,206,91,Pour5_11_3Last.valid,by decide+kernel⟩
def our5_11_3Go:GardenThird:=⟨our5_11_3,206,91,Pour5_11_3.valid,our5_11_3L,34867471118903040,by decide+kernel⟩
def our5_12_3:Trial:=⟨2567,17,7,3,[16,13,8,2]⟩
namespace Pour5_12_3
def home:List (List Window):=[[⟨17,19,640,720,619409769,1,1⟩,⟨20,139,760,5520,1708185183,4,1⟩,⟨140,205,5560,8160,3726061353,1,1⟩],[⟨14,130,520,5160,2311355192,4,1⟩,⟨131,205,5200,8160,5211701544,1,1⟩],[⟨9,99,320,3920,2591342785,4,1⟩,⟨100,205,3960,8160,6701493001,1,1⟩],[⟨3,51,231,2000,2674562772,4,1⟩,⟨52,205,2040,8160,8202234286,1,1⟩],[⟨3,175,297,6960,10570709753,4,1⟩,⟨176,205,7000,8160,9718595055,1,1⟩]] ++ arcRows 205 84 5 0x8facf1b3a6a823e92d4bec0d08f9c8c10f6fc23e51d9b621608d8c745b2d202361217bd9f708d7cab3f72f4235c61ccbdaa08d69e36e900c235894e0005108d5ad77b3f982354dbdcfb9708d4c1b7d5c4c235136eaa02408d3db00df7a8234da62e800308b2f95c0768422ca29ccb49a08b21cd22216422c6c1e7c0c608b1456b9a43c22c36ea06e6a08b0733067ab422c03015a6da08afa6280462822bd0664453c08aede5960a0822b9f1a6e20d08ae1bcad4a5422b6f1f5969808ad5e82107c022b40765b73c08aca6840944422b132098303088bf3d4e39a4222e71efc6ed088b4677dab58222bc723730c088a9e6f23b58222931ab1f460889fbbbcc92c22258052788c088913f8ef838222324b0dce308887fae2a7ac2220ddf98d820887f09c5f100221eac1def2e088766bef6de0221c8f07a9850886e20f4adc4221a869792ed08866284599b8221892a475ab0885e812735ac2216b2f9aa8e088572aadb17c2214e75586210885023b5bf7422132f679670088496add2b7022118aceb0f40883e6888c190220ede9e355b088389e5dc148220d74fbfe87082331ae1da84208c1cb7d3420822ddb8d760c208ad522978f08228dd6c9e2020899d70c31e082241d147008208874b7cd970821f96993080208759ebd5b80821b458594c82085c81bbd1e082153d02d8ac2084d90cb8a20821195411acc2083f3d952260880e11cc8c1c220316e623d2
def far:List (List Window):=arcBlanks 117 (arcRows 117 12 37 0x82430dabd22c20904a46e0e70823f4b248394208f5cf27cd60823ba30e21c0208e763ca091082381577a380208d9627494e08234a261adf8208cbcb0b8080823149bd4e74208be9d31c14) 37 0
theorem valid:Taxed our5_12_3 205 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_12_3
def our5_12_3Last:Trial:=⟨1500,22,10,10,[]⟩
namespace Pour5_12_3Last
def home:List (List Window):=[[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,205,2360,8160,2855647919,1,1⟩],[⟨2,118,4680,4680,1687698469,4,1⟩,⟨119,205,4720,8160,3997951085,1,1⟩]] ++ arcRows 205 87 2 0x24e6c8e9f52309392f593225824e2b6c1d1dd09182d41c0520245eb83a3abe0917301855650245acd821c5a09160a43d921c245643bf1b93091518dc237a423d2882948d908f42c7bb2f6023cee0c6883108f3452d782b423cb4dc2292c08f262fc298fc23c7cf468cb208f185f2404442344657d171908d0ae19f44ac2341108e1fa408cfdb7d380b4233dd0a0dcfe08cf0e25b3028233aa5db4e1d08ce461cbb790233790621edd08cd836b4f0cc23349058877c08acc61a09d7022b1a5e0260508ac0e311be6822aed118d06308ab5bb83cb8c22ac12205db308aaaeb69c4c822a9691264fe08aa0732d14b022a6d607ef3f08a96532c3b5422a459171a0108a889604c0e022a0fbeece1408a7f5f3e75e4229eb9253b7408a767fc3f028221c8c33e42f0886df7ba8c90221a75218b3508865c73226d8221873ef1e360885dee21435c22168896a7a9088566c606c1c2214b30a08c50884f41a498882212f3317069088486d787048221148e9825b08841ef3434b0220fb401212f0883bc5f41814220d4ddf0692088327bf18c98220bf51b815d0882d40be9578220ab02a74380882853ef3a0422097e91a89d08823b35f82b020885fb812710821f5c65a5f8208752e072170821b4bbba5a8208657238dcf082177d67bfe020856b6a4609082125ca49588208431e7a5260820f3fa5a318208370f975680820c537aa6342082bb5b9f660820990ba15e020820f10d44908806eeda80d02200ca84c7ee
def far:List (List Window):=arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:Taxed our5_12_3Last 205 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_12_3Last
def our5_12_3L:LastTax:=⟨our5_12_3Last,205,91,Pour5_12_3Last.valid,by decide+kernel⟩
def our5_12_3Go:GardenThird:=⟨our5_12_3,205,91,Pour5_12_3.valid,our5_12_3L,31461862361066496,by decide+kernel⟩
def our5_13_3:Trial:=⟨2557,18,7,3,[15,12,7]⟩
namespace Pour5_13_3
def home:List (List Window):=[[⟨16,19,600,720,618202241,1,1⟩,⟨20,94,760,3720,2511753537,1,1⟩,⟨95,168,3760,6680,3364814236,1,1⟩,⟨169,204,6720,8120,3709677608,1,1⟩],[⟨13,129,480,5120,2297904137,4,1⟩,⟨130,204,5160,8120,5188794872,1,1⟩],[⟨8,94,280,3720,2519511708,4,1⟩,⟨95,204,3760,8120,6672040578,1,1⟩],[⟨2,51,231,2000,2669378151,4,1⟩,⟨52,204,2040,8120,8166179804,1,1⟩],[⟨3,190,297,7560,11001684418,4,1⟩,⟨191,204,7600,8120,9675857962,1,1⟩]] ++ arcRows 204 84 5 0x8faabdad2fe423e8a33ba2e108d9a6f7220ec2364995383a508d8a6e982e402360a2d984d408d7abbcd08e4235be9b4bb1508d680dcb8c6c2358221ded4608d5916eb6bd023546e4e990608d4a6f77fcc02350ce6dcf4408d3c180ad1a022cd42a1424108b2e1137d02822c9cb0d2ba508b205b8cc23c22c667d42ec508b12f790d65c22c31917365f08b05e5c40c9c22bfdef54d3008af9269e8d8c22bcb98b709b08aecba8fe77022b9a8f45c5f08ae0a1fe2de822b6ad484e6708ad4dd44f76022b3c69cc16408ac96cb433002230f5041cc4088be508ed0f4222e388d5876088b389093644222b9143928a088a9164773f82228ff2d94970889ef85b38b022255276c6da088908e4fb2542222f9e526ec0888755a54a742220b61ee0520887e700f3590221e87159c2608875dd452e5c221c6cb34e8a0886d9cde08cc221a66d9240c08865ae4b1c582218755e486c0885e10d30c702216980e834508856c38be2002214cea8a77b0884fc5546b90221318dcd3880884914ccdf182211764a824a0883e1f83e498220ecd42fe88088385c6f8d58208d6559e08608232dfa6a9f0208c0eb65bc20822da6a57e84208ac8aa5cdc08228ae7c82fc2089926b8acc08223f3c5e53c20886b10b72e0821f729bacb42087518f88fe0821b268f10d42085c18c36b10821524f338d82084d390cb0b082118163ce402083ef6381300880e01f01c9c2203136b3ed8
def far:List (List Window):=arcBlanks 116 (arcRows 116 12 37 0x82428ce1ded020902b243d790823ed2c3bb1c208f3fdf5ca70823b32c08f2c208e5b23aa5808237ace8761c208d7cf36f3708234413d4d60208ca54d3d3708230efb172c0208bd42b9b3c) 37 0
theorem valid:Taxed our5_13_3 204 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_13_3
def our5_13_3Last:Trial:=⟨1500,23,10,9,[]⟩
namespace Pour5_13_3Last
def home:List (List Window):=[[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,204,2800,8120,2848637971,1,1⟩],[⟨2,124,4920,4920,1730531717,4,1⟩,⟨125,204,4960,8120,3988105816,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,204,7400,8120,5135649227,1,1⟩]] ++ arcRows 204 86 3 0x9399183732a024e43d75b8c709188e6dc0b5c24603ad79e92091790375ccf4245c4bce5b72091696ec093cc2457babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08f39fdd0a4f023ccb5e2d10908f2bc597141823c932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ce98121a9c42338d4f83f9a08cdd3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8229fb5258e2d08a7a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208825da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far:List (List Window):=arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:Taxed our5_13_3Last 204 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_13_3Last
def our5_13_3L:LastTax:=⟨our5_13_3Last,204,91,Pour5_13_3Last.valid,by decide+kernel⟩
def our5_13_3Go:GardenThird:=⟨our5_13_3,204,91,Pour5_13_3.valid,our5_13_3L,28056253603229952,by decide+kernel⟩
def our5_14_3:Trial:=⟨2548,19,7,3,[14,11,6]⟩
namespace Pour5_14_3
def home:List (List Window):=[[⟨15,19,560,720,617113446,1,1⟩,⟨20,115,760,4560,2775620164,4,1⟩,⟨116,203,4600,8080,3694017357,1,1⟩],[⟨12,127,440,5040,2275875771,4,1⟩,⟨128,203,5080,8080,5166897528,1,1⟩],[⟨7,88,240,3480,2432715134,4,1⟩,⟨89,203,3520,8080,6643880559,1,1⟩],[⟨2,87,231,3440,3489979404,4,1⟩,⟨88,203,3480,8080,8131698056,1,1⟩]] ++ arcRows 203 85 4 0x23ea23738a1d08da068d19338236615bd090508d90584c0a5023621b3bcc1708d8094f33a1c235e341b60c608d6dca6cb4fc23598f07af5208d5ec161ecb42355d692962108d5006ebc3e8235231d6675708d419ba6fbb822cea0f9a6c808b33802ad9ac22cb24216cf708b25b508c0b822c7bb714b7208b183acbbaa422c4670b2d1008b0b11f7efd022c1270f315d08afe3b0a0a3c22bdfb9b828508af1b67680e422bae4cc24dd08ae584a8c7a822b7e2babf0d08ad9a6025fa422b4f57e59b708ace1ad9c2c422321d2b154f088c2e3792548222f59d1d495088b8001d0684222cab7fda01088ad70f28958222a123e5619088a336158c4822278e11e47e0889495842b5c2223f8083d6e0888b3f6ec8d42221acda4d35088823c0a1b2c221f76526476088798b1dc4a4221d545eb50c088712c52b2c8221b46e53faa088691f2ed9f422194dc2affa088616310575c221768c910a108859f727eba4221597be53c308852da72c1e02213da5aad860884c0bb37b6822123046bf5b08845896a7f04220f7622fcad0883af19f9b5c220e071d3e7e0823558c55e50208ca991038a08230049df0c4208b5cde4e740822af27514dc208a204a548e082261f26161c2088f2fce2eb0822187119c842087d3fdeb990821d261467cc2086c2335f0508216ecfa9db8208543767b88082133937d7c020845b96226d0820fac760e2c20837caff9680880c405a38c02202a5170576
def far:List (List Window):=arcBlanks 116 (arcRows 116 12 37 0x82427c47b4d82090270afc6d0823ec294c418208f3be15e100823b23008924208e5741e5e7082379d9b60fc208d792eed4c0823432676c74208ca1a7172508230e1574d7c208bd0a4fb68) 37 0
theorem valid:Taxed our5_14_3 203 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_14_3
def our5_14_3Last:Trial:=⟨1500,24,10,8,[]⟩
namespace Pour5_14_3Last
def home:List (List Window):=[[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,203,3160,8080,2841610814,1,1⟩],[⟨2,130,5160,5160,1772354870,5,1⟩,⟨131,203,5200,8080,3978236732,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,203,7600,8080,5122863343,1,1⟩]] ++ arcRows 203 86 3 0x91970cc27a0c2463bd85bcf909186f2ad7fa0245fc0a77e850917726000de4245bd73accaf08f67a776aca023d74c6d2c9f08f55b1c9221c23d39167bb8508f46ed4c62d023cfea39e52e08f3878865ef823cc570f988108f2a542502202348d813d96c08d1c80d2736823456d70b41608d0eff34ddbc2342174f2daf08d01cfee2dcc233ed5d7327e08cf4f39bc3dc233ba92f809708ce86ad617282338917d8eae08adc3630483c22b58ee56e3908ad056379ee422b2a189a80008ac4cb72ef9822afc98b120608ab99661e3ec22ad07089d6d08aaeb77c1fd422aa5a1f1ac808aa42f303cc822a7c2e8f2d208a99fde2923422a5417dd14408a9023ebc0ac22a1da3f7d9808a82ceafcbb8229f927b037708879dab933a0221d604723dc088713d1a374c221b43ad3a9c08868f5edf45c22193cb1433f08861053835b422174b50e4be088596ae1421422156f824ab90885226b0cd002213a932c2060884b3847def02211f8450d28088449f1983c022105c8f63b70883e5a6209e4220ed5d90f0f08834d4d1b878220c87e5788f0882f7e229a44220b3c114dd40882a75c4a280220a0398312808825b9d1e9dc2088ddf207340822147ea79802087ca759e800821d1d1f3e182086c85334260821935db6d182085d68eb263082158dcd6780208490781ffd08210afa155542083ca9073ed0820db0f08d8c208310b2f7ad0820adee150082082610b43df082083198c3442201b97e3481
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our5_14_3Last 203 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour5_14_3Last
def our5_14_3L:LastTax:=⟨our5_14_3Last,203,91,Pour5_14_3Last.valid,by decide+kernel⟩
def our5_14_3Go:GardenThird:=⟨our5_14_3,203,91,Pour5_14_3.valid,our5_14_3L,24650644845393408,by decide+kernel⟩
def our5Next:ℕ→ℕ→GardenThird
 | 11,3=>our5_11_3Go
 | 12,3=>our5_12_3Go
 | 13,3=>our5_13_3Go
 | 14,3=>our5_14_3Go
 | _,_=>tinyGardenThird
theorem garden4_5:GardenFour 5 4:=by
 refine⟨our5,217,93,10216992298374144,our5Next,
  ⟨by decide,by decide,Biv.reduced_4_5⟩,Pour5.valid,?_⟩
 decide+kernel
end Aster71.Tests
namespace Aster71.Biv
def reduced_4_6_data:List SlopeStep:=[⟨1258732,19321,8364,14903,81,172,2,1,24389469,7032741241028602,38⟩,⟨1601919,13775,6698,10694,56,175,2,1,8529546,2492126607816564,40⟩,⟨1783050,15768,10139,12252,61,179,2,1,26229881,7992313378859012,39⟩]
theorem reduced_4_6:Contact.TwinPlan 6 4 9440000000000000 217 94:=
 slopeTest.sound (xs:=reduced_4_6_data) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our6:Trial:=⟨2516,6,4,4,[36,34,31,28,25,20,14,7]⟩
namespace Pour6
def home:List (List Window):=[
 [⟨37,44,1440,1720,946967016,1,1⟩,⟨45,217,1760,8640,3805433267,1,1⟩],
 [⟨35,111,1360,4400,2117324564,4,1⟩,⟨112,217,4440,8640,5323067707,1,1⟩],
 [⟨32,58,1240,2280,1962494469,5,1⟩,⟨59,217,2320,8640,6845608835,1,1⟩],
 [⟨29,49,1120,1920,2205422906,4,1⟩,⟨50,217,1960,8640,8380267253,1,1⟩],
 [⟨26,84,1000,3320,3429594528,4,1⟩,⟨85,217,3360,8640,9932072613,1,1⟩],
 [⟨21,56,800,2200,3230671201,4,1⟩,⟨57,217,2240,8640,11505254248,1,1⟩],
 [⟨15,41,560,1600,3237462586,4,1⟩,⟨42,217,1640,8640,13103641107,1,1⟩],
 [⟨8,24,495,920,3174215564,4,1⟩,⟨25,217,960,8640,14730803821,1,1⟩],
 [⟨4,53,561,2080,9322261016,4,1⟩,⟨54,217,2120,8640,16390111551,1,1⟩],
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
 [⟨29,217,8640,8640,365342286814,1,1⟩],
 [⟨29,217,8640,8640,372959320749,1,1⟩],
 [⟨29,217,8640,8640,380652442946,1,1⟩],
 [⟨30,217,8640,8640,388421364011,9,1⟩],
 [⟨30,217,8640,8640,396265790881,10,1⟩],
 [⟨30,217,8640,8640,404185426922,10,1⟩],
 [⟨31,217,8640,8640,412179972021,11,1⟩],
 [⟨31,217,8640,8640,420249122670,12,15⟩],
 [⟨31,217,8640,8640,428392572046,13,17⟩],
 [⟨32,217,8640,8640,436610010085,13,19⟩]]
def far:List (List Window):=arcBlanks 122 (arcRows 122 10 35 0x883d379edba8220ed6fc52a108839875a12a0220dee761be708835f36a9ce8220d0d037279088327bbe0d70220c329d963a0882f20306ab0220b5ad326fd) 35 0
theorem valid:Trimmed our6 217 94:=
 trimTest.sound (M:=home) (N:=far) Kq
end Pour6
def our6_11_3:Trial:=⟨2511,17,7,4,[17,13,8,2]⟩
namespace Pour6_11_3
def home:List (List Window):=[[⟨18,64,680,2520,1144391203,4,1⟩,⟨65,206,2560,8200,3703599837,1,1⟩],[⟨14,125,520,4960,2245760925,4,1⟩,⟨126,206,5000,8200,5180431057,1,1⟩],[⟨9,94,320,3720,2501796041,4,1⟩,⟨95,206,3760,8200,6661602620,1,1⟩],[⟨3,48,231,1880,2570754971,4,1⟩,⟨49,206,1920,8200,8153952684,1,1⟩],[⟨3,104,297,4120,8031744639,4,1⟩,⟨105,206,4160,8200,9638116474,1,1⟩]] ++ arcRows 206 84 5 0x8fae1168d35023e972858e7508f9d964e7abc23e55d89ebfd08f8d69b7b03823615c45035608d7d8c521284235ca492384108d6ae41e86fc2358d27c3fd608d5bc3d453f8235514770f9808d4cf41c250823516aa9c62108d3e758fd078234dd53a2a0f08d3048c39b7022ca544c908608b226e45cca022c6e803bfdc08b14e69e2e4422c39080cdc908b07b24d7d0022c04de2f87908afad1ccc0b422bd204779a508aee458c8ba422ba07c952d508ae20df41c1422b70481119f08ad62b605ba022b416848ab908aca9e22b6e022b13de68a6008abf667fc744222e7ab67861088b484adc7bc222bccffedec088a9f8d2cc60222934ca3af40889fc302b35c2225826b98bf08891431645c022232466c4b708887f5388f242220db7a344e0887efba4245c221ea7983a4a088765613740c221c88ab7a5d0886e04201754221a7e95d30c08866053e2b602218892f1f950885e58b703142216a843cde508856fda321e02214db93454c0884ff2e373c4221322ce1b63088493719bbd022117d9416710883e3b452414220ed3107c95088386f68ba38220d691c8d3308232eb10ecb8208c10bc39570822dabb74100208ac94079dd08228ae672dac208991dd5ff308223efb30ecc208869a760b80821f6ba9b3f820874f90da660821b1dcd22a82085c0fc29930821521e28e742084d2a69c48082117d57f8102083ee54113d0880dfdad8d942203126393ef
def far:List (List Window):=arcBlanks 117 (arcRows 117 13 36 0x2090af423d8a08240d95009a4208fbf0d993d0823d25bf5678208ed57b56b1082398cc21384208df28f8f7a082360e61a89c208d164aca4f08232aa989138208c40a9a8980822f615102b8208b71a48bfc) 36 0
theorem valid:Taxed our6_11_3 206 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_11_3
def our6_11_3Last:Trial:=⟨1500,22,10,10,[]⟩
namespace Pour6_11_3Last
def home:List (List Window):=[[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,206,2360,8200,2862640784,1,1⟩],[⟨2,118,4680,4680,1687698469,4,1⟩,⟨119,206,4720,8200,4007772716,1,1⟩]] ++ arcRows 206 87 2 0x24e74bc51bd609394f54bbf8c24e333cbd01d09384bcd6a5c0245f2f965c7409174d3cef50c245b3f539343091625d7f4d702456af64ef470915331d1dac023d2ee93f40e08f445723904c23cf4218b55708f35ce23201023cbaa1e6d6f08f27977b9ec823c826cf693508f19b3d450c42344b854fa2808d0c23d06d4423415ed765f208cfee80ed6d0233e1a7dd2e108cf20129c64c233aeb6e30d108ce56fb666582337d1cd1dc408cd934445c002334cdbdc56c08acd4f5d393422b1df61ba8e08ac1c183d46c22af06d8c91e08ab68b33803822ac4440bf8b08aabacdf1c5022a997b52d7708aa126eff83022a7014f15ac08a96f9c47d7022a4812490a908a892c85c95822a1200f949108a7fe9e4cbac229eda5fea2708a76ff14381c229caaa9a3410886e6c396374221a90f380e5088663164219822188d3e6e960885e4e8aec9422169f84739508856c3863e042214c7b76bc30884f900af164221305bf7cef08848b3a37fb4221159793bf7088422da7decc220fc2b373bf0883bfd33cafc220d5a3281be08832aa17dea8220bffe2ff1e0882d68f34ea4220ab9850fe60882876ae1f402209869e20a808823d1229a0c208866949fbd0821f75a47aa8208758aa91f20821b60ea50ec20865bf7bbd1082178ef5ace420856f63a3a90821269ff54d8208434e5891c0820f4a50c6ec20837356830b0820c5bcc03602082bd2be0bd0820996fb8a8c20821065065608806f34775042200cb06353c
def far:List (List Window):=arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:Taxed our6_11_3Last 206 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_11_3Last
def our6_11_3L:LastTax:=⟨our6_11_3Last,206,91,Pour6_11_3Last.valid,by decide+kernel⟩
def our6_11_3Go:GardenThird:=⟨our6_11_3,206,91,Pour6_11_3.valid,our6_11_3L,31461862361066496,by decide+kernel⟩
def our6_12_3:Trial:=⟨2501,18,7,4,[15,12,7]⟩
namespace Pour6_12_3
def home:List (List Window):=[[⟨16,17,600,640,577928056,1,1⟩,⟨18,101,680,4000,1438325238,4,1⟩,⟨102,205,4040,8160,3687201323,1,1⟩],[⟨13,124,480,4920,2232246188,4,1⟩,⟨125,205,4960,8160,5157503456,1,1⟩],[⟨8,90,280,3560,2442609058,4,1⟩,⟨91,205,3600,8160,6632122920,1,1⟩],[⟨2,48,231,1880,2565661080,4,1⟩,⟨49,205,1920,8160,8117864318,1,1⟩],[⟨3,190,297,7560,10910099207,5,1⟩,⟨191,205,7600,8160,9619422823,1,1⟩]] ++ arcRows 205 84 5 0x8fabdd43a8b823e8e86db4f408f9b7991da9023e4d93ab9f808d8b63d7e3442360dd9b9bd008d7b9cc3e78c235c2c665e8d08d690e2d84f023585fa7050b08d5a02f941e42354a6d635e708d4b47ce4bcc2351021b2fc308d3cdd46f8ec234d719bd93408b2ec3f80e5c22c9f57ca76b08b20fc70535022c68de080fc08b13873813a822c33ae89c4108b0664d08fa422bffcb4589c08af995b3557822bcd36111cc08aed1a51816c22b9bf09ec6708ae0f312e09422b6bfc79a6e08ad52054f16422b3d5b016b108ac9a269bccc22b100d65598088be799681b0222e4149e9a2088b3a6122bac222b971699c2088a928038cd022290243e7530889eff7f514c22255487be040889091b7a2402222f9938857088874fde598c2220b398a09e0887e61d30a3c221e82899d9908875c7514274221c66516f150886d7ff3de18221a5ed2494a088658b3066c822186be4686e0885de851ccc822168d54a8a90885696726a2c2214c2e2eeff0884f9475448022130c4060c808848e0fe861c2211690d68ee0883df2362fd4220ec1b2f780088382d7223a4220d59788a0e08232afceecf8208c02b93d1e0822d76c9e964208abcc71164082287f72fa34208986d7469e08223c661897c20885fffab4f0821f47aa279020874734258f0821afed55b242085ba6acd6f0821509cc564c2084cd29359808211697570c02083e9dd198c0880dedcd19d022030ee7d16b
def far:List (List Window):=arcBlanks 116 (arcRows 116 12 37 0x82423c2d2b3c2090172d55f30823e83c72184208f2c597e5e0823ae5947ff4208e48151edf0823761a6cf4c208d6a62dc6208233f80160b0208c9341a63308230a89807f8208bc2ac609f) 37 0
theorem valid:Taxed our6_12_3 205 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_12_3
def our6_12_3Last:Trial:=⟨1500,23,10,9,[]⟩
namespace Pour6_12_3Last
def home:List (List Window):=[[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,205,2800,8160,2855647919,1,1⟩],[⟨2,124,4920,4920,1730531717,4,1⟩,⟨125,205,4960,8160,3997951085,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,205,7400,8160,5148404948,1,1⟩]] ++ arcRows 205 86 3 0x939b23a7d48c24e4bd64c8960918adb0747742460b50701480917ae0e8eaf8245cc06155940916b360871682458290f648708f590efc6e4c23d463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08f2d3708a4b023c98bf0a63f08f1f3d1a32c8234617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408cde41887b7423360dad3c3308ad241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d7908a7ae494edd0221d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742088ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far:List (List Window):=arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:Taxed our6_12_3Last 205 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_12_3Last
def our6_12_3L:LastTax:=⟨our6_12_3Last,205,91,Pour6_12_3Last.valid,by decide+kernel⟩
def our6_12_3Go:GardenThird:=⟨our6_12_3,205,91,Pour6_12_3.valid,our6_12_3L,28056253603229952,by decide+kernel⟩
def our6_13_3:Trial:=⟨2492,19,7,4,[14,11,6]⟩
namespace Pour6_13_3
def home:List (List Window):=[[⟨15,17,560,640,576887786,1,1⟩,⟨18,132,680,5240,1643085764,4,1⟩,⟨133,204,5280,8120,3671537968,1,1⟩],[⟨12,122,440,4840,2210051883,4,1⟩,⟨123,204,4880,8120,5135601417,1,1⟩],[⟨7,84,240,3320,2354757193,4,1⟩,⟨85,204,3360,8120,6603956337,1,1⟩],[⟨2,85,231,3360,3418107070,4,1⟩,⟨86,204,3400,8120,8083373774,1,1⟩]] ++ arcRows 204 85 4 0x23ea6b51f03f08fa17d7d7b1423e6583e008908d9157cd91b823625885087408d817fe16554235e6c52b20e08d6ed4e7f1142359cf0db36e08d5fb73dcf002356118447a208d50e8c4956c235267daee6a08d426a19bb40234ed2385c5108b343bd5567822cb50c1e17b08b265e89b72422c7e39b4e8c08b18d2c2f33822c48ae6d57c08b0b990660a022c146c4e5ac08afeb1d1fb0822be1754027708af21d9bb20422bafcb0937c08ae5dcd09bf022b7f6f4ad8508ad9efd4094c22b50637d2fc08ace56fe739c22b22a8eaa8a088c3129c4200222f640aaa59088b822ec5cf8222cb2b9b63f088ad881e89c4222a16a5aeb4088a3425184b422278fd3ee69088949dacec782223f8dbc7c40888b3e0fda282221ab62c7b80888231db436c221f72be35910887978da7f2c221d4edd37850887112ba6788221b3fa6cfb108868ff050d14221944f8b5a4088613d1ccc0822175ea6067908859cc36b42422158c75c7cb08852ab54357c2213ce213a930884bd93c08f822122351fc57088455472515c220f6ace6af40883ac35bc6a0220dfb5d29c008235293ddfc8208c9d9ab9760822fd4a8b844208b50e761ea0822ac2e85dd8208a148831a908225f0d67aec2088e7a443d2082215acfa76c2087c9422be50821cfca99d0c2086b845adab08216d07187e020853cac08c6082131f9713302084559a0a440820f965aca90220377a6e3c80880c2e4b74e42202a11f8923
def far:List (List Window):=arcBlanks 116 (arcRows 116 13 36 0x20908adbe4aa082404c2cf860208f9cdd39470823ca14ad240208eb56c5a200823910aa76e0208dd48dba51082359a56be7c208cfa423f76082323e4bac28208c2686f0190822efc7517a0208b54f0043c) 36 0
theorem valid:Taxed our6_13_3 204 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_13_3
def our6_13_3Last:Trial:=⟨1500,24,10,8,[]⟩
namespace Pour6_13_3Last
def home:List (List Window):=[[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,204,3160,8120,2848637971,1,1⟩],[⟨2,130,5160,5160,1772354870,5,1⟩,⟨131,204,5200,8120,3988105816,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,204,7600,8120,5135649227,1,1⟩]] ++ arcRows 204 86 3 0x9199183732a024643d75b8c709188e6dc0b5c24603ad79e92091790375ccf4245c4bce5b7208f696ec093cc23d7babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08f39fdd0a4f023ccb5e2d10908f2bc5971418234932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ce98121a9c42338d4f83f9a08add3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8229fb5258e2d0887a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208825da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our6_13_3Last 204 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_13_3Last
def our6_13_3L:LastTax:=⟨our6_13_3Last,204,91,Pour6_13_3Last.valid,by decide+kernel⟩
def our6_13_3Go:GardenThird:=⟨our6_13_3,204,91,Pour6_13_3.valid,our6_13_3L,24650644845393408,by decide+kernel⟩
def our6_14_3:Trial:=⟨2483,20,7,4,[13,10,5]⟩
namespace Pour6_14_3
def home:List (List Window):=[[⟨14,17,520,640,575845637,1,1⟩,⟨18,159,680,6320,1801169617,4,1⟩,⟨160,203,6360,8080,3655873036,1,1⟩],[⟨11,120,400,4760,2187766900,4,1⟩,⟨121,203,4800,8080,5113697206,1,1⟩],[⟨6,70,200,2760,2295783391,4,1⟩,⟨71,203,2800,8080,6575787009,1,1⟩],[⟨2,115,231,4560,3976867055,5,1⟩,⟨116,203,4600,8080,8048879934,1,1⟩]] ++ arcRows 203 85 4 0x23e9df50fe7808d9f593cc5f02365d215d28d08d8f4aa9d3182361d8129a5208d7f894ed038235df173211008d6cf831a1a823595a8eeb1c08d5defdb77242355a2494ecd08d4f362ce1782351fdc17fe508d40cbc3d52822ce6d1e523608b32b138e4f022caf085350408b24e71edd5022c7881a181508b176e0250e822c433ff4ca008b0a4669133022c0f455619508afd70d19eec22bdc93afa5d08af0edb2653c22bab2cc9f5b08ae4bd79015c22b7b124871908ad8e0894d2822b4c45a570308acd573c51342231ec82da61088c221df0af8222f29afae02088b740b10234222c7beeded8088acb3e2a65c2229e34a7982088a27b936b5422275fc8087e08893e93ae0d82223cd49a6c90888a95d19084222182cdf7c5088819553fbbc221f4d07a55608878e78e7608221d2be6188a088708c2ef500221b1f509ec30886882c0c9882219272544e008860caa7bbdc22174337892c08859631a7b642215734ee07a088524b1c54c82213b7250b830884b8176251822120e643add0884504ae86b4220f590f2f000883a7feb3d50220deb5dacb008234ec991a88208c8f41974f0822f9e6bf684208b441c273f0822a92b3ea84208a0933816108225c64f4cac2088ddb001860822135a013382087c099aaac0821cdc8219582086b0d5e2c208216b7376430208536e4df9b082130a88e3bc208450d69eca0820f8540cf98208373da6b300880c20f754c822029e3fb16b
def far:List (List Window):=arcBlanks 115 (arcRows 115 12 37 0x8241ac70f680208ff45a60a90823dfcd6ce54208f0baf1d410823a671d4278208e297eca7908236eb573c90208d4dcc680008233898983bc208c789745990823041a97a84208ba9daaeae) 37 0
theorem valid:Taxed our6_14_3 203 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_14_3
def our6_14_3Last:Trial:=⟨1500,25,10,7,[]⟩
namespace Pour6_14_3Last
def home:List (List Window):=[[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,203,3520,8080,2841610814,1,1⟩],[⟨2,135,5360,5360,3231371857,1,1⟩,⟨136,203,5400,8080,3978236732,1,1⟩],[⟨2,195,7760,7760,5019462652,5,1⟩,⟨196,203,7800,8080,5122863343,1,1⟩]] ++ arcRows 203 86 3 0x91970cc27a0c2463bd85bcf909186f2ad7fa0245fc0a77e8508f7726000de423dbd73accaf08f67a776aca023d74c6d2c9f08f55b1c9221c23d39167bb8508f46ed4c62d023cfea39e52e08f3878865ef8234c570f988108d2a542502202348d813d96c08d1c80d2736823456d70b41608d0eff34ddbc2342174f2daf08d01cfee2dcc233ed5d7327e08cf4f39bc3dc233ba92f809708ce86ad6172822b8917d8eae08adc3630483c22b58ee56e3908ad056379ee422b2a189a80008ac4cb72ef9822afc98b120608ab99661e3ec22ad07089d6d08aaeb77c1fd422aa5a1f1ac808aa42f303cc822a7c2e8f2d208a99fde2923422a5417dd14408a9023ebc0ac22a1da3f7d9808a82ceafcbb8229f927b037708879dab933a0221d604723dc088713d1a374c221b43ad3a9c08868f5edf45c22193cb1433f08861053835b422174b50e4be088596ae1421422156f824ab90885226b0cd002213a932c2060884b3847def02211f8450d28088449f1983c022105c8f63b70883e5a6209e4220ed5d90f0f08834d4d1b878220c87e5788f0882f7e229a44220b3c114dd40882a75c4a280220a0398312808225b9d1e9dc2088ddf207340822147ea79802087ca759e800821d1d1f3e182086c85334260821935db6d182085d68eb263082158dcd6780208490781ffd08210afa155542083ca9073ed0820db0f08d8c208310b2f7ad0820adee150082082610b43df082083198c3442201b97e3481
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our6_14_3Last 203 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_14_3Last
def our6_14_3L:LastTax:=⟨our6_14_3Last,203,91,Pour6_14_3Last.valid,by decide+kernel⟩
def our6_14_3Go:GardenThird:=⟨our6_14_3,203,91,Pour6_14_3.valid,our6_14_3L,21245036087556864,by decide+kernel⟩
def our6_5_4:Trial:=⟨2515,11,8,4,[19,14,8]⟩
namespace Pour6_5_4
def home:List (List Window):=[[⟨20,51,760,2000,1020657713,4,1⟩,⟨52,212,2040,8440,3760388634,1,1⟩],[⟨15,99,560,3920,1998240290,4,1⟩,⟨100,212,3960,8440,5259964927,1,1⟩],[⟨9,89,320,3520,2435611735,4,1⟩,⟨90,212,3560,8440,6764183695,1,1⟩],[⟨2,45,231,1760,2490379623,4,1⟩,⟨46,212,1800,8440,8280085648,1,1⟩],[⟨3,169,297,6720,10306599042,5,1⟩,⟨170,212,6760,8440,9812558270,1,1⟩]] ++ arcRows 212 83 5 0x246c74905652091a9597fde2024683d4cb12508f98a56f9bcc23e41a92ebf208f8843dc078823df3d70b72d08f750800808423db4bc2d40608f656af7183823d76ef5d5bd08d5621bf38f02353a73065a108d472cf0f0a8234ff497db6c08d388d1ed5a4234c575023a408d2a42d5984c2348cf7ba20d08d1c4e9b845c23455d3b0fa008d0eb0efee9c22c200ad534308b016a4a8c4022beb9ef548008af47b1ab02c22bb891bc73a08ae7e3c66a3422b86e4aef3e08adba4a9833822b569925a7108acfbe1450e022b27b04901108ac4304a5a2422afa2b0b34c08ab8fb80c58c22ace0a2172c08aae1fdc881022aa34dfc196088a39d704b6822266a14064108894be2472942223fa76ff6a0888b2b724e282221a0b8514308881f020f264221f5cc9dd43088790be8d838221d2e95bb90088707e6128fc221b15fd1bd30886846faef9c221912d6fbde0886064fb97ec221724eeafa708858d776ab7822154c0236c8088519d46bda0221387c05c7f0884ab5057e242211d7c6a0ec0883f7cf31130220f1ec42397088398c092f5c220dabe4f3ed08833e560e198220c4b4683c60882e8661da48208afc34cf55082296c014bac2089bdddb5570822492b60e0820888f4e0e310821ff66d5a6420876f6efcdd0821b9280c2c42085d99e0b24082157b3643882084e6cacb3808211c58f0adc2203fe63baf00880e364c65d822031eb732ea
def far:List (List Window):=arcBlanks 120 (arcRows 120 12 36 0x82421f2df26820900d8ad7700823e540ebca0208f1e368ed70823aa48f2854208e35cb7a800823710b5f488208d54496fa808233987ab628208c79ac4cff082303bc46f60208ba5eb9c35) 36 0
theorem valid:Taxed our6_5_4 212 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_5_4
def our6_5_4Last:Trial:=⟨1500,16,11,11,[]⟩
namespace Pour6_5_4Last
def home:List (List Window):=[[⟨1,68,2680,2680,912027825,4,1⟩,⟨69,212,2720,8440,2904246135,1,1⟩],[⟨2,126,5000,5000,1744581378,4,1⟩,⟨127,212,5040,8440,4066215656,1,1⟩]] ++ arcRows 212 86 2 0x99a0f356117425e621f74d060979030fb89102561fbb211a80957fc15a72c8255dea32389d0956cb4e56eec24d935400cf80935d0a14c61824d5550e43820914db382bec824518a01d5350913eb1dc14a0244dd44582440913005ca01d4244a3403246808f21aff20c3823c6a963a10f08f13b0f5c8f023c3348ed8eb08f060972951823bfd5ab948d08ef8ba014120233c8cdf6d6008cebc335acb423395a4eb26308cdf259e4fc823363e1c47c208cd2e1c3ad6023333869805708cc6f827ab8423304955efce08cbb6944caf422ad70ff33f208ab0358d380822aaaf80b34b08aa55d69ac9822a804f34ede08a9ae138194822a5716d044c08a8cb36c279422a1f8cb6fc208a8329a4253c229fa1b5720308a79fac7f22c229d615facad08a7126fcc23c229b37d0d95008a68ae524b9022192509db140886090bede8822172904ab6808858ce1aa974221543b30c73088516619fc5c221374fcf5570884a584659bc2211bcbeaab608843a3f61ae422101ac6746a0883d48426910220da40ec4c008833be97eb28220c4075ad2c0882e59c39858220af18903d80882946b645542209b6cc1bc8088248340179c22088fa258b4088200ca648e420877b4972b80821bdf8b2390208678d33def08217f7d489582085871f3c8a08212b9bc3e8c208446c0c50a0820f89f7148c2083816eddeb0820c8d61cc382082c7fa5dee08209bc3f13d42202184ed0b3088070d9ff4082200ce08b03f
def far:List (List Window):=arcBlanks 117 (arcRows 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350882175a2fa8c220806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid:Taxed our6_5_4Last 212 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_5_4Last
def our6_5_4L:LastTax:=⟨our6_5_4Last,212,90,Pour6_5_4Last.valid,by decide+kernel⟩
def our6_5_4Go:GardenThird:=⟨our6_5_4,212,90,Pour6_5_4.valid,our6_5_4L,34867471118903040,by decide+kernel⟩
def our6_6_4:Trial:=⟨2477,12,8,4,[18,13,7]⟩
namespace Pour6_6_4
def home:List (List Window):=[[⟨19,50,720,1960,1002776882,4,1⟩,⟨51,211,2000,8400,3723051937,1,1⟩],[⟨14,99,520,3920,1983137324,4,1⟩,⟨100,211,3960,8400,5207830334,1,1⟩],[⟨8,84,280,3320,2347702399,5,1⟩,⟨85,211,3360,8400,6697311309,1,1⟩],[⟨2,72,231,2840,3133503515,4,1⟩,⟨73,211,2880,8400,8198502860,1,1⟩],[⟨3,182,297,7240,10623177610,5,1⟩,⟨183,211,7280,8400,9716279548,1,1⟩]] ++ arcRows 211 83 5 0x246bcd3fd4f0091a6c8448e1823e79bf71ffb08f962bdcd50823e37f16bda208f85e16c090823dea930840208f72c227a31823dabd0e675408f633b0beacc23d6e5ac8a6808d54073fa73023532331d75608d45275bef74234f75c3e9c308d369bf47068234bdd86f5b208d286597005423485a9daa7608d1a84cb221c2344ed29113608d0cfa11757022c19548664608affc5e310b422be5318ec8908af2e8b0c12422bb26b5b9e408ae662e22d2c22b810377ba908ada34d4d41822b50fb431ac08ace5edae59822b2253ede8308ac2e139ea7822af50e72b3008ab7bc29374c22ac92b8fc4508aacefd020682229eabbf61a088a27c43e53022262644e16008893b5e0a6f02223ba1df5890888a30d50b28222163bca3eb0888102c8e12c221f2313a43f088782b7821c4221cf80df8b00886faa7dc808221ae28dd016088677f4f07b82218e26b3dca0885fa935d0f82216f772c28608858274a8fa422152163a25308850f86d180022135fee04500884a1b3cb6d82211b2b0dad60883ef946cc2c220eff1626e9088391238b2a8220d8ea7ae7808833753bf3d4220c306eb7450882e1fbecb7c208ae3b8e347082290ebd08302089a7b5b745082243eb40bc020887b73a78e0821fab97593820875ddd5d240821b50c65c302085cb9e230308215475c063c2084dadd20e80821199faa6682083f486fb860880e12fa548c220316eae135
def far:List (List Window):=arcBlanks 119 (arcRows 119 12 36 0x82416ee4bf7c208fe2ad54b00823dad595408208ef5b4cb550823a07246c34208e0f936e01082367c4ec760208d30499553082330cd215c0208c57d3aa630822fb89791e4208b8629c8cb) 36 0
theorem valid:Taxed our6_6_4 211 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_6_4
def our6_6_4Last:Trial:=⟨1500,17,11,10,[]⟩
namespace Pour6_6_4Last
def home:List (List Window):=[[⟨1,77,3040,3040,971243980,4,1⟩,⟨78,211,3080,8400,2897353194,1,1⟩],[⟨2,132,5240,5240,1786083768,5,1⟩,⟨133,211,5280,8400,4056532288,1,1⟩],[⟨2,195,7760,7760,5019462652,4,1⟩,⟨196,211,7800,8400,5224318200,1,1⟩]] ++ arcRows 211 85 3 0x25e7bcec8a6f0959693c7d42c2563921461d0095861166858c24df7bc7784409375e18e7a8424dabeeb7c10093632671c15824d6d9832ee309153ba94d1e424530907f07009144a2c311a4244f4da503ed09135dfa7d04823cba784cb0f08f2771eabf2423c816d0b95308f195a2fb9b023c49bb144e308f0b991683e823c1364dd4b708efe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008cd802dd37f823347d02226208ccbfba19da02331866e024708cc04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018229e5ee12a5c08a750bb5c970229c2ca3464208a6c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30220919678b7b088222338bac42207fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far:List (List Window):=arcBlanks 117 (arcRows 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350822175a2fa8c208806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid:Taxed our6_6_4Last 211 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour6_6_4Last
def our6_6_4L:LastTax:=⟨our6_6_4Last,211,90,Pour6_6_4Last.valid,by decide+kernel⟩
def our6_6_4Go:GardenThird:=⟨our6_6_4,211,90,Pour6_6_4.valid,our6_6_4L,31461862361066496,by decide+kernel⟩
def our6Next:ℕ→ℕ→GardenThird
 | 11,3=>our6_11_3Go
 | 12,3=>our6_12_3Go
 | 13,3=>our6_13_3Go
 | 14,3=>our6_14_3Go
 | 5,4=>our6_5_4Go
 | 6,4=>our6_6_4Go
 | _,_=>tinyGardenThird
theorem garden4_6:GardenFour 6 4:=by
 refine⟨our6,217,94,13622601056210688,our6Next,
  ⟨by decide,by decide,Biv.reduced_4_6⟩,Pour6.valid,?_⟩
 decide+kernel
end Aster71.Tests
end
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
namespace Aster71.Biv
def reduced_4_7_data:List SlopeStep:=[⟨1396372,20698,8998,16025,86,174,2,1,32174343,9518319789488868,38⟩,⟨1961355,18468,9696,14464,74,178,2,1,33264370,9983549987182277,38⟩]
theorem reduced_4_7:Contact.TwinPlan 7 4 9440000000000000 218 94:=
 slopeTest.sound (xs:=reduced_4_7_data) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our7:Trial:=⟨2480,7,4,5,[35,33,30,27,24,19,13,6]⟩
namespace Pour7
def home:List (List Window):=[
 [⟨36,44,1400,1720,940172379,1,1⟩,⟨45,218,1760,8680,3786877295,1,1⟩],
 [⟨34,112,1320,4440,2111705660,4,1⟩,⟨113,218,4480,8680,5297240868,1,1⟩],
 [⟨31,60,1200,2360,1982104643,5,1⟩,⟨61,218,2400,8680,6812676430,1,1⟩],
 [⟨28,51,1080,2000,2234332768,4,1⟩,⟨52,218,2040,8680,8340430614,1,1⟩],
 [⟨25,87,960,3440,3466591817,5,1⟩,⟨88,218,3480,8680,9885577337,1,1⟩],
 [⟨20,58,760,2280,3265278557,5,1⟩,⟨59,218,2320,8680,11452391134,1,1⟩],
 [⟨14,40,520,1560,3294708583,4,1⟩,⟨41,218,1600,8680,13044744710,1,1⟩],
 [⟨7,23,495,880,3085986957,4,1⟩,⟨24,218,920,8680,14666249969,1,1⟩],
 [⟨4,64,561,2520,10179349919,4,1⟩,⟨65,218,2560,8680,16320314327,1,1⟩],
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
 [⟨29,218,8680,8680,366434039605,1,1⟩],
 [⟨29,218,8680,8680,374088122039,1,1⟩],
 [⟨29,218,8680,8680,381818801799,1,1⟩],
 [⟨30,218,8680,8680,389625789062,9,1⟩],
 [⟨30,218,8680,8680,397508790394,10,1⟩],
 [⟨30,218,8680,8680,405467508844,10,1⟩],
 [⟨31,218,8680,8680,413501644029,11,14⟩],
 [⟨31,218,8680,8680,421610892225,12,15⟩],
 [⟨31,218,8680,8680,429794946436,12,17⟩],
 [⟨32,218,8680,8680,438053496475,13,19⟩]]
def far:List (List Window):=arcBlanks 122 (arcRows 122 10 35 0x883cf7620da8220ec7253f850883948e2a6b8220ddf129a2208835b6caa4a8220cfe182c1b088324108c8d8220c242f81610882ee77a4aec220b514d8f07) 35 0
theorem valid:Trimmed our7 218 94:=
 trimTest.sound (M:=home) (N:=far) Kq
end Pour7
def our7_11_3:Trial:=⟨2473,18,7,5,[16,12,7]⟩
namespace Pour7_11_3
def home:List (List Window):=[[⟨17,62,640,2440,1117579262,4,1⟩,⟨63,207,2480,8240,3684453231,1,1⟩],[⟨13,120,480,4760,2183374634,4,1⟩,⟨121,207,4800,8240,5153774731,1,1⟩],[⟨8,85,280,3360,2359877611,4,1⟩,⟨86,207,3400,8240,6627598858,1,1⟩],[⟨2,45,231,1760,2469613365,4,1⟩,⟨46,207,1800,8240,8112798140,1,1⟩],[⟨3,207,4268,8240,9590148632,4,1⟩]] ++ arcRows 207 84 5 0x8faf7c434a6423e9ca77185108f9eeb252d2c23e5b00cf32508f8ea91e1bc02361a97e6cc508d7eb6dbe558235cec97893608d6bfa310584235915895eb708d5cc64f9a94235552b0cad208d4de393a1d82351a43507a508d3f52976a44234e0a3bfcb608d3113efc80422ca84ea25de08b23282ba8d822c71462766108b158fd397e822c3b8c637a208b084b692eb022c07234e2ae08afb5b666fe022bd40cbf3ec08aeec03d08dc22ba24a6b7ea08ae27a5575b022b71dde104208ad68a0e02d822b42c882f4208acaefb9a76422b150b848f108abfab9eb148222e8a7e37b5088b4bdf53c4c222bd9e612b2088aa26e56ba822293ef7b3940889fe6855c8c22258add8002088916007404022232a77a8990888808f841402220df53a3190887f06da2af0221ea964770708876596a5590221c889587cf0886e00456cb4221a7cc97cf008865fae2c03c221885d901350885e488ee8e42216a39154c508856e865b0a42214d5b2ae620884fd94b312c22131bee68f30884919e420a4221175e4fc3c0883e20781d98220ecc0c0d52088385240d578220d6198b92608232cc4909c8208c08e7d4460822d8c0acec8208ac14a509e082288e90bb7c208989f3cfd408223d06a737c208861f7d3180821f4da1c21c2087484723380821b01b0e9782085baec32a8082150acac4802084cd33ad9a0821168fa429c2083e9a011830880dec88758422030e8ba51e
def far:List (List Window):=arcBlanks 116 (arcRows 116 13 36 0x209082029104082402937f89c208f943c88c10823c7f3c4e3c208ead064d3508238ef8ab7f4208dcc647577082357a2e9fdc208cf2580bfc082321f249dac208c1ede3cb50822ede591f40208b51effb1b) 36 0
theorem valid:Taxed our7_11_3 207 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_11_3
def our7_11_3Last:Trial:=⟨1500,23,10,9,[]⟩
namespace Pour7_11_3Last
def home:List (List Window):=[[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,207,2800,8240,2869616692,1,1⟩],[⟨2,124,4920,4920,1730531717,4,1⟩,⟨125,207,4960,8240,4017570882,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,207,7400,8240,5173826795,1,1⟩]] ++ arcRows 207 86 3 0x939f3a7d124824e5bd40321c0918ec354029c2461a96399c60917e9bc76b34245da98594a20916ec4922e30245905afd1030915c6c29841c23d535780b7f08f4d53f9605423d179a2c0bb08f3e8daac58c23cdd25b87a008f3019ea491023ca3fcd10f908f21f960cf282346c2211aa608d142cb3537023435980607e08d06b482a718234006128a6008cf9916b22c0233cc7fe16fd08cecc4044a3c23399f6842b708ce04ce05f0823368c74e9d108ad42c8bde6c22b38f46650c08ac8638ce72c22b0a7fd5f9408abcf26281e022add6b8a4e708ab1d983c64422ab1b94e51508aa7195ed5e022a876ac6d5a08a9cb257a3c422a5e816d2af08a92a4c67e7422a270c1516108a8510bfb63c22a01d22500f08a7bee685580229ddf98910908873247b1e1c221bb82d67ac0886ab3130d342219a6e4c734088629a33c91c2217abbc4bd00885ad9c563182215c6aa101208853718f36802213f79b44380884c6131b7d022123e727b3e08845a81f00b822109b05a03a0883f4591e020220f0d1b8558088359a132d58220cb60e5034088302aa4dc40220b6448b2fb0882b0b7950e8220a2659e24b088263aa4cdc42208fbb801d808221b5befa6c2087e3b762f50821d79cd00742086dd84ce57082198329f0242085e81f7db108215cd6e7ee020849dd5514f08210df890c782083d53ddcd90820dd6ca05702083190659bb0820afbecdbd82082674e6a3f0820846e1ea182201bdec7616
def far:List (List Window):=arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:Taxed our7_11_3Last 207 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_11_3Last
def our7_11_3L:LastTax:=⟨our7_11_3Last,207,91,Pour7_11_3Last.valid,by decide+kernel⟩
def our7_11_3Go:GardenThird:=⟨our7_11_3,207,91,Pour7_11_3.valid,our7_11_3L,28056253603229952,by decide+kernel⟩
def our7_12_3:Trial:=⟨2464,19,7,5,[14,11,6]⟩
namespace Pour7_12_3
def home:List (List Window):=[[⟨15,15,560,560,537020510,1,1⟩,⟨16,61,600,2400,1106387815,4,1⟩,⟨62,206,2440,8200,3668814256,1,1⟩],[⟨12,118,440,4680,2161025065,4,1⟩,⟨119,206,4720,8200,5131906415,1,1⟩],[⟨7,80,240,3160,2284589291,4,1⟩,⟨81,206,3200,8200,6599475062,1,1⟩],[⟨2,83,231,3280,3358339433,4,1⟩,⟨84,206,3320,8200,8078359115,1,1⟩]] ++ arcRows 206 85 4 0x23eb530f3d2008fa505984a4423e734a0145908d94b30b38b4236329d3bb2708d84af611594235f32d5c59308d71d5a1280c235a8a0bb38408d628ebbb1ac2356c256fdfe08d53982376d823530ec96c9a08d44f275da2c234f6f89b18308d369e4af32822cbe4bd201608b289c352a7422c86e87921808b1aecc0c6b822c50d0b48d208b0d9073680422c1c068c97508b0087cb6ecc22be88beb40608af3d33f4b5c22bb662993ee08ae7733cb21822b858c3a94208adb6827b00022b560a4a97708acfb2599ac022b27de1764908ac4521fd61c222fb08bc92c088b947ba6848222cf8b1d187088ae935a5560222a565dc3a1088a4351fb8f02227c99555e5088957703b8bc22242c6fc2720888c01a130d42221d9a9995608882e0c93530221f9c0099e00887a1448dd78221d73645c30088719bcecfa0221b5fbc559c0886976e6e684221960e6ae8608861a4f53590221776b6ed590885a2530591c2215a0f472c208852f69b04882213df58c3d10884c17fcc2f02212318d9ff40884587d9e63c220f7660f69c0883aecc8a3c8220e0493070e0883549c794ec208ca4bb8a060822fed6c5dc0208b5639f3e00822ad4fecc6c208a1851ff7a08225fd520eb02088ea28d5570822162b9839c2087cac256eb0821d00fe6d082086b8feb65908216d27e8df020853ced6c6a082131fc7b6c42084557cd57d0820f956c91b02203775714e90880c2cdfa41022029f13aa5e
def far:List (List Window):=arcBlanks 116 (arcRows 116 13 36 0x20907dcfdc170824018a25140208f9024a4b90823c6f13c8a0208ea90a2d6408238dfd34378208dc8851e56082356aec7160208cee96939b08232105c3110208c1b3bcb000822ed00f3810208b4e6dc9ec) 36 0
theorem valid:Taxed our7_12_3 206 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_12_3
def our7_12_3Last:Trial:=⟨1500,24,10,8,[]⟩
namespace Pour7_12_3Last
def home:List (List Window):=[[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,206,3160,8200,2862640784,1,1⟩],[⟨2,130,5160,5160,1772354870,5,1⟩,⟨131,206,5200,8200,4007772716,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,206,7600,8200,5161130730,1,1⟩]] ++ arcRows 206 86 3 0x919d2f146f5824653d52efe30918ccf2f407424612f35a9700917cbe5971d0245d34f3bd4308f6cfd4e4d0c23d8975fd35c08f5abd93bd1c23d4cc7476b008f4bba4fd03823d115c8e41308f3d0862d55c23cd7388c80408f2ea879b5bc2349e5dee7b208d209b3da4d423466cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308cebadb8c34423395bed999608cdf4734771022b64d11170008ad336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244229ffa7932eb08a7b697fa89c221dbfc50e0708872aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0088261a7882a02088f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our7_12_3Last 206 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_12_3Last
def our7_12_3L:LastTax:=⟨our7_12_3Last,206,91,Pour7_12_3Last.valid,by decide+kernel⟩
def our7_12_3Go:GardenThird:=⟨our7_12_3,206,91,Pour7_12_3.valid,our7_12_3L,24650644845393408,by decide+kernel⟩
def our7_13_3:Trial:=⟨2454,20,7,5,[13,10,5]⟩
namespace Pour7_13_3
def home:List (List Window):=[[⟨14,15,520,560,536039339,1,1⟩,⟨16,96,600,3800,1389011426,4,1⟩,⟨97,205,3840,8160,3653173912,1,1⟩],[⟨11,116,400,4600,2138579498,4,1⟩,⟨117,205,4640,8160,5110036214,1,1⟩],[⟨6,67,200,2640,2232936143,4,1⟩,⟨68,205,2680,8160,6571348884,1,1⟩],[⟨2,113,231,4480,3919630630,4,1⟩,⟨114,205,4520,8160,8043917234,1,1⟩]] ++ arcRows 205 85 4 0x23eac5fecc7d08fa2dd1cfba02366ad6a1dc608d92a1b3e41c2362a8554ffa08d82b4a243a4235eb6ec18a508d6ff8df5140235a158a05fc08d60c74dc078235653191fdd08d51e5803a382352a4ad211008d4354149c64234f0a6cda7708b3513a3790c22cb847dbe0608b2724bfb32822c81303c41c08b1987f60bf822c4b6214cbf08b0c3dcc9f1022c16df6fc3108aff46c24a0c22be3aa3920708af2a34dfcd822bb1c43b9f708ae653ddeed422b812f1d55908ada58d6b47822b51ec5bc3108aceb29230ac22b23fd4745f088c3615e5ba0222f762fdd84088b8657bd8e0222cc1e64fa8088adbf1c54c4222a23022ab6088a36e60a06422279989546408894c29170dc222400ddb4d40888b5963bed42221b11521e9088824443d9f8221f764aa7440887982ffd414221d506e1f360887115476bfc221b3f6749ae08868faa7b9f022194314a39b0886132863a3c22175b4a13c508859bc1b2578221587cf693008852966b07d82213c85ea7af0884bc03f8c9c22121ca220b708845381f78f8220f64a3cfb50883aa960b444220df495bfef082350d2bdd3c208c9664b6850822fb738fa40208b497117350822aa4d3e058208a0cffb21308225d2d464c42088e036ef59082213d9341402087c21c1f2b0821ce0dfd6782086b191154f08216b94bebfc208537280f49082130ac059d0208450bb04460820f84588af42083738bf97c0880c1f906f0422029de2baa9
def far:List (List Window):=arcBlanks 115 (arcRows 115 13 36 0x20905e1253d10823f9de7e218208f727f826d0823bfc8f7b58208e8d67c74208238752efc88208daed011840823507d33a50208cd6b9c90c08231b47a4dd0208c05227d540822e7b1240c4208b3a038c7e) 36 0
theorem valid:Taxed our7_13_3 205 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_13_3
def our7_13_3Last:Trial:=⟨1500,25,10,7,[]⟩
namespace Pour7_13_3Last
def home:List (List Window):=[[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,205,3520,8160,2855647919,1,1⟩],[⟨2,135,5360,5360,3231371857,1,1⟩,⟨136,205,5400,8160,3997951085,1,1⟩],[⟨2,195,7760,7760,5019462652,5,1⟩,⟨196,205,7800,8160,5148404948,1,1⟩]] ++ arcRows 205 86 3 0x919b23a7d48c2464bd64c8960918adb0747742460b507014808f7ae0e8eaf823dcc061559408f6b3608716823d8290f648708f590efc6e4c23d463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08d2d3708a4b023498bf0a63f08d1f3d1a32c8234617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408ade41887b7422b60dad3c3308ad241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d790887ae494edd0221d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742088ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our7_13_3Last 205 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_13_3Last
def our7_13_3L:LastTax:=⟨our7_13_3Last,205,91,Pour7_13_3Last.valid,by decide+kernel⟩
def our7_13_3Go:GardenThird:=⟨our7_13_3,205,91,Pour7_13_3.valid,our7_13_3L,21245036087556864,by decide+kernel⟩
def our7_14_3:Trial:=⟨2445,21,7,5,[12,9,4]⟩
namespace Pour7_14_3
def home:List (List Window):=[[⟨13,15,480,560,534947039,1,1⟩,⟨16,125,600,4960,1583482067,4,1⟩,⟨126,204,5000,8120,3636789393,1,1⟩],[⟨10,112,360,4440,2096808057,4,1⟩,⟨113,204,4480,8120,5087127946,1,1⟩],[⟨5,52,165,2040,2158655587,4,1⟩,⟨53,204,2080,8120,6541893683,1,1⟩],[⟨2,139,231,5520,4345993717,4,1⟩,⟨140,204,5560,8120,8007858334,1,1⟩]] ++ arcRows 204 85 4 0x23ea39f9154c08da0b8c965a02366273d461908d90947dbde4236227de58fa08d80bdfdd3f0235e3c08246408d6e1813021c2359a006cd0e08d5efbddf4c02355e2dbe22208d502ee3e51423523993ab8308d41b1c3326822cea4551a5f08b338514efd822cb2345c0f108b25a96c819c22c7b689b7f908b181f572b0022c45e43802c08b0ae75b8b2022c11a93deec08afe01f9055422bdeb99b59c08af16fa7126c22bad171d2a708ae530d476d022b7cc36bb4808ad945e6595422b4dc006cde08acdaf3735d0223200e41484088c26d15a5ac222f3af3bb57088b77fc2f7a4222c8a3de59b088ace7718f5c2229eecd22cd088a2a44303bc222768a78c26088940afeb4342223d48558680888aae148024222187be20d108881a4bc382c221f4fd62a3d08878eec4fd98221d2cbd96bd088708bdfbf10221b1e5c76c8088687b9aead022192491a22f08860bd5d800c22173f3166c90885950616f0422156e0408ec0885233ad39402213b0c412690884b660cc7402212071c6e1008844e6096ee0220f52611e110883a63ef030c220de4193f1808234cea08e64208c87956f2f0822f7f320a48208b3c37078b0822a72f368c4208a0143f26308225a6c137502088d5e3daec0822116f9935c2087b91d811b0821cbf71fbd82086a9d458c9082169f0aaef020853123835208212f4ce94e020844bc349810820f7280081420836f94a1d10880c11a42d4022029ae1c2f6
def far:List (List Window):=arcBlanks 115 (arcRows 115 13 36 0x20905967b2090823f8b789cf0208f6df2c2920823bea99cec0208e88f9f6720823863b742c8208daa824fe808234f6de1ad4208cd28d4a4b08231a40cbebc208c011888e40822e6b3187b8208b361d7db7) 36 0
theorem valid:Taxed our7_14_3 204 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_14_3
def our7_14_3Last:Trial:=⟨1500,26,10,7,[]⟩
namespace Pour7_14_3Last
def home:List (List Window):=[[⟨1,96,3800,3800,1085733338,4,1⟩,⟨97,204,3840,8120,2848637971,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,204,7120,8120,3988105816,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,204,7960,8120,5135649227,1,1⟩]] ++ arcRows 204 86 3 0x9199183732a024643d75b8c708f88e6dc0b5c23e03ad79e9208f790375ccf423dc4bce5b7208f696ec093cc23d7babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08d39fdd0a4f0234cb5e2d10908d2bc5971418234932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ae98121a9c422b8d4f83f9a08add3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8221fb5258e2d0887a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208225da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far:List (List Window):=arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:Taxed our7_14_3Last 204 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_14_3Last
def our7_14_3L:LastTax:=⟨our7_14_3Last,204,91,Pour7_14_3Last.valid,by decide+kernel⟩
def our7_14_3Go:GardenThird:=⟨our7_14_3,204,91,Pour7_14_3.valid,our7_14_3L,17839427329720320,by decide+kernel⟩
def our7_5_4:Trial:=⟨2477,12,8,5,[18,13,7]⟩
namespace Pour7_5_4
def home:List (List Window):=[[⟨19,48,720,1880,982170272,4,1⟩,⟨49,213,1920,8480,3740736898,1,1⟩],[⟨14,93,520,3680,1921579617,4,1⟩,⟨94,213,3720,8480,5232607105,1,1⟩],[⟨8,79,280,3120,2276071738,4,1⟩,⟨80,213,3160,8480,6729287035,1,1⟩],[⟨2,71,231,2800,3111430577,4,1⟩,⟨72,213,2840,8480,8237852713,1,1⟩],[⟨3,181,297,7200,10593400925,4,1⟩,⟨182,213,7240,8480,9763235797,1,1⟩]] ++ arcRows 213 83 5 0x246ccc8bd346091aaae7b1d7424688fd8031a08f99e4f3af6023e467d2d66708f896e7c1a7c23df857ad8a308f761e225da823db8ed2ca3808f666d799d7023d7ad3051ca08d57113561a42353e0ba356708d4809ee35cc23502995eeec08d3958374408234c87e792c508d2afc9de89c2348fbd1b2df08d1cf7a93520234585753d1808d0f49d9604422c224f1548808b01f3a71f7022beda6324c808af4f582e66c22bba5e5ae4508ae84fd4092022b887918a7a08adc02f7ba6c22b57f7ca6c608ad00f3fe27c22b28db9f45d08ac474f1c62022afb2590b8708ab93444777822aced65c02e08aae4d5f0768222a3ee7a564088a3c0566da0222672611ffb08894da7c54c82224006025ad0888b3e8d32442221a467191608881faa69c0c221f5e689699088790e840f88221d2e4f7d620887079bfe854221b13fdceb9088683bce897022190f4b621b0886053f8d04c22172004697e08858c155bf98221545e7c17f0885182c35250221380a50a110884a96de6ca02211cfda86140883f614eb294220f17896013088396e067738220da42a2aa408833c5bcb394220c433b13f00882e65d9fdd0208af4082699082294b52fd982089b5bee6a708224729c22bc2088876b4b5d0821fd79de6c4208767f4f15c0821b75aa4a0c2085d365e0ac08215638552c42084e133b2b208211b0aa01802203f9906e670880e24b4feb422031ac59711
def far:List (List Window):=arcBlanks 119 (arcRows 119 12 36 0x82416ee4bf7c208fe2ad54b00823dad595408208ef5b4cb550823a07246c34208e0f936e01082367c4ec760208d30499553082330cd215c0208c57d3aa630822fb89791e4208b8629c8cb) 36 0
theorem valid:Taxed our7_5_4 213 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_5_4
def our7_5_4Last:Trial:=⟨1500,17,11,10,[]⟩
namespace Pour7_5_4Last
def home:List (List Window):=[[⟨1,77,3040,3040,971243980,4,1⟩,⟨78,213,3080,8480,2911122838,1,1⟩],[⟨2,132,5240,5240,1786083768,5,1⟩,⟨133,213,5280,8480,4075876556,1,1⟩],[⟨2,195,7760,7760,5019462652,4,1⟩,⟨196,213,7800,8480,5249391147,1,1⟩]] ++ arcRows 213 85 3 0x25e8bcbdac6c0959a7befa20025648668ba3d09589cc27b0a024e064e53cca09379700179dc24db9b86d39409366838d3ee824d7ab86e71a09156eddc44c82453d0b9384109147ad4ae3a824500b48e1e409138c283ce5023cc5b601fa208f2a2e2e223023c8c128412208f1bf0ed300823c53cc99b0308f0e0b603a5023c1ce6b750a08f007e222794233e7633f4ff08cf349c92694233b344805a908ce66ee64128233808cb391808cd9ee04dabc2334f3dfa55c08ccdc7aa16782331f5a5ba8508cc1fc541fb822af0e3c109008ab68c794f6822ac3dbf2ba208aab7887266822a98449348008aa0c0e1146022a6e1f1a2cc08a9665df001022a35278b04408a8873a5505822a0ed0f738e08a7f0bb2a800229e9e8249fb08a75ff455ccc229c66da7fbd08a6d4e7852a4229a461c01d108864f94f137822183c44635b0885cffb17f4422164949adbe088556166919422146d18f0460884e1e0e0cb02212a79482a8088473518d3942210f891eba708840a5bfb56c220f5fd75c1508836c168a06c220cfb27301e088312cd22064220ba075325b0882beb6a0e2c220a5a53facc08826fb3c5c7c220928372a260882259d4a1fc2208096f78020821e0426f1a42086fd24a2f508219f676b7602086024f0068082162c3cb4542084b1bd8ac60821126dad81c2083e520ecfd0820e0f12b34020832565fe8a0820b27115ae02082709a6c92082086677bbf02201c47ed590
def far:List (List Window):=arcBlanks 117 (arcRows 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350822175a2fa8c208806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid:Taxed our7_5_4Last 213 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_5_4Last
def our7_5_4L:LastTax:=⟨our7_5_4Last,213,90,Pour7_5_4Last.valid,by decide+kernel⟩
def our7_5_4Go:GardenThird:=⟨our7_5_4,213,90,Pour7_5_4.valid,our7_5_4L,31461862361066496,by decide+kernel⟩
def our7_6_4:Trial:=⟨2439,13,8,5,[17,12,6]⟩
namespace Pour7_6_4
def home:List (List Window):=[[⟨18,48,680,1880,974812351,4,1⟩,⟨49,212,1920,8440,3703960195,1,1⟩],[⟨13,93,480,3680,1907220033,4,1⟩,⟨94,212,3720,8440,5181254316,1,1⟩],[⟨7,73,240,2880,2170780262,5,1⟩,⟨74,212,2920,8440,6663416995,1,1⟩],[⟨2,94,231,3720,3559494916,4,1⟩,⟨95,212,3760,8440,8157491864,1,1⟩],[⟨3,194,297,7720,10894071307,4,1⟩,⟨195,212,7760,8440,9668397652,1,1⟩]] ++ arcRows 212 83 5 0x246c252cf25b091a81d05659023e7ee739dca08f976b24b01023e3cc47601a08f870bce14e423def22caf4808f73dc0cfe8c23db010e0f8e08f64414873f8235724d452b108d54fa661e3423535da67de908d4607ff8b4c234fabaa4d4008d376aa8f4c8234c0f041acc08d2922f0d544234887d6c21708d1b315f6d7c234516437f1d08b0d9676368c22c1ba69c83408b0052af3dfc22be746721f908af3667c685822bb4456ec6508ae6d24695fc22b82a5227d908ada966ca57022b5266f30df08aceb3424d8022b238c1711308ac3290ec8c022af6159038008ab7f80b4ac422aca0424a5608aad206136802229f58573bd088a2a2280b9422262f4555d008893d4fdc6702223c0b6522e0888a46a42cf02221681645b6088810ff0e124221f25589f580887830a2d168221cf86924910886fa8581c58221ae12ad22f0886776893f842218df7691bb0885f9a838f242216f319beb6088581362e40c22151bd4775808850e00a6fd022135957b52808849ff1cabc02211ab432ba50883edf626c44220ef84844cf08838f5dcb8ac220d87534f4e0883357240af8220c28c2ecb40882e00a78874208adbe4cf8108228ef62804420899fe8253e082241fcffc6c208873da85fa0821f8dded688208756a51a760821b34e7034c2085c59ab19808215306f12b82084d57343630821185bb51ac2083efd945cc0880e01e9d1502203131719f6
def far:List (List Window):=arcBlanks 119 (arcRows 119 13 35 0x20904a9312d30823f46f8e76c208f5a9f3c520823b94daf72c208e71852ae208237fe2adb18208d8f4758960823482eb227c208cb3e47d7c08231230ea434208bdf5735460822dde7703a4208b0ce81aae) 35 0
theorem valid:Taxed our7_6_4 212 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_6_4
def our7_6_4Last:Trial:=⟨1500,18,11,9,[]⟩
namespace Pour7_6_4Last
def home:List (List Window):=[[⟨1,85,3360,3360,1021010246,4,1⟩,⟨86,212,3400,8440,2904246135,1,1⟩],[⟨2,137,5440,5440,1819964708,5,1⟩,⟨138,212,5480,8440,4066215656,1,1⟩],[⟨2,200,7960,7960,5084322439,5,1⟩,⟨201,212,8000,8440,5236868897,1,1⟩]] ++ arcRows 212 85 3 0x25683cd5845d0959887dd341825640c3ee24409387eec846a024dff0569cb209377a8c8e27424db2d395bbb09164d50033e02457428531860915554390e0824536ce0afb209146280754d4244fac77052808f375116091023cc0172807508f28d00c91a023c86bfc830e08f1aa58e843c23c4ec3d723c08f0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ce5693ac98c2337c96793f208cd8f8711f082334b870eb5808ccce1a6015c2331be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c229e7eb1fc8b08a75857eb2b4229c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20220920d005e7088223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our7_6_4Last 212 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_6_4Last
def our7_6_4L:LastTax:=⟨our7_6_4Last,212,90,Pour7_6_4Last.valid,by decide+kernel⟩
def our7_6_4Go:GardenThird:=⟨our7_6_4,212,90,Pour7_6_4.valid,our7_6_4L,28056253603229952,by decide+kernel⟩
def our7_7_4:Trial:=⟨2401,14,8,5,[16,11,5]⟩
namespace Pour7_7_4
def home:List (List Window):=[[⟨17,48,640,1880,967197305,4,1⟩,⟨49,211,1920,8400,3666320861,1,1⟩],[⟨12,92,440,3640,1882066807,4,1⟩,⟨93,211,3680,8400,5128698542,1,1⟩],[⟨6,59,200,2320,2071452665,4,1⟩,⟨60,211,2360,8400,6596007606,1,1⟩],[⟨2,115,231,4560,3912389110,4,1⟩,⟨116,211,4600,8400,8075259530,1,1⟩],[⟨3,207,297,8240,11174813441,4,1⟩,⟨208,211,8280,8400,9571360773,1,1⟩]] ++ arcRows 211 83 5 0x246b7dbbed1f08fa58b47e9b423e74cfd78b208f94f10f6e1823e330aa863308f84a8db2d0823de5dccf06108f7195b5ab4023da7239f1ab08f6210de2adc23569b6b28ab08d52df66aa5c2352d987db2b08d4401e9c014234f2cb608e508d3578fcbb48234b951a533708d27452f3b94234812d7e10908d19670ab8342344a6103e5e08b0bdf11f49422c14ee336d908afeadc05f1022be0d6eaa5f08af1d389566022bae1ce5aee08ae550d751b822b7cc1bb28408ad9260ae6a022b4cc6d7fd008acd5379a70c22b1e2d7a82308ac1d96cd12822af0f6acce808ab6b81fc94822ac5233e29b08aabefbe55442229ab3bb6e7088a180628f4c2225eb528bc708892cc2a19a822238038fc22088894b7467cc22212af5a346088802203a9f4221eeb7cc8f7088774f9a59dc221cc1bb1fee0886ed3da7630221aad94a82208866ae40b6f82218aee3657b0885ede1f09f82216c575e61608857629643d02214f10d9382088503a8ef5042213315ccb410884964b156a022118604bc540883e5b2716ac220ed8768615088387b7d7408220d69f2775d08832e6719514220c0dc801250822d997959c8208ac3468844082289196e0482089899eece508223cb4bed6820885fe06ed40821f428dd104208744f5c6d30821af2ba7bbc2085b782358608214fc376fc82084c96f98120821159d4c0c02083e5e98dd30880dde5295ac22030b3b4558
def far:List (List Window):=arcBlanks 118 (arcRows 118 13 35 0x20901e6e1da90823e9b395984208f30dfc7530823af28c8e98208e4a18e7ee0823765055eec208d6a1c7af708233f2a86cc4208c90e9c0b8082309b6abe60208bbe7be4740822d5f3044e4208af2c999ab) 35 0
theorem valid:Taxed our7_7_4 211 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_7_4
def our7_7_4Last:Trial:=⟨1500,19,11,9,[]⟩
namespace Pour7_7_4Last
def home:List (List Window):=[[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,211,3720,8400,2897353194,1,1⟩],[⟨2,142,5640,5640,1853242797,5,1⟩,⟨143,211,5680,8400,4056532288,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,211,8160,8400,5224318200,1,1⟩]] ++ arcRows 211 85 3 0x2567bcec8a6f0939693c7d42c24e3921461d0093861166858c24df7bc7784409175e18e7a84245abeeb7c10091632671c1582456d9832ee309153ba94d1e424530907f07008f44a2c311a423cf4da503ed08f35dfa7d04823cba784cb0f08f2771eabf2423c816d0b95308f195a2fb9b023c49bb144e308d0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008cd802dd37f823347d02226208ccbfba19da022b1866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018229e5ee12a5c08a750bb5c970229c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30220919678b7b088222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our7_7_4Last 211 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour7_7_4Last
def our7_7_4L:LastTax:=⟨our7_7_4Last,211,90,Pour7_7_4Last.valid,by decide+kernel⟩
def our7_7_4Go:GardenThird:=⟨our7_7_4,211,90,Pour7_7_4.valid,our7_7_4L,24650644845393408,by decide+kernel⟩
def our7Next:ℕ→ℕ→GardenThird
 | 11,3=>our7_11_3Go
 | 12,3=>our7_12_3Go
 | 13,3=>our7_13_3Go
 | 14,3=>our7_14_3Go
 | 5,4=>our7_5_4Go
 | 6,4=>our7_6_4Go
 | 7,4=>our7_7_4Go
 | _,_=>tinyGardenThird
theorem garden4_7:GardenFour 7 4:=by
 refine⟨our7,218,94,17028209814047232,our7Next,
  ⟨by decide,by decide,Biv.reduced_4_7⟩,Pour7.valid,?_⟩
 decide+kernel
end Aster71.Tests
namespace Aster71.Biv
def reduced_4_8_data:List SlopeStep:=[⟨1580791,17689,7878,13756,72,178,2,1,17887530,5545261257269623,36⟩,⟨2139660,15164,9528,11530,30,174,1,1,47617035,12345884305038789,38⟩]
theorem reduced_4_8:Contact.TwinPlan 8 4 9440000000000000 222 94:=
 slopeTest.sound (xs:=reduced_4_8_data) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our8:Trial:=⟨2444,8,4,6,[34,32,29,26,22,18,12,5]⟩
namespace Pour8
def home:List (List Window):=[
 [⟨35,44,1360,1720,933328278,1,1⟩,⟨45,222,1760,8840,3793813040,1,1⟩],
 [⟨33,114,1280,4520,2115172958,4,1⟩,⟨115,222,4560,8840,5307141113,1,1⟩],
 [⟨30,61,1160,2400,1984221965,4,1⟩,⟨62,222,2440,8840,6825877729,1,1⟩],
 [⟨27,53,1040,2080,2261642631,4,1⟩,⟨54,222,2120,8840,8357409667,1,1⟩],
 [⟨23,25,880,960,1834682455,4,1⟩,⟨26,199,1000,7920,5260412241,5,4⟩,⟨200,222,7960,8840,9906943140,1,1⟩],
 [⟨19,59,720,2320,3270037671,4,1⟩,⟨60,222,2360,8840,11478878483,1,1⟩],
 [⟨13,39,480,1520,3361536302,4,1⟩,⟨40,222,1560,8840,13077207578,1,1⟩],
 [⟨6,23,495,880,3063717170,4,1⟩,⟨24,222,920,8840,14705654491,1,1⟩],
 [⟨4,75,561,2960,10952758393,4,1⟩,⟨76,222,3000,8840,16367731413,1,1⟩],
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
 [⟨29,222,8840,8840,372376140128,1,1⟩],
 [⟨29,222,8840,8840,380184033340,1,1⟩],
 [⟨29,222,8840,8840,388070488340,9,1⟩],
 [⟨30,222,8840,8840,396035216440,10,1⟩],
 [⟨30,222,8840,8840,404077925435,10,14⟩],
 [⟨30,222,8840,8840,412198319703,10,15⟩],
 [⟨31,222,8840,8840,420396100283,11,16⟩],
 [⟨31,222,8840,8840,428670964964,12,18⟩],
 [⟨31,222,8840,8840,437022608359,12,21⟩],
 [⟨32,222,8840,8840,445450721975,13,25⟩]]
def far:List (List Window):=arcBlanks 121 (arcRows 121 10 35 0x883c58a28700220ea09957a708838b330f224220dbac138cc0883529dfd560220cdbefd89808831bca00d6c220c041f4d9a0882e6b510c10220b33451f79) 35 0
theorem valid:Trimmed our8 222 94:=
 trimTest.sound (M:=home) (N:=far) Kq
end Pour8
def our8_11_3:Trial:=⟨2436,19,7,6,[15,11,6]⟩
namespace Pour8_11_3
def home:List (List Window):=[[⟨16,59,600,2320,1081647990,4,1⟩,⟨60,211,2360,8400,3692146963,1,1⟩],[⟨12,114,440,4520,2111721758,4,1⟩,⟨115,211,4560,8400,5164721856,1,1⟩],[⟨7,75,240,2960,2198813430,4,1⟩,⟨76,211,3000,8400,6642123403,1,1⟩],[⟨2,81,231,3200,3298437452,4,1⟩,⟨82,211,3240,8400,8131361302,1,1⟩],[⟨3,211,4348,8400,9613265878,4,1⟩]] ++ arcRows 211 84 5 0x8fb709eb08a023eba261a74808fa61d60915c23e77163b90a08f9582275410236354cfd76808d8538ec39c4235e8001886408d721e078e14235a942ddda608d629829deb82356bd1c9f4508d5365a4b8b42352faf4e98f08d4487120504234f4ddc8ef608d35fd065590234bb5f7ff5708b27c8107adc22c8336a2b7508b19e8b9099c22c4c654640e08b0c5f81cd1c22c16ed633d808aff2ce523d022be2d0d338e08af25155426c22bb0114d72808ae5cd3b594422b7eb06330f08ad9a0f6976422b4eaf7b81508acdccdb058822b200fce49c08ac2513032c822af2d25e93c088b72e2fab18222c6f7f3edf088ac64032f382229c8112bff088a1f2c2a42022260616d22708893364b429422239a837de208889b39fc5e8222144bed883088808819b880221f04bc737e08877b3789d00221cda683c420886f355b3ec0221ac5a55e70088670d3ae6f42218c64cfb0a0885f3a65dc202216dc2cafda08857bbf9199c22150704eac70885090d92f2c22134687059908849b7aa3d9822119a53284f0883ea3075a48220eea054f3708838c003f220220d7aa2eca308233275e4948208c1d89ac900822dd688b718208ad20822e608228ca826afc2089974e8dc608223ffcb1af020886c6bcc820821f725736202087504a8d270821b1d854cbc2085c0a8a58e082151e6927382084d15df7d90821177068ab02083ec9069c30880df64a02582203108cfd0d
def far:List (List Window):=arcBlanks 116 (arcRows 116 13 36 0x209070b978e20823fe4ee1670208f8361a1bf0823c3cb2e2d0208e9c9d81f108238aed1fac8208dbc71f794082353b57e85c208ce2e055f208231e2426954208c0fe612fe0822ea37f14c4208b437c6c92) 36 0
theorem valid:Taxed our8_11_3 211 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_11_3
def our8_11_3Last:Trial:=⟨1500,24,10,8,[]⟩
namespace Pour8_11_3Last
def home:List (List Window):=[[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,211,3160,8400,2897353194,1,1⟩],[⟨2,130,5160,5160,1772354870,5,1⟩,⟨131,211,5200,8400,4056532288,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,211,7600,8400,5224318200,1,1⟩]] ++ arcRows 211 86 3 0x93a767f915882467bcec8a6f0919693c7d42c2463921461d0091861166858c245f7bc7784409175e18e7a84245abeeb7c1008f632671c15823d6d9832ee308f53ba94d1e423d30907f07008f44a2c311a423cf4da503ed08f35dfa7d04823cba784cb0f08d2771eabf24234816d0b95308d195a2fb9b023449bb144e308d0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd822b78a03e77008ad802dd37f822b47d02226208acbfba19da022b1866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018221e5ee12a5c088750bb5c970221c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30208919678b7b082222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our8_11_3Last 211 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_11_3Last
def our8_11_3L:LastTax:=⟨our8_11_3Last,211,91,Pour8_11_3Last.valid,by decide+kernel⟩
def our8_11_3Go:GardenThird:=⟨our8_11_3,211,91,Pour8_11_3.valid,our8_11_3L,24650644845393408,by decide+kernel⟩
def our8_12_3:Trial:=⟨2426,20,7,6,[14,10,5]⟩
namespace Pour8_12_3
def home:List (List Window):=[[⟨15,58,560,2280,1070327819,4,1⟩,⟨59,210,2320,8360,3676544072,1,1⟩],[⟨11,111,400,4400,2079679040,4,1⟩,⟨112,210,4440,8360,5142903423,1,1⟩],[⟨6,63,200,2480,2152280931,4,1⟩,⟨64,210,2520,8360,6614062858,1,1⟩],[⟨2,111,231,4400,3862356154,4,1⟩,⟨112,210,4440,8360,8096998388,1,1⟩]] ++ arcRows 210 85 4 0x23ed3569cda208fac6107b94423e90020edd308f9bb4313f982364df09882b08d8b5877e7042360d24ef6d808d78233b1f10235c12fdbb5708d68893ef1b4235836c9cfa108d5941c3993423546f49dddd08d4a4d65fc982350bca47da808d3bacbddaf4234d1efef0c808b2d605d68fc22c9967d08ba08b1f68d0df7022c62341083608b11c69df81c22c2c56b7ff408b047a43566422bf7d1b260508af78437d86422bc4a6ca6c608aeae4e9cca022b92d7a6e8108ade9cbe080822b6265c6a7608ad2ac0ed6e022b33527bff608ac7132ac30822b059ee77e7088bbd2532814222d94bf1ce0088b0e9ba8dd0222ae5a449ad088a65982bf7422284ca425c60889763e75bec2224a2008c2f0888dc1d0767022224453a9e90888476779680221ffc5113c40887b81abf77c221dc9e8eb7108872e31e631c221bad032d1b0886a9a5cc0282219a57e7e4408862a6ccf5f02217b32ecf7e0885b07a711e82215d5dbcc6608853bbee9e1c22140d3f160a0884cc26b1af02212590244e008846199f9484220f9707aa370883b64b9ad78220e2006e80e08835adfd2378208cbb841d210823040010a50208b68dcccbf0822b1803b0e4208a2751d6220822632cab0402088f60464d9082218c96da342087d3f302030821d2119014c2086bff6f27608216e97b3f84208541d7a20308213307aced0208459023da70820fa136a38c220379c976520880c34ec35402202a0927006
def far:List (List Window):=arcBlanks 115 (arcRows 115 13 36 0x209050fdfea20823f6a3c6c18208f65bed2b70823bca38663c208e80fdafb30823844387d4c208da2bfba4f08234d84a5eec208ccb06914208231866d01b8208bf9cffbc50822e4e8f4f3c208b2f158ff7) 36 0
theorem valid:Taxed our8_12_3 210 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_12_3
def our8_12_3Last:Trial:=⟨1500,25,10,8,[]⟩
namespace Pour8_12_3Last
def home:List (List Window):=[[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,210,3520,8360,2890443897,1,1⟩],[⟨2,135,5360,5360,1806486560,5,1⟩,⟨136,210,5400,8360,4046826291,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,210,7760,8360,5211738851,1,1⟩]] ++ arcRows 210 86 3 0x91a55c9fbfac24673d02bb94091949faf774c246317e9367109184340264bc23df0737cd9b08f741a523b6023da509d331608f6177e1e22c23d67080de1808f5220ef8cac23d2a52ef9b608f431d7e178823ceeed2ddaf08d346e39225c234b4d96ff2208d2613c8a9c82347c1a4e3ca08d180ed0cff823444b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ae35de3a3c822b74aa0337908ad70d4924f822b441934a4708acb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10221e3f0fd1cb0887491ea99f4221c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94208911fdb79b0822207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our8_12_3Last 210 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_12_3Last
def our8_12_3L:LastTax:=⟨our8_12_3Last,210,91,Pour8_12_3Last.valid,by decide+kernel⟩
def our8_12_3Go:GardenThird:=⟨our8_12_3,210,91,Pour8_12_3.valid,our8_12_3L,21245036087556864,by decide+kernel⟩
def our8_13_3:Trial:=⟨2417,21,7,6,[12,9,4]⟩
namespace Pour8_13_3
def home:List (List Window):=[[⟨13,13,480,480,492948397,1,1⟩,⟨14,57,520,2240,1058738038,4,1⟩,⟨58,209,2280,8320,3660183922,1,1⟩],[⟨10,108,360,4280,2046930363,4,1⟩,⟨109,209,4320,8320,5120028735,1,1⟩],[⟨5,49,165,1920,2082834081,4,1⟩,⟨50,209,1960,8320,6584650123,1,1⟩],[⟨2,138,231,5480,4305609123,4,1⟩,⟨139,209,5520,8320,8060990460,1,1⟩]] ++ arcRows 209 85 4 0x23eca963a61408faa3cb0f1a4236879f2f4a108d99a6f559b823645e90d96108d8961cb91f423605768cdd008d764264cd58235b9d77c9c208d66bdc3794c2357c689798708d578b1a42542354042d04c708d48ab068b4023505689220b08b3a1e208ed022ccbdc3320c08b2be4fafdc822c939ff256608b1e00228df422c5cb5f5e4108b10701d77d422c272048d4a08b03356adfe022bf2e0d893908af65082289c22bbff97200308ae9c1d2293422b8e6bbe0c108add89c044a022b5e393dd0208ad1a8a75bfc22b2f634604708ac61ed6963c22301eaf9bf0088baec8ff61c222d5d1445ce088b01206b6b4222ab16d273d088a58f5d650422281bc09a3a08896ac4e4648222475a6c4310888d167c372c22221afb94b708883d6ec5678221fd5dbdc160887aed6eeaf0221da63802b10887259b5e9dc221b8bf854250886a1b508b94221986fbcfb50886231a635a422179716cbcf0885a9bf0a83c2215bc1168230885359355dac2213f5a5ca690884c683e0e302212437e231808845c79050f4220f84c67ecf0883b1f4e8354220e0f8c225d082356f791d68208cacb6bc84082300801fca0208b5ba4c4a80822ae62b8794208a1b9832d80822606c00a902088ebb3747d082216605b7102087caf681a90821cffb37b002086b83c3eba08216cf411ad820853bd4cbb4082131a8f91182084540c0d870820f8f63e1cc208375d3718c0880c2704be3422029f6466fc
def far:List (List Window):=arcBlanks 115 (arcRows 115 13 36 0x20904c4f9e250823f57be1d5c208f612e4d0f0823bb8339610208e7c8c13410823832b18b88208d9e6e28bf08234c745f9a0208cc6d6400d0823175f026ec208bf5c234820822e3e9f4dcc208b2b2bb07d) 36 0
theorem valid:Taxed our8_13_3 209 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_13_3
def our8_13_3Last:Trial:=⟨1500,26,10,7,[]⟩
namespace Pour8_13_3Last
def home:List (List Window):=[[⟨1,96,3800,3800,1085733338,4,1⟩,⟨97,209,3840,8320,2883518127,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,209,7120,8320,4037097501,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,209,7960,8320,5199130641,1,1⟩]] ++ arcRows 209 86 3 0x91a35142abf02466bd1814b209192ab94125823e29dbd5dac08f82569bdb6c23de92a79ac508f7253141e3c23d9e24e7f4908f5fc950912823d6077e3e0708f5087493a9423d24155cab908f41983863ec234e900091ea08d32fcc9fda8234af3a91c5c08d24b5a650a423476c79024708d16c371c6a82343fa98dc3808d0926cca88423409e30313108cfbe052d044233d5765617508ceef09b4cec22ba265d8d7108ae25837f52422b70b3c77f308ad617b4e57422b4062462d308aca2f97e60c22b11735e4de08abea05fb33c22ae3e8fb7c708ab36a83229022ab7c4e7c5a08aa88e701d9c22a8d08c730e08a9e0c8a692822a63b61267808a93e52a2eb022a2bbffeb4308a8631bd724022a0627327740887cf8339fd0221e1f3df12f08874181d1d1c221bf26998b80886b9194dbe82219dbfa0e6b08863649e75a02217dbecea870885b9121e7282215f23840d00885416e6673022141ec935400884cf58c2930221261824583088462c84d8682210ba39395d0883fbb0a90f4220f28b4aaed08835fc975b68220ccd1b5ab50883080c78c70220b785c92760882b563392dc220a37b288c2088267aecdcfc20890a9286f508221ec86fbb02087f04fa6a50821da80153942086e814fda708219a9aefff02085f0df74bd08215ed1dfc902084a47cb8ad08210f7610c602083da8de2d60820de99d62a020831d2a18410820b0a5ca51820826a6aff40082085174bbec2201c01fbff0
def far:List (List Window):=arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:Taxed our8_13_3Last 209 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_13_3Last
def our8_13_3L:LastTax:=⟨our8_13_3Last,209,91,Pour8_13_3Last.valid,by decide+kernel⟩
def our8_13_3Go:GardenThird:=⟨our8_13_3,209,91,Pour8_13_3.valid,our8_13_3L,17839427329720320,by decide+kernel⟩
def our8_14_3:Trial:=⟨2408,22,7,6,[11,8,3]⟩
namespace Pour8_14_3
def home:List (List Window):=[[⟨12,13,440,480,492030215,1,1⟩,⟨14,89,520,3520,1324083207,4,1⟩,⟨90,208,3560,8280,3644579312,1,1⟩],[⟨9,104,320,4120,2004613553,4,1⟩,⟨105,208,4160,8280,5098207941,1,1⟩],[⟨4,48,165,1880,2057420758,4,1⟩,⟨49,208,1920,8280,6556586601,1,1⟩],[⟨2,162,231,6440,4663815558,4,1⟩,⟨163,208,6480,8280,8026623983,1,1⟩]] ++ arcRows 208 85 4 0x23ec1d5b7e8b08da81852a85c2367f3c3392e08d9799b2de142363de16a0a208d876b197de8235fdc814e0208d74658f6edc235b28f1382e08d64f641fc4823575746bca808d55d863a79c23539a0bebd908d470c924bac22cff1679a3408b3893669a9c22cc5d7f464108b2a6d73bc6c22c8de76fe7408b1c9b46de8c22c5747142f908b0f1d66b21c22c21f8ee2d608b01f452d5f822bedfeed3a408af52083297822bbb5ae02f508ae8a267041422b8a0e7207908adc7a644d8c22b5a1b25fa308ad0a8d6719022b2b8252f6d088c52e0d28c8222fe451e6b3088ba0a4b1088222d26476339088af3dc4095c222a7e109946088a4c89b52dc2227ebb4116108895f7da47a422244a147d320888c6e3eb1b42221f2674d08088833a688c9c221fb02682490887a5c2915bc221d8342c6a208871d333576c221b6ba4af46088699f17c3382219692b8eee08861bf3f22f822177bac1b320885a32e4ce182215a2eee0ca08852f910124c2213deae82c40884c108cc1f022122e95c2130884577e2e130220f730c3c0f0883adbf29264220dff91f3980823532ea1df8208c9e6329920822fd1dbd7a0208b4edf43070822ab60e25ec208a10494b8f08225dc4ff6342088e1c4eec20822140eccf042087c25392250821cdfa1b9002086b0d1baee08216b61949442085361206240821305920e4420844f4c8d670820f7e5878b82083720a4fd20880c19bcaa0c22029c87389f
def far:List (List Window):=arcBlanks 114 (arcRows 114 13 36 0x20902c9479660823edd0dc514208f438bd0c50823b45ba5a90208e60ec8e2e08237c819341c208d84bc30d90823464397368208caefcb73e082311a1b99f0208bdfac4e7b0822de9b03678208b16c4f9a9) 36 0
theorem valid:Taxed our8_14_3 208 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_14_3
def our8_14_3Last:Trial:=⟨1500,27,10,6,[]⟩
namespace Pour8_14_3Last
def home:List (List Window):=[[⟨1,104,4120,4120,1130488529,4,1⟩,⟨105,208,4160,8280,2876575766,1,1⟩],[⟨2,184,7320,7320,3785949092,4,1⟩,⟨185,208,7360,8280,4027345754,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,208,8160,8280,5186493360,1,1⟩]] ++ arcRows 208 86 3 0x91a145e1cc4423e63d2c929e08f90b77599fc23e22390d4fa08f807932e0a023de1e16ddc908f708bd41c3423d973ff5f1e08f5e1abdc8f023d59e7b4d8d08f4eeda1d7c42351dd7c62ab08d4012f1f428234e312e201308d318b5a6074234a99bb226a08d235783b2c02347174d149f08d1578129d4c2343aa0ca0c608d07eda7aca0234052215e3308cfab8def9ac233d0fb1bc4808aedda4fcd7022b9e2e2e95308ae1528c33a422b6cbd8b4c408ad5222078d022b3cab56bd108ac94992901022b0df99af6208abdc9615b8c22ae0aa441f808ab2a203d19422ab4bf1cbef08aa7d3e7f75822a8a39c940b08a9d5f71a88822a611bc29ff08a9344f920bc22a29660ce9b08a85a13f69bc22203fcaf6680887c734efb14221dff6b86d6088739e4d4ba0221bd54bd19f0886b225552742219c16fc87308862ff6aaf002217c3d5056d0885b357567d02215dc719f9208853c43cc54c22140b32c0d60884cab611ac022124ffaf15808845ea5449b82210aaa00a490883f8050c6b0220f1ae8c18508835cb579a80220cc195701f0883055b8b270220b6e5346c80882b30d912c0220a2f06e175082265acb91f020890325f62d08221d125ca142087ea0439d20821d90e9ffec2086e2cd9b0e08219966f46c42085ec802a8008215dd48f4e42084a1299c4608210eb7756882083d7e66c740820de035ca1420831b18b6370820b03268f80208268dd1deb082084c2cc9142201bf066be9
def far:List (List Window):=arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:Taxed our8_14_3Last 208 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_14_3Last
def our8_14_3L:LastTax:=⟨our8_14_3Last,208,91,Pour8_14_3Last.valid,by decide+kernel⟩
def our8_14_3Go:GardenThird:=⟨our8_14_3,208,91,Pour8_14_3.valid,our8_14_3L,14433818571883776,by decide+kernel⟩
def our8_5_4:Trial:=⟨2439,13,8,6,[17,12,6]⟩
namespace Pour8_5_4
def home:List (List Window):=[[⟨18,46,680,1800,953922172,4,1⟩,⟨47,217,1840,8640,3747585808,1,1⟩],[⟨13,88,480,3480,1854784189,4,1⟩,⟨89,217,3520,8640,5242381589,1,1⟩],[⟨7,69,240,2720,2109886121,5,1⟩,⟨70,217,2760,8640,6742319743,1,1⟩],[⟨2,93,231,3680,3540260877,4,1⟩,⟨94,217,3720,8640,8254615126,1,1⟩],[⟨3,217,4468,8640,9757960268,4,1⟩]] ++ arcRows 217 83 5 0x246ea370c3ef091b1dca392cc246a502ad2e908fa0b9efb5a823e6122182fd08f8fec8347a023e118e92baa08f7c4207ac0823dd0d7a3d7b08f6c3f5c565823d9179d52fa08d5c9347072c2355377919f808d4d3e5ffa0023516d32fc9f08d3e413a2bd4234db8ef089a08d2f9c62f06c234a1acfd26d08d2150617714234692f6545908d135db63c4422c32181c81408b05c4da650822bfc68f7a8b08af8863f009422bc823a98a308aeba24c2b9c22b9549bf3e208adf196010dc22b63dc9bda108ad2ebcdc0b022b33dd7373908ac719dbd91422b054d4556a08abba3c2f69022ad82cd54c408ab089abe47022aac7ca3cc8088a5cbad829422a6ed64370508896afdd386822247030a4ed0888ce83d237422220991dbc0088837ada30f4221fb97b0d980887a67723b6c221d7fd7b14d08871ada1f900221b5c8a5c17088694ce00a1022194f6b6df30886144774848221758478b7d08859938041b8221576dde07d0885238d9cdb42213aade26f30884b3320ae242211f3e6704b0883fe282e894220f352ad8f108839da6718b8220dbcdb1fb5088341f6b65d8220c5783237a0882eaef13df8208b046cb65d0822985e276902089c2c21d8c08224a0a41f482088918acfc40821ffb09cfc020876fa869dc0821b904a30542085d8dfb05908215762588882084e521e6ce08211bdd5337c2083fc4caa6a0880e2db8120022031c9c1da7
def far:List (List Window):=arcBlanks 119 (arcRows 119 13 35 0x20904a9312d30823f46f8e76c208f5a9f3c520823b94daf72c208e71852ae208237fe2adb18208d8f4758960823482eb227c208cb3e47d7c08231230ea434208bdf5735460822dde7703a4208b0ce81aae) 35 0
theorem valid:Taxed our8_5_4 217 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_5_4
def our8_5_4Last:Trial:=⟨1500,18,11,9,[]⟩
namespace Pour8_5_4Last
def home:List (List Window):=[[⟨1,85,3360,3360,1021010246,4,1⟩,⟨86,217,3400,8640,2938469533,1,1⟩],[⟨2,137,5440,5440,1819964708,5,1⟩,⟨138,217,5480,8640,4114298638,1,1⟩],[⟨2,200,7960,7960,5084322439,5,1⟩,⟨201,217,8000,8640,5299199702,1,1⟩]] ++ arcRows 217 85 3 0x256abc5654d9095a24c1cb8b825666f09b46609391418e98e424e2371ab6a5093808cd232f424dd54b8c17f0936d3db3c36824594f8ad0100915d545f31f42455601946810914dc25244a02451868ef1d508f3e88367f8423cdc315c42e08f2fa6b1e2e423ca15d6c81c08f211e66b41423c67efa11a208f12eff33c0c23c2fea6ac6a08d051bf17a2c233f950286c008cf7a2f6c890233c4232589d08cea85936f4823390659860508cddc452234c2335e199fbd708cd15fb76cc02332d41405dd08cc55840efdc22afdde61cc408ab9ae64924022acff2caa5e08aae628f755822aa3801c20208aa37524bccc22a7887ccaae08a98e67c15e022a3e8ebca2c08a8ab5741c1022a177a4dbc308a811f138d60229f1dbe701808a77e64a1670229cdb41d1f108a6f0b32987c221ab032ede9088668dd09ad022189c8f55800885e6e0bef782216a04d0bc508856abab68a42214bb59103e0884f464e6cec2212ed959a8e088483d653118221136d7f7aa088419027570c220f96e5f7ca0883785f2fc20220d2920ac3608831d890f2c4220bc87a544b0882c80508880220a7ce0f772088277b386e8c220945c69d5b08822c6cc844022082279ad520821e5ff5d4f42087121ea1c80821a42e86acc208613a9501d082166b0817542084beec38ce08211560e4ce02083efa313c50820e3447d38020832d92d5230820b438e5628208276bd2fb4082087b4daa242201c8d42add
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our8_5_4Last 217 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_5_4Last
def our8_5_4L:LastTax:=⟨our8_5_4Last,217,90,Pour8_5_4Last.valid,by decide+kernel⟩
def our8_5_4Go:GardenThird:=⟨our8_5_4,217,90,Pour8_5_4.valid,our8_5_4L,28056253603229952,by decide+kernel⟩
def our8_6_4:Trial:=⟨2401,14,8,6,[16,11,5]⟩
namespace Pour8_6_4
def home:List (List Window):=[[⟨17,46,640,1800,946470216,4,1⟩,⟨47,216,1840,8600,3709707783,1,1⟩],[⟨12,87,440,3440,1829747991,4,1⟩,⟨88,216,3480,8600,5189494097,1,1⟩],[⟨6,56,200,2200,2017572029,4,1⟩,⟨57,216,2240,8600,6674487947,1,1⟩],[⟨2,114,231,4520,3895074681,4,1⟩,⟨115,216,4560,8600,8171872507,1,1⟩],[⟨3,206,297,8200,11147190348,4,1⟩,⟨207,216,8240,8600,9686698864,1,1⟩]] ++ arcRows 216 83 5 0x246dfc09157e091af4b07329c23e9aebbea8608f9e3ff3537c23e57689e18408f8d89a1579023e0848cf17a08f79fbbab49023dc7ea7cd3608f6a0ef52f4823d88e34106808d5a7843bc582354b358a7fa08d4b383f99c82350ee3b405c08d3c4f7cd4c8234d3f002d2b08d2dbe89e0e42349a5ca4d0308d1f85ef1ef8234622bae8f908d11a62e513422c2b5f18ef608b041fc1f93822bf5f8be62c08af6f31c9c8c22bc1fa57c9e08aea20a7eb6022b8f6578ca808adda8c3c4a022b5e3b8b92508ad18bc5119422b2e7dcbeae08ac5c9f4726422b002d4181f08aba638cb3a422ad34ab944c08aaf58b9040022aa7d6bda76088a4a992df742226a95d787f08895a6b7502422242f9e272d0888becb663002221cc5ae542088828c915d24221f7f87bf58088798609ac44221d49111bc108870d8bff0cc221b28da95c308868842f129c22191ebdab600886087a6953022172a88384f08858e244162c22154bfab91d0885192ebe378221382c652290884a98409a642211ce8a97d20883f5ddfe800220f153f03d5088395f9efed0220d9f60016808833ae4fcedc220c3c6dfe1e0882e475aa8b0208aebb488970822927b059d42089ac5fa2d5082244bbcd4a020887d7874e00821faf5a4a8c20875de2338e0821b4dc57b482085cab42e430821541a56d442084d90d1eaa0821191ae98382083f24e225e0880e09eabcf4220314b4222c
def far:List (List Window):=arcBlanks 118 (arcRows 118 13 35 0x20901e6e1da90823e9b395984208f30dfc7530823af28c8e98208e4a18e7ee0823765055eec208d6a1c7af708233f2a86cc4208c90e9c0b8082309b6abe60208bbe7be4740822d5f3044e4208af2c999ab) 35 0
theorem valid:Taxed our8_6_4 216 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_6_4
def our8_6_4Last:Trial:=⟨1500,19,11,9,[]⟩
namespace Pour8_6_4Last
def home:List (List Window):=[[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,216,3720,8600,2931656652,1,1⟩],[⟨2,142,5640,5640,1853242797,5,1⟩,⟨143,216,5680,8600,4104726034,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,216,8160,8600,5286789233,1,1⟩]] ++ arcRows 216 85 3 0x256a3c7156f5093a05815a9c024e5f4e266eb0938f6438381424e1c28e15910917ec5a09d90245ce66cdaa10916b8f2c24f02458e68a44260915bbabfecf02454fc4191460914c3d116eb823d127bda22008f3d16ca78b823cd69287ae108f2e4891513423c9c0ab370f08f1fd3087f2023c62e6dfa8808f11b6ce88b02342b297dfb408d03f47da5f4233f4d4ee27908cf68cab6520233bfeb7c74308ce97fe83dbc2338c6f5fd5a08cdccebf0f682335a62b7bae08cd079b4881c23329c7896e208ac481466d0422afa9fbcf4008ab8e5eabfb822acced194fa08aada80eb8a822aa0b14008d08aa2c8158db022a75eda7cee08a984656f9a022a3c34f87d308a8a2502b1a422a15500226008a809a3e12dc229efdf025cc08a776c8c24d4229cbe28dcfa0886e9c07c870221a95ae345a0886628b4847c2218847dbd840885e127a2d3022168a8d7cc108856591f9d742214a7ca75150884efc4450d82212dc16e5a108847fb58a5582211274829230884155948544220f892427310883754d6e1bc220d1da3fb0108831ada82d54220bbe7ad4b60882c5b1e3dec220a743f9830088275b410fc022093e64b1ed08822ab9669cc20881c391baa0821e490a127420870ce21f1a0821a2fd3e51420860f54afd2082165b5ce8102084bba23860082114a47e8482083ed0417f50820e2b00744420832b8902920820b3c74399820827535a9ad08208761c56002201c7bfbbaa
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our8_6_4Last 216 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_6_4Last
def our8_6_4L:LastTax:=⟨our8_6_4Last,216,90,Pour8_6_4Last.valid,by decide+kernel⟩
def our8_6_4Go:GardenThird:=⟨our8_6_4,216,90,Pour8_6_4.valid,our8_6_4L,24650644845393408,by decide+kernel⟩
def our8_7_4:Trial:=⟨2363,15,8,6,[15,10,4]⟩
namespace Pour8_7_4
def home:List (List Window):=[[⟨16,46,600,1800,938959122,4,1⟩,⟨47,215,1840,8560,3671714292,1,1⟩],[⟨11,85,400,3360,1794083619,4,1⟩,⟨86,215,3400,8560,5136445866,1,1⟩],[⟨5,42,165,1640,1905555174,4,1⟩,⟨43,215,1680,8560,6606451196,1,1⟩],[⟨2,134,231,5320,4195650009,4,1⟩,⟨135,215,5360,8560,8088881992,1,1⟩]] ++ arcRows 215 84 4 0x91b5523dd7a4246b2e48f2e208fa434edb71c23e6f16c535308f936b84019023e2c99ec19908f7fc0808d0423dded4afe8b08f6fbf14369023d9f793525008d6012eaef3c23561740263e08d50bca167ac23524c780a9e08d41bccf5b58234e976046ed08d33140730f0234af81cc02108d24c2d58bd823476ecfdaf608d16c9c0cc3022c3fb9a598708b0929487af022c09e9b338108afbe1e49e7022bd57ef680008aeef404f3d422ba27b1c81508ae26010088c22b70dfab8b708ad626622ee022b40adfeaac08aca474c471822b11e7406c708abec312564c22ae48c64c8a08ab399e9e24c22ab89e220da088a8cbf808e82228e1ce8a43088999521308022252755dbe60888fbbf469402222bc3d47c3088863c54ee1c222067835c410887d16165f54221e29195aa90887448ee18ec221c00e867000886bd46ea6142219eed04ec008863b8027e242217f2a61f350885bf2e5f50822160c32860f0885484204a7022143b2ff73f0884d6a7bc59422127f48943f08846a47cd1e0220fb64191060883bd516290c220e39281deb08836075d5948220ccf3f95a608830852dedf0220b77e3c9d40822b4bbd2788208a3252b0eb0822657c215c42088fda9053408221a568315c2087d8defe1a0821d3042be8c2086c2c5551b08216f1fd45042085434070630821333bfd2b42084595a2b010820fa1217b2022037980c1c50880c3318ef402202a1d8003d
def far:List (List Window):=arcBlanks 118 (arcRows 118 13 35 0x20900cb24f660823e552c3d18208f1f960f7f0823aae503318208e39458d670823722ab7b40208d59c412eb08233b243f58c208c811130b7082305d0fecd8208baf2863c80822d22f49a74208ae400b1b3) 35 0
theorem valid:Taxed our8_7_4 215 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_7_4
def our8_7_4Last:Trial:=⟨1500,20,11,8,[]⟩
namespace Pour8_7_4Last
def home:List (List Window):=[[⟨1,100,3960,3960,1108335902,4,1⟩,⟨101,215,4000,8560,2924827983,1,1⟩],[⟨2,146,5800,5800,3361482301,1,1⟩,⟨147,215,5840,8560,4095131589,1,1⟩],[⟨2,209,8320,8320,5199130641,5,1⟩,⟨210,215,8360,8560,5274351115,1,1⟩]] ++ arcRows 215 85 3 0x24e9bc8b92d00939e640bd26c24e57aba7a3e0938d86dfa12024614e00f7690917cfe6d5110245c7820919c09169e0a3328c24587d896f5e0915a211fb0b423d49869a84e08f4ab7cfee2c23d0c8ec2fe308f3ba55e049823cd0f3b1c8d08f2cea70811823c96b7f9afb08f1e87aa2d142345dde1df1a08d107da9ccb423426689123e08d02cd09d174233f059b3e1708cf5765ffe58233bbb3d33ac08ce87a3cfb04233887926db408cdbd92bd26023356abced5708acf93b158d822b264dd103408ac3aa4b751022af76115e5a08ab81d70452c22ac9e764e7a08aaced8d193022a9de25fe5d08aa21b0539b422a73537dd0d08a97a6306f9c22a39db2ee1e08a89948fc4c022a1325afec108a801566c798229ede215d0908a76f2cc0f18229ca10f54230886e2cda7c7c221a7b28d07e08865c39596d822186c6b64000885db6e53560221674cd14670885606903ccc2214943ae8830884eb2363ef42212ca97274808847b947c48c221117b739b3088411afd0240220f7b611f380883723b67c04220d12262d390883182bad078220bb47a26900882c35e718e8220a6b9cfb11088273b44a020220937017cfe08822905b18dc208815f7399b0821e32190920208707a44b0c0821a1cba224c20860afec44d082164baca4582084b8571cc7082113e7d39302083ea6414480820e21b529a82083297e447a0820b3556b534208273ad5d740820870e840542201c6aab3c7
def far:List (List Window):=arcBlanks 115 (arcRows 115 19 28 0x208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0822268af292c2088432d26e30821fb7b3903020879a690ea10821d227d2a542086f88ccc89) 28 0
theorem valid:Taxed our8_7_4Last 215 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_7_4Last
def our8_7_4L:LastTax:=⟨our8_7_4Last,215,90,Pour8_7_4Last.valid,by decide+kernel⟩
def our8_7_4Go:GardenThird:=⟨our8_7_4,215,90,Pour8_7_4.valid,our8_7_4L,21245036087556864,by decide+kernel⟩
def our8_8_4:Trial:=⟨2326,16,8,6,[14,9,3]⟩
namespace Pour8_8_4
def home:List (List Window):=[[⟨15,45,560,1760,921217616,4,1⟩,⟨46,214,1800,8520,3634381737,1,1⟩],[⟨10,83,360,3280,1758770154,4,1⟩,⟨84,214,3320,8520,5084319780,1,1⟩],[⟨4,41,165,1600,1867735944,4,1⟩,⟨42,214,1640,8520,6539595617,1,1⟩],[⟨2,153,231,6080,4454396440,4,1⟩,⟨154,214,6120,8520,8007329639,1,1⟩]] ++ arcRows 214 84 4 0x91b2b841b35c23ea8ac9ffa108fa1b2d08c0423e653d44a8c08f9100bf686c23e231cc256108f7d7293b59423dd5c98214c08f6d87494d7423596c588cdf08d5df0bf13002355915cdef908d4eaf92af982351cbcbe79108d3fc45ce3bc234e1bcb311308d312fb12928234a817ee72b08d22f21d46542346fd09b99208b150c28d0c822c38e8cba4108b077e549bb022c03627364c08afa491a0f3022bcf3f6887d08aed6cea64e022b9c815e4ab08ae0ea2dc4c822b6b29e1a8f08ad4c1423dac22b3b3a54eb008ac8f27a928022b0cb3ea7be08abd7e1cd5bc22adf979ee5e08ab26460ca5422ab3e631d3f088a7a56e009022289a01deba0889887bf69242224e5b8d3650888ebc548f2822227e0424e2088854a1320bc22202c958fce0887c30d219bc221df15f369f08873704a85ac221bcc4b34530886b0812f9c02219bd3a64d008862f79a57ec2217c402fc960885b3e21c4382215e06eea5b08853dab5b6dc22141239fd5b0884ccc2618982212590fcc4c0884610fd5bc4220f9586b4a70883b57122b54220e1addca76088359302cfe4220cb359e0a0088301a509f38208b5e5883c20822aea37d868208a1b196c4308225ff7691582088e8bb129b08221563f21082087c6375ba40821cea2b4a3c2086b2608eec08216ba1d686820853650495b08213041d5fa820844e78f3070820f79ba0814220370ae4e3e0880c13ed4dd822029b14d6ad
def far:List (List Window):=arcBlanks 117 (arcRows 117 13 35 0x208fe0f152a20823daaf7c534208ef638243e0823a0d82de9c208e123841b8082368afc80a0208d34f5759d08233236c9ba8208c5e6fd8300822fd6cba760208b8ea375670822ca50128a4208ac587e9bf) 35 0
theorem valid:Taxed our8_8_4 214 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_8_4
def our8_8_4Last:Trial:=⟨1500,18,11,7,[]⟩
namespace Pour8_8_4Last
def home:List (List Window):=[[⟨1,87,3440,3440,1033078575,4,1⟩,⟨88,214,3480,8520,2917983416,1,1⟩],[⟨2,138,5480,5480,3267362364,1,1⟩,⟨139,214,5520,8520,4085515148,1,1⟩],[⟨2,201,8000,8000,5097200180,5,1⟩,⟨202,214,8040,8520,5261885153,1,1⟩]] ++ arcRows 214 85 3 0x25693ca505980959c6fff289c25650091ec1e0938ba984cc0824e0d9735a6b0937b3738474024dc09d3e50f091683218e77c2458148850b209158877e79d4245434918ae009149328dc0a024506a1a9aa308f3a33f121a423ccb54da8e608f2b8c4f71b823c91653f3b908f1d3c4bbd8423c58d55bf4808f0f448507f023421a7a440608d01a595fca8233ebde7999908cf460149430233b77c29dd008ce77491a6e42338482ed6fb08cdae3986bac23352f4e50a108cceadadddf423322d41718508ac2d350067822af4226c99c08ab754f5207422ac6e1ad63e08aac330a941422a9b137ba9f08aa16df3bd3022a70b94ea0508a970608734c22a37815fbf708a89041b509822a10fb56f9708a7f908da5e4229ebe52144908a767909cea8229c83f535a808a6dbdaaad1c221a60a2c053088655e73c9602218545846b50885d5b4cfe9c22165f0bd03c08855b3fd3c58221480aa67d20884e68242c082212b9165c9b08847773282b022110825264008840e060c144220f6d9cdc9d08836f291bf7c220d06a73fec0883157c8d034220baa7846ce0882c10ab0d24220a62f91cfc088271b43133c22092f9cfb7308822751a851820880fb404160821e1b22acf02087026522aa0821a099b16f8208606a78ac6082163bf741642084b50ae3b20821132ae36c82083e7c306a90820e1865ebf02083277299120820b2e35c27c208272244993082086bb164082201c595121d
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our8_8_4Last 214 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour8_8_4Last
def our8_8_4L:LastTax:=⟨our8_8_4Last,214,90,Pour8_8_4Last.valid,by decide+kernel⟩
def our8_8_4Go:GardenThird:=⟨our8_8_4,214,90,Pour8_8_4.valid,our8_8_4L,17839427329720320,by decide+kernel⟩
def our8Next:ℕ→ℕ→GardenThird
 | 11,3=>our8_11_3Go
 | 12,3=>our8_12_3Go
 | 13,3=>our8_13_3Go
 | 14,3=>our8_14_3Go
 | 5,4=>our8_5_4Go
 | 6,4=>our8_6_4Go
 | 7,4=>our8_7_4Go
 | 8,4=>our8_8_4Go
 | _,_=>tinyGardenThird
theorem garden4_8:GardenFour 8 4:=by
 refine⟨our8,222,94,20433818571883776,our8Next,
  ⟨by decide,by decide,Biv.reduced_4_8⟩,Pour8.valid,?_⟩
 decide+kernel
end Aster71.Tests
namespace Aster71.Biv
def reduced_4_9_data:List SlopeStep:=[⟨1786791,11461,5363,8971,47,177,2,1,3756169,1109827676518751,38⟩,⟨2317965,9420,6390,7396,36,186,2,1,3984264,1263343993114511,37⟩]
theorem reduced_4_9:Contact.TwinPlan 9 4 9440000000000000 220 93:=
 slopeTest.sound (xs:=reduced_4_9_data) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our9:Trial:=⟨2434,9,4,7,[33,31,28,25,21,17,11,4]⟩
namespace Pour9
def home:List (List Window):=[
 [⟨34,44,1320,1720,929577101,1,1⟩,⟨45,221,1760,8800,3767911898,1,1⟩],
 [⟨32,115,1240,4560,2115992365,4,1⟩,⟨116,221,4600,8800,5270945201,1,1⟩],
 [⟨29,63,1120,2480,2008730638,4,1⟩,⟨64,221,2520,8800,6779384748,1,1⟩],
 [⟨26,55,1000,2160,2295113733,4,1⟩,⟨56,221,2200,8800,8300577905,1,1⟩],
 [⟨22,26,840,1000,1863665292,4,1⟩,⟨27,221,1040,8800,9839705716,4,1⟩],
 [⟨18,60,680,2360,3284912834,4,1⟩,⟨61,221,2400,8800,11401148188,1,1⟩],
 [⟨12,37,440,1440,3405773153,4,1⟩,⟨38,221,1480,8800,12988878969,1,1⟩],
 [⟨5,23,880,880,2588194795,4,1⟩,⟨24,221,920,8800,14606604991,1,1⟩],
 [⟨4,87,561,3440,11789591444,4,1⟩,⟨88,221,3480,8800,16257821994,1,1⟩],
 [⟨4,174,627,6920,18608763228,4,1⟩,⟨175,221,6960,8800,17945838202,1,1⟩],
 [⟨5,221,693,8800,23195501461,4,4⟩],
 [⟨5,221,759,8800,25283328426,4,4⟩],
 [⟨5,221,825,8800,29827382316,4,4⟩],
 [⟨6,221,891,8800,32193699945,4,1⟩],
 [⟨6,221,957,8800,34620622409,4,1⟩],
 [⟨6,221,1023,8800,37110974431,4,1⟩],
 [⟨7,221,1089,8800,39667403774,4,1⟩],
 [⟨7,221,1155,8800,42292386179,4,1⟩],
 [⟨7,221,1221,8800,44988230919,4,1⟩],
 [⟨8,221,1287,8800,47757086903,4,1⟩],
 [⟨8,221,1353,8800,50600949188,4,1⟩],
 [⟨8,221,1419,8800,53521665822,4,1⟩],
 [⟨9,221,1485,8800,56520944879,4,1⟩],
 [⟨9,221,1551,8800,59600361598,4,1⟩],
 [⟨9,221,1617,8800,62761365547,4,1⟩],
 [⟨10,221,1683,8800,66005287708,4,1⟩],
 [⟨10,221,1749,8800,69333347451,4,1⟩],
 [⟨10,221,1815,8800,77937874005,4,1⟩],
 [⟨11,221,1881,8800,81631561410,4,1⟩],
 [⟨11,221,1947,8800,85414703186,4,1⟩],
 [⟨11,221,2013,8800,89288230319,4,1⟩],
 [⟨12,221,2079,8800,93252989986,4,1⟩],
 [⟨12,221,2145,8800,97309750898,4,1⟩],
 [⟨12,221,2211,8800,101459208383,4,1⟩],
 [⟨13,221,2277,8800,105701989202,4,1⟩],
 [⟨13,221,2343,8800,110038656101,5,1⟩],
 [⟨13,221,2409,8800,114469712089,5,1⟩],
 [⟨14,221,2475,8800,118995604469,5,1⟩],
 [⟨14,221,2541,8800,123616728608,5,1⟩],
 [⟨14,221,8800,8800,108848879340,1,1⟩],
 [⟨15,221,8800,8800,112930779980,1,1⟩],
 [⟨15,221,8800,8800,117094224285,1,1⟩],
 [⟨15,221,8800,8800,121339399433,1,1⟩],
 [⟨16,221,8800,8800,125666461652,1,1⟩],
 [⟨16,221,8800,8800,130075538328,1,1⟩],
 [⟨16,221,8800,8800,134566729954,1,1⟩],
 [⟨17,221,8800,8800,139140111947,1,1⟩],
 [⟨17,221,8800,8800,143795736332,1,1⟩],
 [⟨17,221,8800,8800,153113254617,1,1⟩],
 [⟨18,221,8800,8800,158051101871,1,1⟩],
 [⟨18,221,8800,8800,163072769255,1,1⟩],
 [⟨18,221,8800,8800,168178242101,1,1⟩],
 [⟨19,221,8800,8800,173367488124,1,1⟩],
 [⟨19,221,8800,8800,178640458525,1,1⟩],
 [⟨19,221,8800,8800,183997089027,1,1⟩],
 [⟨20,221,8800,8800,189437300821,1,1⟩],
 [⟨20,221,8800,8800,194961001450,1,1⟩],
 [⟨20,221,8800,8800,200568085633,1,1⟩],
 [⟨21,221,8800,8800,206258436019,1,1⟩],
 [⟨21,221,8800,8800,212031923896,1,1⟩],
 [⟨21,221,8800,8800,217888409838,1,1⟩],
 [⟨22,221,8800,8800,223827744318,1,1⟩],
 [⟨22,221,8800,8800,229849768266,1,1⟩],
 [⟨22,221,8800,8800,235954313588,1,1⟩],
 [⟨23,221,8800,8800,242141203655,1,1⟩],
 [⟨23,221,8800,8800,248410253748,1,1⟩],
 [⟨23,221,8800,8800,254761271477,1,1⟩],
 [⟨24,221,8800,8800,261194057165,1,1⟩],
 [⟨24,221,8800,8800,267708404212,1,1⟩],
 [⟨24,221,8800,8800,274304099421,1,1⟩],
 [⟨25,221,8800,8800,280980923318,1,1⟩],
 [⟨25,221,8800,8800,287738650431,1,1⟩],
 [⟨25,221,8800,8800,294577049563,1,1⟩],
 [⟨26,221,8800,8800,301495884038,1,1⟩],
 [⟨26,221,8800,8800,308494911935,1,1⟩],
 [⟨26,221,8800,8800,315573886302,1,1⟩],
 [⟨27,221,8800,8800,322732555356,1,1⟩],
 [⟨27,221,8800,8800,329970662668,1,1⟩],
 [⟨27,221,8800,8800,337287947339,1,1⟩],
 [⟨28,221,8800,8800,344684144161,1,1⟩],
 [⟨28,221,8800,8800,352158983762,1,1⟩],
 [⟨28,221,8800,8800,359712192755,1,1⟩],
 [⟨29,221,8800,8800,370612932650,1,1⟩],
 [⟨29,221,8800,8800,378381413619,1,1⟩],
 [⟨29,221,8800,8800,386227977558,1,1⟩],
 [⟨30,221,8800,8800,394152335001,9,1⟩],
 [⟨30,221,8800,8800,402154192966,10,1⟩],
 [⟨30,221,8800,8800,410233255044,10,13⟩],
 [⟨31,221,8800,8800,418389221487,10,14⟩],
 [⟨31,221,8800,8800,426621789290,11,15⟩],
 [⟨31,221,8800,8800,434930652267,12,17⟩],
 [⟨32,221,8800,8800,443315501118,12,19⟩]]
def far:List (List Window):=arcBlanks 121 (arcRows 121 10 35 0x883c3178e710220e96fad925088388d679830220db17b4d5208835057af198220cd3039e4e0883199a46220220bfb8e07c60882e49c3f1fc220b2b10375e) 35 0
theorem valid:Trimmed our9 220 93:=
 trimTest.sound (M:=home) (N:=far) Kq
end Pour9
def our9_11_3:Trial:=⟨2425,20,7,7,[14,10,5]⟩
namespace Pour9_11_3
def home:List (List Window):=[[⟨15,57,560,2240,1058390451,4,1⟩,⟨58,210,2280,8360,3665721221,1,1⟩],[⟨11,107,400,4240,2036680624,4,1⟩,⟨108,210,4280,8360,5127794347,1,1⟩],[⟨6,60,200,2360,2094902355,4,1⟩,⟨61,210,2400,8360,6594694171,1,1⟩],[⟨2,109,231,4320,3817827237,4,1⟩,⟨110,210,4360,8360,8073391119,1,1⟩]] ++ arcRows 210 85 4 0x23ed345ce1d608fac5cd7a18023e8ff15d03008f9bb00874842364de0042f108d8b545693702360d147953308d77e8c52e5c235c048de42208d685034f1b8235828b459bf08d590a20b88c2354618d97cd08d4a172581942350af403c4c08d3b77db2740234d11f1905608b2d2cd3fdac22c989c56dcf08b1f369c618022c616de20ff08b1195ba354822c2b95c457a08b044aac4a9c22bf715e9d9508af755e9b3b822bc3f01e38508aeab7e0f9dc22b92260932008ade70f733cc22b61b92ab1908ad28186f7b022b32aad644108ac6e9df21d822b04fc2dd4a088bbaa4169dc222d8ae1b90c088b0c2e0bdd8222adc14ad48088a633df5a9022284361ff54088974031dfa422249939c0b70888d9f4f618022223bd9e24308884552a5f74221ff42441610887b6192b718221dc2092a3a08872c439e3d0221ba570c75a0886a7cae8dd022199e39f09a088628a576d902217ac38ccc20885aec6d70ec2215cf35415508853a1f5103c221406e92c7e0884ca9b6c5d8221252fe66590884602369ff8220f918ffa3a0883b4f7fe874220e1ae223a6088359a129f84208cb6b41e68082302d6db3f8208b6463aecd0822b06d06e64208a2331ef1208226230142a42088f2403c33082217e41af202087d08d43250821d1442f4102086bcf25aa408216d991d25420853e25a2340821322d67f20208455e2a3e90820f95e04dac2203773e69010880c2bec102c220179fd7d6b
def far:List (List Window):=arcBlanks 115 (arcRows 115 13 36 0x20904a70bcb70823f5082b628208f5f6f33d20823bb175154c208e7aeba42c082382c6b725c208d9ceb428c08234c173bd1c208cc56fbeab08231708d320c208bf476f1a50822e39a703cc208b29fa8439) 36 0
theorem valid:Taxed our9_11_3 210 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_11_3
def our9_11_3Last:Trial:=⟨1500,25,10,8,[]⟩
namespace Pour9_11_3Last
def home:List (List Window):=[[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,210,3520,8360,2890443897,1,1⟩],[⟨2,135,5360,5360,1806486560,5,1⟩,⟨136,210,5400,8360,4046826291,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,210,7760,8360,5211738851,1,1⟩]] ++ arcRows 210 86 3 0x91a55c9fbfac24673d02bb94091949faf774c246317e9367109184340264bc23df0737cd9b08f741a523b6023da509d331608f6177e1e22c23d67080de1808f5220ef8cac23d2a52ef9b608f431d7e178823ceeed2ddaf08d346e39225c234b4d96ff2208d2613c8a9c82347c1a4e3ca08d180ed0cff823444b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ae35de3a3c822b74aa0337908ad70d4924f822b441934a4708acb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10221e3f0fd1cb0887491ea99f4221c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94208911fdb79b0822207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far:List (List Window):=arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid:Taxed our9_11_3Last 210 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_11_3Last
def our9_11_3L:LastTax:=⟨our9_11_3Last,210,91,Pour9_11_3Last.valid,by decide+kernel⟩
def our9_11_3Go:GardenThird:=⟨our9_11_3,210,91,Pour9_11_3.valid,our9_11_3L,21245036087556864,by decide+kernel⟩
def our9_12_3:Trial:=⟨2416,21,7,7,[13,9,4]⟩
namespace Pour9_12_3
def home:List (List Window):=[[⟨14,56,520,2200,1046978001,4,1⟩,⟨57,209,2240,8320,3650154806,1,1⟩],[⟨10,104,360,4120,2003964706,4,1⟩,⟨105,209,4160,8320,5106026813,1,1⟩],[⟨5,46,165,1800,2012994156,4,1⟩,⟨47,209,1840,8320,6566698856,1,1⟩],[⟨2,136,231,5400,4264504136,4,1⟩,⟨137,209,5440,8320,8039107698,1,1⟩]] ++ arcRows 209 85 4 0x23eca85695f608faa38804c4023e878e7b47e08d99a2cc084023645d87737408d895da9bf2c236056614d4208d760c272b44235b9014df7f08d6688e887ac2357b97e9b1808d57579d03282353f778f4e908d4878e2133c23504a2aa88e08b39ed50089822ccb1b91caa08b2bb579ad6c22c92e4848ae08b1dd1ebd4f022c5bffa96a308b10432cd94022c266f0c03108b0309bc053c22bf2349a64b08af62610e6f822bbf522228008ae9989a86f822b8dc94d10008add61be7fd022b5d9b9d21d08ad181d7f12822b2eca681e608ac5f93648142230156d2447088bac81bd5c0222d541c83c9088afeebc2cbc222aa8bf80db088a56d3a3b5c2228135c8f19088968bd9a2b022246dae46430888cf72c812c2222134c213308883b8c027a0221fce752a800887ad0656924221d9f19ef52088723dced4f8221b8522e37f0886a008c4b4c2219806f3205088621805e7a0221790d360830885a83762d9c2215b617c1260885341e367942213eff6af110884c5218288022123e1a927b08845b29aea04220f7fd9f49f0883b0c346e54220e0aebf2f8082355d931914208ca86449980822ff75605b0208b57a1aa060822ad6c07b14208a17e641a108225f89d8c942088e854ab360822159340c502087c7ed00de0821cf43b54182086b58a39f208216c0783b9c208538662b53082130de534a020845125f0ae0820f84df111020837377900c0880c1eac137822029d94503f
def far:List (List Window):=arcBlanks 115 (arcRows 115 13 36 0x2090463c63a80823f3fe66d54208f5b55a3120823ba145cb10208e76edceb1082381cad150c208d990a2cab08234b22a8190208cc1ac7e930823161bd9528208bf0d2afa90822e2b55cb64208b26767aed) 36 0
theorem valid:Taxed our9_12_3 209 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_12_3
def our9_12_3Last:Trial:=⟨1500,26,10,7,[]⟩
namespace Pour9_12_3Last
def home:List (List Window):=[[⟨1,96,3800,3800,1085733338,4,1⟩,⟨97,209,3840,8320,2883518127,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,209,7120,8320,4037097501,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,209,7960,8320,5199130641,1,1⟩]] ++ arcRows 209 86 3 0x91a35142abf02466bd1814b209192ab94125823e29dbd5dac08f82569bdb6c23de92a79ac508f7253141e3c23d9e24e7f4908f5fc950912823d6077e3e0708f5087493a9423d24155cab908f41983863ec234e900091ea08d32fcc9fda8234af3a91c5c08d24b5a650a423476c79024708d16c371c6a82343fa98dc3808d0926cca88423409e30313108cfbe052d044233d5765617508ceef09b4cec22ba265d8d7108ae25837f52422b70b3c77f308ad617b4e57422b4062462d308aca2f97e60c22b11735e4de08abea05fb33c22ae3e8fb7c708ab36a83229022ab7c4e7c5a08aa88e701d9c22a8d08c730e08a9e0c8a692822a63b61267808a93e52a2eb022a2bbffeb4308a8631bd724022a0627327740887cf8339fd0221e1f3df12f08874181d1d1c221bf26998b80886b9194dbe82219dbfa0e6b08863649e75a02217dbecea870885b9121e7282215f23840d00885416e6673022141ec935400884cf58c2930221261824583088462c84d8682210ba39395d0883fbb0a90f4220f28b4aaed08835fc975b68220ccd1b5ab50883080c78c70220b785c92760882b563392dc220a37b288c2088267aecdcfc20890a9286f508221ec86fbb02087f04fa6a50821da80153942086e814fda708219a9aefff02085f0df74bd08215ed1dfc902084a47cb8ad08210f7610c602083da8de2d60820de99d62a020831d2a18410820b0a5ca51820826a6aff40082085174bbec2201c01fbff0
def far:List (List Window):=arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:Taxed our9_12_3Last 209 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_12_3Last
def our9_12_3L:LastTax:=⟨our9_12_3Last,209,91,Pour9_12_3Last.valid,by decide+kernel⟩
def our9_12_3Go:GardenThird:=⟨our9_12_3,209,91,Pour9_12_3.valid,our9_12_3L,17839427329720320,by decide+kernel⟩
def our9_13_3:Trial:=⟨2406,22,7,7,[12,8,3]⟩
namespace Pour9_13_3
def home:List (List Window):=[[⟨13,54,480,2120,1025694680,4,1⟩,⟨55,208,2160,8280,3633832833,1,1⟩],[⟨9,100,320,3960,1960658494,4,1⟩,⟨101,208,4000,8280,5083205396,1,1⟩],[⟨4,46,165,1800,2008836921,4,1⟩,⟨47,208,1840,8280,6537354396,1,1⟩],[⟨2,161,231,6400,4638132178,4,1⟩,⟨162,208,6440,8280,8003182979,1,1⟩]] ++ arcRows 208 85 4 0x23ec1b41124908da80ff034b02367f1ac707d08d97915f20a42363dc038ff008d8762d4cc10235fda720b9908d742b7f1e84235b1a9a634f08d64bd9a734423574949811208d55a12026f823538c671ca208d46d6ae2bf022cfe41a10c208b385edd4f6c22cc5087e34208b2a3a40d89422c8d1d4aae908b1c6966187822c56822f16208b0eecd3e8ac22c21393907a08b01c50a15e422bed44589f708af4f280b33822bbaa55d92708ae875a7526822b895df3d2e08adc4ee41cac22b596f9facd08ad07e92c6f422b2adbb9461088c505035bd4222fda367667088b9e278d400222d1c7996bb088af17277594222a74900466088a4a332f0f02227e280659b08895d45d70142224415b94670888c4bf4103c2221e9fadd1d08883194fa274221fa8067f360887a3c42052c221d7b6f4e8708871b47ef308221b641e0e490886981979d88221961f2432608861a2f59e10221774c0d8830885a17d52a9c22159c52948008852df3e7d3c2213d86256cb0884bf7fe60202212289b1f6d08845609dd758220f6d9d23f40883ac6da2328220dfa7541e4082351f1ed858208c999ab6da0822fbf65a0cc208b4a6d28360822aa4f5da20208a0c2fdbf308225cc9f4a1c2088de06ae840822132ae21c82087bef328c50821cd2dfd5a42086add1e17708216a64c7f0020853266acd508212f8064c1c20844c3293020820f73168c5c20836f83d7020880c10ccbbf022029a962c20
def far:List (List Window):=arcBlanks 114 (arcRows 114 13 36 0x209026118f810823ec37ca610208f3d46258e0823b2d1e10f8208e5ae412d608237b071a3f8208d7ef0e673082344d86c240208ca96eafb608231045e3270208bda5bad720822dd4e8cbb8208b11b1f52f) 36 0
theorem valid:Taxed our9_13_3 208 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_13_3
def our9_13_3Last:Trial:=⟨1500,27,10,7,[]⟩
namespace Pour9_13_3Last
def home:List (List Window):=[[⟨1,103,4080,4080,1124991091,4,1⟩,⟨104,208,4120,8280,2876575766,1,1⟩],[⟨2,184,7320,7320,3785949092,4,1⟩,⟨185,208,7360,8280,4027345754,1,1⟩],[⟨2,204,8120,8120,5135649227,5,1⟩,⟨205,208,8160,8280,5186493360,1,1⟩]] ++ arcRows 208 86 3 0x91a145e1cc4423e63d2c929e08f90b77599fc23e22390d4fa08f807932e0a023de1e16ddc908f708bd41c3423d973ff5f1e08f5e1abdc8f023d59e7b4d8d08f4eeda1d7c42351dd7c62ab08d4012f1f428234e312e201308d318b5a6074234a99bb226a08d235783b2c02347174d149f08d1578129d4c2343aa0ca0c608d07eda7aca0234052215e3308cfab8def9ac233d0fb1bc4808aedda4fcd7022b9e2e2e95308ae1528c33a422b6cbd8b4c408ad5222078d022b3cab56bd108ac94992901022b0df99af6208abdc9615b8c22ae0aa441f808ab2a203d19422ab4bf1cbef08aa7d3e7f75822a8a39c940b08a9d5f71a88822a611bc29ff08a9344f920bc22a29660ce9b08a85a13f69bc22203fcaf6680887c734efb14221dff6b86d6088739e4d4ba0221bd54bd19f0886b225552742219c16fc87308862ff6aaf002217c3d5056d0885b357567d02215dc719f9208853c43cc54c22140b32c0d60884cab611ac022124ffaf15808845ea5449b82210aaa00a490883f8050c6b0220f1ae8c18508835cb579a80220cc195701f0883055b8b270220b6e5346c80882b30d912c0220a2f06e175082265acb91f020890325f62d08221d125ca142087ea0439d20821d90e9ffec2086e2cd9b0e08219966f46c42085ec802a8008215dd48f4e42084a1299c4608210eb7756882083d7e66c740820de035ca1420831b18b6370820b03268f80208268dd1deb082084c2cc9142201bf066be9
def far:List (List Window):=arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid:Taxed our9_13_3Last 208 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_13_3Last
def our9_13_3L:LastTax:=⟨our9_13_3Last,208,91,Pour9_13_3Last.valid,by decide+kernel⟩
def our9_13_3Go:GardenThird:=⟨our9_13_3,208,91,Pour9_13_3.valid,our9_13_3L,14433818571883776,by decide+kernel⟩
def our9_14_3:Trial:=⟨2397,23,7,7,[11,7,2]⟩
namespace Pour9_14_3
def home:List (List Window):=[[⟨12,52,440,2040,1004333960,4,1⟩,⟨53,207,2080,8240,3618264697,1,1⟩],[⟨8,95,280,3760,1907017803,4,1⟩,⟨96,207,3800,8240,5061435498,1,1⟩],[⟨3,45,165,1760,1982938574,4,1⟩,⟨46,207,1800,8240,6509356101,1,1⟩],[⟨2,184,231,7320,4956695768,4,1⟩,⟨185,207,7360,8240,7968895993,1,1⟩]] ++ arcRows 207 85 4 0x236b8f3698bf08da5eb892b1823676b7aa57508d958414e31023635b87847808d856c1bdee8235f5f88f0b208d724ed68e44235aa61ee9c008d62f644e5f42356da11a38208d53ee94951023532250a85708b45386406f022cf7f02f12b08b36d44c812c22cbf04e21da08b28c2e1c31822c876566f3a08b1b04b1963822c5113e812f08b0d9a434d9822c1c127501108b008417310022be862ffcb308af3c2a5d11422bb6075a22c08ae7565f408422b85013205e08adb3faa2de022b55520de0f08acf7ee2d93022326fb48136088c41459df2c222f9fe09be7088b90052d390222ce5b44c04088ae4302a234222a413acb9a088a3dc8dae602227b27aef720889520052004222415d017310888ba3d12af02221c16d1bd8088827ce56c2c221f825768e508879ab14b8b4221d58801372088712e13e018221b43d028450886905754cdc221944277f6b0886130a3fc582217595b635e08859aeddbb64221583350728088527f2c96e42213c16fc7a60884ba05f72a0221213b73536088451101bee8220f5be708150883a838e47f4208dea7ef70608234e29ee1ec208c8b4ac45d0822f894d75b8208b3dab02e30822a74e56000208a00e40bdc08225a23b069c2088d41af9b1082210d9feec02087b652c27b0821cb2d7a6e82086a6699dac082168d326d7820852ca7183008212e3148f5420844775c4aa0820f6214ea2020836bbce6950880c038c69f8220297baad3c
def far:List (List Window):=arcBlanks 114 (arcRows 114 13 36 0x209021dca5710823eb2de427c208f392c18290823b1cecfb38208e56e5d3f708237a0b1c5f0208d7b0f7951082343e3c4c38208ca5ab295908230f58d9cac208bd6b734ff0822dc696d740208b0e2dc405) 36 0
theorem valid:Taxed our9_14_3 207 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_14_3
def our9_14_3Last:Trial:=⟨1500,28,10,7,[]⟩
namespace Pour9_14_3Last
def home:List (List Window):=[[⟨1,110,4360,4360,1162929940,4,1⟩,⟨111,207,4400,8240,2869616692,1,1⟩],[⟨2,190,7560,7560,3847687581,4,1⟩,⟨191,207,7600,8240,4017570882,1,1⟩],[⟨2,207,8240,8240,5173826795,4,1⟩]] ++ arcRows 207 86 3 0x8f9f3a7d124823e5bd40321c08f8ec354029c23e1a96399c608f7e9bc76b3423dda98594a208f6ec4922e3023d905afd10308f5c6c29841c235535780b7f08d4d53f96054235179a2c0bb08d3e8daac58c234dd25b87a008d3019ea4910234a3fcd10f908d21f960cf282346c2211aa608d142cb3537023435980607e08d06b482a718234006128a6008af9916b22c022bcc7fe16fd08aecc4044a3c22b99f6842b708ae04ce05f0822b68c74e9d108ad42c8bde6c22b38f46650c08ac8638ce72c22b0a7fd5f9408abcf26281e022add6b8a4e708ab1d983c64422ab1b94e51508aa7195ed5e022a876ac6d5a08a9cb257a3c422a5e816d2af08a92a4c67e7422a270c151610888510bfb63c22201d22500f0887bee685580221ddf98910908873247b1e1c221bb82d67ac0886ab3130d342219a6e4c734088629a33c91c2217abbc4bd00885ad9c563182215c6aa101208853718f36802213f79b44380884c6131b7d022123e727b3e08845a81f00b822109b05a03a0883f4591e020220f0d1b8558088359a132d58220cb60e5034088302aa4dc40220b6448b2fb0882b0b7950e8220a2659e24b082263aa4cdc42088fbb801d808221b5befa6c2087e3b762f50821d79cd00742086dd84ce57082198329f0242085e81f7db108215cd6e7ee020849dd5514f08210df890c782083d53ddcd90820dd6ca05702083190659bb0820afbecdbd82082674e6a3f0820846e1ea182201bdec7616
def far:List (List Window):=arcBlanks 111 (arcRows 111 19 28 0x208d4145d004082335dbdf4ec208c6f3d823f0823022c66484208ba3cd4b210822d0247b82c208adf00a15e08229fc692cf8208a20df9531082271143a26c2089696e6b030822440dfe83c2088b8ad273f082218b34cda420880e9709de0821ef024ed5c20876b21f8870821c6f7c31b42086ce3dd655) 28 0
theorem valid:Taxed our9_14_3Last 207 91:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_14_3Last
def our9_14_3L:LastTax:=⟨our9_14_3Last,207,91,Pour9_14_3Last.valid,by decide+kernel⟩
def our9_14_3Go:GardenThird:=⟨our9_14_3,207,91,Pour9_14_3.valid,our9_14_3L,11028209814047232,by decide+kernel⟩
def our9_5_4:Trial:=⟨2428,14,8,7,[16,11,5]⟩
namespace Pour9_5_4
def home:List (List Window):=[[⟨17,44,640,1720,928430979,1,1⟩,⟨45,216,1760,8600,3720260063,1,1⟩],[⟨12,81,440,3200,1770937940,4,1⟩,⟨82,216,3240,8600,5204198737,1,1⟩],[⟨6,53,200,2080,1968893511,4,1⟩,⟨54,216,2120,8600,6693283458,1,1⟩],[⟨2,113,231,4480,3890684564,4,1⟩,⟨114,216,4520,8600,8194689849,1,1⟩],[⟨3,216,4448,8600,9713456446,4,1⟩]] ++ arcRows 216 83 5 0x246e18498102091afbbaa00cc23e9cacca1b608f9eafd5212423e59269c69308f8df8bd7adc23e091e597bb08f7a3170cc5823dc8c29878008f6a454a2f2823589bdc23f408d5aaf2c82302354c1243df908d4b6fb08f002350fc2763bc08d3c8769e4f0234d4d09c81f08d2df6e66f482349b3ee264608d1fbeadfb24234630f5a0cb08b11df41aa4022c2c43f9bc208b04591b4fb422bf6de990d808af72cacb30422bc2e0edc7808aea5a5eb54422b904c882ec08adde290536c22b5f22cec0d08ad1c595803422b2f64f940a08ac603b5ce8822b01140af6e08aba9d2ae52822ad430cc05008aaf921eb220222a8bbc1a3f088a4e2a954002226b675bb7a08895daf1fc7022243ca1ad7c0888c209181602221d943468b08882bff271f0221f8c4e23ed08879b8d46cc8221d55ae33b7088710ad61f6c221b3546900308868b5705b9c22192af02d0b08860b7f06d642217367854d90885911719dd02215579eebc508851c0d5cfc422138e1479840884ac4bd294c2211d977f4660883f8360c4e0220f1e72653a0883983ade354220da8312e0608833d0be7b00220c44d122f70882e67f8d914208af39d5d5a08229464c2e402089b3c188ec08224682363b020888446a2910821fc95868142087640fec420821b6528b46c2085ce49b5d1082154f216d182084dc32bad0082119d5496242083f4f8f57b0880e1391d4d4220316daae9a
def far:List (List Window):=arcBlanks 118 (arcRows 118 12 36 0x824093ca12f8208fad482aab0823cdd390834208ec30579260823941b91e74208ddf88ec0a08235c155a568208d02d38419082325c0afe4c208c2ce25ad70822f11c53644208b5dae44c6) 36 0
theorem valid:Taxed our9_5_4 216 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_5_4
def our9_5_4Last:Trial:=⟨1500,19,11,8,[]⟩
namespace Pour9_5_4Last
def home:List (List Window):=[[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,216,3720,8600,2931656652,1,1⟩],[⟨2,142,5640,5640,1853242797,5,1⟩,⟨143,216,5680,8600,4104726034,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,216,8160,8600,5286789233,1,1⟩]] ++ arcRows 216 85 3 0x256a3c7156f5093a05815a9c024e5f4e266eb0938f6438381424e1c28e15910917ec5a09d90245ce66cdaa10916b8f2c24f02458e68a44260915bbabfecf02454fc4191460914c3d116eb823d127bda22008f3d16ca78b823cd69287ae108f2e4891513423c9c0ab370f08f1fd3087f2023c62e6dfa8808f11b6ce88b02342b297dfb408d03f47da5f4233f4d4ee27908cf68cab6520233bfeb7c74308ce97fe83dbc2338c6f5fd5a08cdccebf0f682335a62b7bae08cd079b4881c23329c7896e208ac481466d0422afa9fbcf4008ab8e5eabfb822acced194fa08aada80eb8a822aa0b14008d08aa2c8158db022a75eda7cee08a984656f9a022a3c34f87d308a8a2502b1a422a15500226008a809a3e12dc229efdf025cc08a776c8c24d4229cbe28dcfa0886e9c07c870221a95ae345a0886628b4847c2218847dbd840885e127a2d3022168a8d7cc108856591f9d742214a7ca75150884efc4450d82212dc16e5a108847fb58a5582211274829230884155948544220f892427310883754d6e1bc220d1da3fb0108831ada82d54220bbe7ad4b60882c5b1e3dec220a743f9830088275b410fc022093e64b1ed08822ab9669cc20881c391baa0821e490a127420870ce21f1a0821a2fd3e51420860f54afd2082165b5ce8102084bba23860082114a47e8482083ed0417f50820e2b00744420832b8902920820b3c74399820827535a9ad08208761c56002201c7bfbbaa
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our9_5_4Last 216 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_5_4Last
def our9_5_4L:LastTax:=⟨our9_5_4Last,216,90,Pour9_5_4Last.valid,by decide+kernel⟩
def our9_5_4Go:GardenThird:=⟨our9_5_4,216,90,Pour9_5_4.valid,our9_5_4L,24650644845393408,by decide+kernel⟩
def our9_6_4:Trial:=⟨2390,15,8,7,[15,10,4]⟩
namespace Pour9_6_4
def home:List (List Window):=[[⟨16,44,600,1720,921139091,1,1⟩,⟨45,215,1760,8560,3682462708,1,1⟩],[⟨11,80,400,3160,1746077394,4,1⟩,⟨81,215,3200,8560,5151423854,1,1⟩],[⟨5,40,165,1560,1865584689,4,1⟩,⟨41,215,1600,8560,6625596125,1,1⟩],[⟨2,133,231,5280,4193986944,4,1⟩,⟨134,215,5320,8560,8112123550,1,1⟩]] ++ arcRows 215 84 4 0x91b5c36d5d2023eb4a7d207b08fa4a55e8f9423e70d704b3c08f93db31c0dc23e2e5715c2e08f7ff67969ec23ddfaddd4c008f6ff5af61dc23da054d641108d604a1d8d7c2356251eaeea08d50f4602d3023525a78287008d41f50e8340234ea57ef89c08d334cba7344234b0656e24708d24fbf0127823477d22252908b17033526c022c40a015b2908b096308914c22c0ad13503408afc1be1a1e422bd6674d3be08aef2e2f4ea022ba364082e308ae29a574bd022b71c8e89e008ad660b4fea022b419745b8c08aca8198447422b12d045d1208abefd44078422ae574d840c08ab3d3ec98b822ab985ae4b0088a905b5c4c02228f0332d8608899c9f8818822253481eec10888ff0777b202222c95123a308886706a1b502220747860aa0887d49a24078221e35e87219088747bd36018221c0d89fdb90886c068dfa2c2219fb3c49b208863e93a57142217fed3d35b0885c23127b0422161818b0c808854b31b3a38221446c4b8530884d981c5d2822128a816a6c08846d097c940220fbfb8e5140883bfa3ed250220e42424641088362afa4854220cd7f0e8e508830a70f68a8208b802019620822b6bb18cac208a3a0d62810822675965950208904d537f108221c0e88a5c2087df6fbca20821d493b8b0c2086c8add586082170097ff04208546af8bab08213409254b020845c518cb00820fabff9c9422037bf605b90880c3bdc154c2202a3c2535e
def far:List (List Window):=arcBlanks 118 (arcRows 118 13 35 0x2090134dfca10823e6f7027f8208f261b8f5c0823ac83511c4208e3fb1aa7b082373c242748208d60136f3f08233cb42a51c208c87404545082307586317c208bb53380630822d3ad361bc208ae9e3fd81) 35 0
theorem valid:Taxed our9_6_4 215 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_6_4
def our9_6_4Last:Trial:=⟨1500,20,11,8,[]⟩
namespace Pour9_6_4Last
def home:List (List Window):=[[⟨1,100,3960,3960,1108335902,4,1⟩,⟨101,215,4000,8560,2924827983,1,1⟩],[⟨2,146,5800,5800,3361482301,1,1⟩,⟨147,215,5840,8560,4095131589,1,1⟩],[⟨2,209,8320,8320,5199130641,5,1⟩,⟨210,215,8360,8560,5274351115,1,1⟩]] ++ arcRows 215 85 3 0x24e9bc8b92d00939e640bd26c24e57aba7a3e0938d86dfa12024614e00f7690917cfe6d5110245c7820919c09169e0a3328c24587d896f5e0915a211fb0b423d49869a84e08f4ab7cfee2c23d0c8ec2fe308f3ba55e049823cd0f3b1c8d08f2cea70811823c96b7f9afb08f1e87aa2d142345dde1df1a08d107da9ccb423426689123e08d02cd09d174233f059b3e1708cf5765ffe58233bbb3d33ac08ce87a3cfb04233887926db408cdbd92bd26023356abced5708acf93b158d822b264dd103408ac3aa4b751022af76115e5a08ab81d70452c22ac9e764e7a08aaced8d193022a9de25fe5d08aa21b0539b422a73537dd0d08a97a6306f9c22a39db2ee1e08a89948fc4c022a1325afec108a801566c798229ede215d0908a76f2cc0f18229ca10f54230886e2cda7c7c221a7b28d07e08865c39596d822186c6b64000885db6e53560221674cd14670885606903ccc2214943ae8830884eb2363ef42212ca97274808847b947c48c221117b739b3088411afd0240220f7b611f380883723b67c04220d12262d390883182bad078220bb47a26900882c35e718e8220a6b9cfb11088273b44a020220937017cfe08822905b18dc208815f7399b0821e32190920208707a44b0c0821a1cba224c20860afec44d082164baca4582084b8571cc7082113e7d39302083ea6414480820e21b529a82083297e447a0820b3556b534208273ad5d740820870e840542201c6aab3c7
def far:List (List Window):=arcBlanks 115 (arcRows 115 19 28 0x208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0822268af292c2088432d26e30821fb7b3903020879a690ea10821d227d2a542086f88ccc89) 28 0
theorem valid:Taxed our9_6_4Last 215 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_6_4Last
def our9_6_4L:LastTax:=⟨our9_6_4Last,215,90,Pour9_6_4Last.valid,by decide+kernel⟩
def our9_6_4Go:GardenThird:=⟨our9_6_4,215,90,Pour9_6_4.valid,our9_6_4L,21245036087556864,by decide+kernel⟩
def our9_7_4:Trial:=⟨2352,16,8,7,[14,9,3]⟩
namespace Pour9_7_4
def home:List (List Window):=[[⟨15,43,560,1680,903143555,1,1⟩,⟨44,214,1720,8520,3644549411,1,1⟩],[⟨10,78,360,3080,1710178978,4,1⟩,⟨79,214,3120,8520,5098487572,1,1⟩],[⟨4,39,165,1520,1827186725,4,1⟩,⟨40,214,1560,8520,6557702998,1,1⟩],[⟨2,152,231,6040,4454096029,4,1⟩,⟨153,214,6080,8520,8029308348,1,1⟩]] ++ arcRows 214 84 4 0x8fb3256c460023eaa5fdd4fa08fa21f43a1fc23e66ed9bcbe08f916c76ca3023e24ca21a7508f7da519a98023dd694ee78c08f6dba76f28423597937efbc08d5e2489d20023559e622b7808d4ee3ef85cc2351d8f44ec908d3ff9405a5c234e2913c5f008d31650f4be0234a8ee49bf108d2327e998cc23470a895d1608b15425642fc22c39c22f4dc08b07b4d57d1022c043d0867b08afa7fe0006c22bd01af3f2008aeda3e6482822b9d5da20e308ae1214fac6822b6c069c53108ad4f87958fc22b3c174154108ac929b518d022b0d90bf6f308abdb547ef6422ae0740ec1c08ab29b687794222b4c1ea20f088a7dc3cfe602228a7ac6eb708898b9e01a682224f238cf930888eee2dc12022228a6f3570088857b8c0d38222038e54e390887c61d04a20221dfd8ccbe008873a0b1af64221bd84f4feb0886b37c4da6c2219c90d33dc08863267692682217cf9c215c0885b6c05c0302215ebc574b508854077c855c22141d4464b30884cf7a86040221263c3ec03088463b1150c0220f9e8be1930883b7a7d4378220e238b69b208835b4f96a80220cbba4abf4088303aa4953c208b6634b2b20822b08b92548208a227acc6d082261bf3ca042088ef952b470822170861b1c2087cc7d9e180821d0209f82c2086b806944608216c7e398d02085398dcfa308213103816bc2084514618000820f83fe588422037300f76a0880c1c35ac9022029ce46ec8
def far:List (List Window):=arcBlanks 117 (arcRows 117 13 35 0x208fe72cc58d0823dc3bf3c18208efc5fab9b0823a25f48ab8208e1848c59308236a30bb464208d3aebb6f5082333b0c0c10208c644870720822feded6ac8208b945ad6590822cbb96b744208acb1a5de9) 35 0
theorem valid:Taxed our9_7_4 214 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_7_4
def our9_7_4Last:Trial:=⟨1500,18,11,7,[]⟩
namespace Pour9_7_4Last
def home:List (List Window):=[[⟨1,87,3440,3440,1033078575,4,1⟩,⟨88,214,3480,8520,2917983416,1,1⟩],[⟨2,138,5480,5480,3267362364,1,1⟩,⟨139,214,5520,8520,4085515148,1,1⟩],[⟨2,201,8000,8000,5097200180,5,1⟩,⟨202,214,8040,8520,5261885153,1,1⟩]] ++ arcRows 214 85 3 0x25693ca505980959c6fff289c25650091ec1e0938ba984cc0824e0d9735a6b0937b3738474024dc09d3e50f091683218e77c2458148850b209158877e79d4245434918ae009149328dc0a024506a1a9aa308f3a33f121a423ccb54da8e608f2b8c4f71b823c91653f3b908f1d3c4bbd8423c58d55bf4808f0f448507f023421a7a440608d01a595fca8233ebde7999908cf460149430233b77c29dd008ce77491a6e42338482ed6fb08cdae3986bac23352f4e50a108cceadadddf423322d41718508ac2d350067822af4226c99c08ab754f5207422ac6e1ad63e08aac330a941422a9b137ba9f08aa16df3bd3022a70b94ea0508a970608734c22a37815fbf708a89041b509822a10fb56f9708a7f908da5e4229ebe52144908a767909cea8229c83f535a808a6dbdaaad1c221a60a2c053088655e73c9602218545846b50885d5b4cfe9c22165f0bd03c08855b3fd3c58221480aa67d20884e68242c082212b9165c9b08847773282b022110825264008840e060c144220f6d9cdc9d08836f291bf7c220d06a73fec0883157c8d034220baa7846ce0882c10ab0d24220a62f91cfc088271b43133c22092f9cfb7308822751a851820880fb404160821e1b22acf02087026522aa0821a099b16f8208606a78ac6082163bf741642084b50ae3b20821132ae36c82083e7c306a90820e1865ebf02083277299120820b2e35c27c208272244993082086bb164082201c595121d
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our9_7_4Last 214 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_7_4Last
def our9_7_4L:LastTax:=⟨our9_7_4Last,214,90,Pour9_7_4Last.valid,by decide+kernel⟩
def our9_7_4Go:GardenThird:=⟨our9_7_4,214,90,Pour9_7_4.valid,our9_7_4L,17839427329720320,by decide+kernel⟩
def our9_8_4:Trial:=⟨2314,17,8,7,[13,8,2]⟩
namespace Pour9_8_4
def home:List (List Window):=[[⟨14,42,520,1640,885135151,1,1⟩,⟨43,213,1680,8480,3606516516,1,1⟩],[⟨9,75,320,2960,1663081261,4,1⟩,⟨76,213,3000,8480,5045384809,1,1⟩],[⟨3,38,165,1480,1788745936,4,1⟩,⟨39,213,1520,8480,6489597617,1,1⟩],[⟨2,170,231,6760,4678682267,4,1⟩,⟨171,213,6800,8480,7946236462,1,1⟩]] ++ arcRows 213 84 4 0x8fb087216e0c23ea016c4a4308f9f98e0731023e5d0314ab908f8efd74f05023e1b3c148a008f7b5375e43823dcd7af1d9608d6b7efb9a442358ed11e1c408d5bfeb42ab42355179549df08d4cd33dd188235157604afd08d3dfd31e5e4234dac9895cd08d2f7d247d24234a17627d9c08d2153a3ff6c234697e0db6808b138138ab2422c32e34ec6708b06066404d422bfda7e2b3a08af8e3a0300422bc9cda22eb08aec195f2d6422b975643ab908adfa809f9a422b66435796c08ad38fff87e822b369643ed408ac7d19391ac22b08503f1c608abc6d0d34cc22adb724a0a908ab162a557a4222affd2924f088a6b284c93822285f15c48d08897a98c80742224afe0d2aa0888deba8489422224b7e44eb088848671a880221ffd4312430887b79c15cb0221dc521d36708872c5526394221ba30526f60886a68bd7e10221996ce7b7b088626373f9742217a054a8f30885ab4b9ac382215bf625452088535b9e0ffc2213f3b417c10884c56f4659022123cf66b9108845a54ad5f0220f7d50ce930883afa838440220e04c6895b088353ec0b4b8220c9f4a8cf30882fce02a450208b4c3ba6c20822aa58ad1c0208a0adaee4e08225c21d0c442088da48597b082211ff1dbec2087b97f67e80821cbaa9a6c02086a754176c082168f08897c20852c62e33b08212dfbb2ec0208446328a8c0820f5bdf26c420836a05162d0880bfc76c3fc2202960126d4
def far:List (List Window):=arcBlanks 117 (arcRows 117 13 35 0x208fd56840660823d7d8ee248208eeb0d0baf08239e1942b38208e076c511d08236608d05c4208d2a8a03a808232fa8207a0208c546665bb0822faf6c5424208b84fdaee10822c7f3420a8208abc47a824) 35 0
theorem valid:Taxed our9_8_4 213 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_8_4
def our9_8_4Last:Trial:=⟨1500,19,11,7,[]⟩
namespace Pour9_8_4Last
def home:List (List Window):=[[⟨1,94,3720,3720,1074254477,4,1⟩,⟨95,213,3760,8480,2911122838,1,1⟩],[⟨2,142,5640,5640,3314751128,1,1⟩,⟨143,213,5680,8480,4075876556,1,1⟩],[⟨2,205,8160,8160,5148404948,4,1⟩,⟨206,213,8200,8480,5249391147,1,1⟩]] ++ arcRows 213 85 3 0x2568bcbdac6c0939a7befa20024e48668ba3d09389cc27b0a024e064e53cca09179700179dc245b9b86d39409166838d3ee82457ab86e71a09156eddc44c82453d0b9384108f47ad4ae3a823d00b48e1e408f38c283ce5023cc5b601fa208f2a2e2e223023c8c128412208f1bf0ed300823c53cc99b0308d0e0b603a502341ce6b750a08d007e222794233e7633f4ff08cf349c92694233b344805a908ce66ee64128233808cb391808cd9ee04dabc2334f3dfa55c08ccdc7aa167822b1f5a5ba8508ac1fc541fb822af0e3c109008ab68c794f6822ac3dbf2ba208aab7887266822a98449348008aa0c0e1146022a6e1f1a2cc08a9665df001022a35278b04408a8873a5505822a0ed0f738e08a7f0bb2a800229e9e8249fb08a75ff455ccc229c66da7fbd0886d4e7852a4221a461c01d108864f94f137822183c44635b0885cffb17f4422164949adbe088556166919422146d18f0460884e1e0e0cb02212a79482a8088473518d3942210f891eba708840a5bfb56c220f5fd75c1508836c168a06c220cfb27301e088312cd22064220ba075325b0882beb6a0e2c220a5a53facc08826fb3c5c7c220928372a260882259d4a1fc2088096f78020821e0426f1a42086fd24a2f508219f676b7602086024f0068082162c3cb4542084b1bd8ac60821126dad81c2083e520ecfd0820e0f12b34020832565fe8a0820b27115ae02082709a6c92082086677bbf02201c47ed590
def far:List (List Window):=arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid:Taxed our9_8_4Last 213 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_8_4Last
def our9_8_4L:LastTax:=⟨our9_8_4Last,213,90,Pour9_8_4Last.valid,by decide+kernel⟩
def our9_8_4Go:GardenThird:=⟨our9_8_4,213,90,Pour9_8_4.valid,our9_8_4L,14433818571883776,by decide+kernel⟩
def our9_9_4:Trial:=⟨2275,18,8,7,[12,7]⟩
namespace Pour9_9_4
def home:List (List Window):=[[⟨13,41,480,1600,866922621,1,1⟩,⟨42,212,1640,8440,3567576853,1,1⟩],[⟨8,71,280,2800,1604022184,4,1⟩,⟨72,212,2840,8440,4991017729,1,1⟩],[⟨2,36,165,1400,1725779417,4,1⟩,⟨37,212,1440,8440,6419874849,1,1⟩],[⟨2,188,231,7480,4885408764,4,1⟩,⟨189,212,7520,8440,7861198951,1,1⟩]] ++ arcRows 212 84 4 0x8fade4559ebc23e95bbb942708f9d0e04e17023e5306bd32908f8c8a034f1023e119c5995c08f78fd827e8023dc44fc7aea08d693f39211023585fdb1d4d08d59d49ff61023548fb9d9af08d4abe563cf42350d4bfe79608d3bfcf65d6c234d2f133da108d2d91158c4c23499ed8790908d1f7b43622c22c62432c14408b11bc09616022c2bf43a72f08b0453ea687022bf702afef108af743620de422bc3706b3c508aea8ae3e1b422b913f2949b08ade2ada8fd822b60708186708ad223a6deac22b3105e18b308ac6759e835022b0300880bc08abb210ac49c22ad6617ef5208ab02626e48c222ab299490e088a5851e464422281595386d0889695cda40c22246cafaab20888ce5c4ec4022220bb79ade088838e0793b4221fc0cec6bd0887a8e71e228221d8be8b4b708871e6c2ba2c221b6cf108370886996972088221963ca4d55088619d650c882217704c93d008859fa7569ac22159243d38c08852acdd348c2213c96e153b0884bb3759ec0221215795ace088450cd32bc0220f5b7d66be0883a7834cbbc220de56fa4a108834c64d6980220c82654e560882f5f42ed5c208b31bf01560822a405e26102089f2bfaa6608225666a30a42088c4890db108220cda6aadc2087a61863730821c71ba9924208696433bcf0821654ea9b5420851eec595708212ae24f00420843ade1b560820f32d2e68c208360d3b73f0880bdbf98fcc22028ef4583b
def far:List (List Window):=arcBlanks 116 (arcRows 116 13 35 0x208fa8b9ecab0823ccfb0a6f8208ec0c7a1d5082393d34d880208ddf7d925208235c564a8c4208d04e036f908232684ad298208c30f05f0f0822f25e2bb8c208b63aad67d0822bfe16fa40208a9d0802b1) 35 0
theorem valid:Taxed our9_9_4 212 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_9_4
def our9_9_4Last:Trial:=⟨1500,23,11,7,[]⟩
namespace Pour9_9_4Last
def home:List (List Window):=[[⟨1,119,4720,4720,1209969657,4,1⟩,⟨120,212,4760,8440,2904246135,1,1⟩],[⟨2,202,8040,8040,3968343656,4,1⟩,⟨203,212,8080,8440,4066215656,1,1⟩],[⟨2,212,8440,8440,5236868897,4,1⟩]] ++ arcRows 212 85 3 0x24683cd5845d0919887dd341824640c3ee24409187eec846a023dff0569cb208f77a8c8e27423db2d395bbb08f64d50033e023d74285318608f5554390e0823d36ce0afb208f46280754d423cfac77052808f3751160910234c0172807508d28d00c91a023486bfc830e08d1aa58e843c2344ec3d723c08d0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ce5693ac98c22b7c96793f208ad8f8711f0822b4b870eb5808acce1a6015c22b1be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c221e7eb1fc8b08875857eb2b4221c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20208920d005e7082223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far:List (List Window):=arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid:Taxed our9_9_4Last 212 90:=
 taxTest.sound (M:=home) (N:=far) Kq
end Pour9_9_4Last
def our9_9_4L:LastTax:=⟨our9_9_4Last,212,90,Pour9_9_4Last.valid,by decide+kernel⟩
def our9_9_4Go:GardenThird:=⟨our9_9_4,212,90,Pour9_9_4.valid,our9_9_4L,11028209814047232,by decide+kernel⟩
def our9Next:ℕ→ℕ→GardenThird
 | 11,3=>our9_11_3Go
 | 12,3=>our9_12_3Go
 | 13,3=>our9_13_3Go
 | 14,3=>our9_14_3Go
 | 5,4=>our9_5_4Go
 | 6,4=>our9_6_4Go
 | 7,4=>our9_7_4Go
 | 8,4=>our9_8_4Go
 | 9,4=>our9_9_4Go
 | _,_=>tinyGardenThird
theorem garden4_9:GardenFour 9 4:=by
 refine⟨our9,220,93,23839427329720320,our9Next,
  ⟨by decide,by decide,Biv.reduced_4_9⟩,Pour9.valid,?_⟩
 decide+kernel
end Aster71.Tests
