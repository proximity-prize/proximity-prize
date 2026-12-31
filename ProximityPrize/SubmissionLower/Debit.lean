import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.Slateord9_14
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def goodLast(V:Trial):=V.Checked∧limits V (fun e v=>decide (graphI e v (V.price v) true))=true
structure Voucher(b u floor:ℕ) where
 degree:ℕ
 weight:ℕ
 amount:ℕ
 proof:Swell.JointPlan b u floor degree weight amount ∨
  Contact.JointCertificate 132023 b u floor degree weight amount
def listed{b u floor:ℕ}(xs:List (Voucher b u floor))(e v p:ℕ):=
 xs.any fun x=>decide (x.degree=e∧x.weight=v∧x.amount≤p)
def secondI(W V:Trial)(b u n floor e v:ℕ):=
 let burden:=n+251+V.price (109-u-v)
 let m:=target-burden-1
 decide (graphI e v (W.price v) true ∨
  (V.r≤b+e∧V.t≤u+v∧Ahead b u floor V.z∧Ahead e v (W.price v) V.z ∧
   burden<target ∧
   (graphI e v m true∨(v≤4∧e≤27∧due v≤ m) ∨
    (priority b u<priority e v∧primary.price v≤ m) ∨
    (e=b∧v=u∧n≤m) ∨
    (v=6∧2≤e∧e≤5∧income e v≤m))))
def passesI(W:Trial)(A U:ℕ)(next:ℕ→ℕ→Trial)
  (b u n floor:ℕ)(xs:List (Voucher b u floor)):=
 decide (W.r≤b∧W.t≤u∧Ahead b u floor W.z ∧
   n+251+W.price (if U=0 then 109-u else U)<target) &&
  limits W (fun e v=>
   decide (v≤12∧e≤broad.limit v∧(A=0∨Below e v (251+e) (109+v) (W.price v))) &&
    (listed xs e v (W.price v) || secondI W (next e v) b u n floor e v))
def Support(b u floor A U:ℕ):=
 (A=0∧U=0)∨(0<A∧0<U∧ ∃s,s≤floor∧Contact.TwinPlan b u s A U)
structure Bill(b u n floor:ℕ):Prop where
 ready:∃(W:Trial) (A U:ℕ) (xs:List (Voucher b u floor)) (next:ℕ→ℕ→Trial),
  Support b u floor A U∧Trimmed W A U∧(∀e v,goodLast (next e v)) ∧
   passesI W A U next b u n floor xs=true
end Aster71.Tests
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}
theorem voucher_reject(τ:Trace ρ fam D S)(src:Source ρ fam R E)
  (h:Rich fam jets R H n)(g:Rich fam jets R G p)(hc:IsRelPrime (toE H) (toE G))
  {xs:List (Voucher H.totalDegree (Raw.index H) n)}
  (he:listed xs G.totalDegree (Raw.index G) p=true):False:=by
 obtain⟨x,_,hx⟩:=List.any_eq_true.mp he
 obtain⟨b,u,m,hp⟩:=x
 change decide (b=G.totalDegree∧u=Raw.index G∧m≤p)=true at hx
 obtain⟨rfl,rfl,hm⟩:=of_decide_eq_true hx
 have hg:Rich fam jets R G m:=⟨g.toAtom,g.full,hm.trans_lt g.large⟩
 rcases hp with hp|hp
 · let d:=131071+D.natDegree
   have hd:d≤132023:=(Nat.add_le_add_left τ.wide 131071).trans (by decide)
   by_cases ht:(H.totalDegree+Raw.index H)*178295≤altitude d H
   · exact hp.1.sound.not_ge (tall_cost h src ht hd τ.fits).le
   by_cases ht':(G.totalDegree+Raw.index G)*178295≤altitude d G
   · exact hp.2.1.sound.not_ge (tall_cost hg src ht' hd τ.fits).le
   obtain⟨q⟩:=src.table
   apply τ.joint h hg hc q
   apply hp.2.2 _ _ τ.wide
   · rw[mul_add]
     exact Nat.add_le_add (altitude_degree _ h.prime.ne_zero)
      (altitude_degree _ g.prime.ne_zero)
   · have hlt:=Nat.add_lt_add (lt_of_not_ge ht) (lt_of_not_ge ht')
     rw[←Nat.add_mul] at hlt
     rw[show H.totalDegree+G.totalDegree+(Raw.index H+Raw.index G) =
       H.totalDegree+Raw.index H+(G.totalDegree+Raw.index G) by omega]
     exact hlt
 have hf:Contact.Fits fam 132023:=
  fun z hz=>(τ.fits z hz).trans ((Nat.add_le_add_left τ.wide 131071).trans (by decide))
 exact joint_reject src h hg hc hp le_rfl hf
end Aster71.Swell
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
end Aster71.Contact
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section Arc181
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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
theorem Seed.start_max(hr:Seed f y R)(g:Concrete k f y)
  (hit:∃H,Excess f y R 1 H primary∧(index H≤12∧H.totalDegree≤broad.limit (index H))):
  ∃H,Rich f y R H (primary.price (index H))∧possible broad H.totalDegree (index H) ∧
   index H≤12∧ShortPick f y R H:=by
 classical
 let grade:=fun (G:MvPolynomial Coord (Polynomial k))=>priority G.totalDegree (index G)
 let s:=(range 16380).filter fun n=> ∃H,Excess f y R 1 H primary∧(index H≤12∧H.totalDegree≤broad.limit (index H))∧grade H=n
 have inside {G} (h:Excess f y R 1 G primary) (hl:(index G≤12∧G.totalDegree≤broad.limit (index G))):grade G∈s:=by
  refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,hl,rfl⟩
  have:=h.toAtom.degree hr
  unfold grade priority
  omega
 obtain⟨J,hJ,hj⟩:=hit
 have hs:s.Nonempty:=⟨_,inside hJ hj⟩
 obtain⟨A,hA,hp,ha⟩:=(mem_filter.mp (max'_mem s hs)).2
 let counts:=(range (f.labels.card+1)).filter fun c=>
  ∃G,Atom R G∧G.totalDegree=A.totalDegree∧index G=index A∧(hits f y G).card=c
 have belongs {G} (hG:Atom R G) (hd:G.totalDegree=A.totalDegree)
   (hu:index G=index A):(hits f y G).card∈counts:=by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),G,hG,hd,hu,rfl⟩
  exact card_le_card (filter_subset _ _)
 have hnonempty:counts.Nonempty:=⟨_,belongs hA.toAtom rfl rfl⟩
 obtain⟨H,hH₀,hb,hu,hm⟩:=(mem_filter.mp (max'_mem counts hnonempty)).2
 have hi:index H≤12∧H.totalDegree≤broad.limit (index H):=by rwa[hu,hb]
 have hH:Excess f y R 1 H primary:=by
  refine⟨hH₀,by simpa using hH₀.divides,?_⟩
  rw[sites_one,hu,hm]
  have hh:=hA.large
  rw[sites_one] at hh
  exact hh.trans_le (le_max' counts _ (belongs hA.toAtom rfl rfl))
 have hh:ShortPick f y R H:=by
  constructor
  · intro G hG hgg hlt
    by_contra! h
    have hg:Excess f y R 1 G primary:=⟨hG,by simpa using hG.divides,by rwa[sites_one]⟩
    rw[hb,hu] at hlt
    exact hlt.not_ge ((le_max' s _ (inside hg hgg)).trans ha.ge)
  · intro G hG hd hw
    rw[hm]
    exact le_max' counts _ (belongs hG (hd.trans hb) (hw.trans hu))
 obtain⟨h₁,_⟩:=(show Excess f y R 1 H focusOnly from ⟨hH.toAtom,hH.joint,
  (by change 2000*index H*1000000000000≤2360*index H*1000000000000;omega:focusOnly.price (index H)≤primary.price (index H)).trans_lt hH.large⟩).focus g hr
  PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
 exact⟨H,⟨h₁.toAtom,h₁.full,by rw[←sites_one];exact hH.large⟩,h₁.possible (W:=broad) hr hi.2,hi.1,hh⟩
end Aster71.Raw
end
end
end Arc181
section BillAdvance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
variable{D:Polynomial k}{S:Banner.Axis k}
end Aster71.Contact
end
end BillAdvance
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable {fam:Family} {ρ:K →+* k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
variable {p q:ℕ}
variable {ι:Type} [Fintype ι] {pin msg:ι→k} {r₀:ι→ℕ}
variable {A U M L:ℕ}
open Banner Biv Swell
variable {μ:ι→ℕ} {D:Polynomial k} {S:Axis k} {δ₀:ℕ}
theorem reserve_total (d n:ℕ):
  columns a w w d n≤(∑i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
   finrank k (reserve pin msg (fun i=>m-e*μ i) H a w d n):=by
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n)
  (W:=reserve pin msg (fun i=>m-e*μ i) H a w d n) (P:=T) f (by
   intro F hF hh
   refine in_reserve.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 exact ht
theorem hybrid_rank (hm:TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
  (hh:Atom R H) (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144) (d n:ℕ):
  p*(∑i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
  q*(∑i,shortCost A U (M-r*μ i))≤262144*δ:=by
 let rankCost (i:ι):=leftRank H a w d n (m-e*μ i) (pin i) (msg i)
 let rightCost (i:ι):=shortCost A U (M-r*μ i)
 have hb:p*(∑i,rankCost i)+q*(∑i,rightCost i)≤262144*δ:=by
  rw[mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun i _=> ?_
  obtain⟨t,ht,hbal⟩:=hm.enough
  have hr:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
   hm.degree hm.width (hp i) hbal (show m-e*μ i-μ i≤t by omega)
   (physical k a w w d n) phys_le
  have hl:=hm.tariff _ (contact_bound hh (hp i).divides)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  have hx:=(Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
  rw[mul_add,add_right_comm] at hx
  exact Nat.le_of_add_le_add_right hx
 exact hb
theorem hybrid_surplus (hh:Atom R H) (hD:0<D.natDegree)
  (ha:w≤a) (hw:w-Raw.index H≤a-H.totalDegree) (hl:a≤l)
  (hb:H.totalDegree≤a) (hu:Raw.index H≤w)
  (hr: ∑i,leftRank H a w (131071+D.natDegree) (n+D.natDegree*a) (m-e*μ i)
   (pin i) (msg i)≤262144*δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
   credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lower a w (131071+h) (n+h*a)
 have h₂:=residual_columns hn (w-u) h
 have h₃:=full_rank hD ha le_rfl hl
 have h₄:=full_rank hD hw (Nat.sub_le _ _) hl
 have h₅:=(reserve_total (H:=H) (131071+h) (n+h*a)).trans (Nat.add_le_add_right hr _)
 have h₆:=archive_rank (l:=l) hh hD hb hu S.stable pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
  (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
  (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg
theorem unit_precision (α β:k):Precision α β 1 0:=by
 constructor
 · rw[pow_zero];exact one_dvd _
 rw[map_one,pow_one,lineX,C_dvd_iff_dvd_coeff]
 intro h
 have hh:=h 0
 simp only[coeff_one,if_pos rfl] at hh
 have:=Polynomial.natDegree_le_of_dvd hh (by simp)
 simp[localX] at this
theorem rise (hh:h≤952) (H:Form k):
  altitude 132023 H≤altitude (131071+h) H+952*H.totalDegree:=by
 apply altitude_iff.mpr
 intro x hx
 have hb:=Raw.ceiling (131071+h) H x hx
 have ht:x.sum (fun _ v=>v)≤H.totalDegree:=Finset.le_sup (f:=fun y:Shape=>y.sum fun _ v=>v) hx
 change Finsupp.degree x≤H.totalDegree at ht
 nlinarith only[hb,Nat.mul_le_mul_left 952 ht,Nat.zero_le (h*Finsupp.degree x)]
variable {o:Tiers} {μ₀:I→ℕ}
theorem hybrid_reject (τ:Swell.Trace ρ fam D S) (hh:Rich fam jets R H n)
  (g:Concrete k fam jets) (hdeg:H.totalDegree≤a)
  (hc:Allows H.totalDegree (Raw.index H) 0 0 n p)
  (ht:o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ₀ i))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H) m e+D.natDegree*a):
  finrank k (archive (grid ρ) (word ρ fam) (fun i=>m-e*μ₀ i) H D
   (S.swap l) l a w (131071+D.natDegree) b) ≤
  (l+1)*o.cap+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (b-altitude (131071+D.natDegree) H):=by
 let V:=archive (grid ρ) (word ρ fam) (fun i=>m-e*μ₀ i) H D
   (S.swap l) l a w (131071+D.natDegree) b
 have ht':=ht
 simp only[Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
 obtain⟨⟨⟨_,_,_,_,hu,_,hw,_⟩,_⟩,_⟩:=ht'
 have hn:¬ toE H∣toE (1:Form k):=by
  rw[map_one]
  exact fun hd=>hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
 have ho:Raw.index (1:Form k)=0:=by simp[Raw.index,weightedTotalDegree]
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by simp[altitude,weightedTotalDegree]
 obtain⟨U,hU,hi,hj⟩:=τ.step (V:=V) (b:=b) hh g hn
  (by omega:H.totalDegree≤a) (by omega:Raw.index H≤w)
  (by rw[totalDegree_one,ho];exact hc) ht hμ
  (fun i=>unit_precision _ _) (by rw[hx,add_zero];exact ha)
  (by rw[hx,add_zero];exact hb) (by simp only[add_zero];exact le_rfl)
 have he:=hU.trans (show V≤physically k l a w (131071+D.natDegree) b from archive_le)
 have hz:=layer_stop (H:=H) (r:=0) he (fun P hP=>hj P hP.1)
 rw[layer_start he] at hz
 exact hi.trans (Nat.add_le_add_left hz _)
structure Joined (b u n A U L h:ℕ):Prop where
 witness:∃(a w l m e M r p q δ δ₀ x:ℕ) (o:Tiers),
  0<r∧M≤186∧w≤a∧w-u≤a-b∧a≤l ∧
  TwinMeter b u a w m e A U M r p q δ ∧
  Allows b u 0 0 n x∧o.test b u a w l e x (w/3) (2*w/3)=true ∧
  Biv.allowed (131071+h) L m e∧L+131071*(a-b)≤limitAt (131071+h) L m e ∧
  Good b u a w l m e δ₀ o.cap L h ∧
  0<p∧262144*δ+q*(132023*degBox A U) ≤
     p*(262144*δ₀)+q*((M*178295-r*(L+952*b))*sizeBox A U)
structure JointSeed (b u n A U:ℕ):Prop where
 reduced:A+b≤251∧U+u≤109
 tall:Below b u (251+b) (109+u) n
 care:∀L h,h≤952→(131071+h)*b≤L→ L≤(b+u)*178295→Joined b u n A U L h
theorem JointSeed.seed (src:Source ρ fam R E) (h:Rich fam jets R H n)
  (fit:Fits fam 132023) (τ:Swell.Trace ρ fam D S)
  (s:JointSeed H.totalDegree (Raw.index H) n A U):
  ∃F:Form k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178295≤altitude 132023 H
 · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
 let d:=131071+D.natDegree
 let L₀:=altitude d H
 have hd:d≤132023:=by have:=τ.wide;unfold d;omega
 have hl:=(altitude_mono hd H).trans (le_of_not_ge ht)
 obtain⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hgood,hp,hsum⟩:=
  (s.care L₀ _ τ.wide (altitude_degree _ h.prime.ne_zero) hl).witness
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 let cap:=limitAt d L₀ m e+D.natDegree*a
 have hrank:=hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
 let v:= ∑i,shortCost A U (M-r*μ i)
 have he:v<columns A U U 132023 (M*178295-r*altitude 132023 H):=by
  by_contra! hle
  have hcol:=(linear_lower A U 132023 (M*178295-r*altitude 132023 H)).trans
   (Nat.add_le_add_right hle _)
  have hshift:=Nat.sub_le_sub_left (Nat.mul_le_mul_left r (rise τ.wide H)) (M*178295)
  have hv:=Nat.mul_le_mul_left q ((Nat.mul_le_mul_right (sizeBox A U) hshift).trans hcol)
  rw[mul_add q] at hv
  have hb: ∑i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i) ≤
    262144*δ₀:=by
   apply Nat.le_of_mul_le_mul_left _ hp
   unfold v at hv
   change q*((M*178295-r*(L₀+952*H.totalDegree))*sizeBox A U)≤q*(∑i,shortCost A U (M-r*μ i))+q*(132023*degBox A U) at hv
   omega
  obtain⟨g⟩:=src.table
  have hz:=hybrid_reject (b:=cap) τ h g hm.degree hx htest hμ had rfl
  exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
   hb hbound hgood)
 obtain⟨F,hF,h0,hg⟩:=split_right (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i=>M-r*μ i) he
 obtain⟨x,hx⟩:=support_nonempty.mpr h0
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨ha,hh⟩:=(physical_iff hp).mp hF
 obtain⟨ht,hu⟩:=full_box.mp ha
 have hH:=h.prime.ne_zero
 have hx (j:ℕ):altitude 132023 (H^j*F)=j*altitude 132023 H+altitude 132023 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
    ih,Nat.succ_mul]
   omega
 have hf:altitude 132023 (H^r*F)<M*178295:=by
  rw[hx]
  omega
 have hk:altitude 132023 (H*F)<M*178295:=by
  rw[altitude_mul hH h0]
  have:=Nat.mul_le_mul_right (altitude 132023 H) (show 1≤r from hr)
  omega
 have had:accepts (grid ρ) (word ρ fam) M (H^r*F):=by
  intro i
  rw[map_mul,map_pow]
  refine(pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw[mul_comm (μ i)];omega)).trans ?_
  rw[pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
 refine⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
 · rw[totalDegree_mul_of_isDomain hH h0]
   have:=s.reduced.1
   omega
 · rw[index_mul hH h0]
   have:=s.reduced.2
   omega
 intro z hz
 have hv:eval (jets z) (toE (H^r*F))=0:=by
  rw[←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46272) hz (fit z hz) (by decide)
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
 bill:ℕ
 left:ℕ
 price:ℕ
 tiers:Tiers
theorem Good.linearAffine {slope k₀ i' h' k':ℕ} (hp:0<p+q)
  (hj:OnLine p q i j k₀) (hh:OnLine p q i' h' k')
  (hi:Biv.allowed (131071+i') i m e) (hd:Biv.allowed (131071+h') j m e)
  (hk:Biv.allowed (131071+k') k₀ m e)
  (h₀:Good b u a w l m e (δ+slope*i) c i i')
  (h₁:Good b u a w l m e (δ+slope*k₀) c k₀ k'):
  Good b u a w l m e (δ+slope*j) c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hδ:OnLine p q (δ+slope*i) (δ+slope*j) (δ+slope*k₀):=
  (OnLine.fixed p q δ).add (hj.scale slope)
 have hr:=((((((ht.right (sizeBox (a-b) (w-u))).add
  (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
  (hδ.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (poleBox a w))
 have hs:=(((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
  (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
  (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
 exact hr.below.strict hs hp h₀ h₁
theorem Good.trapezoidAffine {slope:ℕ} (hs:Biv.allowed 131071 j m e)
  (hi:i=131071*b∨132023*b≤ i) (hj:max i (132023*b)≤j)
  (h₀:Good b u a w l m e (δ+slope*i) c i 0)
  (h₁:Good b u a w l m e (δ+slope*max i (132023*b)) c (max i (132023*b)) 952)
  (h₂:Good b u a w l m e (δ+slope*j) c j 0)
  (h₃:Good b u a w l m e (δ+slope*j) c j 952)
  (hh:h≤952) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  Good b u a w l m e (δ+slope*L) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_down hs (hh₀.trans hr) hh
 have hy:=allowed_down hs le_rfl hh
 have hA:=Good.linearAffine hp (lower_line hh hq hi) hq
  (allowed_down hs (hl.trans hr) (by decide)) hx
  (allowed_down hs hj le_rfl) h₀ h₁
 have hB:=Good.linearAffine hp (OnLine.fixed p q j) hq
  (allowed_down hs le_rfl (by decide)) hy
  (allowed_down hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact Good.linearAffine hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB
def Bridge.test (b u n A U i:ℕ) (y:Bridge):=
 let⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩:=y
 let slope:=(q*r*massFast A U+262144*p-1)/(262144*p)
 decide (0<r∧M≤186∧w≤a∧w-u≤a-b∧a≤l∧U≤A ∧
  (i=131071*b∨132023*b≤ i)∧max i (132023*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295 ∧
  Allows b u 0 0 n x∧0<p ∧
  262144*δ+q*(132023*degFast A U)+q*r*(952*b)*massFast A U ≤
   p*(262144*δ₀)+q*(M*178295*massFast A U)) &&
  o.test b u a w l e x (w/3) (2*w/3) &&
  corner b u a w l m e (δ₀+slope*i) o.cap i 0 &&
  corner b u a w l m e (δ₀+slope*max i (132023*b)) o.cap (max i (132023*b)) 952 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 0 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 952 &&
  twinMeterTest b u a w m e A U M r p q δ
theorem Bridge.sound {y:Bridge} (hy:y.test b u n A U i=true) (hh:h≤952)
  (hl:i≤L) (hr:L≤y.top) (hd:(131071+h)*b≤L):
  Joined b u n A U L h:=by
 rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩
 let slope:=(q*r*massFast A U+262144*p-1)/(262144*p)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hy
 obtain⟨⟨⟨⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp,hs⟩,ho⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hy
 change L≤j at hr
 have had:Biv.allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hb:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
  unfold limitAt
  omega
 refine⟨a,w,l,m,e,M,r,p,q,δ,δ₀+slope*L,x,o,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,ho,
  allowed_down had hr hh,hb,Good.trapezoidAffine had hi hj (corner_sound hw hu h₀)
  (corner_sound hw hu h₁) (corner_sound hw hu h₂) (corner_sound hw hu h₃) hh hl hr hd,hp,?_⟩
 have hdiv:q*r*massFast A U≤p*(262144*slope):=by
  have hm':0<262144*p:=by omega
  have h1:262144*p*slope+(q*r*massFast A U+262144*p-1)%(262144*p) =
    q*r*massFast A U+262144*p-1:=Nat.div_add_mod ..
  have h2:=Nat.mod_lt (q*r*massFast A U+262144*p-1) hm'
  have h3:262144*p*slope=p*(262144*slope):=by ring
  omega
 have hL:q*r*massFast A U*L≤p*(262144*(slope*L)):=by
  have hmul:=Nat.mul_le_mul_right L hdiv
  have h1:p*(262144*slope)*L=p*(262144*(slope*L)):=by ring
  omega
 have hsub:M*178295≤(M*178295-r*(L+952*b))+r*(L+952*b):=by omega
 have hqsub:=Nat.mul_le_mul_left q (Nat.mul_le_mul_right (massFast A U) hsub)
 have heq1:p*(262144*(δ₀+slope*L))=p*(262144*δ₀)+p*(262144*(slope*L)):=by ring
 have heq2:q*(((M*178295-r*(L+952*b))+r*(L+952*b))*massFast A U) =
   q*((M*178295-r*(L+952*b))*massFast A U)+q*r*massFast A U*L+q*r*(952*b)*massFast A U:=by ring
 rw[deg_fast hU,mass_fast hU]
 omega
def bridges (b u n A U j:ℕ):ℕ→ List Bridge→Bool
 | i,[]=>decide (j≤ i)
 | i,y::ys=>y.test b u n A U i && bridges b u n A U j (y.top+1) ys
theorem bridges.sound {ys:List Bridge} (hy:bridges b u n A U j i ys=true) (hh:h≤952)
  (hi:i≤L) (hl:L<j) (hd:(131071+h)*b≤L):Joined b u n A U L h:=by
 induction ys generalizing i with
 | nil=>
  rw[bridges,decide_eq_true_eq] at hy
  omega
 | cons y ys ih=>
  rw[bridges,Bool.and_eq_true] at hy
  by_cases hx:L≤y.top
  · exact y.sound hy.1 hh hi hx hd
  exact ih hy.2 (by omega)
def Band (b u n A U i j:ℕ):=
 ∀L h,h≤952→i≤L→ L<j→(131071+h)*b≤L→Joined b u n A U L h
theorem bandOf (ys:List Bridge) (hy:bridges b u n A U j i ys=true):
  Band b u n A U i j:=
 fun _ _ hh hi hl hd=>bridges.sound hy hh hi hl hd
theorem Band.append (s:Band b u n A U i j) (t:Band b u n A U j l):
  Band b u n A U i l:=by
 intro L h hh hi hl hd
 rcases lt_or_ge L j with hj | hj
 · exact s _ _ hh hi hj hd
 exact t _ _ hh hj hl hd
theorem bridged (hy:Band b u n A U (131071*b) j)
  (ht:(A+b≤251∧U+u≤109)∧Tests.Below b u (251+b) (109+u) n∧(b+u)*178295<j):
  JointSeed b u n A U:=
 ⟨ht.1,ht.2.1,fun L h hh hd hl=>hy L h hh
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩
end Aster71.Contact
end
end
section
set_option linter.all false
set_option Elab.async false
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
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
    exact⟨a,w,m,e,δ,hm,hg,by unfold Below at s1 ⊢;omega,s2⟩⟩
end Aster71.Tests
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
theorem compactSecondAux(src:Source ρ fam R E)(fit:Fits fam 132023)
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
theorem compactSecond(src:Source ρ fam R E)(fit:Fits fam 132023)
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
theorem advanceCompact{floor:ℕ}(src:Source ρ fam R E)(fit:Fits fam 132023)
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
theorem climbRich(src:Source ρ fam R E)(fit:Fits fam 132023)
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
