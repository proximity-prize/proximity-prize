import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.EntryPocket
set_option autoImplicit false
section
set_option autoImplicit false
section
-- TwinMeter
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TwinMeter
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
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
variable{A U M L:ℕ}
def shortCost(a w m:ℕ):=cost a w w m
def leftRank(H:Form k)(a w d n m:ℕ)(α β:k):=
 finrank k ((physical k a w w d n).map
  (modTest H α β (a-H.totalDegree) (w-Raw.index H) m))
theorem split_pick(h₂:(∑i,leftRank H a w d n (r₀ i) (pin i) (msg i))+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<columns a w w d n):
  ∃F∈physical k a w w d n,¬H∣F∧ ∀i,∃G,lineX (pin i)^(r₀ i) ∣
   tube (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈physical k a w w d n,(∀i,f i F=0)→F∈multiple H a w d n:=by
  intro F hF hh
  apply factor_physical hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
  (P:=T) f he
 rw[physical_dim] at ht
 apply h₂.not_ge
 exact ht.trans (Nat.add_le_add le_rfl (multiple_dim ..))
theorem split_right(hs:(∑i,shortCost a w (r₀ i))<columns a w w d n):
  ∃F∈physical k a w w d n,F≠0∧ ∀i,lineX (pin i)^(r₀ i)∣tube (pin i) (msg i) F:=by
 by_contra! hx
 have ht:=simultaneous (P:=fun i=>Image (pin i) (r₀ i)) (V:=physical k a w w d n)
  (W:=(⊥ : Submodule k (Form k))) (fun i=>channel (pin i) (msg i) (r₀ i))
  (by
   intro F hF he
   rw[Submodule.mem_bot]
   by_contra hn
   obtain⟨i,hi⟩:=hx F hF hn
   exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
 rw[physical_dim,finrank_bot,add_zero] at ht
 apply hs.not_ge
 refine ht.trans (sum_le_sum fun i _=> ?_)
 exact(Submodule.finrank_mono (show _≤rangeAt (pin i) (msg i) a w w (r₀ i)
  from Submodule.map_mono phys_le)).trans (upper_dim ..)
structure TwinMeter(b u a w m e A U M r p q δ:ℕ):Prop where
 degree:b≤a
 width:u≤w
 enough:∃n,m≤n∧Balanced (a-b) (w-u) n
 tariff:∀j≤b+u,p*shortCost a w (m-e*j)+q*shortCost A U (M-r*j)
  ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)
def TwinGain(d L b u a w m e A U M r p q δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
  < p*columns a w w d n+q*columns A U U d (M*178286-r*L)
theorem TwinMeter.cover{μ:ι→ℕ}
  (h:TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
  (hh:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:TwinGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U M r p q δ):
  (∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬ H∣F∧congruent pin msg (fun i=>m-e*μ i) H F) ∨
  (∃F∈physical k A U U d (M*178286-r*altitude d H),F≠0 ∧
   ∀i,lineX (pin i)^(M-r*μ i)∣tube (pin i) (msg i) F):=by
 let n:=limitAt d (altitude d H) m e
 let rankCost (i:ι):=leftRank H a w d n (m-e*μ i) (pin i) (msg i)
 let rightCost (i:ι):=shortCost A U (M-r*μ i)
 have hb:p*(∑i,rankCost i)+q*(∑i,rightCost i)≤262144*δ:=by
  rw[mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun i _=> ?_
  obtain⟨t,ht,hbal⟩:=h.enough
  have hr:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
   h.degree h.width (hp i) hbal (show m-e*μ i-μ i≤t by omega)
   (physical k a w w d n) phys_le
  have hl:=h.tariff _ (contact_bound hh (hp i).divides)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  have hx:=(Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
  rw[mul_add,add_right_comm] at hx
  exact Nat.le_of_add_le_add_right hx
 by_cases he:(∑i,rightCost i)<columns A U U d (M*178286-r*altitude d H)
 · exact Or.inr (split_right (r₀:=fun i=>M-r*μ i) he)
 left
 apply split_pick (r₀:=fun i=>m-e*μ i)
 by_contra! hn
 have ht:=Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
 rw[mul_add,add_right_comm] at ht
 exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))
end Aster71.Contact
end
end TwinMeter
section TwinSeed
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
variable{A U M L:ℕ}
def TwinUsable(L b u n A U:ℕ):=
 ∃a w m e M r p q δ,0<r ∧
  TwinMeter b u a w m e A U M r p q δ ∧
  TwinGain 131994 L b u a w m e A U M r p q δ ∧
  Below b u (a+b) (w+u) n∧M≤186
structure TwinPlan(b u n A U:ℕ):Prop where
 reduced:A+b≤251∧U+u≤109
 tall:Below b u (251+b) (109+u) n
 care:∀L,131994*b≤L→ L≤(b+u)*178286→TwinUsable L b u n A U
theorem TwinPlan.seed(src:Source ρ fam R E)(h:Rich fam jets R H n)
  (fit:Fits fam 131994)(s:TwinPlan H.totalDegree (Raw.index H) n A U):
  ∃F:Form k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178286≤altitude 131994 H
 · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
 obtain⟨a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩:=
  s.care _ (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht)
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 rcases hm.cover h.toAtom hμ IRSProfile.card_index hg with
  ⟨F,hF,hn,he⟩|⟨F,hF,h0,hg⟩
 · exfalso
   obtain⟨table⟩:=src.table
   have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
   obtain⟨x,hx⟩:=support_nonempty.mpr hf
   have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
   obtain⟨hb₀,hh⟩:=(physical_iff hp).mp hF
   refine hb.sound.not_ge (regular_section h table.toSetup hb₀ hn ?_).le
   intro z hz h₁ h₂
   obtain⟨s,hc,hs⟩:=chosen ρ fam hz
   exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
    hs hc hμ he h₁ h₂ hh
 obtain⟨x,hx⟩:=support_nonempty.mpr h0
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨ha,hh⟩:=(physical_iff hp).mp hF
 obtain⟨ht,hu⟩:=full_box.mp ha
 have hH:=h.prime.ne_zero
 have hx (j:ℕ):altitude 131994 (H^j*F)=j*altitude 131994 H+altitude 131994 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
    ih,Nat.succ_mul]
   omega
 have hf:altitude 131994 (H^r*F)<M*178286:=by
  rw[hx]
  omega
 have hk:altitude 131994 (H*F)<M*178286:=by
  rw[altitude_mul hH h0]
  have:=Nat.mul_le_mul_right (altitude 131994 H) (show 1≤r from hr)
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
  exact sample_order (j:=0) (g:=46292) hz (fit z hz) (by decide)
   (by rw[mul_zero,add_zero];exact hf) had
 rw[map_mul,map_pow,eval_mul,eval_pow] at hv
 rw[map_mul,eval_mul]
 rcases mul_eq_zero.mp hv with h|h
 · rw[eq_zero_of_pow_eq_zero h,zero_mul]
 · rw[h,mul_zero]
theorem return_factor{S:Form k}(hr:Seed fam jets R)(g:Setup fam jets)
  (h:Rich fam jets S H n)(hb:Below H.totalDegree (Raw.index H)
   (251+H.totalDegree) (109+Raw.index H) n):H∣R:=by
 by_contra hn
 refine hb.sound.not_ge (regular_section h g (full_box.mpr ⟨hr.degree,hr.order⟩) hn ?_).le
 intro z hz _ _
 exact read_zero.mp (hr.vanishes z hz)
end Aster71.Contact
end
end TwinSeed
end
section
-- TwinProof
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TwinProof
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
open Finset Contact
variable{a b c d e f g h i j l m n p q r s t u v w A U M L δ r₁:ℕ}
theorem BelowLine.mul(h:BelowLine p q a b c)(v:ℕ):
  BelowLine p q (v*a) (v*b) (v*c):=by
 unfold BelowLine at *
 rw[mul_left_comm,mul_left_comm p,mul_left_comm q,←mul_add]
 exact Nat.mul_le_mul_left v h
def twinLeft(d L b u a w m e A U M r₁ p q δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
  +p*(d*degBox a w)+q*(d*degBox A U)
  < p*(n*sizeBox a w)+q*((M*178286-r₁*L)*sizeBox A U)
theorem twinLeft.sound(hx:twinLeft d L b u a w m e A U M r₁ p q δ):
  TwinGain d L b u a w m e A U M r₁ p q δ:=by
 have hx':=hx.trans_le (Nat.add_le_add
  (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
  (Nat.mul_le_mul_left q (linear_lower A U d (M*178286-r₁*L))))
 rw[mul_add,mul_add q] at hx'
 unfold TwinGain
 dsimp only
 omega
theorem twinInterpolation(h₁:twinLeft d i b u a w m e A U M r₁ p q δ)
  (h₂:twinLeft d l b u a w m e A U M r₁ p q δ)(h₃:Biv.allowed d l m e)
  (hf:r₁*l≤M*178286)(hi:i≤j)(hl:j≤l):
  TwinGain d j b u a w m e A U M r₁ p q δ:=by
 obtain⟨r,s,hr,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed r s d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hy:=(OnLine.fixed r s _).sub (hg.scale r₁)
  ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
 have hc:=((((OnLine.fixed r s (262144*δ)).below.add
  ((he.columns (a-b) (w-u) d).mul p)).add
  (OnLine.fixed r s (p*(d*degBox a w))).below).add
  (OnLine.fixed r s (q*(d*degBox A U))).below)
 have hd:=((hx.right (sizeBox a w)).scale p).add ((hy.right (sizeBox A U)).scale q)
 exact twinLeft.sound (hc.strict hd hr h₁ h₂)
def twinEnd(d L b u a w m e A U M r₁ p q δ:ℕ):=
 let n:=limitAt d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧U≤A∧d*(w-u)≤n-L ∧
  262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
   +p*(d*degFast a w)+q*(d*degFast A U)
   < p*(n*massFast a w)+q*((M*178286-r₁*L)*massFast A U))
theorem twinEnd.sound(h₀:twinEnd d L b u a w m e A U M r₁ p q δ=true):
  twinLeft d L b u a w m e A U M r₁ p q δ:=by
 simp only[twinEnd,decide_eq_true_eq] at h₀
 obtain⟨hd,ha,ht,hU,hw,he⟩:=h₀
 unfold twinLeft
 dsimp only
 rw[columns_fast hd ht hw,deg_fast ha,mass_fast ha,deg_fast hU,mass_fast hU]
 exact he
def twinMeterTest(b u a w m e A U M r₁ p q δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧U≤A) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (p*costFast a w (m-e*j)+q*costFast A U (M-r₁*j) ≤
   δ+p*costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem twinMeterTest.sound(h:twinMeterTest b u a w m e A U M r₁ p q δ=true):
  TwinMeter b u a w m e A U M r₁ p q δ:=by
 simp only[twinMeterTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht,hU⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,hot_sound ht hg,fun j h=> ?_⟩
 unfold shortCost
 rw[cost_fast hw,cost_fast ht,cost_fast hU]
 exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))
structure TwinStep where
 high:ℕ
 degree:ℕ
 width:ℕ
 depth:ℕ
 charge:ℕ
 cover:ℕ
 copies:ℕ
 first:ℕ
 second:ℕ
 bill:ℕ
def TwinStep.test(b u n A U i:ℕ)(x:TwinStep):=
 let d:=131994
 let a:=x.degree
 let w:=x.width
 let m:=x.depth
 let e:=x.charge
 let j:=x.high
 let M:=x.cover
 let r₁:=x.copies
 let p:=x.first
 let q:=x.second
 let δ:=x.bill
 decide (e*(j+178286-d)+j≤ m*178286∧0<r₁∧r₁*j≤M*178286∧M≤186 ∧
  Tests.Below b u (a+b) (w+u) n) &&
  twinEnd d i b u a w m e A U M r₁ p q δ &&
  twinEnd d j b u a w m e A U M r₁ p q δ && twinMeterTest b u a w m e A U M r₁ p q δ
theorem TwinStep.sound{x:TwinStep}(h:x.test b u n A U i=true)
  (hi:i≤L)(hl:L≤x.high):TwinUsable L b u n A U:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨he,hr,hf,hm,hb⟩,h₁⟩,h₂⟩,hc⟩:=h
 exact⟨_,_,_,_,_,_,_,_,_,hr,twinMeterTest.sound hc,
  twinInterpolation (twinEnd.sound h₁) (twinEnd.sound h₂) ⟨by decide,he⟩ hf hi hl,hb,hm⟩
def twinSchedule(b u n A U:ℕ):ℕ→ List TwinStep→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>x.test b u n A U i && twinSchedule b u n A U (x.high+1) xs
theorem twinSchedule.sound{xs:List TwinStep}(h:twinSchedule b u n A U i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178286):TwinUsable L b u n A U:=by
 induction xs generalizing i with
 | nil=>
  rw[twinSchedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[twinSchedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)
def twinTest(b u n A U:ℕ)(xs:List TwinStep):=
 decide ((A+b≤251∧U+u≤109)∧Tests.Below b u (251+b) (109+u) n) &&
  twinSchedule b u n A U (131994*b) xs
theorem twinTest.sound{xs:List TwinStep}(h:twinTest b u n A U xs=true):
  TwinPlan b u n A U:=by
 rw[twinTest,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨h.1.1,h.1.2,fun _ hi hl=>twinSchedule.sound h.2 hi hl⟩
end Aster71.Biv
end
end TwinProof
end
section
-- TrimFocus
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
theorem Seed.search_cap(h:Seed f y R)(g:Setup f y)(hd:D∣R)
  (hu₀:index R≤U+index D)
  (hl:251+W.price U<(rest f y D).card):
  ∃H,Excess f y R D H W:=by
 obtain⟨F,rfl⟩:=hd
 have hn:=h.ne
 have ht:=right_ne_zero_of_mul hn
 have hx:locus y (rest f y D) F=rest f y D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hd⟩:=mem_filter.mp hz
  have he:=h.vanishes z hz
  rw[map_mul,map_mul] at he
  exact(mul_eq_zero.mp he).resolve_left hd
 have hb:=(degree_factor hn (dvd_mul_left F D)).trans h.degree
 have hi:=hu₀
 rw[index_mul (left_ne_zero_of_mul hn) ht] at hi
 have hu:=W.price_mono (show index F≤U by omega)
 by_contra! hh
 have ht':∀H,Atom F H→(locus y (rest f y D) H).card≤W.price (index H):=by
  intro H hH
  apply le_of_not_gt
  intro he
  exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
   mul_dvd_mul_left _ hH.divides,he⟩
 have hm:=spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
 rw[hx] at hm
 exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))
theorem Seed.retry_cap(h:Seed f y R)(g:Setup f y)(hd:D∣R)
  (hu:index R≤U+index D)
  (hl:(hits f y D).card+251+W.price U<target):
  ∃H,Excess f y R D H W:=by
 apply h.search_cap g hd hu
 have he:=sum_rest f y D
 rw[←h.count] at he
 unfold target at hl
 omega
theorem Excess.focus_trim(h:Excess f y R D H W)(g:Concrete k f y)(hr:Seed f y R)(hw:Trimmed W A U)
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
 obtain⟨hf,ha,_⟩:=hw.globalCheck.focus g h.incidence hd.prior
  (fun _ hx=>(site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤251;omega) (by change index H+W.t≤109;omega)
  (h.toAtom.box hr) (by decide) h.large.le (by omega)
 have hl:H.totalDegree≤W.limit (index H):=by
  by_contra! hl
  have hp:0<W.price (index H):=hw.globalCheck.positive h.positive
  exact h.large.not_ge (hf.afford g hd.prior
   (fun _ hx=>(site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
   (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
 have he:=sites_subset f y D H
 exact⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
  fun _ hz=>(mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
  h.large.trans_le (card_le_card he)⟩,hl⟩
theorem Excess.return_to{k':K →+* k}(h:Excess f (Contact.fieldJet E k' f) S D H W)
  (hr:Seed f (Contact.fieldJet E k' f) R)(hd:D∣R)
  (g:Setup f (Contact.fieldJet E k' f))
  (h':Rich f (Contact.fieldJet E k' f) S H n)
  (hb:Below H.totalDegree (index H) (251+H.totalDegree) (109+index H) n)
  [CharP k 2130706433]:Excess f (Contact.fieldJet E k' f) R D H W:=by
 have ha:=Contact.return_factor hr g h' hb
 refine⟨⟨h.prime,ha,h.positive⟩,?_,h.large⟩
 have hn:¬ H∣D:=by
  intro hh
  obtain⟨x,hx⟩:=h.incidence.nonempty
  have ht:=site_mem.mp hx
  apply ht.1.2
  obtain⟨T,rfl⟩:=hh
  rw[map_mul,map_mul,ht.2,zero_mul]
 obtain⟨F,rfl⟩:=hd
 exact mul_dvd_mul_left D ((h.prime.dvd_or_dvd ha).resolve_left hn)
end Aster71.Raw
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def due(u:ℕ):=if u=3 then 10674674263318944 else if u=4 then 51241812100283808 else millionBillion 47
end Aster71.Tests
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
def goodLast(V:Trial):=V.Checked∧limits V (fun e v=>decide (graphI e v (V.price v) true))=true
structure Voucher(b u floor:ℕ) where
 degree:ℕ
 weight:ℕ
 amount:ℕ
 proof:Swell.JointPlan b u floor degree weight amount ∨
  Contact.JointCertificate 131994 b u floor degree weight amount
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
   have hd:d≤131994:=(Nat.add_le_add_left τ.wide 131071).trans (by decide)
   by_cases ht:(H.totalDegree+Raw.index H)*178286≤altitude d H
   · exact hp.1.sound.not_ge (tall_cost h src ht hd τ.fits).le
   by_cases ht':(G.totalDegree+Raw.index G)*178286≤altitude d G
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
 have hf:Contact.Fits fam 131994:=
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
theorem getSecond(src:Source ρ fam R E)(fit:Fits fam 131994)
  (h:Rich fam jets R H floor)(hn:(hits fam jets H).card≤n)
  (hs:Support H.totalDegree (Raw.index H) floor A U)(hw:Trimmed W A U)
  (h₁:W.r≤H.totalDegree)(h₂:W.t≤Raw.index H)
  (h₃:Ahead H.totalDegree (Raw.index H) floor W.z)
  (h₄:n+251+W.price (if U=0 then 109-Raw.index H else U)<target)
  (hb:∀e v,possible W e v→ A=0∨Below e v (251+e) (109+v) (W.price v)):
  ∃G,Excess fam jets R H G W∧Rich fam jets R G (W.price (Raw.index G)) ∧
   G.totalDegree≤W.limit (Raw.index G):=by
 obtain⟨q⟩:=src.table
 rcases hs with ⟨rfl,rfl⟩|⟨hA,hU,s,hs,plan⟩
 · rw[ite_eq_left rfl] at h₄
   obtain⟨G,hG⟩:=src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 251) _) h₄)
   exact⟨G,hG,hG.focus q src.seed hw.checked (h.reserve q.toSetup h₁ h₂ h₃.sound)⟩
 rw[ite_eq_right (Nat.ne_of_gt hU)] at h₄
 have hr:Rich fam jets R H s:=⟨h.toAtom,h.full,hs.trans_lt h.large⟩
 obtain⟨F,hF,hbF,huF⟩:=plan.seed src hr fit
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
 have hl:=(hb _ _ (hg.possible hF hk)).resolve_left (Nat.ne_of_gt hA)
 have ret:=hG.return_to src.seed h.divides q.toSetup hg hl
 exact⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk⟩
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
theorem advance{floor:ℕ}(src:Source ρ fam R E)(fit:Fits fam 131994)
  (τ:Swell.Trace ρ fam D S)
  (h:Rich fam jets R H floor)(pick:ShortPick fam jets R H)
  (early:∀{G:Form k}{n:ℕ},Rich fam jets R G n→Raw.index G≤4 →
   G.totalDegree≤30→(hits fam jets G).card≤due (Raw.index G))
  (six:∀{G:Form k}{n:ℕ},Rich fam jets R G n→Raw.index G=6 →
   2≤G.totalDegree→G.totalDegree≤5 →
   (hits fam jets G).card≤ income G.totalDegree (Raw.index G))
  (bill:Bill H.totalDegree (Raw.index H) n floor):
  Rich fam jets R H n:=by
 obtain⟨q⟩:=src.table
 obtain⟨W,A,U,xs,next,hs,hw,hv,ok⟩:=bill.ready
 rw[passesI,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩:=ok
 refine⟨h.toAtom,h.full,lt_of_not_ge fun hn=> ?_⟩
 obtain⟨G,hG,h',hk⟩:=getSecond src fit h hn hs hw h₁ h₂ h₃ h₄
  (by
   intro e v ht
   have h₆:=limits_sound h₅ ht
   rw[Bool.and_eq_true,decide_eq_true_eq] at h₆
   exact h₆.1.2.2)
 have ht:=limits_sound h₅ (h'.possible src.seed hk)
 rw[Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
 obtain⟨⟨hu,hb,_⟩,hx|ht⟩:=ht
 · exact Swell.voucher_reject τ src h h' hG.coprime hx
 unfold secondI at ht
 rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,choice⟩
 · exact h'.reject q src.seed (graph_sound he)
 let V:=next G.totalDegree (Raw.index G)
 have hm:(hits fam jets G).card≤target-(n+251+V.price (109-Raw.index H-Raw.index G))-1:=by
  rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hu',hl,hh,hc⟩
  · exact h'.graph q src.seed (graph_sound he) (fun _=>rfl)
  · exact(early h' hl (by omega)).trans he
  · exact(pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
  · exact(pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
  · exact(six h' hu' hl hh).trans hc
 have hp:=hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
 have cut:n+(target-(n+251+V.price (109-Raw.index H-Raw.index G))-1)+251+
    V.price (109-Raw.index H-Raw.index G)<target:=by
  unfold V
  omega
 obtain⟨Q,hQ⟩:=src.seed.retry_two q.toSetup hG h hn hm cut
 obtain⟨hq,hq'⟩:=hQ.focus q src.seed (hv _ _).1 hp
 exact hq.reject q src.seed
  (graph_sound (of_decide_eq_true (limits_sound (hv _ _).2 (hq.possible src.seed hq'))))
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
theorem rise (hh:h≤923) (H:Form k):
  altitude 131994 H≤altitude (131071+h) H+923*H.totalDegree:=by
 apply altitude_iff.mpr
 intro x hx
 have hb:=Raw.ceiling (131071+h) H x hx
 have ht:x.sum (fun _ v=>v)≤H.totalDegree:=Finset.le_sup (f:=fun y:Shape=>y.sum fun _ v=>v) hx
 change Finsupp.degree x≤H.totalDegree at ht
 nlinarith only[hb,Nat.mul_le_mul_left 923 ht,Nat.zero_le (h*Finsupp.degree x)]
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
  0<p∧262144*δ+q*(131994*degBox A U) ≤
     p*(262144*δ₀)+q*((M*178286-r*(L+923*b))*sizeBox A U)
structure JointSeed (b u n A U:ℕ):Prop where
 reduced:A+b≤251∧U+u≤109
 tall:Below b u (251+b) (109+u) n
 care:∀L h,h≤923→(131071+h)*b≤L→ L≤(b+u)*178286→Joined b u n A U L h
theorem JointSeed.seed (src:Source ρ fam R E) (h:Rich fam jets R H n)
  (fit:Fits fam 131994) (τ:Swell.Trace ρ fam D S)
  (s:JointSeed H.totalDegree (Raw.index H) n A U):
  ∃F:Form k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178286≤altitude 131994 H
 · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
 let d:=131071+D.natDegree
 let L₀:=altitude d H
 have hd:d≤131994:=by have:=τ.wide;unfold d;omega
 have hl:=(altitude_mono hd H).trans (le_of_not_ge ht)
 obtain⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hgood,hp,hsum⟩:=
  (s.care L₀ _ τ.wide (altitude_degree _ h.prime.ne_zero) hl).witness
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 let cap:=limitAt d L₀ m e+D.natDegree*a
 have hrank:=hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
 let v:= ∑i,shortCost A U (M-r*μ i)
 have he:v<columns A U U 131994 (M*178286-r*altitude 131994 H):=by
  by_contra! hle
  have hcol:=(linear_lower A U 131994 (M*178286-r*altitude 131994 H)).trans
   (Nat.add_le_add_right hle _)
  have hshift:=Nat.sub_le_sub_left (Nat.mul_le_mul_left r (rise τ.wide H)) (M*178286)
  have hv:=Nat.mul_le_mul_left q ((Nat.mul_le_mul_right (sizeBox A U) hshift).trans hcol)
  rw[mul_add q] at hv
  have hb: ∑i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i) ≤
    262144*δ₀:=by
   apply Nat.le_of_mul_le_mul_left _ hp
   unfold v at hv
   change q*((M*178286-r*(L₀+923*H.totalDegree))*sizeBox A U)≤q*(∑i,shortCost A U (M-r*μ i))+q*(131994*degBox A U) at hv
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
 have hx (j:ℕ):altitude 131994 (H^j*F)=j*altitude 131994 H+altitude 131994 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
    ih,Nat.succ_mul]
   omega
 have hf:altitude 131994 (H^r*F)<M*178286:=by
  rw[hx]
  omega
 have hk:altitude 131994 (H*F)<M*178286:=by
  rw[altitude_mul hH h0]
  have:=Nat.mul_le_mul_right (altitude 131994 H) (show 1≤r from hr)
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
  exact sample_order (j:=0) (g:=46292) hz (fit z hz) (by decide)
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
  (hi:i=131071*b∨131994*b≤ i) (hj:max i (131994*b)≤j)
  (h₀:Good b u a w l m e (δ+slope*i) c i 0)
  (h₁:Good b u a w l m e (δ+slope*max i (131994*b)) c (max i (131994*b)) 923)
  (h₂:Good b u a w l m e (δ+slope*j) c j 0)
  (h₃:Good b u a w l m e (δ+slope*j) c j 923)
  (hh:h≤923) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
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
  (i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286 ∧
  Allows b u 0 0 n x∧0<p ∧
  262144*δ+q*(131994*degFast A U)+q*r*(923*b)*massFast A U ≤
   p*(262144*δ₀)+q*(M*178286*massFast A U)) &&
  o.test b u a w l e x (w/3) (2*w/3) &&
  corner b u a w l m e (δ₀+slope*i) o.cap i 0 &&
  corner b u a w l m e (δ₀+slope*max i (131994*b)) o.cap (max i (131994*b)) 923 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 0 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 923 &&
  twinMeterTest b u a w m e A U M r p q δ
theorem Bridge.sound {y:Bridge} (hy:y.test b u n A U i=true) (hh:h≤923)
  (hl:i≤L) (hr:L≤y.top) (hd:(131071+h)*b≤L):
  Joined b u n A U L h:=by
 rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩
 let slope:=(q*r*massFast A U+262144*p-1)/(262144*p)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hy
 obtain⟨⟨⟨⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp,hs⟩,ho⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hy
 change L≤j at hr
 have had:Biv.allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hb:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by omega)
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
 have hsub:M*178286≤(M*178286-r*(L+923*b))+r*(L+923*b):=by omega
 have hqsub:=Nat.mul_le_mul_left q (Nat.mul_le_mul_right (massFast A U) hsub)
 have heq1:p*(262144*(δ₀+slope*L))=p*(262144*δ₀)+p*(262144*(slope*L)):=by ring
 have heq2:q*(((M*178286-r*(L+923*b))+r*(L+923*b))*massFast A U) =
   q*((M*178286-r*(L+923*b))*massFast A U)+q*r*massFast A U*L+q*r*(923*b)*massFast A U:=by ring
 rw[deg_fast hU,mass_fast hU]
 omega
def bridges (b u n A U j:ℕ):ℕ→ List Bridge→Bool
 | i,[]=>decide (j≤ i)
 | i,y::ys=>y.test b u n A U i && bridges b u n A U j (y.top+1) ys
theorem bridges.sound {ys:List Bridge} (hy:bridges b u n A U j i ys=true) (hh:h≤923)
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
 ∀L h,h≤923→i≤L→ L<j→(131071+h)*b≤L→Joined b u n A U L h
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
  (ht:(A+b≤251∧U+u≤109)∧Tests.Below b u (251+b) (109+u) n∧(b+u)*178286<j):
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
theorem compactSecondAux(src:Source ρ fam R E)(fit:Fits fam 131994)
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
theorem compactSecond(src:Source ρ fam R E)(fit:Fits fam 131994)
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
theorem advanceCompact{floor:ℕ}(src:Source ρ fam R E)(fit:Fits fam 131994)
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
theorem climbRich(src:Source ρ fam R E)(fit:Fits fam 131994)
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
section FundTaxSpeedScope
set_option maxHeartbeats 3000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Tests.TaxSpeed
open Aster71.Tests Aster71.Layers Aster71.Census
variable {a b c d e u v l i j w f n n' m L₀ s t z h k r B A κ κ' g γ ε p q σ σ' mode:ℕ} {D:Window}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
-- Reducing x to a numeral before substituting it keeps the kernel's
-- expressions small. The ordinary reduction proof is atomN_eq below.
def atomN {α:Type} (x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
def jflipN(x:PairN):PairN:=(x.2,x.1)
def jplusN(x y:PairN):PairN:=(x.1 +ₙ y.1,x.2 +ₙ y.2)
def jtimesN(x y:PairN):PairN:=(x.1 *ₙ y.1 +ₙ x.2 *ₙ y.2,x.1 *ₙ y.2 +ₙ x.2 *ₙ y.1)
-- Expand descFactorial only for the four fixed binomial indices.
def jseries(n:ℕ)(f:ℕ→ PairN):PairN:=
 atomN n fun n=>
 if n=0 then (0,0) else
 let b:=((n -ₙ 1) *ₙ (n *ₙ 1)) /ₙ 2
 let c:=((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))) /ₙ 6
 let d:=((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1)))) /ₙ 24
 let e:=((n -ₙ 4) *ₙ ((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))))) /ₙ 120
 (((n +ₙ c +ₙ e) *ₙ (f 0).1 +ₙ (b +ₙ d) *ₙ (f 0).2) +ₙ (((b +ₙ 3 *ₙ d) *ₙ (f 1).1 +ₙ (2 *ₙ c +ₙ 4 *ₙ e) *ₙ (f 1).2) +ₙ (((c +ₙ 6 *ₙ e) *ₙ (f 2).1 +ₙ (3 *ₙ d) *ₙ (f 2).2) +ₙ (((d) *ₙ (f 3).1 +ₙ (4 *ₙ e) *ₙ (f 3).2) +ₙ (((e) *ₙ (f 4).1 +ₙ (0) *ₙ (f 4).2))))),
 ((n +ₙ c +ₙ e) *ₙ (f 0).2 +ₙ (b +ₙ d) *ₙ (f 0).1) +ₙ (((b +ₙ 3 *ₙ d) *ₙ (f 1).2 +ₙ (2 *ₙ c +ₙ 4 *ₙ e) *ₙ (f 1).1) +ₙ (((c +ₙ 6 *ₙ e) *ₙ (f 2).2 +ₙ (3 *ₙ d) *ₙ (f 2).1) +ₙ (((d) *ₙ (f 3).2 +ₙ (4 *ₙ e) *ₙ (f 3).1) +ₙ (((e) *ₙ (f 4).2 +ₙ (0) *ₙ (f 4).1))))))
def jtotal19 (f:ℕ → PairN) (m:ℕ) :=
 if m=6 then
  jplusN (jplusN (jplusN (jplusN (jplusN (jplusN (0,0) (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)
 else if m=2 then jplusN (jplusN (0,0) (f 0)) (f 1)
 else totalN f m
def jlane(n m r:ℕ):=(n +ₙ m -ₙ 1 -ₙ r) /ₙ m
def jenter(a b p q:ℕ):=
 if q<p then (b -ₙ a +ₙ (p -ₙ q) -ₙ 1) /ₙ (p -ₙ q) else 0
def jleave(a b p q n:ℕ):=
 if p<q then min n ((a +ₙ (q -ₙ p) -ₙ b) /ₙ (q -ₙ p))
  else if p=q∧a<b then 0 else n
def jBase(a w:ℕ):PairN :=
 (a *ₙ (24 *ₙ w ^ₙ 3 +ₙ 252 *ₙ w ^ₙ 2 +ₙ 792 *ₙ w),
  11 *ₙ w ^ₙ 4 +ₙ 94 *ₙ w ^ₙ 3 +ₙ 132 *ₙ w ^ₙ 2)
def jGrade(a w b u n r:ℕ):PairN :=
 let i := jlane n 6 r
 let x := a -ₙ r *ₙ b
 let y := w -ₙ r *ₙ u
 atomN (y %ₙ 6) fun v=>
 let g := b *ₙ gradeA v +ₙ u *ₙ gradeB v
 (i *ₙ (x *ₙ gradeA v +ₙ y *ₙ gradeB v +ₙ gradeC v +ₙ 3 *ₙ g),3 *ₙ i ^ₙ 2 *ₙ g)
def jBulk(a w b u n:ℕ) :=
 jplusN (jseries n (fun i=>jBase (a -ₙ i *ₙ b) (w -ₙ i *ₙ u)))
  (jtotal19 (jGrade a w b u n) 6)

def jAOne(x:ℕ):PairN := (18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2 *ₙ (x +ₙ 4),0)
def jATwo(x:ℕ):PairN := (9 *ₙ x ^ₙ 2 *ₙ (x +ₙ 2) ^ₙ 2,18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2)
def jAThree(x:ℕ):PairN := (2 *ₙ x ^ₙ 4 +ₙ 72 *ₙ x,8 *ₙ x ^ₙ 3 +ₙ 12 *ₙ x ^ₙ 2)
def jROne(x p q n:ℕ):PairN := (n *ₙ 54 *ₙ (x %ₙ 2),0)
def jRTwo(x p q n:ℕ):PairN :=
 let r:=27 *ₙ (x %ₙ 2)
 (r *ₙ n *ₙ (1 +ₙ 2 *ₙ x +ₙ 2 *ₙ (p *ₙ n +ₙ q)), r *ₙ n *ₙ 2 *ₙ (q *ₙ n +ₙ p))
def jRThree(x p q n:ℕ):PairN :=
 let r:=32 *ₙ (x %ₙ 3)
 (n *ₙ (coefPlus (x %ₙ 6) +ₙ 3 *ₙ r *ₙ (q *ₙ n +ₙ p)),
  n *ₙ (54 +ₙ r *ₙ (x +ₙ 3 *ₙ (p *ₙ n +ₙ q))))
def jCut(f:ℕ→PairN)(g:ℕ→ℕ→ℕ→ℕ→PairN)(m a b p q n:ℕ): PairN :=
 let lo:=jenter a b p q
 let n0:=jleave a b p q n -ₙ lo
 if n0=0 then (0,0) else
 atomN lo fun lo=>atomN n0 fun n0=>
 let x:=fun i=>a +ₙ (lo +ₙ i) *ₙ p -ₙ (b +ₙ (lo +ₙ i) *ₙ q)
 jplusN (jseries n0 (fun i=>f (x i))) (jtotal19 (fun i=>g (x i) p q (jlane n0 m i)) m)
def jQuick(a w b u n:ℕ):PairN:=
 atomN a fun a => atomN w fun w => atomN b fun b => atomN u fun u => atomN n fun n =>
 jplusN (jplusN (jBulk a w b u n)
  (jCut jAOne jROne 2 w (a +ₙ 1) b u n))
  (jplusN (jflipN (jCut jATwo jRTwo 2 w (2 *ₙ (a +ₙ 1)) (2 *ₙ b) u n))
   (jCut jAThree jRThree 6 w (3 *ₙ (a +ₙ 1)) (3 *ₙ b) u n))


def jtailI(a w b u n:ℕ):=
 atomN a fun a=>atomN w fun w=>atomN b fun b=>atomN u fun u=>atomN n fun n=>
 jQuick (a -ₙ b) (w -ₙ u) b u (min n (min (a /ₙ b) (w /ₙ u)))
def jheadI(a w b u z:ℕ):PairN:=
 if b=0∨u=0 then headI a w b u z else jtailI a w b u z
def jfloorN(a w b u r t z:ℕ):PairN:=
 jplusN (jheadI a w b u z)
  (jtailI (a -ₙ z *ₙ b) (w -ₙ z *ₙ u) (b +ₙ r) (u +ₙ t) (a -ₙ z))
def joccI(a w b u r t z:ℕ):=
 let x:=atomN b fun b => atomN u fun u => atomN r fun r => atomN t fun t => jfloorN a w b u r t z
 (x.1 -ₙ x.2) /ₙ 864
def jfourthPos(k x:ℕ):=6 *ₙ x ^ₙ 5 +ₙ 10 *ₙ k ^ₙ 2 *ₙ x ^ₙ 3
def jfourthNeg(k x:ℕ):=15 *ₙ k *ₙ x ^ₙ 4 +ₙ k ^ₙ 4 *ₙ x
def jthirdPos(k x:ℕ):=x ^ₙ 4 +ₙ k ^ₙ 2 *ₙ x ^ₙ 2
def jthirdNeg(k x:ℕ):=2 *ₙ k *ₙ x ^ₙ 3
def jpowerI(z k n m:ℕ):=
 atomN z fun z => atomN k fun k => atomN n fun n => atomN m fun m =>
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 if m=4∧0<k then
  (jfourthPos k x +ₙ jfourthNeg k y -ₙ (jfourthNeg k x +ₙ jfourthPos k y)) /ₙ (30 *ₙ k)
 else if m=3∧0<k then
  (jthirdPos k x +ₙ jthirdNeg k y -ₙ (jthirdNeg k x +ₙ jthirdPos k y)) /ₙ (4 *ₙ k)
 else
  let g:=jseries (min n (z /ₙ k +ₙ 1)) (fun i=>((z -ₙ i *ₙ k) ^ₙ m,0))
  g.1 -ₙ g.2
def jnormI(h:ℕ):=24 *ₙ 720 *ₙ h ^ₙ 2
def jgrossI(h z k n:ℕ):=jpowerI z k n 4 /ₙ jnormI h
def jrawI(h z k f q n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 jpowerI z k n 4 *ₙ f /ₙ (jnormI h *ₙ q)
def jcenterI(h z k f q n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 jpowerI (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n 4 *ₙ f /ₙ (jnormI h *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def jpremI(h z k n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN n fun n =>
 (z *ₙ jpowerI z k n 3 -ₙ jpowerI z k n 4) /ₙ (6 *ₙ 720 *ₙ k *ₙ h ^ₙ 2) +ₙ 1
def jpremiumOK(b p t q d:ℕ):=
 p≤t∨p ^ₙ 2 *ₙ q≤4 *ₙ b *ₙ t *ₙ d
instance:Decidable (jpremiumOK b p t q d):=by unfold jpremiumOK;infer_instance
def jinsideI(a h k c z d f n t e:ℕ):=
 d *ₙ (a +ₙ 1)≤d *ₙ (e *ₙ jrawI h z (k +ₙ e *ₙ c) f (c *ₙ f +ₙ e *ₙ d) n) +ₙ t *ₙ c *ₙ e *ₙ (e -ₙ 1) *ₙ f
def joutsideI(h k c z d f n t e:ℕ):=
 d *ₙ (jgrossI h z (k +ₙ c) n +ₙ 1) ≤
  d *ₙ jgrossI h z (k +ₙ e *ₙ c) n +ₙ t *ₙ c *ₙ (c *ₙ f +ₙ d) *ₙ e *ₙ (e -ₙ 1)
instance:Decidable (jinsideI a h k c z d f n t e):=by unfold jinsideI;infer_instance
instance:Decidable (joutsideI h k c z d f n t e):=by unfold joutsideI;infer_instance
def jdepthBound(a r z L:ℕ):=(a +ₙ z *ₙ r) /ₙ (L +ₙ r) +ₙ 1
def jvRate(u:ℕ):=2 *ₙ u -ₙ 5
def jhv(b u s:ℕ):=
 atomN b fun b => atomN u fun u => atomN s fun s =>
 let v:=jvRate u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2
def jmv(b u s a w:ℕ):=
 atomN b fun b => atomN u fun u => atomN s fun s => atomN a fun a => atomN w fun w =>
 let v:=jvRate u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)
variable {W:Trial} {foreign:Bool} {L:List Window} {M N:List (List Window)}
def jpay(A a κ d f:ℕ):=(budget -ₙ A -ₙ a -ₙ 2) *ₙ d /ₙ (κ *ₙ f)
def jcenteredI(A h k c z d f κ n:ℕ):=
 let g:=k +ₙ c
 let q:=c *ₙ f +ₙ d
 let b:=jcenterI h z g f q n
 A +ₙ b +ₙ 2≤budget∧jpremiumOK b (jpremI h z g n) (jpay A b κ d f) q d
instance:Decidable (jcenteredI A h k c z d f κ n):=by unfold jcenteredI;(try dsimp only) <;> infer_instance
def jsplitI(A h k c z d f κ n m l:ℕ):=
 let b:=jrawI h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 let t:=jpay A b κ d f
 0<c∧2≤ m∧A +ₙ b +ₙ 2≤budget ∧
  check (fun i=>decide (jinsideI b h k c z d f n t (i +ₙ 2))) (m -ₙ 2)=true ∧
  (m≤l→ joutsideI h k c z d f n t m)
instance:Decidable (jsplitI A h k c z d f κ n m l):=by unfold jsplitI;(try dsimp only) <;> infer_instance
def jvalidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j≤2 then jcenteredI A h k c z d f κ n else jsplitI A h k c z d f κ n (j -ₙ 2) l)
instance:Decidable (jvalidI A h k c z d f κ n l j):=by unfold jvalidI;(try dsimp only) <;> infer_instance
def jgateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=jmv b u s b u
 let c:=jmv b u s r t
 let y:=jmv b u s 144503 63003
 0<b∧0<u∧z *ₙ b≤144500∧z *ₙ u≤63000 ∧
  33 *ₙ jvRate u≤ s∧40 *ₙ b≤ s +ₙ 40∧k≤κ ∧
  0<q∧144503 *ₙ 20 *ₙ q≤p *ₙ s∧63003 *ₙ q≤p *ₙ jvRate u ∧
  117717 *ₙ y *ₙ p *ₙ (2 *ₙ (720 *ₙ n) +ₙ κ *ₙ f)≤ε ^ₙ 2 *ₙ f *ₙ (q *ₙ 2 *ₙ f) ∧
  jvalidI (joccI 144500 63000 b u r t z) (jhv b u s) k c (y +ₙ ε +ₙ z *ₙ c) (720 *ₙ n) f κ (jdepthBound 144500 r z L₀) m j
instance:Decidable (jgateI b u r t z n m L₀ s f κ ε p q j):=by unfold jgateI;(try dsimp only) <;> infer_instance
def jwindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (jmv D.lo u D.left D.lo u) (jmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=jvRate u
 let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
 let q:=s *ₙ v
 D.hi≤251∧0<D.eps ∧
  jgateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  jgateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (jwindowI D u r t z n f):=by unfold jwindowI;(try dsimp only) <;> infer_instance
def jlight(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z *ₙ l≤7619∧z *ₙ u≤3284 then joccI 7619 3284 l u r t z
   else joccI 7619 3284 l u 0 0 0) *ₙ 46292<16116338473829753210
instance:Decidable (jlight l u r t z):=by unfold jlight;(try dsimp only) <;> infer_instance
def jtestI(W:Trial)(foreign:Bool)(u:ℕ)(D:Window):=
 let n:=prize W foreign u
 if foreign=true∧D.first=0 then Below D.hi u D.hi u n
 else if foreign=false∧(D.hi≤229∨229<D.lo)∧jlight D.lo u W.r W.t W.z then
  jwindowI D u W.r W.t W.z n (if D.hi≤229 then tierFee u else 7724500000)
 else jwindowI D u W.r W.t W.z n (117717 ^ₙ 2)
instance:Decidable (jtestI W foreign u D):=by unfold jtestI;(try dsimp only) <;> infer_instance
theorem atomN_eq {α:Type} (x:ℕ)(f:ℕ→α):atomN x f=f x:=rfl
theorem jflipN_eq : jflipN = flipN := rfl
theorem jplusN_eq : jplusN = plusN := rfl
theorem jtimesN_eq : jtimesN = timesN := rfl
theorem jtotal19_eq (f : ℕ → PairN) (m : ℕ) : jtotal19 f m = totalN f m := by
 unfold jtotal19
 split
 · subst m; rfl
 split
 · subst m; rfl
 rfl
theorem jseries_eq : jseries = series := by unfold jseries; simp only [atomN_eq, jplusN_eq, jtimesN_eq] <;> rfl
theorem jlane_eq : jlane = lane := rfl
theorem jenter_eq : jenter = enter := rfl
theorem jleave_eq : jleave = leave := rfl
open Finset
-- Separate the polynomial part from the periodic affine remainder.
theorem affineLaneSum (c d:ℤ) (n:ℕ) :
 (∑i∈range n, (c+2*(i:ℤ)*d)) = n*(c+n*d-d) := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring

theorem affineSplit {f g w:ℕ→PairN} (hm:0<m)
 (hg : Fourth n (fun i=> amt (g i)))
 (hr : ∀ r:ℕ, r<m → ∃ c d:ℤ,
  amt (w r)=(lane n m r:ℤ)*(c+lane n m r*d-d) ∧
  ∀ i:ℕ, r+m*i<n → amt (f (r+m*i))-amt (g (r+m*i))=c+2*i*d) :
 amt (plusN (series n g) (totalN w m)) = ∑i∈range n, amt (f i) := by
 rw [amt_plus,amt_series hg,amt_total,add_comm,←eq_sub_iff_add_eq,←sum_sub_distrib]
 rw [←by_lane hm (fun i=>amt (f i)-amt (g i)) n]
 refine sum_congr rfl fun r hr' => ?_
 obtain ⟨c,d,hw,h⟩:=hr r (mem_range.mp hr')
 rw [hw,←affineLaneSum]
 exact sum_congr rfl fun i hi => (h i ((lane_lt hm).mp (mem_range.mp hi))).symm

theorem affineMod {x y m:ℕ} {t:ℤ} (h : (y:ℤ)=x+(m:ℤ)*t) : y%m=x%m := by
 rw [lane_mod (m:=m) h,←Int.natCast_emod,Int.toNat_natCast]

theorem baseAmount (a w:ℕ) : amt (jBase a w)=
 (a:ℤ)*(24*(w:ℤ)^3+252*w^2+792*w)-(11*w^4+94*w^3+132*w^2) := by
 change amt (a*(24*w^3+252*w^2+792*w),11*w^4+94*w^3+132*w^2)=_
 simp only [amt]
 push_cast
 rfl

theorem baseFourth {x y:ℕ→ℕ} (a b w u:ℤ)
 (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
 (hy:∀i:ℕ,i<n→(y i:ℤ)=w+i*u) :
 Fourth n (fun i=>amt (jBase (x i) (y i))) := by
 apply Fourth.transfer (g:=fun i=>
  let v:=w+i*u
  (a+i*b)*(24*v^3+252*v^2+792*v)-(11*v^4+94*v^3+132*v^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw [baseAmount,hx i hi,hy i hi]

theorem bulkAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jBulk a w b u n) =
 amt (grouped n 6 (fun i=>sourceN (a-i*b) (w-i*u))) := by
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
 rw [jBulk,jtotal19_eq]
 change amt (jplusN (jseries n (fun i=>jBase (x i) (y i))) (totalN (jGrade a w b u n) 6)) =
  amt (grouped n 6 (fun i=>sourceN (x i) (y i)))
 rw [jplusN_eq,jseries_eq,grouped_source _ _ _ _ hx hy]
 apply affineSplit (by decide) (baseFourth _ _ _ _ hx hy)
 intro r _
 let v:=y r%6
 refine ⟨(x r:ℤ)*gradeA v+(y r:ℤ)*gradeB v+gradeC v,
  -3*((b:ℤ)*gradeA v+(u:ℤ)*gradeB v),?_,?_⟩
 · change amt (lane n 6 r*(x r*gradeA v+y r*gradeB v+gradeC v+3*(b*gradeA v+u*gradeB v)),
    3*lane n 6 r^2*(b*gradeA v+u*gradeB v))=_
   simp only [amt]
   push_cast
   ring
 intro i hi
 have hr:r<n:=by omega
 have he:(y (r+6*i):ℤ)=(y r:ℤ)+(↑(6:ℕ):ℤ)*(-((i:ℤ)*u)):=by
  rw [hy _ hi,hy _ hr]
  push_cast
  ring
 rw [amt_source,baseAmount,show y (r+6*i)%6=v from affineMod he,
    hx _ hi,hy _ hi,hx _ hr,hy _ hr]
 push_cast
 ring

theorem quickClip {F f:ℕ→PairN} {g:ℕ→ℕ→ℕ→ℕ→PairN}
 (hm:0<m) (hF:Regular m F)
 (hp:∀(l:ℕ) (x:ℕ→ℕ) (z t:ℤ), (∀i:ℕ,i<l→(x i:ℤ)=z+i*t) →
  Fourth l (fun i=>amt (f (x i))))
 (hr:∀x l:ℕ, ∃ c d:ℤ,
  amt (g x p q l)=l*(c+l*d-d) ∧
  ∀ i y:ℕ, (y:ℤ)=x+(m:ℤ)*i*((p:ℤ)-q) → amt (F y)-amt (f y)=c+2*i*d) :
 amt (jCut f g m a b p q n) = amt (clipped F m a b p q n) := by
 let lo:=enter a b p q
 let len:=leave a b p q n-lo
 let x:=fun i:ℕ=>a+(lo+i)*p-(b+(lo+i)*q)
 let z:ℤ:=a+(lo:ℤ)*p-(b+(lo:ℤ)*q)
 have hx : ∀i:ℕ,i<len→(x i:ℤ)=z+i*((p:ℤ)-q) := by
  intro i hi
  have h: b+(lo+i)*q≤a+(lo+i)*p :=
   ((Census.clip a b p q (lo+i) n).mp ⟨by omega,by unfold len at hi;omega⟩).2
  unfold x z
  rw [Nat.cast_sub h]
  push_cast
  ring
 simp only [jCut,atomN_eq,jtotal19_eq,jenter_eq,jleave_eq,jplusN_eq,jseries_eq,jlane_eq]
 change amt (if len=0 then (0,0) else
  plusN (series len (fun i=>f (x i))) (totalN (fun r=>g (x r) p q (lane len m r)) m))
   =amt (grouped len m (fun i=>F (x i)))
 by_cases he:len=0
 · rw [if_pos he,grouped,if_pos he]
 rw [if_neg he,hF.group hm z _ hx]
 apply affineSplit hm (hp len x z _ hx)
 intro r _
 obtain ⟨c,d,hw,h⟩:=hr (x r) (lane len m r)
 refine ⟨c,d,hw,fun i hi=>h i _ ?_⟩
 rw [hx _ hi,hx r (by omega)]
 push_cast
 ring

theorem partOne (a b p q n:ℕ) :
 amt (jCut jAOne jROne 2 a b p q n)=amt (clipped adjOne 2 a b p q n) := by
 apply quickClip (by decide) reg_one
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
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
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjOne y)-amt (18*y*(y+2)^2*(y+4),0)=_
 rw [amt_one,he]
 simp only [amt]
 push_cast
 ring

theorem partTwo (a b p q n:ℕ) :
 amt (jCut jATwo jRTwo 2 a b p q n)=amt (clipped adjTwo 2 a b p q n) := by
 apply quickClip (by decide) reg_two
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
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
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjTwo y)-amt (9*y^2*(y+2)^2,18*y*(y+2)^2)=_
 rw [amt_two,he]
 simp only [amt]
 push_cast
 rw [hy]
 ring

theorem partThree (a b p q n:ℕ) :
 amt (jCut jAThree jRThree 6 a b p q n)=amt (clipped adjThree 6 a b p q n) := by
 apply quickClip (by decide) reg_three
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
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
 refine ⟨(coefPlus (x%6):ℤ)-54-32*(x%3:ℕ)*x,-96*(x%3:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt (l*(coefPlus (x%6)+3*(32*(x%3))*(q*l+p)),l*(54+(32*(x%3))*(x+3*(p*l+q))))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%6=x%6:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 have hd:y%3=x%3:= affineMod (t:=2*(i:ℤ)*(p-q:ℤ)) (by rw[hy];push_cast;ring)
 change amt (adjThree y)-amt (2*y^4+72*y,8*y^3+12*y^2)=_
 rw [amt_three,he,hd,←plus_eq]
 simp only [amt]
 push_cast
 rw [hy]
 ring

theorem quickAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jQuick a w b u n)=amt (running a w b u n) := by
 simp only [jQuick,atomN_eq,jplusN_eq,jflipN_eq,running,amt_plus,amt_flip,
   bulkAmount ha hw,partOne,partTwo,partThree] <;> rfl

theorem jtailI_eq(a w b u n:ℕ) : amt (jtailI a w b u n)=amt (tailI a w b u n):=by
 simp only [jtailI,atomN_eq,tailI]
 refine quickAmount ?_ ?_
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

theorem jheadI_eq(a w b u z:ℕ) : amt (jheadI a w b u z)=amt (headI a w b u z):=by
 unfold jheadI
 split
 · rfl
 next h=>
  have hb:0<b:=by omega
  have hu:0<u:=by omega
  rw [jtailI_eq,tailI_eq hb hu,headI_eq hb hu,mul_sum]
  exact sum_congr rfl (fun _ _=>(debitI_eq ..).symm)

theorem jfloorN_eq(a w b u r t z:ℕ) :
 amt (jfloorN a w b u r t z)=amt (floorN a w b u r t z):=by
 simp only [jfloorN,jplusN_eq,floorN,amt_plus,jheadI_eq,jtailI_eq] <;> rfl
theorem joccI_eq : joccI=occI:=by
 funext a w b u r t z
 simp only [joccI,occI,atomN_eq]
 apply congrArg (fun x:ℕ=>x/864)
 change (jfloorN a w b u r t z).1-(jfloorN a w b u r t z).2=(floorN a w b u r t z).1-(floorN a w b u r t z).2
 have he:=jfloorN_eq a w b u r t z
 simp only [amt] at he
 omega
theorem jfourthPos_eq : jfourthPos = fourthPos := rfl
theorem jfourthNeg_eq : jfourthNeg = fourthNeg := rfl
theorem jthirdPos_eq : jthirdPos = thirdPos := rfl
theorem jthirdNeg_eq : jthirdNeg = thirdNeg := rfl
theorem jpowerI_eq : jpowerI = powerI := by unfold jpowerI; simp only [atomN_eq, jfourthNeg_eq, jfourthPos_eq, jseries_eq, jthirdNeg_eq, jthirdPos_eq] <;> rfl
theorem jnormI_eq : jnormI = normI := rfl
theorem jgrossI_eq : jgrossI = grossI := by unfold jgrossI; simp only [jnormI_eq, jpowerI_eq] <;> rfl
theorem jrawI_eq : jrawI = rawI := by unfold jrawI; simp only [atomN_eq, jnormI_eq, jpowerI_eq] <;> rfl
theorem jcenterI_eq : jcenterI = centerI := by unfold jcenterI; simp only [atomN_eq, jnormI_eq, jpowerI_eq] <;> rfl
theorem jpremI_eq : jpremI = premI := by unfold jpremI; simp only [atomN_eq, jpowerI_eq] <;> rfl
theorem jpremiumOK_eq : jpremiumOK = premiumOK := rfl
theorem jinsideI_eq : jinsideI = insideI := by unfold jinsideI; simp only [jrawI_eq] <;> rfl
theorem joutsideI_eq : joutsideI = outsideI := by unfold joutsideI; simp only [jgrossI_eq] <;> rfl
theorem jdepthBound_eq : jdepthBound = depthBound := rfl
theorem jvRate_eq : jvRate = vRate := rfl
theorem jhv_eq : jhv = hv := by unfold jhv; simp only [atomN_eq, jvRate_eq] <;> rfl
theorem jmv_eq : jmv = mv := by unfold jmv; simp only [atomN_eq, jvRate_eq] <;> rfl
theorem jpay_eq : jpay = pay := rfl
theorem jcenteredI_eq : jcenteredI = centeredI := by unfold jcenteredI;simp only [jpremiumOK_eq,jcenterI_eq,jpremI_eq,jpay_eq] <;> rfl
theorem jsplitI_eq : jsplitI = splitI := by unfold jsplitI;simp only [jinsideI_eq,joutsideI_eq,jrawI_eq,jpay_eq] <;> rfl
theorem jvalidI_eq : jvalidI = validI := by unfold jvalidI;simp only [jcenteredI_eq,jsplitI_eq] <;> rfl
theorem jgateI_eq : jgateI = gateI := by unfold jgateI;simp only [jmv_eq,jhv_eq,jdepthBound_eq,jvRate_eq,joccI_eq,jvalidI_eq] <;> rfl
theorem jwindowI_eq : jwindowI = windowI := by unfold jwindowI;simp only [jmv_eq,jvRate_eq,jgateI_eq] <;> rfl
theorem jlight_eq : jlight = light := by unfold jlight;simp only [joccI_eq] <;> rfl
theorem jtestI_eq : jtestI = testI := by unfold jtestI;simp only [jwindowI_eq,jlight_eq] <;> rfl

def quickCover(W:Trial)(foreign:Bool)(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>(atomN D.lo fun lo=> atomN D.hi fun hi=> atomN D.left fun left=> atomN D.right fun right=> atomN D.eps fun eps=> atomN D.first fun first=> atomN D.last fun last=>
  decide (lo≤l∧jtestI W foreign u ⟨lo,hi,left,right,eps,first,last⟩)) && quickCover W foreign u v (D.hi+1) L

theorem quickCover_eq(l:ℕ) : quickCover W foreign u v l L=coverI W foreign u v l L := by
 induction L generalizing l with
 | nil=>rfl
 | cons d ds ih=>simp only [quickCover,coverI,atomN_eq,jtestI_eq,ih] <;> rfl

def quickI(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (109<weightI foreign i+W.t)
 | i,L::M=>atomN i fun i=>quickCover W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  quickI W foreign (i+1) M
def quickHere(W:Trial)(a v:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v< i)
 | i,L::M=>atomN i fun i=>quickCover W false i (limitA W a) (lowerI W false i) L &&
  quickHere W a v (i+1) M

theorem quickI_eq(i:ℕ) : quickI W foreign i M=scanI W foreign i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [quickI,scanI,atomN_eq,quickCover_eq,ih]
theorem quickHere_eq(i:ℕ) : quickHere W a v i M=scanHere W a v i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [quickHere,scanHere,atomN_eq,quickCover_eq,ih]

def quickTax(W:Trial)(a v:ℕ)(M N:List (List Window)):=
 decide (0<W.c) && checkProjection (shadowTrial W a v) && quickHere W a v 3 M && quickI W true 3 N

theorem sound{M N:List (List Window)}(h:quickTax W a v M N=true) : Taxed W a v := by
 apply taxTest.sound (M:=M) (N:=N)
 simpa only [quickTax,taxTest,quickI_eq,quickHere_eq] using h

def quickCap(v:ℕ)(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v<weightI foreign i)
 | i,L::M=>atomN i fun i=>quickCover W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  quickCap v W foreign (i+1) M

theorem quickCap_eq(i:ℕ) : quickCap v W foreign i M=scanCap v W foreign i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [quickCap,scanCap,atomN_eq,quickCover_eq,ih]

def quickTrim(W:Trial)(a v:ℕ)(M N:List (List Window)):=
 decide (0<W.c) && smallProjection W v && quickHere W a v 3 M && quickCap v W true 3 N

theorem trim{M N:List (List Window)}(h:quickTrim W a v M N=true) : Trimmed W a v := by
 apply trimTest.sound (M:=M) (N:=N)
 simpa only [quickTrim,trimTest,quickCap_eq,quickHere_eq] using h

theorem nEB1 (M N : List (List Window)) :
    quickTax W a v M N = taxTest W a v M N := by
  simp only [quickTax,taxTest,quickI_eq,quickHere_eq]

theorem nEB2 (M N : List (List Window)) :
    quickTrim W a v M N = trimTest W a v M N := by
  simp only [quickTrim,trimTest,quickCap_eq,quickHere_eq]
end Aster71.Tests.TaxSpeed
end
end FundTaxSpeedScope
end
section
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Aster71.Tests
open Layers Raw Census
def LowGrid (b u : ℕ) :=
  (u=3 ∧ 15≤b ∧ b≤45) ∨ (u=4 ∧ 18≤b ∧ b≤42)
instance {b u : ℕ} : Decidable (LowGrid b u) := by unfold LowGrid; infer_instance
def gardenLastCheck (W : Trial) (A U : ℕ) (L : LastTax) (extra b u : ℕ) :=
  let V := L.plan
  decide (graphI b u (W.price u) true ∨
    (((5 ≤ u ∧ u ≤ 12 ∧ b ≤ broad.limit u) ∨ LowGrid b u) ∧ primary.price u ≤ W.price u) ∨
    (V.r ≤ W.r+b ∧ V.t ≤ W.t+u ∧ W.z ≤ V.z ∧ Ahead b u (W.price u) V.z ∧
     0<L.degree ∧ 0<L.width ∧ A≤L.degree+b ∧ U≤L.width+u ∧
     graphI b u (V.price u + extra) true))

structure GardenThird where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  lastTax : LastTax
  extra : ℕ
  done : limits plan (gardenLastCheck plan degree width lastTax extra) = true

def GardenThird.charge (C : GardenThird) (u : ℕ) :=
  max (C.plan.price u) (C.lastTax.plan.price u + C.extra)

def gardenThirdOK (W : Trial) (C : GardenThird) (A U : ℕ) (b u n e v : ℕ) :=
  let V := C.plan
  let burden := n+251+C.charge (U-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u (primary.price u) V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden < target ∧ graphI e v m true))

def paidFour (W : Trial) (A U : ℕ) (next : ℕ → ℕ → GardenThird) (b u n : ℕ) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
      n+251+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ Below e v (251+e) (109+v) (W.price v)) &&
        (decide ((priority b u < priority e v ∨ LowGrid e v) ∧ primary.price v≤W.price v)
           || gardenThirdOK W (next e v) A U b u n e v))

structure GardenFour (b u : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U n : ℕ) (next : ℕ → ℕ → GardenThird),
    Compact b u (primary.price u) A U ∧ Trimmed W A U ∧ graphI b u n true ∧
      paidFour W A U next b u n=true
end Aster71.Tests

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

theorem reject_gardenFour (src : Source ρ fam R E) (fit : Fits fam 131994)
    (h : Rich fam jets R H (primary.price (Raw.index H))) (pick : ShortPick fam jets R H)
    (gridBound : ∀ {S₀ G : Form k} {n : ℕ}, Seed fam jets S₀ → Rich fam jets S₀ G n → LowGrid G.totalDegree (Raw.index G) →
      (hits fam jets G).card ≤ primary.price (Raw.index G))
    (noHigh : ∀ {S₀ Q : Form k}, Seed fam jets S₀ → Rich fam jets S₀ Q (primary.price (Raw.index Q)) →
      5 ≤ Raw.index Q → Raw.index Q ≤ 12 → Q.totalDegree ≤ broad.limit (Raw.index Q) → False)
    (bill : GardenFour H.totalDegree (Raw.index H)) : False := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,n,next,hs,hw,graph,ok⟩ := bill.ready
  have hn := h.graph q src.seed (graph_sound graph) (fun _ => rfl)
  rw [paidFour,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := compactSecond src fit h hn hs hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hu,hb,_⟩,hx|ht⟩ := ht
  · obtain ⟨reason,price⟩ := of_decide_eq_true hx
    rcases reason with hp|hg
    · exact h'.large.not_ge ((pick.1 G h'.toAtom ⟨hu,hb⟩ hp).trans price)
    exact h'.large.not_ge ((gridBound src.seed h' hg).trans price)
  unfold gardenThirdOK at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  have hm : (hits fam jets G).card ≤ target-(n+251+C.charge (U-Raw.index G))-1 :=
    h'.graph q src.seed (graph_sound choice) (fun _ => rfl)
  have hrH : Rich fam jets R₀ H (primary.price (Raw.index H)) :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+251+C.charge (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+251+C.charge (U-Raw.index G)<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  have test := limits_sound C.done (hq.possible hr hq')
  unfold gardenLastCheck at test
  rcases of_decide_eq_true test with hstop|⟨hkind,hpr⟩|⟨r₁,t₁,hz,hoff,pa',pv',ca',cv',bound⟩
  · exact hq.reject q hr (graph_sound hstop)
  · rcases hkind with ⟨h5,h12,hlim⟩|hlg
    · exact noHigh hr ⟨hq.toAtom,hq.full,lt_of_le_of_lt hpr hq.large⟩ h5 h12 hlim
    · exact hq.large.not_ge ((gridBound hr hq hlg).trans hpr)
  let L := C.lastTax
  let T := L.plan
  have hcard := hq.graph q hr (graph_sound bound) (fun _ => rfl)
  have hprior : Reserve fam jets R₀ (H*G*Q) T := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul,map_mul]
    have oh := (ahead_extend hf₁ hz).sound
    have og := (ahead_extend hf₂ hz).sound
    have hrel := hQ.coprime
    rw [map_mul] at hrel
    exact (((hrH.prior q.toSetup oh).two (hrG.prior q.toSetup og) hg.coprime).two
      (hq.prior q.toSetup hoff.sound) hrel).narrow le_rfl le_rfl
      (r₁.trans (Nat.add_le_add_right hd₁ _)) (t₁.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  have htR := index_factor hr.ne hQ.joint
  have hne := mul_ne_zero h.prime.ne_zero h'.prime.ne_zero
  rw [index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero] at htR
  have hu'' : Raw.index R₀ ≤ U-Raw.index G-Raw.index Q + Raw.index (H*G*Q) := by
    rw [index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero]
    omega
  have hch : (hits fam jets (H*G*Q)).card+251+T.price (U-Raw.index G-Raw.index Q)<target := by
    have hle : (hits fam jets (H*G*Q)).card ≤ (hits fam jets (H*G)).card + (hits fam jets Q).card := by
      rw [hits,locus_mul]; exact card_union_le ..
    have hcost : T.price (U-Raw.index G-Raw.index Q)+T.price (Raw.index Q) ≤ C.charge (U-Raw.index G) := by
      rw [←Trial.price_add,Nat.sub_add_cancel (by omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
    have hcost' : T.price (U-Raw.index G-Raw.index Q)+ (T.price (Raw.index Q)+C.extra) ≤ C.charge (U-Raw.index G) := by
      rw [←add_assoc,←Trial.price_add,Nat.sub_add_cancel (by omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_max_right ..
    change _ ≤ T.price (Raw.index Q)+C.extra at hcard
    omega
  obtain ⟨B,hB⟩ := hr.retry_cap (W:=T) q.toSetup hQ.joint hu'' hch
  change 0<L.degree at pa'
  change 0<L.width at pv'
  change C.degree ≤ L.degree+Q.totalDegree at ca'
  change C.width ≤ L.width+Raw.index Q at cv'
  obtain ⟨hx,hx'⟩ := hB.focus_tax q hr L.ready pa' pv'
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv'),index_mul hne hq.prime.ne_zero,
         index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hprior
  exact hx.reject q hr (graph_sound (of_decide_eq_true (limits_sound L.done (hx.possible hr hx'))))

end Aster71.Contact
end

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
namespace Aster71.Biv
def nw46 : List TwinStep := [⟨786572,38078,15333,29241,226,175,3,1,189619624,62943855957927171⟩,⟨912988,38078,15333,29403,226,177,3,1,188098876,64078974254960305⟩,⟨924542,37324,16002,28472,154,172,2,1,334296711,94050224659039384⟩,⟨936340,37324,16002,28482,154,172,2,1,334436479,94099336624800297⟩,⟨950616,37324,16002,28482,152,174,2,1,330137451,95247179478305491⟩,⟨968033,37324,16002,28483,150,174,2,1,330952236,95440298370891763⟩,⟨1022515,38078,15333,29544,226,179,3,1,186310254,65119598524643214⟩,⟨1098708,37324,16002,28706,168,174,2,1,326508679,94809022222312679⟩,⟨1221089,37324,16002,28706,152,174,2,1,333452613,96399433250441332⟩,⟨1432495,35628,16287,27571,147,176,2,1,325986322,95448789113140633⟩,⟨1604574,35628,16287,27656,134,176,2,1,331401095,96955224560513651⟩]
theorem nw45 : Contact.TwinPlan 5 4 9440000000000000 217 93 :=
  twinTest.sound (xs:=nw46) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def smallLast : Trial := ⟨1,245,105,0,[]⟩
def tinyLast : LastTax := ⟨smallLast,2,1,TaxSpeed.sound (M:=[]) (N:=[]) (by decide +kernel),by decide +kernel⟩
def tinyGardenThird : GardenThird := ⟨smallLast,2,1,tinyLast.ready,tinyLast,0,by decide +kernel⟩
def our5 : Trial := ⟨2580,5,4,3,[37, 35, 32, 29, 26, 21, 15, 8]⟩
namespace Pour5
def home : List (List Window) := [
  [⟨38,44,1480,1720,1714742788,1,1⟩,⟨45,217,1760,8640,3837814349,1,1⟩],
  [⟨36,109,1400,4320,3796462795,1,1⟩,⟨110,217,4360,8640,5368213004,1,1⟩],
  [⟨33,55,1280,2160,3456978815,1,1⟩,⟨56,217,2200,8640,6903359424,1,1⟩],
  [⟨30,47,1160,1840,3905922774,1,1⟩,⟨48,217,1880,8640,8450451866,1,1⟩],
  [⟨27,82,1040,3240,6114590221,1,1⟩,⟨83,217,3280,8640,10014491771,1,1⟩],
  [⟨22,54,840,2120,5726160494,1,1⟩,⟨55,217,2160,8640,11599676632,1,1⟩],
  [⟨16,41,600,1600,5663921061,1,1⟩,⟨42,217,1640,8640,13209803755,1,1⟩],
  [⟨9,24,495,920,5736032975,1,1⟩,⟨25,217,960,8640,14848413866,1,1⟩],
  [⟨4,43,1680,1680,7198523642,1,1⟩,⟨44,217,1720,8640,16518848699,1,1⟩],
  [⟨4,124,627,4920,15979633379,4,1⟩,⟨125,217,4960,8640,18224275793,1,1⟩],
  [⟨5,177,693,7040,21082283846,4,1⟩,⟨178,217,7080,8640,19967699717,1,1⟩],
  [⟨5,202,759,8040,24651454067,4,1⟩,⟨203,217,8080,8640,21751967561,1,1⟩],
  [⟨5,217,825,8640,30244772225,4,1⟩],
  [⟨6,217,891,8640,32624448737,4,1⟩],
  [⟨6,217,957,8640,35061951197,4,1⟩],
  [⟨6,217,1023,8640,37560023790,4,1⟩],
  [⟨7,217,1089,8640,40121247109,4,1⟩],
  [⟨7,217,1155,8640,42748042171,4,1⟩],
  [⟨7,217,1221,8640,45442674986,4,1⟩],
  [⟨8,217,1287,8640,48207261651,4,1⟩],
  [⟨8,217,1353,8640,51043773850,4,1⟩],
  [⟨8,217,1419,8640,53954044691,4,1⟩],
  [⟨9,217,1485,8640,56939774774,4,1⟩],
  [⟨9,217,1551,8640,60002538414,4,1⟩],
  [⟨9,217,1617,8640,63143789925,4,1⟩],
  [⟨10,217,1683,8640,66364869906,4,1⟩],
  [⟨10,217,1749,8640,69667011463,4,1⟩],
  [⟨10,217,1815,8640,78322482156,4,1⟩],
  [⟨11,217,1881,8640,81985463093,4,1⟩],
  [⟨11,217,1947,8640,85734728346,4,1⟩],
  [⟨11,217,2013,8640,89571230395,4,1⟩],
  [⟨12,217,2079,8640,93495839736,4,1⟩],
  [⟨12,217,2145,8640,97509349815,4,1⟩],
  [⟨12,217,2211,8640,101612481750,4,1⟩],
  [⟨13,217,2277,8640,105805888827,4,1⟩],
  [⟨13,217,2343,8640,110090160775,4,1⟩],
  [⟨13,217,8640,8640,97086760144,1,1⟩],
  [⟨14,217,8640,8640,100876001594,1,1⟩],
  [⟨14,217,8640,8640,104743522616,1,1⟩],
  [⟨14,217,8640,8640,108689640200,1,1⟩],
  [⟨15,217,8640,8640,112714632721,1,1⟩],
  [⟨15,217,8640,8640,116818742463,1,1⟩],
  [⟨15,217,8640,8640,121002177986,1,1⟩],
  [⟨16,217,8640,8640,125265116333,1,1⟩],
  [⟨16,217,8640,8640,129607705092,1,1⟩],
  [⟨16,217,8640,8640,134030064314,1,1⟩],
  [⟨17,217,8640,8640,138532288312,1,1⟩],
  [⟨17,217,8640,8640,143114447324,1,1⟩],
  [⟨17,217,8640,8640,152395583102,1,1⟩],
  [⟨18,217,8640,8640,157254627343,1,1⟩],
  [⟨18,217,8640,8640,162195167069,1,1⟩],
  [⟨18,217,8640,8640,167217203736,1,1⟩],
  [⟨19,217,8640,8640,172320720518,1,1⟩],
  [⟨19,217,8640,8640,177505683414,1,1⟩],
  [⟨19,217,8640,8640,182772042297,1,1⟩],
  [⟨20,217,8640,8640,188119731871,1,1⟩],
  [⟨20,217,8640,8640,193548672576,1,1⟩],
  [⟨20,217,8640,8640,199058771415,1,1⟩],
  [⟨21,217,8640,8640,204649922739,1,1⟩],
  [⟨21,217,8640,8640,210322008961,1,1⟩],
  [⟨21,217,8640,8640,216074901232,1,1⟩],
  [⟨22,217,8640,8640,221908460062,1,1⟩],
  [⟨22,217,8640,8640,227822535901,1,1⟩],
  [⟨22,217,8640,8640,233816969678,1,1⟩],
  [⟨23,217,8640,8640,239891593300,1,1⟩],
  [⟨23,217,8640,8640,246046230126,1,1⟩],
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
  [⟨29,217,8640,8640,366418933484,1,1⟩],
  [⟨29,217,8640,8640,374042306466,1,1⟩],
  [⟨29,217,8640,8640,381741756312,1,1⟩],
  [⟨30,217,8640,8640,389516995238,1,1⟩],
  [⟨30,217,8640,8640,397367731717,1,1⟩],
  [⟨30,217,8640,8640,405293670586,1,1⟩],
  [⟨31,217,8640,8640,413294513136,1,1⟩],
  [⟨31,217,8640,8640,421369957200,1,1⟩],
  [⟨31,217,8640,8640,429519697238,1,1⟩],
  [⟨32,217,8640,8640,437743424410,10,1⟩]]
def far : List (List Window) := arcBlanks 123 (arcRows 123 9 36 0x220f7918bd9e0883c0436d220220e8acbc9ca08838594ae048220da3a1f99a08834cae31494220cc3960af00883158e1c5a0220bea9e51cf) 36 0
theorem valid : Trimmed our5 217 93 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour5
def ndE4 : Trial := ⟨2576,16,7,3,[17, 14, 9, 3]⟩
namespace Pour5_11_3
def home : List (List Window) := [[⟨18,18,680,680,1080777977,1,1⟩,⟨19,66,720,2600,2105180592,1,1⟩,⟨67,206,2640,8200,3735931182,1,1⟩],[⟨15,130,560,5160,4145286865,1,1⟩,⟨131,206,5200,8200,5225513213,1,1⟩],[⟨10,102,360,4040,4714999883,1,1⟩,⟨103,206,4080,8200,6719283656,1,1⟩],[⟨4,52,231,2040,4841672037,1,1⟩,⟨53,206,2080,8200,8224070596,1,1⟩],[⟨3,191,297,7600,11054355291,4,1⟩,⟨192,206,7640,8200,9744567417,1,1⟩]] ++ arcRows 206 84 5 0x8daf4d22e74c2369c101d67908d9ece760b682365ab213ec108d8e9e49e3602361a8f68e4208d7ebd4b2880235cc9a25d3808d6b77cd5a042358f743095208d5c5659cb0c235538f27b9808d4d856fde5c23518ed7a4c908d3f05a8aad4234df918198c08d30d797a504234a77d7f89308b22fbca301822c70b39ccc908b1572eb973022c3b3b6436608b083fa1f17c22c071553a8208afb600014ec22bd43ec3fe108aeed4749f9c22ba2b95d2e308ae29d64b1d822b72869f40c08ad6bb2ae9ac22b43a7ddf1d088cb2e16368c223161e3ba72088bff6687efc222e9eaa3a03088b514551128222bf0dc342e088aa87fed64c22295880260d088a051763fc82225a35ea90708891c6803f802223452492130888877ac02382220fbf1bf840887f7cdafc88221ec7b773bd08876d5c335e4221ca85f2f560886e81f99678221a9dc99bb60886680ed44f02218a7cd4e7a0885ed1e2606c2216c63562220885773ec08ac2214f8bfe0d70885065e5aa1422133f1bff4208849a66b87f8221198e827120883e9ae045e4220eea7f26bb08238cb26f368208d7f85dce60823342801d0c208c26031e090822dfe613d5c208add46ffae08228fbd2d2b82089a4850071082243765b73820887ad16dd60821fad291b5820875f1f05200821b58a1b7242085cc42ea46082154c22197c2084dc790ecd08211a19304602083f69945e00820e1b865e4c22031905ce8a
def far : List (List Window) := arcBlanks 117 (arcRows 117 12 37 0x82430ffb137420904adfb05a0823f4d9a93b0208f5d9469b10823ba5a644c4208e76e6771e08238182cf7cc208d96d7cc7b08234a52f2cdc208cbd66a1a0082314c9dcd4c208bea8d1d16) 37 0
theorem valid : Taxed ndE4 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_11_3
def ndE5 : Trial := ⟨1500,22,10,10,[]⟩
namespace Pour5_11_3Last
def home : List (List Window) := [[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,206,2360,8200,2862640784,1,1⟩],[⟨2,118,4680,4680,1687698469,4,1⟩,⟨119,206,4720,8200,4007772716,1,1⟩],[⟨2,206,8200,8200,5141305336,4,1⟩]] ++ arcRows 206 86 3 0x919d58e329e42465479159f60918cf755d4142461390b092b08f7ce4dfde6823dd3e62150208f6d223ca5742458975fd35c0915abd93bd1c2454cc7476b008f4bba4fd03823d115c8e41308f3d0862d55c23cd7388c80408f2ea879b5bc23c9e5dee7b208f209b3da4d423c66cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308cebadb8c34423395bed999608cdf4734771023364d11170008cd336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244229ffa7932eb08a7b697fa89c229dbfc50e0708a72aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0088261a7882a02208f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndE5 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_11_3Last
def nr96 : LastTax := ⟨ndE5,206,91,Pour5_11_3Last.valid,by decide +kernel⟩
def nr95 : GardenThird := ⟨ndE4,206,91,Pour5_11_3.valid,nr96,34993482937728060,by decide +kernel⟩
def ndE6 : Trial := ⟨2566,17,7,3,[16, 13, 8, 2]⟩
namespace Pour5_12_3
def home : List (List Window) := [[⟨17,19,640,720,1109624086,1,1⟩,⟨20,139,3140,5520,3059570713,1,1⟩,⟨140,205,5560,8160,3719574068,1,1⟩],[⟨14,130,520,5160,4137250084,1,1⟩,⟨131,205,5200,8160,5202643675,1,1⟩],[⟨9,99,320,3920,4635657420,1,1⟩,⟨100,205,3960,8160,6689878789,1,1⟩],[⟨3,51,231,2000,4785310639,1,1⟩,⟨52,205,2040,8160,8188074025,1,1⟩],[⟨3,175,297,6960,10552512420,4,1⟩,⟨176,205,7000,8160,9701898525,1,1⟩]] ++ arcRows 205 84 5 0x8dad18eb482c236936e56efa08d9cb1a76d84236526cd9b4308d8c9858860023612a48cf6408d7ccdabd0d4235c527b642908d69a5eb600c235885706ebd08d5a9984a5382354cc51f45608d4bdd1e9dbc23512747047808d3d7152db2c234d9675526b08d2f56b54c6822ca1a011b6c08b218dd3ceec22c6b20d090d08b141735afa022c35eba0f0c08b06f35b185c22c0204652d208afa24629fac22bcf7241cc708aeda9afccfc22b9e2f3456808ae182f40de822b6e3cbf190088d5b08a95002233f9c38305088ca32c2edd0223124ec4840088bf09dfa418222e65551fdd088b43614b674222bbb090ded088a9b785cbf02229260ec0ef0889f8e4423e02225758e385d08891156ce9ec22231a63946808887d2987b942220d42146670887ee34c0f50221ea2b8d4c008876473ecc58221c86140c390886dfe06ddf0221a7e13ec02088660714d7b022188a8f6ad90885e61ae76b82216ab5211a4088570ce8b24c2214e01a687c0885007a1115422132898340e0884950763f942211846a82fc0883e51f28a2c208ed92986a308238894e54dc208d6fe8f2ff082330758f834208c180678550822dc98bc854208ad0d3345b08228ccf3af9020899983d48d082240e2696f82088712e00010821f89397064208756c5fbe70821b39b774e42085c5b5df7508215341bb5082084d6ff42e9082118dbd886c2083f2253b1d0820e0bb04e442203158c52b8
def far : List (List Window) := arcBlanks 117 (arcRows 117 12 37 0x8242fd918e1420904653ff910823f3ba794c4208f5926ddc10823b942df848208e72982424082380733d324208d92a9d9260823494b9f06c208cb95a4782082313cb18564208be6a3a8c6) 37 0
theorem valid : Taxed ndE6 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_12_3
def ndE7 : Trial := ⟨1500,22,10,10,[]⟩
namespace Pour5_12_3Last
def home : List (List Window) := [[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,205,2360,8160,2855647919,1,1⟩],[⟨2,118,4680,4680,1687698469,4,1⟩,⟨119,205,4720,8160,3997951085,1,1⟩],[⟨2,205,8160,8160,5128627656,4,1⟩]] ++ arcRows 205 86 3 0x919b4d4198cc2464c79640df0918b02fb3f802460bed0041e08f7b073f086823dcc9c3e1c108f6b5ac8b8dc2458290f6487091590efc6e4c245463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08f2d3708a4b023c98bf0a63f08f1f3d1a32c823c617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408cde41887b7423360dad3c3308cd241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d7908a7ae494edd0229d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742208ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndE7 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_12_3Last
def nr98 : LastTax := ⟨ndE7,205,91,Pour5_12_3Last.valid,by decide +kernel⟩
def nr97 : GardenThird := ⟨ndE6,205,91,Pour5_12_3.valid,nr98,31577373216876144,by decide +kernel⟩
def ndE8 : Trial := ⟨2557,18,7,3,[15, 12, 7]⟩
namespace Pour5_13_3
def home : List (List Window) := [[⟨16,19,600,720,617469843,1,1⟩,⟨20,168,3720,6680,3359609467,1,1⟩,⟨169,204,6720,8120,3703939853,1,1⟩],[⟨13,129,480,5120,4113986283,1,1⟩,⟨130,204,5160,8120,5180782625,1,1⟩],[⟨8,94,280,3720,4508341889,1,1⟩,⟨95,204,3760,8120,6661765238,1,1⟩],[⟨2,51,231,2000,4776938289,1,1⟩,⟨52,204,2040,8120,8153648846,1,1⟩],[⟨3,190,297,7560,10984864273,4,1⟩,⟨191,204,7600,8120,9661077984,1,1⟩]] ++ arcRows 204 84 5 0x8daae8db15842368add2124208d9a98f9a9342364a38155ad08d8a96812d882360aca0b0ce08d7ae21f651c235bda52d2fc08d67d00759602358129e681208d58d8b634bc23545eb4365a08d4a30dcfcdc2350bebb6dad08d3bd915c47422cd32d9e19008b2dd1f4fb5822c9bb33ef8f08b201c09009822c657ec61bc08b12b8f12a9c20c309b7a60508b05a964710022bfd0245f53082f8ec73fbd822bcab4666ec08aec828f74d022b99b38801a08ae06c1d10842236a012f1c9088d4a9788c8c2233b9eb4144088c93af205ec2230e8d3e25a088be20cca214222e2cdbdb43088b35b3d0348222b860e5a70088a8ea6780842228f4723c1c0889ece5e17c4222548834d9608890676867a42222f0646cd108887308499402220ad0eba850887e4caca9bc221e7e73fc3908875bb98cbb0221c647e459d0886d7ce057c4221a5f0ee60f088658ff5375822186dfd2f750885df41ead102216911512df08856a8736e302214c8158fd90884fabd301f4221312aef47a08848fcde621420917080edc10883e0b10e154208ec853d20d0823849689208208d60c56f5808232ce09b67c208c0a7c40830822d9671674c208ac4ca66b3082289fb0ea4c20898ee5bad608223e6632d3c208867e53bff0821f66a2e12820874ebeb7f50821b1c01c8242085bf6aba5c082151d0b66702084d1be813b082117ab9e1582083ede0f8520820dfc864ed022031239028d
def far : List (List Window) := arcBlanks 116 (arcRows 116 12 37 0x82427eb4c2c4209027ab11820823ec5273680208f3c8a36e80823b25b3ab9c208e57f250a408237a06a5914208d79e5ae9e08234354d3a64208ca262ea8708230e44ecd38208bd1649377) 37 0
theorem valid : Taxed ndE8 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_13_3
def ndE9 : Trial := ⟨1500,23,10,9,[]⟩
namespace Pour5_13_3Last
def home : List (List Window) := [[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,204,2800,8120,2848637971,1,1⟩],[⟨2,124,4920,4920,3091103241,1,1⟩,⟨125,204,4960,8120,3988105816,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,204,7400,8120,5135649227,1,1⟩]] ++ arcRows 204 86 3 0x9199419c00302464479a3f3008f890e9d678023e04494447108f79299b9afc23dc55251bff08f699352ca182457babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08f39fdd0a4f023ccb5e2d10908f2bc597141823c932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ce98121a9c42338d4f83f9a08cdd3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8229fb5258e2d08a7a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208825da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndE9 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_13_3Last
def nsa0 : LastTax := ⟨ndE9,204,91,Pour5_13_3Last.valid,by decide +kernel⟩
def nr99 : GardenThird := ⟨ndE8,204,91,Pour5_13_3.valid,nsa0,28161263496024228,by decide +kernel⟩
def ndF0 : Trial := ⟨2547,19,7,3,[14, 11, 6]⟩
namespace Pour5_14_3
def home : List (List Window) := [[⟨15,19,560,720,616261385,1,1⟩,⟨20,115,760,4560,2770782617,1,1⟩,⟨116,203,4600,8080,3687580501,1,1⟩],[⟨12,127,440,5040,4073791921,1,1⟩,⟨128,203,5080,8080,5157910010,1,1⟩],[⟨7,88,240,3480,4352545982,1,1⟩,⟨89,203,3520,8080,6632356486,1,1⟩],[⟨2,87,231,3440,6238285126,1,1⟩,⟨88,203,3480,8080,8117647619,1,1⟩]] ++ arcRows 203 85 4 0x236a2d24bad308da08ec7298823661f0721d808d907ca936d823622420c94108d80b7bff874235e3c9d43d908d6d8ca5d6c423597f87218108d5e83270a882355c6f6620e08d4fc847d17423522221591e08d415ca5687022ce912eaa9e08b3340d79a4822cb144391a708b257570598c22c7ab83c51808b17fafb4b3822c45711581908b0ad1fd3f5820c11719af38082fdfc538f7820bdec351f2e08af179f7453820bad5f244b3082e54a5670d822b7d46ad0fd088d96dd2c1142234e7b5d8fe088cde4c2e4d822320fe78b5f088c2af714d50222f4d10db30088b7ce1abf7c222c9f3f1d7a088ad40ecad54222a067b97cb088a308034ebc222782cafd78088946acb6fc02223ed9544850888b168dbe7c2221a2dc451f0888214f905b8221f6cc76e520887965d56cdc221d4b4514fb0887108cc7474221b3e3b605608868fd64b24422194587263a0886142fcf37c221760fa9f1908859d8c6b7042215905bee6308852bdbff3d42213d3637ccb0884bf0ac2354209229ba231a08245700c8e48208f7088a71a0823adbf834fc208e01e3d5e40823544a17170208ca4b8796d0822ff1fdb884208b5866ce700822ae159b038208a1c34418d082260f9178602088ef48d21708221790674102087d0ac9cc00821d1995fa7c2086bf45b26308216e37619d82085414118d90821331123dc0208459b8f5800820fa5b3304420837b2bf0d80880c3afdab1c2202a3ecf9be
def far : List (List Window) := arcBlanks 116 (arcRows 116 12 37 0x82426c495cec2090231ef3740823eb332acb8208f381c52820823b143a2514208e53a3b8ca082378f70463c208d75b788be0823424d75684208c9e566ee908230d4621f68208bcd7b0d5c) 37 0
theorem valid : Taxed ndF0 203 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_14_3
def ndF1 : Trial := ⟨1500,24,10,8,[]⟩
namespace Pour5_14_3Last
def home : List (List Window) := [[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,203,3160,8080,2841610814,1,1⟩],[⟨2,130,5160,5160,3165598836,1,1⟩,⟨131,203,5200,8080,3978236732,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,203,7600,8080,5122863343,1,1⟩]] ++ arcRows 203 86 3 0x8f9735f2508023e3c79d516908f871a3c3f8423dfca57c75908f774bf58c4023dbe085c18c08f67cbdad18823d74c6d2c9f08f55b1c9221c23d39167bb8508f46ed4c62d023cfea39e52e08f3878865ef823cc570f988108f2a542502202348d813d96c08d1c80d2736823456d70b41608d0eff34ddbc2342174f2daf08d01cfee2dcc233ed5d7327e08cf4f39bc3dc233ba92f809708ce86ad617282338917d8eae08adc3630483c22b58ee56e3908ad056379ee422b2a189a80008ac4cb72ef9822afc98b120608ab99661e3ec22ad07089d6d08aaeb77c1fd422aa5a1f1ac808aa42f303cc822a7c2e8f2d208a99fde2923422a5417dd14408a9023ebc0ac22a1da3f7d9808a82ceafcbb8229f927b037708879dab933a0221d604723dc088713d1a374c221b43ad3a9c08868f5edf45c22193cb1433f08861053835b422174b50e4be088596ae1421422156f824ab90885226b0cd002213a932c2060884b3847def02211f8450d28088449f1983c022105c8f63b70883e5a6209e4220ed5d90f0f08834d4d1b878220c87e5788f0882f7e229a44220b3c114dd40882a75c4a280220a0398312808825b9d1e9dc2088ddf207340822147ea79802087ca759e800821d1d1f3e182086c85334260821935db6d182085d68eb263082158dcd6780208490781ffd08210afa155542083ca9073ed0820db0f08d8c208310b2f7ad0820adee150082082610b43df082083198c3442201b97e3481
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndF1 203 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour5_14_3Last
def nsa2 : LastTax := ⟨ndF1,203,91,Pour5_14_3Last.valid,by decide +kernel⟩
def nsa1 : GardenThird := ⟨ndF0,203,91,Pour5_14_3.valid,nsa2,24745153775172312,by decide +kernel⟩
def our5Next : ℕ → ℕ → GardenThird
  | 11, 3 => nr95
  | 12, 3 => nr97
  | 13, 3 => nr99
  | 14, 3 => nsa1
  | _, _ => tinyGardenThird
theorem nma8 : GardenFour 5 4 := by
  refine ⟨our5,217,93,10248495450060816,our5Next,
    ⟨by decide,by decide,Biv.nw45⟩,Pour5.valid,?_⟩
  decide +kernel
end Aster71.Tests
namespace Aster71.Biv
def nw48 : List TwinStep := [⟨874562,28927,11319,22116,121,172,2,1,91158553,27001784182132821⟩,⟨889919,17710,7181,13494,73,172,2,1,14121451,4136389552581079⟩,⟨903328,17710,7181,13500,73,173,2,1,14019312,4159858585407651⟩,⟨918791,17710,7181,13506,73,173,2,1,14027091,4162664005380633⟩,⟨933779,17710,7181,13512,73,173,2,1,14034713,4165438876845212⟩,⟨948367,17710,7181,13518,73,173,2,1,14042347,4168216792188210⟩,⟨962903,17710,7408,13524,73,173,2,1,15314887,4509865873649516⟩,⟨978133,17710,7408,13530,73,173,2,1,15323292,4512880503496675⟩,⟨992930,17710,7408,13536,73,173,2,1,15331648,4515886626443504⟩,⟨1009682,17710,7408,13542,73,174,2,1,15220622,4541346865472856⟩,⟨1028424,17710,7408,13549,73,174,2,1,15229988,4544807470416698⟩,⟨1050029,17710,7559,13557,73,174,2,1,16110111,4784174196993564⟩,⟨1073597,17710,7559,13566,73,174,2,1,16122015,4788695721648329⟩,⟨1098864,17710,7937,13576,73,175,2,1,18288018,5439849419450206⟩,⟨1129366,17710,7710,13586,73,175,2,1,16912923,5066154039957810⟩,⟨1164537,17710,7937,13572,69,176,2,1,18333718,5511795992382498⟩,⟨1206934,17710,7937,13586,69,176,2,1,18348586,5518784130163150⟩,⟨1258732,17583,8291,13501,68,177,2,1,20309818,6120982500974557⟩,⟨1322545,17583,8727,13521,68,177,2,1,23257997,6945840438468178⟩,⟨1400761,17583,9163,13545,68,178,2,1,26185241,7861187840546894⟩,⟨1496649,17583,9163,13575,68,179,2,1,25977990,7910854084673296⟩,⟨1601919,17583,8727,13612,68,180,2,1,22668874,7070339036300523⟩,⟨1719714,17583,8727,13652,68,182,2,1,21619087,7009432100507015⟩,⟨1782860,28465,13026,22063,99,178,2,1,117859890,37769346263862679⟩]
theorem nw47 : Contact.TwinPlan 6 4 9440000000000000 217 94 :=
  twinTest.sound (xs:=nw48) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our6 : Trial := ⟨2516,6,4,4,[36, 34, 31, 28, 25, 20, 14, 7]⟩
namespace Pour6
def home : List (List Window) := [
  [⟨37,44,1440,1720,1693344318,1,1⟩,⟨45,217,1760,8640,3805433267,1,1⟩],
  [⟨35,111,1360,4400,3783639988,1,1⟩,⟨112,217,4440,8640,5323067707,1,1⟩],
  [⟨32,58,1240,2280,3506553573,1,1⟩,⟨59,217,2320,8640,6845608835,1,1⟩],
  [⟨29,49,1120,1920,3939058167,1,1⟩,⟨50,217,1960,8640,8380267253,1,1⟩],
  [⟨26,84,1000,3320,6112714248,1,1⟩,⟨85,217,3360,8640,9932072613,1,1⟩],
  [⟨21,56,800,2200,5759493241,1,1⟩,⟨57,217,2240,8640,11505254248,1,1⟩],
  [⟨15,41,560,1600,5772366294,1,1⟩,⟨42,217,1640,8640,13103641107,1,1⟩],
  [⟨8,24,495,920,5664807768,1,1⟩,⟨25,217,960,8640,14730803821,1,1⟩],
  [⟨4,53,561,2080,9307980760,1,1⟩,⟨54,217,2120,8640,16390111551,1,1⟩],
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
  [⟨29,217,8640,8640,365486688124,1,1⟩],
  [⟨29,217,8640,8640,373106732686,1,1⟩],
  [⟨29,217,8640,8640,380802895586,1,1⟩],
  [⟨30,217,8640,8640,388574887312,1,1⟩],
  [⟨30,217,8640,8640,396422414687,1,1⟩],
  [⟨30,217,8640,8640,404345180959,1,1⟩],
  [⟨31,217,8640,8640,412342885897,1,1⟩],
  [⟨31,217,8640,8640,420415225872,1,1⟩],
  [⟨31,217,8640,8640,428561893942,10,1⟩],
  [⟨32,217,8640,8640,436782579918,10,1⟩]]
def far : List (List Window) := arcBlanks 122 (arcRows 122 10 35 0x883d379edba8220ed6fc52a108839875a12a0220dee761be708835f36a9ce8220d0d037279088327bbe0d70220c329d963a0882f20306ab0220b5825903e) 35 0
theorem valid : Trimmed our6 217 94 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour6
def ndF2 : Trial := ⟨2510,17,7,4,[17, 13, 8, 2]⟩
namespace Pour6_11_3
def home : List (List Window) := [[⟨18,64,680,2520,2045907463,1,1⟩,⟨65,206,2560,8200,3703599837,1,1⟩],[⟨14,125,520,4960,4011978200,1,1⟩,⟨126,206,5000,8200,5180431057,1,1⟩],[⟨9,94,320,3720,2501796041,4,1⟩,⟨95,206,3760,8200,6661602620,1,1⟩],[⟨3,48,231,1880,2570754971,4,1⟩,⟨49,206,1920,8200,8153952684,1,1⟩]] ++ arcRows 206 85 4 0x236b8e2edddb08da5f09623cc23676eff6bb608d959b08353023636372e40f08d85945d547c235f6bb4b3ee08d729248e104235ab907a1bf08d6349f0ff582356f0f514fe08d5451dc3e6023533d07094208d45aaa71884234f9d63f41e08d3754e8a83c234c1230e6dc08b295132421822c89b91732808b1ba00eff7022c539a78b9108b0e4203372422c1ec935f4008b01378be1e422beb473302d08af4811de69422bb916322e908ae81f254b5422b8837d070508adc1204467c22b58ad816e808ad05a122ae422b2a788adb808ac4f79a298022afd99ff1d1088b9ead9e184222d212b71ef088af33ffb7b0222a7e34b318088a4d328ebd02227f0c0acd70889609ae62fc222450c591700888c919b12dc2221fd4e23c9088836de8d138221fbee909170887a9e60e928221d9584dd030887222ade974221b810805d508869fa574c302219814f8ad80886224bc7e542217962dc0c50885aa10f37942215bf68c878088536e4d15302213fcb8dcf10884c8b386d8c22124dc66ef408845f65059c4220f8ed149050883b4c41f254220e1bda2e8e08835a47234cc208cbac43b2e0823042f0e55c208b6aedd0400822b2501e774208a2b99cb6b0822647757fcc2088fbecc3b308221a69d82e02087daea6cfe0821d3e4369982086c77348aa0821703f0a64c20854878a39d082134a9a712020845f55fe040820fb95044f422037f6b63650880c498e4fbc2202a42519ab
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 36 0x2090af423d8a08240d95009a4208fbf0d993d0823d25bf5678208ed57b56b1082398cc21384208df28f8f7a082360e61a89c208d164aca4f08232aa989138208c40a9a8980822f615102b8208b71a48bfc) 36 0
theorem valid : Taxed ndF2 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_11_3
def ndF3 : Trial := ⟨1500,22,10,10,[]⟩
namespace Pour6_11_3Last
def home : List (List Window) := [[⟨1,59,2320,2320,848702631,4,1⟩,⟨60,206,2360,8200,2862640784,1,1⟩],[⟨2,118,4680,4680,1687698469,4,1⟩,⟨119,206,4720,8200,4007772716,1,1⟩],[⟨2,206,8200,8200,5141305336,4,1⟩]] ++ arcRows 206 86 3 0x919d58e329e42465479159f60918cf755d4142461390b092b08f7ce4dfde6823dd3e62150208f6d223ca5742458975fd35c0915abd93bd1c2454cc7476b008f4bba4fd03823d115c8e41308f3d0862d55c23cd7388c80408f2ea879b5bc23c9e5dee7b208f209b3da4d423c66cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308cebadb8c34423395bed999608cdf4734771023364d11170008cd336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244229ffa7932eb08a7b697fa89c229dbfc50e0708a72aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0088261a7882a02208f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndF3 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_11_3Last
def nsa4 : LastTax := ⟨ndF3,206,91,Pour6_11_3Last.valid,by decide +kernel⟩
def nsa3 : GardenThird := ⟨ndF2,206,91,Pour6_11_3.valid,nsa4,31577373216876144,by decide +kernel⟩
def ndF4 : Trial := ⟨2500,18,7,4,[15, 12, 7]⟩
namespace Pour6_12_3
def home : List (List Window) := [[⟨16,17,600,640,577928056,1,1⟩,⟨18,101,680,4000,2571254128,1,1⟩,⟨102,205,4040,8160,3687201323,1,1⟩],[⟨13,124,480,4920,2232246188,4,1⟩,⟨125,205,4960,8160,5157503456,1,1⟩],[⟨8,90,280,3560,2442609058,4,1⟩,⟨91,205,3600,8160,6632122920,1,1⟩],[⟨2,48,231,1880,2565661080,4,1⟩,⟨49,205,1920,8160,8117864318,1,1⟩],[⟨3,190,297,7560,10910099207,5,1⟩,⟨191,205,7600,8160,9619422823,1,1⟩]] ++ arcRows 205 84 5 0x8dac045c9d742368f1ff90c508d9b9f09c5202364e265544908d8b87b6d1582360e660faba08d7bbf11fc3c235c2c665e8d08d690e2d84f023585fa7050b08d5a02f941e42354a6d635e708d4b47ce4bcc2351021b2fc308d3cdd46f8ec234d719bd93408b2ec3f80e5c22c9f57ca76b08b20fc70535022c68de080fc08b13873813a822c33ae89c4108b0664d08fa422bffcb4589c08af995b3557822bcd36111cc08aed1a51816c22b9bf09ec6708ae0f312e09422b6bfc79a6e08ad52054f16422b3d5b016b108ac9a269bccc22b100d65598088be799681b0222e4149e9a2088b3a6122bac222b971699c2088a928038cd022290243e7530889eff7f514c22255487be040889091b7a2402222f9938857088874fde598c2220b398a09e0887e61d30a3c221e82899d9908875c7514274221c66516f150886d7ff3de18221a5ed2494a088658b3066c822186be4686e0885de851ccc822168d54a8a90885696726a2c2214c2e2eeff0884f9475448022130c4060c808848e0fe861c2211690d68ee0883df2362fd4220ec1b2f780088382d7223a4220d59788a0e08232afceecf8208c02b93d1e0822d76c9e964208abcc71164082287f72fa34208986d7469e08223c661897c20885fffab4f0821f47aa279020874734258f0821afed55b242085ba6acd6f0821509cc564c2084cd29359808211697570c02083e9dd198c0880dedcd19d022030ee7d16b
def far : List (List Window) := arcBlanks 116 (arcRows 116 12 37 0x82423c2d2b3c2090172d55f30823e83c72184208f2c597e5e0823ae5947ff4208e48151edf0823761a6cf4c208d6a62dc6208233f80160b0208c9341a63308230a89807f8208bc2ac609f) 37 0
theorem valid : Taxed ndF4 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_12_3
def ndF5 : Trial := ⟨1500,23,10,9,[]⟩
namespace Pour6_12_3Last
def home : List (List Window) := [[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,205,2800,8160,2855647919,1,1⟩],[⟨2,124,4920,4920,3091103241,1,1⟩,⟨125,205,4960,8160,3997951085,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,205,7400,8160,5148404948,1,1⟩]] ++ arcRows 205 86 3 0x919b4d4198cc2464c79640df08f8b02fb3f8023e0bed0041e08f7b073f086823dcc9c3e1c108f6b5ac8b8dc2458290f648708f590efc6e4c23d463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08f2d3708a4b023c98bf0a63f08f1f3d1a32c8234617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408cde41887b7423360dad3c3308ad241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d7908a7ae494edd0221d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742088ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndF5 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_12_3Last
def nsa6 : LastTax := ⟨ndF5,205,91,Pour6_12_3Last.valid,by decide +kernel⟩
def nsa5 : GardenThird := ⟨ndF4,205,91,Pour6_12_3.valid,nsa6,28161263496024228,by decide +kernel⟩
def ndF6 : Trial := ⟨2491,19,7,4,[14, 11, 6]⟩
namespace Pour6_13_3
def home : List (List Window) := [[⟨15,17,560,640,576887786,1,1⟩,⟨18,132,5240,5240,2937163887,4,1⟩,⟨133,204,5280,8120,3671537968,1,1⟩],[⟨12,122,440,4840,2210051883,4,1⟩,⟨123,204,4880,8120,5135601417,1,1⟩],[⟨7,84,240,3320,2354757193,4,1⟩,⟨85,204,3360,8120,6603956337,1,1⟩],[⟨2,85,231,3360,6097845636,1,1⟩,⟨86,204,3400,8120,8083373774,1,1⟩]] ++ arcRows 204 85 4 0x236a7509dec208da1a38ce4382366618e45e308d917c42533c2362616fa48108d81a2c38974235e74d9aa0b08d6ed4e7f1142359cf0db36e08d5fb73dcf002356118447a208d50e8c4956c235267daee6a08d426a19bb40234ed2385c5108b343bd5567822cb50c1e17b08b265e89b72422c7e39b4e8c08b18d2c2f33822c48ae6d57c08b0b990660a022c146c4e5ac08afeb1d1fb0822be1754027708af21d9bb20422bafcb0937c08ae5dcd09bf022b7f6f4ad8508ad9efd4094c22b50637d2fc08ace56fe739c22b22a8eaa8a088c3129c4200222f640aaa59088b822ec5cf8222cb2b9b63f088ad881e89c4222a16a5aeb4088a3425184b422278fd3ee69088949dacec782223f8dbc7c40888b3e0fda282221ab62c7b80888231db436c221f72be35910887978da7f2c221d4edd37850887112ba6788221b3fa6cfb108868ff050d14221944f8b5a4088613d1ccc0822175ea6067908859cc36b42422158c75c7cb08852ab54357c2213ce213a930884bd93c08f822122351fc57088455472515c220f6ace6af40883ac35bc6a0220dfb5d29c008235293ddfc8208c9d9ab9760822fd4a8b844208b50e761ea0822ac2e85dd8208a148831a908225f0d67aec2088e7a443d2082215acfa76c2087c9422be50821cfca99d0c2086b845adab08216d07187e020853cac08c6082131f9713302084559a0a440820f965aca90220377a6e3c80880c2e4b74e42202a11f8923
def far : List (List Window) := arcBlanks 116 (arcRows 116 13 36 0x20908adbe4aa082404c2cf860208f9cdd39470823ca14ad240208eb56c5a200823910aa76e0208dd48dba51082359a56be7c208cfa423f76082323e4bac28208c2686f0190822efc7517a0208b51e0bcec) 36 0
theorem valid : Taxed ndF6 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_13_3
def ndF7 : Trial := ⟨1500,24,10,8,[]⟩
namespace Pour6_13_3Last
def home : List (List Window) := [[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,204,3160,8120,2848637971,1,1⟩],[⟨2,130,5160,5160,3165598836,1,1⟩,⟨131,204,5200,8120,3988105816,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,204,7600,8120,5135649227,1,1⟩]] ++ arcRows 204 86 3 0x8f99419c003023e4479a3f3008f890e9d678023e04494447108f79299b9afc23dc55251bff08f699352ca1823d7babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08f39fdd0a4f023ccb5e2d10908f2bc5971418234932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ce98121a9c42338d4f83f9a08add3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8229fb5258e2d0887a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208825da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndF7 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_13_3Last
def nsa8 : LastTax := ⟨ndF7,204,91,Pour6_13_3Last.valid,by decide +kernel⟩
def nsa7 : GardenThird := ⟨ndF6,204,91,Pour6_13_3.valid,nsa8,24745153775172312,by decide +kernel⟩
def ndF8 : Trial := ⟨2482,20,7,4,[13, 10, 5]⟩
namespace Pour6_14_3
def home : List (List Window) := [[⟨14,17,520,640,575845637,1,1⟩,⟨18,159,3500,6320,3219622398,1,1⟩,⟨160,203,6360,8080,3655873036,1,1⟩],[⟨11,120,400,4760,2187766900,4,1⟩,⟨121,203,4800,8080,5113697206,1,1⟩],[⟨6,70,200,2760,2295783391,4,1⟩,⟨71,203,2800,8080,6575787009,1,1⟩],[⟨2,115,231,4560,7088939803,4,1⟩,⟨116,203,4600,8080,8048879934,1,1⟩]] ++ arcRows 203 85 4 0x2369e8fa9db808d9f7f1426a42365db58621108d8f6ee8eac82361e0f0166808d7fabfd9ae4235df9ed8b6908d6cf831a1a823595a8eeb1c08d5defdb77242355a2494ecd08d4f362ce1782351fdc17fe508d40cbc3d52822ce6d1e523608b32b138e4f022caf085350408b24e71edd5022c7881a181508b176e0250e822c433ff4ca008b0a4669133022c0f455619508afd70d19eec22bdc93afa5d08af0edb2653c22bab2cc9f5b08ae4bd79015c22b7b124871908ad8e0894d2822b4c45a570308acd573c51342231ec82da61088c221df0af8222f29afae02088b740b10234222c7beeded8088acb3e2a65c2229e34a7982088a27b936b5422275fc8087e08893e93ae0d82223cd49a6c90888a95d19084222182cdf7c5088819553fbbc221f4d07a55608878e78e7608221d2be6188a088708c2ef500221b1f509ec30886882c0c9882219272544e008860caa7bbdc22174337892c08859631a7b642215734ee07a088524b1c54c82213b7250b830884b8176251822120e643add0884504ae86b4220f590f2f000883a7feb3d50220deb5dacb008234ec991a88208c8f41974f0822f9e6bf684208b441c273f0822a92b3ea84208a0933816108225c64f4cac2088ddb001860822135a013382087c099aaac0821cdc8219582086b0d5e2c208216b7376430208536e4df9b082130a88e3bc208450d69eca0820f8540cf98208373da6b300880c20f754c822029e3fb16b
def far : List (List Window) := arcBlanks 115 (arcRows 115 12 37 0x8241ac70f680208ff45a60a90823dfcd6ce54208f0baf1d410823a671d4278208e297eca7908236eb573c90208d4dcc680008233898983bc208c789745990823041a97a84208ba9daaeae) 37 0
theorem valid : Taxed ndF8 203 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_14_3
def ndF9 : Trial := ⟨1500,25,10,7,[]⟩
namespace Pour6_14_3Last
def home : List (List Window) := [[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,203,3520,8080,2841610814,1,1⟩],[⟨2,135,5360,5360,3226383440,1,1⟩,⟨136,203,5400,8080,3978236732,1,1⟩],[⟨2,195,7760,7760,5019462652,5,1⟩,⟨196,203,7800,8080,5122863343,1,1⟩]] ++ arcRows 203 86 3 0x8f9735f2508023e3c79d516908f871a3c3f8423dfca57c75908f774bf58c4023dbe085c18c08f67cbdad18823d74c6d2c9f08f55b1c9221c23d39167bb8508f46ed4c62d023cfea39e52e08f3878865ef8234c570f988108d2a542502202348d813d96c08d1c80d2736823456d70b41608d0eff34ddbc2342174f2daf08d01cfee2dcc233ed5d7327e08cf4f39bc3dc233ba92f809708ce86ad6172822b8917d8eae08adc3630483c22b58ee56e3908ad056379ee422b2a189a80008ac4cb72ef9822afc98b120608ab99661e3ec22ad07089d6d08aaeb77c1fd422aa5a1f1ac808aa42f303cc822a7c2e8f2d208a99fde2923422a5417dd14408a9023ebc0ac22a1da3f7d9808a82ceafcbb8229f927b037708879dab933a0221d604723dc088713d1a374c221b43ad3a9c08868f5edf45c22193cb1433f08861053835b422174b50e4be088596ae1421422156f824ab90885226b0cd002213a932c2060884b3847def02211f8450d28088449f1983c022105c8f63b70883e5a6209e4220ed5d90f0f08834d4d1b878220c87e5788f0882f7e229a44220b3c114dd40882a75c4a280220a0398312808225b9d1e9dc2088ddf207340822147ea79802087ca759e800821d1d1f3e182086c85334260821935db6d182085d68eb263082158dcd6780208490781ffd08210afa155542083ca9073ed0820db0f08d8c208310b2f7ad0820adee150082082610b43df082083198c3442201b97e3481
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndF9 203 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_14_3Last
def nsb0 : LastTax := ⟨ndF9,203,91,Pour6_14_3Last.valid,by decide +kernel⟩
def nsa9 : GardenThird := ⟨ndF8,203,91,Pour6_14_3.valid,nsb0,21329044054320396,by decide +kernel⟩
def ndG0 : Trial := ⟨2514,11,8,4,[19, 14, 8]⟩
namespace Pour6_5_4
def home : List (List Window) := [[⟨20,51,760,2000,1824735315,1,1⟩,⟨52,212,2040,8440,3760388634,1,1⟩],[⟨15,99,560,3920,1998240290,4,1⟩,⟨100,212,3960,8440,5259964927,1,1⟩],[⟨9,89,320,3520,2435611735,4,1⟩,⟨90,212,3560,8440,6764183695,1,1⟩],[⟨2,45,231,1760,4447600935,1,1⟩,⟨46,212,1800,8440,8280085648,1,1⟩],[⟨3,169,297,6720,10306599042,5,1⟩,⟨170,212,6760,8440,9812558270,1,1⟩]] ++ arcRows 212 83 5 0x23ec7e7e856508fa98060cd0823e846cf809a08f98caa7478023e423ac7abd08f886772f66423df3d70b72d08f750800808423db4bc2d40608f656af7183823d76ef5d5bd08d5621bf38f02353a73065a108d472cf0f0a8234ff497db6c08d388d1ed5a4234c575023a408d2a42d5984c2348cf7ba20d08d1c4e9b845c23455d3b0fa008d0eb0efee9c22c200ad534308b016a4a8c4022beb9ef548008af47b1ab02c22bb891bc73a08ae7e3c66a3422b86e4aef3e08adba4a9833822b569925a7108acfbe1450e022b27b04901108ac4304a5a2422afa2b0b34c08ab8fb80c58c22ace0a2172c08aae1fdc881022aa34dfc196088a39d704b6822266a14064108894be2472942223fa76ff6a0888b2b724e282221a0b8514308881f020f264221f5cc9dd43088790be8d838221d2e95bb90088707e6128fc221b15fd1bd30886846faef9c221912d6fbde0886064fb97ec221724eeafa708858d776ab7822154c0236c8088519d46bda0221387c05c7f0884ab5057e242211d7c6a0ec0883f7cf31130220f1ec42397088398c092f5c220dabe4f3ed08833e560e198220c4b4683c60882e8661da48208afc34cf55082296c014bac2089bdddb5570822492b60e0820888f4e0e310821ff66d5a6420876f6efcdd0821b9280c2c42085d99e0b24082157b3643882084e6cacb3808211c58f0adc2203fe63baf00880e364c65d822031eb732ea
def far : List (List Window) := arcBlanks 120 (arcRows 120 12 36 0x82421f2df26820900d8ad7700823e540ebca0208f1e368ed70823aa48f2854208e35cb7a800823710b5f488208d54496fa808233987ab628208c79ac4cff082303bc46f60208ba5eb9c35) 36 0
theorem valid : Taxed ndG0 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_5_4
def ndG1 : Trial := ⟨1500,16,11,11,[]⟩
namespace Pour6_5_4Last
def home : List (List Window) := [[⟨1,68,2680,2680,912027825,4,1⟩,⟨69,212,2720,8440,2904246135,1,1⟩],[⟨2,126,5000,5000,1744581378,4,1⟩,⟨127,212,5040,8440,4066215656,1,1⟩],[⟨2,212,8440,8440,5216757334,4,1⟩]] ++ arcRows 212 85 3 0x25684761974d09398b133668024e4165e6de009388167088cc24dffa0bb8af09177cecb9c88255b2d395bbb09364d50033e024d7428531860935554390e0824536ce0afb209146280754d4244fac7705280913751160910244c0172807509128d00c91a023c86bfc830e08f1aa58e843c23c4ec3d723c08f0cd23b63ac23c1825ca54608eff56ae523423be2e80504808cf2337db580233af0cd6b2d08ce5693ac98c2337c96793f208cd8f8711f082334b870eb5808ccce1a6015c2331be09eae108cc12557bf38232eda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c229e7eb1fc8b08a75857eb2b4229c49bf308f08a6cdf436540229a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20220920d005e7088223e8962d02208032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508808613b42cc2201c367fd02
def far : List (List Window) := arcBlanks 117 (arcRows 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350882175a2fa8c220806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid : Taxed ndG1 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_5_4Last
def nsb2 : LastTax := ⟨ndG1,212,90,Pour6_5_4Last.valid,by decide +kernel⟩
def nsb1 : GardenThird := ⟨ndG0,212,90,Pour6_5_4.valid,nsb2,34993482937728060,by decide +kernel⟩
def ndG2 : Trial := ⟨2476,12,8,4,[18, 13, 7]⟩
namespace Pour6_6_4
def home : List (List Window) := [[⟨19,50,720,1960,1792757609,1,1⟩,⟨51,211,2000,8400,3723051937,1,1⟩],[⟨14,99,520,3920,1983137324,4,1⟩,⟨100,211,3960,8400,5207830334,1,1⟩],[⟨8,84,280,3320,2347702399,5,1⟩,⟨85,211,3360,8400,6697311309,1,1⟩],[⟨2,72,231,2840,5591975542,1,1⟩,⟨73,211,2880,8400,8198502860,1,1⟩],[⟨3,182,297,7240,10623177610,5,1⟩,⟨183,211,7280,8400,9716279548,1,1⟩]] ++ arcRows 211 83 5 0x23ebd71ca96308fa6eee149b023e7a5692f8808f9650d2b15023e3882023c008d8604c37e6c23dea930840208f72c227a31823dabd0e675408f633b0beacc23d6e5ac8a6808d54073fa73023532331d75608d45275bef74234f75c3e9c308d369bf47068234bdd86f5b208d286597005423485a9daa7608d1a84cb221c2344ed29113608d0cfa11757022c19548664608affc5e310b422be5318ec8908af2e8b0c12422bb26b5b9e408ae662e22d2c22b810377ba908ada34d4d41822b50fb431ac08ace5edae59822b2253ede8308ac2e139ea7822af50e72b3008ab7bc29374c22ac92b8fc4508aacefd020682229eabbf61a088a27c43e53022262644e16008893b5e0a6f02223ba1df5890888a30d50b28222163bca3eb0888102c8e12c221f2313a43f088782b7821c4221cf80df8b00886faa7dc808221ae28dd016088677f4f07b82218e26b3dca0885fa935d0f82216f772c28608858274a8fa422152163a25308850f86d180022135fee04500884a1b3cb6d82211b2b0dad60883ef946cc2c220eff1626e9088391238b2a8220d8ea7ae7808833753bf3d4220c306eb7450882e1fbecb7c208ae3b8e347082290ebd08302089a7b5b745082243eb40bc020887b73a78e0821fab97593820875ddd5d240821b50c65c302085cb9e230308215475c063c2084dadd20e80821199faa6682083f486fb860880e12fa548c220316eae135
def far : List (List Window) := arcBlanks 119 (arcRows 119 12 36 0x82416ee4bf7c208fe2ad54b00823dad595408208ef5b4cb550823a07246c34208e0f936e01082367c4ec760208d30499553082330cd215c0208c57d3aa630822fb89791e4208b8629c8cb) 36 0
theorem valid : Taxed ndG2 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_6_4
def ndG3 : Trial := ⟨1500,17,11,10,[]⟩
namespace Pour6_6_4Last
def home : List (List Window) := [[⟨1,77,3040,3040,971243980,4,1⟩,⟨78,211,3080,8400,2897353194,1,1⟩],[⟨2,132,5240,5240,3190049612,1,1⟩,⟨133,211,5280,8400,4056532288,1,1⟩],[⟨2,195,7760,7760,5019462652,4,1⟩,⟨196,211,7800,8400,5224318200,1,1⟩]] ++ arcRows 211 85 3 0x24e7c76bac1b09396bceb6ce024e39c2790f20918638de7a10245f8570c90409176076324cc24dabeeb7c10093632671c15824d6d9832ee309153ba94d1e424530907f07009144a2c311a4244f4da503ed09135dfa7d04823cba784cb0f08f2771eabf2423c816d0b95308f195a2fb9b023c49bb144e308f0b991683e823c1364dd4b708efe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008cd802dd37f823347d02226208ccbfba19da02331866e024708cc04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018229e5ee12a5c08a750bb5c970229c2ca3464208a6c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30220919678b7b088222338bac42207fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far : List (List Window) := arcBlanks 117 (arcRows 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350822175a2fa8c208806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid : Taxed ndG3 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour6_6_4Last
def nsb4 : LastTax := ⟨ndG3,211,90,Pour6_6_4Last.valid,by decide +kernel⟩
def nsb3 : GardenThird := ⟨ndG2,211,90,Pour6_6_4.valid,nsb4,31577373216876144,by decide +kernel⟩
def our6Next : ℕ → ℕ → GardenThird
  | 11, 3 => nsa3
  | 12, 3 => nsa5
  | 13, 3 => nsa7
  | 14, 3 => nsa9
  | 5, 4 => nsb1
  | 6, 4 => nsb3
  | _, _ => tinyGardenThird
theorem nma9 : GardenFour 6 4 := by
  refine ⟨our6,217,94,13664605170912732,our6Next,
    ⟨by decide,by decide,Biv.nw47⟩,Pour6.valid,?_⟩
  decide +kernel
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
namespace Aster71.Biv
def nw5a : List TwinStep := [⟨933195,26810,10950,20614,112,173,2,1,75761502,22502459900037433⟩,⟨947935,26119,10512,20000,107,174,2,1,64904748,19564337790585216⟩,⟨1055054,26119,10844,20003,107,174,2,1,70754368,21156885206291072⟩,⟨1069125,26069,11043,19968,107,175,2,1,73598816,22181938326972524⟩,⟨1083576,26069,11043,19976,107,175,2,1,73635048,22195248426950341⟩,⟨1099434,26069,11043,19985,107,175,2,1,73675961,22210256437129989⟩,⟨1115193,26069,11043,19994,107,176,2,1,73148453,22334408565246395⟩,⟨1133824,26069,11043,20004,107,176,2,1,73192023,22350844884196692⟩,⟨1153700,26069,11043,20015,107,176,2,1,73236726,22368321061772102⟩,⟨1174832,26069,11043,20027,107,176,2,1,73286341,22387563293277402⟩,⟨1198114,25315,11138,19494,109,177,2,1,71164422,21881981078440419⟩,⟨1225662,24453,11247,18841,105,177,2,1,69924650,21290663898131028⟩,⟨1257255,24453,11247,18857,105,177,2,1,69988095,21315584163203340⟩,⟨1293413,24453,11247,18876,105,177,2,1,70063798,21345274440964103⟩,⟨1335962,23263,11398,17971,99,179,2,1,66983114,20661528716993123⟩,⟨1396372,17243,8795,13229,59,179,2,1,23134952,7027213924942028⟩,⟨1485197,17243,9054,13249,59,180,2,1,24718242,7576479362902041⟩,⟨1599768,17243,8623,13210,51,181,2,1,21986235,6856215195181686⟩,⟨1754989,17243,8623,13224,49,183,2,1,21635598,6931640317846878⟩,⟨1903656,17243,8623,13266,49,175,1,1,42799108,11570242559262180⟩,⟨1961146,17243,8623,13307,49,175,1,1,33044172,9546251048560904⟩]
theorem nw49 : Contact.TwinPlan 7 4 9440000000000000 218 94 :=
  twinTest.sound (xs:=nw5a) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our7 : Trial := ⟨2480,7,4,5,[35, 33, 30, 27, 24, 19, 13, 6]⟩
namespace Pour7
def home : List (List Window) := [
  [⟨36,44,1400,1720,1681187993,1,1⟩,⟨45,218,1760,8680,3786877295,1,1⟩],
  [⟨34,112,1320,4440,3773523408,1,1⟩,⟨113,218,4480,8680,5297240868,1,1⟩],
  [⟨31,60,1200,2360,3541431789,1,1⟩,⟨61,218,2400,8680,6812676430,1,1⟩],
  [⟨28,51,1080,2000,3990396181,1,1⟩,⟨52,218,2040,8680,8340430614,1,1⟩],
  [⟨25,87,960,3440,6177579763,1,1⟩,⟨88,218,3480,8680,9885577337,1,1⟩],
  [⟨20,58,760,2280,5820224726,1,1⟩,⟨59,218,2320,8680,11452391134,1,1⟩],
  [⟨14,40,520,1560,5874641560,1,1⟩,⟨41,218,1600,8680,13044744710,1,1⟩],
  [⟨7,23,495,880,5507755775,1,1⟩,⟨24,218,920,8680,14666249969,1,1⟩],
  [⟨4,64,561,2520,10163795018,1,1⟩,⟨65,218,2560,8680,16320314327,1,1⟩],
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
  [⟨29,218,8680,8680,366578872430,1,1⟩],
  [⟨29,218,8680,8680,374235980135,1,1⟩],
  [⟨29,218,8680,8680,381969715441,1,1⟩],
  [⟨30,218,8680,8680,389779788411,1,1⟩],
  [⟨30,218,8680,8680,397665905495,1,1⟩],
  [⟨30,218,8680,8680,405627769623,1,1⟩],
  [⟨31,218,8680,8680,413665080295,1,1⟩],
  [⟨31,218,8680,8680,421777533666,1,1⟩],
  [⟨31,218,8680,8680,429964822620,10,1⟩],
  [⟨32,218,8680,8680,438226636845,10,1⟩]]
def far : List (List Window) := arcBlanks 122 (arcRows 122 10 35 0x883cf7620da8220ec7253f850883948e2a6b8220ddf129a2208835b6caa4a8220cfe182c1b088324108c8d8220c242f81610882ee77a4aec220b514d8f07) 35 0
theorem valid : Trimmed our7 218 94 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour7
def ndG4 : Trial := ⟨2472,18,7,5,[16, 12, 7]⟩
namespace Pour7_11_3
def home : List (List Window) := [[⟨17,62,640,2440,1117579262,4,1⟩,⟨63,207,2480,8240,3684453231,1,1⟩],[⟨13,120,480,4760,2183374634,4,1⟩,⟨121,207,4800,8240,5153774731,1,1⟩],[⟨8,85,280,3360,2359877611,4,1⟩,⟨86,207,3400,8240,6627598858,1,1⟩],[⟨2,45,231,1760,2469613365,4,1⟩,⟨46,207,1800,8240,8112798140,1,1⟩]] ++ arcRows 207 85 4 0x236be8ee526e08da7507e7d6c2367c43d5b8508d96e5343cd02363b354322508d86c960ac6c235fb65e4f7408d73b25e24d8235afe8c416108d6456257adc23573193e6a508d554ac32b48235378e4e87608d4690d41e94234fd4a5da9108d3828eff2d8234c44fbf20108b2a13a8977822c8ca0aea3608b1c5189d98422c563f4e5fa08b0ee318de8822c212da4bac08b01c8d38ab822bed6d99bf808af5032fcfb022bbb00f423708ae8929adfa822b89e955d6c08adc7778410822b5a28380b608ad0b220bd0822b2bbee69d908ac542e123c422afeae7ac52088ba29f8ded4222d2f7d4f13088af67984ac8222a89b95aea088a4fbdece502227f9a15723088962b76000822245801d0100888ca9dea2642222023e1050088837d4e8c64221fc1b68abc0887aa591dc1c221d965a95640887222561f3c221b80115b2d08869f325f3c022197eb8b00f08862176404d422179223ba390885a8e4553142215ba196c290885356cab9882213f652cc4b0884c6fb9a3cc22124679082908845d793f0f0220f881e07660883b30303548220e1490355e088358662e498208cb312427208230239f5118208b6302b3b20822b05294278208a23a42edf0822627cf3f502088f41a9cdf0822187df4c602087d36870870821d211c8ce02086c06c3a5e08216ebb0caa0208542b2b1200821334ceb66820845a3e90a70820fa680460c22037b221d610880c3a2e94782202a0c7342e
def far : List (List Window) := arcBlanks 116 (arcRows 116 13 36 0x209082029104082402937f89c208f943c88c10823c7f3c4e3c208ead064d3508238ef8ab7f4208dcc647577082357a2e9fdc208cf2580bfc082321f249dac208c1ede3cb50822ede591f40208b51effb1b) 36 0
theorem valid : Taxed ndG4 207 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_11_3
def ndG5 : Trial := ⟨1500,23,10,9,[]⟩
namespace Pour7_11_3Last
def home : List (List Window) := [[⟨1,70,2760,2760,925513448,4,1⟩,⟨71,207,2800,8240,2869616692,1,1⟩],[⟨2,124,4920,4920,3091103241,1,1⟩,⟨125,207,4960,8240,4017570882,1,1⟩],[⟨2,185,7360,7360,4887287092,5,1⟩,⟨186,207,7400,8240,5173826795,1,1⟩]] ++ arcRows 207 86 3 0x919f6480c2b82465c78b8de108f8eebad317c23e1b345565408f7ec27e26b023ddb2ffb7e408f6ee9ae9760245905afd1030915c6c29841c23d535780b7f08f4d53f9605423d179a2c0bb08f3e8daac58c23cdd25b87a008f3019ea491023ca3fcd10f908f21f960cf282346c2211aa608d142cb3537023435980607e08d06b482a718234006128a6008cf9916b22c0233cc7fe16fd08cecc4044a3c23399f6842b708ce04ce05f0823368c74e9d108ad42c8bde6c22b38f46650c08ac8638ce72c22b0a7fd5f9408abcf26281e022add6b8a4e708ab1d983c64422ab1b94e51508aa7195ed5e022a876ac6d5a08a9cb257a3c422a5e816d2af08a92a4c67e7422a270c1516108a8510bfb63c22a01d22500f08a7bee685580229ddf98910908873247b1e1c221bb82d67ac0886ab3130d342219a6e4c734088629a33c91c2217abbc4bd00885ad9c563182215c6aa101208853718f36802213f79b44380884c6131b7d022123e727b3e08845a81f00b822109b05a03a0883f4591e020220f0d1b8558088359a132d58220cb60e5034088302aa4dc40220b6448b2fb0882b0b7950e8220a2659e24b088263aa4cdc42208fbb801d808221b5befa6c2087e3b762f50821d79cd00742086dd84ce57082198329f0242085e81f7db108215cd6e7ee020849dd5514f08210df890c782083d53ddcd90820dd6ca05702083190659bb0820afbecdbd82082674e6a3f0820846e1ea182201bdec7616
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndG5 207 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_11_3Last
def nsb6 : LastTax := ⟨ndG5,207,91,Pour7_11_3Last.valid,by decide +kernel⟩
def nsb5 : GardenThird := ⟨ndG4,207,91,Pour7_11_3.valid,nsb6,28161263496024228,by decide +kernel⟩
def ndG6 : Trial := ⟨2463,19,7,5,[14, 11, 6]⟩
namespace Pour7_12_3
def home : List (List Window) := [[⟨15,15,560,560,537020510,1,1⟩,⟨16,61,600,2400,1106387815,4,1⟩,⟨62,206,2440,8200,3668814256,1,1⟩],[⟨12,118,440,4680,2161025065,4,1⟩,⟨119,206,4720,8200,5131906415,1,1⟩],[⟨7,80,240,3160,2284589291,4,1⟩,⟨81,206,3200,8200,6599475062,1,1⟩],[⟨2,83,231,3280,3358339433,4,1⟩,⟨84,206,3320,8200,8078359115,1,1⟩]] ++ arcRows 206 85 4 0x236b5cde6e0f08da52c025f3823673e066efc08d94d7d5ffdc236332d3468708d84d294b5cc235f3b708e1408d71d5a1280c235a8a0bb38408d628ebbb1ac2356c256fdfe08d53982376d823530ec96c9a08d44f275da2c234f6f89b18308d369e4af32822cbe4bd201608b289c352a7422c86e87921808b1aecc0c6b822c50d0b48d208b0d9073680422c1c068c97508b0087cb6ecc22be88beb40608af3d33f4b5c22bb662993ee08ae7733cb21822b858c3a94208adb6827b00022b560a4a97708acfb2599ac022b27de1764908ac4521fd61c222fb08bc92c088b947ba6848222cf8b1d187088ae935a5560222a565dc3a1088a4351fb8f02227c99555e5088957703b8bc22242c6fc2720888c01a130d42221d9a9995608882e0c93530221f9c0099e00887a1448dd78221d73645c30088719bcecfa0221b5fbc559c0886976e6e684221960e6ae8608861a4f53590221776b6ed590885a2530591c2215a0f472c208852f69b04882213df58c3d10884c17fcc2f02212318d9ff40884587d9e63c220f7660f69c0883aecc8a3c8220e0493070e0883549c794ec208ca4bb8a060822fed6c5dc0208b5639f3e00822ad4fecc6c208a1851ff7a08225fd520eb02088ea28d5570822162b9839c2087cac256eb0821d00fe6d082086b8feb65908216d27e8df020853ced6c6a082131fc7b6c42084557cd57d0820f956c91b02203775714e90880c2cdfa41022029deb57af
def far : List (List Window) := arcBlanks 116 (arcRows 116 13 36 0x20907dcfdc170824018a25140208f9024a4b90823c6f13c8a0208ea90a2d6408238dfd34378208dc8851e56082356aec7160208cee96939b08232105c3110208c1b3bcb000822ed00f3810208b4e6dc9ec) 36 0
theorem valid : Taxed ndG6 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_12_3
def ndG7 : Trial := ⟨1500,24,10,8,[]⟩
namespace Pour7_12_3Last
def home : List (List Window) := [[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,206,3160,8200,2862640784,1,1⟩],[⟨2,130,5160,5160,3165598836,1,1⟩,⟨131,206,5200,8200,4007772716,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,206,7600,8200,5161130730,1,1⟩]] ++ arcRows 206 86 3 0x8f9d58e329e423e5479159f608f8cf755d41423e1390b092b08f7ce4dfde6823dd3e62150208f6d223ca57423d8975fd35c08f5abd93bd1c23d4cc7476b008f4bba4fd03823d115c8e41308f3d0862d55c23cd7388c80408f2ea879b5bc2349e5dee7b208d209b3da4d423466cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308cebadb8c34423395bed999608cdf4734771022b64d11170008ad336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244229ffa7932eb08a7b697fa89c221dbfc50e0708872aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0088261a7882a02088f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndG7 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_12_3Last
def nsb8 : LastTax := ⟨ndG7,206,91,Pour7_12_3Last.valid,by decide +kernel⟩
def nsb7 : GardenThird := ⟨ndG6,206,91,Pour7_12_3.valid,nsb8,24745153775172312,by decide +kernel⟩
def ndG8 : Trial := ⟨2454,20,7,5,[13, 10, 5]⟩
namespace Pour7_13_3
def home : List (List Window) := [[⟨14,15,520,560,536039339,1,1⟩,⟨16,96,600,3800,2483089925,1,1⟩,⟨97,205,3840,8160,3653173912,1,1⟩],[⟨11,116,400,4600,2138579498,4,1⟩,⟨117,205,4640,8160,5110036214,1,1⟩],[⟨6,67,200,2640,2232936143,4,1⟩,⟨68,205,2680,8160,6571348884,1,1⟩],[⟨2,113,231,4480,6987019009,4,1⟩,⟨114,205,4520,8160,8043917234,1,1⟩]] ++ arcRows 205 85 4 0x236ad0cc8eb008da3077ed6182366b7cdc68508d92ca7148b82362b250d85e08d82dbc31fac235ec0817e3308d6ff8df5140235a158a05fc08d60c74dc078235653191fdd08d51e5803a382352a4ad211008d4354149c64234f0a6cda7708b3513a3790c22cb847dbe0608b2724bfb32822c81303c41c08b1987f60bf822c4b6214cbf08b0c3dcc9f1022c16df6fc3108aff46c24a0c22be3aa3920708af2a34dfcd822bb1c43b9f708ae653ddeed422b812f1d55908ada58d6b47822b51ec5bc3108aceb29230ac22b23fd4745f088c3615e5ba0222f762fdd84088b8657bd8e0222cc1e64fa8088adbf1c54c4222a23022ab6088a36e60a06422279989546408894c29170dc222400ddb4d40888b5963bed42221b11521e9088824443d9f8221f764aa7440887982ffd414221d506e1f360887115476bfc221b3f6749ae08868faa7b9f022194314a39b0886132863a3c22175b4a13c508859bc1b2578221587cf693008852966b07d82213c85ea7af0884bc03f8c9c22121ca220b708845381f78f8220f64a3cfb50883aa960b444220df495bfef082350d2bdd3c208c9664b6850822fb738fa40208b497117350822aa4d3e058208a0cffb21308225d2d464c42088e036ef59082213d9341402087c21c1f2b0821ce0dfd6782086b191154f08216b94bebfc208537280f49082130ac059d0208450bb04460820f84588af42083738bf97c0880c1f906f0422029de2baa9
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x20905e1253d10823f9de7e218208f727f826d0823bfc8f7b58208e8d67c74208238752efc88208daed011840823507d33a50208cd6b9c90c08231b47a4dd0208c05227d540822e7b1240c4208b3a038c7e) 36 0
theorem valid : Taxed ndG8 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_13_3
def ndG9 : Trial := ⟨1500,25,10,7,[]⟩
namespace Pour7_13_3Last
def home : List (List Window) := [[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,205,3520,8160,2855647919,1,1⟩],[⟨2,135,5360,5360,3226383440,1,1⟩,⟨136,205,5400,8160,3997951085,1,1⟩],[⟨2,195,7760,7760,5019462652,5,1⟩,⟨196,205,7800,8160,5148404948,1,1⟩]] ++ arcRows 205 86 3 0x8f9b4d4198cc23e4c79640df08f8b02fb3f8023e0bed0041e08f7b073f086823dcc9c3e1c108f6b5ac8b8dc23d8290f648708f590efc6e4c23d463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08d2d3708a4b023498bf0a63f08d1f3d1a32c8234617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408ade41887b7422b60dad3c3308ad241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d790887ae494edd0221d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742088ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndG9 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_13_3Last
def nsc0 : LastTax := ⟨ndG9,205,91,Pour7_13_3Last.valid,by decide +kernel⟩
def nsb9 : GardenThird := ⟨ndG8,205,91,Pour7_13_3.valid,nsc0,21329044054320396,by decide +kernel⟩
def ndH0 : Trial := ⟨2444,21,7,5,[12, 9, 4]⟩
namespace Pour7_14_3
def home : List (List Window) := [[⟨13,15,480,560,534947039,1,1⟩,⟨16,125,4960,4960,2830613647,1,1⟩,⟨126,204,5000,8120,3636789393,1,1⟩],[⟨10,112,360,4440,2096808057,4,1⟩,⟨113,204,4480,8120,5087127946,1,1⟩],[⟨5,52,165,2040,2158655587,4,1⟩,⟨53,204,2080,8120,6541893683,1,1⟩],[⟨2,139,231,5520,7741525991,4,1⟩,⟨140,204,5560,8120,8007858334,1,1⟩]] ++ arcRows 204 85 4 0x236a43ab88c408da0dec2ee0c23663088162608d90b8dcb5d0236230c3858908d80e0ca45d4235e4489b2c508d6e1813021c2359a006cd0e08d5efbddf4c02355e2dbe22208d502ee3e51423523993ab8308d41b1c3326822cea4551a5f08b338514efd822cb2345c0f108b25a96c819c22c7b689b7f908b181f572b0022c45e43802c08b0ae75b8b2022c11a93deec08afe01f9055422bdeb99b59c08af16fa7126c22bad171d2a708ae530d476d022b7cc36bb4808ad945e6595422b4dc006cde08acdaf3735d0223200e41484088c26d15a5ac222f3af3bb57088b77fc2f7a4222c8a3de59b088ace7718f5c2229eecd22cd088a2a44303bc222768a78c26088940afeb4342223d48558680888aae148024222187be20d108881a4bc382c221f4fd62a3d08878eec4fd98221d2cbd96bd088708bdfbf10221b1e5c76c8088687b9aead022192491a22f08860bd5d800c22173f3166c90885950616f0422156e0408ec0885233ad39402213b0c412690884b660cc7402212071c6e1008844e6096ee0220f52611e110883a63ef030c220de4193f1808234cea08e64208c87956f2f0822f7f320a48208b3c37078b0822a72f368c4208a0143f26308225a6c137502088d5e3daec0822116f9935c2087b91d811b0821cbf71fbd82086a9d458c9082169f0aaef020853123835208212f4ce94e020844bc349810820f7280081420836f94a1d10880c11a42d4022029ae1c2f6
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x20905967b2090823f8b789cf0208f6df2c2920823bea99cec0208e88f9f6720823863b742c8208daa824fe808234f6de1ad4208cd28d4a4b08231a40cbebc208c011888e40822e6b3187b8208b361d7db7) 36 0
theorem valid : Taxed ndH0 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_14_3
def ndH1 : Trial := ⟨1500,26,10,7,[]⟩
namespace Pour7_14_3Last
def home : List (List Window) := [[⟨1,96,3800,3800,1941551123,1,1⟩,⟨97,204,3840,8120,2848637971,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,204,7120,8120,3988105816,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,204,7960,8120,5135649227,1,1⟩]] ++ arcRows 204 86 3 0x8f99419c003023e4479a3f3008f890e9d678023e04494447108f79299b9afc235c55251bff08d699352ca1823d7babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08d39fdd0a4f0234cb5e2d10908d2bc5971418234932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ae98121a9c422b8d4f83f9a08add3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8221fb5258e2d0887a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208225da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far : List (List Window) := arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid : Taxed ndH1 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_14_3Last
def nsc2 : LastTax := ⟨ndH1,204,91,Pour7_14_3Last.valid,by decide +kernel⟩
def nsc1 : GardenThird := ⟨ndH0,204,91,Pour7_14_3.valid,nsc2,17912934333468480,by decide +kernel⟩
def ndH2 : Trial := ⟨2476,12,8,5,[18, 13, 7]⟩
namespace Pour7_5_4
def home : List (List Window) := [[⟨19,48,720,1880,982170272,4,1⟩,⟨49,213,1920,8480,3740736898,1,1⟩],[⟨14,93,520,3680,1921579617,4,1⟩,⟨94,213,3720,8480,5232607105,1,1⟩],[⟨8,79,280,3120,2276071738,4,1⟩,⟨80,213,3160,8480,6729287035,1,1⟩],[⟨2,71,231,2800,3111430577,4,1⟩,⟨72,213,2840,8480,8237852713,1,1⟩],[⟨3,181,297,7200,10593400925,4,1⟩,⟨182,213,7240,8480,9763235797,1,1⟩]] ++ arcRows 213 83 5 0x23ecd682923d08faad57d268023e89962d0a408f9a0a4a353023e470f3d51208f89922fb1cc23df857ad8a308f761e225da823db8ed2ca3808f666d799d7023d7ad3051ca08d57113561a42353e0ba356708d4809ee35cc23502995eeec08d3958374408234c87e792c508d2afc9de89c2348fbd1b2df08d1cf7a93520234585753d1808d0f49d9604422c224f1548808b01f3a71f7022beda6324c808af4f582e66c22bba5e5ae4508ae84fd4092022b887918a7a08adc02f7ba6c22b57f7ca6c608ad00f3fe27c22b28db9f45d08ac474f1c62022afb2590b8708ab93444777822aced65c02e08aae4d5f0768222a3ee7a564088a3c0566da0222672611ffb08894da7c54c82224006025ad0888b3e8d32442221a467191608881faa69c0c221f5e689699088790e840f88221d2e4f7d620887079bfe854221b13fdceb9088683bce897022190f4b621b0886053f8d04c22172004697e08858c155bf98221545e7c17f0885182c35250221380a50a110884a96de6ca02211cfda86140883f614eb294220f17896013088396e067738220da42a2aa408833c5bcb394220c433b13f00882e65d9fdd0208af4082699082294b52fd982089b5bee6a708224729c22bc2088876b4b5d0821fd79de6c4208767f4f15c0821b75aa4a0c2085d365e0ac08215638552c42084e133b2b208211b0aa01802203f9906e670880e24b4feb422031ac59711
def far : List (List Window) := arcBlanks 119 (arcRows 119 12 36 0x82416ee4bf7c208fe2ad54b00823dad595408208ef5b4cb550823a07246c34208e0f936e01082367c4ec760208d30499553082330cd215c0208c57d3aa630822fb89791e4208b8629c8cb) 36 0
theorem valid : Taxed ndH2 213 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_5_4
def ndH3 : Trial := ⟨1500,17,11,10,[]⟩
namespace Pour7_5_4Last
def home : List (List Window) := [[⟨1,77,3040,3040,971243980,4,1⟩,⟨78,213,3080,8480,2911122838,1,1⟩],[⟨2,132,5240,5240,3190049612,1,1⟩,⟨133,213,5280,8480,4075876556,1,1⟩],[⟨2,195,7760,7760,5019462652,4,1⟩,⟨196,213,7800,8480,5249391147,1,1⟩]] ++ arcRows 213 85 3 0x24e8c756b0890939aa5786dd024e49094a24109189f400403824606ea623f7091799632439024db9b86d39409366838d3ee824d7ab86e71a09156eddc44c82453d0b9384109147ad4ae3a824500b48e1e409138c283ce5023cc5b601fa208f2a2e2e223023c8c128412208f1bf0ed300823c53cc99b0308f0e0b603a5023c1ce6b750a08f007e222794233e7633f4ff08cf349c92694233b344805a908ce66ee64128233808cb391808cd9ee04dabc2334f3dfa55c08ccdc7aa16782331f5a5ba8508cc1fc541fb822af0e3c109008ab68c794f6822ac3dbf2ba208aab7887266822a98449348008aa0c0e1146022a6e1f1a2cc08a9665df001022a35278b04408a8873a5505822a0ed0f738e08a7f0bb2a800229e9e8249fb08a75ff455ccc229c66da7fbd08a6d4e7852a4229a461c01d108864f94f137822183c44635b0885cffb17f4422164949adbe088556166919422146d18f0460884e1e0e0cb02212a79482a8088473518d3942210f891eba708840a5bfb56c220f5fd75c1508836c168a06c220cfb27301e088312cd22064220ba075325b0882beb6a0e2c220a5a53facc08826fb3c5c7c220928372a260882259d4a1fc2208096f78020821e0426f1a42086fd24a2f508219f676b7602086024f0068082162c3cb4542084b1bd8ac60821126dad81c2083e520ecfd0820e0f12b34020832565fe8a0820b27115ae02082709a6c92082086677bbf02201c47ed590
def far : List (List Window) := arcBlanks 117 (arcRows 117 20 27 0x82375a638d1c208d66da09e308233e38957f0208c8cb3671908230893aadf8208bb9b55d550822d4ba1feb4208aede8db2e0822a2adbea70208a295327110822726f58fd820896bf56ab1082243fea98242088b5cc2d350822175a2fa8c208806ceba640881ec7f0711420875eee758d0821c368b99b82086be161714) 27 0
theorem valid : Taxed ndH3 213 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_5_4Last
def nsc4 : LastTax := ⟨ndH3,213,90,Pour7_5_4Last.valid,by decide +kernel⟩
def nsc3 : GardenThird := ⟨ndH2,213,90,Pour7_5_4.valid,nsc4,31577373216876144,by decide +kernel⟩
def ndH4 : Trial := ⟨2438,13,8,5,[17, 12, 6]⟩
namespace Pour7_6_4
def home : List (List Window) := [[⟨18,48,680,1880,974812351,4,1⟩,⟨49,212,1920,8440,3703960195,1,1⟩],[⟨13,93,480,3680,1907220033,4,1⟩,⟨94,212,3720,8440,5181254316,1,1⟩],[⟨7,73,240,2880,2170780262,5,1⟩,⟨74,212,2920,8440,6663416995,1,1⟩],[⟨2,94,231,3720,6346887087,4,1⟩,⟨95,212,3760,8440,8157491864,1,1⟩],[⟨3,194,297,7720,10894071307,4,1⟩,⟨195,212,7760,8440,9668397652,1,1⟩]] ++ arcRows 212 83 5 0x23ec2f1254eb08fa843c3340423e7f7eda98f08f9790395ecc23e3d558342008d872f422ab423def22caf4808f73dc0cfe8c23db010e0f8e08f64414873f8235724d452b108d54fa661e3423535da67de908d4607ff8b4c234fabaa4d4008d376aa8f4c8234c0f041acc08d2922f0d544234887d6c21708d1b315f6d7c234516437f1d08b0d9676368c22c1ba69c83408b0052af3dfc22be746721f908af3667c685822bb4456ec6508ae6d24695fc22b82a5227d908ada966ca57022b5266f30df08aceb3424d8022b238c1711308ac3290ec8c022af6159038008ab7f80b4ac422aca0424a5608aad206136802229f58573bd088a2a2280b9422262f4555d008893d4fdc6702223c0b6522e0888a46a42cf02221681645b6088810ff0e124221f25589f580887830a2d168221cf86924910886fa8581c58221ae12ad22f0886776893f842218df7691bb0885f9a838f242216f319beb6088581362e40c22151bd4775808850e00a6fd022135957b52808849ff1cabc02211ab432ba50883edf626c44220ef84844cf08838f5dcb8ac220d87534f4e0883357240af8220c28c2ecb40882e00a78874208adbe4cf8108228ef62804420899fe8253e082241fcffc6c208873da85fa0821f8dded688208756a51a760821b34e7034c2085c59ab19808215306f12b82084d57343630821185bb51ac2083efd945cc0880e01e9d1502203131719f6
def far : List (List Window) := arcBlanks 119 (arcRows 119 13 35 0x20904a9312d30823f46f8e76c208f5a9f3c520823b94daf72c208e71852ae208237fe2adb18208d8f4758960823482eb227c208cb3e47d7c08231230ea434208bdf5735460822dde7703a4208b09ea6938) 35 0
theorem valid : Taxed ndH4 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_6_4
def ndH5 : Trial := ⟨1500,18,11,9,[]⟩
namespace Pour7_6_4Last
def home : List (List Window) := [[⟨1,85,3360,3360,1021010246,4,1⟩,⟨86,212,3400,8440,2904246135,1,1⟩],[⟨2,137,5440,5440,3250383720,1,1⟩,⟨138,212,5480,8440,4066215656,1,1⟩],[⟨2,200,7960,7960,5084322439,5,1⟩,⟨201,212,8000,8440,5236868897,1,1⟩]] ++ arcRows 212 85 3 0x24e84761974d09198b13366802464165e6de009188167088cc245ffa0bb8af09177cecb9c8824db2d395bbb09164d50033e02457428531860915554390e0824536ce0afb209146280754d4244fac77052808f375116091023cc0172807508f28d00c91a023c86bfc830e08f1aa58e843c23c4ec3d723c08f0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ce5693ac98c2337c96793f208cd8f8711f082334b870eb5808ccce1a6015c2331be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c229e7eb1fc8b08a75857eb2b4229c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20220920d005e7088223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndH5 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_6_4Last
def nsc6 : LastTax := ⟨ndH5,212,90,Pour7_6_4Last.valid,by decide +kernel⟩
def nsc5 : GardenThird := ⟨ndH4,212,90,Pour7_6_4.valid,nsc6,28161263496024228,by decide +kernel⟩
def ndH6 : Trial := ⟨2400,14,8,5,[16, 11, 5]⟩
namespace Pour7_7_4
def home : List (List Window) := [[⟨17,48,640,1880,967197305,4,1⟩,⟨49,211,1920,8400,3666320861,1,1⟩],[⟨12,92,440,3640,1882066807,4,1⟩,⟨93,211,3680,8400,5128698542,1,1⟩],[⟨6,59,200,2320,2071452665,4,1⟩,⟨60,211,2360,8400,6596007606,1,1⟩],[⟨2,115,231,4560,6971770320,4,1⟩,⟨116,211,4600,8400,8075259530,1,1⟩],[⟨3,207,297,8240,11174813441,4,1⟩,⟨208,211,8280,8400,9571360773,1,1⟩]] ++ arcRows 211 83 5 0x23eb878feff108fa5b1c1704423e75666bf6108f9515e23890236339ab2c4d08d84cc0fb43c23de5dccf06108f7195b5ab4023da7239f1ab08f6210de2adc23569b6b28ab08d52df66aa5c2352d987db2b08d4401e9c014234f2cb608e508d3578fcbb48234b951a533708d27452f3b94234812d7e10908d19670ab8342344a6103e5e08b0bdf11f49422c14ee336d908afeadc05f1022be0d6eaa5f08af1d389566022bae1ce5aee08ae550d751b822b7cc1bb28408ad9260ae6a022b4cc6d7fd008acd5379a70c22b1e2d7a82308ac1d96cd12822af0f6acce808ab6b81fc94822ac5233e29b08aabefbe55442229ab3bb6e7088a180628f4c2225eb528bc708892cc2a19a822238038fc22088894b7467cc22212af5a346088802203a9f4221eeb7cc8f7088774f9a59dc221cc1bb1fee0886ed3da7630221aad94a82208866ae40b6f82218aee3657b0885ede1f09f82216c575e61608857629643d02214f10d9382088503a8ef5042213315ccb410884964b156a022118604bc540883e5b2716ac220ed8768615088387b7d7408220d69f2775d08832e6719514220c0dc801250822d997959c8208ac3468844082289196e0482089899eece508223cb4bed6820885fe06ed40821f428dd104208744f5c6d30821af2ba7bbc2085b782358608214fc376fc82084c96f98120821159d4c0c02083e5e98dd30880dde5295ac22030b3b4558
def far : List (List Window) := arcBlanks 118 (arcRows 118 13 35 0x20901e6e1da90823e9b395984208f30dfc7530823af28c8e98208e4a18e7ee0823765055eec208d6a1c7af708233f2a86cc4208c90e9c0b8082309b6abe60208bbe7be4740822d5f3044e4208af2c999ab) 35 0
theorem valid : Taxed ndH6 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_7_4
def ndH7 : Trial := ⟨1500,19,11,9,[]⟩
namespace Pour7_7_4Last
def home : List (List Window) := [[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,211,3720,8400,2897353194,1,1⟩],[⟨2,142,5640,5640,3309634627,1,1⟩,⟨143,211,5680,8400,4056532288,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,211,8160,8400,5224318200,1,1⟩]] ++ arcRows 211 85 3 0x2467c76bac1b09196bceb6ce024639c2790f20918638de7a10245f8570c90408f76076324cc245abeeb7c10091632671c1582456d9832ee309153ba94d1e424530907f07008f44a2c311a423cf4da503ed08f35dfa7d04823cba784cb0f08f2771eabf2423c816d0b95308f195a2fb9b023c49bb144e308d0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008cd802dd37f823347d02226208ccbfba19da022b1866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018229e5ee12a5c08a750bb5c970229c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30220919678b7b088222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndH7 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour7_7_4Last
def nsc8 : LastTax := ⟨ndH7,211,90,Pour7_7_4Last.valid,by decide +kernel⟩
def nsc7 : GardenThird := ⟨ndH6,211,90,Pour7_7_4.valid,nsc8,24745153775172312,by decide +kernel⟩
def our7Next : ℕ → ℕ → GardenThird
  | 11, 3 => nsb5
  | 12, 3 => nsb7
  | 13, 3 => nsb9
  | 14, 3 => nsc1
  | 5, 4 => nsc3
  | 6, 4 => nsc5
  | 7, 4 => nsc7
  | _, _ => tinyGardenThird
theorem nmb0 : GardenFour 7 4 := by
  refine ⟨our7,218,94,17080714891764648,our7Next,
    ⟨by decide,by decide,Biv.nw49⟩,Pour7.valid,?_⟩
  decide +kernel
end Aster71.Tests
namespace Aster71.Biv
def nw5c : List TwinStep := [⟨1104659,21383,8961,16488,87,178,2,1,31876270,10024240877832837⟩,⟨1119773,22095,9396,16946,90,178,2,1,37538542,11750091678481012⟩,⟨1137981,22362,9592,17137,88,179,2,1,40270966,12715144447858864⟩,⟨1156891,22362,9592,17145,88,179,2,1,40294069,12724165493486504⟩,⟨1179426,22362,9592,17155,88,179,2,1,40322174,12735303160750904⟩,⟨1205673,21383,9545,16408,83,180,2,1,37389763,11844141998079660⟩,⟨1237042,21383,9545,16420,83,180,2,1,37420736,11856752930819422⟩,⟨1275005,21304,9704,16374,83,180,2,1,38939706,12290127141950352⟩,⟨1317099,21304,9704,16391,83,181,2,1,38697038,12368456791652782⟩,⟨1366213,21304,9704,16411,83,181,2,1,38754253,12391067424983502⟩,⟨1420877,21304,9704,16434,83,182,2,1,38528859,12475984415975106⟩,⟨1480160,21304,9704,16459,83,182,2,1,38597248,12503888608067694⟩,⟨1580791,20348,9804,15422,41,175,1,1,79896771,21380853662196622⟩,⟨1725934,20348,9804,15427,39,175,1,1,80058804,21431250840494452⟩,⟨1926414,20348,9804,15439,37,177,1,1,78902157,21704937302795866⟩,⟨2139432,20348,9804,15480,37,175,1,1,77900830,21031990678253819⟩]
theorem nw5b : Contact.TwinPlan 8 4 9440000000000000 222 94 :=
  twinTest.sound (xs:=nw5c) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our8 : Trial := ⟨2443,8,4,6,[34, 32, 29, 26, 22, 18, 12, 5]⟩
namespace Pour8
def home : List (List Window) := [
  [⟨35,44,1360,1720,1668601707,1,1⟩,⟨45,222,1760,8840,3793813040,1,1⟩],
  [⟨33,114,1280,4520,3778843819,1,1⟩,⟨115,222,4560,8840,5307141113,1,1⟩],
  [⟨30,61,1160,2400,3544380065,1,1⟩,⟨62,222,2440,8840,6825877729,1,1⟩],
  [⟨27,53,1040,2080,4038037066,1,1⟩,⟨54,222,2120,8840,8357409667,1,1⟩],
  [⟨23,25,880,960,3277180255,1,1⟩,⟨26,199,1000,7920,9328802473,1,1⟩,⟨200,222,7960,8840,9906943140,1,1⟩],
  [⟨19,59,720,2320,5826881822,1,1⟩,⟨60,222,2360,8840,11478878483,1,1⟩],
  [⟨13,39,480,1520,5992798215,1,1⟩,⟨40,222,1560,8840,13077207578,1,1⟩],
  [⟨6,23,495,880,5466722961,1,1⟩,⟨24,222,920,8840,14705654491,1,1⟩],
  [⟨4,75,561,2960,10933879600,1,1⟩,⟨76,222,3000,8840,16367731413,1,1⟩],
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
  [⟨29,222,8840,8840,372508699578,1,1⟩],
  [⟨29,222,8840,8840,380319628888,1,1⟩],
  [⟨29,222,8840,8840,388209151662,1,1⟩],
  [⟨30,222,8840,8840,396176979073,1,1⟩],
  [⟨30,222,8840,8840,404222818777,1,1⟩],
  [⟨30,222,8840,8840,412346375008,1,1⟩],
  [⟨31,222,8840,8840,420547348666,1,1⟩],
  [⟨31,222,8840,8840,428825437397,1,1⟩],
  [⟨31,222,8840,8840,437180335671,10,1⟩],
  [⟨32,222,8840,8840,445611734854,10,1⟩]]
def far : List (List Window) := arcBlanks 121 (arcRows 121 10 35 0x883c58a28700220ea09957a708838b330f224220dbac138cc0883529dfd560220cdbefd89808831bca00d6c220c041f4d9a0882e6b510c10220b33451f79) 35 0
theorem valid : Trimmed our8 222 94 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour8
def ndH8 : Trial := ⟨2435,19,7,6,[15, 11, 6]⟩
namespace Pour8_11_3
def home : List (List Window) := [[⟨16,59,600,2320,1081647990,4,1⟩,⟨60,211,2360,8400,3692146963,1,1⟩],[⟨12,114,440,4520,2111721758,4,1⟩,⟨115,211,4560,8400,5164721856,1,1⟩],[⟨7,75,240,2960,2198813430,4,1⟩,⟨76,211,3000,8400,6642123403,1,1⟩],[⟨2,81,231,3200,3298437452,4,1⟩,⟨82,211,3240,8400,8131361302,1,1⟩]] ++ arcRows 211 85 4 0x236dcc88fe5a08daeb0e6eb00236990fa94a208d9deb44317c236569c2924308d8d775218702361570c36ce08d7a00062190235c8781e38508d6a50b776982358a60a77ae08d5af4727d142354d9692e2d08d4bebd3a63c235121c4814108d3d37723bd8234d7f41956408d2ed7dffd5c22c9f2041eb708b20cda8add422c67a2e426708b131951903822c317e0734708b05bb58cf6022bfcb3948f408af8b434ce3822bc9455509b08aec04535ca022b9734ed65108adfac18cc3c22b6683da5d908ad3abdee05422b37336c16208ac803f3927022b0944c0cb208abcb497a4f0222dcb8beac6088b1bdfcfb7c222b1900cbce088a72044affc22287cb0a90808898185b489c2224cd92d0a50888e6a0df78822226ce7f17a0888512fb620c222022066e200887c12f1cdf8221decde27400887369a0f108221bcd56cfb00886b169579c02219c34eb9bd088631933ec282217ce9977080885b70b2bf682215eefe4667088541c13ab1c221424364bcb0884d1a1c166422126dea8f6608846694ca13c220fa8c1d6920883ba8153cdc220e3000fc8808835ea8bb28c208cc9d79252082307626b240208b75a22dc60822b48208b98208a32a09abf082265d3a37182088fff2c6bc08221b1af32082087dc95cd880821d412a349c2086c761532f0821702a296382085479a49ce082134577df6420845dc1a2ac0820fb241a70c22037d9280960880c4233f4342202a2660060
def far : List (List Window) := arcBlanks 116 (arcRows 116 13 36 0x209070b978e20823fe4ee1670208f8361a1bf0823c3cb2e2d0208e9c9d81f108238aed1fac8208dbc71f794082353b57e85c208ce2e055f208231e2426954208c0fe612fe0822ea37f14c4208b437c6c92) 36 0
theorem valid : Taxed ndH8 211 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_11_3
def ndH9 : Trial := ⟨1500,24,10,8,[]⟩
namespace Pour8_11_3Last
def home : List (List Window) := [[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,211,3160,8400,2897353194,1,1⟩],[⟨2,130,5160,5160,3165598836,1,1⟩,⟨131,211,5200,8400,4056532288,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,211,7600,8400,5224318200,1,1⟩]] ++ arcRows 211 86 3 0x91a792d099a023e7c76bac1b08f96bceb6ce023e39c2790f208f8638de7a1023df8570c90408f76076324cc245abeeb7c1008f632671c15823d6d9832ee308f53ba94d1e423d30907f07008f44a2c311a423cf4da503ed08f35dfa7d04823cba784cb0f08d2771eabf24234816d0b95308d195a2fb9b023449bb144e308d0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd822b78a03e77008ad802dd37f822b47d02226208acbfba19da022b1866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018221e5ee12a5c088750bb5c970221c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30208919678b7b082222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndH9 211 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_11_3Last
def nsd0 : LastTax := ⟨ndH9,211,91,Pour8_11_3Last.valid,by decide +kernel⟩
def nsc9 : GardenThird := ⟨ndH8,211,91,Pour8_11_3.valid,nsd0,24745153775172312,by decide +kernel⟩
def ndI0 : Trial := ⟨2425,20,7,6,[14, 10, 5]⟩
namespace Pour8_12_3
def home : List (List Window) := [[⟨15,58,560,2280,1070327819,4,1⟩,⟨59,210,2320,8360,3676544072,1,1⟩],[⟨11,111,400,4400,2079679040,4,1⟩,⟨112,210,4440,8360,5142903423,1,1⟩],[⟨6,63,200,2480,2152280931,4,1⟩,⟨64,210,2520,8360,6614062858,1,1⟩],[⟨2,111,231,4400,3862356154,4,1⟩,⟨112,210,4440,8360,8096998388,1,1⟩]] ++ arcRows 210 85 4 0x236d3f699d4308dac882f8934236909b58ad308d9bd9b06cfc2364e83507dc08d8b7c56d1c82360db1373db08d78233b1f10235c12fdbb5708d68893ef1b4235836c9cfa108d5941c3993423546f49dddd08d4a4d65fc982350bca47da808d3bacbddaf4234d1efef0c808b2d605d68fc22c9967d08ba08b1f68d0df7022c62341083608b11c69df81c22c2c56b7ff408b047a43566422bf7d1b260508af78437d86422bc4a6ca6c608aeae4e9cca022b92d7a6e8108ade9cbe080822b6265c6a7608ad2ac0ed6e022b33527bff608ac7132ac30822b059ee77e7088bbd2532814222d94bf1ce0088b0e9ba8dd0222ae5a449ad088a65982bf7422284ca425c60889763e75bec2224a2008c2f0888dc1d0767022224453a9e90888476779680221ffc5113c40887b81abf77c221dc9e8eb7108872e31e631c221bad032d1b0886a9a5cc0282219a57e7e4408862a6ccf5f02217b32ecf7e0885b07a711e82215d5dbcc6608853bbee9e1c22140d3f160a0884cc26b1af02212590244e008846199f9484220f9707aa370883b64b9ad78220e2006e80e08835adfd2378208cbb841d210823040010a50208b68dcccbf0822b1803b0e4208a2751d6220822632cab0402088f60464d9082218c96da342087d3f302030821d2119014c2086bff6f27608216e97b3f84208541d7a20308213307aced0208459023da70820fa136a38c220379c976520880c34ec354022029f691239
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x209050fdfea20823f6a3c6c18208f65bed2b70823bca38663c208e80fdafb30823844387d4c208da2bfba4f08234d84a5eec208ccb06914208231866d01b8208bf9cffbc50822e4e8f4f3c208b2f158ff7) 36 0
theorem valid : Taxed ndI0 210 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_12_3
def ndI1 : Trial := ⟨1500,25,10,8,[]⟩
namespace Pour8_12_3Last
def home : List (List Window) := [[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,210,3520,8360,2890443897,1,1⟩],[⟨2,135,5360,5360,3226383440,1,1⟩,⟨136,210,5400,8360,4046826291,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,210,7760,8360,5211738851,1,1⟩]] ++ arcRows 210 86 3 0x8fa587424f6c23e74774ebe708f94c8a0760423e321f0090908f845b4a0b6023df10d5531008f743ff8d5a823da509d331608f6177e1e22c23d67080de1808f5220ef8cac23d2a52ef9b608f431d7e178823ceeed2ddaf08d346e39225c234b4d96ff2208d2613c8a9c82347c1a4e3ca08d180ed0cff823444b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ae35de3a3c822b74aa0337908ad70d4924f822b441934a4708acb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10221e3f0fd1cb0887491ea99f4221c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94208911fdb79b0822207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndI1 210 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_12_3Last
def nsd2 : LastTax := ⟨ndI1,210,91,Pour8_12_3Last.valid,by decide +kernel⟩
def nsd1 : GardenThird := ⟨ndI0,210,91,Pour8_12_3.valid,nsd2,21329044054320396,by decide +kernel⟩
def ndI2 : Trial := ⟨2416,21,7,6,[12, 9, 4]⟩
namespace Pour8_13_3
def home : List (List Window) := [[⟨13,13,480,480,492948397,1,1⟩,⟨14,57,520,2240,1058738038,4,1⟩,⟨58,209,2280,8320,3660183922,1,1⟩],[⟨10,108,360,4280,2046930363,4,1⟩,⟨109,209,4320,8320,5120028735,1,1⟩],[⟨5,49,165,1920,2082834081,4,1⟩,⟨50,209,1960,8320,6584650123,1,1⟩],[⟨2,138,231,5480,7669436285,4,1⟩,⟨139,209,5520,8320,8060990460,1,1⟩]] ++ arcRows 209 85 4 0x236cb355265208daa63a0b83c23688379db7308d99cc3edb80236467af388e08d89857720b023606020bc7108d764264cd58235b9d77c9c208d66bdc3794c2357c689798708d578b1a42542354042d04c708d48ab068b4023505689220b08b3a1e208ed022ccbdc3320c08b2be4fafdc822c939ff256608b1e00228df422c5cb5f5e4108b10701d77d422c272048d4a08b03356adfe022bf2e0d893908af65082289c22bbff97200308ae9c1d2293422b8e6bbe0c108add89c044a022b5e393dd0208ad1a8a75bfc22b2f634604708ac61ed6963c22301eaf9bf0088baec8ff61c222d5d1445ce088b01206b6b4222ab16d273d088a58f5d650422281bc09a3a08896ac4e4648222475a6c4310888d167c372c22221afb94b708883d6ec5678221fd5dbdc160887aed6eeaf0221da63802b10887259b5e9dc221b8bf854250886a1b508b94221986fbcfb50886231a635a422179716cbcf0885a9bf0a83c2215bc1168230885359355dac2213f5a5ca690884c683e0e302212437e231808845c79050f4220f84c67ecf0883b1f4e8354220e0f8c225d082356f791d68208cacb6bc84082300801fca0208b5ba4c4a80822ae62b8794208a1b9832d80822606c00a902088ebb3747d082216605b7102087caf681a90821cffb37b002086b83c3eba08216cf411ad820853bd4cbb4082131a8f91182084540c0d870820f8f63e1cc208375d3718c0880c2704be3422029f6466fc
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x20904c4f9e250823f57be1d5c208f612e4d0f0823bb8339610208e7c8c13410823832b18b88208d9e6e28bf08234c745f9a0208cc6d6400d0823175f026ec208bf5c234820822e3e9f4dcc208b2b2bb07d) 36 0
theorem valid : Taxed ndI2 209 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_13_3
def ndI3 : Trial := ⟨1500,26,10,7,[]⟩
namespace Pour8_13_3Last
def home : List (List Window) := [[⟨1,96,3800,3800,1941551123,1,1⟩,⟨97,209,3840,8320,2883518127,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,209,7120,8320,4037097501,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,209,7960,8320,5199130641,1,1⟩]] ++ arcRows 209 86 3 0x8fa37bb046f823e6c77d539708f92d45276c423e2a7b7d3a808f827db333ec23de9c3954e208d72788ca85823d9e24e7f4908f5fc950912823d6077e3e0708f5087493a9423d24155cab908f41983863ec234e900091ea08d32fcc9fda8234af3a91c5c08d24b5a650a423476c79024708d16c371c6a82343fa98dc3808d0926cca88423409e30313108cfbe052d044233d5765617508ceef09b4cec22ba265d8d7108ae25837f52422b70b3c77f308ad617b4e57422b4062462d308aca2f97e60c22b11735e4de08abea05fb33c22ae3e8fb7c708ab36a83229022ab7c4e7c5a08aa88e701d9c22a8d08c730e08a9e0c8a692822a63b61267808a93e52a2eb022a2bbffeb4308a8631bd724022a0627327740887cf8339fd0221e1f3df12f08874181d1d1c221bf26998b80886b9194dbe82219dbfa0e6b08863649e75a02217dbecea870885b9121e7282215f23840d00885416e6673022141ec935400884cf58c2930221261824583088462c84d8682210ba39395d0883fbb0a90f4220f28b4aaed08835fc975b68220ccd1b5ab50883080c78c70220b785c92760882b563392dc220a37b288c2088267aecdcfc20890a9286f508221ec86fbb02087f04fa6a50821da80153942086e814fda708219a9aefff02085f0df74bd08215ed1dfc902084a47cb8ad08210f7610c602083da8de2d60820de99d62a020831d2a18410820b0a5ca51820826a6aff40082085174bbec2201c01fbff0
def far : List (List Window) := arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid : Taxed ndI3 209 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_13_3Last
def nsd4 : LastTax := ⟨ndI3,209,91,Pour8_13_3Last.valid,by decide +kernel⟩
def nsd3 : GardenThird := ⟨ndI2,209,91,Pour8_13_3.valid,nsd4,17912934333468480,by decide +kernel⟩
def ndI4 : Trial := ⟨2407,22,7,6,[11, 8, 3]⟩
namespace Pour8_14_3
def home : List (List Window) := [[⟨12,13,440,480,492030215,1,1⟩,⟨14,89,520,3520,1324083207,4,1⟩,⟨90,208,3560,8280,3644579312,1,1⟩],[⟨9,104,320,4120,2004613553,4,1⟩,⟨105,208,4160,8280,5098207941,1,1⟩],[⟨4,48,165,1880,2057420758,4,1⟩,⟨49,208,1920,8280,6556586601,1,1⟩],[⟨2,162,231,6440,8301961907,4,1⟩,⟨163,208,6480,8280,8026623983,1,1⟩]] ++ arcRows 208 85 4 0x236c273eaed008da83f0a63582367fd3c694908d97bec6b2282363e727decb08d878e91aeb0235fe52cadca08d74658f6edc235b28f1382e08d64f641fc4823575746bca808d55d863a79c23539a0bebd908d470c924bac22cff1679a3408b3893669a9c22cc5d7f464108b2a6d73bc6c22c8de76fe7408b1c9b46de8c22c5747142f908b0f1d66b21c22c21f8ee2d608b01f452d5f822bedfeed3a408af52083297822bbb5ae02f508ae8a267041422b8a0e7207908adc7a644d8c22b5a1b25fa308ad0a8d6719022b2b8252f6d088c52e0d28c8222fe451e6b3088ba0a4b1088222d26476339088af3dc4095c222a7e109946088a4c89b52dc2227ebb4116108895f7da47a422244a147d320888c6e3eb1b42221f2674d08088833a688c9c221fb02682490887a5c2915bc221d8342c6a208871d333576c221b6ba4af46088699f17c3382219692b8eee08861bf3f22f822177bac1b320885a32e4ce182215a2eee0ca08852f910124c2213deae82c40884c108cc1f022122e95c2130884577e2e130220f730c3c0f0883adbf29264220dff91f3980823532ea1df8208c9e6329920822fd1dbd7a0208b4edf43070822ab60e25ec208a10494b8f08225dc4ff6342088e1c4eec20822140eccf042087c25392250821cdfa1b9002086b0d1baee08216b61949442085361206240821305920e4420844f4c8d670820f7e5878b82083720a4fd20880c19bcaa0c22029c87389f
def far : List (List Window) := arcBlanks 114 (arcRows 114 13 36 0x20902c9479660823edd0dc514208f438bd0c50823b45ba5a90208e60ec8e2e08237c819341c208d84bc30d90823464397368208caefcb73e082311a1b99f0208bdfac4e7b0822de9b03678208b16c4f9a9) 36 0
theorem valid : Taxed ndI4 208 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_14_3
def ndI5 : Trial := ⟨1500,27,10,6,[]⟩
namespace Pour8_14_3Last
def home : List (List Window) := [[⟨1,104,4120,4120,2021545953,1,1⟩,⟨105,208,4160,8280,2876575766,1,1⟩],[⟨2,184,7320,7320,3785949092,4,1⟩,⟨185,208,7360,8280,4027345754,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,208,8160,8280,5186493360,1,1⟩]] ++ arcRows 208 86 3 0x8fa1701a723023e64784dffe08f90e00163c823e22d7eee4808f80a019eac0235e279ccc7f08d70b11e95f023d973ff5f1e08f5e1abdc8f023d59e7b4d8d08f4eeda1d7c42351dd7c62ab08d4012f1f428234e312e201308d318b5a6074234a99bb226a08d235783b2c02347174d149f08d1578129d4c2343aa0ca0c608d07eda7aca0234052215e3308cfab8def9ac233d0fb1bc4808aedda4fcd7022b9e2e2e95308ae1528c33a422b6cbd8b4c408ad5222078d022b3cab56bd108ac94992901022b0df99af6208abdc9615b8c22ae0aa441f808ab2a203d19422ab4bf1cbef08aa7d3e7f75822a8a39c940b08a9d5f71a88822a611bc29ff08a9344f920bc22a29660ce9b08a85a13f69bc22203fcaf6680887c734efb14221dff6b86d6088739e4d4ba0221bd54bd19f0886b225552742219c16fc87308862ff6aaf002217c3d5056d0885b357567d02215dc719f9208853c43cc54c22140b32c0d60884cab611ac022124ffaf15808845ea5449b82210aaa00a490883f8050c6b0220f1ae8c18508835cb579a80220cc195701f0883055b8b270220b6e5346c80882b30d912c0220a2f06e175082265acb91f020890325f62d08221d125ca142087ea0439d20821d90e9ffec2086e2cd9b0e08219966f46c42085ec802a8008215dd48f4e42084a1299c4608210eb7756882083d7e66c740820de035ca1420831b18b6370820b03268f80208268dd1deb082084c2cc9142201bf066be9
def far : List (List Window) := arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid : Taxed ndI5 208 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_14_3Last
def nsd6 : LastTax := ⟨ndI5,208,91,Pour8_14_3Last.valid,by decide +kernel⟩
def nsd5 : GardenThird := ⟨ndI4,208,91,Pour8_14_3.valid,nsd6,14496824612616564,by decide +kernel⟩
def ndI6 : Trial := ⟨2438,13,8,6,[17, 12, 6]⟩
namespace Pour8_5_4
def home : List (List Window) := [[⟨18,46,680,1800,953922172,4,1⟩,⟨47,217,1840,8640,3747585808,1,1⟩],[⟨13,88,480,3480,1854784189,4,1⟩,⟨89,217,3520,8640,5242381589,1,1⟩],[⟨7,69,240,2720,2109886121,5,1⟩,⟨70,217,2760,8640,6742319743,1,1⟩],[⟨2,93,231,3680,3540260877,4,1⟩,⟨94,217,3720,8640,8254615126,1,1⟩]] ++ arcRows 217 84 4 0x8fbab65bca1023ec8117aa8f08fa9678aee5423e837fd851608f986db559fc23e404376ec008f8463a4aea823df1081eb0208f7435e8f5ec23db0fd7159608f645e754be8235724d1c1cb08d54dde467e023534f97fe8008d45b4cbf27c234f904e8af508d36e3bc2268234be718bc1b08d286b3f49b4234854185dc508d1a4bd951642344d76d8f1108b0c8607205022c17136994208aff1a3dea2c22be218fc02508af208ea628c22bae8930ae708ae5526fcf8822b7c658043708ad8f726f68422b4baf3702c08accf75cdce422b1c676f64508ac1535155a822aee8f0bda408ab60b35531022ac226af91c08aab1f28f320222972eb60a508a9bb590dc142225abf74e1a08891c0c293b422233a0f48dd0888826476f002220deb68c3d0887ee5ec3660221e99dc8edb08875ff5ec534221c6b687e400886d7229705c221a53380284088653dadb7cc2218511dd2120885d611e2df4221664e0106e08855db7781f422148e36736d0884eab789bcc2212ccc82b8908847cf99c12c220ff8a0ba250883cd4ab63c4220e7699c62e08836f36c7ed4220d07dad976088315e0c8de8220babbc4f7e0822c11b2d974208a61789da4082270b0876302089282907d208222462b3f102087fec273f00821dbea1a7702086e4128c1508217637ec16420855d8962220821394879b3820846f754cdf0820ff132a9a822038b6e04800880c7270769c2202ac8cc15f
def far : List (List Window) := arcBlanks 119 (arcRows 119 13 35 0x20904a9312d30823f46f8e76c208f5a9f3c520823b94daf72c208e71852ae208237fe2adb18208d8f4758960823482eb227c208cb3e47d7c08231230ea434208bdf5735460822dde7703a4208b09ea6938) 35 0
theorem valid : Taxed ndI6 217 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_5_4
def ndI7 : Trial := ⟨1500,18,11,9,[]⟩
namespace Pour8_5_4Last
def home : List (List Window) := [[⟨1,85,3360,3360,1021010246,4,1⟩,⟨86,217,3400,8640,2938469533,1,1⟩],[⟨2,137,5440,5440,3250383720,1,1⟩,⟨138,217,5480,8640,4114298638,1,1⟩],[⟨2,200,7960,7960,5084322439,5,1⟩,⟨201,217,8000,8640,5299199702,1,1⟩]] ++ arcRows 217 85 3 0x24eac7231ce0093a2766fe738246679670d66091916a285bd82462410aca0f09180b3bb395824dd54b8c17f0936d3db3c36824594f8ad0100915d545f31f42455601946810914dc25244a02451868ef1d508f3e88367f8423cdc315c42e08f2fa6b1e2e423ca15d6c81c08f211e66b41423c67efa11a208f12eff33c0c23c2fea6ac6a08d051bf17a2c233f950286c008cf7a2f6c890233c4232589d08cea85936f4823390659860508cddc452234c2335e199fbd708cd15fb76cc02332d41405dd08cc55840efdc22afdde61cc408ab9ae64924022acff2caa5e08aae628f755822aa3801c20208aa37524bccc22a7887ccaae08a98e67c15e022a3e8ebca2c08a8ab5741c1022a177a4dbc308a811f138d60229f1dbe701808a77e64a1670229cdb41d1f108a6f0b32987c221ab032ede9088668dd09ad022189c8f55800885e6e0bef782216a04d0bc508856abab68a42214bb59103e0884f464e6cec2212ed959a8e088483d653118221136d7f7aa088419027570c220f96e5f7ca0883785f2fc20220d2920ac3608831d890f2c4220bc87a544b0882c80508880220a7ce0f772088277b386e8c220945c69d5b08822c6cc844022082279ad520821e5ff5d4f42087121ea1c80821a42e86acc208613a9501d082166b0817542084beec38ce08211560e4ce02083efa313c50820e3447d38020832d92d5230820b438e5628208276bd2fb4082087b4daa242201c8d42add
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndI7 217 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_5_4Last
def nsd8 : LastTax := ⟨ndI7,217,90,Pour8_5_4Last.valid,by decide +kernel⟩
def nsd7 : GardenThird := ⟨ndI6,217,90,Pour8_5_4.valid,nsd8,28161263496024228,by decide +kernel⟩
def ndI8 : Trial := ⟨2400,14,8,6,[16, 11, 5]⟩
namespace Pour8_6_4
def home : List (List Window) := [[⟨17,46,640,1800,946470216,4,1⟩,⟨47,216,1840,8600,3709707783,1,1⟩],[⟨12,87,440,3440,1829747991,4,1⟩,⟨88,216,3480,8600,5189494097,1,1⟩],[⟨6,56,200,2200,2017572029,4,1⟩,⟨57,216,2240,8600,6674487947,1,1⟩],[⟨2,114,231,4520,6941106515,4,1⟩,⟨115,216,4560,8600,8171872507,1,1⟩],[⟨3,206,297,8200,11147190348,4,1⟩,⟨207,216,8240,8600,9686698864,1,1⟩]] ++ arcRows 216 83 5 0x23ee061de83308faf727e110423e9b86311ac08f9e65b7db8823e57fc58a5d08d8dadbc48cc23e0848cf17a08f79fbbab49023dc7ea7cd3608f6a0ef52f4823d88e34106808d5a7843bc582354b358a7fa08d4b383f99c82350ee3b405c08d3c4f7cd4c8234d3f002d2b08d2dbe89e0e42349a5ca4d0308d1f85ef1ef8234622bae8f908d11a62e513422c2b5f18ef608b041fc1f93822bf5f8be62c08af6f31c9c8c22bc1fa57c9e08aea20a7eb6022b8f6578ca808adda8c3c4a022b5e3b8b92508ad18bc5119422b2e7dcbeae08ac5c9f4726422b002d4181f08aba638cb3a422ad34ab944c08aaf58b9040022aa7d6bda76088a4a992df742226a95d787f08895a6b7502422242f9e272d0888becb663002221cc5ae542088828c915d24221f7f87bf58088798609ac44221d49111bc108870d8bff0cc221b28da95c308868842f129c22191ebdab600886087a6953022172a88384f08858e244162c22154bfab91d0885192ebe378221382c652290884a98409a642211ce8a97d20883f5ddfe800220f153f03d5088395f9efed0220d9f60016808833ae4fcedc220c3c6dfe1e0882e475aa8b0208aebb488970822927b059d42089ac5fa2d5082244bbcd4a020887d7874e00821faf5a4a8c20875de2338e0821b4dc57b482085cab42e430821541a56d442084d90d1eaa0821191ae98382083f24e225e0880e09eabcf4220314b4222c
def far : List (List Window) := arcBlanks 118 (arcRows 118 13 35 0x20901e6e1da90823e9b395984208f30dfc7530823af28c8e98208e4a18e7ee0823765055eec208d6a1c7af708233f2a86cc4208c90e9c0b8082309b6abe60208bbe7be4740822d5f3044e4208af2c999ab) 35 0
theorem valid : Taxed ndI8 216 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_6_4
def ndI9 : Trial := ⟨1500,19,11,9,[]⟩
namespace Pour8_6_4Last
def home : List (List Window) := [[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,216,3720,8600,2931656652,1,1⟩],[⟨2,142,5640,5640,3309634627,1,1⟩,⟨143,216,5680,8600,4104726034,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,216,8160,8600,5286789233,1,1⟩]] ++ arcRows 216 85 3 0x246a47312e20091a0823640002465ff3363c50918f8ca1ae882461cc725dff0917eec5b950c245ce66cdaa10916b8f2c24f02458e68a44260915bbabfecf02454fc4191460914c3d116eb823d127bda22008f3d16ca78b823cd69287ae108f2e4891513423c9c0ab370f08f1fd3087f2023c62e6dfa8808f11b6ce88b02342b297dfb408d03f47da5f4233f4d4ee27908cf68cab6520233bfeb7c74308ce97fe83dbc2338c6f5fd5a08cdccebf0f682335a62b7bae08cd079b4881c23329c7896e208ac481466d0422afa9fbcf4008ab8e5eabfb822acced194fa08aada80eb8a822aa0b14008d08aa2c8158db022a75eda7cee08a984656f9a022a3c34f87d308a8a2502b1a422a15500226008a809a3e12dc229efdf025cc08a776c8c24d4229cbe28dcfa0886e9c07c870221a95ae345a0886628b4847c2218847dbd840885e127a2d3022168a8d7cc108856591f9d742214a7ca75150884efc4450d82212dc16e5a108847fb58a5582211274829230884155948544220f892427310883754d6e1bc220d1da3fb0108831ada82d54220bbe7ad4b60882c5b1e3dec220a743f9830088275b410fc022093e64b1ed08822ab9669cc20881c391baa0821e490a127420870ce21f1a0821a2fd3e51420860f54afd2082165b5ce8102084bba23860082114a47e8482083ed0417f50820e2b00744420832b8902920820b3c74399820827535a9ad08208761c56002201c7bfbbaa
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndI9 216 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_6_4Last
def nse0 : LastTax := ⟨ndI9,216,90,Pour8_6_4Last.valid,by decide +kernel⟩
def nsd9 : GardenThird := ⟨ndI8,216,90,Pour8_6_4.valid,nse0,24745153775172312,by decide +kernel⟩
def ndJ0 : Trial := ⟨2362,15,8,6,[15, 10, 4]⟩
namespace Pour8_7_4
def home : List (List Window) := [[⟨16,46,600,1800,938959122,4,1⟩,⟨47,215,1840,8560,3671714292,1,1⟩],[⟨11,85,400,3360,1794083619,4,1⟩,⟨86,215,3400,8560,5136445866,1,1⟩],[⟨5,42,165,1640,1905555174,4,1⟩,⟨43,215,1680,8560,6606451196,1,1⟩],[⟨2,134,231,5320,7472148539,4,1⟩,⟨135,215,5360,8560,8088881992,1,1⟩]] ++ arcRows 215 84 4 0x8fb57a4ba5e023eb381598f508fa45b47409c23e6faccfc7008f939031ed602362d2959a2608f7fc0808d0423dded4afe8b08f6fbf14369023d9f793525008d6012eaef3c23561740263e08d50bca167ac23524c780a9e08d41bccf5b58234e976046ed08d33140730f0234af81cc02108d24c2d58bd823476ecfdaf608d16c9c0cc3022c3fb9a598708b0929487af022c09e9b338108afbe1e49e7022bd57ef680008aeef404f3d422ba27b1c81508ae26010088c22b70dfab8b708ad626622ee022b40adfeaac08aca474c471822b11e7406c708abec312564c22ae48c64c8a08ab399e9e24c22ab89e220da088a8cbf808e82228e1ce8a43088999521308022252755dbe60888fbbf469402222bc3d47c3088863c54ee1c222067835c410887d16165f54221e29195aa90887448ee18ec221c00e867000886bd46ea6142219eed04ec008863b8027e242217f2a61f350885bf2e5f50822160c32860f0885484204a7022143b2ff73f0884d6a7bc59422127f48943f08846a47cd1e0220fb64191060883bd516290c220e39281deb08836075d5948220ccf3f95a608830852dedf0220b77e3c9d40822b4bbd2788208a3252b0eb0822657c215c42088fda9053408221a568315c2087d8defe1a0821d3042be8c2086c2c5551b08216f1fd45042085434070630821333bfd2b42084595a2b010820fa1217b2022037980c1c50880c3318ef402202a1d8003d
def far : List (List Window) := arcBlanks 118 (arcRows 118 13 35 0x20900cb24f660823e552c3d18208f1f960f7f0823aae503318208e39458d670823722ab7b40208d59c412eb08233b243f58c208c811130b7082305d0fecd8208baf2863c80822d22f49a74208ae400b1b3) 35 0
theorem valid : Taxed ndJ0 215 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_7_4
def ndJ1 : Trial := ⟨1500,20,11,8,[]⟩
namespace Pour8_7_4Last
def home : List (List Window) := [[⟨1,100,3960,3960,1108335902,4,1⟩,⟨101,215,4000,8560,2924827983,1,1⟩],[⟨2,146,5800,5800,3356294034,1,1⟩,⟨147,215,5840,8560,4095131589,1,1⟩],[⟨2,209,8320,8320,5199130641,5,1⟩,⟨210,215,8360,8560,5274351115,1,1⟩]] ++ arcRows 215 85 3 0x2469c73e790b0919e8df9d024246584ff1ae10918daf18cad823e157d974ce08f7d24fa3974245c7820919c09169e0a3328c24587d896f5e0915a211fb0b423d49869a84e08f4ab7cfee2c23d0c8ec2fe308f3ba55e049823cd0f3b1c8d08f2cea70811823c96b7f9afb08f1e87aa2d142345dde1df1a08d107da9ccb423426689123e08d02cd09d174233f059b3e1708cf5765ffe58233bbb3d33ac08ce87a3cfb04233887926db408cdbd92bd26023356abced5708acf93b158d822b264dd103408ac3aa4b751022af76115e5a08ab81d70452c22ac9e764e7a08aaced8d193022a9de25fe5d08aa21b0539b422a73537dd0d08a97a6306f9c22a39db2ee1e08a89948fc4c022a1325afec108a801566c798229ede215d0908a76f2cc0f18229ca10f54230886e2cda7c7c221a7b28d07e08865c39596d822186c6b64000885db6e53560221674cd14670885606903ccc2214943ae8830884eb2363ef42212ca97274808847b947c48c221117b739b3088411afd0240220f7b611f380883723b67c04220d12262d390883182bad078220bb47a26900882c35e718e8220a6b9cfb11088273b44a020220937017cfe08822905b18dc208815f7399b0821e32190920208707a44b0c0821a1cba224c20860afec44d082164baca4582084b8571cc7082113e7d39302083ea6414480820e21b529a82083297e447a0820b3556b534208273ad5d740820870e840542201c6aab3c7
def far : List (List Window) := arcBlanks 115 (arcRows 115 19 28 0x208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0822268af292c2088432d26e30821fb7b3903020879a690ea10821d227d2a542086f88ccc89) 28 0
theorem valid : Taxed ndJ1 215 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_7_4Last
def nse2 : LastTax := ⟨ndJ1,215,90,Pour8_7_4Last.valid,by decide +kernel⟩
def nse1 : GardenThird := ⟨ndJ0,215,90,Pour8_7_4.valid,nse2,21329044054320396,by decide +kernel⟩
def ndJ2 : Trial := ⟨2324,16,8,6,[14, 9, 3]⟩
namespace Pour8_8_4
def home : List (List Window) := [[⟨15,45,560,1760,921217616,4,1⟩,⟨46,214,1800,8520,3634381737,1,1⟩],[⟨10,83,360,3280,1758770154,4,1⟩,⟨84,214,3320,8520,5084319780,1,1⟩],[⟨4,41,165,1600,1867735944,4,1⟩,⟨42,214,1640,8520,6539595617,1,1⟩],[⟨2,153,231,6080,7926502703,4,1⟩,⟨154,214,6120,8520,8007329639,1,1⟩]] ++ arcRows 214 84 4 0x8fb2dbd68d3823ea9379965f08fa1d4ba959c23e65c1a44bf08d9121076420236239aab6bd08f7d7293b59423dd5c98214c08f6d87494d7423596c588cdf08d5df0bf13002355915cdef908d4eaf92af982351cbcbe79108d3fc45ce3bc234e1bcb311308d312fb12928234a817ee72b08d22f21d46542346fd09b99208b150c28d0c822c38e8cba4108b077e549bb022c03627364c08afa491a0f3022bcf3f6887d08aed6cea64e022b9c815e4ab08ae0ea2dc4c822b6b29e1a8f08ad4c1423dac22b3b3a54eb008ac8f27a928022b0cb3ea7be08abd7e1cd5bc22adf979ee5e08ab26460ca5422ab3e631d3f088a7a56e009022289a01deba0889887bf69242224e5b8d3650888ebc548f2822227e0424e2088854a1320bc22202c958fce0887c30d219bc221df15f369f08873704a85ac221bcc4b34530886b0812f9c02219bd3a64d008862f79a57ec2217c402fc960885b3e21c4382215e06eea5b08853dab5b6dc22141239fd5b0884ccc2618982212590fcc4c0884610fd5bc4220f9586b4a70883b57122b54220e1addca76088359302cfe4220cb359e0a0088301a509f38208b5e5883c20822aea37d868208a1b196c4308225ff7691582088e8bb129b08221563f21082087c6375ba40821cea2b4a3c2086b2608eec08216ba1d686820853650495b08213041d5fa820844e78f3070820f79ba0814220370ae4e3e0880c13ed4dd822029b14d6ad
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 35 0x208fe0f152a20823daaf7c534208ef638243e0823a0d82de9c208e123841b8082368afc80a0208d34f5759d08233236c9ba8208c5e6fd8300822fd6cba760208b8ea375670822ca50128a4208ac587e9bf) 35 0
theorem valid : Taxed ndJ2 214 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_8_4
def ndJ3 : Trial := ⟨1500,18,11,7,[]⟩
namespace Pour8_8_4Last
def home : List (List Window) := [[⟨1,87,3440,3440,1033078575,4,1⟩,⟨88,214,3480,8520,2917983416,1,1⟩],[⟨2,138,5480,5480,3262318654,1,1⟩,⟨139,214,5520,8520,4085515148,1,1⟩],[⟨2,201,8000,8000,5097200180,5,1⟩,⟨202,214,8040,8520,5261885153,1,1⟩]] ++ arcRows 214 85 3 0x24e9474aface0939c99ba8d8424650aca307a0918bd18da8cc2460e3400cba0917b5d97206424dc09d3e50f091683218e77c2458148850b209158877e79d4245434918ae009149328dc0a024506a1a9aa308f3a33f121a423ccb54da8e608f2b8c4f71b823c91653f3b908f1d3c4bbd8423c58d55bf4808f0f448507f023421a7a440608d01a595fca8233ebde7999908cf460149430233b77c29dd008ce77491a6e42338482ed6fb08cdae3986bac23352f4e50a108cceadadddf423322d41718508ac2d350067822af4226c99c08ab754f5207422ac6e1ad63e08aac330a941422a9b137ba9f08aa16df3bd3022a70b94ea0508a970608734c22a37815fbf708a89041b509822a10fb56f9708a7f908da5e4229ebe52144908a767909cea8229c83f535a808a6dbdaaad1c221a60a2c053088655e73c9602218545846b50885d5b4cfe9c22165f0bd03c08855b3fd3c58221480aa67d20884e68242c082212b9165c9b08847773282b022110825264008840e060c144220f6d9cdc9d08836f291bf7c220d06a73fec0883157c8d034220baa7846ce0882c10ab0d24220a62f91cfc088271b43133c22092f9cfb7308822751a851820880fb404160821e1b22acf02087026522aa0821a099b16f8208606a78ac6082163bf741642084b50ae3b20821132ae36c82083e7c306a90820e1865ebf02083277299120820b2e35c27c208272244993082086bb164082201c595121d
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndJ3 214 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour8_8_4Last
def nse4 : LastTax := ⟨ndJ3,214,90,Pour8_8_4Last.valid,by decide +kernel⟩
def nse3 : GardenThird := ⟨ndJ2,214,90,Pour8_8_4.valid,nse4,17912934333468480,by decide +kernel⟩
def our8Next : ℕ → ℕ → GardenThird
  | 11, 3 => nsc9
  | 12, 3 => nsd1
  | 13, 3 => nsd3
  | 14, 3 => nsd5
  | 5, 4 => nsd7
  | 6, 4 => nsd9
  | 7, 4 => nse1
  | 8, 4 => nse3
  | _, _ => tinyGardenThird
theorem nmb1 : GardenFour 8 4 := by
  refine ⟨our8,222,94,20496824612616564,our8Next,
    ⟨by decide,by decide,Biv.nw5b⟩,Pour8.valid,?_⟩
  decide +kernel
end Aster71.Tests
namespace Aster71.Biv
def nw5e : List TwinStep := [⟨1395088,14772,6311,11410,59,179,2,1,7851268,2422895384452550⟩,⟨1467413,14340,7067,11058,54,182,2,1,10061291,3122735171135182⟩,⟨1560867,14340,7274,11080,54,183,2,1,10782112,3373579119562419⟩,⟨1673157,14340,7274,11081,51,185,2,1,10734328,3436229324334711⟩,⟨1786791,14522,6889,11277,54,185,2,1,9463781,3072971148148295⟩,⟨1910872,14772,6975,11486,53,186,2,1,10003581,3289939017905994⟩,⟨2024401,14522,6889,11316,51,176,1,1,18969280,5109636364117048⟩,⟨2150602,14522,6889,11348,51,177,1,1,18639624,5106342828101471⟩,⟨2290375,14522,6889,11384,51,178,1,1,17764784,4989871304906661⟩,⟨2317718,14340,6928,11289,51,175,1,1,9970278,3282800183269272⟩]
theorem nw5d : Contact.TwinPlan 9 4 9440000000000000 221 93 :=
  twinTest.sound (xs:=nw5e) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our9 : Trial := ⟨2433,9,4,7,[33, 31, 28, 25, 21, 17, 11, 4]⟩
namespace Pour9
def home : List (List Window) := [
  [⟨34,44,1320,1720,1665183677,1,1⟩,⟨45,221,1760,8800,3761312162,1,1⟩],
  [⟨32,115,1240,4560,3787733887,1,1⟩,⟨116,221,4600,8800,5261731377,1,1⟩],
  [⟨29,63,1120,2480,3595115384,1,1⟩,⟨64,221,2520,8800,6767572268,1,1⟩],
  [⟨26,55,1000,2160,4105623565,1,1⟩,⟨56,221,2200,8800,8286178462,1,1⟩],
  [⟨22,26,840,1000,3335363622,1,1⟩,⟨27,221,1040,8800,9822730706,1,1⟩],
  [⟨18,60,680,2360,5864413234,1,1⟩,⟨61,221,2400,8800,11381609700,1,1⟩],
  [⟨12,37,440,1440,6084502050,1,1⟩,⟨38,221,1480,8800,12966790032,1,1⟩],
  [⟨5,23,880,880,4627272614,1,1⟩,⟨24,221,920,8800,14581979522,1,1⟩],
  [⟨4,87,561,3440,11769317186,1,1⟩,⟨88,221,3480,8800,16230674632,1,1⟩],
  [⟨4,174,627,6920,18577635123,4,1⟩,⟨175,221,6960,8800,17916184070,1,1⟩],
  [⟨5,221,693,8800,23157601674,4,4⟩],
  [⟨5,221,759,8800,25242509275,4,4⟩],
  [⟨5,221,825,8800,29777157813,4,1⟩],
  [⟨6,221,891,8800,32140144977,4,1⟩],
  [⟨6,221,957,8800,34563753598,4,1⟩],
  [⟨6,221,1023,8800,37050807274,4,1⟩],
  [⟨7,221,1089,8800,39603952411,4,1⟩],
  [⟨7,221,1155,8800,42225663182,4,1⟩],
  [⟨7,221,1221,8800,44918247118,4,1⟩],
  [⟨8,221,1287,8800,47683851230,4,1⟩],
  [⟨8,221,1353,8800,50524468562,4,1⟩],
  [⟨8,221,1419,8800,53441945048,4,1⟩],
  [⟨9,221,1485,8800,56437986578,4,1⟩],
  [⟨9,221,1551,8800,59514166164,4,1⟩],
  [⟨9,221,1617,8800,62671931115,4,1⟩],
  [⟨10,221,1683,8800,65912610149,4,1⟩],
  [⟨10,221,1749,8800,69237420379,4,1⟩],
  [⟨10,221,1815,8800,77829301596,4,1⟩],
  [⟨11,221,1881,8800,81519425356,4,1⟩],
  [⟨11,221,1947,8800,85298992565,4,1⟩],
  [⟨11,221,2013,8800,89168932055,4,1⟩],
  [⟨12,221,2079,8800,93130088896,4,1⟩],
  [⟨12,221,2145,8800,97183229752,4,1⟩],
  [⟨12,221,2211,8800,101329047964,4,1⟩],
  [⟨13,221,2277,8800,105568168373,4,1⟩],
  [⟨13,221,2343,8800,109901151873,4,1⟩],
  [⟨13,221,2409,8800,114328499693,4,1⟩],
  [⟨14,221,2475,8800,118850657430,4,1⟩],
  [⟨14,221,2541,8800,123468018818,5,1⟩],
  [⟨14,221,8800,8800,108719531169,1,1⟩],
  [⟨15,221,8800,8800,112798188757,1,1⟩],
  [⟨15,221,8800,8800,116958362383,1,1⟩],
  [⟨15,221,8800,8800,121200238085,1,1⟩],
  [⟨16,221,8800,8800,125523971009,1,1⟩],
  [⟨16,221,8800,8800,129929687514,1,1⟩],
  [⟨16,221,8800,8800,134417487126,1,1⟩],
  [⟨17,221,8800,8800,138987444345,1,1⟩],
  [⟨17,221,8800,8800,143639610329,1,1⟩],
  [⟨17,221,8800,8800,152948439655,1,1⟩],
  [⟨18,221,8800,8800,157882682417,1,1⟩],
  [⟨18,221,8800,8800,162900710099,1,1⟩],
  [⟨18,221,8800,8800,168002507318,1,1⟩],
  [⟨19,221,8800,8800,173188041115,1,1⟩],
  [⟨19,221,8800,8800,178457262062,1,1⟩],
  [⟨19,221,8800,8800,183810105289,1,1⟩],
  [⟨20,221,8800,8800,189246491432,1,1⟩],
  [⟨20,221,8800,8800,194766327518,1,1⟩],
  [⟨20,221,8800,8800,200369507778,1,1⟩],
  [⟨21,221,8800,8800,206055914413,1,1⟩],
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
  [⟨29,221,8800,8800,370744788383,1,1⟩],
  [⟨29,221,8800,8800,378516289712,1,1⟩],
  [⟨29,221,8800,8800,386365905498,1,1⟩],
  [⟨30,221,8800,8800,394293346136,1,1⟩],
  [⟨30,221,8800,8800,402298318502,1,1⟩],
  [⟨30,221,8800,8800,410380526044,1,1⟩],
  [⟨31,221,8800,8800,418539668874,1,1⟩],
  [⟨31,221,8800,8800,426775443844,1,1⟩],
  [⟨31,221,8800,8800,435087544627,9,1⟩],
  [⟨32,221,8800,8800,443475661780,10,1⟩]]
def far : List (List Window) := arcBlanks 121 (arcRows 121 10 35 0x823c22b6c5d4208e935db810088387f409184220dae04e48d08834f7ee9d5c220ccfb3d924088318cb2836c220bf864dc9c0882e3d6c7954220b280da831) 35 0
theorem valid : Trimmed our9 221 93 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour9
def ndJ4 : Trial := ⟨2424,20,7,7,[14, 10, 5]⟩
namespace Pour9_11_3
def home : List (List Window) := [[⟨15,57,560,2240,1056918860,1,1⟩,⟨58,210,2280,8360,3659297528,1,1⟩],[⟨11,107,400,4240,2033854742,1,1⟩,⟨108,210,4280,8360,5118825800,1,1⟩],[⟨6,60,200,2360,2091997387,1,1⟩,⟨61,210,2400,8360,6583195428,1,1⟩],[⟨2,109,231,4320,3812567973,1,1⟩,⟨110,210,4360,8360,8059373107,1,1⟩]] ++ arcRows 210 85 4 0x236d3e5c93aa08dac83fefa74236908aa4f8108d9bd5872b682364e72ba51008d8b7835082c2360da0bf4c308d77b28492a4235bf6eaa78a08d68195e481c23581aececbd08d58d2beb4bc235453a4b52b08d49df43484c2350a138bc2a08d3b3f84571c234d03ce6a8108b2cf414b90422c97b89bc5208b1efd81593022c6088d22fc08b115c50b4a822c2aaf9624f08b04110244bc22bf62ed685508af71c0dd1e822bc30861ec508aea7de2abb422b914097b9908ade38b0219822b60dc58d3708ad24b6270a822331d6795fa088c6b5d29c3422304301c450088bb78429f50222d7ea2cd24088b092e5b554222ad0557ace088a605de72d4222838202a0508897158b4e8822248ecbff310888d7685b2a0222231e2433f088842e350218221feaa0b0fe0887b3c69a094221db8f7b7f408872a0d59ea4221b9ccfa9f20886a5b084984221996078a1e088626a690f302217a473aead0885ace31a36c2215c7dc30a9088538567549c2213fffb25ab0884c8ed3822022124c7aa0c708845e8fb2c50220f8bfd3a820883b39f5f64c208e15afd7cc08235860a095c208cb1e21ceb082301ae65554208b5ff20eab0822af5cb2198208a1f2105a508226137fd3882088ee909889082217046c2c42087cd3fa6700821d07d1e4502086ba07ad9308216d016670420853bf23e5f082131ab7d54420845406f5120820f8f2284ec208375bb72300880c2693103022029f466a85
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x20904689d1970823f41336324208f5bae6aed0823ba2bdfb48208e7750d7aa082381e4c0b34208d9976555c08234b3eba710208cc2209d2108231639c3208208bf14d92050822e2d4d0778208b26f6e731) 36 0
theorem valid : Taxed ndJ4 210 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_11_3
def ndJ5 : Trial := ⟨1500,25,10,8,[]⟩
namespace Pour9_11_3Last
def home : List (List Window) := [[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,210,3520,8360,2890443897,1,1⟩],[⟨2,135,5360,5360,3226383440,1,1⟩,⟨136,210,5400,8360,4046826291,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,210,7760,8360,5211738851,1,1⟩]] ++ arcRows 210 86 3 0x8fa587424f6c23e74774ebe708f94c8a0760423e321f0090908f845b4a0b6023df10d5531008f743ff8d5a823da509d331608f6177e1e22c23d67080de1808f5220ef8cac23d2a52ef9b608f431d7e178823ceeed2ddaf08d346e39225c234b4d96ff2208d2613c8a9c82347c1a4e3ca08d180ed0cff823444b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ae35de3a3c822b74aa0337908ad70d4924f822b441934a4708acb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10221e3f0fd1cb0887491ea99f4221c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94208911fdb79b0822207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndJ5 210 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_11_3Last
def nse6 : LastTax := ⟨ndJ5,210,91,Pour9_11_3Last.valid,by decide +kernel⟩
def nse5 : GardenThird := ⟨ndJ4,210,91,Pour9_11_3.valid,nse6,21329044054320396,by decide +kernel⟩
def ndJ6 : Trial := ⟨2414,21,7,7,[13, 9, 4]⟩
namespace Pour9_12_3
def home : List (List Window) := [[⟨14,56,520,2200,1045305063,1,1⟩,⟨57,209,2240,8320,3643001695,1,1⟩],[⟨10,104,360,4120,2000769488,1,1⟩,⟨105,209,4160,8320,5096040838,1,1⟩],[⟨5,46,165,1800,2009784335,1,1⟩,⟨47,209,1840,8320,6553897660,1,1⟩],[⟨2,136,231,5400,4257773576,4,1⟩,⟨137,209,5440,8320,8023505255,1,1⟩]] ++ arcRows 209 85 4 0x236cb13ac7d408daa5b3e74b8236881631d1408d99c3eb40802364659c2ec408d897d3283b023605e117d8e08d75d5a79e40235b8262315408d6651d5401c2357aba8500008d572000a9f82353e981c50308d4840c7c29423503c15695908d39b4c354a422cca388c35a08b2b7c86ae3422c91fffecc108b1d989f312c22c5b19d74b608b100993d24822c258823d2808b02cfe4844c22bf14cd52c608af5ec098bb022bbe69bbeae08ae95e72b76022b8ce0850d308add27867a0022b5cb2b61e4088d14857c1b82232de8af2c1088c5c1d78d18223007d8bc36088ba92d4f45c222d470ce721088afbb83e544222a9c326c33088a53c07b5582228074fda6b088965e3c12d82224628445400888ccb780ecc2222089b6ef2088838eed327c221fc43bf1c30887aa86ceba0221d955683970887217aa74e4221b7bd3c54d08869dc366b8822197793136108861f579b9fc2217886929710885a62afc4dc2215ae1e94190885322dfc8bc2213e86ded150884c34d55a9c22123701dee40884597180388220f79c623dc0823af4b1cc14208e053e7d6b0823547aa5e08208ca31d7e500822fe308fc70208b52c21ec30822ac41203c4208a136ecf8b08225e7918a1c2088e446689c0822149cf44802087c44937740821ce68341602086b252596c08216b5f46f9c208535f504f80821304e14ee020844f1583030820f7d60f998208371c949df0820c18b943b822029c497ae2
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x209041df865e0823f2ec51788208f5721d1630823b90c88834208e72e2fd77082380cd3cda4208d95285b7c08234a2f54a68208cbdf3b86408231532cb1c8208bed430b6d0822e1d69b048208b23101c0e) 36 0
theorem valid : Taxed ndJ6 209 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_12_3
def ndJ7 : Trial := ⟨1500,26,10,7,[]⟩
namespace Pour9_12_3Last
def home : List (List Window) := [[⟨1,96,3800,3800,1941551123,1,1⟩,⟨97,209,3840,8320,2883518127,1,1⟩],[⟨2,178,7080,7080,3723208170,4,1⟩,⟨179,209,7120,8320,4037097501,1,1⟩],[⟨2,199,7920,7920,5071413613,4,1⟩,⟨200,209,7960,8320,5199130641,1,1⟩]] ++ arcRows 209 86 3 0x8fa37bb046f823e6c77d539708f92d45276c423e2a7b7d3a808f827db333ec23de9c3954e208d72788ca85823d9e24e7f4908f5fc950912823d6077e3e0708f5087493a9423d24155cab908f41983863ec234e900091ea08d32fcc9fda8234af3a91c5c08d24b5a650a423476c79024708d16c371c6a82343fa98dc3808d0926cca88423409e30313108cfbe052d044233d5765617508ceef09b4cec22ba265d8d7108ae25837f52422b70b3c77f308ad617b4e57422b4062462d308aca2f97e60c22b11735e4de08abea05fb33c22ae3e8fb7c708ab36a83229022ab7c4e7c5a08aa88e701d9c22a8d08c730e08a9e0c8a692822a63b61267808a93e52a2eb022a2bbffeb4308a8631bd724022a0627327740887cf8339fd0221e1f3df12f08874181d1d1c221bf26998b80886b9194dbe82219dbfa0e6b08863649e75a02217dbecea870885b9121e7282215f23840d00885416e6673022141ec935400884cf58c2930221261824583088462c84d8682210ba39395d0883fbb0a90f4220f28b4aaed08835fc975b68220ccd1b5ab50883080c78c70220b785c92760882b563392dc220a37b288c2088267aecdcfc20890a9286f508221ec86fbb02087f04fa6a50821da80153942086e814fda708219a9aefff02085f0df74bd08215ed1dfc902084a47cb8ad08210f7610c602083da8de2d60820de99d62a020831d2a18410820b0a5ca51820826a6aff40082085174bbec2201c01fbff0
def far : List (List Window) := arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid : Taxed ndJ7 209 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_12_3Last
def nse8 : LastTax := ⟨ndJ7,209,91,Pour9_12_3Last.valid,by decide +kernel⟩
def nse7 : GardenThird := ⟨ndJ6,209,91,Pour9_12_3.valid,nse8,17912934333468480,by decide +kernel⟩
def ndJ8 : Trial := ⟨2405,22,7,7,[12, 8, 3]⟩
namespace Pour9_13_3
def home : List (List Window) := [[⟨13,54,480,2120,1024266864,1,1⟩,⟨55,208,2160,8280,3627459110,1,1⟩],[⟨9,100,320,3960,1957934534,1,1⟩,⟨101,208,4000,8280,5074306561,1,1⟩],[⟨4,46,165,1800,2006046107,1,1⟩,⟨47,208,1840,8280,6525944977,1,1⟩],[⟨2,161,231,6400,8272583205,4,1⟩,⟨162,208,6440,8280,7989273800,1,1⟩]] ++ arcRows 208 85 4 0x236c252406d608da836a701402367fb25651b08d97b672073c2363e51492d808d87864c104c235fe31d305d08d73f4bd74a4235b0cd778a408d64864761c823573b638cd608d5569464bdc23537e60d43c08d469e589688234fd5f6470408b382617894422cc42498aba08b2a0116ef3422c8c37ed87b08b1c2fe4a84022c559b8df1b08b0eb30828d022c20518a0b808b018b01e59422bec5bd4add08af4b84aa83822bb9bc4087508ae83baf045c22b887a683be088dc1713f07822358949f40f088d048e01be42232a0919f21088c4d163cb1c222fcd900101088b9b0e23990222d10542165088aee78ff9bc222a68e923b7088a4759112d82227d755c54808895aa0ef1942224370350330888c237e40d42221e017b25a08882f2aa0ed0221f9e96612d0887a1764be98221d727053840887191629e74221b5b8e7376088696035834c221959d07088088618347ba1422176d0b651008859f9d63cb8221595084a2b08852c2ea19082213d182365f0884bdd50fbe422122224640d082454794d8cc220f68158a650823ab17b3d50208df54d569e082350b3e3c6c208c94d2524a0822fad033088208b4604628f0822a94127340208a08270b0808225bd3cb8f42088da5e612b0822124cf09242087bbac1f510821cc6878ac42086aaed032b082169ce3dc9020853037a56908212eff7baa820844a5a936e0820f6c66232c20836e03e02c0820c0b7e5a2c2202996f291a
def far : List (List Window) := arcBlanks 114 (arcRows 114 13 36 0x209022319ba40823eb448a534208f398c0ea90823b1e81357c208e574fb3c008237a26b6a44208d7b8222b3082344016cab0208ca625741708230f784439c208bd737f0930822dc8a4d478208b0eb3b7fc) 36 0
theorem valid : Taxed ndJ8 208 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_13_3
def ndJ9 : Trial := ⟨1500,27,10,7,[]⟩
namespace Pour9_13_3Last
def home : List (List Window) := [[⟨1,103,4080,4080,2011720151,1,1⟩,⟨104,208,4120,8280,2876575766,1,1⟩],[⟨2,184,7320,7320,3785949092,4,1⟩,⟨185,208,7360,8280,4027345754,1,1⟩],[⟨2,204,8120,8120,5135649227,5,1⟩,⟨205,208,8160,8280,5186493360,1,1⟩]] ++ arcRows 208 86 3 0x8fa1701a723023e64784dffe08f90e00163c823e22d7eee4808f80a019eac0235e279ccc7f08d70b11e95f023d973ff5f1e08f5e1abdc8f023d59e7b4d8d08f4eeda1d7c42351dd7c62ab08d4012f1f428234e312e201308d318b5a6074234a99bb226a08d235783b2c02347174d149f08d1578129d4c2343aa0ca0c608d07eda7aca0234052215e3308cfab8def9ac233d0fb1bc4808aedda4fcd7022b9e2e2e95308ae1528c33a422b6cbd8b4c408ad5222078d022b3cab56bd108ac94992901022b0df99af6208abdc9615b8c22ae0aa441f808ab2a203d19422ab4bf1cbef08aa7d3e7f75822a8a39c940b08a9d5f71a88822a611bc29ff08a9344f920bc22a29660ce9b08a85a13f69bc22203fcaf6680887c734efb14221dff6b86d6088739e4d4ba0221bd54bd19f0886b225552742219c16fc87308862ff6aaf002217c3d5056d0885b357567d02215dc719f9208853c43cc54c22140b32c0d60884cab611ac022124ffaf15808845ea5449b82210aaa00a490883f8050c6b0220f1ae8c18508835cb579a80220cc195701f0883055b8b270220b6e5346c80882b30d912c0220a2f06e175082265acb91f020890325f62d08221d125ca142087ea0439d20821d90e9ffec2086e2cd9b0e08219966f46c42085ec802a8008215dd48f4e42084a1299c4608210eb7756882083d7e66c740820de035ca1420831b18b6370820b03268f80208268dd1deb082084c2cc9142201bf066be9
def far : List (List Window) := arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid : Taxed ndJ9 208 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_13_3Last
def nsf0 : LastTax := ⟨ndJ9,208,91,Pour9_13_3Last.valid,by decide +kernel⟩
def nse9 : GardenThird := ⟨ndJ8,208,91,Pour9_13_3.valid,nsf0,14496824612616564,by decide +kernel⟩
def ndK0 : Trial := ⟨2395,23,7,7,[11, 7, 2]⟩
namespace Pour9_14_3
def home : List (List Window) := [[⟨12,52,440,2040,1002725841,1,1⟩,⟨53,207,2080,8240,3611162225,1,1⟩],[⟨8,95,280,3760,1903970335,1,1⟩,⟨96,207,3800,8240,5051520159,1,1⟩],[⟨3,45,165,1760,1979770086,1,1⟩,⟨46,207,1800,8240,6496645399,1,1⟩],[⟨2,184,231,7320,8833252405,4,1⟩,⟨185,207,7360,8240,7953403790,1,1⟩]] ++ arcRows 207 85 4 0x236b97fdbf9608da60dd597a0236773da395108d95a4c72a4c236363819a3808d858b3c60dc235f671fa38008d7217d5b4a0235a984c7e6108d62beb4fbe02356cc1cc30208d53b6802dbc2353143c056e08d44ffd6270422cf70d15c0408b369b50a7ac22cbe2028a6908b288983f33422c867f3e7cf08b1acafe621c22c502c8414f08b0d6047e26022c1b2a0b79c08b0049e163fc22be779c975808af388442e4822bb51d92b3d08ae71be11ab422b84171870308adb051fb02822354698b45e088cf45d425f8223261b4b4bb088c3dd67c5f0222f9266c42a088b8cb73db78222cd8be15c2088ae102dacd4222a34c5fb99088a3abba036c2227a685659608894f2bf7ebc22240abb8bde0888b78707ef42221b6d0d8eb0888253623258221f7831a03a0887983680720221d4ecf1f4208871083776b8221b3a928f6708868e163a6e422193b5bf9c0088610e58621022175100de44088598e5453d822157b4aa9dc08852606279182213b9f4f7650884b8352b51820920cab98dd08244f5b184dc208f55de69d80823a6c36e60c208de4dbefa508234ccde5990208c860da4950822f752596b0208b38d4615f0822a62590c9c2089fc74c1ef08225914e20ec2088d0141d1808220fe5738f02087b2b59baf0821ca53895502086a3379a940821682c19d4020852a3a5a7c08212da20f0a020844569113e0820f5aa45b2420836a11a9c80820bfda45a64220296722e04
def far : List (List Window) := arcBlanks 114 (arcRows 114 13 36 0x20901d86aedd0823ea1d8012c208f34feea2a0823b0c89c1f0208e52e163f90823790f17f48208d7733c760082342f1f0e9c208ca1f840c508230e713accc208bd32d2cf40822db8c0aa48208b0accc00a) 36 0
theorem valid : Taxed ndK0 207 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_14_3
def ndK1 : Trial := ⟨1500,28,10,7,[]⟩
namespace Pour9_14_3Last
def home : List (List Window) := [[⟨1,110,4360,4360,2079528425,1,1⟩,⟨111,207,4400,8240,2869616692,1,1⟩],[⟨2,190,7560,7560,3847687581,4,1⟩,⟨191,207,7600,8240,4017570882,1,1⟩],[⟨2,207,8240,8240,5173826795,4,1⟩]] ++ arcRows 207 86 3 0x8f9f6480c2b823e5c78b8de108d8eebad317c2361b345565408d7ec27e26b0235db2ffb7e408d6ee9ae976023d905afd10308f5c6c29841c235535780b7f08d4d53f96054235179a2c0bb08d3e8daac58c234dd25b87a008d3019ea4910234a3fcd10f908d21f960cf282346c2211aa608d142cb3537023435980607e08d06b482a718234006128a6008af9916b22c022bcc7fe16fd08aecc4044a3c22b99f6842b708ae04ce05f0822b68c74e9d108ad42c8bde6c22b38f46650c08ac8638ce72c22b0a7fd5f9408abcf26281e022add6b8a4e708ab1d983c64422ab1b94e51508aa7195ed5e022a876ac6d5a08a9cb257a3c422a5e816d2af08a92a4c67e7422a270c151610888510bfb63c22201d22500f0887bee685580221ddf98910908873247b1e1c221bb82d67ac0886ab3130d342219a6e4c734088629a33c91c2217abbc4bd00885ad9c563182215c6aa101208853718f36802213f79b44380884c6131b7d022123e727b3e08845a81f00b822109b05a03a0883f4591e020220f0d1b8558088359a132d58220cb60e5034088302aa4dc40220b6448b2fb0882b0b7950e8220a2659e24b082263aa4cdc42088fbb801d808221b5befa6c2087e3b762f50821d79cd00742086dd84ce57082198329f0242085e81f7db108215cd6e7ee020849dd5514f08210df890c782083d53ddcd90820dd6ca05702083190659bb0820afbecdbd82082674e6a3f0820846e1ea182201bdec7616
def far : List (List Window) := arcBlanks 111 (arcRows 111 19 28 0x208d4145d004082335dbdf4ec208c6f3d823f0823022c66484208ba3cd4b210822d0247b82c208adf00a15e08229fc692cf8208a20df9531082271143a26c2089696e6b030822440dfe83c2088b8ad273f082218b34cda420880e9709de0821ef024ed5c20876b21f8870821c6f7c31b42086ce3dd655) 28 0
theorem valid : Taxed ndK1 207 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_14_3Last
def nsf2 : LastTax := ⟨ndK1,207,91,Pour9_14_3Last.valid,by decide +kernel⟩
def nsf1 : GardenThird := ⟨ndK0,207,91,Pour9_14_3.valid,nsf2,11080714891764648,by decide +kernel⟩
def ndK2 : Trial := ⟨2427,14,8,7,[16, 11, 5]⟩
namespace Pour9_5_4
def home : List (List Window) := [[⟨17,44,640,1720,927140240,1,1⟩,⟨45,216,1760,8600,3713741836,1,1⟩],[⟨12,81,440,3200,1768479788,1,1⟩,⟨82,216,3240,8600,5195098487,1,1⟩],[⟨6,53,200,2080,1966162797,1,1⟩,⟨54,216,2120,8600,6681616266,1,1⟩],[⟨2,113,231,4480,3885327754,4,1⟩,⟨114,216,4520,8600,8180467064,1,1⟩]] ++ arcRows 216 84 4 0x8fb88985d14823ebf8cb56ed08fa751db99fc23e7b569867108f966ea2284023638739342608f821233c5e823de7eeead2408f71fa9f34d823da83bd4bd208f6238d041a023569e10ef1608d52cd629fe82352ce0fe67208d43b8ed0170234f13df353208d34fc00b4ac234b6fa2783908d269729340c2347e17bc7be08d188aeba3e42344698b944d08b0ad7c63bd822c107f07e4e08afd7e2f98b022bdbcc7272308af07e95f27822ba8829fad808ae3d9e790fc22b76a9bbf9b08ad791a8b63022b463e7878908acba457cb4022b173f75d3408ac01235e6ac222e9ad9bc96088b4db755f08222bd8993616088aa0037dbb422292d3be9110889aae86d52822256c259da808890c91d70bc2222fe060e88088873d819ed42220a654a8810887e0b825d4c221e650177610887532cffd04221c39f44ebc0886cb2f78fa0221a250b8f72088648b5da0702218261abd520885cbb38239022163ce8dfc508855418787782214692ea8df0884e1d0ed8602212aa945f57088474c4aeb2c220fdb31ab050883c63f35b24220e5ba6cc22088368c75563c208cef4c958508231007bb1c4208b957cde490822bbd33df94208a4d73b48108226bf4d8e8c2089164c0fd10822202ed99f82087eefca19a0821d83a1cc682086d654f2e5082172f891f242085518cf82408213688e9cf020846572a6370820fcd0d38102083835be6ea0880c55fdde0c2202a96d5853
def far : List (List Window) := arcBlanks 118 (arcRows 118 12 36 0x8240844d4f28208fa97c41370823cce56569c208ebf60007c08239336fea1c208ddc09c39308235b3a57f30208cff7a9505082324ef39f68208c29af98b50822f05468288208b5aa1ae0c) 36 0
theorem valid : Taxed ndK2 216 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_5_4
def ndK3 : Trial := ⟨1500,19,11,8,[]⟩
namespace Pour9_5_4Last
def home : List (List Window) := [[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,216,3720,8600,2931656652,1,1⟩],[⟨2,142,5640,5640,3309634627,1,1⟩,⟨143,216,5680,8600,4104726034,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,216,8160,8600,5286789233,1,1⟩]] ++ arcRows 216 85 3 0x246a47312e20091a0823640002465ff3363c50918f8ca1ae882461cc725dff0917eec5b950c245ce66cdaa10916b8f2c24f02458e68a44260915bbabfecf02454fc4191460914c3d116eb823d127bda22008f3d16ca78b823cd69287ae108f2e4891513423c9c0ab370f08f1fd3087f2023c62e6dfa8808f11b6ce88b02342b297dfb408d03f47da5f4233f4d4ee27908cf68cab6520233bfeb7c74308ce97fe83dbc2338c6f5fd5a08cdccebf0f682335a62b7bae08cd079b4881c23329c7896e208ac481466d0422afa9fbcf4008ab8e5eabfb822acced194fa08aada80eb8a822aa0b14008d08aa2c8158db022a75eda7cee08a984656f9a022a3c34f87d308a8a2502b1a422a15500226008a809a3e12dc229efdf025cc08a776c8c24d4229cbe28dcfa0886e9c07c870221a95ae345a0886628b4847c2218847dbd840885e127a2d3022168a8d7cc108856591f9d742214a7ca75150884efc4450d82212dc16e5a108847fb58a5582211274829230884155948544220f892427310883754d6e1bc220d1da3fb0108831ada82d54220bbe7ad4b60882c5b1e3dec220a743f9830088275b410fc022093e64b1ed08822ab9669cc20881c391baa0821e490a127420870ce21f1a0821a2fd3e51420860f54afd2082165b5ce8102084bba23860082114a47e8482083ed0417f50820e2b00744420832b8902920820b3c74399820827535a9ad08208761c56002201c7bfbbaa
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndK3 216 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_5_4Last
def nsf4 : LastTax := ⟨ndK3,216,90,Pour9_5_4Last.valid,by decide +kernel⟩
def nsf3 : GardenThird := ⟨ndK2,216,90,Pour9_5_4.valid,nsf4,24745153775172312,by decide +kernel⟩
def ndK4 : Trial := ⟨2389,15,8,7,[15, 10, 4]⟩
namespace Pour9_6_4
def home : List (List Window) := [[⟨16,44,600,1720,919855482,1,1⟩,⟨45,215,1760,8560,3675998713,1,1⟩],[⟨11,80,400,3160,1743648066,1,1⟩,⟨81,215,3200,8560,5142399359,1,1⟩],[⟨5,40,165,1560,1862989541,1,1⟩,⟨41,215,1600,8560,6614026166,1,1⟩],[⟨2,133,231,5280,4188210342,4,1⟩,⟨134,215,5320,8560,8098019489,1,1⟩]] ++ arcRows 215 84 4 0x8fb5eb87b4f023eb544ce77c08fa4cbc496e823e716d4125208d93ffec1e9c2362ee6b4fb608f7fc0808d0423dded4afe8b08f6fbf14369023d9f793525008d6012eaef3c23561740263e08d50bca167ac23524c780a9e08d41bccf5b58234e976046ed08d33140730f0234af81cc02108d24c2d58bd823476ecfdaf608d16c9c0cc3022c3fb9a598708b0929487af022c09e9b338108afbe1e49e7022bd57ef680008aeef404f3d422ba27c93ea208ae261945ae022b70ea3a18e08ad62a1de38822b40c1305d708aca4d21f81022b12029e04a08abecae3c5cc222e4af7387c088b3a397ea9c222b8c863732088a8d7628afc2228e4dda25a088999f06a7dc22252a022cd00888fc768f2682222bf491063088864935d72422206ae5c9710887d243fbbbc221e2cc9480408874583aace4221c04dc59c10886be4b7d26c2219f2fe70ea08863c9202de02217f7043b550885c04ae8e40221610b603fc088549668a3f822143fcdda5c0884d7d172428221283f57bf908846b73cef94220fba1f30fa0883be49a2318220e3d098c0e0883616d8ed50208cd318eff408230947107ac208b7ba8ed190822b5a96d95c208a35f7508c08226660108ec20890120cbcb08221b2db3c002087dc1db8100821d3cb9a2e02086c5bf25af08216f70f562c208544790766082133867ee9c20845a7322d90820fa537c35c20837a70c48f0880c367ade842202a297336f
def far : List (List Window) := arcBlanks 118 (arcRows 118 13 35 0x20900f75457c0823e6059eca0208f22691e100823ab9b79c2c208e3c255882082372e3ef004208d5cad1f9208233bdf54c0c208c83ffe4ff0823068d08030208bb21907580822d2eb54db0208ae6ef6eb9) 35 0
theorem valid : Taxed ndK4 215 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_6_4
def ndK5 : Trial := ⟨1500,20,11,8,[]⟩
namespace Pour9_6_4Last
def home : List (List Window) := [[⟨1,100,3960,3960,1108335902,4,1⟩,⟨101,215,4000,8560,2924827983,1,1⟩],[⟨2,146,5800,5800,3356294034,1,1⟩,⟨147,215,5840,8560,4095131589,1,1⟩],[⟨2,209,8320,8320,5199130641,5,1⟩,⟨210,215,8360,8560,5274351115,1,1⟩]] ++ arcRows 215 85 3 0x2469c73e790b0919e8df9d024246584ff1ae10918daf18cad823e157d974ce08f7d24fa3974245c7820919c09169e0a3328c24587d896f5e0915a211fb0b423d49869a84e08f4ab7cfee2c23d0c8ec2fe308f3ba55e049823cd0f3b1c8d08f2cea70811823c96b7f9afb08f1e87aa2d142345dde1df1a08d107da9ccb423426689123e08d02cd09d174233f059b3e1708cf5765ffe58233bbb3d33ac08ce87a3cfb04233887926db408cdbd92bd26023356abced5708acf93b158d822b264dd103408ac3aa4b751022af76115e5a08ab81d70452c22ac9e764e7a08aaced8d193022a9de25fe5d08aa21b0539b422a73537dd0d08a97a6306f9c22a39db2ee1e08a89948fc4c022a1325afec108a801566c798229ede215d0908a76f2cc0f18229ca10f54230886e2cda7c7c221a7b28d07e08865c39596d822186c6b64000885db6e53560221674cd14670885606903ccc2214943ae8830884eb2363ef42212ca97274808847b947c48c221117b739b3088411afd0240220f7b611f380883723b67c04220d12262d390883182bad078220bb47a26900882c35e718e8220a6b9cfb11088273b44a020220937017cfe08822905b18dc208815f7399b0821e32190920208707a44b0c0821a1cba224c20860afec44d082164baca4582084b8571cc7082113e7d39302083ea6414480820e21b529a82083297e447a0820b3556b534208273ad5d740820870e840542201c6aab3c7
def far : List (List Window) := arcBlanks 115 (arcRows 115 19 28 0x208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0822268af292c2088432d26e30821fb7b3903020879a690ea10821d227d2a542086f88ccc89) 28 0
theorem valid : Taxed ndK5 215 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_6_4Last
def nsf6 : LastTax := ⟨ndK5,215,90,Pour9_6_4Last.valid,by decide +kernel⟩
def nsf5 : GardenThird := ⟨ndK4,215,90,Pour9_6_4.valid,nsf6,21329044054320396,by decide +kernel⟩
def ndK6 : Trial := ⟨2350,16,8,7,[14, 9, 3]⟩
namespace Pour9_7_4
def home : List (List Window) := [[⟨15,43,560,1680,901690198,1,1⟩,⟨44,214,1720,8520,3637366520,1,1⟩],[⟨10,78,360,3080,1707431444,1,1⟩,⟨79,214,3120,8520,5088460528,1,1⟩],[⟨4,39,165,1520,1824251736,1,1⟩,⟨40,214,1560,8520,6544850034,1,1⟩],[⟨2,152,231,6040,7943834347,4,1⟩,⟨153,214,6080,8520,8013644171,1,1⟩]] ++ arcRows 214 84 4 0x8fb3490e477423eaaeb0b51f08fa2413acf3c23e67722ff6408d918ccbe5dc23625483f35e08f7d7293b59423dd5c98214c08f6d87494d7423d96c588cdf08d5df0bf13002355915cdef908d4eaf92af982351cbcbe79108d3fc45ce3bc234e1bcb311308d312fb12928234a817ee72b08d22f21d46542346fd09b99208d150c28d0c822c38e8cba4108b077e549bb022c03627364c08afa491a0f3022bcf3f6887d08aed6cea64e022b9c815e4ab08ae0ea2dc4c822b6b29e1a8f08ad4c1423dac22b3b3a54eb008ac8f27a928022b0cb6b2829088bd7fd2bb24222dfa2683e0088b2680802c4222b3f883964088a7aae7e1ec22289b97b9e5088988c23a0002224e707adca0888ec25f0fbc22227fb87ba00888551a2f77822202ea704000887c39c53e90221df3c52201088737a7dca2c221bcefca4e10886b1361f8002219c02e189d0886303df62e02217c72f5e3a0885b4b35dae42215e3ca0e3b08853e8707c0c221415b9a0570884cda5dd11022125ca9545e088461f86f5e0220f9876671d0883b62f40578220e1ddc4bc6088359f09f9ac208cb65c2b200823026508bdc208b61535b350822af6034848208a1e017370082260adff7d02088eb84e8e30822161192c5c2087c8d7c39b0821cf44990dc2086b4cc9e6508216bd58506c2085371ad09008213072cfb4420844f33ed610820f7c79a4882083715125490880c163d2e9822029b985336
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 35 0x208fe2e6dc1d0823db2f95ca4208ef842a17c0823a15d20f58208e145490f408236938c8c68208d3720597d082332c30561c208c60a5f7f70822fdfb57780208b90e15d7d0822cae030b9c208ac7ca0ca0) 35 0
theorem valid : Taxed ndK6 214 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_7_4
def ndK7 : Trial := ⟨1500,18,11,7,[]⟩
namespace Pour9_7_4Last
def home : List (List Window) := [[⟨1,87,3440,3440,1033078575,4,1⟩,⟨88,214,3480,8520,2917983416,1,1⟩],[⟨2,138,5480,5480,3262318654,1,1⟩,⟨139,214,5520,8520,4085515148,1,1⟩],[⟨2,201,8000,8000,5097200180,5,1⟩,⟨202,214,8040,8520,5261885153,1,1⟩]] ++ arcRows 214 85 3 0x24e9474aface0939c99ba8d8424650aca307a0918bd18da8cc2460e3400cba0917b5d97206424dc09d3e50f091683218e77c2458148850b209158877e79d4245434918ae009149328dc0a024506a1a9aa308f3a33f121a423ccb54da8e608f2b8c4f71b823c91653f3b908f1d3c4bbd8423c58d55bf4808f0f448507f023421a7a440608d01a595fca8233ebde7999908cf460149430233b77c29dd008ce77491a6e42338482ed6fb08cdae3986bac23352f4e50a108cceadadddf423322d41718508ac2d350067822af4226c99c08ab754f5207422ac6e1ad63e08aac330a941422a9b137ba9f08aa16df3bd3022a70b94ea0508a970608734c22a37815fbf708a89041b509822a10fb56f9708a7f908da5e4229ebe52144908a767909cea8229c83f535a808a6dbdaaad1c221a60a2c053088655e73c9602218545846b50885d5b4cfe9c22165f0bd03c08855b3fd3c58221480aa67d20884e68242c082212b9165c9b08847773282b022110825264008840e060c144220f6d9cdc9d08836f291bf7c220d06a73fec0883157c8d034220baa7846ce0882c10ab0d24220a62f91cfc088271b43133c22092f9cfb7308822751a851820880fb404160821e1b22acf02087026522aa0821a099b16f8208606a78ac6082163bf741642084b50ae3b20821132ae36c82083e7c306a90820e1865ebf02083277299120820b2e35c27c208272244993082086bb164082201c595121d
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndK7 214 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_7_4Last
def nsf8 : LastTax := ⟨ndK7,214,90,Pour9_7_4Last.valid,by decide +kernel⟩
def nsf7 : GardenThird := ⟨ndK6,214,90,Pour9_7_4.valid,nsf8,17912934333468480,by decide +kernel⟩
def ndK8 : Trial := ⟨2312,17,8,7,[13, 8, 2]⟩
namespace Pour9_8_4
def home : List (List Window) := [[⟨14,42,520,1640,883704598,1,1⟩,⟨43,213,1680,8480,3599383497,1,1⟩],[⟨9,75,320,2960,1660397701,1,1⟩,⟨76,213,3000,8480,5035427461,1,1⟩],[⟨3,38,165,1480,1785860183,1,1⟩,⟨39,213,1520,8480,6476834171,1,1⟩],[⟨2,170,231,6760,8339502978,4,1⟩,⟨171,213,6800,8480,7930681696,1,1⟩]] ++ arcRows 213 84 4 0x8fb0aa7c21ac23ea0a0da47508f9fba92baec2365d8699fb708d8f1d87808c2361bb92c89408f7b2059edb823dccad3175208f6b4b39f3a82358e00dbd2b08d5bca575b7823550a6bb60208d4c9e50ccb823514a1412dd08d3dc7c012c4234d9f2ca2a308d2f4739c0b0234a09d9d95408d211d4cc6e023468a3eb37008b134a81f7b422c3207c94bc08b05cf5b78a422bfccb321d408af8ac541c7c22bc8f00138308aebe1dea30c22b9677f02f508adf7064d9b022b656492d7508ad35846978c22b35b752e6d08ac79a6e5e5822b0777e50d8088bc3802e1f0222daa247b58088b12fac1900222af35581d1088a6819337dc222853197d08088977c2c98002224a4c663c20888dc0329bb4222240dd5a49088845cde06bc221ff319b2920887b52083024221dbb6e2e27088729f6cc2b4221b99c5990d0886a44a53e7022198e019403088624123c344221797f92e280885a942d0e0c2215b777487a088533cd192402213ec38bdf10884c39e59cd0221235ea4c020884589f87304220f7747b11e0883ae329f9f8220dff22e7c80883528fd7124208c9a0ca5fc0822fb9d73b28208b4764053c0822a92fa036c208a066a668f08225b12ab5302088d640037b0822110a2d5d02087b5e0959d0821cad0399d02086a4204700082168490f260208529f46f7908212d6c0bf24208444242b3c0820f546824502083685852410820bf6890918220294b75f47
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 35 0x208fd12858b20823d6ce089d0208ee6f5c30708239d188336c208e037d9c8b0823651235990208d26c3e3c508232ebbac190208c50c8e7640822fa147c134208b8188ebdd0822c71b2c2b0208ab8fbc7b3) 35 0
theorem valid : Taxed ndK8 213 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_8_4
def ndK9 : Trial := ⟨1500,19,11,7,[]⟩
namespace Pour9_8_4Last
def home : List (List Window) := [[⟨1,94,3720,3720,1074254477,4,1⟩,⟨95,213,3760,8480,2911122838,1,1⟩],[⟨2,142,5640,5640,3309634627,1,1⟩,⟨143,213,5680,8480,4075876556,1,1⟩],[⟨2,205,8160,8160,5148404948,4,1⟩,⟨206,213,8200,8480,5249391147,1,1⟩]] ++ arcRows 213 85 3 0x2468c756b0890919aa5786dd024649094a24109189f400403824606ea623f708f7996324390245b9b86d39409166838d3ee82457ab86e71a09156eddc44c82453d0b9384108f47ad4ae3a823d00b48e1e408f38c283ce5023cc5b601fa208f2a2e2e223023c8c128412208f1bf0ed300823c53cc99b0308d0e0b603a502341ce6b750a08d007e222794233e7633f4ff08cf349c92694233b344805a908ce66ee64128233808cb391808cd9ee04dabc2334f3dfa55c08ccdc7aa167822b1f5a5ba8508ac1fc541fb822af0e3c109008ab68c794f6822ac3dbf2ba208aab7887266822a98449348008aa0c0e1146022a6e1f1a2cc08a9665df001022a35278b04408a8873a5505822a0ed0f738e08a7f0bb2a800229e9e8249fb08a75ff455ccc229c66da7fbd0886d4e7852a4221a461c01d108864f94f137822183c44635b0885cffb17f4422164949adbe088556166919422146d18f0460884e1e0e0cb02212a79482a8088473518d3942210f891eba708840a5bfb56c220f5fd75c1508836c168a06c220cfb27301e088312cd22064220ba075325b0882beb6a0e2c220a5a53facc08826fb3c5c7c220928372a260882259d4a1fc2088096f78020821e0426f1a42086fd24a2f508219f676b7602086024f0068082162c3cb4542084b1bd8ac60821126dad81c2083e520ecfd0820e0f12b34020832565fe8a0820b27115ae02082709a6c92082086677bbf02201c47ed590
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndK9 213 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_8_4Last
def nsg0 : LastTax := ⟨ndK9,213,90,Pour9_8_4Last.valid,by decide +kernel⟩
def nsf9 : GardenThird := ⟨ndK8,213,90,Pour9_8_4.valid,nsg0,14496824612616564,by decide +kernel⟩
def ndL0 : Trial := ⟨2274,18,8,7,[12, 7]⟩
namespace Pour9_9_4
def home : List (List Window) := [[⟨13,41,480,1600,865705401,1,1⟩,⟨42,212,1640,8440,3561276997,1,1⟩],[⟨8,71,280,2800,1601773311,1,1⟩,⟨72,212,2840,8440,4982222527,1,1⟩],[⟨2,36,165,1400,1723360277,1,1⟩,⟨37,212,1440,8440,6408599212,1,1⟩],[⟨2,188,231,7480,8704608734,4,1⟩,⟨189,212,7520,8440,7847454301,1,1⟩]] ++ arcRows 212 84 4 0x8fae0b9ece2423e96557fa1b08d9d33a0fe382365399e036708d8cadfad61c2361228fb5c608f78cdda238c23dc38fcb18508d690ee5b590235853b1d52808d59a3abbde023548369b06108d4a8ccbe2e42350c84b957008d3bcae0fb5c234d227d97d408d2d5e80b43c23499224740608d1f483b285823461763736808b11889a675822c2b25c4bae08b042021e98422bf632ef91908af70f4decd022bc29f9929808aea5692b7d022b906d816ce08addf65bbdd822b5f9e430ca08ad1ef0a9f2c22b303530ec908ac6427be88022b023819185088baeff33f9c222d5a1274df088aff7100374222aa712b105088a557fdeaec22280a8b06d1088966bf93c2822246275f2bf0888cbdc93fec222201f2eb3c0888367db8d30221fb77ce9e10887a6a0ceeb0221d830797c508871c41cd9b4221b647ebf160886975a8f6ac22195bc51704088617e27f21c221768b2dedc08859dce37ecc22158b1442950885290f172982213c2a783680884b992be9ac22120f1adfed08844f42861b0220f560a94d90883a63265e24220de05b26e508234b2b7a83c208c7daee3cf0822f4d255e58208b2d66addd0822a2fb960d82089eec5b54208225573fd3d42088c0edfd8408220bff945a82087a2dcf6fa0821c658d8790208693685f28082164ba1c49420851cc4971c08212a630ca682084390c10700820f2c37c7e420835f5875670820bd6bb9d1422028dd0dbfd
def far : List (List Window) := arcBlanks 116 (arcRows 116 13 35 0x208fa4fc15760823cc103d6f8208ebd2f05f9082392f1ca1c0208ddc0a09fe08235b7e07e5c208d0191a3b3082325b5a4e4c208c2dc6ac5e0822f1985a06c208b60a5fa880822bf24d36fc208a9a27fec7) 35 0
theorem valid : Taxed ndL0 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_9_4
def ndL1 : Trial := ⟨1500,23,11,7,[]⟩
namespace Pour9_9_4Last
def home : List (List Window) := [[⟨1,119,4720,4720,2163597981,1,1⟩,⟨120,212,4760,8440,2904246135,1,1⟩],[⟨2,202,8040,8040,3968343656,4,1⟩,⟨203,212,8080,8440,4066215656,1,1⟩],[⟨2,212,8440,8440,5236868897,4,1⟩]] ++ arcRows 212 85 3 0x23e84761974d08f98b133668023e4165e6de008f88167088cc23dffa0bb8af08f77cecb9c8823db2d395bbb08f64d50033e023d74285318608f5554390e0823d36ce0afb208f46280754d423cfac77052808f3751160910234c0172807508d28d00c91a023486bfc830e08d1aa58e843c2344ec3d723c08d0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ce5693ac98c22b7c96793f208ad8f8711f0822b4b870eb5808acce1a6015c22b1be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c221e7eb1fc8b08875857eb2b4221c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20208920d005e7082223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndL1 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour9_9_4Last
def nsg2 : LastTax := ⟨ndL1,212,90,Pour9_9_4Last.valid,by decide +kernel⟩
def nsg1 : GardenThird := ⟨ndL0,212,90,Pour9_9_4.valid,nsg2,11080714891764648,by decide +kernel⟩
def our9Next : ℕ → ℕ → GardenThird
  | 11, 3 => nse5
  | 12, 3 => nse7
  | 13, 3 => nse9
  | 14, 3 => nsf1
  | 5, 4 => nsf3
  | 6, 4 => nsf5
  | 7, 4 => nsf7
  | 8, 4 => nsf9
  | 9, 4 => nsg1
  | _, _ => tinyGardenThird
theorem nmb2 : GardenFour 9 4 := by
  refine ⟨our9,221,93,23912934333468480,our9Next,
    ⟨by decide,by decide,Biv.nw5d⟩,Pour9.valid,?_⟩
  decide +kernel
end Aster71.Tests
end
section
set_option linter.all false

set_option Elab.async false

namespace PackedStructureArc052

def read (b p i : Nat) : Nat :=
  (p >>> (i*b)) % (1 <<< b)

def atIndex (n block ob rb pb sb tb header data i : Nat) : Nat :=
  if i<n then
    let h := read (ob+rb+pb+sb+tb) header (i/block)
    let r := read rb (h >>> ob) 0
    let j := i%block
    let y := (data >>> ((h % (1 <<< ob))+j*r)) % (1 <<< r)
    let v := read pb (h >>> (ob+rb)) 0
    if sb=0 then v+y else
      let s := read sb (h >>> (ob+rb+pb)) 0
      let t := read tb (h >>> (ob+rb+pb+sb)) 0
      let gain := y + (if v%2=0 then v/2 else 0) +
        (if s%2=0 then s/2*j else 0) +
        (if t%2=0 then t/2*(j*(j-1)/2) else 0)
      let loss := (if v%2=1 then v/2 else 0) +
        (if s%2=1 then s/2*j else 0) +
        (if t%2=1 then t/2*(j*(j-1)/2) else 0)
      gain-loss
  else 0

def rows (n block ob rb pb sb tb header data : Nat) : List Nat :=
  (List.range n).map (atIndex n block ob rb pb sb tb header data)

def p0 (start count : Nat) : List Aster71.Biv.TwinStep :=
  (List.range count).map fun j => let i := start+j; ⟨(1573035+PackedStructureArc052.read 21 0x5909f65e470ec3b15fd012878e11c20e7ff783b48c9bb6dcd1f6a6348c2f1c2163454a9f3c51d2f2762392f36893a7845feb214b50fff8c79d563a2eb1bf828d70d4674e631c7117e378b88b05916a2aa87147da09d6c44bd24248279c4eac257fdb9d52bf47055c2523daa0f95ce7031133a7b17da94b0cba5228f264ec11ebf485d0a3ea8c1d7108dce2c67eee30cf7170098ae0b053b24277bd1298688dc64437fc209ec0fef0078544393c41b3280d0410639b42f9c8165830a85d8507d025c8011cbd085e083ed201d69c0dbd00666502f8e0162880a5c104cbc82364010406076cf035f90185a40ae6204e1c024070108bc078fa0376d019424344b606b5e723ec0d141386214c96f800000 i),(3464+PackedStructureArc052.read 14 0x11d44bd8465114c49c33eccf3346db1c6c95c1d496dfb483b9f897e2a1ff685da116c406d71b7cd067f7a0588219fe06f49bbe7a05e7f79c0ccc32ecca42f88000002466416f05b91789886640da096c15adc6b8dceb7449d1c5a5569d5a560157e6e6d739d4e4474ed8b462d28c4718e3f78fe9c2a70b1bd08b622bf7fbd11743610d479b5e7079c1c957179f0799e660e974e1bf86fe1b258a562658a1984661197840f903c21865c19dc26c09ac18dd669da28 i),(2147+PackedStructureArc052.read 13 0x2d0568444520f8fed0e67ea3f13b61daeec952eba51d04e9774939bdc6cdd772f0bfc5a26277493a2dd10e8f6dbb561d4cea67329524a945223b6800001c3911cb8e586a4f027acbe69fd2f7d7bac26605702f604b01d76d0da7b941a8da669772d309589b04c6e1c272136d956a433321030727b79ce8e366f1700370db86ccc641b7620db07a83ebca9e54f2a4b2a5951e2b065832c18ce667314142ee4130ef80d26b128e8b0 i),(3544+PackedStructureArc052.read 13 0x532a9d654127d1485be4a9d54e48c24632fa5e8dab6f3759eac8de323ef1ee9bd09e44fa6f5b47dbeee496879f9d00eacf563ab01d10e7c73451c00e800069d31898bcc751578acc81a59d29d95351028af45978b3c61e1d6acb36f07d10c8609cdc61e36fda09d2e9df4ed2bd95f49e31858c0ad42a5d4caa61a97d4bea5f3ba9cf568f741b46d90df7afbd7d97503a7dd2b1fe8ff47e54d2a682036af3795ae5d59c32a207132 i),(28+PackedStructureArc052.read 8 0x90924d50538e4d4c0f0f11132a2b1514181f1f33020200292b2c2934352727270c0c0c3a292a50575c5f27201f2120212424241a1a1a292c350e0e123338392444441111112e30151313132727272525283534342d2d2d1b1b1b3131311e1e0f120f12180b0e0f i),(88+PackedStructureArc052.read 7 0x14ab44a76a4ddb942850b76ad4f9f3ecd9bf66cceb162c58bf7ebd7af5ebd7b24002dab66cdcb76ed5ab366cd8b162c57ad5ebd79b7efd6ad7efcc9932b559956ad5ad5ab55ab5aad5ab56ad5ab56addbb76f5ebb76b56bf7edda i),(1+PackedStructureArc052.read 4 0x77011a221112221112232212222332222221449aaa2222222222222222213322331112212222222222222222223333330001111 i),1,(1+PackedStructureArc052.read 25 0x618ed0329b51814154c0e6ce63042c0bfa0810b1c6489f6366db5343704091cff5786b387233568c140b9a00e3b4806da860ff96b220f18112077488d16a43f69b130e3f8914bc8846522421a60201cc502141401099ce08079e000000000000000000000000000000000000000000003293751c2cd80f458b48385d43ecea41f62e592ff62c9272524a10b81234bf091889c45e1f658118a2536c999687dc17deb40b55f9321c6586d3b8035bb6469485d1c05c210c6f5c8627c0591ba72b0d091405ce8b969aa5bc7113e140883a87601c3b7c0db78f1ebd6d0ef3cf077a0fe3259de1826d60f5b550cb01cc651e02324cf09383e3c9c20664dfba90caf9986576582f48ac192f030c97818649abc1110b60887a601402400000020af6bce409e6329a3507839283a305e1ae670 i),(8216817793890+PackedStructureArc052.read 52 0xf464377f221f0f5a71cc1fb35016f4eac1d8dd0148cd427cb94013e9554b5c69060cec199e5a207faa849c0f0e0807d5b92781742cd7d528f97f42d8e13a7008044f1abbb4445b14583365cddcb3ad20f735d7cb3d145ab2a01424c58c73d24a7e4c68a87a0105b51a4b8bec697a2d27c2b568aa82b5a0eff2e45627ab3c35d390702915046b0cb00276d434a082e0a6c54178d0223a4ad71051efb3af2cdd56409e3b147fa57a22d3a236532ebc6c260b0eba4466924885229659fc37737fbf691a73763db9c5b16635ed3db4e35870693373dbc972069040c35f5750659e81934e0005d3c161cf77e00047d6cb33490000000000000017f92a4ad36e0151bf32467ef0143802d1b96b0129d7ccab5012d376ed337b36308ce2322d384345a429083b2137dbf32afadf6355019013c96e34c6e51e34a793fed1a130b2123dc22108b4be03da8967edfa4d1e227c33da3ad1e1f020b10bc51cf8fdafa23ec490024b9ef7773dee6a879da1f57b712d18d8930982edd5a159e0908bbe5751a943327807c23e11b8890c6ee7f71ba0b0f70406c5b0c61a49f9082e2523e83fb31445920684d594445010736f01c3af489f450c3e391158c58636b3535a5a3913924d0e3e50600e34bac1fc80fd5d525d0ee3c6df20ba66ac033f0c0b3de3cf956e90af03ecf1d9d1330a14329e67631c3479d04cb831c3a65151d7e2962f4e08e9de27cf4a3d0c3fa3340b898517c35537d893a5df754925c64d53025417ad9a5f97d40945c8cd286240948bb2f9a36408314424394f14ac1e078add714aaa91b30f71135c7bd49c41718f85cc2a1b8218f85cc2a1b8218effed56c230083a0ea5eb9210839514661b86020f2a98438553ada813b4e3f2fdcd1edb5c15fdd1d74fcc3c6b77786122758dc244a1ebb7155921b34c891abb51f04af80ccb25 i)⟩
end PackedStructureArc052

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
namespace Aster71.Biv
def nw4Q : List TwinStep := [⟨1804434,9829,4623,7701,41,177,2,1,1991644,605599200509156⟩,⟨2432153,9829,4623,7796,39,183,2,1,1955070,640799931674158⟩,⟨2496004,9829,4623,7772,35,183,2,1,1623318,582591119247886⟩]
theorem nw4P : Contact.TwinPlan 10 4 9440000000000000 217 94 :=
  twinTest.sound (xs:=nw4Q) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def nen5 : Trial := ⟨1500,24,10,12,[]⟩
namespace PourShared12
def home : List (List Window) := [[⟨1,77,3040,3040,971243980,4,1⟩,⟨78,214,3080,8520,2917983416,1,1⟩],[⟨2,128,5080,5080,1758521567,4,1⟩,⟨129,214,5120,8520,4085515148,1,1⟩],[⟨2,214,8520,8520,5241679112,4,1⟩]] ++ arcRows 214 86 3 0x91adb5658b902469474aface08f9c99ba8d8423e50aca307a08f8bd18da8cc23e0e3400cba08f7b5d972064245c09d3e50f08f683218e77c23d8148850b208f58877e79d423d434918ae008f49328dc0a023d06a1a9aa308f3a33f121a423ccb54da8e608f2b8c4f71b823491653f3b908d1d3c4bbd8423458d55bf4808d0f448507f023421a7a440608d01a595fca8233ebde7999908cf460149430233b77c29dd008ce77491a6e42338482ed6fb08cdae3986bac22b52f4e50a108aceadadddf422b22d41718508ac2d350067822af4226c99c08ab754f5207422ac6e1ad63e08aac330a941422a9b137ba9f08aa16df3bd3022a70b94ea0508a970608734c22a37815fbf708a89041b509822a10fb56f9708a7f908da5e4229ebe521449088767909cea8221c83f535a80886dbdaaad1c221a60a2c053088655e73c9602218545846b50885d5b4cfe9c22165f0bd03c08855b3fd3c58221480aa67d20884e68242c082212b9165c9b08847773282b022110825264008840e060c144220f6d9cdc9d08836f291bf7c220d06a73fec0883157c8d034220baa7846ce0882c10ab0d24220a62f91cfc088271b43133c22092f9cfb7308222751a851820880fb404160821e1b22acf02087026522aa0821a099b16f8208606a78ac6082163bf741642084b50ae3b20821132ae36c82083e7c306a90820e1865ebf02083277299120820b2e35c27c208272244993082086bb164082201c595121d
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed nen5 214 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end PourShared12
def na0e : LastTax := ⟨nen5,214,91,PourShared12.valid,by decide +kernel⟩
def our10 : Trial := ⟨2371,10,4,8,[32, 30, 27, 24, 20, 16, 10]⟩
namespace Pour10
def home : List (List Window) := [
  [⟨33,44,1280,1720,919487260,4,1⟩,⟨45,217,1760,8640,3695059988,1,1⟩],
  [⟨31,116,1200,4600,3755591671,1,1⟩,⟨117,217,4640,8640,5169121289,1,1⟩],
  [⟨28,64,1080,2520,2002885602,4,1⟩,⟨65,217,2560,8640,6648543144,1,1⟩],
  [⟨25,57,960,2240,2311685875,4,1⟩,⟨58,217,2280,8640,8140545710,1,1⟩],
  [⟨21,28,800,1080,1913429208,5,1⟩,⟨29,217,1120,8640,9650223208,1,1⟩],
  [⟨17,61,640,2400,5838233844,1,1⟩,⟨62,217,2440,8640,11181883013,1,1⟩],
  [⟨11,35,429,1360,5917207694,1,1⟩,⟨36,217,1400,8640,12739432705,1,1⟩],
  [⟨4,23,880,880,4568239245,1,1⟩,⟨24,217,920,8640,14326517003,1,1⟩],
  [⟨4,99,561,3920,12418379214,4,1⟩,⟨100,217,3960,8640,15946572208,1,1⟩],
  [⟨4,187,627,7440,19154966321,4,1⟩,⟨188,217,7480,8640,17602849436,1,1⟩],
  [⟨5,217,693,8640,22752950068,4,4⟩],
  [⟨5,217,759,8640,24801803643,4,4⟩],
  [⟨5,217,825,8640,29231994708,4,1⟩],
  [⟨6,217,891,8640,31552409144,4,1⟩],
  [⟨6,217,957,8640,33932431486,4,1⟩],
  [⟨6,217,1023,8640,36374831163,4,1⟩],
  [⟨7,217,1089,8640,38882202960,4,1⟩],
  [⟨7,217,1155,8640,41456971948,4,1⟩],
  [⟨7,217,1221,8640,44101399042,4,1⟩],
  [⟨8,217,1287,8640,46817587072,4,1⟩],
  [⟨8,217,1353,8640,49607487273,4,1⟩],
  [⟨8,217,1419,8640,52472906077,4,1⟩],
  [⟨9,217,1485,8640,55415512099,4,1⟩],
  [⟨9,217,1551,8640,58436843214,4,1⟩],
  [⟨9,217,1617,8640,61538313649,4,1⟩],
  [⟨10,217,1683,8640,64721221000,4,1⟩],
  [⟨10,217,1749,8640,67986753123,4,1⟩],
  [⟨10,217,1815,8640,76418123030,4,1⟩],
  [⟨11,217,1881,8640,80042203848,4,1⟩],
  [⟨11,217,1947,8640,83754103885,4,1⟩],
  [⟨11,217,2013,8640,87554727197,4,1⟩],
  [⟨12,217,2079,8640,91444895528,4,1⟩],
  [⟨12,217,2145,8640,95425353578,4,1⟩],
  [⟨12,217,2211,8640,99496774017,4,1⟩],
  [⟨13,217,2277,8640,103659762219,4,1⟩],
  [⟨13,217,2343,8640,107914860746,4,1⟩],
  [⟨13,217,2409,8640,112262553559,5,1⟩],
  [⟨14,217,2475,8640,116703269976,5,1⟩],
  [⟨14,217,2541,8640,121237388385,5,1⟩],
  [⟨14,217,2607,8640,125865239712,5,1⟩],
  [⟨15,217,2673,8640,130587110662,5,1⟩],
  [⟨15,217,8640,8640,114845301784,1,1⟩],
  [⟨15,217,8640,8640,119010344417,1,1⟩],
  [⟨16,217,8640,8640,123255661146,1,1⟩],
  [⟨16,217,8640,8640,127581369035,1,1⟩],
  [⟨16,217,8640,8640,131987558790,1,1⟩],
  [⟨17,217,8640,8640,136474296540,1,1⟩],
  [⟨17,217,8640,8640,141041625481,1,1⟩],
  [⟨17,217,8640,8640,150175216075,1,1⟩],
  [⟨18,217,8640,8640,155019093615,1,1⟩],
  [⟨18,217,8640,8640,159945084774,1,1⟩],
  [⟨18,217,8640,8640,164953167147,1,1⟩],
  [⟨19,217,8640,8640,170043301054,1,1⟩],
  [⟨19,217,8640,8640,175215430622,1,1⟩],
  [⟨19,217,8640,8640,180469484792,1,1⟩],
  [⟨20,217,8640,8640,185805378247,1,1⟩],
  [⟨20,217,8640,8640,191223012282,1,1⟩],
  [⟨20,217,8640,8640,196722275599,1,1⟩],
  [⟨21,217,8640,8640,202303045051,1,1⟩],
  [⟨21,217,8640,8640,207965186331,1,1⟩],
  [⟨21,217,8640,8640,213708554611,1,1⟩],
  [⟨22,217,8640,8640,219532995131,1,1⟩],
  [⟨22,217,8640,8640,225438343749,1,1⟩],
  [⟨22,217,8640,8640,231424427450,1,1⟩],
  [⟨23,217,8640,8640,237491064817,1,1⟩],
  [⟨23,217,8640,8640,243638066469,1,1⟩],
  [⟨23,217,8640,8640,249865235471,1,1⟩],
  [⟨24,217,8640,8640,256172367705,1,1⟩],
  [⟨24,217,8640,8640,262559252227,1,1⟩],
  [⟨24,217,8640,8640,269025671586,1,1⟩],
  [⟨25,217,8640,8640,275571402130,1,1⟩],
  [⟨25,217,8640,8640,282196214286,1,1⟩],
  [⟨25,217,8640,8640,288899872820,1,1⟩],
  [⟨26,217,8640,8640,295682137081,1,1⟩],
  [⟨26,217,8640,8640,302542761222,1,1⟩],
  [⟨26,217,8640,8640,309481494414,1,1⟩],
  [⟨27,217,8640,8640,316498081040,1,1⟩],
  [⟨27,217,8640,8640,323592260874,1,1⟩],
  [⟨27,217,8640,8640,330763769249,1,1⟩],
  [⟨28,217,8640,8640,338012337219,1,1⟩],
  [⟨28,217,8640,8640,345337691698,1,1⟩],
  [⟨28,217,8640,8640,352739555599,1,1⟩],
  [⟨29,217,8640,8640,363365721923,1,1⟩],
  [⟨29,217,8640,8640,370978345099,1,1⟩],
  [⟨29,217,8640,8640,378667178043,1,1⟩],
  [⟨30,217,8640,8640,386431927390,1,1⟩],
  [⟨30,217,8640,8640,394272296266,1,1⟩],
  [⟨30,217,8640,8640,402187984377,1,1⟩],
  [⟨31,217,8640,8640,410178688092,1,1⟩],
  [⟨31,217,8640,8640,418244100524,1,1⟩],
  [⟨31,217,8640,8640,426383911599,9,1⟩],
  [⟨32,217,8640,8640,434597808126,10,1⟩]]
def far : List (List Window) := arcBlanks 120 (arcRows 120 10 35 0x883b78f9fa04220e6a0b95f108837de5dd5cc220d86e21f59088345fad5bf4220caab29dd008830fcdcc0cc220bd57802340882db5cef07c220b0728b6ee) 35 0
theorem valid : Trimmed our10 217 94 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour10
def nds9 : Trial := ⟨2369,20,7,8,[14, 10, 5]⟩
namespace Pour10_10_3
def home : List (List Window) := [[⟨15,55,560,2160,1029782261,4,1⟩,⟨56,207,2200,8240,3607758860,1,1⟩],[⟨11,103,400,4080,1979539917,4,1⟩,⟨104,207,4120,8240,5046793855,1,1⟩],[⟨6,56,200,2200,2004566306,4,1⟩,⟨57,207,2240,8240,6490637977,1,1⟩],[⟨2,107,231,4240,3747686063,4,1⟩,⟨108,207,4280,8240,7946167591,1,1⟩]] ++ arcRows 207 85 4 0x236b7c9b6d2508da5a0aa9d8c236758a74ddb08d95385bd0982363487f1dc408d851f94f6f8235f4c4eb63c08d7217d5b4a0235a984c7e6108d62beb4fbe02356cc1cc30208d53b6802dbc2353143c056e08d44ffd62704234f70d15c0408d369b50a7ac234be2028a6908b288983f33422c867f3e7cf08b1acafe621c22c502c8414f08b0d6047e26022c1b2a0b79c08b0049e163fc22be779c975808af388442e4822bb51d92b3d08ae71be11ab422b84171870308adb051fb02822b5467e49e408acf445d1a5422b26115575408ac3d9eaf6bc22af9149846c088b8c60df0dc222cd72a380b088ae08fc2548222a32c2fbb9088a3a2db42d02227a41afaab08894eb395d00222408a8b44f0888b6f67f1642221b46175750888248f7f644221f756e032a0887977bdf5e4221d4bbfe40a08870fb7096b0221b37409ec208868d3a43b60221937d08d7b08860ffc5f94022174d45845a088597f15d1902215776946960885250a01c7c2213b5f7c5fc0884b733617582212089d29fe08844e5658e04220f528a327d0883a5ed2e2fc220de180dae108834bf74ab9c208c82b6a6820822f67e27b74208b358c9ff90822a55695ff82089f9477ea20822584def4402088cd0c969308220f29549b42087afdee7380821c9a4fa0ac2086a09c7485082167edd4e7820852948df4608212d682e4b82084448dc52f0820f57706c8822036954eec00880bfaf97ca4220292ebb036
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x209036b5ad310823f026663bc208f4c1d8e910823b650a3d18208e680968c108237e1cacbdc208d8a7ecdbc0823478b77904208cb37fcc700823129d1009c208be30a9e510822df5081764208b19194c81) 36 0
theorem valid : Taxed nds9 207 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_10_3
def ndt0 : Trial := ⟨1500,25,10,8,[]⟩
namespace Pour10_10_3Last
def home : List (List Window) := [[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,207,3520,8240,2869616692,1,1⟩],[⟨2,135,5360,5360,3226383440,1,1⟩,⟨136,207,5400,8240,4017570882,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,207,7760,8240,5173826795,1,1⟩]] ++ arcRows 207 86 3 0x8f9f6480c2b823e5c78b8de108f8eebad317c23e1b345565408f7ec27e26b023ddb2ffb7e408f6ee9ae976023d905afd10308f5c6c29841c23d535780b7f08f4d53f9605423d179a2c0bb08f3e8daac58c23cdd25b87a008d3019ea4910234a3fcd10f908d21f960cf282346c2211aa608d142cb3537023435980607e08d06b482a718234006128a6008cf9916b22c0233cc7fe16fd08cecc4044a3c23399f6842b708ae04ce05f0822b68c74e9d108ad42c8bde6c22b38f46650c08ac8638ce72c22b0a7fd5f9408abcf26281e022add6b8a4e708ab1d983c64422ab1b94e51508aa7195ed5e022a876ac6d5a08a9cb257a3c422a5e816d2af08a92a4c67e7422a270c1516108a8510bfb63c22a01d22500f0887bee685580221ddf98910908873247b1e1c221bb82d67ac0886ab3130d342219a6e4c734088629a33c91c2217abbc4bd00885ad9c563182215c6aa101208853718f36802213f79b44380884c6131b7d022123e727b3e08845a81f00b822109b05a03a0883f4591e020220f0d1b8558088359a132d58220cb60e5034088302aa4dc40220b6448b2fb0882b0b7950e8220a2659e24b088263aa4cdc42088fbb801d808221b5befa6c2087e3b762f50821d79cd00742086dd84ce57082198329f0242085e81f7db108215cd6e7ee020849dd5514f08210df890c782083d53ddcd90820dd6ca05702083190659bb0820afbecdbd82082674e6a3f0820846e1ea182201bdec7616
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndt0 207 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_10_3Last
def nr78 : LastTax := ⟨ndt0,207,91,Pour10_10_3Last.valid,by decide +kernel⟩
def nr77 : GardenThird := ⟨nds9,207,91,Pour10_10_3.valid,nr78,21329044054320396,by decide +kernel⟩
def ndt2 : Trial := ⟨2360,21,7,8,[13, 9, 4]⟩
namespace Pour10_11_3
def home : List (List Window) := [[⟨14,54,520,2120,1018295091,4,1⟩,⟨55,206,2160,8200,3592163543,1,1⟩],[⟨10,100,360,3960,1946556053,4,1⟩,⟨101,206,4000,8200,5024985928,1,1⟩],[⟨5,44,165,1720,1950078687,4,1⟩,⟨45,206,1760,8200,6462590790,1,1⟩],[⟨2,134,231,5320,4193905228,4,1⟩,⟨135,206,5360,8200,7911820792,1,1⟩]] ++ arcRows 206 85 4 0x236af07c95eb08da37bf439ac2366d26230ef08d932ac6548c2362c7f0c29808d832894c174235ed154449608d703ae8acc4235a23c049ae08d60f71e05b423565cd4ea5b08d5203b624ec2352aa164f0e08d436150618c234f0babaca108d351086f51c22cb81bae51208b2711ee9c7422c80c686dee08b19661629bc22c4abd732d108b0c0d86058022c16028733c08aff08bf9be022be297b9b2508af2583cb2d022bb07ee154c08ae5fc6ea5a422b7fb9b166808ad9f5bd819822b5049b5ff108ace4486fe5422b22304f93108ac2e91d4c6c222f56eadd0b088b7e3c5b324222ca05c9a9c088ad34b6f5a82229ff65e69a088a2dc17765c2227740e1b040889436c436c02223dd1638d70888ac729ece422218bcd220808881ac744ac4221f4fb8c39f08878e678d1c4221d28cae59b0887074ef3da0221b16ed585008868576d2a8022191a00c95f088608d6111e8221731db6c1308859160c8c1c22155e47709208851f07dc44422139f0145df0884b1b8811382211f3b5a3ba0884495bbaafc220f40d0b9be0883a1b7a3568220dd18782fe0883482e91c74208c7463f3f10822f31bfe580208b28c804850822a254f9c9c2089edf97f47082255a727ca42088c31ef62a08220cd7fead82087a73cd5ca0821c7a41415c20869932c2c30821665b8554c20852386c81208212c187f7d020843fcee08c0820f466745182083658c51570880bedb3458422029011c277
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x209032785ca40823ef1a64ce4208f47fb0ee70823b54b74c2c208e6402af8e08237d1e8fa90208d8694e26a08234694b0980208cafb3c8c4082311ade7f38208bdf5daec40822de6945bb8208b158cb06a) 36 0
theorem valid : Taxed ndt2 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_11_3
def ndt3 : Trial := ⟨1500,26,10,8,[]⟩
namespace Pour10_11_3Last
def home : List (List Window) := [[⟨1,95,3760,3760,1080009096,4,1⟩,⟨96,206,3800,8200,2862640784,1,1⟩],[⟨2,139,5520,5520,3274210750,1,1⟩,⟨140,206,5560,8200,4007772716,1,1⟩],[⟨2,199,7920,7920,5071413613,5,1⟩,⟨200,206,7960,8200,5161130730,1,1⟩]] ++ arcRows 206 86 3 0x8f9d58e329e423e5479159f608f8cf755d41423e1390b092b08f7ce4dfde6823dd3e62150208d6d223ca57423d8975fd35c08f5abd93bd1c23d4cc7476b008f4bba4fd03823d115c8e41308d3d0862d55c234d7388c80408d2ea879b5bc2349e5dee7b208d209b3da4d423466cf5143108d12e153e8a0234308f41b5108d057b5d97c8233fba03b5b408cf869f74b84233c804a719308aebadb8c34422b95bed999608adf4734771022b64d11170008ad336f715b022b353d74e4d08ac77d86ea3822b07060f51b08abc1b63247822ada2cce00e08ab11102fe2c22aaeb37c71408aa65ed4b5dc22a849bbfe0c08a9c053c56b022a5be711f5c08a92049242a422a24b21725608a84803e5244221ffa7932eb0887b697fa89c221dbfc50e0708872aaa68d04221b9b0e58dd0886a43ce039422198c5908660886234f9ba58221793a2bb250885a7e11ce542215b0e18f81088531eddaf0c2213e402bc590884c16fdf3bc22122ce8dfed0884565e4efdc22108b69f7b30883f0acdcefc220eff4cf2bf0883568ca06f8220caa85f7aa0882fff8bfc78220b5a3cd3a90882ae6143f98220a1dab87d0082261a7882a02088f448a683082219a527ef42087dd691eaa0821d62aa47c82086d83a943b082196fdeef442085e3bd6b3908215bd8e8ea420849a7fd53608210d39624702083d29431bb0820dcd5a0c2c208316f300d80820af4af82f4208265bee2a308208419419582201bcd1dd41
def far : List (List Window) := arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid : Taxed ndt3 206 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_11_3Last
def nr8b : LastTax := ⟨ndt3,206,91,Pour10_11_3Last.valid,by decide +kernel⟩
def nr8a : GardenThird := ⟨ndt2,206,91,Pour10_11_3.valid,nr8b,17912934333468480,by decide +kernel⟩
def ndt4 : Trial := ⟨2350,22,7,8,[12, 8, 3]⟩
namespace Pour10_12_3
def home : List (List Window) := [[⟨13,53,480,2080,1006536933,4,1⟩,⟨54,205,2120,8160,3575808040,1,1⟩],[⟨9,96,320,3800,1902858207,4,1⟩,⟨97,205,3840,8160,5002117661,1,1⟩],[⟨4,43,165,1680,1923475958,4,1⟩,⟨44,205,1720,8160,6433186194,1,1⟩],[⟨2,159,231,6320,4566575662,4,1⟩,⟨160,205,6360,8160,7875822652,1,1⟩]] ++ arcRows 205 85 4 0x236a634d898408da153012d2423664b0ef5ca08d9118fc93c823624656648708d812d68bf18235e554ff0fc08d6e59ecb27c2359ae3166f008d5f2b8099a02355ec8c86fa08d504cee45bc23523ef23ac808d41bed58e4c234ea589d73908b3381d12ce422cb20795e5108b2596765e9022c7afe565c108b17fd54768822c453f0f98f08b0ab6f45fd422c10cbd7a1e08afdc3d80b5822bdda6a74ef08af12479c6d422babd15773308ae4d94b799422b7b4d9d93b08ad8e2b5c20822b4c1d0819308acd4116ef9c22b1e40f9e6d088c1f4c1d2c8222f1baa53d3088b6fdfc5ca8222c68b05cc3088ac5cfe061c2229cb2d9d1a088a211edf5ac22274329a1eb088937f27cde82223b0bbb4ac0888a1bd31a54222162747e27088810ce723e4221f2943261708878523a78fc221d0519bb930886feb860270221af5e25eb908867d860af302218fb7e173608860183a7828221715c37e7608858aa56a9502215447d38e7088518dc55ebc221387683a600884ac15c27bc2211de31d2c00884443adc7c8220f2e8fddb108839d6106028220dc10d17c00823444669294208c6596f6570822ef9c2711c208b1b90656d08229f3791f542089e2404858082252e698b182088b8ce72d708220a6f0791820879e40c0690821c58dd5eb4208691787530082164b7f940420851d84472508212ab9dff4020843ad8fd020820f3495a090208361968e0a0880bdfccbb0022028d1503eb
def far : List (List Window) := arcBlanks 114 (arcRows 114 13 36 0x2090124879c60823e752a05d0208f29e75dab0823ae08069e0208e47f590b00823765a18ee8208d6c78ff2c08234049e5160208c977417a808230bd78f790208bc8e579510822d9023dabc208b00c79a14) 36 0
theorem valid : Taxed ndt4 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_12_3
def ndt5 : Trial := ⟨1500,24,10,8,[]⟩
namespace Pour10_12_3Last
def home : List (List Window) := [[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,205,3160,8160,2855647919,1,1⟩],[⟨2,130,5160,5160,3165598836,1,1⟩,⟨131,205,5200,8160,3997951085,1,1⟩],[⟨2,190,7560,7560,4953795057,5,1⟩,⟨191,205,7600,8160,5148404948,1,1⟩]] ++ arcRows 205 86 3 0x8f9b4d4198cc23e4c79640df08f8b02fb3f8023e0bed0041e08f7b073f086823dcc9c3e1c108f6b5ac8b8dc23d8290f648708f590efc6e4c23d463708de908f4a20a5236423d0b1eecbd808f3b831a20c423cd14b5e0ad08f2d3708a4b023498bf0a63f08d1f3d1a32c8234617c9011108d1195f45c642342b867d12b08d0442387e90233f6df4e02d08cf7428373f8233c3896cc0a08cea976d387423391872ede408cde41887b7422b60dad3c3308ad241621df022b31868275c08ac69780981422b038c46f9a08abb4463418c22ad6ee0f2e308ab0488176cc22aabada713208aa5a44993f822a81ccb452c08a9b581fbcfc22a594cb0ed508a91645c680422a22581303808a83efbb3850229fd7cf9d7908a7ae494edd0221d9ff0fc0a0887230cf90bc221b7deea32408869d4862cd4221971cc89b608861cfbc78d822177b8850d70885a225a9ea422159b181b0708852cc2823142213d06926220884bccc5c1a422121b5e1c120884523a6096c22107bcd0d2c0883ed00484bc220ef17d060508835377c1a48220c9efc63260882fd46e0574220b502fa55e0882ac0a9d0e0220a14fbce8108825fa46a2742088ecd7e0ac082217ee049c42087d719697e0821d4b81c85c2086d2eee96a082195c8e373c2085df59eff808215ada9182420849729256208210c79e94982083cfe968c60820dc3e5d5a0208314dea98d0820aed6e7d982082642e8578082083c4351242201bbb6a034
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndt5 205 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_12_3Last
def nr8d : LastTax := ⟨ndt5,205,91,Pour10_12_3Last.valid,by decide +kernel⟩
def nr8c : GardenThird := ⟨ndt4,205,91,Pour10_12_3.valid,nr8d,14496824612616564,by decide +kernel⟩
def ndt6 : Trial := ⟨2341,23,7,8,[11, 7, 2]⟩
namespace Pour10_13_3
def home : List (List Window) := [[⟨12,51,440,2000,985164330,4,1⟩,⟨52,204,2040,8120,3560211085,1,1⟩],[⟨8,91,280,3600,1848663546,4,1⟩,⟨92,204,3640,8120,4980307487,1,1⟩],[⟨3,42,165,1640,1897100734,4,1⟩,⟨43,204,1680,8120,6405136175,1,1⟩],[⟨2,182,231,7240,4884006093,4,1⟩,⟨183,204,7280,8120,7841472465,1,1⟩]] ++ arcRows 204 85 4 0x2369d72a3a2f08d9f2e39fa482365c4c5e67e08d8f0b5848342361c5c4912a08d7f365b8cb0235dda52767308d6c7cf45dec235939a2902608d5d63dfd5e423557d42675308d4e9a1bc98c2351d4ca8f8e08d4020488d0c22ce40627cc708b31f70155cc22cac0304fe308b241edbdc5422c75458bd7708b169867ef9022c3fcfef08c08b09642ef71822c0ba4468d008afc82b361cc22bd8c48d38c08aeff46ffde422ba7329de6a08ae3b9d7364422b76f03032708ad7d352315822b47fed4af308acc413fcc202231a5ff0839088c103f36ba8222ee14b8531088b61bb39e44222c31e2a56d088ab88b884d8222997d07854088a14b29fad42227131cba1208892cab28cb02223852934e90888973950c50222139e029c20888070637844221f038de70508877c0f55728221ce224bd740886f6504a83c221ad58f1718088675c2994ec2218ddae4f5a0885fa5d57b602216fa595f0908858414d3f8c22152b5b57c3088512da2d17c22137071aacf0884a69addae82211c94a389608843f4038c58220f1cd650e90883992b75aa4220db113a8000823407da9cdc208c5744287a0822ec39f67ec208b0ecbabd008229c35edeac2089d6f228b30822503fc8f582088aee0b0e20822081da92f42087959e8d250821c38ce790820868a0ea25b08216325a26dc208517c213ce0821296a2a63420843619feb10820f238c18cc20835dcdda5c0880bd28632f022028a3b0472
def far : List (List Window) := arcBlanks 114 (arcRows 114 13 36 0x20900e0a87a70823e64679248208f25c450f80823ad02b6c40208e43ee5de70823755bdfc84208d688eac9e08233f53067e8208c93a7bdf608230ae853ec8208bc53843ce0822d81af2598208afd3ac6e9) 36 0
theorem valid : Taxed ndt6 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_13_3
def ndt7 : Trial := ⟨1500,25,10,8,[]⟩
namespace Pour10_13_3Last
def home : List (List Window) := [[⟨1,88,3480,3480,1039060369,4,1⟩,⟨89,204,3520,8120,2848637971,1,1⟩],[⟨2,135,5360,5360,3226383440,1,1⟩,⟨136,204,5400,8120,3988105816,1,1⟩],[⟨2,194,7720,7720,5006394770,4,1⟩,⟨195,204,7760,8120,5135649227,1,1⟩]] ++ arcRows 204 86 3 0x8f99419c003023e4479a3f3008f890e9d678023e04494447108f79299b9afc23dc55251bff08f699352ca1823d7babe82d908f57606391ec23d3fa6c4ff108f4886f955ac23d04e14772c08f39fdd0a4f023ccb5e2d10908d2bc5971418234932024c4608d1ddef678002345c29ce11708d104a94ae44234267db81fb08d0309135b48233f21e609c608cf61b0f9c14233bf0e3266108ce98121a9c42338d4f83f9a08add3bdc6bf022b5ce49595008ad14bccf69022b2dcf8f00008ac5b179ef9822b00127ceb208aba6d62d75022ad3af4dcdd08aaf7fff2d8c22aa8a7ce2ae08aa4e9bd6cc422a7efda41c208a9aab01d25022a56b249fe108a90c424e92c22a1ffe089be08a835f3662b8229fb5258e2d0887a5fa81e6c221d801c594408871b6f62174221b60ce446e08869653b80182219573f48cb088616a7bfab02217636d0a4308859c69fc8f82215854dafbf08852796e867c2213bcce7e6c0884b82891474221209d22c4a08844e1623f7022106c2edd0f0883e9535f2b0220ee3abbb6508835062959f4220c93718f430882fa94ae964220b4621249c0882a9b39f6a0220a0c4ab2d208825da0f1f042088e565acc50822163684cb82087d0c83ff30821d345374702086cda1ca86082194937baf02085daf508c3082159dbe0f38208493d13f3208210bba252ec2083cd3d7fa20820dba6d5908208312c951d80820ae629c46c2082629d511a0820836ef8bb82201ba9abdb4
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndt7 204 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_13_3Last
def nr8f : LastTax := ⟨ndt7,204,91,Pour10_13_3Last.valid,by decide +kernel⟩
def nr8e : GardenThird := ⟨ndt6,204,91,Pour10_13_3.valid,nr8f,14277084360632125,by decide +kernel⟩
def ndt8 : Trial := ⟨2332,24,7,8,[10, 6]⟩
namespace Pour10_14_3
def home : List (List Window) := [[⟨11,49,400,1920,963472320,4,1⟩,⟨50,203,1960,8080,3544613090,1,1⟩],[⟨7,85,240,3360,1782698866,4,1⟩,⟨86,203,3400,8080,4958495883,1,1⟩],[⟨2,41,165,1600,1870533818,4,1⟩,⟨42,203,1640,8080,6377084351,1,1⟩]] ++ arcRows 203 86 3 0x8da52c12d3682367425a9e5e08d94f9eb92d023633f6b2c3008d8514c423a4235f4fd1fe5f08d757d4dfc38235aa7fda03f08d631449bfb82356e70e928d08d5437dcafcc235339d14cbf08b45aa87c70422cfa06e035208b376ce9527022cc1b0ba2df08b297f9a526822c8a9cfb8b008b1be32e15d822c54cde57b008b0e9831c5f022c20459f92608b019f2bdfa022bed063588e08af4f89b981422bbb11949c808ae8a4f828cc22b8a69888b108adca4afff3822b5b0fb811908ad0f827cb9422b2d05a0dd7088c59fb96930223004c92d84088ba9bb29a64222d4e5aab3a088afec539090222aad1cb95a088a591cd3824222821197c290889b8c3f3ef02224858f50e10888d665ad034222232d5bf1708884452f54f0221ff4f7f3290887b77629f6c221dcbec0cf308872fcbef9e8221bb7a0d2040886ad4ef34c42219b7fc9b7808862ff7a0d182217ccdc1a4d0885b7bbce4402215f610eda10885448e5b5f02214336006920884d65ec3d942212847fd64d08846d18a3f642210e91644540883c2c72d728220e53d785c70823684689e84208cf2d398220823123c51ffc208ba35f04320822c081b77d4208a64d1129e082272e8fce9820893663cf1c0822293cb63942088173115170821e33f10f582087062fcf070821a0a92e86c2085864d1bb00821447ff39442084a069c1e708210c56bbf8c2083c4a094d00820d681461b82082f14fddca0880a2913687022022230066a
def far : List (List Window) := arcBlanks 113 (arcRows 113 13 36 0x208fee5394ac0823de9c91e50208f082692030823a5dc62adc208e2854157e08236eb3b8400208d4ee2646908233923b73e0208c7bd44b660823052c9c4c0208baf28cdc40822d2cda6e00208ae8dacc99) 36 0
theorem valid : Taxed ndt8 203 91 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_14_3
def nr8g : GardenThird := ⟨ndt8,203,91,Pour10_14_3.valid,na0e,7664605170912732,by decide +kernel⟩
def ndt9 : Trial := ⟨2362,15,8,8,[15, 10, 4]⟩
namespace Pour10_5_4
def home : List (List Window) := [[⟨16,42,600,1640,896421563,4,1⟩,⟨43,212,1680,8440,3645888582,1,1⟩],[⟨11,75,400,2960,1684244692,4,1⟩,⟨76,212,3000,8440,5100255264,1,1⟩],[⟨5,37,165,1440,1787225344,4,1⟩,⟨38,212,1480,8440,6559727914,1,1⟩],[⟨2,132,231,5240,4163656222,4,1⟩,⟨133,212,5280,8440,8031354810,1,1⟩]] ++ arcRows 212 84 4 0x8faf7daeaab823e9c18e288708f9ea33f2e5423e59536098c08d8e1b19204823617d85dc5208f7a96aac41823dcaac8836108f6ad46e220023d8c4a8c92708d5b65d4ed882354f385c1e008d4c4b7cad442351378631a608d3d85fde544234d90cf906d08d2f15ebb7702349ff85f05208d20fbd37528234683cbdff008d13383c1fa422c31dc2480e08b05cba5d43422bfcd8843e608af8b689216022bc933af32608aebf95640e822b96ef544a708adf9474321422b660cfb89a08ad3883faf8022b368e018d008ac7d509f9ec22b08739256c08abc7b17711c22adbbea342508ab17a9df2ac22ab06febfd1088a6d3c2f5402228687de5be08897cd43d8082224b9d074690888e1742f2c82222575112c108884b941472822200acce4dc0887bb312fb88221dd435520308873046e1978221bb373b00d0886aace611d42219a8680ec508862abe68ebc2217b2e7d4390885b00ad7edc2215d2bc24cf08853aa444630221407a0127f0884ca77803802212513e8fb808845f6d0e058220f8f88460a0883b438c4f18220e1705e02c08835877ba7d4220cb15acf05088301591caf8208b5de4e3ec0822aeb0d09c0208a1be4a5090822604affe142088ea7a09b2082215eb49e082087c8a152bc0821cf4c01aac2086b5302e1408216c42d04b0208538e5e671082130e809b202084510744820820f839650302203730263c70880c1c872ef822029a0cc69e
def far : List (List Window) := arcBlanks 118 (arcRows 118 13 35 0x20900cb24f660823e552c3d18208f1f960f7f0823aae503318208e39458d670823722ab7b40208d59c412eb08233b243f58c208c811130b7082305d0fecd8208baf2863c80822d22f49a74208ae400b1b3) 35 0
theorem valid : Taxed ndt9 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_5_4
def ndu0 : Trial := ⟨1500,20,11,8,[]⟩
namespace Pour10_5_4Last
def home : List (List Window) := [[⟨1,100,3960,3960,1108335902,4,1⟩,⟨101,212,4000,8440,2904246135,1,1⟩],[⟨2,146,5800,5800,3356294034,1,1⟩,⟨147,212,5840,8440,4066215656,1,1⟩],[⟨2,209,8320,8320,5199130641,5,1⟩,⟨210,212,8360,8440,5236868897,1,1⟩]] ++ arcRows 212 85 3 0x24684761974d09198b13366802464165e6de009188167088cc23dffa0bb8af08f77cecb9c88245b2d395bbb09164d50033e02457428531860915554390e0823d36ce0afb208f46280754d423cfac77052808f375116091023cc0172807508f28d00c91a023c86bfc830e08f1aa58e843c2344ec3d723c08d0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ce5693ac98c2337c96793f208cd8f8711f082334b870eb5808acce1a6015c22b1be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f08a7e86d5c80c229e7eb1fc8b08a75857eb2b4221c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20220920d005e7082223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far : List (List Window) := arcBlanks 115 (arcRows 115 19 28 0x208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0822268af292c2088432d26e30821fb7b3903020879a690ea10821d227d2a542086f88ccc89) 28 0
theorem valid : Taxed ndu0 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_5_4Last
def nr8i : LastTax := ⟨ndu0,212,90,Pour10_5_4Last.valid,by decide +kernel⟩
def nr8h : GardenThird := ⟨ndt9,212,90,Pour10_5_4.valid,nr8i,21329044054320396,by decide +kernel⟩
def ndu1 : Trial := ⟨2324,16,8,8,[14, 9, 3]⟩
namespace Pour10_6_4
def home : List (List Window) := [[⟨15,41,560,1600,878516398,4,1⟩,⟨42,211,1640,8400,3608698046,1,1⟩],[⟨10,73,360,2880,1648396948,4,1⟩,⟨74,211,2920,8400,5048326523,1,1⟩],[⟨4,36,165,1400,1748809081,4,1⟩,⟨37,211,1440,8400,6493123586,1,1⟩],[⟨2,151,231,6000,4424587739,4,1⟩,⟨152,211,6040,8400,7950105900,1,1⟩]] ++ arcRows 211 84 4 0x8facdf20c44823e91cec999e08f9c1c9ee09c23e4f67f097e08d8babdfe9f82360e497e7a908f7848b3c83423dc1a13aba008f689c9d7e642358396d1e5d08d5943a7970c23546da2a07608d4a3e7095302350b6db369408d3b8d920550234d153c9c7508d2d31a01fa8234988eb2bb808d1f2b295bdc23461209beb808b117ab5f37422c2b0b98ed208b0420c750c022bf651a0d4f08af71dd7669c22bc2f48b62708aea7257ed7422b90f60db8008ade1eb1813822b6057b68c508ad223429aa822b311ae9be408ac6805e5e6c22b0340db32008abb364b3a7822ad6ca88d7908ab0454149dc222abb8b3b8a088a5ad687548222820bd7e3f08896c010101c2224783f47e00888d17d3f59422221924816a08883c73324fc221fcfec5b4e0887ace051c94221d9c891cea088722c039060221b7ee5119c08869e0c5f498221976e155b808861ebbc558c2217845474260885a4c29678c2215a708cf6c08853011bba602213debad1560884c0965ff3022122b16dd7308845639654e0220f6edc97ec0883ac5c57ce0220df8caecce08835135ed330220c95848b690882faaf22c44208b4468fa090822a89c4bf30208a04ba7a7f08225aca012fc2088d59abc2a082210fc4e44c2087b607a7c10821caedece942086a4d874de082168c7a381020852c007beb08212df06bef42084462f8c5a0820f5c5209f422036a37f8bf0880bfd786fc822029332a125
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 35 0x208fe0f152a20823daaf7c534208ef638243e0823a0d82de9c208e123841b8082368afc80a0208d34f5759d08233236c9ba8208c5e6fd8300822fd6cba760208b8ea375670822ca50128a4208ac587e9bf) 35 0
theorem valid : Taxed ndu1 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_6_4
def ndu2 : Trial := ⟨1500,18,11,8,[]⟩
namespace Pour10_6_4Last
def home : List (List Window) := [[⟨1,86,3400,3400,1027062072,4,1⟩,⟨87,211,3440,8400,2897353194,1,1⟩],[⟨2,137,5440,5440,3250383720,1,1⟩,⟨138,211,5480,8400,4056532288,1,1⟩],[⟨2,200,7960,7960,5084322439,4,1⟩,⟨201,211,8000,8400,5224318200,1,1⟩]] ++ arcRows 211 85 3 0x24e7c76bac1b09196bceb6ce024639c2790f20918638de7a10245f8570c90409176076324cc24dabeeb7c10091632671c1582456d9832ee309153ba94d1e424530907f07009144a2c311a4244f4da503ed08f35dfa7d04823cba784cb0f08f2771eabf2423c816d0b95308f195a2fb9b023c49bb144e308f0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008cd802dd37f823347d02226208ccbfba19da02331866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018229e5ee12a5c08a750bb5c970229c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30220919678b7b088222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndu2 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_6_4Last
def nr8k : LastTax := ⟨ndu2,211,90,Pour10_6_4Last.valid,by decide +kernel⟩
def nr8j : GardenThird := ⟨ndu1,211,90,Pour10_6_4.valid,nr8k,17912934333468480,by decide +kernel⟩
def ndu3 : Trial := ⟨2286,17,8,8,[13, 8, 2]⟩
namespace Pour10_7_4
def home : List (List Window) := [[⟨14,40,520,1560,860405686,4,1⟩,⟨41,210,1600,8360,3570616915,1,1⟩],[⟨9,70,320,2760,1600632426,4,1⟩,⟨71,210,2800,8360,4995155925,1,1⟩],[⟨3,35,165,1360,1709956228,4,1⟩,⟨36,210,1400,8360,6424930424,1,1⟩],[⟨2,169,231,6720,8268301144,4,1⟩,⟨170,210,6760,8360,7866925776,1,1⟩]] ++ arcRows 210 84 4 0x8faa4047122823e878384b8d08f9995b45c90236457b5ab3f08d893c5defec23604b97ed3608f75f66e889823db884c584c08d66608746782357ad21265108d571d3d70c42353e6b1660f08d482d308c64235035245e2b08d3990fb343c234c98a00fb508d2b4932bd4c234911491d7a08d1d5666cc5c23459f42af6108b0fb920dad022c242ae515008b0271e3a81822befbabccc708af5812a945822bbca58fc5e08ae8e768e09422b8aed1981c08adca508d01422b5a92ef97808ad0ba6aa5b422b2b987d5a308ac527e3772422afdfefec7108ab9edbbcf2422ad1c77aa0608aaf0c2e165c222a6f2bb8fe088a48364b9742227d81482a108895af75d758222435d62dc50888c150c2f402221da23867908882d1dab7d4221f943b24dc08879e5bc6100221d6410372d08871506ea5d8221b498e05da08869118d1d9c22194496c20e08861288c59ac2217550224aa0885994b3fa0c22157a9bd848088525517e3d02213b521a9400884b689086d82212044177b908844cdb22660220f4d9a39550883a45b05868220dd9ffa37b088349d0e3220220c7924dd580882f3e3ba38c208b2a6b2e590822a2684f8d02089ed169f430822552bad05c2088c04aa11708220bf24cef42087a306cb570821c67750f0420869423e26608216538975b820851ed0a17d08212ae78077020843b18008e0820f3424a2d420836138f6c70880bddaea62022028f61da69
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 35 0x208fcf1593000823d646afe7c208ee4ce89e108239c8c71f14208e014519750823648239b34208d247d5cbc08232e289aa0c208c4e77bec70822f97f31228208b7f309ff50822c6848abec208ab69ff1d8) 35 0
theorem valid : Taxed ndu3 210 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_7_4
def ndu4 : Trial := ⟨1500,19,11,8,[]⟩
namespace Pour10_7_4Last
def home : List (List Window) := [[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,210,3720,8360,2890443897,1,1⟩],[⟨2,142,5640,5640,3309634627,1,1⟩,⟨143,210,5680,8360,4046826291,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,210,8160,8360,5211738851,1,1⟩]] ++ arcRows 210 85 3 0x24674774ebe709194c8a07604246321f00909091845b4a0b60245f10d5531008f743ff8d5a8245a509d33160916177e1e22c24567080de180915220ef8cac2452a52ef9b608f431d7e178823ceeed2ddaf08f346e39225c23cb4d96ff2208f2613c8a9c823c7c1a4e3ca08f180ed0cff823c44b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ce35de3a3c823374aa0337908cd70d4924f8233441934a4708ccb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10229e3f0fd1cb08a7491ea99f4229c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94220911fdb79b0882207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndu4 210 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_7_4Last
def nr8m : LastTax := ⟨ndu4,210,90,Pour10_7_4Last.valid,by decide +kernel⟩
def nr8l : GardenThird := ⟨ndu3,210,90,Pour10_7_4.valid,nr8m,14496824612616564,by decide +kernel⟩
def ndu5 : Trial := ⟨2248,18,8,8,[12, 7]⟩
namespace Pour10_8_4
def home : List (List Window) := [[⟨13,40,480,1560,853239046,4,1⟩,⟨41,209,1600,8320,3532411397,1,1⟩],[⟨8,67,280,2640,1552585742,4,1⟩,⟨68,209,2680,8320,4941812181,1,1⟩],[⟨2,34,165,1320,1671039470,4,1⟩,⟨35,209,1360,8320,6356516515,1,1⟩],[⟨2,187,231,7440,8631998973,4,1⟩,⟨188,209,7480,8320,7783478702,1,1⟩]] ++ arcRows 209 84 4 0x8fa7a1202c3c23e7d370e51e08d970e7e40582363b8d9971408d86cc91d5e4235fb285968708f73a3e2290023daf673644308d64242b20b4235720c3d60208d54f68e6e3023535faf13c608d461bac98f0234fb35ca65a08d3794214adc234c1bf2d44b08d296082f6502348999689b408d1b81626dc822c52c6b3c2f08b0df74a6b1422c1d492ca4e08b00c2bf035822be922d55ec08af3e43d048c22bb6559186708ae75c3938ec22b84e322fcf08adb2b1f8bcc22b54cd263dc08acf51520af822b26150e13808ac3cf27be2c22af8bc1e99308ab8a4eb4e2422accc36768208aadd2d97298222a22bbcd16088a3591f1e1422278f5aff73088949e9e27682223f35da4b60888b120664c422219b12f79208881dc43ac50221f587a329f08878fd3463bc221d2b876c20088707499d230221b1426eafa088684213b8342219123bf6e608860651b33cc2217259f78d908858dcfcd9f022154e1e660708851a8d1f00422138b77f05a0884ac778b1c42211dd5b781508844378b95fc220f2c49459008839c560ece8220dbb25d0de088342683a47c220c5cb6c8990822ed14bedf0208b105f3a9708229c30d404c2089d564fc2008224f89f67b82088aaed455a082206e51069420878ff961b40821c1fdac92820868363a685082161a7083c82085119739af082127dc5465c20842ff809b90820f0bd81d6020835832dc4c0880bbdcb626822028876a457
def far : List (List Window) := arcBlanks 116 (arcRows 116 14 34 0x823e8b1e664c208f2e026ddc0823aeb9ce2c0208e4976dffc0823766c85100208d6b994e1608233fcb32e78208c946c8dba08230ad6154b8208bc3ef9f950822d78c690c0208afa1d50900822a5ec51468208a2f5e0378) 34 0
theorem valid : Taxed ndu5 209 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_8_4
def ndu6 : Trial := ⟨1500,23,11,8,[]⟩
namespace Pour10_8_4Last
def home : List (List Window) := [[⟨1,119,4720,4720,2163597981,1,1⟩,⟨120,209,4760,8320,2883518127,1,1⟩],[⟨2,202,8040,8040,3968343656,4,1⟩,⟨203,209,8080,8320,4037097501,1,1⟩],[⟨2,209,8320,8320,5199130641,4,1⟩]] ++ arcRows 209 85 3 0x23e6c77d539708f92d45276c423e2a7b7d3a808f827db333ec23de9c3954e208f72788ca85823d9e24e7f4908f5fc950912823d6077e3e0708f5087493a9423d24155cab908f41983863ec23ce900091ea08d32fcc9fda8234af3a91c5c08d24b5a650a423476c79024708d16c371c6a82343fa98dc3808d0926cca88423409e30313108cfbe052d044233d5765617508ceef09b4cec233a265d8d7108ae25837f52422b70b3c77f308ad617b4e57422b4062462d308aca2f97e60c22b11735e4de08abea05fb33c22ae3e8fb7c708ab36a83229022ab7c4e7c5a08aa88e701d9c22a8d08c730e08a9e0c8a692822a63b61267808a93e52a2eb022a2bbffeb4308a8631bd724022a0627327740887cf8339fd0221e1f3df12f08874181d1d1c221bf26998b80886b9194dbe82219dbfa0e6b08863649e75a02217dbecea870885b9121e7282215f23840d00885416e6673022141ec935400884cf58c2930221261824583088462c84d8682210ba39395d0883fbb0a90f4220f28b4aaed08835fc975b68220ccd1b5ab50883080c78c70220b785c92760882b563392dc220a37b288c2088267aecdcfc20890a9286f508221ec86fbb02087f04fa6a50821da80153942086e814fda708219a9aefff02085f0df74bd08215ed1dfc902084a47cb8ad08210f7610c602083da8de2d60820de99d62a020831d2a18410820b0a5ca51820826a6aff40082085174bbec2201c01fbff0
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndu6 209 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_8_4Last
def nr8o : LastTax := ⟨ndu6,209,90,Pour10_8_4Last.valid,by decide +kernel⟩
def nr8n : GardenThird := ⟨ndu5,209,90,Pour10_8_4.valid,nr8o,11080714891764648,by decide +kernel⟩
def ndu7 : Trial := ⟨2210,19,8,8,[11, 6]⟩
namespace Pour10_9_4
def home : List (List Window) := [[⟨12,39,440,1520,835331814,4,1⟩,⟨40,208,1560,8280,3494865750,1,1⟩],[⟨7,62,240,2440,1480615091,4,1⟩,⟨63,208,2480,8280,4889389119,1,1⟩],[⟨2,65,165,2560,2299749963,4,1⟩,⟨66,208,2600,8280,6289281950,1,1⟩],[⟨2,204,4175,8120,7588149510,1,1⟩,⟨205,208,8160,8280,7701467636,1,1⟩]] ++ arcRows 208 84 4 0x8fa501aaa15023e72e960ad308d9486fb2120236319ea730108d845c7a36b0235f19608af308f71551cc8b8235a658b6a7a08d61eb8fb8f423569555e53108d52d39993ec2352d99a70a008d440ddbdf90234f3280d6a008d359af3503c234ba02fa20508d277b77707c234822cc06de08d19affa3ac822c4ba79c6f208b0c3907a30422c1675b11d808aff17250cfc22be29905fe808af24ad0acc022bb0138473f08ae5d480cd2c22b7ee6f49b908ad9b4a2f85022b4f14f9ad908acdeb9afc8422b209f0dc1108ac279c1c86022af3867cdfa08ab75f64165422ac7cc5f470088ac9cc0dfe82229d7192b7c088a232078f102227476b2a650889390ba06742223b1a0339a0888a11e5911422215cb9bd2108880e9820f74221f1d6c931d0887817714abc221cf3adaf220886f9b7842dc221adf6a519c08867753acd902218e086d3b80885fa43680bc2216f6dd49430885827bcd15c2215223beccc08850feec503c2213626350a60884a28a8f0b42211b704504c08843a3934a64220f0b73e8c20883946f38ba0220d9cc1530508833b1c14b98220c40b75f550822e6608f5e0208af6badf9108229612525842089be13747f082249ff4d388208895e81e1b082201ecda65020877d3bde520821bd96eea8c208672eaa02308215e24af690208504968880082124de483b42084250848450820ee43afd3c20834f542ebf0880b9e73e5c4220281a9d7b4
def far : List (List Window) := arcBlanks 116 (arcRows 116 14 34 0x823e450e6a5c208f1cb584200823aa7499f28208e389b354e0823724429c94208d5b33401608233bc0d2248208c8480cbf2082306eae5640208bb4832db30822d3c1b5968208aeb3587da0822a2437b554208a288e610b) 34 0
theorem valid : Taxed ndu7 208 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_9_4
def nr8p : GardenThird := ⟨ndu7,208,90,Pour10_9_4.valid,na0e,7664605170912732,by decide +kernel⟩
def ndt1 : Trial := ⟨2172,20,8,8,[10, 5]⟩
namespace Pour10_10_4
def home : List (List Window) := [[⟨11,37,400,1440,806151200,4,1⟩,⟨38,207,1480,8240,3456403948,1,1⟩],[⟨6,56,200,2200,1394235965,4,1⟩,⟨57,207,2240,8240,4835688662,1,1⟩],[⟨2,87,165,3440,2641855778,4,1⟩,⟨88,207,3480,8240,6220413318,1,1⟩]] ++ arcRows 207 85 3 0x23e898793daf08d9a269d7b6c23647fca62b208d89eb9f8af023607b0568fa08d7a00a1be2423dbc07ffb7508d674e3aa0cc2357eba962e908d5823556cb023542b17aeac08d4949d5a28823507ef3813a08d3ac25b73a4234ce7644bbe08d2c8d82228023496490387d08d1eabdfa5bc22c5f69c11ca08b111e043c6022c29dab250108b03e479f08c22bf59df20c708af6ffc4062822bc2b57edde08aea705e51e422b91233819808ade36bc74b022b60e8da8d508ad25348f6fc22b3207fca4c08ac6c6643e4822b048209ea108abb9063567022ad8583dc8508ab0b18e8764222ad8b9d6db088a62a1fae50222841cf0a840889bfa404fe822249fd95fd00888dbc21434c2222439872070888476261bb4221ffcdaf0760887b862e9764221dcb9a2cda08872ec1245b8221bafc85cbc0886aa78a2d8c2219a94f830008862b82c1bb82217b8102c230885b1d6530c42215dbdff75108853d67395f022141487e6760884ce25f436c221261c27011088463ff1c4ac2210c3394ebe0883ba814c754220e318b48d308835f7273d8c220cceb0182d0823090af6770208b7e2914340822b7247d218208a3f4eb9bd08226991661142089115a9e2d0822201be5f802087f363f5e10821da852d0082086e45c4286082198849c66420856a37deab08213dd25ff8820848739eb7608210675c06902083aeeb9cc80820d18fde8002202df970c0508809eacc5fc4220214a7f681
def far : List (List Window) := arcBlanks 115 (arcRows 115 14 34 0x823d937dc25c208ef1874f4108239ff55fb90208e0fcaff580823685a26e74208d34aee76d082332678f274208c6036b8620822fe1e0e1a8208b926257d10822cb7d1afac208acb2d80ec08229a8315970208a0a8f5b70) 34 0
theorem valid : Taxed ndt1 207 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour10_10_4
def nr79 : GardenThird := ⟨ndt1,207,90,Pour10_10_4.valid,na0e,4248495450060816,by decide +kernel⟩
def nr76 : ℕ → ℕ → GardenThird
  | 10, 3 => nr77
  | 11, 3 => nr8a
  | 12, 3 => nr8c
  | 13, 3 => nr8e
  | 14, 3 => nr8g
  | 5, 4 => nr8h
  | 6, 4 => nr8j
  | 7, 4 => nr8l
  | 8, 4 => nr8n
  | 9, 4 => nr8p
  | 10, 4 => nr79
  | _, _ => tinyGardenThird
theorem nma0 : GardenFour 10 4 := by
  refine ⟨our10,217,94,27329044054320396,nr76,
    ⟨by decide,by decide,Biv.nw4P⟩,Pour10.valid,?_⟩
  decide +kernel
end Aster71.Tests
namespace Aster71.Biv
def nw4S : List TwinStep := [⟨2027778,13368,6269,10484,52,183,2,1,6915879,2146392431074538⟩,⟨2674290,13560,6764,10658,38,176,1,1,18004264,4668640937195936⟩]
theorem nw4R : Contact.TwinPlan 11 4 9440000000000000 222 92 :=
  twinTest.sound (xs:=nw4S) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our11 : Trial := ⟨2385,11,4,9,[31, 29, 26, 23, 19, 15, 9]⟩
namespace Pour11
def home : List (List Window) := [
  [⟨32,44,1240,1720,919085307,1,1⟩,⟨45,222,1760,8840,3732509045,1,1⟩],
  [⟨30,117,1160,4640,2110453755,1,1⟩,⟨118,222,4680,8840,5221618385,1,1⟩],
  [⟨27,67,1040,2640,2048857001,1,1⟩,⟨68,222,2680,8840,6716364058,1,1⟩],
  [⟨24,60,920,2360,2371305998,1,1⟩,⟨61,222,2400,8840,8224128996,1,1⟩],
  [⟨20,29,760,1120,1946603447,1,1⟩,⟨30,222,1160,8840,9750146344,1,1⟩],
  [⟨16,63,600,2480,3329760849,1,1⟩,⟨64,222,2520,8840,11298851099,1,1⟩],
  [⟨10,35,429,1360,3316873814,1,1⟩,⟨36,222,1400,8840,12874270435,1,1⟩],
  [⟨4,38,495,1480,6927053908,1,1⟩,⟨39,222,1520,8840,14480161517,1,1⟩],
  [⟨4,148,561,5880,15338045545,4,1⟩,⟨149,222,5920,8840,16120066137,1,1⟩],
  [⟨4,202,627,8040,19938687998,4,1⟩,⟨203,222,8080,8840,17797333934,1,1⟩],
  [⟨5,222,693,8840,23008449705,4,4⟩],
  [⟨5,222,759,8840,25085057647,4,4⟩],
  [⟨5,222,825,8840,29594011980,4,1⟩],
  [⟨6,222,891,8840,31949059078,4,1⟩],
  [⟨6,222,957,8840,34365556624,4,1⟩],
  [⟨6,222,1023,8840,36846348556,4,1⟩],
  [⟨7,222,1089,8840,39394097358,4,1⟩],
  [⟨7,222,1155,8840,42011289357,4,1⟩],
  [⟨7,222,1221,8840,44700240658,4,1⟩],
  [⟨8,222,1287,8840,47463103627,4,1⟩],
  [⟨8,222,1353,8840,50301873788,4,1⟩],
  [⟨8,222,1419,8840,53218397038,4,1⟩],
  [⟨9,222,1485,8840,56214377027,4,1⟩],
  [⟨9,222,1551,8840,59291382640,4,1⟩],
  [⟨9,222,1617,8840,62450855462,4,1⟩],
  [⟨10,222,1683,8840,65694117150,4,1⟩],
  [⟨10,222,1749,8840,69022376664,4,1⟩],
  [⟨10,222,1815,8840,77584304779,4,1⟩],
  [⟨11,222,1881,8840,81278871742,4,1⟩],
  [⟨11,222,1947,8840,85063767443,4,1⟩],
  [⟨11,222,2013,8840,88939910689,4,1⟩],
  [⟨12,222,2079,8840,92908136145,4,1⟩],
  [⟨12,222,2145,8840,96969199811,4,1⟩],
  [⟨12,222,2211,8840,101123784215,4,1⟩],
  [⟨13,222,2277,8840,105372503333,4,1⟩],
  [⟨13,222,2343,8840,109715907211,4,1⟩],
  [⟨13,222,2409,8840,114154486326,4,1⟩],
  [⟨14,222,2475,8840,118688675665,4,1⟩],
  [⟨14,222,2541,8840,123318858546,4,1⟩],
  [⟨14,222,2607,8840,128045370191,5,1⟩],
  [⟨15,222,2673,8840,132868501050,5,1⟩],
  [⟨15,222,8840,8840,116868407776,1,1⟩],
  [⟨15,222,8840,8840,121123754077,1,1⟩],
  [⟨16,222,8840,8840,125461586748,1,1⟩],
  [⟨16,222,8840,8840,129882024764,1,1⟩],
  [⟨16,222,8840,8840,134385160545,1,1⟩],
  [⟨17,222,8840,8840,138971061764,1,1⟩],
  [⟨17,222,8840,8840,143639773031,1,1⟩],
  [⟨17,222,8840,8840,152946562310,1,1⟩],
  [⟨18,222,8840,8840,157898628112,1,1⟩],
  [⟨18,222,8840,8840,162935081529,1,1⟩],
  [⟨18,222,8840,8840,168055901444,1,1⟩],
  [⟨19,222,8840,8840,173261049419,1,1⟩],
  [⟨19,222,8840,8840,178550470798,1,1⟩],
  [⟨19,222,8840,8840,183924095725,1,1⟩],
  [⟨20,222,8840,8840,189381840085,1,1⟩],
  [⟨20,222,8840,8840,194923606382,1,1⟩],
  [⟨20,222,8840,8840,200553154947,1,1⟩],
  [⟨21,222,8840,8840,206266789931,1,1⟩],
  [⟨21,222,8840,8840,212064183705,1,1⟩],
  [⟨21,222,8840,8840,217945191506,1,1⟩],
  [⟨22,222,8840,8840,223909658726,1,1⟩],
  [⟨22,222,8840,8840,229957421469,1,1⟩],
  [⟨22,222,8840,8840,236088307053,1,1⟩],
  [⟨23,222,8840,8840,242302134494,1,1⟩],
  [⟨23,222,8840,8840,248598714937,1,1⟩],
  [⟨23,222,8840,8840,254977852066,1,1⟩],
  [⟨24,222,8840,8840,261439342480,1,1⟩],
  [⟨24,222,8840,8840,267982976047,1,1⟩],
  [⟨24,222,8840,8840,274608536225,1,1⟩],
  [⟨25,222,8840,8840,281315800365,1,1⟩],
  [⟨25,222,8840,8840,288104539994,1,1⟩],
  [⟨25,222,8840,8840,294974521070,1,1⟩],
  [⟨26,222,8840,8840,301925504229,1,1⟩],
  [⟨26,222,8840,8840,308957245005,1,1⟩],
  [⟨26,222,8840,8840,316069494041,1,1⟩],
  [⟨27,222,8840,8840,323261997285,1,1⟩],
  [⟨27,222,8840,8840,330534496165,1,1⟩],
  [⟨27,222,8840,8840,337886727762,1,1⟩],
  [⟨28,222,8840,8840,345318424962,1,1⟩],
  [⟨28,222,8840,8840,352829316604,1,1⟩],
  [⟨28,222,8840,8840,360419127613,1,1⟩],
  [⟨29,222,8840,8840,371659640127,1,1⟩],
  [⟨29,222,8840,8840,379467684961,1,1⟩],
  [⟨29,222,8840,8840,387354359275,1,1⟩],
  [⟨30,222,8840,8840,395319372716,1,1⟩],
  [⟨30,222,8840,8840,403362431484,1,1⟩],
  [⟨30,222,8840,8840,411483238415,1,1⟩],
  [⟨31,222,8840,8840,419681493067,1,1⟩],
  [⟨31,222,8840,8840,427956891805,1,1⟩],
  [⟨31,222,8840,8840,436309127864,9,1⟩]]
def far : List (List Window) := arcBlanks 120 (arcRows 120 9 35 0x208e67910f3608237d4d6acf8220d84988bc30883456e5cde0220ca897e33508830f4cc5b4c220bd38a01e90882dae6d3184220b05654ee4) 35 0
theorem valid : Trimmed our11 222 92 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour11
def ndu8 : Trial := ⟨2384,21,7,9,[13, 9, 4]⟩
namespace Pour11_10_3
def home : List (List Window) := [[⟨14,52,520,2040,1000421271,1,1⟩,⟨53,212,2080,8440,3646324273,1,1⟩],[⟨10,96,360,3800,1909666150,1,1⟩,⟨97,212,3840,8440,5100841231,1,1⟩],[⟨5,41,165,1600,1884428846,1,1⟩,⟨42,212,1640,8440,6560433225,1,1⟩],[⟨2,133,231,5280,4183897555,4,1⟩,⟨134,212,5320,8440,8032137809,1,1⟩]] ++ arcRows 212 84 4 0x8dafda01155c2369d88f26ca08d9efef3d8682365ac0f268108d8e762c6c3c23619436263f08d7a86888b94235ca6c3af3d08d6ac469ec0c2358c0ab8f8c08d5b55ef8df02354ef905a2108d4c3bb70b3c23513398d82608d3d7658fd2c234d8cea871708b2f06689ccc22c9fba97f2208b20ec7354e422c67ff8558508b132900426822c319f7fa4c08b05bc8fa13022bfc9c790ae08af8a79a213822bc8f84411b08aebea9020f022b96b49040c08adf85d8c7fc22b65d2e644408ad37a9709d8223365bfd0a7088c7c9a9b8ec223084a79f03088bc71e4b318222db9e0a399088b1737d37c8222b05763071088a6ce9815402228676f377408897c7c374ac2224b8aab8570888e138e14d42222569a819308884b73a097c22200a7dec370887bb29aad9c221dd4462b4f0887305653474221bb3dc5dd60886aaf2c2e902219a9205a6308862af5a5d582217b3e74c060885b052cc0fc2215d3fa1b2208853afabcd10221409139ddb0884cada3b3b8221252de8c9508845fd9bbd04220f90c15e330883b48b90c70208e1860d54c082358d1d3b00208cb2ce496c082301b8296ec208b5f67709e0822af12725b4208a1d6cc7dd082260acd899c2088ebfe55720822164b02ea82087ca1887ed0821cfa7544b42086b691609e08216c3d33734208538da0a9c082130e73a25c2084510ac6b00820f83b864a82083730e51740820c1cbeb74022029d12cea5
def far : List (List Window) := arcBlanks 115 (arcRows 115 13 36 0x209033d895770823ef759d62c208f4973e55a0823b5ac794c8208e659141ed08237d84a4ad4208d8836369b082346ff14878208cb164cc7f0823121bd341c208be11b38180822ded9eb0a0208b17537e95) 36 0
theorem valid : Taxed ndu8 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_10_3
def ndu9 : Trial := ⟨1500,26,10,9,[]⟩
namespace Pour11_10_3Last
def home : List (List Window) := [[⟨1,95,3760,3760,1080009096,4,1⟩,⟨96,212,3800,8440,2904246135,1,1⟩],[⟨2,139,5520,5520,3274210750,1,1⟩,⟨140,212,5560,8440,4066215656,1,1⟩],[⟨2,198,7880,7880,5058473464,4,1⟩,⟨199,212,7920,8440,5236868897,1,1⟩]] ++ arcRows 212 85 3 0x23e84761974d08f98b133668023e4165e6de008f88167088cc23dffa0bb8af08f77cecb9c8823db2d395bbb08f64d50033e023d74285318608f5554390e0823d36ce0afb208f46280754d423cfac77052808d3751160910234c0172807508d28d00c91a023486bfc830e08d1aa58e843c2344ec3d723c08d0cd23b63ac2341825ca54608cff56ae5234233e2e80504808cf2337db580233af0cd6b2d08ae5693ac98c22b7c96793f208ad8f8711f0822b4b870eb5808acce1a6015c22b1be09eae108ac12557bf3822aeda5132bd08ab5c3fccfc822ac0d634e0208aaabe02cd2c22a9575a6b2608aa013cd3b7822a6b84e065208a95c5b4113022a32cdb09e508a87e32dbf0822a0ca69094f0887e86d5c80c221e7eb1fc8b08875857eb2b4221c49bf308f0886cdf436540221a2b9492e40886494276c502218242fb7a20885ca412ada022163386aa5d088550ecc31cc221459867f170884dd3f3d55c22129611966f08846f2faaad82210e8fd86b9088406b19d1a8220f52109a4408836903b1300220cefa5faca0883101d6b4b0220b9670e6160882bc6240f60220a51ad915508826db306f20208920d005e7082223e8962d02088032992390821ded25cae02086f7e2c8e408219e34cf7bc2085fdf52256082161c7cf2282084ae6f0fa3082111b0314282083e27dc5230820e05bb77ac20832358730e0820b1fe977b820826f0fc4f508208613b42cc2201c367fd02
def far : List (List Window) := arcBlanks 112 (arcRows 112 19 28 0x208d5a2bcd6908233bd66a574208c8631ab30082307ad620ec208bb8e6c4f40822d531ac908208af2566a980822a465b3b90208a3288833d0822754afad582089798126b4082247e20327c2088c74027ce08221c2a2c74020881bc08e230821f22191420208776f7fe060821c9c4de8782086d8d60db8) 28 0
theorem valid : Taxed ndu9 212 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_10_3Last
def nr8s : LastTax := ⟨ndu9,212,90,Pour11_10_3Last.valid,by decide +kernel⟩
def nr8r : GardenThird := ⟨ndu8,212,90,Pour11_10_3.valid,nr8s,17912934333468480,by decide +kernel⟩
def ndv1 : Trial := ⟨2374,22,7,9,[12, 8, 3]⟩
namespace Pour11_11_3
def home : List (List Window) := [[⟨13,51,480,2000,988517673,1,1⟩,⟨52,211,2040,8400,3630042763,1,1⟩],[⟨9,92,320,3640,1865191273,1,1⟩,⟨93,211,3680,8400,5078075976,1,1⟩],[⟨4,40,165,1560,1857147721,1,1⟩,⟨41,211,1600,8400,6531160344,1,1⟩],[⟨2,158,231,6280,4558424040,4,1⟩,⟨159,211,6320,8400,7996299785,1,1⟩]] ++ arcRows 211 84 4 0x8dadb12e2300236951434d9208d9ced452d6423652a7af94908d8c7b16f98423611836f10708d78a591de74235c3135bd7108d68f8ced4c8235850636c0608d599f2771742354846bed5508d4a9939c8382350cd7628f408d3be79eebf822cd2ba7bad508b2d8aea8fe822c99f24d9cb08b1f83aa99fc22c628103a0e08b11d266a40822c2c68aeb2d08b04779f693422bf7ab4309108af773ce1c1422bc44a953d708aeac763a20822b924856fd208ade72c7af0822361a66229f088d27780c600223326e067c2088c6d5a413c82230497c121f088bb8c6d79e4222d82487bb5088b09c12e884222ad1512476088a604b9ed202228369d302408897106e001422248c61913e0888d687b412822222d52828e0888417ee13ec221fe41844aa0887b1e9adb80221db0a4507f088727c37f338221b92e0138c0886a3059394c22198aabbd2a088623a6ae944221797dcdd310885a99abb19c2215ba3cceee088534d25f1482213f186ebf00884c53a80d1422123d66834108845abbbd2ac220f7e8b042a0823b03782248208e07f05cf0082354ec159c0208ca40aac3c0822fe3a97874208b52389ab30822abf7295c0208a11bbbcba08225dee401bc2088e1b55930082213e3d835c2087c1234c820821cd92b62302086aedd36d008216a9b551e4208532ddcd3508212f8a0e15820844c1a393d0820f71fa30dc20836f1cee660820c0ee7b63c22029a167dda
def far : List (List Window) := arcBlanks 114 (arcRows 114 13 36 0x209013b4edfc0823e7b0cf1cc208f2b6baba60823ae6bd1248208e498edcfe082376c2c5510208d6e2455f1082340b6b3544208c992e6cd508230c47b9950208bcaaba92e0822d974f7d4c208b02966a1a) 36 0
theorem valid : Taxed ndv1 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_11_3
def ndv2 : Trial := ⟨1500,24,10,9,[]⟩
namespace Pour11_11_3Last
def home : List (List Window) := [[⟨1,79,3120,3120,983920748,4,1⟩,⟨80,211,3160,8400,2897353194,1,1⟩],[⟨2,129,5120,5120,3153303391,1,1⟩,⟨130,211,5160,8400,4056532288,1,1⟩],[⟨2,189,7520,7520,4940561774,4,1⟩,⟨190,211,7560,8400,5224318200,1,1⟩]] ++ arcRows 211 85 3 0x23e7c76bac1b08f96bceb6ce023e39c2790f208f8638de7a1023df8570c90408f76076324cc245abeeb7c1008f632671c15823d6d9832ee308f53ba94d1e423d30907f07008f44a2c311a423cf4da503ed08f35dfa7d04823cba784cb0f08d2771eabf24234816d0b95308d195a2fb9b023449bb144e308d0b991683e82341364dd4b708cfe2f3a7c88233de6ccab7408cf11d3240e8233aad52ce5508ce4638f3fd823378a03e77008ad802dd37f822b47d02226208acbfba19da022b1866e024708ac04e5ae36422aea6662fa908ab4fb7f9f4c22abdd073cb308aaa037d855822a92a6b5db608a9f66b82e9822a68eaa138208a952587a1ec22a3073d07b708a8752b497a822a0a7c22f7908a7e01f70018221e5ee12a5c088750bb5c970221c2ca346420886c700bdd10221a110c7172088642efccb0422180c1a41300885c48707fc822161dc2c38408854bc2e122c221445f311720884d89d57a4c2212848d94e608846b0d7fbf02210d967f43a08840306f08a8220f444893c7088365f090b30220ce4239cdc08830d6d6809c220b8c6b5ed50882ba0d903e8220a4905dd5c08826bb1f3e30208919678b7b082222338bac42087fce24f8f0821dd61f2c1c2086f29f916708219d01dcc102085f999edaa082160cb7efb02084ab1f6fdf082110f26e1bc2083dfd98cf40820dfc60312420832149f4c40820b18be124020826d845137082085bfbf3542201c2508752
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndv2 211 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_11_3Last
def nr8v : LastTax := ⟨ndv2,211,90,Pour11_11_3Last.valid,by decide +kernel⟩
def nr8u : GardenThird := ⟨ndv1,211,90,Pour11_11_3.valid,nr8v,14496824612616564,by decide +kernel⟩
def ndv4 : Trial := ⟨2365,23,7,9,[11, 7, 2]⟩
namespace Pour11_12_3
def home : List (List Window) := [[⟨12,49,440,1920,966775415,1,1⟩,⟨50,210,1960,8360,3614524626,1,1⟩],[⟨8,87,280,3440,1809908154,1,1⟩,⟨88,210,3480,8360,5056375482,1,1⟩],[⟨3,39,165,1520,1830048853,1,1⟩,⟨40,210,1560,8360,6503250475,1,1⟩],[⟨2,181,231,7200,4877285875,4,1⟩,⟨182,210,7240,8360,7962119818,1,1⟩]] ++ arcRows 210 84 4 0x8dab8c8569c02368cb013bf408d9adfba76bc2364a9eefab508d8a841ef79c23609d3e418008d76c89e9acc235bbca7ce4a08d673130582c2357e1198ed008d57ec54daf023541a43f89908d48faaaaccc2350684e10a208b3a5ccb561422cccb5d903208b2c134aff5022c94396cb7908b1e1eb8043022c5d11c943f08b107f9a756822c2741017f808b03367386a422bf2c90b87c08af643bce59422bbfabbde9108ae9a7e7f61822b8deacc53408add635cef302235d8992b26088d17800ae302232e8e51c98088c5e5290a1822300f31ab37088baaa74ab64222d4b8e584e088afc81a2520222a9e06ce16088a53e3fb498222806a25e22088965c3e5034222460e01f0e0888cc080191c222204ce961b088837baacb64221fbe72d1650887a8d93bd24221d8dbe8a2e08871f5f25abc221b729b767f08869b45bb74822196cea180308861c83d6dbc22177c805c750885a30d7be6c2215a1280ac108852ed36d5d02213da9cf8410884bfc2b2c742212288b02d2082455c40f610220f6cdc44a30823ac0494f18208df801380f08235125d83a4208c95c1a1cf0822fadac644c208b457d16390822a8f7c008c208a06763b4f08225b49842242088d7cf94570822119463e682087b88869b00821cb93852542086a779fb370821690ac0d6020852d222ed408212e3bdfb3c20844760dc690820f6105364c20836b58dd000820c01b1a8842202973d3f37
def far : List (List Window) := arcBlanks 114 (arcRows 114 13 36 0x20900f7dc4d80823e6a65651c208f274f48fe0823ad6827c84208e458e33a6082375c62a478208d6a406a5a08233fc169fb0208c9568559308230b5a09dd4208bc7048f490822d88f2e544208aff0f8937) 36 0
theorem valid : Taxed ndv4 210 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_12_3
def ndv5 : Trial := ⟨1500,25,10,9,[]⟩
namespace Pour11_12_3Last
def home : List (List Window) := [[⟨1,87,3440,3440,1033078575,4,1⟩,⟨88,210,3480,8360,2890443897,1,1⟩],[⟨2,134,5320,5320,3214317119,1,1⟩,⟨135,210,5360,8360,4046826291,1,1⟩],[⟨2,194,7720,7720,5006394770,5,1⟩,⟨195,210,7760,8360,5211738851,1,1⟩]] ++ arcRows 210 85 3 0x23e74774ebe708f94c8a0760423e321f0090908f845b4a0b6023df10d5531008f743ff8d5a823da509d331608f6177e1e22c23d67080de1808f5220ef8cac23d2a52ef9b608f431d7e178823ceeed2ddaf08d346e39225c234b4d96ff2208d2613c8a9c82347c1a4e3ca08d180ed0cff823444b2512e708d0a5ff19ae82340ea3f035c08cfd07c6a68c233d9f19068308cf006e6c8b8233a69d82f1908ae35de3a3c822b74aa0337908ad70d4924f822b441934a4708acb159cea3422b14ed2006308abf775d8a9c22ae727b06d708ab43301bbb022abacaaf70b08aa948f74be022a8fd7c0b4f08a9eb9a1e9d422a66505c94308a948559ad6822a2e19ea89008a86c239d52022a0851ae4a908a7d7d164a10221e3f0fd1cb0887491ea99f4221c0f86bef30886c00d1b2002219f6839b5908863c9cf26842217f403fda00885beccaebb4221607fdf68e08854698c27b42214325ea4780884d3fb2ef9c221273087af8088466eb0ba1c2210c9d130e20883ff5bf4cfc220f367f4529088362dd27cc8220cd8a0133808830abd1777c220b826499610882b7b88decc220a405cdb9b088269b08bc94208911fdb79b0822207e29cc82087f699acca0821dbf1308a02086ed5af95f08219bce928382085f53d5f7508215fceda1a42084a7cea90a082110346379c2083dd3442420820df300d78c20831f3a81cc0820b118f23ac20826bf80fd40820856b9c8302201c1387359
def far : List (List Window) := arcBlanks 113 (arcRows 113 19 28 0x208d7310a2ac082341d0a43e8208c9d2472c508230d2dfe33c208bcdfea2e30822da3e6f480208b05aa5d100822a90457a24208a442f605408227981302442089899198e808224bb56e98c2088d5d0a91408221fa065d98208828e761290821f54021928208782cb25490821cc913d5442086e36b400c) 28 0
theorem valid : Taxed ndv5 210 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_12_3Last
def nr8y : LastTax := ⟨ndv5,210,90,Pour11_12_3Last.valid,by decide +kernel⟩
def nr8x : GardenThird := ⟨ndv4,210,90,Pour11_12_3.valid,nr8y,11080714891764648,by decide +kernel⟩
def ndv6 : Trial := ⟨2355,24,7,9,[10, 6]⟩
namespace Pour11_13_3
def home : List (List Window) := [[⟨11,48,400,1880,954663156,1,1⟩,⟨49,209,1920,8320,3598242362,1,1⟩],[⟨7,81,240,3200,1742116336,1,1⟩,⟨82,209,3240,8320,5033609198,1,1⟩],[⟨2,38,165,1480,1802346915,1,1⟩,⟨39,209,1520,8320,6473976304,1,1⟩],[⟨2,203,231,8080,5161968998,4,1⟩,⟨204,209,8120,8320,7926280260,1,1⟩]] ++ arcRows 209 84 4 0x8da963a15750236843b1599708d98cdfc97ec236428573a2308d8888fc13cc2360213be4a508d74e79bde3c235b471708d608d65658aaa38235770cef17408d5635837e2c2353af1d637a08d4758255fac22d0022982d408b38ce0a52cc22cc6a1927c108b2a97c6fc3822c8e710c59208b1cb5ea34ac22c579334d8208b0f28fc8b8822c220a20cf408b01f17fb58c22bedd7c866508af50fede4ac22bbafe0442c08ae884b9054c22b897e8a40708adc5049dc3c223595e4d9dd088d074e8efbc2232aa056035088c4f122400c222fd405de80088b9c4fc9544222d13f600fe088aef0af3474222a69e1a020088a474611b5c2227d5d03f9f08895a4e88ad422243496e7d10888c156d12fc2221db868d8108882dc5eb9d0221f980d24fd08879f993de94221d6a1cada0088716cc516a8221b519f2c38088693588c3c422194e757b6608861534dfbd822176075ede708859c556ae502215876abdc1088528ab0f3d02213c31043ec0884ba22f785820921312f51b082450a60f5e0208f5aa5e5810823a7b084c84208de790b89708234d40181fc208c86fdfb8d0822f75d31de0208b384e35760822a5dc7421c2089fac523de0822588ae86b02088cd868ab608220f2d35c342087af9320500821c97ee379820869fc5c36308216768df68820852725e54808212cdeb0b1c2084427043ae0820f4f46d7dc2083676770060820bf3da833822029440e64f
def far : List (List Window) := arcBlanks 113 (arcRows 113 13 36 0x208fef5a63620823dee199cd0208f094756730823a62791410208e298c13df08236f045bb60208d502eca4c08233979182c0208c7d322ffb08230585fdbe0208bb095326a0822d32a46868208aea529db9) 36 0
theorem valid : Taxed ndv6 209 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_13_3
def nr8z : GardenThird := ⟨ndv6,209,90,Pour11_13_3.valid,na0e,7664605170912732,by decide +kernel⟩
def ndv7 : Trial := ⟨2346,25,7,9,[9, 5]⟩
namespace Pour11_14_3
def home : List (List Window) := [[⟨10,45,360,1760,922039140,1,1⟩,⟨46,208,1800,8280,3582722875,1,1⟩],[⟨6,74,200,2920,1661235044,1,1⟩,⟨75,208,2960,8280,5011906853,1,1⟩],[⟨2,76,165,3000,2553337315,1,1⟩,⟨77,208,3040,8280,6446064105,1,1⟩]] ++ arcRows 208 85 3 0x2369cfba1a7008d9ef5ade3f02365b018e4b208d8e9f1f82c02361a47ddfcb08b7e99011098235cc2a7580b08d6b4a19e9682358e778991908d5c060b332c235520aa1b3508b4d13cddaf822d16e63bdce08b3e73fee85022cdd0cc1fca08b302736338422ca4808882808b222e06015022c6d43ccb0608b1488fa8eb822c3758b2a6508b0738998aac22c02c14320b08afa3d617a9822bcf7f68da508aed97c9062422b9d94ed85508ae1483e26802236d0403c72088d5505e45202233dd59efa4088c9b027621c2231002999fe088be66ed303c222e38c0cd65088b374eeff0c222b872d8428088a8da5cdaa42228eb79a9fb0889e97558a7822253c2e2d7d088902455bcb02222db5c768f08886cc0a7ab022209006db460887dc99ec660221e5a233076088751cdb9f90221c399fdffb0886cc56a3ca4221a2e62cfb808864c2cf524c221838481d3f0885d1465a40022165720a91f08855b957c93022148ab06d180884eb09915d02212d2ac994f08247f8dd98c420912eb975fb0823d23dc5c70208e8df64dce082375e860648208d25e7574908231e2d36ff8208bcff56bf60822cae4a6540208a8b74127f08227bdfe234c20895798976f082230e82ac0820883376eaa30821e9be088e020871dfeaec60821a6189b3e42085976114fc0821485a8c01c2084ae41f33a08210f6db47942083cf9463a10820d8e8d31942082f9a90cc90880a459e639022022a9c6328
def far : List (List Window) := arcBlanks 113 (arcRows 113 13 36 0x208feb229c9e0823ddd6fc3d0208f052a6afc0823a523c830c208e258af56d08236e07a5c1c208d4c4a7c2e08233883b8678208c796bc79b082304983bcfc208bacedd7a20822d2446eb74208ae6cb8af7) 36 0
theorem valid : Taxed ndv7 208 90 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_14_3
def nr8A : GardenThird := ⟨ndv7,208,90,Pour11_14_3.valid,na0e,4248495450060816,by decide +kernel⟩
def ndv8 : Trial := ⟨2377,16,8,9,[14, 9, 3]⟩
namespace Pour11_5_4
def home : List (List Window) := [[⟨15,39,560,1520,862775412,1,1⟩,⟨40,217,1560,8640,3683856163,1,1⟩],[⟨10,68,360,2680,1602241805,1,1⟩,⟨69,217,2720,8640,5153472639,1,1⟩],[⟨4,33,165,1280,1685937512,1,1⟩,⟨34,217,1320,8640,6628466519,1,1⟩],[⟨2,150,231,5960,4441906458,4,1⟩,⟨151,217,6000,8640,8116048200,1,1⟩]] ++ arcRows 217 83 4 0x23ec4170fad608fa869c7b69c23e7f8c339cf08d9771a8d7782363c56c282f08f83055dc05023deb93fb96208f72da22a75023dab937403508d630541a3fc2356ced8fdc308d53875711d82352fa4b6ec308d4460fa64fc234f3bb3ca9a08d3592bdcaf0234b9335e9cc08d271d2dbcb0234800f4285c08d1900d07f3422c4850f439408b0b3e25902422c11fa6324e08afdd5a4fad022bdd0d5f6fe08af0c7be922822ba98b96a4c08ae414d90aa022b77768fd1b08ad7bd50eef022b46d40d28008acbc3a3e0d422b17a4e7d50088c025cca904222e9e5889f4088b4e3ff9770222bd96a41a6088a9fe615a8022292b8a8eb60889aa8bb19202225698dcac208890ba56469c2222f945578a08887266fbe8822209f97bc350887decda99b0221e5c76157f088750d4b94ec221c2fc95bc80886c87547abc221a1971270a088645a5ed3902218194241a50885c85a5c66c22162f05048008855082f141022145a7377500884de0c319fc22129b373109088470de3d0ac220fcd7e3c550883c2c6ddf00220e4da4d8a30883654212348208ce13205ab08230c832147c208b87805a380822b85d06578208a3fcc3c930822689ac2084208909306ff408221cfe7f8c02087e2a2bb5b0821d540c62602086caf0dc4408217086121942085484919690821345c43b3c20845d5be5ab0820faf4936a820837c99d0e10880c3dd28e942202a4213a00
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 35 0x208fef766da50823de4976360208f048159030823a4626c06c208e203f69f908236c28b6778208d42b417e60823359cbf92c208c6bdf268e082300bdf99e0208b9bbc4cf60822cd8ac7b50208ad242d34f) 35 0
theorem valid : Taxed ndv8 217 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_5_4
def ndv9 : Trial := ⟨1500,18,11,9,[]⟩
namespace Pour11_5_4Last
def home : List (List Window) := [[⟨1,85,3360,3360,1021010246,4,1⟩,⟨86,217,3400,8640,2938469533,1,1⟩],[⟨2,137,5440,5440,3250383720,1,1⟩,⟨138,217,5480,8640,4114298638,1,1⟩],[⟨2,200,7960,7960,5084322439,5,1⟩,⟨201,217,8000,8640,5299199702,1,1⟩]] ++ arcRows 217 84 3 0x93a2766fe738246679670d66091916a285bd82462410aca0f09180b3bb395824dd54b8c17f0936d3db3c36824594f8ad0100915d545f31f42455601946810914dc25244a02451868ef1d508f3e88367f8423cdc315c42e08f2fa6b1e2e423ca15d6c81c08f211e66b41423c67efa11a208f12eff33c0c23c2fea6ac6a08d051bf17a2c233f950286c008cf7a2f6c890233c4232589d08cea85936f4823390659860508cddc452234c2335e199fbd708cd15fb76cc02332d41405dd08cc55840efdc22afdde61cc408ab9ae64924022acff2caa5e08aae628f755822aa3801c20208aa37524bccc22a7887ccaae08a98e67c15e022a3e8ebca2c08a8ab5741c1022a177a4dbc308a811f138d60229f1dbe701808a77e64a1670229cdb41d1f108a6f0b32987c221ab032ede9088668dd09ad022189c8f55800885e6e0bef782216a04d0bc508856abab68a42214bb59103e0884f464e6cec2212ed959a8e088483d653118221136d7f7aa088419027570c220f96e5f7ca0883785f2fc20220d2920ac3608831d890f2c4220bc87a544b0882c80508880220a7ce0f772088277b386e8c220945c69d5b08822c6cc844022082279ad520821e5ff5d4f42087121ea1c80821a42e86acc208613a9501d082166b0817542084beec38ce08211560e4ce02083efa313c50820e3447d38020832d92d5230820b438e5628208276bd2fb4082087b4daa242201c8d42add
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndv9 217 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_5_4Last
def nr8C : LastTax := ⟨ndv9,217,89,Pour11_5_4Last.valid,by decide +kernel⟩
def nr8B : GardenThird := ⟨ndv8,217,89,Pour11_5_4.valid,nr8C,17912934333468480,by decide +kernel⟩
def ndw0 : Trial := ⟨2338,17,8,9,[13, 8, 2]⟩
namespace Pour11_6_4
def home : List (List Window) := [[⟨14,39,520,1520,855670091,1,1⟩,⟨40,216,1560,8600,3645068225,1,1⟩],[⟨9,65,320,2560,1553254005,1,1⟩,⟨66,216,2600,8600,5099317311,1,1⟩],[⟨3,32,165,1240,1646222815,1,1⟩,⟨33,216,1280,8600,6559014681,1,1⟩],[⟨2,168,231,6680,4668531838,4,1⟩,⟨169,216,6720,8600,8031339829,1,1⟩]] ++ arcRows 216 83 4 0x23eb9bd31f6408fa5df358ecc2367590fa1b008d94fe7cdc2823632b81715f08f80b35b36d823de2787f7a508f709e465e68235a2cf8b3f508d60df0903c0235647f3200908d5176407d682352789df8e608d426485475c234ebf1eb9af08d33aa6aa5a4234b1b99828908d25487e386423478e30fb9508b173f477ee822c41706334908b098f4746a822c0b638777308afc38f7036022bd6be527f808aef3cc80c1822ba3827825108ae29b22b89c22b71b18648108ad654655a4822b414ce061308aca68e309a022b12582b90b088beda86132c222e4d7a1bf5088b3a8377004222b8c5ddd91088a8d1abbf782228e23593ca08899959fb4d422252684e2f10888fb5117b642222b9a5b7bf088862e9f7178222063494bd10887d022035e0221e2361a833088742f4c63c0221bf9d8c8850886bb5ba02f42219e68f60950886394d73e8c2217e95b708d0885bcbe44a4422160206a2100885459ec60602214304c68dd0884d3dbdc4a4221273d7e2b80884675e0be24220fabc47a780883baa8381e8220e2e66784708835dc0d9044208cc4641a7f0823059cd2dc0208b6d19c4340822b20f94dc8208a27c5ad05082262e4938d42088f384629b082217de6a8d42087cf4d610b0821d0b60a3782086b9eff54508216ce788d1820853adf14f308213145cabf82084521240420820f86647434208373715f120880c1d7527a022029d1b5e0c
def far : List (List Window) := arcBlanks 117 (arcRows 117 13 35 0x208fdd4e86a90823d9cdf30ec208ef2ce34230823a004a28a8208e0f056427082367e9c7e0c208d31f7dea40823317de18b4208c5ba5ba200822fcc076b58208b8c0b01d40822c9afff9f4208ac31f529b) 35 0
theorem valid : Taxed ndw0 216 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_6_4
def ndw1 : Trial := ⟨1500,19,11,9,[]⟩
namespace Pour11_6_4Last
def home : List (List Window) := [[⟨1,93,3680,3680,1068468988,4,1⟩,⟨94,216,3720,8600,2931656652,1,1⟩],[⟨2,141,5600,5600,3297868284,1,1⟩,⟨142,216,5640,8600,4104726034,1,1⟩],[⟨2,204,8120,8120,5135649227,4,1⟩,⟨205,216,8160,8600,5286789233,1,1⟩]] ++ arcRows 216 84 3 0x91a0823640002465ff3363c50918f8ca1ae882461cc725dff0917eec5b950c24dce66cdaa10916b8f2c24f02458e68a44260915bbabfecf02454fc4191460914c3d116eb823d127bda22008f3d16ca78b823cd69287ae108f2e4891513423c9c0ab370f08f1fd3087f2023c62e6dfa8808f11b6ce88b02342b297dfb408d03f47da5f4233f4d4ee27908cf68cab6520233bfeb7c74308ce97fe83dbc2338c6f5fd5a08cdccebf0f682335a62b7bae08cd079b4881c23329c7896e208ac481466d0422afa9fbcf4008ab8e5eabfb822acced194fa08aada80eb8a822aa0b14008d08aa2c8158db022a75eda7cee08a984656f9a022a3c34f87d308a8a2502b1a422a15500226008a809a3e12dc229efdf025cc08a776c8c24d4229cbe28dcfa0886e9c07c870221a95ae345a0886628b4847c2218847dbd840885e127a2d3022168a8d7cc108856591f9d742214a7ca75150884efc4450d82212dc16e5a108847fb58a5582211274829230884155948544220f892427310883754d6e1bc220d1da3fb0108831ada82d54220bbe7ad4b60882c5b1e3dec220a743f9830088275b410fc022093e64b1ed08822ab9669cc20881c391baa0821e490a127420870ce21f1a0821a2fd3e51420860f54afd2082165b5ce8102084bba23860082114a47e8482083ed0417f50820e2b00744420832b8902920820b3c74399820827535a9ad08208761c56002201c7bfbbaa
def far : List (List Window) := arcBlanks 116 (arcRows 116 19 28 0x208dbdb8708e082353bd7c404208ce1f4cb1d08231dada8a3c208c0d3ce9d00822e96237d78208b3f9b8aba0822b6dd6e4b0208a7917fa4a08228620a71142089b9b5a7e30822572c3711820890173aa54082229ff4bf802088504c327c0821fe97c67f02087a633eaa20821d4f20fbe8208703194158) 28 0
theorem valid : Taxed ndw1 216 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_6_4Last
def nr8E : LastTax := ⟨ndw1,216,89,Pour11_6_4Last.valid,by decide +kernel⟩
def nr8D : GardenThird := ⟨ndw0,216,89,Pour11_6_4.valid,nr8E,14496824612616564,by decide +kernel⟩
def ndw2 : Trial := ⟨2299,18,8,9,[12, 7]⟩
namespace Pour11_7_4
def home : List (List Window) := [[⟨13,38,480,1480,837317618,1,1⟩,⟨39,215,1520,8560,3606148527,1,1⟩],[⟨8,62,280,2440,1503920898,1,1⟩,⟨63,215,2480,8560,5044978603,1,1⟩],[⟨2,31,165,1200,1606417096,1,1⟩,⟨32,215,1240,8560,6489329087,1,1⟩],[⟨2,186,231,7400,8704318518,4,1⟩,⟨187,215,7440,8560,7946348833,1,1⟩]] ++ arcRows 215 83 4 0x23eaf62244df08da354581cf02366b949618208d928b06e21423629184612a08f7e61145c1023dd95bf442408d6e6226d0fc2359a0a9754908d5eb88e0d102355c0fcc7a108d4f64e862842351f6e038a208d4067cf559c234e4279874708d31c1d7415c234aa3ed1b7a08d23738eed9823471b5de99308b157d7f144422c3a8ed515108b07e029d32c22c04cbaf78f08afa9c0a06e822bd06e499c608aedb1928b1022b9d785da6308ae1212d5b7022b6beb804ae08ad4eb3a90b022b3bc91c6da08ac9100f325c22b0d126e08908abd8ff3d730222dfc8ae884088b26c2bf100222b3f4091d1088a7a4b239c4222898cf8a07088988244dfcc2224e36c09810888eaf8c9028222279f5f8bb08885368e47c0222026ea8bbf0887c17242f94221dea3cb91508873510ac648221bc3d781140886ae3dc57902219b39cb52608862cf0bb9182217b9638d770885b11de35042215d4f7070f08853ab648ad82214061404e70884c9a72f26822124c672f5308845dd981188220f89fb6e910883b285c0098220e0f18d5340823563bd23dc208ca7870c110822feb2c2420208b52a4482d0822abbe74ca0208a0fb0986f08225d2ad3c102088ddca5ae5082212baeca602087bbeac6420821cc281a3342086a8e2bb750821694658a9020852d6af96908212e2cf0790208446bfb4a00820f5d5ec90420836a416b960820bfcfccb082202960f93be
def far : List (List Window) := arcBlanks 116 (arcRows 116 13 35 0x208fb0b34d460823cef4c457c208ec89b580d082395c33f4a0208de728a6f708235e3bb0f10208d0c5f873e0823285eb9f24208c38409b9e0822f42c05720208b6ac882ff0822c1a231968208aa3ef75dd) 35 0
theorem valid : Taxed ndw2 215 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_7_4
def ndw3 : Trial := ⟨1500,23,11,9,[]⟩
namespace Pour11_7_4Last
def home : List (List Window) := [[⟨1,118,4680,4680,2154418487,1,1⟩,⟨119,215,4720,8560,2924827983,1,1⟩],[⟨2,158,6280,6280,3492594153,1,1⟩,⟨159,215,6320,8560,4095131589,1,1⟩],[⟨2,215,8560,8560,5274351115,4,1⟩]] ++ arcRows 215 84 3 0x8f9e8df9d02423e584ff1ae108f8daf18cad823e157d974ce08f7d24fa397423dc7820919c08f69e0a3328c23d87d896f5e08f5a211fb0b423d49869a84e08f4ab7cfee2c23d0c8ec2fe308f3ba55e0498234d0f3b1c8d08d2cea70811823496b7f9afb08d1e87aa2d142345dde1df1a08d107da9ccb423426689123e08d02cd09d174233f059b3e1708cf5765ffe58233bbb3d33ac08ce87a3cfb0422b887926db408adbd92bd26022b56abced5708acf93b158d822b264dd103408ac3aa4b751022af76115e5a08ab81d70452c22ac9e764e7a08aaced8d193022a9de25fe5d08aa21b0539b422a73537dd0d08a97a6306f9c22a39db2ee1e08a89948fc4c022a1325afec108a801566c798221ede215d0908876f2cc0f18221ca10f54230886e2cda7c7c221a7b28d07e08865c39596d822186c6b64000885db6e53560221674cd14670885606903ccc2214943ae8830884eb2363ef42212ca97274808847b947c48c221117b739b3088411afd0240220f7b611f380883723b67c04220d12262d390883182bad078220bb47a26900882c35e718e8220a6b9cfb11088273b44a020208937017cfe08222905b18dc208815f7399b0821e32190920208707a44b0c0821a1cba224c20860afec44d082164baca4582084b8571cc7082113e7d39302083ea6414480820e21b529a82083297e447a0820b3556b534208273ad5d740820870e840542201c6aab3c7
def far : List (List Window) := arcBlanks 114 (arcRows 114 19 28 0x208d8bf4562f082347ca8ec00208cb415e079082312ae3cb90208be314ed7f0822df4ac5efc208b18fc82640822ada281128208a55d4370b08227db6dcd642089999fcd1a08224f8843d002088e45eb75708222315fc3302088360b8fe00821f85e0315420878e9b7bc80821cf5ce2ec82086edfd7b27) 28 0
theorem valid : Taxed ndw3 215 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_7_4Last
def nr8G : LastTax := ⟨ndw3,215,89,Pour11_7_4Last.valid,by decide +kernel⟩
def nr8F : GardenThird := ⟨ndw2,215,89,Pour11_7_4.valid,nr8G,11080714891764648,by decide +kernel⟩
def ndw4 : Trial := ⟨2261,19,8,9,[11, 6]⟩
namespace Pour11_8_4
def home : List (List Window) := [[⟨12,37,440,1440,819125621,1,1⟩,⟨38,214,1480,8520,3567881181,1,1⟩],[⟨7,58,240,2280,1442007668,1,1⟩,⟨59,214,2320,8520,4991550099,1,1⟩],[⟨2,63,165,2480,2280267165,1,1⟩,⟨64,214,2520,8520,6420809455,1,1⟩],[⟨2,204,4175,8120,7673875986,1,1⟩,⟨205,214,8160,8520,7862777625,1,1⟩]] ++ arcRows 214 83 4 0x236a516ad3e908da0cd5d84c023661a7b1feb08d901b6deff42361f87dd17a08f7c0e87ef7823dd03e54f3408d6c25c2c1f423591449354d08d5c91cf85ac235539f5a64208d4d534d88f823517511e01e08d3e6ad758fc234dc5c3e5d408d2fd9026834234a2c30672f08d219e5ea68022c6a87aa4d708b13bb7608f422c33ac44ff408b0630cbfe1c22bfe32d648608af8fedccbdc22bca1d3fdb808aec261cd2e022b976d4230d08adfa6f7b38422b662478d3c08ad381cf4e6422b36445614e08ac7b6fa9af422b07ce1e05008abc46c44ca8222dac6aee23088b13356ad04222af2ef1dc4088a67ae101a422285031c1a10889771d83b902224a10cf3490888dace7542822223afc3f2308884414d5c10221feb3dd5260887b2ee7f434221db1c594a30887275776b80221b8e7f7dbf0886a149a3d882219814e7a6f088620bc7d5fc22178a0af5ad0885a5a4a80982215a8813ab908852ff386d842213dc6f96b30884bf96bb4e02212258437b008845477948dc220f68acffd30883aa812b110220df03f94a808234ed313384208c8b17bf3b0822f7e3442a0208b389584560822a58617b842089f7fac96508225787ed3302088c867bdc408220dac4470c2087a8d755990821c7ace38202086981c0ac1082165b4360ac2085202efab308212b211216820843b9cd8a20820f3506978020836138757a0820bdd0ea6a422028f21db75
def far : List (List Window) := arcBlanks 116 (arcRows 116 13 35 0x208f9ee104930823ca8e4b30c208eb73adf4e08239179c0788208dd63e44cb08235a10481f8208cfbefd30408232452974e0208c28507fe80822f0406e318208b5b5d3f420822bdd8804ac208a950e9f35) 35 0
theorem valid : Taxed ndw4 214 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_8_4
def nr8H : GardenThird := ⟨ndw4,214,89,Pour11_8_4.valid,na0e,7664605170912732,by decide +kernel⟩
def ndw5 : Trial := ⟨2222,20,8,9,[10, 5]⟩
namespace Pour11_9_4
def home : List (List Window) := [[⟨11,36,400,1400,800729488,1,1⟩,⟨37,213,1440,8480,3528689839,1,1⟩],[⟨6,52,200,2040,1352692158,1,1⟩,⟨53,213,2080,8480,4936833357,1,1⟩],[⟨2,86,165,3400,2645488685,1,1⟩,⟨87,213,3440,8480,6350642042,1,1⟩],[⟨2,213,4355,8480,7777204190,1,1⟩]] ++ arcRows 213 83 4 0x2369ab93630c08d9e41e726c423657a8efbb108d8da761b08c23615e5b7e6c08f79b7a53580235c70f6d15a08d69e510bd00235886d6846a08d5a66cb724c2354b1de314908d4b3d75a5342350f23557f108d3c69aaf170234d480240cc08d2dec01e7042349b369e51b08d1fc50ba49c22c6348fd39908b11f55361b422c2cb9610b808b047d5de58022bf789cf1b808af75da8e7f422bc3bc2f1be08aea96aa587822b915247fec08ade28cf868c22b604dbc53308ad2147c269822b30b00608e08ac65a092d1022b027a717e9088bafaa56b04222d5b59ada5088aff6c270ac222aa5af7da7088a54d5d8bdc222806a911ba088965dfc8be822245dd3b6720888ca6e020382221fb2bbd5c0888348b85eac221faebdecb50887a43667ab0221d787f13a30887196aeb128221b585c39ea088694233ce8c22194e396ac4088614571f950221759f04da0088599fb8a75022157b4e8692088525023a5c82213b213d8750884b55931d402211fdf003a108844aea27fec220f46c4bd3b0883a256e4fd4220dd0d2c32b08234746464b0208c6e1bbbb00822f0f182f3c208b1e01894808229f2d6d5282089dfc7f520082251c6dd4082088b2910b8608220881c78582087955986f30821c3185f4a4208686f57f040821620d92c90208512a6208808212803528cc20843037fd340820f0bbd2e88208357f90cfb0820bbc5ec21822028809d8d3
def far : List (List Window) := arcBlanks 115 (arcRows 115 14 34 0x823dc8bbc498208efebde6c60823a33c713e0208e1ccb81a908236b92f7728208d417362e50823359098210208c6cb8e97a08230135b4414208b9e9ba7c80822ce81ae284208ad717055508229d72d0c50208a1621d6dd) 34 0
theorem valid : Taxed ndw5 213 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_9_4
def nr8I : GardenThird := ⟨ndw5,213,89,Pour11_9_4.valid,na0e,4248495450060816,by decide +kernel⟩
def ndv0 : Trial := ⟨2183,21,8,9,[9, 4]⟩
namespace Pour11_10_4
def home : List (List Window) := [[⟨10,34,360,1320,770778989,1,1⟩,⟨35,212,1360,8440,3489353313,1,1⟩],[⟨5,45,160,1760,1246091001,1,1⟩,⟨46,212,1800,8440,4881914591,1,1⟩],[⟨2,105,165,4160,2900762061,4,1⟩,⟨106,212,4200,8440,6280217181,1,1⟩]] ++ arcRows 212 84 3 0x8da4169f8e482366ed88521808d936a3c8e8c2362ccc1d28308d83109725d023ddd921fe7b08d6f7be3bec02359ea0781ae08d5fe94b65c823560fe00a8908d50aad05a0823524ad3ec5108d41c1119ec0234e9b0a506a08d332ca9666c234b00a920e708d24ee2cb66423477bd4efb208b17062afbb022c40cb0d9a108b09752d8e7822c0b35e64e508afc3bb7212822bd6ffd5a0008aef5a43180022ba42ab965108ae2d144c4d022b72b84d71d08ad6a126824c22b42aa27bd208acaca48a93022b1401b3def08abf4d0058b822ae6c02dcd708ab429960a74222bae79a35c088a961777c10222907e470ca0889ef438d6402225527751e1088906a25ee302222e825230608886ed282230222093f7896f0887dc8b26330221e55e7b7aa08874fc9bb1d4221c2de7b9c80886c889c51d8221a1be158d6088646c48fcbc22181fb4cf400885ca70d4b8022163937479c0885538253d38221468311fa20884e1e95c2042212ac5be95508847592434ac2211056025ae0883c932feb0c220e68a1f8fa08836c555c7b4208cfed56f1308231443d4964208ba7eeb9d00822c0d758a68208a63430b5a082271e15598c20893007ac160822272ac771c20880d4e49a00821e0735001c2086fa016afc08219d705dfa0208579902222082141448e2a02084938bdba808210932576ac2083b893e8420820d3ac591e02082e6e44dd70880a03ad3db022021c805a76
def far : List (List Window) := arcBlanks 115 (arcRows 115 14 34 0x823d7f032b58208eec89a39e08239ebe1d40c208e0b0e3f4f08236732f381c208d3031b578082331501407c208c5bf7bbe80822fd15f5d34208b8e603e470822ca8411c6c208ac766feff08229998c9a58208a07032e3c) 34 0
theorem valid : Taxed ndv0 212 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_10_4
def nr8t : GardenThird := ⟨ndv0,212,89,Pour11_10_4.valid,tinyLast,0,by decide +kernel⟩
def ndv3 : Trial := ⟨2144,22,8,9,[8, 3]⟩
namespace Pour11_11_4
def home : List (List Window) := [[⟨9,32,320,1240,740481572,1,1⟩,⟨33,211,1280,8400,3449866637,1,1⟩],[⟨4,33,120,1280,1129693057,1,1⟩,⟨34,211,1320,8400,4826786906,1,1⟩],[⟨2,123,165,4880,3114609344,4,1⟩,⟨124,211,4920,8400,6209526115,1,1⟩]] ++ arcRows 211 84 3 0x8da17e9fd74c23664a829b6a08d90e9ece59823622f97515608d80a7715550235d44484cd908d6d33a33eb023595ab8b80808d5db6f4ca58235585fb5aba08d4e8de0e8182351c638c7a608d3fb9079f00234e1b986ac508d31390432d8234a8640745c08d230e6cc9bc22c70655c0a908b1539d2033422c39bfbbb9508b07bbbe7e2822c047543fcb08afa94b64ad422bd087f707008aedc536458422b9df9b8c7d08ae14db355d422b6ccc4bac008ad52e998df022b3d014cd2108ac9684b241c22b0e9a2f9b608abdfb1f3ffc22ae198387d708ab2e76093c8222b5fc76f17088a82d4bb88c2228bc7be5b80889dcd831da822250da1d5ac0888f5ce345042222a680c4e408885ed5af904222055af48670887cd625cff4221e1ae3e1080887416f2d9f0221bf611990f0886baf7e85742219e7235136088639f6220702217edfa76da0885be60e48a822160a6d845b0885482c477b422143c4645160884d748f909c2212833fd6cc08846ba3b58642210df0463740883c0b092190220e47d769d008836471cb83c208ce080da8208230cfc83874208b8c06a4c00822ba2a26754208a49bfea5308226bcc9da04208918e3e3cd082221ad5fca82087f88620550821db8c83a842086e792e7af0821991fe225420856addfef608213ddcba1b4208486ffa638082106542a1442083ae2f2f770820d1584d6e42082dea9421008809e7181bc0220216717c50
def far : List (List Window) := arcBlanks 114 (arcRows 114 14 34 0x823ccbd85370208ec0f60ca408239425d6478208de1db0b0808235d307fb0c208d094cd9ea082327df022d4208c374fbb470822f431f8b24208b6be42e640822c22902044208aa7069142082291c2a7d702089e8aeb810) 34 0
theorem valid : Taxed ndv3 211 89 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour11_11_4
def nr8w : GardenThird := ⟨ndv3,211,89,Pour11_11_4.valid,tinyLast,0,by decide +kernel⟩
def nr8q : ℕ → ℕ → GardenThird
  | 10, 3 => nr8r
  | 11, 3 => nr8u
  | 12, 3 => nr8x
  | 13, 3 => nr8z
  | 14, 3 => nr8A
  | 5, 4 => nr8B
  | 6, 4 => nr8D
  | 7, 4 => nr8F
  | 8, 4 => nr8H
  | 9, 4 => nr8I
  | 10, 4 => nr8t
  | 11, 4 => nr8w
  | _, _ => tinyGardenThird
theorem nma1 : GardenFour 11 4 := by
  refine ⟨our11,222,92,30745153775172312,nr8q,
    ⟨by decide,by decide,Biv.nw4R⟩,Pour11.valid,?_⟩
  decide +kernel
end Aster71.Tests
namespace Aster71.Biv
def nw4U : List TwinStep := [⟨1734915,5609,2789,4574,43,181,4,1,163998,44453781156318⟩,⟨2371178,10947,5821,8689,46,167,2,1,6601508,1232267460413204⟩,⟨2579890,3473,2161,3602,72,76,5,1,20,8376154399332⟩,⟨2852576,6506,4048,6042,77,161,2,1,710752,171035546382788⟩]
theorem nw4T : Contact.TwinPlan 12 4 9440000000000000 195 82 :=
  twinTest.sound (xs:=nw4U) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our12 : Trial := ⟨2634,12,4,10,[30, 28, 25, 22, 18, 13, 8]⟩
namespace Pour12
def home : List (List Window) := [[⟨31,47,1200,1840,1002384183,1,1⟩,⟨48,195,1880,7760,3691378603,1,1⟩],[⟨29,131,1120,5200,2355768648,4,1⟩,⟨132,195,5240,7760,5162838227,1,1⟩],[⟨26,81,1000,3200,2377393632,4,1⟩,⟨82,195,3240,7760,6637757430,1,1⟩],[⟨23,73,880,2880,2760158292,4,1⟩,⟨74,195,2920,7760,8122611442,1,1⟩],[⟨19,39,720,1520,2381957464,4,1⟩,⟨40,195,1560,7760,9621772801,1,1⟩],[⟨14,18,520,680,1871962608,4,1⟩,⟨19,195,720,7760,11090303563,1,1⟩],[⟨9,40,429,1560,3738189588,4,1⟩,⟨41,195,1600,7760,12677107277,1,1⟩],[⟨4,61,495,2400,9222195093,1,1⟩,⟨62,195,2440,7760,14239548170,1,1⟩],[⟨4,173,561,6880,17523395418,4,1⟩,⟨174,195,6920,7760,15829029512,1,1⟩]] ++ arcRows 195 71 9 0x23d4ccc9b22d08f4c1c6fc04023d14615bade08f3e26efd34023cdd21368f508f307c8329ac234a70e8b37a08d231dbe92d8234722ba03fa08d160b306d8c2343e7aa182908d09456025d02340bfd9df0808cfccccd9fb0233dab6850ec08cf0a1f08bfc22baaa72419e08ae4c537a3a422b7bd122bbc08ad93707c64c22b4e35ff44f08acdf7baf75822b21d70a57a08ac3079f350022af6b561ee908ab866f5234022accd1eba8608aae15ee84dc22aa42d4e3c908aa414ac7ae822a7cc7e9fae08a9a633d82e822a43ef7f4c908a8c7285672022a1ff302667088839a8c69f0221fd2f889f50887b10b957c4221dba41e56a08872d4c0759c221bb4f5589c0886ae6357a502219c2f35a44088634487402c2217e412931d0885beefae9642216181e947908854e4a66ea822145ed668840884e246a91a42212b7eafb4a08847acec337c221122fd5d580883cf63dc18c220e88d5b39f0883761204dd8220d2bd54bb4088320daab880220bdef4103c0882cf96ee42c220aa18a4f1008828219b1b1c220972d651c40882382f13adc220851fa3a9f0881f19be8d3c22073dfa1b7c0881ae1d4c1b82205b4ba80b408814f8e538c42204ca2998e1
def far : List (List Window) := arcBlanks 119 (arcRows 119 2 37 0x88325f041ac8220c2cfaa699) 37 0
theorem valid : Trimmed our12 195 82 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour12
def ndw7 : Trial := ⟨2632,23,7,10,[11, 7, 2]⟩
namespace Pour12_11_3
def home : List (List Window) := [[⟨12,48,440,1880,1012989360,4,1⟩,⟨49,184,1920,7320,3584554196,1,1⟩],[⟨8,85,280,3360,1893826936,4,1⟩,⟨86,184,3400,7320,5013292026,1,1⟩],[⟨3,37,165,1440,1886600285,4,1⟩,⟨38,184,1480,7320,6444987188,1,1⟩],[⟨2,182,231,7240,5172722533,5,1⟩,⟨183,184,7280,7320,7885756035,1,1⟩]] ++ arcRows 184 73 4 0x20cb5af4f9d208326fa13900420c8266ab8310831a4aacbed820c5034ae94e0830de139a0bc20c1f1ba12fe08301be48cae420bef1daf187082f5e26165e420bc03ce532e082ea4e0291a420b927b2ee7d082df01a2b2c820b65da53278082d3fdaea62420b3a5bf0fe6082c94288d6a420b10017baba082bed088315020ae6cc36263082b4a7f6f2c020abebd2dfdc082aac911489420a97d5357f4082a13403c0bc20a7214dd04808297e8e980202224d7c6b5190888a64866364222186f6712908881e5560a7c221f703dad8308879aeb5a41c221d6ba2bce208871c06ce9cc221b7913f57c0886a1a25f1a022199877d01908862bb696cf82217c9abe9200885ba39a6fe022160c83e2b908854d1f1b958221460c826860824e457877f02092c634862808247fd0289e020913c76bb2008241f7283e18208eaa45b02f08237f85de308208d55c551f308232c4fbc78c208c1072c0450822dcd3719f4208ad9bb9fda082290e99a86c2089b0f6b66508224864debac208895620563082203117ba30208786210ee70821c0b4dd3082086823b5b96082161baaf6bc208514a20ccc082129265b6b4208436a843a20820f2a8f84982083605f6d9f0820bdeaebf4020828d567523
def far : List (List Window) := arcBlanks 114 (arcRows 114 11 38 0x209095821991082407b7b7cb8208fa9cf66660823cd951ed78208ec46eb610082395079e0b8208de563eadf08235e0fbf1bc208d0caf5dd3082328ad2007c208c3a4d91dc) 38 0
theorem valid : Taxed ndw7 184 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_11_3
def nr8L : GardenThird := ⟨ndw7,184,79,Pour12_11_3.valid,na0e,11080714891764648,by decide +kernel⟩
def ndw9 : Trial := ⟨2621,24,7,10,[10, 6]⟩
namespace Pour12_12_3
def home : List (List Window) := [[⟨11,46,400,1800,989211633,4,1⟩,⟨47,183,1840,7280,3567288780,1,1⟩],[⟨7,78,240,3080,1809677196,4,1⟩,⟨79,183,3120,7280,4989157176,1,1⟩],[⟨2,36,165,1400,1856753093,4,1⟩,⟨37,183,1440,7280,6413964354,1,1⟩]] ++ arcRows 183 74 3 0x832bbbded4c420c9550e13ba0831efdc7223c20c62e2792190831284d050bc20c3189bd71d08306518d1a8c20c0148eb0de082fa6489146820bd22221296082eebe481ca420ba4175edd9082e35f45b53c20b772a80633082d847f445bc20b4b5d3be4b082cd78bc41bc20b20b11ddb8082c2f1fb2fcc20af72784e62082b8b4028c8020acec19d050082aebf16847420aa7805a285082a5136c7fa420a816471f680829bb12977c020a5c6e54b16088929860127822226a7cb8da08885677aa8b822204dc31a030887d18a3c6fc221e430eb22e0887511c9b470221c4a51be8a0886d52a715c0221a63771c1408865dad73f8822188e6158cb0885ea9d240b42216cae9a72e08857bee87274221518deb24608251193d87242093780350ed0824ab7c315a42091e80d1845082449932a2dc209068a2ce9f0823a5dcedf20208dec2e52790823512fb3640208ca114fc6708230047d9794208b64cb34b10822b30109e30208a36b481ef082269313f4802089161cb9ed082222a84ccf02088023631a70821df2f701182086fa1822c808219e88f33802085800c962b082143952221c20849ed912e408210c5c76c042083c5f478e40820d70d172a02082f40299200820a28c1d8642201348cc692
def far : List (List Window) := arcBlanks 113 (arcRows 113 11 38 0x209074ca27980823ffcdf451c208f8b33dd610823c62fc858c208ea7da3ee508238e21685f0208dcac17c8a082357a372398208cf3ea4279082322b5996c8208c23516ce7) 38 0
theorem valid : Taxed ndw9 183 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_12_3
def nr8N : GardenThird := ⟨ndw9,183,79,Pour12_12_3.valid,na0e,7664605170912732,by decide +kernel⟩
def ndx1 : Trial := ⟨2610,25,7,10,[9, 5]⟩
namespace Pour12_13_3
def home : List (List Window) := [[⟨10,43,360,1680,953794553,4,1⟩,⟨44,182,1720,7240,3550021862,1,1⟩],[⟨6,71,200,2800,1722172319,4,1⟩,⟨72,182,2840,7240,4965020260,1,1⟩],[⟨2,75,165,2960,2684440852,4,1⟩,⟨76,182,3000,7240,6382938912,1,1⟩]] ++ arcRows 182 74 3 0x832a0be53c1820c8eb963a4d0831d61df9af820c5c9a317e508310fc71daec20c2b8e890b108304dc2f5ab420bfb98a9bf7082f901a4543420bccbab5666082ed6d554c7820b9ef6adb87082e21fbe6ea820b724e7199d082d71952cf2c20b46c3b9f15082cc5a7b934c20b1c58160b1082c1e396f9a020af30ce774b082b7b4f73eb020acae35d412082adcee158ec20aa3dc6e9ea082a4318b861420a7df8d4a690829add1ba42820a5939034cf08291d1a54e7822223bd7d88808884b31b8cb422202230b1580887c7050d65c221e1a6ffa540887475086de4221c24883fae0886cc0fe44a8221a4064b6110886553cf217822186de84d4f0885e2cf4b1682216aceca599088574bc11eec2214fd40e56b08250af5a28ec20935ea86f050824a56b3b7482091d0d97546082444089ee742090537b71390823a128696f0208dda45110308234cee0b244208c90eae9030822fc72fb1d4208b564882d50822af9323968208a29c2783b08226624c877c20890aa5d6b308221ff80fb3c2087f82652a90821dcd693fbc2086f15cafb508219c830779c2085792e528408214201ba4c8208499189e5108210b0ed68382083c144f9f90820d6024db702082f0596f9b0820a1c299a782201330e2a16
def far : List (List Window) := arcBlanks 113 (arcRows 113 11 38 0x20906fc48ab70823fe90ac32c208f864f7da90823c4faf2484208ea318372408238cf54d698208dc622fa6c08235680602d0208cef7086cf0823219be2e58208c1efdcbc3) 38 0
theorem valid : Taxed ndx1 182 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_13_3
def nr8P : GardenThird := ⟨ndx1,182,79,Pour12_13_3.valid,tinyLast,0,by decide +kernel⟩
def ndx2 : Trial := ⟨2599,26,7,10,[8, 4]⟩
namespace Pour12_14_3
def home : List (List Window) := [[⟨9,41,320,1600,929121581,4,1⟩,⟨42,181,1640,7200,3533431528,1,1⟩],[⟨5,61,160,2400,1591987748,4,1⟩,⟨62,181,2440,7200,4941827478,1,1⟩],[⟨2,102,165,4040,3129267174,5,1⟩,⟨103,181,4080,7200,6353122820,1,1⟩]] ++ arcRows 181 74 3 0x83285fcf7f1c20c883163b9d0831bc9d2f72020c566142ed60830f77e4f30420c25a2879f6083036a99717020bf5f773c39082f7a27d4c4420bc7622ba64082ec2015a97820b99e4b386c082e0e3df56ec20b6d80ecd96082d5ee4e0eac20b423893233082cb3fcb9fc420b180d38617082c0d8b6f7fc20aef0040ebf082b6b9630a3420ac712debfc082ace2158c0c20aa0460c1cf082a35305858820a7a9a855f50829a0c59ac5820a5610c1f8c082910e2683bc20a20df4bb990828401bba894221ff75c13cd0887bcaeccf18221df28add9208873db24dab8221bff73efdc0886c3220f7fc221a1e02d28208864cf7f4d5c22184e1ad26a0885db2bb12a422168f95f87f08856db282f582094e243e1940825047ee5a54209345e8762208249f803b7b42091ba3a819908243ea26f71820903ee22ac108239c9355f9c208dc8d67145082348ca3c99c208c8134e8a40822f8ba46368208b4832efd80822ac3f9cbc8208a1d3630db08226330ccbc02088ff8cef2908221d5e4eb602087ee6c3e780821da921aa582086e8ee6e1308219a8f4b6a82085728e39740821407cd0c642084938ddb6d082109cd8b8bc2083bcc25fc20820d5019cc682082ecd414c20880a1be8a65822021fa5ea6c
def far : List (List Window) := arcBlanks 112 (arcRows 112 11 38 0x20904f81d98f0823f6c3d8d08208f68262d900823bdb1c6600208e86f2d47b0823862a758dc208dabec5e880823502e9cc5c208cd713dcfd08231bbe09914208c0866974e) 38 0
theorem valid : Taxed ndx2 181 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_14_3
def nr8Q : GardenThird := ⟨ndx2,181,79,Pour12_14_3.valid,tinyLast,0,by decide +kernel⟩
def ndx3 : Trial := ⟨2594,18,8,10,[12, 7]⟩
namespace Pour12_6_4
def home : List (List Window) := [[⟨13,36,480,1400,868548220,4,1⟩,⟨37,189,1440,7520,3607603991,1,1⟩],[⟨8,59,280,2320,1563883360,5,1⟩,⟨60,189,2360,7520,5045675508,1,1⟩],[⟨2,29,165,1120,1655939851,4,1⟩,⟨30,189,1160,7520,6487021426,1,1⟩],[⟨2,187,231,7440,5208680325,4,1⟩,⟨188,189,7480,7520,7937918226,1,1⟩]] ++ arcRows 189 72 4 0x8b2dd1c93efc22c9d050c39d08b20c2d8a2c822c695a7167608b13fca0261020c36d3d629908b077fad95d820c0573637b8082fb4c877e4c20bd53b2427a082ef63ac8ebc20ba62d022b4082e3c592e69c20b784ac3b79082d872a748302234b9607c25088cd6b4c2d0c20b20104214a088c2afd8b800222f5bab6c65088b840977f44222cc96750ea088ae1dc5295c222a4a45153e088a4478ed6182227de4de5ce0889abe104c942225858658720888cf1d56cdc22222339d969088843acfcba8221ffee28cfe0887bcf108cd0221ded56c0c008873ae5fe59c221bee84e1ef0886bd8682070221a02536a23088644cb1b6702218289fd5e50885d0a9ee7f82216613d79cb088561166cb142214abf4341a0884f600fc8cc2213087ef9ae08248f56987242091768a3e4608242d0064350208edabec8b708238ac8e520c208d7f8c6f84082335fa2c848208c342657b40822e50c7b758208af7f68284082297d764da82089ca4efd4408224e2c3afc42088aa67cb6b082207d58e7342087975cfaab0821c496baf602086902cfbaa082164a5e7eb820851f01868908212b715141020843eb886bb0820f46bb19482083667933a20820bf399fb642202919bda16
def far : List (List Window) := arcBlanks 116 (arcRows 116 11 37 0x20904376903c0823f32a3b630208f577c07b60823b8fc1c2c0208e720683bc0823806f98c24208d9317f54d08234984b8cdc208cbaae94c00823143a8b9a4208be8c48e50) 37 0
theorem valid : Taxed ndx3 189 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_6_4
def nr8R : GardenThird := ⟨ndx3,189,78,Pour12_6_4.valid,na0e,11080714891764648,by decide +kernel⟩
def ndx4 : Trial := ⟨2551,19,8,10,[11, 6]⟩
namespace Pour12_7_4
def home : List (List Window) := [[⟨12,35,440,1360,848837117,4,1⟩,⟨36,188,1400,7480,3567433115,1,1⟩],[⟨7,54,240,2120,1482694967,4,1⟩,⟨55,188,2160,7480,4989580658,1,1⟩],[⟨2,62,165,2440,2410952355,4,1⟩,⟨63,188,2480,7480,6415065953,1,1⟩]] ++ arcRows 188 73 3 0x22caeacd2e1a08b25254115c022c7ac52563f08b184f600c5c22c47fe5d3f50830bc200d4fc22c165ab76ae082ff7daf28b020be5dc54293082f382ef496820bb68534a29082e7d23d5d6020b885738244082dc6c0cb26c20b5b5418f72082d150c6e53420b2f7d68bf0082c680cae86822304d48c506088bbfc6be72c222db5ab6e86088b1c3effd48222b310e4b0a088a7d78ebf342228bf7d47480889e376f8ae42226610006af08894e3a799e42222f49b67820888774b204342220ca6d31200887ef171e114221eb2f8ee6508876b902f0b0221cae3193fd0886ecb22a9b4221abc02ae3d08867276eff782218dc4f68600885fcd623f7022170ef1734d08858bc4e6748221553b7c95f08851f357eb4c2213aa654d750884b716fe794209212af447208245354dbbb820908c3ba9fb0823addc7d2cc208e0926d8b0082357b739070208cb883a01e082305824e590208b775a6ea00822b7189fc30208a450b192108226c4f12710208920dc6c0e082224f4067bc208809fa1dea0821e0ced986c2086ff72f8a908219f9f7a71820858386a6d1082144437f7a02084a0eec68008210cbfb1ef42083c71194b50820d73e1cb982082f482262c0880a29e918cc220134b82f85
def far : List (List Window) := arcBlanks 116 (arcRows 116 11 37 0x20902f6eeb880823ee38e6184208f43fa261f0823b42ccc280208e5f0f1d2908237bc386024208d80b0122c082344fd2fa00208ca8db8f4808230fd8ecd30208bd78c12e7) 37 0
theorem valid : Taxed ndx4 188 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_7_4
def nr8S : GardenThird := ⟨ndx4,188,78,Pour12_7_4.valid,na0e,7664605170912732,by decide +kernel⟩
def ndx5 : Trial := ⟨2507,20,8,10,[10, 5]⟩
namespace Pour12_8_4
def home : List (List Window) := [[⟨11,34,400,1320,829260325,4,1⟩,⟨35,187,1360,7440,3527838341,1,1⟩],[⟨6,49,200,1920,1399624777,4,1⟩,⟨50,187,1960,7440,4934289812,1,1⟩],[⟨2,85,165,3360,2803473359,4,1⟩,⟨86,187,3400,7440,6344140782,1,1⟩]] ++ arcRows 187 73 3 0x22ca620b799f08b230cc8df0822c728cff0c508b164ba548b422c40182ef2e08309d284feb422c0ec489f32082fda1f52f1020bde94364b1082f1ba7ba50420baf893b750082e61c96273c20b81a57f725082dac8b9bdec20b54eac3ade082cfbf51dd2420b295aa1686082c500bf6f88222fef6859c5082ba8d57bc4020ad5bfac454088b06563233c222adb71af3b088a6891ba95c22286dd9a93c0889cf8ab4da82226133b048e08893b42a1ff82222ad7292ac088865f396dd4222086d3a8230887dea065068221e72d6d33508875bf46acb4221c716fec950886ddebbad88221a828b76e808866480745982218a60da6f90885efaa810202216dbd14b2108857f5f4a8e8221523a68f61088513916731422137d519c380884ac303c8202091e8890f4c0824492798e8c209064f44e6e0823a5254edfc208de797338c08234fa5d5c90208c9985602a0822fe13eb1ac208b5ae32bee0822b04ad3cbc208a2b11f5a60822661fd727c2089095a0ec108221f61b516c2087f4e8a4d60821dbd8265902086eccde12b08219b436dbc4208574ab5daa082140d31ab28208494467581082109dbd85d82083bc9adb2e0820d4e68fb902082ec3c65340880a1934d1c422021ef32375
def far : List (List Window) := arcBlanks 115 (arcRows 115 11 37 0x209001306cac0823e2f85ffb4208f182fef0e0823a98719a1c208e35a75c97082371b443bbc208d5999803e08233b801d6a4208c84057416082306e9ef584208bb4e64d70) 37 0
theorem valid : Taxed ndx5 187 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_8_4
def nr8T : GardenThird := ⟨ndx5,187,78,Pour12_8_4.valid,na0e,4248495450060816,by decide +kernel⟩
def ndx6 : Trial := ⟨2463,21,8,10,[9, 4]⟩
namespace Pour12_9_4
def home : List (List Window) := [[⟨10,32,360,1240,796806390,4,1⟩,⟨33,186,1280,7400,3487416032,1,1⟩],[⟨5,42,160,1640,1283061625,4,1⟩,⟨43,186,1680,7400,4877844552,1,1⟩],[⟨2,104,165,4120,3077046184,4,1⟩,⟨105,186,4160,7400,6271737816,1,1⟩]] ++ arcRows 186 73 3 0x22c9d838cafe08b20f01231d022c6a43f4c0108b1443b7096422c382148e2608307dee0cc3022c071dd18a1082fbc21e253c20bd73bbb11e082efedf671c820ba87d136a6082e462e9224c20b7ae3c76fc082d9216d037420b4e719fd93082ce29ef6bc420b23283db22082c37cd349b820af909164d1082b91a700d9c20ad0156e9a8088af031069c8222a84e55cda088a536f0e31422281b49f3450889bb63e2ab42225c48db2630889281133994222265723ea908885466a70bc2220426677940887cdf541f4c221e31e51d7508874c2547018221c33e2f3200886cef305bb8221a484d783e08865658df02022186f09f26c0885e24f034802216a7f4554e088572cb283542214f2de06f2088507c03513422134f8c7e650884a11de59942091bdb7bb6108243ed062fe820903d08978308239c49c9ae0208dc5796f7908234771c1e4c208c79ffdacc0822f6849e4e8208b3dec05470822a95e086f4208a10a0dffa08225fd3aba102088f1684839082219b4a91402087df70e76b0821d6c9157dc2086d9cc47f8082196d1879c42085658550df08213d513c9582084875d40f7082106e90edf02083b1eda61d0820d282bc6c42082e3cb092808809fbe791f8220218c36132
def far : List (List Window) := arcBlanks 115 (arcRows 115 12 36 0x823fb3fff734208f77f3713c0823c12159a68208e92b69494082388a1def08208db3f86449082351c256dac208cdbba30ee08231c829d198208c09f972610822e8e18c5bc208b3621398e) 36 0
theorem valid : Taxed ndx6 186 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_9_4
def nr8U : GardenThird := ⟨ndx6,186,78,Pour12_9_4.valid,tinyLast,0,by decide +kernel⟩
def ndw6 : Trial := ⟨2419,22,8,10,[8, 3]⟩
namespace Pour12_10_4
def home : List (List Window) := [[⟨9,30,320,1160,764082189,1,1⟩,⟨31,185,1200,7360,3447569648,1,1⟩],[⟨4,30,120,1160,1147821255,4,1⟩,⟨31,185,1200,7360,4822203058,1,1⟩],[⟨2,121,165,4800,3292919378,4,1⟩,⟨122,185,4840,7360,6200364878,1,1⟩]] ++ arcRows 185 73 3 0x22c94f49a25608b1ed6e5b1fc22c62090310b08b123f4acee022c303859e7d08305eeb6025820bff84ecd79082f9e5b76f1020bcff0ee40d082ee24d7fe7020ba17e72717082e2ac98c42420b742f6d055082d77d724a2c20b4805ade1b082cc97d3c1b020b1d02ddbc6082c1fc22148820af3287a1c8082b7aab6d2f820aca77d0c15088ada3def7d020aa2f1fa57a082a3e7d97d602227c97d463d0889a76d5bbc02225769fa4300889150f188fc22221e2340410888430591a80221ffea6b6e60887bd74f8cdc221df19cb85f08873c7fedd58221bf6faee490886c022fc4c0221a0eafd1e208864858c5e8c221838a1b6280885d519c1034221674adb0ae0885665bee5b02214c2a65e540884fc12858982213225281b80884962d97b102091936b7a0d08243499a83e02090159b92960823938a53dfc208da3c8e2f708233f5835580208c5ae144570822ef0e3c8c4208b215533ce0822a288779842089f68935610822599cf63482088d9c8b4250822141b3b7942087ca43d8720821d1cbb901c2086c70d92390821926f5ac0820855694f878082139dbdcab420847aa23c0008210400dbcec2083a766e94c0820d0278c2e82082db7843df08809df04b5b02202128e6649
def far : List (List Window) := arcBlanks 114 (arcRows 114 12 36 0x823efa9d13e0208f4ad7799f0823b6286a4ec208e68069b4b08237e41b8660208d8ba2d5e3082347f6a5dc4208cb5ae08780823134732dc0208be626403e0822e03260500208b1d05603d) 36 0
theorem valid : Taxed ndw6 185 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_10_4
def nr8K : GardenThird := ⟨ndw6,185,78,Pour12_10_4.valid,tinyLast,0,by decide +kernel⟩
def ndw8 : Trial := ⟨2375,23,8,10,[7, 2]⟩
namespace Pour12_11_4
def home : List (List Window) := [[⟨8,28,280,1080,730864210,1,1⟩,⟨29,184,1120,7320,3407592972,1,1⟩],[⟨3,26,1000,1000,987465336,4,1⟩,⟨27,184,1040,7320,4766380002,1,1⟩],[⟨2,137,165,5440,3475500208,4,1⟩,⟨138,184,5480,7320,6128760115,1,1⟩]] ++ arcRows 184 73 3 0x22c8c643450708b1cbd5d286822c59cca433808b103a83fce022c284e0336708303fe31ea8820bf7eaa544d082f808f88d1420bc8a4c2cb5082ec5b625b6820b9a7e767ac082e0f5f20ddc20b6d79bab48082d5d921ed4420b419866921082cb056306fc20b16dc2a7a1082c07b1c420020aed468c2fd082b63aa9507020ac4d8e2497082ac445977d420a9d944ef6e082a2986e2a6c2227779b9fdc0889937196a282225289c9cd808890207bedb02221d6c0c1c00888319f9b3d4221fbad36d5e0887acefcc1b4221db140bf6008872cd5ae318221bb9ff49940886b14e097142219d4fe807408863a53c0dd022180225c6580885c7df913a822164153550b088559e7c6fdc2214925b02e90884f05feac7c2212f504e13308848b3863f742091690bb20c08242a5e111a4208fee1b364608238ac69db18208d82076f670823373a771cc208c3bb20df10822e793be43c208b04ae25bc08229baee70b82089dc61d28b0822536266bac2088c21a11dc08220e7e236f82087b5088f260821cccaeca042086b441a34108218e0a0424820854799bfba08213663e9f4820846ddd8c7208210116690f420839cd7e4760820cdca7a3282082d31ec24a08809c20a361422020c540345
def far : List (List Window) := arcBlanks 114 (arcRows 114 12 36 0x823eab0c5234208f3734353a0823b1501c8bc208e54e89d330823798b54a08208d790ef66e082343636cbb4208ca3a974fe08230ed87a7bc208bd4b67c870822dbe99480c208b0c3046fe) 36 0
theorem valid : Taxed ndw8 184 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_11_4
def nr8M : GardenThird := ⟨ndw8,184,78,Pour12_11_4.valid,tinyLast,0,by decide +kernel⟩
def ndx0 : Trial := ⟨2332,24,8,10,[6]⟩
namespace Pour12_12_4
def home : List (List Window) := [[⟨7,28,1080,1080,724083763,1,1⟩,⟨29,183,1120,7280,3366761933,1,1⟩],[⟨2,25,960,960,958880289,4,1⟩,⟨26,183,1000,7280,4709365189,1,1⟩],[⟨2,153,165,6080,3641696959,4,1⟩,⟨154,183,6120,7280,6055629949,1,1⟩]] ++ arcRows 183 73 3 0x22c83c28bb7008b1a9f89650422c517f2e64908b0e317cf2bc22c2052c1d5a083020978bc1422bf03f9fd44082f6280fdddc20bc14806fa7082ea8dce652c20b936e18801082df3b38b87820b66b3d5b31082d430cae98c20b3b1b1d0bc082c96ef7ed0c20b10a5a6cfe082bef628b32c20ae75501310082b4c6bb1d0c20abf2a8bd3b082aae100c96820a982772a76082a1453db248222724ca7f5408897f3a694e020a4d9add8840888eec5f1b9822218e838f58088820036fc88221f76293be808879c3563cb0221d7011df6008871cf73a5e8221b7c34fa130886a245f982c22199a8302b208862c1cc757c2217cae472860885ba74a90bc22160d38afd708854d4438ee022146154d3690884e47f52f602212c70246a308248016b731c20913dfd38aa08241ff7a1e24208fc5f2ea4b082381ddc74f4208d5fb4b7e208232ef93f514208c1bf871270822dff78f360208ae7841c8e082294b5932a82089c1bf771808224d0a283d02088a9f918be082208c59954c20879f6435ef0821c7b114dd02086a116932f0821898e32ccc20853851977b082132d9f9d08208460d607270820fe1c920c020839210b6230820cb60bfe702082ca9845d108209a472d118220206301920
def far : List (List Window) := arcBlanks 113 (arcRows 113 12 36 0x823def5ee4c8208f09877a820823a63375758208e29abae4008236f086c6a4208d5030567d08233975f64d0208c7d1839c40823057c4e390208bb06255370822d31ab2154208aea0983ab) 36 0
theorem valid : Taxed ndx0 183 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour12_12_4
def nr8O : GardenThird := ⟨ndx0,183,78,Pour12_12_4.valid,tinyLast,0,by decide +kernel⟩
def nr8J : ℕ → ℕ → GardenThird
  | 11, 3 => nr8L
  | 12, 3 => nr8N
  | 13, 3 => nr8P
  | 14, 3 => nr8Q
  | 6, 4 => nr8R
  | 7, 4 => nr8S
  | 8, 4 => nr8T
  | 9, 4 => nr8U
  | 10, 4 => nr8K
  | 11, 4 => nr8M
  | 12, 4 => nr8O
  | _, _ => tinyGardenThird
theorem nma2 : GardenFour 12 4 := by
  refine ⟨our12,195,82,34161263496024228,nr8J,
    ⟨by decide,by decide,Biv.nw4T⟩,Pour12.valid,?_⟩
  decide +kernel
end Aster71.Tests
namespace Aster71.Biv
def nw4W : List TwinStep := [⟨2171254,6740,3500,5463,40,177,3,1,545199,127364510257955⟩,⟨3030862,10355,5919,8259,38,172,2,1,6227777,1231804048130403⟩]
theorem nw4V : Contact.TwinPlan 13 4 9440000000000000 195 82 :=
  twinTest.sound (xs:=nw4W) (by decide +kernel)
end Aster71.Biv
namespace Aster71.Tests
open Layers Raw Census
def our13 : Trial := ⟨2593,13,4,10,[29, 27, 24, 21, 17, 12, 7]⟩
namespace Pour13
def home : List (List Window) := [[⟨30,48,1160,1880,1005276384,4,1⟩,⟨49,195,1920,7760,3662588504,1,1⟩],[⟨28,134,1080,5320,2364280010,4,1⟩,⟨135,195,5360,7760,5122670123,1,1⟩],[⟨25,84,960,3320,2402640693,4,1⟩,⟨85,195,3360,7760,6586316269,1,1⟩],[⟨22,77,840,3040,2813635204,5,1⟩,⟨78,195,3080,7760,8060000235,1,1⟩],[⟨18,42,680,1640,2453317078,4,1⟩,⟨43,195,1680,7760,9548107384,1,1⟩],[⟨13,19,480,720,1956270962,4,1⟩,⟨20,195,760,7760,11006002700,1,1⟩],[⟨8,40,429,1560,3709380751,4,1⟩,⟨41,195,1600,7760,12581748912,1,1⟩],[⟨4,80,495,3160,10494725177,1,1⟩,⟨81,195,3200,7760,14133585475,1,1⟩],[⟨4,190,561,7560,18273008964,5,1⟩,⟨191,195,7600,7760,15712645234,1,1⟩]] ++ arcRows 195 71 9 0x23d4a4306b2308f4b7abbf6cc23d11dd5b5dd08f3d86a5f1bc23cdaa2f235308f2fddad932c234a4962e29308d22806893fc2346fb959a0408d156f6650b02343c0ea497e08d08ab2f49342340998227ef08cfc34448d9c233d857c7be708cf00b1f151822ba84f66e4d08ae4302efbb822b7980ad65708ad8a3daa37422b4bed1fdca08acd667db3e022b1f9615c4c08ac27867f3d822af47cb488908ab7d9dbf75c22acaa1e9d9608aad8b0d9b2822aa206652e908aa38c2046f022a7aaa904f508a99dd24edd822a41f9612a008a8bf633a1982221e06b492b0888320c02fdc221fb4d99cb60887a9997d560221d9cd29678088726071fdf8221b9840264c0886a74e5b9342219a7039f0808862d66568282217c8f490470885b8439db442215fddf7af5088547d7cd6bc221445845e7f0884dc112f68022129f951d9b088474da4f11c22110bb3bb400883ca3cbaa74220e74b9074b0883712bdb450220d18c4f1a708831c39bfab8220bcd017f1d0882cb3fb3208220a90c79c9308827e10bbc8822096355fcb40882347909818220843cee4b30881ee3d6f4d022073136327a0881ab1aeec902205aa70634708814d27da2042204c143e08e
def far : List (List Window) := arcBlanks 119 (arcRows 119 2 37 0x88321d90f458220c1ce631b2) 37 0
theorem valid : Trimmed our13 195 82 :=
  TaxSpeed.trim (M:=home) (N:=far) (by decide +kernel)
end Pour13
def ndx8 : Trial := ⟨2588,24,7,10,[10, 6]⟩
namespace Pour13_11_3
def home : List (List Window) := [[⟨11,46,400,1800,983165329,4,1⟩,⟨47,184,1840,7320,3555215609,1,1⟩],[⟨7,78,240,3080,1798637386,4,1⟩,⟨79,184,3120,7320,4972354170,1,1⟩],[⟨2,36,165,1400,1845426283,4,1⟩,⟨37,184,1440,7320,6392552739,1,1⟩]] ++ arcRows 184 74 3 0x832cc3d6781420c994b8b5b70831ff349b7cc20c6694787e1083136872a99420c34f5661320830723e46f0c20c047092c48082fb262b19f820bd5081fe6f082ef6fcb1c7c20ba6be0f120082e40140a43420b79943f5e7082d8dafedd6420b4d8c6a3d6082cdfd6f1a7420b22a81fd91082c368efdbd020af8e8c2ef0082b91dd3b3e020ad04f840fb082af1c60018c20aa8dd5c2df082a564cb7bd420a8293066560829bf73c87d020a5d70f8dd108892d3c7520822227886975f088859abc69b0222059640c580887d4291923c221e4c6eb22b0887533045618221c5199395a0886d6bd12ddc221a68cef4fd08865ec9548a0221891f2e98c0885eb4ca8b6c2216ccdebd2408857c3c312102215196187520885118a42b002093773e7ef20824ab260ca342091e62b85cd082448fb3745c209065cf93220823a54316be0208de96492560823506741344208c9da57fed0822ff5b2027c208b60df23050822b1fa448cc208a327478490822681a7bbc4208911b0708c0822218b528c02087fdc40eb00821de15a2b9c2086f5c4bb4a08219d7b30bbc20857c661668082142b4a7ff420849b830fd008210b93a5e9c2083c30a50f10820d66248b802082f19b8d9c0820a1fcf95dc2201338ec5ad
def far : List (List Window) := arcBlanks 113 (arcRows 113 11 38 0x20906629eb720823fc31e1f5c208f7cf44deb0823c2ac467d0208e99fe946508238ab74bf10208dbd4d266c082354539e0f8208ce6e0e82d08231f80fe6d8208c16b6ee35) 38 0
theorem valid : Taxed ndx8 184 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_11_3
def nr8X : GardenThird := ⟨ndx8,184,79,Pour13_11_3.valid,na0e,7664605170912732,by decide +kernel⟩
def ndy0 : Trial := ⟨2578,25,7,10,[9, 5]⟩
namespace Pour13_12_3
def home : List (List Window) := [[⟨10,44,360,1720,959113201,4,1⟩,⟨45,183,1760,7280,3537968624,1,1⟩],[⟨6,71,200,2800,1711619931,4,1⟩,⟨72,183,2840,7280,4948244814,1,1⟩],[⟨2,75,165,2960,2668038161,4,1⟩,⟨76,183,3000,7280,6361562267,1,1⟩]] ++ arcRows 183 74 3 0x832b13cc951420c92b3ce2220831e5752ae2020c604bf47b608311e0058aa020c2ef9f8d2608305ae78ef1c20bfec01c5d9082f9c33990f420bcfa08302a082ee1ecc877020ba19d30f28082e2c1aea7e820b74b807eb7082d7ac53c9f420b48f2c414d082ccdf25f02820b1e4ef865a082c25a84517c20af4ce0a847082b81ec23ec420acc712e0e1082ae2c25df2020aa5395f2cf082a482e6bdc420a7f275c6900829b232c225820a5a3b9f948082920d0b2d40222249e1704008884e65cc12422202dd1a3f30887c9a3f2f0c221e23d04061088749644b0c8221c2bd044860886cda2b0960221a45bd5a98088656590d7e42218717ae8480885e37f19cf02216aee300c00885750a142ec2214fdc5364e08250aec7220420935de54a760824a51587c242091cef9bbf90824437127264209050aa34060823a08f03efc208dd77d25f208234c2611540208c8d7d58830822fb86bee74208b525e6bec0822ae8cddf8c208a25846f4b0822650e84f702089063b8a8508221edb936002087f3b61f740821dbbd3ff242086ed0b205808219b75b71c8208575895e68082141219e9ec208495c400e908210a46597f42083be5c08c80820d557c652c2082edf363e40820a13b8abb02201321093b4
def far : List (List Window) := arcBlanks 113 (arcRows 113 11 38 0x2090611fd2960823faf37a19c208f780b6ca60823c1764f7d0208e953807270823898a0f4b0208db8aa1ccd0823532f6a170208ce262a53f08231e66265a4208c125ec8a7) 38 0
theorem valid : Taxed ndy0 183 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_12_3
def nr8Z : GardenThird := ⟨ndy0,183,79,Pour13_12_3.valid,tinyLast,0,by decide +kernel⟩
def ndy2 : Trial := ⟨2567,26,7,10,[8, 4]⟩
namespace Pour13_13_3
def home : List (List Window) := [[⟨9,41,320,1600,923216975,4,1⟩,⟨42,182,1640,7240,3520720305,1,1⟩],[⟨5,61,160,2400,1581885617,4,1⟩,⟨62,182,2440,7240,4924133627,1,1⟩],[⟨2,102,165,4040,3109506738,4,1⟩,⟨103,182,4080,7240,6330569483,1,1⟩]] ++ arcRows 182 74 3 0x832963bdece020c8c1bff6450831cbb57a1b020c5a0361d0f083105795152c20c28fe7f70f08304390ab05820bf90f9c0da082f86045cdb020bca38de23b082eccdcc2b1820b9c7c4c82f082e1821b46fc20b6fdbcb947082d67da7a59820b44591a3b4082cbc0dbfb0020b19f5ce3fe082c14c1835e020af0b35036a082b71fb0669c20ac892d6cd3082ad3beb7db020aa195616a0082a3a101db8820a7bbbb20540829a4f1bab7420a57064620a08291464f029420a21b3c480c0828431fd16fc2220023f3b800887bf1eccbc8221dfb31ce5008873f985084c221c06074e280886c4884daec221a22abbc8e08864de8c536022185102e0a10885dbb188ea0221690e73abf08856dd7f466c2214e228d82a0825044e9dd482093448c053808249f04fe3c82091b7c7ddcc08243de71181020903b84bd2908239bdaebc6c208dc595a2b4082347e4db678208c7d5517ad0822f7b257054208b43dd99570822ab1f7051c208a189449590822620286d602088fac686c208221c2bccbe42087e9a812750821d964d5cc42086e4516867082199703668c20856eac8daf08213f8e8f4a420849004db4b082108f907b842083b9adac9c0820d44d3f5382082ea4b29820880a12f9e4f422021dd6f6a7
def far : List (List Window) := arcBlanks 112 (arcRows 112 11 38 0x2090406a59a90823f30a5eb44208f5972a90c0823ba11b3178208e78a69941082382a4a3a3c208d9e0af34f08234cc3f519c208cc9a102330823186f83808208bfb66476f) 38 0
theorem valid : Taxed ndy2 182 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_13_3
def nr81 : GardenThird := ⟨ndy2,182,79,Pour13_13_3.valid,tinyLast,0,by decide +kernel⟩
def ndy4 : Trial := ⟨2556,27,7,10,[7, 3]⟩
namespace Pour13_14_3
def home : List (List Window) := [[⟨8,38,280,1480,886348964,4,1⟩,⟨39,181,1520,7200,3504154408,1,1⟩],[⟨4,44,120,1720,1433040989,4,1⟩,⟨45,181,1760,7200,4900974697,1,1⟩],[⟨2,124,165,4920,3425388398,4,1⟩,⟨125,181,4960,7200,6300796416,1,1⟩]] ++ arcRows 181 74 3 0x8327b795196020c8593b65c00831b2339849420c53ca308ec0830ed2f84ccc20c231241ae508302c7667af420bf36e30033082f70112097420bc4e0248b2082eb8081570020b976a289c3082e0463284a020b6b0e232f1082d5529abc0020b3fcdd5c3e082caa6255aa020b15aad8d31082c04132fe1420aeca697b9b082b624186c9c20ac4c24c0d6082ac4f1d556420a9dfef843f082a2c27ae26020a785d61954082997e5a15c020a53de08fd30829082d1ebb420a1ed599cb008283809f9488221fd76b5c940887b4c8c5518221dd34dba80088735fa62900221be0f44e810886bb9ad5824221a004b6cd6088645a43500022183137392e0885d40e6b614221673929c12088566ceefec82094c72e18760824fdd8781e020932bce80310824991aa09302091a12b86f6082438818dae4209026ee34f20823974674318208db4297eca082343c1ae61c208c6da1a5740822f3fa471a8208b35ca9dae0822a7cc8f868208a0c0a988708225f0f2fa7c2088efb02a5708221992ac0ec2087dff072bb0821d720f5aa42086dbe579090821977d098d42085680e63fb08213e0a1bb5c20848a7bd5f1082107b824ef42083b52c93df0820d34ce65cc2082e6c70ad80820a06d6076c22021b2f4a92
def far : List (List Window) := arcBlanks 112 (arcRows 112 11 38 0x20903bd4d2a40823f1e8be478208f54fb6adb0823b8f7c480c208e744ea53908238192a9624208d99d35c2d08234bba36114208cc58aec650823176e4b05c208bf772e931) 38 0
theorem valid : Taxed ndy4 181 79 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_14_3
def nr83 : GardenThird := ⟨ndy4,181,79,Pour13_14_3.valid,tinyLast,0,by decide +kernel⟩
def ndy5 : Trial := ⟨2551,19,8,10,[11, 6]⟩
namespace Pour13_6_4
def home : List (List Window) := [[⟨12,35,440,1360,848837117,4,1⟩,⟨36,189,1400,7520,3576955954,1,1⟩],[⟨7,54,240,2120,1482694967,4,1⟩,⟨55,189,2160,7520,5002913418,1,1⟩],[⟨2,62,165,2440,2410952355,4,1⟩,⟨63,189,2480,7520,6432255585,1,1⟩]] ++ arcRows 189 73 3 0x22cb499327fd08b269694883c22c8063ecea308b19ad93361022c4d51ba3fd0830d0d9eef6022c1b64d624508300b7431ad820bea9f5f99f08af4ab03ac8c20bbb03569a6082e8e95c812422b8c9299545082dd72c0a0b020b5f4ee1007088d24799654c2233339be3db082c76845819c223085494e42088bcd517e258222dea097390088b28e566564222b61ec06d4088a8943860702228ecfce4cc0889ee6e4eff822268b43a003088958671073822231ad6d6280888807bdcf102220edbff49b0887f791d59d8221ed3842e420887735d28590221ccc165ea70886f3d9a5a90221ad761f3b808867901245b42218f549f360088602cb3ee58221725a7e03e0885912d083842215684a7af408852418b77582213bcf45e340884bb7d4a3402092235a74bb082457461d40820909b2249d40823b12ecd7d4208e15a97be408235aa80e924208cc38ee42208230818e35c4208b810ad9830822b95bfa4c4208a4d7c496608226e45f881820892828e579082226a4f04602088103b0eab0821e23fe1cdc208704bff7440821a0d64d2bc208587a0c11408214531b23482084a44ace5508210d80923e02083c9c076be0820d7d590b3c2082f692116b0880a30f43b082201358ee88c
def far : List (List Window) := arcBlanks 116 (arcRows 116 11 37 0x20902f6eeb880823ee38e6184208f43fa261f0823b42ccc280208e5f0f1d2908237bc386024208d80b0122c082344fd2fa00208ca8db8f4808230fd8ecd30208bd78c12e7) 37 0
theorem valid : Taxed ndy5 189 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_6_4
def nr84 : GardenThird := ⟨ndy5,189,78,Pour13_6_4.valid,na0e,7664605170912732,by decide +kernel⟩
def ndy6 : Trial := ⟨2507,20,8,10,[10, 5]⟩
namespace Pour13_7_4
def home : List (List Window) := [[⟨11,34,400,1320,829260325,4,1⟩,⟨35,188,1360,7480,3537306072,1,1⟩],[⟨6,49,200,1920,1399624777,4,1⟩,⟨50,188,1960,7480,4947545930,1,1⟩],[⟨2,85,165,3360,2803473359,4,1⟩,⟨86,188,3400,7480,6361232705,1,1⟩]] ++ arcRows 188 73 3 0x22cac0d0a63108b247e182d8022c782bb259d08b17a9d27e7022c456b709d60830b1e1b662022c13ce867a5082fedb7fbec420be35718e8d082f2e285048c20bb4072e301082e733a8b36c20b85e0ab2ea082dbcf5f8cd820b58e5503b8082d0b614c18420b2d16b58fa082c5e828fb6022302764726f088bb65f142bc222d90540039088b12fb5b968222b0c4a4bd2088a745b0257822289b53d4090889da80a44cc22263d78da500889456dbe1902222d3a875ac08886f22e777c2220aa2097670887e7199ebd0221e935bf973088763bfd5594221c8f4e5bd80886e5119736c221a9de4237408866b08fb4542218bf0160830885f59de10bc2216f280b3ff088584c5a59d422153832114708851872cf54422138fd959f30884b094aff3c2091f92cd2f008244d16fd19c209073d373570823a875f90ac208df4133b6a0823529504a2c208ca48a0d82082300a8dc6c8208b648d13f30822b28c91a98208a337cc7ea082268152c110208910a061e1082221111e2a02087fb23bb6f0821dd47c39d82086f215675b08219c78f0a6c208578c0f2ed082141c03b1782084979e74ea08210a9bc81342083bf4645ca0820d57d39c002082ee497c9e0880a203e1e8c2202206b495e
def far : List (List Window) := arcBlanks 115 (arcRows 115 11 37 0x209001306cac0823e2f85ffb4208f182fef0e0823a98719a1c208e35a75c97082371b443bbc208d5999803e08233b801d6a4208c84057416082306e9ef584208bb4e64d70) 37 0
theorem valid : Taxed ndy6 188 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_7_4
def nr85 : GardenThird := ⟨ndy6,188,78,Pour13_7_4.valid,na0e,4248495450060816,by decide +kernel⟩
def ndy7 : Trial := ⟨2463,21,8,10,[9, 4]⟩
namespace Pour13_8_4
def home : List (List Window) := [[⟨10,32,360,1240,796806390,4,1⟩,⟨33,187,1280,7440,3496825831,1,1⟩],[⟨5,42,160,1640,1283061625,4,1⟩,⟨43,187,1680,7440,4891020105,1,1⟩],[⟨2,104,165,4120,3077046184,4,1⟩,⟨105,187,4160,7440,6288727043,1,1⟩]] ++ arcRows 187 73 3 0x22ca36fd3fab08b22615da6ec22c6fe294d3b08b15a1de800c22c3d746fdf6083092a6fa00c22c0c27ac321082fcfb9f5cb420bdbfe74db8082f115f4c2f820bacfad6943082e579eef77020b7f1ebd115082da28047f0420b526beff25082cf20a26c0c20b26e40f380082c4642b6ba0222fc888f340082b9f2f6aec020ad35ab3dbf088afcd4ea960222ab5b8b699088a5f36fa1a0222848be82c90889c658607d42225eec5971f0889323ac8fe422228ba268ef08885d947fbbc222065ad61000887d66cf0dd4221e5263f3f6088753ef14bb8221c51bacc7f0886d6173441c221a639f4d1c08865cdfa8414221887f697a60885e840973882216be9c735c0885782faa694221507620ecc08850c9fb99442213620c9b720884a5806cf842091ce53c1d9082442bdd569420904bdfee9608239f98bb6e4208dd1ee920708234a5f375ec208c84fda62f0822f917d9038208b478f1e980822ab9e16ae4208a190508b9082261c75ca482088f8a82ae108221b627f2a82087e5a5dc2a0821d837363f82086df0e11be08219805aa4d820856996286708213e3d3d1b820848ab104b4082107a801f9c2083b4956cc70820d3189252c2082e5d5281e0880a02e66df822021a394c20
def far : List (List Window) := arcBlanks 115 (arcRows 115 12 36 0x823fb3fff734208f77f3713c0823c12159a68208e92b69494082388a1def08208db3f86449082351c256dac208cdbba30ee08231c829d198208c09f972610822e8e18c5bc208b3621398e) 36 0
theorem valid : Taxed ndy7 187 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_8_4
def nr86 : GardenThird := ⟨ndy7,187,78,Pour13_8_4.valid,tinyLast,0,by decide +kernel⟩
def ndy8 : Trial := ⟨2419,22,8,10,[8, 3]⟩
namespace Pour13_9_4
def home : List (List Window) := [[⟨9,30,320,1160,764082189,1,1⟩,⟨31,186,1200,7400,3456922448,1,1⟩],[⟨4,30,120,1160,1147821255,4,1⟩,⟨31,186,1200,7400,4835299348,1,1⟩],[⟨2,121,165,4800,3292919378,4,1⟩,⟨122,186,4840,7400,6217253071,1,1⟩]] ++ arcRows 186 73 3 0x22c9ae0d7e5808b20482dcba822c67a791e6b08b139d6d06c422c358b683de083073a3dc5b422c048ea7b2c082fb1f2fd48820bd4b38155f082ef4ccbcaf020ba5fc08380082e3c3926fa020b786a2ec98082d883fc03c020b4bffc3d40082cd8e77736020b20be6eff7082c2e369664c20af6a7accf9082b8832b2cec20acdbcca075088ae6e09836c222a5fede593088a4a443254c2227f6ec64be0889b26072a102225a0d1c33808891f37323582222444ddad008884c31fccc8222021e7c46a0887c5eb27800221e121569ef0887444829864221c14cc5d4b0886c74587f08221a29fafb3408864edddc9382218518773aa0885db09940a822168b4eb0c708856bbea2ee82214d723190c088500f0319f4221334cb2ad408849a8e3e1f82091a3ffefa00824388533df42090246b475c082396d796d50208db037464508234243fad60208c65d852bc0822f19fc9b78208b2af1a1f50822a4c6dee5c2089fee6d66408225b8f0b84c2088e102460d082215c7863742087d072c8ab0821d338644282086cc49ba3d082193a22386420855aa127df08213ac6c25f420847df1d6d3082104bed69fc2083aa0b1bc20820d0bc917fc2082dd7f76f508809e5f94cc4220214020c99
def far : List (List Window) := arcBlanks 114 (arcRows 114 12 36 0x823efa9d13e0208f4ad7799f0823b6286a4ec208e68069b4b08237e41b8660208d8ba2d5e3082347f6a5dc4208cb5ae08780823134732dc0208be626403e0822e03260500208b1d05603d) 36 0
theorem valid : Taxed ndy8 186 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_9_4
def nr87 : GardenThird := ⟨ndy8,186,78,Pour13_9_4.valid,tinyLast,0,by decide +kernel⟩
def ndx7 : Trial := ⟨2375,23,8,10,[7, 2]⟩
namespace Pour13_10_4
def home : List (List Window) := [[⟨8,28,280,1080,730864210,1,1⟩,⟨29,185,1120,7360,3416887796,1,1⟩],[⟨3,26,1000,1000,987465336,4,1⟩,⟨27,185,1040,7360,4779395675,1,1⟩],[⟨2,137,165,5440,3475500208,4,1⟩,⟨138,185,5480,7360,6145545559,1,1⟩]] ++ arcRows 185 73 3 0x22c92506a43308b1e2ea250d022c5f6b2360608b1198a1561c22c2da0fa5280830549b2f3e022bfcf4419a6082f942686dac20bcd67304e6082ed834be75c20b9efbdfdd1082e20cdfcb1020b71b449779082d6df9e17b020b459243181082cbfbf7949020b1a977c13c082c16252e5e820af0c57927f082b7130b7d6420ac81d8fecb082ad0e70619c20aa0a0e196f082a354c2c5f02227a5054eeb08899e6346bfc222552c8f5c408890c2e5c6802221fce5cb2408883aca983e0221fde0e9ba90887b56479874221dd1b346cd0887349c5650c221bd7ca47250886b86ef032c2219f042f544088640d72279c22181b0491470885cdcda0654221657ed2a7308855f48aa8642214a6d061e70884f53bba9202213077605f508848f972523420917998849508242e47b1330208ffce334f708238e122d840208d8e6f016008233a2487ee8208c46a24bfb0822ea2398e9c208b0e43d44b08229deba23082089e4b8d69e08225552daf9c2088c94d3d6008221028dd6802087bb3165320821ce361d0182086b978145908218f3b6dd0820854ba134fb0821374db07b820847128edac082101d367a2020839f7873e90820ce5eab8442082d522fd1e08809c8f45c4022020dc55b0b
def far : List (List Window) := arcBlanks 114 (arcRows 114 12 36 0x823eab0c5234208f3734353a0823b1501c8bc208e54e89d330823798b54a08208d790ef66e082343636cbb4208ca3a974fe08230ed87a7bc208bd4b67c870822dbe99480c208b0c3046fe) 36 0
theorem valid : Taxed ndx7 185 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_10_4
def nr8W : GardenThird := ⟨ndx7,185,78,Pour13_10_4.valid,tinyLast,0,by decide +kernel⟩
def ndx9 : Trial := ⟨2332,24,8,10,[6]⟩
namespace Pour13_11_4
def home : List (List Window) := [[⟨7,28,1080,1080,724083763,1,1⟩,⟨29,184,1120,7320,3375995807,1,1⟩],[⟨2,25,960,960,958880289,4,1⟩,⟨26,184,1000,7320,4722296116,1,1⟩],[⟨2,153,165,6080,3641696959,4,1⟩,⟨154,184,6120,7320,6072307391,1,1⟩]] ++ arcRows 184 73 3 0x22c89aebb90208b1c10cbfd6c22c571d9f3f308b0f8f95b7a822c25a5a2b3b0830354f33f1c22bf5491e463082f76177570020bc60a4f34e082ebb5adb7fc20b97eb556fd082e0521a78f820b6aee31102082d5373960c820b3f14bf6a7082ca657d1d1420b1460b7afb082bfdd4e5a7420aead3a708e082b59f0ab91c20ac26eec1a8082abab03987420a9b33b1d84082a2017cb3982227522e98e308898a2aa87a4222503d440190888f8eb07ba82221b4a2dc660888292cf33f8221f995e5afb0887a4a88357c221d907e07e6088724bc4124c221b99f94cc20886a9652c7142219b5c084f90886329e63d5c2217e3bc086e0885c060e333c221623cb13de088552a3393e0221475c28c020884e959335202212d96b98b7082484737f1ac20914e821695082423df41b18208fd4b2de9608238527916b4208d6c152d26082331e18864c208c26e191d10822e285a3f34208af112bda2082296f08ea842089ca0f906408224ef8e80fc2088b125912408220a6eaf9902087a586a7660821c91ab82dc2086a647069108218abe2c42420853c541767082133c2930602084641cf92a0820fed887cc8208394ad73e50820cbf4128a82082cc9961e708209ab51fe8c2202079f2b82
def far : List (List Window) := arcBlanks 113 (arcRows 113 12 36 0x823def5ee4c8208f09877a820823a63375758208e29abae4008236f086c6a4208d5030567d08233975f64d0208c7d1839c40823057c4e390208bb06255370822d31ab2154208aea0983ab) 36 0
theorem valid : Taxed ndx9 184 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_11_4
def nr8Y : GardenThird := ⟨ndx9,184,78,Pour13_11_4.valid,tinyLast,0,by decide +kernel⟩
def ndy1 : Trial := ⟨2288,25,8,10,[5]⟩
namespace Pour13_12_4
def home : List (List Window) := [[⟨6,27,1040,1040,704073792,1,1⟩,⟨28,183,1080,7280,3335679640,1,1⟩],[⟨2,49,1920,1920,1337896255,4,1⟩,⟨50,183,1960,7280,4666000204,1,1⟩],[⟨2,168,165,6680,3783656750,4,1⟩,⟨169,183,6720,7280,6000099151,1,1⟩]] ++ arcRows 183 73 3 0x22c811b48e2208b19f680ce8422c4ede37ccc08b0d8a0d2f8c22c1db846a410830163ae1dd822bedabd3849082f583f7d6dc20bbebb21bd1082e9eb77a22420b90e857a6a082de9ab33cd420b64357c267082d392282e6c20b38a473cda082c8d24b02fc20b0e36fd87c082be5b8666f820ae4eeaec5d082b42e3a1fc020abcccef122082aa4ab9db8c20a95d2f2f59082a0b14bd27820a7001b613c08297622731a820a4b59f45fe0888e5d72486822216d11b4d8088817bb453d0221f555bfcdf0887941783d20221d4ff28cc50887150613580221b5ccdb9bc08869a8430ee422197bdede8d0886248d3d98c2217ad0f675a0885b31a7cfd82215f03fbaef08854622cb18422144545fe550884dd9a482682212abecaff708247971fa2cc209123f118680824199763cd4208fad01905508237c5917ff4208d4a28da0b082329b921a3c208c078808570822db00a96ec208ad442357c0822900cc2e0c2089afbfe5b0082248b4763bc208899503ec9082204c828ef820879026b6a20821c4110e51020869358f29108218650a899c20852d3cbd2c08213043f6b902084573f3d460820fbe8400b020838a08f0a40820c9921d5402082c42e5eef082098e1a0670220201572d25
def far : List (List Window) := arcBlanks 113 (arcRows 113 13 35 0x208f67c845020823bd6e3f4f4208e854172c608238598a4d34208da91d178508234f5c6032c208cd36016af08231aba39154208c040bb5bd0822e7b20537c208b3b1d46ad0822b64291fa0208a788dc9da) 35 0
theorem valid : Taxed ndy1 183 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_12_4
def nr80 : GardenThird := ⟨ndy1,183,78,Pour13_12_4.valid,tinyLast,0,by decide +kernel⟩
def ndy3 : Trial := ⟨2244,26,8,10,[4]⟩
namespace Pour13_13_4
def home : List (List Window) := [[⟨5,27,1040,1040,697293068,1,1⟩,⟨28,182,1080,7240,3294486134,1,1⟩],[⟨2,66,2600,2600,1540491528,4,1⟩,⟨67,182,2640,7240,4608480573,1,1⟩]] ++ arcRows 182 74 2 0x8b1e1d9c498022c5f5f872aa08b11a365b58022c2e00ef01d08b056e773f6c22bfdb8ac81208af97f69e71420bce8916a7d082edd6d00ccc20ba07468f22082e27534ea0c20b737cc1133082d75b1bf4ec20b47a41c543082cc89002b7420b1cec548b8082c1ff5342b820af3571c9aa082b7be7cb5a420acae5fc60d082adc6d8ae1c20aa39a4c0c5082a418b6c2e420a7d752eb190829ab458839c20a58778c0bd0829199efcb1022234a20946e08884928d94202220184b0d750887c4200d1f4221e0d429941088743a4667dc221c146c2d8b0886c7b437310221a2dbdbafa0886504c178d822185925d6d60885dd66a9a582216968ab70508856efc53d602214e5c9099908850502f1cbc221346b2a4b308849f6d7b46c2091b90d0c3108243e2ba015c20903c8fcba80823e129591b4208dcd936659082349ea2b8d8208c85b26fe30822f9e860e3c208b4d6565620822adbb0887c208a242243930822653caf46020890946d84808222041888d82087fc16595c0821de96d72342086fbb71b330821a00261c1820860730877808214775a74d82084b2cbb43f08211287413342083e3a0c4870820dfcab57c820831c8cb11b0820aee54d39c20825c1041f608807ec247e5c2200e8a3f8ec
def far : List (List Window) := arcBlanks 112 (arcRows 112 13 35 0x208f38be2a790823b1fb78c24208e58b0d48c08237ac1ff8f0208d7ef42ac00823451d7b748208cab8da1cd0823110ed9450208bde7f175c0822de9615b28208b17c67cfa0822adb226f58208a575d7a50) 35 0
theorem valid : Taxed ndy3 182 78 :=
  TaxSpeed.sound (M:=home) (N:=far) (by decide +kernel)
end Pour13_13_4
def nr82 : GardenThird := ⟨ndy3,182,78,Pour13_13_4.valid,tinyLast,0,by decide +kernel⟩
def nr8V : ℕ → ℕ → GardenThird
  | 11, 3 => nr8X
  | 12, 3 => nr8Z
  | 13, 3 => nr81
  | 14, 3 => nr83
  | 6, 4 => nr84
  | 7, 4 => nr85
  | 8, 4 => nr86
  | 9, 4 => nr87
  | 10, 4 => nr8W
  | 11, 4 => nr8Y
  | 12, 4 => nr80
  | 13, 4 => nr82
  | _, _ => tinyGardenThird
theorem nma3 : GardenFour 13 4 := by
  refine ⟨our13,195,82,37577373216876144,nr8V,
    ⟨by decide,by decide,Biv.nw4V⟩,Pour13.valid,?_⟩
  decide +kernel
end Aster71.Tests
end
