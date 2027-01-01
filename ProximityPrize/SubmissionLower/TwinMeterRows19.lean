import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.EntryPocket
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
section
-- TwinMeter
section TwinMeter
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
  clear * - hp hh; omega
 have hk:altitude 131994 (H*F)<M*178286:=by
  rw[altitude_mul hH h0]
  have:=Nat.mul_le_mul_right (altitude 131994 H) (show 1≤r from hr)
  clear * - hp hh this; omega
 have had:accepts (grid ρ) (word ρ fam) M (H^r*F):=by
  intro i
  rw[map_mul,map_pow]
  refine(pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw[mul_comm (μ i)];clear * -; omega)).trans ?_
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
section TwinProof
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
 clear * - hx'; omega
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
  clear * - hl h hi; omega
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
section Arc181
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
  (by change 2000*index H*1000000000000≤2360*index H*1000000000000;clear * - hs hp hnonempty hu; omega:focusOnly.price (index H)≤primary.price (index H)).trans_lt hH.large⟩).focus g hr
  PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
 exact⟨H,⟨h₁.toAtom,h₁.full,by rw[←sites_one];exact hH.large⟩,h₁.possible (W:=broad) hr hi.2,hi.1,hh⟩
end Aster71.Raw
end
end
end Arc181
section BillAdvance
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
  clear * - fee; omega
 obtain⟨Q,hQ⟩:=src.seed.retry_two q.toSetup hG h hn hm cut
 obtain⟨hq,hq'⟩:=hQ.focus q src.seed (hv _ _).1 hp
 exact hq.reject q src.seed
  (graph_sound (of_decide_eq_true (limits_sound (hv _ _).2 (hq.possible src.seed hq'))))
end Aster71.Contact
end
end BillAdvance
end
section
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
   clear * - hsum hrank hv; omega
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
   clear * -; omega
 have hf:altitude 131994 (H^r*F)<M*178286:=by
  rw[hx]
  clear * - hp hh; omega
 have hk:altitude 131994 (H*F)<M*178286:=by
  rw[altitude_mul hH h0]
  have:=Nat.mul_le_mul_right (altitude 131994 H) (show 1≤r from hr)
  clear * - hp hh this; omega
 have had:accepts (grid ρ) (word ρ fam) M (H^r*F):=by
  intro i
  rw[map_mul,map_pow]
  refine(pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw[mul_comm (μ i)];clear * -; omega)).trans ?_
  rw[pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
 refine⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
 · rw[totalDegree_mul_of_isDomain hH h0]
   have:=s.reduced.1
   clear * - ht this; omega
 · rw[index_mul hH h0]
   have:=s.reduced.2
   clear * - hu this; omega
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
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by clear * - hh hr; omega)
  unfold limitAt
  clear * - hk hr hv; omega
 refine⟨a,w,l,m,e,M,r,p,q,δ,δ₀+slope*L,x,o,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,ho,
  allowed_down had hr hh,hb,Good.trapezoidAffine had hi hj (corner_sound hw hu h₀)
  (corner_sound hw hu h₁) (corner_sound hw hu h₂) (corner_sound hw hu h₃) hh hl hr hd,hp,?_⟩
 have hdiv:q*r*massFast A U≤p*(262144*slope):=by
  have hm':0<262144*p:=by clear * - hp; omega
  have h1:262144*p*slope+(q*r*massFast A U+262144*p-1)%(262144*p) =
    q*r*massFast A U+262144*p-1:=Nat.div_add_mod ..
  have h2:=Nat.mod_lt (q*r*massFast A U+262144*p-1) hm'
  have h3:262144*p*slope=p*(262144*slope):=by ring
  clear * - hp h1 h2 h3; omega
 have hL:q*r*massFast A U*L≤p*(262144*(slope*L)):=by
  have hmul:=Nat.mul_le_mul_right L hdiv
  have h1:p*(262144*slope)*L=p*(262144*(slope*L)):=by ring
  clear * - hmul h1; omega
 have hsub:M*178286≤(M*178286-r*(L+923*b))+r*(L+923*b):=by clear * -; omega
 have hqsub:=Nat.mul_le_mul_left q (Nat.mul_le_mul_right (massFast A U) hsub)
 have heq1:p*(262144*(δ₀+slope*L))=p*(262144*δ₀)+p*(262144*(slope*L)):=by ring
 have heq2:q*(((M*178286-r*(L+923*b))+r*(L+923*b))*massFast A U) =
   q*((M*178286-r*(L+923*b))*massFast A U)+q*r*massFast A U*L+q*r*(923*b)*massFast A U:=by ring
 rw[deg_fast hU,mass_fast hU]
 clear * - hs hL hqsub heq1 heq2; omega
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
set_option maxHeartbeats 1982000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
    (by simp[lowerI];omega) (by simp[upperI];change 2*b+W.r≤251 at hb;clear * - hu he hb; omega)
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
 rcases h.foreign _ _ hg.low ht.index_le (by omega) (by clear * - hw hu'; omega) with he|he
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
   (show b≤(shadowTrial W a₁ v₁).width by unfold Trial.width shadowTrial;dsimp;clear * - hb ha; omega)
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
    refine⟨by have h1:=h.1;unfold Below at h1 ⊢;clear * - hf h1; omega,h.2.1,fun L hh h1 h2 h3=> ?_⟩
    obtain⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,hA,hB,hC,hD⟩:=(h.2.2 L hh h1 h2 h3).exists_data
    exact⟨a,w,l,m,e,δ,i,j,x,y,o,o',by unfold Swell.Allows at hx ⊢;clear * - hf hx; omega,hy,hA,hB,hC,hD⟩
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
  rw[index_mul h.prime.ne_zero h'.prime.ne_zero];clear * - hseed hk'; omega
 have hc:(hits fam jets (H*G)).card+251+C.charge (U-Raw.index G)<target:=by
  rw[hits,locus_mul]
  have hb:=(card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
  unfold hits at hb
  change n+251+C.charge (U-Raw.index G)<target at fee
  clear * - hseed hb fee; omega
 obtain⟨Q,hQ⟩:=hr.retry_cap (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
 change 0<C.degree at pa
 change 0<C.width at pv
 change A≤C.degree+G.totalDegree at ca
 change U≤C.width+Raw.index G at cv
 obtain⟨hq,hq'⟩:=hQ.focus_tax q hr C.ready pa pv
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt pa),
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];clear * - hseed ha ca; omega)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt pv),index_mul h.prime.ne_zero h'.prime.ne_zero];clear * - hseed hk' cv; omega) hp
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
  clear * - hseed hk' htR; omega
 have hch:(hits fam jets (H*G*Q)).card+251+T.price (U-Raw.index G-Raw.index Q)<target:=by
  have hle:(hits fam jets (H*G*Q)).card≤(hits fam jets (H*G)).card+(hits fam jets Q).card:=by
   rw[hits,locus_mul];exact card_union_le ..
  have hcost:T.price (U-Raw.index G-Raw.index Q)+T.price (Raw.index Q)≤C.charge (U-Raw.index G):=by
   rw[←Trial.price_add,Nat.sub_add_cancel (by clear * - hseed hk' hu htR; omega:Raw.index Q≤U-Raw.index G)]
   exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
  have hcost':T.price (U-Raw.index G-Raw.index Q)+ (T.price (Raw.index Q)+C.extra)≤C.charge (U-Raw.index G):=by
   rw[←add_assoc,←Trial.price_add,Nat.sub_add_cancel (by clear * - hseed hk' hu htR; omega:Raw.index Q≤U-Raw.index G)]
   exact le_max_right ..
  change _≤T.price (Raw.index Q)+C.extra at hcard
  clear * - hseed hc hle hcost' hcard; omega
 obtain⟨B,hB⟩:=hr.retry_cap (W:=T) q.toSetup hQ.joint hu'' hch
 change 0<L.degree at pa'
 change 0<L.width at pv'
 change C.degree≤L.degree+Q.totalDegree at ca'
 change C.width≤L.width+Raw.index Q at cv'
 obtain⟨hx,hx'⟩:=hB.focus_tax q hr L.ready pa' pv'
  (by rw[limitA,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
     totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];clear * - hseed ha ca ca'; omega)
  (by rw[limitU,ite_eq_right (Nat.ne_of_gt pv'),index_mul hne hq.prime.ne_zero,
     index_mul h.prime.ne_zero h'.prime.ne_zero];clear * - hseed hk' cv cv'; omega) hprior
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
 have hr:r<n:=by clear * - hi; omega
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
 clear * - he; omega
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
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];clear * - hk'; omega
  have hc : (hits fam jets (H*G)).card+251+C.charge (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+251+C.charge (U-Raw.index G)<target at fee
    clear * - hb fee; omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];clear * - ha ca; omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];clear * - hk' cv; omega) hp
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
    clear * - hk' htR; omega
  have hch : (hits fam jets (H*G*Q)).card+251+T.price (U-Raw.index G-Raw.index Q)<target := by
    have hle : (hits fam jets (H*G*Q)).card ≤ (hits fam jets (H*G)).card + (hits fam jets Q).card := by
      rw [hits,locus_mul]; exact card_union_le ..
    have hcost : T.price (U-Raw.index G-Raw.index Q)+T.price (Raw.index Q) ≤ C.charge (U-Raw.index G) := by
      rw [←Trial.price_add,Nat.sub_add_cancel (by clear * - hk' hu htR; omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
    have hcost' : T.price (U-Raw.index G-Raw.index Q)+ (T.price (Raw.index Q)+C.extra) ≤ C.charge (U-Raw.index G) := by
      rw [←add_assoc,←Trial.price_add,Nat.sub_add_cancel (by clear * - hk' hu htR; omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_max_right ..
    change _ ≤ T.price (Raw.index Q)+C.extra at hcard
    clear * - hc hle hcost' hcard; omega
  obtain ⟨B,hB⟩ := hr.retry_cap (W:=T) q.toSetup hQ.joint hu'' hch
  change 0<L.degree at pa'
  change 0<L.width at pv'
  change C.degree ≤ L.degree+Q.totalDegree at ca'
  change C.width ≤ L.width+Raw.index Q at cv'
  obtain ⟨hx,hx'⟩ := hB.focus_tax q hr L.ready pa' pv'
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];clear * - ha ca ca'; omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv'),index_mul hne hq.prime.ne_zero,
         index_mul h.prime.ne_zero h'.prime.ne_zero];clear * - hk' cv cv'; omega) hprior
  exact hx.reject q hr (graph_sound (of_decide_eq_true (limits_sound L.done (hx.possible hr hx'))))

end Aster71.Contact
end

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
