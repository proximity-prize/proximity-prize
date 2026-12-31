import ProximityPrize.SubmissionLower.CoupledSeed
import ProximityPrize.SubmissionLower.TrialChoice
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TwinSlope
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open Aster71.Bevel
open scoped Classical Pointwise

variable{k:Type} [Field k]{A U Y₀ d n:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}

def cropCount(A U Y₀:ℕ):=Bevel.valueCount A U U U (A+U-Y₀)
def cropDegree(A U Y₀:ℕ):=Bevel.valueDegree A U U U (A+U-Y₀)
def cropCost(A U Y₀ m:ℕ):=
 Biv.costFast A U m-Bevel.fastLine A U (min Y₀ ((3*A+U-3*m)/5)) m

/-- The boundary columns may have zero height. The inequality survives truncation. -/
theorem crop_volume(ha:2*U≤A)(hy:2*Y₀≤U)(d n:ℕ):
  n*cropCount A U Y₀≤Bevel.volume A U U U (A+U-Y₀) d n+d*cropDegree A U Y₀:=by
 have h:Bevel.Flat.easy A U (A+U-(A+U-Y₀)) 0:=by
  unfold Bevel.Flat.easy
  omega
 have hf:=(Bevel.Flat.plain_of h).toFit
 have hm:Bevel.Model A U U U:= .plain (by omega) (by omega) le_rfl
 rw[cropCount,cropDegree,valueCount_eq hf hm,valueDegree_eq hf hm,
  Bevel.count,Bevel.degree,Bevel.volume,mul_sum,←sum_add_distrib]
 have he:n*(tiles A U U U (A+U-Y₀)).card =
   ∑_x∈tiles A U U U (A+U-Y₀),n:=by rw[sum_const,smul_eq_mul,mul_comm]
 rw[he]
 exact sum_le_sum fun _ _=>by omega

/-- Enlarge the local slope bound only when the closed line formula requires it. -/
theorem crop_fee(ha:2*U≤A)(hy:2*Y₀≤U)(α β:k)(m d n:ℕ):
  finrank k ((stock k A U U U (A+U-Y₀) d n).map (channel α β m))≤cropCost A U Y₀ m:=by
 let y:=min Y₀ ((3*A+U-3*m)/5)
 have hcut:A+U-Y₀≤A+U-y:=Nat.sub_le_sub_left (min_le_left ..) _
 by_cases hh:3*m≤3*A+U
 · have he:Bevel.Flat.easy A U y m:=by
    unfold Bevel.Flat.easy y
    omega
   have hle:stock k A U U U (A+U-Y₀) d n≤frame k A U U U (A+U-y):=by
    intro P hp
    obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=joint_box.mp (stock_le hp)
    exact joint_box.mpr ⟨h₀,h₁,h₂,h₃,h₄.trans hcut⟩
   have hc:=(Bevel.Flat.plain_of he).exact
   rw[full_bulk (by omega) le_rfl,Biv.cost_fast (by omega)] at hc
   have hx:cropCost A U Y₀ m=Bevel.bill A U U U (A+U-y) m:=by
    change Biv.costFast A U m-fastLine A U y m=_
    rw[hc,Nat.add_sub_cancel]
   rw[hx]
   exact(Submodule.finrank_mono (show _≤Bevel.area α β A U U U (A+U-y) m
    from Submodule.map_mono hle)).trans (area_bound ..)
 have he:y=0:=by unfold y;omega
 have hx:cropCost A U Y₀ m=cost A U U m:=by
  change Biv.costFast A U m-fastLine A U y m=_
  rw[Biv.cost_fast (by omega),he,fastLine_eq]
  simp[baseLine]
 rw[hx]
 exact(Submodule.finrank_mono (show _≤rangeAt α β A U U m
  from Submodule.map_mono (stock_full.trans phys_le))).trans (upper_dim ..)

theorem split_crop(ha:2*U≤A)(hy:2*Y₀≤U)
  (hs:(∑i,cropCost A U Y₀ (r₀ i))+d*cropDegree A U Y₀<n*cropCount A U Y₀):
  ∃F∈physical k A U U d n,F≠0∧ ∀i,lineX (pin i)^(r₀ i)∣tube (pin i) (msg i) F:=by
 by_contra! hx
 have ht:=simultaneous (P:=fun i=>Image (pin i) (r₀ i))
  (V:=stock k A U U U (A+U-Y₀) d n)
  (W:=(⊥ : Submodule k (Form k))) (fun i=>channel (pin i) (msg i) (r₀ i))
  (by
   intro F hF he
   rw[Submodule.mem_bot]
   by_contra hn
   obtain⟨i,hi⟩:=hx F (stock_full hF) hn
   exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
 rw[stock_dim,finrank_bot,add_zero] at ht
 have hm:=ht.trans (sum_le_sum (fun i _=>crop_fee ha hy (pin i) (msg i) (r₀ i) d n))
 exact hs.not_ge ((crop_volume ha hy d n).trans (Nat.add_le_add_right hm _))

end Aster71.Contact
end
end TwinSlope
end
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
  < p*columns a w w d n+q*columns A U U d (M*178305-r*L)

theorem TwinMeter.cover{μ:ι→ℕ}
  (h:TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
  (hh:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:TwinGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U M r p q δ):
  (∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬ H∣F∧congruent pin msg (fun i=>m-e*μ i) H F) ∨
  (∃F∈physical k A U U d (M*178305-r*altitude d H),F≠0 ∧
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
 by_cases he:(∑i,rightCost i)<columns A U U d (M*178305-r*altitude d H)
 · exact Or.inr (split_right (r₀:=fun i=>M-r*μ i) he)
 left
 apply split_pick (r₀:=fun i=>m-e*μ i)
 by_contra! hn
 have ht:=Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
 rw[mul_add,add_right_comm] at ht
 exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))

variable{Y₀:ℕ}

private theorem slope_budget{l v a b c i z p q:ℕ}
  (hl:a≤l+v)(hr:b≤ i+c)
  (hs:p*l+q*i≤z):
  p*a+q*b≤z+p*v+q*c:=by
 have he:=Nat.add_le_add (Nat.mul_le_mul_left p hl) (Nat.mul_le_mul_left q hr)
 rw[Nat.mul_add,Nat.mul_add q] at he
 omega

structure SlopeMeter(b u a w m e A U Y₀ M r p q δ:ℕ):Prop where
 degree:b≤a
 width:u≤w
 enough:∃n,m≤n∧Balanced (a-b) (w-u) n
 two:2*U≤A
 narrow:2*Y₀≤U
 tariff:∀j≤b+u,p*shortCost a w (m-e*j)+q*cropCost A U Y₀ (M-r*j)
  ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)

def SlopeGain(d L b u a w m e A U Y₀ M r p q δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
   + q*(d*cropDegree A U Y₀)
  < p*columns a w w d n+q*((M*178305-r*L)*cropCount A U Y₀)

theorem SlopeMeter.cover{μ:ι→ℕ}
  (h:SlopeMeter H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ)
  (hh:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:SlopeGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ):
  (∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬ H∣F∧congruent pin msg (fun i=>m-e*μ i) H F) ∨
  (∃F∈physical k A U U d (M*178305-r*altitude d H),F≠0 ∧
   ∀i,lineX (pin i)^(M-r*μ i)∣tube (pin i) (msg i) F):=by
 let n:=limitAt d (altitude d H) m e
 let rankCost (i:ι):=leftRank H a w d n (m-e*μ i) (pin i) (msg i)
 let rightCost (i:ι):=cropCost A U Y₀ (M-r*μ i)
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
 by_cases he:(∑i,rightCost i)+d*cropDegree A U Y₀ <
   (M*178305-r*altitude d H)*cropCount A U Y₀
 · exact Or.inr (split_crop (r₀:=fun i=>M-r*μ i) h.two h.narrow he)
 left
 apply split_pick (r₀:=fun i=>m-e*μ i)
 by_contra! hn
 exact hg.not_ge (slope_budget hn (le_of_not_gt he) hb)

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
  TwinGain 132051 L b u a w m e A U M r p q δ ∧
  Below b u (a+b) (w+u) n∧M≤186

def SlopeUsable(L b u n A U:ℕ):=
 ∃a w m e Y₀ M r p q δ,0<r ∧
  SlopeMeter b u a w m e A U Y₀ M r p q δ ∧
  SlopeGain 132051 L b u a w m e A U Y₀ M r p q δ ∧
  Below b u (a+b) (w+u) n∧M≤186

structure TwinPlan(b u n A U:ℕ):Prop where
 reduced:A+b≤251∧U+u≤109
 tall:Below b u (251+b) (109+u) n
 care:∀L,132051*b≤L→ L≤(b+u)*178305→TwinUsable L b u n A U∨SlopeUsable L b u n A U

theorem TwinPlan.seed(src:Source ρ fam R E)(h:Rich fam jets R H n)
  (fit:Fits fam 132051)(s:TwinPlan H.totalDegree (Raw.index H) n A U):
  ∃F:Form k,Seed fam jets (H*F)∧F.totalDegree≤A∧Raw.index F≤U:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178305≤altitude 132051 H
 · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 have useBoth:∃a w m e M r:ℕ,0<r ∧
   Below H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) n∧M≤186 ∧
   ((∃F∈physical k a w w 132051 (limitAt 132051 (altitude 132051 H) m e),
     ¬ H∣F∧congruent (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H F) ∨
    (∃F∈physical k A U U 132051 (M*178305-r*altitude 132051 H),F≠0 ∧
     ∀i,lineX (grid ρ i)^(M-r*μ i)∣tube (grid ρ i) (word ρ fam i) F)):=by
  rcases s.care _ (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht) with he|he
  · obtain⟨a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩:=he
    exact⟨a,w,m,e,M,r,hr,hb,hM,hm.cover h.toAtom hμ IRSProfile.card_index hg⟩
  obtain⟨a,w,m,e,Y₀,M,r,p,q,δ,hr,hm,hg,hb,hM⟩:=he
  exact⟨a,w,m,e,M,r,hr,hb,hM,hm.cover h.toAtom hμ IRSProfile.card_index hg⟩
 obtain⟨a,w,m,e,M,r,hr,hb,hM,hcov⟩:=useBoth
 rcases hcov with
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
 have hx (j:ℕ):altitude 132051 (H^j*F)=j*altitude 132051 H+altitude 132051 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
    ih,Nat.succ_mul]
   omega
 have hf:altitude 132051 (H^r*F)<M*178305:=by
  rw[hx]
  omega
 have hk:altitude 132051 (H*F)<M*178305:=by
  rw[altitude_mul hH h0]
  have:=Nat.mul_le_mul_right (altitude 132051 H) (show 1≤r from hr)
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
  exact sample_order (j:=0) (g:=46254) hz (fit z hz) (by decide)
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
  < p*(n*sizeBox a w)+q*((M*178305-r₁*L)*sizeBox A U)

theorem twinLeft.sound(hx:twinLeft d L b u a w m e A U M r₁ p q δ):
  TwinGain d L b u a w m e A U M r₁ p q δ:=by
 have hx':=hx.trans_le (Nat.add_le_add
  (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
  (Nat.mul_le_mul_left q (linear_lower A U d (M*178305-r₁*L))))
 rw[mul_add,mul_add q] at hx'
 unfold TwinGain
 dsimp only
 omega

theorem twinInterpolation(h₁:twinLeft d i b u a w m e A U M r₁ p q δ)
  (h₂:twinLeft d l b u a w m e A U M r₁ p q δ)(h₃:Biv.allowed d l m e)
  (hf:r₁*l≤M*178305)(hi:i≤j)(hl:j≤l):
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
   < p*(n*massFast a w)+q*((M*178305-r₁*L)*massFast A U))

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
 let d:=132051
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
 decide (e*(j+178305-d)+j≤ m*178305∧0<r₁∧r₁*j≤M*178305∧M≤186 ∧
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
 | i,[]=>decide ((b+u)*178305< i)
 | i,x::xs=>x.test b u n A U i && twinSchedule b u n A U (x.high+1) xs

theorem twinSchedule.sound{xs:List TwinStep}(h:twinSchedule b u n A U i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178305):TwinUsable L b u n A U:=by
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
  twinSchedule b u n A U (132051*b) xs

theorem twinTest.sound{xs:List TwinStep}(h:twinTest b u n A U xs=true):
  TwinPlan b u n A U:=by
 rw[twinTest,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨h.1.1,h.1.2,fun _ hi hl=>Or.inl (twinSchedule.sound h.2 hi hl)⟩

variable{Y₀:ℕ}

def slopeLeft(d L b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
  +p*(d*degBox a w)+q*(d*cropDegree A U Y₀)
  < p*(n*sizeBox a w)+q*((M*178305-r₁*L)*cropCount A U Y₀)

theorem slopeLeft.sound(hx:slopeLeft d L b u a w m e A U Y₀ M r₁ p q δ):
  SlopeGain d L b u a w m e A U Y₀ M r₁ p q δ:=by
 have hx':=hx.trans_le (Nat.add_le_add
  (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
  (le_refl _))
 rw[mul_add] at hx'
 unfold SlopeGain
 dsimp only
 omega

theorem slopeInterpolation(h₁:slopeLeft d i b u a w m e A U Y₀ M r₁ p q δ)
  (h₂:slopeLeft d l b u a w m e A U Y₀ M r₁ p q δ)(h₃:Biv.allowed d l m e)
  (hf:r₁*l≤M*178305)(hi:i≤j)(hl:j≤l):
  SlopeGain d j b u a w m e A U Y₀ M r₁ p q δ:=by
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
  (OnLine.fixed r s (q*(d*cropDegree A U Y₀))).below)
 have hd:=((hx.right (sizeBox a w)).scale p).add ((hy.right (cropCount A U Y₀)).scale q)
 exact slopeLeft.sound (hc.strict hd hr h₁ h₂)

def slopeEnd(d L b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 let n:=limitAt d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧U≤A∧d*(w-u)≤n-L ∧
  262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
   +p*(d*degFast a w)+q*(d*cropDegree A U Y₀)
   < p*(n*massFast a w)+q*((M*178305-r₁*L)*cropCount A U Y₀))

theorem slopeEnd.sound(h₀:slopeEnd d L b u a w m e A U Y₀ M r₁ p q δ=true):
  slopeLeft d L b u a w m e A U Y₀ M r₁ p q δ:=by
 simp only[slopeEnd,decide_eq_true_eq] at h₀
 obtain⟨hd,ha,ht,hU,hw,he⟩:=h₀
 unfold slopeLeft
 dsimp only
 rw[columns_fast hd ht hw,deg_fast ha,mass_fast ha]
 exact he

def slopeMeterTest(b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧2*U≤A∧2*Y₀≤U) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (p*costFast a w (m-e*j)+q*cropCost A U Y₀ (M-r₁*j) ≤
   δ+p*costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem slopeMeterTest.sound(h:slopeMeterTest b u a w m e A U Y₀ M r₁ p q δ=true):
  SlopeMeter b u a w m e A U Y₀ M r₁ p q δ:=by
 simp only[slopeMeterTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht,hU,hY⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,hot_sound ht hg,hU,hY,fun j h=> ?_⟩
 unfold shortCost
 rw[cost_fast hw,cost_fast ht]
 exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

structure SlopeStep where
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
 trim:ℕ

def SlopeStep.test(b u n A U i:ℕ)(x:SlopeStep):=
 let d:=132051
 let a:=x.degree
 let w:=x.width
 let m:=x.depth
 let e:=x.charge
 let j:=x.high
 let Y₀:=x.trim
 let M:=x.cover
 let r₁:=x.copies
 let p:=x.first
 let q:=x.second
 let δ:=x.bill
 decide (e*(j+178305-d)+j≤ m*178305∧0<r₁∧r₁*j≤M*178305∧M≤186 ∧
  Tests.Below b u (a+b) (w+u) n) &&
  slopeEnd d i b u a w m e A U Y₀ M r₁ p q δ &&
  slopeEnd d j b u a w m e A U Y₀ M r₁ p q δ && slopeMeterTest b u a w m e A U Y₀ M r₁ p q δ

theorem SlopeStep.sound{x:SlopeStep}(h:x.test b u n A U i=true)
  (hi:i≤L)(hl:L≤x.high):SlopeUsable L b u n A U:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨he,hr,hf,hm,hb⟩,h₁⟩,h₂⟩,hc⟩:=h
 exact⟨_,_,_,_,_,_,_,_,_,_,hr,slopeMeterTest.sound hc,
  slopeInterpolation (slopeEnd.sound h₁) (slopeEnd.sound h₂) ⟨by decide,he⟩ hf hi hl,hb,hm⟩

def slopeSchedule(b u n A U:ℕ):ℕ→ List SlopeStep→Bool
 | i,[]=>decide ((b+u)*178305< i)
 | i,x::xs=>x.test b u n A U i && slopeSchedule b u n A U (x.high+1) xs

theorem slopeSchedule.sound{xs:List SlopeStep}(h:slopeSchedule b u n A U i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178305):SlopeUsable L b u n A U:=by
 induction xs generalizing i with
 | nil=>
  rw[slopeSchedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[slopeSchedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)

def slopeTest(b u n A U:ℕ)(xs:List SlopeStep):=
 decide ((A+b≤251∧U+u≤109)∧Tests.Below b u (251+b) (109+u) n) &&
  slopeSchedule b u n A U (132051*b) xs

theorem slopeTest.sound{xs:List SlopeStep}(h:slopeTest b u n A U xs=true):
  TwinPlan b u n A U:=by
 rw[slopeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨h.1.1,h.1.2,fun _ hi hl=>Or.inr (slopeSchedule.sound h.2 hi hl)⟩

end Aster71.Biv
end
end TwinProof
end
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
