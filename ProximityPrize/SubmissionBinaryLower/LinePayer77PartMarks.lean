import ProximityPrize.SubmissionBinaryLower.LinePayer77PartCenters
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
open Polynomial ubi ucn ubY ubl N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D : ubN} {U : Finset K} {P S : K → K[X]} {r t u g : K[X]}
variable {ix loss : ℕ} {Z₀ : Finset I} {M : Finset L} {d : Option L → uc7}
open Line77 ug2
variable {c : Plan} (h : c.Valid) (graph : udI D U P S r t u g ix loss)
 (ground:Ground M U D P S r t u g) (cap : ∀ i,D.k i ≤ 3)
 (b:Marks D U P S t Z₀ d 40500)
local notation "ι" => algebraMap K L
variable {f e : Option L → List L → L[X]} {u₀ u₁ : I → K}
open ucb udo ucV ucT.Weighted BCHKSSubstitutionVanish
def Grid (D:ubN) (t:K[X]) (f e:Option L->List L->L[X]) (u₀ u₁ : I->K):=
 ∀ i:I,D.k i=2\/(t.eval (BinaryIRSProfile.domain i)≠0/\(D.k i=1\/D.k i=3))->
  f (some (x i)) [y D i]=C (ι (u₀ i))/\e (some (x i)) [y D i]=C (ι (u₁ i))
include b ground cap in
theorem gridMark (pm:Grid D t f e u₀ u₁) (i:I) (hi:i ∈ Ledger.zCT D t) :
 ∃ a,centers c D t d M Z₀ f e u₀ u₁ a=
  Mark (x i) (ι (u₀ i)) (ι (u₁ i)) (c.weight ((d (some (x i))).d.wt [y D i])):=by
 obtain ⟨nz,reg⟩:=(Finset.mem_filter.mp hi).2
 have:=cap i
 have pair:=pm i (by by_cases h:D.k i=2;exact .inl h;exact .inr ⟨reg,by omega⟩)
 have key:target D i ∈ Ledger.qjT D t:=Finset.mem_image_of_mem _ hi
 refine ⟨.inl ⟨target D i,contains b ground key⟩,?_⟩
 simp only [centers,Sum.elim_inl,mult,if_pos key]
 simp only [target,stamp,firstKey,Finset.card_empty,Finset.sum_empty,pair.1,pair.2]
 rfl
include h graph ground cap b in
theorem marks77 {Q:K[X][X][X]} {q:ℕ} (zeros : ∀ i,D.k i=0->i ∈ Z₀)
 (pm:Grid D t f e u₀ u₁)
 (ok : ∀ w a v:K,∀ m:ℕ,(∃ i,centers c D t d M Z₀ f e u₀ u₁ i=Mark (ι w) (ι a) (ι v) m)->
  m<=lineOrd Q w (C a+X^q*C v)) (i:I) :
 2*c.b<=lineOrd Q (BinaryIRSProfile.domain i) (ubx.linePow u₀ u₁ q i) +
  (if i ∈ Z₀ then c.head else 0)+(if i ∈ singles D t then 12000 else 0):=by
 let ord:=lineOrd Q (BinaryIRSProfile.domain i) (ubx.linePow u₀ u₁ q i)
 have mark (m:ℕ) (tag : ∃ a,centers c D t d M Z₀ f e u₀ u₁ a=
  Mark (x i) (ι (u₀ i)) (ι (u₁ i)) m):m<=ord:=ok _ _ _ _ tag
 change 2*c.b<=ord+_+_
 by_cases tz:i ∈ Z₀
 ·have cl:=mark c.cl ⟨.inr (.inl ⟨i,tz⟩),rfl⟩
  rw [if_pos tz]
  have:=h.clHead
  omega
 have nz:D.k i≠0:=fun f => tz (zeros i f)
 have hc:=cap i
 have fund:=h.funding
 by_cases dry:t.eval (BinaryIRSProfile.domain i)=0
 ·have hk:D.k i=1:=by by_contra ht;exact graph.clear i (by omega) dry
  have mem:i ∈ pilots D t:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,dry⟩
  have cl:=mark 40000 ⟨.inr (.inr ⟨i,mem⟩),rfl⟩
  unfold Plan.weight at fund
  omega
 have key:i ∈ Ledger.zCT D t:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz,dry⟩
 have lim:=mark _ (gridMark (c:=c) ground cap b pm i key)
 let w:=(d (some (x i))).d.wt [y D i]
 change c.weight w<=ord at lim
 by_cases one:D.k i=1
 ·have s:i ∈ singles D t:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,one,dry⟩
  rw [if_pos s]
  have le:40500<=w:=Nat.cast_le.mp (b.first i key one)
  have one:=h.single
  unfold Plan.weight at lim one
  omega
 have le:70500<=w:=by
  have l:(70500:ℚ)<=wt d (target D i):=by
   by_cases reg:D.k i=2
   ·exact (b.second i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,reg⟩)).ge
   rw [b.last i key (by omega)]
   norm_num
  change (70500:ℚ)<=(w:ℚ) at l
  exact_mod_cast l
 unfold Plan.weight at fund lim
 omega
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
