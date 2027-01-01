import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.Arc014
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.TiltCost7113
import ProximityPrize.SubmissionLower.LinearBigBatch19x11
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterLimits71 -/
section
/-! A finite interval checker for all admissible degrees and indices, bounded by each test's list. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
def check(p:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>p n && check p n
theorem checked{p:ℕ→Bool}(h:check p n=true)(hi:i<n):p i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[check,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · exact h.1
  exact ih h.2 he
def limits(W:Trial)(p:ℕ→ℕ→Bool):=
 check (fun i=>
  let u:=i+3
  check (fun j=>if u≤3*(j+1) then p (j+1) u else true) (W.limit u)) 111
theorem limits_sound{p:ℕ→ℕ→Bool}(h:limits W p=true)
  (ha:possible W b u):p b u=true:=by
 obtain⟨hu,hv,ht,hb⟩:=ha
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 obtain⟨j,rfl⟩:∃j,b=j+1:=⟨b-1,by omega⟩
 have hh:=checked h (show i<111 by omega)
 have he:=checked hh (show j<W.limit (i+3) from hb)
 exact(ite_eq_left ht).symm.trans he
def checkProjection(W:Trial):=
 check (fun i=>
  let u:=i+1
  let s:=2*(W.width-1)
  let v:=2*u-1
  decide (v<s∧projectedI W.width u s v (W.price u))) (109-W.t)
theorem projection_sound(h:checkProjection W=true)
  (hu:0<u)(hv:u+W.t≤109):
  2*u-1<2*(W.width-1) ∧
  projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.price u:=by
 obtain⟨i,rfl⟩:∃i,u=i+1:=⟨u-1,by omega⟩
 have hh:=checked h (show i<109-W.t by omega)
 dsimp only at hh
 exact⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩
def pairI(W V:Trial)(b u n a v:ℕ):=
 let burden:=n+251+V.price (109-u-v)
 let m:=target-burden-1
 V.r≤b+a∧V.t≤u+v∧Ahead b u (primary.price u) V.z ∧
  Ahead a v (W.price v) V.z∧burden<target ∧
  (graphI a v m true∨u≤4∧5≤v∧primary.price v≤ m)
instance:Decidable (pairI W V b u n a v):=by
 unfold pairI
 dsimp only
 infer_instance
theorem pair_sound(h:pairI W V b u n a v):Pair W V b u n a v:=by
 obtain⟨hb,ht,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hb,ht,h₁.sound,h₂.sound,target-(n+251+V.price (109-u-v))-1,by omega,?_⟩
 exact h₄.imp_left graph_sound
end Aster71.Tests
end
end
/- AsterAllocation71 -/
section
/-! Integer certificates for the two complementary tests and the terminal small-factor ranges. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
def nbA3:Trial:=⟨760,17,8,4,[]⟩
def neX5:Trial:=⟨780,13,5,2,[6]⟩
def neX6:Trial:=⟨800,12,5,1,[7]⟩
def neX7:Trial:=⟨900,12,8,4,[]⟩
def neX8:Trial:=⟨970,6,9,6,[]⟩
def neX9:Trial:=⟨990,8,5,1,[11,5]⟩
def neW6:Trial:=⟨1070,3,7,6,[4]⟩
def neW7:Trial:=⟨1070,3,8,8,[]⟩
def neW8:Trial:=⟨1110,2,6,6,[12,5]⟩
def neW9:Trial:=⟨1350,2,5,1,[17,11,3]⟩
def neX0:Trial:=⟨1350,4,8,4,[]⟩
def neX1:Trial:=⟨1450,7,7,4,[]⟩
def neX2:Trial:=⟨1450,12,6,4,[2]⟩
def neX3:Trial:=⟨1600,5,4,2,[18,14,8]⟩
def neX4:Trial:=⟨1600,11,3,2,[15,12,8,2]⟩
def trials:=[primary,nbA3,neX5,neX6,neX7,neX8,neX9,neW6,
 neW7,neW8,neW9,neX0,neX1,neX2,neX3,neX4]
def Complete:= ∀W∈trials,W.Checked
def cascadeI(W V:Trial)(b u n:ℕ):=
 W∈trials∧V∈trials∧W.r≤b∧W.t≤u∧Ahead b u (primary.price u) W.z ∧
  n+251+W.price (109-u)<target ∧
  limits W (fun e v=>decide (graphI e v (W.price v) true∨pairI W V b u n e v))=true ∧
  limits V (fun e v=>decide (graphI e v (V.price v) true))=true
instance:Decidable (cascadeI W V b u n):=by unfold cascadeI;infer_instance
theorem cascade_sound(h:cascadeI W V b u n)(hc:Complete):
  W.Checked∧V.Checked∧Cascade W V b u n:=by
 obtain⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he=> ?_,fun e v he=> ?_⟩
 · exact(of_decide_eq_true (limits_sound h₃ he)).imp graph_sound pair_sound
 exact graph_sound (of_decide_eq_true (limits_sound h₄ he))
def reduced(u:ℕ):ℕ:=([13,15,17,19,20,20]:List ℕ)[u-3]?.getD 0
def threshold(u:ℕ):ℕ:=
 millionBillion (([129,111,113,114]:List ℕ)[u-5]?.getD 0)
def terminal(b u:ℕ):=
 (u=5∧13≤b∧b≤17)∨(u=6∧2≤b∧b≤19) ∨
  (u=7∧3≤b∧b≤20)∨(u=8∧3≤b∧b≤20)
instance:Decidable (terminal b u):=by unfold terminal;infer_instance
def terminalI(b u n:ℕ):=
 terminal b u∧n=threshold u ∧
 (u=5→ graphI b u n false)∧Below b u (251+b) (109+u) n
instance:Decidable (terminalI b u n):=by unfold terminalI;infer_instance
def allocation(b u:ℕ):Trial×Trial×ℕ:=
 if u=3 then (neX4,neX2,millionBillion 40)
 else if u=4 then (neX3,neX1,millionBillion 45)
 else if u=5 then
  if b≤7 then (neW9,neX0,millionBillion 65)
  else if b≤11 then (neX9,neX7,millionBillion 116)
  else if b=12 then (neX6,nbA3,threshold 5)
  else (neX5,nbA3,threshold 5)
 else if u=6 then (neW8,neX8,threshold 6)
 else if u=7 then (neW6,nbA3,threshold 7)
 else (neW7,nbA3,threshold 8)
def doneI(b u:ℕ):=
 let p:=allocation b u
 let n:=p.2.2
 graphI b u (primary.price u) true ∨
  (cascadeI p.1 p.2.1 b u n∧(graphI b u n true∨terminalI b u n))
instance:Decidable (doneI b u):=by unfold doneI;dsimp only;infer_instance
def finalI(b u:ℕ):Bool:=
 if b≤reduced u then decide (doneI b u) else true
end Aster71.Tests
end
end
/- AsterAllocationTable71 -/
section
/-! Closed integer checks for every projected test and the complete complementary allocation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
theorem complete_projection(ht:trials.all checkProjection=true)(hw:W∈trials):
  ∀u:ℕ,0<u→u+W.t≤109 →
   2*u-1<2*(W.width-1) ∧
   projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.price u:=
 fun _ hu hv=>projection_sound (List.all_eq_true.mp ht W hw) hu hv
end Aster71.Tests
end
end
/- AsterRampSum71 -/
section
/-! Exact sum of a positive-part descending arithmetic progression, with no case omitted at a zero endpoint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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
def ramp(m s n:ℕ):=
 let j:=min n (m/s+1)
 (2*j*m-j*(j-1)*s)/2
theorem ramp_raw(m s n:ℕ)(h:∀i:ℕ,i<n→i*s≤ m):
  (2*n*m-n*(n-1)*s)/2= ∑i∈range n,(m-i*s):=by
 have he:(∑i∈range n,(m-i*s))+(∑i∈range n,i)*s=n*m:=by
  rw[sum_mul,←sum_add_distrib]
  conv_rhs=>rw[←card_range n,←smul_eq_mul,←sum_const]
  exact sum_congr rfl (fun i hi=>Nat.sub_add_cancel (h i (mem_range.mp hi)))
 have hf:=congrArg (fun z=>z*s) (sum_range_id_mul_two n)
 have hg:2*n*m=2*(∑i∈range n,(m-i*s))+n*(n-1)*s:=by
  linarith only[he,hf]
 rw[hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
theorem ramp_eq(hs:0<s)(m n:ℕ):
  ramp m s n= ∑i∈range n,(m-i*s):=by
 let j:=min n (m/s+1)
 have he (i:ℕ):i<j↔i<n∧i*s≤ m:=by
  rw[show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
 refine(ramp_raw m s j (fun i hi=>((he i).mp hi).2)).trans ?_
 refine sum_subset (range_mono (min_le_left ..)) fun i hi hn=> ?_
 rw[mem_range] at hi hn
 rw[he] at hn
 omega
theorem cut_range(f:ℕ→ℕ)(hl:l≤ m)(hm:m≤n):
  ∑i∈range n,f i=((∑i∈range l,f i)+(∑i∈range (m-l),f (l+i)))+
   ∑i∈range (n-m),f (m+i):=by
 rw[←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]
end Aster71.Contact
end
end
/- AsterFeeRamp71 -/
section
/-! The bounded contact fee splits into three arithmetic progressions with slopes four, three and one. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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
open Koala73.Geometry.Halyard71
def rowCharge(m n e u:ℕ):=
 let l:=min n (min e (u/3)+1)
 let h:=min n (max l ((u-e)/2+1))
 ramp m 4 l+ramp (m-e-3*l) 3 (h-l)+ramp (m-u-h) 1 (n-h)
theorem rowCharge_eq(m n e u:ℕ):
  rowCharge m n e u= ∑i∈range n,(m-(i+min (min (3*i) (2*i+e)) u)):=by
 let l:=min n (min e (u/3)+1)
 let h:=min n (max l ((u-e)/2+1))
 have hl:l≤h:=by unfold h l;omega
 have hh:h≤n:=by unfold h;omega
 unfold rowCharge
 dsimp only
 rw[ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),cut_range _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   unfold l at *
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   unfold h l at *
   omega
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 unfold h l at *
 omega
def rowFee(a w l m b c d:ℕ):=
 rowCharge m (a+1-(b+c+d)) (l-d) (Tickets.limit b c (w-(b+2*c+3*d)) (l-d))
def rowCols(a d n b c r:ℕ):=
 ramp (n-(b+c+r)*d) d (a+1-(b+c+r))
theorem rows_fee(a w l m:ℕ):
  rows w l (rowFee a w l m)=cost a w l m:=by
 refine rows_eq fun b c d _ _=> ?_
 rw[rowFee,rowCharge_eq]
 rfl
theorem rows_cols(hd:0<d)(a w l n:ℕ):
  rows w l (rowCols a d n)=columns a w l d n:=by
 refine rows_eq fun b c r _ _=> ?_
 rw[rowCols,ramp_eq hd]
 refine sum_congr rfl fun i _=> ?_
 rw[deg_eq,←Nat.sub_add_eq]
 change n-((b+c+r)*d+i*d)=n-d*(i+b+c+r)
 rw[show(b+c+r)*d+i*d=d*(i+b+c+r) by ring]
end Aster71.Contact
end
end
/- AsterSmallRows71 -/
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Retain the exponents with n + b + c + d ≤ 314. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap(n:ℕ):=314-n
theorem top_anti:Antitone topCap:=by
 intro i j hij
 unfold topCap
 omega
def offset (n : ℕ) := if n ≤ 205 then 0 else n-topCap n
def headroom(n g:ℕ):Prop:=n≤205∨g≤topCap n
instance:Decidable (headroom n m):=by unfold headroom;infer_instance
def tiles:=(entries 251 109 30).filter
 (fun x=>x 2+x 3≤47∧headroom x.degree (x 1+x 2+x 3))
theorem tile:x∈tiles↔x.degree≤251∧ord x≤109 ∧
  x 3≤30∧x 2+x 3≤47∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Tickets.Joint.fee 109 30 47 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem keys_card(m:ℕ):(keys m).card=bill m:=by
 simp[keys,card_sigma,bill]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound(α:k)(m:ℕ):
  finrank k (targets α m)≤bill m:=by
 rw[targets,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem key_mem(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤251)(hw:b+2*c+3*d≤109)
  (hd:d≤30)(hc:c+d≤47)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold headroom at htop
  split<;>omega
 let J:=unitJet α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[project_zero]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
   change lineX α^m∣ _ at hh
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤109→d≤30→c+d≤47 →
   h<Tickets.Joint.fee 109 30 47 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤205∨i=q-topCap q:=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       omega
      have hq:q≤251:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤251 by omega,hw,hd,hc,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.Joint.fee 109 30 47 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤251)(hw:b+2*c+3*d≤109)
  (hd:d≤30)(hc:c+d≤47)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤251)(hw:b+2*c+3*d≤109)
  (hd:d≤30)(hc:c+d≤47)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤251) hw hd hc
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (top_anti (by omega))))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem mono_tile(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,hc,htop⟩:=tile.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 rw[deg_eq] at htop
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 seriesSpace k tiles (fun x=>n-d*x.degree)
def heightSum(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance collect_finite:Module.Finite k (collect k d n):=space_finite
theorem collect_physical:collect k d n≤physical k 251 109 30 d n:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem collected(α β:k)(m d n:ℕ):
  (collect k d n).map (channel α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (series_mem.mp hF x hx).1 _
theorem estimate[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  heightSum d n≤Fintype.card ι*bill m+finrank k (vault pin msg m 251 109 30 d n):=by
 rw[show heightSum d n=finrank k (collect k d n) from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=vault pin msg m 251 109 30 d n) (fun i=>channel (pin i) (msg i) m)
  (fun G hG he=>mem_vault.mpr
   ⟨collect_physical hG,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
theorem pick_tile[Fintype ι](pin msg:ι→k)(hh:Fintype.card ι*bill m<heightSum d n):
  ∃F∈vault pin msg m 251 109 30 d n,F≠0:=by
 by_contra! he
 have hz:vault pin msg m 251 109 30 d n= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 have ht:=estimate pin msg m d n
 rw[hz,finrank_bot,Nat.add_zero] at ht
 exact hh.not_ge ht
end Aster71.Contact.JointSeed
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical
/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp(m n r f u:ℕ):=
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 ramp m 4 l+ramp (m-r-3*l) 3 (h-l) +
  ramp (m-(f+r)-2*h) 2 (j-h)+ramp (m-u-j) 1 (n-j)
theorem by_ranges(m n r f u:ℕ)(hr:r≤f)(l h j:ℕ)
  (hl:l≤h)(hh:h≤j)(hj:j≤n)
  (el:∀a,a<n→(a<l↔a≤r∧3*a≤u))
  (eh:∀a,a<n→l≤a→(a<h↔a≤f∧2*a≤u-r))
  (ej:∀a,a<n→h≤a→(a<j↔a≤u-(f+r))):
  ramp m 4 l+ramp (m-r-3*l) 3 (h-l) +
   ramp (m-(f+r)-2*h) 2 (j-h)+ramp (m-u-j) 1 (n-j) =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 rw[ramp_eq Dp,ramp_eq Dp,ramp_eq Dp,ramp_eq Dp]
 conv_rhs=>rw[←Nat.add_sub_of_le hj,sum_range_add,cut_range _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   obtain⟨h1,h2⟩:=(el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
   rw[min_eq_left (show 3*i≤2*i+r by omega),
    min_eq_left (le_min (show 3*i≤ i+f+r by omega) h2)]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:l+i<n:=by omega
   have h1:=mt (el (l+i) hn).mpr (by omega)
   obtain⟨h2,h3⟩:=(eh (l+i) hn (by omega)).mp (by omega)
   rw[min_eq_right (show 2*(l+i)+r≤3*(l+i) by omega),
    min_eq_left (le_min (show 2*(l+i)+r≤l+i+f+r by omega) (show 2*(l+i)+r≤u by omega))]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:h+i<n:=by omega
   have h1:=mt (el (h+i) hn).mpr (by omega)
   have h2:=mt (eh (h+i) hn (by omega)).mpr (by omega)
   have h3:=(ej (h+i) hn (by omega)).mp (by omega)
   rw[min_eq_left (show h+i+f+r≤u by omega),
     min_eq_right (le_min (show h+i+f+r≤3*(h+i) by omega) (show h+i+f+r≤2*(h+i)+r by omega))]
   omega
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 have hn:j+i<n:=by omega
 have h1:=mt (el (j+i) hn).mpr (by omega)
 have h2:=mt (eh (j+i) hn (by omega)).mpr (by omega)
 have h3:=mt (ej (j+i) hn (by omega)).mpr (by omega)
 rw[min_eq_right (show u≤j+i+f+r by omega),
   min_eq_right (le_min (show u≤3*(j+i) by omega) (show u≤2*(j+i)+r by omega))]
 omega
theorem clipped_eq(m n r f u:ℕ)(hr:r≤f):
  clippedRamp m n r f u =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 have hl:l≤h:=le_min (min_le_left ..) (le_max_left ..)
 have hh:h≤j:=le_min (min_le_left ..) (le_max_left ..)
 have hj:j≤n:=min_le_left ..
 have el (a:ℕ) (ha:a<n):a<l↔a≤r∧3*a≤u:=by
  unfold l
  rw[lt_min_iff,and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have eh (a:ℕ) (ha:a<n) (hb:l≤a):a<h↔a≤f∧2*a≤u-r:=by
  unfold h
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have ej (a:ℕ) (ha:a<n) (hb:h≤a):a<j↔a≤u-(f+r):=by
  unfold j
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
 exact by_ranges m n r f u hr l h j hl hh hj el eh ej
/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def reverseRamp(m z n r f u:ℕ):=
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 ramp (m-z) 2 l+ramp (m-z-r-l) 1 (h-l) +
  (j-h)*(m-z-(f+r))+ramp (m+n-1-z-u) 1 (n-j)
theorem reverse_ranges(m z n r f u:ℕ)(hr:r≤f)(l h j:ℕ)
  (hl:l≤h)(hh:h≤j)(hj:j≤n)
  (el:∀a,a<n→(a<l↔a≤r∧3*a≤u))
  (eh:∀a,a<n→l≤a→(a<h↔a≤f∧2*a≤u-r))
  (ej:∀a,a<n→h≤a→(a<j↔a≤u-(f+r))):
  ramp (m-z) 2 l+ramp (m-z-r-l) 1 (h-l) +
   (j-h)*(m-z-(f+r))+ramp (m+n-1-z-u) 1 (n-j) =
   ∑i∈range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 rw[ramp_eq Dp,ramp_eq Dp,ramp_eq Dp]
 conv_rhs=>rw[←Nat.add_sub_of_le hj,sum_range_add,cut_range _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   obtain⟨h1,h2⟩:=(el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
   rw[min_eq_left (show 3*i≤2*i+r by omega),
    min_eq_left (le_min (show 3*i≤ i+f+r by omega) h2)]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:l+i<n:=by omega
   have h1:=mt (el (l+i) hn).mpr (by omega)
   obtain⟨h2,h3⟩:=(eh (l+i) hn (by omega)).mp (by omega)
   rw[min_eq_right (show 2*(l+i)+r≤3*(l+i) by omega),
    min_eq_left (le_min (show 2*(l+i)+r≤l+i+f+r by omega) (show 2*(l+i)+r≤u by omega))]
   omega
 · have st (x y:ℕ):x*y= ∑_i∈range x,y:=by simp
   rw[st]
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:h+i<n:=by omega
   have h1:=mt (el (h+i) hn).mpr (by omega)
   have h2:=mt (eh (h+i) hn (by omega)).mpr (by omega)
   have h3:=(ej (h+i) hn (by omega)).mp (by omega)
   rw[min_eq_left (show h+i+f+r≤u by omega),
     min_eq_right (le_min (show h+i+f+r≤3*(h+i) by omega) (show h+i+f+r≤2*(h+i)+r by omega))]
   omega
 conv_lhs=>rw[←sum_range_reflect]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 have hn:j+i<n:=by omega
 have h1:=mt (el (j+i) hn).mpr (by omega)
 have h2:=mt (eh (j+i) hn (by omega)).mpr (by omega)
 have h3:=mt (ej (j+i) hn (by omega)).mpr (by omega)
 rw[min_eq_right (show u≤j+i+f+r by omega),
   min_eq_right (le_min (show u≤3*(j+i) by omega) (show u≤2*(j+i)+r by omega))]
 omega
theorem reverse_eq(m z n r f u:ℕ)(hr:r≤f):
  reverseRamp m z n r f u =
   ∑i∈range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 have hl:l≤h:=le_min (min_le_left ..) (le_max_left ..)
 have hh:h≤j:=le_min (min_le_left ..) (le_max_left ..)
 have hj:j≤n:=min_le_left ..
 have el (a:ℕ) (ha:a<n):a<l↔a≤r∧3*a≤u:=by
  unfold l
  rw[lt_min_iff,and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have eh (a:ℕ) (ha:a<n) (hb:l≤a):a<h↔a≤f∧2*a≤u-r:=by
  unfold h
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have ej (a:ℕ) (ha:a<n) (hb:h≤a):a<j↔a≤u-(f+r):=by
  unfold j
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
 exact reverse_ranges m z n r f u hr l h j hl hh hj el eh ej
def baseFee(m b c d:ℕ):=
 let s:=109-(b+2*c+3*d)
 let f:=47-(c+d)
 let r:=min (30-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 clippedRamp m (206-(b+c+d)) r f u
theorem base_eq(m b c d:ℕ):
  baseFee m b c d= ∑i∈range (206-(b+c+d)),Tickets.Joint.fee 109 30 47 m i b c d:=by
 dsimp only[baseFee]
 rw[clipped_eq _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
 simp only[min_assoc,min_comm,min_left_comm]
end Aster71.Contact.JointSeed
end
end JointRamp
section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical
/-- Above degree 205 the edge n + b + c + d = 314 cuts each row once. -/
def tailLen(g:ℕ):=min (251-205) (109-g)
def clipped(row:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if c+d≤47 then row b c d else 0
theorem count_rows(F:Shape→ℕ)(row:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,b+2*c+3*d≤109 →
   row b c d= ∑i∈range (206-(b+c+d)+tailLen (b+c+d)),F (vec i b c d)):
  rows 109 30 (clipped row)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine rows_eq fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[deg_eq];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤47
 · simp only[hc,true_and,ite_true,hs b c d hw]
   let t:=206-(b+c+d)+tailLen (b+c+d)
   have ht:t≤251+1-(b+c+d):=by unfold t tailLen;omega
   have eq (i:ℕ) (hi:i<251+1-(b+c+d)):
     headroom (i+b+c+d) (b+c+d)↔i<t:=by
    unfold t tailLen headroom topCap
    omega
   refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
   · refine sum_congr rfl fun i hi=> ?_
     rw[ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
   intro i hi hn
   rw[ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
 simp only[hc,false_and,ite_false,sum_const_zero]
def rowArea(p q b c d:ℕ):=
 ramp (q-(b+c+d)*p) p (206-(b+c+d)+tailLen (b+c+d))
theorem col_rows{p:ℕ}(hp:0<p)(q:ℕ):
  rows 109 30 (clipped (rowArea p q))=heightSum p q:=by
 refine count_rows _ _ ?_
 intro b c d hw
 rw[rowArea,ramp_eq hp]
 refine sum_congr rfl fun i _=> ?_
 rw[deg_eq,←Nat.sub_add_eq]
 change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
 rw[show(b+c+d)*p+i*p=p*(i+b+c+d) by ring]
/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum(F:ℕ→ℕ){t n:ℕ}(h:t≤n):
  (∑i∈range n,F i)-(∑i∈range (n-t),F i) =
  ∑i∈range t,F (n-1-i):=by
 conv_lhs=>lhs;rw[show n=n-t+t by omega,sum_range_add]
 rw[Nat.add_sub_cancel_left]
 conv_lhs=>rw[←sum_range_reflect]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[show n-t+(t-1-i)=n-1-i by omega]
def edgeFee(m b c d:ℕ):=
 let g:=b+c+d
 let s:=109-(b+2*c+3*d)
 let f:=47-(c+d)
 let r:=min (30-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 reverseRamp (m+2*g) 314 (109-g) r f u -
  reverseRamp (m+2*g) 314 (109-g-tailLen g) r f u
theorem edge_eq(m b c d:ℕ)(hw:b+2*c+3*d≤109):
  edgeFee m b c d =
   ∑j∈range (tailLen (b+c+d)),charge m (vec (206-(b+c+d)+j) b c d):=by
 let g:=b+c+d
 let s:=109-(b+2*c+3*d)
 let f:=47-(c+d)
 let r:=min (30-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 change reverseRamp (m+2*g) 314 (109-g) r f u-reverseRamp (m+2*g) 314 (109-g-tailLen g) r f u=_
 have hr:r≤f:=min_le_right ..
 have hlen:tailLen g≤109-g:=min_le_right ..
 rw[reverse_eq _ _ _ _ _ _ hr,reverse_eq _ _ _ _ _ _ hr,endSum _ hlen]
 refine sum_congr rfl fun j hj=> ?_
 have hj':j<tailLen g:=mem_range.mp hj
 have hg:g≤109:=by unfold g;omega
 let i:=109-g-1-j
 let a:=206-g+j
 have he:a+b+c+d=206+j:=by unfold a g;omega
 have ho:offset (a+b+c+d)=2*(206+j)-314:=by
  rw[offset,he,ite_eq_right (by omega),topCap]
  omega
 have hi:a-(2*(206+j)-314)=i:=by unfold a i;omega
 have hg':Tickets.pairedGain i b c s (30-d) f =
   min (min (3*i) (2*i+r)) (min (i+f+r) u):=by
  dsimp only[Tickets.pairedGain,Tickets.gain,r,u]
  simp only[min_assoc,min_comm,min_left_comm]
 rw[charge,deg_eq]
 change m+2*g+i-(314+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
  Tickets.Joint.fee 109 30 47 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
 rw[ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,←hg']
 have hrel:2*g+i+(2*(206+j)-314)+i=314:=by unfold i;omega
 generalize Tickets.pairedGain i b c s (30-d) f=v
 omega
def rowBill(m b c d:ℕ):=baseFee m b c d+edgeFee m b c d
theorem fee_rows(m:ℕ):rows 109 30 (clipped (rowBill m))=bill m:=by
 refine count_rows _ _ ?_
 intro b c d hw
 rw[rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
 refine congrArg₂ Nat.add ?_ rfl
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[charge,deg_eq]
 change _=Tickets.Joint.fee 109 30 47 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
def subtotal(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤30 then
  loop (fun c=>loop (fun b=>g b c d) (109-3*d-2*c+1)) ((109-3*d)/2+1) else 0
def capacity:=clipped (rowArea 131994 (186*178286))
def demand:=clipped (rowBill 186)
end Aster71.Contact.JointSeed
end
end JointRows
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical
theorem sum0:subtotal capacity 0=7841670066312∧subtotal demand 0=26220733 :=Kq
theorem sum4:subtotal capacity 4=6393201929520∧subtotal demand 4=22504981 :=Kq
theorem sum8:subtotal capacity 8=5058791535960∧subtotal demand 8=18823405 :=Kq
theorem sum12:subtotal capacity 12=3847437762816∧subtotal demand 12=15177285 :=Kq
theorem sum16:subtotal capacity 16=2768139487272∧subtotal demand 16=11598621 :=Kq
theorem sum20:subtotal capacity 20=1846901507208∧subtotal demand 20=8233210 :=Kq
theorem sum24:subtotal capacity 24=1099493838060∧subtotal demand 24=5224591 :=Kq
theorem sum28:subtotal capacity 28=536304099240∧subtotal demand 28=2727446 :=Kq
theorem sum32:subtotal capacity 32=0∧subtotal demand 32=0 :=Kq
theorem sum36:subtotal capacity 36=0∧subtotal demand 36=0 :=Kq
end Aster71.Contact.JointSeed
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical
theorem sum1:subtotal capacity 1=7469352244782∧subtotal demand 1=25287506 :=Kq
theorem sum5:subtotal capacity 5=6048554899062∧subtotal demand 5=21581858 :=Kq
theorem sum9:subtotal capacity 9=4744065015870∧subtotal demand 9=17907826 :=Kq
theorem sum13:subtotal capacity 13=3564881472390∧subtotal demand 13=14274370 :=Kq
theorem sum17:subtotal capacity 17=2522796523728∧subtotal demand 17=10734196 :=Kq
theorem sum21:subtotal capacity 21=1644061280898∧subtotal demand 21=7445600 :=Kq
theorem sum25:subtotal capacity 25=941741182674∧subtotal demand 25=4549173 :=Kq
theorem sum29:subtotal capacity 29=426277376136∧subtotal demand 29=2208591 :=Kq
theorem sum33:subtotal capacity 33=0∧subtotal demand 33=0 :=Kq
end Aster71.Contact.JointSeed
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical
theorem sum2:subtotal capacity 2=7103741209836∧subtotal demand 2=24357465 :=Kq
theorem sum6:subtotal capacity 6=5711177085012∧subtotal demand 6=20660561 :=Kq
theorem sum10:subtotal capacity 10=4437170142012∧subtotal demand 10=16994633 :=Kq
theorem sum14:subtotal capacity 14=3290719258020∧subtotal demand 14=13376321 :=Kq
theorem sum18:subtotal capacity 18=2286437287530∧subtotal demand 18=9879616 :=Kq
theorem sum22:subtotal capacity 22=1450822842636∧subtotal demand 22=6675463 :=Kq
theorem sum26:subtotal capacity 26=794212891392∧subtotal demand 26=3901001 :=Kq
theorem sum30:subtotal capacity 30=327126941790∧subtotal demand 30=1729090 :=Kq
theorem sum34:subtotal capacity 34=0∧subtotal demand 34=0 :=Kq
end Aster71.Contact.JointSeed
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical
theorem sum3:subtotal capacity 3=6744977568930∧subtotal demand 3=23430090 :=Kq
theorem sum7:subtotal capacity 7=5381209094826∧subtotal demand 7=19741050 :=Kq
theorem sum11:subtotal capacity 11=4138247521842∧subtotal demand 11=16084266 :=Kq
theorem sum15:subtotal capacity 15=3025091727162∧subtotal demand 15=12484058 :=Kq
theorem sum19:subtotal capacity 19=2062023117516∧subtotal demand 19=9049716 :=Kq
theorem sum23:subtotal capacity 23=1270202634162∧subtotal demand 23=5938986 :=Kq
theorem sum27:subtotal capacity 27=659985543000∧subtotal demand 27=3297722 :=Kq
theorem sum31:subtotal capacity 31=0∧subtotal demand 31=0 :=Kq
theorem sum35:subtotal capacity 35=0∧subtotal demand 35=0 :=Kq
end Aster71.Contact.JointSeed
end
end
end
section
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixBase
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Stream(k:Type) [Field k]:=Form k→Form k
def peak(α:k):Stream k:=fun y=>xx 3+lineX α*y
def atom(α:k)(i h a b c d:ℕ):Stream k:=
 fun y=>peak α y^i*(unitJet α).raw h a b c d
theorem atom_mul(α:k)(i h a b c d j r e f g l:ℕ):
  atom α i h a b c d*atom α j r e f g l =
   atom α (i+j) (h+r) (a+e) (b+f) (c+g) (d+l):=by
 ext1 y
 rw[Pi.mul_apply,atom,atom,atom,pow_add,mul_mul_mul_comm,Jet.raw_mul]
/-- At each power of the fourth derivative, control the degree, the number
of derivative factors, and four weighted sums of their exponents. -/
inductive Pack(α:k) (q g w l p r n:ℕ):Stream k→ Prop where
 | base (i h a b c d:ℕ) (hq:i+a+b+c+d≤q) (hg:i+b+c+d≤g)
   (hw:4*i+b+2*c+3*d≤w)(hl:i+d≤l)(hp:i+c+d≤p)
   (hr:2*i+c+2*d≤r)(hn:i<n):
   Pack α q g w l p r n (atom α i h a b c d)
 | zero:Pack α q g w l p r n 0
 | add {x y:Stream k}:Pack α q g w l p r n x→ Pack α q g w l p r n y→ Pack α q g w l p r n (x+y)
 | sub {x y:Stream k}:Pack α q g w l p r n x→ Pack α q g w l p r n y→ Pack α q g w l p r n (x-y)
variable{q' g g' w' l' p' r' n':ℕ}{x y:Stream k}
theorem Pack.mono(hx:Pack α q g w l p r n x)
  (hq:q≤q')(hg:g≤g')(hw:w≤w')(hl:l≤l')(hp:p≤p')
  (hr:r≤r')(hn:n≤n'):Pack α q' g' w' l' p' r' n' x:=by
 induction hx with
 | base=>exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 | zero=>exact .zero
 | add _ _ h₁ h₂=>exact .add h₁ h₂
 | sub _ _ h₁ h₂=>exact .sub h₁ h₂
theorem Pack.mul(hx:Pack α q g w l p r n x)(hy:Pack α q' g' w' l' p' r' n' y):
  Pack α (q+q') (g+g') (w+w') (l+l') (p+p') (r+r') (n+n'-1) (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ h₁ h₂=>rw[add_mul];exact .add h₁ h₂
 | sub _ _ h₁ h₂=>rw[sub_mul];exact .sub h₁ h₂
 | base=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ h₁ h₂=>rw[mul_add];exact .add h₁ h₂
  | sub _ _ h₁ h₂=>rw[mul_sub];exact .sub h₁ h₂
  | base=>
   rw[atom_mul]
   exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
def Lift(α:k)(i z:ℕ):Prop:=
 ∃x:Stream k,(∀y,lineX α^(5*i)∣x y) ∧
  Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) i
   (atom α i (4*i-z) z 0 0 0-x)
theorem lift_0(α:k):Lift α 1 0:=by
 let v:Stream k:=0+atom α 0 0 1 0 0 0-atom α 0 1 0 1 0 0+atom α 0 2 0 0 1 0-atom α 0 3 0 0 0 1
 refine⟨atom α 1 (4-0) 0 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-0=4-0 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 0 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 1 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 0 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 3 0 0 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem lift_1(α:k):Lift α 1 1:=by
 let v:Stream k:=0+atom α 0 0 1 1 0 0-atom α 0 1 0 2 0 0+atom α 0 2 0 1 1 0-atom α 0 3 0 1 0 1
 refine⟨atom α 1 (4-1) 1 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*xx 1^1*xx 3^1+1*xx 0^1*y^1+1*lineX α^1*xx 2^1*xx 3^1+1*lineX α^1*xx 1^1*y^1+1*lineX α^2*xx 3^2+1*lineX α^2*xx 2^1*y^1+1*lineX α^3*xx 3^1*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-1=4-1 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 1 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 2 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 3 0 1 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem lift_2(α:k):Lift α 1 2:=by
 let v:Stream k:=0+atom α 0 0 1 2 0 0-atom α 0 1 0 3 0 0+atom α 0 2 0 2 1 0-atom α 0 2 1 1 0 1-atom α 0 2 1 1 0 1+atom α 0 1 2 0 0 1
 refine⟨atom α 1 (4-2) 2 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0-1*xx 1^2*xx 2^1+2*xx 0^1*xx 1^1*xx 3^1+1*xx 0^2*y^1-2*lineX α^1*xx 1^1*xx 2^2+1*lineX α^1*xx 1^2*xx 3^1+2*lineX α^1*xx 0^1*xx 2^1*xx 3^1+2*lineX α^1*xx 0^1*xx 1^1*y^1-1*lineX α^2*xx 2^3+1*lineX α^2*xx 1^2*y^1+2*lineX α^2*xx 0^1*xx 3^2+2*lineX α^2*xx 0^1*xx 2^1*y^1-1*lineX α^3*xx 2^2*xx 3^1+2*lineX α^3*xx 1^1*xx 3^2+2*lineX α^3*xx 1^1*xx 2^1*y^1+2*lineX α^3*xx 0^1*xx 3^1*y^1+1*lineX α^4*xx 2^1*xx 3^2+1*lineX α^4*xx 2^2*y^1+2*lineX α^4*xx 1^1*xx 3^1*y^1+1*lineX α^5*xx 3^3+2*lineX α^5*xx 2^1*xx 3^1*y^1+1*lineX α^6*xx 3^2*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-2=4-2 by decide,sub_sub_cancel]
 exact .add (.sub (.sub (.add (.sub (.add (.zero) (.base 0 0 1 2 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 3 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 1 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 1 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 0 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem lift_3(α:k):Lift α 1 3:=by
 let v:Stream k:=0+atom α 0 0 3 0 0 1-atom α 0 1 2 1 0 1-atom α 0 1 2 1 0 1-atom α 0 0 2 1 1 0-atom α 0 0 2 1 1 0+atom α 0 1 1 2 1 0+atom α 0 1 1 2 1 0+atom α 0 1 1 2 1 0-atom α 0 1 2 0 2 0+atom α 0 0 1 3 0 0-atom α 0 1 0 4 0 0
 refine⟨atom α 1 (4-3) 3 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*xx 1^4-3*xx 0^1*xx 1^2*xx 2^1+1*xx 0^2*xx 2^2+2*xx 0^2*xx 1^1*xx 3^1+1*xx 0^3*y^1+1*lineX α^1*xx 1^3*xx 2^1-4*lineX α^1*xx 0^1*xx 1^1*xx 2^2+1*lineX α^1*xx 0^1*xx 1^2*xx 3^1+4*lineX α^1*xx 0^2*xx 2^1*xx 3^1+3*lineX α^1*xx 0^2*xx 1^1*y^1-2*lineX α^2*xx 1^2*xx 2^2+3*lineX α^2*xx 1^3*xx 3^1-1*lineX α^2*xx 0^1*xx 2^3+3*lineX α^2*xx 0^1*xx 1^2*y^1+3*lineX α^2*xx 0^2*xx 3^2+3*lineX α^2*xx 0^2*xx 2^1*y^1-3*lineX α^3*xx 1^1*xx 2^3+2*lineX α^3*xx 1^2*xx 2^1*xx 3^1+1*lineX α^3*xx 1^3*y^1+1*lineX α^3*xx 0^1*xx 2^2*xx 3^1+4*lineX α^3*xx 0^1*xx 1^1*xx 3^2+6*lineX α^3*xx 0^1*xx 1^1*xx 2^1*y^1+3*lineX α^3*xx 0^2*xx 3^1*y^1-1*lineX α^4*xx 2^4-3*lineX α^4*xx 1^1*xx 2^2*xx 3^1+4*lineX α^4*xx 1^2*xx 3^2+3*lineX α^4*xx 1^2*xx 2^1*y^1+5*lineX α^4*xx 0^1*xx 2^1*xx 3^2+3*lineX α^4*xx 0^1*xx 2^2*y^1+6*lineX α^4*xx 0^1*xx 1^1*xx 3^1*y^1-2*lineX α^5*xx 2^3*xx 3^1+3*lineX α^5*xx 1^1*xx 2^1*xx 3^2+3*lineX α^5*xx 1^1*xx 2^2*y^1+3*lineX α^5*xx 1^2*xx 3^1*y^1+3*lineX α^5*xx 0^1*xx 3^3+6*lineX α^5*xx 0^1*xx 2^1*xx 3^1*y^1+1*lineX α^6*xx 2^3*y^1+3*lineX α^6*xx 1^1*xx 3^3+6*lineX α^6*xx 1^1*xx 2^1*xx 3^1*y^1+3*lineX α^6*xx 0^1*xx 3^2*y^1+2*lineX α^7*xx 2^1*xx 3^3+3*lineX α^7*xx 2^2*xx 3^1*y^1+3*lineX α^7*xx 1^1*xx 3^2*y^1+1*lineX α^8*xx 3^4+3*lineX α^8*xx 2^1*xx 3^2*y^1+1*lineX α^9*xx 3^3*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-3=4-3 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.sub (.add (.zero) (.base 0 0 3 0 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 2 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 2 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 0 2 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 1 3 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 4 0 0 Dp Dp Dp Dp Dp Dp Dp)
end Aster71.Contact.Mix
end
end PartP16MixBase
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixPower
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem Lift.join{u v:ℕ}(h:Lift α i z)(h':Lift α u v)(hz:z≤3*i)
  (hv:v≤3*u)(ha:z-2*i+(v-2*u)≤z+v-2*(i+u)):
  Lift α (i+u) (z+v):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 refine⟨x*y,?_,?_⟩
 · intro j
   rw[Pi.mul_apply,mul_add,pow_add]
   exact mul_dvd_mul (hx j) (hy j)
 have t:Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) x:=by
  have h₀:Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) (atom α i (4*i-z) z 0 0 0):=
   .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_sub_cancel] using h₀.sub (he.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
 have s:Pack α (u+v) (u+v) (4*u) u (u+(v-2*u)) (2*u) (u+1) (atom α u (4*u-v) v 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have ha:=(he.mul s).add ((t.mul hf).mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
 rw[sub_mul,mul_sub,sub_add_sub_cancel,atom_mul,show 4*i-z+(4*u-v)=4*(i+u)-(z+v) by omega] at ha
 exact ha.mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem lift_all(α:k)(hz:z≤3*i):Lift α i z:=by
 induction i generalizing z with
 | zero=>
  rw[show z=0 by omega]
  refine⟨atom α 0 0 0 0 0 0,fun _=>by simp,?_⟩
  rw[show 4*0-0=0 by decide,sub_self]
  exact .zero
 | succ i ih=>
  let j:=if 2*(i+1)<z then 3 else min 2 z
  have step (t:ℕ) (ht:t≤3):Lift α 1 t:=by
   interval_cases t
   · exact lift_0 _
   · exact lift_1 _
   · exact lift_2 _
   · exact lift_3 _
  have hj:=step j (by unfold j;split<;>omega)
  have ht:z-j≤3*i∧j≤3*1∧z-j-2*i+(j-2*1)≤z-j+j-2*(i+1)∧z-j+j=z:=by
   unfold j;split<;>omega
  have hh:=(ih ht.1).join hj ht.1 ht.2.1 ht.2.2.1
  rwa[ht.2.2.2] at hh
end Aster71.Contact.Mix
end
end PartP16MixPower
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixTicket
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Tickets.Fourth
variable{S:Submodule k (Stream k)}{o:ℕ}
def block(q:ℕ)(F:Form k):Stream k:=fun _=>homogeneousComponent q F
theorem block_add(F G:Form k):block q (F+G)=block q F+block q G:=by
 ext1;simp only[block,map_add,Pi.add_apply]
theorem block_sub(F G:Form k):block q (F-G)=block q F-block q G:=by
 ext1;simp only[block,map_sub,Pi.sub_apply]
theorem block_zero:block q (0:Form k)=0:=by
 ext1;simp[block]
theorem block_raw(α:k)(h a b c d:ℕ)(he:a+b+c+d=q):
  block q ((unitJet α).raw h a b c d)=atom α 0 h a b c d:=by
 ext1
 simp only[block,homogeneousComponent_of_mem (raw_hom ..),atom,pow_zero,one_mul]
 split<;>first | rfl | omega
theorem filter_pack(ht:(unitJet α).FourthNarrow s w t l p r F):
  Pack α q q w l p r 1 (block q F):=by
 induction ht with
 | zero=>rw[block_zero];exact .zero
 | add _ _ u v=>rw[block_add];exact u.add v
 | sub _ _ u v=>rw[block_sub];exact u.sub v
 | base h a b c d h₁ h₂ h₃ h₄ h₅ h₆=>
  by_cases he:a+b+c+d=q
  · rw[block_raw _ _ _ _ _ _ he]
    exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  have hz:block q ((unitJet α).raw h a b c d)=0:=by
   ext1
   simp only[block,homogeneousComponent_of_mem (raw_hom ..),Pi.zero_apply]
   split<;>first | rfl | omega
  rw[hz];exact .zero
theorem filter_mem(ht:(unitJet α).FourthNarrow s w t l p r F)
  (hs:∀h' a b c d,a+b+c+d=q→s≤b+2*c+3*d→ b+2*c+3*d≤w →
   (s=b+2*c+3*d→t≤c+2*d)→d≤l→c+d≤p→c+2*d≤r →
   atom α i (h+h') (o+a) b c d∈S):
  atom α i h o 0 0 0*block q F∈S:=by
 induction ht with
 | zero=>rw[block_zero,mul_zero];exact S.zero_mem
 | add _ _ u v=>rw[block_add,mul_add];exact S.add_mem u v
 | sub _ _ u v=>rw[block_sub,mul_sub];exact S.sub_mem u v
 | base h' a b c d h₁ h₂ h₃ h₄ h₅ h₆=>
  by_cases he:a+b+c+d=q
  · rw[block_raw _ _ _ _ _ _ he,atom_mul,Nat.add_zero,zero_add,zero_add,zero_add]
    exact hs _ _ _ _ _ he h₁ h₂ h₃ h₄ h₅ h₆
  have hz:block q ((unitJet α).raw h' a b c d)=0:=by
   ext1
   simp only[block,homogeneousComponent_of_mem (raw_hom ..),Pi.zero_apply]
   split<;>first | rfl | omega
  rw[hz,mul_zero];exact S.zero_mem
theorem filter_dvd(hf:lineX α^m∣F)(y:Form k):lineX α^m∣block q F y:=by
 rw[block,lineX,←map_pow,C_dvd_iff_dvd_coeff]
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hf
 intro x
 rw[coeff_homogeneousComponent]
 split
 · exact hf x
 exact dvd_zero _
theorem buy(α:k)(hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:u=capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))(h:ℕ):
  ∃G,lineX α^(a+u+h)∣G ∧
   (unitJet α).FourthNarrow (b+2*c+3*d) w (c+2*d+1) l p r (G-(unitJet α).raw h a b c d):=by
 obtain⟨v,hv,he⟩:=allocate (contact α) hg
 have ht:(unitJet α).FourthNarrow (3*d) (3*d) (2*d) d d (2*d) ((unitJet α).raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
 have hm:=he.mul ht
 simp only[sub_mul,Jet.raw_mul,zero_add,Nat.add_zero] at hm
 refine⟨v*(unitJet α).raw h 0 0 0 d,?_,hm.expand (by omega) (by omega) (by omega) (by omega) (by omega)⟩
 rw[pow_add,Jet.raw]
 exact mul_dvd_mul hv (show(unitJet α).t^h∣ _ by simp)
end Aster71.Contact.Mix
end
end PartP16MixTicket
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixTrade
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Tickets.Fourth
variable{S:Submodule k (Stream k)}{o g:ℕ}
theorem spend(hi:g≤ i)(hz:z≤3*g)
  (ht:m≤5*g+o+u)(hf:lineX α^u∣F)
  (hp:Pack α q q w l p r 1 (block q F))
  (kill:∀x:Stream k,(∀y,lineX α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+z+o+q) (i+z+q) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x→x∈S):
  atom α i (4*g-z) (z+o) 0 0 0*block q F∈S:=by
 obtain⟨x,hx,he⟩:=lift_all α hz
 have ha:Pack α (i-g+o) (i-g) (4*(i-g)) (i-g) (i-g) (2*(i-g)) (i-g+1)
   (atom α (i-g) 0 o 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have hc:=low _ (((he.mul ha).mul hp).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
 have hd:x*atom α (i-g) 0 o 0 0 0*block q F∈S:=by
  apply kill
  intro y
  refine(pow_dvd_pow _ ht).trans ?_
  rw[Pi.mul_apply,Pi.mul_apply,pow_add,pow_add]
  refine mul_dvd_mul (mul_dvd_mul (hx y) ?_) (filter_dvd hf y)
  rw[atom,Jet.raw]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (contact α).first _) _) _) _) _) _
 rw[sub_mul,sub_mul,atom_mul,Nat.add_sub_of_le hi,Nat.add_zero] at hc
 simpa only[sub_add_cancel] using S.add_mem hc hd
theorem trade(hi:g≤ i)(hz:z≤3*g)
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:u=capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))
  (ht:m≤5*g+o+(a+u+h))
  (kill:∀x:Stream k,(∀y,lineX α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+z+o+(a+b+c+d)) (i+z+(a+b+c+d)) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x→x∈S)
  (late:∀h' a' b' c' d',a'+b'+c'+d'=a+b+c+d→ b+2*c+3*d≤b'+2*c'+3*d' →
   b'+2*c'+3*d'≤w→(b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   d'≤l→c'+d'≤p→c'+2*d'≤r →
   atom α i (4*g-z+h') (z+o+a') b' c' d'∈S):
  atom α i (4*g-z+h) (z+o+a) b c d∈S:=by
 obtain⟨F,hF,hn⟩:=buy α hw hd hc hr hg h
 have hg₀:(unitJet α).FourthNarrow (b+2*c+3*d) w (c+2*d) l p r ((unitJet α).raw h a b c d):=
  .base _ _ _ _ _ le_rfl hw (by omega) hd hc hr
 have hm:=(hn.expand le_rfl (Nat.le_succ _) le_rfl le_rfl le_rfl).add hg₀
 rw[sub_add_cancel] at hm
 have he:=spend hi hz ht hF (filter_pack (q:=a+b+c+d) hm) kill low
 have hL:=filter_mem (i:=i) (h:=4*g-z) (o:=z+o) (S:=S) (q:=a+b+c+d) hn late
 rw[block_sub,block_raw _ _ _ _ _ _ rfl,mul_sub,atom_mul,Nat.add_zero,zero_add,zero_add,zero_add] at hL
 simpa only[sub_sub_cancel] using S.sub_mem he hL
end Aster71.Contact.Mix
end
end PartP16MixTrade
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixCut
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Tickets.Fourth
variable{B g x y:ℕ}
structure Line where
 b:ℕ
 c:ℕ
 s:ℕ
 e:ℕ
 f:ℕ
 r:ℕ
namespace Line
def gain(L:Line)(x y:ℕ):=
 capGain x L.b L.c L.s L.e (L.f-y) L.r
theorem mono(L:Line)(h:x≤y)(hu:v≤u):L.gain x u≤L.gain y v:=by
 unfold gain capGain Tickets.pairedGain Tickets.gain Tickets.limit
 dsimp only
 gcongr
theorem triple(L:Line):L.gain x y≤3*x:=by
 exact(min_le_left ..).trans ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))
def room(B x:ℕ):=min x (B-x)
def Ready(L:Line)(m B x g:ℕ):Prop:=
 ∃z,z≤3*g∧z≤room B x∧z-2*g≤L.f ∧
  4*g-z+g≤ m-(x+L.gain (room B x) 0) ∧
  L.gain (room B x) 0≤L.gain (room B x-z) (z-2*g)
/-- Select a prefix on which an order-g product fits. -/
def test(L:Line)(B u t g z:ℕ):Bool:=
 decide (t+2*z≤B∧z-2*g≤L.f∧u≤L.gain (min t (B-(t+2*z))) (z-2*g))
def trim(L:Line)(B u t g:ℕ):ℕ→ℕ
 | 0=>0
 | j+1=>if L.test B u t g (j+1) then j+1 else L.trim B u t g j
theorem trimmed(L:Line)(B u t g n:ℕ):
  L.trim B u t g n≤n∧(L.trim B u t g n=0∨L.test B u t g (L.trim B u t g n)):=by
 induction n with
 | zero=>exact⟨le_rfl,Or.inl rfl⟩
 | succ n ih=>
  rw[trim]
  split
  · exact⟨le_rfl,Or.inr ‹_›⟩
  exact⟨Nat.le_succ_of_le ih.1,ih.2⟩
def front(L:Line)(m B g:ℕ):=
 let u:=L.gain m 0
 if 5*g+u≤ m then
  let t:=m-(5*g+u)
  t+1+L.trim B u t g (3*g)
 else 0
def back(m B g:ℕ):=(3*B+5*g+1-m)/2
theorem from_front(L:Line)(hx:x<L.front m B g):L.Ready m B x g:=by
 let u:=L.gain m 0
 let t:=m-(5*g+u)
 have he:5*g+u≤ m∧x<t+1+L.trim B u t g (3*g):=by
  unfold front at hx
  dsimp only at hx
  split at hx
  · exact⟨‹_›,hx⟩
  omega
 have ht:t+5*g+u=m:=by unfold t;omega
 have h₀:=L.trimmed B u t g (3*g)
 have hm:L.gain (room B x) 0≤u:=L.mono (show room B x≤ m by unfold room;omega) le_rfl
 by_cases hv:x≤t
 · exact⟨0,by omega,by omega,by omega,by omega,by simp⟩
 let z:=L.trim B u t g (3*g)
 have hz:z≤3*g:=h₀.1
 have h₁:L.test B u t g z:=h₀.2.resolve_left (by omega)
 rw[test,decide_eq_true_eq] at h₁
 refine⟨x-t,by omega,by unfold room;omega,by omega,by omega,hm.trans (h₁.2.2.trans ?_)⟩
 apply L.mono
 · unfold room;omega
 omega
theorem from_back(L:Line)(hx:back m B g≤x)(hb:x≤B):L.Ready m B x g:=by
 have hh:L.gain (room B x) 0≤3*(B-x):=L.triple.trans (by unfold room;omega)
 unfold back at hx
 exact⟨0,by omega,by omega,by omega,by omega,by simp⟩
end Line
end Aster71.Contact.Mix
end
end PartP16MixCut
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixFee
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{B g x y:ℕ}
namespace Line
def tick(L:Line)(m B x g:ℕ):=
 if x<L.front m B g∨back m B g≤x then 1 else 0
def saving(L:Line)(m B x i:ℕ):= ∑j∈range i,L.tick m B x (j+1)
def price(L:Line)(m B x i:ℕ):=
 m-(x+L.gain (room B x) 0)-L.saving m B x i
theorem choose(L:Line)(m i:ℕ)(hb:x≤B):
  ∃g,L.saving m B x i≤g∧g≤ i∧L.Ready m B x g:=by
 induction i with
 | zero=>
  exact⟨0,by simp[saving],le_rfl,0,le_rfl,by omega,by omega,by omega,by simp⟩
 | succ i ih=>
  obtain⟨g,hg,hi,hr⟩:=ih
  rw[saving,sum_range_succ,tick]
  unfold saving at hg
  split
  · rename_i h
    exact⟨i+1,by omega,le_rfl,h.elim L.from_front (fun hx=>L.from_back hx hb)⟩
  exact⟨g,by omega,by omega,hr⟩
theorem price_eq(L:Line)(m i:ℕ)(hb:x≤B):
  L.price m B x i+L.saving m B x i=m-(x+L.gain (room B x) 0):=by
 obtain⟨g,hg,_,z,_,_,_,hz,_⟩:=L.choose m i hb
 unfold price
 omega
def bonus(L:Line)(m B n i:ℕ):=
 loop (fun j=>min n (L.front m B (j+1))+(n-max (L.front m B (j+1)) (back m B (j+1)))) i
theorem bonus_eq(L:Line)(m B n i:ℕ):
  L.bonus m B n i= ∑x∈range n,L.saving m B x i:=by
 rw[bonus,loop_eq]
 simp only[saving]
 rw[sum_comm (s:=range n)]
 refine sum_congr rfl fun j _=> ?_
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,tick,←ih]
  split<;>omega
end Line
variable{D W H P R K N:ℕ}
def lane(w l p r b c d:ℕ):Line:=
 ⟨b,c,w-(b+2*c+3*d),l-d,p-(c+d),r-(c+2*d)⟩
def due(i m w l p r K a b c d:ℕ):=
 (lane w l p r b c d).price m (K-2*(b+c+d)) a i
theorem exchange{S:Submodule k (Stream k)}
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (ht:a+b+c+d+(b+c+d)≤K)(hh:due i m w l p r K a b c d≤h)
  (kill:∀x:Stream k,(∀y,lineX α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+a+b+c+d) (i+K-(a+b+c+d)) (4*i+w) (i+l) (i+p) (2*i+r) i x→x∈S)
  (late:∀h' a' b' c' d',a'+b'+c'+d'=a+b+c+d→ b+2*c+3*d≤b'+2*c'+3*d' →
   b'+2*c'+3*d'≤w→(b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   d'≤l→c'+d'≤p→c'+2*d'≤r→a'+b'+c'+d'+(b'+c'+d')≤K →
   atom α i h' a' b' c' d'∈S):
  atom α i h a b c d∈S:=by
 let L:=lane w l p r b c d
 let B:=K-2*(b+c+d)
 let A:=Line.room B a
 let o:=a-A
 obtain⟨g,hg,hi,z,hz,hA,hp,hx,he⟩:=L.choose m i (show a≤B by unfold B;omega)
 change z≤A at hA
 change z-2*g≤p-(c+d) at hp
 change m-(a+L.gain A 0)-L.saving m B a i≤h at hh
 change 4*g-z+g≤ m-(a+L.gain A 0) at hx
 change L.gain A 0≤L.gain (A-z) (z-2*g) at he
 have ha:A≤a∧A+2*(b+c+d)+a≤K:=by unfold A Line.room B;omega
 have h₀:z+o+(A-z)=a:=by unfold o;omega
 have h₁:4*g-z+(h-(4*g-z))=h:=by omega
 have hu:L.gain (A-z) (z-2*g)=Tickets.Fourth.capGain (A-z) b c (w-(b+2*c+3*d)) (l-d)
   (p-(z-2*g)-(c+d)) (r-(c+2*d)):=by
  unfold L lane Line.gain
  dsimp only
  rw[show p-(c+d)-(z-2*g)=p-(z-2*g)-(c+d) by omega]
 rw[←h₁,←h₀]
 refine trade hi hz hw hd (by omega) hr hu (by omega) kill (fun x hx=>low x ?_) ?_
 · exact hx.mono (by omega) (by omega) le_rfl le_rfl (by omega) le_rfl le_rfl
 intro h' a' b' c' d' ht' hw' hw'' he' hd' hc' hr'
 exact late _ _ _ _ _ (by omega) hw' hw'' he' hd' (by omega) hr' (by omega)
end Aster71.Contact.Mix
end
end PartP16MixFee
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
namespace Aster71.Contact.JointSeed
def reduceR(e f t:ℕ):=min (min e f) (min (f+min e f) t/2)
def reduceF(e f t:ℕ):=min (f+min e f) t-reduceR e f t
def reduceU(b c s e f t:ℕ):=
 let r:=min e f
 min (min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))) (min (s+t) (s+(b+t)/2))
theorem reduceRF(e f t:ℕ):reduceR e f t≤reduceF e f t:=by
 unfold reduceF reduceR
 omega
theorem capEq(i b c s e f p:ℕ):
  Tickets.Fourth.capGain i b c s e f p =
  let t:=min (2*p) (p+min e c)
  let r:=reduceR e f t
  let j:=reduceF e f t
  let u:=reduceU b c s e f t
  min (min (3*i) (2*i+r)) (min (i+j+r) u):=by
 have mid (x y r:ℕ):
   min (min (3*i) (2*i+r)) (min (i+x+r) (i+y)) =
    min (min (3*i) (2*i+min r (min (x+r) y/2)))
     (i+(min (x+r) y-min r (min (x+r) y/2))+min r (min (x+r) y/2)):=by
  have:=min_le_right r (min (x+r) y/2)
  omega
 dsimp only[Tickets.Fourth.capGain,Tickets.pairedGain,Tickets.gain,reduceF,reduceR,reduceU]
 generalize Tickets.limit b c s (min e f)=v
 generalize min (2*p) (p+min e c)=t
 generalize min e f=r
 have ht:=mid f t r
 rw[←min_assoc (min (3*i) _) (i+_+_) _ , ←ht]
 simp only[min_assoc,min_left_comm,min_comm]
end Aster71.Contact.JointSeed
section PartP16MixSum
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{B:ℕ}
namespace Line
open JointSeed
def t₀(L:Line):=min (2*L.r) (L.r+min L.e L.c)
def small(L:Line):=reduceR L.e L.f L.t₀
def middle(L:Line):=reduceF L.e L.f L.t₀
def last(L:Line):=reduceU L.b L.c L.s L.e L.f L.t₀
def left(L:Line)(m n:ℕ):=clippedRamp m n L.small L.middle L.last
def right(L:Line)(m B n:ℕ):=reverseRamp m B n L.small L.middle L.last
theorem gain_eq(L:Line)(x:ℕ):
  L.gain x 0=min (min (3*x) (2*x+L.small)) (min (x+L.middle+L.small) L.last):=by
 unfold gain
 rw[Nat.sub_zero]
 exact capEq ..
theorem left_eq(L:Line)(m n:ℕ):
  L.left m n= ∑x∈range n,(m-(x+L.gain x 0)):=by
 rw[left,clipped_eq _ _ _ _ _ (show L.small≤L.middle from reduceRF ..)]
 simp only[gain_eq]
theorem right_eq(L:Line)(m B n:ℕ):
  L.right m B n= ∑x∈range n,(m+x-(B+L.gain x 0)):=by
 rw[right,reverse_eq _ _ _ _ _ _ (show L.small≤L.middle from reduceRF ..)]
 simp only[gain_eq]
def sum(L:Line)(m B n i:ℕ):=
 let t:=min n (B/2+1)
 let u:=B+1-t
 L.left m t+(L.right m B u-L.right m B (u-(n-t)))-L.bonus m B n i
theorem sum_eq(L:Line)(m i:ℕ)(hn:n≤B+1):
  L.sum m B n i= ∑x∈range n,L.price m B x i:=by
 let t:=min n (B/2+1)
 let u:=B+1-t
 have ht:t≤n:=min_le_left ..
 have hu:n-t≤u:=by unfold u;omega
 change L.left m t+(L.right m B u-L.right m B (u-(n-t)))-L.bonus m B n i=_
 rw[left_eq,right_eq,right_eq,endSum _ hu,bonus_eq]
 suffices (∑x∈range t,(m-(x+L.gain x 0))) +
   (∑x∈range (n-t),(m+(u-1-x)-(B+L.gain (u-1-x) 0))) =
   ∑x∈range n,(m-(x+L.gain (room B x) 0)) by
  rw[this]
  have he (x:ℕ) (hx:x∈range n):=(L.price_eq m i (show x≤B by rw[mem_range] at hx;omega)).symm
  rw[sum_congr rfl he,sum_add_distrib,Nat.add_sub_cancel]
 conv_rhs=>rw[←Nat.add_sub_of_le ht,sum_range_add]
 refine congrArg₂ Nat.add ?_ ?_
 · refine sum_congr rfl fun x hx=> ?_
   have he:room B x=x:=by rw[mem_range] at hx;unfold room;unfold t at hx;omega
   rw[he]
 refine sum_congr rfl fun x hx=> ?_
 rw[mem_range] at hx
 have h₁:room B (t+x)=u-1-x:=by unfold room;unfold u t at *;omega
 rw[h₁]
 unfold u
 omega
end Line
end Aster71.Contact.Mix
end
end PartP16MixSum
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixSpan
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure Quota where
 D:ℕ
 W:ℕ
 H:ℕ
 P:ℕ
 K:ℕ
 R:ℕ
 N:ℕ
 M:ℕ
 depth:ℕ
namespace Quota
/- Each admissible pair defines a lower set. For fixed i,b,c,d we can
   use a single pair for the whole a-row. Thus all reductions and earlier
   layers stay in that same lower set, and the outer induction is shared. -/
abbrev Shelf18:=ℕ×ℕ
def supports(T:Quota):List Shelf18:=
 if T.W=103 then [(46,49),(43,53),(39,58)] else [(T.P,T.R)]
def choices(T:Quota)(i c d:ℕ):=
 T.supports.filter fun z=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2)
theorem choices_ok{T:Quota}{q:Shelf18}:
  q∈T.choices i c d↔q∈T.supports∧i+c+d≤q.1∧2*i+c+2*d≤q.2:=by
 simp only[choices,List.mem_filter,decide_eq_true_eq]
def bestRow(v:Shelf18→ℕ):List Shelf18→ Shelf18
 | []=>(0,0)
 | z :: zs=>
  let y:=bestRow v zs
  if zs=[]∨v z≤v y then z else y
theorem bestRow_mem(v:Shelf18→ℕ)(zs:List Shelf18)(hn:zs≠[]):
  bestRow v zs∈zs:=by
 induction zs with
 | nil=>exact(hn rfl).elim
 | cons z zs ih=>
  rw[bestRow]
  split
  · exact List.mem_cons_self
  · rename_i h
    exact List.mem_cons_of_mem _ (ih (fun he=>h (Or.inl he)))
def count(T:Quota)(i b c d:ℕ):=
 min (T.D+1-(i+b+c+d)) (T.K+1-2*(i+b+c+d))
def slab(T:Quota)(i b c d:ℕ)(q:Shelf18):Line:=
 lane (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) b c d
def rowcost(T:Quota)(i b c d:ℕ)(q:Shelf18):=
 (T.slab i b c d q).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i
def pick(T:Quota)(i b c d:ℕ):=
 bestRow (T.rowcost i b c d) (T.choices i c d)
def Ok(T:Quota)(i a b c d:ℕ):=
 i≤T.N∧i+a+b+c+d≤T.D∧4*i+b+2*c+3*d≤T.W∧i+d≤T.H ∧
 i+c+d≤T.P∧2*i+c+2*d≤T.R∧2*i+a+b+c+d+(b+c+d)≤T.K∧T.choices i c d≠[]
def price(T:Quota)(i a b c d:ℕ):=
 let q:=T.pick i b c d
 due i T.M (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) (T.K-2*i) a b c d
theorem earlier18{S:Submodule k (Stream k)}{T:Quota}{q:Shelf18}
  (ok:T.Ok i a b c d)(hq:q∈T.choices i c d)
  (ih:∀j,j< i→ ∀{a b c d h},T.Ok j a b c d→atom α j h a b c d∈S)
  {x:Stream k}(ht:Pack α (i+a+b+c+d) (i+(T.K-2*i)-(a+b+c+d)) (4*i+(T.W-4*i))
    (i+(min T.H (q.2/2)-i)) (i+(min T.P q.1-i)) (2*i+(min T.R q.2-2*i)) i x):x∈S:=by
 obtain⟨h₁,h₂,h₃⟩:=choices_ok.mp hq
 induction ht with
 | zero=>exact S.zero_mem
 | add _ _ h₁ h₂=>exact S.add_mem h₁ h₂
 | sub _ _ h₁ h₂=>exact S.sub_mem h₁ h₂
 | base j h a' b' c' d' _ _ _ _ _ _ hj=>
  apply ih j hj
  unfold Ok at *
  refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact List.ne_nil_of_mem (choices_ok.mpr ⟨h₁,by omega,by omega⟩)
variable{S:Submodule k (Stream k)}{T:Quota}
theorem reduce(kill:∀x:Stream k,(∀y,lineX α^T.M∣x y)→x∈S)
  (paid:∀i h a b c d,T.Ok i a b c d→h<T.price i a b c d→atom α i h a b c d∈S)
  (ok:T.Ok i a b c d):atom α i h a b c d∈S:=by
 induction i using Nat.strong_induction_on generalizing h a b c d with
 | ind i ih=>
  suffices ∀u v h a b c d,T.Ok i a b c d→T.W-(b+2*c+3*d)<u→T.R-(c+2*d)<v →
    atom α i h a b c d∈S from this (T.W+1) (T.R+1) _ _ _ _ _ ok (by omega) (by omega)
  clear ok h a b c d
  intro u
  induction u with
  | zero=>intros;omega
  | succ u hu=>
   intro v
   induction v with
   | zero=>intros;omega
   | succ v hv=>
    intro h a b c d ht he hf
    by_cases hh:h<T.price i a b c d
    · exact paid _ _ _ _ _ _ ht hh
    have h₀:T.Ok i a b c d:=ht
    let pt:=T.pick i b c d
    have sel:pt∈T.choices i c d:=bestRow_mem _ _ ht.2.2.2.2.2.2.2
    obtain⟨hs₁,hs₂,hs₃⟩:=choices_ok.mp sel
    unfold Ok at ht
    change ¬h<due i T.M (T.W-4*i) (min T.H (pt.2/2)-i)
     (min T.P pt.1-i) (min T.R pt.2-2*i) (T.K-2*i) a b c d at hh
    refine exchange (by omega) (by omega) (by omega) (by omega) (by omega) (le_of_not_gt hh)
     kill (fun _ hx=>earlier18 h₀ sel ih hx) ?_
    intro h' a' b' c' d' hd hw hw' hr h₁ h₂ h₃ h₄
    have ht':T.Ok i a' b' c' d':=by
     unfold Ok
     refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
     exact List.ne_nil_of_mem (choices_ok.mpr ⟨hs₁,by omega,by omega⟩)
    by_cases hm:b+2*c+3*d=b'+2*c'+3*d'
    · exact hv _ _ _ _ _ ht' (by omega) (by omega)
    exact hu (T.R+1) _ _ _ _ _ ht' (by omega) (by omega)
end Quota
end Aster71.Contact.Mix
end
end PartP16MixSpan
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixRows
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Quota
variable{T:Quota}{x:Shape}
instance (T:Quota) (i a b c d:ℕ):Decidable (T.Ok i a b c d):=by
 unfold Ok
 infer_instance
def tiles(T:Quota)(i:ℕ):=(entries (T.D-i) (T.W-4*i) (T.H-i)).filter
 (fun x=>T.Ok i (x 0) (x 1) (x 2) (x 3))
theorem tile:x∈T.tiles i↔T.Ok i (x 0) (x 1) (x 2) (x 3):=by
 rw[tiles,mem_filter,entry,deg_eq,ord_eq]
 unfold Ok
 by_cases hx:T.choices i (x 2) (x 3)=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
def charge(T:Quota)(i:ℕ)(x:Shape):=T.price i (x 0) (x 1) (x 2) (x 3)
def bill(T:Quota)(i:ℕ):= ∑x∈T.tiles i,T.charge i x
def ceiling(T:Quota)(i:ℕ):=T.M*178286-(T.depth-1)*46108-i*132178
def size(T:Quota)(i:ℕ):= ∑x∈T.tiles i,(T.ceiling i-132178*x.degree)
def clipped(T:Quota)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if T.Ok i 0 b c d then f b c d else 0
theorem form(T:Quota)(i:ℕ)(F:Shape→ℕ)(f:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,T.Ok i 0 b c d →
   f b c d= ∑a∈range (T.count i b c d),F (vec a b c d)):
  rows (T.W-4*i) (T.H-i) (T.clipped i f)= ∑x∈T.tiles i,F x:=by
 rw[tiles,sum_filter]
 refine rows_eq fun b c d _ _=> ?_
 have eq (a:ℕ):T.Ok i (vec a b c d 0) (vec a b c d 1) (vec a b c d 2) (vec a b c d 3)↔
   T.Ok i 0 b c d∧a<T.count i b c d:=by
  change T.Ok i a b c d↔_
  unfold Ok count
  by_cases hx:T.choices i c d=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
 by_cases h:T.Ok i 0 b c d
 · rw[clipped,if_pos h,hs _ _ _ h]
   have hn:T.count i b c d≤(T.D-i)+1-(b+c+d):=by unfold count;omega
   refine Eq.trans ?_ (sum_subset (range_mono hn) ?_)
   · refine sum_congr rfl fun a ha=> ?_
     rw[if_pos ((eq a).mpr ⟨h,mem_range.mp ha⟩)]
   intro a ha he
   rw[if_neg (fun hx=>he (mem_range.mpr ((eq a).mp hx).2))]
 rw[clipped,if_neg h]
 exact(sum_eq_zero fun a _=>if_neg (fun hx=>h ((eq a).mp hx).1)).symm
def area(T:Quota)(i b c d:ℕ):=
 ramp (T.ceiling i-(b+c+d)*132178) 132178 (T.count i b c d)
def cost(T:Quota)(i b c d:ℕ):=
 T.rowcost i b c d (T.pick i b c d)
theorem area_eq(T:Quota)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.area i))=T.size i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 rw[area,ramp_eq (by decide)]
 refine sum_congr rfl fun a _=> ?_
 rw[deg_eq,←Nat.sub_add_eq]
 change T.ceiling i-((b+c+d)*132178+a*132178)=T.ceiling i-132178*(a+b+c+d)
 rw[show(b+c+d)*132178+a*132178=132178*(a+b+c+d) by ring]
theorem cost_eq(T:Quota)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.cost i))=T.bill i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 change (T.slab i b c d (T.pick i b c d)).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i=_
 exact Line.sum_eq _ _ _ (by unfold count;omega)
def subrow(T:Quota)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤T.H-i then
  loop (fun c=>loop (fun b=>T.clipped i f b c d) (T.W-4*i-3*d-2*c+1))
   ((T.W-4*i-3*d)/2+1) else 0
end Quota
end Aster71.Contact.Mix
end
end PartP16MixRows
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixModel
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Quota
variable{T:Quota}{x:Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
abbrev Output(α:k) (m:ℕ):=Form k→Image α m
def record(α:k)(m:ℕ):Stream k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.proj y)
def stamp(α:k)(m i:ℕ):Form k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.mulLeft k (peak α y^i))
def keys(T:Quota):=(range (T.N+1)).sigma fun i=>
 (T.tiles i).sigma fun x=>range (T.charge i x)
theorem keys_card(T:Quota):T.keys.card= ∑i∈range (T.N+1),T.bill i:=by
 simp[keys,card_sigma,bill]
def col(α:k)(T:Quota)(j: ↥T.keys):=
 let x:=j.val.2.1
 record α T.M (atom α j.val.1 j.val.2.2 (x 0) (x 1) (x 2) (x 3))
def pool(α:k)(T:Quota):Submodule k (Output α T.M):=
 Submodule.span k (Set.range (col α T))
instance finite_pool:Module.Finite k (pool α T):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bound(α:k)(T:Quota):
  finrank k (pool α T)≤ ∑i∈range (T.N+1),T.bill i:=by
 rw[pool,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem raw_tile(α:k)(h:ℕ)(ht:T.Ok i a b c d):
  stamp α T.M i ((unitJet α).raw h a b c d)∈pool α T:=by
 let S:=(pool α T).comap (record α T.M)
 have kill (x:Stream k) (hx:∀y,lineX α^T.M∣x y):x∈S:=by
  change record α T.M x∈pool α T
  have hz:record α T.M x=0:=by
   ext1 y
   exact project_zero.mpr (hx y)
  rw[hz]
  exact Submodule.zero_mem _
 have paid (j h a b c d:ℕ) (ok:T.Ok j a b c d) (hh:h<T.price j a b c d):
   atom α j h a b c d∈S:=by
  have hm:(⟨j,⟨vec a b c d,h⟩⟩:Σ _:ℕ,Σ _:Shape,ℕ)∈T.keys:=
   mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ok.1),
    mem_sigma.mpr ⟨tile.mpr ok,mem_range.mpr hh⟩⟩
  change record α T.M (atom α j h a b c d)∈Submodule.span k (Set.range (col α T))
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hm⟩,rfl⟩)
 exact reduce (h:=h) kill paid ht
theorem raw_times(α:k)(h:ℕ)(ht:T.Ok i a b c d)(P:Polynomial k):
  stamp α T.M i (cc P*(unitJet α).raw h a b c d)∈pool α T:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h ht)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial j x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(ht:T.Ok i a b c d)(P:Polynomial k):
  stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   pool α T:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun j hj=> ?_
 have h₀:j≤a:=Nat.le_of_lt_succ (mem_range.mp hj)
 have h₁:T.Ok i j b c d:=by
  have hc₁:=ht.2.2.2.2.2.2.2
  unfold Ok at *
  refine⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩<;>omega
 have he:=raw_times α 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at he
 convert he using 2
 ring
theorem mono_tile(α β:k)(hx:x∈T.tiles i)(P:Polynomial k):
  stamp α T.M i (tube α β (monomial x P))∈pool α T:=by
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β (tile.mp hx) (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def tranche(k:Type)[Field k](T:Quota)(i:ℕ):=
 seriesSpace k (T.tiles i) (fun x=>T.ceiling i-132178*x.degree)
instance finite_tranche:Module.Finite k (tranche k T i):=space_finite
theorem collect_physical:
  tranche k T i≤physical k (T.D-i) (T.W-4*i) (T.H-i) 132178 (T.ceiling i):=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem collected(α β:k)(hF:F∈tranche k T i):
  stamp α T.M i (tube α β F)∈pool α T:=by
 rw[F.as_sum,map_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β (series_mem.mp hF x hx).1 _
end Quota
end Aster71.Contact.Mix
end
end PartP16MixModel
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixPick
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Quota
variable{T:Quota}
abbrev Inputs(k:Type) [Field k] (T:Quota):=
 ∀i:Fin (T.N+1), ↥(tranche k T i.val)
theorem dimension(k:Type)[Field k](T:Quota):
  finrank k (Inputs k T)= ∑i∈range (T.N+1),T.size i:=by
 letI:∀i:Fin (T.N+1),Module.Free k ↥(tranche k T i.val):=
  fun i=>Module.Free.of_divisionRing k ↥(tranche k T i.val)
 letI:∀i:Fin (T.N+1),Module.Finite k ↥(tranche k T i.val):=fun _=>inferInstance
 unfold Inputs
 rw[Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range T.size]
 exact sum_congr rfl fun _ _=>series_dim ..
def send(α β:k)(T:Quota):Inputs k T →ₗ[k] Output α T.M:=
 ∑i:Fin (T.N+1),(stamp α T.M i.val).comp ((transfer α β).comp
   ((tranche k T i.val).subtype.comp (LinearMap.proj i)))
theorem send_val(α β:k)(v:Inputs k T)(y:Form k):
  send α β T v y=project α T.M (∑i:Fin (T.N+1),
   (xx 3+lineX α*y)^i.val*tube α β (v i).val):=by
 rw[send,LinearMap.sum_apply,Finset.sum_apply,map_sum]
 exact sum_congr rfl fun _ _=>rfl
theorem sent(α β:k)(T:Quota):
  (⊤ : Submodule k (Inputs k T)).map (send α β T)≤pool α T:=by
 rintro _ ⟨v,_,rfl⟩
 rw[send,LinearMap.sum_apply]
 exact Submodule.sum_mem _ fun i _=>collected α β (v i).property
theorem sent_bound(α β:k)(T:Quota):
  finrank k ↥((⊤ : Submodule k (Inputs k T)).map (send α β T))≤ ∑i∈range (T.N+1),T.bill i:=
 (Submodule.finrank_mono (sent α β T)).trans (bound _ _)
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144)
  (surplus:262144*(∑i∈range (T.N+1),T.bill i) < ∑i∈range (T.N+1),T.size i):
  ∃V:Fin (T.N+1)→Form k,(∀i:Fin (T.N+1),V i∈tranche k T i.val)∧(∃i,V i≠0) ∧
   ∀a (y:Form k),lineX (pin a)^T.M∣ ∑i:Fin (T.N+1),
    (xx 3+lineX (pin a)*y)^i.val*tube (pin a) (msg a) (V i):=by
 by_contra he
 have hk (v:Inputs k T) (_:v∈(⊤ : Submodule k (Inputs k T)))
   (hv:∀a,send (pin a) (msg a) T v=0):v∈(⊥ : Submodule k (Inputs k T)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨fun i=>(v i).val,fun i=>(v i).property,?_,?_⟩
  · by_contra! h
    exact h₀ (funext fun i=>Subtype.ext (h i))
  intro a y
  have H:=congrFun (hv a) y
  rwa[send_val,Pi.zero_apply,project_zero] at H
 let:∀a:ι,Module k (Output (pin a) T.M):=
  fun a=>inferInstanceAs (Module k (Output (pin a) T.M))
 have H:=simultaneous (k:=k) (M:=Inputs k T) (V:=⊤) (W:=⊥) (I:=ι)
  (P:=fun a=>Output (pin a) T.M) (fun a=>send (pin a) (msg a) T) hk
 simp only[finrank_bot,Nat.add_zero,finrank_top,dimension] at H
 have ht:=H.trans (sum_le_sum (fun a _=>sent_bound (pin a) (msg a) T))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 exact surplus.not_ge ht
end Quota
end Aster71.Contact.Mix
end
end PartP16MixPick
end
section
/- Row aggregation follows the mixed interpolation code in MixTable18,
   adapted from espitau's Proximity Prize submission #1015. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Mix.Quota
open Finset Raw Census
def naE6:Quota:=⟨184,94,26,49,232,52,23,137,3⟩
def na0d:Quota:=⟨141,74,20,34,178,40,18,105,2⟩
def na11:Quota:=⟨97,50,14,25,122,28,8,72,1⟩
end Aster71.Contact.Mix.Quota
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LinearBig19
namespace Scalar
open Finset

/-- Positive parts along an arithmetic progression, starting one step in. -/
def tail (i s x : ℕ) := ∑ j ∈ range i, (x - s*(j+1))

theorem single (i x : ℕ) :
    2 * tail i 1 (x+1) + qt (x-i) = qt x := by
  induction i with
  | zero => simp [tail]
  | succ i ih =>
    unfold tail at *
    rw [sum_range_succ, one_mul]
    by_cases h : i < x
    · rw [show x-i=(x-i.succ)+1 by omega] at ih
      rw [show x+1-(i+1)=(x-i.succ)+1 by omega]
      unfold qt at *
      linarith only [ih]
    · rw [show x-i=0 by omega] at ih
      rw [show x-i.succ=0 by omega,show x+1-(i+1)=0 by omega,Nat.add_zero]
      exact ih

/-- In the last incomplete group of five, the error is at most six.
Every full group telescopes exactly. -/
theorem fifth (i x : ℕ) :
    ∃ e : ℕ, e ≤ 6 ∧ (0 < x-5*i → e=0) ∧
      10 * tail i 5 x + (x-5*i)*(x-5*i) + 5*x = x*x + 5*(x-5*i) + e := by
  induction i with
  | zero => refine ⟨0, by decide, fun _ => rfl, by simp [tail]⟩
  | succ i ih =>
    obtain ⟨e, he, hex, h⟩ := ih
    unfold tail at *
    rw [sum_range_succ]
    have hs : x-5*(i+1)=x-5*i-5 := by omega
    change ∃ e : ℕ, e ≤ 6 ∧ (0 < x-5*(i+1) → e=0) ∧
      10 * ((∑ j ∈ range i, (x - 5*(j+1))) + (x-5*(i+1))) +
        (x-5*(i+1))*(x-5*(i+1)) + 5*x = x*x + 5*(x-5*(i+1)) + e
    rw [hs]
    generalize x-5*i = n at *
    by_cases h₀ : n=0
    · subst n
      exact ⟨e,he,by omega,by simpa using h⟩
    have : e=0 := hex (by omega)
    subst e
    by_cases h₅ : 5 ≤ n
    · refine ⟨0,by decide,fun _ => rfl, ?_⟩
      rw [show n=n-5+5 by omega] at h
      linarith only [h]
    · refine ⟨5*n-n*n, ?_, by omega, ?_⟩
      · interval_cases n <;> decide
      have hn := Nat.mul_le_mul_right n (show n ≤ 5 by omega)
      rw [show n-5=0 by omega]
      omega

theorem capped (i yCap19 : ℕ) (hy : yCap19 ≤ i) :
    2 * (∑ j ∈ range i, min (j+1) yCap19) + yCap19*yCap19 = 2*i*yCap19+yCap19 := by
  rcases Nat.eq_zero_or_pos yCap19 with h|h
  · simp [h]
  have hs := single i (yCap19-1)
  rw [show yCap19-1-i=0 by omega,show yCap19-1+1=yCap19 by omega] at hs
  have ht : qt (yCap19-1) + yCap19 = yCap19*yCap19 := by
    unfold qt
    generalize hk : yCap19-1 = k
    rw [show yCap19=k+1 by omega]
    ring
  have he : (∑ j ∈ range i, min (j+1) yCap19) + tail i 1 yCap19 = i * yCap19 := by
    unfold tail
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j ∈ range i, yCap19 := sum_congr rfl (by intros;omega)
      _ = _ := by simp
  rw [show qt 0=0 by rfl] at hs
  linarith only [hs,ht,he]

theorem series (i : ℕ) : 2 * (∑ j ∈ range i, (j+1)) = i*(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    linarith only [ih]

theorem falling (l x : ℕ) :
    2 * (∑ a ∈ range l, (x-a)) ≤ qt x := by
  have eq : (∑ a ∈ range l, (x-a)) = tail l 1 (x+1) := by
    unfold tail
    exact sum_congr rfl fun _ _ => by omega
  rw [eq]
  exact (Nat.le_add_right _ _).trans (single l x).le

theorem rising (l x : ℕ) :
    2 * (∑ a ∈ range l, (a-x)) = qt (l-1-x) := by
  induction l with
  | zero => simp [qt]
  | succ l ih =>
    rw [sum_range_succ]
    by_cases h : l ≤ x
    · rw [show l-x=0 by omega, Nat.add_zero, show l+1-1-x=l-1-x by omega]
      exact ih
    · rw [show l+1-1-x=l-1-x+1 by omega,show l-x=l-1-x+1 by omega]
      unfold qt at *
      linarith only [ih]

def penalty (i h k : ℕ) :=
    5*qt h + (h+1-5*i)*(h+1-5*i) + 5*(h+1) + 2*(k*k + 5*(k-5*i)) + 18

def discount (i h k : ℕ) :=
    5*qt (h-i) + (h+1)*(h+1) + 5*(h+1-5*i) + 2*((k-5*i)*(k-5*i) + 5*k)

/-- Sum the prefix discounts.  The incomplete terminal groups in the two
step-five progressions cost at most 6 + 2*6 in the scaled inequality. -/
theorem prefix_sum (i U yCap19 h k gap fail : ℕ) (F : ℕ → ℕ) (hy : yCap19 ≤ i)
    (hj : ∀ j, 1 ≤ j → j ≤ i →
      2*(U+1+min j yCap19) + (h+1-5*j) ≤
        2*F j + (h+1-j) + 2*(k-5*j) + 2*gap + 6*j + 2*526*fail) :
    discount i h k + 10*yCap19 + 20*i*(U+1+yCap19) ≤
      20*(∑ j ∈ range i, F (j+1)) + penalty i h k +
      30*i*(i+1) + 10*yCap19*yCap19 + 20*i*(gap+526*fail) := by
  have hs := sum_le_sum (s := range i)
    (fun j hj' => hj (j+1) (by omega) (mem_range.mp hj'))
  have hu := single i h
  obtain ⟨a, ha, _, h₁⟩ := fifth i (h+1)
  obtain ⟨b, hb, _, h₂⟩ := fifth i k
  have hm := capped i yCap19 hy
  have hi := series i
  unfold tail at hu h₁ h₂
  simp only [one_mul] at hu
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at hs
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hi
  unfold discount penalty
  linarith only [hs,hu,h₁,h₂,ha,hb,hm,hi,Nat.zero_le a]

end Scalar
end LinearBig19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LinearBig19
namespace Scalar
open Finset
open Aster71 Aster71.Contact.Mix
/-- The gain plateau, keeping the two supply parameters explicit. -/
def plateau(s b c r t:ℕ):ℕ:=
 let x:=min (3*s) (2*s+r)
 let q:=min x (s+b+min c r)
 let q:=min q ((6*s+3*b)/4)
 let q:=min q ((4*s+2*b+r)/3)
 let q:=min q (s+t)
 min q ((2*s+b+t)/2)
theorem fits(s b c r t p:ℕ):
  p≤plateau s b c r t↔
    p≤3*s∧p≤2*s+r∧p≤ s+b+c∧p≤ s+b+r ∧
    4*p≤6*s+3*b∧3*p≤4*s+2*b+r∧p≤ s+t∧2*p≤2*s+b+t:=by
 simp only[plateau,le_min_iff]
 omega
theorem gain_iff(L:Line)(x j p r t:ℕ)(hr:r=min L.e (L.f-j))
  (ht:t=min (L.f-j+r) L.t₀):
  p≤L.gain x j↔p≤3*x∧p≤2*x+r∧p≤x+t ∧
   p≤plateau L.s L.b L.c r t:=by
 unfold Line.gain Tickets.Fourth.capGain Tickets.pairedGain Tickets.gain Tickets.limit
 dsimp only
 rw[←hr]
 unfold Line.t₀ at ht
 generalize hm:min (2*L.r) (L.r+min L.e L.c)=m at *
 simp only[fits,le_min_iff]
 omega
theorem level(L:Line){r t u m:ℕ}(hr:r=min L.e L.f)(ht:t=min (L.f+r) L.t₀)
  (hu:u=plateau L.s L.b L.c r t)(hm:u≤ m):L.gain m 0=u:=by
 have eq:=fun p=>gain_iff L m 0 p r t (by simpa using hr) (by simpa using ht)
 refine le_antisymm ?_ ((eq u).mpr ⟨by omega,by omega,by omega,hu.le⟩)
 exact((eq _).mp le_rfl).2.2.2.trans hu.ge
structure Stairs(s r t u y z v:ℕ):Prop where
 yz:y≤z
 zv:z≤v
 vs:v≤ s
 yr:y≤r
 yzt:y+z≤t
 sum:u=y+z+v
theorem stairs{s b c r t u y z v:ℕ}(hu:u=plateau s b c r t)
  (hy:y=min (min r (t/2)) (u/3))(hz:z=min (t-y) ((u-y)/2))(hv:v=u-y-z):
  Stairs s r t u y z v:=by
 obtain⟨h₁,h₂,_,_,_,_,h₃,_⟩:=(fits s b c r t u).mp hu.le
 constructor<;>omega
theorem gain_lower(L:Line){r t u y z v:ℕ}(hr:r=min L.e L.f)
  (ht:t=min (L.f+r) L.t₀)(hu:u=plateau L.s L.b L.c r t)
  (hs:Stairs L.s r t u y z v)(x:ℕ):
  min (min (3*x) (2*x+y)) (min (x+y+z) u)≤L.gain x 0:=by
 rw[gain_iff L x 0 _ r t (by simpa using hr) (by simpa using ht)]
 obtain⟨_,_,_,hyr,hyzt,_⟩:=hs
 rw[←hu]
 omega
theorem shifted(L:Line){r t u y z v W P Y₀:ℕ}(hr:r=min L.e L.f)
  (ht:t=min (L.f+r) L.t₀)(hu:u=plateau L.s L.b L.c r t)
  (hs:Stairs L.s r t u y z v)
  (hW:W=max (y+z) (2*u-(2*L.s+L.b)))
  (hP:P=max (3*u-(4*L.s+2*L.b)) (max ((W+1)/2) (W-L.e)))
  (hY₀:Y₀≤L.f-P):
  u≤L.gain v Y₀:=by
 by_cases hy:Y₀=0
 · subst Y₀
   refine le_trans ?_ (gain_lower L hr ht hu hs v)
   obtain⟨hyz,hzv,_,_,_,he⟩:=hs
   omega
 generalize hR:min L.e (L.f-Y₀)=R
 generalize hT:min (L.f-Y₀+R) L.t₀=T
 rw[gain_iff L v Y₀ _ R T hR.symm hT.symm,fits]
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=(fits _ _ _ _ _ _).mp hu.le
 obtain⟨hyz,hzv,hvs,hyr,hyzt,he⟩:=hs
 clear hu
 obtain⟨hW₁,hW₂,hF₁,hF₂,hF₃⟩:y+z≤W∧2*u≤2*L.s+L.b+W ∧
   W≤2*(L.f-Y₀)∧W≤(L.f-Y₀)+L.e∧3*u≤4*L.s+2*L.b+(L.f-Y₀):=by
  omega
 clear hP hW hY₀
 have hw:W≤L.f-Y₀+R:=by omega
 have hE:2*v+R≥u∧2*L.s+R≥u∧L.s+L.b+R≥u ∧
   4*L.s+2*L.b+R≥3*u:=by
  omega
 obtain⟨_,_,_,_⟩:=hE
 exact⟨by omega,by omega,by omega,h₁,by omega,h₃,by omega,h₅,by omega,by omega,by omega⟩
end Scalar
end LinearBig19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LinearBig19
namespace Scalar
open Finset
open Aster71.Contact.Mix
def regular(y z v U h l A C:ℕ):=
  qt y+qt z+qt v+qt (U-h)+2*h*l+qt (l-1-A)+qt (l-1-C)
/-- Two reflected staircases dominate every column, including the corners
where one of the supports is clipped by the finite width. -/
theorem column{a m B y z v U h A C u G:ℕ}(ha:a≤B)(hu:u=y+z+v)
  (hm:m=u+U)(hh:m≤B+y+z+h)(hA:m+A≤2*B+y+h)
  (hC:m+A+C≤3*B+h)
  (hg:min (min (3*Line.room B a) (2*Line.room B a+y))
     (min (Line.room B a+y+z) u)≤G):
  m-(a+G)≤(y-a)+(z-a)+(v-a)+(U-h-a)+h+(a-A)+(a-C):=by
 have hy':y≤y-a+a:=by omega
 have hz':z≤z-a+a:=by omega
 have hv':v≤v-a+a:=by omega
 have hU':U≤U-h-a+h+a:=by omega
 have hA':a≤a-A+A:=by omega
 have hC':a≤a-C+C:=by omega
 have hr:B≤Line.room B a+a∨a=Line.room B a:=by unfold Line.room;omega
 simp only[min_le_iff] at hg
 rw[Nat.sub_le_iff_le_add]
 rcases hr with h₁|h₁<;>rcases hg with (h₂|h₂)|(h₂|h₂) <;>
  linarith only[hu,hm,hh,hA,hC,hy',hz',hv',hU',hA',hC',h₁,h₂,
   Nat.zero_le (y-a),Nat.zero_le (z-a),Nat.zero_le (v-a),Nat.zero_le (U-h-a),
   Nat.zero_le (a-A),Nat.zero_le (a-C)]
theorem base(L:Line){r t u y z v U h l A C B:ℕ}(i:ℕ)(hr:r=min L.e L.f)
  (ht:t=min (L.f+r) L.t₀)(hu:u=plateau L.s L.b L.c r t)
  (hs:Stairs L.s r t u y z v)(hm:525=u+U)
  (hB:L.s≤B)(hl:l≤B+1)(hh:h=525-(B+y+z))
  (hA:A=min (2*B+y+h-525) ((3*B+h-525)/2))
  (hC:C=3*B+h-525-A):
  2*(L.sum 525 B l i+L.bonus 525 B l i)≤regular y z v U h l A C:=by
 have ha:525+A≤2*B+y+h∧525+A+C≤3*B+h:=by
  have hy:=hs.yz
  have hv:=hs.zv
  have hv':=hs.vs
  omega
 rw[L.sum_eq 525 i hl,L.bonus_eq, ←sum_add_distrib]
 have hb:(∑a∈range l,(L.price 525 B a i+L.saving 525 B a i)) ≤
    ∑a∈range l,((y-a)+(z-a)+(v-a)+(U-h-a)+h+(a-A)+(a-C)):=by
  refine sum_le_sum fun a h₀=> ?_
  have h₁:a≤B:=by have:=mem_range.mp h₀;omega
  rw[L.price_eq 525 i h₁]
  exact column h₁ hs.sum hm (by omega) ha.1 ha.2
   (gain_lower L hr ht hu hs (Line.room B a))
 simp only[sum_add_distrib,sum_const,card_range,smul_eq_mul] at hb
 rw[sum_add_distrib]
 unfold regular
 linarith only[hb,falling l y,falling l z,falling l v,falling l (U-h),
  rising l A,rising l C]
end Scalar
end LinearBig19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LinearBig19
namespace Scalar
open Finset
open Aster71.Contact.Mix
theorem trim_ge(L:Line){B u T j z n:ℕ}(hz:z≤n)
  (ht:z=0∨L.test B u T j z):z≤L.trim B u T j n:=by
 induction n with
 | zero=>exact hz
 | succ n ih=>
  rw[Line.trim]
  split
  · exact hz
  rename_i hf
  apply ih
  by_contra! he
  have:z=n+1:=by omega
  subst z
  exact hf (ht.resolve_left (by omega))
/-- Witness for a prefix.  If the two staircases have already met, only
the part of the order that fits into the remaining width is used. -/
theorem witness{U v j B h Y₀:ℕ}(hj:1≤j)(hm:5*j+v≤U)
  (hh:h=U+v-B)(hy:Y₀≤B-(U+v)):
  ∃z,z≤3*j∧z-2*j≤Y₀∧(z=0∨U-5*j+2*z+v≤B) ∧
   4*j+2*min j Y₀+(h+1-5*j)≤2*z+(h+1-j):=by
 by_cases he:h=0
 · refine⟨2*j+min j Y₀,by omega,by omega,Or.inr ?_,by omega⟩
   omega
 · refine⟨min (2*j) ((5*j-h)/2),by omega,by omega,?_,?_⟩<;>omega
theorem front_ge(L:Line){B U u v j Y₀ h:ℕ}
  (hj:1≤j)(hm:5*j+v≤U)(hh:h=U+v-B)(hy:Y₀≤B-(U+v))
  (hf:Y₀≤L.f)(h₀:L.gain 525 0=u)(hu:525=u+U)(ht:u≤L.gain v Y₀):
  2*(U+1+min j Y₀)+(h+1-5*j)≤2*L.front 525 B j+(h+1-j)+6*j:=by
 obtain⟨z,hz,hz',hz'',he⟩:=witness hj hm hh hy
 have hp:z=0∨L.test B u (U-5*j) j z:=by
  rcases hz'' with h|h
  · exact Or.inl h
  right
  rw[Line.test,decide_eq_true_eq]
  exact⟨by omega,by omega,ht.trans (L.mono (by omega) hz')⟩
 have htr:=trim_ge L hz hp
 unfold Line.front
 dsimp only
 rw[h₀,if_pos (by omega)]
 rw[show 525-(5*j+u)=U-5*j by omega]
 omega
theorem length_ge{U v j B h k l Y₀:ℕ}(hj:1≤j)(hh:h=U+v-B)
  (hy:Y₀≤B-(U+v))(hk:k=U+1-l):
  2*(U+1+min j Y₀)+(h+1-5*j) ≤
   2*l+(h+1-j)+2*(k-5*j)+2*(k-h)+6*j:=by
 by_cases h₁:h<j
 · omega
 have:Y₀=0:=by omega
 by_cases h₂:h<5*j<;>omega
theorem front_prefix(L:Line){i j B U u v Y₀ h k l fail:ℕ}
  (hj:1≤j)(hji:j≤ i)(hh:h=U+v-B)(hy:Y₀≤B-(U+v))
  (hf:Y₀≤L.f)(h₀:L.gain 525 0=u)(hu:525=u+U)(ht:u≤L.gain v Y₀)
  (hk:k=U+1-l)(he:fail=min 1 (5*i+v-U)):
  2*(U+1+min j Y₀)+(h+1-5*j) ≤
   2*min l (L.front 525 B j)+(h+1-j)+2*(k-5*j)+2*(k-h)+6*j+2*526*fail:=by
 by_cases hx:5*j+v≤U
 · have hl:=length_ge hj hh hy hk
   have hg:=front_ge L hj hx hh hy hf h₀ hu ht
   omega
 · have:fail=1:=by omega
   omega
theorem rebates(L:Line){i B U u v Y₀ h k l fail:ℕ}
  (hi:Y₀≤ i)(hh:h=U+v-B)(hy:Y₀≤B-(U+v))
  (hf:Y₀≤L.f)(h₀:L.gain 525 0=u)(hu:525=u+U)(ht:u≤L.gain v Y₀)
  (hk:k=U+1-l)(he:fail=min 1 (5*i+v-U)):
  discount i h k+10*Y₀+20*i*(U+1+Y₀) ≤
   20*L.bonus 525 B l i+penalty i h k +
   30*i*(i+1)+10*Y₀*Y₀+20*i*(k-h+526*fail):=by
 have hb:(∑j∈range i,min l (L.front 525 B (j+1)))≤L.bonus 525 B l i:=by
  rw[Line.bonus,Aster71.Contact.loop_eq]
  exact sum_le_sum fun _ _=>Nat.le_add_right _ _
 have hs:=prefix_sum i U Y₀ h k (k-h) fail (fun j=>min l (L.front 525 B j)) hi
  (fun _ hj hji=>front_prefix L hj hji hh hy hf h₀ hu ht hk he)
 exact hs.trans (by gcongr)
end Scalar
end LinearBig19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LinearBig19
namespace Scalar
open Finset
open Aster71.Contact.Mix
theorem total(L:Line){i B l r t u y z v U h A C W P Y₀ k fail:ℕ}
  (hs:L.s+L.b+L.c≤525)(hB:L.s≤B)(hl:l≤B+1)
  (hr:r=min L.e L.f)(ht:t=min (L.f+r) L.t₀)
  (hu:u=plateau L.s L.b L.c r t)
  (hU:U=525-u)(hy:y=min (min r (t/2)) (u/3))
  (hz:z=min (t-y) ((u-y)/2))(hv:v=u-y-z)
  (hh:h=525-(B+y+z))(hA:A=min (2*B+y+h-525) ((3*B+h-525)/2))
  (hC:C=3*B+h-525-A)
  (hW:W=max (y+z) (2*u-(2*L.s+L.b)))
  (hP:P=max (3*u-(4*L.s+2*L.b)) (max ((W+1)/2) (W-L.e)))
  (hY:Y₀=min i (min (L.f-P) (B-(U+v))))
  (hk:k=U+1-l)(he:fail=min 1 (5*i+v-U)):
  20*L.sum 525 B l i+(discount i h k+10*Y₀+20*i*(U+1+Y₀)) ≤
   10*regular y z v U h l A C+penalty i h k+30*i*(i+1)+10*Y₀*Y₀ +
     20*i*(k-h+526*fail):=by
 have h₀:=stairs hu hy hz hv
 have hm:=((fits _ _ _ _ _ _).mp hu.le).2.2.1.trans hs
 have h₁:525=u+U:=by rw[hU,Nat.add_sub_of_le hm]
 have h₂:h=U+v-B:=by
  have ha:=h₀.sum
  clear *- ha hh h₁
  omega
 obtain⟨hi,hY',hb'⟩:Y₀≤ i∧Y₀≤L.f-P∧Y₀≤B-(U+v):=
  by simpa only[le_min_iff] using hY.le
 have hb:=base L i hr ht hu h₀ h₁ hB hl hh hA hC
 have hg:=shifted L hr ht hu h₀ hW hP hY'
 have h₃:=level L hr ht hu hm
 have hp:=rebates L hi h₂ hb' (hY'.trans (Nat.sub_le ..)) h₃ h₁ hg hk he
 clear *- hb hp
 omega
end Scalar
open Aster71.Contact.Mix
/-- Scaled cost of a single fixed `i,d,c,b` row of the interpolation support. -/
theorem scalar(i d c b:ℕ)(hd:i+d≤102)(hp:i+d+c≤175)
  (hr:2*(i+d)+c≤204)(hw:4*i+3*d+2*c+b≤368):
  20*(lane (368-4*i) (102-i) (175-i) (204-2*i) b c d).sum 525 (889-2*(i+d+c+b))
   (min (703-(i+d+c+b)) (889-2*(i+d+c+b))+1) i+minus i d c b≤plus i d c b:=by
 let n:=len i d c
 let s:=n-1-b
 let g:=i+d+c+b
 let B:=889-2*g
 let l:=min (703-g) B+1
 let e:=102-i-d
 let f:=175-i-d-c
 let r:=Nat.min e f
 let v₀:=204-2*i-2*d-c
 let t:=Nat.min (f+r) (Nat.min (2*v₀) (v₀+Nat.min e c))
 let x:=min (3*s) (2*s+r)
 let q:=min x (n-1+Nat.min c r)
 let q:=min q ((6*s+3*b)/4)
 let q:=min q ((4*s+2*b+r)/3)
 let q:=min q (s+t)
 let u:=min q ((2*s+b+t)/2)
 let U:=525-u
 let y:=min (Nat.min r (t/2)) (u/3)
 let z:=min (t-y) ((u-y)/2)
 let v:=u-y-z
 let h:=525-(B+y+z)
 let A:=min (2*B+y+h-525) ((3*B+h-525)/2)
 let C:=3*B+h-525-A
 let W:=max (y+z) (2*u-(2*s+b))
 let P:=max (3*u-(4*s+2*b)) (max ((W+1)/2) (W-e))
 let Y₀:=min i (min (f-P) (B-(U+v)))
 let k:=U+1-l
 let fail:=min 1 (5*i+v-U)
 let L:Line:=⟨b,c,s,e,f,v₀⟩
 have hL:lane (368-4*i) (102-i) (175-i) (204-2*i) b c d=L:=by
  dsimp only[lane,L,s,n,len,e,f,v₀]
  congr 1<;>omega
 have hs:s+b=n-1:=by unfold s n len;omega
 have hu:u=Scalar.plateau s b c r t:=by
  unfold Scalar.plateau
  rw[hs]
 have hb:s+b+c≤525∧s≤B∧l≤B+1:=by
  unfold l B g s n len
  omega
 rw[hL]
 exact Scalar.total L (i:=i) (B:=B) (l:=l) (r:=r) (t:=t) (u:=u)
  (U:=U) (y:=y) (z:=z) (v:=v) (h:=h) (A:=A) (C:=C) (W:=W) (P:=P)
  (Y₀:=Y₀) (k:=k) (fail:=fail)
  hb.1 hb.2.1 hb.2.2 rfl rfl hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
end LinearBig19
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 32000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota.Fast
open Raw Census
local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div
def low(x y:ℕ):=x -% (x -% y)
def high(x y:ℕ):=y +% (x -% y)
def allowance(b c s e:ℕ):=
 low (low (low (3 *% s) (2 *% s +% e)) (low (s +% b +% c) (s +% b +% e)))
  (low ((6 *% s +% 3 *% b) /% 4) ((4 *% s +% 2 *% b +% e) /% 3))
def worth(x b c s e f t:ℕ):=
 let r:=low e f
 low (low (low (low (3 *% x) (2 *% x +% r)) (allowance b c s r))
  (low (low (x +% f +% r) (s +% f +% r)) ((2 *% s +% b +% f +% r) /% 2)))
  (low (x +% t) (low (s +% t) (s +% (b +% t) /% 2)))
def step(m s n:ℕ):=
 let j:=low n (m /% s +% 1)
 (2 *% j *% m -% j *% (j -% 1) *% s) /% 2
def west(m n r f u:ℕ):=
 let l:=low n (low r (u /% 3) +% 1)
 let h:=low n (high l (low f ((u -% r) /% 2) +% 1))
 let j:=low n (high h (u -% (f +% r) +% 1))
 step m 4 l +% step (m -% r -% 3 *% l) 3 (h -% l) +%
 step (m -% (f +% r) -% 2 *% h) 2 (j -% h) +% step (m -% u -% j) 1 (n -% j)
def east(m z n r f u:ℕ):=
 let l:=low n (low r (u /% 3) +% 1)
 let h:=low n (high l (low f ((u -% r) /% 2) +% 1))
 let j:=low n (high h (u -% (f +% r) +% 1))
 step (m -% z) 2 l +% step (m -% z -% r -% l) 1 (h -% l) +%
  (j -% h) *% (m -% z -% (f +% r)) +% step (m +% n -% 1 -% z -% u) 1 (n -% j)
def test(b c s e f t B u a g z:ℕ):Bool:=
 let q:=z -% 2 *% g
 let r:=a +% 2 *% z
 Nat.ble r B && Nat.ble q f && Nat.ble u (worth (low a (B -% r)) b c s e (f -% q) t)
def cut(b c s e f t B u a g:ℕ):ℕ→ℕ
 | 0=>0
 | j+1=>if test b c s e f t B u a g (j+1) then j+1 else cut b c s e f t B u a g j
def front(b c s e f t m B u g:ℕ):=
 if Nat.ble (5 *% g +% u) m then
  let a:=m -% (5 *% g +% u)
  a +% 1 +% cut b c s e f t B u a g (3 *% g)
 else 0
def bonus(b c s e f t m B n i:ℕ):=
 let u:=worth m b c s e f t
 loop (fun j=>
   let z:=front b c s e f t m B u (j +% 1)
   low n z +% (n -% high z ((3 *% B +% 5 *% (j +% 1) +% 1 -% m) /% 2))) i
def rate(b c s e f v m B n i:ℕ):=
 let x:=low n (B /% 2 +% 1)
 let y:=B +% 1 -% x
 let t:=low (2 *% v) (v +% low e c)
 let w:=low e f
 let r:=low w (low (f +% w) t /% 2)
 let j:=low (f +% w) t -% r
 let u:=low (low (allowance b c s w) (low (s +% f +% w) ((2 *% s +% b +% f +% w) /% 2)))
      (low (s +% t) (s +% (b +% t) /% 2))
 west m x r j u +% (east m B y r j u -% east m B (y -% (n -% x)) r j u) -%
  bonus b c s e f t m B n i
def radix:ℕ:=1000000000000000
def piece(T:Quota)(i d:ℕ):=
 let w:=T.W -% 4 *% i -% 3 *% d
 let s:=i +% d
 if Nat.ble d (T.H -% i) then
  loop (fun c=>
   if Nat.ble (s +% c) T.P && Nat.ble (2 *% s +% c) T.R then
    let l:=w -% 2 *% c
    loop (fun b=>
     let g:=s +% c +% b
     let n:=low (T.D +% 1 -% g) (T.K +% 1 -% 2 *% g)
     step (T.M *% 178286 -% (T.depth -% 1) *% 46108 -% g *% 132178) 132178 n +%
      radix *% rate b c (l -% b) (low T.H (T.R /% 2) -% s) (T.P -% (s +% c))
      (T.R -% (2 *% s +% c)) T.M (T.K -% 2 *% g)
      n i) (l +% 1)
   else 0) (w /% 2 +% 1)
 else 0
def layer(T:Quota)(i:ℕ):=loop (piece T i) ((T.W -% 4 *% i) /% 3 +% 1)
def total(T:Quota):=loop (layer T) (T.N +% 1)
def rowSpan(T:Quota):=T.W /% 3 +% 1
def entry(T:Quota)(j:ℕ):=
 let i:=j /% rowSpan T
 let d:=Nat.mod j (rowSpan T)
 if Nat.ble d ((T.W -% 4 *% i) /% 3) then piece T i d else 0
def run(T:Quota)(s n:ℕ):=loop (fun j=>entry T (s +% j)) n
end Aster71.Contact.Mix.Quota.Fast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.Mix.Quota.Fast.Sea19
local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div
variable {b c s e f t m B n i g u x y j : ℕ}

private theorem lowMin (x y : ℕ) : low x y = min x y := by
  change x-(x-y) = min x y
  omega
private theorem highMax (x y : ℕ) : high x y = max x y := by
  change y+(x-y) = max x y
  omega
private theorem ad (x y : ℕ) : x +% y = x+y := rfl
private theorem su (x y : ℕ) : x -% y = x-y := rfl
private theorem mu (x y : ℕ) : x *% y = x*y := rfl
private theorem di (x y : ℕ) : x /% y = x/y := rfl

private theorem monoWorth (hx : x ≤ y) (hf : f ≤ j) :
    worth x b c s e f t ≤ worth y b c s e j t := by
  simp only [worth,allowance,lowMin,ad,mu,di]
  gcongr

private theorem endpoint (hi : 5*i+u ≤ m) (hg : g ≤ i)
    (ht : test b c s e f t B u (m-(5*i+u)) i (3*i) = true) :
    test b c s e f t B u (m-(5*g+u)) g (3*g) = true := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,lowMin,ad,su,mu] at *
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ht
  refine ⟨⟨by omega, by omega⟩,h₃.trans (monoWorth ?_ ?_)⟩ <;> omega

private theorem haveCut {a z : ℕ} (ht : test b c s e f t B u a g z = true) :
    cut b c s e f t B u a g z = z := by
  cases z with
  | zero => rfl
  | succ k => rw [cut,ite_eq_left ht]

private theorem haveFront (hi : 5*i+u ≤ m) (hg : g ≤ i)
    (ht : test b c s e f t B u (m-(5*i+u)) i (3*i) = true) :
    front b c s e f t m B u g = m-u+1-2*g := by
  have e₁ : 5*g+u ≤ m := by omega
  have e₂ := haveCut (endpoint hi hg ht)
  simp only [front,Nat.ble_eq,ad,su,mu,ite_eq_left e₁,e₂]
  omega

private theorem tally (hi : 5*i+u ≤ m)
    (ht : test b c s e f t B u (m-(5*i+u)) i (3*i) = true)
    (hl : m≤u+n+1) (hr : m+2*n≤3*B+6) {k:ℕ} (hk : k ≤ i) :
    loop (fun j =>
      let z := front b c s e f t m B u (j + 1)
      low n z + (n - high z ((3*B + 5*(j+1) + 1 - m) / 2))) k = k * (m-u-k) := by
  induction k with
  | zero => simp [loop]
  | succ k ih =>
    rw [loop,ih (by omega)]
    simp only [haveFront hi hk ht,lowMin,highMax]
    have he : m-u-k = m-u-(k+1)+1 := by omega
    rw [he,Nat.mul_add,Nat.mul_one,Nat.succ_mul k (m-u-(k+1))]
    omega

def seat (e f t u : ℕ) :=
 let w := low e f
 high (high ((u +% 2) /% 3) ((u -% w +% 1) /% 2))
      (high (u -% (f +% w)) (u -% t))

def minimumF (b s e u : ℕ) :=
 let h := high (u -% 2 *% s) (u -% (s +% b))
 let v := high ((u -% s +% 1) /% 2) (u -% (s +% e))
 let w := 2 *% u -% (2 *% s +% b)
 high (high (h) (3 *% u -% (4 *% s +% 2 *% b)))
   (high v (high ((w +% 1) /% 2) (w -% e)))

private theorem need {z : ℕ} (hf : z ≤ f)
    (ht : u ≤ worth x b c s e z t) :
    seat e f t u ≤ x ∧ minimumF b s e u ≤ z := by
  simp only [worth,allowance,lowMin,ad,mu,di,le_min_iff] at ht
  simp only [seat,minimumF,highMax,lowMin,ad,su,mu,di,max_le_iff]
  obtain ⟨⟨⟨⟨h₁,h₂⟩,⟨⟨⟨_,h₃⟩,⟨_,h₄⟩⟩,⟨_,h₅⟩⟩⟩,⟨⟨h₆,h₇⟩,h₈⟩⟩,h₉,_⟩ := ht
  repeat' first | constructor | omega

def upper (b s e f t B u a g:ℕ) :=
 let r:=seat e f t u
 if Nat.ble r a then
    low ((B -% a -% r) /% 2) (2 *% g +% f -% minimumF b s e u)
 else 0

private theorem bound {a z : ℕ}
    (ht : test b c s e f t B u a g z = true) : z ≤ upper b s e f t B u a g := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,lowMin,ad,su,mu] at ht
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ht
  obtain ⟨h₄,h₅⟩:=need (Nat.sub_le f _) h₃
  have ha : seat e f t u ≤ a := le_trans h₄ (min_le_left ..)
  simp only [upper,Nat.ble_eq,ite_eq_left ha,lowMin,ad,su,mu,di]
  omega

private theorem smaller {a : ℕ} (j:ℕ) :
    cut b c s e f t B u a g (low j (upper b s e f t B u a g)) = cut b c s e f t B u a g j := by
  rw [lowMin]
  induction j with
  | zero => rw [min_eq_left (Nat.zero_le _)]
  | succ k ih =>
    by_cases h : k+1 ≤ upper b s e f t B u a g
    · rw [min_eq_left h]
    have e₁ : ¬ (test b c s e f t B u a g (k+1) = true) := fun he => h (bound he)
    rw [min_eq_right (by omega),cut,ite_eq_right e₁]
    rw [min_eq_right (by omega)] at ih
    exact ih

def first (b c s e f t m B u g:ℕ) :=
  if Nat.ble (5 *% g +% u) m then
    let a := m -% (5 *% g +% u)
    a +% 1 +% cut b c s e f t B u a g (low (3 *% g) (upper b s e f t B u a g))
  else 0

def extra (b c s e f t m B n i:ℕ) :=
 let u:=worth m b c s e f t
 loop (fun j=>
   let z:=first b c s e f t m B u (j +% 1)
   low n z +% (n -% high z ((3 *% B +% 5 *% (j +% 1) +% 1 -% m) /% 2))) i

theorem extra_eq(b c s e f t m B n i:ℕ) : extra b c s e f t m B n i = bonus b c s e f t m B n i := by
  simp only [extra,first,smaller,bonus,front]

def quick(b c s e f t m B n i:ℕ):=
 if Nat.beq i 0 then 0 else
 let u:=worth m b c s e f t
 if Nat.ble (5 *% i +% u) m && Nat.ble m (u +% n +% 1) &&
     Nat.ble (m +% 2 *% n) (3 *% B +% 6) && test b c s e f t B u (m -% (5 *% i +% u)) i (3 *% i)
 then i *% (m -% u -% i)
 else extra b c s e f t m B n i

theorem quick_eq(b c s e f t m B n i:ℕ):
    quick b c s e f t m B n i = bonus b c s e f t m B n i := by
  rw [quick]
  split
  · rename_i h
    have hx : i=0 := Nat.eq_of_beq_eq_true h
    subst i
    rfl
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.ble_eq,ad,su,mu] at h
    obtain ⟨⟨⟨hm,hl⟩,hr⟩,ht⟩ := h
    exact (tally hm ht hl hr (le_refl _)).symm
  exact extra_eq ..

private theorem wedge (x r:ℕ) (h : x ≤ r) : step x 1 r = (x *% (x +% 1)) /% 2 := by
  rw [step]
  simp only [lowMin,ad,su,mu,di,Nat.div_one]
  by_cases he : x = r
  · subst r
    rw [min_eq_left (by omega)]
    cases x with
    | zero => rfl
    | succ n =>
      rw [show n.succ-1=n by omega]
      congr 1
      exact Nat.sub_eq_of_eq_add (by ring)
  · rw [min_eq_right (by omega),Nat.add_sub_cancel]
    congr 1
    exact Nat.sub_eq_of_eq_add (by ring)

private theorem noStep (x r:ℕ) : step 0 x r = 0 := by
  simp [step,di]
private theorem noLength (x r:ℕ) : step x r 0 = 0 := by
  simp [step,lowMin,di]

def right (m z n r f u:ℕ) :=
  if Nat.beq n 0 then 0 else if Nat.ble m z then
    let x := m +% n -% 1 -% z -% u
    (x *% (x +% 1)) /% 2
  else east m z n r f u

private theorem right_eq (m z n r f u:ℕ) : right m z n r f u = east m z n r f u := by
  rw [right]
  split
  · rename_i h
    have h' : n = 0 := Nat.eq_of_beq_eq_true h
    subst n
    simp [east,lowMin,noLength,di]
  split
  · rename_i h
    have he := Nat.ble_eq.mp h
    have z₀ : m-z = 0 := by omega
    simp only [east,ad,su,mu,di,z₀,Nat.zero_sub,noStep,Nat.mul_zero,Nat.zero_add]
    symm
    apply wedge
    simp only [lowMin,highMax]
    omega
  rfl

def force (n:ℕ) (f:ℕ→ℕ) : ℕ := Nat.casesOn n (f 0) fun i => f (Nat.succ i)
theorem force_eq (n:ℕ) (f:ℕ→ℕ) : force n f = f n := by cases n <;> rfl
def line(b c s e f v m B n i:ℕ):=
 let x:=low n (B /% 2 +% 1)
 let y:=B +% 1 -% x
 let t:=low (2 *% v) (v +% low e c)
 let w:=low e f
 let r:=low w (low (f +% w) t /% 2)
 let j:=low (f +% w) t -% r
 let u:=low (low (allowance b c s w) (low (s +% f +% w) ((2 *% s +% b +% f +% w) /% 2)))
      (low (s +% t) (s +% (b +% t) /% 2))
 west m x r j u +% (right m B y r j u -% right m B (y -% (n -% x)) r j u) -%
  quick b c s e f t m B n i

theorem line_eq(b c s e f v m B n i:ℕ) :
    line b c s e f v m B n i = rate b c s e f v m B n i := by
  simp only [line,right_eq,quick_eq,rate]

def cell(T:Quota)(i d:ℕ):=
 let w:=T.W -% 4 *% i -% 3 *% d
 let s:=i +% d
 if Nat.ble d (T.H -% i) then
  loop (fun c=>
   if Nat.ble (s +% c) T.P && Nat.ble (2 *% s +% c) T.R then
    let l:=w -% 2 *% c
    loop (fun b=>
     force (s +% c +% b) fun g =>
     let n:=low (T.D +% 1 -% g) (T.K +% 1 -% 2 *% g)
     step (T.M *% 178286 -% (T.depth -% 1) *% 46108 -% g *% 132178) 132178 n +%
      radix *% line b c (l -% b) (low T.H (T.R /% 2) -% s) (T.P -% (s +% c))
      (T.R -% (2 *% s +% c)) T.M (T.K -% 2 *% g)
      n i) (l +% 1)
   else 0) (w /% 2 +% 1)
 else 0

theorem cell_eq(T:Quota)(i d:ℕ) : cell T i d = piece T i d := by
  simp only [cell,force_eq,line_eq,piece]

def readCell(T:Quota)(j:ℕ):=
 let i:=j /% rowSpan T
 let d:=Nat.mod j (rowSpan T)
 if Nat.ble d ((T.W -% 4 *% i) /% 3) then cell T i d else 0

def applyRow(T:Quota)(s n:ℕ):=loop (fun j=>readCell T (s +% j)) n

theorem exactRow {T:Quota} {s n x:ℕ} (h : applyRow T s n = x) : run T s n = x := by
  have e : applyRow T s n = run T s n := by
    simp only [applyRow,readCell,cell_eq,run,entry]
  exact e.symm.trans h

end Aster71.Contact.Mix.Quota.Fast.Sea19
end
end
end
