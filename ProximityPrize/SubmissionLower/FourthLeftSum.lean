import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.JointReduce
import ProximityPrize.SubmissionLower.CroppedDifference
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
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

def trial76:Trial:=⟨760,17,8,4,[]⟩
def trial78:Trial:=⟨780,13,5,2,[6]⟩
def trial80:Trial:=⟨800,12,5,1,[7]⟩
def trial88:Trial:=⟨900,12,8,4,[]⟩
def trial97:Trial:=⟨970,6,9,6,[]⟩
def trial99:Trial:=⟨990,8,5,1,[11,5]⟩
def trial107a:Trial:=⟨1070,3,7,6,[4]⟩
def trial107b:Trial:=⟨1070,3,8,8,[]⟩
def trial111:Trial:=⟨1110,2,6,6,[12,5]⟩
def trial135a:Trial:=⟨1350,2,5,1,[17,11,3]⟩
def trial135b:Trial:=⟨1350,4,8,4,[]⟩
def trial145a:Trial:=⟨1450,7,7,4,[]⟩
def trial145b:Trial:=⟨1450,12,6,4,[2]⟩
def trial160a:Trial:=⟨1600,5,4,2,[18,14,8]⟩
def trial160b:Trial:=⟨1600,11,3,2,[15,12,8,2]⟩

def trials:=[primary,trial76,trial78,trial80,trial88,trial97,trial99,trial107a,
 trial107b,trial111,trial135a,trial135b,trial145a,trial145b,trial160a,trial160b]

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
 if u=3 then (trial160b,trial145b,millionBillion 40)
 else if u=4 then (trial160a,trial145a,millionBillion 45)
 else if u=5 then
  if b≤7 then (trial135a,trial135b,millionBillion 65)
  else if b≤11 then (trial99,trial88,millionBillion 116)
  else if b=12 then (trial80,trial76,threshold 5)
  else (trial78,trial76,threshold 5)
 else if u=6 then (trial111,trial97,threshold 6)
 else if u=7 then (trial107a,trial76,threshold 7)
 else (trial107b,trial76,threshold 8)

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
 rw[hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ Dp]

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


def rowFee(a w l m b c d:ℕ):=
 rowCharge m (a+1-(b+c+d)) (l-d) (Tickets.limit b c (w-(b+2*c+3*d)) (l-d))

def rowCols(a d n b c r:ℕ):=
 ramp (n-(b+c+r)*d) d (a+1-(b+c+r))



end Aster71.Contact
end
end

/- AsterSmallRows71 -/
end
end
noncomputable section
namespace Aster71.Contact.JointSeed
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
/-- Retain the exponents with n + b + c + d ≤ 314. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap(n:ℕ):=314-n

theorem top_anti:Antitone topCap:=by
 intro i j hij
 unfold topCap
 omega

def offset (n:ℕ):=if n≤205 then 0 else n-topCap n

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
def capacity:=clipped (rowArea 132051 (186*178305))
def demand:=clipped (rowBill 186)

end Aster71.Contact.JointSeed
end
end JointRows
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Retain the exponents with n + b + c + d ≤ 249. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap(n:ℕ):=249-n

theorem top_anti:Antitone topCap:=by
 intro i j hij
 unfold topCap
 omega

def offset (n:ℕ):=if n≤162 then 0 else n-topCap n

def headroom(n g:ℕ):Prop:=n≤162∨g≤topCap n
instance:Decidable (headroom n m):=by unfold headroom;infer_instance

def tiles:=(entries 198 87 24).filter
 (fun x=>x 2+x 3≤38∧headroom x.degree (x 1+x 2+x 3))

theorem tile:x∈tiles↔x.degree≤198∧ord x≤87 ∧
  x 3≤24∧x 2+x 3≤38∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto

def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Tickets.Joint.fee 87 24 38 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤198)(hw:b+2*c+3*d≤87)
  (hd:d≤24)(hc:c+d≤38)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by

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
 have hs:∀h a b c d,b+2*c+3*d≤87→d≤24→c+d≤38 →
   h<Tickets.Joint.fee 87 24 38 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤162∨i=q-topCap q:=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       omega
      have hq:q≤198:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤198 by omega,hw,hd,hc,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.Joint.fee 87 24 38 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤198)(hw:b+2*c+3*d≤87)
  (hd:d≤24)(hc:c+d≤38)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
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

theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤198)(hw:b+2*c+3*d≤87)
  (hd:d≤24)(hc:c+d≤38)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤198) hw hd hc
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

theorem collect_physical:collect k d n≤physical k 198 87 24 d n:=by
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

end Aster71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def baseFee(m b c d:ℕ):=
 let s:=87-(b+2*c+3*d)
 let f:=38-(c+d)
 let r:=min (24-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 clippedRamp m (163-(b+c+d)) r f u

theorem base_eq(m b c d:ℕ):
  baseFee m b c d= ∑i∈range (163-(b+c+d)),Tickets.Joint.fee 87 24 38 m i b c d:=by
 dsimp only[baseFee]
 rw[clipped_eq _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
 simp only[min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.FourthLeft
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 162 the edge n + b + c + d = 249 cuts each row once. -/
def tailLen(g:ℕ):=min (198-162) (87-g)
def clipped(row:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if c+d≤38 then row b c d else 0

theorem count_rows(F:Shape→ℕ)(row:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,b+2*c+3*d≤87 →
   row b c d= ∑i∈range (163-(b+c+d)+tailLen (b+c+d)),F (vec i b c d)):
  rows 87 24 (clipped row)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine rows_eq fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[deg_eq];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤38
 · simp only[hc,true_and,ite_true,hs b c d hw]
   let t:=163-(b+c+d)+tailLen (b+c+d)
   have ht:t≤198+1-(b+c+d):=by unfold t tailLen;omega
   have eq (i:ℕ) (hi:i<198+1-(b+c+d)):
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
 ramp (q-(b+c+d)*p) p (163-(b+c+d)+tailLen (b+c+d))

theorem col_rows{p:ℕ}(hp:0<p)(q:ℕ):
  rows 87 24 (clipped (rowArea p q))=heightSum p q:=by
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
 let s:=87-(b+2*c+3*d)
 let f:=38-(c+d)
 let r:=min (24-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 reverseRamp (m+2*g) 249 (87-g) r f u -
  reverseRamp (m+2*g) 249 (87-g-tailLen g) r f u

theorem edge_eq(m b c d:ℕ)(hw:b+2*c+3*d≤87):
  edgeFee m b c d =
   ∑j∈range (tailLen (b+c+d)),charge m (vec (163-(b+c+d)+j) b c d):=by
 let g:=b+c+d
 let s:=87-(b+2*c+3*d)
 let f:=38-(c+d)
 let r:=min (24-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 change reverseRamp (m+2*g) 249 (87-g) r f u-reverseRamp (m+2*g) 249 (87-g-tailLen g) r f u=_
 have hr:r≤f:=min_le_right ..
 have hlen:tailLen g≤87-g:=min_le_right ..
 rw[reverse_eq _ _ _ _ _ _ hr,reverse_eq _ _ _ _ _ _ hr,endSum _ hlen]
 refine sum_congr rfl fun j hj=> ?_
 have hj':j<tailLen g:=mem_range.mp hj
 have hg:g≤87:=by unfold g;omega
 let i:=87-g-1-j
 let a:=163-g+j
 have he:a+b+c+d=163+j:=by unfold a g;omega
 have ho:offset (a+b+c+d)=2*(163+j)-249:=by
  rw[offset,he,ite_eq_right (by omega),topCap]
  omega
 have hi:a-(2*(163+j)-249)=i:=by unfold a i;omega
 have hg':Tickets.pairedGain i b c s (24-d) f =
   min (min (3*i) (2*i+r)) (min (i+f+r) u):=by
  dsimp only[Tickets.pairedGain,Tickets.gain,r,u]
  simp only[min_assoc,min_comm,min_left_comm]
 rw[charge,deg_eq]
 change m+2*g+i-(249+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
  Tickets.Joint.fee 87 24 38 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
 rw[ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,←hg']
 have hrel:2*g+i+(2*(163+j)-249)+i=249:=by unfold i;omega
 generalize Tickets.pairedGain i b c s (24-d) f=v
 omega

def rowBill(m b c d:ℕ):=baseFee m b c d+edgeFee m b c d

theorem fee_rows(m:ℕ):rows 87 24 (clipped (rowBill m))=bill m:=by
 refine count_rows _ _ ?_
 intro b c d hw
 rw[rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
 refine congrArg₂ Nat.add ?_ rfl
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[charge,deg_eq]
 change _=Tickets.Joint.fee 87 24 38 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤24 then
  loop (fun c=>loop (fun b=>g b c d) (87-3*d-2*c+1)) ((87-3*d)/2+1) else 0
def capacity:=clipped (rowArea 132051 (147*178305-0))
def demand(m:ℕ):=clipped (rowBill m)

end Aster71.Contact.JointSeed.FourthLeft
end
end JointRows

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum0:subtotal capacity 0=3145636795353∧subtotal (demand 147) 0=10545096:=Kq
theorem sum1:subtotal capacity 1=2959784010249∧subtotal (demand 147) 1=10077496:=Kq
theorem sum2:subtotal capacity 2=2778088783173∧subtotal (demand 147) 2=9611807:=Kq
theorem sum3:subtotal capacity 3=2600661226620∧subtotal (demand 147) 3=9147603:=Kq
theorem sum4:subtotal capacity 4=2427611453085∧subtotal (demand 147) 4=8684578:=Kq
theorem sum5:subtotal capacity 5=2259049575063∧subtotal (demand 147) 5=8222546:=Kq
theorem sum6:subtotal capacity 6=2095085705049∧subtotal (demand 147) 6=7761441:=Kq
theorem sum7:subtotal capacity 7=1935829955538∧subtotal (demand 147) 7=7301317:=Kq

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum8:subtotal capacity 8=1781392439025∧subtotal (demand 147) 8=6842348:=Kq
theorem sum9:subtotal capacity 9=1631883268005∧subtotal (demand 147) 9=6384828:=Kq
theorem sum10:subtotal capacity 10=1487412554973∧subtotal (demand 147) 10=5929171:=Kq
theorem sum11:subtotal capacity 11=1348090412424∧subtotal (demand 147) 11=5475911:=Kq
theorem sum12:subtotal capacity 12=1214026952853∧subtotal (demand 147) 12=5025702:=Kq
theorem sum13:subtotal capacity 13=1087064853240∧subtotal (demand 147) 13=4587393:=Kq
theorem sum14:subtotal capacity 14=965603118594∧subtotal (demand 147) 14=4154256:=Kq
theorem sum15:subtotal capacity 15=851506014945∧subtotal (demand 147) 15=3735702:=Kq

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum16:subtotal capacity 16=743151354405∧subtotal (demand 147) 16=3324971:=Kq
theorem sum17:subtotal capacity 17=642425124105∧subtotal (demand 147) 17=2932054:=Kq
theorem sum18:subtotal capacity 18=547683811209∧subtotal (demand 147) 18=2550141:=Kq
theorem sum19:subtotal capacity 19=460835256000∧subtotal (demand 147) 19=2189821:=Kq
theorem sum20:subtotal capacity 20=380214889950∧subtotal (demand 147) 20=1844217:=Kq
theorem sum21:subtotal capacity 21=307754661669∧subtotal (demand 147) 21=1524546:=Kq
theorem sum22:subtotal capacity 22=241772248212∧subtotal (demand 147) 22=1223872:=Kq
theorem sum23:subtotal capacity 23=184225941075∧subtotal (demand 147) 23=954078:=Kq

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum24:subtotal capacity 24=133415921844∧subtotal (demand 147) 24=708156:=Kq
theorem sum25:subtotal capacity 25=0∧subtotal (demand 147) 25=0:=Kq
theorem sum26:subtotal capacity 26=0∧subtotal (demand 147) 26=0:=Kq
theorem sum27:subtotal capacity 27=0∧subtotal (demand 147) 27=0:=Kq
theorem sum28:subtotal capacity 28=0∧subtotal (demand 147) 28=0:=Kq
theorem sum29:subtotal capacity 29=0∧subtotal (demand 147) 29=0:=Kq

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<30→subtotal g i=data i):
  rows 87 24 g=loop data 30:=by
 unfold rows
 rw[show 87/3+1=30 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)

def value0(i:ℕ):=([3145636795353,2959784010249,2778088783173,2600661226620,2427611453085,2259049575063,2095085705049,1935829955538,1781392439025,1631883268005,1487412554973,1348090412424,1214026952853,1087064853240,965603118594,851506014945,743151354405,642425124105,547683811209,460835256000,380214889950,307754661669,241772248212,184225941075,133415921844,0,0,0,0,0]:List ℕ)[i]?.getD 0
def value1(i:ℕ):=([10545096,10077496,9611807,9147603,8684578,8222546,7761441,7301317,6842348,6384828,5929171,5475911,5025702,4587393,4154256,3735702,3324971,2932054,2550141,2189821,1844217,1524546,1223872,954078,708156,0,0,0,0,0]:List ℕ)[i]?.getD 0
theorem values(i:ℕ)(hi:i<30):
  subtotal capacity i=value0 i∧subtotal (demand 147) i=value1 i:=by
 interval_cases i
 · exact sum0
 · exact sum1
 · exact sum2
 · exact sum3
 · exact sum4
 · exact sum5
 · exact sum6
 · exact sum7
 · exact sum8
 · exact sum9
 · exact sum10
 · exact sum11
 · exact sum12
 · exact sum13
 · exact sum14
 · exact sum15
 · exact sum16
 · exact sum17
 · exact sum18
 · exact sum19
 · exact sum20
 · exact sum21
 · exact sum22
 · exact sum23
 · exact sum24
 · exact sum25
 · exact sum26
 · exact sum27
 · exact sum28
 · exact sum29
theorem calc0:heightSum 132051 (147*178305-0)=34210206326658:=by
 rw[←col_rows (show 0<132051 by decide) _]
 refine Eq.trans (table capacity value0 (fun i hi=>(values i hi).1)) ?_
 decide+kernel
theorem calc1:bill 147=130739051:=by
 rw[←fee_rows 147]
 refine Eq.trans (table (demand 147) value1 (fun i hi=>(values i hi).2)) ?_
 decide+kernel

end Aster71.Contact.JointSeed.FourthLeft
end
