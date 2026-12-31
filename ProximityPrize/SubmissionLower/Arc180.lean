import ProximityPrize.SubmissionLower.FourthLeftSum
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.EntryGate
import ProximityPrize.SubmissionLower.HingeShift
import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.Slateord9_14
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.JointTable
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.CoupledSeed
import ProximityPrize.SubmissionLower.MidLaunch
import ProximityPrize.SubmissionLower.StationaryFast
import ProximityPrize.SubmissionLower.Grid00
import ProximityPrize.SubmissionLower.Arc181
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 247. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap(n:ℕ):=247-n

theorem top_anti:Antitone topCap:=by
 intro i j hij
 unfold topCap
 omega

def offset (n:ℕ):=if n≤163 then 0 else n-topCap n

def headroom(n g:ℕ):Prop:=n≤163∨g≤topCap n
instance:Decidable (headroom n m):=by unfold headroom;infer_instance

def tiles:=(entries 197 84 23).filter
 (fun x=>x 2+x 3≤37∧headroom x.degree (x 1+x 2+x 3))

theorem tile:x∈tiles↔x.degree≤197∧ord x≤84 ∧
  x 3≤23∧x 2+x 3≤37∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto

def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Tickets.Joint.fee 84 23 37 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hd:d≤23)(hc:c+d≤37)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by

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
 have hs:∀h a b c d,b+2*c+3*d≤84→d≤23→c+d≤37 →
   h<Tickets.Joint.fee 84 23 37 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤163∨i=q-topCap q:=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       omega
      have hq:q≤197:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤197 by omega,hw,hd,hc,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.Joint.fee 84 23 37 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hd:d≤23)(hc:c+d≤37)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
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

theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hd:d≤23)(hc:c+d≤37)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤197) hw hd hc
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

theorem collect_physical:collect k d n≤physical k 197 84 23 d n:=by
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

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def baseFee(m b c d:ℕ):=
 let s:=84-(b+2*c+3*d)
 let f:=37-(c+d)
 let r:=min (23-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 clippedRamp m (164-(b+c+d)) r f u

theorem base_eq(m b c d:ℕ):
  baseFee m b c d= ∑i∈range (164-(b+c+d)),Tickets.Joint.fee 84 23 37 m i b c d:=by
 dsimp only[baseFee]
 rw[clipped_eq _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
 simp only[min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.FourthRight
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 163 the edge n + b + c + d = 247 cuts each row once. -/
def tailLen(g:ℕ):=min (197-163) (84-g)
def clipped(row:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if c+d≤37 then row b c d else 0

theorem count_rows(F:Shape→ℕ)(row:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,b+2*c+3*d≤84 →
   row b c d= ∑i∈range (164-(b+c+d)+tailLen (b+c+d)),F (vec i b c d)):
  rows 84 23 (clipped row)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine rows_eq fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[deg_eq];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤37
 · simp only[hc,true_and,ite_true,hs b c d hw]
   let t:=164-(b+c+d)+tailLen (b+c+d)
   have ht:t≤197+1-(b+c+d):=by unfold t tailLen;omega
   have eq (i:ℕ) (hi:i<197+1-(b+c+d)):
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
 ramp (q-(b+c+d)*p) p (164-(b+c+d)+tailLen (b+c+d))

theorem col_rows{p:ℕ}(hp:0<p)(q:ℕ):
  rows 84 23 (clipped (rowArea p q))=heightSum p q:=by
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
 let s:=84-(b+2*c+3*d)
 let f:=37-(c+d)
 let r:=min (23-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 reverseRamp (m+2*g) 247 (84-g) r f u -
  reverseRamp (m+2*g) 247 (84-g-tailLen g) r f u

theorem edge_eq(m b c d:ℕ)(hw:b+2*c+3*d≤84):
  edgeFee m b c d =
   ∑j∈range (tailLen (b+c+d)),charge m (vec (164-(b+c+d)+j) b c d):=by
 let g:=b+c+d
 let s:=84-(b+2*c+3*d)
 let f:=37-(c+d)
 let r:=min (23-d) f
 let u:=min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 change reverseRamp (m+2*g) 247 (84-g) r f u-reverseRamp (m+2*g) 247 (84-g-tailLen g) r f u=_
 have hr:r≤f:=min_le_right ..
 have hlen:tailLen g≤84-g:=min_le_right ..
 rw[reverse_eq _ _ _ _ _ _ hr,reverse_eq _ _ _ _ _ _ hr,endSum _ hlen]
 refine sum_congr rfl fun j hj=> ?_
 have hj':j<tailLen g:=mem_range.mp hj
 have hg:g≤84:=by unfold g;omega
 let i:=84-g-1-j
 let a:=164-g+j
 have he:a+b+c+d=164+j:=by unfold a g;omega
 have ho:offset (a+b+c+d)=2*(164+j)-247:=by
  rw[offset,he,ite_eq_right (by omega),topCap]
  omega
 have hi:a-(2*(164+j)-247)=i:=by unfold a i;omega
 have hg':Tickets.pairedGain i b c s (23-d) f =
   min (min (3*i) (2*i+r)) (min (i+f+r) u):=by
  dsimp only[Tickets.pairedGain,Tickets.gain,r,u]
  simp only[min_assoc,min_comm,min_left_comm]
 rw[charge,deg_eq]
 change m+2*g+i-(247+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
  Tickets.Joint.fee 84 23 37 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
 rw[ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,←hg']
 have hrel:2*g+i+(2*(164+j)-247)+i=247:=by unfold i;omega
 generalize Tickets.pairedGain i b c s (23-d) f=v
 omega

def rowBill(m b c d:ℕ):=baseFee m b c d+edgeFee m b c d

theorem fee_rows(m:ℕ):rows 84 23 (clipped (rowBill m))=bill m:=by
 refine count_rows _ _ ?_
 intro b c d hw
 rw[rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
 refine congrArg₂ Nat.add ?_ rfl
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[charge,deg_eq]
 change _=Tickets.Joint.fee 84 23 37 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤23 then
  loop (fun c=>loop (fun b=>g b c d) (84-3*d-2*c+1)) ((84-3*d)/2+1) else 0
def capacity:=clipped (rowArea 132051 (147*178305-132051))
def demand(m:ℕ):=clipped (rowBill m)

end Aster71.Contact.JointSeed.FourthRight
end
end JointRows

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum0:subtotal capacity 0=2959784010249∧subtotal (demand 147) 0=10077496∧subtotal (demand 143) 0=9402361∧subtotal (demand 142) 0=9237844:=Kq
theorem sum1:subtotal capacity 1=2778088783173∧subtotal (demand 147) 1=9611807∧subtotal (demand 143) 1=8967915∧subtotal (demand 142) 1=8810937:=Kq
theorem sum2:subtotal capacity 2=2600661226620∧subtotal (demand 147) 2=9147603∧subtotal (demand 143) 2=8535446∧subtotal (demand 142) 2=8386138:=Kq
theorem sum3:subtotal capacity 3=2427611453085∧subtotal (demand 147) 3=8684578∧subtotal (demand 143) 3=8104544∧subtotal (demand 142) 3=7963011:=Kq
theorem sum4:subtotal capacity 4=2259049575063∧subtotal (demand 147) 4=8222546∧subtotal (demand 143) 4=7674919∧subtotal (demand 142) 4=7541240:=Kq
theorem sum5:subtotal capacity 5=2095085705049∧subtotal (demand 147) 5=7761441∧subtotal (demand 143) 5=7246401∧subtotal (demand 142) 5=7120629:=Kq
theorem sum6:subtotal capacity 6=1935829955538∧subtotal (demand 147) 6=7301317∧subtotal (demand 143) 6=6818940∧subtotal (demand 142) 6=6701102:=Kq
theorem sum7:subtotal capacity 7=1781392439025∧subtotal (demand 147) 7=6842348∧subtotal (demand 143) 7=6392606∧subtotal (demand 142) 7=6282703:=Kq

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum8:subtotal capacity 8=1631883268005∧subtotal (demand 147) 8=6384828∧subtotal (demand 143) 8=5967589∧subtotal (demand 142) 8=5865596:=Kq
theorem sum9:subtotal capacity 9=1487412554973∧subtotal (demand 147) 9=5929171∧subtotal (demand 143) 9=5544199∧subtotal (demand 142) 9=5450065:=Kq
theorem sum10:subtotal capacity 10=1348090412424∧subtotal (demand 147) 10=5475911∧subtotal (demand 143) 10=5122866∧subtotal (demand 142) 10=5036514:=Kq
theorem sum11:subtotal capacity 11=1214026952853∧subtotal (demand 147) 11=5025702∧subtotal (demand 143) 11=4704140∧subtotal (demand 142) 11=4625467:=Kq
theorem sum12:subtotal capacity 12=1087064853240∧subtotal (demand 147) 12=4587393∧subtotal (demand 143) 12=4296276∧subtotal (demand 142) 12=4225033:=Kq
theorem sum13:subtotal capacity 13=965603118594∧subtotal (demand 147) 13=4154256∧subtotal (demand 143) 13=3892916∧subtotal (demand 142) 13=3828944:=Kq
theorem sum14:subtotal capacity 14=851506014945∧subtotal (demand 147) 14=3735702∧subtotal (demand 143) 14=3502865∧subtotal (demand 142) 14=3445856:=Kq
theorem sum15:subtotal capacity 15=743151354405∧subtotal (demand 147) 15=3324971∧subtotal (demand 143) 15=3119745∧subtotal (demand 142) 15=3069484:=Kq

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum16:subtotal capacity 16=642425124105∧subtotal (demand 147) 16=2932054∧subtotal (demand 143) 16=2752929∧subtotal (demand 142) 16=2709049:=Kq
theorem sum17:subtotal capacity 17=547683811209∧subtotal (demand 147) 17=2550141∧subtotal (demand 143) 17=2396001∧subtotal (demand 142) 17=2358231:=Kq
theorem sum18:subtotal capacity 18=460835256000∧subtotal (demand 147) 18=2189821∧subtotal (demand 143) 18=2058921∧subtotal (demand 142) 18=2026836:=Kq
theorem sum19:subtotal capacity 19=380214889950∧subtotal (demand 147) 19=1844217∧subtotal (demand 143) 19=1735229∧subtotal (demand 142) 19=1708507:=Kq
theorem sum20:subtotal capacity 20=307754661669∧subtotal (demand 147) 20=1524546∧subtotal (demand 143) 20=1435516∧subtotal (demand 142) 20=1413681:=Kq
theorem sum21:subtotal capacity 21=241772248212∧subtotal (demand 147) 21=1223872∧subtotal (demand 143) 21=1153280∧subtotal (demand 142) 21=1135962:=Kq
theorem sum22:subtotal capacity 22=184225941075∧subtotal (demand 147) 22=954078∧subtotal (demand 143) 22=899766∧subtotal (demand 142) 22=886438:=Kq
theorem sum23:subtotal capacity 23=133415921844∧subtotal (demand 147) 23=708156∧subtotal (demand 143) 23=668412∧subtotal (demand 142) 23=658656:=Kq

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum24:subtotal capacity 24=0∧subtotal (demand 147) 24=0∧subtotal (demand 143) 24=0∧subtotal (demand 142) 24=0:=Kq
theorem sum25:subtotal capacity 25=0∧subtotal (demand 147) 25=0∧subtotal (demand 143) 25=0∧subtotal (demand 142) 25=0:=Kq
theorem sum26:subtotal capacity 26=0∧subtotal (demand 147) 26=0∧subtotal (demand 143) 26=0∧subtotal (demand 142) 26=0:=Kq
theorem sum27:subtotal capacity 27=0∧subtotal (demand 147) 27=0∧subtotal (demand 143) 27=0∧subtotal (demand 142) 27=0:=Kq
theorem sum28:subtotal capacity 28=0∧subtotal (demand 147) 28=0∧subtotal (demand 143) 28=0∧subtotal (demand 142) 28=0:=Kq

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<29→subtotal g i=data i):
  rows 84 23 g=loop data 29:=by
 unfold rows
 rw[show 84/3+1=29 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)

def value0(i:ℕ):=([2959784010249,2778088783173,2600661226620,2427611453085,2259049575063,2095085705049,1935829955538,1781392439025,1631883268005,1487412554973,1348090412424,1214026952853,1087064853240,965603118594,851506014945,743151354405,642425124105,547683811209,460835256000,380214889950,307754661669,241772248212,184225941075,133415921844,0,0,0,0,0]:List ℕ)[i]?.getD 0
def value1(i:ℕ):=([10077496,9611807,9147603,8684578,8222546,7761441,7301317,6842348,6384828,5929171,5475911,5025702,4587393,4154256,3735702,3324971,2932054,2550141,2189821,1844217,1524546,1223872,954078,708156,0,0,0,0,0]:List ℕ)[i]?.getD 0
def value2(i:ℕ):=([9402361,8967915,8535446,8104544,7674919,7246401,6818940,6392606,5967589,5544199,5122866,4704140,4296276,3892916,3502865,3119745,2752929,2396001,2058921,1735229,1435516,1153280,899766,668412,0,0,0,0,0]:List ℕ)[i]?.getD 0
def value3(i:ℕ):=([9237844,8810937,8386138,7963011,7541240,7120629,6701102,6282703,5865596,5450065,5036514,4625467,4225033,3828944,3445856,3069484,2709049,2358231,2026836,1708507,1413681,1135962,886438,658656,0,0,0,0,0]:List ℕ)[i]?.getD 0
theorem values(i:ℕ)(hi:i<29):
  subtotal capacity i=value0 i∧subtotal (demand 147) i=value1 i∧subtotal (demand 143) i=value2 i∧subtotal (demand 142) i=value3 i:=by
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
theorem calc0:heightSum 132051 (147*178305-132051)=31064569531305:=by
 rw[←col_rows (show 0<132051 by decide) _]
 refine Eq.trans (table capacity value0 (fun i hi=>(values i hi).1)) ?_
 decide+kernel
theorem calc1:bill 147=120193955:=by
 rw[←fee_rows 147]
 refine Eq.trans (table (demand 147) value1 (fun i hi=>(values i hi).2.1)) ?_
 decide+kernel
theorem calc2:bill 143=112393782:=by
 rw[←fee_rows 143]
 refine Eq.trans (table (demand 143) value2 (fun i hi=>(values i hi).2.2.1)) ?_
 decide+kernel

end Aster71.Contact.JointSeed.FourthRight
end
end
noncomputable section
namespace Aster71.Tests
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Layers Raw Census Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
def edgeTry11:Trial:=⟨1600,22,11,202,[7,3]⟩
namespace PassedgeTry11
theorem projection_ok:checkProjection edgeTry11=true:=Kq
def home3:List (List Window):=[
 [⟨8,33,280,1280,651808954,4,1⟩,⟨34,229,1320,9120,1737303557,1,1⟩],
 [⟨4,81,120,3200,1543222283,4,1⟩,⟨82,229,3240,9120,4365295248,1,1⟩],
 [⟨2,155,165,6160,3040279987,4,1⟩,⟨156,229,6200,9120,5622125220,1,1⟩],
 [⟨2,229,231,9120,4570382748,4,4⟩],
 [⟨3,229,297,9120,5456847552,4,5⟩],
 [⟨3,219,363,8720,6223385076,4,5⟩,⟨220,229,8760,9120,9519988969,1,1⟩],
 [⟨3,210,429,8360,6988859980,1,5⟩,⟨211,229,8400,9120,10879579579,1,1⟩],
 [⟨4,203,495,8080,7780929367,1,5⟩,⟨204,229,8120,9120,12277073147,1,1⟩]]
theorem home3_ok:scanChunk edgeTry11 false 11 3 home3=true:=Kq
def home11:List (List Window):=[
 [⟨4,198,561,7880,8616838929,1,5⟩,⟨199,229,7920,9120,13716637898,1,1⟩],
 [⟨4,194,627,7720,9487434135,1,5⟩,⟨195,229,7760,9120,15202157930,1,1⟩],
 [⟨5,191,693,7600,10403157516,4,5⟩,⟨192,229,7640,9120,16737242546,1,1⟩],
 [⟨5,189,759,7520,11375757838,4,5⟩,⟨190,229,7560,9120,18325233685,1,1⟩],
 [⟨5,187,825,7440,12376555954,4,5⟩,⟨188,229,7480,9120,21639947991,1,1⟩],
 [⟨6,229,891,9120,27660569145,1,4⟩],
 [⟨6,229,957,9120,29881102113,4,4⟩],
 [⟨6,229,1023,9120,32178161800,4,4⟩]]
theorem home11_ok:scanChunk edgeTry11 false 19 11 home11=true:=Kq
def home19:List (List Window):=[
 [⟨7,229,1089,9120,34554440182,4,4⟩],
 [⟨7,229,1155,9120,37012390710,4,4⟩],
 [⟨7,229,1221,9120,39554242708,4,4⟩],
 [⟨8,229,1287,9120,42182015972,4,5⟩],
 [⟨8,229,1353,9120,44897535313,4,5⟩],
 [⟨8,229,1419,9120,47702444828,4,5⟩],
 [⟨9,229,1485,9120,50598221702,4,5⟩],
 [⟨9,229,1551,9120,53586189442,4,5⟩]]
theorem home19_ok:scanChunk edgeTry11 false 27 19 home19=true:=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,56667530425,4,5⟩],
 [⟨10,229,1683,9120,59843297716,4,5⟩],
 [⟨10,229,1749,9120,63114426118,4,5⟩],
 [⟨10,229,1815,9120,70885196053,4,5⟩],
 [⟨11,229,1881,9120,74525284689,4,5⟩],
 [⟨11,229,1947,9120,78265977059,4,5⟩],
 [⟨11,229,2013,9120,82107919116,4,5⟩],
 [⟨12,229,2079,9120,86051676556,4,5⟩]]
theorem home27_ok:scanChunk edgeTry11 false 35 27 home27=true:=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,90097741731,4,5⟩],
 [⟨12,229,2211,9120,94246539995,4,5⟩],
 [⟨13,229,2277,9120,98498435502,4,5⟩],
 [⟨13,229,2343,9120,102853736512,4,5⟩],
 [⟨13,229,2409,9120,107312700220,5,5⟩],
 [⟨14,229,2475,9120,111875537162,5,5⟩],
 [⟨14,229,2541,9120,116542415217,5,5⟩],
 [⟨14,229,2607,9120,121313463256,5,5⟩]]
theorem home35_ok:scanChunk edgeTry11 false 43 35 home35=true:=Kq
def home43:List (List Window):=[
 [⟨15,229,2673,9120,126188774448,5,5⟩],
 [⟨15,229,2739,9120,131168409266,5,5⟩],
 [⟨15,229,2805,9120,136252398220,5,5⟩],
 [⟨16,229,2871,9120,141440744334,5,5⟩],
 [⟨16,229,2937,9120,146733425394,5,5⟩],
 [⟨16,229,3003,9120,152130395991,5,5⟩],
 [⟨17,229,3069,9120,157631589374,5,5⟩],
 [⟨17,229,3135,9120,163236919135,5,5⟩]]
theorem home43_ok:scanChunk edgeTry11 false 51 43 home43=true:=Kq
def home51:List (List Window):=[
 [⟨17,229,3201,9120,173767370382,5,1⟩],
 [⟨18,229,3267,9120,179716603893,5,1⟩],
 [⟨18,229,3333,9120,185771724292,5,1⟩],
 [⟨18,229,3399,9120,191932587991,5,1⟩],
 [⟨19,229,3465,9120,198199037173,6,1⟩],
 [⟨19,229,3531,9120,204570900804,6,1⟩],
 [⟨19,229,3597,9120,211047995551,6,1⟩],
 [⟨20,229,3663,9120,217630126625,6,5⟩]]
theorem home51_ok:scanChunk edgeTry11 false 59 51 home51=true:=Kq
def home59:List (List Window):=[
 [⟨20,229,3729,9120,224317088543,6,5⟩],
 [⟨20,229,3795,9120,231108665832,6,5⟩],
 [⟨21,229,3861,9120,238004633664,6,5⟩],
 [⟨21,229,3927,9120,245004758445,6,5⟩],
 [⟨21,229,3993,9120,252108798342,6,5⟩],
 [⟨22,229,4059,9120,259316503779,6,5⟩],
 [⟨22,229,4125,9120,266627617880,7,5⟩],
 [⟨22,229,4191,9120,274041876877,7,5⟩]]
theorem home59_ok:scanChunk edgeTry11 false 67 59 home59=true:=Kq
def home67:List (List Window):=[
 [⟨23,229,4257,9120,281559010489,7,6⟩],
 [⟨23,229,4323,9120,289178742265,7,6⟩],
 [⟨23,229,4389,9120,296900789896,7,6⟩],
 [⟨24,229,4455,9120,304724865508,7,6⟩],
 [⟨24,229,4521,9120,312650675928,7,6⟩],
 [⟨24,229,4587,9120,320677922924,8,6⟩],
 [⟨25,229,4653,9120,328806303434,8,6⟩],
 [⟨25,229,4719,9120,337035509768,8,6⟩]]
theorem home67_ok:scanChunk edgeTry11 false 75 67 home67=true:=Kq
def home75:List (List Window):=[
 [⟨25,229,4785,9120,345365229800,8,6⟩],
 [⟨26,229,4851,9120,353795147140,8,6⟩],
 [⟨26,229,4917,9120,362324941296,9,6⟩],
 [⟨26,229,4983,9120,370954287822,9,6⟩],
 [⟨27,229,5049,9120,379682858451,9,6⟩],
 [⟨27,229,5115,9120,388510321223,9,6⟩],
 [⟨27,229,5181,9120,397436340598,10,6⟩],
 [⟨28,229,5247,9120,406460577563,10,6⟩]]
theorem home75_ok:scanChunk edgeTry11 false 83 75 home75=true:=Kq
def home83:List (List Window):=[
 [⟨28,229,5313,9120,415582689729,10,6⟩],
 [⟨28,229,5379,9120,424802331422,11,6⟩],
 [⟨29,229,5445,9120,437600298300,11,6⟩],
 [⟨29,229,5511,9120,447082397365,11,6⟩],
 [⟨29,229,5577,9120,456661650454,12,6⟩],
 [⟨30,229,5643,9120,466337697468,12,6⟩],
 [⟨30,229,5709,9120,476110175330,13,6⟩],
 [⟨30,229,5775,9120,485978718039,14,7⟩]]
theorem home83_ok:scanChunk edgeTry11 false 91 83 home83=true:=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,420645146289,8,7⟩],
 [⟨31,229,9120,9120,429177390337,8,7⟩],
 [⟨31,229,9120,9120,437790168204,8,7⟩],
 [⟨32,229,9120,9120,446483159956,8,7⟩],
 [⟨32,229,9120,9120,455256043362,9,7⟩],
 [⟨32,229,9120,9120,464108493933,9,7⟩],
 [⟨33,229,9120,9120,473040184941,9,7⟩],
 [⟨33,229,9120,9120,482050787445,9,7⟩]]
theorem home91_ok:scanChunk edgeTry11 false 99 91 home91=true:=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨4,114,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk edgeTry11 true 11 3 far3=true:=Kq
def far11:List (List Window):=[
 [⟨4,114,0,0,0,0,0⟩],
 [⟨4,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk edgeTry11 true 19 11 far11=true:=Kq
def far19:List (List Window):=[
 [⟨7,114,0,0,0,0,0⟩],
 [⟨7,114,0,0,0,0,0⟩],
 [⟨7,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨9,114,0,0,0,0,0⟩],
 [⟨9,114,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk edgeTry11 true 27 19 far19=true:=Kq
def far27:List (List Window):=[
 [⟨9,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨11,114,0,0,0,0,0⟩],
 [⟨11,114,1947,4520,31756093715,4,1⟩],
 [⟨11,114,2013,4520,33131700510,4,1⟩],
 [⟨12,114,2079,4520,34535548253,4,1⟩]]
theorem far27_ok:scanChunk edgeTry11 true 35 27 far27=true:=Kq
def far35:List (List Window):=[
 [⟨12,114,2145,4520,35967801855,4,1⟩],
 [⟨12,114,2211,4520,37428599587,4,1⟩],
 [⟨13,114,2277,4520,38918054546,4,1⟩],
 [⟨13,114,2343,4520,40436256035,4,1⟩],
 [⟨13,114,2409,4520,41983270890,4,1⟩],
 [⟨14,114,2475,4520,43559144721,1,1⟩],
 [⟨14,114,2541,4520,45163903089,1,1⟩],
 [⟨14,114,2607,4520,46797552618,4,1⟩]]
theorem far35_ok:scanChunk edgeTry11 true 43 35 far35=true:=Kq
def far43:List (List Window):=[
 [⟨15,114,2673,4520,48460082036,1,1⟩],
 [⟨15,114,2739,4520,50151463154,1,1⟩],
 [⟨15,114,2805,4520,51871651783,1,1⟩],
 [⟨16,114,2871,4520,53620588596,1,1⟩],
 [⟨16,114,2937,4520,55398199928,1,1⟩],
 [⟨16,114,3003,4520,57204398526,4,1⟩],
 [⟨17,114,3069,4520,59039084250,1,1⟩]]
theorem far43_ok:scanChunk edgeTry11 true 50 43 far43=true:=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans edgeTry11 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:edgeTry11.Checked:=by
 have h:=coverage
 let W:=edgeTry11
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry11
def edgeTry1212:Trial:=⟨1500,16,12,196,[6,3]⟩
namespace PassedgeTry1212
theorem projection_ok:checkProjection edgeTry1212=true:=Kq
def home3:List (List Window):=[
 [⟨7,17,240,640,447497339,1,1⟩,⟨18,235,680,9360,1704293707,4,1⟩],
 [⟨4,91,120,3600,1584964278,4,1⟩,⟨92,229,3640,9120,4227519921,1,1⟩,⟨230,235,9160,9360,4283035957,1,1⟩],
 [⟨2,156,165,6200,2955002244,4,1⟩,⟨157,229,6240,9120,5446037107,1,1⟩,⟨230,235,9160,9360,5518070861,1,1⟩],
 [⟨2,235,231,9360,4491709686,4,4⟩],
 [⟨3,232,297,9240,5331584045,4,5⟩,⟨233,235,9280,9360,8050658848,1,1⟩],
 [⟨3,220,363,8760,6057687162,4,5⟩,⟨221,229,8800,9120,9233309926,1,1⟩,⟨230,235,9160,9360,9360115814,1,1⟩],
 [⟨3,211,429,8400,6808928163,4,5⟩,⟨212,229,8440,9120,10557845833,1,1⟩,⟨230,235,9160,9360,10705292387,1,1⟩],
 [⟨4,204,495,8120,7587704197,4,5⟩,⟨205,229,8160,9120,11921346696,1,1⟩,⟨230,235,9160,9360,12090907470,1,1⟩]]
theorem home3_ok:scanChunk edgeTry1212 false 11 3 home3=true:=Kq
def home11:List (List Window):=[
 [⟨4,199,561,7920,8410979454,4,5⟩,⟨200,229,7960,9120,13328052236,1,1⟩,⟨230,235,9160,9360,13521347395,1,1⟩],
 [⟨4,195,627,7760,9269909774,4,5⟩,⟨196,229,7800,9120,14781901214,1,1⟩,⟨230,235,9160,9360,15000682786,1,1⟩],
 [⟨5,192,693,7640,10174815256,4,5⟩,⟨193,229,7680,9120,16286541167,1,1⟩,⟨230,235,9160,9360,16532678680,1,1⟩],
 [⟨5,190,759,7560,11137342754,4,5⟩,⟨191,229,7600,9120,17845336822,1,1⟩,⟨230,235,9160,9360,18120803567,1,1⟩],
 [⟨5,188,825,7480,12129327465,4,5⟩,⟨189,229,7520,9120,21080156955,1,1⟩,⟨230,235,9160,9360,19768239418,1,1⟩],
 [⟨6,229,891,9120,26965160953,4,4⟩,⟨230,235,9160,9360,21477893348,1,1⟩],
 [⟨6,229,957,9120,29151817642,4,4⟩,⟨230,235,9160,9360,23252410845,1,1⟩],
 [⟨6,229,1023,9120,31416515137,4,4⟩,⟨230,235,9160,9360,25094190286,1,1⟩]]
theorem home11_ok:scanChunk edgeTry1212 false 19 11 home11=true:=Kq
def home19:List (List Window):=[
 [⟨7,229,1089,9120,33761914719,4,4⟩,⟨230,235,9160,9360,27005398306,1,1⟩],
 [⟨7,229,1155,9120,36190431294,4,4⟩,⟨230,235,9160,9360,28987985630,1,1⟩],
 [⟨7,229,1221,9120,38704249422,4,4⟩,⟨230,235,9160,9360,31043702983,1,1⟩],
 [⟨8,229,1287,9120,41305339405,4,5⟩,⟨230,235,9160,9360,33174116773,1,1⟩],
 [⟨8,229,1353,9120,43995473148,4,5⟩,⟨230,235,9160,9360,35380624298,1,1⟩],
 [⟨8,229,1419,9120,46776239586,4,5⟩,⟨230,235,9160,9360,37664468293,1,1⟩],
 [⟨9,229,1485,9120,49649059476,4,5⟩,⟨230,235,9160,9360,40026750685,1,1⟩],
 [⟨9,229,1551,9120,52615199463,4,5⟩,⟨230,235,9160,9360,42468445473,1,1⟩]]
theorem home19_ok:scanChunk edgeTry1212 false 27 19 home19=true:=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,55675785322,4,5⟩,⟨230,235,9160,9360,44990410700,1,1⟩],
 [⟨10,229,1683,9120,58831814326,4,5⟩,⟨230,235,9160,9360,47593399497,1,1⟩],
 [⟨10,229,1749,9120,62084166747,4,5⟩,⟨230,235,9160,9360,50278070214,1,1⟩],
 [⟨10,229,1815,9120,69719901269,4,5⟩,⟨230,235,9160,9360,53044995672,1,5⟩],
 [⟨11,229,1881,9120,73340228728,4,5⟩,⟨230,235,9160,9360,55894671575,1,5⟩],
 [⟨11,229,1947,9120,77062064819,4,5⟩,⟨230,235,9160,9360,58827524132,5,5⟩],
 [⟨11,229,2013,9120,80886006120,4,5⟩,⟨230,235,9160,9360,61843916944,5,5⟩],
 [⟨12,229,2079,9120,84812570973,4,5⟩,⟨230,235,9160,9360,64944157216,5,6⟩]]
theorem home27_ok:scanChunk edgeTry1212 false 35 27 home27=true:=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,88842206471,4,5⟩,⟨230,235,9160,9360,68128501344,5,6⟩],
 [⟨12,229,2211,9120,92975294840,5,5⟩,⟨230,235,9160,9360,71397159934,6,6⟩],
 [⟨13,229,2277,9120,97212159242,5,5⟩,⟨230,235,9160,9360,74750302309,6,6⟩],
 [⟨13,229,2343,9120,101553069056,5,5⟩,⟨230,235,9160,9360,78188060544,6,6⟩],
 [⟨13,229,2409,9120,105998244672,5,5⟩,⟨230,235,9160,9360,81710533091,6,6⟩],
 [⟨14,229,2475,9120,110547861837,5,5⟩,⟨230,235,9160,9360,85317788011,6,6⟩],
 [⟨14,229,2541,9120,115202055597,5,5⟩,⟨230,235,9160,9360,89009865884,6,6⟩],
 [⟨14,229,9120,9120,101747549154,5,5⟩,⟨230,235,9160,9360,92786782402,6,6⟩]]
theorem home35_ok:scanChunk edgeTry1212 false 43 35 home35=true:=Kq
def home43:List (List Window):=[
 [⟨15,229,9120,9120,105872726369,5,5⟩,⟨230,235,9160,9360,96648530693,6,6⟩],
 [⟨15,229,9120,9120,110086767921,5,5⟩,⟨230,235,9160,9360,100595083408,6,7⟩],
 [⟨15,229,9120,9120,114389677791,5,5⟩,⟨230,235,9160,9360,104626394582,6,7⟩],
 [⟨16,229,9120,9120,118781437960,5,5⟩,⟨230,235,9160,9360,108742401307,6,7⟩],
 [⟨16,229,9120,9120,123262010244,5,5⟩,⟨230,235,9160,9360,112943025231,6,7⟩],
 [⟨16,229,9120,9120,127831337959,5,5⟩,⟨230,235,9160,9360,117228173898,6,7⟩],
 [⟨17,229,9120,9120,132489347420,5,5⟩,⟨230,235,9160,9360,121597741958,6,7⟩],
 [⟨17,229,9120,9120,137235949310,5,5⟩,⟨230,235,9160,9360,126051612249,7,7⟩]]
theorem home43_ok:scanChunk edgeTry1212 false 51 43 home43=true:=Kq
def home51:List (List Window):=[
 [⟨17,229,9120,9120,146084228121,5,5⟩,⟨230,235,9160,9360,130589656766,7,7⟩],
 [⟨18,229,9120,9120,151122348347,5,5⟩,⟨230,235,9160,9360,135211737542,7,7⟩],
 [⟨18,229,9120,9120,156250523007,5,5⟩,⟨230,235,9160,9360,139917707430,7,7⟩],
 [⟨18,229,9120,9120,161468616958,5,5⟩,⟨230,235,9160,9360,144707410815,7,7⟩],
 [⟨19,229,9120,9120,166776483779,5,5⟩,⟨230,235,9160,9360,149580684252,7,7⟩],
 [⟨19,229,9120,9120,172173966587,5,5⟩,⟨230,235,9160,9360,154537357044,7,7⟩],
 [⟨19,229,9120,9120,177660898763,5,5⟩,⟨230,235,9160,9360,159577251759,7,7⟩],
 [⟨20,229,9120,9120,183237104627,5,5⟩,⟨230,235,9160,9360,164700184703,7,7⟩]]
theorem home51_ok:scanChunk edgeTry1212 false 59 51 home51=true:=Kq
def home59:List (List Window):=[
 [⟨20,229,9120,9120,188902400043,5,5⟩,⟨230,235,9160,9360,169905966341,7,7⟩],
 [⟨20,229,9120,9120,194656592977,5,5⟩,⟨230,235,9160,9360,175194401686,7,7⟩],
 [⟨21,229,3861,9120,236390001868,7,5⟩,⟨230,235,9160,9360,180565290645,7,8⟩],
 [⟨21,229,3927,9120,243383134975,7,5⟩,⟨230,235,9160,9360,186018428334,7,8⟩],
 [⟨21,229,3993,9120,250480349341,7,6⟩,⟨230,235,9160,9360,191553605362,7,8⟩],
 [⟨22,229,4059,9120,257681386765,7,6⟩,⟨230,235,9160,9360,197170608097,7,8⟩],
 [⟨22,229,4125,9120,264985982235,7,6⟩,⟨230,235,9160,9360,202869218893,7,8⟩],
 [⟨22,229,4191,9120,272393864311,8,6⟩,⟨230,235,9160,9360,208649216310,7,8⟩]]
theorem home59_ok:scanChunk edgeTry1212 false 67 59 home59=true:=Kq
def home67:List (List Window):=[
 [⟨23,229,4257,9120,279904755467,8,6⟩,⟨230,235,9160,9360,214510375308,8,8⟩],
 [⟨23,229,4323,9120,287518372410,8,6⟩,⟨230,235,9160,9360,220452467423,8,8⟩],
 [⟨23,229,4389,9120,295234426370,8,6⟩,⟨230,235,9160,9360,226475260927,8,8⟩],
 [⟨24,229,4455,9120,303052623365,8,6⟩,⟨230,235,9160,9360,232578520979,8,8⟩],
 [⟨24,229,4521,9120,310972664446,9,6⟩,⟨230,235,9160,9360,238762009754,8,8⟩],
 [⟨24,229,4587,9120,318994245922,9,6⟩,⟨230,235,9160,9360,245025486569,8,8⟩],
 [⟨25,229,4653,9120,327117059559,9,6⟩,⟨230,235,9160,9360,251368707992,8,8⟩],
 [⟨25,229,4719,9120,335340792776,9,6⟩,⟨230,235,9160,9360,257791427947,8,9⟩]]
theorem home67_ok:scanChunk edgeTry1212 false 75 67 home67=true:=Kq
def home75:List (List Window):=[
 [⟨25,229,4785,9120,343665128811,10,6⟩,⟨230,235,9160,9360,264293397800,8,9⟩],
 [⟨26,229,4851,9120,352089746883,10,6⟩,⟨230,235,9160,9360,270874366452,8,9⟩],
 [⟨26,229,4917,9120,360614322337,10,6⟩,⟨230,235,9160,9360,277534080411,8,9⟩],
 [⟨26,229,4983,9120,369238526778,11,6⟩,⟨230,235,9160,9360,284272283863,9,9⟩],
 [⟨27,229,9120,9120,320576974597,7,6⟩,⟨230,235,9160,9360,291088718741,9,9⟩],
 [⟨27,229,9120,9120,328059944432,7,6⟩,⟨230,235,9160,9360,297983124778,9,9⟩],
 [⟨27,229,9120,9120,335626563187,7,6⟩,⟨230,235,9160,9360,304955239564,9,9⟩],
 [⟨28,229,9120,9120,343276540598,7,6⟩,⟨230,235,9160,9360,312004798598,9,10⟩]]
theorem home75_ok:scanChunk edgeTry1212 false 83 75 home75=true:=Kq
def home83:List (List Window):=[
 [⟨28,229,9120,9120,351009583674,7,6⟩,⟨230,235,9160,9360,319131535326,9,10⟩],
 [⟨28,229,9120,9120,358825396761,7,7⟩,⟨230,235,9160,9360,326335181189,9,10⟩],
 [⟨29,229,9120,9120,369647201623,7,6⟩,⟨230,235,9160,9360,333615465656,10,10⟩],
 [⟨29,229,9120,9120,377685612601,8,7⟩,⟨230,235,9160,9360,340972116260,10,10⟩],
 [⟨29,229,9120,9120,385806469781,8,7⟩,⟨230,235,9160,9360,348404858631,10,11⟩],
 [⟨30,229,9120,9120,394009465655,8,7⟩,⟨230,235,9160,9360,355913416520,10,11⟩],
 [⟨30,229,9120,9120,402294290290,8,7⟩,⟨230,235,9160,9360,363497511827,11,11⟩],
 [⟨30,229,9120,9120,410660631363,9,7⟩,⟨230,235,9160,9360,371156864625,11,12⟩]]
theorem home83_ok:scanChunk edgeTry1212 false 91 83 home83=true:=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,419108174208,9,7⟩,⟨230,235,9160,9360,378891193181,11,12⟩],
 [⟨31,229,9120,9120,427636601843,9,7⟩,⟨230,235,9160,9360,386700213975,12,12⟩],
 [⟨31,229,9120,9120,436245595010,10,7⟩,⟨230,235,9160,9360,394583641716,12,14⟩],
 [⟨32,229,9120,9120,444934832201,10,7⟩,⟨230,235,9160,9360,402541189359,12,14⟩],
 [⟨32,229,9120,9120,453703989685,10,8⟩,⟨230,235,9160,9360,410572568121,14,14⟩],
 [⟨32,229,9120,9120,462552741537,11,8⟩,⟨230,235,9160,9360,418677487488,14,14⟩],
 [⟨33,229,9120,9120,471480759653,11,8⟩,⟨230,235,9160,9360,426855655232,14,16⟩]]
theorem home91_ok:scanChunk edgeTry1212 false 98 91 home91=true:=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨4,117,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk edgeTry1212 true 11 3 far3=true:=Kq
def far11:List (List Window):=[
 [⟨4,117,0,0,0,0,0⟩],
 [⟨4,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk edgeTry1212 true 19 11 far11=true:=Kq
def far19:List (List Window):=[
 [⟨7,117,0,0,0,0,0⟩],
 [⟨7,117,0,0,0,0,0⟩],
 [⟨7,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨9,117,0,0,0,0,0⟩],
 [⟨9,117,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk edgeTry1212 true 27 19 far19=true:=Kq
def far27:List (List Window):=[
 [⟨9,117,0,0,0,0,0⟩],
 [⟨10,117,0,0,0,0,0⟩],
 [⟨10,117,0,0,0,0,0⟩],
 [⟨10,117,1815,4640,28958922516,4,1⟩],
 [⟨11,117,1881,4640,30293550702,4,1⟩],
 [⟨11,117,1947,4640,31657457037,4,1⟩],
 [⟨11,117,2013,4640,33050860613,4,1⟩],
 [⟨12,117,2079,4640,34473949796,4,1⟩]]
theorem far27_ok:scanChunk edgeTry1212 true 35 27 far27=true:=Kq
def far35:List (List Window):=[
 [⟨12,117,2145,4640,35926884003,4,1⟩],
 [⟨12,117,2211,4640,37409795381,4,1⟩],
 [⟨13,117,2277,4640,38922790409,4,1⟩],
 [⟨13,117,2343,4640,40465951409,4,1⟩],
 [⟨13,117,2409,4640,42039337974,4,1⟩],
 [⟨14,117,2475,4640,43642988305,4,1⟩],
 [⟨14,117,2541,4640,45276920476,4,1⟩],
 [⟨14,117,2607,4640,46941133614,4,1⟩]]
theorem far35_ok:scanChunk edgeTry1212 true 43 35 far35=true:=Kq
def far43:List (List Window):=[
 [⟨15,117,2673,4640,48635609005,4,1⟩],
 [⟨15,117,2739,4640,50360311125,4,1⟩],
 [⟨15,117,2805,4640,52115188606,4,1⟩],
 [⟨16,117,2871,4640,53900175129,4,1⟩],
 [⟨16,117,2937,4640,55715190268,4,1⟩],
 [⟨16,117,3003,4640,57560140259,4,1⟩]]
theorem far43_ok:scanChunk edgeTry1212 true 49 43 far43=true:=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans edgeTry1212 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:edgeTry1212.Checked:=by
 have h:=coverage
 let W:=edgeTry1212
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry1212
def edgeTry21_13:Trial:=⟨1000,21,13,180,[5,3]⟩
namespace PassedgeTry21_13
theorem projection_ok:checkProjection edgeTry21_13=true:=Kq
def home3:List (List Window):=[
 [⟨6,108,200,4280,941050568,4,1⟩,⟨109,229,4320,9120,2465866594,1,1⟩,⟨230,230,9160,9160,2471275008,1,1⟩],
 [⟨4,189,120,7520,1876963917,4,1⟩,⟨190,229,7560,9120,3457243856,1,1⟩,⟨230,230,9160,9160,3464874927,1,1⟩],
 [⟨2,230,165,9160,2961621728,4,5⟩],
 [⟨2,211,231,8400,3502044012,4,5⟩,⟨212,229,8440,9120,5490364234,1,1⟩,⟨230,230,9160,9160,5502798102,1,1⟩],
 [⟨3,198,297,7880,4059222305,1,5⟩,⟨199,229,7920,9120,6547549820,1,1⟩,⟨230,230,9160,9160,6562649406,1,1⟩],
 [⟨3,188,363,7480,4629310511,1,5⟩,⟨189,229,7520,9120,7640230580,1,1⟩,⟨230,230,9160,9160,7658221324,1,1⟩],
 [⟨3,181,429,7200,5231695850,1,5⟩,⟨182,229,7240,9120,8773961058,1,1⟩,⟨230,230,9160,9160,8795100471,1,1⟩],
 [⟨4,176,495,7000,5869821991,1,5⟩,⟨177,229,7040,9120,9953814193,1,1⟩,⟨230,230,9160,9160,9978388120,1,1⟩]]
theorem home3_ok:scanChunk edgeTry21_13 false 11 3 home3=true:=Kq
def home11:List (List Window):=[
 [⟨4,172,561,6840,6537878777,1,5⟩,⟨173,229,6880,9120,11184412469,1,1⟩,⟨230,230,9160,9160,11212731445,1,1⟩],
 [⟨4,170,627,6760,7271424518,4,5⟩,⟨171,229,6800,9120,12469947566,1,1⟩,⟨230,230,9160,9160,12502343356,1,1⟩],
 [⟨5,168,693,6680,8031712977,4,6⟩,⟨169,229,6720,9120,13814199176,1,1⟩,⟨230,230,9160,9160,13851021550,1,1⟩],
 [⟨5,167,759,6640,8853464155,4,6⟩,⟨168,229,6680,9120,15220556160,1,4⟩,⟨230,230,9160,9160,15262169966,1,1⟩],
 [⟨5,167,825,6640,9750108177,4,6⟩,⟨168,229,6680,9120,18022246203,1,1⟩,⟨230,230,9160,9160,16738823017,1,1⟩],
 [⟨6,225,891,8960,22914465763,4,6⟩,⟨226,229,9000,9120,19658287902,1,1⟩,⟨230,230,9160,9160,18283671974,1,1⟩],
 [⟨6,224,957,8920,24825432226,4,6⟩,⟨225,229,8960,9120,21366026215,1,1⟩,⟨230,230,9160,9160,19899092557,1,1⟩],
 [⟨6,224,1023,8920,26886964870,4,6⟩,⟨225,229,8960,9120,23147712899,1,1⟩,⟨230,230,9160,9160,21587172815,1,1⟩]]
theorem home11_ok:scanChunk edgeTry21_13 false 19 11 home11=true:=Kq
def home19:List (List Window):=[
 [⟨7,225,1089,8960,29124824338,4,7⟩,⟨226,229,9000,9120,25005335134,1,1⟩,⟨230,230,9160,9160,23349740493,1,1⟩],
 [⟨7,226,1155,9000,31469336208,4,7⟩,⟨227,229,9040,9120,26940640028,1,1⟩,⟨230,230,9160,9160,25188389302,5,5⟩],
 [⟨7,227,1221,9040,33923806462,4,8⟩,⟨228,229,9080,9120,28955158053,1,1⟩,⟨230,230,9160,9160,27104503650,5,5⟩],
 [⟨8,228,9080,9080,30950942209,6,8⟩,⟨229,229,9120,9120,31050225101,5,5⟩,⟨230,230,9160,9160,29099281584,6,6⟩],
 [⟨8,229,9120,9120,33227002958,6,9⟩,⟨230,230,9160,9160,31173755797,6,6⟩],
 [⟨8,229,1419,9120,41838777781,4,9⟩,⟨230,230,9160,9160,33328812685,6,6⟩],
 [⟨9,229,1485,9120,44601282986,4,9⟩,⟨230,230,9160,9160,35565209479,7,7⟩],
 [⟨9,229,1551,9120,47463215153,4,9⟩,⟨230,230,9160,9160,37883589547,7,7⟩]]
theorem home19_ok:scanChunk edgeTry21_13 false 27 19 home19=true:=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,50425325031,4,9⟩,⟨230,230,9160,9160,40284495989,7,7⟩],
 [⟨10,229,1683,9120,53488249679,4,9⟩,⟨230,230,9160,9160,42768383660,8,8⟩],
 [⟨10,229,1749,9120,56652525478,5,9⟩,⟨230,230,9160,9160,45335629769,8,8⟩],
 [⟨10,229,1815,9120,63573836599,4,7⟩,⟨230,230,9160,9160,47986543192,8,8⟩],
 [⟨11,229,1881,9120,67101748182,5,7⟩,⟨230,230,9160,9160,50721372647,8,8⟩],
 [⟨11,229,1947,9120,70735812571,5,7⟩,⟨230,230,9160,9160,53540313849,9,9⟩],
 [⟨11,229,2013,9120,74476331868,5,7⟩,⟨230,230,9160,9160,56443515775,9,9⟩],
 [⟨12,229,2079,9120,78323546776,5,7⟩,⟨230,230,9160,9160,59431086133,9,9⟩]]
theorem home27_ok:scanChunk edgeTry21_13 false 35 27 home27=true:=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,82277643248,5,7⟩,⟨230,230,9160,9160,62503096158,9,9⟩],
 [⟨12,229,9120,9120,73230155114,5,7⟩,⟨230,230,9160,9160,65659584787,9,9⟩],
 [⟨13,229,9120,9120,76765530565,5,7⟩,⟨230,230,9160,9160,68900562323,9,9⟩],
 [⟨13,229,9120,9120,80391801691,5,7⟩,⟨230,230,9160,9160,72226013627,10,10⟩],
 [⟨13,229,9120,9120,84108984973,5,7⟩,⟨230,230,9160,9160,75635900924,10,10⟩],
 [⟨14,229,9120,9120,87917070289,5,7⟩,⟨230,230,9160,9160,79130166250,10,10⟩],
 [⟨14,229,9120,9120,91816023617,5,7⟩,⟨230,230,9160,9160,82708733603,10,10⟩],
 [⟨14,229,9120,9120,95805789431,5,7⟩,⟨230,230,9160,9160,86371510826,10,10⟩]]
theorem home35_ok:scanChunk edgeTry21_13 false 43 35 home35=true:=Kq
def home43:List (List Window):=[
 [⟨15,229,9120,9120,99886292819,5,7⟩,⟨230,230,9160,9160,90118391262,10,10⟩],
 [⟨15,229,9120,9120,104057441365,5,7⟩,⟨230,230,9160,9160,93949255211,10,10⟩],
 [⟨15,229,9120,9120,108319126812,5,7⟩,⟨230,230,9160,9160,97863971208,10,10⟩],
 [⟨16,229,9120,9120,112671226548,5,7⟩,⟨230,230,9160,9160,101862397153,9,9⟩],
 [⟨16,229,9120,9120,117113604912,6,7⟩,⟨230,230,9160,9160,105944381306,9,9⟩],
 [⟨16,229,9120,9120,121646114373,6,7⟩,⟨230,230,9160,9160,110109763165,9,9⟩],
 [⟨17,229,9120,9120,126268596563,6,7⟩,⟨230,230,9160,9160,114358374245,9,9⟩],
 [⟨17,229,9120,9120,130980883206,6,7⟩,⟨230,230,9160,9160,118690038764,9,9⟩]]
theorem home43_ok:scanChunk edgeTry21_13 false 51 43 home43=true:=Kq
def home51:List (List Window):=[
 [⟨17,229,9120,9120,139400036083,6,6⟩,⟨230,230,9160,9160,123104574256,9,9⟩],
 [⟨18,229,9120,9120,144403044847,6,6⟩,⟨230,230,9160,9160,127601792109,9,9⟩],
 [⟨18,229,9120,9120,149497207771,6,6⟩,⟨230,230,9160,9160,132181498049,9,9⟩],
 [⟨18,229,3399,9120,182371317852,7,7⟩,⟨230,230,9160,9160,136843492566,9,9⟩],
 [⟨19,229,3465,9120,188591591873,7,7⟩,⟨230,230,9160,9160,141587571296,9,9⟩],
 [⟨19,229,3531,9120,194918606273,7,7⟩,⟨230,230,9160,9160,146413525363,9,9⟩],
 [⟨19,229,3597,9120,201352102283,7,7⟩,⟨230,230,9160,9160,151321141677,9,9⟩],
 [⟨20,229,3663,9120,207891814424,8,7⟩,⟨230,230,9160,9160,156310203212,9,9⟩]]
theorem home51_ok:scanChunk edgeTry21_13 false 59 51 home51=true:=Kq
def home59:List (List Window):=[
 [⟨20,229,3729,9120,214537470944,8,7⟩,⟨230,230,9160,9160,161380489242,9,9⟩],
 [⟨20,229,3795,9120,221288794217,8,7⟩,⟨230,230,9160,9160,166531775564,9,9⟩],
 [⟨21,229,3861,9120,228145501099,8,7⟩,⟨230,230,9160,9160,171763834687,9,9⟩],
 [⟨21,229,3927,9120,235107303245,8,7⟩,⟨230,230,9160,9160,177076436013,9,9⟩],
 [⟨21,229,3993,9120,242173907406,9,7⟩,⟨230,230,9160,9160,182469345986,9,9⟩],
 [⟨22,229,4059,9120,249345015686,9,7⟩,⟨230,230,9160,9160,187942328241,9,9⟩],
 [⟨22,229,4125,9120,256620325783,9,7⟩,⟨230,230,9160,9160,193495143724,9,9⟩],
 [⟨22,229,4191,9120,263999531203,10,7⟩,⟨230,230,9160,9160,199127550810,9,9⟩]]
theorem home59_ok:scanChunk edgeTry21_13 false 67 59 home59=true:=Kq
def home67:List (List Window):=[
 [⟨23,229,4257,9120,271482321452,10,7⟩,⟨230,230,9160,9160,204839305403,9,9⟩],
 [⟨23,229,4323,9120,279068382213,10,7⟩,⟨230,230,9160,9160,210630161032,9,9⟩],
 [⟨23,229,4389,9120,286757395511,11,7⟩,⟨230,230,9160,9160,216499868930,9,9⟩],
 [⟨24,229,4455,9120,294549039847,11,7⟩,⟨230,230,9160,9160,222448178110,9,9⟩],
 [⟨24,229,4521,9120,302442990341,12,7⟩,⟨230,230,9160,9160,228474835437,9,9⟩],
 [⟨24,229,9120,9120,263305734378,7,7⟩,⟨230,230,9160,9160,234579585682,9,9⟩],
 [⟨25,229,9120,9120,270173874472,7,7⟩,⟨230,230,9160,9160,240762171584,9,9⟩],
 [⟨25,229,9120,9120,277127944893,7,7⟩,⟨230,230,9160,9160,247022333893,9,9⟩]]
theorem home67_ok:scanChunk edgeTry21_13 false 75 67 home67=true:=Kq
def home75:List (List Window):=[
 [⟨25,229,9120,9120,284167659518,7,7⟩,⟨230,230,9160,9160,253359811420,9,9⟩],
 [⟨26,229,9120,9120,291292729774,7,7⟩,⟨230,230,9160,9160,259774341076,9,9⟩],
 [⟨26,229,9120,9120,298502864697,7,7⟩,⟨230,230,9160,9160,266265657907,9,9⟩],
 [⟨26,229,9120,9120,305797770994,8,7⟩,⟨230,230,9160,9160,272833495125,9,9⟩],
 [⟨27,229,9120,9120,313177153087,8,7⟩,⟨230,230,9160,9160,279477584143,9,9⟩],
 [⟨27,229,9120,9120,320640713168,8,7⟩,⟨230,230,9160,9160,286197654596,10,10⟩],
 [⟨27,229,9120,9120,328188151235,8,7⟩,⟨230,230,9160,9160,292993434368,10,10⟩],
 [⟨28,229,9120,9120,335819165134,8,7⟩,⟨230,230,9160,9160,299864649610,10,10⟩]]
theorem home75_ok:scanChunk edgeTry21_13 false 83 75 home75=true:=Kq
def home83:List (List Window):=[
 [⟨28,229,9120,9120,343533450594,8,7⟩,⟨230,230,9160,9160,306811024762,10,10⟩],
 [⟨28,229,9120,9120,351330701254,9,7⟩,⟨230,230,9160,9160,313832282569,10,10⟩],
 [⟨29,229,9120,9120,361985767012,9,7⟩,⟨230,230,9160,9160,320928144092,10,10⟩],
 [⟨29,229,9120,9120,370005516856,9,7⟩,⟨230,230,9160,9160,328098328729,10,10⟩],
 [⟨29,229,9120,9120,378107884873,9,7⟩,⟨230,230,9160,9160,335342554219,10,10⟩],
 [⟨30,229,9120,9120,386292554559,10,8⟩,⟨230,230,9160,9160,342660536655,11,11⟩],
 [⟨30,229,9120,9120,394559207416,10,8⟩,⟨230,230,9160,9160,350051990493,11,11⟩],
 [⟨30,229,9120,9120,402907522967,10,8⟩,⟨230,230,9160,9160,357516628561,11,11⟩]]
theorem home83_ok:scanChunk edgeTry21_13 false 91 83 home83=true:=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,411337178775,11,8⟩,⟨230,230,9160,9160,365054162062,11,11⟩],
 [⟨31,229,9120,9120,419847850456,11,8⟩,⟨230,230,9160,9160,372664300580,11,11⟩],
 [⟨31,229,9120,9120,428439211685,12,8⟩,⟨230,230,9160,9160,380346752089,12,12⟩],
 [⟨32,229,9120,9120,437110934217,12,8⟩,⟨230,230,9160,9160,388101222948,12,12⟩],
 [⟨32,229,9120,9120,445862687887,13,8⟩,⟨230,230,9160,9160,395927417912,12,12⟩],
 [⟨32,229,9120,9120,454694140621,14,8⟩,⟨230,230,9160,9160,403825040129,14,14⟩]]
theorem home91_ok:scanChunk edgeTry21_13 false 97 91 home91=true:=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨4,115,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk edgeTry21_13 true 11 3 far3=true:=Kq
def far11:List (List Window):=[
 [⟨4,115,0,0,0,0,0⟩],
 [⟨4,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk edgeTry21_13 true 19 11 far11=true:=Kq
def far19:List (List Window):=[
 [⟨7,115,0,0,0,0,0⟩],
 [⟨7,115,0,0,0,0,0⟩],
 [⟨7,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨9,115,1485,4560,19474684694,4,1⟩],
 [⟨9,115,1551,4560,20564553287,4,1⟩]]
theorem far19_ok:scanChunk edgeTry21_13 true 27 19 far19=true:=Kq
def far27:List (List Window):=[
 [⟨9,115,1617,4560,21684147923,4,1⟩],
 [⟨10,115,1683,4560,22833775956,4,1⟩],
 [⟨10,115,1749,4560,24013701866,4,1⟩],
 [⟨10,115,1815,4560,25224150327,4,1⟩],
 [⟨11,115,1881,4560,26465309089,4,1⟩],
 [⟨11,115,1947,4560,27737331683,4,1⟩],
 [⟨11,115,2013,4560,29040339940,4,1⟩],
 [⟨12,115,2079,4560,30374426338,4,1⟩]]
theorem far27_ok:scanChunk edgeTry21_13 true 35 27 far27=true:=Kq
def far35:List (List Window):=[
 [⟨12,115,2145,4560,31739656177,4,1⟩],
 [⟨12,115,2211,4560,33136069588,4,1⟩],
 [⟨13,115,2277,4560,34563683391,4,1⟩],
 [⟨13,115,2343,4560,36022492799,4,1⟩],
 [⟨13,115,2409,4560,37512472993,4,1⟩],
 [⟨14,115,2475,4560,39033580559,4,1⟩],
 [⟨14,115,2541,4560,40585754809,4,1⟩],
 [⟨14,115,2607,4560,42168918990,4,1⟩]]
theorem far35_ok:scanChunk edgeTry21_13 true 43 35 far35=true:=Kq
def far43:List (List Window):=[
 [⟨15,115,2673,4560,43782981388,4,1⟩],
 [⟨15,115,2739,4560,45427836339,4,1⟩],
 [⟨15,115,2805,4560,47103365150,5,1⟩],
 [⟨16,115,2871,4560,48809436941,5,1⟩],
 [⟨16,115,2937,4560,50545909412,5,1⟩],
 [⟨16,115,3003,4560,52312629539,5,1⟩]]
theorem far43_ok:scanChunk edgeTry21_13 true 49 43 far43=true:=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans edgeTry21_13 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:edgeTry21_13.Checked:=by
 have h:=coverage
 let W:=edgeTry21_13
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry21_13
def edgeTry27_12:Trial:=⟨900,27,12,170,[4,3]⟩
namespace PassedgeTry27_12
theorem projection_ok:checkProjection edgeTry27_12=true:=Kq
def home3:List (List Window):=[
 [⟨5,94,160,3720,832389801,4,1⟩,⟨95,224,3760,8920,2313759032,1,1⟩],
 [⟨4,205,120,8160,1857372666,4,1⟩,⟨206,224,8200,8920,3245076002,1,1⟩],
 [⟨2,212,165,8440,2698478572,4,5⟩,⟨213,224,8480,8920,4190881532,1,1⟩],
 [⟨2,194,231,7720,3187533939,1,5⟩,⟨195,224,7760,8920,5159675936,1,1⟩],
 [⟨3,182,297,7240,3695185095,1,5⟩,⟨183,224,7280,8920,6158374666,1,1⟩],
 [⟨3,173,363,6880,4217982736,1,5⟩,⟨174,224,6920,8920,7193104552,1,1⟩],
 [⟨3,167,429,6640,4775603912,1,5⟩,⟨168,224,6680,8920,8269417296,1,1⟩],
 [⟨4,163,495,6480,5371986818,1,5⟩,⟨164,224,6520,8920,9392359648,1,1⟩]]
theorem home3_ok:scanChunk edgeTry27_12 false 11 3 home3=true:=Kq
def home11:List (List Window):=[
 [⟨4,159,561,6320,5979253218,1,5⟩,⟨160,224,6360,8920,10566504189,1,1⟩],
 [⟨4,157,627,6240,6648901991,1,5⟩,⟨158,224,6280,8920,11795971070,1,1⟩],
 [⟨5,155,693,6160,7342294553,4,5⟩,⟨156,224,6200,8920,13084450166,1,5⟩],
 [⟨5,155,759,6160,8128262600,4,6⟩,⟨156,224,6200,8920,14435226108,1,6⟩],
 [⟨5,155,825,6160,8955657419,4,6⟩,⟨156,224,6200,8920,17101742809,1,5⟩],
 [⟨6,209,891,8320,21045707512,4,6⟩,⟨210,224,8360,8920,18677080960,1,1⟩],
 [⟨6,209,957,8320,22877515411,4,6⟩,⟨210,224,8360,8920,20324017106,1,1⟩],
 [⟨6,209,1023,8320,24788850967,4,6⟩,⟨210,224,8360,8920,22044678036,1,1⟩]]
theorem home11_ok:scanChunk edgeTry27_12 false 19 11 home11=true:=Kq
def home19:List (List Window):=[
 [⟨7,210,1089,8360,26870620796,4,7⟩,⟨211,224,8400,8920,23840926220,1,5⟩],
 [⟨7,211,1155,8400,29053430216,4,7⟩,⟨212,224,8440,8920,25714386253,1,5⟩],
 [⟨7,211,1221,8400,31233557245,4,8⟩,⟨212,224,8440,8920,27666469792,1,6⟩],
 [⟨8,213,8480,8480,28612672811,6,8⟩,⟨214,224,8520,8920,29698398721,5,6⟩],
 [⟨8,213,1353,8480,36111501411,4,9⟩,⟨214,224,8520,8920,31811226394,5,6⟩],
 [⟨8,214,1419,8520,38717097090,4,9⟩,⟨215,224,8560,8920,34005856921,6,7⟩],
 [⟨9,215,8560,8560,35145802865,6,10⟩,⟨216,224,8600,8920,36283062530,6,7⟩],
 [⟨9,215,1551,8560,44112773118,4,10⟩,⟨216,224,8600,8920,38643499096,6,8⟩]]
theorem home19_ok:scanChunk edgeTry27_12 false 27 19 home19=true:=Kq
def home27:List (List Window):=[
 [⟨9,216,1617,8600,47056046248,4,11⟩,⟨217,224,8640,8920,41087719945,6,8⟩],
 [⟨10,217,8640,8640,42510270151,6,11⟩,⟨218,224,8680,8920,43616188084,7,8⟩],
 [⟨10,218,8680,8680,45212834095,6,12⟩,⟨219,224,8720,8920,46229286980,7,9⟩],
 [⟨10,224,1815,8920,61154267734,4,11⟩],
 [⟨11,224,1881,8920,64589856501,5,10⟩],
 [⟨11,224,1947,8920,68129818204,5,10⟩],
 [⟨11,224,2013,8920,71774387804,5,10⟩],
 [⟨12,224,2079,8920,75523744065,5,10⟩]]
theorem home27_ok:scanChunk edgeTry27_12 false 35 27 home27=true:=Kq
def home35:List (List Window):=[
 [⟨12,224,2145,8920,79378015841,5,10⟩],
 [⟨12,224,2211,8920,83337287604,5,10⟩],
 [⟨13,224,2277,8920,87401604308,5,9⟩],
 [⟨13,224,2343,8920,91570975664,5,9⟩],
 [⟨13,224,8920,8920,81293409466,6,9⟩],
 [⟨14,224,8920,8920,85007884990,6,9⟩],
 [⟨14,224,8920,8920,88811340420,6,9⟩],
 [⟨14,224,8920,8920,92703692773,6,9⟩]]
theorem home35_ok:scanChunk edgeTry27_12 false 43 35 home35=true:=Kq
def home43:List (List Window):=[
 [⟨15,224,8920,8920,96684841769,6,9⟩],
 [⟨15,224,8920,8920,100754671523,6,9⟩],
 [⟨15,224,8920,8920,104913052049,6,8⟩],
 [⟨16,224,8920,8920,109159840591,6,8⟩],
 [⟨16,224,8920,8920,113494882796,6,8⟩],
 [⟨16,224,8920,8920,117918013758,6,8⟩],
 [⟨17,224,3069,8920,144344538424,6,8⟩],
 [⟨17,224,3135,8920,149766520872,6,8⟩]]
theorem home43_ok:scanChunk edgeTry27_12 false 51 43 home43=true:=Kq
def home51:List (List Window):=[
 [⟨17,224,3201,8920,159385582785,6,8⟩],
 [⟨18,224,3267,8920,165141882712,6,7⟩],
 [⟨18,224,3333,8920,171003121676,7,7⟩],
 [⟨18,224,3399,8920,176969049485,7,7⟩],
 [⟨19,224,3465,8920,183039408488,7,7⟩],
 [⟨19,224,3531,8920,189213934104,7,7⟩],
 [⟨19,224,3597,8920,195492355297,7,7⟩],
 [⟨20,224,3663,8920,201874395000,7,7⟩]]
theorem home51_ok:scanChunk edgeTry27_12 false 59 51 home51=true:=Kq
def home59:List (List Window):=[
 [⟨20,224,3729,8920,208359770500,8,7⟩],
 [⟨20,224,3795,8920,214948193772,8,7⟩],
 [⟨21,224,3861,8920,221639371796,8,7⟩],
 [⟨21,224,3927,8920,228433006830,8,7⟩],
 [⟨21,224,3993,8920,235328796660,8,7⟩],
 [⟨22,224,4059,8920,242326434826,9,7⟩],
 [⟨22,224,4125,8920,249425610825,9,7⟩],
 [⟨22,224,4191,8920,256626010293,9,7⟩]]
theorem home59_ok:scanChunk edgeTry27_12 false 67 59 home59=true:=Kq
def home67:List (List Window):=[
 [⟨23,224,4257,8920,263927315173,9,7⟩],
 [⟨23,224,4323,8920,271329203862,10,7⟩],
 [⟨23,224,4389,8920,278831351348,10,7⟩],
 [⟨24,224,4455,8920,286433429332,10,7⟩],
 [⟨24,224,4521,8920,294135106340,11,7⟩],
 [⟨24,224,4587,8920,301936047819,12,7⟩],
 [⟨25,224,4653,8920,309835916232,12,7⟩],
 [⟨25,224,4719,8920,317834371139,14,7⟩]]
theorem home67_ok:scanChunk edgeTry27_12 false 75 67 home67=true:=Kq
def home75:List (List Window):=[
 [⟨25,224,4785,8920,325931069270,14,7⟩],
 [⟨26,224,4851,8920,334125664593,14,8⟩],
 [⟨26,224,4917,8920,342417808375,16,8⟩],
 [⟨26,224,8920,8920,297544954733,8,8⟩],
 [⟨27,224,8920,8920,304742702069,8,8⟩],
 [⟨27,224,8920,8920,312022286658,8,8⟩],
 [⟨27,224,8920,8920,319383403974,8,8⟩],
 [⟨28,224,8920,8920,326825747391,8,8⟩]]
theorem home75_ok:scanChunk edgeTry27_12 false 83 75 home75=true:=Kq
def home83:List (List Window):=[
 [⟨28,224,8920,8920,334349008210,9,8⟩],
 [⟨28,224,8920,8920,341952875687,9,8⟩],
 [⟨29,224,8920,8920,352324556840,9,8⟩],
 [⟨29,224,8920,8920,360144726724,9,8⟩],
 [⟨29,224,8920,8920,368045126980,9,8⟩],
 [⟨30,224,8920,8920,376025436761,9,8⟩],
 [⟨30,224,8920,8920,384085333241,10,8⟩],
 [⟨30,224,8920,8920,392224491625,10,8⟩]]
theorem home83_ok:scanChunk edgeTry27_12 false 91 83 home83=true:=Kq
def home91:List (List Window):=[
 [⟨31,224,8920,8920,400442585165,10,8⟩],
 [⟨31,224,8920,8920,408739285164,11,8⟩],
 [⟨31,224,8920,8920,417114260990,11,8⟩],
 [⟨32,224,8920,8920,425567180077,12,8⟩],
 [⟨32,224,8920,8920,434097707936,13,8⟩],
 [⟨32,224,8920,8920,442705508155,13,9⟩],
 [⟨33,224,8920,8920,451390242407,14,9⟩]]
theorem home91_ok:scanChunk edgeTry27_12 false 98 91 home91=true:=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨4,112,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk edgeTry27_12 true 11 3 far3=true:=Kq
def far11:List (List Window):=[
 [⟨4,112,0,0,0,0,0⟩],
 [⟨4,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk edgeTry27_12 true 19 11 far11=true:=Kq
def far19:List (List Window):=[
 [⟨7,112,0,0,0,0,0⟩],
 [⟨7,112,0,0,0,0,0⟩],
 [⟨7,112,0,0,0,0,0⟩],
 [⟨8,112,0,0,0,0,0⟩],
 [⟨8,112,0,0,0,0,0⟩],
 [⟨8,112,1419,4440,17461389084,1,1⟩],
 [⟨9,112,1485,4440,18480094519,4,1⟩],
 [⟨9,112,1551,4440,19527789595,4,1⟩]]
theorem far19_ok:scanChunk edgeTry27_12 true 27 19 far19=true:=Kq
def far27:List (List Window):=[
 [⟨9,112,1617,4440,20604790939,4,1⟩],
 [⟨10,112,1683,4440,21711369968,4,1⟩],
 [⟨10,112,1749,4440,22847756246,4,1⟩],
 [⟨10,112,1815,4440,24014140644,4,1⟩],
 [⟨11,112,1881,4440,25210678288,4,1⟩],
 [⟨11,112,1947,4440,26437491304,4,1⟩],
 [⟨11,112,2013,4440,27694671360,4,1⟩],
 [⟨12,112,2079,4440,28982282017,4,1⟩]]
theorem far27_ok:scanChunk edgeTry27_12 true 35 27 far27=true:=Kq
def far35:List (List Window):=[
 [⟨12,112,2145,4440,30300360895,4,1⟩],
 [⟨12,112,2211,4440,31648921664,4,1⟩],
 [⟨13,112,2277,4440,33027955867,4,1⟩],
 [⟨13,112,2343,4440,34437434594,4,1⟩],
 [⟨13,112,2409,4440,35877310007,4,1⟩],
 [⟨14,112,2475,4440,37347516736,4,1⟩],
 [⟨14,112,2541,4440,38847973149,4,1⟩],
 [⟨14,112,2607,4440,40378582512,4,1⟩]]
theorem far35_ok:scanChunk edgeTry27_12 true 43 35 far35=true:=Kq
def far43:List (List Window):=[
 [⟨15,112,2673,4440,41939234040,4,1⟩],
 [⟨15,112,2739,4440,43529803857,4,1⟩],
 [⟨15,112,2805,4440,45150155868,4,1⟩],
 [⟨16,112,2871,4440,46800142547,5,1⟩],
 [⟨16,112,2937,4440,48479605655,5,1⟩],
 [⟨16,112,3003,4440,50188376896,5,1⟩]]
theorem far43_ok:scanChunk edgeTry27_12 true 49 43 far43=true:=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans edgeTry27_12 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:edgeTry27_12.Checked:=by
 have h:=coverage
 let W:=edgeTry27_12
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry27_12
def boxTry7:Trial:=⟨2360,25,7,73,[14,10,5]⟩
namespace PassboxTry7
theorem projection_ok:checkProjection boxTry7=true:=Kq
def home3:List (List Window):=[
 [⟨15,123,560,4880,1542832318,4,1⟩,⟨124,226,4920,9000,3760919570,1,1⟩],
 [⟨11,226,400,9000,2934890855,4,1⟩],
 [⟨6,132,200,5240,3083731853,4,1⟩,⟨133,226,5280,9000,6768005708,1,1⟩],
 [⟨2,143,231,5680,4332388046,4,1⟩,⟨144,226,5720,9000,8287967717,1,1⟩],
 [⟨3,226,297,9000,6514763372,4,4⟩],
 [⟨3,226,363,9000,7580370725,4,4⟩],
 [⟨3,226,429,9000,8677464595,4,4⟩],
 [⟨4,226,495,9000,9810137640,1,5⟩]]
theorem home3_ok:scanChunk boxTry7 false 11 3 home3=true:=Kq
def home11:List (List Window):=[
 [⟨4,221,561,8800,10845023003,1,5⟩,⟨222,226,8840,9000,16255799871,1,1⟩],
 [⟨4,217,627,8640,11916189320,1,5⟩,⟨218,226,8680,9000,17950385757,1,1⟩],
 [⟨5,214,693,8520,13034986124,1,5⟩,⟨215,226,8560,9000,19686701522,1,1⟩],
 [⟨5,226,759,9000,25310676694,1,1⟩],
 [⟨5,226,825,9000,29836716392,1,1⟩],
 [⟨6,226,891,9000,32217890385,1,1⟩],
 [⟨6,226,957,9000,34662278546,1,1⟩],
 [⟨6,226,1023,9000,37172790830,1,1⟩]]
theorem home11_ok:scanChunk boxTry7 false 19 11 home11=true:=Kq
def home19:List (List Window):=[
 [⟨7,226,1089,9000,39752148795,1,1⟩],
 [⟨7,226,1155,9000,42402891317,1,1⟩],
 [⟨7,226,1221,9000,45127380962,1,1⟩],
 [⟨8,226,1287,9000,47927810930,1,1⟩],
 [⟨8,226,1353,9000,50806212413,1,1⟩],
 [⟨8,226,1419,9000,53764462256,4,1⟩],
 [⟨9,226,1485,9000,56804290793,4,1⟩],
 [⟨9,226,1551,9000,59927289743,4,1⟩]]
theorem home19_ok:scanChunk boxTry7 false 27 19 home19=true:=Kq
def home27:List (List Window):=[
 [⟨9,226,1617,9000,63134920080,4,1⟩],
 [⟨10,226,1683,9000,66428519789,4,1⟩],
 [⟨10,226,1749,9000,69809311437,4,1⟩],
 [⟨10,226,1815,9000,78460464483,4,1⟩],
 [⟨11,226,1881,9000,82213873597,4,1⟩],
 [⟨11,226,1947,9000,86059915882,4,1⟩],
 [⟨11,226,2013,9000,89999517907,4,1⟩],
 [⟨12,226,2079,9000,94033520526,4,1⟩]]
theorem home27_ok:scanChunk boxTry7 false 35 27 home27=true:=Kq
def home35:List (List Window):=[
 [⟨12,226,2145,9000,98162684567,4,1⟩],
 [⟨12,226,2211,9000,102387696207,4,1⟩],
 [⟨13,226,2277,9000,106709172057,4,1⟩],
 [⟨13,226,2343,9000,111127663938,4,1⟩],
 [⟨13,226,2409,9000,115643663364,4,1⟩],
 [⟨14,226,2475,9000,120257605745,4,1⟩],
 [⟨14,226,2541,9000,124969874310,4,1⟩],
 [⟨14,226,2607,9000,129780803764,4,1⟩]]
theorem home35_ok:scanChunk boxTry7 false 43 35 home35=true:=Kq
def home43:List (List Window):=[
 [⟨15,226,2673,9000,134690683698,4,1⟩],
 [⟨15,226,2739,9000,139699761759,4,1⟩],
 [⟨15,226,2805,9000,144808246591,4,1⟩],
 [⟨16,226,2871,9000,150016310569,4,1⟩],
 [⟨16,226,2937,9000,155324092329,4,1⟩],
 [⟨16,226,3003,9000,160731699115,4,1⟩],
 [⟨17,226,3069,9000,166239208949,4,1⟩],
 [⟨17,226,3135,9000,171846672641,4,1⟩]]
theorem home43_ok:scanChunk boxTry7 false 51 43 home43=true:=Kq
def home51:List (List Window):=[
 [⟨17,226,3201,9000,182972987521,4,1⟩],
 [⟨18,226,3267,9000,188921166044,4,1⟩],
 [⟨18,226,3333,9000,194971204949,4,1⟩],
 [⟨18,226,3399,9000,201123077680,4,1⟩],
 [⟨19,226,3465,9000,207376737317,5,1⟩],
 [⟨19,226,3531,9000,213732117883,5,1⟩],
 [⟨19,226,3597,9000,220189135558,5,1⟩],
 [⟨20,226,3663,9000,226747689795,5,1⟩]]
theorem home51_ok:scanChunk boxTry7 false 59 51 home51=true:=Kq
def home59:List (List Window):=[
 [⟨20,226,3729,9000,233407664364,5,1⟩],
 [⟨20,226,3795,9000,240168928303,5,1⟩],
 [⟨21,226,3861,9000,247031336816,5,1⟩],
 [⟨21,226,3927,9000,253994732089,5,1⟩],
 [⟨21,226,3993,9000,261058944052,5,1⟩],
 [⟨22,226,4059,9000,268223791086,5,1⟩],
 [⟨22,226,4125,9000,275489080678,5,1⟩],
 [⟨22,226,4191,9000,282854610020,5,1⟩]]
theorem home59_ok:scanChunk boxTry7 false 67 59 home59=true:=Kq
def home67:List (List Window):=[
 [⟨23,226,4257,9000,290320166573,5,1⟩],
 [⟨23,226,4323,9000,297885528586,5,1⟩],
 [⟨23,226,4389,9000,305550465578,5,1⟩],
 [⟨24,226,4455,9000,313314738784,5,1⟩],
 [⟨24,226,4521,9000,321178101567,5,1⟩],
 [⟨24,226,4587,9000,329140299805,5,1⟩],
 [⟨25,226,4653,9000,337201072244,6,1⟩],
 [⟨25,226,4719,9000,345360150834,6,1⟩]]
theorem home67_ok:scanChunk boxTry7 false 75 67 home67=true:=Kq
def home75:List (List Window):=[
 [⟨25,226,4785,9000,353617261029,6,1⟩],
 [⟨26,226,4851,9000,361972122079,6,1⟩],
 [⟨26,226,4917,9000,370424447288,6,1⟩],
 [⟨26,226,4983,9000,378973944267,6,1⟩],
 [⟨27,226,5049,9000,387620315158,6,1⟩],
 [⟨27,226,5115,9000,396363256845,6,1⟩],
 [⟨27,226,5181,9000,405202461159,6,1⟩],
 [⟨28,226,5247,9000,414137615053,6,1⟩]]
theorem home75_ok:scanChunk boxTry7 false 83 75 home75=true:=Kq
def home83:List (List Window):=[
 [⟨28,226,5313,9000,423168400778,6,1⟩],
 [⟨28,226,5379,9000,432294496040,6,1⟩],
 [⟨29,226,5445,9000,445209902130,6,1⟩],
 [⟨29,226,5511,9000,454594122244,6,1⟩],
 [⟨29,226,5577,9000,464073313041,7,1⟩],
 [⟨30,226,5643,9000,473647133927,7,1⟩],
 [⟨30,226,5709,9000,483315240341,7,1⟩],
 [⟨30,226,5775,9000,493077283858,7,1⟩]]
theorem home83_ok:scanChunk boxTry7 false 91 83 home83=true:=Kq
def home91:List (List Window):=[
 [⟨31,226,5841,9000,502932912285,7,1⟩],
 [⟨31,226,5907,9000,512881769757,7,1⟩],
 [⟨31,226,5973,9000,522923496817,7,1⟩],
 [⟨32,226,6039,9000,533057730499,7,1⟩],
 [⟨32,226,6105,9000,543284104400,8,1⟩],
 [⟨32,226,6171,9000,553602248748,8,1⟩],
 [⟨33,226,6237,9000,564011790466,8,1⟩],
 [⟨33,226,6303,9000,574512353231,8,1⟩]]
theorem home91_ok:scanChunk boxTry7 false 99 91 home91=true:=Kq
def home99:List (List Window):=[
 [⟨33,226,6369,9000,513150776739,12,7⟩],
 [⟨34,226,6435,9000,522641712832,14,7⟩],
 [⟨34,226,6501,9000,532212829466,14,7⟩],
 [⟨34,226,6567,9000,541863773466,14,8⟩]]
theorem home99_ok:scanChunk boxTry7 false 103 99 home99=true:=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++(home99++[])))))))))))))
def far3:List (List Window):=[
 [⟨1,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨4,113,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk boxTry7 true 11 3 far3=true:=Kq
def far11:List (List Window):=[
 [⟨4,113,0,0,0,0,0⟩],
 [⟨4,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk boxTry7 true 19 11 far11=true:=Kq
def far19:List (List Window):=[
 [⟨7,113,0,0,0,0,0⟩],
 [⟨7,113,0,0,0,0,0⟩],
 [⟨7,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨9,113,0,0,0,0,0⟩],
 [⟨9,113,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk boxTry7 true 27 19 far19=true:=Kq
def far27:List (List Window):=[
 [⟨9,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨12,113,0,0,0,0,0⟩]]
theorem far27_ok:scanChunk boxTry7 true 35 27 far27=true:=Kq
def far35:List (List Window):=[
 [⟨12,113,0,0,0,0,0⟩],
 [⟨12,113,0,0,0,0,0⟩],
 [⟨13,113,0,0,0,0,0⟩],
 [⟨13,113,0,0,0,0,0⟩],
 [⟨13,113,2409,4480,47021393358,1,1⟩],
 [⟨14,113,2475,4480,48674558855,1,1⟩],
 [⟨14,113,2541,4480,50354299670,1,1⟩],
 [⟨14,113,2607,4480,52060686520,1,1⟩]]
theorem far35_ok:scanChunk boxTry7 true 43 35 far35=true:=Kq
def far43:List (List Window):=[
 [⟨15,113,2673,4480,53793771653,1,1⟩],
 [⟨15,113,2739,4480,55553589639,1,1⟩],
 [⟨15,113,2805,4480,57340158128,1,1⟩],
 [⟨16,113,2871,4480,59153478570,1,1⟩],
 [⟨16,113,2937,4480,60993536909,1,1⟩],
 [⟨16,113,3003,4480,62860304240,1,1⟩],
 [⟨17,113,3069,4480,64753737430,1,1⟩],
 [⟨17,113,3135,4480,66673779719,1,1⟩]]
theorem far43_ok:scanChunk boxTry7 true 51 43 far43=true:=Kq
def far51:List (List Window):=[
 [⟨17,113,3201,4480,68620361278,1,1⟩]]
theorem far51_ok:scanChunk boxTry7 true 52 51 far51=true:=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++(far51++[])))))))
theorem coverage:scans boxTry7 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin home91_ok (scanJoin (M:=[]) home99_ok Kq)))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin far43_ok (scanJoin (M:=[]) far51_ok Kq)))))))⟩
theorem valid:boxTry7.Checked:=by
 have h:=coverage
 let W:=boxTry7
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassboxTry7
def boxTry12:Trial:=⟨1600,8,12,105,[7,3]⟩
namespace PassboxTry12
theorem projection_ok:checkProjection boxTry12=true:=Kq
def home3:List (List Window):=[
 [⟨8,57,280,2240,861314103,4,1⟩,⟨58,229,2280,9120,3117909626,1,1⟩,⟨230,243,9160,9680,3212260203,1,1⟩],
 [⟨4,97,120,3840,1690368455,4,1⟩,⟨98,229,3880,9120,4365295248,1,1⟩,⟨230,243,9160,9680,4497892278,1,1⟩],
 [⟨2,150,165,5960,2989938453,4,1⟩,⟨151,229,6000,9120,5622125220,1,1⟩,⟨230,243,9160,9680,5794080693,1,1⟩],
 [⟨2,243,231,9680,4714142499,4,4⟩],
 [⟨3,243,297,9680,5632119850,4,4⟩],
 [⟨3,240,363,9560,6541374853,4,5⟩,⟨241,243,9600,9680,9821914669,1,1⟩],
 [⟨3,231,429,9200,7369131284,4,5⟩,⟨232,243,9240,9680,11230273468,1,1⟩],
 [⟨4,224,495,8920,8228634668,4,5⟩,⟨225,229,8960,9120,12277073147,1,1⟩,⟨230,243,9160,9680,12679908226,1,1⟩]]
theorem home3_ok:scanChunk boxTry12 false 11 3 home3=true:=Kq
def home11:List (List Window):=[
 [⟨4,218,561,8680,9112617042,4,5⟩,⟨219,229,8720,9120,13716637898,1,1⟩,⟨230,243,9160,9680,14175327414,1,1⟩],
 [⟨4,214,627,8520,10057799714,4,5⟩,⟨215,229,8560,9120,15202157930,1,1⟩,⟨230,243,9160,9680,15720722484,1,1⟩],
 [⟨5,211,693,8400,11053716381,4,5⟩,⟨212,229,8440,9120,16737242546,1,1⟩,⟨230,243,9160,9680,17319977936,1,1⟩],
 [⟨5,209,759,8320,12112212908,4,5⟩,⟨210,229,8360,9120,18325233685,1,1⟩,⟨230,243,9160,9680,18976679984,1,1⟩],
 [⟨5,229,825,9120,25513618509,4,1⟩,⟨230,243,9160,9680,20694126062,1,1⟩],
 [⟨6,229,891,9120,27660569145,4,1⟩,⟨230,243,9160,9680,22475335927,1,1⟩],
 [⟨6,229,957,9120,29881102113,4,1⟩,⟨230,243,9160,9680,24323064352,1,1⟩],
 [⟨6,229,1023,9120,32178161800,4,1⟩,⟨230,243,9160,9680,26239815159,1,1⟩]]
theorem home11_ok:scanChunk boxTry12 false 19 11 home11=true:=Kq
def home19:List (List Window):=[
 [⟨7,229,1089,9120,34554440182,4,1⟩,⟨230,243,9160,9680,28227856194,1,1⟩],
 [⟨7,229,1155,9120,37012390710,4,1⟩,⟨230,243,9160,9680,30289234845,1,1⟩],
 [⟨7,229,1221,9120,39554242708,4,1⟩,⟨230,243,9160,9680,32425793738,1,1⟩],
 [⟨8,229,1287,9120,42182015972,4,1⟩,⟨230,243,9160,9680,34639186295,1,1⟩],
 [⟨8,229,1353,9120,44897535313,4,1⟩,⟨230,243,9160,9680,36930891888,1,1⟩],
 [⟨8,229,1419,9120,47702444828,4,1⟩,⟨230,243,9160,9680,39302230410,1,1⟩],
 [⟨9,229,1485,9120,50598221702,4,1⟩,⟨230,243,9160,9680,41754376111,1,1⟩],
 [⟨9,229,1551,9120,53586189442,4,1⟩,⟨230,243,9160,9680,44288370605,1,1⟩]]
theorem home19_ok:scanChunk boxTry12 false 27 19 home19=true:=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,56667530425,4,1⟩,⟨230,243,9160,9680,46905135012,1,1⟩],
 [⟨10,229,1683,9120,59843297716,4,1⟩,⟨230,243,9160,9680,49605481192,1,1⟩],
 [⟨10,229,1749,9120,63114426118,4,1⟩,⟨230,243,9160,9680,52390122093,1,1⟩],
 [⟨10,229,1815,9120,70885196053,4,1⟩,⟨230,243,9160,9680,55259681228,1,1⟩],
 [⟨11,229,1881,9120,74525284689,4,1⟩,⟨230,243,9160,9680,58214701319,1,1⟩],
 [⟨11,229,1947,9120,78265977059,4,1⟩,⟨230,243,9160,9680,61255652154,1,1⟩],
 [⟨11,229,2013,9120,82107919116,4,1⟩,⟨230,243,9160,9680,64382937700,1,1⟩],
 [⟨12,229,2079,9120,86051676556,4,1⟩,⟨230,243,9160,9680,67596902548,1,1⟩]]
theorem home27_ok:scanChunk boxTry12 false 35 27 home27=true:=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,90097741731,5,1⟩,⟨230,243,9160,9680,70897837707,1,1⟩],
 [⟨12,229,2211,9120,94246539995,5,1⟩,⟨230,243,9160,9680,74285985836,1,5⟩],
 [⟨13,229,2277,9120,98498435502,5,1⟩,⟨230,243,9160,9680,77761545948,1,5⟩],
 [⟨13,229,2343,9120,102853736512,5,1⟩,⟨230,243,9160,9680,81324677628,1,5⟩],
 [⟨13,229,2409,9120,107312700220,5,1⟩,⟨230,243,9160,9680,84975504831,1,5⟩],
 [⟨14,229,9120,9120,94889747011,1,1⟩,⟨230,243,9160,9680,88714119282,1,5⟩],
 [⟨14,229,9120,9120,98848064345,1,1⟩,⟨230,243,9160,9680,92540583527,1,5⟩],
 [⟨14,229,9120,9120,102894735788,1,1⟩,⟨230,243,9160,9680,96454933675,1,5⟩]]
theorem home35_ok:scanChunk boxTry12 false 43 35 home35=true:=Kq
def home43:List (List Window):=[
 [⟨15,229,9120,9120,107029840363,1,1⟩,⟨230,243,9160,9680,100457181851,1,6⟩],
 [⟨15,229,9120,9120,111253429362,1,1⟩,⟨230,243,9160,9680,104547318395,5,6⟩],
 [⟨15,229,9120,9120,115565528664,1,1⟩,⟨230,243,9160,9680,108725313841,5,6⟩],
 [⟨16,229,9120,9120,119966140832,1,1⟩,⟨230,243,9160,9680,112991120687,5,6⟩],
 [⟨16,229,9120,9120,124455247026,1,1⟩,⟨230,243,9160,9680,117344674989,5,6⟩],
 [⟨16,229,9120,9120,129032808730,1,1⟩,⟨230,243,9160,9680,121785897788,5,6⟩],
 [⟨17,229,9120,9120,133698769329,1,1⟩,⟨230,243,9160,9680,126314696392,5,6⟩],
 [⟨17,229,9120,9120,138453055534,1,1⟩,⟨230,243,9160,9680,130930965535,5,6⟩]]
theorem home43_ok:scanChunk boxTry12 false 51 43 home43=true:=Kq
def home51:List (List Window):=[
 [⟨17,229,9120,9120,147384694032,1,1⟩,⟨230,243,9160,9680,135634588416,5,6⟩],
 [⟨18,229,9120,9120,152430669918,1,1⟩,⟨230,243,9160,9680,140425437628,5,6⟩],
 [⟨18,229,9120,9120,157566456144,1,1⟩,⟨230,243,9160,9680,145303376008,6,6⟩],
 [⟨18,229,9120,9120,162791930922,1,1⟩,⟨230,243,9160,9680,150268257391,6,6⟩],
 [⟨19,229,9120,9120,168106960397,1,1⟩,⟨230,243,9160,9680,155319927298,6,6⟩],
 [⟨19,229,9120,9120,173511399502,1,1⟩,⟨230,243,9160,9680,160458223556,6,6⟩],
 [⟨19,229,9120,9120,179005092740,1,1⟩,⟨230,243,9160,9680,165682976853,6,6⟩],
 [⟨20,229,9120,9120,184587874894,1,1⟩,⟨230,243,9160,9680,170994011246,6,6⟩]]
theorem home51_ok:scanChunk boxTry12 false 59 51 home51=true:=Kq
def home59:List (List Window):=[
 [⟨20,229,9120,9120,190259571681,1,1⟩,⟨230,243,9160,9680,176391144620,6,6⟩],
 [⟨20,229,9120,9120,196020000342,1,1⟩,⟨230,243,9160,9680,181874189099,6,6⟩],
 [⟨21,229,9120,9120,201868970185,1,1⟩,⟨230,243,9160,9680,187442951424,6,6⟩],
 [⟨21,229,9120,9120,207806283080,1,1⟩,⟨230,243,9160,9680,193097233293,6,6⟩],
 [⟨21,229,9120,9120,213831733913,1,1⟩,⟨230,243,9160,9680,198836831668,6,7⟩],
 [⟨22,229,4059,9120,259316503779,7,1⟩,⟨230,243,9160,9680,204661539061,6,7⟩],
 [⟨22,229,9120,9120,226146196465,1,1⟩,⟨230,243,9160,9680,210571143781,6,7⟩],
 [⟨22,229,9120,9120,232434766588,1,1⟩,⟨230,243,9160,9680,216565430177,6,7⟩]]
theorem home59_ok:scanChunk boxTry12 false 67 59 home59=true:=Kq
def home67:List (List Window):=[
 [⟨23,229,9120,9120,238810592125,5,1⟩,⟨230,243,9160,9680,222644178838,6,7⟩],
 [⟨23,229,9120,9120,245273438595,5,1⟩,⟨230,243,9160,9680,228807166794,6,7⟩],
 [⟨23,229,9120,9120,251823066554,5,1⟩,⟨230,243,9160,9680,235054167688,6,7⟩],
 [⟨24,229,9120,9120,258459231834,5,1⟩,⟨230,243,9160,9680,241384951936,6,7⟩],
 [⟨24,229,9120,9120,265181685774,6,1⟩,⟨230,243,9160,9680,247799286872,7,7⟩],
 [⟨24,229,9120,9120,271990175422,6,1⟩,⟨230,243,9160,9680,254296936884,7,7⟩],
 [⟨25,229,9120,9120,278884443730,6,1⟩,⟨230,243,9160,9680,260877663534,7,7⟩],
 [⟨25,229,9120,9120,285864229722,6,1⟩,⟨230,243,9160,9680,267541225670,7,7⟩]]
theorem home67_ok:scanChunk boxTry12 false 75 67 home67=true:=Kq
def home75:List (List Window):=[
 [⟨25,229,9120,9120,292929268661,6,1⟩,⟨230,243,9160,9680,274287379526,7,7⟩],
 [⟨26,229,9120,9120,300079292196,6,1⟩,⟨230,243,9160,9680,281115878818,7,8⟩],
 [⟨26,229,9120,9120,307314028494,6,1⟩,⟨230,243,9160,9680,288026474824,7,8⟩],
 [⟨26,229,9120,9120,314633202368,6,1⟩,⟨230,243,9160,9680,295018916468,7,8⟩],
 [⟨27,229,9120,9120,322036535391,6,1⟩,⟨230,243,9160,9680,302092950388,7,8⟩],
 [⟨27,229,9120,9120,329523746004,6,1⟩,⟨230,243,9160,9680,309248321001,7,8⟩],
 [⟨27,229,9120,9120,337094549612,7,1⟩,⟨230,243,9160,9680,316484770563,8,8⟩],
 [⟨28,229,9120,9120,344748658671,7,1⟩,⟨230,243,9160,9680,323802039225,8,8⟩]]
theorem home75_ok:scanChunk boxTry12 false 83 75 home75=true:=Kq
def home83:List (List Window):=[
 [⟨28,229,9120,9120,352485782779,7,6⟩,⟨230,243,9160,9680,331199865080,8,8⟩],
 [⟨28,229,9120,9120,360305628744,7,6⟩,⟨230,243,9160,9680,338677984214,8,9⟩],
 [⟨29,229,9120,9120,371160511501,7,6⟩,⟨230,243,9160,9680,346236130743,8,9⟩],
 [⟨29,229,9120,9120,379202966574,7,6⟩,⟨230,243,9160,9680,353874036852,8,9⟩],
 [⟨29,229,9120,9120,387327825012,8,6⟩,⟨230,243,9160,9680,361591432834,8,9⟩],
 [⟨30,229,9120,9120,395534781390,8,6⟩,⟨230,243,9160,9680,369388047117,9,9⟩],
 [⟨30,229,9120,9120,403823527755,8,6⟩,⟨230,243,9160,9680,377263606296,9,10⟩],
 [⟨30,229,9120,9120,412193753676,8,6⟩,⟨230,243,9160,9680,385217835160,9,10⟩]]
theorem home83_ok:scanChunk boxTry12 false 91 83 home83=true:=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,420645146289,9,6⟩,⟨230,243,9160,9680,393250456716,9,10⟩],
 [⟨31,229,9120,9120,429177390337,9,6⟩,⟨230,243,9160,9680,401361192209,10,10⟩],
 [⟨31,229,9120,9120,437790168204,9,6⟩,⟨230,243,9160,9680,409549761145,10,11⟩],
 [⟨32,229,9120,9120,446483159956,10,7⟩,⟨230,243,9160,9680,417815881308,10,11⟩],
 [⟨32,229,9120,9120,455256043362,10,7⟩,⟨230,243,9160,9680,426159268777,11,12⟩],
 [⟨32,229,9120,9120,464108493933,11,7⟩,⟨230,243,9160,9680,434579637941,11,12⟩],
 [⟨33,229,9120,9120,473040184941,11,7⟩,⟨230,243,9160,9680,443076701510,12,14⟩]]
theorem home91_ok:scanChunk boxTry12 false 98 91 home91=true:=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨4,121,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk boxTry12 true 11 3 far3=true:=Kq
def far11:List (List Window):=[
 [⟨4,121,0,0,0,0,0⟩],
 [⟨4,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk boxTry12 true 19 11 far11=true:=Kq
def far19:List (List Window):=[
 [⟨7,121,0,0,0,0,0⟩],
 [⟨7,121,0,0,0,0,0⟩],
 [⟨7,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨9,121,0,0,0,0,0⟩],
 [⟨9,121,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk boxTry12 true 27 19 far19=true:=Kq
def far27:List (List Window):=[
 [⟨9,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨11,121,1881,4800,31656112508,4,1⟩],
 [⟨11,121,1947,4800,33075392921,4,1⟩],
 [⟨11,121,2013,4800,34525186545,4,1⟩],
 [⟨12,121,2079,4800,36005705798,4,1⟩]]
theorem far27_ok:scanChunk boxTry12 true 35 27 far27=true:=Kq
def far35:List (List Window):=[
 [⟨12,121,2145,4800,37517133265,4,1⟩],
 [⟨12,121,2211,4800,39059623405,4,1⟩],
 [⟨13,121,2277,4800,40633304180,4,1⟩],
 [⟨13,121,2343,4800,42238278587,4,1⟩],
 [⟨13,121,2409,4800,43874626118,4,1⟩],
 [⟨14,121,2475,4800,45542404134,4,1⟩],
 [⟨14,121,2541,4800,47241649153,4,1⟩],
 [⟨14,121,2607,4800,48972378066,4,1⟩]]
theorem far35_ok:scanChunk boxTry12 true 43 35 far35=true:=Kq
def far43:List (List Window):=[
 [⟨15,121,2673,4800,50734589279,4,1⟩],
 [⟨15,121,2739,4800,52528263773,4,1⟩],
 [⟨15,121,2805,4800,54353366106,4,1⟩],
 [⟨16,121,2871,4800,56209845342,4,1⟩],
 [⟨16,121,2937,4800,58097635917,4,1⟩],
 [⟨16,121,3003,4800,60016658451,4,1⟩]]
theorem far43_ok:scanChunk boxTry12 true 49 43 far43=true:=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans boxTry12 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:boxTry12.Checked:=by
 have h:=coverage
 let W:=boxTry12
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassboxTry12
theorem edge_small_11{b u:ℕ}(h:possible edgeTry11 b u):graphI b u (edgeTry11.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits edgeTry11 (fun e v=>decide (graphI e v (edgeTry11.price v) true))=true) h)

theorem edge_small_1212{b u:ℕ}(h:possible edgeTry1212 b u):graphI b u (edgeTry1212.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits edgeTry1212 (fun e v=>decide (graphI e v (edgeTry1212.price v) true))=true) h)

theorem edge_small_21_13{b u:ℕ}(h:possible edgeTry21_13 b u):graphI b u (edgeTry21_13.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits edgeTry21_13 (fun e v=>decide (graphI e v (edgeTry21_13.price v) true))=true) h)

theorem edge_small_27_12{b u:ℕ}(h:possible edgeTry27_12 b u):graphI b u (edgeTry27_12.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits edgeTry27_12 (fun e v=>decide (graphI e v (edgeTry27_12.price v) true))=true) h)

theorem box_small_12{b u:ℕ}(h:possible boxTry12 b u):graphI b u (boxTry12.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits boxTry12 (fun e v=>decide (graphI e v (boxTry12.price v) true))=true) h)

theorem box_small_7{b u:ℕ}(h:possible boxTry7 b u):
  graphI b u (boxTry7.price u) true ∨
  (u≤4∧b≤14) ∨
  (u=5∧2≤b∧b≤5∧graphI b 5 35331871118608000 true):=
 of_decide_eq_true (limits_sound (by decide+kernel:
  limits boxTry7 (fun e v=>decide (graphI e v (boxTry7.price v) true ∨
   (v≤4∧e≤14) ∨
   (v=5∧2≤e∧e≤5∧graphI e 5 35331871118608000 true)))=true) h)

end Aster71.Tests
end
noncomputable section
namespace Aster71.Swell
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
def edgeCore(b u:ℕ):=u=12∧(b=27∨b=28)
end Aster71.Swell
end
noncomputable section
namespace Aster71.Layers
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{s:ℚ}{l:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
def FastvRate(_:ℕ):=169
def FastsRate(_ _:ℕ):=394

def FastcostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=FastvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2

def FastcostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=FastvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure FastGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (FastsRate b u) (FastvRate u)
 scale:l≤34000
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*FastvRate u
 low:3≤u
 high:b≤251

namespace FastGauge
variable(h:FastGauge B b u l s)
include h

theorem volume_eq:strength B l b u=FastcostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume FastcostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

theorem mixed_eq(a w:ℕ):charge B l b u a w=FastcostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed FastcostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

end FastGauge

theorem Fastgauge{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(FastvRate u:ℚ)≤ s)(hs:7880≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,FastGauge B b u l s:=by
 have h₁:33*(l*FastvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*FastvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:7880*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 7880*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<FastvRate u:=by unfold FastvRate;omega
 have hp:0<l*FastvRate u:=by positivity
 have hm:120*l*FastvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*FastvRate u)=120*l*FastvRate u:=by ring
 have hd:6*(20*l*FastvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*FastsRate b u≤6*j:=by
  unfold FastsRate
  omega
 have h₀:=standard (show 0<20*l*FastvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold FastsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)

include hs hb he


theorem FastcostH_blend(u:ℕ):
  FastcostH b u s=p₀*FastcostH l u s₁+q₀*FastcostH v u s₂:=by
 unfold FastcostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(FastvRate u:ℚ)^3*hs.symm

theorem FastcostM_blend(u a w:ℕ):
  FastcostM b u s a w=p₀*FastcostM l u s₁ a w+q₀*FastcostM v u s₂ a w:=by
 unfold FastcostM
 rw[hb,he]
 linear_combination 20*(FastvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Fastself_blend(u:ℕ):
  FastcostM b u s b u=p₀*FastcostM l u s₁ l u+q₀*FastcostM v u s₂ v u:=by
 unfold FastcostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(FastvRate u:ℚ)^2*hs.symm

theorem Fastcenter_blend(u a w r t z:ℕ)(ε:ℚ):
  FastcostM b u s (a+3) (w+3)+ε+z*FastcostM b u s r t =
   p₀*(FastcostM l u s₁ (a+3) (w+3)+ε+z*FastcostM l u s₁ r t)+
   q₀*(FastcostM v u s₂ (a+3) (w+3)+ε+z*FastcostM v u s₂ r t):=by
 rw[FastcostM_blend hs hb he,FastcostM_blend hs hb he]
 linear_combination ε*hs.symm

end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
structure FastGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(FastvRate u:ℚ)≤ s
 second:7880≤ s
 pos:0<FastcostH b u s
 cap:FastcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*FastvRate u
 margin:117624*FastcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (FastcostH b u s) (FastcostM b u s b u) (FastcostM b u s r t)
  (FastcostM b u s (a+3) (w+3)+ε+z*FastcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace FastGate

theorem blend(h₁:FastGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:FastGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  FastGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=FastcostH_blend hs hb he u
 have hk:=Fastself_blend hs hb he u
 have hm:=FastcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (FastcostM_blend hs hb he ..) (Fastcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring

variable(h:FastGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,FastGauge B b u l s:=by
 exact Fastgauge hu hb h.first h.second hl hl' he

theorem fit(hg:FastGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  Margin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin

end FastGate

end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
def FastLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧FastGauge B b u l s∧FastGate a w b u r t z n m L₀ s f κ ε τ σ
theorem FastLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:FastGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:FastGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  FastLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=FastGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem FastGate.deny{L₀:ℕ}(h:FastGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:FastGauge B b u l s)
  (ht:Tested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁

theorem FastLicensed.deny(h:FastLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},FastGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117624/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:Tested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
def fastSlopes:ℕ→ List SlopeBand
 | 2=>[⟨230,0,122500480447,122500480447⟩,
   ⟨379,21,118455493714,688554295008⟩,
   ⟨559,12,113568932560,439339676157⟩,
   ⟨781,8,107542173804,324722669536⟩,
   ⟨1016,6,101162496742,264047868541⟩,
   ⟨1331,4,92611014722,201201262588⟩,
   ⟨1638,3,84276713199,165719399099⟩,
   ⟨1843,2,78711462995,133006586928⟩]
 | 3=>[⟨78,0,135092390266,135092390266⟩,
   ⟨105,64,134359406093,1871803371942⟩,
   ⟨124,47,133843602416,1409779014836⟩,
   ⟨140,40,133409241424,1219311720080⟩,
   ⟨155,35,133002027995,1083166696819⟩,
   ⟨169,32,132621962127,1001343945052⟩,
   ⟨184,29,132214748698,919494045723⟩,
   ⟨199,27,131807535268,864791708361⟩,
   ⟨215,25,131373174277,810062223437⟩,
   ⟨234,23,130857370599,755251295826⟩,
   ⟨257,21,130232976674,700331777968⟩,
   ⟨286,19,129445697377,645249374739⟩,
   ⟨323,17,128441237584,589949791013⟩,
   ⟨372,15,127111007048,534324436544⟩,
   ⟨438,13,125319267958,478237573521⟩,
   ⟨527,11,122903134943,421526316574⟩,
   ⟨652,9,119509689697,363837747395⟩,
   ⟨832,7,114623128543,304656062308⟩,
   ⟨1102,5,107293286813,243031096645⟩,
   ⟨1374,4,99909149958,208499397824⟩,
   ⟨1684,3,91493405748,172936091648⟩,
   ⟨1843,2,87176943395,141472067328⟩]
 | 4=>[⟨157,0,133318273788,133318273788⟩,
   ⟨244,32,130914869467,1014925653997⟩,
   ⟨341,20,128235211777,680741952109⟩,
   ⟨466,14,124782044650,511536762882⟩,
   ⟨639,10,120002861346,396256231512⟩,
   ⟨884,7,113234653777,306612012893⟩,
   ⟨1193,5,104698424639,242825109722⟩,
   ⟨1670,3,91521138882,174397149932⟩,
   ⟨1858,2,86327575523,141578249557⟩]
 | 5=>[⟨68,0,140232444782,140232444782⟩,
   ⟨90,75,139624687368,2211524963610⟩,
   ⟨105,56,139210307313,1686229180241⟩,
   ⟨116,48,138906428606,1464922605401⟩,
   ⟨125,44,138657800572,1354172629301⟩,
   ⟨132,41,138464423213,1271103240892⟩,
   ⟨140,38,138243420517,1188006227147⟩,
   ⟨147,36,138050043158,1132562175755⟩,
   ⟨155,34,137829040462,1077090499025⟩,
   ⟨161,33,137663288440,1049299409987⟩,
   ⟨169,31,137442285744,993827733258⟩,
   ⟨176,30,137248908385,966009018882⟩,
   ⟨183,29,137055531025,938190304506⟩,
   ⟨190,28,136862153666,910371590130⟩,
   ⟨198,27,136641150970,882525250418⟩,
   ⟨211,25,136282021589,826915447003⟩,
   ⟨223,24,135950517545,798958605943⟩,
   ⟨242,22,135425636141,743183050506⟩,
   ⟨261,21,134900754738,715032832086⟩,
   ⟨288,19,134154870639,659036273954⟩,
   ⟨326,17,133105107832,602735837114⟩,
   ⟨378,15,131668590307,546048645556⟩,
   ⟨449,13,129707191379,488836572595⟩,
   ⟨546,11,127027533688,430906240871⟩,
   ⟨682,9,123270487854,371898521004⟩,
   ⟨878,7,117855921799,311233280915⟩,
   ⟨1172,5,109734072716,247860757799⟩,
   ⟨1662,3,96197657578,179073668628⟩,
   ⟨1858,2,90783091523,146033765557⟩]
 | 6=>[⟨110,0,139488826837,139488826837⟩,
   ⟨161,46,138066533059,1420919744591⟩,
   ⟨209,31,136727903621,1001259415740⟩,
   ⟨262,24,135249833616,804564552676⟩,
   ⟨328,19,133409218139,663283370729⟩,
   ⟨417,15,130927176056,549248875469⟩,
   ⟨534,12,127664266800,462321626330⟩,
   ⟨710,9,122755958861,373748978509⟩,
   ⟨1005,6,114528965439,281857645204⟩,
   ⟨1419,4,102983286535,214535739712⟩,
   ⟨1839,3,91270278952,174934618835⟩,
   ⟨1863,2,90600964232,146377190821⟩]
 | 7=>[⟨73,0,142302893429,142302893429⟩,
   ⟨98,70,141605690597,2093773621189⟩,
   ⟨116,52,141103704557,1591285595854⟩,
   ⟨130,44,140713270971,1367790255914⟩,
   ⟨143,39,140350725498,1227987143971⟩,
   ⟨155,36,140016068139,1143988146729⟩,
   ⟨167,33,139681410779,1059989149487⟩,
   ⟨182,30,139263089080,975906487905⟩,
   ⟨197,28,138844767381,919711939618⟩,
   ⟨213,26,138398557568,863489503217⟩,
   ⟨232,24,137868683415,807183402475⟩,
   ⟨256,22,137199368696,750737861168⟩,
   ⟨285,20,136390613411,694152879295⟩,
   ⟨334,17,135024095859,609122021860⟩,
   ⟨394,15,133350809062,551672508475⟩,
   ⟨494,12,130561997732,465219357262⟩,
   ⟨624,10,126936543004,405817675946⟩,
   ⟨859,7,120382836380,315599629440⟩,
   ⟨1189,5,111179758993,250620325464⟩,
   ⟨1719,3,96399058947,180063398830⟩,
   ⟨1863,2,92383170632,148159397221⟩]
 | 8=>[⟨87,0,142347619836,142347619836⟩,
   ⟨122,59,141367355339,1793813221685⟩,
   ⟨150,42,140583143741,1316900540123⟩,
   ⟨177,34,139826939700,1092083879628⟩,
   ⟨204,29,139070735660,951289890305⟩,
   ⟨236,25,138174493834,838363420252⟩,
   ⟨279,21,136970168881,725128867072⟩,
   ⟨333,18,135457760800,639593787821⟩,
   ⟨407,15,133385201577,553498557428⟩,
   ⟨517,12,130304370301,466395054982⟩,
   ⟨693,9,125375040259,377443053770⟩,
   ⟨921,7,118989317250,315042216647⟩,
   ⟨1245,5,109914868764,249952654048⟩,
   ⟨1774,3,95098871081,179121542252⟩,
   ⟨1867,2,92494168275,148509282389⟩]
 | 9=>[⟨69,0,143742859063,143742859063⟩,
   ⟨91,75,143126692807,2243693472060⟩,
   ⟨106,56,142706579451,1711129774627⟩,
   ⟨118,48,142370488767,1486733227489⟩,
   ⟨129,43,142062405639,1346387359078⟩,
   ⟨138,40,141810337626,1262112619895⟩,
   ⟨147,37,141558269612,1177837880711⟩,
   ⟨155,35,141334209156,1121598706141⟩,
   ⟨164,33,141082141142,1065331524014⟩,
   ⟨174,31,140802065572,1009036334330⟩,
   ⟨186,29,140465974887,952685129532⟩,
   ⟨200,27,140073869088,896277909620⟩,
   ⟨217,25,139597740618,839786667036⟩,
   ⟨238,23,139009581920,783183394225⟩,
   ⟨264,21,138281385437,726440083628⟩,
   ⟨298,19,137329128497,669472712575⟩,
   ⟨342,17,136096795986,612225265950⟩,
   ⟨416,14,134024236764,526130035558⟩,
   ⟨511,12,131363518844,467454203525⟩,
   ⟨678,9,126686256815,378754270326⟩,
   ⟨904,7,120356548920,316409448317⟩,
   ⟨1230,5,111226085320,251263870604⟩,
   ⟨1765,3,96242042294,180264713465⟩,
   ⟨1867,2,93385271475,149400385589⟩]
 | 10=>[⟨74,0,144043069574,144043069574⟩,
   ⟨100,69,143313009768,2080779418450⟩,
   ⟨118,51,142807583748,1574847972774⟩,
   ⟨134,43,142358316175,1349764918687⟩,
   ⟨149,38,141937127826,1208947613767⟩,
   ⟨164,34,141515939476,1096209532160⟩,
   ⟨179,31,141094751126,1011550673868⟩,
   ⟨197,28,140589325107,926807577906⟩,
   ⟨216,26,140055819864,870115626035⟩,
   ⟨243,23,139297680834,785119817062⟩,
   ⟨273,21,138455304135,728118993734⟩,
   ⟨319,18,137163659862,642589679519⟩,
   ⟨375,16,135591223357,584858796385⟩,
   ⟨465,13,133064093258,498093996344⟩,
   ⟨612,10,128936447431,409728680574⟩,
   ⟨805,8,123517157332,348150943846⟩,
   ⟨1074,6,115963846260,284439186146⟩,
   ⟨1484,4,104451364701,216768257958⟩,
   ⟨1868,3,93668942949,177906612892⟩]
 | 11=>[⟨190,0,141095696076,141095696076⟩,
   ⟨314,27,137525287310,914953002297⟩,
   ⟨467,16,133119863592,593817768770⟩,
   ⟨695,10,126554918443,414491109179⟩,
   ⟨988,7,118118388055,319673721571⟩,
   ⟨1474,4,104124689185,219299165480⟩,
   ⟨1882,3,92376892603,178757749824⟩]
 | 12=>[⟨69,0,150371894783,150371894783⟩,
   ⟨92,76,149709641545,2338024691137⟩,
   ⟨107,57,149277737259,1790514024453⟩,
   ⟨119,49,148932213830,1559819548436⟩,
   ⟨130,44,148615484020,1415534723258⟩,
   ⟨141,40,148298754210,1300043517153⟩,
   ⟨151,37,148010818019,1213374723742⟩,
   ⟨163,34,147665294591,1126648343093⟩,
   ⟨174,32,147348564781,1068744375136⟩,
   ⟨186,30,147003041352,1010811613560⟩,
   ⟨200,28,146599930685,952821264746⟩,
   ⟨217,26,146110439161,894744535074⟩,
   ⟨238,24,145505773160,836552630926⟩,
   ⟨263,22,144785932683,778245552302⟩,
   ⟨304,19,143605394301,690684156699⟩,
   ⟨354,17,142165713347,631657237598⟩,
   ⟨435,14,139833430202,542944097233⟩,
   ⟨566,11,136061466104,452791275914⟩,
   ⟨785,8,129755663527,360104616116⟩,
   ⟨1079,6,121290339519,294052053961⟩,
   ⟨1511,4,108851496079,224025972374⟩,
   ⟨1882,3,98169063403,184549920624⟩]
 | 13=>[⟨230,0,128617066657,128617066657⟩,
   ⟨387,21,124270690355,705633125643⟩,
   ⟨581,12,118900008810,451107114689⟩,
   ⟨823,8,112200498841,333671902760⟩,
   ⟨1165,5,102732596324,241152223774⟩,
   ⟨1456,4,94676574006,205412275966⟩,
   ⟨1759,3,86288344583,169340121053⟩,
   ⟨1865,2,83353848481,138721699461⟩]
 | 14=>[⟨73,0,141559161519,141559161519⟩,
   ⟨98,70,140867063381,2078741847672⟩,
   ⟨115,52,140396436648,1579960562121⟩,
   ⟨129,44,140008861691,1358101583246⟩,
   ⟨140,40,139704338511,1247061358106⟩,
   ⟨152,36,139372131405,1135993449041⟩,
   ⟨162,34,139095292150,1080348758806⟩,
   ⟨175,31,138735401119,996937091305⟩,
   ⟨188,29,138375510087,941209349294⟩,
   ⟨202,27,137987935131,885453923358⟩,
   ⟨219,25,137517308397,829615445644⟩,
   ⟨239,23,136963629887,773693916154⟩,
   ⟨264,21,136271531750,717633967038⟩,
   ⟨296,19,135385646134,661380230442⟩,
   ⟨337,17,134250605189,604877338517⟩,
   ⟨391,15,132755673213,548014555561⟩,
   ⟨463,13,130762430578,490653461947⟩,
   ⟨592,10,127191204189,404030459088⟩,
   ⟨764,8,122429569005,343900972924⟩,
   ⟨1007,6,115702375111,281805928051⟩,
   ⟨1375,4,105514690531,216250392491⟩,
   ⟨1752,3,95077850621,178129627091⟩,
   ⟨1865,2,91949567041,147317418021⟩]
 | 15=>[⟨153,0,139723754137,139723754137⟩,
   ⟨241,33,137245524489,1066581642311⟩,
   ⟨338,21,134513839537,725909550878⟩,
   ⟨461,15,131049950371,553475458472⟩,
   ⟨656,10,125558418765,407175424166⟩,
   ⟨927,7,117926597919,315058501700⟩,
   ⟨1263,5,108464266537,249272769238⟩,
   ⟨1775,3,94045475861,178530577482⟩,
   ⟨1877,2,91172982406,147496383487⟩]
 | 16=>[⟨72,0,146076508041,146076508041⟩,
   ⟨97,72,145372465527,2173014904411⟩,
   ⟨114,54,144893716618,1665625545781⟩,
   ⟨129,45,144469523770,1411746048073⟩,
   ⟨142,40,144105189003,1270573210605⟩,
   ⟨155,36,143739086896,1157560306338⟩,
   ⟨168,33,143372984789,1072709102611⟩,
   ⟨181,31,143006882682,1016019599424⟩,
   ⟨198,28,142528133773,931055748895⟩,
   ⟨216,26,142021223163,874225437205⟩,
   ⟨237,24,141429827452,817310640414⟩,
   ⟨262,22,140725784938,760283196820⟩,
   ⟨302,19,139599316916,674671627177⟩,
   ⟨350,17,138247555290,616996464471⟩,
   ⟨428,14,136050942648,530314750209⟩,
   ⟨553,11,132530730081,442309436022⟩,
   ⟨715,9,127968534593,381423839454⟩,
   ⟨1011,6,119632671234,288602874475⟩,
   ⟨1436,4,107663948504,220310750665⟩,
   ⟨1867,3,95526255571,180011357192⟩,
   ⟨1877,2,95244638566,151568039647⟩]
 | 17=>[⟨110,0,145432492032,145432492032⟩,
   ⟨162,47,143955661453,1478783300515⟩,
   ⟨211,32,142564032638,1051382850723⟩,
   ⟨269,24,140916798530,822530912094⟩,
   ⟨342,19,138843555601,678454728839⟩,
   ⟨440,15,136060297971,562069118949⟩,
   ⟨596,11,131629806233,444036274950⟩,
   ⟨827,8,125069270390,352273974912⟩,
   ⟨1220,5,113907839280,255910779606⟩,
   ⟨1801,3,97407097614,182608861810⟩,
   ⟨1883,2,95078249393,151879425524⟩]
 | 18=>[⟨72,0,148321339339,148321339339⟩,
   ⟨97,73,147611324637,2220854253393⟩,
   ⟨115,54,147100114052,1680731869570⟩,
   ⟨130,45,146674105231,1424700568163⟩,
   ⟨144,40,146276496998,1282300019604⟩,
   ⟨158,36,145878888765,1168300059110⟩,
   ⟨172,33,145481280532,1082700686682⟩,
   ⟨188,30,145026871123,997044513078⟩,
   ⟨205,28,144544061126,939760526950⟩,
   ⟨228,25,143890847601,853905549230⟩,
   ⟨254,23,143152432311,796365957810⟩,
   ⟨292,20,142073209964,710084971267⟩,
   ⟨349,17,140454376445,623264373553⟩,
   ⟨435,14,138011925871,535620158783⟩,
   ⟨569,11,134206247070,446612715787⟩,
   ⟨789,8,127958117696,355162822218⟩,
   ⟨1083,6,119608344805,290011873196⟩,
   ⟨1514,4,107367691349,220970043610⟩,
   ⟨1883,3,96887874353,182089638549⟩]
 | 19=>[⟨229,0,134890941835,134890941835⟩,
   ⟨388,22,130403915882,751250274176⟩,
   ⟨579,13,125013840681,491877597855⟩,
   ⟨850,8,117366142358,343128454465⟩,
   ⟨1225,5,106783533978,247884979045⟩,
   ⟨1725,3,92673389471,177334256512⟩,
   ⟨1887,2,88101702651,144542280678⟩]
 | 20=>[⟨67,0,148188585376,148188585376⟩,
   ⟨89,79,147567739017,2376970571073⟩,
   ⟨104,59,147144434682,1812141486470⟩,
   ⟨115,51,146834011503,1586068751185⟩,
   ⟨124,46,146580028902,1444713323517⟩,
   ⟨133,42,146326046301,1331578184862⟩,
   ⟨142,39,146072063700,1246663335221⟩,
   ⟨150,37,145846301387,1189996994882⟩,
   ⟨158,35,145620539075,1133330654543⟩,
   ⟨167,33,145366556474,1076636093915⟩,
   ⟨177,31,145084353584,1019913312998⟩,
   ⟨189,29,144745710116,963134091504⟩,
   ⟨200,28,144435286937,934603379311⟩,
   ⟨214,26,144040202891,877767717239⟩,
   ⟨233,24,143504017399,820790953720⟩,
   ⟨257,22,142826730463,763673088757⟩,
   ⟨288,20,141951901504,706357681772⟩,
   ⟨328,18,140823089943,648788292184⟩,
   ⟨380,16,139355634914,590880259128⟩,
   ⟨468,13,136872249481,503736006655⟩,
   ⟨582,11,133655136534,444078315681⟩,
   ⟨783,8,127982858442,353745170549⟩,
   ⟨1055,6,120306939830,289628673911⟩,
   ⟨1454,4,109047044514,221928200568⟩,
   ⟨1857,3,97674268042,182335135083⟩,
   ⟨1887,2,96827659371,153268237398⟩]
 | 21=>[⟨149,0,146262594074,146262594074⟩,
   ⟨235,35,143794560565,1148226802789⟩,
   ⟨333,22,140982150286,772339559684⟩,
   ⟨469,15,137079213574,567550174528⟩,
   ⟨650,11,131884863978,447563568677⟩,
   ⟨955,7,123131954439,324018402884⟩,
   ⟨1327,5,112456274607,255946594925⟩,
   ⟨1879,3,96614943244,182709135435⟩,
   ⟨1899,2,96040981963,153437110091⟩]
 | 22=>[⟨65,0,152806579375,152806579375⟩,
   ⟨87,82,152175221966,2505416475177⟩,
   ⟨101,61,151773449069,1902355356945⟩,
   ⟨112,53,151457770364,1672455165732⟩,
   ⟨121,48,151199487788,1528706562838⟩,
   ⟨130,44,150941205211,1413656024007⟩,
   ⟨138,41,150711620699,1327332247305⟩,
   ⟨147,38,150453338122,1240979772537⟩,
   ⟨156,36,150195055546,1183325361834⟩,
   ⟨165,34,149936772969,1125670951130⟩,
   ⟨175,32,149649792328,1067987842362⟩,
   ⟨187,30,149305415560,1010247337467⟩,
   ⟨202,28,148874944599,952420738379⟩,
   ⟨219,26,148387077510,894536743162⟩,
   ⟨241,24,147755720100,836509257625⟩,
   ⟨268,22,146980872370,778338281768⟩,
   ⟨311,19,145746855616,691010072824⟩,
   ⟨364,17,144225858220,632092947301⟩,
   ⟨449,14,141786522775,543559419665⟩,
   ⟨586,11,137854887998,453533592697⟩,
   ⟨813,8,131340427456,360924939965⟩,
   ⟨1114,6,122702310173,294890694555⟩,
   ⟨1552,4,110132558113,224924814368⟩,
   ⟨1899,3,100174329883,186268522074⟩]
 | 23=>[⟨230,0,140776824009,140776824009⟩,
   ⟨398,22,135949719693,768070522949⟩,
   ⟨603,13,130059503118,503585432315⟩,
   ⟨895,8,121669536093,351531646368⟩,
   ⟨1294,5,110205163343,253868982265⟩,
   ⟨1824,3,94976798537,181175089891⟩,
   ⟨1907,2,92591979143,150057506712⟩]
 | 24=>[⟨66,0,154345192150,154345192150⟩,
   ⟨87,82,153741804110,2509828434426⟩,
   ⟨101,62,153339545417,1934770900046⟩,
   ⟨113,53,152994752252,1675831232822⟩,
   ⟨122,48,152736157378,1531908819027⟩,
   ⟨131,44,152477562504,1416719169015⟩,
   ⟨139,41,152247700393,1330291015551⟩,
   ⟨147,39,152017838283,1272595625873⟩,
   ⟨157,36,151730510645,1186110006882⟩,
   ⟨167,34,151443183008,1128357151676⟩,
   ⟨177,32,151155855370,1070604296469⟩,
   ⟨189,30,150811062204,1012793975735⟩,
   ⟨204,28,150380070747,954897456709⟩,
   ⟨222,26,149862880999,896914739392⟩,
   ⟨244,24,149230760196,838817091021⟩,
   ⟨271,22,148454975574,780575778830⟩,
   ⟨315,19,147190733967,693113245870⟩,
   ⟨368,17,145667897487,634124881821⟩,
   ⟨454,14,143196879801,545455572782⟩,
   ⟨591,11,139260491163,455320892791⟩,
   ⟨816,8,132795619311,362657729586⟩,
   ⟨1113,6,124261988468,296658571175⟩,
   ⟨1539,4,112021831095,226952886233⟩,
   ⟨1907,3,101448174023,187646465377⟩]
 | 25=>[⟨228,0,147332299873,147332299873⟩,
   ⟨397,23,142385817358,815575745438⟩,
   ⟨619,13,135888071096,516386726098⟩,
   ⟨935,8,126639026867,360792045330⟩,
   ⟨1365,5,114053302124,260398938664⟩,
   ⟨1926,3,97633321705,185440703629⟩]
 | 26=>[⟨68,0,160528823123,160528823123⟩,
   ⟨92,81,159826364067,2530625676001⟩,
   ⟨109,60,159328788903,1915476427373⟩,
   ⟨123,50,158919021121,1622375386513⟩,
   ⟨135,45,158567791593,1475678520446⟩,
   ⟨147,41,158216562065,1358250781686⟩,
   ⟨161,37,157806794283,1240764504673⟩,
   ⟨176,34,157367757373,1152518085840⟩,
   ⟨193,31,156870182209,1064213128752⟩,
   ⟨215,28,156226261408,975761826028⟩,
   ⟨243,25,155406725844,887134908540⟩,
   ⟨281,22,154294499006,798215299779⟩,
   ⟨334,19,152743235259,708856654108⟩,
   ⟨411,16,150489512456,618795549382⟩,
   ⟨526,13,147123562816,527622217818⟩,
   ⟨703,10,141942927282,434634200361⟩,
   ⟨993,7,133454880363,338338771518⟩,
   ⟨1375,5,122274073731,268619710271⟩,
   ⟨1926,3,106146784585,193954166509⟩]
 | 27=>[⟨229,0,153455219123,153455219123⟩,
   ⟨407,23,148154093953,833130941766⟩,
   ⟨644,13,141095854261,528256681286⟩,
   ⟨982,8,131029672758,369282489389⟩,
   ⟨1439,5,117419480608,266327491003⟩,
   ⟨1940,3,102498897967,191843704204⟩]
 | 28=>[⟨86,0,165391185021,165391185021⟩,
   ⟨122,65,164319047346,2100123182469⟩,
   ⟨154,45,163366036079,1503538129626⟩,
   ⟨187,36,162383243211,1234520918048⟩,
   ⟨228,29,161162197526,1024828657812⟩,
   ⟨280,24,159613554217,874372004109⟩,
   ⟨358,19,157290589255,723141028753⟩,
   ⟨472,15,153895486618,600619517801⟩,
   ⟨658,11,148356108632,475953731499⟩,
   ⟨933,8,140166168060,378418984691⟩,
   ⟨1386,5,126675102318,275583112713⟩,
   ⟨1940,3,110176094767,199520901004⟩]
 | _=>[]
def Fasthv(b u s:ℕ):=
 let v:=FastvRate u
 (120*b*v+18*u*s-220*u*v)*v^2

def Fastmv(b u s a w:ℕ):=
 let v:=FastvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Fasthv_eq(hs:33*FastvRate u≤ s)(b:ℕ):(Fasthv b u s:ℚ)=FastcostH b u s:=by
 have he:220*u*FastvRate u≤120*b*FastvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*FastvRate u),Nat.zero_le (b*FastvRate u)]
 unfold Fasthv FastcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring

theorem Fastmv_eq(hs:33*FastvRate u≤ s)(b a w:ℕ):
  (Fastmv b u s a w:ℚ)=FastcostM b u s a w:=by
 have he:220*u*w*FastvRate u≤20*FastvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*FastvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*FastvRate u)]
 unfold Fastmv FastcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def fastValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then startCenteredI A h k c z d f κ n
   else scanSlope startBudget A h k z d f κ n 0 (fastSlopes j)=true)
instance:Decidable (fastValidI A h k c z d f κ n l j):=by unfold fastValidI;infer_instance
theorem fastValidI.sound(Fasthv:fastValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ freshSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Fasthv
  split at h₅
  · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
def fastGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Fastmv b u s b u
 let c:=Fastmv b u s r t
 let y:=Fastmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*FastvRate u≤ s∧7880≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*FastvRate u ∧
  117624*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  fastValidI (occI 144500 63000 b u r t z) (Fasthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (fastGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold fastGateI;dsimp only;infer_instance

theorem fastGateI.sound(hg:fastGateI b u r t z n m L₀ s f κ ε p q j):
  FastGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Fasthv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Fastmv_eq hs]
   exact_mod_cast hk
 · rw[←Fastmv_eq hs]
   exact improvedMargin hg'.2.2.2.1 hq he
 rw[←Fasthv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Fasthv b u s) (Fastmv b u s b u) (Fastmv b u s r t)
   (↑(Fastmv b u s 144503 63003+ε+z*Fastmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum:=fastValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def fastWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Fastmv D.lo u D.left D.lo u) (Fastmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=FastvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (fastWindowI D u r t z n f):=by
 unfold fastWindowI;dsimp only;infer_instance

theorem fastWindowI.sound(h:fastWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Fasthv:b≤D.hi):
  FastLicensed 144500 63000 b u r t z n f freshSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact FastLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Fasthv


def fastFee(b u:ℕ):=
 ∃n:ℕ,0<n∧n≤price7110 b u ∧
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)<tinySum ∧
  FastLicensed 144500 63000 b u 0 0 0 n 4129139852 freshSum

def fastI(u:ℕ)(D:Window):=
 openingLight D.lo u 0 0 0∧fastWindowI D u 0 0 0 (price7110 D.lo u) 4129139852

instance:Decidable (fastI u D):=by unfold fastI;infer_instance

theorem fastI.sound(h:fastI u D)(hu:3≤u)(hl:D.lo≤b)(hh:b≤D.hi):
  fastFee b u:=by
 refine⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
 · unfold price7110
   have:0< max u (3*D.lo-644):=by omega
   positivity
 unfold price7110
 apply Nat.mul_le_mul_right
 omega

def fastCover(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧fastI u D) && fastCover u v (D.hi+1) L

theorem fastCover.sound{L:List Window}(hc:fastCover u v l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤v):fastFee b u:=by
 induction L generalizing l with
 | nil=>
  rw[fastCover,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[fastCover,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he

def fastScan:ℕ→ List (List Window)→Bool
 | i,[]=>decide (109< i)
 | i,L::M=>fastCover i 251 (max ((i+2)/3) (top7110 i+1)) L && fastScan (i+1) M

theorem fastScan.sound{M:List (List Window)}(hc:fastScan i M=true)
  (hi:i≤u)(hu':u≤109)(hh:u≤3*b)(htop:top7110 u<b)(hb:b≤251)(hl:3≤u):fastFee b u:=by
 induction M generalizing i with
 | nil=>
  rw[fastScan,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[fastScan,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|hi'
  · exact fastCover.sound hc.1 hl (by omega) hb
  exact ih hc.2 hi'

def fastRows:List (List Window):=[
 [⟨36,39,7880,7880,211571785618,1,1⟩,⟨40,53,7880,7880,222019005972,1,1⟩,⟨54,100,7880,7880,247546855561,1,1⟩,⟨101,140,7880,7880,269439716471,1,1⟩,⟨141,165,7880,7880,284143113170,1,1⟩,⟨166,179,7880,7880,292626016721,1,1⟩,⟨180,187,7880,7880,297445670298,1,1⟩,⟨188,191,7880,7880,299951133457,1,1⟩,⟨192,194,7880,7880,301638777905,1,1⟩,⟨195,195,7880,7880,302360798228,1,1⟩,⟨196,196,7880,7880,302891461766,1,1⟩,⟨197,216,7880,7880,311675593749,2,3⟩,⟨217,227,7880,7880,318377229638,4,5⟩,⟨228,232,7880,7880,321606993537,6,7⟩,⟨233,235,7880,7880,323390726563,8,9⟩,⟨236,236,7880,7880,324113549608,10,10⟩,⟨237,250,7880,7880,333067978536,11,12⟩,⟨251,251,7880,7880,388532288189,1,1⟩],
 [⟨34,39,7880,7880,215177120439,1,1⟩,⟨40,59,7880,7880,230232551684,1,1⟩,⟨60,115,7880,7880,258179319372,1,1⟩,⟨116,154,7880,7880,280591321273,1,1⟩,⟨155,177,7880,7880,294381832707,1,1⟩,⟨178,190,7880,7880,302267392350,1,1⟩,⟨191,197,7880,7880,306572035568,1,1⟩,⟨198,200,7880,7880,308553305538,1,1⟩,⟨201,202,7880,7880,309714851367,1,1⟩,⟨203,203,7880,7880,310343384860,1,1⟩,⟨204,204,7880,7880,310876396498,1,1⟩,⟨205,224,7880,7880,319710801306,13,14⟩,⟨225,234,7880,7880,326000334949,15,16⟩,⟨235,239,7880,7880,329144696218,17,18⟩,⟨240,251,7880,7880,348514091844,1,1⟩],
 [⟨31,34,7880,7880,215019108351,1,1⟩,⟨35,48,7880,7880,225652274289,1,1⟩,⟨49,99,7880,7880,253639519080,1,1⟩,⟨100,148,7880,7880,280055134539,1,1⟩,⟨149,178,7880,7880,297932166199,1,1⟩,⟨179,194,7880,7880,307835717278,1,1⟩,⟨195,202,7880,7880,312882299817,1,1⟩,⟨203,207,7880,7880,315845267114,1,1⟩,⟨208,209,7880,7880,317202158735,1,1⟩,⟨210,210,7880,7880,317832880319,1,1⟩,⟨211,211,7880,7880,318368241464,1,1⟩,⟨212,212,7880,7880,318903597815,1,1⟩,⟨213,232,7880,7880,327788275323,19,20⟩,⟨233,242,7880,7880,334099671417,21,22⟩,⟨243,251,7880,7880,363133080346,1,1⟩],
 [⟨29,33,7880,7880,217874222142,1,1⟩,⟨34,51,7880,7880,231648067357,1,1⟩,⟨52,118,7880,7880,265832131657,1,1⟩,⟨119,164,7880,7880,292568922180,1,1⟩,⟨165,190,7880,7880,308458994978,1,1⟩,⟨191,204,7880,7880,317131286374,1,1⟩,⟨205,211,7880,7880,321562254784,1,1⟩,⟨212,215,7880,7880,323998768543,1,1⟩,⟨216,217,7880,7880,325264615463,1,1⟩,⟨218,218,7880,7880,325897523596,1,1⟩,⟨219,219,7880,7880,326435225194,1,1⟩,⟨220,239,7880,7880,335370431619,23,24⟩,⟨240,251,7880,7880,353494123349,1,1⟩],
 [⟨27,31,7880,7880,219973977139,1,1⟩,⟨32,50,7880,7880,234622192181,1,1⟩,⟨51,122,7880,7880,271075842876,1,1⟩,⟨123,170,7880,7880,299285113849,1,1⟩,⟨171,197,7880,7880,315868751905,1,1⟩,⟨198,211,7880,7880,324667288055,1,1⟩,⟨212,219,7880,7880,329558330933,1,1⟩,⟨220,223,7880,7880,332098863851,1,1⟩,⟨224,225,7880,7880,333369067097,1,1⟩,⟨226,226,7880,7880,334004153127,1,1⟩,⟨227,227,7880,7880,334544191033,1,1⟩,⟨228,246,7880,7880,343085554023,25,26⟩,⟨247,251,7880,7880,383789446437,1,1⟩],
 [⟨24,25,7880,7880,218949548083,1,1⟩,⟨26,32,7880,7880,224411953022,1,1⟩,⟨33,60,7880,7880,245192882258,1,1⟩,⟨61,134,7880,7880,280968439628,1,1⟩,⟨135,181,7880,7880,309032326592,1,1⟩,⟨182,207,7880,7880,325133494854,1,1⟩,⟨208,220,7880,7880,333420247274,1,1⟩,⟨221,227,7880,7880,337786594636,1,1⟩,⟨228,230,7880,7880,339793375577,1,1⟩,⟨231,232,7880,7880,340972999947,1,1⟩,⟨233,233,7880,7880,341610249170,1,1⟩,⟨234,234,7880,7880,342152622487,1,1⟩,⟨235,251,7880,7880,349848500217,27,28⟩],
 [⟨24,30,7880,7880,226514491808,1,1⟩,⟨31,58,7880,7880,247534275245,1,1⟩,⟨59,137,7880,7880,285735927546,1,1⟩,⟨138,187,7880,7880,315731146986,1,1⟩,⟨188,213,7880,7880,332175805447,1,1⟩,⟨214,227,7880,7880,340940272467,1,1⟩,⟨228,234,7880,7880,345416792460,1,1⟩,⟨235,238,7880,7880,347879820699,1,1⟩,⟨239,251,7880,7880,356843833577,1,1⟩],
 [⟨24,36,7880,7880,234930912579,1,1⟩,⟨37,90,7880,7880,266040406958,1,1⟩,⟨91,163,7880,7880,304150475407,1,1⟩,⟨164,204,7880,7880,329621870284,1,1⟩,⟨205,226,7880,7880,343458474532,1,1⟩,⟨227,237,7880,7880,350517402530,1,1⟩,⟨238,242,7880,7880,353820134006,1,1⟩,⟨243,251,7880,7880,375744993027,1,1⟩],
 [⟨25,45,7880,7880,245825027243,1,1⟩,⟨46,136,7880,7880,291297314738,1,1⟩,⟨137,193,7880,7880,325839624718,1,1⟩,⟨194,224,7880,7880,345334468264,1,1⟩,⟨225,239,7880,7880,355088248532,1,1⟩,⟨240,251,7880,7880,366041215564,1,1⟩],
 [⟨25,51,7880,7880,254077315969,1,1⟩,⟨52,145,7880,7880,299608240515,1,1⟩,⟨146,202,7880,7880,334564635826,1,1⟩,⟨203,232,7880,7880,353670072987,1,1⟩,⟨233,247,7880,7880,363361105032,1,1⟩,⟨248,251,7880,7880,400424018486,1,1⟩],
 [⟨25,57,7880,7880,260280932203,1,1⟩,⟨58,153,7880,7880,307508856202,1,1⟩,⟨154,210,7880,7880,342782204566,1,1⟩,⟨211,239,7880,7880,361492826717,1,1⟩,⟨240,251,7880,7880,371099719434,1,1⟩],
 [⟨26,68,7880,7880,268927249992,1,1⟩,⟨69,164,7880,7880,317310652314,1,1⟩,⟨165,219,7880,7880,351786746056,1,1⟩,⟨220,247,7880,7880,369907917354,1,1⟩,⟨248,251,7880,7880,405586909551,1,1⟩],
 [⟨26,74,7880,7880,275206578583,1,1⟩,⟨75,172,7880,7880,325302865151,1,1⟩,⟨173,227,7880,7880,360088995354,1,1⟩,⟨228,251,7880,7880,376411791845,1,1⟩],
 [⟨26,80,7880,7880,281518764191,1,1⟩,⟨81,180,7880,7880,333337326583,1,1⟩,⟨181,235,7880,7880,368432375608,1,1⟩,⟨236,251,7880,7880,381067311758,1,1⟩],
 [⟨27,92,7880,7880,290774908815,1,1⟩,⟨93,191,7880,7880,343387385078,1,1⟩,⟨192,244,7880,7880,377567933479,1,1⟩,⟨245,251,7880,7880,401637295849,1,1⟩],
 [⟨27,98,7880,7880,297166205300,1,1⟩,⟨99,198,7880,7880,351042152121,1,1⟩,⟨199,251,7880,7880,385429799267,1,1⟩],
 [⟨27,105,7880,7880,304064508424,1,1⟩,⟨106,205,7880,7880,358828461117,1,1⟩,⟨206,251,7880,7880,390010619681,1,1⟩],
 [⟨28,117,7880,7880,313473872662,1,1⟩,⟨118,216,7880,7880,369024114398,1,1⟩,⟨217,251,7880,7880,394963844062,1,1⟩],
 [⟨28,124,7880,7880,320458506435,1,1⟩,⟨125,223,7880,7880,376891901919,1,1⟩,⟨224,251,7880,7880,399543193780,1,1⟩],
 [⟨28,131,7880,7880,327480903627,1,1⟩,⟨132,230,7880,7880,384795743987,1,1⟩,⟨231,251,7880,7880,404122783017,1,1⟩],
 [⟨29,144,7880,7880,337529850557,1,1⟩,⟨145,241,7880,7880,395228869647,1,1⟩,⟨242,251,7880,7880,409070607808,1,1⟩],
 [⟨29,152,7880,7880,345125991727,1,1⟩,⟨153,249,7880,7880,403791730615,1,1⟩,⟨250,251,7880,7880,439411982837,1,1⟩],
 [⟨29,159,7880,7880,352277591485,1,1⟩,⟨160,251,7880,7880,409375361792,1,1⟩],
 [⟨30,173,7880,7880,362984826278,1,1⟩,⟨174,251,7880,7880,414638307670,1,1⟩],
 [⟨30,180,7880,7880,370228006164,1,1⟩,⟨181,251,7880,7880,419249399960,1,1⟩],
 [⟨30,188,7880,7880,378002564528,1,1⟩,⟨189,251,7880,7880,423952856323,1,1⟩],
 [⟨31,198,7880,7880,386905230271,1,1⟩,⟨199,251,7880,7880,428839356976,1,1⟩],
 [⟨31,201,7880,7880,392277713051,1,1⟩,⟨202,251,7880,7880,433085237022,1,1⟩],
 [⟨31,205,7880,7880,398169611930,1,1⟩,⟨206,251,7880,7880,437425214410,1,1⟩],
 [⟨32,209,7880,7880,404178567922,1,1⟩,⟨210,251,7880,7880,441767721678,1,1⟩],
 [⟨32,213,7880,7880,410117166158,1,1⟩,⟨214,251,7880,7880,446112812629,1,1⟩],
 [⟨32,216,7880,7880,415571347784,1,1⟩,⟨217,251,7880,7880,450370198471,1,1⟩],
 [⟨33,221,7880,7880,422157407734,1,1⟩,⟨222,251,7880,7880,454810950282,1,1⟩],
 [⟨33,224,7880,7880,427653168054,1,1⟩,⟨225,251,7880,7880,459074244048,1,1⟩],
 [⟨33,228,7880,7880,433682136907,1,1⟩,⟨229,251,7880,7880,463430405757,1,1⟩],
 [⟨34,232,7880,7880,439826862424,1,1⟩,⟨233,251,7880,7880,467789386336,1,1⟩],
 [⟨34,236,7880,7880,445901712689,1,1⟩,⟨237,251,7880,7880,472151228347,1,1⟩],
 [⟨34,239,7880,7880,451477689158,1,1⟩,⟨240,251,7880,7880,476427038678,1,1⟩],
 [⟨35,243,7880,7880,457688222772,1,1⟩,⟨244,251,7880,7880,480794949100,1,1⟩],
 [⟨35,247,7880,7880,463829143554,1,1⟩,⟨248,251,7880,7880,485165835779,1,1⟩],
 [⟨35,250,7880,7880,469464033563,1,1⟩,⟨251,251,7880,7880,494529498886,1,1⟩],
 [⟨36,251,7880,7880,474146569167,1,1⟩],
 [⟨36,251,7880,7880,478212496612,1,1⟩],
 [⟨36,251,7880,7880,482282516288,1,1⟩],
 [⟨37,251,7880,7880,486447799640,1,1⟩]
]

set_option maxHeartbeats 48000000 in
theorem fastReady:fastScan 65 fastRows=true:=Kq

end Aster71.Tests
end
noncomputable section
namespace Aster71.Swell
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests Clipped Bevel
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
section EdgeSelect
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {a b c d e i j k l m n p q r s t u v w:ℕ}
 {f g h:Polynomial Φ}{x y z:Φ}
 {μ τ κ:ℚ}{φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {family:Family}{J:K→ Coord→E}{I₀:Finset K}
 {B₁:Box Coord}{u₁:ℕ}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]

theorem bounds_edge(hp:edgeCore b u₁):
  2≤b∧b≤39∧5≤u₁∧u₁≤12 ∧
  0<vertical u₁∧vertical u₁<horizontal b u₁ ∧
  b-1≤horizontal b u₁∧u₁-3+1≤vertical u₁∧horizontal b u₁≤76 ∧
  (u₁≠5→2*(b-1)≤horizontal b u₁∧2*(u₁-3)+1≤vertical u₁∧7≤vertical u₁):=by
 rcases hp with ⟨rfl,rfl|rfl⟩<;>decide

theorem price_le_edge(hp:edgeCore b u₁)(a w:ℕ):
  price b u₁ a w≤1000000*(bill b u₁ a w:ℚ):=by
 have he:=gross_identity (bounds_edge hp).2.2.2.2.2.1.le a w
 have hh:(gross b u₁ a w:ℚ)≤36000000*(bill b u₁ a w:ℚ):=by
  exact_mod_cast (show gross b u₁ a w≤36000000*bill b u₁ a w by unfold bill;omega)
 linarith only[he,hh]

private theorem wideCore_clear_edge(hp:edgeCore b u₁):
  13700000000000*(vertical u₁)^2*b≤1000000*(cash b u₁+18):=by
 rcases hp with ⟨rfl,rfl|rfl⟩<;>decide

theorem tile_rates_edge(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hp:edgeCore b u₁)(hx:Tile B₁ (horizontal b u₁) (vertical u₁))
  (ht₀:1<I₀.card)(ht:13700000000000*(vertical u₁)^2*b<I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.Scene H I₀ J (fun _=>1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117624/(6:ℚ)):=by
 obtain⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩:=bounds_edge hp
 have hu:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
 obtain⟨h₃,h₄,h₅⟩:=hg hu
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hB:Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.base_eq] at hj
 rw[rate,ite_eq_right hu]
 exact hB.scene g.rates Dp hj h₁ h₂ (by positivity)
  (hB.poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)

theorem regular_edge(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117624/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht':1000000*(cash b u₁+18)<(clearSet H J I₀).card:=by
  exact_mod_cast (clear_price h g hn hx).1
 have ht:=(wideCore_clear_edge hp).trans_lt ht'
 have ht₀:1<(clearSet H J I₀).card:=by
  have h₀:=(clear_price h g hn hx).2.1
  omega
 have hh:=h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds_edge hp
 obtain⟨B,hB⟩:=tile hv hs'
 have hT:=tile_rates_edge hh g hp hB ht₀ ht hr he
 obtain⟨v,hv⟩:=has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩

theorem Slash.toll_edge(hp:edgeCore b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:Slash (cash b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((cash b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hD:0<D:=mul_pos (mul_pos hμ hτ) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp<;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]

theorem SlashF.toll_edge(hp:edgeCore b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((cash b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.shiftWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hD:0<D:=mul_pos (mul_pos hμ (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp<;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]

theorem select_edge(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular_edge hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  have hne:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
  rw[radius,if_neg hne]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds_edge hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF_edge(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular_edge hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  have hne:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
  rw[radius,if_neg hne]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds_edge hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB_edge(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:Mixed b u₁ a w l e (Banner.width H) n r)
  (hd:d≤980)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll_edge hp page.bound hμ hk).not_gt
    (select_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll_edge hp page.bound hμ hk₀ hk).not_gt
    (selectBF_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end EdgeSelect

section EdgeHalt
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}
 {a b c d e h i j l m n p q r s t u v w:ℕ}{μ:I→ℕ}
 {E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem Trace.further_edge(τ:Trace ρ fam D S)
  (hu:Raw.index H≤12)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47234*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard;split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy

theorem Trace.haltB_edge(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hr:Rich fam jets R H (income H.totalDegree (Raw.index H)))
  (hecore:edgeCore H.totalDegree (Raw.index H))
  (hp:PlanB H.totalDegree (Raw.index H)):False:=by
 have hu:Raw.index H≤12:=by rcases hecore with ⟨hu,_⟩;omega
 have hhigh:slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
   income H.totalDegree (Raw.index H):=by
  rcases hecore with ⟨hu',hb'|hb'⟩<;>rw[hu',hb']<;>decide+kernel
 let d:=131071+D.natDegree
 have hd:d≤132051:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178305:=by
  by_contra! he
  exact hhigh.not_ge (Inlet.tall_cost hr g he.le hd τ.fits).le
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=Bevel.choose_funds hfund
  τ.short (altitude_degree d hr.prime.ne_zero) hL H rfl rfl
 have hfw:start (Raw.index H)≤Banner.width (toE H):=by
  rcases hecore with ⟨hu',_⟩
  rw[hu']
  exact Plane.partial_width hr.full.derivative
 have hq:=(Banner.width_bound (toE H)).trans hr.full.index.le
 obtain⟨r,hr',hs⟩:=p.supply _ hfw hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hr.full.prime
 choose μ hμ using fun i=>precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hr.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
 obtain⟨table⟩:=g.table
 exact rejectB_edge hr.full table hr.large hecore (hr.toAtom.short g.seed) hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.further_edge hu hμ hφ hallow hy hz h₁ h₂)

-- begin ordinary ext_12_27
private def ns_ext_12_27:List Swell.Node:=[⟨10,5575161⟩,⟨20,5579879⟩,⟨30,5584601⟩,⟨41,5589800⟩,⟨51,5594532⟩,⟨61,5599268⟩,⟨71,5604008⟩,⟨82,5609228⟩,⟨92,5613979⟩,⟨102,5618733⟩,⟨112,5623493⟩,⟨123,5628733⟩,⟨133,5633502⟩,⟨143,5638275⟩,⟨154,5643531⟩,⟨155,5643531⟩,⟨1176,5729455⟩,⟨2198,5989698⟩,⟨3219,6398619⟩,⟨4241,7147861⟩,⟨5262,8015787⟩,⟨6284,8923049⟩,⟨7305,9853848⟩,⟨8327,10801850⟩,⟨9348,11760226⟩,⟨10370,12727678⟩,⟨11391,13700207⟩,⟨12413,14678270⟩,⟨13434,15658932⟩,⟨14456,16643369⟩,⟨15477,17629104⟩,⟨16499,18617650⟩,⟨17520,19606753⟩,⟨18542,20598098⟩,⟨19563,21589546⟩,⟨20585,22582879⟩,⟨21606,23576023⟩,⟨22628,24570817⟩,⟨23649,25565228⟩,⟨24671,26561128⟩,⟨25692,27556507⟩,⟨26714,28553263⟩,⟨27735,29549401⟩,⟨28757,30546833⟩,⟨29778,31543574⟩,⟨30800,32541549⟩]
private theorem card_ext_12_27:Swell.Card 27 12 38000 15400 75000 275 134652754641411760130:=by
 have hp:Swell.pageMix 27 12 38000 15400 75000 275 0 5570448 ns_ext_12_27=true:=by decide+kernel
 refine Swell.plainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem cov_ext_12_27_0_s0:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 3538917 4328683 0 12:=
 Bevel.agree (xs:=[⟨34885,328,3730609,92404702928197830,0⟩,⟨34908,322,3813579,93376846193085466,0⟩,⟨35058,322,3896549,94365428521282588,0⟩,⟨35122,318,3981759,95372343423151531,0⟩,⟨35160,313,4067519,96390685061321018,0⟩,⟨35241,310,4153658,97416449048934272,0⟩,⟨35321,307,4240897,98450463511451511,0⟩,⟨35522,309,4328682,99490134069983526,0⟩]) Kq
private theorem cov_ext_12_27_0_s1:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 4328683 4417622 0 12:=
 Bevel.agree (xs:=[⟨35677,309,4417621,100551829213149042,0⟩]) Kq
private theorem cov_ext_12_27_0:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 3538917 4417622 0 12:=
 (cov_ext_12_27_0_s0.join cov_ext_12_27_0_s1)
private theorem cov_ext_12_27_8:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 4417622 5154713 0 12:=
 Bevel.agree (xs:=[⟨35704,304,4507152,101601414472736876,0⟩,⟨35702,298,4597214,102680355103477971,0⟩,⟨35908,300,4688333,103754374876932836,0⟩,⟨36063,300,4780010,104848429561724999,0⟩,⟨36108,296,4872336,105936534642774266,0⟩,⟨36264,296,4966013,107052801709384794,0⟩,⟨36306,292,5060013,108163545375400037,0⟩,⟨36462,292,5154712,109296149356556854,0⟩]) Kq
private theorem cov_ext_12_27_16:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 5154713 5931492 0 12:=
 Bevel.agree (xs:=[⟨36500,288,5250123,110422558351516121,0⟩,⟨36656,288,5346420,111572598035823070,0⟩,⟨36691,284,5443657,112722736369228911,0⟩,⟨36564,275,5541224,113896178198444452,0⟩,⟨36715,275,5638791,115040847998528037,0⟩,⟨36866,275,5736358,116193405368973864,0⟩,⟨37017,275,5833924,117350678760554476,0⟩,⟨37168,275,5931491,118512627422071469,0⟩]) Kq
private theorem cov_ext_12_27_24:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 5931492 6595722 0 12:=
 Bevel.agree (xs:=[⟨37320,275,6029058,119686950489659741,0⟩,⟨37471,275,6126625,120858153011308305,0⟩,⟨37622,275,6224192,122036509713552452,0⟩,⟨37773,275,6321758,123223229636259531,0⟩,⟨37924,275,6419325,124414439152481169,0⟩,⟨38075,275,6516892,125610090083283284,0⟩,⟨38197,275,6595721,126579322794206778,0⟩]) Kq
private theorem cov_ext_12_27_32_s0:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 6595722 6851915 0 12:=
 Bevel.agree (xs:=[⟨38258,275,6635135,127065005977083932,0⟩,⟨38319,275,6674550,127551395881773312,0⟩,⟨38380,275,6713964,128038489094820358,0⟩,⟨38441,275,6753378,128526282169888228,0⟩,⟨38502,275,6792793,129017076110950566,0⟩,⟨38532,275,6812500,129258903567575751,0⟩,⟨38563,275,6832207,129508969187611304,0⟩,⟨38593,275,6851914,129751139267031724,0⟩]) Kq
private theorem cov_ext_12_27_32_s1:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 6851915 6885191 0 12:=
 Bevel.agree (xs:=[⟨38624,275,6871621,130001558017787409,0⟩,⟨38645,275,6885190,130171298117312231,0⟩]) Kq
private theorem cov_ext_12_27_32:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 6595722 6885191 0 12:=
 (cov_ext_12_27_32_s0.join cov_ext_12_27_32_s1)
private theorem cov_ext_12_27_40_s0:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 6885191 6946252 0 12:=
 Bevel.agree (xs:=[⟨38666,275,6898759,130341120099368600,0⟩,⟨38687,275,6912328,130511023815236431,0⟩,⟨38697,275,6919113,130591959030638326,0⟩,⟨38708,275,6925897,130681009115709439,0⟩,⟨38718,275,6932682,130761983128340154,0⟩,⟨38729,275,6939466,130851075851095134,0⟩,⟨38734,275,6942859,130891579917323794,0⟩,⟨38739,275,6946251,130932088589501644,0⟩]) Kq
private theorem cov_ext_12_27_40_s1:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 6946252 6953896 0 12:=
 Bevel.agree (xs:=[⟨38745,275,6949643,130980705073105906,0⟩,⟨38750,275,6953035,131021223871214826,0⟩,⟨38751,275,6953895,131029328182834495,0⟩]) Kq
private theorem cov_ext_12_27_40:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 6885191 6953896 0 12:=
 (cov_ext_12_27_40_s0.join cov_ext_12_27_40_s1)
private theorem cov_ext_12_27_48:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 134652754641411760130 6953896 6953896 0 12:=
 Bevel.agree (xs:=[]) Kq
theorem plan_ext_12_27:Bevel.PlanB 27 12:=⟨38000,15400,75000,275,134652754641411760130,card_ext_12_27,((((((cov_ext_12_27_0.join cov_ext_12_27_8).join cov_ext_12_27_16).join cov_ext_12_27_24).join cov_ext_12_27_32).join cov_ext_12_27_40).join cov_ext_12_27_48)⟩
-- end ordinary ext_12_27
-- begin ordinary ext_12_28
private def ns_ext_12_28:List Swell.Node:=[⟨1,8799265⟩,⟨169,8878709⟩,⟨463,9019696⟩,⟨833,9019696⟩,⟨1264,9019696⟩,⟨1747,9031016⟩,⟨2275,9131220⟩,⟨2845,9270785⟩,⟨3453,9454015⟩,⟨4096,9733534⟩,⟨4772,10189687⟩,⟨5479,10703627⟩,⟨6216,11271097⟩,⟨6981,11887055⟩,⟨7773,12547445⟩,⟨8591,13248574⟩,⟨9434,13987131⟩,⟨10301,14760164⟩,⟨11191,15565034⟩,⟨12103,16399378⟩,⟨13038,17262917⟩,⟨13994,18152812⟩,⟨14970,19067289⟩,⟨15967,20006588⟩,⟨16983,20968240⟩,⟨18019,21952701⟩,⟨19073,22957652⟩,⟨20146,23983692⟩,⟨21237,25029565⟩,⟨22346,26095014⟩,⟨23472,27178853⟩,⟨24615,28280892⟩,⟨25774,29399996⟩,⟨26950,30536986⟩,⟨28142,31690770⟩,⟨29351,32862205⟩,⟨30574,34048287⟩,⟨31813,35250867⟩,⟨33068,36469871⟩,⟨34337,37703288⟩,⟨35621,38952029⟩,⟨36919,40215067⟩,⟨38232,41493328⟩,⟨39559,42785794⟩,⟨40900,44092426⟩,⟨42255,45413190⟩,⟨43623,46747079⟩,⟨45005,48095038⟩,⟨46400,49456067⟩]
private theorem card_ext_12_28:Swell.Card 28 12 55000 23200 121000 407 694719890771745070908:=by
 have hp:Swell.pageMix 28 12 55000 23200 121000 407 0 8798795 ns_ext_12_28=true:=by decide+kernel
 refine Swell.plainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem cov_ext_12_28_0_s0:Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 694719890771745070908 3669988 4644988 0 12:=
 Bevel.agree (xs:=[⟨51012,485,3811652,446371662709151866,0⟩,⟨51128,480,3925877,451145237821204217,0⟩,⟨51260,472,4042826,457867312838115016,0⟩,⟨51594,473,4160028,464730975232329287,0⟩,⟨51740,466,4278610,471554109256630418,0⟩,⟨51857,458,4399504,478495947502605935,0⟩,⟨52196,459,4521422,485635329241890547,0⟩,⟨52331,452,4644987,492738724246727413,0⟩]) Kq
private theorem cov_ext_12_28_0_s1:Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 694719890771745070908 4644988 4769505 0 12:=
 Bevel.agree (xs:=[⟨52458,445,4769504,499897309597922902,0⟩]) Kq
private theorem cov_ext_12_28_0:Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 694719890771745070908 3669988 4769505 0 12:=
 (cov_ext_12_28_0_s0.join cov_ext_12_28_0_s1)
private theorem cov_ext_12_28_8:Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 694719890771745070908 4769505 5814445 0 12:=
 Bevel.agree (xs:=[⟨52607,439,4895412,507180494975521253,0⟩,⟨52948,440,5022252,514581331672193501,0⟩,⟨53063,433,5151099,521994819928416601,0⟩,⟨53200,427,5281213,529494019945689677,0⟩,⟨52903,407,5412567,537324190297481278,0⟩,⟨53207,407,5545198,544868266576108614,0⟩,⟨53513,407,5679143,552526975126677264,0⟩,⟨53823,407,5814444,560353429456339037,0⟩]) Kq
private theorem cov_ext_12_28_16:Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 694719890771745070908 5814445 6696208 0 12:=
 Bevel.agree (xs:=[⟨54133,407,5949996,568224067778590279,0⟩,⟨54443,407,6085548,576138336705124677,0⟩,⟨54753,407,6221100,584104125145100481,0⟩,⟨55063,407,6356651,592150329805516096,0⟩,⟨55373,407,6492203,600238654972347111,0⟩,⟨55529,407,6560204,604324638489846969,0⟩,⟨55840,407,6696207,612501423882485511,0⟩]) Kq
private theorem cov_ext_12_28_24:Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 694719890771745070908 6696208 7078095 0 12:=
 Bevel.agree (xs:=[⟨55996,407,6764208,616620080698982383,0⟩,⟨56151,407,6832209,620744615692214477,0⟩,⟨56307,407,6900210,624905875842800054,0⟩,⟨56463,407,6968211,629077192201013474,0⟩,⟨56588,407,7023152,632426787629017481,0⟩,⟨56714,407,7078094,635809604307885582,0⟩]) Kq
private theorem cov_ext_12_28_32:Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 694719890771745070908 7078095 7132201 0 12:=
 Bevel.agree (xs:=[⟨56777,407,7105564,637503415764753032,0⟩,⟨56838,407,7132200,639144974032963809,0⟩]) Kq
theorem plan_ext_12_28:Bevel.PlanB 28 12:=⟨55000,23200,121000,407,694719890771745070908,card_ext_12_28,((((cov_ext_12_28_0.join cov_ext_12_28_8).join cov_ext_12_28_16).join cov_ext_12_28_24).join cov_ext_12_28_32)⟩
-- end ordinary ext_12_28

theorem twin_12_27_162900:Contact.TwinPlan 27 12 162900000000000000 196 82:=
 Biv.slopeTest.sound (xs:=[⟨5218937,4038,1809,3214,8,169,1,1,145193,31936953199415,27⟩,⟨6953895,3516,2155,2835,7,176,1,1,176138,39769194342087,33⟩]) Kq

theorem twin_12_28_162900:Contact.TwinPlan 28 12 162900000000000000 196 82:=
 Biv.slopeTest.sound (xs:=[⟨5507812,3906,1922,3142,8,167,1,1,167727,35094819874769,33⟩,⟨7132200,3257,2056,2607,6,176,1,1,138614,31230960634013,34⟩]) Kq

theorem kill_edge_27_28(τ:Trace ρ fam D S)(src:Source ρ fam R E)
  (fit:Contact.Fits fam 132051)(hr:Rich fam jets R H (primary.price (Raw.index H)))
  (hecore:edgeCore H.totalDegree (Raw.index H)):False:=by
 obtain⟨q⟩:=src.table
 have h0:Rich fam jets R H 104700000000000000:=by
  refine⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀=> ?_⟩
  have hre:edgeTry1212.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:edgeTry1212.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) edgeTry1212.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:104700000000000000+251+edgeTry1212.price (109-Raw.index H)<target:=by
   rcases hecore with ⟨hu,_⟩;rw[hu];decide+kernel
  have hd:=hr.reserve q.toSetup hre hte hah.sound
  obtain⟨G,hG⟩:=src.seed.retry (W:=edgeTry1212) q.toSetup hr.divides
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q src.seed PassedgeTry1212.valid hd
  exact hg.reject q src.seed (graph_sound (edge_small_1212 (hg.possible src.seed hk)))
 have h1:Rich fam jets R H 162900000000000000:=by
  refine⟨h0.toAtom,h0.full,lt_of_not_ge fun hn₀=> ?_⟩
  have hre:edgeTry27_12.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:edgeTry27_12.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:Ahead H.totalDegree (Raw.index H) 104700000000000000 edgeTry27_12.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:162900000000000000+251+edgeTry27_12.price (109-Raw.index H)<target:=by
   rcases hecore with ⟨hu,_⟩;rw[hu];decide+kernel
  have hd:=h0.reserve q.toSetup hre hte hah.sound
  obtain⟨G,hG⟩:=src.seed.retry (W:=edgeTry27_12) q.toSetup h0.divides
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q src.seed PassedgeTry27_12.valid hd
  exact hg.reject q src.seed (graph_sound (edge_small_27_12 (hg.possible src.seed hk)))
 have h2:Rich fam jets R H (income H.totalDegree (Raw.index H)):=by
  refine⟨h1.toAtom,h1.full,lt_of_not_ge fun hn₀=> ?_⟩
  have htw:Contact.TwinPlan H.totalDegree (Raw.index H) 162900000000000000 196 82:=by
   rcases hecore with ⟨hu,hb|hb⟩
   · rw[hu,hb];exact twin_12_27_162900
   · rw[hu,hb];exact twin_12_28_162900
  obtain⟨F,hF,_,huF⟩:=htw.seed src h1 fit
  have hnF:=right_ne_zero_of_mul hF.ne
  have hy:Raw.index (H*F)≤82+Raw.index H:=by
   rw[index_mul h1.prime.ne_zero hnF,add_comm];exact Nat.add_le_add_right huF _
  have h':Rich fam jets (H*F) H 162900000000000000:=
   ⟨⟨h1.prime,dvd_mul_right ..,h1.positive⟩,h1.full,h1.large⟩
  have hre:edgeTry27_12.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:edgeTry27_12.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:Ahead H.totalDegree (Raw.index H) 162900000000000000 edgeTry27_12.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:income H.totalDegree (Raw.index H)+251+edgeTry27_12.price 82<target:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  obtain⟨G,hG⟩:=hF.retry_cap (W:=edgeTry27_12) q.toSetup h'.divides hy
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q hF PassedgeTry27_12.valid (h'.reserve q.toSetup hre hte hah.sound)
  exact hg.reject q hF (graph_sound (edge_small_27_12 (hg.possible hF hk)))
 have hplan:PlanB H.totalDegree (Raw.index H):=by
  rcases hecore with ⟨hu,hb|hb⟩
  · rw[hu,hb];exact plan_ext_12_27
  · rw[hu,hb];exact plan_ext_12_28
 exact τ.haltB_edge ⟨src.seed,fit,src.table⟩ h2 hecore hplan

end EdgeHalt
end Aster71.Swell
end
noncomputable section
namespace Aster71.Biv
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
theorem twin_7_25:Contact.TwinPlan 25 7 16520000000000000 145 61:=
 slopeTest.sound (xs:=[⟨4827839,1518,887,1332,8,146,2,1,7360,612874268112,24⟩,⟨5705760,1802,864,1477,5,135,1,1,19668,1155457343239,0⟩]) Kq

theorem twin_12_8:Contact.TwinPlan 8 12 28320000000000000 151 63:=
 slopeTest.sound (xs:=[⟨1847866,1420,541,1148,9,145,4,1,446,133727620966,31⟩,⟨2239743,1502,590,1210,8,146,3,1,997,198658922744,25⟩,⟨2812027,1474,597,1182,6,139,2,1,1944,235959101959,27⟩,⟨3219912,1337,584,1076,5,147,2,1,1637,199899287542,21⟩,⟨3566100,1494,612,1225,6,165,3,1,1307,252212504075,0⟩]) Kq

theorem twin_12_9:Contact.TwinPlan 9 12 28320000000000000 151 63:=
 slopeTest.sound (xs:=[⟨2331217,1509,582,1211,7,132,2,1,1736,218477601238,29⟩,⟨2722820,1476,597,1182,6,140,2,1,1917,236464378517,24⟩,⟨3159269,1426,611,1174,7,163,3,1,1066,216725687346,20⟩,⟨3744405,1115,506,904,4,150,2,1,883,108499396676,23⟩]) Kq

theorem twin_12_10:Contact.TwinPlan 10 12 28320000000000000 151 63:=
 slopeTest.sound (xs:=[⟨2143907,1455,564,1187,9,153,4,1,516,158739368847,17⟩,⟨2448713,1462,580,1204,9,163,4,1,531,175545372017,24⟩,⟨2727333,1411,572,1149,7,158,3,1,852,177330846579,18⟩,⟨3103893,1420,598,1168,7,163,3,1,978,204349148974,27⟩,⟨3413302,1305,591,1060,5,148,2,1,1637,199485286894,25⟩,⟨3922710,1330,637,1091,5,155,2,1,2010,256040859179,0⟩]) Kq

theorem twin_12_11:Contact.TwinPlan 11 12 28320000000000000 151 63:=
 slopeTest.sound (xs:=[⟨2388874,1451,564,1184,8,145,3,1,814,171368555011,26⟩,⟨2691046,1373,557,1120,7,155,3,1,763,157262941242,25⟩,⟨3019829,1399,585,1151,7,161,3,1,898,187847234884,22⟩,⟨3381970,1286,566,1044,5,148,2,1,1395,175204573213,25⟩,⟨4101015,1131,542,922,4,154,2,1,1088,133921588858,19⟩]) Kq
end Aster71.Biv
end
section
-- PrimeFactor
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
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


open Tests Contact
namespace Full
variable(h:Full f y H b u T)
include h

theorem price_plain(new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum)(g:Setup f y)(hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:Licensed 144500 63000 b u 0 0 0 n (117624^2) freshSum):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.scene g.rates Dp hj ho hw (by positivity)
  (hb.ordinary g.rates Dp hj)

theorem price_start(mini:Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum)(new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum)(g:Concrete k f y)(hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)(he:firstFee b u n)(hu:3≤u):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.price_plain new g.toSetup hp hd ha h₀ he
 have hx:=mini.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (peak_pos b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.scene g.rates Dp hj ho hw (peak_pos b u).le ?_
 unfold peakFee
 split
 · rename_i hu
   obtain⟨κ₀,hι⟩:=g.properties.inclusion
   have hn':=g.properties.length
   have hx':=g.rates.bounds.2.2.1
   obtain⟨hcap,hu⟩:=hu
   exact hj.wide_reduced hb.speed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
    (hb.speed.vertical.trans hb.room.flat.le)
    (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
    hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hcap hu.2 hb.prime hR hm
    ⟨F,hF,hdeg.trans Dp,hfw,by simp,hsf,hv⟩
 exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩

end Full
end Aster71.Layers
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


structure Launch(ρ:K →+* k) (fam:Family) (F:Form k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop where
 ne:F≠0
 low:F.totalDegree≤251
 thin:Raw.index F≤109
 head:altitude 132051 F<186*178305
 vanishes:∀z∈fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F)=0

theorem launch(ρ:K →+* k)(fam:Family)(fit:Fits fam 132051):
  ∃F:Form k,Launch ρ fam F E:=by
 obtain⟨F,hF,hn⟩:=JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hp,ha⟩:=mem_vault.mp hF
 obtain⟨hb,hh⟩:=(physical_iff Dp).mp hp
 obtain⟨hd,hi⟩:=full_box.mp (box_mono le_rfl le_rfl (by decide:30≤109) hb)
 refine⟨F,⟨hn,hd,hi,hh,fun z hz=> ?_⟩⟩
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46254) hz (fit z hz) Dp
  (by rw[mul_zero,add_zero];exact hh) ha

theorem Launch.higher(h:Launch ρ fam F E):altitude 132051 F<186*178305:=by
 suffices altitude 132051 F≤186*178305-1 by omega
 apply altitude_iff.mpr
 intro i hi
 have he:=ceiling 132051 F i hi
 have hh:=h.head
 omega

def Edge(b u:ℕ):=
 3≤u∧u≤15∧u≤3*b∧broad.limit u<b∧b<bottom7110 u

theorem low_window{u:ℕ}(h:3≤u)(hi:u≤109):
  (if u≤41 then 251 else if u≤64 then 197 else 0)≤top7110 u∧(u≤15∨bottom7110 u≤(u+2)/3):=by
 have hc:check (fun i=>decide ((if i+3≤41 then 251 else if i+3≤64 then 197 else 0)≤top7110 (i+3) ∧
   (i+3≤15∨bottom7110 (i+3)≤(i+3+2)/3))) 107=true:=by decide+kernel
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 exact of_decide_eq_true (checked hc (show i<107 by omega))

end Aster71.Contact
end
end
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
section
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
abbrev Pair(α:k):=Image α 147×Image α 146

def rhs(α:k):Form k →ₗ[k] Pair α:=
 ((project α 147).comp (LinearMap.mulLeft k (xx 3))).prod (project α 146)

theorem rhs_val(α:k)(G:Form k):
  rhs α G=(project α 147 (xx 3*G),project α 146 G):=rfl

def descend(α:k):Image α 147 →ₗ[k] Pair α:=
 ((closed α 147).restrictScalars k).liftQ (rhs α) (by
  intro G hG
  have h:lineX α^147∣G:=Ideal.mem_span_singleton.mp hG
  rw[LinearMap.mem_ker,rhs_val,Prod.mk_eq_zero,project_zero,project_zero]
  exact⟨dvd_mul_of_dvd_right h _,(pow_dvd_pow _ (by decide:146≤147)).trans h⟩)

theorem descend_val(α:k)(G:Form k):descend α (project α 147 G)=rhs α G:=rfl

def up(α:k):Image α 142 →ₗ[k] Image α 146:=
 ((closed α 142).restrictScalars k).liftQ
  ((project α 146).comp (LinearMap.mulLeft k (lineX α^4))) (by
   intro G hG
   have h:lineX α^142∣G:=Ideal.mem_span_singleton.mp hG
   rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,project_zero]
   rw[show 146=4+142 by decide,pow_add]
   exact mul_dvd_mul dvd_rfl h)

theorem up_val(α:k)(G:Form k):
  up α (project α 142 G)=project α 146 (lineX α^4*G):=rfl

def earlyKeys:=(Bevel.Tilt.Mix.tiles 197 84 Bevel.Tilt.Mix.cutRight 247).sigma fun x=>range (min 4 (Bevel.Tilt.Mix.charge 84 Bevel.Tilt.Mix.cutRight 247 147 x))

theorem early_count:earlyKeys.card+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 143=Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 147:=by
 simp only[earlyKeys,card_sigma,card_range,Bevel.Tilt.Mix.bill,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold Bevel.Tilt.Mix.charge Bevel.Tilt.Mix.fee Tickets.Fourth.fee
 dsimp only
 split_ifs<;>omega

def early(α:k):Submodule k (Pair α):=
 Submodule.span k (Set.range fun j: ↥earlyKeys=>descend α (col α 147 j.val.1 j.val.2))

instance finite_early:Module.Finite k (early α):=
 Module.Finite.span_of_finite _ (Set.finite_range _)

theorem early_bound(α:k):finrank k (early α)≤earlyKeys.card:=by
 rw[early,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _

def together(α:k):Submodule k (Pair α):=
 ((Bevel.Tilt.Mix.targets α 198 87 Bevel.Tilt.Mix.cutLeft 249 147).map (LinearMap.inl k _ _) ⊔
  (Bevel.Tilt.Mix.targets α 197 84 Bevel.Tilt.Mix.cutRight 247 142).map ((LinearMap.inr k _ _).comp (up α)))⊔early α

instance finite_together:Module.Finite k (together α):=by
 unfold together
 infer_instance

private theorem sup_le_add{M:Type} [AddCommGroup M][Module k M](S T:Submodule k M)
  [Module.Finite k S][Module.Finite k T]:
  finrank k (S⊔T:Submodule k M)≤finrank k S+finrank k T:=
 (Nat.le_add_right ..).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le

theorem together_bound(α:k):
  finrank k (together α)≤Bevel.Tilt.Mix.bill 198 87 Bevel.Tilt.Mix.cutLeft 249 147+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 142+earlyKeys.card:=by
 unfold together
 refine(sup_le_add _ _).trans (Nat.add_le_add ?_ (early_bound _))
 refine(sup_le_add _ _).trans (Nat.add_le_add ?_ ?_)
 · exact(Submodule.finrank_map_le _ _).trans (Bevel.Tilt.Mix.targets_bound ..)
 · exact(Submodule.finrank_map_le _ _).trans (Bevel.Tilt.Mix.targets_bound ..)

theorem from_left{v:Image α 147}(h:v∈Bevel.Tilt.Mix.targets α 198 87 Bevel.Tilt.Mix.cutLeft 249 147):
  (v,(0:Image α 146))∈together α:=
 Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,h,rfl⟩)

theorem from_right{v:Image α 142}(h:v∈Bevel.Tilt.Mix.targets α 197 84 Bevel.Tilt.Mix.cutRight 247 142):
  ((0:Image α 147),up α v)∈together α:=
 Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩)

theorem spill(α:k)(h:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hc:Bevel.Tilt.Mix.pass Bevel.Tilt.Mix.cutRight c d)(htop:a+b+c+d+(b+c+d)≤247):
  project α 147 (xx 3*(unitJet α).raw (h+4) a b c d)∈Bevel.Tilt.Mix.targets α 198 87 Bevel.Tilt.Mix.cutLeft 249 147:=by
 have hh:a+b+c+d+(b+c+d)≤247:=by
  omega
 have ok (i j:ℕ) (h₁:i+j≤c+d+1) (h₂:j≤d+1) (h₃:i+2*j≤c+2*d+2):
   Bevel.Tilt.Mix.pass Bevel.Tilt.Mix.cutLeft i j:=by
  simp only[Bevel.Tilt.Mix.pass,Bevel.Tilt.Mix.first,Bevel.Tilt.Mix.second,Bevel.Tilt.Mix.cutLeft,Bevel.Tilt.Mix.cutRight] at hc ⊢
  omega
 have M:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α h 147 (a:=a+1) (b:=b) (c:=c) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have N:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α (h+1) 147 (a:=a) (b:=b+1) (c:=c) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have P:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α (h+2) 147 (a:=a) (b:=b) (c:=c+1) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have S:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α (h+3) 147 (a:=a) (b:=b) (c:=c) (d:=d+1)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have L:=Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
 rw[←map_sub,←map_add,←map_sub] at L
 convert L using 2
 simp only[Jet.raw,unitJet,pow_add,pow_one]
 unfold lead
 ring

theorem late(α:k)(h:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hc:Bevel.Tilt.Mix.pass Bevel.Tilt.Mix.cutRight c d)(htop:a+b+c+d+(b+c+d)≤247):
  rhs α ((unitJet α).raw (h+4) a b c d)∈together α:=by
 have H:=from_left (spill α h ha hw hc htop)
 have G:=from_right (Bevel.Tilt.Mix.raw_tile (n:=197) (w:=84) (cutFrame:=Bevel.Tilt.Mix.cutRight) (L:=247) α h 142 ha hw hc htop)
 rw[up_val] at G
 have HH:=Submodule.add_mem _ H G
 rw[Prod.mk_add_mk,add_zero,zero_add] at HH
 rw[rhs_val]
 convert HH using 3
 simp only[unitJet,Jet.raw,pow_add]
 ring

theorem descend_targets(α:k):
  Bevel.Tilt.Mix.targets α 197 84 Bevel.Tilt.Mix.cutRight 247 147≤(together α).comap (descend α):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
 rw[Bevel.Tilt.Mix.keys,mem_sigma,mem_range] at hx
 change descend α (col α 147 x h)∈together α
 by_cases hh:h<4
 · have H:(⟨x,h⟩:Σ _:Shape,ℕ)∈earlyKeys:=
    mem_sigma.mpr ⟨hx.1,mem_range.mpr (lt_min hh hx.2)⟩
   exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩))
 obtain⟨hl,hw,hc,ht⟩:=Bevel.Tilt.Mix.tile.mp hx.1
 rw[deg_eq] at hl ht
 rw[ord_eq] at hw
 rw[col,descend_val,←Nat.sub_add_cancel (Nat.le_of_not_gt hh)]
 exact late α (h-4) hl hw hc ht

def signal(α β:k):Form k×Form k →ₗ[k] Pair α:=
 ((LinearMap.inl k _ _).comp (channel α β 147)).coprod
  ((descend α).comp (channel α β 147))

theorem signal_val(α β:k)(F G:Form k):
  signal α β (F,G) =
   (project α 147 (tube α β F+xx 3*tube α β G),project α 146 (tube α β G)):=by
 rw[map_add]
 change (((project α 147 (tube α β F),0):Pair α)+rhs α (tube α β G))=_
 rw[rhs_val,Prod.mk_add_mk,zero_add]

abbrev Left(k:Type) [Field k]:=Bevel.Tilt.Mix.facetCollect k 198 87 Bevel.Tilt.Mix.cutLeft 249 132051 (147*178305-0)
abbrev Right(k:Type) [Field k]:=Bevel.Tilt.Mix.facetCollect k 197 84 Bevel.Tilt.Mix.cutRight 247 132051 (147*178305-132051)
abbrev Both(k:Type) [Field k]:= ↥(Left k) × ↥(Right k)

def send(α β:k):Both k →ₗ[k] Pair α:=
 (signal α β).comp ((Left k).subtype.prodMap (Right k).subtype)

theorem sent(α β:k):
  (⊤ : Submodule k (Both k)).map (send α β)≤together α:=by
 rintro _ ⟨⟨F,G⟩,_,rfl⟩
 have L:=Bevel.Tilt.Mix.facetMapped α β 198 87 Bevel.Tilt.Mix.cutLeft 249 147 132051 (147*178305-0) ⟨F.1,F.2,rfl⟩
 have H:=Bevel.Tilt.Mix.facetMapped α β 197 84 Bevel.Tilt.Mix.cutRight 247 147 132051 (147*178305-132051) ⟨G.1,G.2,rfl⟩
 exact Submodule.add_mem _ (from_left L) (descend_targets α H)

theorem sent_bound(α β:k):
  finrank k ↥((⊤ : Submodule k (Both k)).map (send α β)) ≤
   Bevel.Tilt.Mix.bill 198 87 Bevel.Tilt.Mix.cutLeft 249 147+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 142+earlyKeys.card:=
 (Submodule.finrank_mono (sent α β)).trans (together_bound _)


theorem combined_surplus:
  Bevel.Tilt.Mix.volume 198 87 Bevel.Tilt.Mix.cutLeft 249 132051 (147*178305-0) +
   Bevel.Tilt.Mix.volume 197 84 Bevel.Tilt.Mix.cutRight 247 132051 (147*178305-132051) =
   262144*(Bevel.Tilt.Mix.bill 198 87 Bevel.Tilt.Mix.cutLeft 249 147+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 142+earlyKeys.card)+1255631441:=by
 have he:=early_count
 rw[Bevel.Tilt.Mix.RightFee143,Bevel.Tilt.Mix.RightFee147] at he
 rw[Bevel.Tilt.Mix.LeftVolume,Bevel.Tilt.Mix.RightVolume,Bevel.Tilt.Mix.LeftFee147,Bevel.Tilt.Mix.RightFee142]
 omega

private theorem pair_dimension{U V:Type} [AddCommGroup U][AddCommGroup V]
  [Module k U][Module k V][Module.Finite k U][Module.Finite k V]:
  finrank k (U×V)=finrank k U+finrank k V:=Module.finrank_prod

theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈Left k, ∃G∈Right k,(F≠0∨G≠0) ∧
   ∀i,lineX (pin i)^147∣tube (pin i) (msg i) F+xx 3*tube (pin i) (msg i) G ∧
    lineX (pin i)^146∣tube (pin i) (msg i) G:=by
 by_contra he
 have hk (x:Both k) (_:x∈(⊤ : Submodule k (Both k)))
   (hx:∀i,send (pin i) (msg i) x=0):x∈(⊥ : Submodule k (Both k)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨x.1.1,x.1.2,x.2.1,x.2.2,?_,?_⟩
  · by_contra! h
    exact h₀ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  intro i
  have H:=hx i
  change signal (pin i) (msg i) (x.1.val,x.2.val)=0 at H
  rwa[signal_val,Prod.mk_eq_zero,project_zero,project_zero] at H
 let:∀i:ι,Module k (Pair (pin i)):=fun i=>inferInstanceAs (Module k (Pair (pin i)))
 have H:=simultaneous (k:=k) (M:=Both k) (V:=⊤) (W:=⊥) (I:=ι) (P:=fun i=>Pair (pin i)) (fun i=>send (pin i) (msg i)) hk
 have h₀:finrank k (Both k) =
   Bevel.Tilt.Mix.volume 198 87 Bevel.Tilt.Mix.cutLeft 249 132051 (147*178305-0) +
   Bevel.Tilt.Mix.volume 197 84 Bevel.Tilt.Mix.cutRight 247 132051 (147*178305-132051):=by
  exact(pair_dimension (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
   (congrArg₂ Nat.add (series_dim k (Bevel.Tilt.Mix.tiles 198 87 Bevel.Tilt.Mix.cutLeft 249) (fun x=>147*178305-0-132051*x.degree))
    (series_dim k (Bevel.Tilt.Mix.tiles 197 84 Bevel.Tilt.Mix.cutRight 247) (fun x=>147*178305-132051-132051*x.degree)))
 rw[finrank_bot,Nat.add_zero,finrank_top,h₀,combined_surplus] at H
 have ht:=H.trans (sum_le_sum (fun i _=>sent_bound (pin i) (msg i)))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 omega

open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{P:Polynomial k}

def last(P:Polynomial k):=Polynomial.derivative (state P 3)

theorem higher(α:k)(P:Polynomial k):
  localX α^5∣4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P:=by
 induction P using Polynomial.induction_on with
 | C x=>simp[last,defect,state]
 | add P Q hp hq=>
  convert dvd_add hp hq using 1
  simp only[last,Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
  ring
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
  have h:4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
    localX α^4*last (P*Polynomial.X)=Polynomial.C α *
    (4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P) +
    localX α^5*last P:=by
   rw[last,last,state_mul]
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
    Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
    Polynomial.derivative_ofNat]
   ring
  rw[h]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

variable[CharP k 2130706433]

theorem read_four(hp:P.eval α=β)
  (hF:lineX α^147∣tube α β F+xx 3*tube α β G)
  (hG:lineX α^146∣tube α β G):
  localX α^147∣24*eval (state P) F-last P*eval (state P) G:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
 have ht (U:Form k):eval y (tube α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[tube_C,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,tube_X,eval_X]
   congr 1
   fin_cases i<;>simp[lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have h:=higher α P
 rw[defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
 have he:localX α∣24*y 3+last P:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
  convert h using 1
  ring
 have hy:=map_dvd (eval y) hF
 rw[map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
 have hh:=mul_dvd_mul he (read_order (P:=P) rfl hG)
 rw[←pow_succ'] at hh
 convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
 ring

theorem vanishing(ρ:K →+* k)(fam:Family)(fit:Fits fam 132051)
  (hF:altitude 132051 F<147*178305)
  (hG:altitude 132051 G<147*178305-132051)
  (h:∀i,lineX (grid ρ i)^147∣tube (grid ρ i) (word ρ fam i) F +
    xx 3*tube (grid ρ i) (word ρ fam i) G ∧
    lineX (grid ρ i)^146∣tube (grid ρ i) (word ρ fam i) G)
  {z:K}(hz:z∈fam.labels):
  let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G:=by
 intro P
 have hd:P.natDegree≤132051:=(Polynomial.natDegree_map_le ..).trans (fit z hz)
 have he:(last P).natDegree≤132051:=
  (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
 by_contra ht
 obtain⟨s,hs,hq⟩:=chosen ρ fam hz
 have hb:=roots_bound (J:=s) (μ:=fun _=>147) (grid_inj ρ) (sub_ne_zero.mpr ht)
  (fun i hi=>read_four (hq i hi) (h i).1 (h i).2)
 rw[sum_const,hs,smul_eq_mul] at hb
 have ha:=Polynomial.natDegree_sub_le (24*eval (state P) F) (last P*eval (state P) G)
 have h1:=Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
 have h2:=Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
 have h3:=read_degree hd F
 have h4:=read_degree hd G
 have h₀:(24:Polynomial k).natDegree=0:=by
  rw[←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
 omega

structure Result(ρ:K →+* k) (fam:Family) (F G:Form k):Prop where
 live:F≠0∨G≠0
 left:F.totalDegree≤198∧Raw.index F≤87
 right:G.totalDegree≤197∧Raw.index G≤84
 fh:altitude 132051 F<147*178305
 gh:altitude 132051 G<147*178305-132051
 hits:∀z∈fam.labels,let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G

theorem exists_equation(ρ:K →+* k)(fam:Family)(fit:Fits fam 132051):
  ∃F G,Result ρ fam F G:=by
 obtain⟨F,hF,G,hG,ne,hit⟩:=interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hf,ha⟩:=(physical_iff (by decide:0<147*178305-0)).mp (Bevel.Tilt.Mix.facetPhysical (cutFrame:=Bevel.Tilt.Mix.cutLeft) (by decide:24≤24) hF)
 obtain⟨hg,hb⟩:=(physical_iff (by decide:0<147*178305-132051)).mp (Bevel.Tilt.Mix.facetPhysical (cutFrame:=Bevel.Tilt.Mix.cutRight) (by decide:23≤23) hG)
 exact⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide:24≤87) hf),
  full_box.mp (box_mono le_rfl le_rfl (by decide:23≤84) hg),
  ha,hb,fun _ hz=>vanishing ρ fam fit ha hb hit hz⟩
end
section
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {F G:MvPolynomial Coord E}{x:Coord→E}{w:Coord→ℕ}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {a b c s v l m n:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
section
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {ρ:K →+* k}{A Q:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Result.bounds(h:Result ρ f A Q):Bounds (toE A) (toE Q):=by
 refine⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
 · rw[base_degree];exact h.left.1
 · have hh:=h.left.2
   rw[←base_index (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
 · rw[base_degree];exact h.right.1
 · have hh:=h.right.2
   rw[←base_index (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh

theorem Result.law(h:Result ρ f A Q)(hd:NaturalDeriv k d):
  ∀z∈f.labels,24*eval (jets z) (toE A)=eval (jets z) (toE Q)*d (jets z 3):=by
 intro z hz
 let L:=(f.g z).map ρ
 change 24*eval (point E L) (toE A)=eval (point E L) (toE Q) *
   d (algebraMap (Polynomial k) E (state L 3))
 rw[read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
  ←map_mul,←map_mul]
 exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end
end Aster71.Contact.JointSeed.Fourth
end
noncomputable section
namespace Aster71.Layers
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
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
open Tests Contact
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
namespace Full
variable(h:Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem price_fast(mini:Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum)(new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum)(g:Concrete k f y)(hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(he:fastFee b u)(hu:u≤109)
  (mode:(b≤198∧u≤87)∨ ∃F G q,Bounds F G∧G≠0∧PolyBox k q G ∧
   q≤1100000000∧ ∀z∈f.labels,24*eval (y z) F=eval (y z) G*g.d (y z 3)):
  T.card≤price7110 b u:=by
 obtain⟨n,h₀,hnn,hs₀,he⟩:=he
 refine le_trans (le_of_lt ?_) hnn
 have hx:=mini.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine FastLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (by norm_num) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s ht e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 have he:Speeds B l 394 169:=ht.speed
 have ha:=ht.scale
 have hc:g.rate.c+1≤117624:=by have:=g.rates.tight;omega
 have hn':=g.properties.length
 have hx':=g.rates.bounds.2.2.1
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have he':=g.rates.bounds.2.2.2.1
 have hs₁:=h.small
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 refine⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.graph_reduced he hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
    (he.vertical.trans ht.toRoom.flat.le) Dp Dp Dp
    (h.toTypeCap.model ht.toRoom).law
    (mode.imp_right (by
     rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
     exact⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,fun z hz=>h₅ z (h.inside (hS hz))⟩))
    h.active h.small hu h.prime hR hm
    ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩
 rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
 · exact(hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
    (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
 exact(hb.curves hj he Dp Dp hg
  (fun z hz=>hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
  (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71.Raw
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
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
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
theorem credit_add(hF:F≠0)(hG:G≠0):
  price7110 F.totalDegree (index F)+price7110 G.totalDegree (index G) ≤
  price7110 (F*G).totalDegree (index (F*G)):=by
 rw[totalDegree_mul_of_isDomain hF hG,index_mul hF hG]
 have h₀:=index_le_degree F
 have h₁:=index_le_degree G
 unfold price7110
 omega

theorem spread_fast (hr:R≠0)
  (hj:Set.InjOn (fun z => y z 0) (T:Set K))
  (h : ∀ H,Atom R H→(locus y T H).card≤price7110 H.totalDegree (index H)) :
  (locus y T R).card≤R.totalDegree+price7110 R.totalDegree (index R):=by
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁ => exact False.elim (hr rfl)
 | h₂ F hF => simp [locus_unit hF]
 | h₃ F H hF hp ih =>
  have h₀:(locus y T H).card≤H.totalDegree+price7110 H.totalDegree (index H):=by
   rcases Nat.eq_zero_or_pos (index H) with he|he
   · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
   exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
  have h₁:=ih hF (fun G hG =>
   h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
  rw [locus_mul]
  have h₃:=credit_add hp.ne_zero hF
  have h₄:=totalDegree_mul_of_isDomain hp.ne_zero hF
  exact (card_union_le ..).trans (by omega)

end Aster71.Raw
end
noncomputable section
namespace Aster71.Contact
set_option Elab.async false
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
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
open JointSeed.Fourth
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
def MotionData(g:Concrete k fam jets):Prop:=
 ∃(X₀ Y₀:MvPolynomial Coord E) (w:ℕ),Bounds X₀ Y₀∧Y₀≠0∧PolyBox k w Y₀ ∧
  w≤1100000000∧ ∀z∈fam.labels,24*eval (jets z) X₀=eval (jets z) Y₀*g.d (jets z 3)

set_option maxHeartbeats 3200000 in
theorem fast_launch(ρ:K →+* k)(fam:Family)(fit:Fits fam 132051)(g:Concrete k fam (fieldJet E ρ fam)):
  ∃F,Launch ρ fam F E∧((F.totalDegree≤198∧Raw.index F≤87)∨MotionData (ρ:=ρ) g):=by
 obtain⟨A,Q,h⟩:=exists_equation ρ fam fit
 by_cases hQ:Q=0
 · subst Q
   have hn:A≠0:=h.live.resolve_right (by simp)
   refine⟨A,⟨hn,h.left.1.trans Dp,h.left.2.trans Dp,h.fh.trans Dp,?_⟩,
    Or.inl h.left⟩
   intro z hz
   have hh:=h.law g.properties.deriv z hz
   rw[map_zero,map_zero,zero_mul] at hh
   have h₂:(24:E)≠0:=by
    simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr Dp
   exact(mul_eq_zero.mp hh).resolve_left h₂
 obtain⟨F,hF⟩:=launch (E:=E) ρ fam fit
 have hQ':toE Q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _
  (IsFractionRing.injective (Polynomial k) E))).mpr hQ
 exact⟨F,hF,Or.inr ⟨toE A,toE Q,147*178305-132051,h.bounds,hQ',
  polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩

theorem Launch.fast_first(h:Launch ρ fam F E)(hc:fam.labels.card=250220000000000000)
  (fit:Fits fam 132051)(g:Concrete k fam jets)
  (mode:(F.totalDegree≤198∧Raw.index F≤87)∨MotionData g):
  ∃H,Atom F H∧((Raw.index H≤12∧H.totalDegree≤broad.limit (Raw.index H)) ∨
   Edge H.totalDegree (Raw.index H)) ∧
   price7110 H.totalDegree (Raw.index H)<(hits fam jets H).card:=by
 by_contra! no
 have cap (H) (hH:Atom F H):(locus jets fam.labels H).card≤price7110 H.totalDegree (Raw.index H):=by
  by_contra! hn
  have hl:focusOnly.price (Raw.index H)<(hits fam jets H).card:=by
   have hle:focusOnly.price (Raw.index H)≤price7110 H.totalDegree (Raw.index H):=by
    have hd:=index_le_degree H
    change 2000*Raw.index H*1000000000000≤(1980*max (Raw.index H) (3*H.totalDegree-644)+137*H.totalDegree)*1000000000000
    omega
   exact hle.trans_lt hn
  have hg:Excess fam jets F 1 H focusOnly:=by
   refine⟨hH,by simpa using hH.divides,?_⟩
   rw[sites_one]
   exact hl
  have hd:=Reserve.one (W:=focusOnly) fam jets F rfl rfl
  have hq:=fun x hx=>(site_mem.mp (show x∈sites fam jets 1 H from hx)).1.2
  have hx:=(degree_factor h.ne hH.divides).trans h.low
  have hi:=(index_factor h.ne hH.divides).trans h.thin
  have hu:PolyBox k (186*178305) (toE H):=
   polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
  obtain⟨hf,ha,_⟩:=PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
   (by change H.totalDegree+0≤251;omega) (by change Raw.index H+0≤109;omega)
   hu Dp hg.large.le
  have low:=hf.low
  have he:broad.limit (Raw.index H)<H.totalDegree:=by
   by_contra! hh
   have small:Raw.index H≤12:=by
    by_contra! hbig
    have hu:broad.limit (Raw.index H)=0:=by
     unfold broad Trial.limit
     rw[List.getElem?_eq_none (by simp;omega)]
     rfl
    exact hH.degree_pos.not_ge (hh.trans hu.le)
   exact(no H hH (Or.inl ⟨small,hh⟩)).not_gt hn
  by_cases hover:65≤Raw.index H∧top7110 (Raw.index H)<H.totalDegree
  · have htest:=fastScan.sound fastReady hover.1 hi (index_le_degree H) hover.2 hx low
    have hh:=hf.price_fast (tiny_supply ρ fam (fun {_} hz=>fit _ hz))
     (early_supply Biv.launch_surplus ρ fam (fun {_} hz=>fit _ hz))
     g hd.prior hq ha hu Dp htest hi
     (mode.imp_left (fun hsmall=>⟨(degree_factor h.ne hH.divides).trans hsmall.1,
      (index_factor h.ne hH.divides).trans hsmall.2⟩))
    rw[sites_one] at hh
    exact hn.not_ge hh
  by_cases hmid:42≤Raw.index H∧Raw.index H≤64∧198≤H.totalDegree
  · have hh:=hf.price_mid (tiny_supply ρ fam (fun {_} hz=>fit _ hz))
     (early_supply Biv.launch_surplus ρ fam (fun {_} hz=>fit _ hz))
     g hd.prior hq ha hu Dp hmid.1 hmid.2.1 hmid.2.2 hx
    rw[sites_one] at hh
    exact hn.not_ge hh
  have clear:bottom7110 (Raw.index H)≤H.totalDegree∧H.totalDegree≤top7110 (Raw.index H):=by
   by_contra! hbad
   have hw:=low_window low hi
   have hd:=index_le_degree H
   split at hw
   · exact(no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
   · split at hw
     · exact(no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
     · omega
  obtain⟨n₀,hpos,hle,Hstart⟩:=screenScan.sound screened low low hi clear.1 clear.2
  have hh:=hf.price_start (tiny_supply ρ fam (fun {_} hz=>fit _ hz))
   (early_supply Biv.launch_surplus ρ fam (fun {_} hz=>fit _ hz))
   g hd.prior hq ha hu Dp hpos Hstart low
  rw[sites_one] at hh
  exact hn.not_ge (hh.le.trans hle)
 have ht:=spread_fast h.ne g.jets.values cap
 have he:locus jets fam.labels F=fam.labels:=filter_true_of_mem h.vanishes
 rw[he,hc] at ht
 change 250220000000000000≤F.totalDegree+(1980*max (Raw.index F) (3*F.totalDegree-644)+137*F.totalDegree)*1000000000000 at ht
 have:=h.low
 have:=h.thin
 omega

end
section
set_option linter.all false
open Layers Tests Raw Biv
set_option maxHeartbeats 12000000
private def EdgeGoal(b u:ℕ):Prop:=
 Below b u (251+b) (109+u) (primary.price u) ∧
 (GridCertificate 132051 b u (primary.price u) ∨
  (∃(W:Trial)(_:W.Checked)(_:∀{e v},possible W e v→ graphI e v (W.price v) true)(n:ℕ),
   W.r≤b∧W.t≤u∧Ahead b u (primary.price u) W.z ∧
   n+251+W.price (109-u)<target∧GridCertificate 132051 b u n) ∨
  Swell.edgeCore b u)

private theorem edge_u3{b:ℕ}(h₃:3≤3*b)(h₄:broad.limit 3<b)(h₅:b<bottom7110 3):EdgeGoal b 3:=by
 unfold EdgeGoal
 rw[show broad.limit 3=45 by decide+kernel] at h₄
 rw[show bottom7110 3=51 by decide+kernel] at h₅
 have hl:46≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_46_3⟩
 · exact⟨by decide+kernel,Or.inl edge_47_3⟩
 · exact⟨by decide+kernel,Or.inl edge_48_3⟩
 · exact⟨by decide+kernel,Or.inl edge_49_3⟩
 · exact⟨by decide+kernel,Or.inl edge_50_3⟩

private theorem edge_u4{b:ℕ}(h₃:4≤3*b)(h₄:broad.limit 4<b)(h₅:b<bottom7110 4):EdgeGoal b 4:=by
 unfold EdgeGoal
 rw[show broad.limit 4=42 by decide+kernel] at h₄
 rw[show bottom7110 4=50 by decide+kernel] at h₅
 have hl:43≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_43_4⟩
 · exact⟨by decide+kernel,Or.inl edge_44_4⟩
 · exact⟨by decide+kernel,Or.inl edge_45_4⟩
 · exact⟨by decide+kernel,Or.inl edge_46_4⟩
 · exact⟨by decide+kernel,Or.inl edge_47_4⟩
 · exact⟨by decide+kernel,Or.inl edge_48_4⟩
 · exact⟨by decide+kernel,Or.inl edge_49_4⟩

private theorem edge_u5{b:ℕ}(h₃:5≤3*b)(h₄:broad.limit 5<b)(h₅:b<bottom7110 5):EdgeGoal b 5:=by
 unfold EdgeGoal
 rw[show broad.limit 5=40 by decide+kernel] at h₄
 rw[show bottom7110 5=49 by decide+kernel] at h₅
 have hl:41≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_41_5⟩
 · exact⟨by decide+kernel,Or.inl edge_42_5⟩
 · exact⟨by decide+kernel,Or.inl edge_43_5⟩
 · exact⟨by decide+kernel,Or.inl edge_44_5⟩
 · exact⟨by decide+kernel,Or.inl edge_45_5⟩
 · exact⟨by decide+kernel,Or.inl edge_46_5⟩
 · exact⟨by decide+kernel,Or.inl edge_47_5⟩
 · exact⟨by decide+kernel,Or.inl edge_48_5⟩

private theorem edge_u6{b:ℕ}(h₃:6≤3*b)(h₄:broad.limit 6<b)(h₅:b<bottom7110 6):EdgeGoal b 6:=by
 unfold EdgeGoal
 rw[show broad.limit 6=38 by decide+kernel] at h₄
 rw[show bottom7110 6=47 by decide+kernel] at h₅
 have hl:39≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_39_6⟩
 · exact⟨by decide+kernel,Or.inl edge_40_6⟩
 · exact⟨by decide+kernel,Or.inl edge_41_6⟩
 · exact⟨by decide+kernel,Or.inl edge_42_6⟩
 · exact⟨by decide+kernel,Or.inl edge_43_6⟩
 · exact⟨by decide+kernel,Or.inl edge_44_6⟩
 · exact⟨by decide+kernel,Or.inl edge_45_6⟩
 · exact⟨by decide+kernel,Or.inl edge_46_6⟩

private theorem edge_u7{b:ℕ}(h₃:7≤3*b)(h₄:broad.limit 7<b)(h₅:b<bottom7110 7):EdgeGoal b 7:=by
 unfold EdgeGoal
 rw[show broad.limit 7=36 by decide+kernel] at h₄
 rw[show bottom7110 7=45 by decide+kernel] at h₅
 have hl:37≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_37_7⟩
 · exact⟨by decide+kernel,Or.inl edge_38_7⟩
 · exact⟨by decide+kernel,Or.inl edge_39_7⟩
 · exact⟨by decide+kernel,Or.inl edge_40_7⟩
 · exact⟨by decide+kernel,Or.inl edge_41_7⟩
 · exact⟨by decide+kernel,Or.inl edge_42_7⟩
 · exact⟨by decide+kernel,Or.inl edge_43_7⟩
 · exact⟨by decide+kernel,Or.inl edge_44_7⟩

private theorem edge_u8{b:ℕ}(h₃:8≤3*b)(h₄:broad.limit 8<b)(h₅:b<bottom7110 8):EdgeGoal b 8:=by
 unfold EdgeGoal
 rw[show broad.limit 8=33 by decide+kernel] at h₄
 rw[show bottom7110 8=42 by decide+kernel] at h₅
 have hl:34≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_34_8⟩
 · exact⟨by decide+kernel,Or.inl edge_35_8⟩
 · exact⟨by decide+kernel,Or.inl edge_36_8⟩
 · exact⟨by decide+kernel,Or.inl edge_37_8⟩
 · exact⟨by decide+kernel,Or.inl edge_38_8⟩
 · exact⟨by decide+kernel,Or.inl edge_39_8⟩
 · exact⟨by decide+kernel,Or.inl edge_40_8⟩
 · exact⟨by decide+kernel,Or.inl edge_41_8⟩

private theorem edge_u9{b:ℕ}(h₃:9≤3*b)(h₄:broad.limit 9<b)(h₅:b<bottom7110 9):EdgeGoal b 9:=by
 unfold EdgeGoal
 rw[show broad.limit 9=30 by decide+kernel] at h₄
 rw[show bottom7110 9=40 by decide+kernel] at h₅
 have hl:31≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_31_9⟩
 · exact⟨by decide+kernel,Or.inl edge_32_9⟩
 · exact⟨by decide+kernel,Or.inl edge_33_9⟩
 · exact⟨by decide+kernel,Or.inl edge_34_9⟩
 · exact⟨by decide+kernel,Or.inl edge_35_9⟩
 · exact⟨by decide+kernel,Or.inl edge_36_9⟩
 · exact⟨by decide+kernel,Or.inl edge_37_9⟩
 · exact⟨by decide+kernel,Or.inl edge_38_9⟩
 · exact⟨by decide+kernel,Or.inl edge_39_9⟩

private theorem edge_u10{b:ℕ}(h₃:10≤3*b)(h₄:broad.limit 10<b)(h₅:b<bottom7110 10):EdgeGoal b 10:=by
 unfold EdgeGoal
 rw[show broad.limit 10=35 by decide+kernel] at h₄
 rw[show bottom7110 10=37 by decide+kernel] at h₅
 have hl:36≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_36_10⟩

private theorem edge_u11{b:ℕ}(h₃:11≤3*b)(h₄:broad.limit 11<b)(h₅:b<bottom7110 11):EdgeGoal b 11:=by
 unfold EdgeGoal
 rw[show broad.limit 11=31 by decide+kernel] at h₄
 rw[show bottom7110 11=34 by decide+kernel] at h₅
 have hl:32≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry11,PassedgeTry11.valid,fun h=>edge_small_11 h,93400000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_32_11⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry11,PassedgeTry11.valid,fun h=>edge_small_11 h,93400000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_33_11⟩)⟩

private theorem edge_u12{b:ℕ}(h₃:12≤3*b)(h₄:broad.limit 12<b)(h₅:b<bottom7110 12):EdgeGoal b 12:=by
 unfold EdgeGoal
 rw[show broad.limit 12=26 by decide+kernel] at h₄
 rw[show bottom7110 12=29 by decide+kernel] at h₅
 have hl:27≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩)⟩

private theorem edge_u13{b:ℕ}(h₃:13≤3*b)(h₄:broad.limit 13<b)(h₅:b<bottom7110 13):EdgeGoal b 13:=by
 unfold EdgeGoal
 rw[show broad.limit 13=0 by decide+kernel] at h₄
 rw[show bottom7110 13=24 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_5_13⟩
 · exact⟨by decide+kernel,Or.inl edge_6_13⟩
 · exact⟨by decide+kernel,Or.inl edge_7_13⟩
 · exact⟨by decide+kernel,Or.inl edge_8_13⟩
 · exact⟨by decide+kernel,Or.inl edge_9_13⟩
 · exact⟨by decide+kernel,Or.inl edge_10_13⟩
 · exact⟨by decide+kernel,Or.inl edge_11_13⟩
 · exact⟨by decide+kernel,Or.inl edge_12_13⟩
 · exact⟨by decide+kernel,Or.inl edge_13_13⟩
 · exact⟨by decide+kernel,Or.inl edge_14_13⟩
 · exact⟨by decide+kernel,Or.inl edge_15_13⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry1212,PassedgeTry1212.valid,fun h=>edge_small_1212 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_16_13⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry1212,PassedgeTry1212.valid,fun h=>edge_small_1212 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_17_13⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry1212,PassedgeTry1212.valid,fun h=>edge_small_1212 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_18_13⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry1212,PassedgeTry1212.valid,fun h=>edge_small_1212 h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_19_13⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry1212,PassedgeTry1212.valid,fun h=>edge_small_1212 h,60000000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_20_13⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry21_13,PassedgeTry21_13.valid,fun h=>edge_small_21_13 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_21_13⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry21_13,PassedgeTry21_13.valid,fun h=>edge_small_21_13 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_22_13⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨edgeTry21_13,PassedgeTry21_13.valid,fun h=>edge_small_21_13 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,edge_23_13⟩)⟩

private theorem edge_u14{b:ℕ}(h₃:14≤3*b)(h₄:broad.limit 14<b)(h₅:b<bottom7110 14):EdgeGoal b 14:=by
 unfold EdgeGoal
 rw[show broad.limit 14=0 by decide+kernel] at h₄
 rw[show bottom7110 14=17 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_5_14⟩
 · exact⟨by decide+kernel,Or.inl edge_6_14⟩
 · exact⟨by decide+kernel,Or.inl edge_7_14⟩
 · exact⟨by decide+kernel,Or.inl edge_8_14⟩
 · exact⟨by decide+kernel,Or.inl edge_9_14⟩
 · exact⟨by decide+kernel,Or.inl edge_10_14⟩
 · exact⟨by decide+kernel,Or.inl edge_11_14⟩
 · exact⟨by decide+kernel,Or.inl edge_12_14⟩
 · exact⟨by decide+kernel,Or.inl edge_13_14⟩
 · exact⟨by decide+kernel,Or.inl edge_14_14⟩
 · exact⟨by decide+kernel,Or.inl edge_15_14⟩
 · exact⟨by decide+kernel,Or.inl edge_16_14⟩

private theorem edge_u15{b:ℕ}(h₃:15≤3*b)(h₄:broad.limit 15<b)(h₅:b<bottom7110 15):EdgeGoal b 15:=by
 unfold EdgeGoal
 rw[show broad.limit 15=0 by decide+kernel] at h₄
 rw[show bottom7110 15=11 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl edge_5_15⟩
 · exact⟨by decide+kernel,Or.inl edge_6_15⟩
 · exact⟨by decide+kernel,Or.inl edge_7_15⟩
 · exact⟨by decide+kernel,Or.inl edge_8_15⟩
 · exact⟨by decide+kernel,Or.inl edge_9_15⟩
 · exact⟨by decide+kernel,Or.inl edge_10_15⟩

theorem edge_options{b u:ℕ}(h:Edge b u):
  Below b u (251+b) (109+u) (primary.price u) ∧
  (GridCertificate 132051 b u (primary.price u) ∨
   (∃(W:Trial)(_:W.Checked)(_:∀{e v},possible W e v→ graphI e v (W.price v) true)(n:ℕ),
    W.r≤b∧W.t≤u∧Ahead b u (primary.price u) W.z ∧
    n+251+W.price (109-u)<target∧GridCertificate 132051 b u n) ∨
   Swell.edgeCore b u):=by
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=h
 interval_cases u
 · exact edge_u3 h₃ h₄ h₅
 · exact edge_u4 h₃ h₄ h₅
 · exact edge_u5 h₃ h₄ h₅
 · exact edge_u6 h₃ h₄ h₅
 · exact edge_u7 h₃ h₄ h₅
 · exact edge_u8 h₃ h₄ h₅
 · exact edge_u9 h₃ h₄ h₅
 · exact edge_u10 h₃ h₄ h₅
 · exact edge_u11 h₃ h₄ h₅
 · exact edge_u12 h₃ h₄ h₅
 · exact edge_u13 h₃ h₄ h₅
 · exact edge_u14 h₃ h₄ h₅
 · exact edge_u15 h₃ h₄ h₅
end
end Aster71.Contact
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000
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
theorem entryGuard:limits broad (fun b u=>
  decide (Below b u (251+b) (109+u) (primary.price u)))=true:=by decide+kernel


def lightBand:Trial:=⟨0,0,0,0,[8,11,13,16,19,22,24,27,30,28,23,16,10]⟩

theorem lightGuard:limits lightBand (fun b u=>
  decide (Below b u (251+b) (109+u) (price7110 b u)))=true:=by decide+kernel

private theorem lightPossible{b u:ℕ}(h:3≤u)(hd:u≤3*b)
  (hc:(u≤12∧b≤broad.limit u)∨Edge b u)
  (hn:price7110 b u<primary.price u):possible lightBand b u:=by
 have hi:u≤15:=hc.elim (fun a=>a.1.trans Dp) (fun a=>a.2.1)
 have hl:137*b<380*u:=by
  change (1980*max u (3*b-644)+137*b)*1000000000000<2360*u*1000000000000 at hn
  omega
 refine⟨h,by omega,hd,?_⟩
 have aux:check (fun i=>
   let v:=i+3
   decide (min (max (broad.limit v) (bottom7110 v-1)) ((380*v-1)/137)≤lightBand.limit v))
   13=true:=by decide+kernel
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 have bound:=of_decide_eq_true (checked aux (show i<13 by omega))
 refine le_trans ?_ bound
 apply le_min
 · rcases hc with he|he
   · exact he.2.trans (le_max_left ..)
   · exact(Nat.le_sub_one_of_lt he.2.2.2.2).trans (le_max_right ..)
 · omega

def PrimaryHit(ρ:K →+* k)(f:Family)(R:Form k)(E:Type)[Field E]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]:Prop:=
 ∃H,Excess f (fieldJet E ρ f) R 1 H primary ∧
  (Raw.index H≤12∧H.totalDegree≤broad.limit (Raw.index H))

def LightTransfer(ρ:K →+* k)(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Prop:=
 ∀{f:Family} {R H:Form k} {D:Polynomial k} {S:Banner.Axis k},
  Swell.Trace ρ f D S→ Source ρ f R E→Fits f 132051 →
  Rich f (fieldJet E ρ f) R H (price7110 H.totalDegree (Raw.index H)) →
  possible lightBand H.totalDegree (Raw.index H) →
  (hits f (fieldJet E ρ f) H).card≤primary.price (Raw.index H)→ PrimaryHit ρ f R E

theorem entryPoint(ρ:K →+* k)(fam:Family)(fit:Fits fam 132051)
  (hc:fam.labels.card=250220000000000000)(τ:Swell.Trace ρ fam D S)
  (move:LightTransfer ρ E):
  ∃R:Form k,Source ρ fam R E∧PrimaryHit ρ fam R E:=by
 obtain⟨q⟩:=realized (E:=E) Biv.sources ρ fam (fun {_} hz=>fit _ hz)
 obtain⟨F,h,mode⟩:=fast_launch ρ fam fit q
 obtain⟨H,hH,cap,large⟩:=h.fast_first hc fit q mode
 have hf:Seed fam (fieldJet E ρ fam) F:=⟨h.ne,h.low,h.thin,h.higher,h.vanishes,hc.symm⟩
 have hx:Excess fam (fieldJet E ρ fam) F 1 H focusOnly:=by
  refine⟨hH,by simpa using hH.divides,?_⟩
  rw[sites_one]
  refine lt_of_le_of_lt ?_ large
  have hd:=index_le_degree H
  change 2000*Raw.index H*1000000000000 ≤
   (1980*max (Raw.index H) (3*H.totalDegree-644)+137*H.totalDegree)*1000000000000
  omega
 obtain⟨active,_⟩:=hx.focus q hf PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
 obtain⟨R,hR,ha⟩:=new_seed (E:=E) ρ fam (fun {_} hz=>fit _ hz) hc.symm
 have src:Source ρ fam R E:=⟨hR,ha,⟨q⟩⟩
 refine⟨R,src,?_⟩
 by_cases high:primary.price (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card
 case neg=>
  have bound:=le_of_not_gt high
  have band:=lightPossible active.full.low (index_le_degree H) cap (large.trans_le bound)
  have safe:=of_decide_eq_true (limits_sound lightGuard band)
  have light:Rich fam (fieldJet E ρ fam) F H (price7110 H.totalDegree (Raw.index H)):=
   ⟨hH,active.full,large⟩
  have div:=return_factor hR q.toSetup light safe
  exact move τ src fit ⟨⟨hH.prime,div,hH.positive⟩,active.full,large⟩ band bound
 have rich:Rich fam (fieldJet E ρ fam) F H (primary.price (Raw.index H)):=⟨hH,active.full,high⟩
 have first:Excess fam (fieldJet E ρ fam) F 1 H primary:=
  ⟨hH,hx.joint,by rw[sites_one];exact high⟩
 rcases cap with cap | cap
 · have safe:=of_decide_eq_true (limits_sound entryGuard (rich.possible (W:=broad) hf cap.2))
   exact⟨H,first.return_to hR (one_dvd _) q.toSetup rich safe,cap⟩
 obtain⟨safe,plan⟩:=edge_options cap
 have hr:Rich fam (fieldJet E ρ fam) R H (primary.price (Raw.index H)):=
  ⟨(first.return_to hR (one_dvd _) q.toSetup rich safe).toAtom,rich.full,rich.large⟩
 exfalso
 rcases plan with hc | ⟨W,hW,hsmall,n,he,hj,ho,hb,hc⟩ | hecore
 · exact grid_reject src hr hc le_rfl fit
 · apply grid_reject src _ hc le_rfl fit
   refine⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀=> ?_⟩
   have hd:=hr.reserve q.toSetup he hj ho.sound
   obtain⟨G,hG⟩:=hR.retry (W:=W) q.toSetup hr.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hb)
   obtain⟨hg,hk⟩:=hG.focus q hR hW hd
   exact hg.reject q hR (graph_sound (hsmall (hg.possible hR hk)))
 · exact Swell.kill_edge_27_28 τ src fit hr hecore

end Aster71.Contact
end
